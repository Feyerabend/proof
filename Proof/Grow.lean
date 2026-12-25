import Proof.Language

/-!
# The machine of *Growing a Machine*

A stack machine with 32-bit numbers, calls, output and traps. This is version 1 of its specification
(`ch08-spec/SPEC.md` in the repository `grow`): instructions 0 to 20. Each operation and instruction
below follows the text of the specification, in the same order.

The machine comes in two versions. With `checks` it is the one in the specification. Without, it is
the one that runs verified programs: it leaves out the checks that a verifier makes beforehand. Where
that machine would read or write outside its stack, its code or its frames, the model has no next
step. `GrowVerifier.lean` shows that it never comes to that.

* `next_total`: with the checks, the machine always has a next step until it halts or traps.

What a program prints is part of the state, the latest number first. Loading files, the text of the
messages and tracing are in `grow-check/`.
-/

namespace Proof.Grow

/-! ## Values -/

/-- Reduces a number into the range from -2^31 to 2^31 - 1. -/
def wrap (n : Int) : Int := n.bmod (2 ^ 32)

theorem wrap_range (n : Int) : -2 ^ 31 ≤ wrap n ∧ wrap n < 2 ^ 31 := by
  have h1 := Int.le_bmod (x := n) (m := 2 ^ 32) (by decide)
  have h2 := Int.bmod_lt (x := n) (m := 2 ^ 32) (by decide)
  simp only [wrap]
  omega

theorem wrap_id (h : -2 ^ 31 ≤ n ∧ n < 2 ^ 31) : wrap n = n :=
  Int.bmod_eq_of_le (by omega) (by omega)

/-- True is 1 and false is 0. -/
def bit (b : Bool) : Int := if b then 1 else 0

/-! ## The state -/

/-- The most values on the stack, and the most frames. -/
def limit : Nat := 256

structure Mem where
  /-- The address of the next instruction. -/
  pc     : Nat := 0
  /-- The top comes first. -/
  stack  : List Int := []
  /-- The position in the stack, from the bottom, where the locals of the current call begin. -/
  fp     : Nat := 0
  /-- Return addresses and saved `fp`, the latest call first. -/
  frames : List (Nat × Nat) := []
  /-- What has been printed, the latest first. -/
  out    : List Int := []
  deriving DecidableEq, Repr

inductive Why
  | runOff | unknown | operand | jump | overflow | underflow | noLocal | args | frames | noCall | zero
  deriving DecidableEq, Repr

/-- Why an instruction did not finish. -/
inductive Stop
  | halt
  | trap (w : Why)
  /-- What the machine without checks does here is not known. -/
  | undefined
  deriving DecidableEq, Repr

abbrev M := StateT Mem (Except Stop)

def trap (w : Why) : M α := throw (.trap w)

/-! ## Basic operations

`c` says whether the machine makes the checks. -/

section
variable (code : Array Int) (c : Bool)

/-- A check that is left out for verified programs. -/
def check (ok : Prop) [Decidable ok] (w : Why) : M Unit :=
  if ok then pure () else if c then trap w else throw .undefined

/-- The value at `pc`, which is moved one step. -/
def word (w : Why) : M Int := do
  let m ← get
  match code[m.pc]? with
  | some z => set { m with pc := m.pc + 1 }; return z
  | none => if c then trap w else throw .undefined

def operand : M Int := word code c .operand

def address : M Nat := do
  let z ← operand code c
  check c (0 ≤ z ∧ z.toNat < code.size) .jump
  return z.toNat

def push (v : Int) : M Unit := do
  let m ← get
  if m.stack.length ≥ limit then trap .overflow
  set { m with stack := v :: m.stack }

/-- Without checks, this takes from the values of the caller when the call has none left. -/
def pop : M Int := do
  let m ← get
  if c then check c (m.fp < m.stack.length) .underflow
  match m.stack with
  | v :: s => set { m with stack := s }; return v
  | [] => throw .undefined

/-- Where local `k` is in the stack, counted from the top. -/
def place (k : Int) : M Nat := do
  let m ← get
  if c then check c (0 ≤ k) .noLocal
  check c (0 ≤ m.fp + k ∧ m.fp + k < m.stack.length) .noLocal
  return m.stack.length - 1 - (m.fp + k).toNat

def binary (f : Int → Int → Int) : M Unit := do
  let b ← pop c
  let a ← pop c
  push (f a b)

def divide (f : Int → Int → Int) : M Unit := do
  let b ← pop c
  let a ← pop c
  if b = 0 then trap .zero
  push (f a b)
end

/-! ## Instructions -/

inductive Op
  | halt | push | add | sub | mul | print | jmp | jz | dup | drop | swap | over | rot | lt | eq
  | load | store | call | ret | div | mod
  deriving DecidableEq, Repr

/-- The instructions in the order of their codes. -/
def Op.all : List Op :=
  [halt, push, add, sub, mul, print, jmp, jz, dup, drop, swap, over, rot, lt, eq, load, store, call,
    ret, div, mod]

def Op.ofCode (z : Int) : Option Op := if z < 0 then none else all[z.toNat]?

def Op.exec (code : Array Int) (c : Bool) : Op → M Unit
  | halt  => throw .halt
  | push  => do Grow.push (← operand code c)
  | add   => binary c fun a b => wrap (a + b)
  | sub   => binary c fun a b => wrap (a - b)
  | mul   => binary c fun a b => wrap (a * b)
  | print => do let a ← pop c; modify fun m => { m with out := a :: m.out }
  | jmp   => do let t ← address code c; modify fun m => { m with pc := t }
  | jz    => do
    let t ← address code c
    let a ← pop c
    if a = 0 then modify fun m => { m with pc := t }
  | dup   => do let a ← pop c; Grow.push a; Grow.push a
  | drop  => do let _ ← pop c
  | swap  => do let b ← pop c; let a ← pop c; Grow.push b; Grow.push a
  | over  => do let b ← pop c; let a ← pop c; Grow.push a; Grow.push b; Grow.push a
  | rot   => do
    let d ← pop c; let b ← pop c; let a ← pop c
    Grow.push b; Grow.push d; Grow.push a
  | lt    => binary c fun a b => bit (a < b)
  | eq    => binary c fun a b => bit (a = b)
  | load  => do
    let i ← place c (← operand code c)
    Grow.push ((← get).stack.getD i 0)
  | store => do
    let k ← operand code c
    let a ← pop c
    let i ← place c k
    modify fun m => { m with stack := m.stack.set i a }
  | call  => do
    let t ← address code c
    let n ← operand code c
    let m ← get
    if c then check c (n ≤ m.stack.length - m.fp) .args
    check c (0 ≤ n ∧ n ≤ m.stack.length) .args
    if m.frames.length ≥ limit then trap .frames
    set { m with frames := (m.pc, m.fp) :: m.frames, fp := m.stack.length - n.toNat, pc := t }
  | ret   => do
    match (← get).frames with
    | [] => if c then trap .noCall else throw .undefined
    | (r, f) :: fs =>
      let a ← pop c
      let m ← get
      if m.stack.length < m.fp then throw .undefined
      set { m with pc := r, fp := f, frames := fs, stack := m.stack.drop (m.stack.length - m.fp) }
      Grow.push a
  /- Rounded towards zero. -/
  | div   => divide c fun a b => wrap (a.tdiv b)
  | mod   => divide c fun a b => wrap (a - b * a.tdiv b)

/-! ## Running -/

/-- Reads an instruction and carries it out. Without checks, the end of the code is still found. -/
def cycle (code : Array Int) (c : Bool) : M Unit := do
  if (← get).pc = code.size then trap .runOff
  match Op.ofCode (← word code c .runOff) with
  | none => trap .unknown
  | some op => op.exec code c

inductive Status
  | running | halted | trapped (w : Why)
  deriving DecidableEq, Repr

structure State (code : Array Int) (checks : Bool) where
  mem    : Mem
  status : Status
  deriving DecidableEq

variable {code : Array Int} {c : Bool}

/-- The next state, if there is one. A trap leaves everything as it was before the instruction, so
`pc` is the address of the instruction that trapped. -/
def next (m : State code c) : Option (State code c) :=
  match m.status with
  | .running => match cycle code c m.mem with
    | .ok (_, m') => some ⟨m', .running⟩
    | .error .halt => some ⟨m.mem, .halted⟩
    | .error (.trap w) => some ⟨m.mem, .trapped w⟩
    | .error .undefined => none
  | _ => none

instance : Language (State code c) where
  Step m m'   := next m = some m'
  Final m     := m.status ≠ .running
  final_stops := by
    intro m m' h h'
    unfold next at h'
    split at h'
    · next h1 => exact h h1
    · cases h'
  det h h'    := Option.some.inj (h.symm.trans h')

/-- How a program begins. -/
def start (code : Array Int) (c : Bool) : State code c := ⟨{}, .running⟩

/-- Takes at most `k` steps. -/
def run : Nat → State code c → State code c
  | 0, m => m
  | k + 1, m => match next m with
    | some m' => run k m'
    | none => m

theorem run_reach : ∀ k (m : State code c), Reach m (run k m)
  | 0, _ => .refl
  | k + 1, m => by
    unfold run
    split
    · next h => exact .step h (run_reach k _)
    · exact .refl

/-! ## What an instruction does

`Ends R x m Q`: from `m`, `x` finishes with a value and a state for which `Q` holds, or stops in a
way that `R` allows. The lemmas say what this comes to for each building block, so `simp` can work
through a whole instruction. -/

def Ends (R : Stop → Prop) (x : M α) (m : Mem) (Q : α → Mem → Prop) : Prop :=
  match x m with
  | .ok (a, m') => Q a m'
  | .error s => R s

section
variable {R : Stop → Prop} {m : Mem}

@[simp] theorem ends_bind {x : M α} {f : α → M β} {Q} :
    Ends R (x >>= f) m Q ↔ Ends R x m fun a m' => Ends R (f a) m' Q := by
  simp only [Ends, bind, StateT.bind, Except.bind]
  cases x m <;> rfl

@[simp] theorem ends_map {x : M α} {f : α → β} {Q} :
    Ends R (f <$> x) m Q ↔ Ends R x m fun a m' => Q (f a) m' := by
  rw [map_eq_pure_bind]; exact ends_bind

@[simp] theorem ends_pure {a : α} {Q} : Ends R (pure a) m Q ↔ Q a m := .rfl
@[simp] theorem ends_get {Q} : Ends R get m Q ↔ Q m m := .rfl
@[simp] theorem ends_set {Q} : Ends R (set m') m Q ↔ Q ⟨⟩ m' := .rfl
@[simp] theorem ends_modify {Q} : Ends R (modify f) m Q ↔ Q ⟨⟩ (f m) := .rfl
@[simp] theorem ends_throw {Q : α → Mem → Prop} : Ends R (throw s) m Q ↔ R s := .rfl
@[simp] theorem ends_trap {Q : α → Mem → Prop} : Ends R (trap w) m Q ↔ R (.trap w) := .rfl

@[simp] theorem ends_ite [Decidable p] {x y : M α} {Q} :
    Ends R (if p then x else y) m Q ↔ (p → Ends R x m Q) ∧ (¬p → Ends R y m Q) := by
  split <;> simp_all

theorem Ends.mono {x : M α} {Q Q'} (h : Ends R x m Q) (hR : ∀ s, R s → R' s)
    (hQ : ∀ a m', Q a m' → Q' a m') : Ends R' x m Q' := by
  unfold Ends at *
  split <;> simp_all

/-! With the checks, every operation can be described without exceptions. -/

theorem ends_word {Q} : Ends R (word code true w) m Q ↔
    (∀ z, code[m.pc]? = some z → Q z { m with pc := m.pc + 1 }) ∧
    (code[m.pc]? = none → R (.trap w)) := by
  unfold word
  cases h : code[m.pc]? <;> simp [h]

theorem ends_address {Q} : Ends R (address code true) m Q ↔
    (∀ z, code[m.pc]? = some z →
      (0 ≤ z ∧ z.toNat < code.size → Q z.toNat { m with pc := m.pc + 1 }) ∧
      (¬(0 ≤ z ∧ z.toNat < code.size) → R (.trap .jump))) ∧
    (code[m.pc]? = none → R (.trap .operand)) := by
  simp only [address, operand, check, ends_bind, ends_word, ends_ite, ends_pure, ite_true, ends_trap]

theorem ends_push {Q} : Ends R (push v) m Q ↔
    (m.stack.length < limit → Q ⟨⟩ { m with stack := v :: m.stack }) ∧
    (limit ≤ m.stack.length → R (.trap .overflow)) := by
  simp only [push, ends_bind, ends_get, ends_ite, ends_trap, ends_set]
  by_cases h : limit ≤ m.stack.length <;> simp [h] <;> omega

theorem ends_pop {Q} : Ends R (pop true) m Q ↔
    (∀ v s, m.stack = v :: s → m.fp ≤ s.length → Q v { m with stack := s }) ∧
    (m.stack.length ≤ m.fp → R (.trap .underflow)) := by
  obtain ⟨pc, st, fp, fr, out⟩ := m
  cases st with
  | nil => simp [pop, check]
  | cons v s =>
    simp only [pop, check, ends_bind, ends_get, ends_ite, ends_trap, ends_pure, ends_set, ite_true,
      List.length_cons]
    by_cases h : fp ≤ s.length <;> simp [h, Nat.lt_succ_iff] <;> omega

theorem ends_place {Q} : Ends R (place true k) m Q ↔
    (0 ≤ k → m.fp + k < m.stack.length → Q (m.stack.length - 1 - (m.fp + k).toNat) m) ∧
    (¬(0 ≤ k ∧ m.fp + k < m.stack.length) → R (.trap .noLocal)) := by
  simp only [place, check, ends_bind, ends_get, ends_ite, ends_trap, ends_pure, ite_true]
  by_cases h1 : 0 ≤ k
  · have h0 : 0 ≤ (m.fp : Int) + k := by omega
    by_cases h2 : m.fp + k < m.stack.length <;> simp [h0, h1, h2]
  · simp [h1]
end

/-- With the checks, there is a next state until the machine has halted or trapped. -/
theorem next_total {m : State code true} (h : m.status = .running) : (next m).isSome := by
  have key : Ends (· ≠ .undefined) (cycle code true) m.mem fun _ _ => True := by
    simp only [cycle, ends_bind, ends_get, ends_ite, ends_trap, ends_word]
    refine ⟨by simp, fun _ => ⟨fun z _ => ?_, by simp⟩⟩
    cases Op.ofCode z with
    | none => simp
    | some op =>
      cases op <;> simp [Op.exec, binary, divide, operand, check, ends_word, ends_address, ends_push,
        ends_pop, ends_place]
      split
      · simp
      · simp only [ends_bind, ends_pop, ends_get, ends_ite, ends_throw, ends_set, ends_push]
        refine ⟨fun v s _ h => ⟨fun h' => ?_, fun _ => ⟨by simp, by simp⟩⟩, by simp⟩
        exact absurd h' (Nat.not_lt.mpr h)
  unfold next
  rw [h]
  unfold Ends at key
  dsimp only
  split <;> simp_all

/-! ## Every number has 32 bits -/

def Small (z : Int) : Prop := -2 ^ 31 ≤ z ∧ z < 2 ^ 31

theorem small_wrap : Small (wrap n) := wrap_range n

theorem small_bit : Small (bit b) := by cases b <;> simp [bit, Small]

/-- Everything on the stack and everything printed has 32 bits. -/
structure Fits (m : Mem) : Prop where
  stack : ∀ v ∈ m.stack, Small v
  out : ∀ v ∈ m.out, Small v

theorem small_getD {s : List Int} (h : ∀ v ∈ s, Small v) (i : Nat) : Small (s.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : s[i]? with
  | none => simp [Small]
  | some v => exact h v (List.mem_of_getElem? hi)

theorem small_set {s : List Int} (h : ∀ v ∈ s, Small v) (ha : Small a) : ∀ v ∈ s.set i a, Small v := by
  intro v hv
  rcases List.mem_or_eq_of_mem_set hv with hv | rfl
  · exact h v hv
  · exact ha

theorem cycle_fits {code : Array Int} (hc : ∀ z ∈ code, Small z) (h : Fits m) :
    Ends (fun _ => True) (cycle code true) m fun _ m' => Fits m' := by
  have hc {i z} (h : code[i]? = some z) : Small z := hc z (Array.mem_of_getElem? h)
  obtain ⟨pc, st, fp, fr, out⟩ := m
  simp only [cycle, ends_bind, ends_get, ends_ite, ends_trap, ends_word]
  refine ⟨by simp, fun _ => ⟨fun z _ => ?_, by simp⟩⟩
  cases Op.ofCode z with
  | none => trivial
  | some op =>
    cases op
    case ret =>
      simp only [Op.exec, ends_bind, ends_get]
      split
      · trivial
      · simp only [ends_bind, ends_get, ends_pop, ends_ite, ends_throw, ends_set, ends_push]
        refine ⟨fun v s hs _ => ⟨fun _ => trivial, fun _ => ⟨fun _ => ⟨?_, h.out⟩, fun _ => trivial⟩⟩,
          fun _ => trivial⟩
        cases hs
        have h := List.forall_mem_cons.mp h.stack
        exact List.forall_mem_cons.mpr ⟨h.1, fun v hv => h.2 v (List.mem_of_mem_drop hv)⟩
    all_goals
      simp only [Op.exec, binary, divide, operand, check, ends_bind, ends_word, ends_address, ends_push,
        ends_pop, ends_place, ends_get, ends_set, ends_ite, ends_trap, ends_throw, ends_pure, ends_modify]
      repeat' first | trivial | intro _ | apply And.intro
      all_goals subst_vars
      all_goals
        obtain ⟨h, h'⟩ := h
        dsimp only at h h'
        try simp only [List.forall_mem_cons] at h
        constructor <;> dsimp only
      all_goals first
        | assumption
        | exact List.forall_mem_cons.mpr ⟨small_getD h _, h⟩
        | exact List.forall_mem_cons.mpr ⟨hc ‹code[pc + 1]? = _›, h⟩
        | exact small_set h.2 h.1
        | (simp_all [small_wrap, small_bit]; done)

/-- If the words of the code have 32 bits, so has every number that the machine comes to. -/
theorem fits {code : Array Int} (hc : ∀ z ∈ code, Small z) {m : State code true}
    (r : Reach (start code true) m) : Fits m.mem := by
  refine r.keeps (I := fun m => Fits m.mem) ?_ ⟨nofun, nofun⟩
  intro a b hn h
  have key := cycle_fits hc h
  change next a = some b at hn
  unfold next at hn
  split at hn
  · split at hn <;> cases hn
    · next e => simpa only [Ends, e] using key
    · exact h
    · exact h
  · cases hn

end Proof.Grow
