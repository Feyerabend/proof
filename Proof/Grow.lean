import Proof.Language
import Std.Data.TreeMap.Lemmas

/-!
# The machine of *Growing a Machine*

A stack machine with 32-bit numbers, calls, output, memory, a heap and traps. This is version 4 of its
specification (`ch15-closures/SPEC.md` in the repository `grow`): instructions 0 to 31. Each operation
and instruction below follows the text of the specification, in the same order.

The machine comes in two versions. With `checks` it is the one in the specification. Without, it is
the one that runs verified programs: it leaves out the checks that a verifier makes beforehand. Where
that machine would read or write outside its stack, its code or its frames, the model has no next
step. `GrowVerifier.lean` shows that it never comes to that.

The specification leaves it to each machine how much room the heap has. Here `room` is the answer to
whether there is room for a block, and what is proved holds for every `room`. Blocks that cannot be
reached stay in the model, since no program can tell.

* `next_total`: with the checks, the machine always has a next step until it halts or traps.
* `fits`: every number has 32 bits, and every reference is to a block that exists.

What a program prints is part of the state, the latest first. Loading files, the text of the messages
and tracing are in `grow-check/`.
-/

namespace Proof.Grow
open Std

/-! ## Values -/

inductive Value
  | num (n : Int)
  /-- A reference to the block with this number. -/
  | ref (r : Nat)
  deriving DecidableEq, Repr, Inhabited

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

/-- An operation on the 32 bits of two numbers. -/
def bits (f : BitVec 32 → BitVec 32 → BitVec 32) (a b : Int) : Int :=
  (f (.ofInt 32 a) (.ofInt 32 b)).toInt

/-! ## The state -/

/-- The most values on the stack, and the most frames. -/
def limit : Nat := 256

/-- The number of values in memory. -/
def memorySize : Nat := 4096

/-- What `print` and `emit` write. -/
inductive Out
  | number (n : Int)
  | byte (b : UInt8)
  deriving DecidableEq, Repr

structure Mem where
  /-- The address of the next instruction. -/
  pc     : Nat := 0
  /-- The top comes first. -/
  stack  : List Value := []
  /-- The position in the stack, from the bottom, where the locals of the current call begin. -/
  fp     : Nat := 0
  /-- Return addresses and saved `fp`, the latest call first. -/
  frames : List (Nat × Nat) := []
  /-- What has been printed, the latest first. -/
  out    : List Out := []
  /-- The values that have been stored. The others are 0. -/
  memory : TreeMap Nat Value := {}
  /-- The blocks by number. -/
  heap   : TreeMap Nat (Array Value) := {}
  /-- How many blocks have been made. The first has number 1. -/
  made   : Nat := 0

inductive Why
  | runOff | unknown | operand | jump | overflow | underflow | noLocal | args | frames | noCall | zero
  | notNumber | notReference | noAddress | notCharacter | badSize | noRoom | bounds
  /- These are only for coroutines and threads. -/
  | notCoroutine | notReady | nested | noCoroutine | badSlice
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

def push (v : Value) : M Unit := do
  let m ← get
  if m.stack.length ≥ limit then trap .overflow
  set { m with stack := v :: m.stack }

/-- Without checks, this takes from the values of the caller when the call has none left. -/
def pop : M Value := do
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

/-- The number in a value that has to be one. This is checked for verified programs too. -/
def number : Value → M Int
  | .num n => return n
  | .ref _ => trap .notNumber

/-- The block that a value has to refer to, with its number. -/
def block : Value → M (Nat × Array Value)
  | .num _ => trap .notReference
  | .ref r => do match (← get).heap[r]? with
    | some b => return (r, b)
    | none => throw .undefined

/-- Where field `i` of a block with `n` fields is. -/
def field (n : Nat) (i : Int) : M Nat := do
  if ¬(0 ≤ i ∧ i < n) then trap .bounds
  return i.toNat

/-- A number that is an address in memory. -/
def location (a : Int) : M Nat := do
  if ¬(0 ≤ a ∧ a < memorySize) then trap .noAddress
  return a.toNat

def binary (f : Int → Int → Int) : M Unit := do
  let b ← pop c
  let a ← pop c
  let a ← number a
  let b ← number b
  push (.num (f a b))

def divide (f : Int → Int → Int) : M Unit := do
  let b ← pop c
  let a ← pop c
  let a ← number a
  let b ← number b
  if b = 0 then trap .zero
  push (.num (f a b))

/-- What `call` and `calli` do when they know the address. -/
def enter (t : Nat) (n : Int) : M Unit := do
  let m ← get
  if c then check c (n ≤ m.stack.length - m.fp) .args
  check c (0 ≤ n ∧ n ≤ m.stack.length) .args
  if m.frames.length ≥ limit then trap .frames
  set { m with frames := (m.pc, m.fp) :: m.frames, fp := m.stack.length - n.toNat, pc := t }
end

/-! ## Instructions -/

inductive Op
  | halt | push | add | sub | mul | print | jmp | jz | dup | drop | swap | over | rot | lt | eq
  | load | store | call | ret | div | mod
  | and | or | xor | loadm | storem | emit | new | getf | setf | len | calli
  deriving DecidableEq, Repr

/-- The instructions in the order of their codes. -/
def Op.all : List Op :=
  [halt, push, add, sub, mul, print, jmp, jz, dup, drop, swap, over, rot, lt, eq, load, store, call,
    ret, div, mod, and, or, xor, loadm, storem, emit, new, getf, setf, len, calli]

def Op.ofCode (z : Int) : Option Op := if z < 0 then none else all[z.toNat]?

def Op.exec (code : Array Int) (room : Mem → Nat → Bool) (c : Bool) : Op → M Unit
  | halt  => throw .halt
  | push  => do Grow.push (.num (← operand code c))
  | add   => binary c fun a b => wrap (a + b)
  | sub   => binary c fun a b => wrap (a - b)
  | mul   => binary c fun a b => wrap (a * b)
  | print => do
    let a ← number (← pop c)
    modify fun m => { m with out := .number a :: m.out }
  | jmp   => do let t ← address code c; modify fun m => { m with pc := t }
  | jz    => do
    let t ← address code c
    let a ← pop c
    if a = .num 0 then modify fun m => { m with pc := t }
  | dup   => do let a ← pop c; Grow.push a; Grow.push a
  | drop  => do let _ ← pop c
  | swap  => do let b ← pop c; let a ← pop c; Grow.push b; Grow.push a
  | over  => do let b ← pop c; let a ← pop c; Grow.push a; Grow.push b; Grow.push a
  | rot   => do
    let d ← pop c; let b ← pop c; let a ← pop c
    Grow.push b; Grow.push d; Grow.push a
  | lt    => binary c fun a b => bit (a < b)
  | eq    => do let b ← pop c; let a ← pop c; Grow.push (.num (bit (a = b)))
  | load  => do
    let i ← place c (← operand code c)
    Grow.push ((← get).stack.getD i (.num 0))
  | store => do
    let k ← operand code c
    let a ← pop c
    let i ← place c k
    modify fun m => { m with stack := m.stack.set i a }
  | call  => do
    let t ← address code c
    let n ← operand code c
    enter c t n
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
  | and   => binary c (bits (· &&& ·))
  | or    => binary c (bits (· ||| ·))
  | xor   => binary c (bits (· ^^^ ·))
  | loadm => do
    let a ← location (← number (← pop c))
    Grow.push ((← get).memory.getD a (.num 0))
  | storem => do
    let v ← pop c
    let a ← location (← number (← pop c))
    modify fun m => { m with memory := m.memory.insert a v }
  | emit  => do
    let a ← number (← pop c)
    if ¬(0 ≤ a ∧ a ≤ 255) then trap .notCharacter
    modify fun m => { m with out := .byte (.ofNat a.toNat) :: m.out }
  | new   => do
    let n ← number (← pop c)
    if n < 0 then trap .badSize
    let m ← get
    if ¬room m n.toNat then trap .noRoom
    set { m with heap := m.heap.insert (m.made + 1) (.replicate n.toNat (.num 0)), made := m.made + 1 }
    Grow.push (.ref (m.made + 1))
  | getf  => do
    let i ← pop c
    let (_, b) ← block (← pop c)
    let i ← field b.size (← number i)
    Grow.push (b.getD i (.num 0))
  | setf  => do
    let v ← pop c
    let i ← pop c
    let (r, b) ← block (← pop c)
    let i ← field b.size (← number i)
    modify fun m => { m with heap := m.heap.insert r (b.setIfInBounds i v) }
  | len   => do
    let (_, b) ← block (← pop c)
    Grow.push (.num b.size)
  /- The verifier knows nothing of the address, so it is always checked. -/
  | calli => do
    let n ← operand code c
    let t ← number (← pop c)
    if ¬(0 ≤ t ∧ t.toNat < code.size) then trap .jump
    enter true t.toNat n

/-! ## Running -/

/-- Reads an instruction and carries it out. Without checks, the end of the code is still found. -/
def cycle (code : Array Int) (room : Mem → Nat → Bool) (c : Bool) : M Unit := do
  if (← get).pc = code.size then trap .runOff
  match Op.ofCode (← word code c .runOff) with
  | none => trap .unknown
  | some op => op.exec code room c

inductive Status
  | running | halted | trapped (w : Why)
  deriving DecidableEq, Repr

structure State (code : Array Int) (room : Mem → Nat → Bool) (checks : Bool) where
  mem    : Mem
  status : Status

variable {code : Array Int} {room : Mem → Nat → Bool} {c : Bool}

/-- The next state, if there is one. A trap leaves everything as it was before the instruction, so
`pc` is the address of the instruction that trapped. -/
def next (m : State code room c) : Option (State code room c) :=
  match m.status with
  | .running => match cycle code room c m.mem with
    | .ok (_, m') => some ⟨m', .running⟩
    | .error .halt => some ⟨m.mem, .halted⟩
    | .error (.trap w) => some ⟨m.mem, .trapped w⟩
    | .error .undefined => none
  | _ => none

instance : Language (State code room c) where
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
def start (code : Array Int) (room : Mem → Nat → Bool) (c : Bool) : State code room c := ⟨{}, .running⟩

/-- Takes at most `k` steps. -/
def run : Nat → State code room c → State code room c
  | 0, m => m
  | k + 1, m => match next m with
    | some m' => run k m'
    | none => m

theorem run_reach : ∀ k (m : State code room c), Reach m (run k m)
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

theorem ends_number {Q} : Ends R (number v) m Q ↔
    (∀ n, v = .num n → Q n m) ∧ (∀ r, v = .ref r → R (.trap .notNumber)) := by
  cases v <;> simp [number]

theorem ends_block {Q} : Ends R (block v) m Q ↔
    (∀ r b, v = .ref r → m.heap[r]? = some b → Q (r, b) m) ∧
    (∀ r, v = .ref r → m.heap[r]? = none → R .undefined) ∧
    (∀ n, v = .num n → R (.trap .notReference)) := by
  cases v with
  | num => simp [block]
  | ref r =>
    simp only [block, ends_bind, ends_get]
    constructor
    · intro h'
      refine ⟨fun r' b e h => ?_, fun r' e h => ?_, nofun⟩ <;> cases e <;> simpa [h] using h'
    · rintro ⟨h1, h2, -⟩
      cases h : m.heap[r]? with
      | some b => simpa using h1 r b rfl h
      | none => simpa using h2 r rfl h
end

/-! ## What always holds

Every number on the stack, in memory, in a block or in what has been printed has the property `S`, if
the words of the code have it and 32 bits are enough for it. Every reference is to a block that
exists. -/

def Small (z : Int) : Prop := -2 ^ 31 ≤ z ∧ z < 2 ^ 31

theorem small_wrap : Small (wrap n) := wrap_range n

theorem small_bit : Small (bit b) := by cases b <;> simp [bit, Small]

theorem small_bits : Small (bits f a b) := ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩

def Value.Ok (S : Int → Prop) (heap : TreeMap Nat (Array Value)) : Value → Prop
  | .num n => S n
  | .ref r => r ∈ heap

def Out.Ok (S : Int → Prop) : Out → Prop
  | .number n => S n
  | .byte _ => True

structure Fits (S : Int → Prop) (m : Mem) : Prop where
  stack  : ∀ v ∈ m.stack, v.Ok S m.heap
  out    : ∀ x ∈ m.out, x.Ok S
  memory : ∀ (a : Nat) (v : Value), m.memory[a]? = some v → v.Ok S m.heap
  heap   : ∀ (r : Nat) (b : Array Value), m.heap[r]? = some b → S b.size ∧ ∀ v ∈ b, v.Ok S m.heap
  made   : ∀ r ∈ m.heap, r ≤ m.made

section
variable {S : Int → Prop} {heap : TreeMap Nat (Array Value)}

theorem Value.Ok.insert {v : Value} (h : v.Ok S heap) : v.Ok S (heap.insert r b) := by
  cases v with
  | num => exact h
  | ref => exact TreeMap.mem_insert.mpr (.inr h)

theorem ok_getD {s : List Value} (h0 : S 0) (h : ∀ v ∈ s, v.Ok S heap) (i : Nat) :
    (s.getD i (.num 0)).Ok S heap := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : s[i]? with
  | none => exact h0
  | some v => exact h v (List.mem_of_getElem? hi)

theorem ok_field {b : Array Value} (h0 : S 0) (h : ∀ v ∈ b, v.Ok S heap) (i : Nat) :
    (b.getD i (.num 0)).Ok S heap := by
  rw [Array.getD_eq_getD_getElem?]
  cases hi : b[i]? with
  | none => exact h0
  | some v => exact h v (Array.mem_of_getElem? hi)

theorem ok_memory {t : TreeMap Nat Value} (h0 : S 0)
    (h : ∀ (a : Nat) (v : Value), t[a]? = some v → v.Ok S heap) (a : Nat) : (t.getD a (.num 0)).Ok S heap := by
  rw [TreeMap.getD_eq_getD_getElem?]
  cases hi : t[a]? with
  | none => exact h0
  | some v => exact h a v hi

theorem ok_set {s : List Value} (h : ∀ v ∈ s, v.Ok S heap) (ha : a.Ok S heap) :
    ∀ v ∈ s.set i a, v.Ok S heap := by
  intro v hv
  rcases List.mem_or_eq_of_mem_set hv with hv | rfl
  · exact h v hv
  · exact ha

theorem ok_block (h : (Value.ref r).Ok S heap) : heap[r]? ≠ none := by
  simpa using TreeMap.isSome_getElem?_iff_mem.mpr h

/-- A value is stored in memory. -/
theorem Fits.store {m : Mem} (h : Fits S m) (hv : v.Ok S m.heap) :
    Fits S { m with memory := m.memory.insert a v } := by
  refine ⟨h.stack, h.out, fun a' v' h' => ?_, h.heap, h.made⟩
  rw [TreeMap.getElem?_insert] at h'
  split at h'
  · cases h'; exact hv
  · exact h.memory a' v' h'

/-- A block is made, or changed. -/
theorem Fits.write {m : Mem} {r k : Nat} (h : Fits S m) (hs : S b.size) (hb : ∀ v ∈ b, v.Ok S m.heap)
    (hr : r ≤ k) (hm : m.made ≤ k) :
    Fits S { m with heap := m.heap.insert r b, made := k } := by
  refine ⟨fun v hv => (h.stack v hv).insert, h.out, fun a v h' => (h.memory a v h').insert,
    fun r' b' h' => ?_, fun r' h' => ?_⟩
  · rw [TreeMap.getElem?_insert] at h'
    split at h'
    · cases h'; exact ⟨hs, fun v hv => (hb v hv).insert⟩
    · exact ⟨(h.heap r' b' h').1, fun v hv => ((h.heap r' b' h').2 v hv).insert⟩
  · rcases TreeMap.mem_insert.mp h' with e | h'
    · have : r = r' := by simpa using e
      exact this ▸ hr
    · exact Nat.le_trans (h.made r' h') hm

theorem cycle_fits (hc : ∀ z ∈ code, S z) (hS : ∀ z, Small z → S z) (h : Fits S m) :
    Ends (· ≠ .undefined) (cycle code room true) m fun _ m' => Fits S m' := by
  have hc {i z} (h : code[i]? = some z) : S z := hc z (Array.mem_of_getElem? h)
  have h0 : S 0 := hS 0 (by simp [Small])
  obtain ⟨pc, st, fp, fr, out, mem, heap, made⟩ := m
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  have on {p s} (h : ∀ v ∈ s, v.Ok S heap) : Fits S ⟨p, s, fp, fr, out, mem, heap, made⟩ :=
    ⟨h, h2, h3, h4, h5⟩
  simp only [cycle, ends_bind, ends_get, ends_ite, ends_trap, ends_word]
  refine ⟨by simp, fun _ => ⟨fun z _ => ?_, by simp⟩⟩
  cases Op.ofCode z with
  | none => simp
  | some op =>
    cases op
    case ret =>
      simp only [Op.exec, ends_bind, ends_get]
      split
      · simp
      · simp only [ends_bind, ends_get, ends_pop, ends_ite, ends_throw, ends_set, ends_push]
        refine ⟨fun v s hs hf => ⟨fun h => absurd h (Nat.not_lt.mpr hf),
          fun _ => ⟨fun _ => ⟨?_, h2, h3, h4, h5⟩, by simp⟩⟩, by simp⟩
        cases hs
        have h := List.forall_mem_cons.mp h1
        exact List.forall_mem_cons.mpr ⟨h.1, fun v hv => h.2 v (List.mem_of_mem_drop hv)⟩
    all_goals
      simp only [Op.exec, binary, divide, enter, operand, field, location, check, ends_bind, ends_word,
        ends_address, ends_push, ends_pop, ends_place, ends_number, ends_block, ends_get, ends_set,
        ends_ite, ends_trap, ends_throw, ends_pure, ends_modify, ite_true]
      repeat' first | (simp; done) | intro _ | apply And.intro
      all_goals subst_vars
      all_goals try simp only [List.forall_mem_cons] at h1
      all_goals try
        constructor <;> dsimp only <;> try simp only [List.forall_mem_cons]
        all_goals (repeat' apply And.intro) <;> first
          | assumption
          | exact h1.1
          | exact h1.2
          | exact h1.2.1
          | exact h1.2.2
          | exact h1.2.2.1
          | exact h1.2.2.2
          | exact hS _ small_wrap
          | exact hS _ small_bit
          | exact hS _ small_bits
          | exact hc ‹code[pc + 1]? = _›
          | exact ok_getD h0 h1 _
          | exact ok_memory h0 h3 _
          | exact ok_set h1.2 h1.1
          | exact (h4 _ _ ‹_›).1
          | exact ok_field h0 (h4 _ _ ‹_›).2 _
          | trivial
    all_goals try first
      | exact ok_block h1.1 ‹_›
      | exact ok_block h1.2.1 ‹_›
      | exact ok_block h1.2.2.1 ‹_›
    /- What is left are `storem`, `new` and `setf`. -/
    · exact Fits.store (on h1.2.2) h1.1
    · next n _ _ _ =>
      have h := Fits.write (r := made + 1) (k := made + 1) (b := .replicate n.toNat (.num 0))
        (on (p := pc + 1) h1.2) (by simpa [Value.Ok, Int.toNat_of_nonneg (Int.not_lt.mp ‹_›)] using h1.1)
        (fun v hv => by rw [(Array.mem_replicate.mp hv).2]; exact h0) (Nat.le_refl _) (Nat.le_succ _)
      refine ⟨List.forall_mem_cons.mpr ⟨?_, h.stack⟩, h.out, h.memory, h.heap, h.made⟩
      exact TreeMap.mem_insert_self
    · have hb := h4 _ _ ‹_›
      refine Fits.write (on h1.2.2.2) (by simpa using hb.1) (fun v hv => ?_) (h5 _ h1.2.2.1)
        (Nat.le_refl _)
      rcases Array.mem_or_eq_of_mem_setIfInBounds hv with hv | rfl
      · exact hb.2 v hv
      · exact h1.1

end

theorem next_fits {S : Int → Prop} (hc : ∀ z ∈ code, S z) (hS : ∀ z, Small z → S z)
    {m m' : State code room true} (h : Fits S m.mem) (hn : next m = some m') : Fits S m'.mem := by
  have key := cycle_fits (room := room) hc hS h
  unfold next at hn
  split at hn
  · split at hn <;> cases hn
    · next e => simpa only [Ends, e] using key
    · exact h
    · exact h
  · cases hn

theorem start_fits : Fits S (start code room c).mem :=
  ⟨nofun, nofun, by simp [start], by simp [start], by simp [start]⟩

/-- If the words of the code have 32 bits, so has every number that the machine comes to. -/
theorem fits (hc : ∀ z ∈ code, Small z) {m : State code room true} (r : Reach (start code room true) m) :
    Fits Small m.mem :=
  r.keeps (I := fun m => Fits Small m.mem) (fun hn h => next_fits hc (fun _ => id) h hn) start_fits

/-- With the checks, there is a next state until the machine has halted or trapped, if every reference
is to a block. -/
theorem next_of {m : State code room true} (hf : Fits (fun _ => True) m.mem) (h : m.status = .running) :
    (next m).isSome := by
  have key := cycle_fits (code := code) (room := room) (fun _ _ => trivial) (fun _ _ => trivial) hf
  unfold next
  rw [h]
  unfold Ends at key
  dsimp only
  split <;> simp_all

theorem next_total {m : State code room true} (r : Reach (start code room true) m) (h : m.status = .running) :
    (next m).isSome :=
  next_of (r.keeps (I := fun m => Fits (fun _ => True) m.mem)
    (fun hn h => next_fits (fun _ _ => trivial) (fun _ _ => trivial) h hn) start_fits) h

end Proof.Grow
