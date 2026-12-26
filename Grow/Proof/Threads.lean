import Grow.Proof.Verifier

/-! # Coroutines and threads in *Growing a Machine*

Version 5 of the machine: the instructions 32 to 37 of chapters 16 and 17, on top of the model in
`Machine.lean`, which is left as it is. The program is only run with checks.

A coroutine is a block with five fields on the heap: its state, where it goes on from, the block where
its stack and frames are saved, its `fp`, and how many of the saved values are stack. A program can
read and change these fields, like any others. The coroutines that are running form a chain, with a
link for each that says what to go back to.

With a time slice of `n`, a coroutine is stopped when it has carried out `n` instructions. -/

namespace Proof.Grow.Threads

open Std

/-! ## Coroutines -/

/-- What to go back to when a coroutine yields, ends or is stopped. -/
structure Link where
  /-- The number of the coroutine's block. -/
  co     : Nat
  /-- How many values the stack had, without the coroutine's. -/
  stack  : Nat
  frames : Nat
  fp     : Nat
  pc     : Nat
  deriving DecidableEq, Repr

structure Control where
  /-- The coroutines that are running. Each has been resumed by the one after it. -/
  chain : List Link := []
  /-- How many instructions a coroutine may carry out in a turn. 0 is no limit. -/
  slice : Nat := 0
  /-- How many are left of this turn. -/
  left  : Nat := 0
  deriving DecidableEq, Repr

/-- The number of links in the longest chain. -/
def nesting : Nat := 64

/-- The first `n` values of a stack, counted from the bottom. -/
def bottom (n : Nat) (l : List α) : List α := l.drop (l.length - n)

/-- The others. -/
def top (n : Nat) (l : List α) : List α := l.take (l.length - n)

/-- The locals of each call begin at `base` or above, and not above those of the call it has made. -/
def nested (base : Nat) : Nat → List (Nat × Nat) → Bool
  | fp, [] => base ≤ fp
  | fp, (_, f) :: fs => f ≤ fp && nested base f fs

/-- What a coroutine has of the stack and the frames. Positions are counted from the bottom of its
own part. -/
structure Part where
  values : List Value
  fp     : Nat
  frames : List (Nat × Nat)
  pc     : Nat
  deriving DecidableEq

/-- An address from a field, which can hold any number. The negative ones become addresses far
beyond the code. `wrap` gives the number back. -/
def fromField (z : Int) : Nat := (z % 2 ^ 32).toNat

/-- The part of the coroutine that is running. -/
def Part.of (l : Link) (m : Mem) : Part where
  values := top l.stack m.stack
  fp     := m.fp - l.stack
  frames := (top l.frames m.frames).map fun (r, f) => (r, f - l.stack)
  pc     := m.pc

/-- The part put on top of what is there. -/
def Part.on (p : Part) (m : Mem) : Mem :=
  { m with
    stack  := p.values ++ m.stack
    fp     := m.stack.length + p.fp
    frames := p.frames.map (fun (r, f) => (r, m.stack.length + f)) ++ m.frames
    pc     := p.pc }

def writeFrames : List (Nat × Nat) → List Value
  | [] => []
  | (r, f) :: fs => .num (wrap r) :: .num f :: writeFrames fs

def readFrames : List Value → Option (List (Nat × Nat))
  | [] => some []
  | .num r :: .num f :: vs => if 0 ≤ f then ((fromField r, f.toNat) :: ·) <$> readFrames vs else none
  | _ => none

/-- The block that a part is saved in: the values, and then two places for each frame. What is lowest
in the stack comes first. -/
def Part.saved (p : Part) : Array Value := (p.values.reverse ++ writeFrames p.frames.reverse).toArray

/-- The five fields of a coroutine whose part is saved in block `s`. -/
def Part.fields (p : Part) (state : Int) (s : Nat) : Array Value :=
  #[.num state, .num (wrap p.pc), .ref s, .num p.fp, .num p.values.length]

/-- The part in a saved block, if it can be one. -/
def Part.read (b : List Value) (fp n : Int) (pc : Nat) : Option Part :=
  if 0 ≤ n ∧ n ≤ b.length ∧ 0 ≤ fp ∧ fp ≤ n then
    match readFrames (b.drop n.toNat) with
    | some fs =>
      if nested 0 fp.toNat fs.reverse then some ⟨(b.take n.toNat).reverse, fp.toNat, fs.reverse, pc⟩ else none
    | none => none
  else none

/-- What a coroutine with these fields goes on with, unless they have been changed so that it cannot. -/
def part (heap : TreeMap Nat (Array Value)) : List Value → Option Part
  | [.num 0, .num pc, _, _, _] => some ⟨[], 0, [], fromField pc⟩
  | [_, .num pc, .ref s, .num fp, .num n] => match heap[s]? with
    | some b => Part.read b.toList fp n (fromField pc)
    | none => none
  | _ => none

/-! ## Instructions -/

inductive Op
  | coro | resume | yield | costate | slice | tas
  deriving DecidableEq, Repr

/-- The instructions in the order of their codes, which begin at 32. -/
def Op.all : List Op := [coro, resume, yield, costate, slice, tas]

def Op.ofCode (z : Int) : Option Op := if z < 32 then none else all[z.toNat - 32]?

/-- The block of the coroutine that a value refers to, with its number. -/
def coroutine (v : Value) : M (Nat × Array Value) := do
  let (r, b) ← block v
  if b.size ≠ 5 then trap .notCoroutine
  return (r, b)

/-- Goes back to what the link says, with the value `v`. -/
def back (l : Link) (v : Value) : M Unit := do
  modify fun m => { m with stack := bottom l.stack m.stack, frames := bottom l.frames m.frames, fp := l.fp, pc := l.pc }
  push v

/-- Nothing is known about a coroutine that has taken from the part of the stack that is not its own. -/
def own (l : Link) : M Unit := do
  let m ← get
  if ¬(l.stack ≤ m.stack.length ∧ m.fp ≤ m.stack.length ∧
      l.frames ≤ m.frames.length ∧
      nested l.stack m.fp (top l.frames m.frames)) then
    throw .undefined

/-- Saves the coroutine's part and goes back. The state of the machine that `room` is asked about
is `before`. -/
def leave (room : Mem → Nat → Bool) (l : Link) (state : Int) (before : Mem) (v : Value) : M Unit := do
  own l
  let m ← get
  let p := Part.of l m
  if ¬room before p.saved.size then trap .noRoom
  set { m with
    heap := (m.heap.insert (m.made + 1) p.saved).insert l.co (p.fields state (m.made + 1))
    made := m.made + 1 }
  back l v

/-- What `resume` changes in the coroutine's block. -/
def running (b : Array Value) : Array Value :=
  (if b.getD 0 (.num 0) = .num 0 then b else b.setIfInBounds 2 (.num 0)).setIfInBounds 0 (.num 2)

def resume (k : Control) : M Control := do
  let a ← pop true
  let (r, b) ← coroutine (← pop true)
  let state := b.getD 0 (.num 0)
  if ¬(state = .num 0 ∨ state = .num 1 ∨ state = .num 4) then trap .notReady
  if k.chain.length ≥ nesting then trap .nested
  let m ← get
  match part m.heap b.toList with
  | none => trap .notCoroutine
  | some p =>
    if m.stack.length + p.values.length ≥ limit then trap .overflow
    if m.frames.length + p.frames.length > limit then trap .frames
    set { p.on m with heap := m.heap.insert r (running b) }
    /- One that was stopped does not wait for a value. -/
    if state ≠ .num 4 then push a
    return { k with chain := ⟨r, m.stack.length, m.frames.length, m.fp, m.pc⟩ :: k.chain, left := k.slice + 1 }

/-- `room` is told which blocks the links refer to. -/
def Op.exec (code : Array Int) (room : List Nat → Mem → Nat → Bool) (k : Control) : Op → M Control
  | coro    => do
    let t ← address code true
    let m ← get
    if ¬room (k.chain.map Link.co) m 5 then trap .noRoom
    set { m with
      heap := m.heap.insert (m.made + 1) #[.num 0, .num t, .num 0, .num 0, .num 0], made := m.made + 1 }
    push (.ref (m.made + 1))
    return k
  | resume  => Threads.resume k
  | yield   => do
    match k.chain with
    | [] => trap .noCoroutine
    | l :: ls =>
      let m ← get
      let v ← pop true
      leave (room (k.chain.map Link.co)) l 1 m v
      return { k with chain := ls }
  | costate => do
    let (_, b) ← coroutine (← pop true)
    push (b.getD 0 (.num 0))
    return k
  | slice   => do
    let n ← number (← pop true)
    if n < 0 then trap .badSlice
    return { k with slice := n.toNat, left := n.toNat + 1 }
  | tas     => do
    let a ← location (← number (← pop true))
    push ((← get).memory.getD a (.num 0))
    modify fun m => { m with memory := m.memory.insert a (.num 1) }
    return k

/-- The last `ret` of a coroutine. -/
def finish (l : Link) : M Unit := do
  let v ← pop true
  own l
  let (r, b) ← block (.ref l.co)
  modify fun m => { m with heap := m.heap.insert r (b.setIfInBounds 0 (.num 3)) }
  back l v

/-! ## Running -/

variable (code : Array Int) (room : List Nat → Mem → Nat → Bool)

/-- The coroutine that is running has come to its last `ret`. -/
def Ending (l : Link) (m : Mem) : Prop := code[m.pc]? = some 18 ∧ m.frames.length = l.frames

instance : Decidable (Ending code l m) := inferInstanceAs (Decidable (_ ∧ _))

/-- Reads an instruction and carries it out. -/
def instruction (k : Control) : M Control := do
  let m ← get
  match code[m.pc]?.bind Op.ofCode with
  | some op => do
    set { m with pc := m.pc + 1 }
    op.exec code room k
  | none => match k.chain with
    | [] => do
      cycle code (room []) true
      return k
    | l :: ls =>
      if Ending code l m then do
        finish l
        return { k with chain := ls }
      else do
        cycle code (room (k.chain.map Link.co)) true
        return k

/-- An instruction counts if a coroutine is running after it. -/
def Control.count (k : Control) : Control :=
  if 0 < k.slice ∧ k.chain ≠ [] then { k with left := k.left - 1 } else k

/-- The coroutine that is running has used up its turn. -/
def Control.Due (k : Control) : Prop := 0 < k.slice ∧ k.chain ≠ [] ∧ k.left = 0

instance (k : Control) : Decidable k.Due := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Stops the coroutine that is running. -/
def stop (k : Control) : M Control := do
  match k.chain with
  | [] => return k
  | l :: ls =>
    leave (room (k.chain.map Link.co)) l 4 (← get) (.num 0)
    return { k with chain := ls, left := k.slice }

/-- Either an instruction, or the end of a turn. -/
def tick (k : Control) : M Control :=
  if k.Due then stop room k else Control.count <$> instruction code room k

structure State (code : Array Int) (room : List Nat → Mem → Nat → Bool) where
  mem     : Mem := {}
  control : Control := {}
  /-- The address of the latest instruction. -/
  last    : Nat := 0
  status  : Status := .running

variable {code : Array Int} {room : List Nat → Mem → Nat → Bool}

/-- The next state, if there is one. A trap leaves everything as it was before, but for `last`. -/
def next (t : State code room) : Option (State code room) :=
  match t.status with
  | .running =>
    let last := if t.control.Due then t.last else t.mem.pc
    match tick code room t.control t.mem with
    | .ok (k, m) => some ⟨m, k, last, .running⟩
    | .error .halt => some ⟨t.mem, t.control, last, .halted⟩
    | .error (.trap w) => some ⟨t.mem, t.control, last, .trapped w⟩
    | .error .undefined => none
  | _ => none

instance : Language (State code room) where
  Step t t'   := next t = some t'
  Final t     := t.status ≠ .running
  final_stops := by
    intro t t' h h'
    unfold next at h'
    split at h'
    · next h1 => exact h h1
    · cases h'
  det h h'    := Option.some.inj (h.symm.trans h')

/-- How a program begins. -/
def start (code : Array Int) (room : List Nat → Mem → Nat → Bool) : State code room := {}

/-- Takes at most `k` steps. -/
def run : Nat → State code room → State code room
  | 0, t => t
  | k + 1, t => match next t with
    | some t' => run k t'
    | none => t

theorem run_reach : ∀ k (t : State code room), Reach t (run k t)
  | 0, _ => .refl
  | k + 1, t => by
    unfold run
    split
    · next h => exact .step h (run_reach k _)
    · exact .refl

/-! ## The part of the stack that is not the coroutine's -/

theorem bottom_append {a b : List α} : bottom b.length (a ++ b) = b := by simp [bottom]

theorem top_append {a b : List α} : top b.length (a ++ b) = a := by simp [top]

theorem bottom_length {l : List α} (h : n ≤ l.length) : (bottom n l).length = n := by
  simp [bottom]; omega

theorem top_length {l : List α} : (top n l).length = l.length - n := by simp [top]

theorem top_bottom (l : List α) : top n l ++ bottom n l = l := List.take_append_drop _ _

theorem bottom_mem {l : List α} (h : a ∈ bottom n l) : a ∈ l := List.mem_of_mem_drop h

theorem top_mem {l : List α} (h : a ∈ top n l) : a ∈ l := List.mem_of_mem_take h

/-- `f` holds the frames of the callers of the coroutine, whose own come before them, in order. -/
inductive Order (base : Nat) (F : List (Nat × Nat)) : Nat → List (Nat × Nat) → Prop
  | here : base ≤ fp → Order base F fp F
  | call : f ≤ fp → Order base F f fs → Order base F fp ((r, f) :: fs)

theorem Order.base_le (h : Order b F fp fr) : b ≤ fp := by
  induction h with
  | here h => exact h
  | call h _ ih => omega

theorem Order.up (h : Order b F fp fr) (h' : fp ≤ fp') : Order b F fp' fr := by
  cases h with
  | here h => exact .here (by omega)
  | call h h2 => exact .call (by omega) h2

theorem Order.own (h : Order b F fp fr) : ∃ own, fr = own ++ F ∧ nested b fp own := by
  induction h with
  | here h => exact ⟨[], rfl, by simpa [nested] using h⟩
  | @call f _ _ r h _ ih =>
    obtain ⟨own, rfl, h'⟩ := ih
    exact ⟨(r, f) :: own, rfl, by simp [nested, h, h']⟩

theorem order_own : ∀ {fp own}, nested b fp own → Order b F fp (own ++ F)
  | _, [], h => .here (by simpa [nested] using h)
  | _, (r, f) :: own, h => by
    simp only [nested, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .call h.1 (order_own h.2)

theorem Order.length (h : Order b F fp fr) : F.length ≤ fr.length := by
  obtain ⟨own, rfl, _⟩ := h.own; simp

theorem Order.bottom (h : Order b F fp fr) : bottom F.length fr = F := by
  obtain ⟨own, rfl, _⟩ := h.own; exact bottom_append

theorem Order.top (h : Order b F fp fr) : nested b fp (top F.length fr) := by
  obtain ⟨own, rfl, h⟩ := h.own; rwa [top_append]

theorem suffix_tail {v : Value} (h : S <:+ v :: s) (h' : S.length ≤ s.length) : S <:+ s :=
  List.suffix_of_suffix_length_le h (List.suffix_cons _ _) h'

theorem suffix_drop {s : List α} (h : S <:+ s) (h' : S.length ≤ fp) : S <:+ s.drop (s.length - fp) := by
  obtain ⟨a, rfl⟩ := h
  rw [List.drop_append_of_le_length (by simp; omega)]
  exact List.suffix_append _ _

theorem suffix_set {s : List α} (h : S <:+ s) (h' : i + S.length < s.length) : S <:+ s.set i v := by
  obtain ⟨a, rfl⟩ := h
  rw [List.set_append_left _ _ (by simp at h'; omega)]
  exact List.suffix_append _ _

theorem code_ret {z : Int} (h : Grow.Op.ofCode z = some .ret) : z = 18 := by
  have key : ∀ n < 32, Grow.Op.all[n]? = some .ret → n = 18 := by decide
  unfold Grow.Op.ofCode at h
  split at h
  · cases h
  · have hn : z.toNat < 32 := (List.getElem?_eq_some_iff.mp h).1
    have := key _ hn h
    omega

/-- What holds while a coroutine is running, or the program itself. `S` and `F` are the stack and the
frames below its own, and `co` are blocks that exist. -/
structure Above (S : List Value) (F : List (Nat × Nat)) (co : List Nat) (m : Mem) : Prop where
  stack  : S <:+ m.stack
  frames : Order S.length F m.fp m.frames
  local_ : m.fp ≤ m.stack.length
  values : m.stack.length ≤ limit
  calls  : m.frames.length ≤ limit
  heap   : ∀ r ∈ co, r ∈ m.heap

/-- No instruction of the old machine touches what is below, if it is not the last `ret` of a coroutine. -/
theorem cycle_above {room : Mem → Nat → Bool} (h : Above S F co m)
    (hr : code[m.pc]? = some 18 → m.frames.length = F.length → F = []) :
    Ends (fun _ => True) (cycle code room true) m fun _ m' => Above S F co m' := by
  obtain ⟨pc, st, fp, fr, out, mem, heap, made⟩ := m
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 hr
  have hb := h2.base_le
  simp only [cycle, ends_bind, ends_get, ends_ite, ends_trap, ends_word]
  refine ⟨by simp, fun _ => ⟨fun z hz => ?_, by simp⟩⟩
  cases ho : Grow.Op.ofCode z with
  | none => simp
  | some op =>
    cases op
    case ret =>
      have hz18 := code_ret ho
      simp only [Grow.Op.exec, ends_bind, ends_get]
      split
      · simp
      · next r f fs =>
        simp only [ends_bind, ends_get, ends_pop, ends_ite, ends_throw, ends_set, ends_push]
        refine ⟨fun v s hs hf => ⟨fun h => trivial, fun _ => ⟨fun _ => ?_, by simp⟩⟩, by simp⟩
        subst hs
        cases h2 with
        | here => exact absurd (hr (hz18 ▸ hz) rfl) (by simp)
        | call h h' =>
          have := suffix_tail h1 (by omega)
          refine ⟨(suffix_drop this hb).trans (List.suffix_cons _ _), h', ?_, ?_, ?_, h6⟩ <;>
            simp at * <;> omega
    all_goals
      simp only [Grow.Op.exec, binary, divide, enter, operand, field, location, check, ends_bind, ends_word,
        ends_address, ends_push, ends_pop, ends_place, ends_number, ends_block, ends_get, ends_set,
        ends_ite, ends_trap, ends_throw, ends_pure, ends_modify, ite_true]
      repeat' first | trivial | intro _ | apply And.intro
      all_goals subst_vars
      all_goals try simp only [List.length_cons] at *
      all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try dsimp only
      all_goals first
        | exact h2
        | exact h6
        | exact fun r hr => TreeMap.mem_insert.mpr (.inr (h6 r hr))
        | exact .call (by omega) h2
        | omega
        | (simp only [List.length_cons, List.length_set]; omega)
        | (repeat refine List.IsSuffix.trans ?_ (List.suffix_cons _ _)
           first
             | exact h1
             | exact List.suffix_of_suffix_length_le h1 ⟨[_], rfl⟩ (by omega)
             | exact List.suffix_of_suffix_length_le h1 ⟨[_, _], rfl⟩ (by omega)
             | exact List.suffix_of_suffix_length_le h1 ⟨[_, _, _], rfl⟩ (by omega)
             | exact suffix_set (suffix_tail h1 (by omega)) (by omega))

/-! ## What is saved is what is read -/

/-- Every address is at most `N`. -/
def Near (N : Nat) (m : Mem) : Prop := m.pc ≤ N ∧ ∀ f ∈ m.frames, f.1 ≤ N

theorem fromField_wrap {r : Nat} (h : r < 2 ^ 32) : fromField (wrap r) = r := by
  have : wrap r % 2 ^ 32 = r % 2 ^ 32 := Int.bmod_emod
  unfold fromField
  omega

theorem fromField_lt : fromField z < 2 ^ 32 := by unfold fromField; omega

theorem read_write : ∀ {fs : List (Nat × Nat)}, (∀ f ∈ fs, f.1 < 2 ^ 32) → readFrames (writeFrames fs) = some fs
  | [], _ => rfl
  | (r, f) :: fs, h => by
    have h := List.forall_mem_cons.mp h
    simp [writeFrames, readFrames, read_write h.2, fromField_wrap h.1]

theorem readFrames_near : ∀ {vs fs}, readFrames vs = some fs → ∀ f ∈ fs, f.1 < 2 ^ 32
  | [], _, h => by cases h; simp
  | [.num _], _, h => by simp [readFrames] at h
  | .ref _ :: _, _, h => by simp [readFrames] at h
  | .num _ :: .ref _ :: _, _, h => by simp [readFrames] at h
  | .num r :: .num f :: vs, fs, h => by
    simp only [readFrames] at h
    split at h
    · cases hv : readFrames vs with
      | none => simp [hv] at h
      | some fs' =>
        simp only [hv, Option.map_eq_map, Option.map_some, Option.some.injEq] at h
        subst h
        exact List.forall_mem_cons.mpr ⟨fromField_lt, readFrames_near hv⟩
    · cases h

/-- A part that the machine can go on with. -/
structure Part.Whole (p : Part) : Prop where
  fp     : p.fp ≤ p.values.length
  nested : nested 0 p.fp p.frames
  pc     : p.pc < 2 ^ 32
  frames : ∀ f ∈ p.frames, f.1 < 2 ^ 32

theorem read_saved {p : Part} (h : p.Whole) :
    Part.read p.saved.toList p.fp p.values.length p.pc = some p := by
  have h1 : (p.values.reverse ++ writeFrames p.frames.reverse).take p.values.length = p.values.reverse :=
    List.take_left' (by simp)
  have h2 : (p.values.reverse ++ writeFrames p.frames.reverse).drop p.values.length =
      writeFrames p.frames.reverse := List.drop_left' (by simp)
  have := h.fp
  simp only [Part.read, Part.saved, Int.toNat_natCast, h1, h2]
  rw [ite_eq_left (by simp; omega), read_write (by simpa using h.frames)]
  simp [h.nested]

/-- The fields and the saved block give the part back. -/
theorem part_saved {p : Part} (h : p.Whole) (hs : heap[s]? = some p.saved) (hz : z ≠ 0) :
    part heap (p.fields z s).toList = some p := by
  have : ∀ {vs : List Value}, vs = [.num z, .num (wrap p.pc), .ref s, .num p.fp, .num p.values.length] →
      part heap vs = some p := by
    rintro _ rfl
    unfold part
    split
    · next h => simp at h; exact absurd h.1 hz
    · next h =>
      simp only [List.cons.injEq, Value.num.injEq, Value.ref.injEq, and_true] at h
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := h
      rw [hs, fromField_wrap h.pc]
      exact read_saved h
    · next h => exact absurd rfl (h _ _ _ _ _)
  exact this rfl

theorem read_whole {b : List Value} (h : Part.read b fp n pc = some p) (hpc : pc < 2 ^ 32) :
    p.Whole ∧ ∀ v ∈ p.values, v ∈ b := by
  unfold Part.read at h
  split at h
  · next hn =>
    split at h
    · next fs hf =>
      split at h
      · next h' =>
        cases h
        refine ⟨⟨?_, h', hpc, ?_⟩, ?_⟩
        · simp; omega
        · intro f hf'
          exact readFrames_near hf f (by simpa using hf')
        · intro v hv
          exact List.mem_of_mem_take (by simpa using hv)
      · cases h
    · cases h
  · cases h

theorem part_whole {vs : List Value} (h : part heap vs = some p) :
    p.Whole ∧ ∀ v ∈ p.values, ∃ (s : Nat) (b : Array Value), heap[s]? = some b ∧ v ∈ b := by
  unfold part at h
  split at h
  · cases h
    exact ⟨⟨by simp, by simp [nested], fromField_lt, by simp⟩, by simp⟩
  · split at h
    · next b hb =>
      obtain ⟨h1, h2⟩ := read_whole h fromField_lt
      exact ⟨h1, fun v hv => ⟨_, b, hb, by simpa using h2 v hv⟩⟩
    · cases h
  · cases h

theorem nested_up : ∀ {fp own}, nested 0 fp own → nested b (b + fp) (own.map fun (r, f) => (r, b + f))
  | _, [], _ => by simp [nested]
  | _, (r, f) :: own, h => by
    simp only [nested, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [nested, h.1, nested_up h.2]

theorem nested_down : ∀ {fp own}, nested b fp own → nested 0 (fp - b) (own.map fun (r, f) => (r, f - b))
  | _, [], _ => by simp [nested]
  | _, (r, f) :: own, h => by
    simp only [nested, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, nested, nested_down h.2, Bool.and_true, decide_eq_true_eq]
    omega

theorem nested_same : ∀ {fp own}, nested b fp own → b ≤ fp ∧ own.map (fun (r, f) => (r, b + (f - b))) = own
  | _, [], h => ⟨by simpa [nested] using h, rfl⟩
  | _, (r, f) :: own, h => by
    simp only [nested, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := nested_same h.2
    refine ⟨by omega, ?_⟩
    simp only [List.map_cons, h2, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    omega

/-- A part that has been taken off and is put back is the same. -/
theorem on_of {m m' : Mem} (h : nested l.stack m.fp (top l.frames m.frames)) (hl : l.stack ≤ m.stack.length)
    (h1 : m'.stack = bottom l.stack m.stack) (h2 : m'.frames = bottom l.frames m.frames) :
    (Part.of l m).on m' = { m' with stack := m.stack, fp := m.fp, frames := m.frames, pc := m.pc } := by
  have h3 := nested_same h
  have h4 : m'.stack.length = l.stack := by rw [h1, bottom_length hl]
  unfold Part.on Part.of
  simp only [h4, List.map_map]
  congr 1
  · rw [h1, top_bottom]
  · omega
  · have : (top l.frames m.frames).map ((fun (r, f) => (r, l.stack + f)) ∘ fun (r, f) => (r, f - l.stack)) =
      top l.frames m.frames := h3.2
    rw [h2, this, top_bottom]

/-! ## The chain -/

/-- What a coroutine goes back to: the stack without its own part and without what `resume` took, and
the frames, `fp` and `pc` of the one that resumed it. -/
structure Home where
  co     : Nat
  stack  : List Value
  fp     : Nat
  frames : List (Nat × Nat)
  pc     : Nat

def Home.link (h : Home) : Link := ⟨h.co, h.stack.length, h.frames.length, h.fp, h.pc⟩

def Home.mem (h : Home) : Mem := { pc := h.pc, stack := h.stack, fp := h.fp, frames := h.frames }

/-- What is below the part of the one that is running, if `hs` is what to go back to. -/
def belowStack : List Home → List Value
  | [] => []
  | h :: _ => h.stack

def belowFrames : List Home → List (Nat × Nat)
  | [] => []
  | h :: _ => h.frames

/-- Each has its own part on top of the one that it goes back to. -/
def Chain (N : Nat) : List Home → Prop
  | [] => True
  | h :: hs => Above (belowStack hs) (belowFrames hs) [] h.mem ∧ Near N h.mem ∧ Chain N hs

/-- What always holds. `hs` is what the links stand for. -/
structure Good (S : Int → Prop) (N : Nat) (hs : List Home) (k : Control) (m : Mem) : Prop where
  chain : k.chain = hs.map Home.link
  homes : Chain N hs
  above : Above (belowStack hs) (belowFrames hs) (hs.map Home.co) m
  near  : Near N m
  fits  : Fits S m

/-- What a step may do to the chain. -/
inductive Turn (m m' : Mem) : List Home → List Home → Prop
  /-- What to go back to is the same. -/
  | stay : Turn m m' hs hs
  /-- `resume` has taken two values, and remembers the rest. -/
  | into : m.stack = a :: .ref co :: s → Turn m m' hs (⟨co, s, m.fp, m.frames, m.pc + 1⟩ :: hs)
  /-- Everything is as it was, with one more value. -/
  | back : m'.stack = v :: h.stack → m'.fp = h.fp → m'.frames = h.frames → m'.pc = h.pc →
      Turn m m' (h :: hs) hs

theorem _root_.Proof.Grow.Ends.and {x : M α} (h : Ends R x m Q) (h' : Ends R' x m Q') :
    Ends (fun s => R s ∧ R' s) x m fun a m' => Q a m' ∧ Q' a m' := by
  unfold Ends at *
  split <;> simp_all

theorem ends_coroutine {Q} (h : ∀ r b, v = .ref r → m.heap[r]? = some b → b.size = 5 → Q (r, b) m)
    (h' : ∀ r, v = .ref r → m.heap[r]? ≠ none) : Ends (· ≠ .undefined) (coroutine v) m Q := by
  simp only [coroutine, ends_bind, ends_block, ends_ite, ends_trap, ends_pure]
  exact ⟨fun r b h1 h2 => ⟨by simp, fun h3 => h r b h1 h2 (by simpa using h3)⟩,
    fun r h1 h2 => absurd h2 (h' r h1), by simp⟩

theorem suffix_bottom {S l : List α} (h : S <:+ l) : bottom S.length l = S := by
  obtain ⟨a, rfl⟩ := h; exact bottom_append

theorem Above.pop (h : Above S F co m) (hs : m.stack = v :: s) (hf : m.fp ≤ s.length) :
    Above S F co { m with stack := s } := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have := h2.base_le
  rw [hs] at h1 h4
  refine ⟨suffix_tail h1 (Nat.le_trans this hf), h2, hf, ?_, h5, h6⟩
  exact Nat.le_of_succ_le h4

theorem _root_.Proof.Grow.Fits.pop (h : Fits S m) (hs : m.stack = v :: s) :
    v.Ok S m.heap ∧ Fits S { m with stack := s } := by
  have h1 := h.stack
  rw [hs] at h1
  have h1 := List.forall_mem_cons.mp h1
  exact ⟨h1.1, h1.2, h.out, h.memory, h.heap, h.made⟩

/-- The addresses in the code are smaller than its size. -/
theorem cycle_near {room : Mem → Nat → Bool} (hN : code.size ≤ N) (h : Near N m) :
    Ends (fun _ => True) (cycle code room true) m fun _ m' => Near N m' := by
  obtain ⟨pc, st, fp, fr, out, mem, heap, made⟩ := m
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  have at_ {i z} (h : code[i]? = some z) : i + 1 ≤ N :=
    Nat.le_trans (Array.getElem?_eq_some_iff.mp h).1 hN
  simp only [cycle, ends_bind, ends_get, ends_ite, ends_trap, ends_word]
  refine ⟨by simp, fun _ => ⟨fun z hz => ?_, by simp⟩⟩
  have hz := at_ hz
  cases ho : Grow.Op.ofCode z with
  | none => simp
  | some op =>
    cases op
    case ret =>
      simp only [Grow.Op.exec, ends_bind, ends_get]
      split
      · simp
      · simp only [ends_bind, ends_get, ends_pop, ends_ite, ends_throw, ends_set, ends_push]
        have := List.forall_mem_cons.mp h2
        exact ⟨fun v s hs hf => ⟨fun h => trivial, fun _ => ⟨fun _ => this, by simp⟩⟩, by simp⟩
    all_goals
      simp only [Grow.Op.exec, binary, divide, enter, operand, field, location, check, ends_bind, ends_word,
        ends_address, ends_push, ends_pop, ends_place, ends_number, ends_block, ends_get, ends_set,
        ends_ite, ends_trap, ends_throw, ends_pure, ends_modify, ite_true]
      repeat' first | trivial | intro _ | apply And.intro
      all_goals try dsimp only at *
      all_goals first
        | omega
        | exact at_ ‹code[pc + 1]? = _›
        | exact h2 _ ‹_›
        | (rcases List.mem_cons.mp ‹_ ∈ _ :: _› with rfl | h
           · exact at_ ‹_›
           · exact h2 _ h)

section
variable {S : Int → Prop} {N : Nat} {hs : List Home} {h : Home}

theorem Above.owns (h' : Above h.stack h.frames co m) :
    h.link.stack ≤ m.stack.length ∧ m.fp ≤ m.stack.length ∧ h.link.frames ≤ m.frames.length ∧
      nested h.link.stack m.fp (top h.link.frames m.frames) :=
  ⟨h'.stack.length_le, h'.local_, h'.frames.length, h'.frames.top⟩

theorem ends_own {Q} (h' : Above h.stack h.frames co m) : Ends R (own h.link) m Q ↔ Q ⟨⟩ m := by
  simp only [own, ends_bind, ends_get, ends_ite, ends_throw, ends_pure]
  have := h'.owns
  simp [this]

theorem small_length {n : Nat} (h : n ≤ 768) : Small (n : Int) := by unfold Small; omega

theorem back_good (hc : Chain N (h :: hs)) (ha : Above h.stack h.frames (hs.map Home.co) m)
    (hf : Fits S m) (hv : v.Ok S m.heap) :
    Ends (· ≠ .undefined) (back h.link v) m fun _ m' => Turn m0 m' (h :: hs) hs ∧
      ∀ k : Control, k.chain = hs.map Home.link → Good S N hs k m' := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hs1 : bottom h.link.stack m.stack = h.stack := suffix_bottom ha.stack
  have hs2 : bottom h.link.frames m.frames = h.frames := ha.frames.bottom
  simp only [back, ends_bind, ends_modify, ends_push, hs1, hs2]
  refine ⟨fun hl => ⟨.back rfl rfl rfl rfl, fun k hk => ⟨hk, h3, ?_, h2, ?_⟩⟩, by simp⟩
  · exact ⟨h1.stack.trans (List.suffix_cons _ _), h1.frames, Nat.le_succ_of_le h1.local_, hl, h1.calls, ha.heap⟩
  · exact ⟨List.forall_mem_cons.mpr ⟨hv, fun v hv => hf.stack v (ha.stack.subset hv)⟩,
      hf.out, hf.memory, hf.heap, hf.made⟩

theorem frames_ok {heap : TreeMap Nat (Array Value)} (hS : ∀ z, Small z → S z) :
    ∀ {fs : List (Nat × Nat)}, (∀ f ∈ fs, f.2 ≤ limit) → ∀ v ∈ writeFrames fs, v.Ok S heap
  | [], _ => by simp [writeFrames]
  | (r, f) :: fs, h => by
    have h := List.forall_mem_cons.mp h
    simp only [writeFrames, List.forall_mem_cons]
    exact ⟨hS _ small_wrap, hS _ (small_length (Nat.le_trans h.1 (show limit ≤ 768 by decide))), frames_ok hS h.2⟩

theorem writeFrames_length : ∀ fs : List (Nat × Nat), (writeFrames fs).length = 2 * fs.length
  | [] => rfl
  | _ :: fs => by simp only [writeFrames, List.length_cons, writeFrames_length fs]; omega

theorem nested_le : ∀ {fp own}, nested b fp own → ∀ f ∈ own, f.2 ≤ fp
  | _, [], _ => by simp
  | _, (r, f) :: own, h => by
    simp only [nested, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.forall_mem_cons.mpr ⟨h.1, fun g hg => Nat.le_trans (nested_le h.2 g hg) h.1⟩

theorem leave_good {room : Mem → Nat → Bool} (hS : ∀ z, Small z → S z) (hz : S z) (hc : Chain N (h :: hs))
    (ha : Above h.stack h.frames (h.co :: hs.map Home.co) m) (hf : Fits S m) (hv : v.Ok S m.heap) :
    Ends (· ≠ .undefined) (leave room h.link z before v) m fun _ m' => Turn m0 m' (h :: hs) hs ∧
      ∀ k : Control, k.chain = hs.map Home.link → Good S N hs k m' := by
  simp only [leave, ends_bind, ends_own ha, ends_get, ends_ite, ends_trap, ends_set]
  refine ⟨by simp, fun _ => ?_⟩
  have hn := nested_down ha.frames.top
  have h1 : (Part.of h.link m).values.length ≤ limit := by
    simp only [Part.of, top_length]; have := ha.values; omega
  have h2 : (Part.of h.link m).frames.length ≤ limit := by
    simp only [Part.of, List.length_map, top_length]; have := ha.calls; omega
  have h3 : (Part.of h.link m).fp ≤ limit := by
    simp only [Part.of]; have := ha.values; have := ha.local_; omega
  have f1 : Fits S { m with
      heap := m.heap.insert (m.made + 1) (Part.of h.link m).saved, made := m.made + 1 } := by
    refine hf.write (hS _ (small_length ?_)) ?_ (Nat.le_refl _) (Nat.le_succ _)
    · simp only [Part.saved, List.size_toArray, List.length_append, List.length_reverse, writeFrames_length]
      unfold limit at h1 h2; omega
    · intro v hv
      simp only [Part.saved, List.mem_toArray, List.mem_append, List.mem_reverse] at hv
      rcases hv with hv | hv
      · exact hf.stack v (top_mem hv)
      · refine frames_ok hS (fun f hf => ?_) v hv
        exact Nat.le_trans (nested_le hn f (List.mem_reverse.mp hf)) h3
  have hco := ha.heap h.co (List.mem_cons_self)
  have f2 := f1.write (r := h.co) (k := m.made + 1) (b := (Part.of h.link m).fields z (m.made + 1))
    (hS _ (small_length (by simp [Part.fields]))) (by
      simp only [Part.fields, List.mem_toArray, List.forall_mem_cons]
      exact ⟨hz, hS _ small_wrap, TreeMap.mem_insert_self, hS _ (small_length (Nat.le_trans h3 (show limit ≤ 768 by decide))),
        hS _ (small_length (Nat.le_trans h1 (show limit ≤ 768 by decide))), by simp⟩)
    (Nat.le_succ_of_le (hf.made _ hco)) (Nat.le_refl _)
  refine back_good hc ⟨ha.stack, ha.frames, ha.local_, ha.values, ha.calls, fun r hr => ?_⟩ f2 hv.insert.insert
  exact TreeMap.mem_insert.mpr (.inr (TreeMap.mem_insert.mpr (.inr (ha.heap r (List.mem_cons_of_mem _ hr)))))

theorem finish_good (hS : ∀ z, Small z → S z) (hc : Chain N (h :: hs))
    (ha : Above h.stack h.frames (h.co :: hs.map Home.co) m) (hf : Fits S m) :
    Ends (· ≠ .undefined) (finish h.link) m fun _ m' => Turn m m' (h :: hs) hs ∧
      ∀ k : Control, k.chain = hs.map Home.link → Good S N hs k m' := by
  simp only [finish, ends_bind, ends_pop]
  refine ⟨fun v s hs' hl => ?_, by simp⟩
  have a1 := ha.pop hs' hl
  obtain ⟨hv, f1⟩ := hf.pop hs'
  have hco := ha.heap h.co List.mem_cons_self
  rw [ends_own a1, ends_block]
  refine ⟨fun r b e hb => ?_, fun r e hr => ?_, by simp⟩
  · cases e
    have hb := f1.heap _ _ hb
    refine back_good hc ⟨a1.stack, a1.frames, a1.local_, a1.values, a1.calls, fun r hr => ?_⟩
      (f1.write (k := m.made) (by simpa using hb.1) (fun v hv => ?_) (hf.made _ hco) (Nat.le_refl _)) hv.insert
    · exact TreeMap.mem_insert.mpr (.inr (ha.heap r (List.mem_cons_of_mem _ hr)))
    · rcases Array.mem_or_eq_of_mem_setIfInBounds hv with hv | rfl
      · exact hb.2 v hv
      · exact hS _ (by simp [Small])
  · cases e
    exact absurd hr (ok_block (S := S) hco)

theorem running_ok {heap : TreeMap Nat (Array Value)} (hS : ∀ z, Small z → S z)
    (h : S b.size ∧ ∀ v ∈ b, v.Ok S heap) : S (running b).size ∧ ∀ v ∈ running b, v.Ok S heap := by
  unfold running
  refine ⟨by split <;> simpa using h.1, fun v hv => ?_⟩
  rcases Array.mem_or_eq_of_mem_setIfInBounds hv with hv | rfl
  · split at hv
    · exact h.2 v hv
    · rcases Array.mem_or_eq_of_mem_setIfInBounds hv with hv | rfl
      · exact h.2 v hv
      · exact hS _ (by simp [Small])
  · exact hS _ (by simp [Small])

theorem resume_good (hS : ∀ z, Small z → S z) (hN : 2 ^ 32 ≤ N + 1) (g : Good S N hs k m) :
    Ends (· ≠ .undefined) (resume k) m fun k' m' => ∃ co a s, m.stack = a :: .ref co :: s ∧
      Good S N (⟨co, s, m.fp, m.frames, m.pc⟩ :: hs) k' m' := by
  simp only [resume, ends_bind, ends_pop]
  refine ⟨fun a s1 hs1 hl1 => ⟨fun c s hs2 hl2 => ?_, by simp⟩, by simp⟩
  subst hs2
  have a1 := (g.above.pop hs1 hl1).pop rfl hl2
  obtain ⟨ha, f0⟩ := g.fits.pop hs1
  obtain ⟨hv, f1⟩ := f0.pop rfl
  refine ends_coroutine (fun r b e hb h5 => ?_) (fun r e => ?_)
  · subst e
    simp only [ends_bind, ends_ite, ends_trap, ends_get]
    refine ⟨by simp, fun _ => ⟨by simp, fun _ => ?_⟩⟩
    split
    · simp
    · next p hp =>
      obtain ⟨hw, hpv⟩ := part_whole hp
      simp only [ends_bind, ends_ite, ends_trap, ends_set, ends_pure, ends_push]
      refine ⟨by simp, fun hn1 => ⟨by simp, fun hn2 => ?_⟩⟩
      have hb' := running_ok hS (f1.heap _ _ hb)
      have hr : r ∈ m.heap := hv
      have key : Good S N (⟨r, s, m.fp, m.frames, m.pc⟩ :: hs)
          { k with chain := ⟨r, s.length, m.frames.length, m.fp, m.pc⟩ :: k.chain, left := k.slice + 1 }
          { p.on { m with stack := s } with heap := m.heap.insert r (running b) } := by
        refine ⟨by simp [g.chain, Home.link], ⟨?_, g.near, g.homes⟩, ?_, ?_, ?_⟩
        · exact ⟨a1.stack, a1.frames, a1.local_, a1.values, a1.calls, by simp⟩
        · refine ⟨List.suffix_append _ _, order_own (nested_up hw.nested), ?_, ?_, ?_, ?_⟩
          · have := hw.fp; simp only [Part.on, List.length_append]; omega
          · simp only [Part.on, List.length_append]; omega
          · simp only [Part.on, List.length_append, List.length_map]; omega
          · simp only [List.map_cons, List.forall_mem_cons]
            exact ⟨TreeMap.mem_insert_self, fun r hr => TreeMap.mem_insert.mpr (.inr (g.above.heap r hr))⟩
        · refine ⟨by have := hw.pc; simp only [Part.on]; omega, fun f hf => ?_⟩
          simp only [Part.on, List.mem_append, List.mem_map] at hf
          rcases hf with ⟨f, hf, rfl⟩ | hf
          · have := hw.frames f hf; dsimp only; omega
          · exact g.near.2 f hf
        · have := f1.write (r := r) (k := m.made) hb'.1 hb'.2 (g.fits.made r hr) (Nat.le_refl _)
          refine ⟨fun v hv => ?_, this.out, this.memory, this.heap, this.made⟩
          simp only [Part.on, List.mem_append] at hv
          rcases hv with hv | hv
          · obtain ⟨s', b', h1, h2⟩ := hpv v hv
            exact ((f1.heap _ _ h1).2 v h2).insert
          · exact (f1.stack v hv).insert
      refine ⟨fun _ => ⟨fun hl => ⟨r, a, s, hs1, ?_⟩, by simp⟩, fun _ => ⟨r, a, s, hs1, key⟩⟩
      obtain ⟨c1, c2, c3, c4, c5⟩ := key
      refine ⟨c1, c2, ⟨c3.stack.trans (List.suffix_cons _ _), c3.frames, Nat.le_succ_of_le c3.local_, hl,
        c3.calls, c3.heap⟩, c4, ?_⟩
      exact ⟨List.forall_mem_cons.mpr ⟨ha.insert, c5.stack⟩, c5.out, c5.memory, c5.heap, c5.made⟩
  · subst e; exact ok_block hv

theorem Good.with (g : Good S N hs k m) (h : k'.chain = k.chain) : Good S N hs k' m :=
  ⟨h.trans g.chain, g.homes, g.above, g.near, g.fits⟩

theorem Good.mono (g : Good S N hs k m) (hS : ∀ z, S z → S' z) : Good S' N hs k m := by
  have ok {v : Value} (h : v.Ok S m.heap) : v.Ok S' m.heap := by
    cases v with
    | num => exact hS _ h
    | ref => exact h
  refine ⟨g.chain, g.homes, g.above, g.near, fun v hv => ok (g.fits.stack v hv), fun x hx => ?_,
    fun a v h => ok (g.fits.memory a v h), fun r b h => ⟨hS _ (g.fits.heap r b h).1,
      fun v hv => ok ((g.fits.heap r b h).2 v hv)⟩, g.fits.made⟩
  have := g.fits.out x hx
  cases x with
  | number => exact hS _ this
  | byte => trivial

theorem Good.push (g : Good S N hs k m) (hl : m.stack.length < limit) (hv : v.Ok S m.heap) :
    Good S N hs k { m with stack := v :: m.stack } := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := g
  exact ⟨c1, c2, ⟨c3.stack.trans (List.suffix_cons _ _), c3.frames, Nat.le_succ_of_le c3.local_, hl,
    c3.calls, c3.heap⟩, c4, List.forall_mem_cons.mpr ⟨hv, c5.stack⟩, c5.out, c5.memory, c5.heap, c5.made⟩

theorem Good.pop (g : Good S N hs k m) (hs' : m.stack = v :: s) (hf : m.fp ≤ s.length) :
    v.Ok S m.heap ∧ Good S N hs k { m with stack := s } :=
  have := g.fits.pop hs'
  ⟨this.1, g.chain, g.homes, g.above.pop hs' hf, g.near, this.2⟩

theorem Good.at (g : Good S N hs k m) (h : pc ≤ N) : Good S N hs k { m with pc := pc } :=
  ⟨g.chain, g.homes, ⟨g.above.stack, g.above.frames, g.above.local_, g.above.values, g.above.calls,
    g.above.heap⟩, ⟨h, g.near.2⟩, g.fits.stack, g.fits.out, g.fits.memory, g.fits.heap, g.fits.made⟩

variable {code : Array Int} {room : List Nat → Mem → Nat → Bool}

theorem exec_good (hS : ∀ z, Small z → S z) (hN : code.size ≤ N) (hN' : 2 ^ 32 ≤ N + 1)
    (hc : ∀ z ∈ code, S z) (g : Good S N hs k { m with pc := m.pc + 1 }) (op : Op) :
    Ends (· ≠ .undefined) (op.exec code room k) { m with pc := m.pc + 1 } fun k' m' =>
      ∃ hs', Turn m m' hs hs' ∧ Good S N hs' k' m' := by
  cases op with
  | coro =>
    simp only [Op.exec, ends_bind, ends_address, ends_get, ends_ite, ends_trap, ends_set, ends_push, ends_pure]
    refine ⟨fun z hz => ⟨fun h => ⟨by simp, fun _ => ⟨fun hl => ⟨hs, .stay, ?_⟩, by simp⟩⟩, by simp⟩, by simp⟩
    have g := g.at (pc := m.pc + 1 + 1) (Nat.le_trans (Array.getElem?_eq_some_iff.mp hz).1 hN)
    have h0 : S 0 := hS _ (by simp [Small])
    have f := g.fits.write (r := m.made + 1) (k := m.made + 1) (b := #[.num 0, .num z.toNat, .num 0, .num 0, .num 0])
      (hS _ (by simp [Small])) (by
        simp only [List.mem_toArray, List.forall_mem_cons]
        refine ⟨h0, ?_, h0, h0, h0, by simp⟩
        simp only [Value.Ok, Int.toNat_of_nonneg h.1]
        exact hc z (Array.mem_of_getElem? hz)) (Nat.le_refl _) (Nat.le_succ _)
    refine Good.push (m := { m with
      pc := m.pc + 1 + 1, heap := m.heap.insert (m.made + 1) _, made := m.made + 1 }) ?_ hl TreeMap.mem_insert_self
    exact ⟨g.chain, g.homes, ⟨g.above.stack, g.above.frames, g.above.local_, g.above.values, g.above.calls,
      fun r hr => TreeMap.mem_insert.mpr (.inr (g.above.heap r hr))⟩, g.near, f⟩
  | resume =>
    exact (resume_good hS hN' g).mono (fun _ h => h) fun k' m' ⟨co, a, s, h1, h2⟩ => ⟨_, .into h1, h2⟩
  | yield =>
    simp only [Op.exec]
    have hk := g.chain
    cases hs with
    | nil => simp [hk]
    | cons h hs =>
      rw [List.map_cons] at hk
      simp only [hk, ends_bind, ends_get, ends_pop, ends_pure]
      refine ⟨fun v s h1 h2 => ?_, by simp⟩
      obtain ⟨hv, g'⟩ := g.pop h1 h2
      exact (leave_good hS (hS _ (by simp [Small])) g.homes g'.above g'.fits hv).mono (fun _ h => h)
        fun _ m' h => ⟨hs, h.1, h.2 _ rfl⟩
  | costate =>
    simp only [Op.exec, ends_bind, ends_pop, ends_pure]
    refine ⟨fun v s h1 h2 => ?_, by simp⟩
    obtain ⟨hv, g'⟩ := g.pop h1 h2
    refine ends_coroutine (fun r b e hb h5 => ?_) (fun r e => by subst e; exact ok_block hv)
    rw [ends_push]
    exact ⟨fun hl => ⟨hs, .stay, g'.push hl (ok_field (hS _ (by simp [Small])) (g'.fits.heap _ _ hb).2 0)⟩, by simp⟩
  | slice =>
    simp only [Op.exec, ends_bind, ends_pop, ends_pure, ends_number, ends_ite, ends_trap]
    refine ⟨fun v s h1 h2 => ⟨fun n _ => ⟨by simp, fun _ => ⟨hs, .stay, ?_⟩⟩, by simp⟩, by simp⟩
    exact (g.pop h1 h2).2.with rfl
  | tas =>
    simp only [Op.exec, location, ends_bind, ends_pop, ends_pure, ends_number, ends_ite, ends_trap, ends_get,
      ends_push, ends_modify]
    refine ⟨fun v s h1 h2 => ⟨fun n _ => ?_, by simp⟩, by simp⟩
    have g' := (g.pop h1 h2).2
    have h0 : S 0 := hS _ (by simp [Small])
    have done : ∀ a, (s.length < limit → ∃ hs', Turn m { m with
          pc := m.pc + 1, stack := m.memory.getD a (.num 0) :: s, memory := m.memory.insert a (.num 1) } hs hs' ∧
        Good S N hs' k { m with
          pc := m.pc + 1, stack := m.memory.getD a (.num 0) :: s, memory := m.memory.insert a (.num 1) }) := by
      intro a hl
      have g' := g'.push hl (ok_memory h0 g.fits.memory a)
      exact ⟨hs, .stay, g'.chain, g'.homes, ⟨g'.above.stack, g'.above.frames, g'.above.local_, g'.above.values,
        g'.above.calls, g'.above.heap⟩, g'.near, g'.fits.store (v := .num 1) (hS _ (by simp [Small]))⟩
    first
      | exact ⟨by simp, fun _ => ⟨done _, by simp⟩⟩
      | exact ⟨fun _ => ⟨done _, by simp⟩, by simp⟩

theorem instruction_good (hS : ∀ z, Small z → S z) (hN : code.size ≤ N) (hN' : 2 ^ 32 ≤ N + 1)
    (hc : ∀ z ∈ code, S z) (g : Good S N hs k m) :
    Ends (· ≠ .undefined) (instruction code room k) m fun k' m' => ∃ hs', Turn m m' hs hs' ∧ Good S N hs' k' m' := by
  have old {room : Mem → Nat → Bool} (hr : code[m.pc]? = some 18 → m.frames.length = (belowFrames hs).length →
      belowFrames hs = []) :
      Ends (· ≠ .undefined) (cycle code room true) m fun _ m' => ∃ hs', Turn m m' hs hs' ∧ Good S N hs' k m' :=
    (((cycle_fits hc hS g.fits).and (cycle_above g.above hr)).and (cycle_near hN g.near)).mono
      (fun _ h => h.1.1) fun _ _ h => ⟨hs, .stay, g.chain, g.homes, h.1.2, h.2, h.1.1⟩
  simp only [instruction, ends_bind, ends_get]
  split
  · next op hop =>
    obtain ⟨z, hz, -⟩ := Option.bind_eq_some_iff.mp hop
    simp only [ends_bind, ends_set]
    exact exec_good hS hN hN' hc (g.at (Nat.le_trans (Array.getElem?_eq_some_iff.mp hz).1 hN)) op
  · have hk := g.chain
    cases hs with
    | nil =>
      simp only [hk, List.map_nil, ends_bind, ends_pure]
      exact old fun _ _ => rfl
    | cons h hs =>
      rw [List.map_cons] at hk
      simp only [hk, ends_ite, ends_bind, ends_pure]
      refine ⟨fun _ => ?_, fun he => old fun h1 h2 => absurd ⟨h1, h2⟩ he⟩
      exact (finish_good hS g.homes g.above g.fits).mono (fun _ h => h) fun _ m' h => ⟨hs, h.1, h.2 _ rfl⟩

theorem count_chain (k : Control) : k.count.chain = k.chain := by unfold Control.count; split <;> rfl

theorem tick_good (hS : ∀ z, Small z → S z) (hN : code.size ≤ N) (hN' : 2 ^ 32 ≤ N + 1)
    (hc : ∀ z ∈ code, S z) (g : Good S N hs k m) :
    Ends (· ≠ .undefined) (tick code room k) m fun k' m' => ∃ hs', Turn m m' hs hs' ∧ Good S N hs' k' m' := by
  unfold tick
  split
  · have hk := g.chain
    cases hs with
    | nil => simp only [stop, hk, List.map_nil, ends_pure]; exact ⟨[], .stay, g⟩
    | cons h hs =>
      rw [List.map_cons] at hk
      simp only [stop, hk, ends_bind, ends_get, ends_pure]
      exact (leave_good hS (hS _ (by simp [Small])) g.homes g.above g.fits
        (show Value.Ok S _ (.num 0) from hS _ (by simp [Small]))).mono
        (fun _ h => h) fun _ m' h => ⟨hs, h.1, h.2 _ rfl⟩
  · rw [ends_map]
    exact (instruction_good hS hN hN' hc g).mono (fun _ h => h)
      fun k' m' ⟨hs', h1, h2⟩ => ⟨hs', h1, h2.with (count_chain _)⟩

end

/-! ## What always holds -/

section
variable {S : Int → Prop} {N : Nat} {hs : List Home} {h : Home}
variable {code : Array Int} {room : List Nat → Mem → Nat → Bool}

theorem next_good (hS : ∀ z, Small z → S z) (hN : code.size ≤ N) (hN' : 2 ^ 32 ≤ N + 1)
    (hc : ∀ z ∈ code, S z) {t t' : State code room} (g : Good S N hs t.control t.mem) (hn : next t = some t') :
    ∃ hs', (Turn t.mem t'.mem hs hs' ∧ (t'.status = .running ∨ hs' = hs)) ∧ Good S N hs' t'.control t'.mem := by
  have key := tick_good (room := room) hS hN hN' hc g
  unfold next at hn
  split at hn
  · dsimp only at hn
    split at hn <;> cases hn
    · next e =>
      simp only [Ends, e] at key
      obtain ⟨hs', h1, h2⟩ := key
      exact ⟨hs', ⟨h1, .inl rfl⟩, h2⟩
    · exact ⟨hs, ⟨.stay, .inr rfl⟩, g⟩
    · exact ⟨hs, ⟨.stay, .inr rfl⟩, g⟩
  · cases hn

theorem good_start : Good S N [] (start code room).control (start code room).mem :=
  ⟨rfl, trivial, ⟨by simp [belowStack], .here (Nat.zero_le _), Nat.le_refl _, Nat.zero_le _, Nat.zero_le _,
    by simp⟩, ⟨Nat.zero_le _, by simp [start]⟩,
    ⟨by simp [start], by simp [start], by simp [start], by simp [start], by simp [start]⟩⟩

theorem reach_good (hS : ∀ z, Small z → S z) (hN : code.size ≤ N) (hN' : 2 ^ 32 ≤ N + 1)
    (hc : ∀ z ∈ code, S z) {t : State code room} (r : Reach (start code room) t) :
    ∃ hs, Good S N hs t.control t.mem :=
  r.keeps (I := fun t => ∃ hs, Good S N hs t.control t.mem)
    (fun hn ⟨_, g⟩ => let ⟨hs', _, g'⟩ := next_good hS hN hN' hc g hn; ⟨hs', g'⟩) ⟨[], good_start⟩

theorem reach_any {t : State code room} (r : Reach (start code room) t) :
    ∃ hs, Good (fun _ => True) (code.size + 2 ^ 32) hs t.control t.mem :=
  reach_good (fun _ _ => trivial) (by omega) (by omega) (fun _ _ => trivial) r

end

variable {code : Array Int} {room : List Nat → Mem → Nat → Bool}

/-- If the words of the code have 32 bits, so has every number that the machine comes to, also those
that are saved. Every reference is to a block. -/
theorem threads_fits (hc : ∀ z ∈ code, Small z) {t : State code room} (r : Reach (start code room) t) :
    Fits Small t.mem :=
  let ⟨_, g⟩ := reach_good (N := code.size + 2 ^ 32) (fun _ => id) (by omega) (by omega) hc r
  g.fits

/-- There is a next state until the machine has halted or trapped, whatever a program does to the
fields of its coroutines. -/
theorem threads_total {t : State code room}
    (r : Reach (start code room) t) (h : t.status = .running) :
    (next t).isSome := by
  obtain ⟨hs, g⟩ := reach_any r
  have key := tick_good (code := code) (room := room) (fun _ _ => trivial) (by omega) (by omega) (fun _ _ => trivial) g
  unfold next
  rw [h]
  unfold Ends at key
  dsimp only
  split <;> simp_all

/-- What `resume` leaves is not touched. Either the coroutine that was resumed has not come back, or
there was a state where it had: with the caller's stack, frames and `fp` as they were, one value more,
and the instruction after `resume` as the next. -/
theorem resume_returns {t t1 t' : State code room}
    (r : Reach (start code room) t) (hn : next t = some t1)
    (hl : t.control.chain.length < t1.control.chain.length)
    (r' : Reach t1 t') :
    ∃ a co s, t.mem.stack = a :: .ref co :: s ∧
      (t.control.chain.length < t'.control.chain.length ∨
        ∃ u v, Reach t1 u ∧ Reach u t' ∧
          u.control.chain = t.control.chain ∧
          u.mem.stack = v :: s ∧
          u.mem.fp = t.mem.fp ∧
          u.mem.frames = t.mem.frames ∧
          u.mem.pc = t.mem.pc + 1) := by
  obtain ⟨hs, g⟩ := reach_any r
  obtain ⟨hs1, ⟨turn, -⟩, g1⟩ := next_good (fun _ _ => trivial) (by omega) (by omega) (fun _ _ => trivial) g hn
  rw [g.chain, g1.chain, List.length_map, List.length_map] at hl
  cases turn with
  | stay => omega
  | back => simp at hl; omega
  | @into a s co _ hst =>
    refine ⟨a, co, s, hst, ?_⟩
    have key := r'.keeps (I := fun t' => Reach t1 t' ∧
        ((∃ above, Good (fun _ => True) (code.size + 2 ^ 32)
            (above ++ ⟨co, s, t.mem.fp, t.mem.frames, t.mem.pc + 1⟩ :: hs) t'.control t'.mem) ∨
        ∃ u v, Reach t1 u ∧ Reach u t' ∧ u.control.chain = t.control.chain ∧ u.mem.stack = v :: s ∧
          u.mem.fp = t.mem.fp ∧ u.mem.frames = t.mem.frames ∧ u.mem.pc = t.mem.pc + 1)) ?_
      ⟨.refl, .inl ⟨[], g1⟩⟩
    · rcases key.2 with ⟨above, g'⟩ | h
      · refine .inl ?_
        rw [g.chain, g'.chain]
        simp; omega
      · exact .inr h
    · rintro u u' hu ⟨r1, h⟩
      have r2 : Reach t1 u' := r1.trans (.step hu .refl)
      refine ⟨r2, ?_⟩
      rcases h with ⟨above, g'⟩ | ⟨w, v, h1, h2, h3⟩
      · obtain ⟨hs', ⟨turn, -⟩, g2⟩ :=
          next_good (fun _ _ => trivial) (by omega) (by omega) (fun _ _ => trivial) g' hu
        generalize hx : above ++ _ = l at turn
        cases turn with
        | stay => exact .inl ⟨above, hx ▸ g2⟩
        | into h => exact .inl ⟨_ :: above, by rw [List.cons_append, hx]; exact g2⟩
        | back h1 h2 h3 h4 =>
          cases above with
          | nil =>
            cases hx
            exact .inr ⟨u', _, r2, .refl, g2.chain.trans g.chain.symm, h1, h2, h3, h4⟩
          | cons a above =>
            cases hx
            exact .inl ⟨above, g2⟩
      · exact .inr ⟨w, v, h1, h2.trans (.step hu .refl), h3⟩

/-! ## A coroutine goes on where it was -/

theorem leave_saves {room : Mem → Nat → Bool} {h : Home} (ha : Above h.stack h.frames co m) (hn : Near N m)
    (hN : N < 2 ^ 32) (hz : z ≠ 0) (hco : h.co ≤ m.made) :
    Ends (fun _ => True) (leave room h.link z before v) m fun _ m' => ∃ b, m'.heap[h.co]? = some b ∧
      b.getD 0 (.num 0) = .num z ∧ part m'.heap b.toList = some (Part.of h.link m) := by
  simp only [leave, ends_bind, ends_own ha, ends_get, ends_ite, ends_trap, ends_set, back, ends_modify,
    ends_push]
  refine ⟨by simp, fun _ => ⟨fun _ => ⟨_, TreeMap.getElem?_insert_self, rfl, part_saved ?_ ?_ hz⟩, by simp⟩⟩
  · have hf := ha.local_
    refine ⟨?_, nested_down ha.frames.top, Nat.lt_of_le_of_lt hn.1 hN, fun f hf => ?_⟩
    · simp only [Part.of, top_length]; omega
    · simp only [Part.of, List.mem_map] at hf
      obtain ⟨f, hf, rfl⟩ := hf
      exact Nat.lt_of_le_of_lt (hn.2 f (top_mem hf)) hN
  · rw [TreeMap.getElem?_insert]
    have : h.link.co ≠ m.made + 1 := by simp only [Home.link]; omega
    simp [this]

/-- The coroutine is stopped when its turn is over. If what it has saved is put back on the same stack,
the machine is where it was, but for what others have done to memory and to the heap. -/
theorem stopped {t t' : State code room} (hc : code.size < 2 ^ 32)
    (r : Reach (start code room) t) (due : t.control.Due)
    (hn : next t = some t') (h : t'.status = .running) :
    ∃ l b p, t.control.chain = l :: t'.control.chain ∧
      t'.mem.heap[l.co]? = some b ∧
      b.getD 0 (.num 0) = .num 4 ∧
      part t'.mem.heap b.toList = some p ∧
      ∀ m' : Mem, m'.stack = bottom l.stack t.mem.stack →
        m'.frames = bottom l.frames t.mem.frames →
        p.on m' = { m' with
          stack := t.mem.stack, fp := t.mem.fp
          frames := t.mem.frames, pc := t.mem.pc } := by
  obtain ⟨hs, g⟩ := reach_good (S := fun _ => True) (N := 2 ^ 32 - 1) (fun _ _ => trivial) (by omega) (by omega)
    (fun _ _ => trivial) r
  have hk := g.chain
  cases hs with
  | nil => exact absurd hk due.2.1
  | cons h' hs =>
    rw [List.map_cons] at hk
    have hco := g.fits.made _ (g.above.heap h'.co List.mem_cons_self)
    have key := leave_saves (room := room (t.control.chain.map Link.co)) (z := 4) (before := t.mem) (v := .num 0)
      g.above g.near (by omega) (by decide) hco
    unfold next at hn
    split at hn
    · simp only [tick, due, ite_true] at hn
      split at hn
      · next k m' e =>
        cases hn
        simp only [stop, hk] at e
        have e : (do leave (room ((h'.link :: hs.map Home.link).map Link.co)) h'.link 4 (← get) (.num 0)
                     return { t.control with chain := hs.map Home.link, left := t.control.slice } : M Control)
            t.mem = .ok (k, m') := e
        have key : Ends (fun _ => True) (do
            leave (room ((h'.link :: hs.map Home.link).map Link.co)) h'.link 4 (← get) (.num 0)
            return { t.control with chain := hs.map Home.link, left := t.control.slice } : M Control) t.mem
            fun k m' => k.chain = hs.map Home.link ∧ ∃ b, m'.heap[h'.co]? = some b ∧
              b.getD 0 (.num 0) = .num 4 ∧ part m'.heap b.toList = some (Part.of h'.link t.mem) := by
          simp only [ends_bind, ends_get, ends_pure]
          rw [hk, List.map_cons] at key
          exact key.mono (fun _ h => h) fun _ _ h => ⟨trivial, h⟩
        simp only [Ends, e] at key
        obtain ⟨hk', b, h1, h2, h3⟩ := key
        have ho := g.above.owns
        exact ⟨h'.link, b, _, by rw [hk']; exact hk, h1, h2, h3, fun m' h4 h5 => on_of ho.2.2.2 ho.1 h4 h5⟩
      · cases hn; cases h
      · cases hn; cases h
      · cases hn
    · cases hn

/-! ## Turns -/

theorem ends_any {x : M α} {Q : α → Mem → Prop} (h : ∀ a m', Q a m') : Ends (fun _ => True) x m Q := by
  unfold Ends; split
  · exact h _ _
  · trivial

theorem code_slice {z : Int} (h : Op.ofCode z = some .slice) : z = 36 := by
  have key : ∀ n < 6, Op.all[n]? = some .slice → n = 4 := by decide
  unfold Op.ofCode at h
  split at h
  · cases h
  · have hn : z.toNat - 32 < 6 := (List.getElem?_eq_some_iff.mp h).1
    have := key _ hn h
    omega

/-- Only `SLICE` changes how much is left of the turn, if the same coroutines go on. -/
theorem instruction_same (h : code[m.pc]? ≠ some 36) :
    Ends (fun _ => True) (instruction code room k) m fun k' _ => k'.chain = k.chain → k' = k := by
  have longer {l : Link} {ls : List Link} : l :: ls ≠ ls := fun h => by simpa using congrArg List.length h
  simp only [instruction, ends_bind, ends_get]
  split
  · next op hop =>
    obtain ⟨z, hz, ho⟩ := Option.bind_eq_some_iff.mp hop
    simp only [ends_bind, ends_set]
    cases op with
    | slice => exact absurd (code_slice ho ▸ hz) h
    | coro =>
      simp only [Op.exec, ends_bind, ends_get]
      refine ends_any fun _ _ => ?_
      simp only [ends_ite, ends_bind, ends_trap, ends_set, ends_pure]
      exact ⟨fun _ => trivial, fun _ => ends_any fun _ _ => fun _ => trivial⟩
    | costate | tas =>
      simp only [Op.exec, ends_bind, ends_pure]
      repeat first | exact fun _ => rfl | exact fun _ => trivial | (refine ends_any fun _ _ => ?_)
    | resume =>
      simp only [Op.exec, resume, ends_bind]
      refine ends_any fun a _ => ends_any fun v _ => ends_any fun ⟨r, b⟩ _ => ?_
      simp only [ends_bind, ends_ite, ends_trap, ends_get]
      refine ⟨fun _ => trivial, fun _ => ⟨fun _ => trivial, fun _ => ?_⟩⟩
      split
      · trivial
      · simp only [ends_bind, ends_ite, ends_trap, ends_set, ends_pure]
        refine ⟨fun _ => trivial, fun _ => ⟨fun _ => trivial, fun _ => ⟨fun _ => ?_, fun _ h => ?_⟩⟩⟩
        · exact ends_any fun _ _ h => absurd h longer
        · exact absurd h longer
    | yield =>
      simp only [Op.exec]
      split
      · trivial
      · next hk =>
        simp only [ends_bind]
        refine ends_any fun _ _ => ends_any fun _ _ => ends_any fun _ _ => ?_
        exact fun h => absurd (h.trans hk).symm longer
  · split
    · simp only [ends_bind]; exact ends_any fun _ _ _ => rfl
    · next hk =>
      simp only [ends_ite, ends_bind]
      refine ⟨fun _ => ends_any fun _ _ h => absurd (h.trans hk).symm longer, fun _ => ends_any fun _ _ _ => rfl⟩

/-- What is left of a turn is never more than the time slice. -/
def Control.Fair (k : Control) : Prop := 0 < k.slice → k.chain ≠ [] → k.left ≤ k.slice

theorem count_fair {k : Control} (h : 0 < k.slice → k.chain ≠ [] → k.left ≤ k.slice + 1) : k.count.Fair := by
  unfold Control.count Control.Fair
  split
  · next h' => intro _ _; have := h h'.1 h'.2; dsimp only; omega
  · next h' => exact fun h1 h2 => absurd ⟨h1, h2⟩ h'

theorem instruction_fair (hk : k.Fair) : Ends (fun _ => True) (instruction code room k) m
    fun k' _ => 0 < k'.slice → k'.chain ≠ [] → k'.left ≤ k'.slice + 1 := by
  have same : 0 < k.slice → k.chain ≠ [] → k.left ≤ k.slice + 1 := fun h1 h2 => Nat.le_succ_of_le (hk h1 h2)
  have less {l : Link} {ls : List Link} (h : k.chain = l :: ls) : 0 < k.slice → ls ≠ [] → k.left ≤ k.slice + 1 :=
    fun h1 _ => same h1 (by simp [h])
  simp only [instruction, ends_bind, ends_get]
  split
  · next op _ =>
    simp only [ends_bind, ends_set]
    cases op with
    | coro =>
      simp only [Op.exec, ends_bind, ends_get]
      refine ends_any fun _ _ => ?_
      simp only [ends_ite, ends_bind, ends_trap, ends_set, ends_pure]
      exact ⟨fun _ => trivial, fun _ => ends_any fun _ _ => same⟩
    | costate | tas =>
      simp only [Op.exec, ends_bind, ends_pure]
      repeat first | exact same | (refine ends_any fun _ _ => ?_)
    | slice =>
      simp only [Op.exec, ends_bind]
      refine ends_any fun _ _ => ends_any fun _ _ => ?_
      simp only [ends_ite, ends_pure]
      exact ⟨fun _ => trivial, fun _ _ _ => Nat.le_refl _⟩
    | resume =>
      simp only [Op.exec, resume, ends_bind]
      refine ends_any fun a _ => ends_any fun v _ => ends_any fun ⟨r, b⟩ _ => ?_
      simp only [ends_bind, ends_ite, ends_trap, ends_get]
      refine ⟨fun _ => trivial, fun _ => ⟨fun _ => trivial, fun _ => ?_⟩⟩
      split
      · trivial
      · simp only [ends_bind, ends_ite, ends_trap, ends_set, ends_pure]
        exact ⟨fun _ => trivial, fun _ => ⟨fun _ => trivial, fun _ =>
          ⟨fun _ => ends_any fun _ _ _ _ => Nat.le_refl _, fun _ _ _ => Nat.le_refl _⟩⟩⟩
    | yield =>
      simp only [Op.exec]
      split
      · trivial
      · next h =>
        simp only [ends_bind, ends_pure]
        exact ends_any fun _ _ => ends_any fun _ _ => ends_any fun _ _ => less h
  · split
    · simp only [ends_bind]; exact ends_any fun _ _ => same
    · next h =>
      simp only [ends_ite, ends_bind]
      exact ⟨fun _ => ends_any fun _ _ => less h, fun _ => ends_any fun _ _ => same⟩

theorem fair {t : State code room} (r : Reach (start code room) t) : t.control.Fair := by
  refine r.keeps (I := fun t => t.control.Fair) (fun {t t'} hn h => ?_) (fun _ h => absurd rfl h)
  have key : Ends (fun _ => True) (tick code room t.control) t.mem fun k' _ => k'.Fair := by
    unfold tick
    split
    · unfold stop
      split
      · exact h
      · simp only [ends_bind, ends_get, ends_pure]
        exact ends_any fun _ _ _ _ => Nat.le_refl _
    · rw [ends_map]
      exact (instruction_fair h).mono (fun _ h => h) fun _ _ h => count_fair h
  change next t = some t' at hn
  unfold next at hn
  split at hn
  · dsimp only at hn
    split at hn <;> cases hn
    · next e => simpa only [Ends, e] using key
    · exact h
    · exact h
  · cases hn

theorem next_turn {t t' : State code room} (hn : next t = some t') (h0 : 0 < t.control.slice)
    (hc : t.control.chain ≠ []) (h1 : code[t.mem.pc]? ≠ some 36) (h2 : t'.status = .running)
    (h3 : t'.control.chain = t.control.chain) :
    0 < t.control.left ∧ t'.control = { t.control with left := t.control.left - 1 } := by
  have longer {l : Link} {ls : List Link} : l :: ls ≠ ls := fun h => by simpa using congrArg List.length h
  have key : Ends (fun _ => True) (tick code room t.control) t.mem fun k' _ => k'.chain = t.control.chain →
      0 < t.control.left ∧ k' = { t.control with left := t.control.left - 1 } := by
    unfold tick
    split
    · unfold stop
      split
      · next h => exact absurd h hc
      · next hk =>
        simp only [ends_bind, ends_get, ends_pure]
        exact ends_any fun _ _ h => absurd (h.trans hk).symm longer
    · next hd =>
      rw [ends_map]
      refine (instruction_same h1).mono (fun _ h => h) fun k' _ h h' => ?_
      rw [h (count_chain _ ▸ h')]
      refine ⟨Nat.pos_of_ne_zero fun h => hd ⟨h0, hc, h⟩, ?_⟩
      unfold Control.count
      rw [ite_eq_left ⟨h0, hc⟩]
  unfold next at hn
  split at hn
  · dsimp only at hn
    split at hn <;> cases hn
    · next e => simp only [Ends, e] at key; exact key h3
    · cases h2
    · cases h2
  · cases hn

/-- A coroutine is stopped after at most as many instructions as a time slice has, even if it never
yields: if the same coroutines are running after each of `n` steps in a row, and none of the steps was
a `SLICE`, then `n` is not more than that. -/
theorem turn {t : State code room} (r : Reach (start code room) t)
    (h0 : 0 < t.control.slice) (hc : t.control.chain ≠ []) (n : Nat)
    (h : ∀ i < n, code[(run i t).mem.pc]? ≠ some 36 ∧
      (run (i + 1) t).status = .running ∧
      (run (i + 1) t).control.chain = t.control.chain) :
    n ≤ t.control.slice := by
  refine Nat.le_trans ?_ (fair r h0 hc)
  induction n generalizing t with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases hn : next t with
    | none =>
      have h2 := (h 0 (Nat.succ_pos _)).2.1
      simp only [run, hn] at h2
      simpa [hn] using threads_total r h2
    | some t' =>
      have e (i) : run (i + 1) t = run i t' := by simp [run, hn]
      simp only [e] at h
      obtain ⟨h1, h2, h3⟩ := h 0 (Nat.succ_pos _)
      have h3 : t'.control.chain = t.control.chain := h3
      obtain ⟨h4, h5⟩ := next_turn hn h0 hc h1 h2 h3
      have := ih (t := t') (r.trans (.step hn .refl)) (by rw [h5]; exact h0) (by rw [h3]; exact hc)
        (fun i hi => by have := h (i + 1) (by omega); rw [e] at this; rw [h3]; exact this)
      rw [h5] at this
      dsimp only at this
      omega

/-! ## Programs without coroutines -/

/-- As a state of the machine that has no coroutines. -/
def State.plain (t : State code room) : Grow.State code (room []) true := ⟨t.mem, t.status⟩

theorem next_plain {t : State code room} (hk : t.control.chain = [])
    (h : t.status = .running → code[t.mem.pc]?.bind Op.ofCode = none) :
    (next t).map State.plain = Grow.next t.plain ∧ ∀ t', next t = some t' → t'.control.chain = [] := by
  have hd : ¬t.control.Due := fun h => h.2.1 hk
  unfold next Grow.next State.plain
  dsimp only
  cases hs : t.status with
  | running =>
    have : tick code room t.control t.mem = (do Grow.cycle code (room []) true; return t.control.count : M Control) t.mem := by
      simp only [tick, hd, ite_false, map_eq_pure_bind, instruction]
      simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind]
      rw [h hs, hk]
      simp only [StateT.bind, bind, Except.bind]
      cases Grow.cycle code (room []) true t.mem <;> rfl
    rw [this]
    simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
    cases he : Grow.cycle code (room []) true t.mem with
    | ok => exact ⟨rfl, fun _ h => by cases h; exact (count_chain _).trans hk⟩
    | error s => cases s <;> simp [hk] <;> (try rintro _ rfl) <;> first | rfl | exact hk
  | halted | trapped => simp

/-- A program that the verifier accepts does the same on this machine as on the one without
coroutines, step by step. So does every program that never comes to one of the new instructions. -/
theorem plain_same (h : ∀ m : Grow.State code (room []) true, Reach (Grow.start code (room []) true) m →
      m.status = .running → code[m.mem.pc]?.bind Op.ofCode = none) (k : Nat) :
    (run k (start code room)).plain = Grow.run k (Grow.start code (room []) true) := by
  suffices ∀ k (t : State code room), Reach (Grow.start code (room []) true) t.plain → t.control.chain = [] →
      (run k t).plain = Grow.run k t.plain from this k _ .refl rfl
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro t r hk
    obtain ⟨h1, h2⟩ := next_plain hk (h _ r)
    unfold run Grow.run
    rw [← h1]
    cases hn : next t with
    | none => rfl
    | some t' => exact ih t' (r.trans (.step (h1.symm.trans (by rw [hn]; rfl)) .refl)) (h2 t' hn)

theorem code_old {z : Int} {op : Op} (h : Op.ofCode z = some op) : Grow.Op.ofCode z = none := by
  unfold Op.ofCode at h
  split at h
  · cases h
  · unfold Grow.Op.ofCode
    rw [ite_eq_right (by omega)]
    exact List.getElem?_eq_none (by simp [Grow.Op.all]; omega)

theorem verified_plain (h : verify code = .ok table) (k : Nat) :
    (run k (start code room)).plain =
      Grow.run k (Grow.start code (room []) true) := by
  refine plain_same (fun m r hm => ?_) k
  cases ho : code[m.mem.pc]?.bind Op.ofCode with
  | none => rfl
  | some op =>
    obtain ⟨z, hz, ho⟩ := Option.bind_eq_some_iff.mp ho
    have hn : Grow.next m = some ⟨m.mem, .trapped .unknown⟩ := by
      have hs : m.mem.pc ≠ code.size := by have := (Array.getElem?_eq_some_iff.mp hz).1; omega
      have : cycle code (room []) true m.mem = .error (.trap .unknown) := by
        simp [cycle, word, trap, hz, hs, code_old ho, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
          Except.bind, set, StateT.set, pure, StateT.pure, StateT.lift, Except.pure, throw, throwThe, MonadExceptOf.throw]
      simp [Grow.next, hm, this]
    exact absurd (verified_safe h (r.trans (.step hn .refl)) rfl) (by decide)

end Proof.Grow.Threads
