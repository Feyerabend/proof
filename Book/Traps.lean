import Grow.Check.File
import Grow.Proof.Verifier
import Book.Sums

/-!
# A machine with limits

The code of chapter 8 of the book: programs for the machine of *Growing a
Machine* as rows of numbers, sums that do not fit in 32 bits, and a proof that
the stack never grows too large. The machine is in `Grow/Proof/Machine.lean`.
-/

open Proof Proof.Grow

namespace Book.Traps

variable {code : Array Int} {room : Mem → Nat → Bool}

/-! ## Rows of numbers -/

/-- `n!` for the `n` that comes second. The function begins at 7. -/
def factorial (n : Int) : Array Int :=
  #[1, n, 17, 7, 1, 5, 0,
    15, 0, 7, 23, 15, 0, 15, 0, 1, 1, 3, 17, 7, 1, 4, 18,
    1, 1, 18]

def opName : Op → String
  | .halt  => "HALT"  | .push   => "PUSH"   | .add  => "ADD"
  | .sub   => "SUB"   | .mul    => "MUL"    | .print => "PRINT"
  | .jmp   => "JMP"   | .jz     => "JZ"     | .dup  => "DUP"
  | .drop  => "DROP"  | .swap   => "SWAP"   | .over => "OVER"
  | .rot   => "ROT"   | .lt     => "LT"     | .eq   => "EQ"
  | .load  => "LOAD"  | .store  => "STORE"  | .call => "CALL"
  | .ret   => "RET"   | .div    => "DIV"    | .mod  => "MOD"
  | .and   => "AND"   | .or     => "OR"     | .xor  => "XOR"
  | .loadm => "LOADM" | .storem => "STOREM" | .emit => "EMIT"
  | .new   => "NEW"   | .getf   => "GETF"   | .setf => "SETF"
  | .len   => "LEN"   | .calli  => "CALLI"

/-- The instructions with their positions, read from the beginning. -/
def list (code : Array Int) : IO Unit := do
  let mut i := 0
  while i < code.size do
    let n := toString i
    let some op := Op.ofCode code[i]! | IO.println s!"{n} ?"; return
    let more := (code.extract (i + 1) (i + 1 + op.operands)).toList
    IO.println (n ++ "".pushn ' ' (5 - n.length) ++
      " ".intercalate (opName op :: more.map toString))
    i := i + 1 + op.operands

/--
info: 0    PUSH 5
2    CALL 7 1
5    PRINT
6    HALT
7    LOAD 0
9    JZ 23
11   LOAD 0
13   LOAD 0
15   PUSH 1
17   SUB
18   CALL 7 1
21   MUL
22   RET
23   PUSH 1
25   RET
-/
#guard_msgs in
#eval list (factorial 5)

/-- What a program prints, and how it ends within 100000 steps. -/
def go (code : Array Int) : IO Unit := do
  let m := run 100000 (start code (hasRoom []) true)
  for x in m.mem.out.reverse do
    match x with
    | .number n => IO.println n
    | .byte b => IO.println s!"byte {b}"
  match m.status with
  | .running => IO.println "still running"
  | .halted => IO.println "halted"
  | .trapped w => IO.println s!"trap: {w.text} at {m.mem.pc}"

/--
info: 120
halted
-/
#guard_msgs in
#eval go (factorial 5)

/--
info: 1932053504
halted
-/
#guard_msgs in
#eval go (factorial 13)

/-- info: trap: stack overflow at 13 -/
#guard_msgs in
#eval go (factorial 1000)

/-- info: trap: stack overflow at 13 -/
#guard_msgs in
#eval go (factorial (-1))

/-- A block with two fields: 7 is put in the first, and read again. -/
def pair : Array Int :=
  #[1, 2, 27, 8, 1, 0, 1, 7, 29, 1, 0, 28, 5, 0]

/--
info: 7
halted
-/
#guard_msgs in
#eval go pair

/-! ## References -/

/-- info: trap: not a reference at 4 -/
#guard_msgs in
#eval go #[1, 1, 1, 0, 28, 5, 0]

/-- info: trap: index out of bounds at 5 -/
#guard_msgs in
#eval go #[1, 2, 27, 1, 2, 28, 5, 0]

/-! ## Sums in 32 bits -/

/-- info: -2147483648 -/
#guard_msgs in
#eval wrap (2147483647 + 1)

theorem wrap_add (a b : Int) :
    wrap (wrap a + wrap b) = wrap (a + b) := by
  simp [wrap]

/-! ## The sums of chapter 2 on this machine -/

open Book.Sums (Exp)

/-- The code: 1 is PUSH, and 2 is ADD. -/
def cells : Exp → List Int
  | .num n => [1, n]
  | .add a b => cells a ++ cells b ++ [2]

/-- The most places on the stack that the code uses. -/
def need : Exp → Nat
  | .num _ => 1
  | .add a b => max (need a) (need b + 1)

/-- Every number that is written in the sum has 32 bits. -/
def Short : Exp → Prop
  | .num n => Small n
  | .add a b => Short a ∧ Short b

/-- The numbers `is` stand at position `i` in the code. -/
def Has (code : Array Int) (i : Nat) (is : List Int) : Prop :=
  ∀ (k : Nat) (x : Int), is[k]? = some x → code[i + k]? = some x

theorem Has.left {is js : List Int} (h : Has code i (is ++ js)) :
    Has code i is := by
  intro k x hk
  have ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 hk
  exact h k x (by rw [List.getElem?_append_left lt]; exact hk)

theorem Has.right {is js : List Int} (h : Has code i (is ++ js)) :
    Has code (i + is.length) js := by
  intro k x hk
  rw [Nat.add_assoc]
  apply h _ x
  rw [List.getElem?_append_right (by omega)]
  simpa using hk

/-- The machine at position `i` with the stack `s`. -/
def here (m : Mem) (i : Nat) (s : List Value) : State code room true :=
  ⟨{ m with pc := i, stack := s }, .running⟩

/-- What an instruction does, as a step of the machine. -/
theorem step_of {m m' : Mem}
    (h : Ends (fun _ => False) (cycle code room true) m
      fun _ x => x = m') :
    Language.Step (⟨m, .running⟩ : State code room true)
      ⟨m', .running⟩ := by
  show next _ = _
  unfold Ends at h
  unfold next
  dsimp only
  split at h
  · next e => rw [e, h]
  · exact h.elim

/-- The machine reads a number and carries out its instruction. -/
theorem reads {m : Mem} (h : code[m.pc]? = some z)
    (known : Op.ofCode z = some op) :
    cycle code room true m =
      op.exec code room true { m with pc := m.pc + 1 } := by
  have ⟨lt, _⟩ := Array.getElem?_eq_some_iff.1 h
  have ne : m.pc ≠ code.size := Nat.ne_of_lt lt
  simp only [cycle, word, bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, Except.pure, ne, ite_false, h,
    set, StateT.set, StateT.pure, known]

theorem push_step {m : Mem} (h : Has code i [1, n])
    (free : s.length < 256) :
    Language.Step (here m i s : State code room true)
      (here m (i + 2) (.num n :: s)) := by
  have h0 : code[i]? = some 1 := h 0 1 rfl
  have h1 : code[i + 1]? = some n := h 1 n rfl
  apply step_of
  unfold Ends
  rw [reads (op := .push) h0 rfl]
  change Ends _ (Op.exec code room true .push) _ _
  simp only [Op.exec, operand, ends_bind, ends_word, ends_push, h1]
  simp [limit, free]

theorem add_step {m : Mem} (h : Has code i [2]) (free : s.length < 256)
    (own : m.fp ≤ s.length) :
    Language.Step
      (here m i (.num b :: .num a :: s) : State code room true)
      (here m (i + 1) (.num (wrap (a + b)) :: s)) := by
  have h0 : code[i]? = some 2 := h 0 2 rfl
  apply step_of
  unfold Ends
  rw [reads (op := .add) h0 rfl]
  change Ends _ (Op.exec code room true .add) _ _
  simp [Op.exec, binary, ends_push, ends_pop, ends_number, limit, free]
  omega

theorem print_step {m : Mem} (h : code[i]? = some 5)
    (own : m.fp ≤ s.length) :
    Language.Step (here m i (.num n :: s) : State code room true)
      (here { m with out := .number n :: m.out } (i + 1) s) := by
  apply step_of
  unfold Ends
  rw [reads (op := .print) h rfl]
  change Ends _ (Op.exec code room true .print) _ _
  simp [Op.exec, ends_pop, ends_number]
  omega

theorem halt_step {m : Mem} (h : code[i]? = some 0) :
    Language.Step (here m i s : State code room true)
      ⟨{ m with pc := i, stack := s }, .halted⟩ := by
  have stops : cycle code room true { m with pc := i, stack := s } =
      .error .halt := reads (op := .halt) h rfl
  show next _ = _
  simp [next, here, stops]

theorem sum_right {m : Mem} (e : Exp) (short : Short e)
    (h : Has code i (cells e)) (own : m.fp ≤ s.length)
    (free : s.length + need e ≤ 256) :
    Reach (here m i s : State code room true)
      (here m (i + (cells e).length) (.num (wrap e.value) :: s)) := by
  induction e generalizing i s with
  | num n =>
    rw [Exp.value, wrap_id short]
    exact .step (push_step h free) .refl
  | add a b ha hb =>
    simp only [need] at free
    have left := ha short.1 h.left.left own (by omega)
    have right := hb (s := .num (wrap a.value) :: s) short.2 h.left.right
      (by simp; omega) (by simp; omega)
    refine left.trans (right.trans (.step (b := here m _ _)
      (add_step ?_ (by omega) own) ?_))
    · simpa [Nat.add_assoc] using h.right
    · rw [wrap_add]
      simp only [cells, List.length_append, List.length_singleton,
        Nat.add_assoc, Exp.value]
      exact .refl

/-- Sums that end with 1: 1 + (1 + (1 + ... )), with `n` plus signs. -/
def deep : Nat → Exp
  | 0 => .num 1
  | n + 1 => .add (.num 1) (deep n)

/-- The whole program: the sum, PRINT and HALT. -/
def program (e : Exp) : Array Int := (cells e ++ [5, 0]).toArray

/--
info: 6
halted
-/
#guard_msgs in
#eval go (program Sums.sample)

/--
info: 256
halted
-/
#guard_msgs in
#eval go (program (deep 255))

/-- info: trap: stack overflow at 512 -/
#guard_msgs in
#eval go (program (deep 256))

/-- 2147483647 + 1 - 1: the first sum does not fit, the whole does. -/
def there_and_back : Exp :=
  .add (.add (.num 2147483647) (.num 1)) (.num (-1))

/--
info: 2147483647
halted
-/
#guard_msgs in
#eval go (program there_and_back)

theorem program_has (e : Exp) :
    Has (program e) 0 (cells e ++ [5, 0]) := by
  intro k x hk
  simpa [program] using hk

theorem program_right (e : Exp) (short : Short e) (free : need e ≤ 256) :
    ∃ m, Ev (start (program e) room true) m ∧
      m.status = .halted ∧ m.mem.out = [.number (wrap e.value)] := by
  have has := program_has e
  have h5 : (program e)[(cells e).length]? = some 5 := by
    simp [program]
  have h0 : (program e)[(cells e).length + 1]? = some 0 := by
    simp [program]
  have sum := sum_right (room := room) (m := {}) (s := []) e short
    has.left (Nat.le_refl 0) (by simpa using free)
  have print := print_step (room := room) (m := {}) (s := [])
    (i := 0 + (cells e).length) (n := wrap e.value) (by simpa using h5)
    (Nat.le_refl 0)
  refine ⟨_, ⟨?_, (sum.trans (.step print
    (.step (halt_step (by simpa using h0)) .refl)))⟩, rfl, rfl⟩
  exact nofun

/-! ## Never too much -/

/-- The stack and the frames stay within their limits. -/
def Room (m : Mem) : Prop :=
  m.stack.length ≤ 256 ∧ m.frames.length ≤ 256

theorem cycle_room {m : Mem} (h : Room m) :
    Ends (fun _ => True) (cycle code room true) m
      fun _ m' => Room m' := by
  obtain ⟨h1, h2⟩ := h
  simp only [cycle, ends_bind, ends_get, ends_ite, ends_trap, ends_word]
  refine ⟨fun _ => trivial, fun _ => ⟨fun z _ => ?_, fun _ => trivial⟩⟩
  cases Op.ofCode z with
  | none => trivial
  | some op =>
    cases op <;> simp only [Op.exec]
    case ret =>
      simp only [ends_bind, ends_get]
      split
      · simp
      · simp_all [Room, ends_push, ends_pop, limit]
        intros; omega
    all_goals
      simp only [binary, divide, enter, operand, field, location, check,
        ends_bind, ends_word, ends_address, ends_push, ends_pop,
        ends_place, ends_number, ends_block, ends_get, ends_set,
        ends_ite, ends_trap, ends_throw, ends_pure,
        ends_modify, ite_true, limit]
      repeat' first | trivial | intro _ | apply And.intro
      all_goals simp_all [Room]
      all_goals omega

theorem step_room {m m' : State code room true}
    (step : Language.Step m m') (h : Room m.mem) : Room m'.mem := by
  have key := cycle_room (code := code) (room := room) h
  have step : next m = some m' := step
  unfold next at step
  split at step
  · split at step <;> cases step
    · next e => simpa only [Ends, e] using key
    · exact h
    · exact h
  · cases step

theorem always_room {m : State code room true}
    (run : Reach (start code room true) m) : Room m.mem :=
  run.keeps (I := fun m => Room m.mem) step_room
    ⟨Nat.zero_le _, Nat.zero_le _⟩

/-! ## Round and round -/

/-- JMP 0. -/
def round : Array Int := #[6, 0]

theorem round_step :
    Language.Step (start round room true) (start round room true) := rfl

theorem never_done (m : State round room true) :
    ¬ Ev (start round room true) m := by
  intro ⟨final, run⟩
  have same := run.keeps (I := fun m => m = start round room true)
    (fun step h => by
      subst h
      exact Language.det step round_step)
    rfl
  subst same
  exact final rfl

end Book.Traps
