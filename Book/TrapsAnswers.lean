import Book.Traps

/-!
# Answers to the exercises of chapter 8
-/

open Proof Proof.Grow

namespace Book.Traps

variable {code : Array Int} {room : Mem → Nat → Bool}

/-! ## By hand -/

/-- PUSH 3, DUP, PRINT, PUSH 1, SUB, DUP, JZ 12, JMP 2, HALT. -/
def count : Array Int := #[1, 3, 8, 5, 1, 1, 3, 8, 7, 12, 6, 2, 0]

/--
info: 3
2
1
halted
-/
#guard_msgs in
#eval go count

/--
info: 0    PUSH 3
2    DUP
3    PRINT
4    PUSH 1
6    SUB
7    DUP
8    JZ 12
10   JMP 2
12   HALT
-/
#guard_msgs in
#eval list count

/--
info: 0
halted
-/
#guard_msgs in
#eval go (factorial 127)

/-- info: trap: stack overflow at 13 -/
#guard_msgs in
#eval go (factorial 128)

/-! ## Two ways to compare -/

/-- Is `a` less than `b`? It asks if `a - b` is negative. -/
def lessBySub (a b : Int) : Bool := wrap (a - b) < 0

/-- info: false -/
#guard_msgs in
#eval lessBySub (-2147483648) 1

theorem less_by_sub (ha : 0 ≤ a ∧ Small a) (hb : 0 ≤ b ∧ Small b) :
    lessBySub a b = decide (a < b) := by
  unfold Small at ha hb
  unfold lessBySub
  rw [wrap_id (by omega)]
  exact decide_eq_decide.2 (by omega)

/-! ## A trap changes nothing -/

theorem trap_keeps {m m' : State code room true}
    (step : Language.Step m m') (h : m'.status = .trapped w) :
    m'.mem = m.mem := by
  have step : next m = some m' := step
  unfold next at step
  split at step
  · split at step <;> cases step
    · cases h
    · rfl
    · rfl
  · cases step

/-! ## What is printed stays printed -/

theorem cycle_out {m : Mem} :
    Ends (fun _ => True) (cycle code room true) m
      fun _ m' => ∃ new, m'.out = new ++ m.out := by
  have same : ∃ new, m.out = new ++ m.out := ⟨[], rfl⟩
  have more (x : Out) : ∃ new, x :: m.out = new ++ m.out := ⟨[x], rfl⟩
  simp only [cycle, ends_bind, ends_get, ends_ite, ends_trap, ends_word]
  refine ⟨fun _ => trivial, fun _ => ⟨fun z _ => ?_, fun _ => trivial⟩⟩
  cases Op.ofCode z with
  | none => trivial
  | some op =>
    cases op <;> simp only [Op.exec]
    case ret =>
      simp only [ends_bind, ends_get]
      split
      · trivial
      · simp only [ends_bind, ends_get, ends_pop, ends_ite, ends_throw,
          ends_set, ends_push]
        simp
    all_goals
      simp only [binary, divide, enter, operand, field, location, check,
        ends_bind, ends_word, ends_address, ends_push, ends_pop,
        ends_place, ends_number, ends_block, ends_get, ends_set,
        ends_ite, ends_trap, ends_throw, ends_pure,
        ends_modify, ite_true]
      repeat' first
        | trivial | exact same | exact more _ | intro _ | apply And.intro

theorem stays_printed {m m' : State code room true}
    (step : Language.Step m m') :
    ∃ new, m'.mem.out = new ++ m.mem.out := by
  have key := cycle_out (code := code) (room := room) (m := m.mem)
  have step : next m = some m' := step
  unfold next at step
  split at step
  · split at step <;> cases step
    · next e => simpa only [Ends, e] using key
    · exact ⟨[], rfl⟩
    · exact ⟨[], rfl⟩
  · cases step

end Book.Traps
