import Book.TurnsAnswers
import Book.Stuck

/-!
# Answers to the exercises of chapter 14
-/

open Proof Proof.Lark

namespace Book.Stuck
open Term

/-! ## Refused for nothing -/

/-- The bad part is in the branch that is not taken. -/
def careful : Term :=
  test (truth true) (num 1) (add (num 1) (truth true))

/-- info: none -/
#guard_msgs in
#eval careful.kind

/--
info: (if true then 1 else (1 + true))
1
-/
#guard_msgs in
#eval careful.run

/-! ## A better promise, and after one that cannot be kept -/

/--
info: exact: accepted
above: accepted
never: accepted
odd: accepted
-/
#guard_msgs in
#eval verdicts (include_str "programs/further.lark")

/-! ## The first gives the second -/

/-- If `e` comes to a number, all it comes to on the way is on that way. -/
theorem on_the_way {e e' : Expr [] .int} (h : Proof.Reach e e')
    (a : Proof.Reach e (.litInt n)) : Proof.Reach e' (.litInt n) := by
  obtain ⟨_, h⟩ := h
  induction h with
  | refl => exact a
  | cons s _ ih =>
    obtain ⟨_, a⟩ := a
    cases a with
    | refl => cases s
    | cons s' a => cases Step.det s s'; exact ih ⟨_, a⟩

theorem keeps_of_delivers (h : Delivers p e) : Keeps p e := by
  intro e' r
  obtain ⟨n, a, hp⟩ := h
  obtain ⟨_, a⟩ := on_the_way r a
  cases a with
  | refl => exact .inl ⟨n, rfl, hp⟩
  | cons s _ => exact .inr ⟨_, s⟩

/-! ## Good for a while -/

/-- info: "6 after 18 steps" -/
#guard_msgs in
#eval answer 100 (sum 3)
