import Book.Steps

/-!
# Answers to the exercises of chapter 3
-/

open Proof
open Language (Final)

/-! ## Never back to zero -/

namespace Book.Hail

theorem stays_positive (h : Reach n m) (start : 0 < n) : 0 < m := by
  refine h.keeps (I := fun n => 0 < n) ?_ start
  intro a b step positive
  have step : next a = some b := step
  unfold next at step
  split at step
  · cases step
  · split at step <;> cases step <;> omega

end Book.Hail

namespace Book.Sums

/-! ## Never stuck -/

theorem never_stuck (e : Exp) (h : Reach (e.compile, []) m) :
    Final m ∨ ∃ m', OpStep m m' := by
  obtain ⟨e', _, same⟩ := carriesOut.reach (start e) h
  by_cases more : ∃ m', OpStep m m'
  · exact .inr more
  · exact .inl (carriesOut.stop same fun m' s => more ⟨m', s⟩).1

/-! ## Steps and values -/

theorem steps_to_value (e : Exp) : Ev e (.num e.value) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  induction e with
  | num n => exact .refl
  | add a b ha hb =>
    have first : Reach (Exp.add a b) (.add (.num a.value) b) :=
      ha.map (C := (Exp.add · b)) Exp.Step.left
    have second : Reach (Exp.add (.num a.value) b)
        (.add (.num a.value) (.num b.value)) :=
      hb.map (C := Exp.add (.num a.value)) Exp.Step.right
    exact first.trans (second.trans (.step Exp.Step.add .refl))

end Book.Sums
