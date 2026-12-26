import Book.Same

/-! Answers to the exercises of chapter 21. -/

namespace Book.Same
open Proof.Identity Cubical

def extra : Iso Nat (Option Nat) where
  to n := match n with
    | 0 => none
    | n + 1 => some n
  inv x := match x with
    | none => 0
    | some n => n + 1
  to_inv x := by cases x <;> rfl
  inv_to n := by cases n <;> rfl

def plus : Option Nat → Option Nat → Option Nat :=
  move extra (· + ·)

/-- info: [some 2, some 4] -/
#guard_msgs in
#eval [plus none (some 2), plus (some 1) (some 2)]

theorem no_move (ua : {A B : Type} → Iso A B → Id A B) (b : Bool) :
    transport (ua notIso) b = b := by
  rw [uip (ua notIso) (.refl Bool)]
  rfl

def walks := include_str "programs/walks.cub"
def halfway := include_str "programs/halfway.cub"

/--
info: inl zero : Sum Nat Nat
inr (succ zero) : Sum Nat Nat
inl zero : Sum Nat Nat
false : Bool
-/
#guard_msgs in
#eval walk [equivalence, moved, whole, circle, turns] walks

/--
info: half: accepted
inl zero : Sum Nat Nat
at_once: rejected
  type error: the end of the path is <i0> loop (i0 ∧ ~i0)
    but should be <i0> base
shrink: accepted
-/
#guard_msgs in
#eval walk [equivalence, moved, whole, circle, turns] halfway

end Book.Same
