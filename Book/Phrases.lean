/-!
# Lean, as much as is needed here

The code of appendix A of the book: small examples of what the definitions,
claims and proofs in the other chapters are written with.
-/

namespace Book.Phrases

/-! ## Definitions -/

/-- Twice a number. -/
def twice (n : Nat) : Nat := n + n

/-- info: 42 -/
#guard_msgs in
#eval twice 21

/-- Uses a function two times. -/
def again (f : α → α) (a : α) : α := f (f a)

/-- info: 16 -/
#guard_msgs in
#eval again (fun n => n + 3) 10

/-- A lamp. -/
inductive Lamp where
  | off
  | on (watts : Nat)

/-- How much a lamp uses. -/
def Lamp.uses (l : Lamp) : Nat :=
  match l with
  | .off => 0
  | .on w => w

/-- info: 40 -/
#guard_msgs in
#eval (Lamp.on 40).uses

/-- A room has a lamp and a number of chairs. -/
structure Room where
  lamp : Lamp
  chairs : Nat

/-- The same room in the dark. -/
def Room.dark (r : Room) : Room := { r with lamp := .off }

/-- info: 6 -/
#guard_msgs in
#eval (Room.dark ⟨.on 40, 6⟩).chairs

/-! ## Claims -/

/-- A number is even if it is made in one of these ways. -/
inductive Even : Nat → Prop where
  | zero : Even 0
  | step : Even n → Even (n + 2)

/-- An implication is a function, and a proof is an argument to it. -/
theorem four : Even 4 := .step (.step .zero)

/-- From a proof of "and" we may take the halves. -/
theorem swap (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩

/-! ## Proofs -/

/-- An "or" gives two cases. -/
theorem other (h : p ∨ q) : q ∨ p := by
  cases h with
  | inl hp => exact .inr hp
  | inr hq => exact .inl hq

/--
error: unsolved goals
case step
n m : Nat
hm : Even m
k : Nat
hk : Even k
ih : Even (k + m)
⊢ Even (k + 2 + m)
-/
#guard_msgs in
theorem add_try (hn : Even n) (hm : Even m) : Even (n + m) := by
  induction hn with
  | zero =>
    rw [Nat.zero_add]
    exact hm
  | @step k hk ih =>
    skip

/-- The sum of two even numbers is even. -/
theorem add (hn : Even n) (hm : Even m) : Even (n + m) := by
  induction hn with
  | zero =>
    rw [Nat.zero_add]
    exact hm
  | @step k hk ih =>
    have h : k + 2 + m = k + m + 2 := by omega
    rw [h]
    exact .step ih

/-- An even number is twice another. -/
theorem half (h : Even n) : ∃ k, n = 2 * k := by
  induction h with
  | zero => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by omega⟩

/-- Twice a number is even. -/
theorem double (k : Nat) : Even (2 * k) := by
  induction k with
  | zero => exact .zero
  | succ k ih => exact .step ih

/-- The two say the same. -/
theorem even_iff : Even n ↔ ∃ k, n = 2 * k := by
  constructor
  · intro h
    exact half h
  · rintro ⟨k, rfl⟩
    exact double k

/-- No way of making an even number gives 1. -/
theorem one : ¬ Even 1 := by
  intro h
  cases h

/-- The larger of two numbers. -/
def larger (a b : Nat) : Nat := if a ≤ b then b else a

/-- It is at least as large as both. -/
theorem larger_ge : a ≤ larger a b ∧ b ≤ larger a b := by
  unfold larger
  split
  · exact ⟨by assumption, Nat.le_refl b⟩
  · constructor <;> omega

/-! ## Asking Lean -/

/-- info: Book.Phrases.half {n : Nat} (h : Even n) : ∃ k, n = 2 * k -/
#guard_msgs in
#check half

/--
info: 'Book.Phrases.half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms half

end Book.Phrases
