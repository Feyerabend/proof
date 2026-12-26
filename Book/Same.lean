import Book.Proofs
import Lcore.Cubical.Check
import Lcore.Proof.Consistency
import Lcore.Proof.Identity

/-!
# When equal things are the same

The code of chapter 21 of the book: moving a theorem from one type to another
by hand, why Lean cannot treat two types that hold the same as equal, and what
the cubical kernel says about some files. The kernel is in `Lcore/Cubical`.
-/

namespace Book.Same
open Proof.Identity Cubical

/-! ## By hand -/

def move (e : Iso A B) (f : A → A → A) : B → B → B :=
  fun x y => e.to (f (e.inv x) (e.inv y))

/-- info: [true, true, true, false] -/
#guard_msgs in
#eval [move notIso and true true, move notIso and true false,
  move notIso and false true, move notIso and false false]

theorem move_and : move notIso and = or := by
  funext x y; cases x <;> cases y <;> rfl

theorem move_comm (e : Iso A B) (f : A → A → A)
    (h : ∀ x y, f x y = f y x) :
    ∀ x y, move e f x y = move e f y x := by
  intro x y
  simp only [move, h (e.inv x)]

theorem or_comm (x y : Bool) : or x y = or y x := by
  rw [← move_and]
  exact move_comm notIso and Bool.and_comm x y

/-! ## With an equality -/

theorem carry (h : A = B) (P : Type → Prop) : P A → P B := by
  intro p
  rw [← h]
  exact p

theorem only_one {a b : A} (p q : a = b) : p = q :=
  rfl

/-! ## The cubical kernel -/

def step (s : St) (command : String) :
    Except String (Option (String × String) × St) := do
  (run (← parse command)).run s

/-- Runs the commands. What is printed is for the last file only. -/
def walk (before : List String) (file : String) : IO Unit := do
  let mut s : St := {}
  for old in before do
    for c in commands old do
      if let .ok (_, s') := step s c then s := s'
  for c in commands file do
    let name := ((c.drop 5).takeWhile (· != ' ')).toString
    match step s c with
    | .ok (none, s') =>
      s := s'
      IO.println s!"{name}: accepted"
    | .ok (some (value, type), s') =>
      s := s'
      IO.println s!"{value} : {type}"
    | .error why => do
      IO.println s!"{name}: rejected"
      IO.println ("  " ++ if why.length ≤ 70 then why else
        why.replace " but should be" "\n    but should be")

def equivalence := include_str "../Lcore/Cubical/tests/equivalence.cub"
def roads := include_str "programs/roads.cub"
def moved := include_str "programs/moved.cub"
def commute := include_str "programs/commute.cub"
def andor := include_str "programs/andor.cub"
def whole := include_str "programs/whole.cub"
def circle := include_str "programs/circle.cub"
def turns := include_str "programs/turns.cub"
def real := include_str "programs/real.cub"

/--
info: stay: accepted
back: accepted
pointwise: accepted
back_back: accepted
wrong: rejected
  type error: the end of the path is true but should be false
all_stay: rejected
  type error: the end of the path is p but should be <i3> a
-/
#guard_msgs in
#eval walk [] roads

/--
info: ua: accepted
not: accepted
not_not: accepted
turn: accepted
along: accepted
false : Bool
true : Bool
-/
#guard_msgs in
#eval walk [equivalence] moved

/--
info: Combine: accepted
moved: accepted
true : Bool
true : Bool
true : Bool
false : Bool
-/
#guard_msgs in
#eval walk [equivalence, moved, commute] andor

/--
info: up_down: accepted
down_up: accepted
step: accepted
-/
#guard_msgs in
#eval walk [equivalence, moved, whole] circle

/--
info: Loop: accepted
round: accepted
join: accepted
over: accepted
turns: accepted
inl zero : Sum Nat Nat
inl (succ zero) : Sum Nat Nat
inl (succ (succ zero)) : Sum Nat Nat
inr zero : Sum Nat Nat
-/
#guard_msgs in
#eval walk [equivalence, moved, whole, circle] turns

/--
info: one_zero: accepted
real: accepted
-/
#guard_msgs in
#eval walk [equivalence, moved, whole, circle, turns] real

/-! ## Points of the interval -/

/-- `i ∧ ~i` -/
def middle : IExp := .and (.var 0) (.neg (.var 0))

/-- info: false -/
#guard_msgs in
#eval Nf.eq (middle.nf .var) (IExp.zero.nf .var)

/-- info: true -/
#guard_msgs in
#eval Nf.eq ((IExp.neg (.neg middle)).nf .var) (middle.nf .var)

end Book.Same
