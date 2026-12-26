/-!
# Two ways to enter a function

The code of chapter 1 of the book: the names that the body of a function can
see, put in the right order and in the wrong one, and exactly when it matters.
It uses nothing from the rest of the repository.
-/

namespace Book.Names

/-- What a name can stand for: a number, or a function. -/
inductive Value where
  | num (n : Int)
  | function (name : String)
  deriving DecidableEq, Repr

/-- The value of a name. The first pair with that name counts. -/
def look (y : String) : List (String × Value) → Option Value
  | [] => none
  | (x, v) :: rest => if y = x then some v else look y rest

/-- The names in the body of `f(x)`, when it is called with `v`. -/
def enter (f x : String) (v : Value) : List (String × Value) :=
  [(x, v), (f, .function f)]

/-- The same, in the wrong order. -/
def enterWrong (f x : String) (v : Value) : List (String × Value) :=
  [(f, .function f), (x, v)]

/-- info: some (Book.Names.Value.num 7) -/
#guard_msgs in
#eval look "n" (enterWrong "double" "n" (.num 7))

/-- info: some (Book.Names.Value.function "double") -/
#guard_msgs in
#eval look "double" (enterWrong "double" "n" (.num 7))

/-- Do the two agree about `f(x)`, called with `n`? -/
def agree (f x : String) (n : Int) : Bool :=
  look x (enter f x (.num n)) = look x (enterWrong f x (.num n)) ∧
  look f (enter f x (.num n)) = look f (enterWrong f x (.num n))

/-- A hundred functions, each with a hundred parameters. -/
def manyTests : Bool :=
  (List.range 100).all fun i => (List.range 100).all fun j =>
    agree s!"f{i}" s!"x{j}" (i * j)

/-- info: true -/
#guard_msgs in
#eval manyTests

/-- info: false -/
#guard_msgs in
#eval agree "f" "f" 7

/-- The order matters when the two names are the same, and only then. -/
theorem same_iff (f x : String) (n : Int) :
    (∀ y, look y (enter f x (.num n)) = look y (enterWrong f x (.num n)))
      ↔ f ≠ x := by
  constructor
  · intro h same
    have h := h x
    simp [look, enter, enterWrong, same] at h
  · intro differ y
    simp only [look, enter, enterWrong]
    by_cases hx : y = x <;> by_cases hf : y = f <;> simp_all

/-! ## An answer to an exercise -/

/-- At least as big as both, and not the bigger of the two. -/
def tooBig (a b : Int) : Int := max a b + 1

theorem tooBig_ok (a b : Int) : a ≤ tooBig a b ∧ b ≤ tooBig a b := by
  unfold tooBig
  omega

end Book.Names
