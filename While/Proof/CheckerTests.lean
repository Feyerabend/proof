import While.Proof.Checker

/-!
# The While checker on programs

First come programs that the checker accepts. Each is also run. Then come faulty ones, with what
the checker says about them, and last the limits: true promises that the arithmetic cannot show.
-/

namespace Proof.While.Tests

/-! ## Notation -/

local instance : OfNat (Exp Name) n := ⟨.lit n⟩
local instance : Coe String (Exp Name) := ⟨.var⟩
local instance : Add (Exp Name) := ⟨.add⟩
local instance : Sub (Exp Name) := ⟨.sub⟩
local instance : Mul (Exp Name) := ⟨.mul⟩

local infix:50 " ≤' " => Cond.le
local infix:50 " <' " => Cond.lt
local infix:50 " =' " => Cond.eq
local infixr:35 " ∧' " => Cond.and
local infixr:30 " ∨' " => Cond.or
local infix:20 " ≔ " => Com.assign
local infixr:15 " ;; " => Com.seq

def n : Exp Name := "n"
def i : Exp Name := "i"
def j : Exp Name := "j"
def s : Exp Name := "s"
def a : Exp Name := "a"
def b : Exp Name := "b"
def x : Exp Name := "x"
def y : Exp Name := "y"
def q : Exp Name := "q"
def r : Exp Name := "r"

/-- The store with these values, and 0 for the other variables. -/
def store (vs : List (Name × Int)) : Store := fun x => (vs.lookup x).getD 0

/-- Runs a program and gives the values of some variables at the end. -/
def answer (p : Spec) (vs : List (Name × Int)) (xs : List Name) : Option (List Int) :=
  (run 10000 p.body (store vs)).map fun σ => xs.map σ

/-- Checked, and with a measure in every loop. -/
def good (p : Spec) : Bool := p.check && p.body.total

/-- What the checker cannot show, by name. -/
def missing (p : Spec) : List String := p.left.map (·.why)

/-! ## Programs without loops -/

def max : Spec where
  pre  := .tt
  body := .ite (a ≤' b) ("r" ≔ b) ("r" ≔ a)
  post := a ≤' r ∧' b ≤' r ∧' (r =' a ∨' r =' b)

/-- `a` and `b` are not assigned to, so they still have the values from the start. -/
def swap : Spec where
  pre  := x =' a ∧' y =' b
  body := "x" ≔ x + y;; "y" ≔ x - y;; "x" ≔ x - y
  post := x =' b ∧' y =' a

#guard good max && good swap
#guard answer max [("a", 3), ("b", 8)] ["r"] = some [8]
#guard answer swap [("x", 3), ("y", 8)] ["x", "y"] = some [8, 3]

/-! ## Loops -/

/-- `s = 1 + 2 + … + n` -/
def sum : Spec where
  pre  := 0 ≤' n
  body := "i" ≔ 0;; "s" ≔ 0;;
    .loop (i <' n) (0 ≤' i ∧' i ≤' n ∧' 2 * s =' i * (i + 1)) (some (n - i))
      ("i" ≔ i + 1;; "s" ≔ s + i)
  post := 2 * s =' n * (n + 1)

/-- Multiplication by adding `b` as many times as `a` says. -/
def product : Spec where
  pre  := 0 ≤' a
  body := "i" ≔ 0;; "r" ≔ 0;;
    .loop (i <' a) (i ≤' a ∧' r =' i * b) (some (a - i)) ("r" ≔ r + b;; "i" ≔ i + 1)
  post := r =' a * b

/-- Division with a remainder, by subtracting. -/
def divide : Spec where
  pre  := 0 ≤' a ∧' 0 <' b
  body := "q" ≔ 0;; "r" ≔ a;;
    .loop (b ≤' r) (0 ≤' r ∧' a =' q * b + r) (some r) ("r" ≔ r - b;; "q" ≔ q + 1)
  post := a =' q * b + r ∧' 0 ≤' r ∧' r <' b

/-- The square root rounded down. The odd numbers `y` add up to the squares `x`. -/
def root : Spec where
  pre  := 0 ≤' n
  body := "r" ≔ 0;; "x" ≔ 1;; "y" ≔ 1;;
    .loop (x ≤' n) (0 ≤' r ∧' r * r ≤' n ∧' x =' (r + 1) * (r + 1) ∧' y =' 2 * r + 1)
      (some (n - x)) ("r" ≔ r + 1;; "y" ≔ y + 2;; "x" ≔ x + y)
  post := r * r ≤' n ∧' n <' (r + 1) * (r + 1)

/-- A loop in a loop. The inner invariant says nothing about `i ≤ n`, nor that `n - i` has
become smaller, since the inner loop leaves `i` and `n` alone. -/
def nested : Spec where
  pre  := 0 ≤' n
  body := "i" ≔ 0;; "s" ≔ 0;;
    .loop (i <' n) (i ≤' n ∧' s =' i * n) (some (n - i))
      ("i" ≔ i + 1;; "j" ≔ 0;;
        .loop (j <' n) (j ≤' n ∧' s =' (i - 1) * n + j) (some (n - j)) ("s" ≔ s + 1;; "j" ≔ j + 1))
  post := s =' n * n

/-- Euclid's algorithm by subtraction. That the answer divides both numbers cannot be written
as a condition here, only that it is positive and no larger than either of them. -/
def euclid : Spec where
  pre  := 0 <' a ∧' 0 <' b
  body := "x" ≔ a;; "y" ≔ b;;
    .loop (.not (x =' y)) (0 <' x ∧' 0 <' y ∧' x ≤' a ∧' y ≤' b) (some (x + y))
      (.ite (x <' y) ("y" ≔ y - x) ("x" ≔ x - y))
  post := x =' y ∧' 0 <' x ∧' x ≤' a ∧' x ≤' b

#guard good sum && good product && good divide && good root && good nested && good euclid
#guard answer sum [("n", 10)] ["s"] = some [55]
#guard answer product [("a", 6), ("b", -7)] ["r"] = some [-42]
#guard answer divide [("a", 17), ("b", 5)] ["q", "r"] = some [3, 2]
#guard answer root [("n", 80)] ["r"] = some [8]
#guard answer nested [("n", 7)] ["s"] = some [49]
#guard answer euclid [("a", 84), ("b", 36)] ["x"] = some [12]

/-- What a yes gives, for one of them. -/
theorem divide_ok (σ : Store) (ha : 0 ≤ σ "a") (hb : 0 < σ "b") :
    ∃ σ', Ev (divide.body, σ) (Com.skip, σ') ∧
      σ' "a" = σ' "q" * σ' "b" + σ' "r" ∧ 0 ≤ σ' "r" ∧ σ' "r" < σ' "b" ∧
      σ' "a" = σ "a" ∧ σ' "b" = σ "b" := by
  obtain ⟨σ', e, h⟩ := check_total (p := divide) (σ := σ) (by decide +kernel) (by decide +kernel)
    (show (decide (0 ≤ σ "a") && !decide (σ "b" ≤ 0)) = true by simpa using ⟨ha, hb⟩)
  have h : σ' "a" = σ' "q" * σ' "b" + σ' "r" ∧ 0 ≤ σ' "r" ∧ σ' "r" < σ' "b" := by
    change ((decide (σ' "a" = σ' "q" * σ' "b" + σ' "r") &&
      (decide (0 ≤ σ' "r") && !decide (σ' "b" ≤ σ' "r"))) = true) at h
    simpa using h
  have same := Reach.agree e.2
  exact ⟨σ', e, h.1, h.2.1, h.2.2, same "a" (by simp [divide, Com.sets]), same "b" (by simp [divide, Com.sets])⟩

/-! ## A loop without a measure -/

/-- This never halts, so the promise is kept: nothing is said about programs that run for ever.
There is no measure, so `check_total` does not apply. -/
def forever : Spec where
  pre  := .tt
  body := .loop .tt .tt none .skip
  post := 1 =' 0

#guard forever.check && !forever.body.total

/-! ## Faulty programs -/

/-- The loop runs once too often. -/
def sumTooFar : Spec := { sum with
  body := "i" ≔ 0;; "s" ≔ 0;;
    .loop (i ≤' n) (0 ≤' i ∧' i ≤' n ∧' 2 * s =' i * (i + 1)) (some (n - i))
      ("i" ≔ i + 1;; "s" ≔ s + i) }

/-- The two lines in the loop have changed places. -/
def sumWrongOrder : Spec := { sum with
  body := "i" ≔ 0;; "s" ≔ 0;;
    .loop (i <' n) (0 ≤' i ∧' i ≤' n ∧' 2 * s =' i * (i + 1)) (some (n - i))
      ("s" ≔ s + i;; "i" ≔ i + 1) }

/-- The invariant is false from the start. -/
def sumWrongStart : Spec := { sum with
  body := "i" ≔ 0;; "s" ≔ 1;;
    .loop (i <' n) (0 ≤' i ∧' i ≤' n ∧' 2 * s =' i * (i + 1)) (some (n - i))
      ("i" ≔ i + 1;; "s" ≔ s + i) }

/-- With `b = 0` this would run for ever. -/
def divideByZero : Spec := { divide with pre := 0 ≤' a ∧' 0 ≤' b }

/-- The measure decreases, but nothing stops it from going below 0. -/
def noFloor : Spec where
  pre  := .tt
  body := .loop (.not (x =' 0)) .tt (some x) ("x" ≔ x - 1)
  post := x =' 0

/-- The inner loop changes `i`, so what the outer loop knew about it is gone. -/
def innerSpoils : Spec where
  pre  := 0 ≤' n
  body := "i" ≔ 0;;
    .loop (i <' n) (i ≤' n) (some (n - i))
      ("i" ≔ i + 1;; "j" ≔ 0;; .loop (j <' n) (j ≤' n) (some (n - j)) ("i" ≔ 0;; "j" ≔ j + 1))
  post := i =' n

#guard missing { max with post := r =' a } = ["the promise holds at the end"]
#guard missing { swap with body := "x" ≔ y;; "y" ≔ x } = ["the promise holds at the end"]
#guard missing sumTooFar = ["the loop keeps the invariant"]
#guard missing sumWrongOrder = ["the loop keeps the invariant"]
#guard missing sumWrongStart = ["the invariant holds before the loop"]
#guard missing divideByZero = ["the measure decreases"]
#guard missing noFloor = ["the measure is not negative"]
#guard missing innerSpoils = ["the loop keeps the invariant", "the measure decreases"]

/-! They really are wrong: the sums should be 55, and the last three do not halt. -/

#guard answer sumTooFar [("n", 10)] ["s"] = some [66]
#guard answer sumWrongOrder [("n", 10)] ["s"] = some [45]
#guard answer sumWrongStart [("n", 10)] ["s"] = some [56]
#guard answer divideByZero [("a", 1)] ["r"] = none
#guard answer noFloor [("x", -1)] ["x"] = none
#guard answer innerSpoils [("n", 2)] ["i"] = none

/-! ## Limits -/

/-- True, but the arithmetic knows nothing about the sign of a product. -/
def square : Spec where
  pre  := .tt
  body := "r" ≔ x * x
  post := 0 ≤' r

/-- True for integers, but not for fractions: `2 * x = 1` has no answer. -/
def parity : Spec where
  pre  := 2 * x =' 2 * y + 1
  body := .skip
  post := 1 =' 0

#guard missing square = ["the promise holds at the end"]
#guard missing parity = ["the promise holds at the end"]

end Proof.While.Tests
