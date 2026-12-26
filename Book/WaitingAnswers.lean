import Book.StuckAnswers
import Book.Waiting

/-!
# Answers to the exercises of chapter 15
-/

open Proof Proof.Lark

namespace Book.Waiting
open Book.Stuck

/-! ## Without running it -/

/--
info: sum 0: 0 after 13 steps, at most 2 waiting
sum 1: 1 after 33 steps, at most 3 waiting
sum 1000: 500500 after 20013 steps, at most 1002 waiting
-/
#guard_msgs in
#eval runs "sum" sum [0, 1, 1000]

/-! ## Only one argument -/

/-- `max` with only the first of its two arguments -/
def half : Expr [] (.fn .int .int) := .app Examples.max (.litInt 3)

/--
info: (fn x => fn y => if x < y then y else x)(3)
fn x => fn y => if x < y then y else x             _(3)
-> fn                                              _(3)
3                                                  fn(_)
-> 3                                               fn(_)
fn y => if x < y then y else x      x = 3
-> fn[x = 3]
-/
#guard_msgs in
#eval watch half

/--
info: 6   (fn x => fn y => if x < y then y else x)(3)
5   (fn x => fn y => if x < y then y else x)(3)
4   (fn x => fn y => if x < y then y else x)(3)
2   (fn x => fn y => if x < y then y else x)(3)
1   (fn x => fn y => if x < y then y else x)(3)
2   fn x => if 3 < x then x else 3
1   fn x => if 3 < x then x else 3
-/
#guard_msgs in
#eval reads half

/-! ## The next step gives the same -/

theorem one_step_on {e e' : Expr [] .int} (s : Step e e') :
    Halts e (.int n) ↔ Halts e' (.int n) := by
  rw [same_number, same_number]
  constructor
  · intro ⟨_, h⟩
    cases h with
    | refl => cases s
    | cons s' h => cases Step.det s s'; exact ⟨_, h⟩
  · exact .step s

/-! ## Two values, one answer -/

def one : Val (.fn .int .int) :=
  .clo (.cons (.int 2) .nil)
    (.arith (· + ·) (.var (.there .here)) (.var .here))

def two : Val (.fn .int .int) :=
  .clo .nil (.arith (· + ·) (.litInt 2) (.var .here))

theorem alike : one.toExpr = two.toExpr := by
  simp [one, two, Val.toExpr, Env.toSubst, Expr.subst, Subst.lift,
    Subst.cons, Expr.rename]

theorem unlike : one ≠ two := by
  intro h; cases h

/-! ## The wrong way round -/

/-- The machine, but it takes the two numbers in the wrong order. -/
def turned : State r → Option (State r)
  | .ret (.int n) (.arithR f (.int m) k) => some (.ret (.int (f n m)) k)
  | s => s.step

/-- Run it, and compare with the answer of the right machine. -/
def compare (name : String) (e : Expr [] .int) : IO Unit := do
  let wrong := go 10000 (State.init e)
  let right := go' 10000 (State.init e)
  IO.println s!"{name}: {wrong}, and the right answer is {right}"
where
  go : Nat → State .int → String
    | 0, _ => "no answer"
    | n + 1, s => match turned s, s with
      | some s', _ => go n s'
      | none, .ret (.int n) _ => toString n
      | none, _ => "no number"
  go' : Nat → State .int → String := fun n s =>
    match s.run n with
    | some (.int n) => toString n
    | none => "no answer"

def trials : IO Unit := do
  compare "max 3 7" (max 3 7)
  compare "sum 0" (sum 0)
  compare "sum 1" (sum 1)
  compare "sum 2" (sum 2)
  compare "sum 10" (sum 10)

/--
info: max 3 7: 7, and the right answer is 7
sum 0: 0, and the right answer is 0
sum 1: 1, and the right answer is 1
sum 2: 2, and the right answer is 3
sum 10: 10, and the right answer is 55
-/
#guard_msgs in
#eval trials
