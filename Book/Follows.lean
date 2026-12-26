import Book.Loops
import While.Proof.CheckerTests

/-!
# Does it follow?

The code of chapter 5 of the book: the questions that a program gives rise to,
linear arithmetic by elimination, and what a yes from the checker means. The
checker itself is `While/Proof/Checker.lean`, and the arithmetic is
`Common/Linear.lean`.
-/

open Proof Proof.While Proof.Linear
open Book.Loops (read)

namespace Book.Follows

/-! ## In writing -/

def writeExp (name : V → String) (inner : Bool) : Exp V → String
  | .lit n => toString n
  | .var x => name x
  | .mul a b => s!"{writeExp name true a} * {writeExp name true b}"
  | .add a b => sum s!"{writeExp name false a} + {writeExp name true b}"
  | .sub a b => sum s!"{writeExp name false a} - {writeExp name true b}"
where
  sum s := if inner then s!"({s})" else s

def writeCond (name : V → String) : Cond V → String
  | .tt => "true"
  | .le a b => s!"{writeExp name false a} <= {writeExp name false b}"
  | .not (.le a b) => s!"{writeExp name false b} < {writeExp name false a}"
  | .eq a b => s!"{writeExp name false a} = {writeExp name false b}"
  | .not p => s!"not ({writeCond name p})"
  | .and p q => s!"{writeCond name p} and {writeCond name q}"
  | .or p q => s!"({writeCond name p} or {writeCond name q})"

/-- A prime is for a value that a loop has changed, `old` for the start of the
round. -/
def writeRef : Ref → String
  | .now x => x
  | .old x => s!"old {x}"
  | .any _ x => s!"{x}'"

def writeNeed (n : Need) : String :=
  let known := (n.hyp.parts true).eraseDups.map fun (p, v) =>
    writeCond writeRef (if v then p else .not p)
  let known := if known.isEmpty then ["nothing is known"] else known
  s!"{n.why}:\n  if {", ".intercalate known}\n  then {writeCond writeRef n.goal}"

def questions (p : Spec) : IO Unit :=
  p.needs.forM fun n => IO.println (writeNeed n)

/-! ## Going backwards -/

/-- What must be true before `x := a`, for `q` to be true after it. -/
def before (x : Name) (a : Exp Name) (q : Cond Name) : Cond Name :=
  q.bind fun y => if y = x then a else .var y

theorem before_right (x : Name) (a : Exp Name) (q : Cond Name)
    (σ : Store) :
    (before x a q).eval σ = q.eval (σ.set x (a.eval σ)) := by
  rw [before, Cond.eval_bind]
  congr 1
  funext y
  by_cases h : y = x <;> simp [h, Store.set, Exp.eval]

def kept : Cond Name :=
  .eq (.var "a") (.add (.mul (.var "q") (.var "b")) (.var "r"))

/-- info: "a = (q + 1) * b + r" -/
#guard_msgs in
#eval writeCond id (before "q" (.add (.var "q") (.lit 1)) kept)

/-! ## The questions about division -/

def divide : Spec := read (include_str "programs/divide.while")

#guard divide = Proof.While.Tests.divide

/--
info: the invariant holds before the loop:
  if 0 <= a, 0 < b
  then 0 <= a and a = 0 * b + a
the loop keeps the invariant:
  if 0 <= a, 0 < b, 0 <= r', a = q' * b + r', b <= r'
  then 0 <= r' - b and a = (q' + 1) * b + (r' - b)
the measure decreases:
  if 0 <= a, 0 < b, 0 <= r', a = q' * b + r', b <= r'
  then r' - b < r'
the measure is not negative:
  if 0 <= a, 0 < b, 0 <= r', a = q' * b + r', b <= r'
  then 0 <= r'
the promise holds at the end:
  if 0 <= a, 0 < b, 0 <= r', a = q' * b + r', r' < b
  then a = q' * b + r' and 0 <= r' and r' < b
-/
#guard_msgs in
#eval questions divide

/-! ## Rows of numbers -/

/-- `b <= r` and `r - b < 0`, with the numbers for `b` first. -/
def kept_floor : List Row := [([-1, 1], 0), ([1, -1], -1)]

/-- info: [([0], -1)] -/
#guard_msgs in
#eval elim kept_floor

/-- info: true -/
#guard_msgs in
#eval refute kept_floor

/-- `2 * x = 1`, as two inequalities. -/
def half : List Row := [([2], -1), ([-2], 1)]

/-- info: false -/
#guard_msgs in
#eval refute half

theorem half_never (x : Nat → Int) : ¬ ∀ r ∈ half, r.Sat x := by
  simp [half, Row.Sat, dot]
  omega

/-! ## A yes -/

theorem divide_good (σ : Store) (h : divide.pre.eval σ = true) :
    ∃ σ', Ev (divide.body, σ) (Com.skip, σ') ∧
      divide.post.eval σ' = true :=
  check_total (by decide +kernel) (by decide +kernel) h

/-- info: true -/
#guard_msgs in
#eval (read (include_str "programs/root.while")).check

/-! ## A no -/

/-- What the checker cannot show about division, when `old` in the file has
been changed to `new`. -/
def change (old new : String) : List String :=
  let text := include_str "programs/divide.while"
  (read (text.replace old new)).left.map (·.why)

/-- info: [] -/
#guard_msgs in
#eval change "" ""

/-- info: ["the measure decreases"] -/
#guard_msgs in
#eval change " and 0 < b" ""

/-- info: ["the promise holds at the end"] -/
#guard_msgs in
#eval change "b <= r" "b < r"

/-- info: ["the loop keeps the invariant"] -/
#guard_msgs in
#eval change "q + 1" "q + 2"

/-- info: ["the invariant holds before the loop"] -/
#guard_msgs in
#eval change "r := a" "r := a + 1"

/-- info: ["the promise holds at the end"] -/
#guard_msgs in
#eval change "0 <= r and a =" "a ="


def square : Spec := read "ensures 0 <= r  r := x * x"

/--
info: the promise holds at the end:
  if nothing is known
  then 0 <= x * x
-/
#guard_msgs in
#eval questions square

/-- info: ["the promise holds at the end"] -/
#guard_msgs in
#eval square.left.map (·.why)

theorem square_floor (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem square_good (σ : Store) :
    ∃ σ', Ev (square.body, σ) (Com.skip, σ') ∧
      square.post.eval σ' = true := by
  have free : square.pre = .tt := by decide +kernel
  refine answered_total ?_ (by decide +kernel) (by rw [free]; rfl)
  have one : square.questions = [⟨"the promise holds at the end", [],
      (.le (.lit 0) (.mul (.var (.now "x")) (.var (.now "x"))),
        true)⟩] := by
    decide +kernel
  intro q h
  rw [one, List.mem_singleton] at h
  subst h
  intro η _
  exact decide_eq_true (square_floor _)

end Book.Follows
