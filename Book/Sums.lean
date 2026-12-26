/-!
# A compiler for sums

The code of chapter 2 of the book: a language with numbers and `+`, a stack
machine, a compiler, and the proof that the code gives the value of the sum.
It uses nothing from the rest of the repository. The book shows pieces of
this file, so no line is longer than the page is wide.
-/

namespace Book.Sums

/-- A sum: a number, or two sums added together. -/
inductive Exp where
  | num (n : Int)
  | add (a b : Exp)

/-- What a sum means. -/
def Exp.value : Exp → Int
  | num n => n
  | add a b => a.value + b.value

/-- An instruction. -/
inductive Op where
  | push (n : Int)
  | add

/-- What code does to a stack. The top of the stack comes first in the list. -/
def run : List Op → List Int → Option (List Int)
  | [], st => some st
  | .push n :: code, st => run code (n :: st)
  | .add :: code, b :: a :: st => run code ((a + b) :: st)
  | .add :: _, _ => none

/-- The compiler. -/
def Exp.compile : Exp → List Op
  | num n => [.push n]
  | add a b => a.compile ++ b.compile ++ [.add]

/-- The sum 1 + (2 + 3). -/
def sample : Exp := .add (.num 1) (.add (.num 2) (.num 3))

/-- info: 6 -/
#guard_msgs in
#eval sample.value

/-- info: some [6] -/
#guard_msgs in
#eval run sample.compile []

/--
error: unsolved goals
case add
a b : Exp
ha : run a.compile [] = some [a.value]
hb : run b.compile [] = some [b.value]
⊢ run (a.compile ++ (b.compile ++ [Op.add])) [] =
    some [a.value + b.value]
-/
#guard_msgs (whitespace := lax) in
theorem first_try (e : Exp) : run e.compile [] = some [e.value] := by
  induction e with
  | num n => rfl
  | add a b ha hb => simp [Exp.compile, Exp.value]

/-- The code of a sum puts the value on top of the stack, and the rest of
the code goes on from there. -/
theorem compile_then (e : Exp) (rest : List Op) (st : List Int) :
    run (e.compile ++ rest) st = run rest (e.value :: st) := by
  induction e generalizing rest st with
  | num n => rfl
  | add a b ha hb =>
    calc run ((Exp.add a b).compile ++ rest) st
      _ = run (a.compile ++ (b.compile ++ .add :: rest)) st := by
            simp [Exp.compile]
      _ = run (b.compile ++ .add :: rest) (a.value :: st) := by
            rw [ha]
      _ = run (.add :: rest) (b.value :: a.value :: st) := by
            rw [hb]
      _ = run rest ((a.value + b.value) :: st) := by
            rfl

/-- The code of a sum gives its value, and leaves nothing else. -/
theorem compile_right (e : Exp) : run e.compile [] = some [e.value] := by
  have h := compile_then e [] []
  simpa [run] using h

/-- info: 'Book.Sums.compile_right' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms compile_right

end Book.Sums

/-! ## The same with minus, and a mistake in the machine -/

namespace Book.Minus

inductive Exp where
  | num (n : Int)
  | sub (a b : Exp)

def Exp.value : Exp → Int
  | num n => n
  | sub a b => a.value - b.value

inductive Op where
  | push (n : Int)
  | sub

def run : List Op → List Int → Option (List Int)
  | [], st => some st
  | .push n :: code, st => run code (n :: st)
  | .sub :: code, a :: b :: st => run code ((a - b) :: st)
  | .sub :: _, _ => none

def Exp.compile : Exp → List Op
  | num n => [.push n]
  | sub a b => a.compile ++ b.compile ++ [.sub]

/-- info: some [0] -/
#guard_msgs in
#eval run (Exp.sub (.num 7) (.num 7)).compile []

/--
error: unsolved goals
case sub
a b : Exp
ha : ∀ (rest : List Op) (st : List Int),
    run (a.compile ++ rest) st = run rest (a.value :: st)
hb : ∀ (rest : List Op) (st : List Int),
    run (b.compile ++ rest) st = run rest (b.value :: st)
rest : List Op
st : List Int
⊢ run rest ((b.value - a.value) :: st) =
    run rest ((a.value - b.value) :: st)
-/
#guard_msgs (whitespace := lax) in
theorem compile_then (e : Exp) (rest : List Op) (st : List Int) :
    run (e.compile ++ rest) st = run rest (e.value :: st) := by
  induction e generalizing rest st with
  | num n => rfl
  | sub a b ha hb => simp [Exp.compile, Exp.value, ha, hb, run]

/-- One sum is enough to show that the claim is false. -/
theorem mistake : ¬ ∀ e : Exp, run e.compile [] = some [e.value] := by
  intro h
  have h := h (.sub (.num 3) (.num 1))
  simp [Exp.compile, Exp.value, run] at h

end Book.Minus
