import Book.Sums

/-!
# Answers to the exercises of chapter 2
-/

/-! ## Multiplication -/

namespace Book.Times

inductive Exp where
  | num (n : Int)
  | add (a b : Exp)
  | mul (a b : Exp)

def Exp.value : Exp → Int
  | num n => n
  | add a b => a.value + b.value
  | mul a b => a.value * b.value

inductive Op where
  | push (n : Int)
  | add
  | mul

def run : List Op → List Int → Option (List Int)
  | [], st => some st
  | .push n :: code, st => run code (n :: st)
  | .add :: code, b :: a :: st => run code ((a + b) :: st)
  | .mul :: code, b :: a :: st => run code ((a * b) :: st)
  | _, _ => none

def Exp.compile : Exp → List Op
  | num n => [.push n]
  | add a b => a.compile ++ b.compile ++ [.add]
  | mul a b => a.compile ++ b.compile ++ [.mul]

theorem compile_then (e : Exp) (rest : List Op) (st : List Int) :
    run (e.compile ++ rest) st = run rest (e.value :: st) := by
  induction e generalizing rest st with
  | num n => rfl
  | add a b ha hb => simp [Exp.compile, Exp.value, ha, hb, run]
  | mul a b ha hb => simp [Exp.compile, Exp.value, ha, hb, run]

end Book.Times

namespace Book.Sums

/-! ## Leaving out zeros -/

/-- The sum of `a` and `b`, but no addition if one of them is 0. -/
def plus : Exp → Exp → Exp
  | .num 0, b => b
  | a, .num 0 => a
  | a, b => .add a b

def Exp.tidy : Exp → Exp
  | num n => num n
  | add a b => plus a.tidy b.tidy

theorem plus_value (a b : Exp) :
    (plus a b).value = a.value + b.value := by
  unfold plus
  split <;> simp [Exp.value]

theorem tidy_value (e : Exp) : e.tidy.value = e.value := by
  induction e with
  | num n => rfl
  | add a b ha hb => simp [Exp.tidy, Exp.value, plus_value, ha, hb]

theorem tidy_right (e : Exp) :
    run e.tidy.compile [] = some [e.value] := by
  rw [compile_right, tidy_value]

/-! ## A stack with an end -/

/-- As `run`, on a machine with room for `room` numbers. -/
def runIn (room : Nat) : List Op → List Int → Option (List Int)
  | [], st => some st
  | .push n :: code, st =>
    if st.length < room then runIn room code (n :: st) else none
  | .add :: code, b :: a :: st => runIn room code ((a + b) :: st)
  | .add :: _, _ => none

/-- How many numbers the code of a sum has on the stack at most. -/
def Exp.need : Exp → Nat
  | num _ => 1
  | add a b => max a.need (b.need + 1)

theorem runIn_then (e : Exp) (rest : List Op) (st : List Int)
    (h : st.length + e.need ≤ room) :
    runIn room (e.compile ++ rest) st =
      runIn room rest (e.value :: st) := by
  induction e generalizing rest st with
  | num n =>
    have : st.length < room := h
    simp [Exp.compile, Exp.value, runIn, this]
  | add a b ha hb =>
    have h1 : st.length + a.need ≤ room := by
      simp only [Exp.need] at h; omega
    have h2 : (a.value :: st).length + b.need ≤ room := by
      simp only [Exp.need, List.length_cons] at h ⊢; omega
    simp [Exp.compile, Exp.value, ha _ _ h1, hb _ _ h2, runIn]

theorem runIn_right (e : Exp) (h : e.need ≤ room) :
    runIn room e.compile [] = some [e.value] := by
  have h := runIn_then e [] [] (room := room) (by simpa using h)
  simpa [runIn] using h

end Book.Sums
