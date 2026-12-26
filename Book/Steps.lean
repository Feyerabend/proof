import Book.Sums
import Common.Language

/-!
# Two small languages, in steps

The code of chapter 3 of the book. The first language has numbers for programs,
and nobody knows which of them give an answer. The second is the sums of
chapter 2. The stack machine carries it out, which gives a second proof that
the compiler is right.
-/

open Proof
open Language (Final)

/-! ## A language of numbers -/

namespace Book.Hail

/-- The next number. There is none after 1. -/
def next (n : Nat) : Option Nat :=
  if n = 1 then none
  else if n % 2 = 0 then some (n / 2)
  else some (3 * n + 1)

/-- The first numbers from `n` on, at most `k` of them. -/
def trail : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => match next n with
    | none => [n]
    | some m => n :: trail k m

/-- info: [6, 3, 10, 5, 16, 8, 4, 2, 1] -/
#guard_msgs in
#eval trail 100 6

/-- info: 112 -/
#guard_msgs in
#eval (trail 1000 27).length

/-- info: some 9232 -/
#guard_msgs in
#eval (trail 1000 27).max?

/-- info: [0, 0, 0, 0, 0] -/
#guard_msgs in
#eval trail 5 0

instance language : Language Nat where
  Step n m := next n = some m
  Final n := n = 1
  final_stops := by
    intro n m final step
    simp [final, next] at step
  det := by
    intro n a b first second
    simpa [first] using second

theorem six : Ev 6 1 := by
  refine ⟨rfl, 8, ?_⟩
  repeat first | exact .refl | refine .cons rfl ?_

/-- From 0 there is no answer. -/
theorem zero_never : ¬ ∃ v : Nat, Ev 0 v := by
  intro ⟨v, final, reach⟩
  have zero : v = 0 := by
    refine reach.keeps (I := fun n => n = 0) ?_ rfl
    intro a b step same
    have step : next a = some b := step
    simpa [same, next, eq_comm] using step
  have one : v = 1 := final
  omega

end Book.Hail

/-! ## Sums in steps -/

namespace Book.Sums

/-- One step with a sum: the leftmost addition that is ready. -/
inductive Exp.Step : Exp → Exp → Prop
  | add : Step (.add (.num a) (.num b)) (.num (a + b))
  | left : Step a a' → Step (.add a b) (.add a' b)
  | right : Step b b' → Step (.add (.num a) b) (.add (.num a) b')

theorem Exp.Step.unique (h : Step e a) (h' : Step e b) : a = b := by
  induction h generalizing b with
  | add =>
    cases h' with
    | add => rfl
    | left h => cases h
    | right h => cases h
  | left h ih =>
    cases h' with
    | add => cases h
    | left h' => rw [ih h']
    | right h' => cases h
  | right h ih =>
    cases h' with
    | add => cases h
    | left h' => cases h'
    | right h' => rw [ih h']

instance sums : Language Exp where
  Step := Exp.Step
  Final e := ∃ n, e = .num n
  final_stops := by
    rintro _ _ ⟨n, rfl⟩ step
    cases step
  det := Exp.Step.unique

/-- What is left of the code, and the stack. -/
abbrev State := List Op × List Int

/-- One step of the machine: one instruction. -/
inductive OpStep : State → State → Prop
  | push : OpStep (.push n :: code, st) (code, n :: st)
  | add : OpStep (.add :: code, b :: a :: st) (code, (a + b) :: st)

instance machine : Language State where
  Step := OpStep
  Final m := ∃ n, m = ([], [n])
  final_stops := by
    rintro _ _ ⟨n, rfl⟩ step
    cases step
  det := by
    intro m a b first second
    cases first <;> cases second <;> rfl

/-- An addition with too little on the stack is stuck. -/
theorem stuck : ¬ Final (([.add], [1]) : State) ∧
    ∀ m, ¬ OpStep ([.add], [1]) m := by
  constructor
  · intro ⟨n, h⟩
    cases h
  · intro m step
    cases step

/-! ## The machine carries out the sums -/

/-- Runs the code on sums instead of numbers, without adding anything. -/
def readBack : List Op → List Exp → Option Exp
  | [], [e] => some e
  | .push n :: code, st => readBack code (.num n :: st)
  | .add :: code, b :: a :: st => readBack code (.add a b :: st)
  | _, _ => none

/-- The sum that a state of the machine still has to work out. -/
def StandsFor (m : State) (e : Exp) : Prop :=
  readBack m.1 (m.2.map .num) = some e

/-! What the states of the sample stand for: the same sum until the first
addition, and then one with a step less to go. -/

example : readBack [.push 3, .add, .add] [.num 2, .num 1] = some sample := rfl

example : readBack [.add] [.num 5, .num 1] =
    some (.add (.num 1) (.num 5)) := rfl

/-- What the compiler makes is read back as the sum it came from. -/
theorem readBack_compile (e : Exp) (rest : List Op) (st : List Exp) :
    readBack (e.compile ++ rest) st = readBack rest (e :: st) := by
  induction e generalizing rest st with
  | num n => rfl
  | add a b ha hb => simp [Exp.compile, ha, hb, readBack]

theorem start (e : Exp) : StandsFor (e.compile, []) e := by
  have h := readBack_compile e [] []
  simpa [StandsFor, readBack] using h

/-- A step in a sum on the stack is a step in the whole, if there are only
numbers below it. -/
theorem readBack_step (step : Exp.Step a a') (code : List Op)
    (above : List Exp) (below : List Int) (e : Exp)
    (h : readBack code (above ++ a :: below.map .num) = some e) :
    ∃ e', Exp.Step e e' ∧
      readBack code (above ++ a' :: below.map .num) = some e' := by
  induction code generalizing a a' above below with
  | nil =>
    match above, below, h with
    | [], [], h =>
      cases h
      exact ⟨a', step, rfl⟩
    | [], _ :: _, h => simp [readBack] at h
    | [_], _, h => simp [readBack] at h
    | _ :: _ :: _, _, h => simp [readBack] at h
  | cons op code ih =>
    cases op with
    | push n => exact ih step (.num n :: above) below h
    | add =>
      match above, below, h with
      | [], [], h => simp [readBack] at h
      | [], n :: below, h => exact ih (.right step) [] below h
      | [b], below, h => exact ih (.left step) [] below h
      | b :: c :: above, below, h => exact ih step (.add c b :: above) below h

/-- Each push is bookkeeping, and each addition is a step in the sum. -/
def carriesOut : Simulation State Exp StandsFor where
  work m := m.1.length
  step := by
    intro m m' e h step
    cases step with
    | push => exact .inl ⟨h, by simp⟩
    | add => exact .inr (readBack_step .add _ [] _ e h)
  stop := by
    intro m e h none
    match m, h, none with
    | ([], [n]), h, _ => cases h; exact ⟨⟨n, rfl⟩, ⟨n, rfl⟩⟩
    | ([], []), h, _ => simp [StandsFor, readBack] at h
    | ([], _ :: _ :: _), h, _ => simp [StandsFor, readBack] at h
    | (.push _ :: _, _), _, none => exact (none _ .push).elim
    | (.add :: _, _ :: _ :: _), _, none => exact (none _ .add).elim
    | (.add :: _, []), h, _ => simp [StandsFor, readBack] at h
    | (.add :: _, [_]), h, _ => simp [StandsFor, readBack] at h

/-- The machine ends with `n` alone on the stack exactly when the sum
steps to `n`. -/
theorem compile_answer (e : Exp) (n : Int) :
    Ev (e.compile, []) ([], [n]) ↔ Ev e (.num n) := by
  constructor
  · intro h
    obtain ⟨v, answer, same⟩ := carriesOut.sound (start e) h
    cases same
    exact answer
  · intro h
    obtain ⟨m, answer, same⟩ := carriesOut.complete (start e) h
    obtain ⟨k, rfl⟩ := answer.1
    cases same
    exact answer

end Book.Sums
