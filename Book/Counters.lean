import Book.Sums
import Common.Language
import While.Proof.Compile

/-!
# What a proof rests on, and an eighth language

The code of chapter 22 of the book. First some small examples of proofs that say less
than they seem to. Then a language with two instructions, taken through the steps in
`Common/README.md`: its rules, when it gets stuck, and a program with a proof. The compiler to the
stack machine of While is in `CountersAnswers.lean`.
-/

open Proof
open Language (Step Final)

/-! ## Proofs that say too little -/

namespace Book.Counters

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem wish (e : Sums.Exp) : e.value = 6 := sorry

/-- info: 'Book.Counters.wish' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms wish

theorem quick : (List.range 1000).sum = 499500 := by native_decide

/--
info: 'Book.Counters.quick' depends on axioms:
  [quick._native.native_decide.ax_1_1]
-/
#guard_msgs (whitespace := lax) in
#print axioms quick

/-- It holds for any two languages, since nothing stands for anything. -/
def empty_promise [Language M] [Language S] :
    Simulation M S (fun _ _ => False) where
  work _ := 0
  step h := h.elim
  stop h := h.elim

/-! ## The language -/

inductive Instr
  /-- Add one to the counter. -/
  | up (x : String)
  /-- Take one from the counter, or jump if it is 0. -/
  | down (x : String) (j : Nat)

abbrev Counters := String → Nat

def Counters.set (r : Counters) (x : String) (n : Nat) : Counters :=
  fun y => if y = x then n else r y

structure State (code : List Instr) where
  pos : Nat
  counters : Counters

variable {code : List Instr}

def next : State code → Option (State code)
  | ⟨i, r⟩ => match code[i]? with
    | some (.up x) => some ⟨i + 1, r.set x (r x + 1)⟩
    | some (.down x j) =>
      if r x = 0 then some ⟨j, r⟩
      else some ⟨i + 1, r.set x (r x - 1)⟩
    | none => none

instance language : Language (State code) where
  Step s s' := next s = some s'
  Final s := s.pos = code.length
  final_stops := by
    intro s s' final step
    simp_all [next]
  det := by
    intro s a b first second
    simpa [first] using second

/-- Every jump goes to a place in the code, or to its end. -/
def Fits (code : List Instr) : Prop :=
  ∀ (i : Nat) x j, code[i]? = some (.down x j) → j ≤ code.length

/-- So no step leads out of the code. -/
theorem next_fits (fits : Fits code) {s s' : State code}
    (step : next s = some s') : s'.pos ≤ code.length := by
  obtain ⟨i, r⟩ := s
  simp only [next] at step
  split at step
  · next h =>
    have := (List.getElem?_eq_some_iff.1 h).1
    cases step; exact this
  · next h =>
    have := (List.getElem?_eq_some_iff.1 h).1
    split at step <;> cases step
    · exact fits _ _ _ h
    · exact this
  · cases step

/-- Inside the code there is always something to do. -/
theorem goes_on {s : State code} (inside : s.pos ≤ code.length) :
    Final s ∨ ∃ s', next s = some s' := by
  obtain ⟨i, r⟩ := s
  rcases Nat.lt_or_eq_of_le inside with less | same
  · right
    simp only [next, List.getElem?_eq_getElem less]
    cases code[i] with
    | up x => exact ⟨_, rfl⟩
    | down x j => by_cases h : r x = 0 <;> simp [h]
  · exact .inl same

/-- A program where every jump fits never gets stuck. -/
theorem never_stuck (fits : Fits code) {r : Counters} {s : State code}
    (h : Reach ⟨0, r⟩ s) : Final s ∨ ∃ s', next s = some s' :=
  goes_on (h.keeps (I := fun s => s.pos ≤ code.length)
    (fun step _ => next_fits fits step) (Nat.zero_le _))

/-! ## A program -/

/-- Moves `b` over to `a`, one at a time. -/
def plus : List Instr :=
  [.down "b" 3,
   .up "a",
   .down "zero" 0]

/-- The counters after at most `k` steps, if the program is then done. -/
def run (k : Nat) (s : State code) : Option Counters :=
  if s.pos = code.length then some s.counters else match k, next s with
    | k + 1, some s' => run k s'
    | _, _ => none

def start (a b : Nat) : Counters := fun x =>
  if x = "a" then a else if x = "b" then b else 0

/-- info: some 42 -/
#guard_msgs in
#eval (run 1000 (code := plus) ⟨0, start 30 12⟩).map (· "a")

theorem take_one : (start a (b + 1)).set "b" b = start a b := by
  funext x
  by_cases h : x = "b" <;> simp [Counters.set, start, h]

theorem add_one : (start a b).set "a" (a + 1) = start (a + 1) b := by
  funext x
  by_cases h : x = "a" <;> simp [Counters.set, start, h]

theorem plus_right (a b : Nat) :
    Ev (S := State plus) ⟨0, start a b⟩ ⟨3, start (a + b) 0⟩ := by
  induction b generalizing a with
  | zero => exact .step rfl (.val rfl)
  | succ b ih =>
    have first : next (code := plus) ⟨0, start a (b + 1)⟩ =
        some ⟨1, start a b⟩ := by
      rw [← take_one (b := b)]; rfl
    have second : next (code := plus) ⟨1, start a b⟩ =
        some ⟨2, start (a + 1) b⟩ := by
      rw [← add_one]; rfl
    have third : next (code := plus) ⟨2, start (a + 1) b⟩ =
        some ⟨0, start (a + 1) b⟩ := rfl
    have rest := ih (a + 1)
    rw [Nat.succ_add_eq_add_succ] at rest
    exact .step first (.step second (.step third rest))

end Book.Counters
