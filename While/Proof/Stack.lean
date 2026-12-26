import Common.Language

/-!
# A stack machine

The code is a list of instructions, and a jump names the position it goes to. A state is a position,
a stack of integers and a store, which gives every variable a value. The machine is done when it
stands just after the last instruction.

* `Step`, `next_iff`: the steps as rules, and the function that computes them.

A machine can be stuck: when the stack has too few numbers, or after a jump out of the code.
`Compile.lean` shows that code made from While programs never is.
-/

namespace Proof.Stack

inductive Op
  | add | sub | mul | le | eq
  deriving DecidableEq, Repr

/-- True is 1 and false is 0. -/
def bit (b : Bool) : Int := if b then 1 else 0

def Op.eval : Op → Int → Int → Int
  | add, a, b => a + b
  | sub, a, b => a - b
  | mul, a, b => a * b
  | le,  a, b => bit (decide (a ≤ b))
  | eq,  a, b => bit (decide (a = b))

inductive Instr
  | push  (n : Int)
  | load  (x : String)
  | store (x : String)
  /-- Takes `b` and then `a` from the stack, and puts `a op b` there. -/
  | op    (o : Op)
  | jump  (j : Nat)
  /-- Takes a number from the stack, and jumps if it is 0. -/
  | jumpz (j : Nat)
  deriving DecidableEq, Repr

abbrev Store := String → Int

@[ext] structure State (code : List Instr) where
  pos   : Nat
  stack : List Int
  store : Store

variable {code : List Instr}

inductive Step : State code → State code → Prop
  | push  : code[i]? = some (.push n) →
      Step ⟨i, s, σ⟩ ⟨i + 1, n :: s, σ⟩
  | load  : code[i]? = some (.load x) →
      Step ⟨i, s, σ⟩ ⟨i + 1, σ x :: s, σ⟩
  | store : code[i]? = some (.store x) →
      Step ⟨i, n :: s, σ⟩ ⟨i + 1, s, fun y => if y = x then n else σ y⟩
  | op    : code[i]? = some (.op o) →
      Step ⟨i, b :: a :: s, σ⟩ ⟨i + 1, o.eval a b :: s, σ⟩
  | jump  : code[i]? = some (.jump j) →
      Step ⟨i, s, σ⟩ ⟨j, s, σ⟩
  | zero  : code[i]? = some (.jumpz j) →
      Step ⟨i, 0 :: s, σ⟩ ⟨j, s, σ⟩
  | other : code[i]? = some (.jumpz j) → n ≠ 0 →
      Step ⟨i, n :: s, σ⟩ ⟨i + 1, s, σ⟩

/-- The next state, if there is one. -/
def next : State code → Option (State code)
  | ⟨i, s, σ⟩ => match code[i]?, s with
    | some (.push n), s => some ⟨i + 1, n :: s, σ⟩
    | some (.load x), s => some ⟨i + 1, σ x :: s, σ⟩
    | some (.store x), n :: s => some ⟨i + 1, s, fun y => if y = x then n else σ y⟩
    | some (.op o), b :: a :: s => some ⟨i + 1, o.eval a b :: s, σ⟩
    | some (.jump j), s => some ⟨j, s, σ⟩
    | some (.jumpz j), n :: s => some (if n = 0 then ⟨j, s, σ⟩ else ⟨i + 1, s, σ⟩)
    | _, _ => none

theorem next_complete {m m' : State code} (h : Step m m') : next m = some m' := by
  cases h <;> simp_all [next]

theorem next_sound {m m' : State code} (h : next m = some m') : Step m m' := by
  obtain ⟨i, s, σ⟩ := m
  simp only [next] at h
  split at h
  · next hc => cases h; exact .push hc
  · next hc => cases h; exact .load hc
  · next hc => cases h; exact .store hc
  · next hc => cases h; exact .op hc
  · next hc => cases h; exact .jump hc
  · next n _ hc =>
    cases h
    split
    · next h => cases h; exact .zero hc
    · next h => exact .other hc h
  · cases h

theorem next_iff {m m' : State code} : next m = some m' ↔ Step m m' :=
  ⟨next_sound, next_complete⟩

instance : Language (State code) where
  Step        := Step
  Final m     := m.pos = code.length
  final_stops := by rintro ⟨_, _, _⟩ _ rfl h; cases h <;> simp_all
  det h h'    := Option.some.inj ((next_complete h).symm.trans (next_complete h'))

/-- Takes at most `k` steps, and gives the state if the machine is then done. -/
def run : Nat → State code → Option (State code)
  | k, m => if m.pos = code.length then some m else match k, next m with
    | k + 1, some m' => run k m'
    | _, _ => none

theorem run_sound : ∀ {k} {m m' : State code}, run k m = some m' → Ev m m'
  | k, m, m', h => by
    unfold run at h
    split at h
    · next hm => cases h; exact .val hm
    · split at h
      · next hn => exact .step (next_sound hn) (run_sound h)
      · cases h

end Proof.Stack
