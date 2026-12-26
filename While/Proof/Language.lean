import Common.Language

/-!
# While: assignment and loops

A program changes the values of integer variables. A state is what is left to run together with
a store, which gives every variable a value. The answer is a state with nothing left to run.

A loop carries an invariant and may carry a measure. They are there for the checker in
`Checker.lean`; no step looks at them.

* `Step`, `next_iff`: the steps as rules, and the function that computes them.
* `progress`: a program is never stuck.
* `Reach.agree`: a variable that the program does not assign to keeps its value.
-/

namespace Proof.While

/-! ## Expressions -/

/-- Integer expressions about variables from `V`. -/
inductive Exp (V : Type)
  | lit (n : Int)
  | var (v : V)
  | add (a b : Exp V)
  | sub (a b : Exp V)
  | mul (a b : Exp V)
  deriving DecidableEq, Repr

/-- Conditions. They are used both in programs and in what is claimed about them. -/
inductive Cond (V : Type)
  | tt
  | le  (a b : Exp V)
  | eq  (a b : Exp V)
  | not (p : Cond V)
  | and (p q : Cond V)
  | or  (p q : Cond V)
  deriving DecidableEq, Repr

/-- `a < b` -/
abbrev Cond.lt (a b : Exp V) : Cond V := .not (.le b a)

namespace Exp

def eval (η : V → Int) : Exp V → Int
  | lit n   => n
  | var v   => η v
  | add a b => a.eval η + b.eval η
  | sub a b => a.eval η - b.eval η
  | mul a b => a.eval η * b.eval η

/-- Put an expression in the place of each variable. -/
def bind (f : V → Exp W) : Exp V → Exp W
  | lit n   => lit n
  | var v   => f v
  | add a b => add (a.bind f) (b.bind f)
  | sub a b => sub (a.bind f) (b.bind f)
  | mul a b => mul (a.bind f) (b.bind f)

theorem eval_bind (η : W → Int) (f : V → Exp W) (a : Exp V) :
    (a.bind f).eval η = a.eval fun v => (f v).eval η := by
  induction a <;> simp_all [bind, eval]

end Exp

namespace Cond

def eval (η : V → Int) : Cond V → Bool
  | tt      => true
  | le a b  => decide (a.eval η ≤ b.eval η)
  | eq a b  => decide (a.eval η = b.eval η)
  | not p   => !p.eval η
  | and p q => p.eval η && q.eval η
  | or p q  => p.eval η || q.eval η

def bind (f : V → Exp W) : Cond V → Cond W
  | tt      => tt
  | le a b  => le (a.bind f) (b.bind f)
  | eq a b  => eq (a.bind f) (b.bind f)
  | not p   => not (p.bind f)
  | and p q => and (p.bind f) (q.bind f)
  | or p q  => or (p.bind f) (q.bind f)

theorem eval_bind (η : W → Int) (f : V → Exp W) (p : Cond V) :
    (p.bind f).eval η = p.eval fun v => (f v).eval η := by
  induction p <;> simp_all [bind, eval, Exp.eval_bind]

end Cond

/-! ## Commands -/

abbrev Name  := String
abbrev Store := Name → Int

def Store.set (σ : Store) (x : Name) (n : Int) : Store :=
  fun y => if y = x then n else σ y

inductive Com
  | skip
  | assign (x : Name) (a : Exp Name)
  | seq (c d : Com)
  | ite (b : Cond Name) (c d : Com)
  /-- `while b do c`, with an invariant and perhaps a measure. -/
  | loop (b : Cond Name) (inv : Cond Name) (dec : Option (Exp Name))
      (c : Com)
  deriving DecidableEq, Repr

abbrev State := Com × Store

/-! ## Steps -/

inductive Step : State → State → Prop
  | assign : Step (.assign x a, σ) (.skip, σ.set x (a.eval σ))
  | seq    : Step (c, σ) (c', σ') →
      Step (.seq c d, σ) (.seq c' d, σ')
  | done   : Step (.seq .skip d, σ) (d, σ)
  | yes    : b.eval σ = true → Step (.ite b c d, σ) (c, σ)
  | no     : b.eval σ = false → Step (.ite b c d, σ) (d, σ)
  | again  : b.eval σ = true →
      Step (.loop b inv dec c, σ) (.seq c (.loop b inv dec c), σ)
  | leave  : b.eval σ = false →
      Step (.loop b inv dec c, σ) (.skip, σ)

/-- The next state, if there is one. -/
def next : Com → Store → Option State
  | .skip,           _ => none
  | .assign x a,     σ => some (.skip, σ.set x (a.eval σ))
  | .seq c d,        σ => match next c σ with
    | some (c', σ') => some (.seq c' d, σ')
    | none          => some (d, σ)
  | .ite b c d,      σ => some (if b.eval σ then c else d, σ)
  | .loop b i m c,   σ => some (if b.eval σ then .seq c (.loop b i m c) else .skip, σ)

theorem next_none {c : Com} {σ : Store} (h : next c σ = none) : c = .skip := by
  cases c with
  | skip => rfl
  | seq c d => simp only [next] at h; split at h <;> cases h
  | _ => cases h

theorem next_sound : ∀ {c : Com} {σ : Store} {s}, next c σ = some s → Step (c, σ) s
  | .assign _ _, _, _, h => by cases h; exact .assign
  | .seq c d, σ, s, h => by
    simp only [next] at h
    split at h
    · next hc => cases h; exact .seq (next_sound hc)
    · next hc => cases h; cases next_none hc; exact .done
  | .ite b _ _, σ, _, h => by
    cases h
    cases hb : b.eval σ
    · exact .no hb
    · exact .yes hb
  | .loop b _ _ _, σ, _, h => by
    cases h
    cases hb : b.eval σ
    · exact .leave hb
    · exact .again hb

theorem next_complete {s s' : State} (h : Step s s') : next s.1 s.2 = some s' := by
  induction h with
  | seq _ ih => simp only at ih; simp [next, ih]
  | _ => simp_all [next]

theorem next_iff {s s' : State} : next s.1 s.2 = some s' ↔ Step s s' :=
  ⟨next_sound, next_complete⟩

instance : Language State where
  Step          := Step
  Final s       := s.1 = .skip
  final_stops   := by rintro ⟨_, _⟩ _ rfl h; cases h
  det h h'      := Option.some.inj ((next_complete h).symm.trans (next_complete h'))

/-- A program that has something left to run can take a step. -/
theorem progress (s : State) : s.1 = .skip ∨ ∃ s', Step s s' := by
  cases h : next s.1 s.2 with
  | none => exact .inl (next_none h)
  | some s' => exact .inr ⟨s', next_sound h⟩

theorem Reach.seq {c c' : Com} {σ σ' : Store} (h : Reach (c, σ) (c', σ')) (d : Com) :
    Reach (Com.seq c d, σ) (.seq c' d, σ') :=
  Reach.map (C := fun s : State => (Com.seq s.1 d, s.2)) (fun h => Step.seq h) h

/-! ## What a program leaves alone -/

/-- The variables that a command assigns to. -/
def Com.sets : Com → List Name
  | .skip         => []
  | .assign x _   => [x]
  | .seq c d      => c.sets ++ d.sets
  | .ite _ c d    => c.sets ++ d.sets
  | .loop _ _ _ c => c.sets

/-- `σ` and `σ'` differ at most in the variables `xs`. -/
def Agree (xs : List Name) (σ σ' : Store) : Prop := ∀ x, x ∉ xs → σ' x = σ x

theorem Agree.refl : Agree xs σ σ := fun _ _ => rfl

theorem Agree.trans (h : Agree xs σ σ') (h' : Agree xs σ' σ'') : Agree xs σ σ'' :=
  fun x hx => (h' x hx).trans (h x hx)

theorem Agree.mono (h : Agree xs σ σ') (hs : ∀ x ∈ xs, x ∈ ys) : Agree ys σ σ' :=
  fun x hx => h x fun hx' => hx (hs x hx')

theorem Agree.set : Agree [x] σ (σ.set x n) := fun y hy => by
  simp only [List.mem_singleton] at hy
  simp [Store.set, hy]

theorem Step.agree {s s' : State} (h : Step s s') :
    Agree s.1.sets s.2 s'.2 ∧ ∀ x ∈ s'.1.sets, x ∈ s.1.sets := by
  induction h with
  | assign => exact ⟨.set, by simp [Com.sets]⟩
  | seq _ ih =>
    refine ⟨ih.1.mono fun x hx => List.mem_append_left _ hx, fun x hx => ?_⟩
    exact (List.mem_append.1 hx).elim (fun h => List.mem_append_left _ (ih.2 x h))
      (List.mem_append_right _)
  | again => exact ⟨.refl, by simp [Com.sets]⟩
  | _ => exact ⟨.refl, by simp +contextual [Com.sets]⟩

theorem Reach.agree {s s' : State} (h : Reach s s') : Agree s.1.sets s.2 s'.2 :=
  (Reach.keeps (I := fun t : State => Agree s.1.sets s.2 t.2 ∧ ∀ x ∈ t.1.sets, x ∈ s.1.sets)
    (fun h i => ⟨i.1.trans ((Step.agree h).1.mono i.2), fun x hx => i.2 x ((Step.agree h).2 x hx)⟩)
    h ⟨.refl, fun _ => id⟩).1

/-! ## Running -/

/-- Takes at most `k` steps, and gives the store if the program has then halted. -/
def run : Nat → Com → Store → Option Store
  | k, c, σ => match next c σ, k with
    | none,          _     => some σ
    | some _,        0     => none
    | some (c', σ'), k + 1 => run k c' σ'

theorem run_sound : ∀ {k c σ σ'}, run k c σ = some σ' → Ev (c, σ) (Com.skip, σ')
  | k, c, σ, σ', h => by
    unfold run at h
    split at h
    · next hn => cases h; cases next_none hn; exact .val rfl
    · cases h
    · next hn => exact .step (next_sound hn) (run_sound h)

end Proof.While
