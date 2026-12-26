/-!
# What the languages have in common

A language is a type of states, a relation that says how a state takes a step, and the states
that are answers. An answer takes no step, and a state has at most one next step. Everything
here follows from that alone, so it holds for every language:

* `Reach.unique`: a program has at most one answer.
* `Reach.keeps`: what each step preserves holds for everything the program reaches.
* `SemE`: what a program does within `k` steps, for claims about programs that may run for ever.
* `Simulation`: when one language carries out another, the two give the same answers.

A state may be an expression, a command with a store, or a machine with a stack. Languages that
make random choices or run threads are not covered, since a state there can have several next
steps.
-/

namespace Proof

class Language (S : Type u) where
  Step  : S → S → Prop
  Final : S → Prop
  /-- An answer takes no step. -/
  final_stops : Final s → ¬ Step s s'
  /-- There is at most one next step. -/
  det : Step s a → Step s b → a = b

open Language (Step Final final_stops det)

/-! ## Computation -/

section
variable {S : Type u} [Language S]

/-- `Steps k a b`: exactly `k` steps lead from `a` to `b`. -/
inductive Steps : Nat → S → S → Prop
  | refl : Steps 0 a a
  | cons : Step a b → Steps k b c → Steps (k + 1) a c

/-- `a` computes to `b`. -/
def Reach (a b : S) : Prop := ∃ k, Steps k a b

variable {a b c s v w : S}

namespace Reach

theorem refl : Reach a a := ⟨0, .refl⟩

theorem step (s : Step a b) : Reach b c → Reach a c
  | ⟨_, h⟩ => ⟨_, .cons s h⟩

theorem trans : Reach a b → Reach b c → Reach a c := by
  rintro ⟨_, h⟩ h'
  induction h with
  | refl => exact h'
  | cons s _ ih => exact .step s (ih h')

/-- What preserves each step preserves computation, also into another language. In particular,
what can compute on its own can compute inside a larger program. -/
theorem map {T : Type v} [Language T] {C : S → T}
    (hC : ∀ {a b}, Step a b → Step (C a) (C b)) : Reach a b → Reach (C a) (C b) := by
  rintro ⟨_, h⟩
  induction h with
  | refl => exact .refl
  | cons s _ ih => exact .step (hC s) ih

/-- What every step preserves holds for everything that is reached. -/
theorem keeps {I : S → Prop} (hI : ∀ {a b}, Step a b → I a → I b) :
    Reach a b → I a → I b := by
  rintro ⟨_, h⟩
  induction h with
  | refl => exact id
  | cons s _ ih => exact fun i => ih (hI s i)

end Reach

/-! ## Answers -/

/-- `s` computes to the answer `v`. -/
def Ev (s v : S) : Prop := Final v ∧ Reach s v

namespace Ev

theorem val (h : Final v) : Ev v v := ⟨h, .refl⟩

theorem step (s : Step a b) (h : Ev b v) : Ev a v := ⟨h.1, .step s h.2⟩

/-- What `a` computes to, the next step also computes to. -/
theorem after (s : Step a b) : Ev a v → Ev b v := by
  rintro ⟨hv, _, h⟩
  cases h with
  | refl => exact (final_stops hv s).elim
  | cons s' h => cases det s s'; exact ⟨hv, _, h⟩

/-- A program has at most one answer. -/
theorem unique : Ev s v → Ev s w → v = w := by
  rintro ⟨hv, _, h⟩ h'
  induction h with
  | refl =>
    obtain ⟨_, _, h'⟩ := h'
    cases h' with
    | refl => rfl
    | cons s _ => exact (final_stops hv s).elim
  | cons s _ ih => exact ih hv (h'.after s)

end Ev

theorem Reach.unique (h : Reach s v) (hv : Final v)
    (h' : Reach s w) (hw : Final w) : v = w :=
  Ev.unique ⟨hv, h⟩ ⟨hw, h'⟩

/-! ## Good for `k` steps -/

/-- After at most `k` steps the program is either a good value or can take another step. -/
def SemE (V : Nat → S → Prop) (k : Nat) (e : S) : Prop :=
  ∀ j e', j ≤ k → Steps j e e' → (Final e' ∧ V (k - j) e') ∨ ∃ e'', Step e' e''

variable {V : Nat → S → Prop} {e e' : S} {k : Nat}

theorem SemE.now (h : SemE V k e) : (Final e ∧ V k e) ∨ ∃ e', Step e e' :=
  h 0 e (Nat.zero_le _) .refl

theorem SemE.step (h : SemE V (k + 1) e) (s : Step e e') : SemE V k e' := by
  intro j e'' hj hs
  have := h (j + 1) e'' (Nat.succ_le_succ hj) (.cons s hs)
  rwa [Nat.add_sub_add_right] at this

theorem SemE.ofVal (hv : Final e) (h : V k e) : SemE V k e := by
  intro j e' _ hs
  cases hs with
  | refl => exact .inl ⟨hv, h⟩
  | cons s _ => exact (final_stops hv s).elim

theorem SemE.ofStep (hs : ∃ e', Step e e')
    (h : ∀ i e', k = i + 1 → Step e e' → SemE V i e') : SemE V k e := by
  intro j e' hj hr
  cases hr with
  | refl => exact .inr hs
  | @cons _ _ m _ s hr =>
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have := h i _ rfl s m e' (by omega) hr
    rwa [Nat.add_sub_add_right]

theorem SemE.imp {W : Nat → S → Prop}
    (h : SemE V k e) (f : ∀ j v, j ≤ k → V j v → W j v) : SemE W k e := by
  intro j e' hj hs
  rcases h j e' hj hs with ⟨hv, h⟩ | h
  · exact .inl ⟨hv, f _ _ (Nat.sub_le _ _) h⟩
  · exact .inr h

/-- Like `imp`, when the value may be used. -/
theorem SemE.bindVal {W : Nat → S → Prop}
    (h : SemE V k e) (f : ∀ j v, j ≤ k → Final v → V j v → W j v) : SemE W k e := by
  intro j e' hj hs
  rcases h j e' hj hs with ⟨hv, h⟩ | h
  · exact .inl ⟨hv, f _ _ (Nat.sub_le _ _) hv h⟩
  · exact .inr h

/-- What is good on its own is good inside `C`, if `C` is good for every value that can come out.
By `inv` the whole takes no other step than the one inside `C`. -/
theorem SemE.inside {T : Type v} [Language T] {W : Nat → T → Prop} (C : S → T)
    (cong : ∀ {e e'}, Step e e' → Step (C e) (C e'))
    (inv : ∀ {e x}, ¬ Final e → Step (C e) x → ∃ e', Step e e' ∧ x = C e')
    (h : SemE V k e)
    (hC : ∀ j v, j ≤ k → Final v → V j v → SemE W j (C v)) : SemE W k (C e) := by
  induction k generalizing e with
  | zero =>
    rcases h.now with ⟨hv, h⟩ | ⟨e', s⟩
    · exact hC _ _ (Nat.le_refl _) hv h
    · exact .ofStep ⟨_, cong s⟩ (fun _ _ h => nomatch h)
  | succ k ih =>
    rcases h.now with ⟨hv, h⟩ | ⟨e', s⟩
    · exact hC _ _ (Nat.le_refl _) hv h
    · refine .ofStep ⟨_, cong s⟩ ?_
      intro i x hi sx
      cases hi
      obtain ⟨e₁, s₁, rfl⟩ := inv (fun hv => final_stops hv s) sx
      exact ih (h.step s₁) (fun j v hj => hC j v (Nat.le_succ_of_le hj))

theorem SemE.head (s : Step e e₁) (h : ∀ i, k = i + 1 → SemE V i e₁) : SemE V k e :=
  .ofStep ⟨_, s⟩ fun i _ hi s' => det s s' ▸ h i hi

theorem SemE.and {W : Nat → S → Prop} (h : SemE V k e) (h' : SemE W k e) :
    SemE (fun i v => V i v ∧ W i v) k e := by
  intro j e' hj hs
  rcases h j e' hj hs with ⟨hv, h⟩ | h
  · rcases h' j e' hj hs with ⟨_, h'⟩ | ⟨_, s⟩
    · exact .inl ⟨hv, h, h'⟩
    · exact (final_stops hv s).elim
  · exact .inr h

theorem SemE.all [Inhabited ι] {V : ι → Nat → S → Prop} (h : ∀ n, SemE (V n) k e) :
    SemE (fun j v => Final v ∧ ∀ n, V n j v) k e := by
  intro j e' hj hs
  rcases h default j e' hj hs with ⟨hv, _⟩ | h'
  · refine .inl ⟨hv, hv, fun n => ?_⟩
    rcases h n j e' hj hs with ⟨_, h⟩ | ⟨_, s⟩
    · exact h
    · exact (final_stops hv s).elim
  · exact .inr h'

end

/-! ## One language that carries out another -/

/-- The states `m` of `M` stand for programs `s` in `S`, as `R m s` says. Each step of `M` is
either exactly one step of `S`, or bookkeeping that leaves the program as it was. `work` bounds
the bookkeeping, so that it cannot go on for ever. -/
structure Simulation (M : Type u) (S : Type v) [Language M] [Language S]
    (R : M → S → Prop) where
  work : M → Nat
  step {m m' : M} {s : S} : R m s → Step m m' →
    (R m' s ∧ work m' < work m) ∨ ∃ s', Step s s' ∧ R m' s'
  /-- `M` stops only when both are done. -/
  stop {m : M} {s : S} : R m s → (∀ m', ¬ Step m m') →
    Final m ∧ Final s

namespace Simulation

variable {M : Type u} {S : Type v} [Language M] [Language S] {R : M → S → Prop} {m m' : M}
  {s v : S}

/-- Whatever `M` reaches stands for something that `S` reaches. -/
theorem reach (F : Simulation M S R) (r : R m s) : Reach m m' → ∃ s', Reach s s' ∧ R m' s' := by
  rintro ⟨_, h⟩
  induction h generalizing s with
  | refl => exact ⟨s, .refl, r⟩
  | cons t _ ih =>
    rcases F.step r t with ⟨r, _⟩ | ⟨_, t, r⟩
    · exact ih r
    · obtain ⟨s', h, r⟩ := ih r
      exact ⟨s', .step t h, r⟩

/-- An answer in `M` stands for the answer in `S`. -/
theorem sound (F : Simulation M S R) (r : R m s) (h : Ev m m') :
    ∃ v, Ev s v ∧ R m' v := by
  obtain ⟨v, hs, r⟩ := F.reach r h.2
  exact ⟨v, ⟨(F.stop r fun _ => final_stops h.1).2, hs⟩, r⟩

/-- If `S` has an answer, `M` finds it. -/
theorem complete (F : Simulation M S R) (r : R m s) (h : Ev s v) :
    ∃ m', Ev m m' ∧ R m' v := by
  obtain ⟨hv, j, hs⟩ := h
  exact go j r hv hs
where
  go (j : Nat) {m : M} {s : S} (r : R m s) (hv : Final v) (hs : Steps j s v) :
      ∃ m', Ev m m' ∧ R m' v := by
    by_cases h : ∃ m', Step m m'
    · obtain ⟨m₁, t⟩ := h
      rcases F.step r t with ⟨r, _⟩ | ⟨s', t', r⟩
      · obtain ⟨m', e, r⟩ := go j r hv hs
        exact ⟨m', e.step t, r⟩
      · cases hs with
        | refl => exact (final_stops hv t').elim
        | cons t'' hs =>
          cases det t' t''
          obtain ⟨m', e, r⟩ := go _ r hv hs
          exact ⟨m', e.step t, r⟩
    · have ⟨hm, hs'⟩ := F.stop r fun m' t => h ⟨m', t⟩
      cases hs with
      | refl => exact ⟨m, .val hm, r⟩
      | cons t _ => exact (final_stops hs' t).elim
  termination_by (j, F.work m)

/-- The one halts exactly when the other does. -/
theorem halts (F : Simulation M S R) (r : R m s) : (∃ m', Ev m m') ↔ ∃ v, Ev s v :=
  ⟨fun ⟨_, h⟩ => (F.sound r h).imp fun _ h => h.1,
    fun ⟨_, h⟩ => (F.complete r h).imp fun _ h => h.1⟩

end Simulation

end Proof
