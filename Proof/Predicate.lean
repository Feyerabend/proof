import Proof.Linear

/-!
# Predicates on integers

A checker for a programming language has to decide whether one condition follows from
another. This file does that for any language. The conditions are linear, `s ≤ t`, `s = t`,
`s ≠ t`, `∧` and `∨`, and they are about variables from any type `V` whose elements can be
compared. A language chooses `V`, and thereby what the numbers in a condition are.

`entail p q` computes whether `q` follows from `p`, and `entail_sound` says that a yes is
right. A no may mean only that the question was too hard: `Proof.Linear` counts with rational
numbers, so what is true only because the numbers are integers may be missed.

Besides the variables there are numbers bound by `∀`, which need not occur in any program.
They are called `gh 0`, `gh 1`, … with the innermost first. `holds ρ η` takes their values
from `ρ` and those of the variables from `η`.
-/

namespace Proof.Predicate
open Linear

/-! ## Terms and predicates -/

inductive Tm (V : Type)
  | lit (n : Int)
  | var (v : V)
  /-- A number bound by `∀`. -/
  | gh  (k : Nat)
  | add (s t : Tm V)
  | sub (s t : Tm V)
  /-- A constant times a term. -/
  | mul (n : Int) (t : Tm V)

inductive P (V : Type)
  | tt
  | le  (s t : Tm V)
  | eq  (s t : Tm V)
  | ne  (s t : Tm V)
  | and (p q : P V)
  | or  (p q : P V)

/-- `s < t` -/
abbrev P.lt (s t : Tm V) : P V := .le (.add s (.lit 1)) t

namespace Tm

def eval (ρ : Nat → Int) (η : V → Int) : Tm V → Int
  | lit n   => n
  | var v   => η v
  | gh k    => ρ k
  | add s t => s.eval ρ η + t.eval ρ η
  | sub s t => s.eval ρ η - t.eval ρ η
  | mul n t => n * t.eval ρ η

def bind (σ : V → Tm W) : Tm V → Tm W
  | lit n   => lit n
  | var v   => σ v
  | gh k    => gh k
  | add s t => add (s.bind σ) (t.bind σ)
  | sub s t => sub (s.bind σ) (t.bind σ)
  | mul n t => mul n (t.bind σ)

/-- Like `bind`, but fails if a variable has no counterpart. -/
def part (σ : V → Option (Tm W)) : Tm V → Option (Tm W)
  | lit n   => some (lit n)
  | var v   => σ v
  | gh k    => some (gh k)
  | add s t => match s.part σ, t.part σ with
    | some s, some t => some (add s t)
    | _,      _      => none
  | sub s t => match s.part σ, t.part σ with
    | some s, some t => some (sub s t)
    | _,      _      => none
  | mul n t => (t.part σ).map (mul n)

/-- Make room for a new `gh 0`. -/
def up : Tm V → Tm V
  | lit n   => lit n
  | var v   => var v
  | gh k    => gh (k + 1)
  | add s t => add s.up t.up
  | sub s t => sub s.up t.up
  | mul n t => mul n t.up

theorem eval_bind (ρ : Nat → Int) (η : W → Int) (σ : V → Tm W) (t : Tm V) :
    (t.bind σ).eval ρ η = t.eval ρ fun v => (σ v).eval ρ η := by
  induction t <;> simp_all [bind, eval]

theorem eval_part {ρ : Nat → Int} {η : V → Int} {η' : W → Int} {σ : V → Option (Tm W)}
    (hσ : ∀ v t, σ v = some t → η v = t.eval ρ η') :
    ∀ {t : Tm V} {t'}, t.part σ = some t' → t.eval ρ η = t'.eval ρ η' := by
  intro t
  induction t with
  | lit | gh => intro t' h; cases h; rfl
  | var v =>
    intro t' h
    exact hσ v t' h
  | add s t ihs iht | sub s t ihs iht =>
    intro t' h
    simp only [part] at h
    split at h
    · next hs ht => cases h; simp only [eval, ihs hs, iht ht]
    · cases h
  | mul n t ih =>
    intro t' h
    simp only [part, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    simp only [eval, ih hu]

/-- The values of the bound numbers when a new one is added. -/
def ext (n : Int) (ρ : Nat → Int) : Nat → Int
  | 0     => n
  | k + 1 => ρ k

theorem eval_up (n : Int) (ρ : Nat → Int) (η : V → Int) (t : Tm V) :
    t.up.eval (ext n ρ) η = t.eval ρ η := by
  induction t <;> simp_all [up, eval, ext]

end Tm
open Tm (ext)

namespace P

def holds (ρ : Nat → Int) (η : V → Int) : P V → Prop
  | tt      => True
  | le s t  => s.eval ρ η ≤ t.eval ρ η
  | eq s t  => s.eval ρ η = t.eval ρ η
  | ne s t  => s.eval ρ η ≠ t.eval ρ η
  | and p q => p.holds ρ η ∧ q.holds ρ η
  | or p q  => p.holds ρ η ∨ q.holds ρ η

def bind (σ : V → Tm W) : P V → P W
  | tt      => tt
  | le s t  => le (s.bind σ) (t.bind σ)
  | eq s t  => eq (s.bind σ) (t.bind σ)
  | ne s t  => ne (s.bind σ) (t.bind σ)
  | and p q => and (p.bind σ) (q.bind σ)
  | or p q  => or (p.bind σ) (q.bind σ)

def part (σ : V → Option (Tm W)) : P V → Option (P W)
  | tt      => some tt
  | le s t  => match s.part σ, t.part σ with
    | some s, some t => some (le s t)
    | _,      _      => none
  | eq s t  => match s.part σ, t.part σ with
    | some s, some t => some (eq s t)
    | _,      _      => none
  | ne s t  => match s.part σ, t.part σ with
    | some s, some t => some (ne s t)
    | _,      _      => none
  | and p q => match p.part σ, q.part σ with
    | some p, some q => some (and p q)
    | _,      _      => none
  | or p q  => match p.part σ, q.part σ with
    | some p, some q => some (or p q)
    | _,      _      => none

def up : P V → P V
  | tt      => tt
  | le s t  => le s.up t.up
  | eq s t  => eq s.up t.up
  | ne s t  => ne s.up t.up
  | and p q => and p.up q.up
  | or p q  => or p.up q.up

theorem holds_bind (ρ : Nat → Int) (η : W → Int) (σ : V → Tm W) (p : P V) :
    (p.bind σ).holds ρ η = p.holds ρ fun v => (σ v).eval ρ η := by
  induction p <;> simp_all [bind, holds, Tm.eval_bind]

theorem holds_part {ρ : Nat → Int} {η : V → Int} {η' : W → Int} {σ : V → Option (Tm W)}
    (hσ : ∀ v t, σ v = some t → η v = t.eval ρ η') :
    ∀ {p : P V} {p'}, p.part σ = some p' → p.holds ρ η = p'.holds ρ η' := by
  intro p
  induction p with
  | tt => intro p' h; cases h; rfl
  | le s t | eq s t | ne s t =>
    intro p' h
    simp only [part] at h
    split at h
    · next hs ht => cases h; simp only [holds, Tm.eval_part hσ hs, Tm.eval_part hσ ht]
    · cases h
  | and p q ihp ihq | or p q ihp ihq =>
    intro p' h
    simp only [part] at h
    split at h
    · next hp hq => cases h; simp only [holds, ihp hp, ihq hq]
    · cases h

/-- The part of `p` that can be stated in the new context. -/
def weaken (σ : V → Option (Tm W)) : P V → P W
  | and p q => and (p.weaken σ) (q.weaken σ)
  | p       => (p.part σ).getD tt

theorem holds_weaken {ρ : Nat → Int} {η : V → Int} {η' : W → Int} {σ : V → Option (Tm W)}
    (hσ : ∀ v t, σ v = some t → η v = t.eval ρ η') :
    ∀ {p : P V}, p.holds ρ η → (p.weaken σ).holds ρ η' := by
  have hp : ∀ p : P V, p.holds ρ η → ((p.part σ).getD tt).holds ρ η' := by
    intro p h
    cases e : p.part σ with
    | none => trivial
    | some p' => rw [holds_part hσ e] at h; exact h
  intro p
  induction p with
  | and p q ihp ihq => exact fun h => ⟨ihp h.1, ihq h.2⟩
  | _ => exact hp _

theorem holds_up (n : Int) (ρ : Nat → Int) (η : V → Int) (p : P V) :
    p.up.holds (ext n ρ) η = p.holds ρ η := by
  induction p <;> simp_all [up, holds, Tm.eval_up]

/-- The negation. -/
def neg : P V → P V
  | tt      => le (.lit 1) (.lit 0)
  | le s t  => lt t s
  | eq s t  => ne s t
  | ne s t  => eq s t
  | and p q => or p.neg q.neg
  | or p q  => and p.neg q.neg

theorem neg_ok {ρ : Nat → Int} {η : V → Int} : ∀ {p : P V}, ¬ p.holds ρ η → p.neg.holds ρ η
  | tt,      h => absurd trivial h
  | le s t,  h => by simp only [holds, neg, Tm.eval] at *; omega
  | eq s t,  h => h
  | ne s t,  h => Classical.not_not.1 h
  | and p q, h => by
    by_cases hp : p.holds ρ η
    · exact .inr (neg_ok fun hq => h ⟨hp, hq⟩)
    · exact .inl (neg_ok hp)
  | or p q,  h => ⟨neg_ok fun hp => h (.inl hp), neg_ok fun hq => h (.inr hq)⟩

end P

/-! ## Terms with a known value -/

/-- The value of a term without variables. -/
def Tm.const : Tm V → Option Int
  | .lit n   => some n
  | .add s t => match s.const, t.const with
    | some m, some n => some (m + n)
    | _,      _      => none
  | .sub s t => match s.const, t.const with
    | some m, some n => some (m - n)
    | _,      _      => none
  | .mul m t => t.const.map (m * ·)
  | _        => none

theorem Tm.const_ok {ρ : Nat → Int} {η : V → Int} : ∀ {t : Tm V} {n}, t.const = some n →
    t.eval ρ η = n
  | .lit _,   _, h => by cases h; rfl
  | .var _,   _, h | .gh _, _, h => nomatch h
  | .add s t, n, h | .sub s t, n, h => by
    simp only [Tm.const] at h
    split at h
    · next hs ht => cases h; simp only [Tm.eval, Tm.const_ok hs, Tm.const_ok ht]
    · cases h
  | .mul m t, n, h => by
    simp only [Tm.const, Option.map_eq_some_iff] at h
    obtain ⟨k, hk, rfl⟩ := h
    simp only [Tm.eval, Tm.const_ok hk]

/-! ## Predicates without bound numbers -/

/-- `t` with all bound numbers set to 0. -/
def Tm.ground : Tm V → Tm V
  | .lit n   => .lit n
  | .gh _    => .lit 0
  | .var v   => .var v
  | .add s t => .add s.ground t.ground
  | .sub s t => .sub s.ground t.ground
  | .mul n t => .mul n t.ground

def P.ground : P V → P V
  | .tt      => .tt
  | .le s t  => .le s.ground t.ground
  | .eq s t  => .eq s.ground t.ground
  | .ne s t  => .ne s.ground t.ground
  | .and p q => .and p.ground q.ground
  | .or p q  => .or p.ground q.ground

theorem Tm.eval_ground (ρ ρ' : Nat → Int) (η : V → Int) :
    ∀ t : Tm V, t.ground.eval ρ η = t.ground.eval ρ' η
  | .lit _ | .gh _ | .var _ => rfl
  | .add s t | .sub s t => by simp only [ground, eval, s.eval_ground ρ ρ', t.eval_ground ρ ρ']
  | .mul _ t => by simp only [ground, eval, t.eval_ground ρ ρ']

theorem P.holds_ground (ρ ρ' : Nat → Int) (η : V → Int) :
    ∀ p : P V, p.ground.holds ρ η = p.ground.holds ρ' η
  | .tt => rfl
  | .le s t | .eq s t | .ne s t => by
    simp only [ground, holds, Tm.eval_ground ρ ρ']
  | .and p q | .or p q => by simp only [ground, holds, p.holds_ground ρ ρ', q.holds_ground ρ ρ']

/-- Compute whether `p` holds. -/
def P.test (ρ : Nat → Int) (η : V → Int) : P V → Bool
  | .tt      => true
  | .le s t  => decide (s.eval ρ η ≤ t.eval ρ η)
  | .eq s t  => decide (s.eval ρ η = t.eval ρ η)
  | .ne s t  => decide (s.eval ρ η ≠ t.eval ρ η)
  | .and p q => p.test ρ η && q.test ρ η
  | .or p q  => p.test ρ η || q.test ρ η

theorem P.test_ok (ρ : Nat → Int) (η : V → Int) :
    ∀ p : P V, p.test ρ η = true ↔ p.holds ρ η
  | .tt => by simp [test, holds]
  | .le s t | .eq s t | .ne s t => by simp [test, holds]
  | .and p q | .or p q => by simp [test, holds, p.test_ok, q.test_ok]

/-! ## Does `q` follow from `p`? -/

def Tm.vars : Tm V → List V
  | .lit _ | .gh _           => []
  | .var v                   => [v]
  | .add s t | .sub s t      => s.vars ++ t.vars
  | .mul _ t                 => t.vars

def P.vars : P V → List V
  | .tt                      => []
  | .le s t | .eq s t | .ne s t => s.vars ++ t.vars
  | .and p q | .or p q       => p.vars ++ q.vars

theorem Tm.eval_congr {ρ : Nat → Int} {η η' : V → Int} :
    ∀ {t : Tm V}, (∀ v ∈ t.vars, η v = η' v) → t.eval ρ η = t.eval ρ η'
  | .lit _, _ | .gh _, _ => rfl
  | .var v, h => h v (List.mem_singleton.2 rfl)
  | .add s t, h | .sub s t, h => by
    simp only [Tm.eval, s.eval_congr fun v hv => h v (List.mem_append_left _ hv),
      t.eval_congr fun v hv => h v (List.mem_append_right _ hv)]
  | .mul _ t, h => by simp only [Tm.eval, t.eval_congr h]

theorem P.holds_congr {ρ : Nat → Int} {η η' : V → Int} :
    ∀ {p : P V}, (∀ v ∈ p.vars, η v = η' v) → p.holds ρ η = p.holds ρ η'
  | .tt, _ => rfl
  | .le s t, h | .eq s t, h | .ne s t, h => by
    simp only [P.holds, s.eval_congr fun v hv => h v (List.mem_append_left _ hv),
      t.eval_congr fun v hv => h v (List.mem_append_right _ hv)]
  | .and p q, h | .or p q, h => by
    simp only [P.holds, p.holds_congr fun v hv => h v (List.mem_append_left _ hv),
      q.holds_congr fun v hv => h v (List.mem_append_right _ hv)]

/-- The bound numbers in even positions, the variables in odd ones. -/
def mix (ρ x : Nat → Int) (k : Nat) : Int := if k % 2 = 0 then ρ (k / 2) else x (k / 2)

def row : Tm Nat → Row
  | .lit n   => ([], n)
  | .var v   => (unit (2 * v + 1), 0)
  | .gh k    => (unit (2 * k), 0)
  | .add s t => (vadd (row s).1 (row t).1, (row s).2 + (row t).2)
  | .sub s t => (vadd (row s).1 (scale (-1) (row t).1), (row s).2 - (row t).2)
  | .mul n t => (scale n (row t).1, n * (row t).2)

theorem row_eval (ρ : Nat → Int) (x : Nat → Int) (t : Tm Nat) :
    dot (row t).1 (mix ρ x) + (row t).2 = t.eval ρ x := by
  induction t with
  | lit n => simp [row, dot, Tm.eval]
  | var v =>
    have h₁ : (2 * v + 1) % 2 = 1 := by omega
    have h₂ : (2 * v + 1) / 2 = v := by omega
    simp [row, dot_unit, mix, h₁, h₂, Tm.eval]
  | gh k => simp [row, dot_unit, mix, Tm.eval]
  | add s t hs ht => simp only [row, dot_vadd, Tm.eval, ← hs, ← ht]; omega
  | sub s t hs ht => simp only [row, dot_vadd, dot_scale, Tm.eval, ← hs, ← ht]; omega
  | mul n t ht => simp only [row, dot_scale, Tm.eval, ← ht, Int.mul_add]

/-- `s ≤ t` as a row. -/
def leRow (s t : Tm Nat) : Row := row (.sub t s)

theorem leRow_sat {ρ : Nat → Int} {x : Nat → Int} {s t : Tm Nat} :
    (leRow s t).Sat (mix ρ x) ↔ s.eval ρ x ≤ t.eval ρ x := by
  rw [Row.Sat, leRow, row_eval, Tm.eval]; omega

/-- The rows that must hold: those that are not under any `or`. -/
def must : P Nat → List Row
  | .le s t  => [leRow s t]
  | .eq s t  => [leRow s t, leRow t s]
  | .and p q => must p ++ must q
  | _        => []

theorem must_sat {ρ : Nat → Int} {x : Nat → Int} : ∀ {p : P Nat}, p.holds ρ x →
    ∀ r ∈ must p, r.Sat (mix ρ x)
  | .tt,      _ | .ne _ _, _ | .or _ _, _ => by simp [must]
  | .le s t,  h => by simpa [must] using leRow_sat.2 h
  | .eq s t,  h => by
    have h : s.eval ρ x = t.eval ρ x := h
    simp only [must, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨leRow_sat.2 (by omega), leRow_sat.2 (by omega)⟩
  | .and p q, h => fun r hr =>
    (List.mem_append.1 hr).elim (must_sat h.1 r) (must_sat h.2 r)

/-- Goes through the cases of a predicate. `rs` is the rows so far and `k` checks the rest.
Before a case is split, it is tested whether the rows already contradict each other. -/
def close : P Nat → List Row → (List Row → Bool) → Bool
  | .tt,      rs, k => k rs
  | .le s t,  rs, k => k (rs.insert (leRow s t))
  | .eq s t,  rs, k => k ((rs.insert (leRow s t)).insert (leRow t s))
  | .ne s t,  rs, k => refute rs || (k (rs.insert (leRow (.add s (.lit 1)) t)) &&
      k (rs.insert (leRow (.add t (.lit 1)) s)))
  | .and p q, rs, k => close p rs fun rs => close q rs k
  | .or p q,  rs, k => refute rs || (close p rs k && close q rs k)

theorem insert_sat {y : Nat → Int} {rs : List Row} {r : Row} (h : ∀ r ∈ rs, r.Sat y)
    (hr : r.Sat y) : ∀ r' ∈ rs.insert r, r'.Sat y := fun r' h' =>
  (List.mem_insert_iff.1 h').elim (fun e => e ▸ hr) (h r')

/-- If the predicate is true, and the rows as well, then not all cases are closed. -/
theorem close_sound {ρ : Nat → Int} {x : Nat → Int} : ∀ {p : P Nat} {rs : List Row}
    {k : List Row → Bool}, (∀ rs, k rs = true → ¬ ∀ r ∈ rs, r.Sat (mix ρ x)) →
    close p rs k = true → p.holds ρ x → ¬ ∀ r ∈ rs, r.Sat (mix ρ x)
  | .tt,      _, _, hk, h, _, hs => hk _ h hs
  | .le s t,  _, _, hk, h, hp, hs => hk _ h (insert_sat hs (leRow_sat.2 hp))
  | .eq s t,  _, _, hk, h, hp, hs => by
    have hp : s.eval ρ x = t.eval ρ x := hp
    exact hk _ h (insert_sat (insert_sat hs (leRow_sat.2 (by omega))) (leRow_sat.2 (by omega)))
  | .ne s t,  _, _, hk, h, hp, hs => by
    have hp : s.eval ρ x ≠ t.eval ρ x := hp
    simp only [close, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h₁, h₂⟩
    · exact refute_sound h hs
    · rcases Int.lt_or_gt_of_ne hp with hp | hp
      · exact hk _ h₁ (insert_sat hs (leRow_sat.2 (by simp only [Tm.eval]; omega)))
      · exact hk _ h₂ (insert_sat hs (leRow_sat.2 (by simp only [Tm.eval]; omega)))
  | .and p q, _, _, hk, h, hp, hs =>
    close_sound (p := p) (fun _ h => close_sound (p := q) hk h hp.2) h hp.1 hs
  | .or p q,  _, _, hk, h, hp, hs => by
    simp only [close, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h₁, h₂⟩
    · exact refute_sound h hs
    · exact hp.elim (fun hp => close_sound hk h₁ hp hs) (fun hp => close_sound hk h₂ hp hs)

/-- No numbers satisfy `p`, because all its cases contradict themselves. The variables are
numbered in the order they occur. -/
def never [DecidableEq V] (p : P V) : Bool :=
  let vs := p.vars.eraseDups
  let q : P Nat := p.bind fun v => .var (vs.idxOf v)
  close q (must q).eraseDups refute

theorem never_ok [DecidableEq V] {p : P V} (h : never p = true) (ρ : Nat → Int) (η : V → Int) :
    ¬ p.holds ρ η := by
  intro hp
  unfold never at h
  generalize hvs : p.vars.eraseDups = vs at h
  let x : Nat → Int := fun i => ((vs[i]?).map η).getD 0
  have hm : ∀ v ∈ p.vars, η v = x (vs.idxOf v) := by
    intro v hv
    have hk := List.idxOf_lt_length_of_mem (hvs ▸ List.mem_eraseDups.2 hv : v ∈ vs)
    simp only [x, List.getElem?_eq_getElem hk, List.getElem_idxOf hk, Option.map, Option.getD]
  rw [P.holds_congr hm] at hp
  have hq : (p.bind fun v => .var (vs.idxOf v) : P Nat).holds ρ x := by
    rw [P.holds_bind]; exact hp
  exact close_sound (fun _ h => refute_sound h) h hq fun r hm =>
    must_sat hq r (List.mem_eraseDups.1 hm)

/-- `entail p q`: every choice of numbers that satisfies `p` satisfies `q`, because `p` and
the negation of `q` contradict each other. -/
def entail [DecidableEq V] (p q : P V) : Bool :=
  match q with
  | .tt => true
  | q   => never (.and q.neg p)

theorem entail_sound [DecidableEq V] {p q : P V} (h : entail p q = true) {ρ : Nat → Int}
    {η : V → Int} (hp : p.holds ρ η) : q.holds ρ η := by
  unfold entail at h
  split at h
  · trivial
  · exact Classical.byContradiction fun hq => never_ok h ρ η ⟨P.neg_ok hq, hp⟩

end Proof.Predicate
