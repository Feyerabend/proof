import Lcore.Proof.Consistency
import Std.Data.HashMap

/-!
# Deciding equality in the type theory of lcore

The functions here compare types and terms. Each of them returns its answer together with a
proof that the answer holds in the model of `Lcore/Proof/Model.lean`, so a wrong "yes" is impossible.
"No" also covers the case where the fuel runs out.

The comparison follows the type: functions are compared by applying them to a new variable, and
pairs by comparing their components. `squash` and `funext` stay stuck, as in lcore, although the
model evaluates them.
-/

namespace Proof.Lcore
open Tm

attribute [local simp] cons_shift cons_eta

/-! ## Evaluation of open terms -/

/-- `squash x` and `funext`, which the model evaluates but the checker leaves alone. -/
def axiomatic : Tm → Bool
  | app (con .squash) _ => true
  | con .funext => true
  | _ => false

/-- `step` without the rules for `squash` and `funext`. -/
def kstep : Tm → Option Tm
  | app f a =>
    if axiomatic f then none else
    match red f a with
    | some t => some t
    | none =>
      match kstep f with
      | some f' => some (app f' a)
      | none => if waits f then (kstep a).map (app f) else none
  | _ => none

theorem red_sub (σ : Sub) (h : red f a = some t) : red (f.sub σ) (a.sub σ) = some (t.sub σ) := by
  unfold red at h
  split at h <;> cases h <;> simp [red, up_eq]

theorem waits_sub (σ : Sub) (h : waits f = true) : waits (f.sub σ) = true := by
  unfold waits at h
  split at h <;> first | rfl | simp at h

theorem kstep_sub (σ : Sub) : ∀ {a a'}, kstep a = some a' → step (a.sub σ) = some (a'.sub σ)
  | app f a, a', h => by
    unfold kstep at h
    split at h
    · cases h
    · split at h
      · next h' => cases h; exact step_red (red_sub σ h')
      · split at h
        · next h' => cases h; exact step_app (kstep_sub σ h')
        · split at h
          · next w =>
            cases e : kstep a with
            | none => simp [e] at h
            | some b => simp [e] at h; cases h; exact step_arg (waits_sub σ w) (kstep_sub σ e)
          · cases h
  | var _, _, h | .base _, _, h | con _, _, h | .lam _, _, h | .bind _ _ _, _, h => by
    simp [kstep] at h

/-- `a` evaluates to `b` whatever the variables stand for. -/
def Evals (a b : Tm) : Prop := ∀ σ, Red (a.sub σ) (b.sub σ)

/-- Evaluate until nothing more happens at the head, or until the fuel is spent. -/
def whnfN : Nat → (a : Tm) → {b // Evals a b}
  | 0, a => ⟨a, fun _ => .refl⟩
  | n + 1, a =>
    match h : kstep a with
    | none => ⟨a, fun _ => .refl⟩
    | some a' => let ⟨b, hb⟩ := whnfN n a'; ⟨b, fun σ => .head (kstep_sub σ h) (hb σ)⟩

def whnf (a : Tm) : {b // Evals a b} := whnfN 1000000 a

/-! ## Evaluation and equality in the model -/

theorem SemT.whnf (h : SemT Γ A A) (r : Evals A A') : SemT Γ A A' := fun σ σ' e =>
  ((h σ σ' e).symm.contractl (r σ')).symm

theorem SemT.expand (ra : Evals A A') (rb : Evals B B') (h : SemT Γ A' B') : SemT Γ A B :=
  fun σ σ' e => (((h σ σ' e).redl (ra σ)).symm.redl (rb σ')).symm

theorem Sem.whnf (h : Sem Γ a a A) (r : Evals a a') : Sem Γ a a' A := fun σ σ' e =>
  ((h σ σ' e).back.unredl (r σ')).back

theorem Sem.expand (ra : Evals a a') (rb : Evals b b') (h : Sem Γ a' b' A) : Sem Γ a b A :=
  fun σ σ' e => (h σ σ' e).red (ra σ) (rb σ')

/-- What holds in the empty context holds everywhere. -/
theorem Sem.anywhere (h : Sem [] a b A) : Sem Γ a b A := fun σ σ' _ => h σ σ' trivial
theorem SemT.anywhere (h : SemT [] A B) : SemT Γ A B := fun σ σ' _ => h σ σ' trivial

theorem Sem.right (h : Sem Γ a b A) : Sem Γ b b A := h.symm.left

/-- A type equal to a type in `Type_l` is itself in `Type_l`. -/
theorem SemT.sem (hA : Sem Γ A A (type l)) (h : SemT Γ A B) : Sem Γ A B (type l) :=
  .of_ur fun σ σ' e =>
    have ⟨i, c, c', u⟩ := hA.ur e
    ⟨i, c, c', u.of_ty (h σ σ' e)⟩

/-! ## Contexts, variables and formation of types -/

theorem Env.tail : Env (A :: Γ) σ σ' → Env Γ (comp shift σ) (comp shift σ') := fun h => h.1

theorem Sem.wk (h : Sem Γ a b A) : Sem (B :: Γ) a.wk b.wk A.wk := fun σ σ' e => by
  simpa using h _ _ e.tail

theorem SemT.wk (h : SemT Γ A A') : SemT (B :: Γ) A.wk A'.wk := fun σ σ' e => by
  simpa using h _ _ e.tail

theorem Sem.var (l : Look Γ i A) : Sem Γ (var i) (var i) A := fun _ _ e => e.look l

theorem Sem.v0 : Sem (A :: Γ) (.var 0) (.var 0) A.wk := .var .zero
theorem Sem.v1 : Sem (B :: A :: Γ) (.var 1) (.var 1) A.wk.wk := .var (.succ .zero)
theorem Sem.v2 : Sem (C :: B :: A :: Γ) (.var 2) (.var 2) A.wk.wk.wk := .var (.succ (.succ .zero))

theorem SemT.inst (h : SemT (A :: Γ) B B') (k : Sem Γ a a' A) : SemT Γ (B.inst a) (B'.inst a') :=
  fun σ σ' e => by simpa [up_eq] using h.open e (k σ σ' e)

/-- Replace the type of the last variable by an equal type. -/
theorem SemT.ctx (h : SemT Γ A A') (k : SemT (A' :: Γ) B B') : SemT (A :: Γ) B B' :=
  fun _ _ ⟨e, l⟩ => k _ _ ⟨e, l.cast (h _ _ e) (h.right _ _ e)⟩

theorem SemT.sum_inv (h : SemT Γ (.sum A B) (.sum A' B')) : SemT Γ A A' ∧ SemT Γ B B' :=
  ⟨fun σ σ' e => (Lcore.sum_inv (h σ σ' e)).1, fun σ σ' e => (Lcore.sum_inv (h σ σ' e)).2⟩

theorem SemT.trunc_inv (h : SemT Γ (.trunc A) (.trunc A')) : SemT Γ A A' :=
  fun σ σ' e => Lcore.trunc_inv (h σ σ' e)

theorem SemT.id_inv (h : SemT Γ (.Id A a b) (.Id A a b)) : Sem Γ a a A ∧ Sem Γ b b A :=
  ⟨fun σ σ' e => (Lcore.id_inv (h σ σ' e)).1, fun σ σ' e => (Lcore.id_inv (h σ σ' e)).2⟩

/-- In the model two elements of an identity type are always equal. The comparison below uses this
only after it has compared the parts of the two proofs. -/
theorem Sem.id_ext (h : Sem Γ p p (.Id A a b)) (k : Sem Γ q q (.Id A a b)) : Sem Γ p q (.Id A a b) := by
  intro σ σ' e
  have ⟨ha, hb⟩ := h.isTy.id_inv
  have h := h σ σ' e
  have k := k σ σ' e
  simp only [sub] at h k ⊢
  rw [El_id (ha σ σ' e) (hb σ σ' e)] at h k ⊢
  exact ⟨h.1, h.2.1, k.2.2⟩

/-- A function applied to a new variable. -/
theorem Sem.atNew (h : Sem Γ f g (pi A B)) : Sem (A :: Γ) (.app f.wk (.var 0)) (.app g.wk (.var 0)) B := by
  simpa using h.wk.app .v0

/-- The function restricted to the left elements of a sum. -/
theorem Sem.atInl (h : Sem Γ f g (pi (.sum A B) C)) :
    Sem Γ (.lam (.app f.wk (.inl (.var 0)))) (.lam (.app g.wk (.inl (.var 0))))
      (pi A (C.sub (cons (.inl (.var 0)) shift))) := by
  have t := h.isTy.dom.sum_inv
  refine .lam t.1 ?_
  simpa [up_eq] using h.wk.app (.inl .v0 t.2.wk)

theorem Sem.atInr (h : Sem Γ f g (pi (.sum A B) C)) :
    Sem Γ (.lam (.app f.wk (.inr (.var 0)))) (.lam (.app g.wk (.inr (.var 0))))
      (pi B (C.sub (cons (.inr (.var 0)) shift))) := by
  have t := h.isTy.dom.sum_inv
  refine .lam t.2 ?_
  simpa [up_eq] using h.wk.app (.inr t.1.wk .v0)

/-- A function from a sum that chooses by its argument is typed by its values at `inl x` and
`inr y`. -/
theorem Sem.by_cases {P l k : Tm} (t : SemT Γ (pi (.sum A B) C) (pi (.sum A B) C))
    (r : Evals (.app f.wk (Tm.var 0)) (.case P.wk l.wk k.wk (Tm.var 0)))
    (ihl : Sem Γ (.lam (.app f.wk (.inl (Tm.var 0)))) (.lam (.app f.wk (.inl (Tm.var 0))))
      (pi A (C.sub (cons (.inl (Tm.var 0)) shift))))
    (ihr : Sem Γ (.lam (.app f.wk (.inr (Tm.var 0)))) (.lam (.app f.wk (.inr (Tm.var 0))))
      (pi B (C.sub (cons (.inr (Tm.var 0)) shift)))) : Sem Γ f f (pi (.sum A B) C) := by
  have run (σ : Sub) (x : Tm) : Red (.app (f.sub σ) x) (.case (P.sub σ) (l.sub σ) (k.sub σ) x) := by
    simpa using r (cons x σ)
  intro σ σ' e
  have tσ := bind_inv (t σ σ' e)
  have tD := tσ.1
  refine .lam tD fun a a' ha => ?_
  have hs := ha
  have ⟨tA, tB⟩ := sum_inv tD
  rw [show (Tm.sum A B).sub σ = .sum (A.sub σ) (B.sub σ) from rfl,
    show (Tm.sum A B).sub σ' = .sum (A.sub σ') (B.sub σ') from rfl, El_sum tA tB] at hs
  rcases hs with ⟨b, b', h, h', m⟩ | ⟨b, b', h, h', m⟩
  · have h2 := ((ihl σ σ' e).app m).unredl (.one rfl) |>.back.unredl (.one rfl) |>.back
    simp at h2
    have e1 (σ : Sub) (b : Tm) : C.sub (cons (.inl b) σ) = (C.sub (Tm.up σ)).inst (.inl b) := by simp
    rw [e1, e1] at h2
    have h3 := h2.unredl ((run σ _).trans (.one rfl)) |>.back.unredl ((run σ' _).trans (.one rfl)) |>.back
    exact (h3.red ((run σ a).trans ((h.arg rfl).trans (.one rfl)))
      ((run σ' a').trans ((h'.arg rfl).trans (.one rfl)))).cast
      (tσ.2.1 _ _ ((m.inl tB).redr h')) (tσ.2.1 _ _ ha)
  · have h2 := ((ihr σ σ' e).app m).unredl (.one rfl) |>.back.unredl (.one rfl) |>.back
    simp at h2
    have e1 (σ : Sub) (b : Tm) : C.sub (cons (.inr b) σ) = (C.sub (Tm.up σ)).inst (.inr b) := by simp
    rw [e1, e1] at h2
    have h3 := h2.unredl ((run σ _).trans (.one rfl)) |>.back.unredl ((run σ' _).trans (.one rfl)) |>.back
    exact (h3.red ((run σ a).trans ((h.arg rfl).trans (.one rfl)))
      ((run σ' a').trans ((h'.arg rfl).trans (.one rfl)))).cast
      (tσ.2.1 _ _ ((El.inr tA m).redr h')) (tσ.2.1 _ _ ha)

/-- The type of `f (inl x)` for a function `f` from a sum. -/
theorem SemT.atInl (h : SemT Γ (pi (.sum A B) C) (pi (.sum A B) C)) :
    SemT Γ (pi A (C.sub (cons (.inl (.var 0)) shift))) (pi A (C.sub (cons (.inl (.var 0)) shift))) := by
  have t := h.dom.sum_inv
  refine .bind t.1 ?_
  simpa [up_eq] using h.wk.cod.inst (.inl .v0 t.2.wk)

theorem SemT.atInr (h : SemT Γ (pi (.sum A B) C) (pi (.sum A B) C)) :
    SemT Γ (pi B (C.sub (cons (.inr (.var 0)) shift))) (pi B (C.sub (cons (.inr (.var 0)) shift))) := by
  have t := h.dom.sum_inv
  refine .bind t.2 ?_
  simpa [up_eq] using h.wk.cod.inst (.inr t.1.wk .v0)

theorem SemT.at_last (σ : Sub) (C : Tm) : (C.sub (up (comp shift σ))).inst (σ 0) = C.sub σ := by
  have : cons (σ 0) (comp shift σ) = σ := by funext i; cases i <;> rfl
  rw [show (C.sub (up (comp shift σ))).inst (σ 0) = C.sub (cons (σ 0) (comp shift σ)) by simp, this]

/-- All families over `Empty` are equal. -/
theorem SemT.by_empty : SemT (empty :: Γ) C C' := fun σ σ' ⟨_, h⟩ => by
  simp only [sub, El_base] at h
  exact h.elim

/-- Families over `Unit` are equal when they agree at `star`. -/
theorem SemT.by_star (h : SemT (unit :: Γ) C C) (h' : SemT (unit :: Γ) C' C')
    (k : SemT Γ (C.inst .star) (C'.inst .star)) : SemT (unit :: Γ) C C' := fun σ σ' ⟨e, hs⟩ => by
  have e' := e.symm.trans e
  simp only [sub, El_base] at hs
  have h1 := h.open e (a := σ 0) (a' := .star) (by simp only [sub, El_base]; exact ⟨hs.1, .refl⟩)
  have h3 := h'.open e' (a := .star) (a' := σ' 0) (by simp only [sub, El_base]; exact ⟨.refl, hs.2⟩)
  rw [at_last] at h1 h3
  exact (h1.trans (by simpa using k _ _ e')).trans h3

/-- Families over a sum are equal when they agree at `inl x` and `inr y`. -/
theorem SemT.by_cases (h : SemT (.sum A B :: Γ) C C) (h' : SemT (.sum A B :: Γ) C' C')
    (hl : SemT Γ (pi A (C.sub (cons (.inl (.var 0)) shift))) (pi A (C'.sub (cons (.inl (.var 0)) shift))))
    (hr : SemT Γ (pi B (C.sub (cons (.inr (.var 0)) shift))) (pi B (C'.sub (cons (.inr (.var 0)) shift)))) :
    SemT (.sum A B :: Γ) C C' := by
  refine fun σ σ' ⟨e, hs⟩ => ?_
  have ha := hs
  have e' := e.symm.trans e
  have ⟨tA, tB⟩ := Lcore.sum_inv hs.ty
  change El (.sum _ _) (.sum _ _) _ _ at hs
  rw [El_sum tA tB] at hs
  rcases hs with ⟨b, b', r, r', m⟩ | ⟨b, b', r, r', m⟩
  · have m' := m.flip.trans m
    have w := m'.inl (tB.symm.trans tB)
    have h1 := h.open e (ha.back.unredl r').back
    have h2 := hl.cod.open e' m'
    have h3 := h'.open e' (w.redr r')
    rw [at_last] at h1
    rw [at_last] at h3
    exact (h1.trans (by simpa using h2)).trans h3
  · have m' := m.flip.trans m
    have w := El.inr (tA.symm.trans tA) m'
    have h1 := h.open e (ha.back.unredl r').back
    have h2 := hr.cod.open e' m'
    have h3 := h'.open e' (w.redr r')
    rw [at_last] at h1
    rw [at_last] at h3
    exact (h1.trans (by simpa using h2)).trans h3

theorem SemT.dom_whnf (h : SemT Γ (pi A B) (pi A B)) (r : Evals A A') :
    SemT Γ (pi A B) (pi A' B) := .bind (h.dom.whnf r) h.cod

/-- `P` and `P'` are equal families of types over `D`. They are compared at a new variable, so
their types need no common universe. -/
abbrev SemF (Γ : Ctx) (D P P' : Tm) : Prop := SemT (D :: Γ) (.app P.wk (var 0)) (.app P'.wk (var 0))

/-- A family applied to an element is a type. -/
theorem SemF.fam (hP : SemF Γ D P P') (ha : Sem Γ a a' D) : SemT Γ (.app P a) (.app P' a') := by
  simpa using hP.inst ha

theorem SemF.left (hP : SemF Γ D P P') : SemF Γ D P P := SemT.left hP

theorem SemF.wk (hP : SemF Γ D P P') : SemF (B :: Γ) D.wk P.wk P'.wk := fun σ σ' e => by
  simpa using hP.fib e.1.1 (by simpa using e.2)

theorem SemT.natStep (hP : SemF Γ nat P P) : SemT Γ (natStep P) (natStep P) :=
  .bind Sem.base.toT (.bind (hP.wk.fam .v0) (hP.wk.wk.fam (Sem.succ .v1)))

theorem SemT.inlCase (hS : SemT Γ (.sum A B) (.sum A B)) (hP : SemF Γ (.sum A B) P P) :
    SemT Γ (pi A (.app P.wk (.inl (var 0)))) (pi A (.app P.wk (.inl (var 0)))) :=
  .bind hS.sum_inv.1 (hP.wk.fam (.inl .v0 hS.sum_inv.2.wk))

theorem SemT.inrCase (hS : SemT Γ (.sum A B) (.sum A B)) (hP : SemF Γ (.sum A B) P P) :
    SemT Γ (pi B (.app P.wk (.inr (var 0)))) (pi B (.app P.wk (.inr (var 0)))) :=
  .bind hS.sum_inv.2 (hP.wk.fam (.inr hS.sum_inv.1.wk .v0))

theorem SemT.isProp (h : SemT Γ A A) : SemT Γ (isProp A) (isProp A) :=
  .bind h (.bind h.wk (.id h.wk.wk .v1 .v0))

/-- The type of the function in `sup a f`. -/
theorem SemT.branch (h : SemT Γ (W A B) (W A B)) (ha : Sem Γ a a' A) :
    SemT Γ (pi (B.inst a) (W A B).wk) (pi (B.inst a') (W A B).wk) :=
  .bind (h.cod.inst ha) h.wk

theorem SemT.wStep (hW : SemT Γ (W A B) (W A B)) (hP : SemF Γ (W A B) P P) :
    SemT Γ (wStep A B P) (wStep A B P) := by
  have hB := hW.cod
  refine .bind hW.dom (.bind (.bind hB hW.wk.wk) (.bind (.bind hB.wk ?_) ?_))
  · refine hP.wk.wk.wk.fam ?_
    have := Sem.app (Sem.v1 (B := B.wk) (A := pi B (W A B).wk.wk) (Γ := A :: Γ)) .v0
    simpa [up_eq] using this
  · refine hP.wk.wk.wk.fam ?_
    refine .sup (by simpa [up_eq] using hW.wk.wk.wk.cod) .v2 ?_
    have := Sem.v1 (B := pi B.wk (.app P.wk.wk.wk (.app (var 1) (var 0))))
      (A := pi B (W A B).wk.wk) (Γ := A :: Γ)
    have e : cons (.var 2) (comp shift (comp shift shift)) = comp shift shift := by
      funext i; cases i <;> rfl
    simpa [up_eq, e] using this

/-- The motive of `J` applied to an element and a proof is a type. -/
theorem SemT.fam2 (hP : SemT (.Id A.wk a.wk (var 0) :: A :: Γ)
      (.app (.app P.wk.wk (var 1)) (var 0)) (.app (.app P'.wk.wk (var 1)) (var 0)))
    (ha : Sem Γ a a A) (hb : Sem Γ b b' A) (hp : Sem Γ p p' (.Id A a b)) :
    SemT Γ (.app (.app P b) p) (.app (.app P' b') p') := fun σ σ' e => by
  have t := SemT.id ha.isTy ha hb σ σ' e
  simpa using hP (cons (p.sub σ) (cons (b.sub σ) σ)) (cons (p'.sub σ') (cons (b'.sub σ') σ'))
    ⟨⟨e, by simpa using hb σ σ' e⟩, by simpa using (hp σ σ' e).castr t⟩

/-! ## Levels -/

theorem SemT.type_inv (h : SemT Γ (type l) (type l')) : Sem Γ l l' level :=
  .of_lvl fun σ σ' e => Lcore.type_inv (h σ σ' e)

/-- When `l` has a value, `m` has the same. -/
def Same (l m : Tm) : Prop := ∀ σ i, Computes (l.sub σ) i → Computes (m.sub σ) i

theorem Same.lvl (h : Same l m) (k : Sem Γ l l level) : Sem Γ l m level := .of_lvl fun _ σ' e =>
  have ⟨i, c, c'⟩ := k.lvl e
  ⟨i, c, h σ' i c'⟩

theorem Computes.whnf (h : Computes a i) (r : Red a b) : Computes b i := by
  induction r with
  | refl => exact h
  | head s _ ih =>
    refine ih ?_
    cases h with
    | zero k => exact .zero (k.after rfl s)
    | succ k c => exact .succ (k.after rfl s) c

/-- An evaluated level: a number, or a variable and a number added to it. As in lcore, the
maximum of two different variables is not a level. -/
inductive Lvl where
  | num (n : Nat)
  | var (i n : Nat)
  deriving DecidableEq

namespace Lvl

def tm : Lvl → Tm
  | num n => Tm.num n
  | var i n => plus (.var i) n

def succ : Lvl → Lvl
  | num n => num (n + 1)
  | var i n => var i (n + 1)

theorem succ_tm : (L : Lvl) → L.succ.tm = .succ L.tm
  | num _ | var _ _ => rfl

/-- Evaluate a level, with at most `n` times `succ`. -/
def norm : Nat → (l : Tm) → Option {L : Lvl // Same l L.tm}
  | 0, _ => none
  | n + 1, l =>
    match Lcore.whnf l with
    | ⟨.con .zero, r⟩ => some ⟨num 0, fun σ _ h => h.whnf (r σ)⟩
    | ⟨.var i, r⟩ => some ⟨var i 0, fun σ _ h => h.whnf (r σ)⟩
    | ⟨.app (.con .succ) a, r⟩ => do
      let ⟨L, k⟩ ← norm n a
      return ⟨L.succ, fun σ i h => by
        rw [succ_tm]
        cases h.whnf (r σ) with
        | zero z => cases Red.det z .refl rfl rfl
        | succ z c => cases Red.det z .refl rfl rfl; exact .succ .refl (k σ _ c)⟩
    | _ => none

def max : (L M : Lvl) → Option {K : Lvl // Sup L.tm M.tm K.tm}
  | num m, num n => some ⟨num (Nat.max m n), Max.sup .same⟩
  | num m, var i n => if h : m ≤ n then some ⟨var i n, Max.sup (.left h)⟩ else none
  | var i n, num m => if h : m ≤ n then some ⟨var i n, Max.sup (.right h)⟩ else none
  | var i m, var j n => if h : i = j then some ⟨var i (Nat.max m n), h ▸ Max.sup .same⟩ else none

/-- A level that does not depend on the last variable, seen from outside its binder. -/
def lower : (L : Lvl) → Option {M : Lvl // L.tm = M.tm.wk}
  | num n => some ⟨num n, by simp [tm]⟩
  | var 0 _ => none
  | var (i + 1) n => some ⟨var i n, by simp [tm]⟩

end Lvl

def look : (Γ : Ctx) → (i : Nat) → Option {A // Look Γ i A}
  | [], _ => none
  | A :: _, 0 => some ⟨A.wk, .zero⟩
  | _ :: Γ, i + 1 => (look Γ i).map fun ⟨A, h⟩ => ⟨A.wk, h.succ⟩

/-- An evaluated level is a level when its variable is. -/
def Lvl.isLevel (Γ : Ctx) : (L : Lvl) → Option (PLift (Sem Γ L.tm L.tm level))
  | num n => some ⟨.of_lvl fun σ σ' _ =>
      ⟨n, by simpa [tm] using computes_num n, by simpa [tm] using computes_num n⟩⟩
  | var i n => do
    let ⟨A, l⟩ ← look Γ i
    let ⟨.base .level, r⟩ := Lcore.whnf A | none
    have h : Sem Γ (.var i) (.var i) level := (Sem.var l).conv ((Sem.var l).isTy.whnf r)
    return ⟨.of_lvl fun σ σ' e =>
      have ⟨j, c, c'⟩ := h.lvl e
      ⟨j + n, by simpa [tm] using computes_plus.mpr ⟨j, c, rfl⟩,
        by simpa [tm] using computes_plus.mpr ⟨j, c', rfl⟩⟩⟩

def fuel : Nat := 1000000

/-- The larger of two levels, if it is a level. -/
def maxOf (l m : Tm) : Option {k // Sup l m k} := do
  let ⟨L, hl⟩ ← Lvl.norm fuel l
  let ⟨M, hm⟩ ← Lvl.norm fuel m
  let ⟨K, h⟩ ← L.max M
  return ⟨K.tm, fun σ i j c d => h σ i j (hl σ i c) (hm σ j d)⟩

/-- A type in `Type_l` is also in a larger universe `Type_m`. The larger of the two levels has to be
the level `m` itself. -/
def up (h : Sem Γ A B (type l)) (t : SemT Γ (type m) (type m)) :
    Option (PLift (Sem Γ A B (type m))) := do
  let ⟨M, hm⟩ ← Lvl.norm fuel m
  let ⟨L, hl⟩ ← Lvl.norm fuel l
  let ⟨K, s⟩ ← L.max M
  if e : K = M then
    return ⟨.of_ur fun σ σ' v => by
      obtain ⟨i, c, c', u⟩ := h.ur v
      obtain ⟨j, d, d'⟩ := Lcore.type_inv (t σ σ' v)
      have := (s σ i j (hl σ i c) (hm σ j d)).det (e ▸ hm σ j d)
      exact ⟨j, d, d', u.mono (by omega)⟩⟩
  else none

/-! ## Types with or without a level -/

/-- `A` and `B` are equal types, in `Type_l` for `some l`. A type that quantifies over all levels, as
`Π(l : Level). Type_l`, is in no universe. -/
abbrev IsType (Γ : Ctx) (A B : Tm) (s : Option Tm) : Prop := Valid Γ A B (s.map type)

namespace IsType

theorem toT : {s : Option Tm} → IsType Γ A B s → SemT Γ A B
  | none, h => h
  | some _, h => Sem.toT h

theorem expand (ra : Evals A A') (rb : Evals B B') : {s : Option Tm} → IsType Γ A' B' s → IsType Γ A B s
  | none, h => SemT.expand ra rb h
  | some _, h => Sem.expand ra rb h

theorem anywhere : {s : Option Tm} → IsType [] A B s → IsType Γ A B s
  | none, h => SemT.anywhere h
  | some _, h => Sem.anywhere h

theorem id (ha : Sem Γ a a' A) (hb : Sem Γ b b' A) :
    {s : Option Tm} → IsType Γ A A' s → IsType Γ (.Id A a b) (.Id A' a' b') s
  | none, h => SemT.id h ha hb
  | some _, h => Sem.id h ha hb

theorem trunc : {s : Option Tm} → IsType Γ A A' s → IsType Γ (.trunc A) (.trunc A') s
  | none, h => SemT.trunc h
  | some _, h => Sem.trunc h

/-- The level of a binder is the larger of the two levels, unless the second depends on the bound
variable. -/
def bind {s t : Option Tm} (h : IsType Γ A A' s) (g : IsType (A :: Γ) B B' t) :
    {n // IsType Γ (.bind k A B) (.bind k A' B') n} :=
  let level : Option {n // IsType Γ (.bind k A B) (.bind k A' B') n} :=
    match s, t, h, g with
    | some l, some m, h, g => do
      let ⟨M, hm⟩ ← Lvl.norm fuel m
      let ⟨N, e⟩ ← M.lower
      let ⟨hN⟩ ← N.isLevel Γ
      let ⟨n, hn⟩ ← maxOf l N.tm
      have g' : Sem (A :: Γ) B B' (type N.tm.wk) :=
        Sem.conv g (e ▸ (hm.lvl (SemT.type_inv (Sem.isTy g))).type.toT)
      return ⟨some n, Sem.bind h g' hN hn⟩
    | _, _, _, _ => none
  level.getD ⟨none, SemT.bind h.toT g.toT⟩

def sum {s t : Option Tm} (h : IsType Γ A A' s) (g : IsType Γ B B' t) :
    {n // IsType Γ (.sum A B) (.sum A' B') n} :=
  let level : Option {n // IsType Γ (.sum A B) (.sum A' B') n} :=
    match s, t, h, g with
    | some l, some m, h, g => do
      let ⟨n, hn⟩ ← maxOf l m
      return ⟨some n, Sem.sum h g hn⟩
    | _, _, _, _ => none
  level.getD ⟨none, SemT.sum h.toT g.toT⟩

end IsType

/-! ## The comparison -/

/-- A proof that may be missing. -/
inductive Ev (p : Prop) : Type
  | no
  | yes (h : p)

def Ev.map (f : p → q) : Ev p → Ev q
  | .no => .no
  | .yes h => .yes (f h)

/-- A proof as a piece of data. -/
structure Holds (p : Prop) : Type where
  proof : p

/-- The answer of a test for `p`: a proof, or nothing. -/
notation "Yes " p:max => Option (Holds p)

/-- What is asked about `a` and `b`; the four comparisons of `Conv` below. -/
inductive Ask where
  | level
  | types
  | terms (A : Tm)
  | stuck
  deriving DecidableEq

structure Question where
  Γ : Ctx
  ask : Ask
  a : Tm
  b : Tm
  deriving DecidableEq

instance : Hashable Question where
  hash q :=
    let h := mixHash q.a.code q.b.code
    let h := q.Γ.foldl (fun h A => mixHash h A.code) h
    match q.ask with
    | .level => mixHash h 1 | .types => mixHash h 2 | .terms A => mixHash h A.code | .stuck => mixHash h 3

/-- What a question is about, and the answer: a proof, or "no". -/
def Question.Answer : Question → Type
  | ⟨Γ, .level, A, B⟩ => Option {s // IsType Γ A B s}
  | ⟨Γ, .types, A, B⟩ => Yes (SemT Γ A B)
  | ⟨Γ, .terms A, a, b⟩ => Yes (Sem Γ a b A)
  | ⟨Γ, .stuck, a, b⟩ => Option {C // Sem Γ a b C}

/-- The questions that have been answered. The same few return again and again. -/
abbrev Memory := Std.HashMap Question (Σ q : Question, q.Answer)

/-- A computation that may fail, and that remembers its answers. -/
abbrev M := OptionT (StateM Memory)

/-- As `Yes p`, for a computation. -/
notation "Test " p:max => M (Holds p)

instance : MonadLift Option M := ⟨fun x => OptionT.mk (pure x)⟩

/-- Look up the answer, or compute it and keep it. The function keeps Lean from starting on the
computation before the answer has been looked up. -/
def ask (q : Question) (compute : Unit → StateM Memory q.Answer) : StateM Memory q.Answer := do
  if let some ⟨q', x⟩ := (← get)[q]? then
    if h : q' = q then return h ▸ x
  let x ← compute ()
  modify (·.insert q ⟨q, x⟩)
  return x

/-- The four comparisons. They call each other, so each round of `conv` below builds a new set
from the previous one.

* `lvl`: are `A` and `B` equal types, and at which level, if they have one?
* `eqTy`: are the types `A` and `B` equal?
* `eqTm`: are `a` and `b` equal elements of `A`? It is quicker when they are known to have that type.
* `eqNe`: are the stuck terms `a` and `b` equal, and of which type? -/
structure Conv where
  lvl (Γ : Ctx) (A B : Tm) : M {s // IsType Γ A B s}
  eqTy (Γ : Ctx) (A B : Tm) (hA : SemT Γ A A) (hB : SemT Γ B B) : Test (SemT Γ A B)
  eqTm (Γ : Ctx) (A a b : Tm) (hA : SemT Γ A A) (ev : Ev (Sem Γ a a A ∧ Sem Γ b b A)) : Test (Sem Γ a b A)
  eqNe (Γ : Ctx) (a b : Tm) : M {C // Sem Γ a b C}

/-- Read off the level from a type that evaluates to a universe. -/
def asU (h : Sem Γ A B C) : Option {l // Sem Γ A B (type l)} :=
  match whnf C with
  | ⟨.app (.con .type) l, r⟩ => some ⟨l, h.conv (h.isTy.whnf r)⟩
  | _ => none

def asBind (h : Sem Γ a b C) (k : Fam) : Option {X : Tm × Tm // Sem Γ a b (.bind k X.1 X.2)} :=
  match whnf C with
  | ⟨.bind k' A B, r⟩ => if e : k' = k then some ⟨(A, B), e ▸ h.conv (h.isTy.whnf r)⟩ else none
  | _ => none

def asSum (h : Sem Γ a b C) : Option {X : Tm × Tm // Sem Γ a b (.sum X.1 X.2)} :=
  match whnf C with
  | ⟨.app (.app (.con .sum) A) B, r⟩ => some ⟨(A, B), h.conv (h.isTy.whnf r)⟩
  | _ => none

namespace Conv
variable (R : Conv) (Γ : Ctx)

/-- Two motives are equal when their values at a new variable are equal types. -/
def motive (D P P' : Tm) : Test (SemF Γ D P P') := do
  let ⟨_, h⟩ ← R.lvl (D :: Γ) (.app P.wk (var 0)) (.app P'.wk (var 0))
  return ⟨h.toT⟩

/-- Compare two families over `D`: at a new variable, and else at each element when `D` is `Unit`,
`Empty` or a sum. -/
def family (D B B' : Tm) (hD : SemT Γ D D) (h : SemT (D :: Γ) B B) (h' : SemT (D :: Γ) B' B') :
    Test (SemT (D :: Γ) B B') :=
  R.eqTy (D :: Γ) B B' h h' <|>
    match Lcore.whnf D with
    | ⟨.base .empty, r⟩ => pure ⟨.ctx (hD.whnf r) .by_empty⟩
    | ⟨.base .unit, r⟩ => do
      have t := hD.whnf r
      have h := t.symm.ctx h
      have h' := t.symm.ctx h'
      let ⟨k⟩ ← R.eqTy Γ (B.inst .star) (B'.inst .star) (h.inst .star) (h'.inst .star)
      return ⟨.ctx t (.by_star h h' k)⟩
    | ⟨.app (.app (.con .sum) A) C, r⟩ => do
      have t := hD.whnf r
      have h := t.symm.ctx h
      have h' := t.symm.ctx h'
      have p : SemT Γ (pi (.sum A C) B) (pi (.sum A C) B) := .bind t.right h
      have p' : SemT Γ (pi (.sum A C) B') (pi (.sum A C) B') := .bind t.right h'
      let ⟨k⟩ ← R.eqTy Γ _ _ p.atInl p'.atInl
      let ⟨l⟩ ← R.eqTy Γ _ _ p.atInr p'.atInr
      return ⟨.ctx t (.by_cases h h' k l)⟩
    | _ => failure

/-- Compare two types that have been evaluated. -/
def types : (A B : Tm) → SemT Γ A A → SemT Γ B B → Test (SemT Γ A B)
  | .app (.con .type) l, .app (.con .type) l', hA, hB => do
    let ⟨h⟩ ← R.eqTm Γ level l l' Sem.base.toT (.yes ⟨hA.type_inv, hB.type_inv⟩)
    return ⟨h.type.toT⟩
  | .base b, .base c, hA, _ => if h : b = c then pure ⟨h ▸ hA⟩ else failure
  | .bind k A B, .bind k' A' B', hA, hB =>
    if e : k = k' then do
      let ⟨h⟩ ← R.eqTy Γ A A' hA.dom hB.dom
      let ⟨g⟩ ← R.family Γ A B B' hA.dom hA.cod (.ctx h hB.cod)
      return ⟨e ▸ .bind h g⟩
    else failure
  | .app (.app (.con .sum) A) B, .app (.app (.con .sum) A') B', hA, hB => do
    let ⟨h⟩ ← R.eqTy Γ A A' hA.sum_inv.1 hB.sum_inv.1
    let ⟨g⟩ ← R.eqTy Γ B B' hA.sum_inv.2 hB.sum_inv.2
    return ⟨.sum h g⟩
  | .app (.app (.app (.con .id) A) a) b, .app (.app (.app (.con .id) A') a') b', hA, hB => do
    have ⟨ha, hb⟩ := hA.id_inv
    have ⟨ha', hb'⟩ := hB.id_inv
    let ⟨h⟩ ← R.eqTy Γ A A' ha.isTy ha'.isTy
    let ⟨g⟩ ← R.eqTm Γ A a a' ha.isTy (.yes ⟨ha, ha'.conv h.symm⟩)
    let ⟨k⟩ ← R.eqTm Γ A b b' ha.isTy (.yes ⟨hb, hb'.conv h.symm⟩)
    return ⟨.id h g k⟩
  | .app (.con .trunc) A, .app (.con .trunc) A', hA, hB => do
    let ⟨h⟩ ← R.eqTy Γ A A' hA.trunc_inv hB.trunc_inv
    return ⟨h.trunc⟩
  | A, B, _, _ => do
    let ⟨_, h⟩ ← R.eqNe Γ A B
    let ⟨_, h⟩ ← asU h
    return ⟨h.toT⟩

/-- Compare two evaluated types about which nothing is known, and find their level. -/
def levels : (A B : Tm) → M {s // IsType Γ A B s}
  | .app (.con .type) l, .app (.con .type) l' => do
    let ⟨h⟩ ← R.eqTm Γ level l l' Sem.base.toT .no
    return ⟨some (.succ l), h.type⟩
  | .base b, .base c => if h : b = c then pure ⟨some .zero, h ▸ .base⟩ else failure
  | .bind k A B, .bind k' A' B' =>
    if e : k = k' then do
      let ⟨_, h⟩ ← R.lvl Γ A A'
      let ⟨_, g⟩ ← R.lvl (A :: Γ) B B'
      return e ▸ h.bind g
    else failure
  | .app (.app (.con .sum) A) B, .app (.app (.con .sum) A') B' => do
    let ⟨_, h⟩ ← R.lvl Γ A A'
    let ⟨_, g⟩ ← R.lvl Γ B B'
    return h.sum g
  | .app (.app (.app (.con .id) A) a) b, .app (.app (.app (.con .id) A') a') b' => do
    let ⟨s, h⟩ ← R.lvl Γ A A'
    let ⟨g⟩ ← R.eqTm Γ A a a' h.toT.left .no
    let ⟨k⟩ ← R.eqTm Γ A b b' h.toT.left .no
    return ⟨s, .id g k h⟩
  | .app (.con .trunc) A, .app (.con .trunc) A' => do
    let ⟨s, h⟩ ← R.lvl Γ A A'
    return ⟨s, h.trunc⟩
  | A, B => do
    let ⟨_, h⟩ ← R.eqNe Γ A B
    let ⟨l, h⟩ ← asU h
    return ⟨some l, h⟩

/-- Compare two evaluated terms that are stuck. -/
def stuck : (a b : Tm) → M {C // Sem Γ a b C}
  | .var i, .var j =>
    if h : i = j then do
      let ⟨A, l⟩ ← look Γ i
      return ⟨A, h ▸ .var l⟩ else failure
  | .app (.con .fst) p, b => match b with
    | .app (.con .fst) q => do
      let ⟨_, h⟩ ← R.eqNe Γ p q
      let ⟨(A, _), h⟩ ← asBind h .sig
      return ⟨A, h.fst⟩
    | _ => failure
  | .app (.con .snd) p, b => match b with
    | .app (.con .snd) q => do
      let ⟨_, h⟩ ← R.eqNe Γ p q
      let ⟨(_, B), h⟩ ← asBind h .sig
      return ⟨B.inst (.fst p), h.snd⟩
    | _ => failure
  | .app (.app (.app (.app (.con .natrec) P) z) s) n, b => match b with
    | .app (.app (.app (.app (.con .natrec) P') z') s') n' => do
      let ⟨m⟩ ← R.eqTm Γ nat n n' Sem.base.toT .no
      let ⟨h⟩ ← R.motive Γ nat P P'
      let ⟨k⟩ ← R.eqTm Γ (.app P .zero) z z' (h.left.fam .zero) .no
      let ⟨l⟩ ← R.eqTm Γ (natStep P) s s' (.natStep h.left) .no
      return ⟨.app P n, .natrec h k l m⟩
    | _ => failure
  | .app (.app (.app (.app (.con .boolrec) P) t) f) c, b => match b with
    | .app (.app (.app (.app (.con .boolrec) P') t') f') c' => do
      let ⟨m⟩ ← R.eqTm Γ bool c c' Sem.base.toT .no
      let ⟨h⟩ ← R.motive Γ bool P P'
      let ⟨k⟩ ← R.eqTm Γ (.app P .tt) t t' (h.left.fam .tt) .no
      let ⟨l⟩ ← R.eqTm Γ (.app P .ff) f f' (h.left.fam .ff) .no
      return ⟨.app P c, .boolrec h k l m⟩
    | _ => failure
  | .app (.app (.app (.con .unitrec) P) p) s, b => match b with
    | .app (.app (.app (.con .unitrec) P') p') s' => do
      let ⟨m⟩ ← R.eqTm Γ unit s s' Sem.base.toT .no
      let ⟨h⟩ ← R.motive Γ unit P P'
      let ⟨k⟩ ← R.eqTm Γ (.app P .star) p p' (h.left.fam .star) .no
      return ⟨.app P s, .unitrec h k m⟩
    | _ => failure
  | .app (.app (.con .abort) A) e, b => match b with
    | .app (.app (.con .abort) A') e' => do
      let ⟨m⟩ ← R.eqTm Γ empty e e' Sem.base.toT .no
      let ⟨_, _⟩ ← R.lvl Γ A A'
      return ⟨A, .abort m⟩
    | _ => failure
  | .app (.app (.app (.app (.con .case) P) l) r) s, b => match b with
    | .app (.app (.app (.app (.con .case) P') l') r') s' => do
      let ⟨_, m⟩ ← R.eqNe Γ s s'
      let ⟨(A, B), m⟩ ← asSum m
      let ⟨h⟩ ← R.motive Γ (.sum A B) P P'
      let ⟨k⟩ ← R.eqTm Γ (pi A (.app P.wk (.inl (var 0)))) l l' (.inlCase m.isTy h.left) .no
      let ⟨n⟩ ← R.eqTm Γ (pi B (.app P.wk (.inr (var 0)))) r r' (.inrCase m.isTy h.left) .no
      return ⟨.app P s, .case h k n m⟩
    | _ => failure
  | .app (.app (.app (.con .wrec) P) s) w, b => match b with
    | .app (.app (.app (.con .wrec) P') s') w' => do
      let ⟨_, m⟩ ← R.eqNe Γ w w'
      let ⟨(A, B), m⟩ ← asBind m .w
      let ⟨h⟩ ← R.motive Γ (W A B) P P'
      let ⟨k⟩ ← R.eqTm Γ (wStep A B P) s s' (.wStep m.isTy h.left) .no
      return ⟨.app P w, .wrec h k m⟩
    | _ => failure
  | .app (.app (.app (.app (.app (.app (.con .J) A) a) P) d) c) p, b => match b with
    | .app (.app (.app (.app (.app (.app (.con .J) A') a') P') d') c') p' => do
      let ⟨_, hA⟩ ← R.lvl Γ A A'
      let tA := hA.toT.left
      let ⟨ha⟩ ← R.eqTm Γ A a a' tA .no
      let ⟨hc⟩ ← R.eqTm Γ A c c' tA .no
      let ⟨hp⟩ ← R.eqTm Γ (.Id A a c) p p' (.id tA ha.left hc.left) .no
      let E := .Id A.wk a.wk (var 0)
      let ⟨_, hP⟩ ← R.lvl (E :: A :: Γ) (app (app P.wk.wk (var 1)) (var 0))
        (app (app P'.wk.wk (var 1)) (var 0))
      have hP := hP.toT
      let ⟨hd⟩ ← R.eqTm Γ (.app (.app P a) (.refl a)) d d'
        (hP.left.fam2 ha.left ha.left (.refl ha.left)) .no
      return ⟨.app (.app P c) p, .J ha hP hd hc hp⟩
    | _ => failure
  | .app (.app (.app (.app (.app (.con .truncrec) A) B) h) f) t, b => match b with
    | .app (.app (.app (.app (.app (.con .truncrec) A') B') h') f') t' => do
      let ⟨_, hA⟩ ← R.lvl Γ A A'
      let ⟨_, hB⟩ ← R.lvl Γ B B'
      have tA := hA.toT.left
      have tB := hB.toT.left
      let ⟨ht⟩ ← R.eqTm Γ (.trunc A) t t' tA.trunc .no
      let ⟨hh⟩ ← R.eqTm Γ (isProp B) h h' tB.isProp .no
      let ⟨hf⟩ ← R.eqTm Γ (pi A B.wk) f f' (.bind tA tB.wk) .no
      return ⟨B, .truncrec hh hf ht⟩
    | _ => failure
  | .app f a, .app g b => do
    let ⟨_, h⟩ ← R.eqNe Γ f g
    let ⟨(A, B), h⟩ ← asBind h .pi
    let ⟨k⟩ ← R.eqTm Γ A a b h.isTy.dom .no
    return ⟨B.inst a, .app h k⟩
  | _, _ => failure

/-- Stuck terms at an evaluated type. -/
def neutral (A a b : Tm) (hA : SemT Γ A A) : Test (Sem Γ a b A) := do
  let ⟨C, h⟩ ← R.eqNe Γ a b
  let ⟨k⟩ ← R.eqTy Γ C A h.isTy hA
  return ⟨h.conv k⟩

/-- Compare two evaluated proofs of an identity. Reflexivity at `x` proves `Id B u v` when `x`
equals both sides. -/
def proofs (B u v : Tm) (hA : SemT Γ (.Id B u v) (.Id B u v)) :
    (a b : Tm) → Ev (Sem Γ a a (.Id B u v) ∧ Sem Γ b b (.Id B u v)) → Test (Sem Γ a b (.Id B u v))
  | .app (.con .refl) x, .app (.con .refl) y, ev => do
    have tB := hA.id_inv.1.isTy
    let ⟨h⟩ ← R.eqTm Γ B x y tB .no
    if let .yes ⟨k, l⟩ := ev then return ⟨k.id_ext l⟩
    let ⟨k⟩ ← R.eqTm Γ B x u tB .no
    let ⟨l⟩ ← R.eqTm Γ B x v tB .no
    return ⟨h.refl.conv (.id tB k l)⟩
  | .app (.app (.con .squash) x) y, .app (.app (.con .squash) x') y', ev => do
    have hu := hA.id_inv.1
    let ⟨h⟩ ← R.eqTm Γ B x x' hu.isTy .no
    let ⟨g⟩ ← R.eqTm Γ B y y' hu.isTy .no
    if let .yes ⟨k, l⟩ := ev then return ⟨k.id_ext l⟩
    let ⟨k⟩ ← R.eqTm Γ B x u hu.isTy .no
    let ⟨l⟩ ← R.eqTm Γ B y v hu.isTy .no
    let ⟨.app (.con .trunc) C, r⟩ := Lcore.whnf B | failure
    have t : SemT Γ B (.trunc C) := hu.isTy.whnf r
    return ⟨(Sem.squash (h.conv t) (g.conv t)).conv (.id t.symm (k.conv t) (l.conv t))⟩
  | .app (.con .funext) h, .app (.con .funext) h', _ => do
    have ⟨hu, hv⟩ := hA.id_inv
    let ⟨.bind .pi C D, r⟩ := Lcore.whnf B | failure
    have t : SemT Γ B (pi C D) := hu.isTy.whnf r
    have hu := hu.conv t
    have hv := hv.conv t
    let E := pi C (.Id D (.app u.wk (var 0)) (.app v.wk (var 0)))
    let ⟨k⟩ ← R.eqTm Γ E h h' (.bind t.right.dom (.id t.right.cod hu.atNew hv.atNew)) .no
    return ⟨(Sem.funext hu hv k).conv (.id t.symm hu hv)⟩
  | a, b, _ => R.neutral Γ (.Id B u v) a b hA

/-- An evaluated element of `Unit` is `star` or stuck. -/
def isUnit : (a : Tm) → Ev (Sem Γ a a unit) → Test (Sem Γ a a unit)
  | .con .star, _ => pure ⟨.star⟩
  | _, .yes h => pure ⟨h⟩
  | a, .no => R.neutral Γ unit a a Sem.base.toT

/-- Compare two evaluated terms at an evaluated type other than a function or pair type. -/
def values (a b : Tm) :
    (A : Tm) → SemT Γ A A → Ev (Sem Γ a a A ∧ Sem Γ b b A) → Test (Sem Γ a b A)
  | .bind .w D E, hA, _ =>
    match a, b with
    | .app (.app (.con .sup) c) f, .app (.app (.con .sup) d) g => do
      let ⟨h⟩ ← R.eqTm Γ D c d hA.dom .no
      let ⟨k⟩ ← R.eqTm Γ (pi (E.inst c) (W D E).wk) f g (.branch hA h.left) .no
      return ⟨.sup hA.cod h k⟩
    | a, b => R.neutral Γ (W D E) a b hA
  | .base .nat, hA, _ =>
    match a, b with
    | .con .zero, .con .zero => pure ⟨.zero⟩
    | .app (.con .succ) n, .app (.con .succ) m => do
      let ⟨h⟩ ← R.eqTm Γ nat n m hA .no
      return ⟨h.succ⟩
    | a, b => R.neutral Γ nat a b hA
  | .base .level, hA, _ =>
    match a, b with
    | .con .zero, .con .zero => pure ⟨.lzero⟩
    | .app (.con .succ) n, .app (.con .succ) m => do
      let ⟨h⟩ ← R.eqTm Γ level n m hA .no
      return ⟨h.lsuc⟩
    | a, b => R.neutral Γ level a b hA
  | .base .bool, hA, _ =>
    match a, b with
    | .con .tt, .con .tt => pure ⟨.tt⟩
    | .con .ff, .con .ff => pure ⟨.ff⟩
    | a, b => R.neutral Γ bool a b hA
  | .base .unit, _, ev => do
    let ⟨h⟩ ← R.isUnit Γ a (ev.map (·.1))
    let ⟨k⟩ ← R.isUnit Γ b (ev.map (·.2))
    return ⟨.unit_eta h k⟩
  | .app (.app (.con .sum) D) E, hA, _ =>
    match a, b with
    | .app (.con .inl) c, .app (.con .inl) d => do
      let ⟨h⟩ ← R.eqTm Γ D c d hA.sum_inv.1 .no
      return ⟨h.inl hA.sum_inv.2⟩
    | .app (.con .inr) c, .app (.con .inr) d => do
      let ⟨h⟩ ← R.eqTm Γ E c d hA.sum_inv.2 .no
      return ⟨.inr hA.sum_inv.1 h⟩
    | a, b => R.neutral Γ (.sum D E) a b hA
  | .app (.con .trunc) D, hA, _ =>
    match a, b with
    | .app (.app (.con .tr) _) c, .app (.app (.con .tr) _) d => do
      let ⟨h⟩ ← R.eqTm Γ D c d hA.trunc_inv .no
      return ⟨h.tr⟩
    | a, b => R.neutral Γ (.trunc D) a b hA
  | .app (.app (.app (.con .id) B) u) v, hA, ev => R.proofs Γ B u v hA a b ev
  | A, hA, _ => R.neutral Γ A a b hA

def finite : Tm → Bool
  | .base .unit | .base .empty | .app (.app (.con .sum) _) _ => true
  | _ => false

/-- Compare two functions. Functions from `Unit`, `Empty` and sums are compared at each element, the
others at a new variable. -/
def functions (a b D E : Tm) (hA : SemT Γ (pi D E) (pi D E))
    (ev : Ev (Sem Γ a a (pi D E) ∧ Sem Γ b b (pi D E))) : Test (Sem Γ a b (pi D E)) := do
  let new (a b : Tm) (ev : Ev (Sem Γ a a (pi D E) ∧ Sem Γ b b (pi D E))) : Test (Sem Γ a b (pi D E)) := do
    let ⟨h⟩ ← R.eqTm (D :: Γ) E (.app a.wk (var 0)) (.app b.wk (var 0)) hA.cod
      (ev.map fun h => ⟨h.1.atNew, h.2.atNew⟩)
    return ⟨.ext hA.dom h⟩
  -- A function that chooses by its argument is typed one side of the sum at a time.
  let cases (f : Tm) : Test (Sem Γ f f (pi D E)) :=
    match Lcore.whnf D, Lcore.whnf (.app f.wk (var 0)) with
    | ⟨.app (.app (.con .sum) A) B, r⟩, ⟨.app (.app (.app (.app (.con .case) P) l) k) s, q⟩ =>
      if e : P = (P.inst .star).wk ∧ l = (l.inst .star).wk ∧ k = (k.inst .star).wk ∧ s = var 0 then do
        have t : SemT Γ (pi D E) (pi (.sum A B) E) := hA.dom_whnf r
        let ⟨m⟩ ← R.eqTm Γ (pi A (E.sub (cons (.inl (var 0)) shift)))
          (.lam (.app f.wk (.inl (var 0)))) (.lam (.app f.wk (.inl (var 0)))) t.right.atInl .no
        let ⟨n⟩ ← R.eqTm Γ (pi B (E.sub (cons (.inr (var 0)) shift)))
          (.lam (.app f.wk (.inr (var 0)))) (.lam (.app f.wk (.inr (var 0)))) t.right.atInr .no
        return ⟨(Sem.by_cases (P := P.inst .star) (l := l.inst .star) (k := k.inst .star) t.right
          (by rw [← e.1, ← e.2.1, ← e.2.2.1]; exact e.2.2.2 ▸ q) m n).conv t.symm⟩
      else failure
    | _, _ => failure
  let stuck (f : Tm) : Test (Sem Γ f f (pi D E)) := do
    let ⟨g, q⟩ := Lcore.whnf f
    let ⟨h⟩ ← R.neutral Γ (pi D E) g g hA
    return ⟨h.expand q q⟩
  let typed : Test (Sem Γ a a (pi D E) ∧ Sem Γ b b (pi D E)) :=
    match ev with
    | .yes h => pure ⟨h⟩
    | .no => do
      let ⟨h⟩ ← cases a <|> new a a .no <|> stuck a
      let ⟨k⟩ ← cases b <|> new b b .no <|> stuck b
      return ⟨h, k⟩
  let split (_ : Unit) : Test (Sem Γ a b (pi D E)) :=
    match Lcore.whnf D with
    | ⟨.base .unit, r⟩ => do
      let ⟨h⟩ ← typed
      have t : SemT Γ (pi D E) (pi unit E) := hA.dom_whnf r
      have ha := h.1.conv t
      have hb := h.2.conv t
      let ⟨k⟩ ← R.eqTm Γ (E.inst .star) (.app a .star) (.app b .star) (t.right.cod.inst .star)
        (.yes ⟨ha.app .star, hb.app .star⟩)
      return ⟨(Sem.unit_dom ha hb k).conv t.symm⟩
    | ⟨.base .empty, r⟩ =>
      have t : SemT Γ (pi D E) (pi empty E) := hA.dom_whnf r
      pure ⟨(Sem.empty_eta t.right).conv t.symm⟩
    | ⟨.app (.app (.con .sum) A) B, r⟩ => do
      let ⟨h⟩ ← typed
      have t : SemT Γ (pi D E) (pi (.sum A B) E) := hA.dom_whnf r
      have ha := h.1.conv t
      have hb := h.2.conv t
      let ⟨k⟩ ← R.eqTm Γ (pi A (E.sub (cons (.inl (var 0)) shift)))
        (.lam (.app a.wk (.inl (var 0)))) (.lam (.app b.wk (.inl (var 0)))) ha.atInl.isTy
        (.yes ⟨ha.atInl, hb.atInl⟩)
      let ⟨l⟩ ← R.eqTm Γ (pi B (E.sub (cons (.inr (var 0)) shift)))
        (.lam (.app a.wk (.inr (var 0)))) (.lam (.app b.wk (.inr (var 0)))) ha.atInr.isTy
        (.yes ⟨ha.atInr, hb.atInr⟩)
      return ⟨(Sem.sum_eta ha hb k l).conv t.symm⟩
    | _ => failure
  match ev with
  | .yes _ => if finite (Lcore.whnf D).1 then split () else new a b ev
  | .no =>
    match (Lcore.whnf D).1 with
    | .base .empty => split ()
    | _ => new a b .no <|> split ()

/-- Compare two terms at an evaluated type. -/
def terms (a b : Tm) :
    (A : Tm) → SemT Γ A A → Ev (Sem Γ a a A ∧ Sem Γ b b A) → Test (Sem Γ a b A)
  | .bind .pi D E, hA, ev => R.functions Γ a b D E hA ev
  | .bind .sig D E, hA, ev => do
    let ⟨h⟩ ← R.eqTm Γ D (.fst a) (.fst b) hA.dom (ev.map fun h => ⟨h.1.fst, h.2.fst⟩)
    let ⟨g⟩ ← R.eqTm Γ (E.inst (.fst a)) (.snd a) (.snd b) (hA.cod.inst h.left)
      (ev.map fun k => ⟨k.1.snd, k.2.snd.conv (hA.cod.inst h.symm)⟩)
    return ⟨.pair_ext hA h g⟩
  | .app (.con .type) _, hA, ev =>
    match ev with
    | .yes ⟨ha, hb⟩ => do
      let ⟨h⟩ ← R.eqTy Γ a b ha.toT hb.toT
      return ⟨h.sem ha⟩
    | .no => do
      let ⟨some _, h⟩ ← R.lvl Γ a b | failure
      let ⟨h⟩ ← up h hA
      return ⟨h⟩
  | A, hA, ev => do
    let ⟨a', ra⟩ := Lcore.whnf a
    let ⟨b', rb⟩ := Lcore.whnf b
    let ⟨h⟩ ← R.values Γ a' b' A hA (ev.map fun h => ⟨(h.1.whnf ra).right, (h.2.whnf rb).right⟩)
    return ⟨h.expand ra rb⟩

/-- One round. A question without variables is asked in the empty context, where its answer is found
again whatever the context was. -/
def next : Conv :=
  let level Γ A B : M {s // IsType Γ A B s} := ask ⟨Γ, .level, A, B⟩ fun _ => OptionT.run do
    let ⟨A', ra⟩ := Lcore.whnf A
    let ⟨B', rb⟩ := Lcore.whnf B
    let ⟨s, h⟩ ← R.levels Γ A' B'
    return ⟨s, h.expand ra rb⟩
  let types Γ A B hA hB : Test (SemT Γ A B) := ask ⟨Γ, .types, A, B⟩ fun _ => OptionT.run do
    let ⟨A', ra⟩ := Lcore.whnf A
    let ⟨B', rb⟩ := Lcore.whnf B
    if h : A' = B' then return ⟨(hA.whnf ra).trans (h ▸ (hB.whnf rb).symm)⟩
    let ⟨h⟩ ← R.types Γ A' B' (hA.whnf ra).right (hB.whnf rb).right
    return ⟨.expand ra rb h⟩
  let terms Γ A a b hA ev : Test (Sem Γ a b A) := ask ⟨Γ, .terms A, a, b⟩ fun _ => OptionT.run do
    let ⟨A', r⟩ := Lcore.whnf A
    have t := hA.whnf r
    let ⟨h⟩ ← R.terms Γ a b A' t.right (ev.map fun h => ⟨h.1.conv t, h.2.conv t⟩)
    return ⟨h.conv t.symm⟩
  let stuck Γ a b : M {C // Sem Γ a b C} := ask ⟨Γ, .stuck, a, b⟩ fun _ => (R.stuck Γ a b).run
  { lvl := fun Γ A B =>
      if A.free = 0 ∧ B.free = 0 then do
        let ⟨s, h⟩ ← level [] A B
        return ⟨s, h.anywhere⟩
      else level Γ A B
    eqTy := fun Γ A B hA hB => do
      if h : A = B then return ⟨h ▸ hA⟩
      if A.free = 0 ∧ B.free = 0 then
        (do let ⟨_, h⟩ ← level [] A B; return ⟨h.toT.anywhere⟩) <|> types Γ A B hA hB
      else types Γ A B hA hB
    eqTm := fun Γ A a b hA ev => do
      if let .yes h := ev then if e : a = b then return ⟨e ▸ h.1⟩
      if A.free = 0 ∧ a.free = 0 ∧ b.free = 0 then
        (do
          let ⟨_, k⟩ ← level [] A A
          let ⟨h⟩ ← terms [] A a b k.toT .no
          return ⟨h.anywhere⟩) <|> terms Γ A a b hA ev
      else terms Γ A a b hA ev
    eqNe := fun Γ a b =>
      if a.free = 0 ∧ b.free = 0 then do
        let ⟨C, h⟩ ← stuck [] a b
        return ⟨C, h.anywhere⟩
      else stuck Γ a b }

end Conv

/-- The comparison with at most `n` nested rounds. -/
def conv : Nat → Conv
  | 0 => ⟨fun _ _ _ => failure, fun _ _ _ _ _ => failure, fun _ _ _ _ _ _ => failure, fun _ _ _ => failure⟩
  | n + 1 => (conv n).next

end Proof.Lcore
