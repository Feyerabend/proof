import Proof.Consistency

/-!
# Deciding equality in the type theory of lcore

The functions here compare types and terms. Each of them returns its answer together with a
proof that the answer holds in the model of `Proof/Model.lean`, so a wrong "yes" is impossible.
"No" also covers the case where the fuel runs out.

The comparison follows the type: functions are compared by applying them to a new variable, and
pairs by comparing their components. `squash` and `funext` stay stuck, as in lcore, although the
model evaluates them.
-/

namespace Proof.Lcore
open Tm

deriving instance DecidableEq for Fam, Base, Con, Tm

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
  | var _, _, h | U _, _, h | .base _, _, h | con _, _, h | .lam _, _, h | .bind _ _ _, _, h => by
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

theorem Sem.right (h : Sem Γ a b A) : Sem Γ b b A := h.symm.left

/-- A type equal to a type in `Type_i` is itself in `Type_i`. -/
theorem SemT.sem (hA : Sem Γ A A (U i)) (h : SemT Γ A B) : Sem Γ A B (U i) := fun σ σ' e => by
  have := (hA.ur e).of_ty ((h.left σ σ' e).symm.trans (h σ σ' e) |> (hA.ty e).trans)
  simpa only [sub, El_U] using this

theorem Sem.up (h : Sem Γ A B (U i)) (l : i ≤ j) : Sem Γ A B (U j) := fun σ σ' e => by
  have := (h.ur e).mono l
  simpa only [sub, El_U] using this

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

theorem SemT.sum (hA : SemT Γ A A') (hB : SemT Γ B B') : SemT Γ (.sum A B) (.sum A' B') :=
  fun σ σ' e => mk_sum (hA σ σ' e) (hB σ σ' e)
theorem SemT.sum_inv (h : SemT Γ (.sum A B) (.sum A' B')) : SemT Γ A A' ∧ SemT Γ B B' :=
  ⟨fun σ σ' e => (Lcore.sum_inv (h σ σ' e)).1, fun σ σ' e => (Lcore.sum_inv (h σ σ' e)).2⟩

theorem SemT.trunc (hA : SemT Γ A A') : SemT Γ (.trunc A) (.trunc A') :=
  fun σ σ' e => mk_trunc (hA σ σ' e)
theorem SemT.trunc_inv (h : SemT Γ (.trunc A) (.trunc A')) : SemT Γ A A' :=
  fun σ σ' e => Lcore.trunc_inv (h σ σ' e)

theorem SemT.id (hA : SemT Γ A A') (ha : Sem Γ a a' A) (hb : Sem Γ b b' A) :
    SemT Γ (.Id A a b) (.Id A' a' b') := fun σ σ' e =>
  have t := hA σ σ' e
  mk_id (fun _ _ => _root_.id) t ((ha σ σ' e).castr t) ((hb σ σ' e).castr t)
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

/-- A family applied to an element is a type. -/
theorem Sem.fam (hP : Sem Γ P P' (pi A (U i))) (ha : Sem Γ a a' A) : SemT Γ (.app P a) (.app P' a') :=
  Sem.toT (i := i) (hP.app ha)

theorem Sem.wkf (hP : Sem Γ P P' (pi A (U i))) : Sem (B :: Γ) P.wk P'.wk (pi A.wk (U i)) := hP.wk

theorem SemT.natStep (hP : Sem Γ P P (pi nat (U i))) : SemT Γ (natStep P) (natStep P) :=
  .bind Sem.base.toT (.bind (hP.wkf.fam .v0) (hP.wkf.wkf.fam (Sem.succ .v1)))

theorem SemT.inlCase (hP : Sem Γ P P (pi (.sum A B) (U i))) :
    SemT Γ (pi A (.app P.wk (.inl (var 0)))) (pi A (.app P.wk (.inl (var 0)))) :=
  have ⟨hA, hB⟩ := hP.isTy.dom.sum_inv
  .bind hA (hP.wkf.fam (.inl .v0 hB.wk))

theorem SemT.inrCase (hP : Sem Γ P P (pi (.sum A B) (U i))) :
    SemT Γ (pi B (.app P.wk (.inr (var 0)))) (pi B (.app P.wk (.inr (var 0)))) :=
  have ⟨hA, hB⟩ := hP.isTy.dom.sum_inv
  .bind hB (hP.wkf.fam (.inr hA.wk .v0))

theorem SemT.isProp (h : SemT Γ A A) : SemT Γ (isProp A) (isProp A) :=
  .bind h (.bind h.wk (.id h.wk.wk .v1 .v0))

/-- The type of the function in `sup a f`. -/
theorem SemT.branch (h : SemT Γ (W A B) (W A B)) (ha : Sem Γ a a' A) :
    SemT Γ (pi (B.inst a) (W A B).wk) (pi (B.inst a') (W A B).wk) :=
  .bind (h.cod.inst ha) h.wk

theorem SemT.wStep (hP : Sem Γ P P (pi (W A B) (U i))) : SemT Γ (wStep A B P) (wStep A B P) := by
  have hW := hP.isTy.dom
  have hB := hW.cod
  refine .bind hW.dom (.bind (.bind hB hW.wk.wk) (.bind (.bind hB.wk ?_) ?_))
  · refine hP.wkf.wkf.wkf.fam ?_
    have := Sem.app (Sem.v1 (B := B.wk) (A := pi B (W A B).wk.wk) (Γ := A :: Γ)) .v0
    simpa [up_eq] using this
  · refine hP.wkf.wkf.wkf.fam ?_
    refine .sup (by simpa [up_eq] using hW.wk.wk.wk.cod) .v2 ?_
    have := Sem.v1 (B := pi B.wk (.app P.wk.wk.wk (.app (var 1) (var 0))))
      (A := pi B (W A B).wk.wk) (Γ := A :: Γ)
    have e : cons (.var 2) (comp shift (comp shift shift)) = comp shift shift := by
      funext i; cases i <;> rfl
    simpa [up_eq, e] using this

/-- Type of the motive in `J`. -/
theorem SemT.eqFam (hA : SemT Γ A A) (ha : Sem Γ a a A) :
    SemT Γ (pi A (pi (.Id A.wk a.wk (var 0)) (U k))) (pi A (pi (.Id A.wk a.wk (var 0)) (U k))) :=
  .bind hA (.bind (.id hA.wk ha.wk .v0) (Sem.univ (i := k)).toT)

theorem Sem.eqFam (hP : Sem Γ P P' (pi A (pi (.Id A.wk a.wk (.var 0)) (U k))))
    (hb : Sem Γ b b' A) (hp : Sem Γ p p' (.Id A a b)) :
    SemT Γ (.app (.app P b) p) (.app (.app P' b') p') := by
  have := hP.app hb
  simp only [inst, sub, sub_sub, shift_cons, sub_var] at this
  exact Sem.fam this hp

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

/-- The four comparisons. They call each other, so each round of `conv` below builds a new set
from the previous one.

* `lvl`: are `A` and `B` equal types, and at which level?
* `eqTy`: are the types `A` and `B` equal?
* `eqTm`: are `a` and `b` equal elements of `A`? It is quicker when they are known to have that type.
* `eqNe`: are the stuck terms `a` and `b` equal, and of which type? -/
structure Conv where
  lvl (Γ : Ctx) (A B : Tm) : Option {i // Sem Γ A B (U i)}
  eqTy (Γ : Ctx) (A B : Tm) (hA : SemT Γ A A) (hB : SemT Γ B B) : Yes (SemT Γ A B)
  eqTm (Γ : Ctx) (A a b : Tm) (hA : SemT Γ A A) (ev : Ev (Sem Γ a a A ∧ Sem Γ b b A)) : Yes (Sem Γ a b A)
  eqNe (Γ : Ctx) (a b : Tm) : Option {C // Sem Γ a b C}

def look : (Γ : Ctx) → (i : Nat) → Option {A // Look Γ i A}
  | [], _ => none
  | A :: _, 0 => some ⟨A.wk, .zero⟩
  | _ :: Γ, i + 1 => (look Γ i).map fun ⟨A, h⟩ => ⟨A.wk, h.succ⟩

/-- Read off the level from a type that evaluates to a universe. -/
def asU (h : Sem Γ A B C) : Option {i // Sem Γ A B (U i)} :=
  match whnf C with
  | ⟨.U i, r⟩ => some ⟨i, h.conv (h.isTy.whnf r)⟩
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
def motive (D P P' : Tm) (hD : SemT Γ D D) : Option {i // Sem Γ P P' (pi D (U i))} := do
  let ⟨i, h⟩ ← R.lvl (D :: Γ) (.app P.wk (var 0)) (.app P'.wk (var 0))
  return ⟨i, .ext hD h⟩

/-- Compare two types that have been evaluated. -/
def types : (A B : Tm) → SemT Γ A A → SemT Γ B B → Yes (SemT Γ A B)
  | .U i, .U j, hA, _ => if h : i = j then some ⟨h ▸ hA⟩ else none
  | .base b, .base c, hA, _ => if h : b = c then some ⟨h ▸ hA⟩ else none
  | .bind k A B, .bind k' A' B', hA, hB =>
    if e : k = k' then do
      let ⟨h⟩ ← R.eqTy Γ A A' hA.dom hB.dom
      let ⟨g⟩ ← R.eqTy (A :: Γ) B B' hA.cod (.ctx h hB.cod)
      return ⟨e ▸ .bind h g⟩
    else none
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
def levels : (A B : Tm) → Option {i // Sem Γ A B (U i)}
  | .U i, .U j => if h : i = j then some ⟨i + 1, h ▸ .univ⟩ else none
  | .base b, .base c => if h : b = c then some ⟨0, h ▸ .base⟩ else none
  | .bind k A B, .bind k' A' B' =>
    if e : k = k' then do
      let ⟨i, h⟩ ← R.lvl Γ A A'
      let ⟨j, g⟩ ← R.lvl (A :: Γ) B B'
      return ⟨max i j, e ▸ .bind h g⟩
    else none
  | .app (.app (.con .sum) A) B, .app (.app (.con .sum) A') B' => do
    let ⟨i, h⟩ ← R.lvl Γ A A'
    let ⟨j, g⟩ ← R.lvl Γ B B'
    return ⟨max i j, .sum h g⟩
  | .app (.app (.app (.con .id) A) a) b, .app (.app (.app (.con .id) A') a') b' => do
    let ⟨i, h⟩ ← R.lvl Γ A A'
    let ⟨g⟩ ← R.eqTm Γ A a a' h.toT.left .no
    let ⟨k⟩ ← R.eqTm Γ A b b' h.toT.left .no
    return ⟨i, .id h g k⟩
  | .app (.con .trunc) A, .app (.con .trunc) A' => do
    let ⟨i, h⟩ ← R.lvl Γ A A'
    return ⟨i, h.trunc⟩
  | A, B => do
    let ⟨_, h⟩ ← R.eqNe Γ A B
    asU h

/-- Compare two evaluated terms that are stuck. -/
def stuck : (a b : Tm) → Option {C // Sem Γ a b C}
  | .var i, .var j =>
    if h : i = j then (look Γ i).map fun ⟨A, l⟩ => ⟨A, h ▸ .var l⟩ else none
  | .app (.con .fst) p, b => match b with
    | .app (.con .fst) q => do
      let ⟨_, h⟩ ← R.eqNe Γ p q
      let ⟨(A, _), h⟩ ← asBind h .sig
      return ⟨A, h.fst⟩
    | _ => none
  | .app (.con .snd) p, b => match b with
    | .app (.con .snd) q => do
      let ⟨_, h⟩ ← R.eqNe Γ p q
      let ⟨(_, B), h⟩ ← asBind h .sig
      return ⟨B.inst (.fst p), h.snd⟩
    | _ => none
  | .app (.app (.app (.app (.con .natrec) P) z) s) n, b => match b with
    | .app (.app (.app (.app (.con .natrec) P') z') s') n' => do
      let ⟨m⟩ ← R.eqTm Γ nat n n' Sem.base.toT .no
      let ⟨_, h⟩ ← R.motive Γ nat P P' Sem.base.toT
      let ⟨k⟩ ← R.eqTm Γ (.app P .zero) z z' (h.left.fam .zero) .no
      let ⟨l⟩ ← R.eqTm Γ (natStep P) s s' (.natStep h.left) .no
      return ⟨.app P n, .natrec h k l m⟩
    | _ => none
  | .app (.app (.app (.app (.con .boolrec) P) t) f) c, b => match b with
    | .app (.app (.app (.app (.con .boolrec) P') t') f') c' => do
      let ⟨m⟩ ← R.eqTm Γ bool c c' Sem.base.toT .no
      let ⟨_, h⟩ ← R.motive Γ bool P P' Sem.base.toT
      let ⟨k⟩ ← R.eqTm Γ (.app P .tt) t t' (h.left.fam .tt) .no
      let ⟨l⟩ ← R.eqTm Γ (.app P .ff) f f' (h.left.fam .ff) .no
      return ⟨.app P c, .boolrec h k l m⟩
    | _ => none
  | .app (.app (.app (.con .unitrec) P) p) s, b => match b with
    | .app (.app (.app (.con .unitrec) P') p') s' => do
      let ⟨m⟩ ← R.eqTm Γ unit s s' Sem.base.toT .no
      let ⟨_, h⟩ ← R.motive Γ unit P P' Sem.base.toT
      let ⟨k⟩ ← R.eqTm Γ (.app P .star) p p' (h.left.fam .star) .no
      return ⟨.app P s, .unitrec h k m⟩
    | _ => none
  | .app (.app (.con .abort) A) e, b => match b with
    | .app (.app (.con .abort) A') e' => do
      let ⟨m⟩ ← R.eqTm Γ empty e e' Sem.base.toT .no
      let ⟨_, _⟩ ← R.lvl Γ A A'
      return ⟨A, .abort m⟩
    | _ => none
  | .app (.app (.app (.app (.con .case) P) l) r) s, b => match b with
    | .app (.app (.app (.app (.con .case) P') l') r') s' => do
      let ⟨_, m⟩ ← R.eqNe Γ s s'
      let ⟨(A, B), m⟩ ← asSum m
      let ⟨_, h⟩ ← R.motive Γ (.sum A B) P P' m.isTy
      let ⟨k⟩ ← R.eqTm Γ (pi A (.app P.wk (.inl (var 0)))) l l' (.inlCase h.left) .no
      let ⟨n⟩ ← R.eqTm Γ (pi B (.app P.wk (.inr (var 0)))) r r' (.inrCase h.left) .no
      return ⟨.app P s, .case h k n m⟩
    | _ => none
  | .app (.app (.app (.con .wrec) P) s) w, b => match b with
    | .app (.app (.app (.con .wrec) P') s') w' => do
      let ⟨_, m⟩ ← R.eqNe Γ w w'
      let ⟨(A, B), m⟩ ← asBind m .w
      let ⟨_, h⟩ ← R.motive Γ (W A B) P P' m.isTy
      let ⟨k⟩ ← R.eqTm Γ (wStep A B P) s s' (.wStep h.left) .no
      return ⟨.app P w, .wrec h k m⟩
    | _ => none
  | .app (.app (.app (.app (.app (.app (.con .J) A) a) P) d) c) p, b => match b with
    | .app (.app (.app (.app (.app (.app (.con .J) A') a') P') d') c') p' => do
      let ⟨_, hA⟩ ← R.lvl Γ A A'
      let tA := hA.toT.left
      let ⟨ha⟩ ← R.eqTm Γ A a a' tA .no
      let ⟨hc⟩ ← R.eqTm Γ A c c' tA .no
      let ⟨hp⟩ ← R.eqTm Γ (.Id A a c) p p' (.id tA ha.left hc.left) .no
      let E := .Id A.wk a.wk (var 0)
      have tE : SemT (A :: Γ) E E := .id tA.wk ha.left.wk .v0
      let ⟨_, hP⟩ ← R.lvl (E :: A :: Γ) (app (app P.wk (var 0)).wk (var 0)) (app (app P'.wk (var 0)).wk (var 0))
      have hP := Sem.ext tA (.ext tE hP)
      let ⟨hd⟩ ← R.eqTm Γ (.app (.app P a) (.refl a)) d d' (hP.left.eqFam ha.left (.refl ha.left)) .no
      return ⟨.app (.app P c) p, .J ha hP hd hc hp⟩
    | _ => none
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
    | _ => none
  | .app f a, .app g b => do
    let ⟨_, h⟩ ← R.eqNe Γ f g
    let ⟨(A, B), h⟩ ← asBind h .pi
    let ⟨k⟩ ← R.eqTm Γ A a b h.isTy.dom .no
    return ⟨B.inst a, .app h k⟩
  | _, _ => none

/-- Stuck terms at an evaluated type. -/
def neutral (A a b : Tm) (hA : SemT Γ A A) : Yes (Sem Γ a b A) := do
  let ⟨C, h⟩ ← R.eqNe Γ a b
  let ⟨k⟩ ← R.eqTy Γ C A h.isTy hA
  return ⟨h.conv k⟩

/-- Compare two evaluated proofs of an identity. Reflexivity at `x` proves `Id B u v` when `x`
equals both sides. -/
def proofs (B u v : Tm) (hA : SemT Γ (.Id B u v) (.Id B u v)) :
    (a b : Tm) → Ev (Sem Γ a a (.Id B u v) ∧ Sem Γ b b (.Id B u v)) → Yes (Sem Γ a b (.Id B u v))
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
    let ⟨.app (.con .trunc) C, r⟩ := Lcore.whnf B | none
    have t : SemT Γ B (.trunc C) := hu.isTy.whnf r
    return ⟨(Sem.squash (h.conv t) (g.conv t)).conv (.id t.symm (k.conv t) (l.conv t))⟩
  | .app (.con .funext) h, .app (.con .funext) h', _ => do
    have ⟨hu, hv⟩ := hA.id_inv
    let ⟨.bind .pi C D, r⟩ := Lcore.whnf B | none
    have t : SemT Γ B (pi C D) := hu.isTy.whnf r
    have hu := hu.conv t
    have hv := hv.conv t
    let E := pi C (.Id D (.app u.wk (var 0)) (.app v.wk (var 0)))
    let ⟨k⟩ ← R.eqTm Γ E h h' (.bind t.right.dom (.id t.right.cod hu.atNew hv.atNew)) .no
    return ⟨(Sem.funext hu hv k).conv (.id t.symm hu hv)⟩
  | a, b, _ => R.neutral Γ (.Id B u v) a b hA

/-- Compare two evaluated terms at an evaluated type other than a function or pair type. -/
def values (a b : Tm) :
    (A : Tm) → SemT Γ A A → Ev (Sem Γ a a A ∧ Sem Γ b b A) → Yes (Sem Γ a b A)
  | .bind .w D E, hA, _ =>
    match a, b with
    | .app (.app (.con .sup) c) f, .app (.app (.con .sup) d) g => do
      let ⟨h⟩ ← R.eqTm Γ D c d hA.dom .no
      let ⟨k⟩ ← R.eqTm Γ (pi (E.inst c) (W D E).wk) f g (.branch hA h.left) .no
      return ⟨.sup hA.cod h k⟩
    | a, b => R.neutral Γ (W D E) a b hA
  | .base .nat, hA, _ =>
    match a, b with
    | .con .zero, .con .zero => some ⟨.zero⟩
    | .app (.con .succ) n, .app (.con .succ) m => do
      let ⟨h⟩ ← R.eqTm Γ nat n m hA .no
      return ⟨h.succ⟩
    | a, b => R.neutral Γ nat a b hA
  | .base .bool, hA, _ =>
    match a, b with
    | .con .tt, .con .tt => some ⟨.tt⟩
    | .con .ff, .con .ff => some ⟨.ff⟩
    | a, b => R.neutral Γ bool a b hA
  | .base .unit, hA, _ =>
    match a, b with
    | .con .star, .con .star => some ⟨.star⟩
    | a, b => R.neutral Γ unit a b hA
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

/-- Compare two terms at an evaluated type. -/
def terms (a b : Tm) :
    (A : Tm) → SemT Γ A A → Ev (Sem Γ a a A ∧ Sem Γ b b A) → Yes (Sem Γ a b A)
  | .bind .pi D E, hA, ev => do
    let ⟨h⟩ ← R.eqTm (D :: Γ) E (.app a.wk (var 0)) (.app b.wk (var 0)) hA.cod
      (ev.map fun h => ⟨h.1.atNew, h.2.atNew⟩)
    return ⟨.ext hA.dom h⟩
  | .bind .sig D E, hA, ev => do
    let ⟨h⟩ ← R.eqTm Γ D (.fst a) (.fst b) hA.dom (ev.map fun h => ⟨h.1.fst, h.2.fst⟩)
    let ⟨g⟩ ← R.eqTm Γ (E.inst (.fst a)) (.snd a) (.snd b) (hA.cod.inst h.left)
      (ev.map fun k => ⟨k.1.snd, k.2.snd.conv (hA.cod.inst h.symm)⟩)
    return ⟨.pair_ext hA h g⟩
  | .U i, _, ev =>
    match ev with
    | .yes ⟨ha, hb⟩ => do
      let ⟨h⟩ ← R.eqTy Γ a b ha.toT hb.toT
      return ⟨h.sem ha⟩
    | .no => do
      let ⟨j, h⟩ ← R.lvl Γ a b
      if l : j ≤ i then return ⟨h.up l⟩ else none
  | A, hA, ev => do
    let ⟨a', ra⟩ := Lcore.whnf a
    let ⟨b', rb⟩ := Lcore.whnf b
    let ⟨h⟩ ← R.values Γ a' b' A hA (ev.map fun h => ⟨(h.1.whnf ra).right, (h.2.whnf rb).right⟩)
    return ⟨h.expand ra rb⟩

/-- One more round. -/
def next : Conv where
  lvl Γ A B :=
    let ⟨A', ra⟩ := Lcore.whnf A
    let ⟨B', rb⟩ := Lcore.whnf B
    (R.levels Γ A' B').map fun ⟨i, h⟩ => ⟨i, h.expand ra rb⟩
  eqTy Γ A B hA hB :=
    if h : A = B then some ⟨h ▸ hA⟩ else
    let ⟨A', ra⟩ := Lcore.whnf A
    let ⟨B', rb⟩ := Lcore.whnf B
    if h : A' = B' then some ⟨(hA.whnf ra).trans (h ▸ (hB.whnf rb).symm)⟩ else
    (R.types Γ A' B' (hA.whnf ra).right (hB.whnf rb).right).map fun ⟨h⟩ => ⟨.expand ra rb h⟩
  eqTm Γ A a b hA ev := do
    if let .yes h := ev then if e : a = b then return ⟨e ▸ h.1⟩
    let ⟨A', r⟩ := Lcore.whnf A
    have t := hA.whnf r
    let ⟨h⟩ ← R.terms Γ a b A' t.right (ev.map fun h => ⟨h.1.conv t, h.2.conv t⟩)
    return ⟨h.conv t.symm⟩
  eqNe := R.stuck

end Conv

/-- The comparison with at most `n` nested rounds. -/
def conv : Nat → Conv
  | 0 => ⟨fun _ _ _ => none, fun _ _ _ _ _ => none, fun _ _ _ _ _ _ => none, fun _ _ _ => none⟩
  | n + 1 => (conv n).next

end Proof.Lcore
