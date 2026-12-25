import Lcore.Proof.Substitution

/-!
# The type theory of lcore as an object in Lean

Reduction and rules for the part of lcore that does not concern univalence and the
circle: `Π`, `Σ`, `W`, `Id` with `J`, `Nat`, `Bool`, `Unit`, `Empty`, `Sum`, truncation,
`funext` and the universes `Type_l`, where the level `l` is a term of the type `Level`.

Only equality has rules: `Γ ⊢ a ≡ b ∶ A`. That `a` has type `A` means `Γ ⊢ a ≡ a ∶ A`. Each
congruence rule is then also a typing rule, which halves the number of rules.

`Γ ⊩ A ≡ B` says that `A` and `B` are the same type. Such a type need not be in a universe:
`Π(l : Level). Type_l → Type_l` is larger than every `Type_l`.

The rules are written by hand after `check.c` and `eval.c`.
-/

namespace Proof.Lcore

namespace Tm

def shift : Sub := fun i => var (i + 1)

/-- `B[a]`: substitute `a` for the outermost variable. -/
abbrev inst (B a : Tm) : Tm := B.sub (cons a var)

/-- The same term in a context with one more variable. -/
abbrev wk (t : Tm) : Tm := t.sub shift

def comp (σ τ : Sub) : Sub := fun i => (σ i).sub τ

theorem up_upr (ρ : Nat → Nat) (σ : Sub) : (fun i => up σ (upr ρ i)) = up fun i => σ (ρ i) := by
  funext i; cases i <;> rfl

theorem ren_sub (t : Tm) : ∀ ρ σ, (t.ren ρ).sub σ = t.sub fun i => σ (ρ i) := by
  induction t <;> intro ρ σ <;> simp_all [ren, up_upr]

theorem upr_up (σ : Sub) (ρ : Nat → Nat) :
    (fun i => (up σ i).ren (upr ρ)) = up fun i => (σ i).ren ρ := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [up, cons, ren_ren]; rfl

theorem sub_ren (t : Tm) : ∀ σ ρ, (t.sub σ).ren ρ = t.sub fun i => (σ i).ren ρ := by
  induction t <;> intro σ ρ <;> simp_all [ren, upr_up]

theorem up_up (σ τ : Sub) : comp (up σ) (up τ) = up (comp σ τ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [up, cons, comp, ren_sub, sub_ren]

@[simp] theorem sub_sub (t : Tm) : ∀ σ τ, (t.sub σ).sub τ = t.sub (comp σ τ) := by
  induction t <;> intro σ τ <;> simp_all [up_up]
  rfl

@[simp] theorem up_var : up var = var := by funext i; cases i <;> rfl

@[simp] theorem sub_var (t : Tm) : t.sub var = t := by induction t <;> simp_all

theorem ren_shift (t : Tm) : t.ren (· + 1) = t.sub shift := by
  have := ren_sub t (· + 1) var
  rwa [sub_var] at this

theorem up_eq (σ : Sub) : up σ = cons (var 0) (comp σ shift) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact ren_shift _

@[simp] theorem comp_assoc (σ τ ρ : Sub) : comp (comp σ τ) ρ = comp σ (comp τ ρ) := by
  funext i; exact sub_sub _ _ _
@[simp] theorem comp_var (σ : Sub) : comp σ var = σ := by funext i; exact sub_var _
@[simp] theorem var_comp (σ : Sub) : comp var σ = σ := rfl
@[simp] theorem cons_comp (a : Tm) (σ τ : Sub) : comp (cons a σ) τ = cons (a.sub τ) (comp σ τ) := by
  funext i; cases i <;> rfl
@[simp] theorem shift_cons (a : Tm) (σ : Sub) : comp shift (cons a σ) = σ := rfl
@[simp] theorem up_cons (σ : Sub) (a : Tm) (τ : Sub) :
    comp (up σ) (cons a τ) = cons a (comp σ τ) := by
  simp [up_eq]; rfl
@[simp] theorem shift_up (σ : Sub) : comp shift (up σ) = comp σ shift := by rw [up_eq]; simp
@[simp] theorem comp_at (σ τ : Sub) (i : Nat) : comp σ τ i = (σ i).sub τ := rfl
@[simp] theorem cons_0 (a : Tm) (σ : Sub) : cons a σ 0 = a := rfl
@[simp] theorem cons_1 (a : Tm) (σ : Sub) : cons a σ 1 = σ 0 := rfl
@[simp] theorem cons_2 (a : Tm) (σ : Sub) : cons a σ 2 = σ 1 := rfl
@[simp] theorem up_0 (σ : Sub) : up σ 0 = var 0 := rfl
@[simp] theorem up_1 (σ : Sub) : up σ 1 = (σ 0).sub shift := ren_shift _
@[simp] theorem up_2 (σ : Sub) : up σ 2 = (σ 1).sub shift := ren_shift _
@[simp] theorem shift_at (i : Nat) : shift i = var (i + 1) := rfl

@[simp] theorem plus_sub (h : Tm) (σ : Sub) : ∀ n, (plus h n).sub σ = plus (h.sub σ) n
  | 0 => rfl
  | n + 1 => by simp only [plus, sub, plus_sub h σ n]

/-! ## The types of the steps in the eliminators -/

/-- `Π(m : Nat). P m → P (succ m)` -/
abbrev natStep (P : Tm) : Tm :=
  pi nat (pi (app P.wk (var 0)) (app P.wk.wk (succ (var 1))))

/-- `Π(a : A). Π(f : B a → W). Π(ih : Π(b : B a). P (f b)). P (sup a f)` -/
abbrev wStep (A B P : Tm) : Tm :=
  pi A (pi (pi B (W A B).wk.wk)
    (pi (pi B.wk (app P.wk.wk.wk (app (var 1) (var 0)))) (app P.wk.wk.wk (sup (var 2) (var 1)))))

/-- `Π(x : B). Π(y : B). Id B x y` -/
abbrev isProp (B : Tm) : Tm := pi B (pi B.wk (Id B.wk.wk (var 1) (var 0)))

end Tm

open Tm

/-! ## Rules -/

abbrev Ctx := List Tm

inductive Look : Ctx → Nat → Tm → Prop
  | zero : Look (A :: Γ) 0 A.wk
  | succ : Look Γ i A → Look (B :: Γ) (i + 1) A.wk

/-- The larger of two levels, when it can be written: they are the same term with `succ` around it, or
one is a number that is not above the number of `succ` in the other. -/
inductive Max : Tm → Tm → Tm → Prop
  | same : Max (plus h m) (plus h n) (plus h (max m n))
  | left : m ≤ n → Max (num m) (plus h n) (plus h n)
  | right : m ≤ n → Max (plus h n) (num m) (plus h n)

set_option hygiene false in
notation:40 Γ " ⊢ " a " ≡ " b " ∶ " A => Der Γ a b (some A)
set_option hygiene false in
notation:40 Γ " ⊩ " A " ≡ " B => Der Γ A B none

/-- The last argument is the type, or `none` when the rule says that two types are the same. -/
inductive Der : Ctx → Tm → Tm → Option Tm → Prop
  | var : Look Γ i A → (Γ ⊢ var i ≡ var i ∶ A)
  | symm : Der Γ a b X → Der Γ b a X
  | trans : Der Γ a b X → Der Γ b c X → Der Γ a c X
  | conv : (Γ ⊢ a ≡ b ∶ A) → (Γ ⊩ A ≡ B) → (Γ ⊢ a ≡ b ∶ B)
  -- Types and universes
  | el : (Γ ⊢ A ≡ B ∶ type l) → (Γ ⊩ A ≡ B)
  | lzero : Γ ⊢ zero ≡ zero ∶ level
  | lsuc : (Γ ⊢ l ≡ l' ∶ level) → (Γ ⊢ succ l ≡ succ l' ∶ level)
  | type : (Γ ⊢ l ≡ l' ∶ level) → (Γ ⊢ type l ≡ type l' ∶ type (succ l))
  | base : Γ ⊢ base b ≡ base b ∶ U 0
  | bind : (Γ ⊢ A ≡ A' ∶ type l) → (A :: Γ ⊢ B ≡ B' ∶ type m.wk) → (Γ ⊢ m ≡ m ∶ level) →
      Max l m n → (Γ ⊢ bind k A B ≡ bind k A' B' ∶ type n)
  | bind_type : (Γ ⊩ A ≡ A') → (A :: Γ ⊩ B ≡ B') → (Γ ⊩ bind k A B ≡ bind k A' B')
  -- Π
  | lam : (Γ ⊩ A ≡ A) → (A :: Γ ⊢ b ≡ b' ∶ B) → (Γ ⊢ lam b ≡ lam b' ∶ pi A B)
  | app : (Γ ⊢ f ≡ f' ∶ pi A B) → (Γ ⊢ a ≡ a' ∶ A) → (Γ ⊢ app f a ≡ app f' a' ∶ B.inst a)
  | beta : (Γ ⊩ A ≡ A) → (A :: Γ ⊢ b ≡ b ∶ B) → (Γ ⊢ a ≡ a ∶ A) →
      (Γ ⊢ app (lam b) a ≡ b.inst a ∶ B.inst a)
  | eta : (Γ ⊢ f ≡ f ∶ pi A B) → (Γ ⊢ f ≡ lam (app f.wk (var 0)) ∶ pi A B)
  | funext : (Γ ⊢ f ≡ f' ∶ pi A B) → (Γ ⊢ g ≡ g' ∶ pi A B) →
      (Γ ⊢ h ≡ h' ∶ pi A (Id B (app f.wk (var 0)) (app g.wk (var 0)))) →
      (Γ ⊢ funext h ≡ funext h' ∶ Id (pi A B) f g)
  -- Σ
  | pair : (A :: Γ ⊩ B ≡ B) → (Γ ⊢ a ≡ a' ∶ A) → (Γ ⊢ b ≡ b' ∶ B.inst a) →
      (Γ ⊢ pair a b ≡ pair a' b' ∶ sig A B)
  | fst : (Γ ⊢ p ≡ p' ∶ sig A B) → (Γ ⊢ fst p ≡ fst p' ∶ A)
  | snd : (Γ ⊢ p ≡ p' ∶ sig A B) → (Γ ⊢ snd p ≡ snd p' ∶ B.inst (fst p))
  | fst_pair : (A :: Γ ⊩ B ≡ B) → (Γ ⊢ a ≡ a ∶ A) → (Γ ⊢ b ≡ b ∶ B.inst a) →
      (Γ ⊢ fst (pair a b) ≡ a ∶ A)
  | snd_pair : (A :: Γ ⊩ B ≡ B) → (Γ ⊢ a ≡ a ∶ A) → (Γ ⊢ b ≡ b ∶ B.inst a) →
      (Γ ⊢ snd (pair a b) ≡ b ∶ B.inst a)
  | eta_pair : (Γ ⊢ p ≡ p ∶ sig A B) → (Γ ⊢ p ≡ pair (fst p) (snd p) ∶ sig A B)
  -- Nat
  | zero : Γ ⊢ zero ≡ zero ∶ nat
  | succ : (Γ ⊢ n ≡ n' ∶ nat) → (Γ ⊢ succ n ≡ succ n' ∶ nat)
  | natrec : (nat :: Γ ⊩ app P.wk (var 0) ≡ app P'.wk (var 0)) → (Γ ⊢ z ≡ z' ∶ app P zero) →
      (Γ ⊢ s ≡ s' ∶ natStep P) → (Γ ⊢ n ≡ n' ∶ nat) →
      (Γ ⊢ natrec P z s n ≡ natrec P' z' s' n' ∶ app P n)
  | natrec_zero : (nat :: Γ ⊩ app P.wk (var 0) ≡ app P.wk (var 0)) → (Γ ⊢ z ≡ z ∶ app P zero) →
      (Γ ⊢ s ≡ s ∶ natStep P) → (Γ ⊢ natrec P z s zero ≡ z ∶ app P zero)
  | natrec_succ : (nat :: Γ ⊩ app P.wk (var 0) ≡ app P.wk (var 0)) → (Γ ⊢ z ≡ z ∶ app P zero) →
      (Γ ⊢ s ≡ s ∶ natStep P) → (Γ ⊢ n ≡ n ∶ nat) →
      (Γ ⊢ natrec P z s (succ n) ≡ app (app s n) (natrec P z s n) ∶ app P (succ n))
  -- Bool, Unit, Empty
  | tt : Γ ⊢ tt ≡ tt ∶ bool
  | ff : Γ ⊢ ff ≡ ff ∶ bool
  | boolrec : (bool :: Γ ⊩ app P.wk (var 0) ≡ app P'.wk (var 0)) → (Γ ⊢ t ≡ t' ∶ app P tt) →
      (Γ ⊢ f ≡ f' ∶ app P ff) → (Γ ⊢ b ≡ b' ∶ bool) →
      (Γ ⊢ boolrec P t f b ≡ boolrec P' t' f' b' ∶ app P b)
  | boolrec_tt : (bool :: Γ ⊩ app P.wk (var 0) ≡ app P.wk (var 0)) → (Γ ⊢ t ≡ t ∶ app P tt) →
      (Γ ⊢ f ≡ f ∶ app P ff) → (Γ ⊢ boolrec P t f tt ≡ t ∶ app P tt)
  | boolrec_ff : (bool :: Γ ⊩ app P.wk (var 0) ≡ app P.wk (var 0)) → (Γ ⊢ t ≡ t ∶ app P tt) →
      (Γ ⊢ f ≡ f ∶ app P ff) → (Γ ⊢ boolrec P t f ff ≡ f ∶ app P ff)
  | star : Γ ⊢ star ≡ star ∶ unit
  | unitrec : (unit :: Γ ⊩ app P.wk (var 0) ≡ app P'.wk (var 0)) → (Γ ⊢ p ≡ p' ∶ app P star) →
      (Γ ⊢ s ≡ s' ∶ unit) → (Γ ⊢ unitrec P p s ≡ unitrec P' p' s' ∶ app P s)
  | unitrec_star : (unit :: Γ ⊩ app P.wk (var 0) ≡ app P.wk (var 0)) → (Γ ⊢ p ≡ p ∶ app P star) →
      (Γ ⊢ unitrec P p star ≡ p ∶ app P star)
  | abort : (Γ ⊩ A ≡ A') → (Γ ⊢ e ≡ e' ∶ empty) → (Γ ⊢ abort A e ≡ abort A' e' ∶ A)
  -- Sum
  | sum : (Γ ⊢ A ≡ A' ∶ type l) → (Γ ⊢ B ≡ B' ∶ type m) → Max l m n →
      (Γ ⊢ sum A B ≡ sum A' B' ∶ type n)
  | sum_type : (Γ ⊩ A ≡ A') → (Γ ⊩ B ≡ B') → (Γ ⊩ sum A B ≡ sum A' B')
  | inl : (Γ ⊢ a ≡ a' ∶ A) → (Γ ⊩ B ≡ B) → (Γ ⊢ inl a ≡ inl a' ∶ sum A B)
  | inr : (Γ ⊩ A ≡ A) → (Γ ⊢ b ≡ b' ∶ B) → (Γ ⊢ inr b ≡ inr b' ∶ sum A B)
  | case : (sum A B :: Γ ⊩ app P.wk (var 0) ≡ app P'.wk (var 0)) →
      (Γ ⊢ l ≡ l' ∶ pi A (app P.wk (inl (var 0)))) →
      (Γ ⊢ r ≡ r' ∶ pi B (app P.wk (inr (var 0)))) → (Γ ⊢ s ≡ s' ∶ sum A B) →
      (Γ ⊢ case P l r s ≡ case P' l' r' s' ∶ app P s)
  | case_inl : (sum A B :: Γ ⊩ app P.wk (var 0) ≡ app P.wk (var 0)) →
      (Γ ⊢ l ≡ l ∶ pi A (app P.wk (inl (var 0)))) →
      (Γ ⊢ r ≡ r ∶ pi B (app P.wk (inr (var 0)))) → (Γ ⊩ B ≡ B) → (Γ ⊢ a ≡ a ∶ A) →
      (Γ ⊢ case P l r (inl a) ≡ app l a ∶ app P (inl a))
  | case_inr : (sum A B :: Γ ⊩ app P.wk (var 0) ≡ app P.wk (var 0)) →
      (Γ ⊢ l ≡ l ∶ pi A (app P.wk (inl (var 0)))) →
      (Γ ⊢ r ≡ r ∶ pi B (app P.wk (inr (var 0)))) → (Γ ⊩ A ≡ A) → (Γ ⊢ b ≡ b ∶ B) →
      (Γ ⊢ case P l r (inr b) ≡ app r b ∶ app P (inr b))
  -- Functions from a finite type are equal when they agree on its elements
  | unit_eta : (Γ ⊢ a ≡ a ∶ unit) → (Γ ⊢ b ≡ b ∶ unit) → (Γ ⊢ a ≡ b ∶ unit)
  | empty_eta : (Γ ⊢ f ≡ f ∶ pi empty B) → (Γ ⊢ g ≡ g ∶ pi empty B) → (Γ ⊢ f ≡ g ∶ pi empty B)
  | sum_eta : (Γ ⊢ f ≡ f ∶ pi (sum A B) C) → (Γ ⊢ g ≡ g ∶ pi (sum A B) C) →
      (Γ ⊢ lam (app f.wk (inl (var 0))) ≡ lam (app g.wk (inl (var 0))) ∶
        pi A (C.sub (cons (inl (var 0)) shift))) →
      (Γ ⊢ lam (app f.wk (inr (var 0))) ≡ lam (app g.wk (inr (var 0))) ∶
        pi B (C.sub (cons (inr (var 0)) shift))) →
      (Γ ⊢ f ≡ g ∶ pi (sum A B) C)
  -- W
  | sup : (A :: Γ ⊩ B ≡ B) → (Γ ⊢ a ≡ a' ∶ A) → (Γ ⊢ f ≡ f' ∶ pi (B.inst a) (W A B).wk) →
      (Γ ⊢ sup a f ≡ sup a' f' ∶ W A B)
  | wrec : (W A B :: Γ ⊩ app P.wk (var 0) ≡ app P'.wk (var 0)) →
      (Γ ⊢ s ≡ s' ∶ wStep A B P) → (Γ ⊢ w ≡ w' ∶ W A B) →
      (Γ ⊢ wrec P s w ≡ wrec P' s' w' ∶ app P w)
  | wrec_sup : (W A B :: Γ ⊩ app P.wk (var 0) ≡ app P.wk (var 0)) → (Γ ⊢ s ≡ s ∶ wStep A B P) →
      (A :: Γ ⊩ B ≡ B) → (Γ ⊢ a ≡ a ∶ A) → (Γ ⊢ f ≡ f ∶ pi (B.inst a) (W A B).wk) →
      (Γ ⊢ wrec P s (sup a f) ≡
        app (app (app s a) f) (lam (wrec P.wk s.wk (app f.wk (var 0)))) ∶ app P (sup a f))
  -- Id
  | id : (Γ ⊢ A ≡ A' ∶ type l) → (Γ ⊢ a ≡ a' ∶ A) → (Γ ⊢ b ≡ b' ∶ A) →
      (Γ ⊢ Id A a b ≡ Id A' a' b' ∶ type l)
  | id_type : (Γ ⊩ A ≡ A') → (Γ ⊢ a ≡ a' ∶ A) → (Γ ⊢ b ≡ b' ∶ A) → (Γ ⊩ Id A a b ≡ Id A' a' b')
  | refl : (Γ ⊢ a ≡ a' ∶ A) → (Γ ⊢ refl a ≡ refl a' ∶ Id A a a)
  | J : (Γ ⊩ A ≡ A') → (Γ ⊢ a ≡ a' ∶ A) →
      (Id A.wk a.wk (var 0) :: A :: Γ ⊩
        app (app P.wk.wk (var 1)) (var 0) ≡ app (app P'.wk.wk (var 1)) (var 0)) →
      (Γ ⊢ d ≡ d' ∶ app (app P a) (refl a)) → (Γ ⊢ b ≡ b' ∶ A) → (Γ ⊢ p ≡ p' ∶ Id A a b) →
      (Γ ⊢ J A a P d b p ≡ J A' a' P' d' b' p' ∶ app (app P b) p)
  | J_refl : (Γ ⊩ A ≡ A) → (Γ ⊢ a ≡ a ∶ A) →
      (Id A.wk a.wk (var 0) :: A :: Γ ⊩
        app (app P.wk.wk (var 1)) (var 0) ≡ app (app P.wk.wk (var 1)) (var 0)) →
      (Γ ⊢ d ≡ d ∶ app (app P a) (refl a)) →
      (Γ ⊢ J A a P d a (refl a) ≡ d ∶ app (app P a) (refl a))
  -- Truncation
  | trunc : (Γ ⊢ A ≡ A' ∶ type l) → (Γ ⊢ trunc A ≡ trunc A' ∶ type l)
  | trunc_type : (Γ ⊩ A ≡ A') → (Γ ⊩ trunc A ≡ trunc A')
  | tr : (Γ ⊩ A ≡ A') → (Γ ⊢ a ≡ a' ∶ A) → (Γ ⊢ tr A a ≡ tr A' a' ∶ trunc A)
  | squash : (Γ ⊢ x ≡ x' ∶ trunc A) → (Γ ⊢ y ≡ y' ∶ trunc A) →
      (Γ ⊢ squash x y ≡ squash x' y' ∶ Id (trunc A) x y)
  | truncrec : (Γ ⊩ A ≡ A') → (Γ ⊩ B ≡ B') → (Γ ⊢ h ≡ h' ∶ isProp B) →
      (Γ ⊢ f ≡ f' ∶ pi A B.wk) → (Γ ⊢ t ≡ t' ∶ trunc A) →
      (Γ ⊢ truncrec A B h f t ≡ truncrec A' B' h' f' t' ∶ B)
  | truncrec_tr : (Γ ⊩ A ≡ A) → (Γ ⊩ B ≡ B) → (Γ ⊢ h ≡ h ∶ isProp B) →
      (Γ ⊢ f ≡ f ∶ pi A B.wk) → (Γ ⊢ a ≡ a ∶ A) →
      (Γ ⊢ truncrec A B h f (tr A a) ≡ app f a ∶ B)

/-- `a` has type `A`. -/
notation:40 Γ " ⊢ " a " ∶ " A => Der Γ a a A

end Proof.Lcore
