/-! The terms of the type theory and substitution in them. `sub` is the definition that the proofs
use; the compiled checker computes the same with `subFast`, which returns a part in which nothing is
replaced as it is. -/

namespace Proof.Lcore

/-! ## Terms -/

/-- The three types with a binder. lcore gives them the same formation rule. -/
inductive Fam | pi | sig | w

/-- `level` is the type of the levels of the universes. -/
inductive Base | nat | bool | unit | empty | level

/-- The other constants. They occur only with all their arguments; see the abbreviations below. -/
inductive Con
  | pair | fst | snd | zero | succ | natrec | tt | ff | boolrec | star | unitrec | abort
  | sum | inl | inr | case | sup | wrec | id | refl | J | trunc | tr | squash | truncrec
  | funext | type

/-- Variables are de Bruijn indices. -/
inductive Tm
  | var (i : Nat)
  | base (b : Base)
  | con (c : Con)
  | lam (b : Tm)
  | app (f a : Tm)
  | bind (k : Fam) (A B : Tm)
with
  /-- The variables are below this number. It is stored with the term, so that a substitution can pass
  by a part without variables. -/
  @[computed_field] free : Tm → Nat
    | .var i => i + 1
    | .base _ | .con _ => 0
    | .lam b => b.free - 1
    | .app f a => max f.free a.free
    | .bind _ A B => max A.free (B.free - 1)
  /-- A number that tells most different terms apart. -/
  @[computed_field] code : Tm → UInt64
    | .var i => mixHash 1 (hash i)
    | .base b => mixHash 2 (hash b.ctorIdx)
    | .con c => mixHash 3 (hash c.ctorIdx)
    | .lam b => mixHash 4 b.code
    | .app f a => mixHash f.code a.code
    | .bind k A B => mixHash (hash k.ctorIdx) (mixHash A.code B.code)

deriving instance DecidableEq for Fam, Base, Con

namespace Tm

/-- Equality of terms. The same object in memory is equal to itself, and terms with different codes
are different, so most answers come without a look at the parts. -/
def decEq (a b : Tm) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if h : a.code ≠ b.code then .isFalse fun e => h (e ▸ rfl) else
    match a, b with
    | var i, var j => decidable_of_iff (i = j) (by simp)
    | base b, base c => decidable_of_iff (b = c) (by simp)
    | con b, con c => decidable_of_iff (b = c) (by simp)
    | lam a, lam b => match decEq a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse fun e => h (by cases e; rfl)
    | app f a, app g b => match decEq f g, decEq a b with
      | .isTrue h, .isTrue k => .isTrue (h ▸ k ▸ rfl)
      | .isFalse h, _ => .isFalse fun e => h (by cases e; rfl)
      | _, .isFalse h => .isFalse fun e => h (by cases e; rfl)
    | bind k A B, bind l A' B' =>
      if hk : k = l then match decEq A A', decEq B B' with
        | .isTrue h, .isTrue k => .isTrue (hk ▸ h ▸ k ▸ rfl)
        | .isFalse h, _ => .isFalse fun e => h (by cases e; rfl)
        | _, .isFalse h => .isFalse fun e => h (by cases e; rfl)
      else .isFalse fun e => hk (by cases e; rfl)
    | var _, base _ | var _, con _ | var _, lam _ | var _, app _ _ | var _, bind _ _ _
    | base _, var _ | base _, con _ | base _, lam _ | base _, app _ _ | base _, bind _ _ _
    | con _, var _ | con _, base _ | con _, lam _ | con _, app _ _ | con _, bind _ _ _
    | lam _, var _ | lam _, base _ | lam _, con _ | lam _, app _ _ | lam _, bind _ _ _
    | app _ _, var _ | app _ _, base _ | app _ _, con _ | app _ _, lam _ | app _ _, bind _ _ _
    | bind _ _ _, var _ | bind _ _ _, base _ | bind _ _ _, con _ | bind _ _ _, lam _
    | bind _ _ _, app _ _ =>
      .isFalse nofun

instance : DecidableEq Tm := decEq
instance : Hashable Tm := ⟨code⟩

abbrev pi (A B : Tm) := bind .pi A B
abbrev sig (A B : Tm) := bind .sig A B
abbrev W (A B : Tm) := bind .w A B
abbrev nat := base .nat
abbrev bool := base .bool
abbrev unit := base .unit
abbrev empty := base .empty
abbrev pair (a b : Tm) := app (app (con .pair) a) b
abbrev fst (p : Tm) := app (con .fst) p
abbrev snd (p : Tm) := app (con .snd) p
abbrev zero := con .zero
abbrev succ (n : Tm) := app (con .succ) n
abbrev natrec (P z s n : Tm) := app (app (app (app (con .natrec) P) z) s) n
abbrev tt := con .tt
abbrev ff := con .ff
abbrev boolrec (P t f b : Tm) := app (app (app (app (con .boolrec) P) t) f) b
abbrev star := con .star
abbrev unitrec (P p s : Tm) := app (app (app (con .unitrec) P) p) s
abbrev abort (A e : Tm) := app (app (con .abort) A) e
abbrev sum (A B : Tm) := app (app (con .sum) A) B
abbrev inl (a : Tm) := app (con .inl) a
abbrev inr (b : Tm) := app (con .inr) b
abbrev case (P l r s : Tm) := app (app (app (app (con .case) P) l) r) s
abbrev sup (a f : Tm) := app (app (con .sup) a) f
abbrev wrec (P s w : Tm) := app (app (app (con .wrec) P) s) w
abbrev Id (A a b : Tm) := app (app (app (con .id) A) a) b
abbrev refl (a : Tm) := app (con .refl) a
abbrev J (A a P d b p : Tm) := app (app (app (app (app (app (con .J) A) a) P) d) b) p
abbrev trunc (A : Tm) := app (con .trunc) A
abbrev tr (A a : Tm) := app (app (con .tr) A) a
abbrev squash (x y : Tm) := app (app (con .squash) x) y
abbrev truncrec (A B h f t : Tm) := app (app (app (app (app (con .truncrec) A) B) h) f) t
abbrev funext (h : Tm) := app (con .funext) h
abbrev level := base .level
/-- The universe `Type_l`. The levels are written with `zero` and `succ`, like the numbers. -/
abbrev type (l : Tm) := app (con .type) l

/-- `succ (… (succ h))`, with `n` times `succ` -/
def plus (h : Tm) : Nat → Tm
  | 0 => h
  | n + 1 => succ (plus h n)

/-- The number `n` as a term -/
abbrev num (n : Nat) : Tm := plus zero n
/-- The universe `Type_i` for a number `i` -/
abbrev U (i : Nat) : Tm := type (num i)

/-! ## Substitution -/

def upr (ρ : Nat → Nat) : Nat → Nat
  | 0     => 0
  | i + 1 => ρ i + 1

def ren (ρ : Nat → Nat) : Tm → Tm
  | var i      => var (ρ i)
  | base b     => base b
  | con c      => con c
  | lam b      => lam (b.ren (upr ρ))
  | app f a    => app (f.ren ρ) (a.ren ρ)
  | bind k A B => bind k (A.ren ρ) (B.ren (upr ρ))

abbrev Sub := Nat → Tm

def cons (a : Tm) (σ : Sub) : Sub
  | 0     => a
  | i + 1 => σ i

def up (σ : Sub) : Sub := cons (var 0) fun i => (σ i).ren (· + 1)

@[simp] def sub (σ : Sub) : Tm → Tm
  | var i      => σ i
  | base b     => base b
  | con c      => con c
  | lam b      => lam (b.sub (up σ))
  | app f a    => app (f.sub σ) (a.sub σ)
  | bind k A B => bind k (A.sub σ) (B.sub (up σ))

theorem upr_upr (ρ ρ' : Nat → Nat) : (fun i => upr ρ' (upr ρ i)) = upr fun i => ρ' (ρ i) := by
  funext i; cases i <;> rfl

theorem ren_ren (t : Tm) : ∀ ρ ρ', (t.ren ρ).ren ρ' = t.ren fun i => ρ' (ρ i) := by
  induction t <;> intro ρ ρ' <;> simp_all [ren, upr_upr]

/-! ## A faster way to compute it -/

def upn (σ : Sub) : Nat → Sub
  | 0 => σ
  | k + 1 => up (upn σ k)

/-- Raise the variables from `k` on by `n`. -/
def raise (n k : Nat) (t : Tm) : Tm :=
  if t.free ≤ k then t else
  match t with
  | var i => var (i + n)
  | base b => base b
  | con c => con c
  | lam b => lam (raise n (k + 1) b)
  | app f a => app (raise n k f) (raise n k a)
  | bind q A B => bind q (raise n k A) (raise n (k + 1) B)

/-- Substitute under `k` binders. -/
def subAt (σ : Sub) (k : Nat) (t : Tm) : Tm :=
  if t.free ≤ k then t else
  match t with
  | var i => raise k 0 (σ (i - k))
  | base b => base b
  | con c => con c
  | lam b => lam (subAt σ (k + 1) b)
  | app f a => app (subAt σ k f) (subAt σ k a)
  | bind q A B => bind q (subAt σ k A) (subAt σ (k + 1) B)

theorem sub_id (t : Tm) : ∀ σ : Sub, (∀ i, i < t.free → σ i = var i) → t.sub σ = t := by
  have under {b : Tm} {σ : Sub} (h : ∀ i, i < b.free - 1 → σ i = var i) :
      ∀ i, i < b.free → up σ i = var i := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp only [up, cons, h i (by omega), ren]
  induction t with
  | var i => intro σ h; exact h i (by simp [free])
  | base | con => intro _ _; rfl
  | lam b ih => intro σ h; simp only [sub]; rw [ih _ (under h)]
  | app f a ihf iha =>
    intro σ h
    simp only [free] at h
    simp only [sub]
    rw [ihf _ fun i hi => h i (by omega), iha _ fun i hi => h i (by omega)]
  | bind q A B ihA ihB =>
    intro σ h
    simp only [free] at h
    simp only [sub]
    rw [ihA _ fun i hi => h i (by omega), ihB _ (under fun i hi => h i (by omega))]

theorem upn_low (σ : Sub) : ∀ {k i : Nat}, i < k → upn σ k i = var i
  | k + 1, 0, _ => rfl
  | k + 1, i + 1, h => by simp only [upn, up, cons, upn_low σ (Nat.lt_of_succ_lt_succ h), ren]

theorem upn_high (σ : Sub) : ∀ k i, upn σ k (i + k) = (σ i).ren (· + k)
  | 0, i => by
    have (t : Tm) : t.ren (· + 0) = t := by
      have h : upr (fun i => i) = fun i => i := by funext i; cases i <;> rfl
      induction t <;> simp_all [ren]
    exact (this _).symm
  | k + 1, i => by
    show up (upn σ k) (i + k + 1) = _
    simp only [up, cons, upn_high σ k i, ren_ren]
    rfl

theorem ren_eq_sub (t : Tm) : ∀ ρ, t.ren ρ = t.sub fun i => var (ρ i) := by
  have h (ρ : Nat → Nat) : (fun i => var (upr ρ i)) = up fun i => var (ρ i) := by
    funext i; cases i <;> rfl
  induction t <;> intro ρ <;> simp_all [ren]

theorem raise_eq (n : Nat) (t : Tm) : ∀ k, raise n k t = t.sub (upn (fun i => var (i + n)) k) := by
  have skip {t : Tm} {k} (h : t.free ≤ k) : t = t.sub (upn (fun i => var (i + n)) k) :=
    (sub_id t _ fun i hi => upn_low _ (by omega)).symm
  induction t with
  | var i =>
    intro k
    unfold raise
    split
    · next h => exact skip h
    · next h =>
      simp only [free] at h
      obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
      simp only [sub, upn_high, ren]
      congr 1
      omega
  | base | con => intro k; unfold raise; split <;> rfl
  | lam b ih => intro k; unfold raise; split; · next h => exact skip h
                · simp only [ih]; rfl
  | app f a ihf iha => intro k; unfold raise; split; · next h => exact skip h
                       · simp only [ihf, iha]; rfl
  | bind q A B ihA ihB => intro k; unfold raise; split; · next h => exact skip h
                          · simp only [ihA, ihB]; rfl

theorem subAt_eq (σ : Sub) (t : Tm) : ∀ k, subAt σ k t = t.sub (upn σ k) := by
  have skip {t : Tm} {k} (h : t.free ≤ k) : t = t.sub (upn σ k) :=
    (sub_id t _ fun i hi => upn_low _ (by omega)).symm
  induction t with
  | var i =>
    intro k
    unfold subAt
    split
    · next h => exact skip h
    · next h =>
      simp only [free] at h
      obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
      simp only [sub, upn_high, raise_eq, ren_eq_sub, upn, Nat.add_sub_cancel]
  | base | con => intro k; unfold subAt; split <;> rfl
  | lam b ih => intro k; unfold subAt; split; · next h => exact skip h
                · simp only [ih]; rfl
  | app f a ihf iha => intro k; unfold subAt; split; · next h => exact skip h
                       · simp only [ihf, iha]; rfl
  | bind q A B ihA ihB => intro k; unfold subAt; split; · next h => exact skip h
                          · simp only [ihA, ihB]; rfl

def subFast (σ : Sub) (t : Tm) : Tm := subAt σ 0 t

/-- The compiler uses `subFast` for `sub`. -/
@[csimp] theorem sub_eq_subFast : @sub = @subFast := by
  funext σ t; exact (subAt_eq σ t 0).symm

end Tm
end Proof.Lcore
