import Proof.Theorems
import Proof.WhileQuestion

namespace Proof.Lark
open Lcore Lcore.Tm Lcore.Library
open Checker (A Op Cmp Tot Info Infos total total_ok isFun isFun_ok Thm Same Runs)
open While (Inhabited)

/-- A type in lcore with its constructor and how it is taken apart. -/
structure Tri where
  ty   : Tm
  con  : Tm
  elim : Tm

/-- What the datatypes and the pairs are in lcore. -/
structure Interp where
  data : List (Nat × Tri)
  prod : List ((Ty × Ty) × Tri)

namespace Interp
variable (I : Interp)

/-- A type in lcore. Types without a counterpart become `Unit`. -/
def ty : Ty → Tm
  | .int => int
  | .bool => .bool
  | .fn a b => .pi (ty a) (ty b)
  | .sum a b => .sum (ty a) (ty b)
  | .prod a b => ((I.prod.lookup (a, b)).map (·.ty)).getD .unit
  | .data d => ((I.data.lookup d).map (·.ty)).getD .unit
  | _ => .unit

/-- A type whose values have a counterpart, and hold no functions. -/
def fits : Ty → Bool
  | .int | .bool | .unit => true
  | .sum a b => fits a && fits b
  | .prod a b => (I.prod.lookup (a, b)).isSome && fits a && fits b
  | .data d => (I.data.lookup d).isSome
  | _ => false


/-! ## Expressions -/

variable [Decls]

def tri (t : Ty) : Tri := match t with
  | .prod a b => (I.prod.lookup (a, b)).getD ⟨.unit, .star, .star⟩
  | .data d => (I.data.lookup d).getD ⟨.unit, .star, .star⟩
  | _ => ⟨.unit, .star, .star⟩

/-- The place of a variable. -/
def _root_.Proof.Lark.Var.place : Var g t → Nat
  | .here => 0
  | .there v => v.place + 1

/-- `e` in lcore. The variables have the same places in both languages. -/
def term : {g : Lark.Ctx} → {t : Ty} → A g t → Tm
  | _, _, .litInt n => While.intTerm n
  | _, _, .litBool b => bit b
  | _, _, .var v => .var v.place
  | _, _, .lam b => .lam (term b)
  | _, _, .app f x => .app (term f) (term x)
  | _, _, .letE e b => .app (.lam (term b)) (term e)
  | _, t, .ite c x y => .boolrec (.lam (I.ty t)) (term x) (term y) (term c)
  | _, _, .arith .add x y => two intAdd (term x) (term y)
  | _, _, .arith .sub x y => two intSub (term x) (term y)
  | _, _, .arith .mul x y => two intMul (term x) (term y)
  | _, _, .arith .div x y => two intDiv (term x) (term y)
  | _, _, .cmp .le x y => two intLeq (term x) (term y)
  | _, _, .cmp .lt x y => two intLeq (two intAdd (term x) (While.intTerm 1)) (term y)
  | _, _, .cmp .eq x y => two intSame (term x) (term y)
  | _, _, .pair (a := a) (b := b) x y => two (I.tri (.prod a b)).con (term x) (term y)
  | _, _, .inl x => .inl (term x)
  | _, _, .inr x => .inr (term x)
  | _, _, .con (d := d) x => .app (I.tri (.data d)).con (term x)
  | _, t, .split (a := a) (b := b) e k =>
    .app (two (I.tri (.prod a b)).elim (I.ty t) (.lam (.lam (term k)))) (term e)
  | _, t, .case e l r => .case (.lam (I.ty t)) (.lam (term l)) (.lam (term r)) (term e)
  | _, t, .open (d := d) e b => .app (two (I.tri (.data d)).elim (I.ty t) (.lam (term b))) (term e)
  | _, _, .ann e _ | _, _, .at e _ => term e
  | _, _, _ => .star

/-- `term` says what `e` does. `K` says which variables can be used. -/
def covers : {g : Lark.Ctx} → {t : Ty} → List Bool → A g t → Bool
  | _, _, _, .litInt _ | _, _, _, .litBool _ | _, _, _, .unit => true
  | _, _, K, .var v => K.getD v.place false
  | _, _, K, .lam b => covers (true :: K) b
  | _, _, K, .app f x => covers K f && covers K x
  | _, _, K, .letE e b => covers K e && covers (true :: K) b
  | _, _, K, .ite c x y => covers K c && covers K x && covers K y
  | _, _, K, .arith _ x y | _, _, K, .cmp _ x y => covers K x && covers K y
  | _, _, K, .pair (a := a) (b := b) x y => I.fits (.prod a b) && covers K x && covers K y
  | _, _, K, .inl (a := a) (b := b) x => I.fits (.sum a b) && covers K x
  | _, _, K, .inr (a := a) (b := b) x => I.fits (.sum a b) && covers K x
  | _, _, K, .con (d := d) x => I.fits (.data d) && covers K x
  | _, _, K, .split (a := a) (b := b) e k =>
    (I.prod.lookup (a, b)).isSome && covers K e && covers (true :: true :: K) k
  | _, _, K, .case e l r => covers K e && covers (true :: K) l && covers (true :: K) r
  | _, _, K, .open (d := d) e b => (I.data.lookup d).isSome && covers K e && covers (true :: K) b
  | _, _, K, .ann e _ | _, _, K, .at e _ => covers K e
  | _, _, _, _ => false

/-- The types of the variables. -/
def ctx : Lark.Ctx → List Bool → Lcore.Ctx
  | [], _ => []
  | t :: g, K => (if K.headD false then I.ty t else .unit) :: ctx g K.tail

end Interp

/-! ## Elements of the types -/

theorem El_int : El int int a b ↔ ∃ z, IsInt a z ∧ IsInt b z := by
  have N : T (.base .nat) (.base .nat) := ⟨_, .base .refl .refl⟩
  constructor
  · intro h
    rw [El_sum N N, El_base] at h
    rcases h with ⟨m, m', r, r', h⟩ | ⟨m, m', r, r', h⟩
    · obtain ⟨n, h, h'⟩ := NatR.iff.1 h
      exact ⟨.ofNat n, ⟨m, r, h⟩, ⟨m', r', h'⟩⟩
    · obtain ⟨n, h, h'⟩ := NatR.iff.1 h
      exact ⟨.negSucc n, ⟨m, r, h⟩, ⟨m', r', h'⟩⟩
  · rintro ⟨z, h, k⟩
    rw [El_sum N N, El_base]
    cases z with
    | ofNat n =>
      obtain ⟨m, r, h⟩ := h
      obtain ⟨m', r', h'⟩ := k
      exact .inl ⟨m, m', r, r', NatR.iff.2 ⟨n, h, h'⟩⟩
    | negSucc n =>
      obtain ⟨m, r, h⟩ := h
      obtain ⟨m', r', h'⟩ := k
      exact .inr ⟨m, m', r, r', NatR.iff.2 ⟨n, h, h'⟩⟩

theorem El_bool : El .bool .bool a b ↔ ∃ v, IsBool a v ∧ IsBool b v := by
  constructor
  · intro h
    rw [El_base] at h
    rcases h with ⟨h, k⟩ | ⟨h, k⟩
    · exact ⟨true, h, k⟩
    · exact ⟨false, h, k⟩
  · rintro ⟨v, h, k⟩
    exact While.El.bit h k

theorem _root_.Proof.Lcore.IsInt.det (h : IsInt t v) (k : IsInt t w) : v = w := by
  cases v <;> cases w <;> obtain ⟨a, r, h⟩ := h <;> obtain ⟨b, r', k⟩ := k <;>
    cases Red.det r r' rfl rfl <;> cases h.det k <;> rfl

theorem _root_.Proof.Lcore.El.ite (ht : El X X t t') (hf : El X X f f') (hb : El .bool .bool b b') :
    El X X (.boolrec P t f b) (.boolrec P' t' f' b') := by
  obtain ⟨v, h, k⟩ := El_bool.1 hb
  refine .red ?_ (red_if h) (red_if k)
  cases v
  · exact hf
  · exact ht

theorem _root_.Proof.Lcore.El.either (hs : El (.sum X Y) (.sum X Y) s s')
    (hl : ∀ {a a'}, El X X a a' → El Z Z (.app l a) (.app l' a'))
    (hr : ∀ {a a'}, El Y Y a a' → El Z Z (.app r a) (.app r' a')) :
    El Z Z (.case P l r s) (.case P' l' r' s') := by
  obtain ⟨hX, hY⟩ := sum_inv hs.ty
  rw [El_sum hX hY] at hs
  rcases hs with ⟨a, a', p, p', h⟩ | ⟨a, a', p, p', h⟩
  · exact .red (hl h) ((p.arg rfl).trans (.one rfl)) ((p'.arg rfl).trans (.one rfl))
  · exact .red (hr h) ((p.arg rfl).trans (.one rfl)) ((p'.arg rfl).trans (.one rfl))

/-- A term or type without variables. -/
def Closed (t : Tm) : Prop := ∀ σ, t.sub σ = t

def closed (t : Tm) : Bool := t.free == 0

theorem closed_sub (h : closed t = true) : Closed t := fun σ =>
  sub_id t σ fun i hi => by simp [closed] at h; omega

theorem Closed.pi (h : Closed X) (k : Closed Y) : Closed (.pi X Y) := fun σ => by
  show Tm.bind _ _ _ = _; rw [h, k]

theorem _root_.Proof.Lcore.El.call (cY : Closed Y) (hf : El (.pi X Y) (.pi X Y) f g) (ha : El X X a a') :
    El Y Y (.app f a) (.app g a') := by
  simpa only [inst, cY _] using hf.app ha

theorem _root_.Proof.Lcore.El.fn (cY : Closed Y) (h : T X X)
    (k : ∀ {a a'}, El X X a a' → El Y Y (.app f a) (.app g a')) : El (.pi X Y) (.pi X Y) f g :=
  Lcore.El.lam h fun a a' e => by simpa only [inst, cY _] using k e

structure Tri.DataOk (s : Tri) (X : Tm) : Prop where
  c₁ : closed s.ty = true
  c₂ : closed s.con = true
  c₃ : closed s.elim = true
  ty : Sem [] s.ty s.ty (U 0)
  con : Sem [] s.con s.con (.pi X s.ty)
  elim : Sem [] s.elim s.elim (.pi (U 0) (.pi (.pi X (.var 1)) (.pi s.ty (.var 2))))
  eq : Inhabited (.pi (U 0) (.pi (.pi X (.var 1)) (.pi X
    (.Id (.var 2) (.app (two s.elim (.var 2) (.var 1)) (.app s.con (.var 0))) (.app (.var 1) (.var 0))))))

structure Tri.PairOk (s : Tri) (X Y : Tm) : Prop where
  c₁ : closed s.ty = true
  c₂ : closed s.con = true
  c₃ : closed s.elim = true
  ty : Sem [] s.ty s.ty (U 0)
  con : Sem [] s.con s.con (.pi X (.pi Y s.ty))
  elim : Sem [] s.elim s.elim (.pi (U 0) (.pi (.pi X (.pi Y (.var 2))) (.pi s.ty (.var 2))))
  eq : Inhabited (.pi (U 0) (.pi (.pi X (.pi Y (.var 2))) (.pi X (.pi Y
    (.Id (.var 3) (.app (two s.elim (.var 3) (.var 2)) (two s.con (.var 1) (.var 0)))
      (two (.var 2) (.var 1) (.var 0)))))))

namespace Interp
variable [Decls] (I : Interp)

structure Good : Prop where
  data : I.data.lookup d = some s → s.DataOk (I.ty (Decls.body d)) ∧ I.fits (Decls.body d) = true
  prod : I.prod.lookup (a, b) = some s → s.PairOk (I.ty a) (I.ty b)

variable {I : Interp} (G : I.Good)
include G

@[simp] theorem Good.sub (t : Ty) (σ : Lcore.Tm.Sub) : (I.ty t).sub σ = I.ty t := by
  induction t generalizing σ with
  | int | float | bool | str | unit => rfl
  | fn a b ha hb | sum a b ha hb => simp [ty, ha, hb]
  | prod a b =>
    simp only [ty]
    cases h : I.prod.lookup (a, b) with
    | none => rfl
    | some s => exact closed_sub (G.prod h).c₁ σ
  | data d =>
    simp only [ty]
    cases h : I.data.lookup d with
    | none => rfl
    | some s => exact closed_sub (G.data h).1.c₁ σ

omit [Decls] G in
theorem sup_0 : Sup .zero .zero .zero := by
  intro σ i j h k
  cases (Computes.zero .refl : Computes .zero 0).det h
  cases (Computes.zero .refl : Computes .zero 0).det k
  exact .zero .refl

theorem Good.isTy (t : Ty) : Sem Γ (I.ty t) (I.ty t) (U 0) := by
  induction t generalizing Γ with
  | int => exact .sum .base .base sup_0
  | float | bool | str | unit => exact .base
  | fn a b ha hb => exact .bind ha hb .lzero sup_0
  | sum a b ha hb => exact .sum ha hb sup_0
  | prod a b =>
    simp only [ty]
    cases h : I.prod.lookup (a, b) with
    | none => exact .base
    | some s => exact fun σ σ' _ => (G.prod h).ty σ σ' trivial
  | data d =>
    simp only [ty]
    cases h : I.data.lookup d with
    | none => exact .base
    | some s => exact fun σ σ' _ => (G.data h).1.ty σ σ' trivial

theorem Good.T (t : Ty) : T (I.ty t) (I.ty t) := by
  simpa only [G.sub, sub] using (G.isTy (Γ := []) t).ty (σ := .var) (σ' := .var) trivial

theorem Good.U (t : Ty) : El (U 0) (U 0) (I.ty t) (I.ty t) := by
  have := (G.isTy (Γ := []) t) .var .var trivial
  rw [G.sub] at this; exact this

theorem Good.look (v : Var g t) {K : List Bool} (h : K.getD v.place false = true)
    (e : Lcore.Env (I.ctx g K) σ σ') : El (I.ty t) (I.ty t) (σ v.place) (σ' v.place) := by
  induction v generalizing K σ σ' with
  | here =>
    cases K with
    | nil => simp [Var.place] at h
    | cons b K =>
      simp only [Var.place, List.getD_cons_zero] at h
      have := e.2
      simp only [h, List.headD_cons, ite_true, G.sub] at this
      exact this
  | there v ih =>
    cases K with
    | nil => simp [Var.place] at h
    | cons b K => exact ih (by simpa [Var.place] using h) e.1

theorem Good.closed (t : Ty) : Closed (I.ty t) := G.sub t

omit [Decls] G in
theorem _root_.Proof.Lark.Tri.DataOk.take {s : Tri} (h : s.DataOk X) (cX : Closed X) (cZ : Closed Z)
    (hZ : El (U 0) (U 0) Z Z) (hk : El (.pi X Z) (.pi X Z) k k') (hm : El s.ty s.ty m m') :
    El Z Z (.app (two s.elim Z k) m) (.app (two s.elim Z k') m') := by
  have e := h.elim .var .var trivial
  simp only [closed_sub h.c₃ _, sub, closed_sub h.c₁ _, cX _] at e
  have e := El.app e (by simpa using hZ)
  simp only [inst, sub, closed_sub h.c₁ _, cX _] at e
  have e := El.app e (by simpa [cZ _] using hk)
  simp only [inst, sub, closed_sub h.c₁ _] at e
  have e := El.app e hm
  simpa [cZ _] using e

omit [Decls] G in
theorem _root_.Proof.Lark.Tri.PairOk.take {s : Tri} (h : s.PairOk X Y) (cX : Closed X) (cY : Closed Y)
    (cZ : Closed Z) (hZ : El (U 0) (U 0) Z Z) (hk : El (.pi X (.pi Y Z)) (.pi X (.pi Y Z)) k k')
    (hm : El s.ty s.ty m m') :
    El Z Z (.app (two s.elim Z k) m) (.app (two s.elim Z k') m') := by
  have e := h.elim .var .var trivial
  simp only [closed_sub h.c₃ _, sub, closed_sub h.c₁ _, cX _, cY _] at e
  have e := El.app e (by simpa using hZ)
  simp only [inst, sub, closed_sub h.c₁ _, cX _, cY _] at e
  have e := El.app e (by simpa [cZ _] using hk)
  simp only [inst, sub, closed_sub h.c₁ _] at e
  have e := El.app e hm
  simpa [cZ _] using e

omit [Decls] G in
theorem _root_.Proof.Lcore.El.op (f : Tm) (g : Int → Int → Int)
    (ok : ∀ {σ : Lcore.Tm.Sub} {x y a b}, IsInt x a → IsInt y b → IsInt (two (f.sub σ) x y) (g a b))
    (hx : El int int x x') (hy : El int int y y') :
    El int int (two (f.sub σ) x y) (two (f.sub σ') x' y') := by
  obtain ⟨m, h, h'⟩ := El_int.1 hx
  obtain ⟨n, k, k'⟩ := El_int.1 hy
  exact El_int.2 ⟨_, ok h k, ok h' k'⟩

omit [Decls] G in
theorem _root_.Proof.Lcore.El.test (f : Tm) (g : Int → Int → Bool)
    (ok : ∀ {σ : Lcore.Tm.Sub} {x y a b}, IsInt x a → IsInt y b → IsBool (two (f.sub σ) x y) (g a b))
    (hx : El int int x x') (hy : El int int y y') :
    El .bool .bool (two (f.sub σ) x y) (two (f.sub σ') x' y') := by
  obtain ⟨m, h, h'⟩ := El_int.1 hx
  obtain ⟨n, k, k'⟩ := El_int.1 hy
  exact El_bool.2 ⟨_, ok h k, ok h' k'⟩

/-- `K` with one more known variable. -/
theorem Good.push (e : Lcore.Env (I.ctx g K) σ σ') (h : El (I.ty a) (I.ty a) x x') :
    Lcore.Env (I.ctx (a :: g) (true :: K)) (cons x σ) (cons x' σ') :=
  ⟨e, by simp only [List.headD_cons, ite_true, G.sub]; exact h⟩

theorem Good.triD (h : (I.data.lookup d).isSome = true) :
    (I.tri (.data d)).DataOk (I.ty (Decls.body d)) ∧ I.ty (.data d) = (I.tri (.data d)).ty ∧
      I.fits (Decls.body d) = true := by
  cases k : I.data.lookup d with
  | none => simp [k] at h
  | some s => simpa [tri, ty, k] using G.data k

theorem Good.triP (h : (I.prod.lookup (a, b)).isSome = true) :
    (I.tri (.prod a b)).PairOk (I.ty a) (I.ty b) ∧ I.ty (.prod a b) = (I.tri (.prod a b)).ty := by
  cases k : I.prod.lookup (a, b) with
  | none => simp [k] at h
  | some s => simpa [tri, ty, k] using G.prod k

theorem Good.con (h : (I.data.lookup d).isSome = true)
    (hx : El (I.ty (Decls.body d)) (I.ty (Decls.body d)) x x') :
    El (I.ty (.data d)) (I.ty (.data d)) (.app (I.tri (.data d)).con x) (.app (I.tri (.data d)).con x') := by
  obtain ⟨D, e, _⟩ := G.triD h
  have c := D.con .var .var trivial
  rw [closed_sub D.c₂, (G.closed _).pi (closed_sub D.c₁)] at c
  rw [e]
  exact c.call (closed_sub D.c₁) hx

theorem Good.pair (h : (I.prod.lookup (a, b)).isSome = true)
    (hx : El (I.ty a) (I.ty a) x x') (hy : El (I.ty b) (I.ty b) y y') :
    El (I.ty (.prod a b)) (I.ty (.prod a b)) (two (I.tri (.prod a b)).con x y)
      (two (I.tri (.prod a b)).con x' y') := by
  obtain ⟨D, e⟩ := G.triP h
  have c := D.con .var .var trivial
  have cb : Closed (.pi (I.ty b) (I.tri (.prod a b)).ty) := .pi (G.closed b) (closed_sub D.c₁)
  rw [closed_sub D.c₂, (G.closed _).pi cb] at c
  rw [e]
  exact (c.call cb hx).call (closed_sub D.c₁) hy

/-- `term e` has the type of `e`. -/
theorem Good.typed (e : A g t) {K : List Bool} (h : I.covers K e = true)
    (E : Lcore.Env (I.ctx g K) σ σ') :
    El (I.ty t) (I.ty t) ((I.term e).sub σ) ((I.term e).sub σ') := by
  induction e generalizing K σ σ' with
  | litInt n => exact El_int.2 ⟨n, While.intTerm_ok σ n, While.intTerm_ok σ' n⟩
  | litBool b =>
    simp only [term, While.bit_sub]
    exact El_bool.2 ⟨b, .refl, .refl⟩
  | unit => simp only [term, ty, Tm.sub]; rw [El_base]; exact ⟨.refl, .refl⟩
  | litFlt | litStr | recfn | prim => simp [covers] at h
  | var v => exact G.look v h E
  | lam b ih =>
    refine .fn (G.closed _) (G.T _) fun k => ?_
    exact .red (ih h (G.push E k)) (red_lam ..) (red_lam ..)
  | app f x hf hx =>
    simp only [covers, Bool.and_eq_true] at h
    exact (hf h.1 E).call (G.closed _) (hx h.2 E)
  | letE e b he hb =>
    simp only [covers, Bool.and_eq_true] at h
    exact .red (hb h.2 (G.push E (he h.1 E))) (red_lam ..) (red_lam ..)
  | ite c x y hc hx hy =>
    simp only [covers, Bool.and_eq_true] at h
    exact .ite (hx h.1.2 E) (hy h.2 E) (hc h.1.1 E)
  | arith o x y hx hy =>
    simp only [covers, Bool.and_eq_true] at h
    cases o with
    | add => exact .op intAdd (· + ·) intAdd_ok (hx h.1 E) (hy h.2 E)
    | sub => exact .op intSub (· - ·) intSub_ok (hx h.1 E) (hy h.2 E)
    | mul => exact .op intMul (· * ·) intMul_ok (hx h.1 E) (hy h.2 E)
    | div => exact .op intDiv Int.tdiv intDiv_ok (hx h.1 E) (hy h.2 E)
  | cmp o x y hx hy =>
    simp only [covers, Bool.and_eq_true] at h
    cases o with
    | le => exact .test intLeq _ intLeq_ok (hx h.1 E) (hy h.2 E)
    | eq => exact .test intSame _ intSame_ok (hx h.1 E) (hy h.2 E)
    | lt =>
      refine .test intLeq _ intLeq_ok (.op intAdd (· + ·) intAdd_ok (hx h.1 E) ?_) (hy h.2 E)
      exact El_int.2 ⟨1, While.intTerm_ok σ 1, While.intTerm_ok σ' 1⟩
  | pair x y hx hy =>
    simp only [covers, fits, Bool.and_eq_true] at h
    have D := (G.triP h.1.1.1.1).1
    simpa only [term, Tm.sub, closed_sub D.c₂ _] using G.pair h.1.1.1.1 (hx h.1.2 E) (hy h.2 E)
  | inl x hx =>
    simp only [covers, Bool.and_eq_true] at h
    exact .inl (hx h.2 E) (G.T _)
  | inr x hx =>
    simp only [covers, Bool.and_eq_true] at h
    exact .inr (G.T _) (hx h.2 E)
  | con x hx =>
    simp only [covers, fits, Bool.and_eq_true] at h
    have D := (G.triD h.1).1
    simpa only [term, Tm.sub, closed_sub D.c₂ _] using G.con h.1 (hx h.2 E)
  | split e b he hb =>
    simp only [covers, Bool.and_eq_true] at h
    obtain ⟨D, k⟩ := G.triP h.1.1
    have := he h.1.2 E
    rw [k] at this
    simp only [term, Tm.sub, closed_sub D.c₃ _, G.sub]
    refine D.take (G.closed _) (G.closed _) (G.closed _) (G.U _) ?_ this
    refine .fn ((G.closed _).pi (G.closed _)) (G.T _) fun ha => .fn (G.closed _) (G.T _) fun hb' => ?_
    exact .red (hb h.2 (G.push (G.push E ha) hb')) (red_lam2 ..) (red_lam2 ..)
  | case e l r he hl hr =>
    simp only [covers, Bool.and_eq_true] at h
    exact .either (he h.1.1 E) (fun k => .red (hl h.1.2 (G.push E k)) (red_lam ..) (red_lam ..))
      (fun k => .red (hr h.2 (G.push E k)) (red_lam ..) (red_lam ..))
  | «open» e b he hb =>
    simp only [covers, Bool.and_eq_true] at h
    obtain ⟨D, k, _⟩ := G.triD h.1.1
    have := he h.1.2 E
    rw [k] at this
    simp only [term, Tm.sub, closed_sub D.c₃ _, G.sub]
    refine D.take (G.closed _) (G.closed _) (G.U _) ?_ this
    refine .fn (G.closed _) (G.T _) fun ha => ?_
    exact .red (hb h.2 (G.push E ha)) (red_lam ..) (red_lam ..)
  | ann e _ he => exact he h E
  | «at» e _ he => exact he h E

end Interp

/-! ## Computing with a list of the calls -/

variable [Decls]

/-- A function and what it is called with. -/
structure Call where
  {a b : Ty}
  f : Expr [] (.fn a b)
  x : Expr [] a

/-- `e` computes to `v` with `n` calls of functions, and all of them are in `L`. -/
inductive Big (L : List Call) : Nat → Expr [] t → Expr [] t → Prop
  | int   : Big L 0 (.litInt n) (.litInt n)
  | flt   : Big L 0 .litFlt .litFlt
  | bool  : Big L 0 (.litBool b) (.litBool b)
  | str   : Big L 0 (.litStr s) (.litStr s)
  | unit  : Big L 0 .unit .unit
  | lam   : Big L 0 (.lam b) (.lam b)
  | recfn : Big L 0 (.recfn b) (.recfn b)
  | beta  : Big L i f (.lam b) → Big L j x y → Big L k (b.inst y) v → ⟨.lam b, y⟩ ∈ L → Big L (i + j + k + 1) (.app f x) v
  | betaRec : Big L i f (.recfn b) → Big L j x y → Big L k (b.inst₂ y (.recfn b)) v → ⟨.recfn b, y⟩ ∈ L →
      Big L (i + j + k + 1) (.app f x) v
  | letE  : Big L i e w → Big L j (b.inst w) v → Big L (i + j) (.letE e b) v
  | iteT  : Big L i c (.litBool true) → Big L j x v → Big L (i + j) (.ite c x y) v
  | iteF  : Big L i c (.litBool false) → Big L j y v → Big L (i + j) (.ite c x y) v
  | arith : Big L i x (.litInt m) → Big L j y (.litInt n) → Big L (i + j) (.arith f x y) (.litInt (f m n))
  | cmp   : Big L i x (.litInt m) → Big L j y (.litInt n) → Big L (i + j) (.cmp f x y) (.litBool (f m n))
  | prim  : Big L i x w → Big L i (.prim p x) (p.eval w)
  | pair  : Big L i x v → Big L j y w → Big L (i + j) (.pair x y) (.pair v w)
  | inl   : Big L i x v → Big L i (.inl x) (.inl v)
  | inr   : Big L i x v → Big L i (.inr x) (.inr v)
  | con   : Big L i x v → Big L i (.con x) (.con v)
  | split : Big L i e (.pair x y) → Big L j (b.inst₂ y x) v → Big L (i + j) (.split e b) v
  | caseL : Big L i e (.inl x) → Big L j (l.inst x) v → Big L (i + j) (.case e l r) v
  | caseR : Big L i e (.inr x) → Big L j (r.inst x) v → Big L (i + j) (.case e l r) v
  | «open» : Big L i e (.con x) → Big L j (b.inst x) v → Big L (i + j) (.open e b) v

namespace Big

theorem val {v : Expr [] t} (h : IsVal v) : Big L 0 v v := by
  induction h with
  | pair _ _ hx hy => exact .pair hx hy
  | inl _ h => exact .inl h
  | inr _ h => exact .inr h
  | con _ h => exact .con h
  | _ => constructor

theorem isVal {e v : Expr [] t} (h : Big L n e v) : IsVal v := by
  induction h with
  | pair _ _ hx hy => exact .pair hx hy
  | inl _ h => exact .inl h
  | inr _ h => exact .inr h
  | con _ h => exact .con h
  | prim => exact Prim.eval_isVal ..
  | _ => first | assumption | constructor

theorem of_val {v w : Expr [] t} (hv : IsVal v) (h : Big L n v w) : n = 0 ∧ w = v := by
  induction hv generalizing n with
  | pair _ _ hx hy =>
    cases h with
    | pair h k => obtain ⟨rfl, rfl⟩ := hx h; obtain ⟨rfl, rfl⟩ := hy k; exact ⟨rfl, rfl⟩
  | inl _ ih => cases h with | inl h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | inr _ ih => cases h with | inr h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | con _ ih => cases h with | con h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | _ => cases h; exact ⟨rfl, rfl⟩

theorem mono {M : List Call} {e v : Expr [] t} (h : Big L n e v) (k : L ⊆ M) : Big M n e v := by
  induction h with
  | beta _ _ _ m a b c => exact .beta a b c (k m)
  | betaRec _ _ _ m a b c => exact .betaRec a b c (k m)
  | iteT _ _ a b => exact .iteT a b
  | iteF _ _ a b => exact .iteF a b
  | caseL _ _ a b => exact .caseL a b
  | caseR _ _ a b => exact .caseR a b
  | _ => constructor <;> assumption

theorem called {v : Expr [] (.fn a b)} (hv : IsVal v) (hx : IsVal x) (h : Big L n (.app v x) w) :
    ⟨v, x⟩ ∈ L := by
  cases h with
  | beta p q _ m => cases (of_val hv p).2; cases (of_val hx q).2; exact m
  | betaRec p q _ m => cases (of_val hv p).2; cases (of_val hx q).2; exact m

theorem before {e e' v : Expr [] t} (s : Step e e') (h : Big L n e' v) : ∃ M : List Call, L ⊆ M ∧ ∃ m, Big M m e v := by
  induction s generalizing n with
  | beta hx => exact ⟨_ :: _, List.subset_cons_self .., _,
      .beta .lam (.val hx) (h.mono (List.subset_cons_self ..)) List.mem_cons_self⟩
  | betaRec hx => exact ⟨_ :: _, List.subset_cons_self .., _,
      .betaRec .recfn (.val hx) (h.mono (List.subset_cons_self ..)) List.mem_cons_self⟩
  | iteT => exact ⟨_, fun _ h => h, _, .iteT .bool h⟩
  | iteF => exact ⟨_, fun _ h => h, _, .iteF .bool h⟩
  | letV hx => exact ⟨_, fun _ h => h, _, .letE (.val hx) h⟩
  | arithV => cases h; exact ⟨_, fun _ h => h, _, .arith .int .int⟩
  | cmpV => cases h; exact ⟨_, fun _ h => h, _, .cmp .int .int⟩
  | primV hx =>
    obtain ⟨rfl, rfl⟩ := of_val (Prim.eval_isVal ..) h
    exact ⟨_, fun _ h => h, _, .prim (.val hx)⟩
  | splitV hx hy => exact ⟨_, fun _ h => h, _, .split (.pair (.val hx) (.val hy)) h⟩
  | caseL hx => exact ⟨_, fun _ h => h, _, .caseL (.inl (.val hx)) h⟩
  | caseR hx => exact ⟨_, fun _ h => h, _, .caseR (.inr (.val hx)) h⟩
  | openV hx => exact ⟨_, fun _ h => h, _, .open (.con (.val hx)) h⟩
  | app₁ _ ih | app₂ _ _ ih =>
    cases h with
    | beta a b c m =>
      first
      | obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .beta a (b.mono s) (c.mono s) (s m)⟩
      | obtain ⟨_, s, _, b⟩ := ih b; exact ⟨_, s, _, .beta (a.mono s) b (c.mono s) (s m)⟩
    | betaRec a b c m =>
      first
      | obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .betaRec a (b.mono s) (c.mono s) (s m)⟩
      | obtain ⟨_, s, _, b⟩ := ih b; exact ⟨_, s, _, .betaRec (a.mono s) b (c.mono s) (s m)⟩
  | ite _ ih =>
    cases h with
    | iteT a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .iteT a (b.mono s)⟩
    | iteF a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .iteF a (b.mono s)⟩
  | letE _ ih => cases h with | letE a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .letE a (b.mono s)⟩
  | arith₁ _ ih => cases h with | arith a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .arith a (b.mono s)⟩
  | arith₂ _ _ ih => cases h with | arith a b => obtain ⟨_, s, _, b⟩ := ih b; exact ⟨_, s, _, .arith (a.mono s) b⟩
  | cmp₁ _ ih => cases h with | cmp a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .cmp a (b.mono s)⟩
  | cmp₂ _ _ ih => cases h with | cmp a b => obtain ⟨_, s, _, b⟩ := ih b; exact ⟨_, s, _, .cmp (a.mono s) b⟩
  | prim _ ih => cases h with | prim a => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .prim a⟩
  | pair₁ _ ih => cases h with | pair a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .pair a (b.mono s)⟩
  | pair₂ _ _ ih => cases h with | pair a b => obtain ⟨_, s, _, b⟩ := ih b; exact ⟨_, s, _, .pair (a.mono s) b⟩
  | inl _ ih => cases h with | inl a => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .inl a⟩
  | inr _ ih => cases h with | inr a => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .inr a⟩
  | con _ ih => cases h with | con a => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .con a⟩
  | split _ ih => cases h with | split a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .split a (b.mono s)⟩
  | case _ ih =>
    cases h with
    | caseL a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .caseL a (b.mono s)⟩
    | caseR a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .caseR a (b.mono s)⟩
  | «open» _ ih => cases h with | «open» a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .open a (b.mono s)⟩

theorem of_ev {e v : Expr [] t} (h : Ev e v) : ∃ (L : List Call) (n : Nat), Big L n e v := by
  obtain ⟨hv, k, s⟩ := h
  induction s with
  | refl => exact ⟨[], _, .val hv⟩
  | cons s _ ih => obtain ⟨_, _, b⟩ := ih hv; obtain ⟨M, _, m, b⟩ := before s b; exact ⟨M, m, b⟩

theorem det {M : List Call} {e v w : Expr [] t} (h : Big L n e v) (k : Big M m e w) : v = w := by
  induction h generalizing m with
  | beta _ _ _ _ ha hb hc =>
    cases k with
    | beta a b c => cases ha a; cases hb b; exact hc c
    | betaRec a b c => cases ha a
  | betaRec _ _ _ _ ha hb hc =>
    cases k with
    | beta a b c => cases ha a
    | betaRec a b c => cases ha a; cases hb b; exact hc c
  | letE _ _ ha hb => cases k with | letE a b => cases ha a; exact hb b
  | iteT _ _ ha hb => cases k with
    | iteT a b => exact hb b
    | iteF a b => cases ha a
  | iteF _ _ ha hb => cases k with
    | iteT a b => cases ha a
    | iteF a b => exact hb b
  | arith _ _ ha hb => cases k with | arith a b => cases ha a; cases hb b; rfl
  | cmp _ _ ha hb => cases k with | cmp a b => cases ha a; cases hb b; rfl
  | prim _ ha => cases k with | prim a => cases ha a; rfl
  | pair _ _ ha hb => cases k with | pair a b => cases ha a; cases hb b; rfl
  | inl _ ha => cases k with | inl a => cases ha a; rfl
  | inr _ ha => cases k with | inr a => cases ha a; rfl
  | con _ ha => cases k with | con a => cases ha a; rfl
  | split _ _ ha hb => cases k with | split a b => cases ha a; exact hb b
  | caseL _ _ ha hb => cases k with
    | caseL a b => cases ha a; exact hb b
    | caseR a b => cases ha a
  | caseR _ _ ha hb => cases k with
    | caseL a b => cases ha a
    | caseR a b => cases ha a; exact hb b
  | «open» _ _ ha hb => cases k with | «open» a b => cases ha a; exact hb b
  | _ => cases k; rfl

end Big

/-! ## Values in lcore -/

omit [Decls] in
theorem inhabited_var {t : Tm} (h : While.Inhabited t) : While.Inhabited (t.sub .var) := by
  rwa [sub_id t .var fun _ _ => rfl]

omit [Decls] in
theorem Tri.DataOk.beta {s : Tri} (h : s.DataOk X) (cX : Closed X) (cZ : Closed Z)
    (hZ : El (U 0) (U 0) Z Z) (hk : El (.pi X Z) (.pi X Z) k k) (hx : El X X x x) :
    El Z Z (.app (two s.elim Z k) (.app s.con x)) (.app k x) := by
  have e := inhabited_var h.eq
  have e := e.app hZ
  have e := e.app (a := k) (by simpa [cZ _, cX _] using hk)
  obtain ⟨_, e⟩ := e.app (a := x) (by simpa [cX _] using hx)
  simpa [closed_sub h.c₂ _, closed_sub h.c₃ _] using e.id_inv.1

omit [Decls] in
theorem Tri.PairOk.beta {s : Tri} (h : s.PairOk X Y) (cX : Closed X) (cY : Closed Y) (cZ : Closed Z)
    (hZ : El (U 0) (U 0) Z Z) (hk : El (.pi X (.pi Y Z)) (.pi X (.pi Y Z)) k k)
    (hx : El X X x x) (hy : El Y Y y y) :
    El Z Z (.app (two s.elim Z k) (two s.con x y)) (two k x y) := by
  have e := inhabited_var h.eq
  have e := e.app hZ
  have e := e.app (a := k) (by simpa [cZ _, cX _, cY _] using hk)
  have e := e.app (a := x) (by simpa [cX _] using hx)
  obtain ⟨_, e⟩ := e.app (a := y) (by simpa [cY _] using hy)
  have := e.id_inv.1
  simp [closed_sub h.c₂ _, closed_sub h.c₃ _] at this
  exact this

omit [Decls] in
theorem _root_.Proof.While.IsInt.lit (n : Int) : IsInt (While.intTerm n) n := by
  have := While.intTerm_ok .var n; rwa [sub_id _ .var fun _ _ => rfl] at this

namespace Interp
variable (I : Interp)

/-- A value in lcore, if its type has a counterpart. -/
def rep : {g : Lark.Ctx} → {t : Ty} → Expr g t → Tm
  | _, _, .litInt n => While.intTerm n
  | _, _, .litBool b => bit b
  | _, _, .pair (a := a) (b := b) x y => two (I.tri (.prod a b)).con (rep x) (rep y)
  | _, _, .inl x => .inl (rep x)
  | _, _, .inr x => .inr (rep x)
  | _, _, .con (d := d) x => .app (I.tri (.data d)).con (rep x)
  | _, _, _ => .star

/-- `u` does what the value `v` does, for `n` calls. Only the calls in `L` count. -/
def V (L : List Call) : (t : Ty) → Nat → Expr [] t → Tm → Prop
  | .fn a b, n, v, u => El (I.ty (.fn a b)) (I.ty (.fn a b)) u u ∧
      ∀ k ≤ n, ∀ x a', IsVal x → V L a k x a' → ∀ c ≤ k, ∀ w, Big L c (.app v x) w → V L b (k - c) w (.app u a')
  | t, _, v, u => I.fits t = true ∧ El (I.ty t) (I.ty t) u (I.rep v)

variable {I} (G : I.Good)

theorem V_fits (h : I.fits t = true) : I.V L t n v u ↔ El (I.ty t) (I.ty t) u (I.rep v) := by
  cases t <;> simp_all [V, fits]

theorem V.fits (h : I.V L t n v u) (k : ∀ a b, t ≠ .fn a b) :
    I.fits t = true ∧ El (I.ty t) (I.ty t) u (I.rep v) := by
  cases t <;> first | exact h | exact absurd rfl (k _ _)

theorem V.self (h : I.V L t n v u) : El (I.ty t) (I.ty t) u u := by
  cases t with
  | fn => exact h.1
  | _ => exact h.2.left

theorem V.mono (h : I.V L t n v u) (k : m ≤ n) : I.V L t m v u := by
  cases t with
  | fn => exact ⟨h.1, fun i hi => h.2 i (Nat.le_trans hi k)⟩
  | _ => exact h

include G in
theorem Good.move (h : I.V L t n v u) (k : El (I.ty t) (I.ty t) u u') : I.V L t n v u' := by
  induction t generalizing n u u' with
  | fn a b _ hb =>
    exact ⟨k.right, fun i hi x a' hx ha c hc w hw =>
      hb (h.2 i hi x a' hx ha c hc w hw) (k.call (G.closed b) ha.self)⟩
  | _ => exact ⟨h.1, k.back.then h.2⟩

include G in
theorem Good.rep_ok {v : Expr [] t} (hv : IsVal v) (h : I.fits t = true) :
    El (I.ty t) (I.ty t) (I.rep v) (I.rep v) := by
  induction hv with
  | int => exact While.El.intTerm _
  | bool => exact El_bool.2 ⟨_, .refl, .refl⟩
  | unit => simp only [rep, ty]; rw [El_base]; exact ⟨.refl, .refl⟩
  | flt | str | lam | recfn => simp [fits] at h
  | pair _ _ hx hy =>
    simp only [fits, Bool.and_eq_true] at h
    exact G.pair h.1.1 (hx h.1.2) (hy h.2)
  | inl _ hx => simp only [fits, Bool.and_eq_true] at h; exact .inl (hx h.1) (G.T _)
  | inr _ hx => simp only [fits, Bool.and_eq_true] at h; exact .inr (G.T _) (hx h.2)
  | con _ hx => exact G.con h (hx (G.triD h).2.2)

include G in
theorem Good.con_inj (h : (I.data.lookup d).isSome = true)
    (hx : El (I.ty (Decls.body d)) (I.ty (Decls.body d)) x x)
    (hy : El (I.ty (Decls.body d)) (I.ty (Decls.body d)) y y)
    (k : El (I.ty (.data d)) (I.ty (.data d)) (.app (I.tri (.data d)).con x) (.app (I.tri (.data d)).con y)) :
    El (I.ty (Decls.body d)) (I.ty (Decls.body d)) x y := by
  obtain ⟨D, e, _⟩ := G.triD h
  have hk : El (.pi (I.ty (Decls.body d)) (I.ty (Decls.body d))) (.pi (I.ty (Decls.body d))
      (I.ty (Decls.body d))) ((Tm.lam (.var 0)).sub .var) ((Tm.lam (.var 0)).sub .var) :=
    .fn (G.closed _) (G.T _) fun k => .red k (red_lam ..) (red_lam ..)
  rw [e] at k
  have := ((D.beta (G.closed _) (G.closed _) (G.U _) hk hx).back.then
    (D.take (G.closed _) (G.closed _) (G.U _) hk k)).then
    (D.beta (G.closed _) (G.closed _) (G.U _) hk hy)
  exact (this.unredl (red_lam ..)).back.unredl (red_lam ..) |>.back

include G in
theorem Good.pair_inj (h : (I.prod.lookup (a, b)).isSome = true)
    (hx : El (I.ty a) (I.ty a) x x) (hy : El (I.ty b) (I.ty b) y y)
    (hx' : El (I.ty a) (I.ty a) x' x') (hy' : El (I.ty b) (I.ty b) y' y')
    (k : El (I.ty (.prod a b)) (I.ty (.prod a b)) (two (I.tri (.prod a b)).con x y)
      (two (I.tri (.prod a b)).con x' y')) :
    El (I.ty a) (I.ty a) x x' ∧ El (I.ty b) (I.ty b) y y' := by
  obtain ⟨D, e⟩ := G.triP h
  rw [e] at k
  constructor
  · have hk : El (.pi (I.ty a) (.pi (I.ty b) (I.ty a))) (.pi (I.ty a) (.pi (I.ty b) (I.ty a)))
        ((Tm.lam (.lam (.var 1))).sub .var) ((Tm.lam (.lam (.var 1))).sub .var) :=
      .fn ((G.closed _).pi (G.closed _)) (G.T _) fun k => .fn (G.closed _) (G.T _) fun _ =>
        .red k (red_lam2 ..) (red_lam2 ..)
    have := ((D.beta (G.closed _) (G.closed _) (G.closed _) (G.U _) hk hx hy).back.then
      (D.take (G.closed _) (G.closed _) (G.closed _) (G.U _) hk k)).then
      (D.beta (G.closed _) (G.closed _) (G.closed _) (G.U _) hk hx' hy')
    exact (this.unredl (red_lam2 ..)).back.unredl (red_lam2 ..) |>.back
  · have hk : El (.pi (I.ty a) (.pi (I.ty b) (I.ty b))) (.pi (I.ty a) (.pi (I.ty b) (I.ty b)))
        ((Tm.lam (.lam (.var 0))).sub .var) ((Tm.lam (.lam (.var 0))).sub .var) :=
      .fn ((G.closed _).pi (G.closed _)) (G.T _) fun _ => .fn (G.closed _) (G.T _) fun k =>
        .red k (red_lam2 ..) (red_lam2 ..)
    have := ((D.beta (G.closed _) (G.closed _) (G.closed _) (G.U _) hk hx hy).back.then
      (D.take (G.closed _) (G.closed _) (G.closed _) (G.U _) hk k)).then
      (D.beta (G.closed _) (G.closed _) (G.closed _) (G.U _) hk hx' hy')
    exact (this.unredl (red_lam2 ..)).back.unredl (red_lam2 ..) |>.back

include G in
/-- Different values are different in lcore too. -/
theorem Good.rep_inj {v w : Expr [] t} (hv : IsVal v) (hw : IsVal w) (h : I.fits t = true)
    (k : El (I.ty t) (I.ty t) (I.rep v) (I.rep w)) : v = w := by
  induction hv with
  | int =>
    cases hw
    obtain ⟨z, h, h'⟩ := El_int.1 k
    have o := fun n => While.intTerm_ok .var n
    simp only [fun n => sub_id (While.intTerm n) .var fun _ _ => rfl] at o
    cases (o _).det h; cases (o _).det h'; rfl
  | bool =>
    cases hw
    obtain ⟨z, h, h'⟩ := El_bool.1 k
    cases IsBool.det .refl h; cases IsBool.det .refl h'; rfl
  | unit => cases hw; rfl
  | flt | str | lam | recfn => simp [fits] at h
  | pair a b hx hy =>
    cases hw with
    | pair a' b' =>
      simp only [fits, Bool.and_eq_true] at h
      obtain ⟨p, q⟩ := G.pair_inj h.1.1 (G.rep_ok a h.1.2) (G.rep_ok b h.2) (G.rep_ok a' h.1.2)
        (G.rep_ok b' h.2) k
      cases hx a' h.1.2 p; cases hy b' h.2 q; rfl
  | inl a hx =>
    simp only [fits, Bool.and_eq_true] at h
    simp only [ty] at k
    rw [El_sum (G.T _) (G.T _)] at k
    cases hw with
    | inl a' =>
      rcases k with ⟨_, _, r, r', k⟩ | ⟨_, _, r, r', k⟩
      · cases Red.det r .refl rfl rfl; cases Red.det r' .refl rfl rfl
        cases hx a' h.1 k; rfl
      · cases Red.det r .refl rfl rfl
    | inr a' =>
      rcases k with ⟨_, _, r, r', k⟩ | ⟨_, _, r, r', k⟩
      · cases Red.det r' .refl rfl rfl
      · cases Red.det r .refl rfl rfl
  | inr a hx =>
    simp only [fits, Bool.and_eq_true] at h
    simp only [ty] at k
    rw [El_sum (G.T _) (G.T _)] at k
    cases hw with
    | inr a' =>
      rcases k with ⟨_, _, r, r', k⟩ | ⟨_, _, r, r', k⟩
      · cases Red.det r .refl rfl rfl
      · cases Red.det r .refl rfl rfl; cases Red.det r' .refl rfl rfl
        cases hx a' h.2 k; rfl
    | inl a' =>
      rcases k with ⟨_, _, r, r', k⟩ | ⟨_, _, r, r', k⟩
      · cases Red.det r .refl rfl rfl
      · cases Red.det r' .refl rfl rfl
  | con a hx =>
    cases hw with
    | con a' =>
      have f := (G.triD h).2.2
      cases hx a' f (G.con_inj h (G.rep_ok a f) (G.rep_ok a' f) k); rfl

/-! ## An expression and its term do the same -/

/-- The known variables have values, and `σ` gives their terms. -/
def Holds (I : Interp) (L : List Call) (n : Nat) (g : Lark.Ctx) (K : List Bool) (γ : Subst g []) (σ : Lcore.Tm.Sub) :
    Prop :=
  ∀ t (v : Var g t), K.getD v.place false = true → IsVal (γ t v) ∧ I.V L t n (γ t v) (σ v.place)

theorem Holds.mono (h : Holds I L n g K γ σ) (k : m ≤ n) : Holds I L m g K γ σ :=
  fun t v hv => ⟨(h t v hv).1, (h t v hv).2.mono k⟩

theorem Holds.push {x : Expr [] a} (h : Holds I L n g K γ σ) (hx : IsVal x) (k : I.V L a n x u) :
    Holds I L n (a :: g) (true :: K) (γ.cons x) (cons u σ) := by
  intro t v hv
  cases v with
  | here => exact ⟨hx, k⟩
  | there v => exact h t v (by simpa [Var.place] using hv)

theorem Holds.skip {x : Expr [] a} (h : Holds I L n g K γ σ) :
    Holds I L n (a :: g) (false :: K) (γ.cons x) (cons u σ) := by
  intro t v hv
  cases v with
  | here => simp [Var.place] at hv
  | there v => exact h t v (by simpa [Var.place] using hv)

include G in
theorem Good.V_rep {v : Expr [] t} (hv : IsVal v) (h : I.fits t = true) : I.V L t n v (I.rep v) :=
  (V_fits h).2 (G.rep_ok hv h)

/-- A call of a function, once the body is understood. -/
theorem Good.call (hf : I.V L (.fn a b) (n - i) f u) (hx : I.V L a (n - j) x u') (hv : IsVal x)
    (h : Big L (k + 1) (.app f x) w) (l : i + j + k + 1 ≤ n) :
    I.V L b (n - (i + j + k + 1)) w (.app u u') := by
  have := hf.2 (n - (i + j)) (by omega) x u' hv (hx.mono (by omega)) (k + 1) (by omega) w h
  rwa [show n - (i + j) - (k + 1) = n - (i + j + k + 1) by omega] at this

include G in
theorem Good.says (e : A g t) {K : List Bool} {γ : Subst g []} (h : I.covers K e = true)
    (E : Lcore.Env (I.ctx g K) σ σ) (H : Holds I L n g K γ σ) (B : Big L c (e.erase.subst γ) w)
    (l : c ≤ n) : I.V L t (n - c) w ((I.term e).sub σ) := by
  induction e generalizing K σ n c with
  | litInt z =>
    cases B
    exact ⟨rfl, El_int.2 ⟨z, While.intTerm_ok σ z, by
      have := While.intTerm_ok .var z; rwa [sub_id _ .var fun _ _ => rfl] at this⟩⟩
  | litBool b =>
    cases B
    exact ⟨rfl, El_bool.2 ⟨b, by simp only [term, While.bit_sub]; exact .refl, .refl⟩⟩
  | unit => cases B; exact ⟨rfl, by simp only [ty]; rw [El_base]; exact ⟨.refl, .refl⟩⟩
  | litFlt | litStr | recfn | prim => simp [covers] at h
  | var v =>
    obtain ⟨hv, k⟩ := H _ v h
    obtain ⟨rfl, rfl⟩ := Big.of_val hv B
    exact k
  | lam b ih =>
    have T := G.typed (.lam b) h E
    cases B
    refine ⟨T, fun k hk x a' hx ha c hc w hw => ?_⟩
    cases hw with
    | beta p q r _ =>
      cases p
      obtain ⟨rfl, rfl⟩ := Big.of_val hx q
      rw [subst_inst] at r
      have := ih (n := k) h (G.push E ha.self) ((H.mono (by omega)).push hx ha) r (by omega)
      exact G.move (this.mono (by omega)) (this.self.unredl .refl |>.redr (red_lam ..))
    | betaRec p => cases p
  | app f x hf hx =>
    simp only [covers, Bool.and_eq_true] at h
    cases B with
    | beta p q r m =>
      exact call (hf h.1 E H p (by omega)) (hx h.2 E H q (by omega)) q.isVal
        (by simpa using Big.beta .lam (.val q.isVal) r m) l
    | betaRec p q r m =>
      exact call (hf h.1 E H p (by omega)) (hx h.2 E H q (by omega)) q.isVal
        (by simpa using Big.betaRec .recfn (.val q.isVal) r m) l
  | letE e b he hb =>
    simp only [covers, Bool.and_eq_true] at h
    cases B with
    | letE p q =>
      rw [subst_inst] at q
      have k := he h.1 E H p (by omega)
      have := hb h.2 (G.push E k.self) ((H.mono (Nat.sub_le ..)).push p.isVal k) q (by omega)
      rw [Nat.sub_sub] at this
      exact G.move this (this.self.redr (red_lam ..))
  | ite c x y hc hx hy =>
    simp only [covers, Bool.and_eq_true] at h
    cases B with
    | iteT p q =>
      obtain ⟨v, r, r'⟩ := El_bool.1 (hc h.1.1 E H p (by omega)).2
      cases IsBool.det (v := true) .refl r'
      have := (hx h.1.2 E H q (by omega))
      exact G.move (this.mono (by omega)) (this.self.redr (red_if r))
    | iteF p q =>
      obtain ⟨v, r, r'⟩ := El_bool.1 (hc h.1.1 E H p (by omega)).2
      cases IsBool.det (v := false) .refl r'
      have := (hy h.2 E H q (by omega))
      exact G.move (this.mono (by omega)) (this.self.redr (red_if r))
  | arith o x y hx hy =>
    simp only [covers, Bool.and_eq_true] at h
    cases B with
    | arith p q =>
      obtain ⟨z, r, r'⟩ := El_int.1 (hx h.1 E H p (by omega)).2
      obtain ⟨z', s, s'⟩ := El_int.1 (hy h.2 E H q (by omega)).2
      cases (While.IsInt.lit _).det r'
      cases (While.IsInt.lit _).det s'
      refine ⟨rfl, El_int.2 ⟨_, ?_, While.IsInt.lit _⟩⟩
      cases o with
      | add => exact intAdd_ok r s
      | sub => exact intSub_ok r s
      | mul => exact intMul_ok r s
      | div => exact intDiv_ok r s
  | cmp o x y hx hy =>
    simp only [covers, Bool.and_eq_true] at h
    cases B with
    | cmp p q =>
      obtain ⟨z, r, r'⟩ := El_int.1 (hx h.1 E H p (by omega)).2
      obtain ⟨z', s, s'⟩ := El_int.1 (hy h.2 E H q (by omega)).2
      cases (While.IsInt.lit _).det r'
      cases (While.IsInt.lit _).det s'
      refine ⟨rfl, El_bool.2 ⟨_, ?_, .refl⟩⟩
      cases o with
      | le => exact intLeq_ok r s
      | eq => exact intSame_ok r s
      | lt => exact intLeq_ok (intAdd_ok r (While.intTerm_ok σ 1)) s
  | pair x y hx hy =>
    simp only [covers, Bool.and_eq_true] at h
    have f := h.1.1
    simp only [fits, Bool.and_eq_true] at f
    have D := (G.triP f.1.1).1
    cases B with
    | pair p q =>
      refine (V_fits h.1.1).2 ?_
      simpa only [term, rep, Tm.sub, closed_sub D.c₂ _] using G.pair f.1.1
        ((V_fits f.1.2).1 (hx h.1.2 E H p (by omega))) ((V_fits f.2).1 (hy h.2 E H q (by omega)))
  | inl x hx =>
    simp only [covers, Bool.and_eq_true] at h
    have f := h.1
    simp only [fits, Bool.and_eq_true] at f
    cases B with
    | inl p => exact (V_fits h.1).2 (.inl ((V_fits f.1).1 (hx h.2 E H p l)) (G.T _))
  | inr x hx =>
    simp only [covers, Bool.and_eq_true] at h
    have f := h.1
    simp only [fits, Bool.and_eq_true] at f
    cases B with
    | inr p => exact (V_fits h.1).2 (.inr (G.T _) ((V_fits f.2).1 (hx h.2 E H p l)))
  | con x hx =>
    simp only [covers, Bool.and_eq_true] at h
    obtain ⟨D, _, f⟩ := G.triD h.1
    cases B with
    | con p =>
      refine (V_fits h.1).2 ?_
      simpa only [term, rep, Tm.sub, closed_sub D.c₂ _] using G.con h.1 ((V_fits f).1 (hx h.2 E H p l))
  | split e b he hb =>
    simp only [covers, Bool.and_eq_true] at h
    obtain ⟨D, k⟩ := G.triP h.1.1
    cases B with
    | split p q =>
      rename_i i _ _ _
      obtain ⟨f, m⟩ := he h.1.2 E H p (by omega)
      cases p.isVal with
      | pair vx vy =>
      simp only [fits, Bool.and_eq_true] at f
      have rx := G.rep_ok vx f.1.2
      have ry := G.rep_ok vy f.2
      rw [subst_inst₂] at q
      have := hb h.2 (G.push (G.push E rx) ry) (((H.mono (Nat.sub_le _ i)).push vx
        (G.V_rep vx f.1.2)).push vy (G.V_rep vy f.2)) q (by omega)
      rw [Nat.sub_sub] at this
      refine G.move this (.back ?_)
      rw [k] at m
      have hk : El (.pi (I.ty _) (.pi (I.ty _) (I.ty _))) (.pi (I.ty _) (.pi (I.ty _) (I.ty _)))
          ((Tm.lam (.lam (I.term b))).sub σ) ((Tm.lam (.lam (I.term b))).sub σ) :=
        .fn ((G.closed _).pi (G.closed _)) (G.T _) fun ha => .fn (G.closed _) (G.T _) fun hb' =>
          .red (G.typed b h.2 (G.push (G.push E ha) hb')) (red_lam2 ..) (red_lam2 ..)
      have := (D.take (G.closed _) (G.closed _) (G.closed _) (G.U _) hk m).then
        (D.beta (G.closed _) (G.closed _) (G.closed _) (G.U _) hk rx ry)
      simp only [term, Tm.sub, closed_sub D.c₃ _, G.sub]
      exact (this.back.unredl (red_lam2 ..)).back
  | case e x y he hx hy =>
    simp only [covers, Bool.and_eq_true] at h
    cases B with
    | caseL p q =>
      rename_i i _ _
      obtain ⟨f, m⟩ := he h.1.1 E H p (by omega)
      cases p.isVal with
      | inl vx =>
      simp only [fits, Bool.and_eq_true] at f
      simp only [ty] at m
      rw [El_sum (G.T _) (G.T _)] at m
      rcases m with ⟨_, _, r, r', m⟩ | ⟨_, _, r, r', m⟩ <;> cases Red.det r' .refl rfl rfl
      rw [subst_inst] at q
      have := hx h.1.2 (G.push E m.left) ((H.mono (Nat.sub_le _ i)).push vx
        ((V_fits f.1).2 m)) q (by omega)
      rw [Nat.sub_sub] at this
      exact G.move this (this.self.redr (((r.arg rfl).trans (.one rfl)).trans (red_lam ..)))
    | caseR p q =>
      rename_i i _ _
      obtain ⟨f, m⟩ := he h.1.1 E H p (by omega)
      cases p.isVal with
      | inr vx =>
      simp only [fits, Bool.and_eq_true] at f
      simp only [ty] at m
      rw [El_sum (G.T _) (G.T _)] at m
      rcases m with ⟨_, _, r, r', m⟩ | ⟨_, _, r, r', m⟩ <;> cases Red.det r' .refl rfl rfl
      rw [subst_inst] at q
      have := hy h.2 (G.push E m.left) ((H.mono (Nat.sub_le _ i)).push vx
        ((V_fits f.2).2 m)) q (by omega)
      rw [Nat.sub_sub] at this
      exact G.move this (this.self.redr (((r.arg rfl).trans (.one rfl)).trans (red_lam ..)))
  | «open» e b he hb =>
    simp only [covers, Bool.and_eq_true] at h
    obtain ⟨D, k, f⟩ := G.triD h.1.1
    cases B with
    | «open» p q =>
      rename_i i _ _
      have m := (he h.1.2 E H p (by omega)).2
      cases p.isVal with
      | con vx =>
      have rx := G.rep_ok vx f
      rw [subst_inst] at q
      have := hb h.2 (G.push E rx) ((H.mono (Nat.sub_le _ i)).push vx (G.V_rep vx f)) q (by omega)
      rw [Nat.sub_sub] at this
      refine G.move this (.back ?_)
      rw [k] at m
      have hk : El (.pi (I.ty _) (I.ty _)) (.pi (I.ty _) (I.ty _))
          ((Tm.lam (I.term b)).sub σ) ((Tm.lam (I.term b)).sub σ) :=
        .fn (G.closed _) (G.T _) fun ha =>
          .red (G.typed b h.2 (G.push E ha)) (red_lam ..) (red_lam ..)
      have := (D.take (G.closed _) (G.closed _) (G.U _) hk m).then
        (D.beta (G.closed _) (G.closed _) (G.U _) hk rx)
      simp only [term, Tm.sub, closed_sub D.c₃ _, G.sub]
      exact (this.back.unredl (red_lam ..)).back
  | ann e _ he => exact he h E H B l
  | «at» e _ he => exact he h E H B l

/-! ## Questions -/

include G in
theorem Good.call_ty (h : El (I.ty (.fn a b)) (I.ty (.fn a b)) u u') (k : El (I.ty a) (I.ty a) x x') :
    El (I.ty b) (I.ty b) (.app u x) (.app u' x') := h.call (G.closed b) k

variable (I) in
/-- The type that says that `l` and `r` are equal for all arguments. -/
def quest : Ty → Tm → Tm → Tm
  | .fn a b, l, r => .pi (I.ty a) (quest b (.app l.wk (.var 0)) (.app r.wk (.var 0)))
  | t,       l, r => .Id (I.ty t) l r

include G in
theorem Good.quest_ok {t : Ty} {l r : Tm} (hl : El (I.ty t) (I.ty t) (Tm.sub σ l) (Tm.sub σ l))
    (hr : El (I.ty t) (I.ty t) (Tm.sub σ r) (Tm.sub σ r))
    (h : While.Inhabited ((I.quest t l r).sub σ)) :
    El (I.ty t) (I.ty t) (Tm.sub σ l) (Tm.sub σ r) := by
  induction t generalizing l r σ with
  | fn a b _ ih =>
    refine .fn (G.closed b) (G.T a) fun {x x'} k => ?_
    have q := While.Inhabited.app h (a := x') (by simpa only [G.sub] using k.right)
    have e : ∀ u : Tm, Tm.sub (cons x' σ) (.app u.wk (.var 0)) = .app (Tm.sub σ u) x' := by
      intro u; simp [wk]
    have := ih (σ := cons x' σ) (l := .app l.wk (.var 0)) (r := .app r.wk (.var 0))
      (by rw [e]; exact G.call_ty hl k.right) (by rw [e]; exact G.call_ty hr k.right) q
    rw [e, e] at this
    exact (G.call_ty hl k).then this
  | _ =>
    obtain ⟨_, h⟩ := h
    have := h.id_inv.1
    simpa only [G.sub] using this

variable (I) in
/-- What a function in lcore should be equal to, and if it can be said. -/
def rhs : {g : Lark.Ctx} → {t : Ty} → A g t → List Bool → Lcore.Tm.Sub → Tm → Bool × Tm
  | _, _, .ann e _, K, σ, F | _, _, .at e _, K, σ, F => rhs e K σ F
  | _, _, .recfn b, K, σ, F =>
    (I.covers (true :: true :: K) b, (Tm.lam (I.term b)).sub (cons F σ))
  | _, _, e, K, σ, _ => (I.covers K e, (I.term e).sub σ)

include G in
/-- A function that calls itself does what `F` does, if `F` is equal to its body. -/
theorem Good.rec_says (b : A (a :: .fn a b' :: g) b') {K : List Bool} {γ : Subst g []}
    (h : I.covers (true :: true :: K) b = true) (E : Lcore.Env (I.ctx g K) σ σ)
    (H : ∀ n, Holds I L n g K γ σ)
    (T : El (I.ty (.fn a b')) (I.ty (.fn a b')) F ((Tm.lam (I.term b)).sub (cons F σ))) (n : Nat) :
    I.V L (.fn a b') n (.recfn (b.erase.subst γ.lift.lift)) F := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  refine ⟨T.left, fun k hk x a' hx ha c hc w hw => ?_⟩
  cases hw with
  | beta p => cases p
  | betaRec p q r =>
    cases p
    obtain ⟨rfl, rfl⟩ := Big.of_val hx q
    rw [subst_inst₂] at r
    rename_i m _ _
    have := G.says (n := k - 1) b h (G.push (G.push E T.left) ha.self)
      ((((H (k - 1)).push .recfn (ih (k - 1) (by omega))).push hx (ha.mono (by omega)))) r (by omega)
    rw [show k - 1 - m = k - (0 + 0 + m + 1) by omega] at this
    exact G.move this ((G.call_ty T ha.self).back.unredl (red_lam ..))

include G in
theorem Good.says_all (e : A g t) {K : List Bool} {γ : Subst g []} (h : I.covers K e = true)
    (E : Lcore.Env (I.ctx g K) σ σ) (H : ∀ n, Holds I L n g K γ σ) (B : Big L c (e.erase.subst γ) w) (n : Nat) :
    I.V L t n w ((I.term e).sub σ) := by
  have := G.says (n := n + c) e h E (H _) B (by omega)
  rwa [Nat.add_sub_cancel] at this

include G in
theorem Good.rhs_ok (e : A g t) {K : List Bool} {γ : Subst g []} (h : (I.rhs e K σ F).1 = true)
    (E : Lcore.Env (I.ctx g K) σ σ) (H : ∀ n, Holds I L n g K γ σ)
    (hF : El (I.ty t) (I.ty t) F F) (q : While.Inhabited (I.quest t F (I.rhs e K σ F).2))
    (B : Big L c (e.erase.subst γ) w) (n : Nat) : I.V L t n w F := by
  have id : ∀ t : Tm, t.sub .var = t := fun t => sub_id t .var fun _ _ => rfl
  have go : ∀ r, El (I.ty t) (I.ty t) r r → While.Inhabited (I.quest t F r) →
      El (I.ty t) (I.ty t) F r := fun r hr q => by
    have := G.quest_ok (σ := .var) (l := F) (r := r) (by rwa [id]) (by rwa [id]) (by rwa [id])
    rwa [id, id] at this
  fun_induction rhs I e K σ F with
  | case1 | case2 => rename_i ih; exact ih h E H hF q B go
  | case3 =>
    rename_i b _ _ _
    have T := go _ (G.typed (.lam b) h (G.push E hF)) q
    cases (Big.of_val .recfn B).2
    exact G.rec_says b h E H T n
  | case4 =>
    exact G.move (G.says_all _ h E H B n) (go _ (G.typed _ h E) q).back

/-! ## The whole program -/

/-! ## Functions as arguments

A function in Lark need not have a counterpart in lcore. But a computation only calls it a few
times, and a table over those calls can be written in lcore. -/

/-- Is `e` equal to the value `v`? -/
def test : {t : Ty} → {g d : Lark.Ctx} → Expr d t → A g t → A g .bool
  | _, _, _, .litInt n, e => .cmp .eq e (.litInt n)
  | _, _, _, .litBool b, e => .ite e (.litBool b) (.litBool !b)
  | _, _, _, .pair x y, e =>
    .split e (.ite (test x (.var (.there .here))) (test y (.var .here)) (.litBool false))
  | _, _, _, .inl x, e => .case e (test x (.var .here)) (.litBool false)
  | _, _, _, .inr x, e => .case e (.litBool false) (test x (.var .here))
  | _, _, _, .con x, e => .open e (test x (.var .here))
  | _, _, _, _, _ => .litBool true

include G in
theorem Good.test_covers {v : Expr [] t} (hv : IsVal v) (h : I.fits t = true) {K : List Bool}
    {e : A g t} (he : I.covers K e = true) : I.covers K (test v e) = true := by
  induction hv generalizing g K with
  | int | bool | unit => simp [test, covers, he]
  | flt | str | lam | recfn => simp [fits] at h
  | pair _ _ hx hy =>
    simp only [fits, Bool.and_eq_true] at h
    simp only [test, covers, Bool.and_eq_true]
    exact ⟨⟨h.1.1, he⟩, ⟨hx h.1.2 (by simp [covers, Var.place]), hy h.2 (by simp [covers, Var.place])⟩, trivial⟩
  | inl _ hx =>
    simp only [fits, Bool.and_eq_true] at h
    simp only [test, covers, Bool.and_eq_true]
    exact ⟨⟨he, hx h.1 (by simp [covers, Var.place])⟩, trivial⟩
  | inr _ hx =>
    simp only [fits, Bool.and_eq_true] at h
    simp only [test, covers, Bool.and_eq_true]
    exact ⟨⟨he, trivial⟩, hx h.2 (by simp [covers, Var.place])⟩
  | con _ hx =>
    simp only [test, covers, Bool.and_eq_true]
    exact ⟨⟨h, he⟩, hx (G.triD h).2.2 (by simp [covers, Var.place])⟩

open Classical in
include G in
theorem Good.test_ok {v w : Expr [] t} (hv : IsVal v) (hw : IsVal w) (h : I.fits t = true)
    {e : A g t} {γ : Subst g []} (B : Big L i (e.erase.subst γ) w) :
    ∃ j, Big L j ((test v e).erase.subst γ) (.litBool (decide (w = v))) := by
  induction hv generalizing g i with
  | flt | str | lam | recfn => simp [fits] at h
  | @int n =>
    cases hw with | @int m =>
    have := Big.cmp (f := Cmp.fn .eq) B (.int (n := n))
    exact ⟨_, by simpa [test, A.erase, Expr.subst, Cmp.fn] using this⟩
  | @bool b =>
    cases hw with | @bool c =>
    cases c with
    | true => exact ⟨_, by have := Big.iteT (y := .litBool !b) B (.bool (b := b)); cases b <;> simpa [test, A.erase, Expr.subst] using this⟩
    | false => exact ⟨_, by have := Big.iteF (x := .litBool b) B (.bool (b := !b)); cases b <;> simpa [test, A.erase, Expr.subst] using this⟩
  | unit => cases hw; exact ⟨_, by simpa [test, A.erase, Expr.subst] using Big.bool⟩
  | @pair _ x _ y _ _ hx hy =>
    simp only [fits, Bool.and_eq_true] at h
    cases hw with | @pair _ x' _ y' vx vy =>
    obtain ⟨_, p⟩ := hx vx h.1.2 (e := .var (.there .here)) (γ := (γ.cons x').cons y') (.val vx)
    obtain ⟨_, q⟩ := hy vy h.2 (e := .var .here) (γ := (γ.cons x').cons y') (.val vy)
    have : ∃ j, Big L j ((A.ite (test x (.var (.there .here))) (test y (.var .here))
        (.litBool false)).erase.subst ((γ.cons x').cons y')) (.litBool (decide (Expr.pair x' y' = .pair x y))) := by
      by_cases k : x' = x
      · simp only [k, decide_true] at p
        exact ⟨_, by simpa [k, A.erase, Expr.subst] using Big.iteT (y := .litBool false) p q⟩
      · simp only [k, decide_false] at p
        exact ⟨_, by simpa [k, A.erase, Expr.subst] using Big.iteF p (.bool (b := false))⟩
    obtain ⟨_, r⟩ := this
    exact ⟨_, .split B (by rw [subst_inst₂]; exact r)⟩
  | @inl _ x _ _ hx =>
    simp only [fits, Bool.and_eq_true] at h
    cases hw with
    | @inl _ _ x' vx =>
      obtain ⟨_, p⟩ := hx vx h.1 (e := .var .here) (γ := γ.cons x') (.val vx)
      exact ⟨_, .caseL B (by rw [subst_inst]; simpa using p)⟩
    | inr => exact ⟨_, .caseR B (by simpa [A.erase, Expr.subst, Expr.inst] using Big.bool)⟩
  | @inr _ x _ _ hx =>
    simp only [fits, Bool.and_eq_true] at h
    cases hw with
    | @inr _ _ x' vx =>
      obtain ⟨_, p⟩ := hx vx h.2 (e := .var .here) (γ := γ.cons x') (.val vx)
      exact ⟨_, .caseR B (by rw [subst_inst]; simpa using p)⟩
    | inl => exact ⟨_, .caseL B (by simpa [A.erase, Expr.subst, Expr.inst] using Big.bool)⟩
  | @con _ x _ hx =>
    cases hw with | @con _ x' vx =>
    obtain ⟨_, p⟩ := hx vx (G.triD h).2.2 (e := .var .here) (γ := γ.cons x') (.val vx)
    exact ⟨_, .open B (by rw [subst_inst]; simpa using p)⟩

open Classical in
include G in
/-- Equality with a plain value can be asked in lcore. -/
theorem Good.test_term {v : Expr [] t} (hv : IsVal v) (h : I.fits t = true) :
    ∃ p, El (.pi (I.ty t) .bool) (.pi (I.ty t) .bool) p p ∧
      ∀ {w a}, IsVal w → El (I.ty t) (I.ty t) a (I.rep w) → El .bool .bool (.app p a) (bit (decide (w = v))) := by
  have c := G.test_covers hv h (K := [true]) (e := .var (g := [t]) .here) rfl
  have P := G.typed (.lam (test v (.var (g := [t]) .here))) (K := []) c (σ := .var) (σ' := .var) trivial
  refine ⟨_, P, fun {w a} hw ha => ?_⟩
  obtain ⟨j, B⟩ := G.test_ok (L := []) hv hw h (e := .var (g := [t]) .here) (γ := Subst.id.cons w) (.val hw)
  have := G.says (n := j) _ c (σ := cons a .var) (G.push (K := []) (g := []) trivial ha.left)
    (Holds.push (K := []) (fun _ v => nomatch v) hw ((V_fits h).2 ha)) B (Nat.le_refl _)
  exact .red (this.2) (red_lam ..) .refl

variable (I) in
/-- A plain value of the type can be written down. -/
def lives : Nat → Ty → Bool
  | _, .int | _, .bool | _, .unit => true
  | n, .sum a b => lives n a || lives n b
  | n, .prod a b => lives n a && lives n b
  | n + 1, .data d => lives n (Decls.body d)
  | _, _ => false

omit G in
theorem lives_ok {t : Ty} (h : lives n t = true) : ∃ v : Expr [] t, IsVal v := by
  fun_induction lives n t with
  | case1 => exact ⟨.litInt 0, .int⟩
  | case2 => exact ⟨.litBool true, .bool⟩
  | case3 => exact ⟨.unit, .unit⟩
  | case4 n a b ha hb =>
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨v, k⟩ := ha h; exact ⟨.inl v, .inl k⟩
    · obtain ⟨v, k⟩ := hb h; exact ⟨.inr v, .inr k⟩
  | case5 n a b ha hb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨v, k⟩ := ha h.1; obtain ⟨w, l⟩ := hb h.2; exact ⟨.pair v w, .pair k l⟩
  | case6 n d ih => obtain ⟨v, k⟩ := ih h; exact ⟨.con v, .con k⟩
  | case7 => cases h

variable (I) in
/-- Functions of plain values, with a plain result that can be written down. -/
def param : Ty → Bool
  | .fn a b => I.fits a && param b
  | t       => I.fits t && lives 8 t

include G in
theorem Good.default (h : I.param t = true) : ∃ d, El (I.ty t) (I.ty t) d d := by
  induction t with
  | fn a b _ ih =>
    simp only [param, Bool.and_eq_true] at h
    obtain ⟨d, k⟩ := ih h.2
    exact ⟨.lam d.wk, .fn (G.closed b) (G.T a) fun _ => .red (by simpa using k) (.one rfl) (.one rfl)⟩
  | _ =>
    simp only [param, Bool.and_eq_true] at h
    obtain ⟨v, k⟩ := lives_ok h.2
    exact ⟨_, G.rep_ok k h.1⟩

open Classical in
include G in
/-- A function in lcore with the given results for the calls of `v` in `L`. -/
theorem Good.row {v : Expr [] (.fn a b)} (ha : I.fits a = true) (hb : I.param b = true)
    (g : Expr [] a → Tm) (hg : ∀ y, El (I.ty b) (I.ty b) (g y) (g y)) (L : List Call) :
    ∃ u, El (I.ty (.fn a b)) (I.ty (.fn a b)) u u ∧ ∀ y, ⟨v, y⟩ ∈ L → IsVal y →
      ∀ a', El (I.ty a) (I.ty a) a' (I.rep y) → El (I.ty b) (I.ty b) (.app u a') (g y) := by
  induction L with
  | nil =>
    obtain ⟨d, k⟩ := G.default (t := .fn a b) (by simp [param, ha, hb])
    exact ⟨d, k, fun _ h => by cases h⟩
  | cons k L ih =>
    obtain ⟨u, hu, ih⟩ := ih
    by_cases c : ∃ y, k = ⟨v, y⟩ ∧ IsVal y
    · obtain ⟨y, rfl, hy⟩ := c
      obtain ⟨p, hp, P⟩ := G.test_term hy ha
      let r : Tm := .lam (.boolrec (.lam .bool) (g y).wk (.app u.wk (.var 0)) (.app p.wk (.var 0)))
      have R : ∀ x, Red (.app r x) (.boolrec (.lam .bool) (g y) (.app u x) (.app p x)) := fun x => by
        have := red_lam (t := .boolrec (.lam .bool) (g y).wk (.app u.wk (.var 0)) (.app p.wk (.var 0))) (σ := .var) (a := x)
        simpa [r, wk] using this
      refine ⟨r, .fn (G.closed b) (G.T a) fun k => .red
        (.ite (hg y) (G.call_ty hu k) (hp.call (fun _ => rfl) k)) (R _) (R _), ?_⟩
      intro z hz vz a' h
      have q := P vz h
      by_cases e : z = y
      · subst e
        obtain ⟨t, r, r'⟩ := El_bool.1 q
        simp only [decide_true] at r'
        cases IsBool.det (v := true) .refl r'
        exact .red (hg z) ((R _).trans (red_if r)) .refl
      · obtain ⟨t, r, r'⟩ := El_bool.1 q
        simp only [e, decide_false] at r'
        cases IsBool.det (v := false) .refl r'
        refine .red (ih z ?_ vz a' h) ((R _).trans (red_if r)) .refl
        rcases List.mem_cons.1 hz with h | h
        · cases h; exact absurd rfl e
        · exact h
    · refine ⟨u, hu, fun y hy vy => ih y ?_ vy⟩
      rcases List.mem_cons.1 hy with h | h
      · exact absurd ⟨y, h.symm, vy⟩ c
      · exact h

open Classical in
include G in
/-- For the calls in `L`, every value that can be a parameter has a counterpart. -/
theorem Good.table {v : Expr [] t} (hv : IsVal v) (h : I.param t = true) (L : List Call) :
    ∃ u, ∀ n, I.V L t n v u := by
  induction t with
  | fn a b _ ih =>
    simp only [param, Bool.and_eq_true] at h
    have : ∀ y, ∃ u, El (I.ty b) (I.ty b) u u ∧ ∀ c w, Big L c (.app v y) w → ∀ n, I.V L b n w u := by
      intro y
      by_cases c : ∃ c w, Big L c (.app v y) w
      · obtain ⟨c, w, B⟩ := c
        obtain ⟨u, k⟩ := ih B.isVal h.2
        exact ⟨u, (k 0).self, fun _ _ B' => B.det B' ▸ k⟩
      · obtain ⟨d, k⟩ := G.default h.2
        exact ⟨d, k, fun c' w B => absurd ⟨c', w, B⟩ c⟩
    obtain ⟨g, hg⟩ := Classical.axiomOfChoice this
    obtain ⟨u, hu, k⟩ := G.row (v := v) h.1 h.2 g (fun y => (hg y).1) L
    exact ⟨u, fun n => ⟨hu, fun k' _ x a' hx ha c _ w B =>
      G.move ((hg x).2 c w B _) (k x (B.called hv hx) hx a' ((V_fits h.1).1 ha)).back⟩⟩
  | _ =>
    simp only [param, Bool.and_eq_true] at h
    exact ⟨_, fun _ => G.V_rep hv h.1⟩

variable (I) in
/-- Theorems can speak of these types: functions of plain values, and of functions of them. -/
def speaks : Ty → Bool
  | .fn a b => (I.fits a || I.param a) && speaks b
  | t       => I.fits t

variable (I) in
/-- `e` has a total value, and `u` does what it does for the calls in `L`. -/
def Does (L : List Call) (e : Expr [] t) (u : Tm) : Prop := ∃ v, Ev e v ∧ Tot t v ∧ ∀ n, I.V L t n v u

variable (I) in
/-- `e` has a total value, and `u` does what it does, whatever is called besides `M`. -/
def Knows (M : List Call) (e : Expr [] t) (u : Tm) : Prop :=
  ∃ v, Ev e v ∧ Tot t v ∧ ∀ L, M ⊆ L → ∀ n, I.V L t n v u

theorem Knows.mono {M N : List Call} {e : Expr [] t} (h : I.Knows M e u) (k : M ⊆ N) : I.Knows N e u :=
  let ⟨v, a, b, c⟩ := h
  ⟨v, a, b, fun L l => c L fun _ m => l (k m)⟩

/-- The calls that `e x` needs, once and for all. -/
theorem calls {e : Expr [] (.fn a b)} (h : Ev e v) (tv : Tot (.fn a b) v) (hx : IsVal x) (tx : Tot a x) :
    ∃ N : List Call, ∀ L, N ⊆ L → ∀ {u a'}, (∀ n, I.V L (.fn a b) n v u) → (∀ n, I.V L a n x a') →
      I.Does L (.app e x) (.app u a') := by
  obtain ⟨w, ew, tw⟩ := tv x hx tx
  obtain ⟨N, c, B⟩ := Big.of_ev ew
  refine ⟨N, fun L l {u a'} q r => ⟨w, Checker.Ev.app h (.val hx) ew, tw, fun n => ?_⟩⟩
  have := (q (n + c)).2 (n + c) (Nat.le_refl _) x _ hx (r _) c (by omega) w (B.mono l)
  rwa [Nat.add_sub_cancel] at this

theorem ev_det {e v w : Expr [] t} (h : Ev e v) (k : Ev e w) : v = w := by
  obtain ⟨_, _, a⟩ := Big.of_ev h
  obtain ⟨_, _, b⟩ := Big.of_ev k
  exact a.det b

include G in
/-- It is enough to have counterparts for any given calls. -/
theorem Good.same {t : Ty} {l r : Expr [] t} (h : I.speaks t = true)
    (H : ∀ N, ∃ L, N ⊆ L ∧ ∃ u u', El (I.ty t) (I.ty t) u u' ∧ I.Does L l u ∧ I.Does L r u') :
    Same t l r := by
  induction t with
  | fn a b _ ih =>
    simp only [speaks, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx tx
    obtain ⟨_, _, _, _, _, ⟨v, ev, tv, _⟩, ⟨w, ew, tw, _⟩⟩ := H []
    obtain ⟨N₁, c₁⟩ := calls (I := I) ev tv hx tx
    obtain ⟨N₂, c₂⟩ := calls (I := I) ew tw hx tx
    refine ih h.2 fun N => ?_
    obtain ⟨L, s, u, u', k, ⟨v', ev', _, q⟩, ⟨w', ew', _, q'⟩⟩ := H (N ++ (N₁ ++ N₂))
    cases ev_det ev ev'; cases ev_det ew ew'
    simp only [List.append_subset] at s
    obtain ⟨a', ha⟩ : ∃ a', ∀ n, I.V L a n x a' := h.1.elim (fun h => ⟨_, fun _ => G.V_rep hx h⟩)
      fun h => G.table hx h L
    exact ⟨L, s.1, _, _, G.call_ty k (ha 0).self, c₁ L s.2.1 q ha, c₂ L s.2.2 q' ha⟩
  | _ =>
    obtain ⟨_, _, _, _, k, ⟨v, e, _, q⟩, ⟨w, e', _, q'⟩⟩ := H []
    have h : I.fits _ = true := h
    exact ⟨v, e, G.rep_inj e'.1 e.1 h
      (((V_fits h).1 (q' 0)).back.then (k.back.then ((V_fits h).1 (q 0)))) ▸ e'⟩

end Interp

/-- What is done with a function in the program. -/
inductive Plan
  /-- Nothing is said of it. -/
  | skip
  /-- It is used as it stands. -/
  | direct
  /-- It is this function in lcore, which is shown. -/
  | given (F : Tm)

/-- The functions so far, in lcore. -/
def termsOf (Us : List Tm) : Lcore.Tm.Sub := fun i => Us.getD i .star

omit [Decls] in
theorem termsOf_cons : termsOf (u :: Us) = cons u (termsOf Us) := by
  funext i; cases i <;> rfl

/-- The total functions in the program, in lcore, by number. -/
abbrev Known := List (Option ((_ : Ty) × Tm))

/-- What a theorem says, as a type in lcore. -/
def Interp.ask (I : Interp) (gs : Known) (T : Thm) : Option Tm :=
  match gs[T.num]?.join with
  | some ⟨.fn .bool t, u⟩ =>
    if I.speaks t then some (I.quest t (.app u .tt) (.app u .ff)) else none
  | _ => none

/-- The types in lcore that must have proofs for the theorems to be true. -/
def Interp.questions (I : Interp) : {g : Lark.Ctx} → {t : Ty} → Infos g → List Bool → List Tm →
    Known → List Plan → List Thm → A g t → Option (List Tm)
  | _, _, N, K, Us, gs, ps, Ts, .ann e _ | _, _, N, K, Us, gs, ps, Ts, .at e _ =>
    I.questions N K Us gs ps Ts e
  | _, _, N, K, Us, gs, ps, Ts, .lam b =>
    I.questions (N.cons .any) (false :: K) (.star :: Us) gs ps Ts b
  | _, _, N, K, Us, gs, ps, Ts, .letE (a := a) e b =>
    let tot := (total N e).isSome
    let i : Info := if tot then .total else .any
    let known (u : Tm) : Option ((_ : Ty) × Tm) := if tot then some ⟨a, u⟩ else none
    if !tot && !isFun e then none else
    match ps.headD .skip with
    | .skip => I.questions (N.cons i) (false :: K) (.star :: Us) (gs ++ [none]) ps.tail Ts b
    | .direct =>
      let u := (I.term e).sub (termsOf Us)
      if I.covers K e then
        I.questions (N.cons i) (true :: K) (u :: Us) (gs ++ [known u]) ps.tail Ts b
      else none
    | .given F =>
      let r := I.rhs e K (termsOf Us) F
      if r.1 then
        (I.questions (N.cons i) (true :: K) (F :: Us) (gs ++ [known F]) ps.tail Ts b).map
          ([.Id (I.ty a) F F, I.quest a F r.2] ++ ·)
      else none
  | _, _, _, _, _, gs, _, Ts, _ => Ts.mapM (I.ask gs)

namespace Interp
variable {I : Interp} (G : I.Good) {M N : List Call}

variable (I) in
/-- The known functions do what their terms do. -/
def Fine (M : List Call) (gs : Known) (vs : List ((t : Ty) × Expr [] t)) : Prop :=
  gs.length = vs.length ∧ ∀ (i : Nat) (t : Ty) (u : Tm), gs[i]? = some (some ⟨t, u⟩) →
    ∃ v, vs[i]? = some ⟨t, v⟩ ∧ I.Knows M v u

theorem Fine.mono {gs : Known} (h : I.Fine M gs vs) (k : M ⊆ N) : I.Fine N gs vs :=
  ⟨h.1, fun i t u e => let ⟨v, a, b⟩ := h.2 i t u e; ⟨v, a, b.mono k⟩⟩

theorem Fine.push {gs : Known} (h : I.Fine M gs vs) {v : Expr [] t} {x : Option ((_ : Ty) × Tm)}
    (k : ∀ p, x = some p → ∃ u : Tm, p = Sigma.mk t u ∧ I.Knows M v u) : I.Fine M (gs ++ [x]) (vs ++ [⟨t, v⟩]) := by
  refine ⟨by simp [h.1], fun i t' u e => ?_⟩
  rcases Nat.lt_trichotomy i gs.length with l | l | l
  · rw [List.getElem?_append_left l] at e
    obtain ⟨w, a, b⟩ := h.2 i t' u e
    exact ⟨w, by rwa [List.getElem?_append_left (h.1 ▸ l)], b⟩
  · subst l
    simp at e
    obtain ⟨u', a, b⟩ := k _ e
    cases a
    exact ⟨v, by simp [h.1], b⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e

include G in
theorem Good.ask_ok {T : Thm} (h : I.ask gs T = some q) (hs : I.Fine M gs vs)
    (k : While.Inhabited q) : T.True vs := by
  have id : ∀ t : Tm, t.sub .var = t := fun t => sub_id t .var fun _ _ => rfl
  unfold ask at h
  split at h
  · rename_i t u e
    split at h <;> cases h
    rename_i ht
    obtain ⟨v, a, w, ev, tv, q⟩ := hs.2 T.num _ u (by simpa [Option.join_eq_some_iff] using e)
    refine ⟨t, v, a, ?_⟩
    obtain ⟨N, c⟩ := calls (I := I) ev tv (x := .litBool true) .bool (.plain rfl _)
    obtain ⟨N', c'⟩ := calls (I := I) ev tv (x := .litBool false) .bool (.plain rfl _)
    refine G.same ht fun L => ⟨L ++ (M ++ (N ++ N')), by simp, ?_⟩
    have s : M ⊆ L ++ (M ++ (N ++ N')) := by intro _ h; simp [h]
    have s₁ : N ⊆ L ++ (M ++ (N ++ N')) := by intro _ h; simp [h]
    have s₂ : N' ⊆ L ++ (M ++ (N ++ N')) := by intro _ h; simp [h]
    have l := c _ s₁ (q _ s) (a' := .tt) fun _ => G.V_rep (t := .bool) .bool rfl
    have r := c' _ s₂ (q _ s) (a' := .ff) fun _ => G.V_rep (t := .bool) .bool rfl
    refine ⟨_, _, ?_, l, r⟩
    have := G.quest_ok (σ := .var) (t := t) (l := .app u .tt) (r := .app u .ff)
      (by rw [id]; exact (l.choose_spec.2.2 0).self)
      (by rw [id]; exact (r.choose_spec.2.2 0).self) (by rwa [id])
    rwa [id, id] at this
  · cases h

omit [Decls] in
theorem mapM_mem {f : α → Option β} : ∀ {xs : List α} {ys}, xs.mapM f = some ys →
    ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, _, h => nomatch h
  | x :: xs, ys, h, z, hz => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨y, e, zs, k, h⟩ := h
    cases h
    cases hz with
    | head => exact ⟨y, by simp, e⟩
    | tail _ hz => obtain ⟨w, a, b⟩ := mapM_mem k z hz; exact ⟨w, by simp [a], b⟩

include G in
theorem Good.questions_ok {g : Lark.Ctx} {t : Ty} {N : Infos g} {K Us gs ps Ts} {e : A g t}
    {γ : Subst g []} {vs qs} (h : I.questions N K Us gs ps Ts e = some qs)
    (hq : ∀ q ∈ qs, While.Inhabited q) (hN : ∀ n, N.Ok n γ)
    (E : Lcore.Env (I.ctx g K) (termsOf Us) (termsOf Us)) (H : ∀ L, M ⊆ L → ∀ n, Holds I L n g K γ (termsOf Us))
    (hs : I.Fine M gs vs) : Runs (fun vs => ∀ T ∈ Ts, T.True vs) e γ vs := by
  have star : ∀ {g a K Us}, Lcore.Env (I.ctx g K) (termsOf Us) (termsOf Us) →
      Lcore.Env (I.ctx (a :: g) (false :: K)) (termsOf (.star :: Us)) (termsOf (.star :: Us)) := by
    intro g a K Us E
    rw [termsOf_cons]
    exact ⟨E, by simp only [List.headD_cons]; simp [El_base]; exact ⟨.refl, .refl⟩⟩
  have val : ∀ {g a} {N : Infos g} {γ : Subst g []} (e : A g a),
      ¬(!(total N e).isSome && !isFun e) = true → (∀ n, N.Ok n γ) →
      ∃ v, Ev (e.erase.subst γ) v ∧
        (∀ n, (if (total N e).isSome then Info.total else .any).Ok n v) ∧
        ((total N e).isSome = true → Tot a v) := by
    intro g a N γ e ht hN
    cases k : total N e with
    | some =>
      obtain ⟨v, ev, tv⟩ := total_ok hN k
      exact ⟨v, ev, fun _ => tv, fun _ => tv⟩
    | none =>
      obtain ⟨v, ev⟩ := isFun_ok (e := e) (by simpa [k] using ht) γ
      exact ⟨v, ev, fun _ => trivial, by simp⟩
  fun_induction questions I N K Us gs ps Ts e generalizing vs qs M with
  | case1 | case2 => rename_i ih; exact ih h hq hN E H hs
  | case3 =>
    rename_i ih
    exact fun x hx => ih h hq (fun n => (hN n).cons hx trivial) (star E)
      (fun L l n => by rw [termsOf_cons]; exact (H L l n).skip) hs
  | case4 => cases h
  | case7 | case9 => cases h
  | case5 =>
    rename_i N K Us gs ps Ts a e b tot i ht _ ih
    obtain ⟨v, ev, hi, _⟩ := val e ht hN
    exact ⟨v, ev, ih h hq (fun n => (hN n).cons ev.1 (hi n)) (star E)
      (fun L l n => by rw [termsOf_cons]; exact (H L l n).skip) (hs.push (by simp))⟩
  | case6 =>
    rename_i N K Us gs ps Ts a e b tot i known ht _ u hc ih
    obtain ⟨v, ev, hi, tv⟩ := val e ht hN
    obtain ⟨M', c, B⟩ := Big.of_ev ev
    have l₁ : M ⊆ M ++ M' := fun _ h => by simp [h]
    have q : ∀ L, M ++ M' ⊆ L → ∀ n, I.V L a n v u := fun L l =>
      G.says_all e hc E (H L fun _ h => l (l₁ h)) (B.mono fun _ h => l (by simp [h]))
    exact ⟨v, ev, ih (M := M ++ M') h hq (fun n => (hN n).cons ev.1 (hi n))
      (by rw [termsOf_cons]; exact G.push E (G.typed e hc E))
      (fun L l n => by rw [termsOf_cons]; exact (H L (fun _ h => l (l₁ h)) n).push ev.1 (q L l n)) ((hs.mono l₁).push fun p hp => by
        simp only [known] at hp
        split at hp <;> cases hp
        exact ⟨_, rfl, v, .val ev.1, tv (by assumption), q⟩)⟩
  | case8 =>
    rename_i N K Us gs ps Ts a e b tot i known ht F _ r hc ih
    obtain ⟨v, ev, hi, tv⟩ := val e ht hN
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨qs, h, rfl⟩ := h
    have id : ∀ t : Tm, t.sub .var = t := fun t => sub_id t .var fun _ _ => rfl
    obtain ⟨_, hF⟩ := hq _ (by simp : Tm.Id (I.ty a) F F ∈ _)
    have hF := hF.id_inv.1
    obtain ⟨M', c, B⟩ := Big.of_ev ev
    have l₁ : M ⊆ M ++ M' := fun _ h => by simp [h]
    have q : ∀ L, M ++ M' ⊆ L → ∀ n, I.V L a n v F := fun L l =>
      G.rhs_ok e hc E (H L fun _ h => l (l₁ h)) hF (hq _ (by simp [r]))
        (B.mono fun _ h => l (by simp [h]))
    exact ⟨v, ev, ih (M := M ++ M') h (fun q hq' => hq q (by simp [hq'])) (fun n => (hN n).cons ev.1 (hi n))
      (by rw [termsOf_cons]; exact G.push E hF)
      (fun L l n => by rw [termsOf_cons]; exact (H L (fun _ h => l (l₁ h)) n).push ev.1 (q L l n)) ((hs.mono l₁).push fun p hp => by
        simp only [known] at hp
        split at hp <;> cases hp
        exact ⟨_, rfl, v, .val ev.1, tv (by assumption), q⟩)⟩
  | case10 =>
    rename_i hl hn
    unfold Runs
    split <;> first
      | (intro T hT
         obtain ⟨q, hq', e⟩ := mapM_mem h T hT
         exact G.ask_ok e hs (hq q hq'))
      | (exfalso; simp_all; done)
      | (exfalso; first | exact hl _ _ _ rfl HEq.rfl | exact hl _ _ _ rfl rfl HEq.rfl
                        | exact hn _ _ _ rfl | exact hn _ _ _ HEq.rfl)

end Interp

/-! ## What lcore has accepted -/

/-- A term that lcore has accepted, and its type. -/
structure Proven where
  term : Tm
  type : Tm
  ok   : Sem [] term term type

/-- A datatype or a pair in lcore: the type, its constructor, its eliminator, and a proof that
the eliminator undoes the constructor. -/
structure Parts where
  ty   : Proven
  con  : Proven
  elim : Proven
  eq   : Proven

def Parts.tri (p : Parts) : Tri := ⟨p.ty.term, p.con.term, p.elim.term⟩

def Parts.closed (p : Parts) : Bool :=
  Lark.closed p.ty.term && Lark.closed p.con.term && Lark.closed p.elim.term

/-- All datatypes and pairs that a program needs. -/
structure Book where
  data : List (Nat × Parts)
  prod : List ((Ty × Ty) × Parts)

def Book.interp (B : Book) : Interp :=
  ⟨B.data.map fun (d, p) => (d, p.tri), B.prod.map fun (d, p) => (d, p.tri)⟩

def Tri.conTy (s : Tri) (X : Tm) : Tm := .pi X s.ty
def Tri.elimTy (s : Tri) (X : Tm) : Tm := .pi (U 0) (.pi (.pi X (.var 1)) (.pi s.ty (.var 2)))
def Tri.eqTy (s : Tri) (X : Tm) : Tm := .pi (U 0) (.pi (.pi X (.var 1)) (.pi X
  (.Id (.var 2) (.app (two s.elim (.var 2) (.var 1)) (.app s.con (.var 0))) (.app (.var 1) (.var 0)))))

def Tri.conTy₂ (s : Tri) (X Y : Tm) : Tm := .pi X (.pi Y s.ty)
def Tri.elimTy₂ (s : Tri) (X Y : Tm) : Tm :=
  .pi (U 0) (.pi (.pi X (.pi Y (.var 2))) (.pi s.ty (.var 2)))
def Tri.eqTy₂ (s : Tri) (X Y : Tm) : Tm := .pi (U 0) (.pi (.pi X (.pi Y (.var 2))) (.pi X (.pi Y
  (.Id (.var 3) (.app (two s.elim (.var 3) (.var 2)) (two s.con (.var 1) (.var 0)))
    (two (.var 2) (.var 1) (.var 0))))))

/-- The accepted types are the ones that are needed. -/
def Book.check (B : Book) : Bool :=
  let I := B.interp
  (B.data.all fun (d, p) =>
    let X := I.ty (Decls.body d)
    p.closed && I.fits (Decls.body d) && p.ty.type == U 0 && p.con.type == p.tri.conTy X &&
      p.elim.type == p.tri.elimTy X && p.eq.type == p.tri.eqTy X) &&
  B.prod.all fun ((a, b), p) =>
    let X := I.ty a
    let Y := I.ty b
    p.closed && p.ty.type == U 0 && p.con.type == p.tri.conTy₂ X Y &&
      p.elim.type == p.tri.elimTy₂ X Y && p.eq.type == p.tri.eqTy₂ X Y

omit [Decls] in
theorem lookup_map [BEq α] [LawfulBEq α] {f : β → γ} : ∀ {xs : List (α × β)} {d : α} {s : γ},
    (xs.map fun (d, p) => (d, f p)).lookup d = some s → ∃ p, (d, p) ∈ xs ∧ f p = s
  | [], _, _, h => nomatch h
  | (c, p) :: xs, d, s, h => by
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · rename_i e
      cases h; cases eq_of_beq e; exact ⟨p, by simp, rfl⟩
    · obtain ⟨p, a, b⟩ := lookup_map h; exact ⟨p, by simp [a], b⟩

omit [Decls] in
theorem Proven.is (p : Proven) (h : p.type = X) : Sem [] p.term p.term X := h ▸ p.ok

omit [Decls] in
theorem Proven.holds (p : Proven) (h : p.type = X) : While.Inhabited X :=
  ⟨_, (p.is h).closed⟩

theorem Book.good (B : Book) (h : B.check = true) : B.interp.Good := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Parts.closed, beq_iff_eq] at h
  constructor
  · intro d s hs
    obtain ⟨p, m, rfl⟩ := lookup_map hs
    obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, f⟩, t⟩, k⟩, l⟩, q⟩ := h.1 _ m
    exact ⟨⟨a, b, c, p.ty.is t, p.con.is k, p.elim.is l, p.eq.holds q⟩, f⟩
  · intro a b s hs
    obtain ⟨p, m, rfl⟩ := lookup_map hs
    obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, t⟩, k⟩, l⟩, q⟩ := h.2 _ m
    exact ⟨a, b, c, p.ty.is t, p.con.is k, p.elim.is l, p.eq.holds q⟩

/-- The questions that must be answered for the theorems `Ts` about the program `e`. -/
def Book.questions (B : Book) (ps : List Plan) (Ts : List Thm) (e : A [] t) :
    Option (List Tm) :=
  if B.check then B.interp.questions (fun _ _ => .any) [] [] [] ps Ts e else none

/-- If lcore has accepted a proof of every question, then the theorems are true when the program
runs. -/
theorem Book.theorems_true (B : Book) {ps Ts qs} {e : A [] t}
    (h : B.questions ps Ts e = some qs) (hq : ∀ q ∈ qs, ∃ p : Proven, p.type = q) :
    Runs (fun vs => ∀ T ∈ Ts, T.True vs) e .id [] := by
  unfold questions at h
  split at h
  · rename_i c
    exact (B.good c).questions_ok h (fun q m => let ⟨p, e⟩ := hq q m; p.holds e)
      (M := []) (fun _ _ v => nomatch v) trivial (fun _ _ _ _ v => nomatch v)
      ⟨rfl, fun _ _ _ h => by simp at h⟩
  · cases h

end Proof.Lark
