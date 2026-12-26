import Lark.Proof.Calls
import While.Proof.Question

namespace Proof.Lark
open Lcore Lcore.Tm Lcore.Library
open Checker (A Op Cmp Tot Info Infos total total_ok isFun isFun_ok Thm Same Runs)
open While (Inhabited)

/-- A type in lcore with its constructor and how it is taken apart. -/
structure Tri where
  ty   : Tm
  con  : Tm
  elim : Tm

/-- Text in lcore: a list of bytes, with what `+`, `string_length` and `==` do. -/
structure Words extends Tri where
  cat  : Tm
  len  : Tm
  same : Tm

/-- The empty text. -/
def Tri.none (s : Tri) : Tm := .app s.con (.inl .star)

/-- A text with one more byte. `p` is how a pair of a byte and a text is written. -/
def Tri.more (s p : Tri) (c r : Tm) : Tm := .app s.con (.inr (two p.con c r))

/-- What the datatypes, the pairs and the text are in lcore. -/
structure Interp where
  data : List (Nat × Tri)
  prod : List ((Ty × Ty) × Tri)
  /-- Datatypes whose values hold no functions. -/
  plain : List Nat
  /-- Datatypes where all values have a counterpart. -/
  whole : List Nat
  text : Option Words

namespace Interp
variable (I : Interp)

def words : Words := I.text.getD ⟨⟨.unit, .star, .star⟩, .star, .star, .star⟩

/-- A type in lcore. Types without a counterpart become `Unit`. Nothing is known about a decimal
number, and any type with a value would do for them. -/
def ty : Ty → Tm
  | .int => int
  | .bool => .bool
  | .fn a b => .pi (ty a) (ty b)
  | .sum a b => .sum (ty a) (ty b)
  | .prod a b => ((I.prod.lookup (a, b)).map (·.ty)).getD .unit
  | .data d => ((I.data.lookup d).map (·.ty)).getD .unit
  | .str => I.words.ty
  | .float => int
  | .unit => .unit

/-- A type whose values have a counterpart, and hold no functions. -/
def fits : Ty → Bool
  | .int | .bool | .unit => true
  | .sum a b => fits a && fits b
  | .prod a b => (I.prod.lookup (a, b)).isSome && fits a && fits b
  | .data d => (I.data.lookup d).isSome && I.plain.contains d
  | .str => I.text.isSome
  | _ => false

variable [Decls]

/-- A plain value of the type can be written down. -/
def lives : Nat → Ty → Bool
  | _, .int | _, .bool | _, .unit | _, .str => true
  | n, .sum a b => lives n a || lives n b
  | n, .prod a b => lives n a && lives n b
  | n + 1, .data d => lives n (Decls.body d)
  | _, _ => false

/-- What a function can take: plain values and functions, with a plain result that can be written
down. -/
def param : Ty → Bool
  | .fn a b => (I.fits a || param a) && param b
  | t       => I.fits t && lives 8 t

/-- A type where all values have a counterpart, as far as some calls can tell. -/
def holds : Ty → Bool
  | .int | .bool | .unit | .float => true
  | .fn a b => I.param (.fn a b)
  | .sum a b => holds a && holds b
  | .prod a b => (I.prod.lookup (a, b)).isSome && holds a && holds b
  | .data d => (I.data.lookup d).isSome && I.whole.contains d
  | .str => I.text.isSome

/-! ## Expressions -/

def tri (t : Ty) : Tri := match t with
  | .prod a b => (I.prod.lookup (a, b)).getD ⟨.unit, .star, .star⟩
  | .data d => (I.data.lookup d).getD ⟨.unit, .star, .star⟩
  | _ => ⟨.unit, .star, .star⟩

/-- A text in lcore. -/
def lit : List UInt8 → Tm
  | [] => I.words.none
  | c :: s => I.words.more (I.tri (.prod .int .str)) (While.intTerm c.toNat) (lit s)

/-- What a function of two texts does with a pair of them. -/
def both (X f x : Tm) : Tm := .app (two (I.tri (.prod .str .str)).elim X f) x

/-- The place of a variable. -/
def _root_.Proof.Lark.Var.place : Var g t → Nat
  | .here => 0
  | .there v => v.place + 1

/-- `e` in lcore. The variables have the same places in both languages. -/
def term : {g : Lark.Ctx} → {t : Ty} → A g t → Tm
  | _, _, .litInt n => While.intTerm n
  | _, _, .litBool b => bit b
  | _, _, .litStr s => I.lit s
  | _, _, .litFlt => While.intTerm 0
  | _, _, .prim .len x => .app I.words.len (term x)
  | _, _, .prim .cat x => I.both I.words.ty I.words.cat (term x)
  | _, _, .prim .same x => I.both .bool I.words.same (term x)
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
  | _, _, _, .litInt _ | _, _, _, .litBool _ | _, _, _, .unit | _, _, _, .litFlt => true
  | _, _, _, .litStr _ => I.text.isSome
  | _, _, K, .prim .len x | _, _, K, .prim .cat x | _, _, K, .prim .same x =>
    I.text.isSome && covers K x
  | _, _, K, .var v => K.getD v.place false
  | _, _, K, .lam b => covers (true :: K) b
  | _, _, K, .app f x => covers K f && covers K x
  | _, _, K, .letE e b => covers K e && covers (true :: K) b
  | _, _, K, .ite c x y => covers K c && covers K x && covers K y
  | _, _, K, .arith _ x y | _, _, K, .cmp _ x y => covers K x && covers K y
  | _, _, K, .pair (a := a) (b := b) x y => (I.prod.lookup (a, b)).isSome && covers K x && covers K y
  | _, _, K, .inl x => covers K x
  | _, _, K, .inr x => covers K x
  | _, _, K, .con (d := d) x => (I.data.lookup d).isSome && covers K x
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

/-- What must be proved in lcore about text, when `p` is a pair of a byte and a text. -/
def Words.eqs (s : Words) (p : Tri) : List Tm :=
  let X := s.ty
  [.pi X (.Id X (two s.cat s.none (.var 0)) (.var 0)),
   .pi int (.pi X (.pi X (.Id X (two s.cat (s.more p (.var 2) (.var 1)) (.var 0))
     (s.more p (.var 2) (two s.cat (.var 1) (.var 0)))))),
   .Id int (.app s.len s.none) (While.intTerm 0),
   .pi int (.pi X (.Id int (.app s.len (s.more p (.var 1) (.var 0)))
     (two intAdd (While.intTerm 1) (.app s.len (.var 0))))),
   .Id .bool (two s.same s.none s.none) .tt,
   .pi int (.pi X (.Id .bool (two s.same s.none (s.more p (.var 1) (.var 0))) .ff)),
   .pi int (.pi X (.Id .bool (two s.same (s.more p (.var 1) (.var 0)) s.none) .ff)),
   .pi int (.pi X (.pi int (.pi X (.Id .bool
     (two s.same (s.more p (.var 3) (.var 2)) (s.more p (.var 1) (.var 0)))
     (.boolrec (.lam .bool) (two s.same (.var 2) (.var 0)) .ff (two intSame (.var 3) (.var 1)))))))]

theorem star_ok : El .unit .unit .star .star := by rw [El_base]; exact ⟨.refl, .refl⟩

theorem intTerm_sub (z : Int) (σ : Lcore.Tm.Sub) : (While.intTerm z).sub σ = While.intTerm z := by
  have n : ∀ k : Nat, (num k).sub σ = num k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [num]
  cases z <;> simp [While.intTerm, n]

structure Words.Ok (s : Words) (p : Tri) (X : Tm) : Prop where
  tri : s.toTri.DataOk X
  c₁ : closed s.cat = true
  c₂ : closed s.len = true
  c₃ : closed s.same = true
  cat : Sem [] s.cat s.cat (.pi s.ty (.pi s.ty s.ty))
  len : Sem [] s.len s.len (.pi s.ty int)
  same : Sem [] s.same s.same (.pi s.ty (.pi s.ty .bool))
  eqs : ∀ X ∈ s.eqs p, Inhabited X

namespace Interp
variable [Decls] (I : Interp)

structure Good : Prop where
  data : I.data.lookup d = some s → s.DataOk (I.ty (Decls.body d))
  plain : d ∈ I.plain → I.fits (Decls.body d) = true
  whole : d ∈ I.whole → I.holds (Decls.body d) = true
  prod : I.prod.lookup (a, b) = some s → s.PairOk (I.ty a) (I.ty b)
  text : I.text = some s → (I.prod.lookup (.int, .str)).isSome = true ∧
    (I.prod.lookup (.str, .str)).isSome = true ∧
    s.Ok (I.tri (.prod .int .str)) (I.ty (.sum .unit (.prod .int .str)))

variable {I : Interp} (G : I.Good)
include G

@[simp] theorem Good.sub (t : Ty) (σ : Lcore.Tm.Sub) : (I.ty t).sub σ = I.ty t := by
  induction t generalizing σ with
  | int | float | bool | unit => rfl
  | str =>
    simp only [ty, words]
    cases h : I.text with
    | none => rfl
    | some s => exact closed_sub (G.text h).2.2.tri.c₁ σ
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
    | some s => exact closed_sub (G.data h).c₁ σ

omit [Decls] G in
theorem sup_0 : Sup .zero .zero .zero := by
  intro σ i j h k
  cases (Computes.zero .refl : Computes .zero 0).det h
  cases (Computes.zero .refl : Computes .zero 0).det k
  exact .zero .refl

theorem Good.isTy (t : Ty) : Sem Γ (I.ty t) (I.ty t) (U 0) := by
  induction t generalizing Γ with
  | int | float => exact .sum .base .base sup_0
  | bool | unit => exact .base
  | str =>
    simp only [ty, words]
    cases h : I.text with
    | none => exact .base
    | some s => exact fun σ σ' _ => (G.text h).2.2.tri.ty σ σ' trivial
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
    | some s => exact fun σ σ' _ => (G.data h).ty σ σ' trivial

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
    (I.tri (.data d)).DataOk (I.ty (Decls.body d)) ∧ I.ty (.data d) = (I.tri (.data d)).ty := by
  cases k : I.data.lookup d with
  | none => simp [k] at h
  | some s => simpa [tri, ty, k] using G.data k

theorem Good.body (h : I.fits (.data d) = true) :
    (I.data.lookup d).isSome = true ∧ I.fits (Decls.body d) = true := by
  simp only [fits, Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1, G.plain h.2⟩

theorem Good.triP (h : (I.prod.lookup (a, b)).isSome = true) :
    (I.tri (.prod a b)).PairOk (I.ty a) (I.ty b) ∧ I.ty (.prod a b) = (I.tri (.prod a b)).ty := by
  cases k : I.prod.lookup (a, b) with
  | none => simp [k] at h
  | some s => simpa [tri, ty, k] using G.prod k

theorem Good.con (h : (I.data.lookup d).isSome = true)
    (hx : El (I.ty (Decls.body d)) (I.ty (Decls.body d)) x x') :
    El (I.ty (.data d)) (I.ty (.data d)) (.app (I.tri (.data d)).con x) (.app (I.tri (.data d)).con x') := by
  obtain ⟨D, e⟩ := G.triD h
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

theorem Good.words (h : I.text.isSome = true) : (I.prod.lookup (.int, .str)).isSome = true ∧
    (I.prod.lookup (.str, .str)).isSome = true ∧
    I.words.Ok (I.tri (.prod .int .str)) (I.ty (.sum .unit (.prod .int .str))) := by
  cases k : I.text with
  | none => simp [k] at h
  | some s => simpa [Interp.words, k] using G.text k

theorem Good.none (h : I.text.isSome = true) : El (I.ty .str) (I.ty .str) I.words.none I.words.none := by
  have D := (G.words h).2.2.tri
  have c := D.con .var .var trivial
  rw [closed_sub D.c₂, (G.closed _).pi (closed_sub D.c₁)] at c
  exact c.call (closed_sub D.c₁) (.inl star_ok (G.T _))

theorem Good.more (h : I.text.isSome = true) (hc : El int int c c') (hr : El (I.ty .str) (I.ty .str) r r') :
    El (I.ty .str) (I.ty .str) (I.words.more (I.tri (.prod .int .str)) c r)
      (I.words.more (I.tri (.prod .int .str)) c' r') := by
  obtain ⟨i, _, D, _⟩ := G.words h
  have c := D.con .var .var trivial
  rw [closed_sub D.c₂, (G.closed _).pi (closed_sub D.c₁)] at c
  exact c.call (closed_sub D.c₁) (.inr (G.T .unit) (G.pair i hc hr))

theorem Good.lit (h : I.text.isSome = true) (s : List UInt8) :
    El (I.ty .str) (I.ty .str) (I.lit s) (I.lit s) := by
  induction s with
  | nil => exact G.none h
  | cons c s ih => exact G.more h (While.El.intTerm _) ih

theorem Good.lit_sub (h : I.text.isSome = true) (s : List UInt8) (σ : Lcore.Tm.Sub) :
    (I.lit s).sub σ = I.lit s := by
  obtain ⟨i, _, D, _⟩ := G.words h
  have P := (G.triP i).1
  induction s with
  | nil => simp [Interp.lit, Tri.none, closed_sub D.c₂ _]
  | cons c s ih =>
    simp only [Interp.lit, Tri.more, Tm.sub, closed_sub D.c₂ _, closed_sub P.c₂ _, ih, intTerm_sub]

theorem Good.cat (h : I.text.isSome = true) (hx : El (I.ty .str) (I.ty .str) x x')
    (hy : El (I.ty .str) (I.ty .str) y y') :
    El (I.ty .str) (I.ty .str) (two I.words.cat x y) (two I.words.cat x' y') := by
  have W := (G.words h).2.2
  have c := W.cat .var .var trivial
  have t : Closed I.words.ty := closed_sub W.tri.c₁
  rw [closed_sub W.c₁, t.pi (t.pi t)] at c
  exact (c.call (t.pi t) hx).call t hy

theorem Good.same_ty (h : I.text.isSome = true) (hx : El (I.ty .str) (I.ty .str) x x')
    (hy : El (I.ty .str) (I.ty .str) y y') :
    El .bool .bool (two I.words.same x y) (two I.words.same x' y') := by
  have W := (G.words h).2.2
  have c := W.same .var .var trivial
  have t : Closed I.words.ty := closed_sub W.tri.c₁
  have b : Closed .bool := fun _ => rfl
  rw [closed_sub W.c₃, t.pi (t.pi b)] at c
  exact (c.call (t.pi b) hx).call b hy

theorem Good.len (h : I.text.isSome = true) (hx : El (I.ty .str) (I.ty .str) x x') :
    El int int (.app I.words.len x) (.app I.words.len x') := by
  have W := (G.words h).2.2
  have c := W.len .var .var trivial
  have t : Closed I.words.ty := closed_sub W.tri.c₁
  have b : Closed int := fun _ => rfl
  rw [closed_sub W.c₂, t.pi b] at c
  exact c.call b hx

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
  | litFlt => exact El_int.2 ⟨0, While.intTerm_ok σ 0, While.intTerm_ok σ' 0⟩
  | litStr s =>
    simp only [term, G.lit_sub h]
    exact G.lit h s
  | prim p x hx =>
    cases p with
    | index | slice | chr | scmp => simp [covers] at h
    | len =>
      simp only [covers, Bool.and_eq_true] at h
      simp only [term, Tm.sub, closed_sub (G.words h.1).2.2.c₂ _]
      exact G.len h.1 (hx h.2 E)
    | cat | same =>
      simp only [covers, Bool.and_eq_true] at h
      have W := G.words h.1
      obtain ⟨D, k⟩ := G.triP W.2.1
      have := hx h.2 E
      rw [k] at this
      simp only [term, both, Tm.sub, closed_sub W.2.2.c₁ _, closed_sub W.2.2.c₃ _, closed_sub D.c₃ _,
        closed_sub W.2.2.tri.c₁ _]
      first
      | exact D.take (G.closed _) (G.closed _) (G.closed .str) (G.U .str)
          (.fn ((G.closed _).pi (G.closed _)) (G.T _) fun a => .fn (G.closed _) (G.T _) fun b => G.cat h.1 a b) this
      | exact D.take (G.closed _) (G.closed _) (G.closed .bool) (G.U .bool)
          (.fn ((G.closed _).pi (G.closed .bool)) (G.T _) fun a => .fn (G.closed .bool) (G.T _) fun b => G.same_ty h.1 a b) this
  | recfn => simp [covers] at h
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
    simp only [covers, Bool.and_eq_true] at h
    have D := (G.triP h.1.1).1
    simpa only [term, Tm.sub, closed_sub D.c₂ _] using G.pair h.1.1 (hx h.1.2 E) (hy h.2 E)
  | inl x hx => exact .inl (hx h E) (G.T _)
  | inr x hx => exact .inr (G.T _) (hx h E)
  | con x hx =>
    simp only [covers, Bool.and_eq_true] at h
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
    obtain ⟨D, k⟩ := G.triD h.1.1
    have := he h.1.2 E
    rw [k] at this
    simp only [term, Tm.sub, closed_sub D.c₃ _, G.sub]
    refine D.take (G.closed _) (G.closed _) (G.U _) ?_ this
    refine .fn (G.closed _) (G.T _) fun ha => ?_
    exact .red (hb h.2 (G.push E ha)) (red_lam ..) (red_lam ..)
  | ann e _ he => exact he h E
  | «at» e _ he => exact he h E

end Interp

variable [Decls]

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
  | _, _, .litStr s => I.lit s
  | _, _, .pair (a := a) (b := b) x y => two (I.tri (.prod a b)).con (rep x) (rep y)
  | _, _, .inl x => .inl (rep x)
  | _, _, .inr x => .inr (rep x)
  | _, _, .con (d := d) x => .app (I.tri (.data d)).con (rep x)
  | _, _, _ => .star

/-- `u` has the shape of the value `v`, and the functions in them are related by `R`. -/
inductive Rel (R : ∀ a b, Expr [] (.fn a b) → Tm → Prop) : {t : Ty} → Expr [] t → Tm → Prop
  | int  : El int int u (While.intTerm n) → Rel R (.litInt n) u
  | bool : El .bool .bool u (bit b) → Rel R (.litBool b) u
  | unit : El .unit .unit u .star → Rel R .unit u
  | flt  : El int int u u → Rel R .litFlt u
  | str {s : List UInt8} : El (I.ty .str) (I.ty .str) u (I.lit s) → Rel R (.litStr s) u
  | fn {a b : Ty} {v : Expr [] (.fn a b)} : R a b v u → Rel R v u
  | pair {a b : Ty} {x : Expr [] a} {y : Expr [] b} : (I.prod.lookup (a, b)).isSome = true → Rel R x x' → Rel R y y' →
      El (I.ty (.prod a b)) (I.ty (.prod a b)) u (two (I.tri (.prod a b)).con x' y') → Rel R (.pair x y) u
  | inl {a b : Ty} {x : Expr [] a} : Rel R x x' →
      El (I.ty (.sum a b)) (I.ty (.sum a b)) u (.inl x') → Rel R (.inl (b := b) x) u
  | inr {a b : Ty} {x : Expr [] b} : Rel R x x' →
      El (I.ty (.sum a b)) (I.ty (.sum a b)) u (.inr x') → Rel R (.inr (a := a) x) u
  | con {d : Nat} {x : Expr [] (Decls.body d)} : (I.data.lookup d).isSome = true → Rel R x x' →
      El (I.ty (.data d)) (I.ty (.data d)) u (.app (I.tri (.data d)).con x') → Rel R (.con x) u

/-- `u` does what the value `v` does, for `n` calls. Only the calls in `L` count. -/
def V (L : List Call) (t : Ty) (n : Nat) (v : Expr [] t) (u : Tm) : Prop :=
  I.Rel (fun a b v u => El (I.ty (.fn a b)) (I.ty (.fn a b)) u u ∧
    ∀ k, (_ : k < n) → ∀ x a', IsVal x → V L a k x a' → ∀ c ≤ k, ∀ w, Big L (c + 1) (.app v x) w →
      V L b (k - c) w (.app u a')) v u
termination_by n

variable {I} (G : I.Good)

theorem Rel.map (h : ∀ a b v u, R a b v u → R' a b v u) {v : Expr [] t} (k : I.Rel R v u) : I.Rel R' v u := by
  induction k with
  | int e => exact .int e
  | bool e => exact .bool e
  | unit e => exact .unit e
  | flt e => exact .flt e
  | str e => exact .str e
  | fn r => exact .fn (h _ _ _ _ r)
  | pair a _ _ e x y => exact .pair a x y e
  | inl _ e x => exact .inl x e
  | inr _ e x => exact .inr x e
  | con a _ e x => exact .con a x e

theorem V_fn {v : Expr [] (.fn a b)} : I.V L (.fn a b) n v u ↔ El (I.ty (.fn a b)) (I.ty (.fn a b)) u u ∧
    ∀ k < n, ∀ x a', IsVal x → I.V L a k x a' → ∀ c ≤ k, ∀ w, Big L (c + 1) (.app v x) w →
      I.V L b (k - c) w (.app u a') := by
  rw [V]
  exact ⟨fun h => by cases h with | fn h => exact h, fun h => .fn h⟩

theorem V.self (h : I.V L t n v u) : El (I.ty t) (I.ty t) u u := by
  rw [V] at h
  cases h with
  | fn h => exact h.1
  | int e | bool e | unit e | flt e | str e | pair _ _ _ e | inl _ e | inr _ e | con _ _ e => exact e.left

theorem V.mono (h : I.V L t n v u) (k : m ≤ n) : I.V L t m v u := by
  rw [V] at h ⊢
  exact h.map fun _ _ _ _ r => ⟨r.1, fun i hi => r.2 i (Nat.lt_of_lt_of_le hi k)⟩

include G in
theorem Good.move {t : Ty} {v : Expr [] t} (h : I.V L t n v u) (k : El (I.ty t) (I.ty t) u u') : I.V L t n v u' := by
  induction n using Nat.strongRecOn generalizing t u u' with
  | ind n ih =>
  rw [V] at h ⊢
  cases h with
  | fn h =>
    exact .fn ⟨k.right, fun i hi x a' hx ha c hc w hw =>
      ih _ (by omega) (h.2 i hi x a' hx ha c hc w hw) (k.call (G.closed _) ha.self)⟩
  | int e => exact .int (k.back.then e)
  | bool e => exact .bool (k.back.then e)
  | unit e => exact .unit (k.back.then e)
  | flt e => exact .flt k.right
  | str e => exact .str (k.back.then e)
  | pair a x y e => exact .pair a x y (k.back.then e)
  | inl x e => exact .inl x (k.back.then e)
  | inr x e => exact .inr x (k.back.then e)
  | con a x e => exact .con a x (k.back.then e)

include G in
theorem Good.rep_ok {v : Expr [] t} (hv : IsVal v) (h : I.fits t = true) :
    El (I.ty t) (I.ty t) (I.rep v) (I.rep v) := by
  induction hv with
  | int => exact While.El.intTerm _
  | bool => exact El_bool.2 ⟨_, .refl, .refl⟩
  | unit => simp only [rep, ty]; rw [El_base]; exact ⟨.refl, .refl⟩
  | str => exact G.lit h _
  | flt | lam | recfn => simp [fits] at h
  | pair _ _ hx hy =>
    simp only [fits, Bool.and_eq_true] at h
    exact G.pair h.1.1 (hx h.1.2) (hy h.2)
  | inl _ hx => simp only [fits, Bool.and_eq_true] at h; exact .inl (hx h.1) (G.T _)
  | inr _ hx => simp only [fits, Bool.and_eq_true] at h; exact .inr (G.T _) (hx h.2)
  | con _ hx => exact G.con (G.body h).1 (hx (G.body h).2)

include G in
theorem Good.V_rep {v : Expr [] t} (hv : IsVal v) (h : I.fits t = true) : I.V L t n v (I.rep v) := by
  have r := G.rep_ok hv h
  rw [V]
  induction hv with
  | int => exact .int r
  | bool => exact .bool r
  | unit => exact .unit r
  | str => exact .str r
  | flt | lam | recfn => simp [fits] at h
  | pair a b hx hy =>
    have f := h
    simp only [fits, Bool.and_eq_true] at f
    exact .pair f.1.1 (hx f.1.2 (G.rep_ok a f.1.2)) (hy f.2 (G.rep_ok b f.2)) r
  | inl a hx =>
    have f := h
    simp only [fits, Bool.and_eq_true] at f
    exact .inl (hx f.1 (G.rep_ok a f.1)) r
  | inr a hx =>
    have f := h
    simp only [fits, Bool.and_eq_true] at f
    exact .inr (hx f.2 (G.rep_ok a f.2)) r
  | con a hx => exact .con (G.body h).1 (hx (G.body h).2 (G.rep_ok a (G.body h).2)) r

include G in
/-- A value without functions has only one counterpart. -/
theorem Good.V_fits {v : Expr [] t} (h : I.fits t = true) (k : I.V L t n v u) :
    El (I.ty t) (I.ty t) u (I.rep v) := by
  rw [V] at k
  induction k with
  | int e | bool e | unit e | str e => exact e
  | fn | flt => simp [fits] at h
  | pair a _ _ e hx hy =>
    simp only [fits, Bool.and_eq_true] at h
    exact e.then (G.pair a (hx h.1.2) (hy h.2))
  | inl _ e hx => simp only [fits, Bool.and_eq_true] at h; exact e.then (.inl (hx h.1) (G.T _))
  | inr _ e hx => simp only [fits, Bool.and_eq_true] at h; exact e.then (.inr (G.T _) (hx h.2))
  | con a _ e hx => exact e.then (G.con a (hx (G.body h).2))

include G in
theorem Good.of_rep {v : Expr [] t} (hv : IsVal v) (h : I.fits t = true) (k : El (I.ty t) (I.ty t) u (I.rep v)) :
    I.V L t n v u := G.move (G.V_rep hv h) k.back

omit [Decls] in
theorem _root_.Proof.Lark.Tri.DataOk.inj {s : Tri} (D : s.DataOk X) (cX : Closed X) (hX : El (U 0) (U 0) X X) (tX : Lcore.T X X)
    (hx : El X X x x) (hy : El X X y y) (k : El s.ty s.ty (.app s.con x) (.app s.con y)) : El X X x y := by
  have hk : El (.pi X X) (.pi X X) ((Tm.lam (.var 0)).sub .var) ((Tm.lam (.var 0)).sub .var) :=
    .fn cX tX fun k => .red k (red_lam ..) (red_lam ..)
  have := ((D.beta cX cX hX hk hx).back.then (D.take cX cX hX hk k)).then (D.beta cX cX hX hk hy)
  exact (this.unredl (red_lam ..)).back.unredl (red_lam ..) |>.back

include G in
theorem Good.con_inj (h : (I.data.lookup d).isSome = true)
    (hx : El (I.ty (Decls.body d)) (I.ty (Decls.body d)) x x)
    (hy : El (I.ty (Decls.body d)) (I.ty (Decls.body d)) y y)
    (k : El (I.ty (.data d)) (I.ty (.data d)) (.app (I.tri (.data d)).con x) (.app (I.tri (.data d)).con y)) :
    El (I.ty (Decls.body d)) (I.ty (Decls.body d)) x y := by
  obtain ⟨D, e⟩ := G.triD h
  rw [e] at k
  exact D.inj (G.closed _) (G.U _) (G.T _) hx hy k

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
theorem Good.none_more (h : I.text.isSome = true) (hc : El int int c c) (hr : El (I.ty .str) (I.ty .str) r r)
    (k : El (I.ty .str) (I.ty .str) I.words.none (I.words.more (I.tri (.prod .int .str)) c r)) : False := by
  obtain ⟨i, _, W⟩ := G.words h
  have D := W.tri
  have X := G.closed (.sum .unit (.prod .int .str))
  have hu := star_ok
  have := D.inj X (G.U _) (G.T _) (.inl hu (G.T (.prod .int .str))) (.inr (G.T .unit) (G.pair i hc hr)) k
  replace this := Eq.mp (congrFun (congrFun (El_sum (G.T .unit) (G.T (.prod .int .str))) _) _) this
  rcases this with ⟨_, _, r, r', k⟩ | ⟨_, _, r, r', k⟩
  · cases Red.det r' .refl rfl rfl
  · cases Red.det r .refl rfl rfl

include G in
theorem Good.more_inj (h : I.text.isSome = true) (hc : El int int c c) (hr : El (I.ty .str) (I.ty .str) r r)
    (hc' : El int int c' c') (hr' : El (I.ty .str) (I.ty .str) r' r')
    (k : El (I.ty .str) (I.ty .str) (I.words.more (I.tri (.prod .int .str)) c r)
      (I.words.more (I.tri (.prod .int .str)) c' r')) :
    El int int c c' ∧ El (I.ty .str) (I.ty .str) r r' := by
  obtain ⟨i, _, W⟩ := G.words h
  have D := W.tri
  have X := G.closed (.sum .unit (.prod .int .str))
  have := D.inj X (G.U _) (G.T _) (.inr (G.T .unit) (G.pair i hc hr)) (.inr (G.T .unit) (G.pair i hc' hr')) k
  replace this := Eq.mp (congrFun (congrFun (El_sum (G.T .unit) (G.T (.prod .int .str))) _) _) this
  rcases this with ⟨_, _, r, r', k⟩ | ⟨_, _, r, r', k⟩
  · cases Red.det r .refl rfl rfl
  · cases Red.det r .refl rfl rfl; cases Red.det r' .refl rfl rfl
    exact G.pair_inj i hc hr hc' hr' k

omit [Decls] in
theorem byte_inj {c d : UInt8} (k : El int int (While.intTerm c.toNat) (While.intTerm d.toNat)) : c = d := by
  obtain ⟨z, h, h'⟩ := El_int.1 k
  cases (While.IsInt.lit _).det h
  have := (While.IsInt.lit _).det h'
  exact UInt8.toNat_inj.1 (by omega)

include G in
theorem Good.lit_inj (h : I.text.isSome = true) {s t : List UInt8}
    (k : El (I.ty .str) (I.ty .str) (I.lit s) (I.lit t)) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons d t => exact (G.none_more h (While.El.intTerm _) (G.lit h t) k).elim
  | cons c s ih =>
    cases t with
    | nil => exact (G.none_more h (While.El.intTerm _) (G.lit h s) k.back).elim
    | cons d t =>
      obtain ⟨a, b⟩ := G.more_inj h (While.El.intTerm _) (G.lit h s) (While.El.intTerm _) (G.lit h t) k
      rw [byte_inj a, ih b]

omit [Decls] in
theorem same_sub (σ : Lcore.Tm.Sub) : intSame.sub σ = intSame := closed_sub rfl σ
omit [Decls] in
theorem add_sub (σ : Lcore.Tm.Sub) : intAdd.sub σ = intAdd := closed_sub rfl σ

include G in
theorem Good.cat_lit (h : I.text.isSome = true) (hx : El (I.ty .str) (I.ty .str) x (I.lit s))
    (hy : El (I.ty .str) (I.ty .str) y (I.lit t)) :
    El (I.ty .str) (I.ty .str) (two I.words.cat x y) (I.lit (s ++ t)) := by
  refine (G.cat h hx hy).then ?_
  obtain ⟨i, _, W⟩ := G.words h
  have P := (G.triP i).1
  have T : Closed I.words.ty := closed_sub W.tri.c₁
  clear hx hy
  induction s with
  | nil =>
    have e := inhabited_var (W.eqs _ (.head _))
    obtain ⟨_, e⟩ := e.app (a := I.lit t) (by simp only [T _]; exact G.lit h t)
    have := e.id_inv.1
    simp [T _, closed_sub W.c₁ _, closed_sub W.tri.c₂ _, Tri.none] at this
    exact this
  | cons c s ih =>
    have e := inhabited_var (W.eqs _ (.tail _ (.head _)))
    have e := e.app (a := While.intTerm c.toNat) (While.El.intTerm _)
    have e := e.app (a := I.lit s) (by simp only [T _]; exact G.lit h s)
    obtain ⟨_, e⟩ := e.app (a := I.lit t) (by simp only [T _]; exact G.lit h t)
    have := e.id_inv.1
    simp [T _, closed_sub W.c₁ _, closed_sub W.tri.c₂ _, closed_sub P.c₂ _, Tri.more] at this
    exact El.then this (G.more h (While.El.intTerm _) ih)

include G in
theorem Good.len_lit (h : I.text.isSome = true) (hx : El (I.ty .str) (I.ty .str) x (I.lit s)) :
    El int int (.app I.words.len x) (While.intTerm s.length) := by
  refine (G.len h hx).then ?_
  obtain ⟨i, _, W⟩ := G.words h
  have P := (G.triP i).1
  have T : Closed I.words.ty := closed_sub W.tri.c₁
  clear hx
  induction s with
  | nil =>
    obtain ⟨_, e⟩ := inhabited_var (W.eqs _ (.tail _ (.tail _ (.head _))))
    have := e.id_inv.1
    simp [closed_sub W.c₂ _, closed_sub W.tri.c₂ _, Tri.none] at this
    exact this
  | cons c s ih =>
    have e := inhabited_var (W.eqs _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have e := e.app (a := While.intTerm c.toNat) (While.El.intTerm _)
    obtain ⟨_, e⟩ := e.app (a := I.lit s) (by simp only [T _]; exact G.lit h s)
    have := e.id_inv.1
    simp [closed_sub W.c₂ _, closed_sub W.tri.c₂ _, closed_sub P.c₂ _, Tri.more, add_sub] at this
    refine El.then this ?_
    obtain ⟨z, a, b⟩ := El_int.1 ih
    cases (While.IsInt.lit _).det b
    have := intAdd_ok (σ := .var) (While.IsInt.lit 1) a
    rw [add_sub] at this
    exact El_int.2 ⟨_, this, by simpa [Int.add_comm] using While.IsInt.lit (1 + (s.length : Int))⟩

include G in
theorem Good.same_lit (h : I.text.isSome = true) (hx : El (I.ty .str) (I.ty .str) x (I.lit s))
    (hy : El (I.ty .str) (I.ty .str) y (I.lit t)) :
    El .bool .bool (two I.words.same x y) (bit (s == t)) := by
  refine (G.same_ty h hx hy).then ?_
  obtain ⟨i, _, W⟩ := G.words h
  have P := (G.triP i).1
  have T : Closed I.words.ty := closed_sub W.tri.c₁
  clear hx hy
  induction s generalizing t with
  | nil =>
    cases t with
    | nil =>
      obtain ⟨_, e⟩ := inhabited_var (W.eqs _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      have := e.id_inv.1
      simp [closed_sub W.c₃ _, closed_sub W.tri.c₂ _, Tri.none] at this
      exact this
    | cons d t =>
      have e := inhabited_var (W.eqs _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      have e := e.app (a := While.intTerm d.toNat) (While.El.intTerm _)
      obtain ⟨_, e⟩ := e.app (a := I.lit t) (by simp only [T _]; exact G.lit h t)
      have := e.id_inv.1
      simp [closed_sub W.c₃ _, closed_sub W.tri.c₂ _, closed_sub P.c₂ _, Tri.none, Tri.more] at this
      exact this
  | cons c s ih =>
    cases t with
    | nil =>
      have e := inhabited_var (W.eqs _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
      have e := e.app (a := While.intTerm c.toNat) (While.El.intTerm _)
      obtain ⟨_, e⟩ := e.app (a := I.lit s) (by simp only [T _]; exact G.lit h s)
      have := e.id_inv.1
      simp [closed_sub W.c₃ _, closed_sub W.tri.c₂ _, closed_sub P.c₂ _, Tri.none, Tri.more] at this
      exact this
    | cons d t =>
      have e := inhabited_var (W.eqs _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
      have e := e.app (a := While.intTerm c.toNat) (While.El.intTerm _)
      have e := e.app (a := I.lit s) (by simp only [T _]; exact G.lit h s)
      have e := e.app (a := While.intTerm d.toNat) (While.El.intTerm _)
      obtain ⟨_, e⟩ := e.app (a := I.lit t) (by simp only [T _]; exact G.lit h t)
      have := e.id_inv.1
      simp [closed_sub W.c₃ _, closed_sub W.tri.c₂ _, closed_sub P.c₂ _, Tri.more, same_sub, show ∀ a σ, cons a σ 3 = σ 2 from fun _ _ => rfl] at this
      refine El.then this ?_
      have b := intSame_ok (σ := .var) (While.IsInt.lit c.toNat) (While.IsInt.lit d.toNat)
      rw [same_sub] at b
      have l := red_if (P := .lam .bool) (t := two I.words.same (I.lit s) (I.lit t)) (f := .ff) b
      by_cases q : c = d
      · subst q
        simp at l
        simp only [List.cons_beq_cons, beq_self_eq_true, Bool.true_and]
        exact El.red (ih (t := t)) l .refl
      · have q' : ¬ (c.toNat : Int) = d.toNat := fun k => q (UInt8.toNat_inj.1 (by omega))
        simp [q'] at l
        simp only [List.cons_beq_cons, beq_eq_false_iff_ne.2 q, Bool.false_and]
        exact El.red (El_bool.2 ⟨false, .refl, .refl⟩ : El .bool .bool .ff .ff) l .refl

include G in
theorem Good.both_ok (h : (I.prod.lookup (.str, .str)).isSome = true) (cZ : Closed Z) (hZ : El (Lcore.Tm.U 0) (Lcore.Tm.U 0) Z Z)
    (hk : El (.pi (I.ty .str) (.pi (I.ty .str) Z)) (.pi (I.ty .str) (.pi (I.ty .str) Z)) k k)
    (hx : El (I.ty .str) (I.ty .str) x x) (hy : El (I.ty .str) (I.ty .str) y y)
    (hu : El (I.ty (.prod .str .str)) (I.ty (.prod .str .str)) u (two (I.tri (.prod .str .str)).con x y)) :
    El Z Z (I.both Z k u) (two k x y) := by
  obtain ⟨D, e⟩ := G.triP h
  rw [e] at hu
  exact (D.take (G.closed _) (G.closed _) cZ hZ hk hu).then (D.beta (G.closed _) (G.closed _) cZ hZ hk hx hy)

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
  | str => cases hw; rw [G.lit_inj h k]
  | flt | lam | recfn => simp [fits] at h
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
      obtain ⟨i, f⟩ := G.body h
      cases hx a' f (G.con_inj i (G.rep_ok a f) (G.rep_ok a' f) k); rfl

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

theorem V_of {v : Expr [] t} (h : I.Rel (fun a b v u => El (I.ty (.fn a b)) (I.ty (.fn a b)) u u ∧
    ∀ k, (_ : k < n) → ∀ x a', IsVal x → I.V L a k x a' → ∀ c ≤ k, ∀ w, Big L (c + 1) (.app v x) w →
      I.V L b (k - c) w (.app u a')) v u) : I.V L t n v u := by rw [V]; exact h

theorem V_int {v : Expr [] .int} (h : I.V L .int n v u) : El int int u (I.rep v) := by
  rw [V] at h; cases h with | int e => exact e

theorem V_bool {v : Expr [] .bool} (h : I.V L .bool n v u) : El .bool .bool u (I.rep v) := by
  rw [V] at h; cases h with | bool e => exact e

/-- A call of a function, once the body is understood. -/
theorem Good.call (hf : I.V L (.fn a b) (n - i) f u) (hx : I.V L a (n - j) x u') (hv : IsVal x)
    (h : Big L (k + 1) (.app f x) w) (l : i + j + k + 1 ≤ n) :
    I.V L b (n - (i + j + k + 1)) w (.app u u') := by
  have := (V_fn.1 hf).2 (n - (i + j) - 1) (by omega) x u' hv (hx.mono (by omega)) k (by omega) w h
  rwa [show n - (i + j) - 1 - k = n - (i + j + k + 1) by omega] at this

include G in
theorem Good.says (e : A g t) {K : List Bool} {γ : Subst g []} (h : I.covers K e = true)
    (E : Lcore.Env (I.ctx g K) σ σ) (H : Holds I L n g K γ σ) (B : Big L c (e.erase.subst γ) w)
    (l : c ≤ n) : I.V L t (n - c) w ((I.term e).sub σ) := by
  induction e generalizing K σ n c with
  | litInt z =>
    cases B
    rw [V]; exact .int (El_int.2 ⟨z, While.intTerm_ok σ z, While.IsInt.lit z⟩)
  | litBool b =>
    cases B
    rw [V]; exact .bool (El_bool.2 ⟨b, by simp only [term, While.bit_sub]; exact .refl, .refl⟩)
  | unit => cases B; rw [V]; exact .unit (by rw [El_base]; exact ⟨.refl, .refl⟩)
  | litFlt =>
    cases B
    rw [V]; exact .flt (El_int.2 ⟨0, While.intTerm_ok σ 0, While.intTerm_ok σ 0⟩)
  | litStr s =>
    cases B
    rw [V]; exact .str (by simp only [term, G.lit_sub h]; exact G.lit h s)
  | recfn => simp [covers] at h
  | prim p x hx =>
    cases B with | prim q =>
    cases p with
    | index | slice | chr | scmp => simp [covers] at h
    | len =>
      simp only [covers, Bool.and_eq_true] at h
      have := hx h.2 E H q l
      rw [V] at this ⊢
      cases this with | str e =>
      simp only [term, Tm.sub, closed_sub (G.words h.1).2.2.c₂ _]
      exact .int (G.len_lit h.1 e)
    | cat | same =>
      simp only [covers, Bool.and_eq_true] at h
      have W := G.words h.1
      obtain ⟨D, k⟩ := G.triP W.2.1
      have := hx h.2 E H q l
      rw [V] at this ⊢
      cases this with | pair _ a b e =>
      cases a with | str a =>
      cases b with | str b =>
      simp only [term, both, Tm.sub, closed_sub W.2.2.c₁ _, closed_sub W.2.2.c₃ _, closed_sub D.c₃ _,
        closed_sub W.2.2.tri.c₁ _]
      first
      | exact .str ((G.both_ok W.2.1 (G.closed .str) (G.U .str)
          (.fn ((G.closed _).pi (G.closed _)) (G.T _) fun a => .fn (G.closed _) (G.T _) fun b => G.cat h.1 a b)
          a.left b.left e).then (G.cat_lit h.1 a b))
      | exact .bool ((G.both_ok W.2.1 (G.closed .bool) (G.U .bool)
          (.fn ((G.closed _).pi (G.closed .bool)) (G.T _) fun a => .fn (G.closed .bool) (G.T _) fun b => G.same_ty h.1 a b)
          a.left b.left e).then (G.same_lit h.1 a b))
  | var v =>
    obtain ⟨hv, k⟩ := H _ v h
    obtain ⟨rfl, rfl⟩ := Big.of_val hv B
    exact k
  | lam b ih =>
    have T := G.typed (.lam b) h E
    cases B
    refine V_fn.2 ⟨T, fun k hk x a' hx ha c hc w hw => ?_⟩
    have r := Big.beta_val hx hw
    rw [subst_inst] at r
    have := ih (n := k) h (G.push E ha.self) ((H.mono (by omega)).push hx ha) r hc
    exact G.move this (this.self.unredl .refl |>.redr (red_lam ..))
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
      obtain ⟨v, r, r'⟩ := El_bool.1 (V_bool (hc h.1.1 E H p (by omega)))
      cases IsBool.det (v := true) .refl r'
      have := (hx h.1.2 E H q (by omega))
      exact G.move (this.mono (by omega)) (this.self.redr (red_if r))
    | iteF p q =>
      obtain ⟨v, r, r'⟩ := El_bool.1 (V_bool (hc h.1.1 E H p (by omega)))
      cases IsBool.det (v := false) .refl r'
      have := (hy h.2 E H q (by omega))
      exact G.move (this.mono (by omega)) (this.self.redr (red_if r))
  | arith o x y hx hy =>
    simp only [covers, Bool.and_eq_true] at h
    cases B with
    | arith p q =>
      obtain ⟨z, r, r'⟩ := El_int.1 (V_int (hx h.1 E H p (by omega)))
      obtain ⟨z', s, s'⟩ := El_int.1 (V_int (hy h.2 E H q (by omega)))
      cases (While.IsInt.lit _).det r'
      cases (While.IsInt.lit _).det s'
      rw [V]
      refine .int (El_int.2 ⟨_, ?_, While.IsInt.lit _⟩)
      cases o with
      | add => exact intAdd_ok r s
      | sub => exact intSub_ok r s
      | mul => exact intMul_ok r s
      | div => exact intDiv_ok r s
  | cmp o x y hx hy =>
    simp only [covers, Bool.and_eq_true] at h
    cases B with
    | cmp p q =>
      obtain ⟨z, r, r'⟩ := El_int.1 (V_int (hx h.1 E H p (by omega)))
      obtain ⟨z', s, s'⟩ := El_int.1 (V_int (hy h.2 E H q (by omega)))
      cases (While.IsInt.lit _).det r'
      cases (While.IsInt.lit _).det s'
      rw [V]
      refine .bool (El_bool.2 ⟨_, ?_, .refl⟩)
      cases o with
      | le => exact intLeq_ok r s
      | eq => exact intSame_ok r s
      | lt => exact intLeq_ok (intAdd_ok r (While.intTerm_ok σ 1)) s
  | pair x y hx hy =>
    simp only [covers, Bool.and_eq_true] at h
    have D := (G.triP h.1.1).1
    cases B with
    | pair p q =>
      rename_i i j _ _
      have a := (hx h.1.2 E H p (by omega)).mono (m := n - (i + j)) (by omega)
      have b := (hy h.2 E H q (by omega)).mono (m := n - (i + j)) (by omega)
      have T := G.pair h.1.1 a.self b.self
      rw [V] at a b ⊢
      exact .pair h.1.1 a b (by simpa only [term, Tm.sub, closed_sub D.c₂ _] using T)
  | inl x hx =>
    cases B with
    | inl p =>
      have a := hx h E H p l
      have T := a.self
      rw [V] at a ⊢; exact .inl a (.inl T (G.T _))
  | inr x hx =>
    cases B with
    | inr p =>
      have a := hx h E H p l
      have T := a.self
      rw [V] at a ⊢; exact .inr a (.inr (G.T _) T)
  | con x hx =>
    simp only [covers, Bool.and_eq_true] at h
    have D := (G.triD h.1).1
    cases B with
    | con p =>
      have a := hx h.2 E H p l
      have T := G.con h.1 a.self
      rw [V] at a ⊢
      exact .con h.1 a (by simpa only [term, Tm.sub, closed_sub D.c₂ _] using T)
  | split e b he hb =>
    simp only [covers, Bool.and_eq_true] at h
    obtain ⟨D, k⟩ := G.triP h.1.1
    cases B with
    | split p q =>
      rename_i i _ _ _
      have m := he h.1.2 E H p (by omega)
      rw [V] at m
      cases p.isVal with
      | pair vx vy =>
      cases m with
      | pair _ mx my m =>
      have mx := V_of mx
      have my := V_of my
      have rx := mx.self
      have ry := my.self
      rw [subst_inst₂] at q
      have := hb h.2 (G.push (G.push E rx) ry) (((H.mono (Nat.sub_le _ i)).push vx mx).push vy my) q (by omega)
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
      have m := he h.1.1 E H p (by omega)
      rw [V] at m
      cases p.isVal with
      | inl vx =>
      cases m with
      | inl mx m =>
      simp only [ty] at m
      rw [El_sum (G.T _) (G.T _)] at m
      rcases m with ⟨_, _, r, r', m⟩ | ⟨_, _, r, r', m⟩ <;> cases Red.det r' .refl rfl rfl
      rw [subst_inst] at q
      have := hx h.1.2 (G.push E m.left) ((H.mono (Nat.sub_le _ i)).push vx
        (G.move (V_of mx) m.back)) q (by omega)
      rw [Nat.sub_sub] at this
      exact G.move this (this.self.redr (((r.arg rfl).trans (.one rfl)).trans (red_lam ..)))
    | caseR p q =>
      rename_i i _ _
      have m := he h.1.1 E H p (by omega)
      rw [V] at m
      cases p.isVal with
      | inr vx =>
      cases m with
      | inr mx m =>
      simp only [ty] at m
      rw [El_sum (G.T _) (G.T _)] at m
      rcases m with ⟨_, _, r, r', m⟩ | ⟨_, _, r, r', m⟩ <;> cases Red.det r' .refl rfl rfl
      rw [subst_inst] at q
      have := hy h.2 (G.push E m.left) ((H.mono (Nat.sub_le _ i)).push vx
        (G.move (V_of mx) m.back)) q (by omega)
      rw [Nat.sub_sub] at this
      exact G.move this (this.self.redr (((r.arg rfl).trans (.one rfl)).trans (red_lam ..)))
  | «open» e b he hb =>
    simp only [covers, Bool.and_eq_true] at h
    obtain ⟨D, k⟩ := G.triD h.1.1
    cases B with
    | «open» p q =>
      rename_i i _ _
      have m := he h.1.2 E H p (by omega)
      rw [V] at m
      cases p.isVal with
      | con vx =>
      cases m with
      | con _ mx m =>
      have mx := V_of mx
      have rx := mx.self
      rw [subst_inst] at q
      have := hb h.2 (G.push E rx) ((H.mono (Nat.sub_le _ i)).push vx mx) q (by omega)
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
  refine V_fn.2 ⟨T.left, fun k hk x a' hx ha c hc w hw => ?_⟩
  have r := Big.betaRec_val hx hw
  rw [subst_inst₂] at r
  have := G.says (n := k) b h (G.push (G.push E T.left) ha.self)
    (((H k).push .recfn (ih k hk)).push hx ha) r hc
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
  | _, _, _, .litStr s, e => .prim .same (.pair e (.litStr s))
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
  | str =>
    have := (G.words h).2.1
    simp only [fits] at h
    simp [test, covers, he, h, this]
  | flt | lam | recfn => simp [fits] at h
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
    exact ⟨⟨(G.body h).1, he⟩, hx (G.body h).2 (by simp [covers, Var.place])⟩

open Classical in
include G in
theorem Good.test_ok {v w : Expr [] t} (hv : IsVal v) (hw : IsVal w) (h : I.fits t = true)
    {e : A g t} {γ : Subst g []} (B : Big L i (e.erase.subst γ) w) :
    ∃ j, Big L j ((test v e).erase.subst γ) (.litBool (decide (w = v))) := by
  induction hv generalizing g i with
  | flt | lam | recfn => simp [fits] at h
  | @str s =>
    cases hw with | @str t =>
    have := Big.prim (p := .same) (.pair B (.str (s := s)))
    exact ⟨_, by
      have e : (t == s) = decide ((.litStr t : Expr [] .str) = .litStr s) := by
        by_cases q : t = s <;> simp [q]
      simpa [test, A.erase, Expr.subst, Prim.eval, Expr.fst, Expr.snd, Expr.bytes, e] using this⟩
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
    obtain ⟨_, p⟩ := hx vx (G.body h).2 (e := .var .here) (γ := γ.cons x') (.val vx)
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
    (Holds.push (K := []) (fun _ v => nomatch v) hw (G.of_rep hw h ha)) B (Nat.le_refl _)
  exact .red (V_bool this) (red_lam ..) .refl

omit G in
theorem lives_ok {t : Ty} (h : lives n t = true) : ∃ v : Expr [] t, IsVal v := by
  fun_induction lives n t with
  | case1 => exact ⟨.litInt 0, .int⟩
  | case2 => exact ⟨.litBool true, .bool⟩
  | case3 => exact ⟨.unit, .unit⟩
  | case4 => exact ⟨.litStr [], .str⟩
  | case5 n a b ha hb =>
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨v, k⟩ := ha h; exact ⟨.inl v, .inl k⟩
    · obtain ⟨v, k⟩ := hb h; exact ⟨.inr v, .inr k⟩
  | case6 n a b ha hb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨v, k⟩ := ha h.1; obtain ⟨w, l⟩ := hb h.2; exact ⟨.pair v w, .pair k l⟩
  | case7 n d ih => obtain ⟨v, k⟩ := ih h; exact ⟨.con v, .con k⟩
  | case8 => cases h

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

include G in
/-- A choice between two terms, as a function. -/
theorem Good.choose (hp : El (.pi (I.ty a) .bool) (.pi (I.ty a) .bool) p p)
    (hu : El (I.ty (.fn a b)) (I.ty (.fn a b)) u u) (hv : El (I.ty (.fn a b)) (I.ty (.fn a b)) v v) :
    ∃ r, El (I.ty (.fn a b)) (I.ty (.fn a b)) r r ∧ ∀ x, El (I.ty a) (I.ty a) x x →
      (El .bool .bool (.app p x) .tt → El (I.ty b) (I.ty b) (.app r x) (.app u x)) ∧
      (El .bool .bool (.app p x) .ff → El (I.ty b) (I.ty b) (.app r x) (.app v x)) := by
  let r : Tm := .lam (.boolrec (.lam .bool) (.app u.wk (.var 0)) (.app v.wk (.var 0)) (.app p.wk (.var 0)))
  have R : ∀ x, Red (.app r x) (.boolrec (.lam .bool) (.app u x) (.app v x) (.app p x)) := fun x => by
    have := red_lam (t := .boolrec (.lam .bool) (.app u.wk (.var 0)) (.app v.wk (.var 0)) (.app p.wk (.var 0)))
      (σ := .var) (a := x)
    simpa [r, wk] using this
  refine ⟨r, .fn (G.closed b) (G.T a) fun k => .red
    (.ite (G.call_ty hu k) (G.call_ty hv k) (hp.call (fun _ => rfl) k)) (R _) (R _), fun x hx => ⟨fun q => ?_, fun q => ?_⟩⟩
  · obtain ⟨t, r, r'⟩ := El_bool.1 q
    cases IsBool.det (v := true) .refl r'
    exact .red (G.call_ty hu hx) ((R _).trans (red_if r)) .refl
  · obtain ⟨t, r, r'⟩ := El_bool.1 q
    cases IsBool.det (v := false) .refl r'
    exact .red (G.call_ty hv hx) ((R _).trans (red_if r)) .refl

include G in
theorem Good.const (h : El (I.ty b) (I.ty b) d d) : El (I.ty (.fn a b)) (I.ty (.fn a b)) (.lam d.wk) (.lam d.wk) ∧
    ∀ x, El (I.ty b) (I.ty b) (.app (.lam d.wk) x) d :=
  ⟨.fn (G.closed b) (G.T a) fun _ => .red (by simpa using h) (.one rfl) (.one rfl),
    fun _ => .red (by simpa using h) (.one rfl) .refl⟩

variable (I) in
/-- `Q` can be asked in lcore. -/
def Can (t : Ty) (Q : Tm → Prop) : Prop := ∃ p, El (.pi (I.ty t) .bool) (.pi (I.ty t) .bool) p p ∧
  ∀ x, El (I.ty t) (I.ty t) x x → (Q x → El .bool .bool (.app p x) .tt) ∧ (¬ Q x → El .bool .bool (.app p x) .ff)

omit [Decls] in
theorem _root_.Proof.Lcore.El.tt : El .bool .bool .tt .tt := El_bool.2 ⟨true, .refl, .refl⟩
omit [Decls] in
theorem _root_.Proof.Lcore.El.ff : El .bool .bool .ff .ff := El_bool.2 ⟨false, .refl, .refl⟩

omit [Decls] in
theorem tt_ne_ff : ¬ El .bool .bool .tt .ff := fun h => by
  obtain ⟨v, a, b⟩ := El_bool.1 h
  cases IsBool.det (v := true) .refl a
  cases IsBool.det (v := false) .refl b

omit [Decls] in
theorem tt_or_ff (h : El .bool .bool a a) : El .bool .bool a .tt ∨ El .bool .bool a .ff := by
  obtain ⟨v, r, _⟩ := El_bool.1 h
  cases v with
  | true => exact .inl (El_bool.2 ⟨_, r, .refl⟩)
  | false => exact .inr (El_bool.2 ⟨_, r, .refl⟩)

include G in
theorem Good.yes {Q : Tm → Prop} (h : ∀ x, Q x) : I.Can t Q :=
  let ⟨a, b⟩ := G.const (a := t) (b := .bool) El.tt
  ⟨_, a, fun x _ => ⟨fun _ => b x, fun n => absurd (h x) n⟩⟩

include G in
theorem Good.not (h : I.Can t Q) : I.Can t fun x => ¬ Q x := by
  obtain ⟨p, hp, P⟩ := h
  obtain ⟨a, a'⟩ := G.const (a := t) (b := .bool) El.tt
  obtain ⟨b, b'⟩ := G.const (a := t) (b := .bool) El.ff
  obtain ⟨r, hr, R⟩ := G.choose (b := .bool) hp b a
  exact ⟨r, hr, fun x hx => ⟨fun n => ((R x hx).2 ((P x hx).2 n)).then (a' x), fun n =>
    ((R x hx).1 ((P x hx).1 (Classical.not_not.1 n))).then (b' x)⟩⟩

include G in
theorem Good.and (h : I.Can t Q) (h' : I.Can t Q') : I.Can t fun x => Q x ∧ Q' x := by
  obtain ⟨p, hp, P⟩ := h
  obtain ⟨p', hp', P'⟩ := h'
  obtain ⟨b, b'⟩ := G.const (a := t) (b := .bool) El.ff
  obtain ⟨r, hr, R⟩ := G.choose (b := .bool) hp hp' b
  refine ⟨r, hr, fun x hx => ⟨fun q => ((R x hx).1 ((P x hx).1 q.1)).then ((P' x hx).1 q.2), fun q => ?_⟩⟩
  by_cases c : Q x
  · exact ((R x hx).1 ((P x hx).1 c)).then ((P' x hx).2 fun d => q ⟨c, d⟩)
  · exact ((R x hx).2 ((P x hx).2 c)).then (b' x)

omit [Decls] in
theorem Can.iff (h : I.Can t Q) (k : ∀ x, Q x ↔ Q' x) : I.Can t Q' := by
  rwa [show Q' = Q from funext fun x => propext (k x).symm]

include G in
theorem Good.mem {Q : σ → Tm → Prop} : ∀ {l : List σ}, (∀ s ∈ l, I.Can t (Q s)) → I.Can t fun x => ∀ s ∈ l, Q s x
  | [], _ => G.yes fun _ _ h => by cases h
  | s :: l, h => (G.and (h s (by simp)) (Good.mem (l := l) fun s hs => h s (by simp [hs]))).iff fun x => by simp

include G in
theorem Good.lt {Q : Nat → Tm → Prop} (h : ∀ i, I.Can t (Q i)) : I.Can t fun x => ∀ i < n, Q i x :=
  (G.mem (l := List.range n) fun i _ => h i).iff fun x => by simp

include G in
theorem Good.imp {D : Prop} (h : D → I.Can t Q) : I.Can t fun x => D → Q x := by
  by_cases d : D
  · exact (h d).iff fun x => by simp [d]
  · exact G.yes fun _ k => absurd k d

include G in
/-- A question about the one thing that `D` holds for, if any. -/
theorem Good.one {D : σ → Prop} {Q : σ → Tm → Prop} (u : ∀ s s', D s → D s' → s = s') (h : ∀ s, I.Can t (Q s)) :
    I.Can t fun x => ∀ s, D s → Q s x := by
  by_cases d : ∃ s, D s
  · obtain ⟨s, d⟩ := d
    exact (h s).iff fun x => ⟨fun q s' d' => u s s' d d' ▸ q, fun q => q s d⟩
  · exact G.yes fun _ s k => absurd ⟨s, k⟩ d

include G in
/-- A question about the result of a call. -/
theorem Good.asks (h : I.Can b Q) (hu : El (I.ty a) (I.ty a) u u) : I.Can (.fn a b) fun f => Q (.app f u) := by
  obtain ⟨p, hp, P⟩ := h
  have R : ∀ x, Red (.app (.lam (.app p.wk (.app (.var 0) u.wk))) x) (.app p (.app x u)) := fun x => by
    have := red_lam (t := .app p.wk (.app (.var 0) u.wk)) (σ := .var) (a := x)
    simpa [wk] using this
  exact ⟨.lam (.app p.wk (.app (.var 0) u.wk)), .fn (fun _ => rfl) (G.T _) fun k =>
      .red (hp.call (fun _ => rfl) (G.call_ty k hu)) (R _) (R _),
    fun x hx => ⟨fun q => .red ((P _ (G.call_ty hx hu)).1 q) (R _) .refl,
      fun q => .red ((P _ (G.call_ty hx hu)).2 q) (R _) .refl⟩⟩

include G in
/-- A function in lcore whose result depends on the answers to finitely many questions. -/
theorem Good.tree {Q : σ → Tm → Prop} (hb : El (I.ty b) (I.ty b) d d) {R : Tm → Tm → Prop} :
    ∀ (l : List σ) (K : Tm → Prop), (∀ s ∈ l, I.Can a (Q s)) →
    (∀ x, El (I.ty a) (I.ty a) x x → K x → ∃ r, El (I.ty b) (I.ty b) r r ∧ R x r) →
    ∃ u, El (I.ty (.fn a b)) (I.ty (.fn a b)) u u ∧ ∀ x, El (I.ty a) (I.ty a) x x → K x →
      ∃ y r, K y ∧ (∀ s ∈ l, Q s y ↔ Q s x) ∧ R y r ∧ El (I.ty b) (I.ty b) (.app u x) r
  | [], K, _, h => by
    by_cases c : ∃ x, El (I.ty a) (I.ty a) x x ∧ K x
    · obtain ⟨y, hy, k⟩ := c
      obtain ⟨r, hr, q⟩ := h y hy k
      obtain ⟨p, p'⟩ := G.const (a := a) hr
      exact ⟨_, p, fun x _ _ => ⟨y, r, k, by simp, q, p' x⟩⟩
    · exact ⟨_, (G.const hb).1, fun x hx k => absurd ⟨x, hx, k⟩ c⟩
  | s :: l, K, H, h => by
    have Hl : ∀ s ∈ l, I.Can a (Q s) := fun s hs => H s (by simp [hs])
    obtain ⟨u, hu, U⟩ := Good.tree hb l (fun x => K x ∧ Q s x) Hl fun x hx k => h x hx k.1
    obtain ⟨v, hv, V⟩ := Good.tree hb l (fun x => K x ∧ ¬ Q s x) Hl fun x hx k => h x hx k.1
    obtain ⟨p, hp, P⟩ := H s (by simp)
    obtain ⟨r, hr, R⟩ := G.choose hp hu hv
    refine ⟨r, hr, fun x hx k => ?_⟩
    by_cases c : Q s x
    · obtain ⟨y, r, ky, e, q, z⟩ := U x hx ⟨k, c⟩
      exact ⟨y, r, ky.1, by simpa [ky.2, c] using e, q, ((R x hx).1 ((P x hx).1 c)).then z⟩
    · obtain ⟨y, r, ky, e, q, z⟩ := V x hx ⟨k, c⟩
      exact ⟨y, r, ky.1, by simpa [ky.2, c] using e, q, ((R x hx).2 ((P x hx).2 c)).then z⟩

variable (I) in
/-- Finitely many questions can tell the values in `C` apart, as far as the calls in `L` can. -/
def Told (L : List Call) (N : Nat) (t : Ty) (C : List (Expr [] t)) : Prop :=
  ∃ P : Nat → Expr [] t → Tm → Prop, (∀ n x, I.Can t (P n x)) ∧
    (∀ n x u, n ≤ N → IsVal x → x ∈ C → I.V L t n x u → P n x u) ∧
    ∀ n m x y u, n ≤ N → m ≤ N → IsVal x → IsVal y → x ∈ C → y ∈ C → El (I.ty t) (I.ty t) u u →
      P n x u → P m y u → W L n m x y

variable (I) in
/-- Values that cannot be told apart have a common counterpart. -/
def Shared (L : List Call) (t : Ty) : Prop :=
  ∀ (N : Nat) (S : Nat → Expr [] t → Prop), (∀ n v, S n v → n ≤ N ∧ IsVal v) → (∃ n v, S n v) →
    (∀ n v m w, S n v → S m w → W L n m v w) →
    ∃ u, El (I.ty t) (I.ty t) u u ∧ ∀ n v, S n v → I.V L t n v u

theorem Lift.eq {v w : Expr [] t} (h : Lift R v w) (f : I.fits t = true) (G : I.Good) : v = w := by
  induction h with
  | fn | flt => simp [fits] at f
  | pair _ _ a b => simp only [fits, Bool.and_eq_true] at f; rw [a f.1.2, b f.2]
  | inl _ a => simp only [fits, Bool.and_eq_true] at f; rw [a f.1]
  | inr _ a => simp only [fits, Bool.and_eq_true] at f; rw [a f.2]
  | con _ a => rw [a (G.body f).2]
  | _ => rfl

include G in
theorem Good.shared (h : I.fits t = true) : I.Shared L t := by
  rintro N S hS ⟨n, v, hv⟩ k
  refine ⟨_, G.rep_ok (hS _ _ hv).2 h, fun m w hw => ?_⟩
  have := k _ _ _ _ hw hv
  rw [W] at this
  rw [Lift.eq this h G]
  exact G.V_rep (hS _ _ hv).2 h

include G in
theorem Good.told (h : I.fits t = true) (C : List (Expr [] t)) : I.Told L N t C := by
  have : ∀ v : Expr [] t, ∃ p, El (.pi (I.ty t) .bool) (.pi (I.ty t) .bool) p p ∧ (IsVal v →
      ∀ {w a}, IsVal w → El (I.ty t) (I.ty t) a (I.rep w) →
        (w = v → El .bool .bool (.app p a) .tt) ∧ (w ≠ v → El .bool .bool (.app p a) .ff)) := by
    intro v
    by_cases hv : IsVal v
    · obtain ⟨p, hp, P⟩ := G.test_term hv h
      refine ⟨p, hp, fun _ w a hw ha => ?_⟩
      have := P hw ha
      exact ⟨fun e => by simpa [e, bit] using this, fun e => by simpa [e, bit] using this⟩
    · exact ⟨_, (G.const (b := .bool) El.tt).1, fun k => absurd k hv⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice this
  have c : ∀ x, I.Can t fun u => El .bool .bool (.app (p x) u) .tt := fun x =>
    ⟨p x, (hp x).1, fun u hu => ⟨fun q => q, fun q => (tt_or_ff ((hp x).1.call (fun _ => rfl) hu)).resolve_left q⟩⟩
  refine ⟨fun _ x u => El .bool .bool (.app (p x) u) .tt ∧ ∀ y ∈ C, IsVal y ∧ x ≠ y → ¬ El .bool .bool (.app (p y) u) .tt,
    fun _ x => G.and (c x) (G.mem fun y _ => G.imp fun _ => G.not (c y)), ?_, ?_⟩
  · intro _ x u _ hx _ k
    have k := G.V_fits h k
    exact ⟨((hp x).2 hx hx k).1 rfl, fun y _ hy q => tt_ne_ff (q.back.then (((hp y).2 hy.1 hx k).2 hy.2))⟩
  · intro _ _ x y u _ _ hx hy _ my _ a b
    by_cases e : x = y
    · subst e; exact W.refl hx
    · exact absurd b.1 (a.2 y my ⟨hy, e⟩)

omit [Decls] in
/-- The values of a partial function on a list, as a list. -/
theorem gather {R : σ → τ → Prop} (u : ∀ s t t', R s t → R s t' → t = t') :
    ∀ l : List σ, ∃ C : List τ, ∀ s ∈ l, ∀ t, R s t → t ∈ C
  | [] => ⟨[], fun _ h => by cases h⟩
  | s :: l => by
    obtain ⟨C, h⟩ := gather u l
    by_cases c : ∃ t, R s t
    · obtain ⟨t, r⟩ := c
      refine ⟨t :: C, fun s' hs t' r' => ?_⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · simp [u _ _ _ r r']
      · simp [h s' hs t' r']
    · refine ⟨C, fun s' hs t' r' => ?_⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact absurd ⟨t', r'⟩ c
      · exact h s' hs t' r'

include G in
theorem Good.told_fn (ha : I.Shared L a) (hb : ∀ C, I.Told L N b C) (C : List (Expr [] (.fn a b))) :
    I.Told L N (.fn a b) C := by
  obtain ⟨Cb, hC⟩ := gather (R := fun (q : Call) (w : Expr [] b) => ∃ (x : Expr [] (.fn a b)) (z : Expr [] a) (c : Nat),
    q = ⟨x, z⟩ ∧ Big L c (.app x z) w) (fun q w w' ⟨x, z, c, e, p⟩ ⟨x', z', c', e', p'⟩ => by
      subst e; cases e'; exact p.det p') L
  obtain ⟨P, c, ok, sep⟩ := hb Cb
  have : ∀ s : (Nat × Expr [] a) × (Nat × Expr [] a), ∃ u, W L s.1.1 s.2.1 s.1.2 s.2.2 →
      El (I.ty a) (I.ty a) u u ∧ I.V L a s.1.1 s.1.2 u ∧ I.V L a s.2.1 s.2.2 u := by
    rintro ⟨⟨i, z⟩, ⟨j, z'⟩⟩
    by_cases w : W L i j z z'
    · obtain ⟨u, hu, U⟩ := ha (max i j) (fun n v => (n = i ∧ v = z) ∨ (n = j ∧ v = z'))
        (by rintro n v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨Nat.le_max_left .., w.vals.1⟩
            · exact ⟨Nat.le_max_right .., w.vals.2⟩)
        ⟨i, z, .inl ⟨rfl, rfl⟩⟩
        (by rintro n v m w' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact W.refl w.vals.1
            · exact w
            · exact w.symm
            · exact W.refl w.vals.2)
      exact ⟨u, fun _ => ⟨hu, U _ _ (.inl ⟨rfl, rfl⟩), U _ _ (.inr ⟨rfl, rfl⟩)⟩⟩
    · exact ⟨.star, fun k => absurd k w⟩
  obtain ⟨U, hU⟩ := Classical.axiomOfChoice this
  refine ⟨fun k x f => ∀ i < k, ∀ q ∈ L, ∀ z : Expr [] a, q = ⟨x, z⟩ → ∀ c < i + 1, ∀ w, Big L (c + 1) (.app x z) w →
      ∀ j < N, ∀ q' ∈ L, ∀ s : Expr [] (.fn a b) × Expr [] a, q' = ⟨s.1, s.2⟩ → W L i j z s.2 →
        P (i - c) w (.app f (U ((i, z), (j, s.2)))) ∧ P (i - c) w (.app f (U ((j, s.2), (i, z)))), fun k x => ?_, ?_, ?_⟩
  · refine G.lt fun i => G.mem fun q _ => G.one (fun z z' h h' => by subst h; cases h'; rfl) fun z => G.lt fun c' =>
      G.one (fun _ _ h h' => h.det h') fun w => G.lt fun j => G.mem fun q' _ =>
        G.one (fun s s' h h' => by subst h; cases s; cases s'; cases h'; rfl) fun s => G.imp fun r => ?_
    exact G.and (G.asks (c _ _) (hU ((i, z), (j, s.2)) r).1) (G.asks (c _ _) (hU ((j, s.2), (i, z)) r.symm).1)
  · intro n x u hn hx _ k i hi q hq z e c' hc w p j hj q' _ s _ r
    obtain ⟨h₁, h₂, _⟩ := hU ((i, z), (j, s.2)) r
    obtain ⟨h₁', _, h₃⟩ := hU ((j, s.2), (i, z)) r.symm
    have mw := hC q hq w ⟨x, z, _, e, p⟩
    exact ⟨ok _ _ _ (by omega) p.isVal mw ((V_fn.1 k).2 i hi z _ r.vals.1 h₂ c' (by omega) w p),
      ok _ _ _ (by omega) p.isVal mw ((V_fn.1 k).2 i hi z _ r.vals.1 h₃ c' (by omega) w p)⟩
  · intro n m x y u hn hm hx hy _ _ hu p p'
    rw [W]
    refine .fn hx hy fun k hk j hj z z' r c' hc d hd w w' q q' => ?_
    have mz := q.called hx r.vals.1
    have mz' := q'.called hy r.vals.2
    -- Both have been asked with the same term.
    exact sep _ _ _ _ _ (by omega) (by omega) q.isVal q'.isVal (hC _ mz _ ⟨x, z, _, rfl, q⟩) (hC _ mz' _ ⟨y, z', _, rfl, q'⟩)
      (G.call_ty hu (hU ((k, z), (j, z')) r).1)
      (p k hk _ mz z rfl c' (by omega) w q j (by omega) _ mz' (y, z') rfl r).1
      (p' j hj _ mz' z' rfl d (by omega) w' q' k (by omega) _ mz (x, z) rfl r.symm).2

include G in
theorem Good.shared_fn (ha : ∀ N C, I.Told L N a C) (hb : I.Shared L b) (d : ∃ d, El (I.ty b) (I.ty b) d d) :
    I.Shared L (.fn a b) := by
  intro N S hS _ hW
  obtain ⟨d, hd⟩ := d
  obtain ⟨Ca, hC⟩ := gather (R := fun (q : Call) (z : Expr [] a) => ∃ x : Expr [] (.fn a b), q = ⟨x, z⟩)
    (fun q z z' ⟨x, e⟩ ⟨x', e'⟩ => by subst e; cases e'; rfl) L
  obtain ⟨P, c, ok, sep⟩ := ha N Ca
  let F (u : Tm) (r : Nat) (w : Expr [] b) : Prop := ∃ n v k x c, S n v ∧ k < n ∧ IsVal x ∧ c ≤ k ∧
    Big L (c + 1) (.app v x) w ∧ r = k - c ∧ P k x u
  obtain ⟨u, hu, U⟩ := G.tree (a := a) (Q := fun (s : Nat × Call) u => ∀ p : Expr [] (.fn a b) × Expr [] a,
      s.2 = ⟨p.1, p.2⟩ → P s.1 p.2 u) (R := fun u r => ∀ n w, F u n w → I.V L b n w r) hd
    ((List.range N).flatMap fun k => L.map fun q => (k, q)) (fun _ => True)
    (fun s _ => G.one (fun s s' h h' => by rw [h] at h'; cases s; cases s'; cases h'; rfl) fun p => c _ _) (by
      intro u hu _
      by_cases e : ∃ n w, F u n w
      · obtain ⟨r, hr, k⟩ := hb N (F u) (by
          rintro n w ⟨m, v, k, x, c, s, hk, hx, hc, p, rfl, _⟩
          have := (hS _ _ s).1
          exact ⟨by omega, p.isVal⟩) e (by
          rintro _ w _ w' ⟨n, v, k, x, c, s, hk, hx, hc, p, rfl, q⟩ ⟨n', v', k', x', c', s', hk', hx', hc', p', rfl, q'⟩
          have l := (hS _ _ s).1
          have l' := (hS _ _ s').1
          exact (hW _ _ _ _ s s').call hk hk' (sep _ _ _ _ u (by omega) (by omega) hx hx'
            (hC _ (p.called (hS _ _ s).2 hx) _ ⟨_, rfl⟩) (hC _ (p'.called (hS _ _ s').2 hx') _ ⟨_, rfl⟩) hu q q') hc hc' p p')
        exact ⟨r, hr, k⟩
      · exact ⟨d, hd, fun n w h => absurd ⟨n, w, h⟩ e⟩)
  refine ⟨u, hu, fun n v s => V_fn.2 ⟨hu, fun k hk x a' hx h c hc w p => ?_⟩⟩
  obtain ⟨l, hv⟩ := hS _ _ s
  have m := p.called hv hx
  obtain ⟨y, r, _, e, q, z⟩ := U a' h.self trivial
  have o := ok k x a' (by omega) hx (hC _ m _ ⟨_, rfl⟩) h
  have o := (e (k, ⟨v, x⟩) (by simp only [List.mem_flatMap, List.mem_range, List.mem_map]; exact ⟨k, by omega, _, m, rfl⟩)).2
    (fun p' e' => by cases p'; cases e'; exact o) (v, x) rfl
  exact G.move (q _ _ ⟨n, v, k, x, c, s, hk, hx, hc, p, rfl, o⟩) z.back

include G in
theorem Good.table_all (h : I.fits t = true ∨ I.param t = true) : (∀ N C, I.Told L N t C) ∧ I.Shared L t := by
  induction t with
  | fn a b iha ihb =>
    have h : I.param (.fn a b) = true := h.resolve_left (by simp [fits])
    simp only [param, Bool.and_eq_true, Bool.or_eq_true] at h
    have a := iha h.1
    have b := ihb (.inr h.2)
    exact ⟨fun N => G.told_fn a.2 (b.1 N), G.shared_fn a.1 b.2 (G.default h.2)⟩
  | _ =>
    have h : I.fits _ = true := h.elim id fun h => by
      simp only [param, Bool.and_eq_true] at h; exact h.1
    exact ⟨fun N => G.told h, G.shared h⟩

include G in
/-- For the calls in `L`, every value that can be a parameter has a counterpart. -/
theorem Good.table {v : Expr [] t} (hv : IsVal v) (h : I.param t = true) (L : List Call) (n : Nat) :
    ∃ u, I.V L t n v u := by
  obtain ⟨u, _, k⟩ := (G.table_all (.inr h)).2 n (fun m w => m = n ∧ w = v)
    (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, hv⟩) ⟨n, v, rfl, rfl⟩
    (by rintro _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact W.refl hv)
  exact ⟨u, k _ _ ⟨rfl, rfl⟩⟩

include G in
theorem Good.counterpart {v : Expr [] t} (hv : IsVal v) (h : I.holds t = true) (L : List Call) (n : Nat) :
    ∃ u, I.V L t n v u := by
  induction hv with
  | int => exact ⟨_, G.V_rep .int rfl⟩
  | bool => exact ⟨_, G.V_rep .bool rfl⟩
  | unit => exact ⟨_, G.V_rep .unit rfl⟩
  | flt => exact ⟨While.intTerm 0, V_of (.flt (While.El.intTerm 0))⟩
  | str => exact ⟨_, G.V_rep .str h⟩
  | lam => exact G.table .lam h L n
  | recfn => exact G.table .recfn h L n
  | pair _ _ hx hy =>
    simp only [holds, Bool.and_eq_true] at h
    obtain ⟨x, a⟩ := hx h.1.2
    obtain ⟨y, b⟩ := hy h.2
    have T := G.pair h.1.1 a.self b.self
    rw [V] at a b
    exact ⟨_, V_of (.pair h.1.1 a b T)⟩
  | inl _ hx =>
    simp only [holds, Bool.and_eq_true] at h
    obtain ⟨x, a⟩ := hx h.1
    have T := a.self
    rw [V] at a
    exact ⟨_, V_of (.inl a (.inl T (G.T _)))⟩
  | inr _ hx =>
    simp only [holds, Bool.and_eq_true] at h
    obtain ⟨x, a⟩ := hx h.2
    have T := a.self
    rw [V] at a
    exact ⟨_, V_of (.inr a (.inr (G.T _) T))⟩
  | con _ hx =>
    simp only [holds, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨x, a⟩ := hx (G.whole h.2)
    have T := G.con h.1 a.self
    rw [V] at a
    exact ⟨_, V_of (.con h.1 a T)⟩

variable (I) in
/-- Theorems can speak of these types: functions with a plain result. -/
def speaks : Ty → Bool
  | .fn a b => I.holds a && speaks b
  | t       => I.fits t

variable (I) in
/-- `e` has a total value, and `u` does what it does for `n` calls in `L`. -/
def Does (L : List Call) (n : Nat) (e : Expr [] t) (u : Tm) : Prop := ∃ v, Ev e v ∧ Tot t v ∧ I.V L t n v u

variable (I) in
/-- `e` has a total value, and `u` does what it does, whatever is called besides `M`. -/
def Knows (M : List Call) (e : Expr [] t) (u : Tm) : Prop :=
  ∃ v, Ev e v ∧ Tot t v ∧ ∀ L, M ⊆ L → ∀ n, I.V L t n v u

theorem Knows.mono {M N : List Call} {e : Expr [] t} (h : I.Knows M e u) (k : M ⊆ N) : I.Knows N e u :=
  let ⟨v, a, b, c⟩ := h
  ⟨v, a, b, fun L l => c L fun _ m => l (k m)⟩

/-- The calls that `e x` needs, once and for all. -/
theorem calls {e : Expr [] (.fn a b)} (h : Ev e v) (tv : Tot (.fn a b) v) (hx : IsVal x) (tx : Tot a x) :
    ∃ (N : List Call) (c : Nat), ∀ L, N ⊆ L → ∀ {n u a'}, I.V L (.fn a b) (n + c) v u → I.V L a (n + c) x a' →
      I.Does L n (.app e x) (.app u a') := by
  obtain ⟨w, ew, tw⟩ := tv x hx tx
  obtain ⟨N, c, B⟩ := Big.of_ev ew
  obtain ⟨c, rfl⟩ := B.app_pos
  refine ⟨N, c + 1, fun L l {n u a'} q r => ⟨w, Checker.Ev.app h (.val hx) ew, tw, ?_⟩⟩
  have := (V_fn.1 q).2 (n + c) (by omega) x _ hx (r.mono (by omega)) c (by omega) w (B.mono l)
  rwa [Nat.add_sub_cancel] at this

theorem ev_det {e v w : Expr [] t} (h : Ev e v) (k : Ev e w) : v = w := by
  obtain ⟨_, _, a⟩ := Big.of_ev h
  obtain ⟨_, _, b⟩ := Big.of_ev k
  exact a.det b

include G in
/-- It is enough to have counterparts for any given calls. -/
theorem Good.same {t : Ty} {l r : Expr [] t} (h : I.speaks t = true)
    (H : ∀ N n, ∃ L, N ⊆ L ∧ ∃ u u', El (I.ty t) (I.ty t) u u' ∧ I.Does L n l u ∧ I.Does L n r u') :
    Same t l r := by
  induction t with
  | fn a b _ ih =>
    simp only [speaks, Bool.and_eq_true] at h
    intro x hx tx
    obtain ⟨_, _, _, _, _, ⟨v, ev, tv, _⟩, ⟨w, ew, tw, _⟩⟩ := H [] 0
    obtain ⟨N₁, n₁, c₁⟩ := calls (I := I) ev tv hx tx
    obtain ⟨N₂, n₂, c₂⟩ := calls (I := I) ew tw hx tx
    refine ih h.2 fun N n => ?_
    obtain ⟨L, s, u, u', k, ⟨v', ev', _, q⟩, ⟨w', ew', _, q'⟩⟩ :=
      H (N ++ (N₁ ++ N₂)) (n + n₁ + n₂)
    cases ev_det ev ev'; cases ev_det ew ew'
    simp only [List.append_subset] at s
    obtain ⟨a', ha⟩ := G.counterpart hx h.1 L (n + n₁ + n₂)
    exact ⟨L, s.1, _, _, G.call_ty k ha.self, c₁ L s.2.1 (q.mono (by omega)) (ha.mono (by omega)),
      c₂ L s.2.2 (q'.mono (by omega)) (ha.mono (by omega))⟩
  | _ =>
    obtain ⟨_, _, _, _, k, ⟨v, e, _, q⟩, ⟨w, e', _, q'⟩⟩ := H [] 0
    have h : I.fits _ = true := h
    exact ⟨v, e, G.rep_inj e'.1 e.1 h
      ((G.V_fits h q').back.then (k.back.then (G.V_fits h q))) ▸ e'⟩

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
    obtain ⟨N, _, c⟩ := calls (I := I) ev tv (x := .litBool true) .bool trivial
    obtain ⟨N', _, c'⟩ := calls (I := I) ev tv (x := .litBool false) .bool trivial
    refine G.same ht fun L n => ⟨L ++ (M ++ (N ++ N')), by simp, ?_⟩
    have s : M ⊆ L ++ (M ++ (N ++ N')) := by intro _ h; simp [h]
    have s₁ : N ⊆ L ++ (M ++ (N ++ N')) := by intro _ h; simp [h]
    have s₂ : N' ⊆ L ++ (M ++ (N ++ N')) := by intro _ h; simp [h]
    have l := c _ s₁ (n := n) (q _ s _) (a' := .tt) (G.V_rep (t := .bool) .bool rfl)
    have r := c' _ s₂ (n := n) (q _ s _) (a' := .ff) (G.V_rep (t := .bool) .bool rfl)
    refine ⟨_, _, ?_, l, r⟩
    have := G.quest_ok (σ := .var) (t := t) (l := .app u .tt) (r := .app u .ff)
      (by rw [id]; exact l.choose_spec.2.2.self)
      (by rw [id]; exact r.choose_spec.2.2.self) (by rwa [id])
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

/-- Text in lcore: a datatype with a function for `+`, `string_length` and `==`, and proofs of what
they do. -/
structure Letters where
  parts : Parts
  cat   : Proven
  len   : Proven
  same  : Proven
  eqs   : List Proven

def Letters.words (l : Letters) : Words := ⟨l.parts.tri, l.cat.term, l.len.term, l.same.term⟩

/-- All datatypes and pairs that a program needs, and text. -/
structure Book where
  data : List (Nat × Parts)
  prod : List ((Ty × Ty) × Parts)
  /-- Datatypes whose values hold no functions. -/
  plain : List Nat
  /-- Datatypes where all values have a counterpart. -/
  whole : List Nat
  text : Option Letters

def Book.interp (B : Book) : Interp :=
  ⟨B.data.map fun (d, p) => (d, p.tri), B.prod.map fun (d, p) => (d, p.tri), B.plain, B.whole,
    B.text.map (·.words)⟩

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
    p.closed && p.ty.type == U 0 && p.con.type == p.tri.conTy X &&
      p.elim.type == p.tri.elimTy X && p.eq.type == p.tri.eqTy X) &&
  (B.prod.all fun ((a, b), p) =>
    let X := I.ty a
    let Y := I.ty b
    p.closed && p.ty.type == U 0 && p.con.type == p.tri.conTy₂ X Y &&
      p.elim.type == p.tri.elimTy₂ X Y && p.eq.type == p.tri.eqTy₂ X Y) &&
  (B.plain.all fun d => I.fits (Decls.body d)) && (B.whole.all fun d => I.holds (Decls.body d)) &&
  B.text.all fun l =>
    let X := I.ty (.sum .unit (.prod .int .str))
    let s := l.words
    let p := l.parts
    (I.prod.lookup (.int, .str)).isSome && (I.prod.lookup (.str, .str)).isSome &&
      p.closed && p.ty.type == U 0 && p.con.type == p.tri.conTy X &&
      p.elim.type == p.tri.elimTy X && p.eq.type == p.tri.eqTy X &&
      Lark.closed s.cat && Lark.closed s.len && Lark.closed s.same &&
      l.cat.type == .pi s.ty (.pi s.ty s.ty) && l.len.type == .pi s.ty int &&
      l.same.type == .pi s.ty (.pi s.ty .bool) &&
      l.eqs.map (·.type) == s.eqs (I.tri (.prod .int .str))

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
  obtain ⟨h, ht⟩ := h
  constructor
  · intro d s hs
    obtain ⟨p, m, rfl⟩ := lookup_map hs
    obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, t⟩, k⟩, l⟩, q⟩ := h.1.1.1 _ m
    exact ⟨a, b, c, p.ty.is t, p.con.is k, p.elim.is l, p.eq.holds q⟩
  · exact h.1.2 _
  · exact h.2 _
  · intro a b s hs
    obtain ⟨p, m, rfl⟩ := lookup_map hs
    obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, t⟩, k⟩, l⟩, q⟩ := h.1.1.2 _ m
    exact ⟨a, b, c, p.ty.is t, p.con.is k, p.elim.is l, p.eq.holds q⟩
  · intro s hs
    cases k : B.text with
    | none => simp [interp, k] at hs
    | some l =>
      simp only [k, Option.all_some, Bool.and_eq_true, beq_iff_eq] at ht
      simp only [interp, k, Option.map_some, Option.some.injEq] at hs
      subst hs
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i, j⟩, c⟩, t⟩, k⟩, l'⟩, q⟩, c₁⟩, c₂⟩, c₃⟩, t₁⟩, t₂⟩, t₃⟩, e⟩ := ht
      refine ⟨i, j, ⟨c.1.1, c.1.2, c.2, l.parts.ty.is t, l.parts.con.is k, l.parts.elim.is l', l.parts.eq.holds q⟩,
        c₁, c₂, c₃, l.cat.is t₁, l.len.is t₂, l.same.is t₃, fun X hX => ?_⟩
      rw [← e] at hX
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hX
      exact p.holds rfl

/-- The questions that must be answered for the theorems `Ts` about the program `e`. -/
def Book.questions (B : Book) (ps : List Plan) (Ts : List Thm) (e : A [] t) :
    Option (List Tm) :=
  if B.check then B.interp.questions (fun _ _ => .any) [] [] [] ps Ts e else none

/-- If lcore has accepted a proof of every question, then the theorems are true when the program
runs. -/
theorem Book.theorems_true (B : Book) {ps Ts qs} {e : A [] t}
    (h : B.questions ps Ts e = some qs)
    (hq : ∀ q ∈ qs, ∃ p : Proven, p.type = q) :
    Runs (fun vs => ∀ T ∈ Ts, T.True vs) e .id [] := by
  unfold questions at h
  split at h
  · rename_i c
    exact (B.good c).questions_ok h (fun q m => let ⟨p, e⟩ := hq q m; p.holds e)
      (M := []) (fun _ _ v => nomatch v) trivial (fun _ _ _ _ v => nomatch v)
      ⟨rfl, fun _ _ _ h => by simp at h⟩
  · cases h

end Proof.Lark
