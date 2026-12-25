import Lark.Proof.CEK
import Lark.Proof.Checker

/-!
# Functions that always terminate

`total e` accepts a function if every call it makes is to a function already accepted, or to
itself with a part of one of its own arguments. `total_ok` says that such a function gives a
value for every argument.

`Tot t v` is what is proved, by recursion on the type: a function is total if it gives a total
value for every total argument. A pair is total if both its parts are, and a value of a datatype
if the functions in it are. The latter cannot be a recursion on the type, since a datatype may
hold values of its own type, so it is one on the value (`Leaves`). There the functions may not
themselves take or give a datatype that holds functions. `Decls.funs` says for which datatypes
this is kept track of. In the others a function may be anything.

`Info` is what is known of the variables.
-/

namespace Proof.Lark.Checker

variable [Decls]

/-- `e` computes to the value `v`. The name makes room for one rule per construction below. -/
abbrev Ev (e v : Expr [] t) : Prop := Proof.Ev e v

namespace Ev

theorem app {f v : Expr [] (.fn a b)} {x y : Expr [] a} {w : Expr [] b}
    (hf : Ev f v) (hx : Ev x y) (h : Ev (.app v y) w) : Ev (.app f x) w :=
  ⟨h.1, (hf.2.within (C := (.app · x)) .app₁).trans <|
    (hx.2.within (C := .app v) (.app₂ hf.1)).trans h.2⟩

theorem letE {e v : Expr [] a} {b : Expr [a] t} (he : Ev e v) (h : Ev (b.inst v) w) :
    Ev (.letE e b) w :=
  ⟨h.1, (he.2.within (C := (.letE · b)) .letE).trans (.step (.letV he.1) h.2)⟩

theorem ite {c : Expr [] .bool} {x y : Expr [] t} {b : Bool} (hc : Ev c (.litBool b))
    (h : Ev (if b then x else y) w) : Ev (.ite c x y) w := by
  refine ⟨h.1, (hc.2.within (C := (.ite · x y)) .ite).trans ?_⟩
  cases b
  · exact .step .iteF h.2
  · exact .step .iteT h.2

theorem prim {p : Prim a b} {x v : Expr [] a} (h : Ev x v) : Ev (.prim p x) (p.eval v) :=
  ⟨p.eval_isVal v, (h.2.within (C := .prim p) .prim).trans (.step (.primV h.1) .refl)⟩

theorem arith {f : Int → Int → Int} {x y : Expr [] .int} (hx : Ev x (.litInt m))
    (hy : Ev y (.litInt n)) : Ev (.arith f x y) (.litInt (f m n)) :=
  ⟨.int, (hx.2.within (C := (.arith f · y)) .arith₁).trans <|
    (hy.2.within (C := .arith f _) (.arith₂ .int)).trans (.step .arithV .refl)⟩

theorem cmp {f : Int → Int → Bool} {x y : Expr [] .int} (hx : Ev x (.litInt m))
    (hy : Ev y (.litInt n)) : Ev (.cmp f x y) (.litBool (f m n)) :=
  ⟨.bool, (hx.2.within (C := (.cmp f · y)) .cmp₁).trans <|
    (hy.2.within (C := .cmp f _) (.cmp₂ .int)).trans (.step .cmpV .refl)⟩

theorem pair {x v : Expr [] a} {y w : Expr [] b} (hx : Ev x v) (hy : Ev y w) :
    Ev (.pair x y) (.pair v w) :=
  ⟨.pair hx.1 hy.1, (hx.2.within (C := (.pair · y)) .pair₁).trans
    (hy.2.within (C := .pair v) (.pair₂ hx.1))⟩

theorem inl {x v : Expr [] a} (h : Ev x v) : Ev (.inl (b := b) x) (.inl v) :=
  ⟨.inl h.1, h.2.within .inl⟩

theorem inr {x v : Expr [] b} (h : Ev x v) : Ev (.inr (a := a) x) (.inr v) :=
  ⟨.inr h.1, h.2.within .inr⟩

theorem con {x v : Expr [] (Decls.body d)} (h : Ev x v) : Ev (.con x) (.con v) :=
  ⟨.con h.1, h.2.within .con⟩

theorem split {e : Expr [] (.prod a b)} {k : Expr [b, a] t} (he : Ev e (.pair x y))
    (h : Ev (k.inst₂ y x) w) : Ev (.split e k) w := by
  obtain ⟨⟨hx, hy⟩, hr⟩ := he
  exact ⟨h.1, (hr.within (C := (.split · k)) .split).trans (.step (.splitV ‹_› ‹_›) h.2)⟩

theorem caseL {e : Expr [] (.sum a b)} {l : Expr [a] t} {r : Expr [b] t} (he : Ev e (.inl x))
    (h : Ev (l.inst x) w) : Ev (.case e l r) w := by
  obtain ⟨⟨hx⟩, hr⟩ := he
  exact ⟨h.1, (hr.within (C := (.case · l r)) .case).trans (.step (.caseL ‹_›) h.2)⟩

theorem caseR {e : Expr [] (.sum a b)} {l : Expr [a] t} {r : Expr [b] t} (he : Ev e (.inr x))
    (h : Ev (r.inst x) w) : Ev (.case e l r) w := by
  obtain ⟨⟨hx⟩, hr⟩ := he
  exact ⟨h.1, (hr.within (C := (.case · l r)) .case).trans (.step (.caseR ‹_›) h.2)⟩

theorem «open» {e : Expr [] (.data d)} {b : Expr [Decls.body d] t} (he : Ev e (.con x))
    (h : Ev (b.inst x) w) : Ev (.open e b) w := by
  obtain ⟨⟨hx⟩, hr⟩ := he
  exact ⟨h.1, (hr.within (C := (.open · b)) .open).trans (.step (.openV ‹_›) h.2)⟩

end Ev

/-! ## Total values -/

/-- A value of this type is not itself a function. -/
def _root_.Proof.Lark.Ty.plain : Ty → Bool
  | .fn _ _ => false
  | _       => true

/-- The type has nothing to do with datatypes that hold functions. -/
def _root_.Proof.Lark.Ty.clean : Ty → Bool
  | .fn a b | .prod a b | .sum a b => a.clean && b.clean
  | .data d                        => !Decls.funs d
  | _                              => true

/-- The functions in a value of this type neither take nor give a datatype that holds functions. -/
def _root_.Proof.Lark.Ty.opens : Ty → Bool
  | .fn a b              => a.clean && b.clean
  | .prod a b | .sum a b => a.opens && b.opens
  | _                    => true

/-- The functions in a value of the datatype `d` are known to be total. -/
def opened (d : Nat) : Bool := Decls.funs d && (Decls.body d).opens

/-- A value of this type has no functions in it that anything is known about. -/
def _root_.Proof.Lark.Ty.first : Ty → Bool
  | .fn _ _              => false
  | .prod a b | .sum a b => a.first && b.first
  | .data d              => !opened d
  | _                    => true

/-- `Tot`, when nothing is said of what is inside a datatype. -/
def Tot₀ : (t : Ty) → Expr [] t → Prop
  | .fn a b,   v => ∀ x, IsVal x → Tot₀ a x → ∃ w, Ev (.app v x) w ∧ Tot₀ b w
  | .prod a b, v => ∀ x y, v = .pair x y → Tot₀ a x ∧ Tot₀ b y
  | .sum a b,  v => (∀ x, v = .inl x → Tot₀ a x) ∧ ∀ y, v = .inr y → Tot₀ b y
  | _,         _ => True

/-- The functions in a value are total. -/
inductive Leaves : {t : Ty} → Expr [] t → Prop
  | fn   : Tot₀ (.fn a b) v → Leaves v
  | base : t.first = true → Leaves (t := t) v
  | pair : Leaves x → Leaves y → Leaves (.pair x y)
  | inl  : Leaves x → Leaves (.inl x)
  | inr  : Leaves y → Leaves (.inr y)
  | con {x : Expr [] (Decls.body d)} : Leaves x → Leaves (.con x)

/-- `v` gives a total value for every total argument, and so do the functions in it. -/
def Tot : (t : Ty) → Expr [] t → Prop
  | .fn a b,   v => ∀ x, IsVal x → Tot a x → ∃ w, Ev (.app v x) w ∧ Tot b w
  | .prod a b, v => ∀ x y, v = .pair x y → Tot a x ∧ Tot b y
  | .sum a b,  v => (∀ x, v = .inl x → Tot a x) ∧ ∀ y, v = .inr y → Tot b y
  | .data d,   v => opened d = true → Leaves v
  | _,         _ => True

theorem Tot.first : ∀ {t : Ty}, t.first = true → ∀ v : Expr [] t, Tot t v
  | .prod _ _, h, _ => by
    simp only [Ty.first, Bool.and_eq_true] at h
    exact fun x y _ => ⟨Tot.first h.1 x, Tot.first h.2 y⟩
  | .sum _ _, h, _ => by
    simp only [Ty.first, Bool.and_eq_true] at h
    exact ⟨fun x _ => Tot.first h.1 x, fun y _ => Tot.first h.2 y⟩
  | .data _, h, _ => fun h' => by simp [Ty.first, h'] at h
  | .fn _ _, h, _ => by cases h
  | .int, _, _ | .float, _, _ | .bool, _, _ | .str, _, _ | .unit, _, _ => trivial

theorem Tot.pair {x : Expr [] a} {y : Expr [] b} (hx : Tot a x) (hy : Tot b y) :
    Tot (.prod a b) (.pair x y) := fun _ _ h => by cases h; exact ⟨hx, hy⟩

theorem Tot.inl {x : Expr [] a} (h : Tot a x) : Tot (.sum a b) (.inl x) :=
  ⟨fun _ e => by cases e; exact h, fun _ e => by cases e⟩

theorem Tot.inr {y : Expr [] b} (h : Tot b y) : Tot (.sum a b) (.inr y) :=
  ⟨fun _ e => (by cases e), fun _ e => by cases e; exact h⟩

theorem Tot.clean : ∀ {t : Ty}, t.clean = true → ∀ v : Expr [] t, Tot t v ↔ Tot₀ t v
  | .fn a b, h, v => by
    simp only [Ty.clean, Bool.and_eq_true] at h
    simp only [Tot, Tot₀, Tot.clean h.1, Tot.clean h.2]
  | .prod a b, h, v => by
    simp only [Ty.clean, Bool.and_eq_true] at h
    simp only [Tot, Tot₀, Tot.clean h.1, Tot.clean h.2]
  | .sum a b, h, v => by
    simp only [Ty.clean, Bool.and_eq_true] at h
    simp only [Tot, Tot₀, Tot.clean h.1, Tot.clean h.2]
  | .data d, h, v => by
    simp only [Ty.clean, Bool.not_eq_true'] at h
    simp [Tot, Tot₀, opened, h]
  | .int, _, _ | .float, _, _ | .bool, _, _ | .str, _, _ | .unit, _, _ => Iff.rfl

theorem Tot.leaves : ∀ {t : Ty}, t.opens = true → ∀ {v : Expr [] t}, IsVal v → Tot t v → Leaves v
  | .fn _ _, h, v, _, tv => by
    simp only [Ty.opens] at h
    exact .fn ((Tot.clean (by simpa only [Ty.clean] using h) v).1 tv)
  | .prod _ _, h, _, hv, tv => by
    simp only [Ty.opens, Bool.and_eq_true] at h
    cases hv with
    | pair hx hy => exact .pair ((tv _ _ rfl).1.leaves h.1 hx) ((tv _ _ rfl).2.leaves h.2 hy)
  | .sum _ _, h, _, hv, tv => by
    simp only [Ty.opens, Bool.and_eq_true] at h
    cases hv with
    | inl hx => exact .inl ((tv.1 _ rfl).leaves h.1 hx)
    | inr hx => exact .inr ((tv.2 _ rfl).leaves h.2 hx)
  | .data d, _, _, _, tv => by
    cases hd : opened d with
    | false => exact .base (by simp [Ty.first, hd])
    | true => exact tv hd
  | .int, _, _, _, _ | .float, _, _, _, _ | .bool, _, _, _, _ | .str, _, _, _, _
  | .unit, _, _, _, _ => .base rfl

theorem Leaves.tot : ∀ {t : Ty}, t.opens = true → ∀ {v : Expr [] t}, Leaves v → Tot t v
  | .fn _ _, h, v, l => by
    simp only [Ty.opens] at h
    refine (Tot.clean (by simpa only [Ty.clean] using h) v).2 ?_
    cases l with
    | fn t => exact t
    | base h => cases h
  | .prod _ _, h, _, l => by
    simp only [Ty.opens, Bool.and_eq_true] at h
    cases l with
    | base h => exact .first h _
    | pair hx hy => exact .pair (hx.tot h.1) (hy.tot h.2)
  | .sum _ _, h, _, l => by
    simp only [Ty.opens, Bool.and_eq_true] at h
    cases l with
    | base h => exact .first h _
    | inl hx => exact .inl (hx.tot h.1)
    | inr hx => exact .inr (hx.tot h.2)
  | .data _, _, _, l => fun _ => l
  | .int, _, _, _ | .float, _, _, _ | .bool, _, _, _ | .str, _, _, _ | .unit, _, _, _ => trivial

theorem Tot.con {x : Expr [] (Decls.body d)} (hv : IsVal x) (hx : Tot _ x) :
    Tot (.data d) (.con x) := fun h => by
  simp only [opened, Bool.and_eq_true] at h
  exact .con (hx.leaves h.2 hv)

theorem Tot.opened {x : Expr [] (Decls.body d)} (h : opened d = true)
    (hx : Tot (.data d) (.con x)) : Tot _ x := by
  cases hx h with
  | base h' => simp [Ty.first, h] at h'
  | con l =>
    simp only [Checker.opened, Bool.and_eq_true] at h
    exact l.tot h.2

/-- After `k` more arguments comes one that has to be smaller than `N`. -/
def Rec : Nat → Nat → (t : Ty) → Expr [] t → Prop
  | 0,     N, .fn a b, v =>
      ∀ x, IsVal x → Tot a x → x.size < N → ∃ w, Ev (.app v x) w ∧ Tot b w
  | k + 1, N, .fn a b, v =>
      ∀ x, IsVal x → Tot a x → ∃ w, Ev (.app v x) w ∧ Rec k N b w
  | _,     _, t,       v => Tot t v

/-- What is known about the value of a variable. -/
inductive Info
  | any
  | total
  /-- At most as large as the argument the recursion is on. With `true` it is also total. -/
  | le (tot : Bool)
  /-- Smaller than that argument. -/
  | lt (tot : Bool)
  /-- The function being defined, after which `k` arguments remain before the smaller one. -/
  | self (k : Nat)
  deriving DecidableEq

def Info.Ok (N : Nat) (v : Expr [] t) : Info → Prop
  | .any    => True
  | .total  => Tot t v
  | .le b   => v.size ≤ N ∧ (b = true → Tot t v)
  | .lt b   => v.size < N ∧ (b = true → Tot t v)
  | .self k => Rec k N t v

def Info.known : Info → Bool
  | .total       => true
  | .le b | .lt b => b
  | _            => false

def Info.small : Info → Bool
  | .lt _ => true
  | _     => false

/-- The information says that the value is total. -/
def Info.tot (t : Ty) (i : Info) : Bool := t.first || i.known

theorem Info.known_ok {i : Info} {v : Expr [] t} (h : i.known = true) (hi : i.Ok N v) : Tot t v := by
  cases i with
  | total => exact hi
  | le b | lt b => exact hi.2 h
  | any | self => cases h

theorem Info.tot_ok {i : Info} {v : Expr [] t} (h : i.tot t = true) (hi : i.Ok N v) : Tot t v := by
  simp only [Info.tot, Bool.or_eq_true] at h
  exact h.elim (Tot.first · v) (known_ok · hi)

theorem Info.small_ok {i : Info} {v : Expr [] t} (h : i.small = true) (hi : i.Ok N v) :
    v.size < N := by
  cases i with
  | lt b => exact hi.1
  | _ => cases h

/-- Known to be total, if `b`. -/
def Info.when (b : Bool) : Info := if b then .total else .any

theorem Info.when_ok {b : Bool} {v : Expr [] t} (h : b = true → Tot t v) : (Info.when b).Ok N v := by
  cases b with
  | false => trivial
  | true => exact h rfl

/-- What is known about a part. With `b`, a part of something total is total. -/
def Info.part (b : Bool) : Info → Info
  | .le t | .lt t => .lt (t && b)
  | i             => .when (i.known && b)

theorem Info.part_ok {i : Info} {v : Expr [] t} {w : Expr [] s} (hi : i.Ok N v)
    (h : w.size < v.size) (hb : b = true → Tot t v → Tot s w) : (i.part b).Ok N w := by
  cases i with
  | le t | lt t =>
    refine ⟨by have := hi.1; omega, fun e => ?_⟩
    rw [Bool.and_eq_true] at e
    exact hb e.2 (hi.2 e.1)
  | any | total | self =>
    refine when_ok fun e => ?_
    rw [Bool.and_eq_true] at e
    exact hb e.2 (known_ok e.1 hi)

abbrev Infos (g : Ctx) := ∀ t, Var g t → Info

def Infos.cons (i : Info) (I : Infos g) : Infos (s :: g)
  | _, .here    => i
  | _, .there v => I _ v

/-- What is known when it is one of the two. -/
def Info.join (t : Ty) (i j : Info) : Info := if i = j then i else .when (i.tot t && j.tot t)

/-- What is known about the value of `e`, if it is certain that there is one. -/
def tot : {g : Ctx} → {t : Ty} → Infos g → A g t → Option Info
  | _, _, _, .litInt _ | _, _, _, .litFlt | _, _, _, .litBool _ | _, _, _, .litStr _
  | _, _, _, .unit => some .any
  | _, _, I, .var v => some (I _ v)
  | _, _, I, .lam (b := b) e => match tot (I.cons .total) e with
    | some i => if i.tot b then some .total else none
    | none   => none
  | _, _, _, .recfn _ => none
  | _, _, I, .app (a := a) f x => match tot I f, tot I x with
    | some (.self 0),       some i => if i.tot a && i.small then some .total else none
    | some (.self (k + 1)), some i => if i.tot a then some (.self k) else none
    | some j,               some i => if j.known && i.tot a then some .total else none
    | _,                    _      => none
  | _, _, I, .letE e b => match tot I e with
    | some i => tot (I.cons i) b
    | none   => none
  | _, t, I, .ite c x y => match tot I c, tot I x, tot I y with
    | some _, some i, some j => some (i.join t j)
    | _,      _,      _      => none
  | _, _, I, .prim _ x => (tot I x).map fun _ => .any
  | _, _, I, .arith _ x y | _, _, I, .cmp _ x y => match tot I x, tot I y with
    | some _, some _ => some .any
    | _,      _      => none
  | _, _, I, .pair (a := a) (b := b) x y => match tot I x, tot I y with
    | some i, some j => some (.when (i.tot a && j.tot b))
    | _,      _      => none
  | _, _, I, .inl (a := a) x => (tot I x).map fun i => .when (i.tot a)
  | _, _, I, .inr (b := b) x => (tot I x).map fun i => .when (i.tot b)
  | _, _, I, .con (d := d) x => (tot I x).map fun i => .when (i.tot (Decls.body d))
  | _, _, I, .split e b => match tot I e with
    | some i => tot ((I.cons (i.part true)).cons (i.part true)) b
    | none   => none
  | _, t, I, .case e x y => match tot I e with
    | some i => match tot (I.cons (i.part true)) x, tot (I.cons (i.part true)) y with
      | some i, some j => some (i.join t j)
      | _,      _      => none
    | none   => none
  | _, _, I, .open (d := d) e b => match tot I e with
    | some i => tot (I.cons (i.part (opened d))) b
    | none   => none
  | _, _, I, .ann e _ | _, _, I, .at e _ => tot I e

/-- The variables have values, about which `I` is right. -/
def Infos.Ok (N : Nat) (I : Infos g) (γ : Subst g []) : Prop :=
  ∀ t v, IsVal (γ t v) ∧ (I t v).Ok N (γ t v)

theorem Infos.Ok.cons {I : Infos g} {γ : Subst g []} (h : I.Ok N γ) {v : Expr [] s} {i : Info}
    (hv : IsVal v) (hi : i.Ok N v) : (I.cons i).Ok N (γ.cons v) := by
  intro t x
  cases x with
  | here => exact ⟨hv, hi⟩
  | there x => exact h _ x

theorem Info.join_ok {i j : Info} {v : Expr [] t} (h : i.Ok N v ∨ j.Ok N v) :
    (i.join t j).Ok N v := by
  unfold Info.join
  split
  · next e => subst e; exact h.elim id id
  · refine Info.when_ok fun e => ?_
    rw [Bool.and_eq_true] at e
    exact h.elim (tot_ok e.1) (tot_ok e.2)

theorem tot_ok : ∀ {g : Ctx} {t : Ty} (e : A g t) {I : Infos g} {γ : Subst g []} {i : Info},
    I.Ok N γ → tot I e = some i → ∃ v, Ev (e.erase.subst γ) v ∧ i.Ok N v := by
  intro g t e
  induction e with
  | litInt n => intro _ _ _ _ h; cases h; exact ⟨_, .val .int, trivial⟩
  | litFlt => intro _ _ _ _ h; cases h; exact ⟨_, .val .flt, trivial⟩
  | litBool n => intro _ _ _ _ h; cases h; exact ⟨_, .val .bool, trivial⟩
  | litStr n => intro _ _ _ _ h; cases h; exact ⟨_, .val .str, trivial⟩
  | unit => intro _ _ _ _ h; cases h; exact ⟨_, .val .unit, trivial⟩
  | var v => intro I γ i hγ h; cases h; exact ⟨_, .val (hγ _ v).1, (hγ _ v).2⟩
  | lam e ih =>
    intro I γ i hγ h
    simp only [tot] at h
    split at h
    · next j hj =>
      split at h
      · next ht =>
        cases h
        refine ⟨_, .val .lam, fun x hx tx => ?_⟩
        obtain ⟨w, hw, hi⟩ := ih (hγ.cons (i := .total) hx tx) hj
        exact ⟨w, .step (.beta hx) (by rw [subst_inst]; exact hw), Info.tot_ok ht hi⟩
      · cases h
    · cases h
  | recfn e => intro _ _ _ _ h; cases h
  | app f x ihf ihx =>
    intro I γ i hγ h
    simp only [tot] at h
    split at h
    · next hf hx =>
      split at h
      · next ht =>
        cases h
        simp only [Bool.and_eq_true] at ht
        obtain ⟨v, hv, tv⟩ := ihf hγ hf
        obtain ⟨y, hy, iy⟩ := ihx hγ hx
        obtain ⟨w, hw, tw⟩ := tv y hy.1 (Info.tot_ok ht.1 iy) (Info.small_ok ht.2 iy)
        exact ⟨w, .app hv hy hw, tw⟩
      · cases h
    · next hf hx =>
      split at h
      · next ht =>
        cases h
        obtain ⟨v, hv, tv⟩ := ihf hγ hf
        obtain ⟨y, hy, iy⟩ := ihx hγ hx
        obtain ⟨w, hw, tw⟩ := tv y hy.1 (Info.tot_ok ht iy)
        exact ⟨w, .app hv hy hw, tw⟩
      · cases h
    · next hf hx =>
      split at h
      · next ht =>
        cases h
        rw [Bool.and_eq_true] at ht
        obtain ⟨v, hv, iv⟩ := ihf hγ hf
        obtain ⟨y, hy, iy⟩ := ihx hγ hx
        obtain ⟨w, hw, tw⟩ := Info.known_ok ht.1 iv y hy.1 (Info.tot_ok ht.2 iy)
        exact ⟨w, .app hv hy hw, tw⟩
      · cases h
    · cases h
  | letE e b ihe ihb =>
    intro I γ i hγ h
    simp only [tot] at h
    split at h
    · next he =>
      obtain ⟨v, hv, iv⟩ := ihe hγ he
      obtain ⟨w, hw, iw⟩ := ihb (hγ.cons hv.1 iv) h
      exact ⟨w, .letE hv (by rw [subst_inst]; exact hw), iw⟩
    · cases h
  | ite c x y ihc ihx ihy =>
    intro I γ i hγ h
    simp only [tot] at h
    split at h
    · next hc hx hy =>
      cases h
      obtain ⟨v, hv, -⟩ := ihc hγ hc
      obtain ⟨b, rfl⟩ : ∃ b, v = .litBool b := by cases hv.1; exact ⟨_, rfl⟩
      cases b
      · obtain ⟨w, hw, iw⟩ := ihy hγ hy
        exact ⟨w, .ite hv hw, Info.join_ok (.inr iw)⟩
      · obtain ⟨w, hw, iw⟩ := ihx hγ hx
        exact ⟨w, .ite hv hw, Info.join_ok (.inl iw)⟩
    · cases h
  | prim p x ih =>
    intro I γ i hγ h
    simp only [tot, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, rfl⟩ := h
    obtain ⟨v, hv, -⟩ := ih hγ hx
    exact ⟨_, .prim hv, trivial⟩
  | arith o x y ihx ihy =>
    intro I γ i hγ h
    simp only [tot] at h
    split at h
    · next hx hy =>
      cases h
      obtain ⟨v, hv, -⟩ := ihx hγ hx
      obtain ⟨w, hw, -⟩ := ihy hγ hy
      obtain ⟨m, rfl⟩ : ∃ m, v = .litInt m := by cases hv.1; exact ⟨_, rfl⟩
      obtain ⟨n, rfl⟩ : ∃ n, w = .litInt n := by cases hw.1; exact ⟨_, rfl⟩
      exact ⟨_, .arith hv hw, trivial⟩
    · cases h
  | cmp o x y ihx ihy =>
    intro I γ i hγ h
    simp only [tot] at h
    split at h
    · next hx hy =>
      cases h
      obtain ⟨v, hv, -⟩ := ihx hγ hx
      obtain ⟨w, hw, -⟩ := ihy hγ hy
      obtain ⟨m, rfl⟩ : ∃ m, v = .litInt m := by cases hv.1; exact ⟨_, rfl⟩
      obtain ⟨n, rfl⟩ : ∃ n, w = .litInt n := by cases hw.1; exact ⟨_, rfl⟩
      exact ⟨_, .cmp hv hw, trivial⟩
    · cases h
  | pair x y ihx ihy =>
    intro I γ i hγ h
    simp only [tot] at h
    split at h
    · next hx hy =>
      cases h
      obtain ⟨v, hv, iv⟩ := ihx hγ hx
      obtain ⟨w, hw, iw⟩ := ihy hγ hy
      refine ⟨_, .pair hv hw, Info.when_ok fun e => ?_⟩
      rw [Bool.and_eq_true] at e
      exact .pair (Info.tot_ok e.1 iv) (Info.tot_ok e.2 iw)
    · cases h
  | inl x ih =>
    intro I γ i hγ h
    simp only [tot, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, rfl⟩ := h
    obtain ⟨v, hv, iv⟩ := ih hγ hx
    exact ⟨_, .inl hv, Info.when_ok fun e => .inl (Info.tot_ok e iv)⟩
  | inr x ih =>
    intro I γ i hγ h
    simp only [tot, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, rfl⟩ := h
    obtain ⟨v, hv, iv⟩ := ih hγ hx
    exact ⟨_, .inr hv, Info.when_ok fun e => .inr (Info.tot_ok e iv)⟩
  | con x ih =>
    intro I γ i hγ h
    simp only [tot, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, rfl⟩ := h
    obtain ⟨v, hv, iv⟩ := ih hγ hx
    exact ⟨_, .con hv, Info.when_ok fun e => .con hv.1 (Info.tot_ok e iv)⟩
  | split e b ihe ihb =>
    intro I γ i hγ h
    simp only [tot] at h
    split at h
    · next j he =>
      obtain ⟨v, hv, iv⟩ := ihe hγ he
      obtain ⟨x, y, hx, hy, rfl⟩ : ∃ x y, IsVal x ∧ IsVal y ∧ v = .pair x y := by
        cases hv.1; exact ⟨_, _, ‹_›, ‹_›, rfl⟩
      have ix : (j.part true).Ok N x :=
        Info.part_ok iv (by simp only [Expr.size]; omega) fun _ t => (t _ _ rfl).1
      have iy : (j.part true).Ok N y :=
        Info.part_ok iv (by simp only [Expr.size]; omega) fun _ t => (t _ _ rfl).2
      obtain ⟨w, hw, iw⟩ := ihb ((hγ.cons hx ix).cons hy iy) h
      exact ⟨w, .split hv (by rw [subst_inst₂]; exact hw), iw⟩
    · cases h
  | case e l r ihe ihl ihr =>
    intro I γ i hγ h
    simp only [tot] at h
    split at h
    · next j he =>
      split at h
      · next hl hr =>
        cases h
        obtain ⟨v, hv, iv⟩ := ihe hγ he
        obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ :
            (∃ x, IsVal x ∧ v = .inl x) ∨ ∃ x, IsVal x ∧ v = .inr x := by
          cases hv.1
          · exact .inl ⟨_, ‹_›, rfl⟩
          · exact .inr ⟨_, ‹_›, rfl⟩
        · have ix : (j.part true).Ok N x :=
            Info.part_ok iv (by simp only [Expr.size]; omega) fun _ t => t.1 _ rfl
          obtain ⟨w, hw, iw⟩ := ihl (hγ.cons hx ix) hl
          exact ⟨w, .caseL hv (by rw [subst_inst]; exact hw), Info.join_ok (.inl iw)⟩
        · have ix : (j.part true).Ok N x :=
            Info.part_ok iv (by simp only [Expr.size]; omega) fun _ t => t.2 _ rfl
          obtain ⟨w, hw, iw⟩ := ihr (hγ.cons hx ix) hr
          exact ⟨w, .caseR hv (by rw [subst_inst]; exact hw), Info.join_ok (.inr iw)⟩
      · cases h
    · cases h
  | «open» e b ihe ihb =>
    intro I γ i hγ h
    simp only [tot] at h
    split at h
    · next j he =>
      obtain ⟨v, hv, iv⟩ := ihe hγ he
      obtain ⟨x, hx, rfl⟩ : ∃ x, IsVal x ∧ v = .con x := by cases hv.1; exact ⟨_, ‹_›, rfl⟩
      have ix : (j.part (opened _)).Ok N x :=
        Info.part_ok iv (by simp only [Expr.size]; omega) .opened
      obtain ⟨w, hw, iw⟩ := ihb (hγ.cons hx ix) h
      exact ⟨w, .open hv (by rw [subst_inst]; exact hw), iw⟩
    · cases h
  | ann e _ ih => intro I γ i hγ h; exact ih hγ h
  | «at» e _ ih => intro I γ i hγ h; exact ih hγ h

/-! ## Recursive functions -/

/-- The expression without its outermost annotations. -/
def bare : A g t → A g t
  | .ann e _ | .at e _ => bare e
  | e                  => e

theorem bare_ok : (e : A g t) → (bare e).erase = e.erase
  | .ann e _ | .at e _ => bare_ok e
  | .litInt _ | .litFlt | .litBool _ | .litStr _ | .unit | .var _ | .lam _ | .recfn _ | .app _ _
  | .letE _ _ | .ite _ _ _ | .prim _ _ | .arith _ _ _ | .cmp _ _ _ | .pair _ _ | .inl _ | .inr _
  | .con _ | .split _ _ | .case _ _ _ | .open _ _ => rfl

/-- `e` is a function where argument number `k` is the one that gets smaller. -/
def peel : Nat → {g : Ctx} → {t : Ty} → Infos g → A g t → Bool
  | 0,     _, _, I, .lam (b := b) e => match tot (I.cons (.le true)) e with
    | some i => i.tot b
    | none   => false
  | k + 1, _, _, I, .lam e => peel k (I.cons .total) (bare e)
  | _,     _, _, _, _ => false

theorem peel_ok : ∀ (k : Nat) {g : Ctx} {t : Ty} {e : A g t} {I : Infos g} {γ : Subst g []},
    (∀ M < N, I.Ok M γ) → peel k I e = true → ∃ v, Ev (e.erase.subst γ) v ∧ Rec k N t v := by
  intro k
  induction k with
  | zero =>
    intro g t e I γ hγ h
    cases e with
    | lam e =>
      simp only [peel] at h
      split at h
      · next i hi =>
        refine ⟨_, .val .lam, fun x hx tx hN => ?_⟩
        obtain ⟨w, hw, iw⟩ := tot_ok e ((hγ _ hN).cons (i := .le true) hx ⟨Nat.le_refl _, fun _ => tx⟩) hi
        exact ⟨w, .step (.beta hx) (by rw [subst_inst]; exact hw), Info.tot_ok h iw⟩
      · cases h
    | _ => simp [peel] at h
  | succ k ih =>
    intro g t e I γ hγ h
    cases e with
    | lam e =>
      refine ⟨_, .val .lam, fun x hx tx => ?_⟩
      obtain ⟨w, hw, rw'⟩ := ih (fun M hM => (hγ M hM).cons (i := .total) hx tx) h
      rw [bare_ok] at hw
      exact ⟨w, .step (.beta hx) (by rw [subst_inst]; exact hw), rw'⟩
    | _ => simp [peel] at h

/-- `fn f(x₀)…(xₙ) = e` where every call of `f` in `e` has a smaller argument number `k`. -/
def dec : Nat → Infos g → A (a :: .fn a b :: g) b → Bool
  | 0,     I, e => match tot ((I.cons (.self 0)).cons (.le true)) e with
    | some i => i.tot b
    | none   => false
  | k + 1, I, e => peel k ((I.cons (.self (k + 1))).cons .total) (bare e)

/-- If the function works for every size of argument number `k`, it is total. -/
theorem Rec.tot : ∀ {k : Nat} {t : Ty} {v : Expr [] t}, (∀ N, Rec k N t v) → Tot t v
  | 0,     .fn _ _, _, h => fun x hx tx => h (x.size + 1) x hx tx (Nat.lt_succ_self _)
  | k + 1, .fn _ _, _, h => fun x hx tx => by
    obtain ⟨w, hw, -⟩ := h 0 x hx tx
    refine ⟨w, hw, Rec.tot (k := k) fun N => ?_⟩
    obtain ⟨w', hw', r⟩ := h N x hx tx
    exact hw.unique hw' ▸ r
  | k, .int, _, h | k, .float, _, h | k, .bool, _, h | k, .str, _, h | k, .unit, _, h
  | k, .prod _ _, _, h | k, .sum _ _, _, h | k, .data _, _, h => by cases k <;> exact h 0

theorem dec_ok {k : Nat} {I : Infos g} {γ : Subst g []} {e : A (a :: .fn a b :: g) b}
    (hγ : ∀ N, I.Ok N γ) (h : dec k I e = true) :
    Tot (.fn a b) ((Expr.recfn e.erase).subst γ) := by
  refine Rec.tot (k := k) fun N => ?_
  induction N using Nat.strongRecOn with
  | ind N ih =>
    cases k with
    | zero =>
      simp only [dec] at h
      split at h
      · next i hi =>
        intro x hx tx hN
        obtain ⟨w, hw, iw⟩ := tot_ok e
          (((hγ _).cons (i := .self 0) .recfn (ih _ hN)).cons (i := .le true) hx
            ⟨Nat.le_refl _, fun _ => tx⟩) hi
        exact ⟨w, .step (.betaRec hx) (by rw [subst_inst₂]; exact hw), Info.tot_ok h iw⟩
      · cases h
    | succ k =>
      intro x hx tx
      obtain ⟨w, hw, r⟩ := peel_ok (N := N) k
        (fun M hM => ((hγ M).cons (i := .self (k + 1)) .recfn (ih M hM)).cons (i := .total) hx tx) h
      rw [bare_ok] at hw
      exact ⟨w, .step (.betaRec hx) (by rw [subst_inst₂]; exact hw), r⟩

/-- The number of arguments. -/
def _root_.Proof.Lark.Ty.arity : Ty → Nat
  | .fn _ b => b.arity + 1
  | _       => 0

/-- The function always terminates. `some (some k)` says that it is recursive and that
argument number `k` gets smaller. -/
def total (I : Infos g) (e : A g t) : Option (Option Nat) :=
  match bare e with
  | .recfn (b := b) e => ((List.range (b.arity + 1)).find? (dec · I e)).map some
  | e                 => match tot I e with
    | some i => if i.tot t then some none else none
    | none   => none

/-- An accepted function has a value, and that value is total. -/
theorem total_ok {I : Infos g} {γ : Subst g []} {e : A g t} (hγ : ∀ N, I.Ok N γ)
    (h : total I e = some k) : ∃ v, Ev (e.erase.subst γ) v ∧ Tot t v := by
  rw [← bare_ok]
  unfold total at h
  split at h
  · next e' he =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨k, hk, -⟩ := h
    rw [he]
    exact ⟨_, .val .recfn, dec_ok hγ (k := k) (by have := List.find?_some hk; exact this)⟩
  · split at h
    · next i hi =>
      split at h
      · next ht =>
        obtain ⟨v, hv, iv⟩ := tot_ok (bare e) (hγ 0) hi
        exact ⟨v, hv, Info.tot_ok ht iv⟩
      · cases h
    · cases h

end Proof.Lark.Checker
