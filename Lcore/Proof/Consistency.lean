import Lcore.Proof.Model

/-!
# The type theory of lcore is consistent

Every rule in `Lcore/Proof/TypeTheory.lean` holds in the model (`sound`). In the model `Empty` is
empty, so no closed term has type `Empty` (`consistent`).
-/

namespace Proof.Lcore
open Tm

/-! The substitutions are computed to the form `cons … (cons … (comp … shift))`. -/

@[local simp] theorem cons_shift : cons (var 0) shift = var := by funext i; cases i <;> rfl
@[local simp] theorem cons_eta (σ : Sub) : cons (σ 0) (comp shift σ) = σ := by
  funext i; cases i <;> rfl
attribute [local simp] up_eq natStep wStep isProp

/-! ## The rules in the model, without a context -/

theorem El.app (h : El (pi A B) (pi A' B') f g) (k : El A A' a a') :
    El (B.inst a) (B'.inst a') (.app f a) (.app g a') := by
  rw [(bind_inv h.ty).2.2] at h
  exact h a a' k

theorem El.lam (h : T A A')
    (k : ∀ a a', El A A' a a' → El (B.inst a) (B'.inst a') (.app f a) (.app g a')) :
    El (pi A B) (pi A' B') f g := by
  have t : T (pi A B) (pi A' B') := mk_bind (fun _ _ => id) h fun a a' ha => (k a a' ha).ty
  rw [(bind_inv t).2.2]
  exact k

/-- `P` and `Q` give the same type for the same element. The types need not be in a universe. -/
def Fib (A A' P Q : Tm) : Prop := ∀ {a a'}, El A A' a a' → T (.app P a) (.app Q a')

theorem Fib.fam (h : Fib A A' P Q) (k : El A A' a a') : T (.app P a) (.app Q a') := h k

theorem El.pair (t : T (sig A B) (sig A' B')) (h : El A A' (fst p) (fst q))
    (k : El (B.inst (fst p)) (B'.inst (fst q)) (snd p) (snd q)) : El (sig A B) (sig A' B') p q := by
  rw [(bind_inv t).2.2]
  exact ⟨h, k⟩

theorem El.sig_inv (h : El (sig A B) (sig A' B') p q) :
    El A A' (fst p) (fst q) ∧ El (B.inst (fst p)) (B'.inst (fst q)) (snd p) (snd q) := by
  rw [(bind_inv h.ty).2.2] at h
  exact h

theorem Red.one (h : step a = some b) : Red a b := .head h .refl

theorem El.natrec (hP : Fib nat nat P Q)
    (hz : El (.app P .zero) (.app Q .zero) z z') (hs : El (natStep P) (natStep Q) s s')
    (hn : El nat nat n n') :
    El (.app P n) (.app Q n') (.natrec X z s n) (.natrec X' z' s' n') := by
  rw [El_base] at hn
  have N : ∀ {a b}, NatR a b → El nat nat a b := fun h => by rw [El_base]; exact h
  induction hn with
  | zero h h' =>
    refine (hz.red ((h.arg rfl).trans (.one rfl)) ((h'.arg rfl).trans (.one rfl))).cast
      (hP.fam (N (.zero .refl h'))) (hP.fam (N (.zero h h')))
  | succ h h' r ih =>
    have := (hs.app (N r)).app (by simpa using ih)
    simp at this
    exact (this.red ((h.arg rfl).trans (.one rfl)) ((h'.arg rfl).trans (.one rfl))).cast
      (hP.fam (N (.succ .refl h' r))) (hP.fam (N (.succ h h' r)))

theorem El.boolrec (hP : Fib bool bool P Q)
    (ht : El (.app P .tt) (.app Q .tt) t t') (hf : El (.app P .ff) (.app Q .ff) f f')
    (hb : El bool bool b b') :
    El (.app P b) (.app Q b') (.boolrec X t f b) (.boolrec X' t' f' b') := by
  rw [El_base] at hb
  have N : ∀ {a b}, baseR .bool a b → El bool bool a b := fun h => by rw [El_base]; exact h
  rcases hb with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact (ht.red ((h.arg rfl).trans (.one rfl)) ((h'.arg rfl).trans (.one rfl))).cast
      (hP.fam (N (.inl ⟨.refl, h'⟩))) (hP.fam (N (.inl ⟨h, h'⟩)))
  · exact (hf.red ((h.arg rfl).trans (.one rfl)) ((h'.arg rfl).trans (.one rfl))).cast
      (hP.fam (N (.inr ⟨.refl, h'⟩))) (hP.fam (N (.inr ⟨h, h'⟩)))

theorem El.unitrec (hP : Fib unit unit P Q)
    (hp : El (.app P .star) (.app Q .star) p p') (hs : El unit unit s s') :
    El (.app P s) (.app Q s') (.unitrec X p s) (.unitrec X' p' s') := by
  rw [El_base] at hs
  have N : ∀ {a b}, baseR .unit a b → El unit unit a b := fun h => by rw [El_base]; exact h
  obtain ⟨h, h'⟩ := hs
  exact (hp.red ((h.arg rfl).trans (.one rfl)) ((h'.arg rfl).trans (.one rfl))).cast
    (hP.fam (N ⟨.refl, h'⟩)) (hP.fam (N ⟨h, h'⟩))

theorem El.inl (h : El A A' a a') (k : T B B') : El (.sum A B) (.sum A' B') (.inl a) (.inl a') := by
  rw [El_sum h.ty k]; exact .inl ⟨_, _, .refl, .refl, h⟩

theorem El.inr (k : T A A') (h : El B B' b b') : El (.sum A B) (.sum A' B') (.inr b) (.inr b') := by
  rw [El_sum k h.ty]; exact .inr ⟨_, _, .refl, .refl, h⟩

theorem El.case (hP : Fib (.sum A B) (.sum A' B') P Q)
    (hl : El (pi A (.app P.wk (.inl (var 0)))) (pi A' (.app Q.wk (.inl (var 0)))) l l')
    (hr : El (pi B (.app P.wk (.inr (var 0)))) (pi B' (.app Q.wk (.inr (var 0)))) r r')
    (hs : El (.sum A B) (.sum A' B') s s') :
    El (.app P s) (.app Q s') (.case X l r s) (.case X' l' r' s') := by
  have ⟨tA, tB⟩ := sum_inv hs.ty
  have hs' := hs
  rw [El_sum tA tB] at hs
  rcases hs with ⟨a, a', h, h', k⟩ | ⟨a, a', h, h', k⟩
  · have := hl.app k
    simp at this
    exact (this.red ((h.arg rfl).trans (.one rfl)) ((h'.arg rfl).trans (.one rfl))).cast
      (hP.fam ((k.inl tB).redr h')) (hP.fam hs')
  · have := hr.app k
    simp at this
    exact (this.red ((h.arg rfl).trans (.one rfl)) ((h'.arg rfl).trans (.one rfl))).cast
      (hP.fam ((El.inr tA k).redr h')) (hP.fam hs')

/-- Recursion one step down in a tree. -/
theorem El.wstep (hs : El (wStep A B P) (wStep A' B' Q) s s') (ha : El A A' a a')
    (hf : El (pi (B.inst a) (W A B).wk) (pi (B'.inst a') (W A' B').wk) f f')
    (ih : ∀ b b', El (B.inst a) (B'.inst a') b b' →
      El (.app P (.app f b)) (.app Q (.app f' b')) (.wrec X s (.app f b)) (.wrec X' s' (.app f' b'))) :
    El (.app P (.sup a f)) (.app Q (.sup a' f'))
      (.app (.app (.app s a) f) (.lam (.wrec X.wk s.wk (.app f.wk (var 0)))))
      (.app (.app (.app s' a') f') (.lam (.wrec X'.wk s'.wk (.app f'.wk (var 0))))) := by
  have h1 := hs.app ha
  simp only [sub, sub_sub] at h1
  have h2 := h1.app (a := f) (a' := f') (by simpa using hf)
  have h3 := h2.app (a := .lam (.wrec X.wk s.wk (.app f.wk (var 0))))
    (a' := .lam (.wrec X'.wk s'.wk (.app f'.wk (var 0)))) (by
      simp
      refine .lam (bind_inv hf.ty).1 fun b b' hb => ?_
      have := (ih b b' hb).red (a' := .app (.lam (.wrec X.wk s.wk (.app f.wk (var 0)))) b)
        (b' := .app (.lam (.wrec X'.wk s'.wk (.app f'.wk (var 0)))) b')
        (.head rfl (by simp; exact .refl)) (.head rfl (by simp; exact .refl))
      simpa using this)
  simpa using h3

theorem El.sup (t : T (W A B) (W A' B')) (ha : El A A' a a')
    (hf : El (pi (B.inst a) (W A B).wk) (pi (B'.inst a') (W A' B').wk) f f') :
    El (W A B) (W A' B') (.sup a f) (.sup a' f') := by
  have e := (bind_inv t).2.2
  rw [e]
  refine .sup .refl .refl ha fun b b' hb => ?_
  have := hf.app hb
  simp only [inst, wk, sub_sub, shift_cons, sub_var] at this
  rw [e] at this
  exact this

theorem El.wrec (hP : Fib (W A B) (W A' B') P Q)
    (hs : El (wStep A B P) (wStep A' B' Q) s s') (hw : El (W A B) (W A' B') w w') :
    El (.app P w) (.app Q w') (.wrec X s w) (.wrec X' s' w') := by
  have t := hw.ty
  have e := (bind_inv t).2.2
  rw [e] at hw
  induction hw with
  | @sup p a f q a' f' h h' ha r ih =>
    have hf : El (pi (B.inst a) (W A B).wk) (pi (B'.inst a') (W A' B').wk) f f' := by
      refine .lam ((bind_inv t).2.1 _ _ ha) fun b b' hb => ?_
      simp only [inst, wk, sub_sub, shift_cons, sub_var]
      rw [e]; exact r b b' hb
    have k := El.sup t ha hf
    exact ((hs.wstep ha hf ih).red ((h.arg rfl).trans (.one rfl)) ((h'.arg rfl).trans (.one rfl))).cast
      (hP.fam (k.redr h')) (hP.fam ((k.redr h').redl h))

theorem El.refl (h : El A A' a a') : El (.Id A a a) (.Id A' a' a') (.refl a) (.refl a') := by
  rw [El_id h h]; exact ⟨h.left, ⟨_, .refl⟩, ⟨_, .refl⟩⟩

theorem El.J (ha : El A A' a a')
    (F : ∀ {u u' r r'}, El A A' u u' → El (.Id A a u) (.Id A' a' u') r r' →
      T (.app (.app P u) r) (.app (.app Q u') r'))
    (hd : El (.app (.app P a) (.refl a)) (.app (.app Q a') (.refl a')) d d')
    (hp : El (.Id A a b) (.Id A' a' b') p p') :
    El (.app (.app P b) p) (.app (.app Q b') p') (.J X1 X2 X3 d X4 p) (.J Y1 Y2 Y3 d' Y4 p') := by
  have hb := (Lcore.id_inv hp.ty).2
  obtain ⟨hab, ⟨x, h⟩, ⟨y, h'⟩⟩ := hp.id_inv
  have hab' := hab.then hb
  refine (hd.red ((h.arg rfl).trans (.one rfl)) ((h'.arg rfl).trans (.one rfl))).cast
    (F hab' ?_) (F hb hp)
  rw [El_id ha hab']
  exact ⟨ha.left, ⟨_, .refl⟩, ⟨_, h'⟩⟩

theorem El.funext (hf : El (pi A B) (pi A' B') f f') (hg : El (pi A B) (pi A' B') g g')
    (hh : El (pi A (.Id B (.app f.wk (var 0)) (.app g.wk (var 0))))
      (pi A' (.Id B' (.app f'.wk (var 0)) (.app g'.wk (var 0)))) h h') :
    El (.Id (pi A B) f g) (.Id (pi A' B') f' g') (.funext h) (.funext h') := by
  rw [El_id hf hg]
  refine ⟨.lam (bind_inv hf.ty).1 fun a a' ha => ?_, ⟨_, .one rfl⟩, ⟨_, .one rfl⟩⟩
  have := hh.app ha
  simp at this
  exact this.id_inv.1.then (hg.left.app ha)

theorem El.tr (h : El A A' a a') : El (.trunc A) (.trunc A') (.tr X a) (.tr X' a') := by
  rw [El_trunc h.ty]; exact ⟨⟨_, _, .refl, h.left⟩, ⟨_, _, .refl, h.right⟩⟩

theorem El.squash (hx : El (.trunc A) (.trunc A') x x') (hy : El (.trunc A) (.trunc A') y y') :
    El (.Id (.trunc A) x y) (.Id (.trunc A') x' y') (.squash x y) (.squash x' y') := by
  have t := trunc_inv hx.ty
  rw [El_id hx hy]
  refine ⟨?_, ⟨_, .one rfl⟩, ⟨_, .one rfl⟩⟩
  rw [El_trunc t] at hx hy ⊢
  exact ⟨hx.1, hy.1⟩

theorem El.truncrec (hh : El (isProp B) (isProp B') h h') (hf : El (pi A B.wk) (pi A' B'.wk) f f')
    (ht : El (.trunc A) (.trunc A') t t') :
    El B B' (.truncrec X1 X2 X3 f t) (.truncrec Y1 Y2 Y3 f' t') := by
  rw [El_trunc (trunc_inv ht.ty)] at ht
  obtain ⟨⟨_, u, r, hu⟩, ⟨_, v, r', hv⟩⟩ := ht
  have fu := hf.app hu
  have fv := hf.app hv
  simp at fu fv
  have hy := hh.app fu
  simp at hy
  have hy := hy.app fv
  simp at hy
  exact (hy.id_inv.1.then fv).red ((r.arg rfl).trans (.one rfl)) ((r'.arg rfl).trans (.one rfl))

/-! ## Contexts -/

/-- `σ` and `σ'` substitute the same element for each variable in `Γ`. -/
def Env : Ctx → Sub → Sub → Prop
  | [], _, _ => True
  | A :: Γ, σ, σ' => Env Γ (comp shift σ) (comp shift σ') ∧
      El (A.sub (comp shift σ)) (A.sub (comp shift σ')) (σ 0) (σ' 0)

theorem Env.symm : ∀ {Γ σ σ'}, Env Γ σ σ' → Env Γ σ' σ
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1.symm, h.2.flip⟩

theorem Env.trans : ∀ {Γ σ σ' σ''}, Env Γ σ σ' → Env Γ σ' σ'' → Env Γ σ σ''
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, _, _, h, k => ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem Env.look (h : Env Γ σ σ') (l : Look Γ i A) : El (A.sub σ) (A.sub σ') (σ i) (σ' i) := by
  induction l generalizing σ σ' with
  | zero => simpa using h.2
  | succ _ ih => simpa using ih h.1

/-- `Γ ⊢ a ≡ b ∶ A` read in the model. -/
def Sem (Γ : Ctx) (a b A : Tm) : Prop :=
  ∀ σ σ', Env Γ σ σ' → El (A.sub σ) (A.sub σ') (a.sub σ) (b.sub σ')

theorem Sem.symm (h : Sem Γ a b A) : Sem Γ b a A := fun σ σ' e => (h σ' σ e.symm).flip

theorem Sem.trans (h : Sem Γ a b A) (k : Sem Γ b c A) : Sem Γ a c A := fun σ σ' e =>
  (h σ σ' e).trans (k σ' σ' (e.symm.trans e))

theorem Sem.left (h : Sem Γ a b A) : Sem Γ a a A := h.trans h.symm

/-- A level is the same number for equal substitutions. -/
theorem Sem.lvl (h : Sem Γ l l' level) (e : Env Γ σ σ') :
    ∃ i, Computes (l.sub σ) i ∧ Computes (l'.sub σ') i := by
  have := h σ σ' e
  simp only [sub, El_base] at this
  exact NatR.iff.mp this

theorem Sem.of_lvl (h : ∀ σ σ', Env Γ σ σ' → ∃ i, Computes (l.sub σ) i ∧ Computes (l'.sub σ') i) :
    Sem Γ l l' level := by
  intro σ σ' e
  simp only [sub, El_base]
  exact NatR.iff.mpr (h σ σ' e)

theorem Sem.ur (h : Sem Γ A B (type l)) (e : Env Γ σ σ') :
    ∃ i, Computes (l.sub σ) i ∧ Computes (l.sub σ') i ∧ UR i (A.sub σ) (B.sub σ') := by
  have := h σ σ' e
  obtain ⟨i, c, c'⟩ := type_inv this.ty
  rw [show (type l).sub σ = type (l.sub σ) from rfl, show (type l).sub σ' = type (l.sub σ') from rfl,
    El_type c c'] at this
  exact ⟨i, c, c', this⟩

theorem Sem.of_ur (h : ∀ σ σ', Env Γ σ σ' →
    ∃ i, Computes (l.sub σ) i ∧ Computes (l.sub σ') i ∧ UR i (A.sub σ) (B.sub σ')) :
    Sem Γ A B (type l) := by
  intro σ σ' e
  obtain ⟨i, c, c', u⟩ := h σ σ' e
  show El (type (l.sub σ)) (type (l.sub σ')) _ _
  rw [El_type c c']
  exact u

theorem Sem.ty (h : Sem Γ A B (type l)) (e : Env Γ σ σ') : T (A.sub σ) (B.sub σ') :=
  have ⟨_, _, _, u⟩ := h.ur e
  u.ty

/-- `Γ ⊢ A ≡ B` as types, read in the model, without a level. -/
def SemT (Γ : Ctx) (A B : Tm) : Prop := ∀ σ σ', Env Γ σ σ' → T (A.sub σ) (B.sub σ')

theorem SemT.symm (h : SemT Γ A B) : SemT Γ B A := fun σ σ' e => (h σ' σ e.symm).symm
theorem SemT.trans (h : SemT Γ A B) (k : SemT Γ B C) : SemT Γ A C := fun σ σ' e =>
  (h σ σ' e).trans (k σ' σ' (e.symm.trans e))
theorem SemT.left (h : SemT Γ A B) : SemT Γ A A := h.trans h.symm
theorem SemT.right (h : SemT Γ A B) : SemT Γ B B := h.symm.trans h

theorem Sem.toT (h : Sem Γ A B (type l)) : SemT Γ A B := fun _ _ e => h.ty e
/-- The type of an element is a type. -/
theorem Sem.isTy (h : Sem Γ a b A) : SemT Γ A A := fun σ σ' e => (h σ σ' e).ty

/-- The binder opened with two equal elements. -/
theorem Sem.open (h : Sem (A :: Γ) b b' B) (e : Env Γ σ σ')
    (k : El (A.sub σ) (A.sub σ') a a') :
    El ((B.sub (up σ)).inst a) ((B.sub (up σ')).inst a')
      ((b.sub (up σ)).inst a) ((b'.sub (up σ')).inst a') := by
  have := h (cons a σ) (cons a' σ') ⟨e, k⟩
  simpa using this

theorem SemT.open (h : SemT (A :: Γ) B B') (e : Env Γ σ σ') (k : El (A.sub σ) (A.sub σ') a a') :
    T ((B.sub (up σ)).inst a) ((B'.sub (up σ')).inst a') := by
  have := h (cons a σ) (cons a' σ') ⟨e, k⟩
  simpa using this

theorem SemT.bind (hA : SemT Γ A A') (hB : SemT (A :: Γ) B B') :
    SemT Γ (.bind f A B) (.bind f A' B') := fun σ σ' e =>
  mk_bind (fun _ _ => id) (hA σ σ' e) fun _ _ ha => hB.open e (ha.castr (hA.left σ σ' e))

theorem SemT.dom (h : SemT Γ (.bind f A B) (.bind f A' B')) : SemT Γ A A' := fun σ σ' e =>
  (bind_inv (h σ σ' e)).1

theorem SemT.cod (h : SemT Γ (.bind f A B) (.bind f A' B')) : SemT (A :: Γ) B B' := by
  intro σ σ' ⟨e, k⟩
  have := (bind_inv (h _ _ e)).2.1 (σ 0) (σ' 0) (k.castr (h.dom _ _ e))
  simpa using this

/-- A family over a type, with the new variable as its last argument. -/
theorem SemT.fib {P Q : Tm} (h : SemT (A :: Γ) (.app P.wk (var 0)) (.app Q.wk (var 0)))
    (e : Env Γ σ σ') :
    Fib (A.sub σ) (A.sub σ') (P.sub σ) (Q.sub σ') := fun k => by
  simpa using h (cons _ σ) (cons _ σ') ⟨e, k⟩

/-- `k` is the larger of the levels `l` and `m`, whatever their variables stand for. -/
def Sup (l m k : Tm) : Prop :=
  ∀ σ i j, Computes (l.sub σ) i → Computes (m.sub σ) j → Computes (k.sub σ) (max i j)

theorem computes_plus {h : Tm} : ∀ {n i}, Computes (plus h n) i ↔ ∃ j, Computes h j ∧ i = j + n
  | 0, i => ⟨fun c => ⟨i, c, rfl⟩, fun ⟨j, c, e⟩ => by subst e; exact c⟩
  | n + 1, i => by
    constructor
    · intro c
      cases c with
      | zero r => cases Red.det r (.refl : Red (plus h (n + 1)) _) rfl rfl
      | succ r c =>
        cases Red.det r (.refl : Red (plus h (n + 1)) _) rfl rfl
        obtain ⟨j, d, rfl⟩ := computes_plus.mp c
        exact ⟨j, d, rfl⟩
    · rintro ⟨j, c, rfl⟩
      exact .succ .refl (computes_plus.mpr ⟨j, c, rfl⟩)

theorem Max.sup (h : Max l m k) : Sup l m k := by
  intro σ i j hi hj
  cases h with
  | same =>
    rw [plus_sub] at *
    obtain ⟨a, c, rfl⟩ := computes_plus.mp hi
    obtain ⟨b, d, rfl⟩ := computes_plus.mp hj
    cases c.det d
    exact computes_plus.mpr ⟨a, c, by omega⟩
  | left le =>
    rw [plus_sub] at *
    obtain ⟨b, d, rfl⟩ := computes_plus.mp hj
    cases hi.det (computes_num _)
    exact computes_plus.mpr ⟨b, d, by omega⟩
  | right le =>
    rw [plus_sub] at *
    obtain ⟨b, d, rfl⟩ := computes_plus.mp hi
    cases hj.det (computes_num _)
    exact computes_plus.mpr ⟨b, d, by omega⟩

/-- Correct the type on the right-hand side. -/
theorem El.as (h : El A B a b) (k : El A C c d) : El A C a b := h.castr k.ty

/-! ## Every rule holds

One theorem for each rule. The type checker in `Lcore/Proof/Checker.lean` uses the same theorems. -/

namespace Sem

theorem conv (h : Sem Γ a b A) (k : SemT Γ A B) : Sem Γ a b B := fun σ σ' e =>
  (h σ σ' e).cast (k σ σ' e) (k.right σ σ' e)

theorem lzero : Sem Γ .zero .zero level := .of_lvl fun _ _ _ => ⟨0, .zero .refl, .zero .refl⟩

theorem lsuc (ih : Sem Γ l l' level) : Sem Γ (.succ l) (.succ l') level := .of_lvl fun _ _ e =>
  have ⟨i, c, c'⟩ := ih.lvl e
  ⟨i + 1, .succ .refl c, .succ .refl c'⟩

theorem type (ih : Sem Γ l l' level) : Sem Γ (.type l) (.type l') (.type (.succ l)) :=
  .of_ur fun _ _ e =>
    have ⟨i, c, c'⟩ := ih.lvl e
    have ⟨_, d, d'⟩ := ih.left.lvl e
    ⟨i + 1, .succ .refl c, .succ .refl (c.det d ▸ d'),
      _, .univ .refl .refl c c' (lev_iff.mpr ⟨Nat.lt_succ_self _, rfl⟩)⟩

/-- A type at a level given by a number. -/
theorem of_u (h : ∀ σ σ', Env Γ σ σ' → UR i (A.sub σ) (B.sub σ')) : Sem Γ A B (U i) :=
  .of_ur fun σ σ' e => ⟨i, by simpa [sub] using computes_num i, by simpa [sub] using computes_num i,
    h σ σ' e⟩

theorem base : Sem Γ (.base b) (.base b) (U 0) := .of_u fun _ _ _ => ⟨_, .base .refl .refl⟩

/-- The level `m` of `B` is given outside the binder, since `A` can be empty. -/
theorem bind (ihA : Sem Γ A A' (.type l)) (ihB : Sem (A :: Γ) B B' (.type m.wk))
    (hm : Sem Γ m m level) (hn : Sup l m n) : Sem Γ (.bind k A B) (.bind k A' B') (.type n) :=
  .of_ur fun σ σ' e => by
    obtain ⟨i, c, c', u⟩ := ihA.ur e
    obtain ⟨j, d, d'⟩ := hm.lvl e
    refine ⟨_, hn σ _ _ c d, hn σ' _ _ c' d',
      mk_bind lev_all (u.mono (Nat.le_max_left _ _)) fun a a' ha => ?_⟩
    obtain ⟨j', f, _, v⟩ := ihB.ur (σ := cons a σ) (σ' := cons a' σ')
      ⟨e, ha.castr (ihA.left.ty e)⟩
    have f : Computes (m.sub σ) j' := by simpa using f
    cases f.det d
    exact (by simpa using v : UR j _ _).mono (Nat.le_max_right _ _)

theorem lam (hA : SemT Γ A A) (ihb : Sem (A :: Γ) b b' B) : Sem Γ (.lam b) (.lam b') (pi A B) :=
  fun σ σ' e => .lam (hA σ σ' e) fun _ _ ha => (ihb.open e ha).red (.one rfl) (.one rfl)

theorem app (ihf : Sem Γ f f' (pi A B)) (iha : Sem Γ a a' A) :
    Sem Γ (.app f a) (.app f' a') (B.inst a) := by
  intro σ σ' e
  simpa using ((ihf σ σ' e).app (iha σ σ' e)).as ((ihf.left σ σ' e).app (iha.left σ σ' e))

theorem beta (ihb : Sem (A :: Γ) b b B) (iha : Sem Γ a a A) :
    Sem Γ (.app (.lam b) a) (b.inst a) (B.inst a) := by
  intro σ σ' e
  have := (ihb.open e (iha σ σ' e)).redl (.one (a := .app (.lam _) _) rfl)
  simpa using this

theorem eta (ih : Sem Γ f f (pi A B)) : Sem Γ f (.lam (.app f.wk (var 0))) (pi A B) := by
  intro σ σ' e
  refine .lam (bind_inv (ih σ σ' e).ty).1 fun a a' ha => ?_
  refine ((ih σ σ' e).app ha).redr (.head rfl ?_)
  simp; exact .refl

/-- Functions that agree on a new variable are equal. -/
theorem ext (hA : SemT Γ A A) (h : Sem (A :: Γ) (.app f.wk (var 0)) (.app g.wk (var 0)) B) :
    Sem Γ f g (pi A B) := by
  intro σ σ' e
  refine .lam (hA σ σ' e) fun a a' ha => ?_
  simpa using h.open e ha

theorem funext (ihf : Sem Γ f f' (pi A B)) (ihg : Sem Γ g g' (pi A B))
    (ihh : Sem Γ h h' (pi A (.Id B (.app f.wk (var 0)) (.app g.wk (var 0))))) :
    Sem Γ (.funext h) (.funext h') (.Id (pi A B) f g) := by
  intro σ σ' e
  exact .funext (ihf.left σ σ' e) (ihg.left σ σ' e) (by simpa using ihh σ σ' e)

theorem pair {A B : Tm} (hB : SemT (A :: Γ) B B) (iha : Sem Γ a a' A) (ihb : Sem Γ b b' (B.inst a)) :
    Sem Γ (.pair a b) (.pair a' b') (sig A B) := by
  intro σ σ' e
  have ha := iha σ σ' e
  have hb := ihb σ σ' e
  have t := iha.isTy.bind (f := .sig) hB σ σ' e
  have ha' := ha.red (.one (a := .fst (.pair _ (b.sub σ))) rfl)
    (.one (a := .fst (.pair _ (b'.sub σ'))) rfl)
  refine .pair t ha' ?_
  have c := (bind_inv t).2.1
  refine (El.cast (A := _) (B := _) (by simpa using hb) (c _ _ (ha.redr (.one rfl))) (c _ _ ha')).red
    (.one rfl) (.one rfl)

theorem fst (ih : Sem Γ p p' (sig A B)) : Sem Γ (.fst p) (.fst p') A :=
  fun σ σ' e => (ih σ σ' e).sig_inv.1

theorem snd (ih : Sem Γ p p' (sig A B)) : Sem Γ (.snd p) (.snd p') (B.inst (.fst p)) := by
  intro σ σ' e
  simpa using (ih σ σ' e).sig_inv.2.as (ih.left σ σ' e).sig_inv.2

theorem fst_pair (iha : Sem Γ a a A) : Sem Γ (.fst (.pair a b)) a A :=
  fun σ σ' e => (iha σ σ' e).redl (.one rfl)

theorem snd_pair {B : Tm} (ihb : Sem Γ b b (B.inst a)) : Sem Γ (.snd (.pair a b)) b (B.inst a) :=
  fun σ σ' e => (ihb σ σ' e).redl (.one rfl)

/-- Pairs with equal components are equal. -/
theorem pair_ext {A B : Tm} (t : SemT Γ (sig A B) (sig A B)) (h1 : Sem Γ (.fst p) (.fst q) A)
    (h2 : Sem Γ (.snd p) (.snd q) (B.inst (.fst p))) : Sem Γ p q (sig A B) := by
  intro σ σ' e
  have c := (bind_inv (t σ σ' e)).2.1 _ _ (h1 σ σ' e)
  exact .pair (t σ σ' e) (h1 σ σ' e) (El.castr (by simpa using h2 σ σ' e) c)

theorem eta_pair (ih : Sem Γ p p (sig A B)) : Sem Γ p (.pair (.fst p) (.snd p)) (sig A B) := by
  intro σ σ' e
  have h := ih σ σ' e
  have ⟨h1, h2⟩ := h.sig_inv
  have h1' := h1.redr (.one (a := .fst (.pair _ (.snd (p.sub σ')))) rfl)
  have c := (bind_inv h.ty).2.1
  exact .pair h.ty h1' ((h2.castr (c _ _ h1')).redr (.one rfl))

theorem zero : Sem Γ .zero .zero nat := by
  intro σ σ' e; simp only [sub, El_base]; exact .zero .refl .refl

theorem succ (ih : Sem Γ n n' nat) : Sem Γ (.succ n) (.succ n') nat := by
  intro σ σ' e
  have := ih σ σ' e
  simp only [sub, El_base] at this ⊢
  exact .succ .refl .refl this

theorem natrec (ihP : SemT (nat :: Γ) (.app P.wk (var 0)) (.app P'.wk (var 0)))
    (ihz : Sem Γ z z' (.app P .zero))
    (ihs : Sem Γ s s' (natStep P)) (ihn : Sem Γ n n' nat) :
    Sem Γ (.natrec P z s n) (.natrec P' z' s' n') (.app P n) :=
  fun σ σ' e => (El.natrec (ihP.left.fib e) (ihz σ σ' e) (by simpa using ihs σ σ' e)
    (ihn σ σ' e)).castr
    (Fib.fam (ihP.left.fib e) (ihn.left σ σ' e))

theorem natrec_zero (ihz : Sem Γ z z (.app P .zero)) : Sem Γ (.natrec P z s .zero) z (.app P .zero) :=
  fun σ σ' e => (ihz σ σ' e).redl (.one rfl)

theorem natrec_succ (ihP : SemT (nat :: Γ) (.app P.wk (var 0)) (.app P.wk (var 0)))
    (ihz : Sem Γ z z (.app P .zero))
    (ihs : Sem Γ s s (natStep P)) (ihn : Sem Γ n n nat) :
    Sem Γ (.natrec P z s (.succ n)) (.app (.app s n) (.natrec P z s n)) (.app P (.succ n)) := by
  intro σ σ' e
  have hs : El (natStep (P.sub σ)) (natStep (P.sub σ')) (s.sub σ) (s.sub σ') := by simpa using ihs σ σ' e
  have r := El.natrec (X := P.sub σ) (X' := P.sub σ') (ihP.fib e) (ihz σ σ' e) hs (ihn σ σ' e)
  have := ((ihs σ σ' e).app (ihn σ σ' e)).app (by simpa using r)
  simp at this
  exact this.redl (.one rfl)

theorem tt : Sem Γ .tt .tt bool := by
  intro σ σ' e; simp only [sub, El_base]; exact .inl ⟨.refl, .refl⟩
theorem ff : Sem Γ .ff .ff bool := by
  intro σ σ' e; simp only [sub, El_base]; exact .inr ⟨.refl, .refl⟩

theorem boolrec (ihP : SemT (bool :: Γ) (.app P.wk (var 0)) (.app P'.wk (var 0)))
    (iht : Sem Γ t t' (.app P .tt))
    (ihf : Sem Γ f f' (.app P .ff)) (ihb : Sem Γ b b' bool) :
    Sem Γ (.boolrec P t f b) (.boolrec P' t' f' b') (.app P b) :=
  fun σ σ' e => (El.boolrec (ihP.left.fib e) (iht σ σ' e) (ihf σ σ' e) (ihb σ σ' e)).castr
    (Fib.fam (ihP.left.fib e) (ihb.left σ σ' e))

theorem boolrec_tt (iht : Sem Γ t t (.app P .tt)) : Sem Γ (.boolrec P t f .tt) t (.app P .tt) :=
  fun σ σ' e => (iht σ σ' e).redl (.one rfl)
theorem boolrec_ff (ihf : Sem Γ f f (.app P .ff)) : Sem Γ (.boolrec P t f .ff) f (.app P .ff) :=
  fun σ σ' e => (ihf σ σ' e).redl (.one rfl)

theorem star : Sem Γ .star .star unit := by
  intro σ σ' e; simp only [sub, El_base]; exact ⟨.refl, .refl⟩

/-- Any two elements of `Unit` are equal. -/
theorem unit_eta (iha : Sem Γ a a' unit) (ihb : Sem Γ b b' unit) : Sem Γ a b unit := by
  intro σ σ' e
  have h := iha σ σ' e
  have k := ihb.left σ σ' e
  simp only [sub, El_base] at h k ⊢
  exact ⟨h.1, k.2⟩

theorem unitrec (ihP : SemT (unit :: Γ) (.app P.wk (var 0)) (.app P'.wk (var 0)))
    (ihp : Sem Γ p p' (.app P .star))
    (ihs : Sem Γ s s' unit) : Sem Γ (.unitrec P p s) (.unitrec P' p' s') (.app P s) :=
  fun σ σ' e => (El.unitrec (ihP.left.fib e) (ihp σ σ' e) (ihs σ σ' e)).castr
    (Fib.fam (ihP.left.fib e) (ihs.left σ σ' e))

theorem unitrec_star (ihp : Sem Γ p p (.app P .star)) : Sem Γ (.unitrec P p .star) p (.app P .star) :=
  fun σ σ' e => (ihp σ σ' e).redl (.one rfl)

theorem abort (ihe : Sem Γ e e' empty) : Sem Γ (.abort A e) (.abort A' e') B := by
  intro σ σ' k
  have := ihe σ σ' k
  simp only [sub, El_base] at this
  exact this.elim

theorem sum (ihA : Sem Γ A A' (.type l)) (ihB : Sem Γ B B' (.type m)) (hn : Sup l m n) :
    Sem Γ (.sum A B) (.sum A' B') (.type n) := .of_ur fun σ σ' e =>
  have ⟨_, c, c', u⟩ := ihA.ur e
  have ⟨_, d, d', v⟩ := ihB.ur e
  ⟨_, hn σ _ _ c d, hn σ' _ _ c' d',
    mk_sum (u.mono (Nat.le_max_left _ _)) (v.mono (Nat.le_max_right _ _))⟩

/-- Any two functions from `Empty` are equal. -/
theorem empty_eta (hA : SemT Γ (pi empty B) (pi empty B)) : Sem Γ f g (pi empty B) := by
  intro σ σ' e
  refine .lam (bind_inv (hA σ σ' e)).1 fun a a' ha => ?_
  simp only [sub, El_base] at ha
  exact ha.elim

/-- Functions from `Unit` are equal when they agree on `star`. -/
theorem unit_dom (ihf : Sem Γ f f (pi unit B)) (ihg : Sem Γ g g (pi unit B))
    (h : Sem Γ (.app f .star) (.app g .star) (B.inst .star)) : Sem Γ f g (pi unit B) := by
  intro σ σ' e
  have e' := e.symm.trans e
  refine .lam (bind_inv (ihf σ σ' e).ty).1 fun a a' ha => ?_
  have hs : El unit unit .star .star := (star σ σ' e)
  simp only [sub, El_base] at ha hs
  have h2 := h σ' σ' e'
  have e2 : (B.sub (up σ')).inst .star = (B.inst .star).sub σ' := by simp
  have h1 := (ihf σ σ' e).app (a := a) (a' := .star) (by simp only [sub, El_base]; exact ⟨ha.1, .refl⟩)
  have h3 := (ihg σ' σ' e').app (a := .star) (a' := a') (by simp only [sub, El_base]; exact ⟨.refl, ha.2⟩)
  rw [e2] at h1 h3
  exact (h1.trans h2).trans h3

/-- Functions from a sum are equal when they agree on the elements `inl x` and `inr y`. -/
theorem sum_eta (ihf : Sem Γ f f (pi (.sum A B) C)) (ihg : Sem Γ g g (pi (.sum A B) C))
    (ihl : Sem Γ (.lam (.app f.wk (.inl (var 0)))) (.lam (.app g.wk (.inl (var 0))))
      (pi A (C.sub (cons (.inl (var 0)) shift))))
    (ihr : Sem Γ (.lam (.app f.wk (.inr (var 0)))) (.lam (.app g.wk (.inr (var 0))))
      (pi B (C.sub (cons (.inr (var 0)) shift)))) : Sem Γ f g (pi (.sum A B) C) := by
  intro σ σ' e
  have e' := e.symm.trans e
  have t := (bind_inv (ihf σ σ' e).ty).1
  refine .lam t fun a a' ha => ?_
  have ⟨tA, tB⟩ := sum_inv t
  have hs := ha
  rw [show (Tm.sum A B).sub σ = .sum (A.sub σ) (B.sub σ) from rfl,
    show (Tm.sum A B).sub σ' = .sum (A.sub σ') (B.sub σ') from rfl, El_sum tA tB] at hs
  rcases hs with ⟨b, b', h, h', k⟩ | ⟨b, b', h, h', k⟩
  · have k' : El (A.sub σ') (A.sub σ') b' b' := k.flip.trans k
    have m : El (.sum (A.sub σ') (B.sub σ')) (.sum (A.sub σ') (B.sub σ')) (.inl b') (.inl b') :=
      k'.inl (tB.symm.trans tB)
    have h2 := ((ihl σ' σ' e').app k').unredl (.one rfl) |>.back.unredl (.one rfl) |>.back
    simp at h2
    have e2 : (C.sub (up σ')).inst (.inl b') = C.sub (cons (.inl b') σ') := by simp
    rw [← e2] at h2
    exact (((ihf σ σ' e).app (ha.back.unredl h').back).trans h2).trans
      ((ihg σ' σ' e').app (m.redr h'))
  · have k' : El (B.sub σ') (B.sub σ') b' b' := k.flip.trans k
    have m : El (.sum (A.sub σ') (B.sub σ')) (.sum (A.sub σ') (B.sub σ')) (.inr b') (.inr b') :=
      .inr (tA.symm.trans tA) k'
    have h2 := ((ihr σ' σ' e').app k').unredl (.one rfl) |>.back.unredl (.one rfl) |>.back
    simp at h2
    have e2 : (C.sub (up σ')).inst (.inr b') = C.sub (cons (.inr b') σ') := by simp
    rw [← e2] at h2
    exact (((ihf σ σ' e).app (ha.back.unredl h').back).trans h2).trans
      ((ihg σ' σ' e').app (m.redr h'))

theorem inl (iha : Sem Γ a a' A) (hB : SemT Γ B B) : Sem Γ (.inl a) (.inl a') (.sum A B) :=
  fun σ σ' e => (iha σ σ' e).inl (hB σ σ' e)
theorem inr (hA : SemT Γ A A) (ihb : Sem Γ b b' B) : Sem Γ (.inr b) (.inr b') (.sum A B) :=
  fun σ σ' e => .inr (hA σ σ' e) (ihb σ σ' e)

theorem case (ihP : SemT (.sum A B :: Γ) (.app P.wk (var 0)) (.app P'.wk (var 0)))
    (ihl : Sem Γ l l' (pi A (.app P.wk (.inl (var 0)))))
    (ihr : Sem Γ r r' (pi B (.app P.wk (.inr (var 0))))) (ihs : Sem Γ s s' (.sum A B)) :
    Sem Γ (.case P l r s) (.case P' l' r' s') (.app P s) :=
  fun σ σ' e => (El.case (ihP.left.fib e) (by simpa using ihl σ σ' e)
    (by simpa using ihr σ σ' e) (ihs σ σ' e)).castr (Fib.fam (ihP.left.fib e) (ihs.left σ σ' e))

theorem case_inl (ihl : Sem Γ l l (pi A (.app P.wk (.inl (var 0))))) (iha : Sem Γ a a A) :
    Sem Γ (.case P l r (.inl a)) (.app l a) (.app P (.inl a)) := by
  intro σ σ' e
  have := (ihl σ σ' e).app (iha σ σ' e)
  simp at this
  exact this.redl (.one rfl)

theorem case_inr (ihr : Sem Γ r r (pi B (.app P.wk (.inr (var 0))))) (ihb : Sem Γ b b B) :
    Sem Γ (.case P l r (.inr b)) (.app r b) (.app P (.inr b)) := by
  intro σ σ' e
  have := (ihr σ σ' e).app (ihb σ σ' e)
  simp at this
  exact this.redl (.one rfl)

theorem sup {A B : Tm} (hB : SemT (A :: Γ) B B) (iha : Sem Γ a a' A)
    (ihf : Sem Γ f f' (pi (B.inst a) (W A B).wk)) : Sem Γ (.sup a f) (.sup a' f') (W A B) := by
  intro σ σ' e
  have ha := iha σ σ' e
  have t := iha.isTy.bind (f := .w) hB σ σ' e
  refine .sup t ha ?_
  have hf := ihf σ σ' e
  have q := mk_bind (k' := .pi) (fun _ _ => id) ((bind_inv t).2.1 _ _ ha)
    (E := (W (A.sub σ) (B.sub (up σ))).wk) (E' := (W (A.sub σ') (B.sub (up σ'))).wk)
    fun b b' _ => by simpa [T] using t
  exact El.castr (by simpa using hf) q

theorem wrec (ihP : SemT (W A B :: Γ) (.app P.wk (var 0)) (.app P'.wk (var 0)))
    (ihs : Sem Γ s s' (wStep A B P))
    (ihw : Sem Γ w w' (W A B)) : Sem Γ (.wrec P s w) (.wrec P' s' w') (.app P w) :=
  fun σ σ' e => (El.wrec (ihP.left.fib e) (by simpa using ihs σ σ' e) (ihw σ σ' e)).castr
    (Fib.fam (ihP.left.fib e) (ihw.left σ σ' e))

theorem wrec_sup {A B : Tm} (ihP : SemT (W A B :: Γ) (.app P.wk (var 0)) (.app P.wk (var 0)))
    (ihs : Sem Γ s s (wStep A B P))
    (iha : Sem Γ a a A) (ihf : Sem Γ f f (pi (B.inst a) (W A B).wk)) :
    Sem Γ (.wrec P s (.sup a f))
      (.app (.app (.app s a) f) (.lam (.wrec P.wk s.wk (.app f.wk (var 0))))) (.app P (.sup a f)) := by
  intro σ σ' e
  have hs : El (wStep (A.sub σ) (B.sub (up σ)) (P.sub σ)) (wStep (A.sub σ') (B.sub (up σ')) (P.sub σ'))
    (s.sub σ) (s.sub σ') := by simpa using ihs σ σ' e
  have hf : El (pi ((B.sub (up σ)).inst (a.sub σ)) (W (A.sub σ) (B.sub (up σ))).wk)
    (pi ((B.sub (up σ')).inst (a.sub σ')) (W (A.sub σ') (B.sub (up σ'))).wk) (f.sub σ) (f.sub σ') := by
    simpa using ihf σ σ' e
  have := hs.wstep (X := P.sub σ) (X' := P.sub σ') (iha σ σ' e) hf fun b b' hb =>
    .wrec (ihP.fib e) hs (by simpa using hf.app hb)
  simpa using this.redl (.one (a := .wrec (P.sub σ) (s.sub σ) (.sup (a.sub σ) (f.sub σ))) rfl)

theorem id (ihA : Sem Γ A A' (.type l)) (iha : Sem Γ a a' A) (ihb : Sem Γ b b' A) :
    Sem Γ (.Id A a b) (.Id A' a' b') (.type l) := .of_ur fun σ σ' e =>
  have ⟨i, c, c', u⟩ := ihA.ur e
  ⟨i, c, c', mk_id lev_all u ((iha σ σ' e).castr u.ty) ((ihb σ σ' e).castr u.ty)⟩

theorem refl (ih : Sem Γ a a' A) : Sem Γ (.refl a) (.refl a') (.Id A a a) :=
  fun σ σ' e => (ih σ σ' e).refl.castr (ih.left σ σ' e).refl.ty

theorem J (iha : Sem Γ a a' A)
    (ihP : SemT (.Id A.wk a.wk (var 0) :: A :: Γ)
      (.app (.app P.wk.wk (var 1)) (var 0)) (.app (.app P'.wk.wk (var 1)) (var 0)))
    (ihd : Sem Γ d d' (.app (.app P a) (.refl a))) (ihb : Sem Γ b b' A) (ihp : Sem Γ p p' (.Id A a b)) :
    Sem Γ (.J A a P d b p) (.J A' a' P' d' b' p') (.app (.app P b) p) := by
  intro σ σ' e
  have F : ∀ {u u' r r'}, El (A.sub σ) (A.sub σ') u u' →
      El (.Id (A.sub σ) (a.sub σ) u) (.Id (A.sub σ') (a.sub σ') u') r r' →
      T (.app (.app (P.sub σ) u) r) (.app (.app (P.sub σ') u') r') := fun {u u' r r'} hu hr => by
    simpa using ihP.left (cons r (cons u σ)) (cons r' (cons u' σ')) ⟨⟨e, hu⟩, by simpa using hr⟩
  exact El.castr (B := .app (.app _ _) _) (.J (iha.left σ σ' e) F (ihd σ σ' e) (ihp σ σ' e))
    (F (ihb.left σ σ' e) (ihp.left σ σ' e))

theorem J_refl (ihd : Sem Γ d d (.app (.app P a) (.refl a))) :
    Sem Γ (.J A a P d a (.refl a)) d (.app (.app P a) (.refl a)) :=
  fun σ σ' e => (ihd σ σ' e).redl (.one rfl)

theorem trunc (ih : Sem Γ A A' (.type l)) : Sem Γ (.trunc A) (.trunc A') (.type l) :=
  .of_ur fun _ _ e =>
    have ⟨i, c, c', u⟩ := ih.ur e
    ⟨i, c, c', mk_trunc u⟩

theorem tr (iha : Sem Γ a a' A) : Sem Γ (.tr X a) (.tr X' a') (.trunc A) :=
  fun σ σ' e => (iha σ σ' e).tr

theorem squash (ihx : Sem Γ x x' (.trunc A)) (ihy : Sem Γ y y' (.trunc A)) :
    Sem Γ (.squash x y) (.squash x' y') (.Id (.trunc A) x y) :=
  fun σ σ' e => (El.squash (ihx σ σ' e) (ihy σ σ' e)).castr
    (El.squash (ihx.left σ σ' e) (ihy.left σ σ' e)).ty

theorem truncrec (ihh : Sem Γ h h' (isProp B)) (ihf : Sem Γ f f' (pi A B.wk))
    (iht : Sem Γ t t' (.trunc A)) : Sem Γ (.truncrec A B h f t) (.truncrec A' B' h' f' t') B :=
  fun σ σ' e => .truncrec (by simpa using ihh σ σ' e) (by simpa using ihf σ σ' e) (iht σ σ' e)

theorem truncrec_tr (ihf : Sem Γ f f (pi A B.wk)) (iha : Sem Γ a a A) :
    Sem Γ (.truncrec A B h f (.tr A a)) (.app f a) B := by
  intro σ σ' e
  have := (ihf σ σ' e).app (iha σ σ' e)
  simp at this
  exact this.redl (.one rfl)

end Sem

theorem SemT.sum (hA : SemT Γ A A') (hB : SemT Γ B B') : SemT Γ (.sum A B) (.sum A' B') :=
  fun σ σ' e => mk_sum (hA σ σ' e) (hB σ σ' e)

theorem SemT.id (hA : SemT Γ A A') (ha : Sem Γ a a' A) (hb : Sem Γ b b' A) :
    SemT Γ (.Id A a b) (.Id A' a' b') := fun σ σ' e =>
  mk_id (fun _ _ => _root_.id) (hA σ σ' e) ((ha σ σ' e).castr (hA σ σ' e))
    ((hb σ σ' e).castr (hA σ σ' e))

theorem SemT.trunc (hA : SemT Γ A A') : SemT Γ (.trunc A) (.trunc A') :=
  fun σ σ' e => mk_trunc (hA σ σ' e)

/-- What a judgement says in the model. -/
def Valid (Γ : Ctx) (a b : Tm) : Option Tm → Prop
  | some A => Sem Γ a b A
  | none => SemT Γ a b

/-- Every derivation holds in the model. -/
theorem holds (h : Der Γ a b X) : Valid Γ a b X := by
  induction h with
  | var l => exact fun σ σ' e => e.look l
  | @symm _ _ _ X _ ih => cases X <;> exact ih.symm
  | @trans _ _ _ X _ _ _ ih ih' => cases X <;> exact ih.trans ih'
  | conv _ _ ih ihA => exact Sem.conv ih ihA
  | el _ ih => exact ih.toT
  | lzero => exact .lzero
  | lsuc _ ih => exact ih.lsuc
  | type _ ih => exact ih.type
  | base => exact .base
  | bind _ _ _ hn ihA ihB ihm => exact .bind ihA ihB ihm hn.sup
  | bind_type _ _ ihA ihB => exact .bind ihA ihB
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | app _ _ ihf iha => exact .app ihf iha
  | beta _ _ _ _ ihb iha => exact .beta ihb iha
  | eta _ ih => exact ih.eta
  | funext _ _ _ ihf ihg ihh => exact .funext ihf ihg ihh
  | pair _ _ _ ihB iha ihb => exact .pair ihB iha ihb
  | fst _ ih => exact ih.fst
  | snd _ ih => exact ih.snd
  | fst_pair _ _ _ _ iha _ => exact iha.fst_pair
  | snd_pair _ _ _ _ _ ihb => exact ihb.snd_pair
  | eta_pair _ ih => exact ih.eta_pair
  | zero => exact .zero
  | succ _ ih => exact ih.succ
  | natrec _ _ _ _ ihP ihz ihs ihn => exact .natrec ihP ihz ihs ihn
  | natrec_zero _ _ _ _ ihz _ => exact ihz.natrec_zero
  | natrec_succ _ _ _ _ ihP ihz ihs ihn => exact .natrec_succ ihP ihz ihs ihn
  | tt => exact .tt
  | ff => exact .ff
  | boolrec _ _ _ _ ihP iht ihf ihb => exact .boolrec ihP iht ihf ihb
  | boolrec_tt _ _ _ _ iht _ => exact iht.boolrec_tt
  | boolrec_ff _ _ _ _ _ ihf => exact ihf.boolrec_ff
  | star => exact .star
  | unitrec _ _ _ ihP ihp ihs => exact .unitrec ihP ihp ihs
  | unitrec_star _ _ _ ihp => exact ihp.unitrec_star
  | abort _ _ _ ihe => exact ihe.abort
  | sum _ _ hn ihA ihB => exact .sum ihA ihB hn.sup
  | sum_type _ _ ihA ihB => exact .sum ihA ihB
  | inl _ _ iha ihB => exact .inl iha ihB
  | inr _ _ ihA ihb => exact .inr ihA ihb
  | case _ _ _ _ ihP ihl ihr ihs => exact .case ihP ihl ihr ihs
  | case_inl _ _ _ _ _ _ ihl _ _ iha => exact .case_inl ihl iha
  | case_inr _ _ _ _ _ _ _ ihr _ ihb => exact .case_inr ihr ihb
  | unit_eta _ _ iha ihb => exact .unit_eta iha ihb
  | empty_eta _ _ ihf _ => exact .empty_eta ihf.isTy
  | sum_eta _ _ _ _ ihf ihg ihl ihr => exact .sum_eta ihf ihg ihl ihr
  | sup _ _ _ ihB iha ihf => exact .sup ihB iha ihf
  | wrec _ _ _ ihP ihs ihw => exact .wrec ihP ihs ihw
  | wrec_sup _ _ _ _ _ ihP ihs _ iha ihf => exact .wrec_sup ihP ihs iha ihf
  | id _ _ _ ihA iha ihb => exact .id ihA iha ihb
  | id_type _ _ _ ihA iha ihb => exact .id ihA iha ihb
  | refl _ ih => exact ih.refl
  | J _ _ _ _ _ _ _ iha ihP ihd ihb ihp => exact .J iha ihP ihd ihb ihp
  | J_refl _ _ _ _ _ _ _ ihd => exact ihd.J_refl
  | trunc _ ih => exact ih.trunc
  | trunc_type _ ih => exact ih.trunc
  | tr _ _ _ iha => exact iha.tr
  | squash _ _ ihx ihy => exact .squash ihx ihy
  | truncrec _ _ _ _ _ _ _ ihh ihf iht => exact .truncrec ihh ihf iht
  | truncrec_tr _ _ _ _ _ _ _ _ ihf iha => exact .truncrec_tr ihf iha

theorem sound (h : Γ ⊢ a ≡ b ∶ A) : Sem Γ a b A := holds h

/-- A closed derivation, read in the model. -/
theorem Sem.closed (h : Sem [] a b A) : El A A a b := by
  have := h var var trivial
  simpa using this

theorem closed (h : [] ⊢ a ≡ b ∶ A) : El A A a b := (sound h).closed

/-! ## Consequences -/

/-- `Empty` has no closed proof. -/
theorem Sem.consistent : ¬ Sem [] t t empty := fun h => by
  have := h.closed
  rwa [El_base] at this

theorem consistent : ¬ ([] ⊢ t ∶ empty) := fun h => (sound h).consistent

/-- Equal closed terms of type `Nat` evaluate to the same number. -/
theorem Sem.nat_canonical (h : Sem [] a b nat) : ∃ k, Computes a k ∧ Computes b k := by
  have := h.closed
  rw [El_base] at this
  exact NatR.iff.mp this

theorem nat_canonical (h : [] ⊢ a ≡ b ∶ nat) :
    ∃ k, Computes a k ∧ Computes b k :=
  (sound h).nat_canonical

/-- A closed proof of a sum decides which side holds. -/
theorem sum_canonical (h : [] ⊢ t ∶ Tm.sum A B) :
    (∃ a, Red t (.inl a)) ∨ ∃ b, Red t (.inr b) := by
  have := closed h
  have ⟨tA, tB⟩ := sum_inv this.ty
  rw [El_sum tA tB] at this
  rcases this with ⟨a, _, h, _⟩ | ⟨a, _, h, _⟩
  · exact .inl ⟨a, h⟩
  · exact .inr ⟨a, h⟩

/-- Anyone who proves `Id A a b` without assumptions has two terms that the model counts as equal. -/
theorem id_closed (h : [] ⊢ p ∶ Tm.Id A a b) : El A A a b := (closed h).id_inv.1

theorem tt_ne_ff : ¬ ([] ⊢ p ∶ Tm.Id bool .tt .ff) := by
  intro h
  have := id_closed h
  rw [El_base] at this
  rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> cases Red.det h .refl rfl rfl

/-- `Type_l` does not have itself as its type. -/
theorem no_type_in_type : ¬ ([] ⊢ type l ∶ type l) := by
  intro h
  have ⟨i, c, _, _, h⟩ := (sound h).ur (σ := var) (σ' := var) trivial
  obtain ⟨_, _, j, k, _, d, _, u⟩ := h.inv_univ (.inl .refl)
  cases Red.det k .refl rfl rfl
  exact Nat.ne_of_lt (lev_iff.mp u).1 (d.det c)

/-- A type that quantifies over all levels is not in a universe. -/
theorem no_type_of_all : ¬ ([] ⊢ pi level (type (var 0)) ∶ type l) := fun h => by
  have ⟨i, _, _, _, h⟩ := (sound h).ur (σ := var) (σ' := var) trivial
  obtain ⟨_, _, _, _, RA, _, k, _, d, e, _⟩ := h.inv_bind (.inl .refl)
  cases Red.det k .refl rfl rfl
  have r := (d.inv_base (.inl .refl)).2.2
  have := e (num i) (num i) (r ▸ NatR.iff.mpr ⟨i, computes_num i, computes_num i⟩)
  obtain ⟨_, _, j, k, _, c, _, u⟩ := this.inv_univ (.inl .refl)
  cases Red.det k .refl rfl rfl
  exact Nat.ne_of_lt (lev_iff.mp u).1 (c.det (computes_num i))

/-- `Nat` and `Sum Unit Nat` are equivalent types, but they cannot be proved equal. So
univalence does not follow from the rules, and this model cannot interpret `ua`. -/
theorem no_univalence :
    ¬ ([] ⊢ p ∶ Tm.Id (U 0) nat (.sum unit nat)) := by
  intro h
  have := id_closed h
  rw [El_U] at this
  obtain ⟨_, h⟩ := this
  cases Red.det (h.inv_base (.inl .refl)).2.1 .refl rfl rfl

/-! ## Derivations that go through, so that the rules are not vacuous -/

/-- The identity on `Nat`. -/
example : [] ⊢ lam (var 0) ∶ pi nat nat := .lam (.el .base) (.var .zero)
/-- The identity for all types at all levels, `Π(l : Level). Π(A : Type_l). A → A`. -/
example : [] ⊢ lam (lam (lam (var 0))) ∶ pi level (pi (type (var 0)) (pi (var 0) (var 1))) :=
  .lam (.el .base) (.lam (.el (.type (.var .zero))) (.lam (.el (l := var 1) (.var .zero)) (.var .zero)))
private theorem cst (h : Γ ⊢ a ∶ nat) : Γ ⊩ app (lam nat) a ≡ nat :=
  .el (l := zero) (.beta (B := U 0) (.el .base) .base h)
private def st : Tm := lam (lam (succ (var 0)))
private theorem st_ty : [] ⊢ st ∶ natStep (lam nat) :=
  .lam (.el .base) (.lam (.trans (cst (.var .zero)) (.symm (cst (.var .zero))))
    (.conv (.succ (.conv (.var .zero) (cst (.var (.succ .zero))))) (.symm (cst (.succ (.var (.succ .zero)))))))
private def n1 := succ zero
/-- `1 + 1` written with `natrec` has type `Nat`, so the theorem gives a number. -/
example : ∃ k, Computes (natrec (lam nat) n1 st n1) k ∧ Computes (natrec (lam nat) n1 st n1) k :=
  nat_canonical (.conv (.natrec (.trans (cst (.var .zero)) (.symm (cst (.var .zero))))
    (.conv (.succ .zero) (.symm (cst .zero))) st_ty (.succ .zero)) (cst (.succ .zero)))

end Proof.Lcore
