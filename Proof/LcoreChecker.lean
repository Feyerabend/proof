import Proof.Conversion

/-!
# A type checker for lcore, with its proof

`Src` is the language that a user writes: terms with type annotations, and references to earlier
definitions. `Src.erase` removes what is only there for the checker and gives a term of
`Proof/TypeTheory.lean`.

The checker follows the typing rules of lcore. It returns a proof that the term has the type in the
model of `Proof/Model.lean`, so whatever it accepts holds there. The theorems at the end draw the
consequences: nothing is accepted as a proof of `Empty`, and an accepted closed term of type `Nat`
evaluates to a number.
-/

namespace Proof.Lcore
open Tm

/-! ## Source terms -/

inductive Src
  | var (i : Nat)
  | U (i : Nat)
  | base (b : Base)
  | zero | tt | ff | star
  | lam (b : Src)
  | app (f a : Src)
  | bind (k : Fam) (A B : Src)
  /-- `(t : A)` -/
  | ann (t A : Src)
  | pair (a b : Src)
  | fst (p : Src)
  | snd (p : Src)
  | succ (n : Src)
  | natrec (P z s n : Src)
  | boolrec (P t f b : Src)
  | unitrec (P p s : Src)
  | abort (A e : Src)
  | sum (A B : Src)
  | inl (a : Src)
  | inr (b : Src)
  | case (P l r s : Src)
  | sup (a f : Src)
  | wrec (P s w : Src)
  | id (A a b : Src)
  | refl (a : Src)
  | J (A a P d b p : Src)
  | trunc (A : Src)
  | tr (A a : Src)
  | squash (A x y : Src)
  | truncrec (A B h f t : Src)
  | funext (A B f g h : Src)
  /-- An earlier definition: a closed term with its type and the proof that it has that type. -/
  | defn (t A : Tm) (h : Sem [] t t A)

def Src.erase : Src → Tm
  | var i => .var i
  | U i => .U i
  | base b => .base b
  | zero => .zero
  | tt => .tt
  | ff => .ff
  | star => .star
  | lam b => .lam b.erase
  | app f a => .app f.erase a.erase
  | bind k A B => .bind k A.erase B.erase
  | ann t _ => t.erase
  | pair a b => .pair a.erase b.erase
  | fst p => .fst p.erase
  | snd p => .snd p.erase
  | succ n => .succ n.erase
  | natrec P z s n => .natrec P.erase z.erase s.erase n.erase
  | boolrec P t f b => .boolrec P.erase t.erase f.erase b.erase
  | unitrec P p s => .unitrec P.erase p.erase s.erase
  | abort A e => .abort A.erase e.erase
  | sum A B => .sum A.erase B.erase
  | inl a => .inl a.erase
  | inr b => .inr b.erase
  | case P l r s => .case P.erase l.erase r.erase s.erase
  | sup a f => .sup a.erase f.erase
  | wrec P s w => .wrec P.erase s.erase w.erase
  | id A a b => .Id A.erase a.erase b.erase
  | refl a => .refl a.erase
  | J A a P d b p => .J A.erase a.erase P.erase d.erase b.erase p.erase
  | trunc A => .trunc A.erase
  | tr A a => .tr A.erase a.erase
  | squash _ x y => .squash x.erase y.erase
  | truncrec A B h f t => .truncrec A.erase B.erase h.erase f.erase t.erase
  | funext _ _ _ _ h => .funext h.erase
  | defn t _ _ => t

/-! ## Messages -/

deriving instance Repr for Con

/-- A term as text, for messages. Variables are numbered from the outermost binder. An application
is put in parentheses when `arg` is true. -/
def Tm.show (d : Nat) (arg : Bool) : Tm → String
  | .var i => if i < d then s!"x{d - 1 - i}" else s!"?{i - d}"
  | .U 0 => "Type"
  | .U i => s!"Type_{i}"
  | .base .nat => "Nat" | .base .bool => "Bool" | .base .unit => "Unit" | .base .empty => "Empty"
  | .con .tt => "true" | .con .ff => "false" | .con .id => "Id" | .con .sum => "Sum"
  | .con c => ((reprStr c).splitOn ".").getLast!
  | .lam b => s!"(\\x{d}. {b.show (d + 1) false})"
  | .bind k A B =>
    let k := match k with | .pi => "Π" | .sig => "Σ" | .w => "W"
    s!"({k}(x{d} : {A.show d false}). {B.show (d + 1) false})"
  | .app f a =>
    let s := s!"{f.show d false} {a.show d true}"
    if arg then s!"({s})" else s

def says (Γ : Ctx) (t : Tm) : String :=
  let s := t.show Γ.length false
  if s.length > 400 then s!"{s.take 400} .." else s

/-! ## The checker -/

/-- The comparison the checker uses. The number bounds how deeply comparisons may nest. -/
def cmp : Conv := conv 5000

def same (Γ : Ctx) (A B : Tm) (hA : SemT Γ A A) (hB : SemT Γ B B) : Except String (Holds (SemT Γ A B)) :=
  match cmp.eqTy Γ A B hA hB with
  | some h => .ok h
  | none => .error s!"the type is\n    {says Γ A}\n  but expected\n    {says Γ B}"

abbrev Typed (Γ : Ctx) (t : Tm) := {A // Sem Γ t t A}
abbrev Level (Γ : Ctx) (A : Tm) := {i // Sem Γ A A (U i)}
/-- `P` is a family of types over `D`. -/
abbrev Family (Γ : Ctx) (P D : Tm) := {i // Sem Γ P P (pi D (U i))}
/-- The motive of `J`: a type for each `x : A` and `p : Id A a x`. -/
abbrev Relation (Γ : Ctx) (P A a : Tm) := {i // Sem Γ P P (pi A (pi (.Id A.wk a.wk (var 0)) (U i)))}

/-- What the checker can do with a term. -/
structure Rules (t : Tm) where
  /-- find the type -/
  infer (Γ : Ctx) : Except String (Typed Γ t)
  /-- compare with a given type -/
  check (Γ : Ctx) (A : Tm) (hA : SemT Γ A A) : Except String (Holds (Sem Γ t t A))
  family (Γ : Ctx) (D : Tm) (hD : SemT Γ D D) : Except String (Family Γ t D)
  relation (Γ : Ctx) (A a : Tm) (ha : Sem Γ a a A) : Except String (Relation Γ t A a)

/-- The type of a type must be a universe. -/
def level (r : Typed Γ A) : Except String (Level Γ A) :=
  match asU r.2 with
  | some i => .ok i
  | none => .error s!"{says Γ A}\n  is used as a type, but its type is\n    {says Γ r.1}"

def Rules.type (R : Rules A) (Γ : Ctx) : Except String (Level Γ A) := R.infer Γ >>= level

/-- A term whose type can be found. -/
def Rules.found (infer : (Γ : Ctx) → Except String (Typed Γ t)) : Rules t where
  infer
  check Γ A hA := do
    let ⟨B, h⟩ ← infer Γ
    let ⟨k⟩ ← same Γ B A h.isTy hA
    return ⟨h.conv k⟩
  family Γ D hD := do
    let ⟨B, h⟩ ← infer Γ
    let ⟨.bind .pi D' K, r⟩ := whnf B | throw s!"{says Γ t}\n  is not a family of types"
    have h := h.conv (h.isTy.whnf r)
    let ⟨.U i, r⟩ := whnf K | throw s!"{says Γ t}\n  is not a family of types"
    have h := h.conv (.bind h.isTy.dom (h.isTy.cod.whnf r))
    let ⟨k⟩ ← same Γ D' D h.isTy.dom hD
    return ⟨i, h.conv (.bind k h.isTy.cod)⟩
  relation Γ A a ha := do
    let ⟨B, h⟩ ← infer Γ
    let bad := s!"{says Γ t}\n  is not a family of types over an identity"
    let ⟨.bind .pi A' K, r⟩ := whnf B | throw bad
    have h := h.conv (h.isTy.whnf r)
    let ⟨.bind .pi E K', r⟩ := whnf K | throw bad
    have h := h.conv (.bind h.isTy.dom (h.isTy.cod.whnf r))
    let ⟨.U i, r⟩ := whnf K' | throw bad
    have h := h.conv (.bind h.isTy.dom (.bind h.isTy.cod.dom (h.isTy.cod.cod.whnf r)))
    let ⟨k⟩ ← same Γ (pi A' (pi E (U i))) (pi A (pi (.Id A.wk a.wk (var 0)) (U i))) h.isTy
      (.eqFam ha.isTy ha)
    return ⟨i, h.conv k⟩

/-- A term that can only be compared with a given type. -/
def Rules.given (what : String)
    (check : (Γ : Ctx) → (A : Tm) → SemT Γ A A → Except String (Holds (Sem Γ t t A))) : Rules t :=
  { Rules.found (fun Γ => .error s!"{what} needs a type annotation: {says Γ t}") with check }

def mismatch (what : String) (Γ : Ctx) (A : Tm) : Except String α :=
  .error s!"{what} cannot have the type\n    {says Γ A}"

def rules : (s : Src) → Rules s.erase
  | .var i => .found fun Γ => match look Γ i with
    | some ⟨A, l⟩ => .ok ⟨A, .var l⟩
    | none => .error "unbound variable"
  | .U i => .found fun _ => .ok ⟨U (i + 1), .univ⟩
  | .base _ => .found fun _ => .ok ⟨U 0, .base⟩
  | .zero => .found fun _ => .ok ⟨nat, .zero⟩
  | .tt => .found fun _ => .ok ⟨bool, .tt⟩
  | .ff => .found fun _ => .ok ⟨bool, .ff⟩
  | .star => .found fun _ => .ok ⟨unit, .star⟩
  | .lam b =>
    { Rules.given "a function" fun Γ T hT => match whnf T with
        | ⟨.bind .pi A _, r⟩ => do
          have t := hT.whnf r
          let ⟨h⟩ ← (rules b).check (A :: Γ) _ t.right.cod
          return ⟨(Sem.lam t.right.dom h).conv t.symm⟩
        | _ => mismatch "a function" Γ T with
      family := fun Γ D hD => do
        let ⟨i, h⟩ ← (rules b).type (D :: Γ)
        return ⟨i, .lam hD h⟩
      relation := fun Γ A _ ha => do
        let ⟨i, h⟩ ← (rules b).family (A :: Γ) _ (.id ha.isTy.wk ha.wk .v0)
        return ⟨i, .lam ha.isTy h⟩ }
  | .app f a => .found fun Γ => do
    let ⟨C, h⟩ ← (rules f).infer Γ
    let some ⟨(A, B), h⟩ := asBind h .pi
      | throw s!"{says Γ f.erase}\n  is applied, but its type is\n    {says Γ C}"
    let ⟨k⟩ ← (rules a).check Γ A h.isTy.dom
    return ⟨B.inst a.erase, h.app k⟩
  | .bind _ A B => .found fun Γ => do
    let ⟨i, h⟩ ← (rules A).type Γ
    let ⟨j, k⟩ ← (rules B).type (A.erase :: Γ)
    return ⟨U (max i j), .bind h k⟩
  | .ann t A => .found fun Γ => do
    let ⟨_, h⟩ ← (rules A).type Γ
    let ⟨k⟩ ← (rules t).check Γ A.erase h.toT
    return ⟨A.erase, k⟩
  | .pair a b => .given "a pair" fun Γ T hT => match whnf T with
    | ⟨.bind .sig A B, r⟩ => do
      have t := hT.whnf r
      let ⟨h⟩ ← (rules a).check Γ A t.right.dom
      let ⟨k⟩ ← (rules b).check Γ (B.inst a.erase) (t.right.cod.inst h)
      return ⟨(Sem.pair t.right.cod h k).conv t.symm⟩
    | _ => mismatch "a pair" Γ T
  | .fst p => .found fun Γ => do
    let ⟨C, h⟩ ← (rules p).infer Γ
    let some ⟨(A, _), h⟩ := asBind h .sig | throw s!"fst of a term of type\n    {says Γ C}"
    return ⟨A, h.fst⟩
  | .snd p => .found fun Γ => do
    let ⟨C, h⟩ ← (rules p).infer Γ
    let some ⟨(_, B), h⟩ := asBind h .sig | throw s!"snd of a term of type\n    {says Γ C}"
    return ⟨B.inst (.fst p.erase), h.snd⟩
  | .succ n => .found fun Γ => do
    let ⟨h⟩ ← (rules n).check Γ nat Sem.base.toT
    return ⟨nat, h.succ⟩
  | .natrec P z s n => .found fun Γ => do
    let ⟨_, hP⟩ ← (rules P).family Γ nat Sem.base.toT
    let ⟨hz⟩ ← (rules z).check Γ (.app P.erase .zero) (hP.fam .zero)
    let ⟨hs⟩ ← (rules s).check Γ (natStep P.erase) (.natStep hP)
    let ⟨hn⟩ ← (rules n).check Γ nat Sem.base.toT
    return ⟨.app P.erase n.erase, .natrec hP hz hs hn⟩
  | .boolrec P t f b => .found fun Γ => do
    let ⟨_, hP⟩ ← (rules P).family Γ bool Sem.base.toT
    let ⟨ht⟩ ← (rules t).check Γ (.app P.erase .tt) (hP.fam .tt)
    let ⟨hf⟩ ← (rules f).check Γ (.app P.erase .ff) (hP.fam .ff)
    let ⟨hb⟩ ← (rules b).check Γ bool Sem.base.toT
    return ⟨.app P.erase b.erase, .boolrec hP ht hf hb⟩
  | .unitrec P p s => .found fun Γ => do
    let ⟨_, hP⟩ ← (rules P).family Γ unit Sem.base.toT
    let ⟨hp⟩ ← (rules p).check Γ (.app P.erase .star) (hP.fam .star)
    let ⟨hs⟩ ← (rules s).check Γ unit Sem.base.toT
    return ⟨.app P.erase s.erase, .unitrec hP hp hs⟩
  | .abort A e => .found fun Γ => do
    let ⟨_, _⟩ ← (rules A).type Γ
    let ⟨h⟩ ← (rules e).check Γ empty Sem.base.toT
    return ⟨A.erase, .abort h⟩
  | .sum A B => .found fun Γ => do
    let ⟨i, h⟩ ← (rules A).type Γ
    let ⟨j, k⟩ ← (rules B).type Γ
    return ⟨U (max i j), .sum h k⟩
  | .inl a => .given "inl" fun Γ T hT => match whnf T with
    | ⟨.app (.app (.con .sum) A) _, r⟩ => do
      have t := hT.whnf r
      let ⟨h⟩ ← (rules a).check Γ A t.right.sum_inv.1
      return ⟨(Sem.inl h t.right.sum_inv.2).conv t.symm⟩
    | _ => mismatch "inl" Γ T
  | .inr b => .given "inr" fun Γ T hT => match whnf T with
    | ⟨.app (.app (.con .sum) _) B, r⟩ => do
      have t := hT.whnf r
      let ⟨h⟩ ← (rules b).check Γ B t.right.sum_inv.2
      return ⟨(Sem.inr t.right.sum_inv.1 h).conv t.symm⟩
    | _ => mismatch "inr" Γ T
  | .case P l r s => .found fun Γ => do
    let ⟨C, hs⟩ ← (rules s).infer Γ
    let some ⟨(A, B), hs⟩ := asSum hs | throw s!"case of a term of type\n    {says Γ C}"
    let ⟨_, hP⟩ ← (rules P).family Γ (.sum A B) hs.isTy
    let ⟨hl⟩ ← (rules l).check Γ (pi A (.app P.erase.wk (.inl (var 0)))) (.inlCase hP)
    let ⟨hr⟩ ← (rules r).check Γ (pi B (.app P.erase.wk (.inr (var 0)))) (.inrCase hP)
    return ⟨.app P.erase s.erase, .case hP hl hr hs⟩
  | .sup a f => .given "sup" fun Γ T hT => match whnf T with
    | ⟨.bind .w A B, r⟩ => do
      have t := hT.whnf r
      let ⟨h⟩ ← (rules a).check Γ A t.right.dom
      let ⟨k⟩ ← (rules f).check Γ (pi (B.inst a.erase) (W A B).wk) (.branch t.right h)
      return ⟨(Sem.sup t.right.cod h k).conv t.symm⟩
    | _ => mismatch "sup" Γ T
  | .wrec P s w => .found fun Γ => do
    let ⟨C, hw⟩ ← (rules w).infer Γ
    let some ⟨(A, B), hw⟩ := asBind hw .w | throw s!"wrec of a term of type\n    {says Γ C}"
    let ⟨_, hP⟩ ← (rules P).family Γ (W A B) hw.isTy
    let ⟨hs⟩ ← (rules s).check Γ (wStep A B P.erase) (.wStep hP)
    return ⟨.app P.erase w.erase, .wrec hP hs hw⟩
  | .id A a b => .found fun Γ => do
    let ⟨i, hA⟩ ← (rules A).type Γ
    let ⟨ha⟩ ← (rules a).check Γ A.erase hA.toT
    let ⟨hb⟩ ← (rules b).check Γ A.erase hA.toT
    return ⟨U i, .id hA ha hb⟩
  | .refl a =>
    let R := Rules.found fun Γ => do
      let ⟨A, h⟩ ← (rules a).infer Γ
      return ⟨.Id A a.erase a.erase, h.refl⟩
    { R with
      check := fun Γ T hT => match whnf T with
        | ⟨.app (.app (.app (.con .id) A) u) v, r⟩ => do
          have t := hT.whnf r
          have ⟨hu, hv⟩ := t.right.id_inv
          let ⟨h⟩ ← (rules a).check Γ A hu.isTy
          let some ⟨k⟩ := cmp.eqTm Γ A a.erase u hu.isTy (.yes ⟨h, hu⟩)
            | throw s!"refl: these terms differ\n    {says Γ a.erase}\n    {says Γ u}"
          let some ⟨l⟩ := cmp.eqTm Γ A a.erase v hu.isTy (.yes ⟨h, hv⟩)
            | throw s!"refl: these terms differ\n    {says Γ a.erase}\n    {says Γ v}"
          return ⟨h.refl.conv ((SemT.id hu.isTy k l).trans t.symm)⟩
        | _ => mismatch "refl" Γ T }
  | .J A a P d b p => .found fun Γ => do
    let ⟨_, hA⟩ ← (rules A).type Γ
    let ⟨ha⟩ ← (rules a).check Γ A.erase hA.toT
    let ⟨_, hP⟩ ← (rules P).relation Γ A.erase a.erase ha
    let ⟨hd⟩ ← (rules d).check Γ (.app (.app P.erase a.erase) (.refl a.erase)) (hP.eqFam ha ha.refl)
    let ⟨hb⟩ ← (rules b).check Γ A.erase hA.toT
    let ⟨hp⟩ ← (rules p).check Γ (.Id A.erase a.erase b.erase) (.id hA.toT ha hb)
    return ⟨.app (.app P.erase b.erase) p.erase, .J ha hP hd hb hp⟩
  | .trunc A => .found fun Γ => do
    let ⟨i, h⟩ ← (rules A).type Γ
    return ⟨U i, h.trunc⟩
  | .tr A a => .found fun Γ => do
    let ⟨_, hA⟩ ← (rules A).type Γ
    let ⟨h⟩ ← (rules a).check Γ A.erase hA.toT
    return ⟨.trunc A.erase, h.tr⟩
  | .squash A x y => .found fun Γ => do
    let ⟨_, hA⟩ ← (rules A).type Γ
    let ⟨h⟩ ← (rules x).check Γ (.trunc A.erase) hA.toT.trunc
    let ⟨k⟩ ← (rules y).check Γ (.trunc A.erase) hA.toT.trunc
    return ⟨.Id (.trunc A.erase) x.erase y.erase, .squash h k⟩
  | .truncrec A B h f t => .found fun Γ => do
    let ⟨_, hA⟩ ← (rules A).type Γ
    let ⟨_, hB⟩ ← (rules B).type Γ
    let ⟨hh⟩ ← (rules h).check Γ (isProp B.erase) hB.toT.isProp
    let ⟨hf⟩ ← (rules f).check Γ (pi A.erase B.erase.wk) (.bind hA.toT hB.toT.wk)
    let ⟨ht⟩ ← (rules t).check Γ (.trunc A.erase) hA.toT.trunc
    return ⟨B.erase, .truncrec hh hf ht⟩
  | .funext A B f g h => .found fun Γ => do
    let ⟨_, hA⟩ ← (rules A).type Γ
    let ⟨_, hB⟩ ← (rules B).family Γ A.erase hA.toT
    let C := Tm.app B.erase.wk (var 0)
    have hC : SemT (A.erase :: Γ) C C := hB.wkf.fam .v0
    have tF : SemT Γ (pi A.erase C) (pi A.erase C) := .bind hA.toT hC
    let ⟨hf⟩ ← (rules f).check Γ (pi A.erase C) tF
    let ⟨hg⟩ ← (rules g).check Γ (pi A.erase C) tF
    let ⟨hh⟩ ← (rules h).check Γ (pi A.erase (.Id C (.app f.erase.wk (var 0)) (.app g.erase.wk (var 0))))
      (.bind hA.toT (.id hC hf.atNew hg.atNew))
    return ⟨.Id (pi A.erase C) f.erase g.erase, .funext hf hg hh⟩
  | .defn _ A h => .found fun _ => .ok ⟨A, fun σ σ' _ => h σ σ' trivial⟩

/-! ## What the checker guarantees -/

/-- Find the type of a closed term. -/
def infer (s : Src) : Except String (Typed [] s.erase) := (rules s).infer []

/-- Does the checker accept the closed term `s` as an element of `A`? -/
def Accepts (s : Src) (A : Tm) : Prop := ∃ h, infer s = .ok ⟨A, h⟩

/-- What the checker accepts holds in the model. -/
theorem Accepts.sound : Accepts s A → Sem [] s.erase s.erase A := fun ⟨h, _⟩ => h

/-- The checker accepts no proof of `Empty`. -/
theorem Accepts.consistent : ¬ Accepts s empty := fun h => h.sound.consistent

/-- Nor a proof of any type that evaluates to `Empty`. -/
theorem Accepts.consistent' (r : Evals A empty) : ¬ Accepts s A := fun h =>
  (h.sound.conv (h.sound.isTy.whnf r)).consistent

/-- An accepted closed term of type `Nat` evaluates to a number. -/
theorem Accepts.nat (h : Accepts s nat) : ∃ k, Computes s.erase k :=
  have ⟨k, h, _⟩ := h.sound.nat_canonical
  ⟨k, h⟩

/-- An accepted proof of `Id A a b` shows that `a` and `b` are equal in the model. -/
theorem Accepts.id (h : Accepts s (.Id A a b)) : Sem [] a b A := fun σ σ' e =>
  (h.sound σ σ' e).id_inv.1.then (h.sound.isTy.id_inv.2 σ σ' e)

end Proof.Lcore
