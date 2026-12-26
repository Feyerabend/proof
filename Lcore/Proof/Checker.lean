import Lcore.Proof.Conversion

/-!
# A type checker for lcore, with its proof

`Src` is the language that a user writes: terms with type annotations, and references to earlier
definitions. `Src.Erases` says which term of `Lcore/Proof/TypeTheory.lean` it stands for, without what is
only there for the checker.

The checker follows the typing rules of lcore. It returns a proof that the term has the type in the
model of `Lcore/Proof/Model.lean`, so whatever it accepts holds there. The theorems at the end draw the
consequences: nothing is accepted as a proof of `Empty`, and an accepted closed term of type `Nat`
evaluates to a number.
-/

namespace Proof.Lcore
open Tm

/-! ## Source terms -/

/-- The eliminator of a declared type `F`, as an earlier definition. It takes the level of the motive,
the parameters and the indices of `F`, an element, the motive and the cases. -/
structure Elim where
  family : Tm
  /-- how many parameters and indices `family` takes -/
  arity : Nat
  indices : Nat
  term : Tm
  type : Tm
  ok : Sem [] term term type

inductive Src
  | var (i : Nat)
  | base (b : Base)
  | lzero
  | lsuc (l : Src)
  /-- `Type_l` -/
  | type (l : Src)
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
  /-- An earlier definition that is a type without a universe, as `Π(l : Level). Type_l`. -/
  | typ (t : Tm) (h : SemT [] t t)
  /-- `indrec` for the element `x` and the motive `P`, to be applied to the cases. The parameters and
  indices are found in the type of `x`. -/
  | elim (E : Elim) (x P : Src)

/-- The universe `Type_i` for a number `i` -/
def Src.U : Nat → Src := fun i => .type (level i)
where level : Nat → Src
  | 0 => .lzero
  | i + 1 => .lsuc (level i)

/-- `s.Erases t`: the term `t` is `s` without what is only there for the checker. An `elim` also gets
the level, the parameters and the indices that it left out. -/
inductive Src.Erases : Src → Tm → Prop
  | var : Erases (.var i) (.var i)
  | base : Erases (.base b) (.base b)
  | lzero : Erases .lzero .zero
  | lsuc : Erases l l' → Erases (.lsuc l) (.succ l')
  | type : Erases l l' → Erases (.type l) (.type l')
  | zero : Erases .zero .zero
  | tt : Erases .tt .tt
  | ff : Erases .ff .ff
  | star : Erases .star .star
  | bind : Erases A A' → Erases B B' → Erases (.bind k A B) (.bind k A' B')
  | ann : Erases t t' → Erases (.ann t A) t'
  | lam : Erases b b' →
      Erases (.lam b) (.lam b')
  | app : Erases f f' → Erases a a' →
      Erases (.app f a) (.app f' a')
  | pair : Erases a a' → Erases b b' →
      Erases (.pair a b) (.pair a' b')
  | fst : Erases p p' →
      Erases (.fst p) (.fst p')
  | snd : Erases p p' →
      Erases (.snd p) (.snd p')
  | succ : Erases n n' →
      Erases (.succ n) (.succ n')
  | natrec : Erases P P' → Erases z z' → Erases s s' → Erases n n' →
      Erases (.natrec P z s n) (.natrec P' z' s' n')
  | boolrec : Erases P P' → Erases t t' → Erases f f' → Erases b b' →
      Erases (.boolrec P t f b) (.boolrec P' t' f' b')
  | unitrec : Erases P P' → Erases p p' → Erases s s' →
      Erases (.unitrec P p s) (.unitrec P' p' s')
  | abort : Erases A A' → Erases e e' →
      Erases (.abort A e) (.abort A' e')
  | sum : Erases A A' → Erases B B' →
      Erases (.sum A B) (.sum A' B')
  | inl : Erases a a' →
      Erases (.inl a) (.inl a')
  | inr : Erases b b' →
      Erases (.inr b) (.inr b')
  | case : Erases P P' → Erases l l' → Erases r r' → Erases s s' →
      Erases (.case P l r s) (.case P' l' r' s')
  | sup : Erases a a' → Erases f f' →
      Erases (.sup a f) (.sup a' f')
  | wrec : Erases P P' → Erases s s' → Erases w w' →
      Erases (.wrec P s w) (.wrec P' s' w')
  | id : Erases A A' → Erases a a' → Erases b b' →
      Erases (.id A a b) (.Id A' a' b')
  | refl : Erases a a' →
      Erases (.refl a) (.refl a')
  | J : Erases A A' → Erases a a' → Erases P P' → Erases d d' → Erases b b' → Erases p p' →
      Erases (.J A a P d b p) (.J A' a' P' d' b' p')
  | trunc : Erases A A' →
      Erases (.trunc A) (.trunc A')
  | tr : Erases A A' → Erases a a' →
      Erases (.tr A a) (.tr A' a')
  | truncrec : Erases A A' → Erases B B' → Erases h h' → Erases f f' → Erases t t' →
      Erases (.truncrec A B h f t) (.truncrec A' B' h' f' t')
  | squash : Erases x x' → Erases y y' → Erases (.squash A x y) (.squash x' y')
  | funext : Erases h h' → Erases (.funext A B f g h) (.funext h')
  | defn : Erases (.defn t A h) t
  | typ : Erases (.typ t h) t
  | elim (args : List Tm) : Erases x x' → Erases P P' →
      Erases (.elim E x P) (.app (.app (args.foldl .app E.term) x') P')

/-! ## Messages -/

deriving instance Repr for Con

/-- What some closed terms are called. -/
def Names := Tm → Option String

/-- A message, which shows terms by the names that they have. -/
def Message := Names → String

instance : Coe String Message := ⟨fun s _ => s⟩

/-- The number that a level is written as, if it has no variable. -/
def Tm.number : Tm → Option Nat
  | .con .zero => some 0
  | .app (.con .succ) l => l.number.map (· + 1)
  | _ => none

/-- Add a term to `out`, which stops growing after some hundred characters. Variables are numbered
from the outermost binder. An application is put in parentheses when `arg` is true. In a level, `lvl`,
zero and successor have other names than in a number. -/
def Tm.show (names : Names) (d : Nat) (arg : Bool) (t : Tm) (out : String) (lvl := false) : String :=
  if out.utf8ByteSize > 500 then out else
  if let some name := (if t.free = 0 then names t else none) then out ++ name else
  match t with
  | .var i => out ++ if i < d then s!"x{d - 1 - i}" else s!"?{i - d}"
  | .base .nat => out ++ "Nat" | .base .bool => out ++ "Bool"
  | .base .unit => out ++ "Unit" | .base .empty => out ++ "Empty"
  | .base .level => out ++ "Level"
  | .con .tt => out ++ "true" | .con .ff => out ++ "false"
  | .con .id => out ++ "Id" | .con .sum => out ++ "Sum"
  | .con c =>
    let c := ((reprStr c).splitOn ".").getLast!
    out ++ if !lvl then c else if c = "zero" then "lzero" else if c = "succ" then "lsuc" else c
  | .lam b => b.show names (d + 1) false (out ++ s!"(\\x{d}. ") ++ ")"
  | .bind k A B =>
    let k := match k with | .pi => "Π" | .sig => "Σ" | .w => "W"
    B.show names (d + 1) false (A.show names d false (out ++ s!"({k}(x{d} : ") ++ "). ") ++ ")"
  | .app (.con .type) l =>
    match l.number with
    | some 0 => out ++ "Type"
    | some i => out ++ s!"Type_{i}"
    | none => l.show names d true (out ++ "Type_") true
  | .app f a =>
    let show' := fun out => a.show names d true (f.show names d false out lvl ++ " ") lvl
    if arg then show' (out ++ "(") ++ ")" else show' out

def says (names : Names) (Γ : Ctx) (t : Tm) : String :=
  let s := t.show names Γ.length false ""
  if s.utf8ByteSize > 500 then s!"{s.take 400} .." else s

/-! ## The checker -/

/-- The comparison the checker uses. The number bounds how deeply comparisons may nest. -/
def cmp : Conv := conv 5000

/-- The answer of a comparison. -/
def M.answer (x : M α) : Option α := (OptionT.run x).run' {}

def same (Γ : Ctx) (A B : Tm) (hA : SemT Γ A A) (hB : SemT Γ B B) :
    Except Message (Holds (SemT Γ A B)) :=
  match (cmp.eqTy Γ A B hA hB).answer with
  | some h => .ok h
  | none => .error fun n => s!"the type is\n    {says n Γ A}\n  but expected\n    {says n Γ B}"

/-- The term that `s` stands for, and its type. -/
abbrev Typed (Γ : Ctx) (s : Src) :=
  {X : Tm × Tm // s.Erases X.1 ∧ Sem Γ X.1 X.1 X.2}

/-- The same, where a type without a universe has no type. -/
abbrev Typed' (Γ : Ctx) (s : Src) := {X : Tm × Option Tm // s.Erases X.1 ∧ Valid Γ X.1 X.1 X.2}

/-- A type and its level, if it has one. -/
abbrev Formed (Γ : Ctx) (s : Src) := {X : Tm × Option Tm // s.Erases X.1 ∧ IsType Γ X.1 X.1 X.2}

/-- An element of `A`. -/
abbrev Elem (Γ : Ctx) (s : Src) (A : Tm) := {t // s.Erases t ∧ Sem Γ t t A}

/-- A family of types over `D`. -/
abbrev Family (Γ : Ctx) (s : Src) (D : Tm) := {P // s.Erases P ∧ SemF Γ D P P}

/-- The motive of `J`: a type for each `x : A` and `p : Id A a x`. -/
abbrev Relation (Γ : Ctx) (s : Src) (A a : Tm) :=
  {P // s.Erases P ∧ SemT (.Id A.wk a.wk (var 0) :: A :: Γ)
    (.app (.app P.wk.wk (var 1)) (var 0)) (.app (.app P.wk.wk (var 1)) (var 0))}

/-- What the checker can do with a source term. -/
structure Rules (s : Src) where
  /-- find the type, if there is one -/
  any (Γ : Ctx) : Except Message (Typed' Γ s)
  /-- compare with a given type -/
  check (Γ : Ctx) (A : Tm) (hA : SemT Γ A A) : Except Message (Elem Γ s A)
  family (Γ : Ctx) (D : Tm) (hD : SemT Γ D D) : Except Message (Family Γ s D)
  relation (Γ : Ctx) (A a : Tm) (ha : Sem Γ a a A) : Except Message (Relation Γ s A a)

/-- The type of a term that has one. -/
def typed (Γ : Ctx) : Typed' Γ s → Except Message (Typed Γ s)
  | ⟨(t, some A), h⟩ => .ok ⟨(t, A), h⟩
  | ⟨(t, none), _⟩ => .error fun n =>
    s!"{says n Γ t}\n  is a type, but it is in no universe"

/-- The type of a type must be a universe. -/
def formed (Γ : Ctx) : Typed' Γ s → Except Message (Formed Γ s)
  | ⟨(t, some A), e, h⟩ =>
    match asU h with
    | some ⟨l, h⟩ => .ok ⟨(t, some l), e, h⟩
    | none => .error fun n => s!"{says n Γ t}\n  is used as a type, but its type is\n    {says n Γ A}"
  | ⟨(t, none), h⟩ => .ok ⟨(t, none), h⟩

def Rules.infer (R : Rules s) (Γ : Ctx) : Except Message (Typed Γ s) := R.any Γ >>= typed Γ
def Rules.type (R : Rules s) (Γ : Ctx) : Except Message (Formed Γ s) := R.any Γ >>= formed Γ

/-- The rules for a term, from the one that finds its type. -/
def Rules.of (any : (Γ : Ctx) → Except Message (Typed' Γ s)) : Rules s where
  any
  check Γ A hA := do
    let ⟨(t, B), e, h⟩ ← any Γ >>= typed Γ
    let ⟨k⟩ ← same Γ B A h.isTy hA
    return ⟨t, e, h.conv k⟩
  family Γ D hD := do
    let ⟨(t, _), e, h⟩ ← any Γ >>= typed Γ
    let bad : Message := fun n => s!"{says n Γ t}\n  is not a family of types"
    let some ⟨(D', _), h⟩ := asBind h .pi | throw bad
    let ⟨k⟩ ← same Γ D' D h.isTy.dom hD
    let some ⟨_, h⟩ := asU h.atNew | throw bad
    return ⟨t, e, .ctx k.symm h.toT⟩
  relation Γ A a ha := do
    let ⟨(t, _), e, h⟩ ← any Γ >>= typed Γ
    let bad : Message := fun n => s!"{says n Γ t}\n  is not a family of types over an identity"
    let some ⟨(A', _), h⟩ := asBind h .pi | throw bad
    let ⟨k⟩ ← same Γ A' A h.isTy.dom ha.isTy
    have h := h.conv (.bind k h.isTy.cod)
    let some ⟨(E, _), h⟩ := asBind h.atNew .pi | throw bad
    let ⟨k⟩ ← same (A :: Γ) E (.Id A.wk a.wk (var 0)) h.isTy.dom (.id ha.isTy.wk ha.wk .v0)
    let some ⟨_, h⟩ := asU h.atNew | throw bad
    return ⟨t, e, .ctx k.symm h.toT⟩

/-- A term whose type can be found. -/
def Rules.found (infer : (Γ : Ctx) → Except Message (Typed Γ s)) : Rules s :=
  .of fun Γ => do
    let ⟨(t, A), h⟩ ← infer Γ
    return ⟨(t, some A), h⟩

/-- A type, which may be in no universe. -/
def Rules.former (type : (Γ : Ctx) → Except Message (Formed Γ s)) : Rules s :=
  .of fun Γ => do
    let ⟨(t, l), h⟩ ← type Γ
    return ⟨(t, l.map .type), h⟩

/-- A term that can only be compared with a given type. -/
def Rules.given (what : String)
    (check : (Γ : Ctx) → (A : Tm) → SemT Γ A A → Except Message (Elem Γ s A)) : Rules s :=
  { Rules.found (fun _ => .error s!"{what} needs a type annotation") with check }

def mismatch (what : String) (Γ : Ctx) (A : Tm) : Except Message α :=
  .error fun n => s!"{what} cannot have the type\n    {says n Γ A}"

/-- The body of a function gives a type for each argument. -/
theorem SemT.lam (h : SemT (D :: Γ) b b) : SemF Γ D (.lam b) (.lam b) :=
  have r : Evals (.app (Tm.lam b).wk (var 0)) b := fun σ => .one (by simp [step, red, cons_eta])
  h.expand r r

theorem SemF.lam2 (h : SemF (A :: Γ) D b b) : SemT (D :: A :: Γ)
    (.app (.app (Tm.lam b).wk.wk (var 1)) (var 0)) (.app (.app (Tm.lam b).wk.wk (var 1)) (var 0)) :=
  have r : Evals (.app (.app (Tm.lam b).wk.wk (var 1)) (var 0)) (.app b.wk (var 0)) :=
    fun σ => .one (step_app (by simpa [step, red] using congrArg (b.sub ·) (cons_eta (comp shift σ))))
  SemT.expand r r h

/-! ### Declared types -/

/-- Does `A` evaluate to the family `F`, applied to `n` arguments? If so, which? -/
def argumentsOf (F : Tm) (n : Nat) (A : Tm) : Option (List Tm) :=
  let rec spine : Nat → Tm → List Tm → Option (List Tm)
    | 0, t, as => if t = F then some as else none
    | n + 1, .app f a, as => spine n f (a :: as)
    | _, _, _ => none
  let rec go : Nat → Tm → Option (List Tm)
    | 0, _ => none
    | fuel + 1, A => spine n A [] <|> (kstep A >>= go fuel)
  go 100000 A

/-- The level of a motive with `n` arguments, from its type. The level cannot depend on the
arguments. -/
def motiveLevel : Nat → Tm → Option Lvl
  | 0, K => match whnf K with
    | ⟨.app (.con .type) l, _⟩ => (Lvl.norm fuel l).map (·.1)
    | _ => none
  | n + 1, K => match whnf K with
    | ⟨.bind .pi _ B, _⟩ => do
      let L ← motiveLevel n B
      L.lower.map (·.1)
    | _ => none

/-- Apply `f` to arguments that are known only as terms. -/
def applied (Γ : Ctx) : (args : List Tm) → {f C : Tm} → Sem Γ f f C →
    Except Message {C // Sem Γ (args.foldl .app f) (args.foldl .app f) C}
  | [], _, C, h => .ok ⟨C, h⟩
  | a :: as, f, _, h => do
    let some ⟨(A, _), h⟩ := asBind h .pi | throw (fun n => s!"{says n Γ f}\n  is not a function")
    let some ⟨k⟩ := (cmp.eqTm Γ A a a h.isTy.dom .no).answer
      | throw (fun n => s!"{says n Γ a}\n  is not an argument")
    applied Γ as (h.app k)

/-! ### The rules -/

def rules : (s : Src) → Rules s
  | .var i => .found fun Γ => match look Γ i with
    | some ⟨A, l⟩ => .ok ⟨(_, A), .var, .var l⟩
    | none => .error "unbound variable"
  | .base _ => .found fun _ => .ok ⟨(_, U 0), .base, .base⟩
  | .lzero => .found fun _ => .ok ⟨(_, level), .lzero, .lzero⟩
  | .lsuc l => .found fun Γ => do
    let ⟨l, e, h⟩ ← (rules l).check Γ level Sem.base.toT
    return ⟨(.succ l, level), .lsuc e, h.lsuc⟩
  | .type l => .found fun Γ => do
    let ⟨l, e, h⟩ ← (rules l).check Γ level Sem.base.toT
    return ⟨(.type l, .type (.succ l)), .type e, h.type⟩
  | .zero => .found fun _ => .ok ⟨(_, nat), .zero, .zero⟩
  | .tt => .found fun _ => .ok ⟨(_, bool), .tt, .tt⟩
  | .ff => .found fun _ => .ok ⟨(_, bool), .ff, .ff⟩
  | .star => .found fun _ => .ok ⟨(_, unit), .star, .star⟩
  | .lam b =>
    { Rules.given "a function" fun Γ T hT => match whnf T with
        | ⟨.bind .pi A _, r⟩ => do
          have t := hT.whnf r
          let ⟨b, e, h⟩ ← (rules b).check (A :: Γ) _ t.right.cod
          return ⟨.lam b, .lam e, (Sem.lam t.right.dom h).conv t.symm⟩
        | _ => mismatch "a function" Γ T with
      family := fun Γ D _ => do
        let ⟨(b, _), e, h⟩ ← (rules b).type (D :: Γ)
        return ⟨.lam b, .lam e, h.toT.lam⟩
      relation := fun Γ A _ ha => do
        let ⟨b, e, h⟩ ← (rules b).family (A :: Γ) _ (.id ha.isTy.wk ha.wk .v0)
        return ⟨.lam b, .lam e, h.lam2⟩ }
  | .app f a => .found fun Γ => do
    let ⟨(f, C), ef, h⟩ ← (rules f).infer Γ
    let some ⟨(A, B), h⟩ := asBind h .pi
      | throw (fun n => s!"{says n Γ f}\n  is applied, but its type is\n    {says n Γ C}")
    let ⟨a, ea, k⟩ ← (rules a).check Γ A h.isTy.dom
    return ⟨(.app f a, B.inst a), .app ef ea, h.app k⟩
  | .bind k A B => .former fun Γ => do
    let ⟨(A, _), eA, hA⟩ ← (rules A).type Γ
    let ⟨(B, _), eB, hB⟩ ← (rules B).type (A :: Γ)
    let ⟨l, h⟩ := hA.bind (k := k) hB
    return ⟨(.bind k A B, l), .bind eA eB, h⟩
  | .ann t A => .found fun Γ => do
    let ⟨(A, _), _, h⟩ ← (rules A).type Γ
    let ⟨t, e, k⟩ ← (rules t).check Γ A h.toT
    return ⟨(t, A), .ann e, k⟩
  | .pair a b => .given "a pair" fun Γ T hT => match whnf T with
    | ⟨.bind .sig A B, r⟩ => do
      have t := hT.whnf r
      let ⟨a, ea, h⟩ ← (rules a).check Γ A t.right.dom
      let ⟨b, eb, k⟩ ← (rules b).check Γ (B.inst a) (t.right.cod.inst h)
      return ⟨.pair a b, .pair ea eb, (Sem.pair t.right.cod h k).conv t.symm⟩
    | _ => mismatch "a pair" Γ T
  | .fst p => .found fun Γ => do
    let ⟨(p, C), e, h⟩ ← (rules p).infer Γ
    let some ⟨(A, _), h⟩ := asBind h .sig | throw (fun n => s!"fst of a term of type\n    {says n Γ C}")
    return ⟨(.fst p, A), .fst e, h.fst⟩
  | .snd p => .found fun Γ => do
    let ⟨(p, C), e, h⟩ ← (rules p).infer Γ
    let some ⟨(_, B), h⟩ := asBind h .sig | throw (fun n => s!"snd of a term of type\n    {says n Γ C}")
    return ⟨(.snd p, B.inst (.fst p)), .snd e, h.snd⟩
  | .succ n => .found fun Γ => do
    let ⟨n, e, h⟩ ← (rules n).check Γ nat Sem.base.toT
    return ⟨(.succ n, nat), .succ e, h.succ⟩
  | .natrec P z s n => .found fun Γ => do
    let ⟨P, eP, hP⟩ ← (rules P).family Γ nat Sem.base.toT
    let ⟨z, ez, hz⟩ ← (rules z).check Γ (.app P .zero) (hP.fam .zero)
    let ⟨s, es, hs⟩ ← (rules s).check Γ (natStep P) (.natStep hP)
    let ⟨n, en, hn⟩ ← (rules n).check Γ nat Sem.base.toT
    return ⟨(.natrec P z s n, .app P n), .natrec eP ez es en, .natrec hP hz hs hn⟩
  | .boolrec P t f b => .found fun Γ => do
    let ⟨P, eP, hP⟩ ← (rules P).family Γ bool Sem.base.toT
    let ⟨t, et, ht⟩ ← (rules t).check Γ (.app P .tt) (hP.fam .tt)
    let ⟨f, ef, hf⟩ ← (rules f).check Γ (.app P .ff) (hP.fam .ff)
    let ⟨b, eb, hb⟩ ← (rules b).check Γ bool Sem.base.toT
    return ⟨(.boolrec P t f b, .app P b), .boolrec eP et ef eb, .boolrec hP ht hf hb⟩
  | .unitrec P p s => .found fun Γ => do
    let ⟨P, eP, hP⟩ ← (rules P).family Γ unit Sem.base.toT
    let ⟨p, ep, hp⟩ ← (rules p).check Γ (.app P .star) (hP.fam .star)
    let ⟨s, es, hs⟩ ← (rules s).check Γ unit Sem.base.toT
    return ⟨(.unitrec P p s, .app P s), .unitrec eP ep es, .unitrec hP hp hs⟩
  | .abort A e => .found fun Γ => do
    let ⟨(A, _), eA, _⟩ ← (rules A).type Γ
    let ⟨x, ex, h⟩ ← (rules e).check Γ empty Sem.base.toT
    return ⟨(.abort A x, A), .abort eA ex, .abort h⟩
  | .sum A B => .former fun Γ => do
    let ⟨(A, _), eA, hA⟩ ← (rules A).type Γ
    let ⟨(B, _), eB, hB⟩ ← (rules B).type Γ
    let ⟨l, h⟩ := hA.sum hB
    return ⟨(.sum A B, l), .sum eA eB, h⟩
  | .inl a => .given "inl" fun Γ T hT => match whnf T with
    | ⟨.app (.app (.con .sum) A) _, r⟩ => do
      have t := hT.whnf r
      let ⟨a, e, h⟩ ← (rules a).check Γ A t.right.sum_inv.1
      return ⟨.inl a, .inl e, (Sem.inl h t.right.sum_inv.2).conv t.symm⟩
    | _ => mismatch "inl" Γ T
  | .inr b => .given "inr" fun Γ T hT => match whnf T with
    | ⟨.app (.app (.con .sum) _) B, r⟩ => do
      have t := hT.whnf r
      let ⟨b, e, h⟩ ← (rules b).check Γ B t.right.sum_inv.2
      return ⟨.inr b, .inr e, (Sem.inr t.right.sum_inv.1 h).conv t.symm⟩
    | _ => mismatch "inr" Γ T
  | .case P l r s => .found fun Γ => do
    let ⟨(s, C), es, hs⟩ ← (rules s).infer Γ
    let some ⟨(A, B), hs⟩ := asSum hs | throw (fun n => s!"case of a term of type\n    {says n Γ C}")
    let ⟨P, eP, hP⟩ ← (rules P).family Γ (.sum A B) hs.isTy
    let ⟨l, el, hl⟩ ← (rules l).check Γ (pi A (.app P.wk (.inl (var 0)))) (.inlCase hs.isTy hP)
    let ⟨r, er, hr⟩ ← (rules r).check Γ (pi B (.app P.wk (.inr (var 0)))) (.inrCase hs.isTy hP)
    return ⟨(.case P l r s, .app P s), .case eP el er es, .case hP hl hr hs⟩
  | .sup a f => .given "sup" fun Γ T hT => match whnf T with
    | ⟨.bind .w A B, r⟩ => do
      have t := hT.whnf r
      let ⟨a, ea, h⟩ ← (rules a).check Γ A t.right.dom
      let ⟨f, ef, k⟩ ← (rules f).check Γ (pi (B.inst a) (W A B).wk) (.branch t.right h)
      return ⟨.sup a f, .sup ea ef, (Sem.sup t.right.cod h k).conv t.symm⟩
    | _ => mismatch "sup" Γ T
  | .wrec P s w => .found fun Γ => do
    let ⟨(w, C), ew, hw⟩ ← (rules w).infer Γ
    let some ⟨(A, B), hw⟩ := asBind hw .w | throw (fun n => s!"wrec of a term of type\n    {says n Γ C}")
    let ⟨P, eP, hP⟩ ← (rules P).family Γ (W A B) hw.isTy
    let ⟨s, es, hs⟩ ← (rules s).check Γ (wStep A B P) (.wStep hw.isTy hP)
    return ⟨(.wrec P s w, .app P w), .wrec eP es ew, .wrec hP hs hw⟩
  | .id A a b => .former fun Γ => do
    let ⟨(A, l), eA, hA⟩ ← (rules A).type Γ
    let ⟨a, ea, ha⟩ ← (rules a).check Γ A hA.toT
    let ⟨b, eb, hb⟩ ← (rules b).check Γ A hA.toT
    return ⟨(.Id A a b, l), .id eA ea eb, .id ha hb hA⟩
  | .refl a =>
    let R := Rules.found fun Γ => do
      let ⟨(a, A), e, h⟩ ← (rules a).infer Γ
      return ⟨(.refl a, .Id A a a), .refl e, h.refl⟩
    { R with
      check := fun Γ T hT => match whnf T with
        | ⟨.app (.app (.app (.con .id) A) u) v, r⟩ => do
          have t := hT.whnf r
          have ⟨hu, hv⟩ := t.right.id_inv
          let ⟨a, e, h⟩ ← (rules a).check Γ A hu.isTy
          let some ⟨k⟩ := (cmp.eqTm Γ A a u hu.isTy (.yes ⟨h, hu⟩)).answer
            | throw (fun n => s!"refl: these terms differ\n    {says n Γ a}\n    {says n Γ u}")
          let some ⟨l⟩ := (cmp.eqTm Γ A a v hu.isTy (.yes ⟨h, hv⟩)).answer
            | throw (fun n => s!"refl: these terms differ\n    {says n Γ a}\n    {says n Γ v}")
          return ⟨.refl a, .refl e, h.refl.conv ((SemT.id hu.isTy k l).trans t.symm)⟩
        | _ => mismatch "refl" Γ T }
  | .J A a P d b p => .found fun Γ => do
    let ⟨(A, _), eA, hA⟩ ← (rules A).type Γ
    let ⟨a, ea, ha⟩ ← (rules a).check Γ A hA.toT
    let ⟨P, eP, hP⟩ ← (rules P).relation Γ A a ha
    let ⟨d, ed, hd⟩ ← (rules d).check Γ (.app (.app P a) (.refl a)) (hP.fam2 ha ha ha.refl)
    let ⟨b, eb, hb⟩ ← (rules b).check Γ A hA.toT
    let ⟨p, ep, hp⟩ ← (rules p).check Γ (.Id A a b) (.id hA.toT ha hb)
    return ⟨(.J A a P d b p, .app (.app P b) p), .J eA ea eP ed eb ep, .J ha hP hd hb hp⟩
  | .trunc A => .former fun Γ => do
    let ⟨(A, l), e, h⟩ ← (rules A).type Γ
    return ⟨(.trunc A, l), .trunc e, h.trunc⟩
  | .tr A a => .found fun Γ => do
    let ⟨(A, _), eA, hA⟩ ← (rules A).type Γ
    let ⟨a, ea, h⟩ ← (rules a).check Γ A hA.toT
    return ⟨(.tr A a, .trunc A), .tr eA ea, h.tr⟩
  | .squash A x y => .found fun Γ => do
    let ⟨(A, _), _, hA⟩ ← (rules A).type Γ
    let ⟨x, ex, h⟩ ← (rules x).check Γ (.trunc A) hA.toT.trunc
    let ⟨y, ey, k⟩ ← (rules y).check Γ (.trunc A) hA.toT.trunc
    return ⟨(.squash x y, .Id (.trunc A) x y), .squash ex ey, .squash h k⟩
  | .truncrec A B h f t => .found fun Γ => do
    let ⟨(A, _), eA, hA⟩ ← (rules A).type Γ
    let ⟨(B, _), eB, hB⟩ ← (rules B).type Γ
    let ⟨h, eh, hh⟩ ← (rules h).check Γ (isProp B) hB.toT.isProp
    let ⟨f, ef, hf⟩ ← (rules f).check Γ (pi A B.wk) (.bind hA.toT hB.toT.wk)
    let ⟨t, et, ht⟩ ← (rules t).check Γ (.trunc A) hA.toT.trunc
    return ⟨(.truncrec A B h f t, B), .truncrec eA eB eh ef et, .truncrec hh hf ht⟩
  | .funext A B f g h => .found fun Γ => do
    let ⟨(A, _), _, hA⟩ ← (rules A).type Γ
    let ⟨B, _, hC⟩ ← (rules B).family Γ A hA.toT
    let C := Tm.app B.wk (var 0)
    have tF : SemT Γ (pi A C) (pi A C) := .bind hA.toT hC
    let ⟨f, _, hf⟩ ← (rules f).check Γ (pi A C) tF
    let ⟨g, _, hg⟩ ← (rules g).check Γ (pi A C) tF
    let ⟨h, eh, hh⟩ ← (rules h).check Γ (pi A (.Id C (.app f.wk (var 0)) (.app g.wk (var 0))))
      (.bind hA.toT (.id hC hf.atNew hg.atNew))
    return ⟨(.funext h, .Id (pi A C) f g), .funext eh, .funext hf hg hh⟩
  | .defn t A h => .found fun _ => .ok ⟨(t, A), .defn, h.anywhere⟩
  | .typ t h => .former fun _ => .ok ⟨(t, none), .typ, h.anywhere⟩
  | .elim E x P => .found fun Γ => do
    let ⟨(_, C), ex, hx⟩ ← (rules x).infer Γ
    let some args := argumentsOf E.family E.arity C
      | throw (fun n => s!"indrec of a term of another type\n    {says n Γ C}")
    let ⟨(P, K), eP, hP⟩ ← (rules P).infer Γ
    let some L := motiveLevel (E.indices + 1) K
      | throw (fun n => s!"{says n Γ P}\n  is not a motive for indrec")
    let ⟨_, h⟩ ← applied Γ (L.tm :: args) E.ok.anywhere
    let some ⟨(A, _), h⟩ := asBind h .pi | throw (fun _ => "indrec takes no element")
    let ⟨k⟩ ← same Γ C A hx.isTy h.isTy.dom
    have h := h.app (hx.conv k)
    let some ⟨(A, B), h⟩ := asBind h .pi | throw (fun _ => "indrec takes no motive")
    let ⟨k⟩ ← same Γ K A hP.isTy h.isTy.dom
    return ⟨(_, B.inst P), .elim (L.tm :: args) ex eP, h.app (hP.conv k)⟩

/-! ## What the checker guarantees -/

/-- Find the type of a closed term. A type in no universe is accepted without a type. -/
def infer (s : Src) : Except Message (Typed' [] s) := (rules s).any []

/-- Does the checker accept the closed term `s`, read as `t`, as an element of `A`? -/
def Accepts (s : Src) (t A : Tm) : Prop :=
  ∃ h, infer s = .ok ⟨(t, some A), h⟩

/-- The term is the one that was written. -/
theorem Accepts.erases : Accepts s t A → s.Erases t := fun ⟨h, _⟩ => h.1

/-- What the checker accepts holds in the model. -/
theorem Accepts.sound : Accepts s t A → Sem [] t t A :=
  fun ⟨h, _⟩ => h.2

/-- The checker accepts no proof of `Empty`. -/
theorem Accepts.consistent : ¬ Accepts s t empty :=
  fun h => h.sound.consistent

/-- Nor a proof of any type that evaluates to `Empty`. -/
theorem Accepts.consistent' (r : Evals A empty) : ¬ Accepts s t A := fun h =>
  (h.sound.conv (h.sound.isTy.whnf r)).consistent

/-- An accepted closed term of type `Nat` evaluates to a number. -/
theorem Accepts.nat (h : Accepts s t nat) : ∃ k, Computes t k :=
  have ⟨k, h, _⟩ := h.sound.nat_canonical
  ⟨k, h⟩

/-- An accepted proof of `Id A a b` shows that `a` and `b` are equal in the model. -/
theorem Accepts.id (h : Accepts s t (.Id A a b)) : Sem [] a b A :=
  fun σ σ' e =>
  (h.sound σ σ' e).id_inv.1.then (h.sound.isTy.id_inv.2 σ σ' e)

end Proof.Lcore
