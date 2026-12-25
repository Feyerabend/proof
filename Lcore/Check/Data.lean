import Lcore.Proof.Checker

/-! Declared types, translated. The type theory has no `data` of its own. A declaration

    data F (parameters) : indices → Type where c1 : … ; c2 : …

is turned into ordinary definitions: the type `F` as a W-type, each constructor, and the eliminator.
Every one of them goes through the proved checker, and so does the computation rule of each
constructor. The translation itself is therefore not proved, and need not be: a mistake here can make
a declaration fail, but it cannot make the checker accept a proof of `Empty`.

An element of the W-type has a node `s : S` and a child for each position in `B s`. `S` is a sum with
one part for each constructor, which holds the arguments that are not recursive. `B s` is a sum with
one part for each recursive argument. With indices, `F i` is the type of the trees `w` with a proof of
`Good w i`: the tree `w` is built in the right way and has the index `i`. -/

namespace Proof.Lcore

/-- An accepted definition, with its proof. A type in no universe has no type. -/
structure Def where
  term : Tm
  type : Option Tm
  ok : Valid [] term term type

/-- No accepted definition proves `Empty`. -/
theorem Def.consistent (d : Def) : d.type ≠ some (.base .empty) := fun h =>
  Sem.consistent (h ▸ d.ok : Valid [] d.term d.term (some (.base .empty)))

def Def.src : Def → Src
  | ⟨t, some A, h⟩ => .defn t A h
  | ⟨t, none, h⟩ => .typ t h

/-- Check a closed term. -/
def define (s : Src) : Except Message Def :=
  (infer s).map fun ⟨(t, A), _, h⟩ => ⟨t, A, h⟩

namespace Data

/-- What lies outside this checker is kept apart from what is wrong. -/
inductive Fault
  | bad (message : Message)
  | outside (word : String)

/-! ## Building terms

A `B` is a term that can be placed under any number of binders. -/

abbrev B := Nat → Src

/-- The variable bound at depth `d`. -/
def at' (d : Nat) : B := fun d' => .var (d' - d - 1)
def lam (f : B → B) : B := fun d => .lam (f (at' d) (d + 1))
def bind (k : Fam) (A : B) (f : B → B) : B := fun d => .bind k (A d) (f (at' d) (d + 1))
def pi := bind .pi
def sig := bind .sig
def app (f a : B) : B := fun d => .app (f d) (a d)
def apps (f : B) (as : List B) : B := as.foldl app f
def ann (t A : B) : B := fun d => .ann (t d) (A d)
def pair (a b : B) : B := fun d => .pair (a d) (b d)
def fst (p : B) : B := fun d => .fst (p d)
def snd (p : B) : B := fun d => .snd (p d)
def sum (a b : B) : B := fun d => .sum (a d) (b d)
def inl (a : B) : B := fun d => .inl (a d)
def inr (a : B) : B := fun d => .inr (a d)
def refl (a : B) : B := fun d => .refl (a d)
def id (A a b : B) : B := fun d => .id (A d) (a d) (b d)
def sup (a f : B) : B := fun d => .sup (a d) (f d)
def abort (A e : B) : B := fun d => .abort (A d) (e d)
def wrec (P s w : B) : B := fun d => .wrec (P d) (s d) (w d)
def unit : B := fun _ => .base .unit
def empty : B := fun _ => .base .empty
def star : B := fun _ => .star
def type : B := fun _ => .U 0
def level : B := fun _ => .base .level
/-- `Type_l` -/
def typeAt (l : B) : B := fun d => .type (l d)

/-- Replace the free variables of a term. `f k i` is what variable `i` becomes under `k` binders. -/
def replace (f : Nat → Nat → Src) (k : Nat) : Src → Src
  | .var i => if i < k then .var i else f k (i - k)
  | .lam b => .lam (replace f (k + 1) b)
  | .bind q A B => .bind q (replace f k A) (replace f (k + 1) B)
  | .app a b => .app (replace f k a) (replace f k b)
  | .ann a b => .ann (replace f k a) (replace f k b)
  | .pair a b => .pair (replace f k a) (replace f k b)
  | .fst a => .fst (replace f k a)
  | .snd a => .snd (replace f k a)
  | .succ a => .succ (replace f k a)
  | .lsuc a => .lsuc (replace f k a)
  | .type a => .type (replace f k a)
  | .natrec a b c d => .natrec (replace f k a) (replace f k b) (replace f k c) (replace f k d)
  | .boolrec a b c d => .boolrec (replace f k a) (replace f k b) (replace f k c) (replace f k d)
  | .unitrec a b c => .unitrec (replace f k a) (replace f k b) (replace f k c)
  | .abort a b => .abort (replace f k a) (replace f k b)
  | .sum a b => .sum (replace f k a) (replace f k b)
  | .inl a => .inl (replace f k a)
  | .inr a => .inr (replace f k a)
  | .case a b c d => .case (replace f k a) (replace f k b) (replace f k c) (replace f k d)
  | .sup a b => .sup (replace f k a) (replace f k b)
  | .wrec a b c => .wrec (replace f k a) (replace f k b) (replace f k c)
  | .id a b c => .id (replace f k a) (replace f k b) (replace f k c)
  | .refl a => .refl (replace f k a)
  | .J a b c d e g => .J (replace f k a) (replace f k b) (replace f k c) (replace f k d)
      (replace f k e) (replace f k g)
  | .trunc a => .trunc (replace f k a)
  | .tr a b => .tr (replace f k a) (replace f k b)
  | .squash a b c => .squash (replace f k a) (replace f k b) (replace f k c)
  | .truncrec a b c d e => .truncrec (replace f k a) (replace f k b) (replace f k c) (replace f k d)
      (replace f k e)
  | .funext a b c d e => .funext (replace f k a) (replace f k b) (replace f k c) (replace f k d)
      (replace f k e)
  | .elim E x P => .elim E (replace f k x) (replace f k P)
  | s@(.base _) | s@.lzero | s@.zero | s@.tt | s@.ff | s@.star | s@(.defn _ _ _) | s@(.typ _ _) => s

/-- A term whose variables stand for `env`, the innermost first. -/
def embed (s : Src) (env : List B) : B := fun d =>
  replace (fun k i => (env.getD i empty) (d + k)) 0 s

/-- Does a variable that satisfies `p` occur? -/
def occurs (p : Nat → Bool) (s : Src) : Bool :=
  let rec go (k : Nat) : Src → Bool
    | .var i => i ≥ k && p (i - k)
    | .lam b => go (k + 1) b
    | .bind _ A B => go k A || go (k + 1) B
    | .app a b | .ann a b | .pair a b | .abort a b | .sum a b | .sup a b | .tr a b
    | .elim _ a b => go k a || go k b
    | .fst a | .snd a | .succ a | .lsuc a | .type a | .inl a | .inr a | .refl a | .trunc a => go k a
    | .unitrec a b c | .wrec a b c | .id a b c | .squash a b c => go k a || go k b || go k c
    | .natrec a b c d | .boolrec a b c d | .case a b c d => go k a || go k b || go k c || go k d
    | .truncrec a b c d e | .funext a b c d e => go k a || go k b || go k c || go k d || go k e
    | .J a b c d e g => go k a || go k b || go k c || go k d || go k e || go k g
    | .base _ | .lzero | .zero | .tt | .ff | .star | .defn _ _ _ | .typ _ _ => false
  go 0 s

/-! ## The declaration -/

/-- An argument of a constructor. Its variables are the earlier arguments, the parameters and `F`. -/
inductive Arg
  | plain (A : Src)
  /-- `Π tele. F parameters indices` -/
  | recursive (tele : List Src) (indices : List Src)

structure Constructor where
  name : String
  type : Src
  args : List Arg
  /-- the indices of the element that it builds -/
  out : List Src

structure Decl where
  name : String
  /-- the variables of each are the earlier ones -/
  params : List Src
  /-- the variables are the earlier indices and the parameters -/
  indices : List Src
  constructors : List Constructor
  /-- a number that no other declaration has, which keeps the types apart -/
  number : Nat

/-- Take the type of a constructor apart. Its variables are the parameters and `F`. -/
def constructor (name : String) (np ni : Nat) (type : Src) : Except Fault Constructor := do
  let bad {α} (s : String) : Except Fault α := .error (.bad s!"{name}: {s}")
  let rec spine : Src → List Src → Src × List Src
    | .app f a, as => spine f (a :: as)
    | f, as => (f, as)
  /- the indices, if this is `F` applied, under `k` binders -/
  let family (k : Nat) (A : Src) : Except Fault (Option (List Src)) := do
    let (.var i, as) := spine A [] | return none
    unless i == k + np do return none
    unless as.length == np + ni do bad "the declared type has the wrong number of arguments"
    unless (as.take np).zipIdx.all fun (a, j) => match a with
        | .var i => i == k + np - 1 - j
        | _ => false do
      throw (.outside "data (the parameters change)")
    if as.any (occurs (· == k + np)) then bad "the declared type occurs in its own index"
    return some (as.drop np)
  let rec argument (k : Nat) (A : Src) (tele : List Src) : Except Fault Arg := do
    if let some is ← family k A then return .recursive tele.reverse is
    match A with
    | .bind .pi D E =>
      if occurs (· == k + np) D then bad "the declared type occurs to the left of an arrow"
      argument (k + 1) E (D :: tele)
    | .bind _ D E =>
      if occurs (· == k + np) D then bad "the declared type occurs inside another type"
      let _ ← argument (k + 1) E (D :: tele)
      throw (.outside "data (the declared type occurs inside Σ or W)")
    | _ => bad "the declared type occurs inside another type"
  let rec go (k : Nat) (recs : List Nat) : Src → Except Fault (List Arg × List Src)
    | .bind .pi A C => do
      /- `recs` has the depths of the recursive arguments -/
      if occurs (fun i => i < k && recs.contains (k - 1 - i)) A then
        throw (.outside "data (a type that depends on a recursive argument)")
      let isRec := occurs (· == k + np) A
      let a ← if isRec then argument k A [] else pure (.plain A)
      let (as, out) ← go (k + 1) (if isRec then k :: recs else recs) C
      return (a :: as, out)
    | A => do
      let some out ← family k A | bad "the constructor does not build the declared type"
      if out.any (occurs fun i => i < k && recs.contains (k - 1 - i)) then
        throw (.outside "data (an index that depends on a recursive argument)")
      return ([], out)
  let (args, out) ← go 0 [] type
  return { name, type, args, out }

/-! ## Tuples and sums -/

/-- The type of tuples. An entry `none` takes up a variable but has no place in the tuple. -/
def tupleType : List (Option Src) → List B → B
  | [], _ => unit
  | none :: r, env => tupleType r (empty :: env)
  | some A :: r, env =>
    if r.all (·.isNone) then embed A env
    else sig (embed A env) fun x => tupleType r (x :: env)

def tuple : List B → B
  | [] => star
  | [a] => a
  | a :: r => pair a (tuple r)

/-- The components of a tuple with `n` places. -/
def components : Nat → B → List B
  | 0, _ => []
  | 1, t => [t]
  | n + 1, t => fst t :: components n (snd t)

/-- Give each entry its component, the innermost first. -/
def environment (shape : List (Option Src)) (t : B) (env : List B) : List B :=
  let rec go : List (Option Src) → List B → List B → List B
    | none :: r, cs, env => go r cs (empty :: env)
    | some _ :: r, c :: cs, env => go r cs (c :: env)
    | _, _, env => env
  go shape (components (shape.filter (·.isSome)).length t) env

def sumType : List B → B
  | [] => empty
  | [A] => A
  | A :: r => sum A (sumType r)

def inject : (j n : Nat) → B → B
  | _, 0, x | _, 1, x => x
  | 0, _, x => inl x
  | j + 1, n + 1, x => inr (inject j n x)

/-- An element of `P s` for `s` in a sum, from one branch for each part. -/
def split : List B → (P : B → B) → List (B → B) → B → B
  | [], P, _, s => abort (P s) s
  | [_], P, b :: _, s => ann (b s) (P s)
  | A :: r, P, b :: bs, s =>
    let right := fun y => ann (inr y) (sum A (sumType r))
    fun d => .case (lam P d) (lam b d)
      (lam (fun y => split r (fun y => P (right y)) bs y) d) (s d)
  | _, _, [], _ => empty

/-! ## The translation -/

/-- Bind variables of the types `As`. The body gets them, the innermost first. -/
def binds (k : Fam) (As : List Src) (env : List B) (body : List B → B) : B :=
  match As with
  | [] => body env
  | A :: r => bind k (embed A env) fun x => binds k r (x :: env) body

def lams (n : Nat) (env : List B) (body : List B → B) : B :=
  match n with
  | 0 => body env
  | n + 1 => lam fun x => lams n (x :: env) body

def Arg.shape : Arg → Option Src
  | .plain A => some A
  | .recursive _ _ => none

def Constructor.shape (c : Constructor) : List (Option Src) := c.args.map Arg.shape

/-- An empty type, a different one for each number. As a last part of `S` it keeps apart two
declarations that are alike in everything but the name. -/
def tag (n : Nat) : B :=
  let rec code : Nat → Nat → B
    | 0, _ | _, 0 => unit
    | fuel + 1, n => sum (code fuel (n / 2)) (if n % 2 == 0 then empty else unit)
  sig (code n n) fun _ => empty

/-- A recursive argument, in the variables `env` of its constructor. -/
structure Position where
  tele : List Src
  indices : List Src
  env : List B

/-- The recursive arguments of the constructor whose tuple is `t`. -/
def positions (c : Constructor) (ps : List B) (t : B) : List Position :=
  let env := environment c.shape t ps
  let n := c.args.length
  c.args.zipIdx.filterMap fun (a, i) => match a with
    | .plain _ => none
    | .recursive tele indices => some { tele, indices, env := env.drop (n - i) }

def Position.type (p : Position) : B := tupleType (p.tele.map some) p.env
def Position.inner (p : Position) (t : B) : List B := environment (p.tele.map some) t p.env
def Position.index (p : Position) (env : List B) : B := tuple (p.indices.map (embed · env))

variable (D : Decl)

/-- The parts of `S`. -/
def parts (ps : List B) : List B :=
  D.constructors.map (fun c => tupleType c.shape ps) ++ [tag D.number]

def S (ps : List B) : B := sumType (parts D ps)

/-- The node of the constructor `j`, whose tuple is `t`. -/
def node (ps : List B) (j : Nat) (t : B) : B :=
  ann (inject j (D.constructors.length + 1) t) (S D ps)

/-- Choose by the constructor. -/
def byConstructor (ps : List B) (P : B → B) (branch : Nat → Constructor → B → B) (s : B) : B :=
  split (parts D ps) P (D.constructors.zipIdx.map (fun (c, j) => branch j c) ++
    [fun y => abort (P (node D ps D.constructors.length y)) (snd y)]) s

def children (c : Constructor) (ps : List B) (t : B) : B :=
  sumType ((positions c ps t).map Position.type)

/-- The positions of a node. -/
def Pos (ps : List B) (s : B) : B :=
  byConstructor D ps (fun _ => type) (fun _ c t => children c ps t) s

def tree (ps : List B) : B := bind .w (S D ps) (Pos D ps)

def I (ps : List B) : B := tupleType (D.indices.map some) ps

/-- The index of the element with the node `s`. -/
def out (ps : List B) (s : B) : B :=
  byConstructor D ps (fun _ => I D ps)
    (fun _ c t => tuple (c.out.map (embed · (environment c.shape t ps)))) s

/-- The index of the child at `b`. -/
def next (ps : List B) (s b : B) : B :=
  app (byConstructor D ps (fun s => pi (Pos D ps s) fun _ => I D ps)
    (fun _ c t => lam fun b =>
      let qs := positions c ps t
      split (qs.map Position.type) (fun _ => I D ps) (qs.map fun q x => q.index (q.inner x)) b) s) b

def Good (ps : List B) (w i : B) : B :=
  app (wrec (lam fun _ => pi (I D ps) fun _ => type)
    (lam fun s => lam fun _ => lam fun g => lam fun i =>
      sig (pi (Pos D ps s) fun b => app (app g b) (next D ps s b)) fun _ =>
        id (I D ps) (out D ps s) i) w) i

def indexed : Bool := !D.indices.isEmpty

/-- The type of `F`. -/
def familyType : B :=
  binds .pi D.params [] fun ps => binds .pi D.indices ps fun _ => type

def family : B :=
  ann (lams D.params.length [] fun ps => lams D.indices.length ps fun is =>
    if indexed D then
      sig (tree D ps) fun w => Good D ps w (tuple (is.take D.indices.length).reverse)
    else tree D ps) (familyType D)

/-- The type of a constructor, as it was written. -/
def constructorType (F : B) (c : Constructor) : B :=
  binds .pi D.params [F] fun ps => embed c.type ps

/-- Choose by the recursive argument, given its number. -/
def byPosition (qs : List Position) (P : B → B) (branch : Nat → Position → B → B) (b : B) : B :=
  split (qs.map Position.type) P (qs.zipIdx.map fun (q, k) => branch k q) b

def constructorTerm (F : B) (j : Nat) (c : Constructor) : B :=
  ann (lams D.params.length [F] fun ps' => lams c.args.length ps' fun env =>
    let ps := ps'.dropLast
    let n := c.args.length
    let given := (env.take n).reverse
    let t := ann (tuple ((c.args.zip given).filterMap fun (a, x) => a.shape.map fun _ => x))
      (tupleType c.shape ps)
    let s := node D ps j t
    let recs := (c.args.zip given).filterMap fun (a, x) => if a.shape.isNone then some x else none
    let qs := positions c ps t
    let child (q : Position) (k : Nat) (x : B) : B :=
      apps (recs.getD k empty) (components q.tele.length x)
    if indexed D then
      let sub := byPosition qs (fun _ => tree D ps) fun k q x => fst (child q k x)
      pair (sup s (lam sub))
        (pair (lam fun b => byPosition qs (fun b => Good D ps (sub b) (next D ps s b))
            (fun k q x => snd (child q k x)) b)
          (refl (tuple (c.out.map (embed · env)))))
    else sup s (lam fun b => byPosition qs (fun _ => tree D ps) (fun k q x => child q k x) b))
    (constructorType D F c)

/-! ### The eliminator -/

/-- The type of the case for a constructor. `P` is the motive. -/
def caseType (P C : B) (c : Constructor) (ps' : List B) : B :=
  let rec go : List Arg → List B → B
    | [], env =>
      app (apps P (c.out.map (embed · env)))
        (apps (apps C ps'.dropLast.reverse) (env.take c.args.length).reverse)
    | .plain A :: r, env => pi (embed A env) fun x => go r (x :: env)
    | .recursive tele is :: r, env =>
      pi (binds .pi tele env fun env' =>
          apps (ps'.getLastD empty) (ps'.dropLast.reverse ++ is.map (embed · env'))) fun x =>
        if tele.isEmpty then pi (app (apps P (is.map (embed · env))) x) fun _ => go r (x :: env)
        else go r (x :: env)
  go c.args ps'

/-- `Π (parameters) (indices) (x : F …) (P : …) (cases). body`, where `P` gives types in `Type_l` -/
def telescope (F : B) (Cs : List B) (l : B)
    (body : (ps is : List B) → (x P : B) → (cases : List B) → B) : B :=
  binds .pi D.params [F] fun ps' =>
    let ps := ps'.dropLast.reverse
    binds .pi D.indices ps' fun env =>
      let is := (env.take D.indices.length).reverse
      pi (apps F (ps ++ is)) fun x =>
        pi (binds .pi D.indices ps' fun env =>
          pi (apps F (ps ++ (env.take D.indices.length).reverse)) fun _ => typeAt l) fun P =>
          let rec go : List (Constructor × B) → List B → B
            | [], cases => body ps is x P cases.reverse
            | (c, C) :: r, cases => pi (caseType P C c ps') fun case => go r (case :: cases)
          go (D.constructors.zip Cs) []

def elimType (F : B) (Cs : List B) : B :=
  pi level fun l => telescope D F Cs l fun _ is x P _ => app (apps P is) x

/-- The arguments of a case. `child` and `hyp` give a recursive argument and its hypothesis. -/
def caseArgs (c : Constructor) (ps : List B) (t : B) (child hyp : Nat → Position → B → B) :
    List B :=
  let qs := positions c ps t
  let env := environment c.shape t ps
  let n := c.args.length
  let rec go : List (Arg × Nat) → Nat → List B
    | [], _ => []
    | (.plain _, i) :: r, k => env.getD (n - 1 - i) empty :: go r k
    | (.recursive tele _, _) :: r, k =>
      let q := qs.getD k ⟨[], [], []⟩
      if tele.isEmpty then child k q star :: hyp k q star :: go r (k + 1)
      else (lams tele.length [] fun xs => child k q (tuple xs.reverse)) :: go r (k + 1)
  go c.args.zipIdx 0

def elimTerm : B :=
  let np := D.params.length
  let ni := D.indices.length
  lam fun _ => lams np [] fun ps => lams ni [] fun is' => lam fun x => lam fun P =>
    lams D.constructors.length [] fun cases' =>
      let is := is'.reverse
      let case (j : Nat) := cases'.reverse.getD j empty
      let W := tree D ps
      let node := node D ps
      let place (c : Constructor) (t : B) (k : Nat) (x : B) : B :=
        inject k (positions c ps t).length x
      if indexed D then
        let I := I D ps
        let P' (i w g : B) : B := app (apps P (components ni i)) (pair w g)
        let all (w : B) : B := pi I fun i => pi (Good D ps w i) fun g => P' i w g
        let Fs (s : B) := pi (Pos D ps s) fun _ => W
        let M (s : B) : B := pi (Fs s) fun f =>
          pi (pi (Pos D ps s) fun b => all (app f b)) fun _ => all (ann (sup s f) W)
        apps (wrec (lam all)
          (lam fun s => lam fun f => lam fun ih =>
            app (app (byConstructor D ps M (fun j c t =>
              lam fun f => lam fun ih => lam fun i => lam fun g =>
                let s := node j t
                let child (k : Nat) (_ : Position) (x : B) : B :=
                  pair (app f (place c t k x)) (app (fst g) (place c t k x))
                let hyp (k : Nat) (q : Position) (x : B) : B :=
                  apps ih [place c t k x, q.index (q.inner x), app (fst g) (place c t k x)]
                fun d => .J (I d) (out D ps s d)
                  (lam (fun i' => lam fun e => P' i' (sup s f) (pair (fst g) e)) d)
                  (apps (case j) (caseArgs c ps t child hyp) d) (i d) (snd g d)) s) f) ih)
          (fst x)) [tuple is, snd x]
      else
        let M (s : B) : B := pi (pi (Pos D ps s) fun _ => W) fun f =>
          pi (pi (Pos D ps s) fun b => app P (app f b)) fun _ => app P (sup s f)
        wrec (lam fun w => app P w)
          (lam fun s => lam fun f => lam fun ih =>
            app (app (byConstructor D ps M (fun j c t =>
              lam fun f => lam fun ih =>
                let child (k : Nat) (_ : Position) (x : B) : B := app f (place c t k x)
                let hyp (k : Nat) (_ : Position) (x : B) : B := app ih (place c t k x)
                apps (case j) (caseArgs c ps t child hyp)) s) f) ih) x

/-- The computation rule of a constructor: the eliminator gives the case, applied to the arguments,
where each hypothesis is the eliminator again. -/
def computation (F : B) (Cs : List B) (E : B) (j : Nat) (c : Constructor) : B :=
  let rule (l : B) (ps' : List B) (P : B) (cases env : List B) (last : B → B → B → B) : B :=
    let ps := ps'.dropLast.reverse
    let n := c.args.length
    let xs := (env.take n).reverse
    let elim (is : List B) (x : B) := apps E (l :: ps ++ is ++ [x, P] ++ cases)
    let is := c.out.map (embed · env)
    let x := apps (Cs.getD j empty) (ps ++ xs)
    let args := (c.args.zip xs).zipIdx.flatMap fun ((a, x), i) => match a with
      | .recursive [] is => [x, elim (is.map (embed · (env.drop (n - i)))) x]
      | _ => [x]
    last (app (apps P is) x) (elim is x) (apps (cases.getD j empty) args)
  let argTypes (ps' : List B) (body : List B → B) : B :=
    let rec bindArgs : Nat → Src → List B → B
      | n + 1, .bind .pi A C, env => pi (embed A env) fun x => bindArgs n C (x :: env)
      | _, _, env => body env
    bindArgs c.args.length c.type ps'
  let T := pi level fun l => binds .pi D.params [F] fun ps' =>
    pi (binds .pi D.indices ps' fun env =>
      pi (apps F (ps'.dropLast.reverse ++ (env.take D.indices.length).reverse)) fun _ =>
        typeAt l) fun P =>
      let rec go : List (Constructor × B) → List B → B
        | [], cases => argTypes ps' fun env => rule l ps' P cases.reverse env id
        | (c, C) :: r, cases => pi (caseType P C c ps') fun case => go r (case :: cases)
      go (D.constructors.zip Cs) []
  let t := lam fun l => lams D.params.length [F] fun ps' => lam fun P =>
    lams D.constructors.length [] fun cases => lams c.args.length ps' fun env =>
      rule l ps' P cases.reverse env fun _ _ r => refl r
  ann t T

/-! ## Checking the translation -/

/-- A declared type, every part of it accepted by the checker. -/
structure Family where
  type : Def
  constructors : List (String × Def)
  elim : Elim
  /-- the computation rule of each constructor, as a proof of an equality -/
  computes : List Def

def declare (D : Decl) : Except Fault Family := do
  let say {α} (r : Except Message α) (what : String) : Except Fault α :=
    r.mapError fun e => .bad fun n => s!"{what}: {e n}"
  let inner {α} (r : Except Message α) (what : String) : Except Fault α :=
    r.mapError fun e => .outside s!"data ({what} could not be translated)\n  {e fun _ => none}"
  -- what was written, with `F` as a variable
  let _ ← say (define (familyType D 0)) D.name
  for c in D.constructors do
    let _ ← say (define (pi (familyType D) (fun F => constructorType D F c) 0)) c.name
  if indexed D then
    let small := ann (lams D.params.length [] (I D)) (binds .pi D.params [] fun _ => type)
    if (define (small 0)) matches .error _ then
      throw (.outside "data (an index in a type above Type_0)")
  let F ← say (define (family D 0)) s!"{D.name} does not fit in Type_0"
  let F' : B := fun _ => F.src
  let Cs ← D.constructors.zipIdx.mapM fun (c, j) => inner (define (constructorTerm D F' j c 0)) c.name
  let Cs' : List B := Cs.map fun C _ => C.src
  let E ← inner (define (ann (elimTerm D) (elimType D F' Cs') 0)) "the eliminator"
  let ⟨term, some T, ok⟩ := E | throw (.outside "data (an eliminator without a type)")
  let E' : B := fun _ => E.src
  let computes ← D.constructors.zipIdx.mapM fun (c, j) =>
    inner (define (computation D F' Cs' E' j c 0)) s!"the computation rule of {c.name}"
  return {
    type := F
    constructors := (D.constructors.map (·.name)).zip Cs
    elim := {
      family := F.term
      arity := D.params.length + D.indices.length
      indices := D.indices.length
      term, type := T, ok }
    computes }

end Data

end Proof.Lcore
