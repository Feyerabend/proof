import Proof.LarkQuestion
import LcoreReader
import Lcore

/-!
# Theorems that lcore vouches for

`Lcore.lean` writes the theorems of a Lark file for lcore. Here lcore's answer is brought back. The
program that `judge` accepted gives, by `Book.questions`, a list of types in lcore, and if each of
them has a proof there, `Book.theorems_true` says that the theorems are true when the program runs.

What is here only looks for the proofs. The types come from `Book.questions`, and every proof goes
through the checker, so a mistake here can lose a theorem but not let a false one in. That the
theorem and the program were read correctly from the Lark file is only tested.
-/

namespace LarkKernel
open Proof Proof.Lark Proof.Lcore
open Lcore.Tm Lcore.Library
open LarkCheck (Env Typ Verdicts Dats declsOf AOf)

instance : Monad List where
  pure x := [x]
  bind xs f := xs.flatMap f

abbrev Tm := Proof.Lcore.Tm
abbrev Ctx := Proof.Lcore.Ctx

/-! ## From terms back to what the checker reads

A term has no types in it, but the checker needs some. The accepted definitions are recognized, and
the rest is found from the types of the variables. -/

/-- The accepted terms and their types. Different types can have the same term. -/
abbrev Table := Std.HashMap UInt64 (List Def)

def Table.push (T : Table) (d : Def) : Table := T.insert d.term.code (d :: T.getD d.term.code [])

def Table.find (T : Table) (t : Tm) : List (Src × Tm) :=
  if t.free > 0 then [] else (T.getD t.code []).filterMap fun d =>
    if d.term = t then d.type.map (d.src, ·) else none

/-- Put `a` in place of variable 0. -/
def put (a t : Tm) : Tm := t.sub (cons a .var)
def head (t : Tm) : Tm := (whnf t).1
/-- Take a term apart into its head and its arguments. -/
def spine (t : Tm) : Tm × List Tm := go t []
where go : Tm → List Tm → Tm × List Tm
  | .app f a, as => go f (a :: as)
  | t, as => (t, as)

/-- Where the evaluation of `t` stops: at a variable, or at something else. -/
partial def stuck (t : Tm) : Tm :=
  let t := head t
  match spine t with
  | (.con .boolrec, _ :: _ :: _ :: s :: _) | (.con .natrec, _ :: _ :: _ :: s :: _)
  | (.con .case, _ :: _ :: _ :: s :: _) | (.con .unitrec, _ :: _ :: s :: _)
  | (.con .wrec, _ :: _ :: s :: _) | (.con .fst, s :: _) | (.con .snd, s :: _) => stuck s
  | _ => t

/-- What two terms need before they can be equal. `ok` says that they look equal. -/
inductive Need
  | ok
  /-- Split this variable. -/
  | split (i : Nat)
  /-- Split this term. -/
  | term (t : Tm)
  | no
  deriving Inhabited

def Need.and : Need → Need → Need
  | .no, _ | _, .no => .no
  | .ok, x => x
  | x, _ => x

/-- Compare `a` and `b` under `k` binders. -/
partial def need (k : Nat) (a b : Tm) : Need :=
  if a == b then .ok else
  let (a, b) := (head a, head b)
  if a == b then .ok else
  let blocked : Need :=
    let at' (t : Tm) : Option Need := match stuck t with
      | .var i => if i ≥ k && (match t with | .var _ => false | _ => true) then some (.split (i - k)) else none
      | _ => none
    ((at' a).orElse fun _ => at' b).getD .no
  match a, b with
  | .con .star, _ | _, .con .star => .ok
  | .lam a, .lam b => need (k + 1) a b
  | .lam a, b => need (k + 1) a (.app b.wk (.var 0))
  | a, .lam b => need (k + 1) (.app a.wk (.var 0)) b
  | .app (.app (.con .pair) a) b, p | p, .app (.app (.con .pair) a) b =>
    (need k a (.fst p)).and (need k b (.snd p))
  | .bind _ A B, .bind _ A' B' => (need k A A').and (need (k + 1) B B')
  | a, b =>
    let ((f, as), (g, bs)) := (spine a, spine b)
    if f == g && as.length == bs.length then
      match (as.zip bs).foldl (fun (n : Need) (a, b) => n.and (need k a b)) .ok with
      | .no => blocked
      | n => n
    else blocked

def alike (A B : Tm) : Bool := match need 0 A B with | .ok => true | _ => false

def numeral : Tm → Bool
  | .con .zero => true
  | .app (.con .succ) n => numeral n
  | _ => false

mutual
/-- The type `t`. -/
partial def tyS (T : Table) (Γ : Ctx) (t : Tm) : List Src :=
  match (T.find t).map (·.1) with
  | s :: _ => [s]
  | [] => match t with
    | .base b => [.base b]
    | .app (.con .type) (.con .zero) => [.U 0]
    | .bind k A B => do return .bind k (← tyS T Γ A) (← tyS T (A :: Γ) B)
    | .app (.app (.con .sum) A) B => do return .sum (← tyS T Γ A) (← tyS T Γ B)
    | .app (.app (.app (.con .id) A) a) b => do
      return .id (← tyS T Γ A) (← down T Γ a A) (← down T Γ b A)
    | t => ((up T Γ t).take 1).map (·.1)

/-- The term `t`, and its type. -/
partial def up (T : Table) (Γ : Ctx) (t : Tm) : List (Src × Tm) :=
  match T.find t with
  | s :: ss => s :: ss
  | [] => match t with
    | .var i => ((look Γ i).map fun A => (.var i, A.1)).toList
    | .base _ | .bind .. | .app (.app (.con .sum) _) _ => (tyS T Γ t).map (·, .U 0)
    | .con .zero => [(.zero, .nat)]
    | .con .tt => [(.tt, .bool)]
    | .con .ff => [(.ff, .bool)]
    | .con .star => [(.star, .unit)]
    | .app (.con .succ) n => do return (.succ (← down T Γ n .nat), .nat)
    | .app (.con .inl) n | .app (.con .inr) n =>
      if numeral n then do return (.ann (← down T Γ t int) (.sum (.base .nat) (.base .nat)), int) else []
    | .app (.con .fst) p => do
      let (p', A) ← up T Γ p
      let .bind .sig A _ := head A | []
      return (.fst p', A)
    | .app (.con .snd) p => do
      let (p', A) ← up T Γ p
      let .bind .sig _ B := head A | []
      return (.snd p', put (.fst p) B)
    | .app (.app (.app (.app (.con .boolrec) (.lam P)) x) y) c => do
      return (.boolrec (.lam (← tyS T (.bool :: Γ) P)) (← down T Γ x (put .tt P))
        (← down T Γ y (put .ff P)) (← down T Γ c .bool), put c P)
    | .app (.app (.app (.app (.con .natrec) (.lam P)) x) y) n => do
      let next := P.sub (cons (.succ (.var 1)) fun i => .var (i + 2))
      return (.natrec (.lam (← tyS T (.nat :: Γ) P)) (← down T Γ x (put .zero P))
        (← down T Γ y (.pi .nat (.pi P next))) (← down T Γ n .nat), put n P)
    | .app (.app (.app (.app (.con .case) (.lam P)) l) r) s => do
      let (s', S) ← up T Γ s
      let .app (.app (.con .sum) A) B := head S | []
      let at' (c : Tm) := P.sub (cons c fun i => .var (i + 1))
      return (.case (.lam (← tyS T (S :: Γ) P)) (← down T Γ l (.pi A (at' (.inl (.var 0)))))
        (← down T Γ r (.pi B (at' (.inr (.var 0))))) s', put s P)
    | .app f a => match up T Γ f with
      | [] => call T Γ f a []
      | fs => do
        let (f', F) ← fs
        let .bind .pi A B := head F | []
        return (.app f' (← down T Γ a A), put a B)
    | _ => []

/-- The function `f`, which is applied to arguments of the types `As`. -/
partial def use (T : Table) (Γ : Ctx) (f : Tm) (As : List Tm) : List (Src × Tm) :=
  match f, As with
  | .lam b, A :: As => do
    let (b', B) ← use T (A :: Γ) b (As.map (·.wk))
    return (.ann (.lam b') (.bind .pi (← tyS T Γ A) (← tyS T (A :: Γ) B)), .bind .pi A B)
  | t@(.app f a), _ :: _ => match up T Γ t with
    | [] => call T Γ f a As
    | ts => ts
  | t, _ => up T Γ t

/-- `use` for `f a`. -/
partial def call (T : Table) (Γ : Ctx) (f a : Tm) (As : List Tm) : List (Src × Tm) := do
  let (a', A) ← up T Γ a
  let (f', F) ← use T Γ f (A :: As)
  let .bind .pi A' B := head F | []
  if alike A A' then return (.app f' a', put a B) else []

/-- The term `t`, which should have the type `A`. -/
partial def down (T : Table) (Γ : Ctx) (t A : Tm) : List Src :=
  match (T.find t).filter fun (_, B) => alike A B with
  | (s, _) :: _ => [s]
  | [] => match t, head A with
    | .lam b, .bind .pi A B => (down T (A :: Γ) b B).map .lam
    | .app (.app (.con .pair) a) b, .bind .sig A B => do
      return .pair (← down T Γ a A) (← down T Γ b (put a B))
    | .app (.con .inl) a, .app (.app (.con .sum) A) _ => (down T Γ a A).map .inl
    | .app (.con .inr) a, .app (.app (.con .sum) _) B => (down T Γ a B).map .inr
    | t, .app (.con .type) _ => tyS T Γ t
    | t, _ => match (up T Γ t).filter fun (_, B) => alike A B with
      | (s, _) :: _ => [s]
      | [] => match t with
        | .app (.lam b) a => do
          let (a', X) ← up T Γ a
          let b' ← down T (X :: Γ) b A.wk
          return .app (.ann (.lam b') (.bind .pi (← tyS T Γ X) (← tyS T (X :: Γ) A.wk))) a'
        | _ => []
end

/-! ## Asking lcore -/

abbrev Res := Except String

def one (what : String) : List α → Res α
  | a :: _ => .ok a
  | [] => .error s!"{what} cannot be written"

/-- An accepted term with a type. -/
def proven (d : Def) : Res Proven := match d with
  | ⟨t, some A, h⟩ => .ok ⟨t, A, h⟩
  | _ => .error "a term without a type"

def Proven.def (p : Proven) : Def := ⟨p.term, some p.type, p.ok⟩
def Proven.src (p : Proven) : Src := .defn p.term p.type p.ok

/-- Let the checker see that `s` has the type `A`. -/
def prove (T : Table) (what : String) (A : Tm) (s : Src) : Res Proven := do
  let A' ← one s!"{what}: the type" (tyS T [] A)
  match define (.ann s A') with
  | .error m => throw s!"{what}: lcore says no: {m fun _ => none}"
  | .ok d =>
    let p ← proven d
    if p.type == A then return p else throw s!"{what}: the type became another"

/-! ## Splitting

Two functions that do the same can go through their arguments in different ways: lcore's own goes
by induction, and the one from the program takes one step and then calls the function. They are
equal in each case for the arguments, so the arguments are split until lcore sees it. -/

/-- A type whose elements are built by constructors: these with their fields, and if a field has the
type itself. -/
structure Shape where
  type : Proven
  elim : Elim
  cons : List (Proven × List (Tm × Bool))

/-- A proof of the type `G`, which is `Π .. Id A l r`. -/
partial def split (T : Table) (S : List Shape) (fuel : Nat) (Γ : Ctx) (G : Tm) : Res Src := do
  match G with
  | .bind .pi A B => return .lam (← split T S fuel (A :: Γ) B)
  | .app (.app (.app (.con .id) A) l) r =>
    match need 0 l r, fuel with
    | .split i, fuel + 1 =>
      let some ⟨X, _⟩ := look Γ i | throw "a variable without a type"
      -- `G` with `c` for the variable, under `m` new binders
      let new (m : Nat) (c : Tm) := G.sub fun j => if j = i then c else .var (j + m)
      let P ← one "the goal" (tyS T (X :: Γ) (new 1 (.var 0)))
      match head X with
      | .base .bool =>
        return .boolrec (.lam P) (← split T S fuel Γ (new 0 .tt)) (← split T S fuel Γ (new 0 .ff)) (.var i)
      | .base .unit => return .unitrec (.lam P) (← split T S fuel Γ (new 0 .star)) (.var i)
      | .app (.app (.con .sum) A) B =>
        return .case (.lam P) (.lam (← split T S fuel (A :: Γ) (new 1 (.inl (.var 0)))))
          (.lam (← split T S fuel (B :: Γ) (new 1 (.inr (.var 0))))) (.var i)
      | _ =>
        let some s := S.find? (·.type.term == X) | throw "a type that cannot be split"
        let mut arms := []
        for (c, fs) in s.cons do
          -- Each field, and after it the answer for it if it has the type itself, which is not used.
          let (Δ, xs) := fs.foldl (init := (Γ, ([] : List Nat))) fun (Δ, xs) (A, own) =>
            let xs := 0 :: xs.map (· + 1)
            if own then (.unit :: A :: Δ, xs.map (· + 1)) else (A :: Δ, xs)
          let m := Δ.length - Γ.length
          let t := xs.reverse.foldl (fun t x => Tm.app t (.var x)) c.term
          let b ← split T S fuel Δ (new m t)
          arms := (Nat.fold m (fun _ _ b => Src.lam b) b) :: arms
        let P := Src.ann (.lam P) (.bind .pi (Proven.src s.type) (.U 0))
        return arms.reverse.foldl .app (.elim s.elim (.var i) P)
    | _, _ => return .refl (← one "a side" (down T Γ l A))
  | _ => throw "not an equality"

/-! ## The book of types -/

open Data (B lam app apps ann pi)

/-- The accepted types so far. -/
structure Shelf where
  table  : Table := {}
  shapes : List Shape := []
  book   : Book := ⟨[], []⟩

/-- All pairs in a type. -/
def pairs : Ty → List (Ty × Ty)
  | .prod a b => pairs a ++ pairs b ++ [(a, b)]
  | .sum a b | .fn a b => pairs a ++ pairs b
  | _ => []

def closedB (s : Src) : B := fun _ => s

/-- The right-hand side of a pair or a datatype: eliminator, constructor and proof, in that order. -/
def Shelf.parts (s : Shelf) (what : String) (ty : Proven) (con elim : Src)
    (conTy : Tri → Tm) (elimTy : Tri → Tm) (eqTy : Tri → Tm) : Res (Parts × Table) := do
  let tri : Tri := ⟨ty.term, .star, .star⟩
  let c ← prove s.table s!"{what}: the constructor" (conTy tri) con
  let e ← prove s.table s!"{what}: the eliminator" (elimTy tri) elim
  let tri : Tri := ⟨ty.term, c.term, e.term⟩
  let T := (s.table.push (Proven.def c)).push (Proven.def e)
  let q ← prove T s!"{what}: the proof" (eqTy tri) (← split T s.shapes 50 [] (eqTy tri))
  return (⟨ty, c, e, q⟩, T)

/-- Split the pairs in `x`, whose type is `fields ts`. -/
def fieldsOf (B' : Book) (R : B) : List Ty → B → (List B → B) → Res B
  | [], _, k => .ok (k [])
  | [_], x, k => .ok (k [x])
  | t :: ts, x, k => do
    let some p := B'.prod.lookup (t, LarkCheck.fields ts) | throw "a pair is missing"
    -- The rest is found first, so that a missing pair is noticed.
    let _ ← fieldsOf B' R ts x fun _ => x
    let rest (y : B) (k : List B → B) : B := match fieldsOf B' R ts y k with | .ok b => b | .error _ => y
    return app (apps (closedB (Proven.src p.elim)) [R, lam fun a => lam fun y => rest y fun xs => k (a :: xs)]) x

/-- The fields as one value. -/
def tuple (B' : Book) : List (Ty × B) → B
  | [] => Data.star
  | [(_, x)] => x
  | (t, x) :: xs => match B'.prod.lookup (t, LarkCheck.fields (xs.map (·.1))) with
    | some p => apps (closedB (Proven.src p.con)) [x, tuple B' xs]
    | none => x

/-- The constructors in lcore from the body of a datatype. -/
def toCons (B' : Book) (R : B) : List (Src × List Ty) → B → Res B
  | [], _ => .error "a type without constructors"
  | [(c, ts)], x => fieldsOf B' R ts x (apps (closedB c))
  | (c, ts) :: cs, x => do
    let l (y : B) := fieldsOf B' R ts y (apps (closedB c))
    let _ ← l x
    let _ ← toCons B' R cs x
    let get (r : Res B) : B := match r with | .ok b => b | .error _ => x
    return fun d => .case (.lam (R (d + 1))) (lam (fun y => get (l y)) d)
      (lam (fun y => get (toCons B' R cs y)) d) (x d)

/-- The value of the body for constructor `i` of `n`. -/
def inject : Nat → Nat → B → B
  | _, 0, x | _, 1, x => x
  | 0, _, x => Data.inl x
  | i + 1, n + 1, x => Data.inr (inject i n x)

def Shelf.addPair (s : Shelf) (a b : Ty) : Res Shelf := do
  if (s.book.prod.lookup (a, b)).isSome then return s
  let I := s.book.interp
  let ty ← prove s.table "a pair" (.U 0) (← one "a pair" (tyS s.table [] (.bind .sig (I.ty a) (I.ty b))))
  let s := { s with table := s.table.push (Proven.def ty) }
  let con := lam (fun x => lam fun y => Data.pair x y) 0
  let elim := lam (fun _ => lam fun k => lam fun p => apps k [Data.fst p, Data.snd p]) 0
  let (p, T) ← s.parts "a pair" ty con elim (·.conTy₂ (I.ty a) (I.ty b)) (·.elimTy₂ (I.ty a) (I.ty b))
    (·.eqTy₂ (I.ty a) (I.ty b))
  return { s with table := T, book := { s.book with prod := s.book.prod ++ [((a, b), p)] } }

/-- `elim` for a shape, with an arm for each constructor from its fields. -/
def Shape.fold (S : Shape) (R x : B) (arm : Nat → List B → B) : B :=
  let P : B := ann (lam fun _ => R) (pi (closedB (Proven.src S.type)) fun _ => Data.type)
  let arms := S.cons.zipIdx.map fun ((_, fs), i) => go (arm i) fs []
  apps (fun d => .elim S.elim (x d) (P d)) arms
where
  go (arm : List B → B) : List (Tm × Bool) → List B → B
    | [], xs => arm xs.reverse
    | (_, false) :: fs, xs => lam fun x => go arm fs (x :: xs)
    | (_, true) :: fs, xs => lam fun x => lam fun _ => go arm fs (x :: xs)

/-- What the writer calls a type in the program. -/
structure Written where
  ty   : Ty
  /-- the fields of the constructors -/
  cons : List (List Ty)
  fam  : Data.Family

/-- The types that the writer wrote. The names come first, since the types can use each other. -/
def shelf (T : Table) (ws : List Written) : Res Shelf := do
  let mut s : Shelf := { table := T }
  let mut named : List (Written × Proven) := []
  for w in ws do
    let p ← proven w.fam.type
    s := { s with table := s.table.push w.fam.type }
    for (_, c) in w.fam.constructors do s := { s with table := s.table.push c }
    named := named ++ [(w, p)]
  -- For now only the types are right.
  let dummy (p : Proven) : Parts := ⟨p, p, p, p⟩
  let early (done : Book) : Book := ⟨
    done.data ++ named.filterMap fun (w, p) => match w.ty with
      | .data d => some (d, dummy p) | _ => none,
    done.prod ++ named.filterMap fun (w, p) => match w.ty with
      | .prod a b => some ((a, b), dummy p) | _ => none⟩
  let mut shapes := []
  for (w, p) in named do
    let I := (early ⟨[], []⟩).interp
    -- A field with a pair in it needs the type of the pair, which is made below.
    let cs ← (w.fam.constructors.zip w.cons).mapM fun ((_, c), ts) => do
      return (← proven c, ts.map fun t => (I.ty t, t == w.ty))
    shapes := shapes ++ [⟨p, w.fam.elim, cs⟩]
  s := { s with shapes }
  let mut done : Book := ⟨[], []⟩
  for (w, p) in named do
    if let .prod a b := w.ty then
      let I := (early done).interp
      let some S := shapes.find? (·.type.term == p.term) | throw "a pair is missing"
      let some (c, _) := S.cons.head? | throw "a pair is missing"
      let elim := lam (fun R => lam fun k => lam fun x => Shape.fold S R x fun _ xs => apps k xs) 0
      let (q, T) ← s.parts "a pair" p (Proven.src c) elim (·.conTy₂ (I.ty a) (I.ty b))
        (·.elimTy₂ (I.ty a) (I.ty b)) (·.eqTy₂ (I.ty a) (I.ty b))
      done := { done with prod := done.prod ++ [((a, b), q)] }
      s := { s with table := T }
  -- The pairs of fields. `early` still holds the names of the datatypes.
  s := { s with book := early done }
  for (w, _) in named do
    for (a, b) in (w.cons.map LarkCheck.fields).flatMap pairs do s ← s.addPair a b
  -- The pairs without the names that `early` added.
  let own := done.prod.length
  done := { done with prod := done.prod ++ s.book.prod.drop (2 * own) }
  for (w, p) in named do
    if let .data d := w.ty then
      let I := s.book.interp
      let X := I.ty (LarkCheck.bodyOf w.cons)
      let some S := shapes.find? (·.type.term == p.term) | throw "a type is missing"
      let cs := S.cons.zip w.cons
      let D := closedB (Proven.src p)
      let _ ← toCons s.book D (cs.map fun ((c, _), ts) => (Proven.src c, ts)) Data.star
      let con := lam (fun x => match toCons s.book D (cs.map fun ((c, _), ts) => (Proven.src c, ts)) x with
        | .ok b => b | .error _ => x) 0
      let elim := lam (fun R => lam fun k => lam fun x => Shape.fold S R x fun i xs =>
        app k (inject i w.cons.length (tuple s.book ((w.cons.getD i []).zip xs)))) 0
      let (q, T) ← s.parts "a datatype" p con elim (·.conTy X) (·.elimTy X) (·.eqTy X)
      done := { done with data := done.data ++ [(d, q)] }
      s := { s with table := T }
  return { s with book := done }

/-! ## The theorems -/

/-- One step at the head of `t`, if it is a function with its argument or a choice that is made. -/
partial def expose (t : Tm) : Tm :=
  match spine t with
  | (.lam b, a :: as) => expose (as.foldl .app (put a b))
  | (.con .boolrec, _ :: x :: y :: c :: as) => match expose c with
    | .con .tt => expose (as.foldl .app x)
    | .con .ff => expose (as.foldl .app y)
    | _ => t
  | _ => t

/-- A proof of what the program's theorem says, from the writer's theorem `p`. With a condition the
program has a choice on the left side, and `p` wants to know that the condition is true. -/
partial def fromThm (T : Table) (p : Src) (cond : Bool) (Γ : Ctx) (n : Nat) (G : Tm) : Res Src := do
  match G with
  | .bind .pi A B => return .lam (← fromThm T p cond (A :: Γ) (n + 1) B)
  | .app (.app (.app (.con .id) A) l) r =>
    let use (m : Nat) := Nat.fold n (fun i _ f => Src.app f (.var (m + (n - 1 - i)))) p
    if !cond then return use 0
    match spine (expose l) with
    | (.con .boolrec, [P, x, y, c]) =>
      let G (z : Tm) (m : Nat) := Tm.Id (shift m A) (.boolrec (shift m P) (shift m x) (shift m y) z) (shift m r)
      let motive ← one "the condition" (tyS T (.bool :: Γ) (.pi (.Id .bool (shift 1 c) (.var 0)) (G (.var 1) 2)))
      let c' ← one "the condition" (down T Γ c .bool)
      let r' ← one "the right side" (down T (.unit :: Γ) (shift 1 r) (shift 1 A))
      return .app (.boolrec (.lam motive) (.lam (.app (use 1) (.var 0))) (.lam (.refl r')) c') (.refl c')
    | _ => throw "the condition is not seen"
  | _ => throw "not an equality"
where shift (m : Nat) (t : Tm) : Tm := t.sub fun i => .var (i + m)

/-- The proofs that have been found, by what they prove. -/
abbrev Proofs := List Proven

def answered (ps : Proofs) (q : Tm) : Option {p : Proven // p.type = q} :=
  ps.findSome? fun p => if h : p.type = q then some ⟨p, h⟩ else none

def allAnswered (ps : Proofs) : (qs : List Tm) → Option (PLift (∀ q ∈ qs, ∃ p : Proven, p.type = q))
  | [] => some ⟨fun _ h => nomatch h⟩
  | q :: qs => do
    let ⟨p, h⟩ ← answered ps q
    let ⟨k⟩ ← allAnswered ps qs
    return ⟨fun q' m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨p, h⟩
      · exact k q' m⟩

/-- The theorems `Ts` are true when the program `e` runs. -/
abbrev True' (D : Dats) (e : AOf D t) (Ts : List Checker.Thm) : Prop :=
  letI := declsOf D; Checker.Runs (fun vs => ∀ T ∈ Ts, T.True vs) e .id []

/-- The proofs that lcore accepted show the theorems. -/
def decide' (D : Dats) (e : AOf D t) (B : Book) (ps : List Plan) (Ts : List Checker.Thm) (known : Proofs) :
    Option (PLift (True' D e Ts)) :=
  letI := declsOf D
  match h : B.questions ps Ts e with
  | none => none
  | some qs => (allAnswered known qs).map fun ⟨k⟩ => ⟨B.theorems_true h k⟩

/-- info: 'LarkKernel.decide'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decide'

/-- What came of a theorem: a proof in Lean, or why there is none. -/
structure Answer where
  name : String
  why  : Option String

/-- The program with a function for each theorem that can be read, and the numbers of these. -/
partial def judged (ds : List LarkCheck.Decl) (ts : List LarkCheck.ThmD) (env : Env) (bad : List (String × String)) :
    Res (Verdicts × List (String × Checker.Thm) × List (String × String)) := do
  let mut bad := bad
  let mut gen : LarkCheck.Gen := {}
  let mut Ts : List (String × Checker.Thm) := []
  for (T, i) in ts.zipIdx do
    if (bad.lookup T.name).isNone then
      -- Only the statement is used, so the proof can be anything.
      match (LarkCheck.elabThm env i { T with pf := .compute T.line }).run gen with
      | .ok (t, g) => gen := g; Ts := Ts ++ [(T.name, t)]
      | .error e => bad := (T.name, e) :: bad
  let w ← LarkCheck.judge (ds ++ gen.fns.toList.map (·.1))
  let worse := Ts.filterMap fun (n, _) => (w.reports.find? (·.name == s!"theorem {n}")).bind fun r =>
    match r.v with | .ok => none | .no e | .out e => some (n, e)
  if !worse.isEmpty then judged ds ts env (worse ++ bad)
  else
    let names := w.reports.map (·.name)
    return (w, Ts.map fun (n, t) => (n, { t with num := (names.findIdx? (· == s!"theorem {n}")).getD names.length }), bad)

/-- Ask lcore about the theorems `ts` of the program `ds`. -/
def answers (ds : List LarkCheck.Decl) (ts : List LarkCheck.ThmD) (v : Verdicts) : Res (List Answer) := do
  let (lines, st) ← LarkCheck.Lcore.write v.env ds ts
  let defs := (Reader.commands ("\n".intercalate lines)).foldl (fun defs c => (command defs c).2.2) []
  let defn (n : String) : Option Def := match defs.lookup n with | some (.accepted d) => some d | _ => none
  let mut T : Table := defs.foldl (fun T (_, e) => match e with | .accepted d => T.push d | _ => T) {}
  for (n, t, B) in [("+", intAdd, int), ("-", intSub, int), ("*", intMul, int), ("/", intDiv, int),
    ("<=", intLeq, .bool), ("==", intSame, .bool)] do
    if (T.find t).isEmpty then
      let A := .pi int (.pi int B)
      let p ← prove T n A (← one n (down T [] t A))
      T := T.push (Proven.def p)
  let (w, Ts, bad) ← judged ds ts v.env []
  let some ⟨D, _, e⟩ := w.prog | throw "the program is not accepted as a whole"
  let E := w.env
  let mut ws : List Written := []
  for d in st.datas do
    let some (.family F) := defs.lookup d.name | throw s!"lcore does not accept the type {d.name}"
    let ty ← LarkCheck.runM (d.ty.toTy E)
    let cons ← match ty with
      | .prod a b => pure [[a, b]]
      | .data n => (·.map (·.2)) <$> LarkCheck.runM (LarkCheck.consOf E n)
      | _ => throw s!"the type {d.name} is not a datatype"
    ws := ws ++ [⟨ty, cons, F⟩]
  let s ← shelf T ws
  let mut known : Proofs := []
  let mut out := []
  let ask ps Ts := letI := declsOf D; s.book.questions ps Ts e
  -- What has no counterpart is left out.
  let mut use : List Plan := []
  let mut lost : List String := []
  for r in w.reports do
    let p : Plan := match st.fns.find? fun f => f.key == (r.name, r.tys.map (LarkCheck.ofTy E)) with
      | some f => match defn f.name with | some d => .given d.term | none => .skip
      | none => .skip
    if (ask (use ++ [p]) []).isSome then use := use ++ [p]
    else
      use := use ++ [.skip]
      lost := lost ++ [r.name]
  let plans (t : String) : List Plan := (w.reports.zip use).map fun (r, p) =>
    if r.name == s!"theorem {t}" then .direct else p
  for t in ts do
    let r : Res Proofs := do
      if let some e := bad.lookup t.name then throw e
      let some T := Ts.lookup t.name | throw "it is not in the program"
      let some k := st.thms.find? (·.src == t.name) | throw "it cannot be written for lcore"
      let some d := defn k.name | throw "lcore does not accept the proof"
      let some qs := ask (plans t.name) [T]
        | throw <| if lost.isEmpty then "it has a parameter that takes a function, or something else that cannot be asked"
            else s!"it may use something that has no counterpart: {", ".intercalate lost}"
      let mut known := known
      for (q, i) in qs.zipIdx do
        if (answered known q).isNone then
          let what := if i + 1 == qs.length then "the theorem" else "a function"
          let proof ← if i + 1 == qs.length then fromThm s.table d.src t.cond.isSome [] 0 q
            else match q with
              | .app (.app (.app (.con .id) A) f) _ => pure (.refl (← one what (down s.table [] f A)))
              | _ => split s.table s.shapes 50 [] q
          known := (← prove s.table what q proof) :: known
      let some _ := decide' D e s.book (plans t.name) [T] known | throw "an answer is missing"
      return known
    match r with
    | .ok ps => known := ps; out := out ++ [⟨t.name, none⟩]
    | .error e => out := out ++ [⟨t.name, some e⟩]
  return out

end LarkKernel
