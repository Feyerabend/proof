import Lark.Proof.Question
import Lcore.Check.Reader
import Lark.Check.Lcore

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

/-- The outermost condition that the evaluation of `t` stops at, if it is not a variable. -/
partial def cond? (t : Tm) : Option Tm :=
  match spine (head t) with
  | (.con .boolrec, _ :: _ :: _ :: s :: _) => match head s with
    | .var _ => none
    | _ => some s
  | (.con .natrec, _ :: _ :: _ :: s :: _) | (.con .case, _ :: _ :: _ :: s :: _)
  | (.con .unitrec, _ :: _ :: s :: _) | (.con .wrec, _ :: _ :: s :: _)
  | (.con .fst, s :: _) | (.con .snd, s :: _) => cond? s
  | _ => none

/-- `t` with `k` fewer variables, if it does not use the first `k`. -/
def lower (k : Nat) (t : Tm) : Option Tm :=
  let u := t.sub fun i => .var (i - k)
  if (u.sub fun i => .var (i + k)) == t then some u else none

/-- What two terms need before they can be equal. `ok` says that they look equal. -/
inductive Need
  | ok
  /-- Split one of these variables, or one of these conditions. -/
  | split (is : List Nat) (cs : List Tm)
  | no
  deriving Inhabited

def Need.and : Need → Need → Need
  | .no, _ | _, .no => .no
  | .ok, x | x, .ok => x
  | .split is cs, .split js ds => .split (is ++ js) (cs ++ ds)

/-- Compare `a` and `b` under `k` binders. -/
partial def need (k : Nat) (a b : Tm) : Need :=
  if a == b then .ok else
  let (a, b) := (head a, head b)
  if a == b then .ok else
  let blocked : Need :=
    let at' (t : Tm) : List Nat × List Tm :=
      (match t, stuck t with
        | .var _, _ => []
        | _, .var i => if i ≥ k then [i - k] else []
        | _, _ => [],
       ((cond? t).bind (lower k)).toList)
    match at' a, at' b with
    | ([], []), ([], []) => .no
    | (is, cs), (js, ds) => .split (is ++ js) (cs ++ ds)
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

/-- Evaluate `t`, but stop at the constructors `cs`. -/
partial def show' (cs : List Tm) (t : Tm) : Tm :=
  if cs.contains (spine t).1 then t else match kstep t with
  | some t => show' cs t
  | none => t

/-- `t` with `x` for the condition `c`, wherever evaluation gets to it, or nothing if it does not. -/
partial def swap (cs : List Tm) (c x t : Tm) : Option Tm :=
  if t.free == 0 then none else
  let t := show' cs t
  match t with
  | .lam b => (swap cs c.wk x.wk b).map .lam
  | _ =>
    let (f, as) := spine t
    let new := as.zipIdx.map fun (a, i) =>
      if f == Tm.con .boolrec && i == 3 && alike a c then some x
      -- What is done in each round of a recursion stays as it is.
      else if (f == Tm.con .wrec || f == Tm.con .natrec) && i < 2 then none else swap cs c x a
    if new.all (·.isNone) then none
    else some ((new.zip as).foldl (fun f (n, a) => .app f (n.getD a)) f)

/-- Make `p` into `t` by choosing its free variables, which are the first `n` under `k` binders. -/
partial def fit (n k : Nat) (p t : Tm) (xs : List (Option Tm)) : Option (List (Option Tm)) :=
  if p.free ≤ k then (if p == t || (match need k p t with | .ok => true | _ => false) then some xs else none) else
  let parts (p t : Tm) : Option (List (Option Tm)) := match p, t with
    | .var i, t => if i < k then none else do
      let t ← lower k t
      match xs.getD (i - k) none with
      | some u => if alike u t then some xs else none
      | none => some (xs.set (i - k) (some t))
    | .app f a, .app g b => do fit n k a b (← fit n k f g xs)
    | .lam a, .lam b => fit n (k + 1) a b xs
    | .bind _ A B, .bind _ A' B' => do fit n (k + 1) B B' (← fit n k A A' xs)
    | _, _ => none
  (parts p t).orElse fun _ =>
    let (p', t') := (head p, head t)
    if p' == p && t' == t then none else parts p' t'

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
      -- Most likely an integer.
      if numeral n || (up T Γ n).any (head ·.2 == .nat) then do
        return (.ann (← down T Γ t int) (.sum (.base .nat) (.base .nat)), int)
      else []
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

/-- A function, how many arguments it takes, and what it becomes when it is applied to variables. -/
structure Fun where
  term : Tm
  args : Nat
  body : Tm

def Fun.of (d : Def) : Option Fun := do
  let n := count (← d.type)
  let body := head ((List.range n).foldl (fun f i => .app f (.var i)) d.term)
  -- Only a call that waits for an argument can be recognized.
  match (spine body).1 with
  | .con .wrec => return ⟨d.term, n, body⟩
  | _ => none
where count : Tm → Nat
  | .bind .pi _ B => count B + 1
  | _ => 0

/-- Evaluation leaves the inside of a function where the function calls itself. Here the calls come
back, since the checker cannot see a type for what is inside. -/
partial def refold (T : Table) (F : List Fun) (Γ : Ctx) (t : Tm) : Tm :=
  if !(up T Γ t).isEmpty then t else
  if !(up T Γ (head t)).isEmpty then head t else
  let calls := F.findSome? fun f => do
    let xs ← (← fit f.args 0 f.body t (List.replicate f.args none)).mapM id
    let u := xs.foldl .app f.term
    if alike u t then some (f.term, xs) else none
  match calls with
  | some (f, xs) => xs.foldl (fun f x => .app f (refold T F Γ x)) f
  | none => match t with
    | .app f a => .app (refold T F Γ f) (refold T F Γ a)
    | t => t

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

/-- The terms `ts`, with a new variable for the condition `c`. -/
def swaps (T : Table) (S : List Shape) (F : List Fun) (Γ : Ctx) (c : Tm) (ts : List Tm) : Option (List Tm) :=
  if let .var i := c then some (ts.map fun t => t.sub fun j => .var (if j = i then 0 else j + 1)) else
  let new := ts.map fun t => swap (S.flatMap (·.cons.map (·.1.term))) c.wk (.var 0) t.wk
  if new.all (·.isNone) then none
  else some ((new.zip ts).map fun (n, t) => refold T F (.bool :: Γ) (n.getD t.wk))

/-- A proof that `Id A l r` follows from `Id A l' r'`, when they differ only in where the choices are. -/
partial def follows (T : Table) (S : List Shape) (F : List Fun) (fuel : Nat) (Γ : Ctx) (A l' r' l r : Tm) : Res Src := do
  let onCond (fuel : Nat) (c : Tm) : Res Src := do
    let some [k', s', k, s] := swaps T S F Γ c [l', r', l, r] | throw "a condition that is not seen"
    let P ← one "the goal with a condition" (tyS T (.bool :: Γ) (.pi (.Id A.wk k' s') (.Id A.wk.wk k.wk s.wk)))
    let c' ← one "the condition" (down T Γ (refold T F Γ c) .bool)
    let arm (b : Tm) := follows T S F fuel Γ A (put b k') (put b s') (put b k) (put b s)
    return .boolrec (.lam P) (← arm .tt) (← arm .ff) c'
  match (need 0 l' l).and (need 0 r' r), fuel with
  | .ok, _ => return .lam (.var 0)
  | .split is cs, fuel + 1 =>
    let bools := (is.filter fun i => (look Γ i).any (head ·.1 == .bool)).map Tm.var
    match bools ++ cs with
    | c :: _ => onCond fuel c
    | [] => throw "the theorem says something else in lcore"
  | _, _ => throw "the theorem says something else in lcore"

/-- One step at the head of `t`, if it is a function with its argument or a choice that is made. -/
partial def expose (t : Tm) : Tm :=
  match spine t with
  | (.lam b, a :: as) => expose (as.foldl .app (put a b))
  | (.con .boolrec, _ :: x :: y :: c :: as) => match expose c with
    | .con .tt => expose (as.foldl .app x)
    | .con .ff => expose (as.foldl .app y)
    | _ => t
  | _ => t

/-- `follows` for a theorem with a condition: a proof that `Id A l r` follows from
`Id .bool c tt → Id A l' r'`, where `l` is `r` when the condition is false. -/
partial def followsIf (T : Table) (S : List Shape) (F : List Fun) (fuel : Nat) (Γ : Ctx) (A c l' r' l r : Tm) : Res Src := do
  let shift (m : Nat) (t : Tm) : Tm := t.sub fun i => .var (i + m)
  let H : Tm := .pi (.Id .bool c .tt) (.Id (shift 1 A) (shift 1 l') (shift 1 r'))
  let given (b : Src) : Res Src := do
    return .ann (.lam b) (← one "the theorem" (tyS T Γ (.pi H (.Id (shift 1 A) (shift 1 l) (shift 1 r)))))
  -- From `Id A l' r'`, with `m` more variables.
  let same (m : Nat) (l : Tm) (h : Src) : Res Src := do
    let (l', r', r) := (shift m l', shift m r', shift m r)
    match (need 0 l' l).and (need 0 r' r) with
    | .ok => return h
    | _ => return .app (← follows T S F fuel (Nat.repeat (.unit :: ·) m Γ) (shift m A) l' r' l r) h
  if alike c .tt then return ← given (← same 1 (shift 1 l) (.app (.var 0) (.refl .tt)))
  match spine (expose l), fuel with
  | (.con .boolrec, [P, x, y, d]), fuel + 1 =>
    let c' ← one "the condition" (down T Γ (refold T F Γ d) .bool)
    if alike c d then
      let G (z : Tm) (m : Nat) := Tm.Id (shift m A) (.boolrec (shift m P) (shift m x) (shift m y) z) (shift m r)
      let Γ' := H :: Γ
      let motive ← one "the condition" (tyS T (.bool :: Γ') (.pi (.Id .bool (shift 2 d) (.var 0)) (G (.var 1) 3)))
      let c' ← one "the condition" (down T Γ' (refold T F Γ' (shift 1 d)) .bool)
      let r' ← one "the right side" (down T (.unit :: Γ') (shift 2 r) (shift 2 A))
      let h ← same 2 (shift 2 x) (.app (.var 1) (.var 0))
      given (.app (.boolrec (.lam motive) (.lam h) (.lam (.refl r')) c') (.refl c'))
    else
      let some [k, m', s', m, s] := swaps T S F Γ d [c, l', r', l, r] | throw "a condition that is not seen"
      let (Γ', A') := ((Tm.bool :: Γ), shift 1 A)
      let goal : Tm := .pi (.pi (.Id .bool k .tt) (.Id (shift 1 A') (shift 1 m') (shift 1 s'))) (.Id (shift 1 A') (shift 1 m) (shift 1 s))
      let P ← one "the goal with a condition" (tyS T Γ' goal)
      let arm (b : Tm) := followsIf T S F fuel Γ A (put b k) (put b m') (put b s') (put b m) (put b s)
      return .boolrec (.lam P) (← arm .tt) (← arm .ff) c'
  | _, _ => if alike l r then given (.refl (← one "a side" (down T (H :: Γ) (shift 1 l) (shift 1 A)))) else throw "the condition is not seen"

/-- A proof of the type `G`, which is `Π .. Id A l r`. -/
partial def split (T : Table) (S : List Shape) (F : List Fun) (fuel : Nat) (Γ : Ctx) (G : Tm) : Res Src := do
  match G with
  | .bind .pi A B => return .lam (← split T S F fuel (A :: Γ) B)
  | .app (.app (.app (.con .id) A) l) r =>
    -- Split the condition `c`: both sides are evaluated until they show it.
    let onCond (fuel : Nat) (c : Tm) : Res Src := do
      let some [l', r'] := swaps T S F Γ c [l, r] | throw "a condition that is not seen"
      let H : Tm := .Id A.wk l' r'
      let P ← one "the goal with a condition" (tyS T (.bool :: Γ) H)
      let c' ← one "the condition" (down T Γ (refold T F Γ c) .bool)
      return .boolrec (.lam P) (← split T S F fuel Γ (put .tt H)) (← split T S F fuel Γ (put .ff H)) c'
    match need 0 l r, fuel with
    | .split is cs, fuel + 1 =>
      let onVar (i : Nat) : Res Src := do
        let some ⟨X, _⟩ := look Γ i | throw "a variable without a type"
        -- `G` with `c` for the variable, under `m` new binders
        let new (m : Nat) (c : Tm) := G.sub fun j => if j = i then c else .var (j + m)
        let P ← one "the goal" (tyS T (X :: Γ) (new 1 (.var 0)))
        match head X with
        | .base .bool =>
          return .boolrec (.lam P) (← split T S F fuel Γ (new 0 .tt)) (← split T S F fuel Γ (new 0 .ff)) (.var i)
        | .base .unit => return .unitrec (.lam P) (← split T S F fuel Γ (new 0 .star)) (.var i)
        | .app (.app (.con .sum) A) B =>
          return .case (.lam P) (.lam (← split T S F fuel (A :: Γ) (new 1 (.inl (.var 0)))))
            (.lam (← split T S F fuel (B :: Γ) (new 1 (.inr (.var 0))))) (.var i)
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
            let b ← split T S F fuel Δ (new m t)
            arms := (Nat.fold m (fun _ _ b => Src.lam b) b) :: arms
          let P := Src.ann (.lam P) (.bind .pi (Proven.src s.type) (.U 0))
          return arms.reverse.foldl .app (.elim s.elim (.var i) P)
      let isBool (i : Nat) := (look Γ i).any (head ·.1 == .bool)
      let splits (i : Nat) := (look Γ i).any fun X => S.any (·.type.term == X.1) || (match head X.1 with
        | .base .unit | .app (.app (.con .sum) _) _ => true
        | _ => false)
      if let some i := is.find? isBool then return ← onVar i
      let mut error := "nothing to split"
      for c in cs do
        match onCond fuel c with
        | .ok p => return p
        | .error e => error := e
      for i in is.eraseDups do
        if splits i then
          match onVar i with
          | .ok p => return p
          | .error e => error := e
      throw error
    | _, _ => return .refl (← one "a side" (down T Γ l A))
  | _ => throw "not an equality"

/-! ## The book of types -/

open Data (B lam app apps ann pi)

/-- The accepted types so far. -/
structure Shelf where
  table  : Table := {}
  shapes : List Shape := []
  book   : Book := ⟨[], [], [], [], none⟩
  /-- The functions on text. -/
  funs   : List Fun := []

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
  let q ← prove T s!"{what}: the proof" (eqTy tri) (← split T s.shapes [] 50 [] (eqTy tri))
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
def shelf (T : Table) (ws : List Written) (words : Option (Proven × Proven × Proven)) : Res Shelf := do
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
      | .prod a b => some ((a, b), dummy p) | _ => none, [], [],
    named.findSome? fun (w, p) => match w.ty with
      | .str => some ⟨dummy p, p, p, p, []⟩ | _ => none⟩
  let mut shapes := []
  for (w, p) in named do
    let I := (early ⟨[], [], [], [], none⟩).interp
    -- A field with a pair in it needs the type of the pair, which is made below.
    let cs ← (w.fam.constructors.zip w.cons).mapM fun ((_, c), ts) => do
      return (← proven c, ts.map fun t => (I.ty t, t == w.ty))
    shapes := shapes ++ [⟨p, w.fam.elim, cs⟩]
  s := { s with shapes }
  let mut done : Book := ⟨[], [], [], [], none⟩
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
    if w.ty == .str then s ← s.addPair .str .str
  -- The pairs without the names that `early` added.
  let own := done.prod.length
  done := { done with prod := done.prod ++ s.book.prod.drop (2 * own) }
  for (w, p) in named do
    if w.ty matches .data _ | .str then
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
      s := { s with table := T }
      if let .data d := w.ty then done := { done with data := done.data ++ [(d, q)] }
      else
        let some (cat, len, eq) := words | throw "the functions on text are missing"
        let funs := [cat, len, eq].filterMap (Fun.of ∘ Proven.def)
        let l : Letters := ⟨q, cat, len, eq, []⟩
        let eqs ← (l.words.eqs (I.tri (.prod .int .str))).mapM fun X => do
          prove T "a function on text" X (← split T s.shapes funs 50 [] X)
        done := { done with text := some { l with eqs } }
        s := { s with funs }
  return { s with book := done }

/-- Take away the datatypes that `ok` does not hold for, until all are left. -/
def keep (ok : List Nat → Nat → Bool) : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, ds =>
    let ds' := ds.filter (ok ds)
    if ds'.length == ds.length then ds else keep ok n ds'

/-- Which datatypes hold no functions, and which have only values that lcore can speak of. -/
def _root_.Proof.Lark.Book.sorted [Decls] (B : Book) : Book :=
  let ds := B.data.map (·.1)
  let plain := keep (fun ds d => { B.interp with plain := ds }.fits (Decls.body d)) (ds.length + 1) ds
  let I := { B.interp with plain }
  { B with plain, whole := keep (fun ds d => { I with whole := ds }.holds (Decls.body d)) (ds.length + 1) ds }

/-! ## The theorems -/

/-- A proof of what the program's theorem says, from the writer's theorem `p`. With a condition the
program has a choice on the left side, and `p` wants to know that the condition is true. -/
partial def fromThm (T : Table) (S : List Shape) (F : List Fun) (p : Src) (pTy : Tm) (cond : Bool) (Γ : Ctx) (n : Nat) (G : Tm) : Res Src := do
  match G with
  | .bind .pi A B => return .lam (← fromThm T S F p pTy cond (A :: Γ) (n + 1) B)
  | .app (.app (.app (.con .id) A) l) r =>
    let h := Nat.fold n (fun i _ f => Src.app f (.var (n - 1 - i))) p
    -- What `p` says about the variables.
    let says := Nat.fold n (fun _ _ t => match t with | .bind _ _ B => B | t => t) pTy
    if cond then
      let .bind .pi (.app (.app (.app (.con .id) _) c') _) says := says | throw "the theorem has no condition in lcore"
      let some (.app (.app (.app (.con .id) _) l') r') := lower 1 says | throw "the theorem is not an equality in lcore"
      return .app (← followsIf T S F 20 Γ A c' l' r' l r) h
    let .app (.app (.app (.con .id) _) l') r' := says | throw "the theorem is not an equality in lcore"
    match (need 0 l' l).and (need 0 r' r) with
    | .ok => return h
    | _ => return .app (← follows T S F 20 Γ A l' r' l r) h
  | _ => throw "not an equality"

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
      | .str => pure [[], [.int, .str]]
      | .data n => (·.map (·.2)) <$> LarkCheck.runM (LarkCheck.consOf E n)
      | _ => throw s!"the type {d.name} is not a datatype"
    ws := ws ++ [⟨ty, cons, F⟩]
  let word (o : String) : Option Proven := do
    let d ← defn (← st.fns.find? (·.key == (s!"{o} of text", []))).name
    (proven d).toOption
  let words := do return (← word "+", ← word "string_length", ← word "==")
  let s ← shelf T ws words
  let s := { s with book := letI := declsOf D; s.book.sorted }
  let funs := s.funs ++ w.reports.filterMap fun r => do
    Fun.of (← defn (← st.fns.find? fun f => f.key == (r.name, r.tys.map (LarkCheck.ofTy E))).name)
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
    -- What is asked about the functions so far does not depend on those that come later.
    let found : Res Proofs := do
      let some qs := ask (use ++ [p]) [] | throw s!"{r.name}: it has no counterpart"
      let mut known := known
      for q in qs do
        if (answered known q).isNone then
          let proof ← match q with
            | .app (.app (.app (.con .id) A) f) _ => pure (.refl (← one r.name (down s.table [] f A)))
            | _ => split s.table s.shapes funs 50 [] q
          known := (← prove s.table r.name q proof) :: known
      return known
    match found with
    | .ok ps => known := ps; use := use ++ [p]
    | .error _ => use := use ++ [.skip]; lost := lost ++ [r.name]
  let plans (t : String) : List Plan := (w.reports.zip use).map fun (r, p) =>
    if r.name == s!"theorem {t}" then .direct else p
  for t in ts do
    let r : Res Proofs := do
      if let some e := bad.lookup t.name then throw e
      let some T := Ts.lookup t.name | throw "it is not in the program"
      let some k := st.thms.find? (·.src == t.name) | throw "it cannot be written for lcore"
      let some d := defn k.name | throw "lcore does not accept the proof"
      let some qs := ask (plans t.name) [T]
        | throw <| if lost.isEmpty then "it has something that cannot be asked, such as an equality between functions"
            else s!"it may use something that has no counterpart: {", ".intercalate lost}"
      let mut known := known
      for (q, i) in qs.zipIdx do
        if (answered known q).isNone then
          let what := if i + 1 == qs.length then "the theorem" else "a function"
          let proof ← if i + 1 == qs.length then do
              let some ty := d.type | throw "a term without a type"
              fromThm s.table s.shapes funs d.src ty t.cond.isSome [] 0 q
            else match q with
              | .app (.app (.app (.con .id) A) f) _ => pure (.refl (← one what (down s.table [] f A)))
              | _ => split s.table s.shapes funs 50 [] q
          known := (← prove s.table what q proof) :: known
      let some _ := decide' D e s.book (plans t.name) [T] known | throw "an answer is missing"
      return known
    match r with
    | .ok ps => known := ps; out := out ++ [⟨t.name, none⟩]
    | .error e => out := out ++ [⟨t.name, some e⟩]
  return out

end LarkKernel
