import Lcore.Prove.Syntax
import Std.Data.HashMap

/-! Terms with everything written out, their values, and unification.

Nothing here has to be right for the answers of `lcoreprove` to be right: what it finds is written as
text for lcore, and the proved checker reads that text. -/

namespace Prove

/-- What becomes of a parameter of a recursive function in the arms of a `split`. -/
inductive Role
  | fixed
  | subject
  | index
  /-- The arm takes it as an argument, with this number. -/
  | moved (k : Nat)
  deriving BEq, Inhabited

inductive T
  | var (i : Nat)
  | glob (c : String)
  | hole (m : Nat)
  | app (f a : T)
  | lam (x : String) (A b : T)
  | bind (k : Kind) (x : String) (A B : T)
  /-- A pair of type `S` -/
  | pair (S a b : T)
  | type (l : T)
  /-- One arm for each constructor of `F`. `P` takes the indices and `e`. With `ih`, the arms take the
  answers for the recursive arguments. Before that, `roles` says which calls may use them. -/
  | split (F : String) (ih : Bool) (roles : List (Role × T)) (P : T) (arms : List T) (e : T)
  deriving Inhabited

inductive Head
  | var (l : Nat)
  | glob (c : String)
  | hole (m : Nat)
  deriving BEq, Inhabited

inductive V
  | neu (h : Head) (as : Array V)
  | lam (x : String) (A : V) (env : List V) (b : T)
  | bind (k : Kind) (x : String) (A : V) (env : List V) (B : T)
  | pair (S a b : V)
  | type (l : V)
  | split (F : String) (ih : Bool) (P : V) (arms : List V) (e : V) (as : Array V)
  deriving Inhabited

def T.apps (f : T) (as : List T) : T := as.foldl .app f
def T.call (c : String) (as : List T) : T := (T.glob c).apps as
def V.var (l : Nat) : V := .neu (.var l) #[]
def V.glob (c : String) (as : List V := []) : V := .neu (.glob c) as.toArray

def T.spine (t : T) (as : List T := []) : T × List T :=
  match t with
  | .app f a => f.spine (a :: as)
  | t => (t, as)

/-- Replace the variables. `f k i` is what variable `i` becomes under `k` binders. -/
partial def T.replace (f : Nat → Nat → T) (k : Nat) : T → T
  | .var i => if i < k then .var i else f k (i - k)
  | .app a b => .app (a.replace f k) (b.replace f k)
  | .lam x A b => .lam x (A.replace f k) (b.replace f (k + 1))
  | .bind q x A B => .bind q x (A.replace f k) (B.replace f (k + 1))
  | .pair S a b => .pair (S.replace f k) (a.replace f k) (b.replace f k)
  | .type l => .type (l.replace f k)
  | .split F ih rs P as e => .split F ih (rs.map fun (r, t) => (r, t.replace f k)) (P.replace f k)
      (as.map (·.replace f k)) (e.replace f k)
  | t@(.glob _) | t@(.hole _) => t

def T.shift (n : Nat) (t : T) : T := t.replace (fun k i => .var (i + k + n)) 0

/-- Put `a` for variable 0. -/
def T.inst (b a : T) : T :=
  b.replace (fun k i => match i with | 0 => a.shift k | i + 1 => .var (i + k)) 0

partial def T.any (p : Nat → T → Bool) (k : Nat) (t : T) : Bool :=
  p k t || match t with
  | .app a b => a.any p k || b.any p k
  | .lam _ A b | .bind _ _ A b => A.any p k || b.any p (k + 1)
  | .pair S a b => S.any p k || a.any p k || b.any p k
  | .type l => l.any p k
  | .split _ _ rs P as e => rs.any (·.2.any p k) || P.any p k || as.any (·.any p k) || e.any p k
  | _ => false

/-- Does a variable with an index that satisfies `p` occur? -/
def T.mentions (p : Nat → Bool) (t : T) : Bool :=
  t.any (fun k t => match t with | .var i => k ≤ i && p (i - k) | _ => false) 0

structure Con where
  name : String
  /-- closed, with the parameters of the type as implicit arguments -/
  type : T
  deriving Inhabited

structure Data where
  params : Nat
  indices : Nat
  cons : List Con

inductive Meaning
  | opaque
  | prim
  | con (F : String)
  | data (d : Data)
  /-- A function of `arity` parameters. It is unfolded when its body gets past its `split`s. -/
  | defn (arity : Nat) (body : T)

structure Glob where
  type : T
  meaning : Meaning

structure Hole where
  type : T
  answer : Option T
  deriving Inhabited

structure St where
  globs : Std.HashMap String Glob := {}
  holes : Array Hole := #[]
  /-- Equations that could not be settled yet, with the number of variables. -/
  later : Array (Nat × V × V) := #[]

/-- A failure undoes what was done, since the state is that of the handler. -/
abbrev M := StateT St (Except String)
instance : Inhabited (M α) := ⟨throw ""⟩

def attempt (x : M α) : M (Option α) := do try return some (← x) catch _ => return none
def succeeds (x : M Unit) : M Bool := return (← attempt x).isSome

def glob? (c : String) : M (Option Glob) := return (← get).globs[c]?
def data? (F : String) : M (Option Data) := do
  match ← glob? F with
  | some ⟨_, .data d⟩ => return some d
  | _ => return none

/-! ## Evaluation -/

def T.num (n : Nat) : T := n.repeat (.app (.glob "succ")) (.glob "zero")

mutual

partial def eval (env : List V) : T → M V
  | .var i => match env[i]? with | some v => return v | none => throw "internal: unbound variable"
  | .glob c => return .neu (.glob c) #[]
  | .hole m => return .neu (.hole m) #[]
  | .app f a => do apply (← eval env f) (← eval env a)
  | .lam x A b => return .lam x (← eval env A) env b
  | .bind k x A B => return .bind k x (← eval env A) env B
  | .pair S a b => return .pair (← eval env S) (← eval env a) (← eval env b)
  | .type l => return .type (← eval env l)
  | .split F ih _ P as e => return .split F ih (← eval env P) (← as.mapM (eval env)) (← eval env e) #[]

partial def apply (f a : V) : M V :=
  match f with
  | .lam _ _ env b => eval (a :: env) b
  | .neu h as => return .neu h (as.push a)
  | .split F ih P arms e as => return .split F ih P arms e (as.push a)
  | _ => throw "internal: this is not a function"

end

def applyAll (f : V) (as : Array V) : M V := as.foldlM apply f

/-- The answer of a hole, if it has one. -/
partial def force (v : V) : M V := do
  if let .neu (.hole m) as := v then
    if let some t := (← get).holes[m]!.answer then
      return ← force (← applyAll (← eval [] t) as)
  return v

/-- The first and second part of `e`, which has the type `S`. -/
def projections (S e : V) : M (V × V) := do
  let .bind .sig x A env B ← force S | throw "internal: this is not a pair"
  let B := V.lam x A env B
  return (.glob "fst" [A, B, e], .glob "snd" [A, B, e])

mutual

partial def whnf (v : V) : M V := do
  match ← force v with
  | .neu (.glob c) as => match ← unfold c as with
    | some v => whnf v
    | none => return .neu (.glob c) as
  | v@(.split F ih P arms e as) => match ← reduce F ih P arms e with
    | some w => whnf (← applyAll w as)
    | none => return v
  | v => return v

partial def reduce (F : String) (ih : Bool) (P : V) (arms : List V) (e : V) : M (Option V) := do
  if F == "Σ" then
    let .lam _ S _ _ := P | throw "internal: a motive"
    let (a, b) ← match ← whnf e with
      | .pair _ a b => pure (a, b)
      | e => projections (← whnf S) e
    return some (← apply (← apply arms.head! a) b)
  let .neu (.glob c) as ← whnf e | return none
  let some d ← data? F | return none
  let some i := d.cons.findIdx? (·.name == c) | return none
  if !ih then return some (← applyAll arms[i]! (as.extract d.params as.size))
  let mut f := arms[i]!
  let mut A ← eval [] d.cons[i]!.type
  for (a, j) in as.toList.zipIdx do
    let .bind _ _ D env B ← whnf A | throw "internal: a constructor"
    A ← eval (a :: env) B
    if j ≥ d.params then
      f ← apply f a
      if ← isType F D then
        -- the answer for `a`
        let t := T.split F true [] (.var 1) ((List.range arms.length).map fun i => .var (2 + i)) (.var 0)
        f ← apply f (← eval (a :: P :: arms) t)
  return some f
where
  isType (F : String) (A : V) : M Bool := do
    let .neu (.glob F') _ ← whnf A | return false
    return F == F'

partial def unfold (c : String) (as : Array V) : M (Option V) := do
  let some g ← glob? c | return none
  match g.meaning with
  | .defn n body =>
    if as.size < n then return none
    match ← whnf (← applyAll (← eval [] body) as) with
    | .split .. => return none
    | v => return some v
  | .prim => match c with
    | "fst" | "snd" =>
      if as.size < 3 then return none
      let .pair _ a b ← whnf as[2]! | return none
      return some (← applyAll (if c == "fst" then a else b) (as.extract 3 as.size))
    | "J" =>
      if as.size < 8 then return none
      let .neu (.glob "refl") _ ← whnf as[7]! | return none
      return some (← applyAll as[5]! (as.extract 8 as.size))
    | "truncrec" =>
      if as.size < 7 then return none
      let .neu (.glob "trint") bs ← whnf as[6]! | return none
      return some (← applyAll as[5]! (#[bs[2]!] ++ as.extract 7 as.size))
    | "lmax" => levelMax as[0]! as[1]!
    | _ => return none
  | _ => return none

/-- The larger of two levels, if it can be written. -/
partial def levelMax (a b : V) : M (Option V) := do
  let rec parts (l : V) (n : Nat) : M (V × Nat) := do
    match ← whnf l with
    | .neu (.glob "lsuc") as => parts as[0]! (n + 1)
    | l => return (l, n)
  let up (l : V) (n : Nat) : V := n.repeat (fun l => .glob "lsuc" [l]) l
  let (x, m) ← parts a 0
  let (y, n) ← parts b 0
  match x, y with
  | .neu (.glob "lomega") _, _ | _, .neu (.glob "lomega") _ => return some (.glob "lomega")
  | .neu h _, .neu k _ =>
    if h == k && !(h matches .glob "lmax") then return some (up x (max m n))
    if h == .glob "lzero" && m ≤ n then return some (up y n)
    if k == .glob "lzero" && n ≤ m then return some (up x m)
    return none
  | _, _ => return none

end

/-- The term of a value under `d` variables. With `deep`, it is computed as far as possible. -/
partial def quote (d : Nat) (v : V) (deep := false) : M T := do
  let under (env : List V) (b : T) : M T := do quote (d + 1) (← eval (.var d :: env) b) deep
  match ← if deep then whnf v else force v with
  | .neu h as =>
    let h := match h with | .var l => T.var (d - 1 - l) | .glob c => .glob c | .hole m => .hole m
    as.foldlM (fun f a => return .app f (← quote d a deep)) h
  | .lam x A env b => return .lam x (← quote d A deep) (← under env b)
  | .bind k x A env B => return .bind k x (← quote d A deep) (← under env B)
  | .pair S a b => return .pair (← quote d S deep) (← quote d a deep) (← quote d b deep)
  | .type l => return .type (← quote d l true)
  | .split F ih P arms e as =>
    let t := T.split F ih [] (← quote d P) (← arms.mapM (quote d ·)) (← quote d e deep)
    as.foldlM (fun f a => return .app f (← quote d a deep)) t

/-- The variables `0 … d - 1`, as an environment. -/
def variables (d : Nat) : List V := (List.range d).reverse.map .var

/-! ## Unification and types -/

/-- Close a term over variables, given outermost first with a type that may mention those before. -/
def lams (xs : List (String × T)) (b : T) : T := xs.foldr (fun (x, A) b => .lam x A b) b
def pis (xs : List (String × T)) (b : T) : T := xs.foldr (fun (x, A) b => .bind (.pi false) x A b) b

/-- The `match` that a function waits for. -/
partial def waiting (v : V) : M (Option V) := do
  match v with
  | .split .. => return some v
  | .neu (.glob c) as =>
    let some ⟨_, .defn n body⟩ ← glob? c | return none
    if as.size < n then return none
    match ← whnf (← applyAll (← eval [] body) as) with
    | v@(.split ..) => return some v
    | _ => return none
  | _ => return none

mutual

/-- Answer the hole `m`, applied to `as`, with `v`, if `as` are different variables. Returns false when
they are not. -/
partial def solve (d m : Nat) (as : Array V) (v : V) : M Bool := do
  let mut seen : List Nat := []
  for a in as do
    let .neu (.var l) #[] ← whnf a | return false
    if seen.contains l then return false
    seen := l :: seen
  let ls := seen
  let rename (t : T) : Option T :=
    let ok := !t.mentions (fun i => !ls.contains (d - 1 - i)) &&
      !t.any (fun _ t => t matches .hole _ && (match t with | .hole n => n == m | _ => false)) 0
    if ok then some (t.replace (fun k i => .var ((ls.idxOf (d - 1 - i)) + k)) 0) else none
  let t ← match rename (← quote d v) with
    | some t => pure t
    | none => match rename (← quote d v true) with
      | some t => pure t
      | none => throw "a term that is to be found depends on a variable that is out of reach"
  let mut A ← eval [] (← get).holes[m]!.type
  let mut xs := []
  let mut tys := #[]
  for i in [0:as.size] do
    let .bind _ x D env B ← whnf A | throw "internal: a hole"
    xs := (x, ← quote i D) :: xs
    tys := tys.push D
    A ← eval (.var i :: env) B
  modify fun s => { s with holes := s.holes.modify m ({ · with answer := some (lams xs.reverse t) }) }
  unify as.size A (← typeOf tys t)
  return true

partial def unify (d : Nat) (a b : V) : M Unit := do
  let a ← force a
  let b ← force b
  if let .neu h as := a then
    if let .neu k bs := b then
      if h == k && as.size == bs.size then
        if ← succeeds (spines d as bs) then return
  unless ← holes a b do
    let a ← whnf a
    let b ← whnf b
    unless ← holes a b do structure' a b
where
  holes (a b : V) : M Bool := do
    match a, b with
    | .neu (.hole m) as, .neu (.hole n) bs =>
      if m == n then modify fun s => { s with later := s.later.push (d, a, b) }
      else
        match ← attempt (solve d m as b) with
        | some true => pure ()
        | _ => match ← attempt (solve d n bs a) with
          | some true => pure ()
          | _ => modify fun s => { s with later := s.later.push (d, a, b) }
      return true
    | .neu (.hole m) as, b | b, .neu (.hole m) as =>
      unless ← solve d m as b do modify fun s => { s with later := s.later.push (d, a, b) }
      return true
    | _, _ => return false
  under (env env' : List V) (b b' : T) : M Unit := do
    unify (d + 1) (← eval (.var d :: env) b) (← eval (.var d :: env') b')
  structure' (a b : V) : M Unit := do
    match a, b with
    | .type l, .type l' => unify d l l'
    | .bind k _ A env B, .bind k' _ A' env' B' =>
      unless (k matches .pi _) && (k' matches .pi _) || k == k' do throw "different"
      unify d A A'
      under env env' B B'
    | .lam _ _ env b, .lam _ _ env' b' => under env env' b b'
    | .lam _ _ env b, f | f, .lam _ _ env b =>
      unify (d + 1) (← eval (.var d :: env) b) (← apply f (.var d))
    | .pair _ a b, .pair _ a' b' => unify d a a'; unify d b b'
    | .pair S a b, p | p, .pair S a b =>
      let (a', b') ← projections (← whnf S) p
      unify d a a'
      unify d b b'
    | .neu h as, .neu k bs =>
      if h == k && as.size == bs.size && (← succeeds (spines d as bs)) then return
      let some a ← opened a | plain h k as bs
      let some b ← opened b | plain h k as bs
      structure' a b
    | .split .., .neu .. =>
      let some b ← opened b | throw "different"
      structure' a b
    | .neu .., .split .. =>
      let some a ← opened a | throw "different"
      structure' a b
    | .split F _ _ xs e as, .split F' _ _ xs' e' as' =>
      unless F == F' && as.size == as'.size do throw "different"
      unify d e e'
      for (x, x') in xs.zip xs' do unify d x x'
      spines d as as'
    | _, _ => throw "different"
  /-- The `match` that a function waits for. If it waits for a variable, then opening it does not help,
  and could go on forever. -/
  opened (v : V) : M (Option V) := do
    let some w@(.split _ _ _ _ e _) ← waiting v | return none
    return if (← whnf e) matches .neu (.var _) _ then none else some w
  plain (h k : Head) (as bs : Array V) : M Unit := do
    if h == k && as.size == bs.size then spines d as bs
    else if h == .glob "lmax" || k == .glob "lmax" then
      modify fun s => { s with later := s.later.push (d, a, b) }
    else throw "different"

partial def spines (d : Nat) (as bs : Array V) : M Unit := do
  for (a, b) in as.zip bs do unify d a b

/-- The type of a term whose variables have the types `tys`, the outermost first. -/
partial def typeOf (tys : Array V) (t : T) : M V := do
  let d := tys.size
  let env := variables d
  match t with
  | .var i => return tys[d - 1 - i]!
  | .glob c => match ← glob? c with
    | some g => eval [] g.type
    | none => throw s!"internal: {c} is unknown"
  | .hole m => eval [] (← get).holes[m]!.type
  | .app f a => match ← whnf (← typeOf tys f) with
    | .bind _ _ _ env' B => eval ((← eval env a) :: env') B
    | _ => throw "internal: this is not a function"
  | .lam x A b =>
    let A ← eval env A
    return .bind (.pi false) x A env (← quote (d + 1) (← typeOf (tys.push A) b))
  | .bind _ _ A B => return .type (← bindLevel tys (← levelOf tys A) (← eval env A) B)
  | .pair S _ _ => eval env S
  | .type l => return .type (.glob "lsuc" [← eval env l])
  | .split F _ _ P _ e =>
    let P ← eval env P
    let is ← if F == "Σ" then pure #[] else do
      let .neu _ as ← whnf (← typeOf tys e) | throw "internal: a declared type"
      let some D ← data? F | throw "internal: a declared type"
      pure (as.extract D.params as.size)
    apply (← applyAll P is) (← eval env e)
where
  levelOf (tys : Array V) (A : T) : M V := do
    match ← whnf (← typeOf tys A) with
    | .type l => return l
    | _ => throw "internal: this is not a type"
  bindLevel (tys : Array V) (l A : V) (B : T) : M V := do
    let d := tys.size
    let m ← quote (d + 1) (← levelOf (tys.push A) B) true
    if m.mentions (· == 0) then return .glob "lomega"
    let m ← eval (variables d) (m.inst (.glob "lzero"))
    whnf (.glob "lmax" [l, m])

end

/-- Try the equations that were put off, until nothing more happens. -/
partial def retry : M Unit := do
  let eqs := (← get).later
  modify ({ · with later := #[] })
  for (d, a, b) in eqs do unify d a b
  if (← get).later.size < eqs.size then retry

/-- Apply a function, and put the arguments in place of its parameters. -/
def beta : T → List T → T
  | .lam _ _ b, a :: as => beta (b.inst a) as
  | f, as => f.apps as

/-- Put the answers in place of the holes. -/
partial def zonk (t : T) : M T := do
  match t.spine with
  | (.hole m, as) =>
    match (← get).holes[m]!.answer with
    | some f => zonk (beta f as)
    | none => return (T.hole m).apps (← as.mapM zonk)
  | (h, as) =>
    let h ← match h with
      | .lam x A b => T.lam x <$> zonk A <*> zonk b
      | .bind k x A B => T.bind k x <$> zonk A <*> zonk B
      | .pair S a b => T.pair <$> zonk S <*> zonk a <*> zonk b
      | .type l => T.type <$> zonk l
      | .split F ih rs P arms e =>
        T.split F ih <$> rs.mapM (fun (r, t) => return (r, ← zonk t)) <*> zonk P <*> arms.mapM zonk
          <*> zonk e
      | h => pure h
    return h.apps (← as.mapM zonk)

/-- The level of the universe that the type `A` lies in. -/
def levelOf (tys : Array V) (A : V) : M V := do typeOf.levelOf tys (← quote tys.size A)

end Prove
