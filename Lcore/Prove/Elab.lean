import Lcore.Prove.Arith

/-! From the text of a definition or a proof to a term with everything written out. -/

namespace Prove

/-- The function that is being defined: what its parameters are here, and its result type. -/
structure Self where
  params : List V
  result : T
  /-- Parameters that change in recursive calls. -/
  moved : List Nat

structure Ctx where
  /-- the innermost first -/
  vars : List (String × T) := []
  /-- the outermost first -/
  tys : Array V := #[]
  self : Option Self := none

def Ctx.size (Γ : Ctx) : Nat := Γ.tys.size
def Ctx.names (Γ : Ctx) : List String := Γ.vars.map (·.1)
def Ctx.env (Γ : Ctx) : List V := variables Γ.size
def Ctx.eval (Γ : Ctx) (t : T) : M V := Prove.eval Γ.env t
def Ctx.quote (Γ : Ctx) (v : V) : M T := Prove.quote Γ.size v
def Ctx.typeOf (Γ : Ctx) (t : T) : M V := Prove.typeOf Γ.tys t
def Ctx.push (Γ : Ctx) (x : String) (A : V) : M Ctx :=
  return { Γ with vars := (x, ← Γ.quote A) :: Γ.vars, tys := Γ.tys.push A }

def Ctx.show (Γ : Ctx) (v : V) (deep := false) : M String := do
  pretty Γ.names 0 (← zonk (← Prove.quote Γ.size v deep))

def atLine (l : Nat) (x : M α) : M α := do
  try x catch e => throw (if e.startsWith "line " then e else s!"line {l}: {e}")

/-- A term of type `A` that is to be found. -/
def newHole (Γ : Ctx) (A : V) : M T := do
  let type := Γ.vars.foldl (fun B (x, A) => .bind (.pi false) x A B) (← Γ.quote A)
  let m := (← get).holes.size
  modify fun s => { s with holes := s.holes.push { type, answer := none } }
  return (T.hole m).apps ((List.range Γ.size).reverse.map .var)

/-- The two types must be the same. -/
def expect (Γ : Ctx) (found wanted : V) : M Unit := do
  if (← attempt (do unify Γ.size found wanted; retry)).isNone then
    throw s!"the type is\n    {← Γ.show found}\n  but it should be\n    {← Γ.show wanted}"

/-- Everything that was put off must be settled now. -/
def settle : M Unit := do
  if (← attempt retry).isNone then throw "two types differ"
  -- a level that nothing says anything about
  for m in [0:(← get).holes.size] do
    let h := (← get).holes[m]!
    if h.answer.isNone then
      let rec ends : T → Bool
        | .bind _ _ _ B => ends B
        | .glob "Level" => true
        | _ => false
      if ends h.type then
        let rec close : T → T
          | .bind _ x A B => .lam x A (close B)
          | _ => .glob "lzero"
        modify fun s => { s with holes := s.holes.set! m { h with answer := some (close h.type) } }
  if (← attempt retry).isNone then throw "two types differ"
  unless (← get).later.isEmpty do throw "some arguments could not be found: write them out"

def finish (t : T) : M T := do
  let t ← zonk t
  if t.any (fun _ t => t matches .hole _) 0 then
    throw "some arguments could not be found: write them out"
  return t

/-! ## Finding a term in a type -/

/-- `t` under one more variable, which stands where the mark is. -/
partial def unmark (k : Nat) : T → T
  | .var i => if i < k then .var i else .var (i + 1)
  | .glob "★" => .var k
  | .app a b => .app (unmark k a) (unmark k b)
  | .lam x A b => .lam x (unmark k A) (unmark (k + 1) b)
  | .bind q x A B => .bind q x (unmark k A) (unmark (k + 1) B)
  | .pair S a b => .pair (unmark k S) (unmark k a) (unmark k b)
  | .type l => .type (unmark k l)
  | .split F ih rs P as e =>
    .split F ih (rs.map fun (r, t) => (r, unmark k t)) (unmark k P) (as.map (unmark k)) (unmark k e)
  | t => t

partial def blocked (hit : Nat → V → M Bool) (d : Nat) (v : V) : M Bool := do
  let some (.split _ _ _ _ e _) ← waiting v | return false
  if ← hit d e then return true
  blocked hit d (← whnf e)

/-- Compute `v`, and put a mark at each place where `hit` holds. A function that waits for such a term
is unfolded, so that the term can be seen. Other functions that wait for something are unfolded `deep`
times, one inside the other. -/
partial def mark (hit : Nat → V → M Bool) (deep d : Nat) (v : V) : M T := do
  let v ← force v
  if ← hit d v then return .glob "★"
  let v ← whnf v
  if ← hit d v then return .glob "★"
  let under (env : List V) (b : T) : M T := do mark hit deep (d + 1) (← eval (.var d :: env) b)
  let args (h : T) (as : Array V) : M T := as.foldlM (fun f a => return .app f (← mark hit deep d a)) h
  match v with
  | .neu h as =>
    let t ← args (match h with | .var l => T.var (d - 1 - l) | .glob c => .glob c | .hole m => .hole m) as
    if h matches .glob _ then
      if !t.any (fun _ t => t matches .glob "★") 0 then
        if let some w@(.split ..) ← waiting v then
          if ← blocked hit d v then return ← mark hit deep d w
          if deep > 0 then
            let t ← mark hit (deep - 1) d w
            if t.any (fun _ t => t matches .glob "★") 0 then return t
    return t
  | .lam x A env b => return .lam x (← mark hit deep d A) (← under env b)
  | .bind k x A env B => return .bind k x (← mark hit deep d A) (← under env B)
  | .pair S a b => return .pair (← mark hit deep d S) (← mark hit deep d a) (← mark hit deep d b)
  | .type l => return .type (← quote d l true)
  | .split F ih P arms e as =>
    args (.split F ih [] (← mark hit deep d P) (← arms.mapM (mark hit deep d ·)) (← mark hit deep d e)) as

/-- `v` as a type that depends on a new variable, which stands for `e` everywhere. The holes of `e` are
filled at the first place where it fits. -/
def abstracted (Γ : Ctx) (v e : V) : M (Option T) := do
  let hit (d : Nat) (w : V) : M Bool := do
    -- different heads cannot fit
    let s ← get
    match ← attempt (unify d e w) with
    | none => return false
    | some _ => if (← get).later.size == s.later.size then return true else set s; return false
  let t := unmark 0 (← mark hit 2 Γ.size v)
  return if t.mentions (· == 0) then some t else none

/-! ## Terms used by the steps -/

/-- From `u : P x` and `p : x = y` to `P y`. `P` is a type under one more variable, of type `A`. -/
def transport (Γ : Ctx) (A : V) (x y P u p : T) : M T := do
  let l ← quote Γ.size (← levelOf Γ.tys A) true
  let Δ ← Γ.push "w" A
  let m ← quote Δ.size (← levelOf Δ.tys (← Δ.eval P)) true
  let A ← Γ.quote A
  let E := T.call "Id" [l.shift 1, A.shift 1, x.shift 1, .var 0]
  return .call "J" [l, m.inst (.glob "lzero"), A, x, .lam "w" A (.lam "_" E (P.shift 1)), u, y, p]

/-- `p : x = y` turned around -/
def reversed (Γ : Ctx) (A : V) (x y p : T) : M T := do
  return .call "sym" [← quote Γ.size (← levelOf Γ.tys A) true, ← Γ.quote A, x, y, p]

/-- `t : Empty` proves everything. -/
def absurdity (Γ : Ctx) (G : V) (t : T) : M T := do
  return .split "Empty" false [] (.lam "_" (.glob "Empty") ((← Γ.quote G).shift 1)) [] t

/-- The arms of a constructor function: `λ fields. b` -/
partial def constantArm (Γ : Ctx) (A : V) (b : T) : M T := do
  match ← whnf A with
  | .bind (.pi _) x D env B =>
    let Δ ← Γ.push x D
    return .lam x (← Γ.quote D) (← constantArm Δ (← eval (.var Γ.size :: env) B) (b.shift 1))
  | _ => return b

/-- A constructor of `F` applied to the parameters. -/
def conAt (c : Con) (params : List V) : M (V × V) := do
  let mut A ← eval [] c.type
  for p in params do
    let .bind _ _ _ env B ← whnf A | throw "internal: a constructor"
    A ← eval (p :: env) B
  return (.glob c.name params, A)

/-- Is there an argument somewhere in `s` that needs a type? -/
def needsType : Syn → Bool
  | .app f a _ => needsType f || needsType a
  | .lam .. | .by .. | .cases .. | .pair .. | .hole => true
  | _ => false

mutual

-- Terms

partial def infer (Γ : Ctx) (s : Syn) : M (T × V) := spine Γ s [] none

/-- The function with its arguments, the outermost last. -/
partial def spine (Γ : Ctx) (s : Syn) (as : List (Syn × Bool)) (wanted : Option V) : M (T × V) := do
  match s with
  | .app f a i => spine Γ f ((a, i) :: as) wanted
  | .name "fst" | .name "snd" =>
    let (a, false) :: as := as | throw "'fst' and 'snd' need a pair"
    let (p, S) ← infer Γ a
    let .bind .sig _ _ _ _ ← whnf S | throw s!"this is not a pair, but has the type\n    {← Γ.show S}"
    let (x, y) ← projections (← whnf S) (← Γ.eval p)
    let v := if s matches .name "fst" then x else y
    let t ← Γ.quote v
    arguments Γ t (← Γ.typeOf t) as #[] wanted
  | s =>
    let (t, A) ← head Γ s wanted
    arguments Γ t A as #[] wanted

partial def arguments (Γ : Ctx) (t : T) (A : V) (as : List (Syn × Bool)) (waits : Array (Syn × T × V))
    (wanted : Option V) : M (T × V) := do
  match ← whnf A, as with
  | .bind (.pi true) _ D env B, (a, true) :: as =>
    let a ← check Γ a D
    arguments Γ (.app t a) (← eval ((← Γ.eval a) :: env) B) as waits wanted
  | .bind (.pi true) _ D env B, as =>
    let a ← newHole Γ D
    arguments Γ (.app t a) (← eval ((← Γ.eval a) :: env) B) as waits wanted
  | .bind (.pi false) _ D env B, (a, false) :: as =>
    -- an argument that needs a type waits until more is known
    let wait := a matches .lam .. | .by .. | .cases .. | .pair .. | .hole | .num _ ||
      (needsType a && (← whnf D) matches .neu (.hole _) _)
    let a' ← if wait then newHole Γ D else check Γ a D
    let waits := if wait then waits.push (a, a', D) else waits
    arguments Γ (.app t a') (← eval ((← Γ.eval a') :: env) B) as waits wanted
  | A, (_, i) :: _ =>
    throw s!"{← pretty Γ.names 4 (← zonk t)} takes no {if i then "implicit " else ""}argument here. Its type is\n    {← Γ.show A}"
  | A, [] =>
    if let some G := wanted then expect Γ A G
    for (a, a', D) in waits do
      unless a matches .hole do
        let t ← check Γ a D
        if (← attempt (unify Γ.size (← Γ.eval a') (← Γ.eval t))).isNone then
          throw s!"an argument should be\n    {← Γ.show (← Γ.eval a')}\n  but it is\n    {← Γ.show (← Γ.eval t)}"
    return (t, A)

partial def head (Γ : Ctx) (s : Syn) (wanted : Option V) : M (T × V) := do
  let typed (t : T) : M (T × V) := return (t, ← Γ.typeOf t)
  match s with
  | .name x =>
    if let some i := Γ.names.findIdx? (· == x) then return ← typed (.var i)
    if (← glob? x).isSome && x != "lmax" && x != "lomega" then return ← typed (.glob x)
    throw s!"unknown name {x}"
  | .num n => typed (.num n)
  | .ann t A =>
    let A ← Γ.eval (← type Γ A)
    return (← check Γ t A, A)
  | .eq a b =>
    let (a, b) := if a matches .num _ | .lam .. | .pair .. | .cases .. then (b, a) else (a, b)
    let swapped := s matches .eq (.num _) _ | .eq (.lam ..) _ | .eq (.pair ..) _ | .eq (.cases ..) _
    let (a, A) ← infer Γ a
    let b ← check Γ b A
    let l ← quote Γ.size (← levelOf Γ.tys A)
    typed (.call "Id" ([l, ← Γ.quote A] ++ if swapped then [b, a] else [a, b]))
  | .bind k x A B =>
    let A ← type Γ A
    let Δ ← Γ.push x (← Γ.eval A)
    typed (.bind k x A (← type Δ B))
  | .type l => typed (.type (← check Γ l (.glob "Level")))
  | .lam x i (some A) b =>
    let A ← type Γ A
    let Δ ← Γ.push x (← Γ.eval A)
    let (b, B) ← infer Δ b
    return (.lam x A b, .bind (.pi i) x (← Γ.eval A) Γ.env (← Δ.quote B))
  | .pair a b =>
    let (a, A) ← infer Γ a
    let (b, B) ← infer Γ b
    let S := T.bind .sig "_" (← Γ.quote A) ((← Γ.quote B).shift 1)
    return (.pair S a b, ← Γ.eval S)
  | _ =>
    if let some G := wanted then return (← check Γ s G, G)
    match s with
    | .cases .. | .by .. =>
      throw "the type of this is not known: write (… : A)"
    | .hole => throw "the type of _ is not known"
    | _ => throw "the type of this function is not known: write (x : A) for its parameter"

partial def type (Γ : Ctx) (s : Syn) : M T := do
  let (A, U) ← infer Γ s
  match ← whnf U with
  | .type _ => return A
  | .neu (.hole _) _ =>
    let l ← newHole Γ (.glob "Level")
    expect Γ U (.type (← Γ.eval l))
    return A
  | U => throw s!"{← pretty Γ.names 4 (← zonk A)} is used as a type, but it has the type\n    {← Γ.show U}"

partial def check (Γ : Ctx) (s : Syn) (G : V) : M T := do
  match s, ← whnf G with
  | .lam x i A b, .bind (.pi j) _ D env B =>
    if i == j then
      if let some A := A then expect Γ (← Γ.eval (← type Γ A)) D
      let Δ ← Γ.push x D
      return .lam x (← Γ.quote D) (← check Δ b (← eval (.var Γ.size :: env) B))
    else if j then implicit x D env B
    else throw "the parameter is not implicit"
  | s, .bind (.pi true) x D env B => match s with
    | .hole => newHole Γ G
    | _ => implicit x D env B
  | .lam .., G => throw s!"a function cannot have the type\n    {← Γ.show G}"
  | .pair a b, S@(.bind .sig _ A env B) =>
    let a ← check Γ a A
    let b ← check Γ b (← eval ((← Γ.eval a) :: env) B)
    return .pair (← Γ.quote S) a b
  | .cases h e arms, _ => cases Γ h e arms G fun Δ b G => check Δ b G
  | .by ss, _ => steps Γ ss G
  | .hole, _ => newHole Γ G
  | s, _ => return (← spine Γ s [] (some G)).1
where
  implicit (x : String) (D : V) (env : List V) (B : T) : M T := do
    -- the name cannot be used
    let Δ ← Γ.push s!"{x}°" D
    return .lam x (← Γ.quote D) (← check Δ s (← eval (.var Γ.size :: env) B))

-- `match` and `cases`

/-- One arm for each form of `e`. The type `G` may depend on `e`. If `e` is a variable, so may the types
of other variables, and those are bound again in the arms. -/
partial def cases {β} (Γ : Ctx) (hyp : Option String) (e : Syn) (arms : List (Pattern × β)) (G : V)
    (body : Ctx → β → V → M T) : M T := do
  let (e, E) ← infer Γ e
  discard <| attempt retry
  let d := Γ.size
  let ev ← whnf (← Γ.eval e)
  let (F, params, indices, cons) ← match ← whnf E with
    | .bind .sig .. => pure ("Σ", [], [], [])
    | E@(.neu (.glob F) as) => match ← data? F with
      | some D => pure (F, (as.extract 0 D.params).toList, (as.extract D.params as.size).toList, D.cons)
      | none => throw s!"the type has no constructors:\n    {← Γ.show E}"
    | E => throw s!"the type has no constructors:\n    {← Γ.show E}"
  let level? : V → Option Nat | .neu (.var l) #[] => some l | _ => none
  let is ← indices.mapM fun i => return level? (← whnf i)
  let x := level? ev
  if !indices.isEmpty then
    if x.isNone then throw "give this a name first, with 'have'"
    if is.any (·.isNone) || is.eraseDups.length != is.length || is.contains x then
      throw s!"every index must be a variable of its own in\n    {← Γ.show E}"
    if hyp.isSome then throw "the equation cannot be written, since the type has an index"
  let is := is.filterMap id
  -- the variables that are bound again
  let types := (Γ.vars.map (·.2)).toArray.reverse
  let self? := if hyp.isSome then none else Γ.self
  let mut again : List Nat := []
  if let some x := x then
    let forced := match self? with
      | some s => if s.params.any (level? · == some x) then
          s.moved.filterMap fun j => (s.params[j]?).bind level? else []
      | none => []
    for l in [0:d] do
      if l != x && !is.contains l then
        if forced.contains l || types[l]!.any (fun k t => match t with
            | .var i => k ≤ i && (let m := l - 1 - (i - k); m == x || is.contains m || again.contains m)
            | _ => false) 0 then
          again := again ++ [l]
  let again' := again
  -- the motive: `map` says where the old variables are under the new ones
  let bound := is ++ x.toList
  let place (new : List Nat) (depth : Nat) (from' : Nat) (t : T) : T :=
    t.replace (fun k i =>
      let l := from' - 1 - i
      let l := match new.idxOf? l with | some j => d + j | none => l
      .var (depth - 1 - l + k)) 0
  let (Gx, eq) ← match x with
    | some _ => pure (← Γ.quote G, none)
    | none => match ← abstracted Γ G ev with
      | some t => pure (t, some ())
      | none => pure ((← Γ.quote G).shift 1, some ())
  let Et ← Γ.quote E
  let P ← if eq.isSome then pure (← withHyp Et e (d + 1) Gx) else do
    let n := bound.length
    let all := bound ++ again'
    let G' := place all (d + all.length) d Gx
    let G' ← withHyp' Et e all.length n G'
    let deps := again'.zipIdx.map fun (l, j) =>
      ((Γ.names.getD (d - 1 - l) "x"), place (all.take (n + j)) (d + n + j) l types[l]!)
    pure (pis deps G')
  let name (l : Nat) := Γ.names.getD (d - 1 - l) "x"
  -- the types of the indices and of the variable itself
  let P ← do
    let bound' := if x.isSome then bound else [d]
    let mut binders := []
    for (l, j) in bound'.zipIdx do
      let A := if x.isSome then
          (if some l == x then place (bound.take j) (d + j) d Et
           else place (bound.take j) (d + j) l types[l]!) else Et
      binders := binders ++ [(if x.isSome then name l else "z", A)]
    pure (lams binders P)
  let Pv ← Γ.eval P
  -- what the parameters of the function become
  let roles ← match self?, x with
    | some s, some x =>
      let params := s.params.map level?
      if !params.contains (some x) || again'.any (fun l => !params.contains (some l)) then pure []
      else if !(← Arith.same d G (← eval s.params.reverse s.result)) then pure []
      else s.params.mapM fun v => do
        let t ← Γ.quote v
        return (match level? v with
          | some l => if l == x then Role.subject else if is.contains l then .index
            else match again'.idxOf? l with | some k => .moved k | none => .fixed
          | none => .fixed, t)
    | _, _ => pure []
  -- the arms
  let arm (line : Nat) (vars : List (String × Bool)) (b : β) (con A : V) : M T := atLine line do
    fields Γ vars A con fun Δ con ret => do
      let ret ← match ← whnf ret with
        | .neu (.glob F') as => match ← data? F' with
          | some D => pure (as.extract D.params as.size).toList
          | none => pure []
        | _ => pure []
      let mut T ← applyAll Pv (ret ++ [con]).toArray
      let mut Δ := Δ
      let mut binders := []
      let first := Δ.size
      for l in again' do
        let .bind _ _ D env B ← whnf T | throw "internal: a motive"
        binders := (name l, ← Δ.quote D) :: binders
        T ← eval (.var Δ.size :: env) B
        Δ ← Δ.push (name l) D
      if let some h := hyp then
        let .bind _ _ D env B ← whnf T | throw "internal: a motive"
        binders := (h, ← Δ.quote D) :: binders
        T ← eval (.var Δ.size :: env) B
        Δ ← Δ.push h D
      let self := Γ.self.map fun s => { s with params := s.params.map fun v => match level? v with
        | some l => if some l == x then con else match is.idxOf? l, again'.idxOf? l with
          | some j, _ => ret.getD j v
          | _, some k => .var (first + k)
          | _, _ => v
        | none => v }
      return lams binders.reverse (← body { Δ with self } b T)
  let arms ← if F == "Σ" then
      match arms with
      | [(p, b)] =>
        if p.con != "," then throw s!"line {p.line}: the pattern must be a pair (x, y)"
        let S@(.bind .sig y A env B) ← whnf E | throw "internal: a pair"
        let A' := V.bind (.pi false) y A env (.bind (.pi false) "y" B (.glob "Unit"))
        fieldsOfPair arm p b S A'
      | _ => throw "a pair has one form: | (x, y) => …"
    else do
      for (p, _) in arms do
        unless cons.any (·.name == p.con) do
          throw s!"line {p.line}: {p.con} is not a constructor of {F}"
        if (arms.filter (·.1.con == p.con)).length > 1 then
          throw s!"line {p.line}: there are two arms for {p.con}"
      cons.mapM fun c => do
        let some (p, b) := arms.find? (·.1.con == c.name) | throw s!"there is no arm for {c.name}"
        let (con, A) ← conAt c params
        arm p.line p.vars b con A
  let t := T.split F false roles P arms e
  let t := t.apps (again'.map fun l => .var (d - 1 - l))
  if hyp.isNone then return t
  return .app t (.call "refl" [← quote d (← levelOf Γ.tys E) true, Et, e])
where
  withHyp (E e : T) (_ : Nat) (G : T) : M T := do
    let some h := hyp | return G
    return .bind (.pi false) h
      (.call "Id" [(← quote Γ.size (← levelOf Γ.tys (← Γ.eval E)) true).shift 1, E.shift 1, e.shift 1, .var 0])
      (G.shift 1)
  withHyp' (E e : T) (all n : Nat) (G : T) : M T := do
    let some h := hyp | return G
    return .bind (.pi false) h
      (.call "Id" [(← quote Γ.size (← levelOf Γ.tys (← Γ.eval E)) true).shift all, E.shift all,
        e.shift all, .var (all - n)]) (G.shift 1)
  /-- Bind the fields of a constructor, whose type is `A`. -/
  fields (Δ : Ctx) (vars : List (String × Bool)) (A con : V) (k : Ctx → V → V → M T) : M T := do
    match ← whnf A, vars with
    | .bind (.pi i) x D env B, vars =>
      let (x, vars) ← match i, vars with
        | true, (y, true) :: vars => pure (y, vars)
        | true, vars => pure (s!"{x}°", vars)
        | false, (y, false) :: vars => pure (y, vars)
        | false, _ => throw "the pattern has too few names"
      let v := V.var Δ.size
      let Δ' ← Δ.push x D
      return .lam x (← Δ.quote D) (← fields Δ' vars (← eval (v :: env) B) (← apply con v) k)
    | A, [] => k Δ con A
    | _, _ => throw "the pattern has too many names"
  /-- As `fields`, for a pair. The value is a pair of the two variables. -/
  fieldsOfPair (arm : Nat → List (String × Bool) → β → V → V → M T) (p : Pattern) (b : β) (S A : V) :
      M (List T) := do
    let d := Γ.size
    let S ← Γ.quote S
    let con ← Γ.eval (.lam "x" (.glob "Unit") (.lam "y" (.glob "Unit")
      (.pair (S.shift 2) (.var 1) (.var 0))))
    let _ := d
    return [← arm p.line p.vars b con A]

-- Steps

partial def steps (Γ : Ctx) (ss : List (Nat × Step)) (G : V) : M T := do
  match ss with
  | [] => compute Γ G
  | (l, s) :: rest =>
    let last : M Unit := do unless rest.isEmpty do throw "nothing can follow this step"
    let next (Γ : Ctx) (G : V) : M T := do
      if rest.isEmpty then atLine l (compute Γ G) else steps Γ rest G
    let here {α} (x : M α) : M α := atLine l x
    match s with
    | .compute => if rest.isEmpty then here (compute Γ G) else steps Γ rest G
    | .exact t => here do last; check Γ t G
    | .arith => here do
      last
      let mut facts : Arith.Facts := {}
      for i in [0:Γ.size] do
        let x := Γ.names.getD i ""
        if Γ.names.idxOf x == i then
          facts := facts.append (← Arith.facts Γ.size (.var i) Γ.tys[Γ.size - 1 - i]!)
      match ← Arith.prove Γ.size facts G with
      | some t => return t
      | none => throw s!"arith cannot show\n    {← Γ.show G true}"
    | .cases h e arms => here do last; cases Γ h e arms G fun Δ b G => steps Δ b G
    | .intro xs =>
      let rec go (Γ : Ctx) (G : V) : List String → M T
        | [] => next Γ G
        | x :: xs => do
          let .bind (.pi _) _ D env B ← whnf G
            | here (throw s!"there is nothing to name {x} in\n    {← Γ.show G}")
          let Δ ← Γ.push x D
          return .lam x (← Γ.quote D) (← go Δ (← eval (.var Γ.size :: env) B) xs)
      go Γ G xs
    | .have x A t =>
      let (t, A) ← here do match A with
        | some A => let A ← Γ.eval (← type Γ A); return (← check Γ t A, A)
        | none => infer Γ t
      let Δ ← Γ.push x A
      return .app (.lam x (← Γ.quote A) (← next Δ (← Δ.eval ((← Γ.quote G).shift 1)))) t
    | .absurd t => here do
      last
      let (t, A) ← infer Γ t
      match ← whnf A with
      | .neu (.glob "Empty") _ => absurdity Γ G t
      | .neu (.glob "Id") #[_, E, a, b] =>
        clash Γ G t E a b
      | A => throw s!"this is not absurd:\n    {← Γ.show A}"
    | .rewrite back t place => do
      let (Γ', G', wrap) ← here do
        let (p, A) ← infer Γ t
        -- arguments that were left out
        let mut p := p
        let mut A ← whnf A
        repeat
          let .bind (.pi _) _ D env B := A | break
          let a ← newHole Γ D
          p := .app p a
          A ← whnf (← eval ((← Γ.eval a) :: env) B)
        let .neu (.glob "Id") #[_, E, a, b] := A
          | throw s!"this is not an equation:\n    {← Γ.show A}"
        let (a, b) := if back then (b, a) else (a, b)
        if (← force a) matches .neu (.hole _) _ then throw "write out the arguments of the equation"
        let H ← match place with
          | none => pure G
          | some h => match Γ.names.findIdx? (· == h) with
            | some i => pure Γ.tys[Γ.size - 1 - i]!
            | none => throw s!"unknown name {h}"
        let some P ← abstracted Γ H a
          | throw s!"there is no\n    {← Γ.show a}\n  in\n    {← Γ.show H true}"
        let H' ← eval (b :: Γ.env) P
        let (at', bt) := (← Γ.quote a, ← Γ.quote b)
        let turned ← if back then pure p else reversed Γ E at' bt p
        let straight ← if back then reversed Γ E bt at' p else pure p
        match place with
        | none => pure (Γ, H', fun (u : T) => transport Γ E bt at' P u turned)
        | some h =>
          let i := Γ.names.idxOf h
          let new ← transport Γ E at' bt P (.var i) straight
          pure (← Γ.push h H', ← eval (.var Γ.size :: Γ.env) ((← Γ.quote G).shift 1),
            fun u => return .app (.lam h (← Γ.quote H') u) new)
      wrap (← next Γ' G')

/-- Both sides are the same when they are computed. -/
partial def compute (Γ : Ctx) (G : V) : M T := do
  match ← whnf G with
  | .neu (.glob "Id") #[l, A, a, b] =>
    if (← attempt (do unify Γ.size a b; retry)).isSome then
      return .call "refl" [← Γ.quote l, ← Γ.quote A, ← Γ.quote a]
    throw s!"the two sides differ:\n    {← Γ.show a true}\n    {← Γ.show b true}"
  | .neu (.glob "Unit") _ => return .glob "star"
  | _ => throw s!"this remains to be shown:\n    {← Γ.show G true}"

/-- `t : a = b`, where `a` and `b` begin with different constructors, proves everything. -/
partial def clash (Γ : Ctx) (G : V) (t : T) (E a b : V) : M T := do
  let .neu (.glob F) as ← whnf E | no
  let some D ← data? F | no
  let .neu (.glob c) _ ← whnf a | no
  let .neu (.glob c') _ ← whnf b | no
  let params := (as.extract 0 D.params).toList
  if c == c' || !D.cons.any (·.name == c) || !D.cons.any (·.name == c') then no
  if D.indices > 0 then throw "'absurd' cannot be used for a type with an index"
  let Et ← Γ.quote E
  let Δ ← Γ.push "w" E
  let params := params
  let arms ← D.cons.mapM fun k => do
    let (_, A) ← conAt k params
    constantArm Δ A (.glob (if k.name == c' then "Empty" else "Unit"))
  let P := T.split F false [] (.lam "_" (Et.shift 1) (.type (.glob "lzero"))) arms (.var 0)
  absurdity Γ G (← transport Γ E (← Γ.quote a) (← Γ.quote b) P (.glob "star") t)
where
  no {α} : M α := do
    throw s!"this is not absurd:\n    {← Γ.show a true} = {← Γ.show b true}"

end

end Prove
