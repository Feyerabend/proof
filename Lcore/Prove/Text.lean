import Lcore.Prove.Core

/-! Terms as text: for the messages, in the language of `lcoreprove`, and for lcore. -/

namespace Prove

/-- Words with a meaning of their own in lcore, or here. -/
def reserved : List String :=
  ["Nat", "Bool", "Unit", "Empty", "Level", "lzero", "lsuc", "zero", "succ", "true", "false", "star",
   "fst", "snd", "refl", "inl", "inr", "sup", "Sum", "abort", "Id", "unitrec", "wrec", "natrec",
   "boolrec", "case", "truncrec", "trunc", "trint", "squash", "funext", "J", "indrec", "W", "Type",
   "ua", "uabeta", "S1", "base", "loop", "S1rec", "S1ind", "S1indloop", "S1recloop", "fix",
   "weaken", "data", "where", "lomega", "lmax"] ++ Parse.keywords

/-- A name that is not in use. -/
partial def fresh (used : List String) (x : String) : M String := do
  let x := String.ofList (x.toList.filter (· != '°'))
  let x := if x.isEmpty || x == "_" then "x" else x
  let globs := (← get).globs
  let ok (y : String) := !used.contains y && !globs.contains y && !reserved.contains y &&
    !y.startsWith "Type_"
  if ok x then return x
  let rec go (n : Nat) : String := if ok s!"{x}{n}" then s!"{x}{n}" else go (n + 1)
  return go 1

/-- The parameters of a function type: which are implicit? -/
partial def implicits : T → List Bool
  | .bind (.pi i) _ _ B => i :: implicits B
  | _ => []

/-! ## For messages -/

def paren (outer inner : Nat) (s : String) : String := if outer > inner then s!"({s})" else s

/-- `p` is 0 for a whole term, 1 for a side of `=`, 2 and 3 for the parts of a sum and a product, and 4
for an argument. -/
partial def pretty (names : List String) (p : Nat) (t : T) : M String := do
  let under (x : String) (b : T) : M (String × List String) := do
    let y ← if b.mentions (· == 0) then fresh names x else pure "_"
    return (y, y :: names)
  match t.spine with
  | (.glob "zero", []) => return "0"
  | (.glob "succ", [a]) =>
    let rec count : T → Nat × T
      | .app (.glob "succ") a => let (n, b) := count a; (n + 1, b)
      | b => (0, b)
    match count a with
    | (n, .glob "zero") => return toString (n + 1)
    | (0, _) => return paren p 3 s!"succ {← pretty names 4 a}"
    | (n, b) => return paren p 2 s!"{n + 1} + {← pretty names 3 b}"
  | (.glob "add", [a, b]) => return paren p 2 s!"{← pretty names 2 a} + {← pretty names 3 b}"
  | (.glob "mul", [a, b]) => return paren p 3 s!"{← pretty names 3 a} * {← pretty names 4 b}"
  | (.glob "leq", [a, b]) => return paren p 1 s!"{← pretty names 2 a} <= {← pretty names 2 b}"
  | (.glob "Id", [_, _, a, b]) => return paren p 0 s!"{← pretty names 1 a} = {← pretty names 1 b}"
  | (h, as) =>
    let (s, hidden) ← match h with
      | .var i => pure (names.getD i "?", [])
      | .glob c => pure (c, implicits ((← glob? c).map (·.type) |>.getD (.glob c)))
      | .hole _ => return "_"
      | .lam x _ b =>
        let (x, ns) ← under x b
        pure (s!"(\\{x}. {← pretty ns 0 b})", [])
      | .bind (.pi false) x A B =>
        let (y, ns) ← under x B
        let B' ← pretty ns 0 B
        if y == "_" then return paren p 0 s!"{← pretty names 1 A} → {B'}"
        return paren p 0 s!"({y} : {← pretty names 0 A}) → {B'}"
      | .bind k x A B =>
        let (x, ns) ← under x B
        let A ← pretty names 0 A
        let B ← pretty ns 0 B
        return paren p 0 (if k == .sig then s!"Σ({x} : {A}). {B}" else s!"\{{x} : {A}} → {B}")
      | .pair _ a b => pure (s!"({← pretty names 0 a}, {← pretty names 0 b})", [])
      | .type (.glob "lzero") => pure ("Type", [])
      | .type l =>
        let rec level : T → Option Nat
          | .glob "lzero" => some 0
          | .app (.glob "lsuc") l => (· + 1) <$> level l
          | _ => none
        match level l with
        | some n => pure (s!"Type_{n}", [])
        | none => pure (s!"Type_{← pretty names 4 l}", [])
      | .split F _ _ _ arms e =>
        let cons := ((← data? F).map (·.cons.map (·.name))).getD [","]
        let arms ← (cons.zip arms).mapM fun (c, a) => return s!"| {c} => {← pretty names 0 a}"
        pure (s!"(match {← pretty names 0 e} with {" ".intercalate arms} end)", [])
      | _ => pure ("?", [])
    let shown := (as.zipIdx.filter fun (_, i) => !hidden.getD i false).map (·.1)
    if shown.isEmpty then return s
    return paren p 3 (s ++ " " ++ " ".intercalate (← shown.mapM (pretty names 4)))

/-! ## For lcore -/

/-- The number of arguments that a word of lcore must have here. -/
def arity : String → Nat
  | "succ" | "lsuc" => 1
  | "trunc" => 2
  | "refl" | "fst" | "snd" | "trint" | "inl" | "inr" => 3
  | "Id" | "squash" => 4
  | "truncrec" | "funext" => 7
  | "J" => 8
  | _ => 0

/-- `t`, with functions around it for `n` more arguments. `A` is its type. -/
def expand : Nat → T → T → T
  | n + 1, t, .bind _ x A B => .lam x A (expand n (.app (t.shift 1) (.var 0)) B)
  | _, t, _ => t

mutual

/-- `t` as lcore. The variables have the given names and types. A function gets its type written out,
unless `known` says that lcore knows it already. -/
partial def emit (names : List String) (tys : Array V) (known : Bool) (t : T) : M String := do
  let d := tys.size
  let env := variables d
  let sub := emit names tys false
  let arg := emit names tys true
  let join (ws : List String) : String := "(" ++ " ".intercalate ws ++ ")"
  let more (s : String) (as : List T) : M String := do
    if as.isEmpty then return s else return join (s :: (← as.mapM arg))
  match t.spine with
  | (.glob c, as) =>
    if as.length < arity c then
      let some g ← glob? c | throw s!"internal: {c}"
      return ← emit names tys known
        (expand (arity c - as.length) t (← quote d (← instantiate (← eval [] g.type) (← as.mapM (eval env)))))
    let special (skip : Nat) : M String := do
      let used := (as.take (arity c)).drop skip
      more (join (c :: (← used.mapM sub))) (as.drop (arity c))
    match c with
    | "succ" => more (join [c, ← arg as[0]!]) (as.drop 1)
    | "lsuc" => special 0
    | "Id" => more (join [c, ← sub as[1]!, ← arg as[2]!, ← arg as[3]!]) (as.drop 4)
    | "trunc" | "trint" | "squash" => special 1
    | "refl" | "fst" | "snd" => special 2
    | "J" | "funext" | "truncrec" => special 2
    | "inl" | "inr" =>
      more s!"(({c} {← arg as[2]!}) : Sum {← sub as[0]!} {← sub as[1]!})" (as.drop 3)
    | "lomega" | "lmax" => throw "a type lies in a universe that lcore cannot write"
    | _ => more c as
  | (.split "Σ" _ _ _ arms e, as) =>
    let (a, b) ← projections (← whnf (← typeOf tys e)) (← eval env e)
    emit names tys known (beta arms.head! ([← quote d a, ← quote d b] ++ as))
  | (.split "Empty" _ _ P _ e, as) => more s!"(abort {← sub (beta P [e])} {← sub e})" as
  | (.split F _ _ P arms e, as) =>
    let P ← sub P
    let e ← sub e
    let arms ← arms.mapM fun a => do
      if a matches .lam .. then sub a
      else return s!"({← arg a} : {← sub (← quote d (← typeOf tys a))})"
    more (join (match F with
      | "Nat" => ["natrec", P] ++ arms ++ [e]
      | "Bool" => ["boolrec", P] ++ arms ++ [e]
      | "Unit" => ["unitrec", P] ++ arms ++ [e]
      | "Sum" => ["case", P] ++ arms ++ [e]
      | F => ["indrec", F, P] ++ arms ++ [e])) as
  | (h, as) =>
    let s ← match h with
      | .var i => pure (names.getD i "?")
      | .hole _ => throw "internal: a term is missing"
      | .type l => universe' names tys l
      | .pair S a b => pure s!"(({← arg a}, {← arg b}) : {← sub S})"
      | .bind k x A B =>
        let (x, B') ← body x A B false
        pure s!"({if k == .sig then "Σ" else "Π"}({x} : {← sub A}). {B'})"
      | .lam x A b =>
        let (x, b') ← body x A b true
        if known && as.isEmpty then pure s!"(\\{x}. {b'})"
        else pure s!"((\\{x}. {b'}) : {← sub (← quote d (← typeOf tys h))})"
      | _ => throw "internal: a term"
    more s as
where
  body (x : String) (A b : T) (known : Bool) : M (String × String) := do
    let x ← if b.mentions (· == 0) then fresh names x else pure "_"
    return (x, ← emit (x :: names) (tys.push (← eval (variables tys.size) A)) known b)
  instantiate (A : V) : List V → M V
    | [] => return A
    | a :: as => do
      let .bind _ _ _ env B ← whnf A | throw "internal: this is not a function"
      instantiate (← eval (a :: env) B) as

partial def universe' (names : List String) (tys : Array V) (l : T) : M String := do
  let l ← quote tys.size (← eval (variables tys.size) l) true
  let rec numeral : T → Option Nat
    | .glob "lzero" => some 0
    | .app (.glob "lsuc") l => (· + 1) <$> numeral l
    | _ => none
  match numeral l, l with
  | some 0, _ => return "Type"
  | some n, _ => return s!"Type_{n}"
  | _, .var i => return s!"Type_{names.getD i "?"}"
  | _, _ => return s!"Type_{← emit names tys false l}"

end

end Prove
