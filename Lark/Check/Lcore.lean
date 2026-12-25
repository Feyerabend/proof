import Lark.Check.Theorems
import Lcore.Prove.Write

/-!
# Theorems as terms for lcore

`larkcheck --lcore FILE` writes the theorems in a Lark file as definitions for lcore, together
with the types and functions they use. lcore then checks them without any help from here:

| Lark | lcore |
|---|---|
| a type | `data`, one for each choice of its parameters |
| recursion on a part of an argument | `indrec` |
| `induction`, `cases` | `indrec` or `boolrec`, with a theorem as the result |
| `compute` | `refl` |
| `rewrite` | `tr`, which is `J` |
| `+ - * /` and comparisons of integers | `int_add`, `int_leq` and so on, from the library of `lcoreprove` |
| `arith` | theorems of its own about any integers, proved by the `arith` of `lcoreprove` |
| a condition in front | an argument, which is a proof that the condition is `true` |

A text is a list of bytes, and `+`, `string_length` and patterns use functions on it. The other functions
on text have no counterpart, and nothing is known about a decimal number: it can only be passed on.
Theorems that need more, or a step that is not found here, are left out with a comment that says why.

In lcore `x / 0 = 0`. That a divisor is not 0 is checked by Lark's type checker, not by lcore.

Nothing here is proved, and nothing has to be: a proof that is written wrongly is turned down by
lcore. What must be read is the types, the functions and what the theorems say.
-/

namespace LarkCheck.Lcore
open Prove.Write

deriving instance BEq for Typ, Ex

/-- Terms where all types are known. Names of variables are never used twice in a definition. -/
inductive Tm
  | var (x : String)
  | unit
  | bool (b : Bool)
  | int (n : Int)
  /-- Constructor number `c` of a type. -/
  | con (t : Typ) (c : Nat) (as : List Tm)
  /-- The function with this number. -/
  | fn (i : Nat)
  /-- A function in the library of `lcoreprove`. -/
  | lib (f : String)
  | app (f : Tm) (as : List Tm)
  /-- `r` is the type of the answer. -/
  | ite (r : Typ) (c a b : Tm)
  /-- `t` is the type of `e`, and the arms are in the order of the constructors. -/
  | split (t r : Typ) (e : Tm) (arms : List (List String × Tm))
  deriving Inhabited, BEq

/-- A type with its name in lcore, and its constructors. -/
structure Data where
  ty   : Typ
  name : String
  cons : List (String × List Typ)

structure Fn where
  /-- The name in Lark and the types it is used with. -/
  key  : String × List Typ
  name : String
  ps   : List (String × Typ)
  ret  : Typ
  body : Tm
  /-- The function is still being read. -/
  «open» : Bool
  deriving Inhabited

structure Thm where
  src  : String
  name : String
  ps   : List (String × Typ)
  /-- What must be `true` for the two sides to be equal. -/
  cond : Option Tm
  ty   : Typ
  l    : Tm
  r    : Tm

structure St where
  datas : List Data := []
  fns   : Array Fn := #[]
  thms  : List Thm := []
  out   : Array String := #[]
  globs : List String := []
  /-- The variables in the definition being written, and in all definitions. -/
  vars  : List String := []
  all   : List String := []
  /-- The words that cannot be names. -/
  taken : List String := []
  library : Thunk (Except String Library)
  /-- What `arith` has shown: the text for `lcoreprove`, and the name. -/
  lemmas : List (String × String) := []

abbrev W := StateT St (Except String)

/-! ## Names -/

def newVar (x : String) : W String := modifyGet fun s =>
  let y := fresh (s.taken ++ s.globs ++ s.vars) (if x == "_" then "x" else x)
  (y, { s with vars := y :: s.vars, all := y :: s.all })

def newGlob (x : String) : W String := modifyGet fun s =>
  let y := fresh (s.taken ++ s.globs ++ s.all) x
  (y, { s with globs := y :: s.globs })

/-- The variables of `m` are its own. -/
def ownVars (m : W α) : W α := do
  let vs := (← get).vars
  modify ({ · with vars := [] })
  let a ← m
  modify ({ · with vars := vs })
  return a

def emit (s : String) : W Unit := modify fun st => { st with out := st.out.push s }

/-! ## Types -/

partial def tag : Typ → String
  | .con c as => "_".intercalate (c :: as.map tag)
  | .tup ts => "_".intercalate ("Tuple" :: ts.map tag)
  | .fn a b => s!"to_{tag a}_{tag b}"
  | .unit => "Unit"
  | _ => "T"

mutual
/-- A type in lcore. Types that are met for the first time are defined. -/
partial def ty (E : Env) (t : Typ) : W String := do
  match t with
  | .unit => return "Unit"
  | .con "Bool" [] => return "Bool"
  | .con "Int" [] => return "Int"
  -- Nothing is known about a decimal number, so any type with a value will do.
  | .con "Float" [] => return "Int"
  | .fn a b => return s!"(Π(_ : {← ty E a}). {← ty E b})"
  | .con .. | .tup .. => return (← dataOf E t).name
  | t => throw s!"the type {t.dump}"

partial def dataOf (E : Env) (t : Typ) : W Data := do
  if let some d := (← get).datas.find? (·.ty == t) then
    if d.cons.isEmpty then throw s!"{t.dump} is used inside another type in its own definition"
    return d
  let cs ← match t with
    | .tup ts => pure [("tuple", ts)]
    | .con "String" [] => pure [("no_text", []), ("byte", [.con "Int" [], t])]
    | .con c as => match E.datas.lookup c with
      | some (ps, cs) =>
        cs.mapM fun (k, us) => return (k, ← us.mapM fun u => liftM (plainT E (u.sub (ps.zip as))))
      | none => throw s!"the type {t.dump}"
    | _ => throw s!"there are no cases for {t.dump}"
  if cs.isEmpty then throw s!"the type {t.dump}"
  let name ← newGlob (tag t)
  modify fun s => { s with datas := ⟨t, name, []⟩ :: s.datas }
  let cs ← cs.mapM fun (k, us) => return (← newGlob k, us)
  let arms ← cs.mapM fun (k, us) => do
    let us ← us.mapM fun u => if u == t then pure name else ty E u
    return s!"{k} : {" → ".intercalate (us ++ [name])}"
  let d : Data := ⟨t, name, cs⟩
  modify fun s => { s with datas := d :: s.datas.filter (·.ty != t) }
  emit s!"data {name} where {" ; ".intercalate arms}"
  return d
end

/-! ## Printing -/

/-- How calls to the function being defined are written: its number, which argument it takes
apart, and for each part the name of the answer for that part. -/
structure Self where
  num : Nat
  arg : Nat
  ih  : List (String × String)

partial def show' (E : Env) (self : Option Self) : Tm → W String
  | .var x => return x
  | .unit => return "star"
  | .bool b => return toString b
  | .int n => int true n
  | .con t c as => do
    let d ← dataOf E t
    return joined ((d.cons.getD c default).1 :: (← as.mapM (show' E self)))
  | .fn i => do
    if self.any (·.num == i) then throw "a function that uses itself without calling itself"
    return (← get).fns[i]!.name
  | .lib f => return f
  | .app (.fn i) as => do
    if let some s := self then if s.num == i then
      let some (.var x) := as[s.arg]? | throw "a recursive call for something that is not a part"
      let some h := s.ih.lookup x | throw "a recursive call for something that is not a part"
      return joined (h :: (← (as.eraseIdx s.arg).mapM (show' E self)))
    return joined ((← get).fns[i]!.name :: (← as.mapM (show' E self)))
  | .app f as => do return joined ((← show' E self f) :: (← as.mapM (show' E self)))
  | .ite r c a b => do
    return s!"(boolrec (\\_. {← ty E r} : Π(_ : Bool). Type) {← show' E self a} {← show' E self b} {← show' E self c})"
  | .split t r e arms => do
    let d ← dataOf E t
    let r ← ty E r
    let arms ← (d.cons.zip arms).mapM fun ((_, ts), xs, b) => do
      let ps ← (xs.zip ts).mapM fun (x, u) => do
        let u' ← ty E u
        return (x, u') :: if u == t then [("_", r)] else []
      let ps := ps.flatten
      return s!"({lams (ps.map (·.1)) (← show' E self b)} : {pis ps r})"
    return s!"(indrec {d.name} (\\_. {r} : Π(_ : {d.name}). Type) {" ".intercalate arms} {← show' E self e})"

/-! ## From Lark to `Tm` -/

/-- The names that can be used: what they stand for, and their type. -/
abbrev Scope := List (String × Tm × Typ)

def Scope.types (S : Scope) : List (String × Typ) := S.map fun (x, _, t) => (x, t)

def known (t : Option Typ) : W Typ := do
  let some t := t | throw "a type cannot be determined"
  if t.hasVar then throw "a type cannot be determined"
  return t.bare

partial def Tm.any (p : Tm → Bool) (e : Tm) : Bool := p e || match e with
  | .con _ _ as => as.any (any p)
  | .app f as => any p f || as.any (any p)
  | .ite _ c a b => any p c || any p a || any p b
  | .split _ _ e as => any p e || as.any fun a => any p a.2
  | _ => false

def text : Typ := .con "String" []

/-- A text that is written in the file. -/
def Tm.text (s : String) : Tm :=
  (bytes s).foldr (fun b t => .con Lcore.text 1 [.int b.toNat, t]) (.con Lcore.text 0 [])

mutual
/-- `e` has the type `t`. -/
partial def term (E : Env) (ds : List Decl) (S : Scope) (t : Typ) (e : Ex) : W Tm := do
  match e with
  | .unit => return .unit
  | .bool b => return .bool b
  | .int n => return .int n
  | .neg (.int n) => return .int (-n)
  | .var x => match S.lookup x with
    | some (e, _) => return e
    | none => call x [] t
  | .con c => con c [] t
  | .app (.con c) as => con c as t
  | .app (.var f) as => match S.lookup f with
    | some (g, u) => return .app g (← args u as)
    | none => call f as t
  | .letE x _ e b =>
    let u ← known (typeOf E S.types e)
    term E ds ((x, ← term E ds S u e, u) :: S) t b
  | .ite c a b => return .ite t (← term E ds S (.con "Bool" []) c) (← term E ds S t a) (← term E ds S t b)
  | .not a => return .ite t (← term E ds S t a) (.bool false) (.bool true)
  | .bin .and a b => return .ite t (← term E ds S t a) (← term E ds S t b) (.bool false)
  | .bin .or a b => return .ite t (← term E ds S t a) (.bool true) (← term E ds S t b)
  | .tup es =>
    let .tup ts := t | throw "a type cannot be determined"
    return .con t 0 (← (es.zip ts).mapM fun (e, t) => term E ds S t e)
  | .matchE e as =>
    let u ← known (typeOf E S.types e)
    let e ← term E ds S u e
    if u == .con "Bool" [] then
      let arm (b : Bool) : W Tm := do
        for (p, a) in as do
          match p with
          | .wild => return ← term E ds S t a
          | .var x => return ← term E ds ((x, e, u) :: S) t a
          | .bool c => if b == c then return ← term E ds S t a
          | _ => throw "a pattern inside a pattern"
        throw "a case is missing"
      return .ite t e (← arm true) (← arm false)
    if u == text || u == .con "Int" [] then
      -- The constants are tried one after the other.
      let rec tests : List (Pat × Ex) → W Tm
        | [] => throw "a case is missing"
        | (.wild, a) :: _ => term E ds S t a
        | (.var x, a) :: _ => term E ds ((x, e, u) :: S) t a
        | (.int n, a) :: as => do
          return .ite t (.app (.lib "int_same") [e, .int n]) (← term E ds S t a) (← tests as)
        | (.str s, a) :: as => do
          return .ite t (.app (.fn (← onText E "==")) [e, .text s]) (← term E ds S t a) (← tests as)
        | _ => throw "a pattern inside a pattern"
      return ← tests as
    let d ← dataOf E u
    let src : List String := match u with
      | .con c _ => ((E.datas.lookup c).getD ([], [])).2.map (·.1)
      | _ => [""]
    return .split u t e (← (src.zip d.cons).mapM fun (k, _, ts) => do
      for (p, a) in as do
        match p with
        | .wild =>
          return (← ts.mapM fun _ => newVar "_", ← term E ds S t a)
        | .var x =>
          return (← ts.mapM fun _ => newVar "_", ← term E ds ((x, e, u) :: S) t a)
        | .con c ps => if c == k then return ← fields S ps ts a
        | .tup ps => return ← fields S ps ts a
        | _ => throw "a pattern inside a pattern"
      throw "a case is missing")
  | .neg a => return .app (.lib "int_minus") [← term E ds S (.con "Int" []) a]
  | .bin o a b =>
    let int := Typ.con "Int" []
    let u ← known (typeOf E S.types a <|> typeOf E S.types b)
    if u == text then
      let x ← term E ds S u a
      let y ← term E ds S u b
      match o with
      | .add => return .app (.fn (← onText E "+")) [x, y]
      -- Lark's interpreter has no comparisons for text, only patterns with it.
      | _ => throw s!"{o.str} for a text"
    unless u == int do throw s!"arithmetic or a comparison for {u.dump}"
    let x ← term E ds S int a
    let y ← term E ds S int b
    let call (f : String) (x y : Tm) : Tm := .app (.lib f) [x, y]
    let less (x y : Tm) := call "int_leq" (call "int_add" x (.int 1)) y
    match o with
    | .add => return call "int_add" x y
    | .sub => return call "int_sub" x y
    | .mul => return call "int_mul" x y
    | .div => return call "int_div" x y
    | .le => return call "int_leq" x y
    | .ge => return call "int_leq" y x
    | .lt => return less x y
    | .gt => return less y x
    | .eq => return call "int_same" x y
    | .ne => return .ite (.con "Bool" []) (call "int_same" x y) (.bool false) (.bool true)
    | .and | .or => throw "a truth value where a number is needed"
  | .str s => return .text s
  | .flt _ => throw "a decimal number"
  | .lam .. => throw "a function without a name"
  | .app .. => throw "a call to something without a name"
where
  fields (S : Scope) (ps : List Pat) (ts : List Typ) (a : Ex) : W (List String × Tm) := do
    let mut S := S
    let mut xs := []
    for (p, u) in ps.zip ts do
      let x ← match p with
        | .var x => pure x
        | .wild => pure "_"
        | _ => throw "a pattern inside a pattern"
      let y ← newVar x
      xs := y :: xs
      if x != "_" then S := (x, .var y, u) :: S
    return (xs.reverse, ← term E ds S t a)
  args : Typ → List Ex → W (List Tm)
    | _, [] => return []
    | .fn a b, x :: xs => return (← term E ds S a x) :: (← args b xs)
    | _, _ => throw "too many arguments"
  con (c : String) (as : List Ex) (t : Typ) : W Tm := do
    let .con k us := t | throw "a type cannot be determined"
    let some (_, cs) := E.datas.lookup k | throw s!"the type {t.dump}"
    let some i := cs.findIdx? (·.1 == c) | throw s!"{c} does not belong to {t.dump}"
    let d ← dataOf E (.con k us)
    let ts := (d.cons.getD i default).2
    unless ts.length == as.length do throw s!"{c} without all its fields"
    return .con t i (← (as.zip ts).mapM fun (a, t) => term E ds S t a)
  call (f : String) (as : List Ex) (t : Typ) : W Tm := do
    if E.strs.contains f then
      if f == "string_length" then
        let i ← onText E f
        if as.isEmpty then return .fn i
        return .app (.fn i) (← args (.fn text (.con "Int" [])) as)
      throw s!"the function {f}"
    let some s := E.sigs.lookup f | throw s!"{f} is not a function in the file"
    let mut u := s.ty
    let mut m : List (String × Typ) := []
    for a in as do
      let .fn p q := u | throw "too many arguments"
      if let some v := typeOf E S.types a then
        let some m' := fit s.tvs p v m | throw "a type cannot be determined"
        m := m'
      u := q
    let some m' := fit s.tvs u t m | throw "a type cannot be determined"
    let ts ← s.tvs.mapM fun x => known (m'.lookup x)
    let whole ← liftM (plainT E (s.ty.sub (s.tvs.zip ts)))
    let i ← function E ds f ts whole
    if as.isEmpty then return .fn i
    return .app (.fn i) (← args whole as)

/-- The number of `+`, `string_length` or `==`, which patterns need, for text. They are functions like
others in lcore. The keys have a space in them, so no function in the file has the same. -/
partial def onText (E : Env) (o : String) : W Nat := do
  let key := (s!"{o} of text", [])
  if let some i := (← get).fns.findIdx? (·.key == key) then return i
  let (int, bool) := (Typ.con "Int" [], Typ.con "Bool" [])
  let _ ← dataOf E text
  let name ← newGlob (match o with | "+" => "text_add" | "==" => "text_same" | _ => "text_length")
  let i := (← get).fns.size
  ownVars do
    let a ← newVar "a"
    let b ← newVar "b"
    let c ← newVar "c"
    let r ← newVar "r"
    let d ← newVar "d"
    let s ← newVar "s"
    let two : List (String × Typ) := [(a, text), (b, text)]
    let (ps, ret, body) : List (String × Typ) × Typ × Tm := match o with
      | "+" => (two, text, .split text text (.var a) [([], .var b),
          ([c, r], .con text 1 [.var c, .app (.fn i) [.var r, .var b]])])
      | "==" => (two, bool, .split text bool (.var a) [
          ([], .split text bool (.var b) [([], .bool true), ([d, s], .bool false)]),
          ([c, r], .split text bool (.var b) [([], .bool false),
            ([d, s], .ite bool (.app (.lib "int_same") [.var c, .var d]) (.app (.fn i) [.var r, .var s]) (.bool false))])])
      | _ => ([(a, text)], int, .split text int (.var a) [([], .int 0),
          ([c, r], .app (.lib "int_add") [.int 1, .app (.fn i) [.var r]])])
    modify fun s => { s with fns := s.fns.push ⟨key, name, ps, ret, body, false⟩ }
    define E i ps ret body
  return i

/-- The number of the function `f`, used with the types `ts`. -/
partial def function (E : Env) (ds : List Decl) (f : String) (ts : List Typ) (whole : Typ) :
    W Nat := do
  if let some i := (← get).fns.findIdx? (·.key == (f, ts)) then return i
  if (← get).fns.any fun g => g.open && g.key.1 == f then
    throw s!"{f} calls itself with other types"
  let some (ps, body) := ds.findSome? fun
      | .fn g _ ps _ b => if g == f then some (ps, b) else none
      | _ => none
    | throw s!"{f} is not a function in the file"
  if ps.isEmpty then throw s!"{f} has no parameters"
  let name ← newGlob (if ts.isEmpty then f else "_".intercalate (f :: ts.map tag))
  let i := (← get).fns.size
  ownVars do
    let mut r := whole
    let mut qs := []
    let mut S : Scope := []
    for (x, _) in ps do
      let .fn a b := r | throw "a type cannot be determined"
      let y ← newVar x
      qs := (y, a) :: qs
      S := (x, .var y, a) :: S
      r := b
    let ps := qs.reverse
    modify fun s => { s with fns := s.fns.push ⟨(f, ts), name, ps, r, .unit, true⟩ }
    let before := (← get).fns.size
    let e ← term E ds S r body
    -- a function that was read on the way must not call this one
    for g in (← get).fns.toList.drop before do
      if g.body.any (· == .fn i) then throw s!"{f} and {g.key.1} call each other"
    define E i ps r e
    modify fun s => { s with fns := s.fns.set! i ⟨(f, ts), name, ps, r, e, false⟩ }
  return i

/-- Write function number `i`. -/
partial def define (E : Env) (i : Nat) (ps : List (String × Typ)) (r : Typ) (e : Tm) :
    W Unit := do
  let name := (← get).fns[i]!.name
  let rs ← ty E r
  let qs ← ps.mapM fun (x, t) => return (x, ← ty E t)
  let xs := ps.map (·.1)
  if !e.any (· == .fn i) then
    emit s!":let {name} = ({lams xs (← show' E none e)} : {pis qs rs})"
    return
  let .split t _ (.var x) arms := e | throw s!"{name} calls itself, but does not begin with a match"
  let some k := xs.findIdx? (· == x) | throw s!"{name} calls itself, but does not begin with a match on a parameter"
  let others := qs.eraseIdx k
  let ans := pis others rs
  let d ← dataOf E t
  let arms ← (d.cons.zip arms).mapM fun ((_, ts), ys, b) => do
    let parts ← (ys.zip ts).mapM fun (y, u) => do
      if u == t then return ([(y, ← ty E u), (← newVar s!"{y}_ans", ans)])
      else return [(y, ← ty E u)]
    let ih := parts.filterMap fun
      | [(y, _), (h, _)] => some (y, h)
      | _ => none
    let b ← show' E (some ⟨i, k, ih⟩) b
    return s!"({lams (parts.flatten.map (·.1) ++ others.map (·.1)) b} : {pis parts.flatten ans})"
  let goal := s!"indrec {d.name} (\\_. {ans} : Π(_ : {d.name}). Type) {" ".intercalate arms}"
  emit s!":let {name} = ({lams xs (" ".intercalate (goal :: x :: others.map (·.1)))} : {pis qs rs})"
end

/-! ## Computing -/

/-- `e` with the values in `env` for its variables. If `run`, functions are also computed as far
as their arguments allow. The answer is `none` if a `match` cannot be decided. -/
partial def eval (fs : Array Fn) (run : Bool) (env : List (String × Tm)) : Tm → Option Tm
  | .var x => some ((env.lookup x).getD (.var x))
  | .con t c as => do return .con t c (← as.mapM (eval fs run env))
  | .app f as => do
    let as ← as.mapM (eval fs run env)
    match ← eval fs run env f with
    | .app g bs => return apply g (bs ++ as)
    | g => return apply g as
  | .ite r c a b => do
    match ← eval fs run env c with
    | .bool true => eval fs run env a
    | .bool false => eval fs run env b
    | c => return .ite r c (← eval fs run env a) (← eval fs run env b)
  | .split _ _ e arms => do
    let .con _ c as ← eval fs run env e | none
    let (xs, b) ← arms[c]?
    eval fs run (xs.zip as ++ env) b
  | e => some e
where
  apply (g : Tm) (as : List Tm) : Tm :=
    let stay := if as.isEmpty then g else .app g as
    match run, g with
    | true, .fn i =>
      let f := fs[i]!
      let n := f.ps.length
      if as.length < n then stay else
        match eval fs run ((f.ps.map (·.1)).zip as) f.body with
        | none => stay
        | some e => if as.length == n then e else match e with
          | .app g bs => apply g (bs ++ as.drop n)
          | g => apply g (as.drop n)
    | true, .lib f => match f, as with
      | "int_minus", [.int a] => .int (-a)
      | "int_add", [.int a, .int b] => .int (a + b)
      | "int_sub", [.int a, .int b] => .int (a - b)
      | "int_mul", [.int a, .int b] => .int (a * b)
      | "int_div", [.int a, .int b] => .int (a.tdiv b)
      | "int_leq", [.int a, .int b] => .bool (a ≤ b)
      | "int_same", [.int a, .int b] => .bool (a == b)
      | _, _ => stay
    | _, _ => stay

def put (run : Bool) (env : List (String × Tm)) (e : Tm) : W Tm := do
  let some e := eval (← get).fns run env e | throw "a match in a theorem"
  return e

/-- `e` with `b` in place of every `a`. -/
partial def Tm.swap (e a b : Tm) : Tm := if e == a then b else match e with
  | .con t c as => .con t c (as.map (·.swap a b))
  | .app f as =>
    let all := Tm.app (f.swap a b) (as.map (·.swap a b))
    -- a call with more arguments than `a` has
    match a with
    | .app g bs => if g == f && bs == as.take bs.length
      then .app b ((as.drop bs.length).map (·.swap a b)) else all
    | _ => all
  | .ite r c x y => .ite r (c.swap a b) (x.swap a b) (y.swap a b)
  | e => e

def Tm.has (e a : Tm) : Bool := e.any (· == a)

def Tm.literal : Tm → Bool
  | .unit | .bool _ | .int _ | .con .. => true
  | _ => false

/-- A condition in `e` that has no condition inside. -/
partial def Tm.choice (e : Tm) : Option Tm := match e with
  | .ite _ c _ _ => c.choice <|> some c
  | .con _ _ as => as.findSome? choice
  | .app f as => f.choice <|> as.findSome? choice
  | _ => none

/-! ## Proofs -/

/-- `proof` shows that `l = r`, or with a condition that `l = r` if it is `true`. -/
structure Known where
  cond  : Option Tm := none
  ty    : Typ
  l     : Tm
  r     : Tm
  proof : String

/-- The goal `l = r` in the type `ty`, and what can be used. -/
structure Goal where
  scope : Scope
  ty    : Typ
  l     : Tm
  r     : Tm
  known : List Known := []
  /-- The theorem being proved by induction, which parameter, and for each part the name of the
  theorem for that part. -/
  self  : Option (Thm × Nat × List (Tm × String)) := none

section
variable (E : Env) (ds : List Decl)

def idS (t : Typ) (l r : Tm) : W String := do
  return s!"Id {← ty E t} {← show' E none l} {← show' E none r}"

def isTrue (c : Tm) : W String := idS E (.con "Bool" []) c (.bool true)

/-- `l = r`, after the condition if there is one. -/
def says (cond : Option Tm) (t : Typ) (l r : Tm) : W String := do
  let s ← idS E t l r
  match cond with
  | some c => return pis [("_", ← isTrue E c)] s
  | none => return s

def Known.says (f : Known) : W String := Lcore.says E f.cond f.ty f.l f.r
def Goal.says (G : Goal) : W String := idS E G.ty G.l G.r

def Known.map (g : Tm → W Tm) (f : Known) : W Known := do
  return { f with cond := ← f.cond.mapM g, l := ← g f.l, r := ← g f.r }

def Goal.set (G : Goal) (run : Bool) (env : List (String × Tm)) : W Goal := do
  return { G with
    l := ← put run env G.l, r := ← put run env G.r
    scope := ← G.scope.mapM fun (x, e, t) => return (x, ← put false env e, t)
    known := ← G.known.mapM (·.map fun e => try put run env e catch _ => put false env e)
    self := ← G.self.mapM fun (T, k, ih) => return (T, k, ← ih.mapM fun (e, h) => return (← put false env e, h)) }

def Goal.swap (G : Goal) (a b : Tm) : Goal := { G with l := G.l.swap a b, r := G.r.swap a b }
def Known.swap (f : Known) (a b : Tm) : Known :=
  { f with cond := f.cond.map (·.swap a b), l := f.l.swap a b, r := f.r.swap a b }

def Goal.has (G : Goal) (a : Tm) : Bool := G.l.swap a (.var "") != G.l || G.r.swap a (.var "") != G.r
def Known.has (f : Known) (a : Tm) : Bool := ([f.l, f.r] ++ f.cond.toList).any fun e => e.swap a (.var "") != e

/-- The theorem `T` with `e` for parameter `k`, for all values of the others. -/
def part (T : Thm) (k : Nat) (e : Tm) : W String := do
  let env := [((T.ps.getD k default).1, e)]
  let others ← (T.ps.eraseIdx k).mapM fun (x, t) => return (x, ← ty E t)
  return pis others (← says E (← T.cond.mapM (put false env)) T.ty (← put false env T.l) (← put false env T.r))

/-- From `eq : a = b` and `rest`, which is a proof for `b`, a proof for `a`. `goal` is given what
stands in the place. -/
def replace (t : Typ) (a b : Tm) (eq : String) (goal : Tm → W String) (rest : String) : W String := do
  let us ← ty E t
  let z ← newVar "z"
  let (o, n) := (← show' E none a, ← show' E none b)
  return s!"(tr {us} (\\{z}. {← goal (.var z)} : Π(_ : {us}). Type) {n} {o} {eq} {rest})"

def turned (t : Typ) (a b : Tm) (eq : String) : W String := do
  return s!"(turn {← ty E t} {← show' E none a} {← show' E none b} {eq})"

/-- Compute the goal and what is known, use what is known in both, and go on with `k`. -/
partial def simp (G : Goal) (k : Goal → W String) (fuel : Nat := 100) : W String := do
  let G ← G.set true []
  let settled := G.known.filterMap fun f => match f.cond with
    | some (.bool false) => none
    | some (.bool true) => some { f with cond := none, proof := s!"({f.proof} (refl true))" }
    | none => if f.l == f.r then none else some f
    | _ => some f
  let G := { G with known := settled }
  for f in G.known do
    if let (none, Tm.bool a, Tm.bool _) := (f.cond, f.l, f.r) then
      let p ← if a then pure f.proof else turned E f.ty f.l f.r f.proof
      return s!"(abort ({← G.says E}) (true_not_false {p}))"
  if fuel == 0 then return ← k G
  for (f, i) in G.known.zipIdx do
    if f.cond.isNone && !f.l.literal && !f.r.has f.l then
      if G.has f.l then
        let rest ← simp (G.swap f.l f.r) k (fuel - 1)
        return ← replace E f.ty f.l f.r (← turned E f.ty f.l f.r f.proof)
          (fun z => (G.swap f.l z).says E) rest
      for (g, j) in G.known.zipIdx do
        if i != j && g.has f.l then
          let p ← replace E f.ty f.r f.l f.proof (fun z => (g.swap f.l z).says E) g.proof
          return ← simp { G with known := G.known.set j { g.swap f.l f.r with proof := p } } k (fuel - 1)
  k G

/-- Cases on the truth value `e`, which is not a name. Each arm knows what `e` is. -/
def onBool (G : Goal) (e : Tm) (arm : Bool → Goal → W String) : W String := do
  let t := Typ.con "Bool" []
  let goal ← G.says E
  let h ← newVar "known"
  let one (b : Bool) : W String := do
    let p ← arm b { G with known := G.known ++ [{ ty := t, l := e, r := .bool b, proof := h }] }
    return s!"(\\{h}. {p} : {pis [(h, ← idS E t e (.bool b))] goal})"
  let z ← newVar "z"
  let e' ← show' E none e
  return s!"(boolrec (\\{z}. {pis [("_", ← idS E t e (.var z))] goal} : Π(_ : Bool). Type) {← one true} {← one false} {e'} (refl {e'}))"

/-! ## Arithmetic -/

/-- `e` as an integer for `lcoreprove`. What is not a sum or a product becomes a variable. -/
partial def number (e : Tm) : StateT (List Tm) W String := do
  match e with
  | .int n => int false n
  | .app (.lib "int_div") _ => atom e
  | .app (.lib f) as => return s!"({" ".intercalate (f :: (← as.mapM number))})"
  | e => atom e
where
  atom (e : Tm) : StateT (List Tm) W String := do
    let as ← get
    if let some i := as.findIdx? (· == e) then return s!"x{i}"
    set (as ++ [e])
    return s!"x{as.length}"

/-- `l = r` for `lcoreprove`, if it is about integers. -/
def claim (t : Typ) (l r : Tm) : StateT (List Tm) W (Option String) := do
  match t, l, r with
  | .con "Int" [], l, r => return s!"{← number l} = {← number r}"
  | _, .app (.lib f) as, .bool b => return s!"{← number (.app (.lib f) as)} = {b}"
  | _, .bool b, .app (.lib f) as => return s!"{b} = {← number (.app (.lib f) as)}"
  | _, _, _ => return none

/-- The goal by arithmetic from what is known, or else from a contradiction in what is known. -/
def linear (G : Goal) : W String := do
  let work : StateT (List Tm) W (List (String × String) × Option String) := do
    let hs ← G.known.filterMapM fun f => do
      if f.cond.isSome then return none
      return (← claim f.ty f.l f.r).map (·, f.proof)
    return (hs, ← claim G.ty G.l G.r)
  let ((hs, goal), atoms) ← work.run []
  if goal.isNone && hs.isEmpty then throw "arith does not show the goal"
  let xs := atoms.zipIdx.map fun (_, i) => s!"(x{i} : Int)"
  let ps := hs.zipIdx.map fun ((h, _), i) => s!"(h{i} : {h})"
  let text := s!"{" ".intercalate (xs ++ ps)} : {goal.getD "Empty"} by arith"
  let name ← match (← get).lemmas.lookup text with
    | some name => pure name
    | none => do
      let (st, defs) ← liftM (← get).library.get
      let name ← newGlob "arith"
      let (r, st) ← match do
          let file ← Prove.Parse.file s!"theorem {name} {text}"
          let some (_, c) := file.commands.head? | throw "no theorem"
          c.run.run st with
        | .ok r => pure r
        | .error _ => throw "arith does not show the goal"
      emit r.line
      modify fun s => { s with library := .pure (.ok (st, defs)), lemmas := (text, name) :: s.lemmas }
      pure name
  let use := joined (name :: (← atoms.mapM (show' E none)) ++ hs.map (·.2))
  if goal.isSome then return use
  return s!"(abort ({← G.says E}) {use})"

/-- `arith`: cases on the conditions, then the parts of the two sides, then `linear`. -/
partial def arith (G : Goal) (fuel : Nat := 12) : W String := simp E G fun G => do
  if G.l == G.r then return s!"(refl {← show' E none G.l})"
  let known := G.known.filterMap fun f => if f.cond.isNone then f.l.choice <|> f.r.choice else none
  let whole := if G.ty == .con "Bool" [] && !G.l.literal && !G.r.literal then some G.l else none
  if let some c := G.l.choice <|> G.r.choice <|> known.head? <|> whole then
    if fuel == 0 then throw "arith meets too many conditions"
    return ← onBool E G c fun _ G => arith G (fuel - 1)
  match G.l, G.r with
  | .con t c as, .con _ c' bs =>
    if c != c' then linear E G else
    let ts := ((← dataOf E t).cons.getD c default).2
    sides G (.con t c) ts as bs
  | .app (.fn f) as, .app (.fn g) bs =>
    try linear E G catch e =>
      if f != g || as.length != bs.length then throw e
      let ts := (← get).fns[f]!.ps.map (·.2)
      if as.length > ts.length then throw e
      sides G (.app (.fn f)) ts as bs
  | _, _ => linear E G
where
  /-- One argument after the other is made the same. -/
  sides (G : Goal) (f : List Tm → Tm) (ts : List Typ) (as bs : List Tm) : W String := do
    let rec go : Nat → List Tm → W String
      | 0, as => do return s!"(refl {← show' E none (f as)})"
      | n + 1, as => do
        let i := bs.length - (n + 1)
        let (a, b, t) := (as.getD i default, bs.getD i default, ts.getD i default)
        if a == b then return ← go n as
        let p ← arith { G with ty := t, l := a, r := b } 12
        replace E t a b (← turned E t a b p) (fun z => idS E G.ty (f (as.set i z)) (f bs)) (← go n (as.set i b))
    go bs.length as

/-! ## The steps -/

/-- Names for the fields of each constructor of `d`, with the proof for that case. -/
def caseArms (t : Typ) (d : Data) (as : List (Pat × Pf)) :
    W (List (Nat × List (String × String × Typ) × Pf)) := do
  let src : List String := match t with
    | .con c _ => ((E.datas.lookup c).getD ([], [])).2.map (·.1)
    | _ => [""]
  (src.zip d.cons).zipIdx.mapM fun ((k, _, ts), i) => do
    let some (ps, p) := as.findSome? fun
        | (.con c ps, p) => if c == k then some (ps, p) else none
        | (.tup ps, p) => some (ps, p)
        | (.wild, p) => some (ts.map fun _ => .wild, p)
        | _ => none
      | throw s!"the case {k} is missing"
    unless ps.length == ts.length do throw s!"the case {k} has the wrong number of fields"
    let xs ← (ps.zip ts).mapM fun (p, u) => do
      let x ← match p with
        | .var x => pure x
        | .wild => pure "_"
        | _ => throw "a pattern inside a pattern"
      return (x, ← newVar x, u)
    return (i, xs, p)

partial def proof (G : Goal) : Pf → W String
  | .compute _ => simp E G fun G => return s!"(refl {← show' E none G.l})"
  | .arith _ => arith E G
  | .induction .. => throw "induction must be the first step"
  | .rewrite _ back name as p => do
    -- the theorem, with its two sides for these arguments
    let me := G.self.filter (·.1.src == name)
    let some T := me.map (·.1) <|> (← get).thms.find? (·.src == name)
      | throw s!"it uses {name}, which is not here"
    unless as.length == T.ps.length do throw s!"{name} has {T.ps.length} parameters"
    let as ← (as.zip T.ps).mapM fun (a, _, t) => term E ds G.scope t a
    let env := (T.ps.map (·.1)).zip as
    let strs ← as.mapM (show' E none)
    let use ← match me with
      | none => pure (joined (T.name :: strs))
      | some (_, k, ih) => do
        let some h := as[k]?.bind fun a => ih.lookup a | throw s!"{name} is used for something that is not a part"
        pure (joined (h :: strs.eraseIdx k))
    let (l, r) := (← put false env T.l, ← put false env T.r)
    let (old, new) := if back then (r, l) else (l, r)
    if let some c := T.cond then
      let c ← put false env c
      let eq ← if back then do
          let h ← newVar "known"
          let is ← isTrue E c
          pure s!"(\\{h}. {← turned E T.ty l r s!"({use} {h})"} : {pis [(h, is)] (← idS E T.ty r l)})"
        else pure use
      return ← simp E { G with known := G.known ++ [⟨some c, T.ty, old, new, eq⟩] } (proof · p)
    let eq ← if back then turned E T.ty l r use else pure use
    let old' ← if G.has old then pure old else try put true [] old catch _ => pure old
    if G.has old' then
      let there ← if back then pure use else turned E T.ty l r use
      return ← replace E T.ty old' new there (fun z => (G.swap old' z).says E) (← proof (G.swap old' new) p)
    -- it may be of use later, or for something else that is known
    simp E { G with known := G.known ++ [⟨none, T.ty, old, new, eq⟩] } (proof · p)
  | .cases _ e as => do
    let t ← Lcore.known (typeOf E G.scope.types e)
    let e ← term E ds G.scope t e
    let arm (b : Bool) (G : Goal) : W String := do
      let some (_, p) := as.find? (·.1 == .bool b) | throw s!"the case {b} is missing"
      simp E G (proof · p)
    let bool := t == .con "Bool" []
    let .var x := e
      | if bool then return ← onBool E G e arm else throw "cases on something that is not a name"
    -- what is known about `x` is needed in each case about that case
    let ihs : List (Thm × Nat × Tm × String) := match G.self with
      | some (T, k, ih) => (ih.filter (·.1.has e)).map fun h => (T, k, h)
      | none => []
    let (about, rest) := G.known.partition fun f => ([f.l, f.r] ++ f.cond.toList).any (·.has e)
    let about : List (String × Known) ← about.mapM fun f => do
      return (f.proof, { f with proof := ← newVar "known" })
    let known : List Known := rest ++ about.map (·.2)
    let G := { G with known }
    let hs : List String := ihs.map (·.2.2.2) ++ about.map (·.2.proof)
    let goal (c : Tm) : W String := do
      let env := [(x, c)]
      let a ← ihs.mapM fun (T, k, a, h) => return (h, ← part E T k (← put false env a))
      let b ← about.mapM fun (_, f) => return (f.proof, ← (← f.map (put false env)).says E)
      return pis (a ++ b) (← idS E G.ty (← put false env G.l) (← put false env G.r))
    let args := " ".intercalate (x :: (ihs.map (·.2.2.2) ++ about.map (·.1)))
    if bool then
      let one (b : Bool) : W String := do
        return s!"({lams hs (← arm b (← G.set false [(x, .bool b)]))} : {← goal (.bool b)})"
      return s!"(boolrec (\\{x}. {← goal e} : Π(_ : Bool). Type) {← one true} {← one false} {args})"
    let d ← dataOf E t
    let arms ← (← caseArms E t d as).mapM fun (i, xs, p) => do
      let c := Tm.con t i (xs.map fun (_, y, _) => Tm.var y)
      let H ← G.set false [(x, c)]
      let H := { H with scope := (xs.map fun ((x, y, u) : String × String × Typ) => (x, Tm.var y, u)).reverse ++ H.scope }
      let ps ← xs.mapM fun (_, y, u) => do
        let here := (y, ← ty E u)
        if u == t then return [here, ("_", ← goal (.var y))]
        else return [here]
      let ps := ps.flatten
      return s!"({lams (ps.map (·.1) ++ hs) (← simp E H (proof · p))} : {pis ps (← goal c)})"
    return s!"(indrec {d.name} (\\{x}. {← goal e} : Π(_ : {d.name}). Type) {" ".intercalate arms} {args})"

def theorem' (T : ThmD) : W Unit := do
  if (← get).thms.any (·.src == T.name) then throw "there is already a theorem with that name"
  let ps ← T.ps.mapM fun (x, t) => do
    let some t := t | throw s!"the parameter {x} has no type"
    if t.hasVar then throw s!"the type of {x} has a type variable"
    return (x, ← newVar x, ← liftM (plainT E t))
  let scope : Scope := (ps.map fun (x, y, t) => (x, .var y, t)).reverse
  let t ← known (match typeOf E scope.types T.l, typeOf E scope.types T.r with
    | some a, some b => a.meet b
    | a, b => a <|> b)
  let l ← put false [] (← term E ds scope t T.l)
  let r ← put false [] (← term E ds scope t T.r)
  let cond ← T.cond.mapM fun c => do put false [] (← term E ds scope (.con "Bool" []) c)
  let ps := ps.map (·.2)
  let name ← newGlob T.name
  let me : Thm := ⟨T.name, name, ps, cond, t, l, r⟩
  let qs ← ps.mapM fun (x, t) => return (x, ← ty E t)
  let xs := ps.map (·.1)
  let says ← says E cond t l r
  let h ← newVar "known"
  let hs := if cond.isSome then [h] else []
  let known := cond.toList.map fun c => { ty := .con "Bool" [], l := c, r := .bool true, proof := h }
  let G : Goal := { scope, ty := t, l, r, known }
  let body ← match T.pf with
    | .induction _ x as => do
      let some k := T.ps.findIdx? (·.1 == x) | throw s!"{x} is not a parameter"
      let (y, u) := ps.getD k default
      let others := qs.eraseIdx k
      let d ← dataOf E u
      let arms ← (← caseArms E u d as).mapM fun (i, zs, p) => do
        let mut fs := []
        let mut ih := []
        for (_, z, v) in zs do
          fs := (z, ← ty E v) :: fs
          if v == u then
            let h ← newVar s!"{z}_ih"
            fs := (h, ← part E me k (.var z)) :: fs
            ih := (Tm.var z, h) :: ih
        let H ← G.set false [(y, .con u i (zs.map fun (_, z, _) => Tm.var z))]
        let H := { H with
          self := some (me, k, ih)
          scope := (zs.map fun ((x, y, u) : String × String × Typ) => (x, Tm.var y, u)).reverse ++ H.scope }
        let concl ← part E me k (.con u i (zs.map fun (_, z, _) => Tm.var z))
        let b ← simp E H (proof E ds · p)
        return s!"({lams (fs.reverse.map (·.1) ++ others.map (·.1) ++ hs) b} : {pis fs.reverse concl})"
      pure s!"indrec {d.name} (\\{y}. {pis others says} : Π(_ : {d.name}). Type) {" ".intercalate arms} {" ".intercalate (y :: others.map (·.1) ++ hs)}"
    | p => proof E ds G p
  emit s!":let {name} = ({lams (xs ++ hs) body} : {pis qs says})"
  modify fun s => { s with thms := me :: s.thms }

end

def prelude : List String := [
  "-- Int: inl n is n, and inr n is -(n+1)",
  ":let Int = (Sum Nat Nat : Type)",
  "-- rewriting: from x = y and P x follows P y",
  ":let turn = (\\A x y p. J A x (\\w _. Id A w x : Π(w : A). Π(_ : Id A x w). Type) (refl x) y p : Π(A : Type). Π(x : A). Π(y : A). Π(_ : Id A x y). Id A y x)",
  ":let tr = (\\A P x y p u. J A x (\\w _. P w : Π(w : A). Π(_ : Id A x w). Type) u y p : Π(A : Type). Π(P : Π(_ : A). Type). Π(x : A). Π(y : A). Π(_ : Id A x y). Π(_ : P x). P y)"]

/-- The file for lcore, one definition on each line, and what the names in it stand for. -/
def write (E : Env) (ds : List Decl) (ts : List ThmD) : Except String (List String × St) := do
  let cs ← Prove.commandsFor "int"
  let names := cs.flatMap (·.introduces)
  let library := Thunk.mk fun _ => Prove.runAll cs
  let mut st : St := { taken := reserved ++ names, library }
  let mut out := []
  for T in ts do
    match (ownVars (theorem' E ds T)).run { st with out := #[] } with
    | .ok (_, s) =>
      out := out ++ ["", s!"-- theorem {T.name}"] ++ s.out.toList
      st := s
    | .error e => out := out ++ ["", s!"-- theorem {T.name}: left out: {e}"]
  -- Whoever asks about text asks about all of it.
  if st.datas.any (·.ty == text) then
    let (_, s) ← (["+", "==", "string_length"].forM fun o => discard (onText E o)).run { st with out := #[] }
    unless s.out.isEmpty do out := out ++ ["", "-- the rest of text"] ++ s.out.toList
    st := s
  let used : Std.HashSet String := .ofList ((out.filter (!·.startsWith "--")).flatMap words)
  let lines ← if names.any fun x => x != "Int" && used.contains x then
      let (_, defs) ← st.library.get
      pure (["", "-- from the library of lcoreprove"] ++
        needed (defs.filter (·.1 != ["Int"])) (out.filter (!·.startsWith "--")))
    else pure []
  return (prelude ++ lines ++ out, st)

def file (E : Env) (ds : List Decl) (ts : List ThmD) : Except String (List String) :=
  (write E ds ts).map (·.1)

end LarkCheck.Lcore
