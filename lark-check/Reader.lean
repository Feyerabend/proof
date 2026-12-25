/-!
# A reader for Lark

Text → tokens → trees. The grammar is the one in `comp/dev/08/src/parser.py`, written as rules in
`Grammar.lean`. `GrammarProof.lean` proves that what is read is what the rules allow. That the
rules are those of Lark is not proved; `run.sh` compares the verdicts on whole files with Lark's.
-/

namespace LarkCheck

/-! ## Trees -/

inductive Bin
  | add | sub | mul | div | eq | ne | lt | le | gt | ge | and | or
  deriving DecidableEq, Repr, Inhabited

def Bin.str : Bin → String
  | add => "+" | sub => "-" | mul => "*" | div => "/" | eq => "==" | ne => "!="
  | lt => "<" | le => "<=" | gt => ">" | ge => ">=" | and => "and" | or => "or"

inductive Pat
  | wild
  | var (x : String)
  | int (n : Int)
  | bool (b : Bool)
  | flt (s : String)
  | str (s : String)
  | unit
  | con (c : String) (ps : List Pat)
  | tup (ps : List Pat)
  deriving Repr, Inhabited, BEq

mutual
inductive Ex
  | int (n : Int)
  | flt (s : String)
  | str (s : String)
  | bool (b : Bool)
  | unit
  | var (x : String)
  | con (c : String)
  | app (f : Ex) (as : List Ex)
  | letE (x : String) (t : Option Typ) (e b : Ex)
  | ite (c a b : Ex)
  | matchE (e : Ex) (arms : List (Pat × Ex))
  | lam (ps : List (String × Option Typ)) (b : Ex)
  | bin (o : Bin) (a b : Ex)
  | neg (e : Ex)
  | not (e : Ex)
  | tup (es : List Ex)
/-- `var` is a type variable, or `_` for an unknown type. -/
inductive Typ
  | con (c : String) (as : List Typ)
  | var (x : String)
  | unit
  | tup (ts : List Typ)
  | fn (a b : Typ)
  | refine (v : String) (t : Typ) (p : Ex)
end

instance : Inhabited Ex := ⟨.unit⟩
instance : Inhabited Typ := ⟨.unit⟩

inductive Decl
  | fn (name : String) (bounds : Bool) (ps : List (String × Option Typ)) (ret : Option Typ)
      (body : Ex)
  | letD (name : String) (t : Option Typ) (e : Ex)
  | alias (name : String) (ps : List String) (t : Typ)
  | data (name : String) (ps : List String) (cs : List (String × List Typ))
  | measure (name : String) (ps : List (String × Option Typ)) (ret : Typ) (body : Ex)
  /-- Something that is read but not translated: `import`, `trait`, `impl`. The list is the
  names it introduces. -/
  | other (what : String) (names : List String)
  deriving Inhabited

/-! ## Tokens -/

inductive Tok
  | int (n : Nat)
  | flt (s : String)
  | str (s : String)
  | name (s : String)
  | upper (s : String)
  /-- Keywords and punctuation. -/
  | sym (s : String)
  | eof
  deriving DecidableEq, Repr, Inhabited

def Tok.show : Tok → String
  | int n => toString n
  | flt s | name s | upper s | sym s => s
  | str s => s!"\"{s}\""
  | eof => "the end of the file"

def keywords : List String :=
  ["and", "else", "end", "export", "exposing", "false", "fn", "for", "if", "impl", "import",
   "in", "let", "match", "module", "not", "of", "or", "then", "trait", "true", "type", "with"]

abbrev Err := Except String

def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def lower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def upperC (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
def wordC (c : Char) : Bool := digit c || lower c || upperC c || c == '_'

/-- Skip a comment. `d` is how many are open. -/
def comment : Nat → Nat → List Char → Err (Nat × List Char)
  | l, 0,     cs => .ok (l, cs)
  | l, d + 1, '*' :: ')' :: cs => comment l d cs
  | l, d + 1, '(' :: '*' :: cs => comment l (d + 2) cs
  | l, d + 1, '\n' :: cs => comment (l + 1) (d + 1) cs
  | l, d + 1, _ :: cs => comment l (d + 1) cs
  | l, _ + 1, [] => .error s!"line {l}: the comment is not closed"

/-- The rest of a string. Also gives the number of the line where it ends. -/
def string (l : Nat) : List Char → List Char → Err (String × Nat × List Char)
  | acc, '"' :: cs => .ok (String.ofList acc.reverse, l, cs)
  | acc, '\\' :: c :: cs =>
    let c := match c with | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | c => c
    string l (c :: acc) cs
  | _, [] => .error s!"line {l}: the string is not closed"
  | acc, c :: cs => string (if c == '\n' then l + 1 else l) (c :: acc) cs

/-- The number that the digits stand for. -/
def number (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- An exponent such as `e-7`, if there is one, and what follows. -/
def expo : List Char → Err (List Char × List Char)
  | [] => .ok ([], [])
  | e :: cs =>
    if e == 'e' || e == 'E' then
      let (s, cs') := match cs with
        | '+' :: cs => (['+'], cs)
        | '-' :: cs => (['-'], cs)
        | cs => ([], cs)
      let (d, cs') := cs'.span digit
      if d.isEmpty then .ok ([], e :: cs) else .ok (e :: s ++ d, cs')
    else .ok ([], e :: cs)

def two : List String := ["==", "!=", "<=", ">=", "->", "=>"]
def one : String := "+-*/<>=|:,()[]{}"

/-- One step: the token at the beginning, if it is not a blank or a comment, the line after it and
the rest. With `thms`, `(*|` and `|*)` are tokens. Otherwise they begin and end a comment. -/
def token (thms : Bool) (l : Nat) : List Char → Err (Option Tok × Nat × List Char)
  | [] => .ok (none, l, [])
  | '\n' :: cs => .ok (none, l + 1, cs)
  | ' ' :: cs | '\t' :: cs | '\r' :: cs => .ok (none, l, cs)
  | '(' :: '*' :: '|' :: cs =>
    if thms then .ok (some (.sym "(*|"), l, cs) else return (none, ← comment l 1 cs)
  | '(' :: '*' :: cs => return (none, ← comment l 1 cs)
  | '(' :: ')' :: cs => .ok (some (.sym "()"), l, cs)
  | '"' :: cs => do let (s, l, cs) ← string l [] cs; return (some (.str s), l, cs)
  | c :: rest =>
    if digit c then
      let (n, cs') := (c :: rest).span digit
      match cs' with
      | '.' :: d :: cs'' =>
        if digit d then do
          let (m, cs'') := (d :: cs'').span digit
          let (e, cs'') ← expo cs''
          return (some (.flt (String.ofList (n ++ '.' :: m ++ e))), l, cs'')
        else return (some (.int (number n)), l, cs')
      | _ => do
        let (e, cs'') ← expo cs'
        if e.isEmpty then return (some (.int (number n)), l, cs')
        else return (some (.flt (String.ofList (n ++ e))), l, cs'')
    else if lower c || upperC c then
      let (w, cs) := (c :: rest).span wordC
      let w := String.ofList w
      .ok (some (if keywords.contains w then .sym w else if lower c then .name w else .upper w), l, cs)
    else if c == '_' then
      if rest.head?.any wordC then .error s!"line {l}: a name may not begin with _"
      else .ok (some (.sym "_"), l, rest)
    else if thms && (c :: rest).take 3 == ['|', '*', ')'] then .ok (some (.sym "|*)"), l, rest.drop 2)
    else
      let w := String.ofList ((c :: rest).take 2)
      if two.contains w then .ok (some (.sym w), l, rest.drop 1)
      else if one.contains c then .ok (some (.sym c.toString), l, rest)
      else .error s!"line {l}: unexpected character {c}"

abbrev Toks := List (Tok × Nat)

/-- The tokens, each with the line it stands on. `n` limits the number of steps; the number of
characters is enough, since every step takes at least one. -/
def lex (thms : Bool) : Nat → Nat → List Char → Array (Tok × Nat) → Err Toks
  | _, l, [], acc => .ok (acc.push (.eof, l)).toList
  | 0, l, _ :: _, _ => .error s!"line {l}: the text is too long"
  | n + 1, l, c :: cs, acc => do
    let (t, l', cs) ← token thms l (c :: cs)
    lex thms n l' cs (match t with | some t => acc.push (t, l) | none => acc)

/-! ## Grammar

The functions follow the rules in `Grammar.lean`, where it is proved that they read what the
rules allow. The number in a function limits how deep it goes. The number of tokens is enough. -/

abbrev Ps := StateT Toks Err

def line : Ps Nat := fun s => .ok ((s.head?.map (·.2)).getD 0, s)
def pop : Ps Tok
  | [] => .error "the text has no end"
  | (t, _) :: s => .ok (t, s)
def bad (l : Nat) (what : String) (t : Tok) : Ps α :=
  fun _ => .error s!"line {l}: expected {what}, found {t.show}"
def deep : Ps α := do let l ← line; fun _ => .error s!"line {l}: the text is too deep"

def tryT (t : Tok) : Ps Bool
  | (u, l) :: s => if u == t then .ok (true, s) else .ok (false, (u, l) :: s)
  | [] => .ok (false, [])
def tryS (s : String) : Ps Bool := tryT (.sym s)
def want (s : String) : Ps Unit := do
  let l ← line
  let t ← pop
  if t == .sym s then return () else bad l s t
def name : Ps String := do
  let l ← line
  match ← pop with
  | .name s => return s
  | t => bad l "a name" t
def upper : Ps String := do
  let l ← line
  match ← pop with
  | .upper s => return s
  | t => bad l "a capitalised name" t

/-- One or more, with commas between. -/
def sep (p : Ps α) : Nat → Ps (List α)
  | 0 => deep
  | n + 1 => do
    let x ← p
    if ← tryS "," then return x :: (← sep p n) else return [x]

/-- As many as there are, when each begins with `t`. -/
def many (t : Tok) (p : Ps α) : Nat → Ps (List α)
  | 0 => deep
  | n + 1 => do
    if ← tryT t then
      let x ← p
      return x :: (← many t p n)
    else return []

/-- The operator that comes next, if it is one of these. -/
def oper1 (ops : List (String × Bin)) : Ps (Option Bin)
  | (.sym s, l) :: ts => match ops.lookup s with
    | some o => .ok (some o, ts)
    | none => .ok (none, (.sym s, l) :: ts)
  | ts => .ok (none, ts)

def leftGo (sub : Ps Ex) (ops : List (String × Bin)) : Nat → Ex → Ps Ex
  | 0, _ => deep
  | n + 1, a => do
    match ← oper1 ops with
    | some o => let b ← sub; leftGo sub ops n (.bin o a b)
    | none => return a

/-- Operators that group to the left. -/
def left (sub : Ps Ex) (ops : List (String × Bin)) (n : Nat) : Ps Ex := do
  let a ← sub
  leftGo sub ops n a

/-- What stands in brackets: one is itself, several are a tuple. -/
def group (tup : List α → α) : List α → α
  | [x] => x
  | xs => tup xs

def pattern : Nat → Ps Pat
  | 0 => deep
  | n + 1 => do
    let l ← line
    match ← pop with
    | .sym "-" =>
      let l ← line
      match ← pop with
      | .int n => return .int (-n)
      | .flt s => return .flt ("-" ++ s)
      | t => bad l "a number" t
    | .sym "_" => return .wild
    | .name x => return .var x
    | .int n => return .int n
    | .flt s => return .flt s
    | .str s => return .str s
    | .sym "true" => return .bool true
    | .sym "false" => return .bool false
    | .sym "()" => return .unit
    | .upper c =>
      if ← tryS "(" then
        let ps ← sep (pattern n) (n + 1)
        want ")"
        return .con c ps
      else return .con c []
    | .sym "(" =>
      let ps ← sep (pattern n) (n + 1)
      want ")"
      return group .tup ps
    | t => bad l "a pattern" t

section
variable (E : Ps Ex) (T : Ps Typ) (n : Nat)

/-- What is between the brackets of a call, after `(`. -/
def argsR : Ps (List Ex) := do
  if ← tryS ")" then return []
  let as ← sep E n
  want ")"
  return as

def atom : Ps Ex := do
  let l ← line
  match ← pop with
  | .int n => return .int n
  | .flt s => return .flt s
  | .str s => return .str s
  | .sym "true" => return .bool true
  | .sym "false" => return .bool false
  | .sym "()" => return .unit
  | .name x => return .var x
  | .upper c => return .con c
  | .sym "(" =>
    let es ← sep E n
    want ")"
    return group .tup es
  | t => bad l "an expression" t

def calls : Nat → Ex → Ps Ex
  | 0, _ => deep
  | m + 1, f => do
    if ← tryS "()" then calls m (.app f [])
    else if ← tryS "(" then
      let as ← argsR E n
      calls m (.app f as)
    else return f

def unary : Nat → Ps Ex
  | 0 => deep
  | m + 1 => do
    if ← tryS "-" then return .neg (← unary m)
    else if ← tryS "not" then return .not (← unary m)
    else
      let a ← atom E n
      calls E n n a

def orOps : List (String × Bin) := [("or", .or)]
def andOps : List (String × Bin) := [("and", .and)]
def cmpOps : List (String × Bin) :=
  [("==", .eq), ("!=", .ne), ("<", .lt), ("<=", .le), (">", .gt), (">=", .ge)]
def addOps : List (String × Bin) := [("+", .add), ("-", .sub)]
def mulOps : List (String × Bin) := [("*", .mul), ("/", .div)]

def orE : Ps Ex :=
  left (left (left (left (left (unary E n n) mulOps n) addOps n) cmpOps n) andOps n) orOps n

/-- A type after a colon, if there is one. -/
def optTyp : Ps (Option Typ) := do
  if ← tryS ":" then return some (← T) else return none

def param : Ps (String × Option Typ) := do
  if ← tryS "_" then return ("_", none)
  let x ← name
  return (x, ← optTyp T)

def params : Ps (List (String × Option Typ)) := do
  if ← tryS "()" then return []
  want "("
  if ← tryS ")" then return []
  let ps ← sep (param T) n
  want ")"
  return ps

def arm : Ps (Pat × Ex) := do
  let p ← pattern n
  want "=>"
  return (p, ← E)

def atomT : Ps Typ := do
  let l ← line
  match ← pop with
  | .sym "{" =>
    let v ← name
    want ":"
    let t ← T
    want "|"
    let p ← E
    want "}"
    return .refine v t p
  | .sym "()" => return .unit
  | .name x => return .var x
  | .upper c =>
    if ← tryS "(" then
      let ts ← sep T n
      want ")"
      return .con c ts
    else return .con c []
  | .sym "(" =>
    let ts ← sep T n
    want ")"
    return group .tup ts
  | t => bad l "a type" t
end

mutual
def expr : Nat → Ps Ex
  | 0 => deep
  | n + 1 => do
    if ← tryS "let" then
      let x ← name
      let t ← optTyp (typ n)
      want "="
      let e ← expr n
      want "in"
      return .letE x t e (← expr n)
    else if ← tryS "if" then
      let c ← expr n
      want "then"
      let a ← expr n
      want "else"
      return .ite c a (← expr n)
    else if ← tryS "match" then
      let e ← expr n
      want "with"
      let arms ← many (.sym "|") (arm (expr n) (n + 1)) (n + 1)
      want "end"
      return .matchE e arms
    else if ← tryS "fn" then
      let ps ← params (typ n) (n + 1)
      want "=>"
      return .lam ps (← expr n)
    else orE (expr n) (n + 1)

def typ : Nat → Ps Typ
  | 0 => deep
  | n + 1 => do
    let a ← atomT (expr n) (typ n) (n + 1)
    if ← tryS "->" then return .fn a (← typ n) else return a
end

/-- As many names as there are. -/
def namesR : Nat → Ps (List String)
  | 0 => deep
  | n + 1 => fun
    | (.name x, _) :: s => (do return x :: (← namesR n)) s
    | s => .ok ([], s)

/-- A bound such as `Show a`. -/
def boundR : Ps Unit := do
  let _ ← upper
  let _ ← name

def constr (T : Ps Typ) (n : Nat) : Ps (String × List Typ) := do
  let k ← upper
  if ← tryS "of" then return (k, ← sep T n) else return (k, [])

def exposed : Ps String := do
  let l ← line
  match ← pop with
  | .upper c => return c
  | .name x => return x
  | t => bad l "a name" t

/-- The types in `impl C t … for`. -/
def heads (A : Ps Typ) : Nat → Ps Unit
  | 0 => deep
  | n + 1 => do
    if ← tryS "for" then return ()
    let _ ← A
    heads A n

def method (T : Ps Typ) : Ps String := do
  let f ← name
  want ":"
  let _ ← T
  return f

def methodI (E : Ps Ex) (T : Ps Typ) (n : Nat) : Ps String := do
  let f ← name
  let _ ← params T n
  want "="
  let _ ← E
  return f

def bounds (n : Nat) : Ps Bool := do
  if ← tryS "[" then
    let _ ← sep boundR n
    want "]"
    return true
  else return false

def body (n : Nat) : Ps Decl := do
  let l ← line
  match ← pop with
  | .sym "fn" =>
    let f ← name
    let b ← bounds n
    let ps ← params (typ n) n
    let r ← optTyp (typ n)
    want "="
    return .fn f b ps r (← expr n)
  | .sym "let" =>
    let x ← name
    let t ← optTyp (typ n)
    want "="
    return .letD x t (← expr n)
  | .sym "type" =>
    let c ← upper
    let ps ← namesR n
    want "="
    let cs ← many (.sym "|") (constr (typ n) n) n
    if cs.isEmpty then return .alias c ps (← typ n)
    else return .data c ps cs
  | .sym "import" =>
    let c ← upper
    if ← tryS "exposing" then
      want "("
      let ns ← sep exposed n
      want ")"
      return .other s!"import {c}" ns
    else return .other s!"import {c}" []
  | .sym "trait" =>
    let c ← upper
    let _ ← namesR n
    want "="
    want "{"
    let ns ← many (.sym "fn") (method (typ n)) n
    want "}"
    return .other s!"trait {c}" ns
  | .sym "impl" =>
    let c ← upper
    heads (atomT (expr n) (typ n) n) n
    let _ ← atomT (expr n) (typ n) n
    want "="
    want "{"
    let ns ← many (.sym "fn") (methodI (expr n) (typ n) n) n
    want "}"
    return .other s!"impl {c}" ns
  | .name "measure" =>
    let m ← name
    let ps ← params (typ n) n
    want ":"
    let t ← typ n
    want "="
    return .measure m ps t (← expr n)
  | t => bad l "a declaration" t

def decl (n : Nat) : Ps Decl := do
  let _ ← tryS "export"
  body n

/-- Is this the end of the text? -/
def atEnd : Ps Bool := fun s => .ok (s matches [(.eof, _)], s)

/-- The first line of a file, which may name the module. -/
def header : Ps Unit := do
  if ← tryS "module" then
    let _ ← upper

def decls (n : Nat) : Nat → Ps (List Decl)
  | 0 => deep
  | m + 1 => do
    if ← atEnd then return []
    let d ← decl n
    return d :: (← decls n m)

def program (n : Nat) : Ps (List Decl) := do
  header
  decls n n

def tokens (thms : Bool) (s : String) : Err Toks :=
  let cs := s.toList
  lex thms cs.length 1 cs #[]

def parse (s : String) : Err (List Decl) := do
  let ts ← tokens false s
  let (ds, _) ← program ts.length ts
  return ds

/-! ## Theorems

They are written between `(*|` and `|*)`, which is a comment to Lark itself. -/

/-- The steps of a proof, each with its line. -/
inductive Pf
  | compute (l : Nat)
  | arith (l : Nat)
  | rewrite (l : Nat) (back : Bool) (thm : String) (as : List Ex) (p : Pf)
  | cases (l : Nat) (e : Ex) (arms : List (Pat × Pf))
  | induction (l : Nat) (x : String) (arms : List (Pat × Pf))
  deriving Inhabited

structure ThmD where
  name : String
  line : Nat
  ps   : List (String × Option Typ)
  /-- The condition in front. -/
  cond : Option Ex
  l    : Ex
  r    : Ex
  pf   : Pf
  deriving Inhabited

def tryN (s : String) : Ps Bool := tryT (.name s)
def wantN (s : String) : Ps Unit := do
  let l ← line
  let t ← pop
  if t == .name s then return () else bad l s t

def armPf (P : Ps Pf) (n : Nat) : Ps (Pat × Pf) := do
  let p ← pattern n
  want "=>"
  return (p, ← P)

def armsPf (P : Ps Pf) (n : Nat) : Ps (List (Pat × Pf)) := do
  want "with"
  let as ← many (.sym "|") (armPf P n) n
  want "end"
  return as

def proof : Nat → Ps Pf
  | 0 => deep
  | n + 1 => do
    let l ← line
    if ← tryN "compute" then
      if ← tryS "," then proof n else return .compute l
    else if ← tryN "arith" then return .arith l
    else if ← tryN "rewrite" then
      let back ← tryS "<"
      if back then want "-"
      let t ← name
      let as ← if ← tryS "(" then do let as ← sep (expr n) n; want ")"; pure as else do
        let _ ← tryS "()"; pure []
      let last ← line
      return .rewrite l back t as (← if ← tryS "," then proof n else pure (.compute last))
    else if ← tryN "cases" then
      let e ← expr n
      return .cases l e (← armsPf (proof n) n)
    else if ← tryN "induction" then
      let x ← name
      return .induction l x (← armsPf (proof n) n)
    else bad l "compute, arith, rewrite, cases or induction" (← pop)

/-- The left side, with the condition in front of it. -/
def side (n : Nat) : Ps (Option Ex × Ex) := do
  if ← tryS "if" then
    let c ← expr n
    want "then"
    let a ← expr n
    if ← tryS "else" then return (none, .ite c a (← expr n)) else return (some c, a)
  else return (none, ← expr n)

def thm (n : Nat) : Ps ThmD := do
  let line ← line
  wantN "theorem"
  let name ← name
  let ps ← params (typ n) n
  want ":"
  let (cond, l) ← side n
  want "="
  let r ← expr n
  wantN "by"
  return { name, line, ps, cond, l, r, pf := ← proof n }

/-- The theorems up to `|*)`. -/
def thms (n : Nat) : Nat → Ps (List ThmD)
  | 0 => deep
  | m + 1 => do
    if ← tryS "|*)" then return []
    let t ← thm n
    return t :: (← thms n m)

def withThms (n : Nat) : Nat → Ps (List Decl × List ThmD)
  | 0 => deep
  | m + 1 => do
    if ← atEnd then return ([], [])
    if ← tryS "(*|" then
      let ts ← thms n n
      let (ds, us) ← withThms n m
      return (ds, ts ++ us)
    let d ← decl n
    let (ds, ts) ← withThms n m
    return (d :: ds, ts)

def programT (n : Nat) : Ps (List Decl × List ThmD) := do
  header
  withThms n n

/-- The declarations and the theorems. -/
def parseThms (s : String) : Err (List Decl × List ThmD) := do
  let ts ← tokens true s
  let (r, _) ← programT ts.length ts
  return r

/-! ## Printing, for comparison with Lark's own reader -/

def paren (h : String) (xs : List String) : String := "(" ++ " ".intercalate (h :: xs) ++ ")"

partial def Pat.dump : Pat → String
  | .wild => "_"
  | .var x => x
  | .int n => toString n
  | .bool b => if b then "True" else "False"
  | .flt _ => "flt"
  | .str s => paren "str" [s]
  | .unit => "()"
  | .con c ps => paren c (ps.map dump)
  | .tup ps => paren "tup" (ps.map dump)

mutual
partial def Ex.dump : Ex → String
  | .int n => toString n
  | .flt _ => "flt"
  | .str s => paren "str" [s]
  | .bool b => if b then "True" else "False"
  | .unit => "()"
  | .var x => x
  | .con c => c
  | .app f as => paren "app" (f.dump :: as.map Ex.dump)
  | .letE x t e b => paren "let" [x, optT t, e.dump, b.dump]
  | .ite c a b => paren "if" [c.dump, a.dump, b.dump]
  | .matchE e arms => paren "match" (e.dump :: arms.flatMap fun (p, b) => [p.dump, b.dump])
  | .lam ps b => paren "fn" (ps.map dumpP ++ [b.dump])
  | .bin o a b => paren o.str [a.dump, b.dump]
  | .neg e => paren "neg" [e.dump]
  | .not e => paren "not" [e.dump]
  | .tup es => paren "tup" (es.map Ex.dump)
partial def optT : Option Typ → String
  | none => "?"
  | some t => t.dump
partial def dumpP : String × Option Typ → String
  | (x, t) => x ++ ":" ++ optT t
partial def Typ.dump : Typ → String
  | .con c as => if as.isEmpty then c else paren c (as.map Typ.dump)
  | .var x => x
  | .unit => "()"
  | .tup ts => paren "tup" (ts.map Typ.dump)
  | .fn a b => paren "->" [a.dump, b.dump]
  | .refine v t p => paren "refine" [v, t.dump, p.dump]
end

def Decl.dump : Decl → String
  | .fn f _ ps r b => paren "fn" (f :: ps.map dumpP ++ [optT r, b.dump])
  | .letD x t e => paren "let" [x, optT t, e.dump]
  | .alias c ps t => paren "alias" (c :: ps ++ [t.dump])
  | .data c ps cs => paren "data" (c :: ps ++ cs.map fun (k, ts) => paren k (ts.map Typ.dump))
  | .measure .. | .other .. => ""

end LarkCheck
