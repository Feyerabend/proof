import Lcore.Check.Data

/-! The reader for `lcorecheck`: from text to `Src`. The syntax is that of lcore, with one command
per line; a line that begins with a space continues the command above it. The reader is tested, not
proved. -/

namespace Proof.Lcore

/-- What a name stands for: a definition, or the reason that there is none. -/
inductive Entry
  | accepted (d : Def)
  | family (F : Data.Family)
  | rejected
  | outside (word : String)

namespace Reader

export Data (Fault Fault.bad Fault.outside)
open Data (Fault)

inductive Tok
  | word (s : String)
  | sym (c : Char)
  deriving BEq, Inhabited

def isStart (c : Char) : Bool := c.isAlpha && c.toNat < 128 || c == '_'
def isWord (c : Char) : Bool := isStart c || c.isDigit || c == '\''

partial def tokens : List Char → Except Fault (List Tok)
  | [] => .ok []
  | '-' :: '>' :: cs => (.sym '→' :: ·) <$> tokens cs
  | c :: cs =>
    if c.isWhitespace then tokens cs
    else if isStart c then
      let (w, rest) := (c :: cs).span isWord
      (.word (String.ofList w) :: ·) <$> tokens rest
    else if "()\\.:,→;".contains c then (.sym c :: ·) <$> tokens cs
    else if c == 'λ' then (.sym '\\' :: ·) <$> tokens cs
    else if c == 'Π' || c == 'Σ' then (.word (String.singleton c) :: ·) <$> tokens cs
    else .error (.bad s!"unexpected character '{c}'")

abbrev P := StateT (List Tok) (Except Fault)

def fail (s : String) : P α := throw (.bad s)
instance : Inhabited (P α) := ⟨fail ""⟩
def peek : P (Option Tok) := return (← get).head?
def skip : P Unit := modify (·.drop 1)

def expect (c : Char) : P Unit := do
  if (← peek) == some (.sym c) then skip else fail s!"expected '{c}'"

/-- Words of lcore that this checker does not know. -/
def foreign : List String :=
  ["ua", "uabeta", "S1", "base", "loop", "S1rec", "S1ind", "S1indloop", "S1recloop", "fix",
   "weaken"]

/-- Constants that may stand alone. Applied to all their arguments they are read directly. -/
def bare : String → Option (Nat × Src)
  | "trunc" => some (1, .ann (.lam (.trunc (.var 0))) (.bind .pi (.U 0) (.U 0)))
  | "trint" => some (2, .ann (.lam (.lam (.tr (.var 1) (.var 0))))
      (.bind .pi (.U 0) (.bind .pi (.var 0) (.trunc (.var 1)))))
  | "squash" => some (3, .ann (.lam (.lam (.lam (.squash (.var 2) (.var 1) (.var 0)))))
      (.bind .pi (.U 0) (.bind .pi (.trunc (.var 0)) (.bind .pi (.trunc (.var 1))
        (.id (.trunc (.var 2)) (.var 1) (.var 0))))))
  | "funext" => some (5, .ann
      (.lam (.lam (.lam (.lam (.lam (.funext (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))
      (.bind .pi (.U 0) (.bind .pi (.bind .pi (.var 0) (.U 0))
        (.bind .pi (.bind .pi (.var 1) (.app (.var 1) (.var 0)))
          (.bind .pi (.bind .pi (.var 2) (.app (.var 2) (.var 0)))
            (.bind .pi (.bind .pi (.var 3)
                (.id (.app (.var 3) (.var 0)) (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))
              (.id (.bind .pi (.var 4) (.app (.var 4) (.var 0))) (.var 2) (.var 1))))))))
  | _ => none

def whole : List Src → Option Src
  | [A] => some (.trunc A)
  | [A, a] => some (.tr A a)
  | [A, x, y] => some (.squash A x y)
  | [A, B, f, g, h] => some (.funext A B f g h)
  | _ => none

variable (defs : List (String × Entry))

mutual

partial def expr (Γ : List String) : P Src := do
  let t ← match (← peek) with
    | some (.sym '\\') => skip; lambda Γ []
    | some (.word "Π") => skip; binder Γ .pi
    | some (.word "Σ") => skip; binder Γ .sig
    | _ => spine Γ
  if (← peek) == some (.sym '→') then
    skip
    return .bind .pi t (← expr ("_" :: Γ))
  return t

partial def lambda (Γ : List String) (names : List String) : P Src := do
  match (← peek) with
  | some (.word x) => skip; lambda (x :: Γ) (x :: names)
  | _ =>
    if names.isEmpty then fail "a function needs a parameter"
    expect '.'
    return names.foldl (fun b _ => .lam b) (← expr Γ)

partial def binder (Γ : List String) (k : Fam) : P Src := do
  expect '('
  let some (.word x) ← peek | fail "a binder needs a name"
  skip
  expect ':'
  let A ← expr Γ
  expect ')'
  expect '.'
  return .bind k A (← expr (x :: Γ))

/-- Does an argument begin here? -/
partial def more : P Bool := return match (← peek) with
  | some (.word w) => w != "Π" && w != "Σ"
  | some (.sym '(') => true
  | _ => false

partial def args (Γ : List String) : P (List Src) := do
  if (← more) then
    let a ← atom Γ
    return a :: (← args Γ)
  return []

partial def spine (Γ : List String) : P Src := do
  if let some (.word w) ← peek then
    if let some (n, t) := bare w then
      if !Γ.contains w then
        skip
        let as ← args Γ
        if as.length ≥ n then
          if let some t := whole (as.take n) then return (as.drop n).foldl .app t
        return as.foldl .app t
  let f ← atom Γ
  return (← args Γ).foldl .app f

partial def atom (Γ : List String) : P Src := do
  match (← peek) with
  | some (.sym '(') =>
    skip
    let t ← expr Γ
    match (← peek) with
    | some (.sym ',') => skip; let u ← expr Γ; expect ')'; return .pair t u
    | some (.sym ':') => skip; let A ← expr Γ; expect ')'; return .ann t A
    | _ => expect ')'; return t
  | some (.word w) => skip; word Γ w
  | some (.sym c) => fail s!"unexpected '{c}'"
  | none => fail "unexpected end"

/-- What a name stands for: a variable or a definition. -/
partial def named (Γ : List String) (w : String) : P Src := do
  if let some i := Γ.findIdx? (· == w) then return .var i
  if let some (_, t) := bare w then return t
  match defs.lookup w with
  | some (.accepted d) => return d.src
  | some (.family F) => return F.type.src
  | some .rejected => fail s!"{w} was not accepted"
  | some (.outside v) => throw (.outside v)
  | none => fail s!"unknown name {w}"

/-- What follows `Type_`: a number, a name, or a level in parentheses. -/
partial def universe' (Γ : List String) (w : String) : P Src := do
  if let some i := w.toNat? then
    if i > 1000 then throw (.outside "a universe above Type_1000")
    return .U i
  if (w.take 1).any Char.isDigit then return (← named Γ s!"Type_{w}")
  unless w.isEmpty do return .type (← named Γ w)
  match (← peek) with
  | some (.sym '(') => return .type (← atom Γ)
  | some (.word l) => skip; return .type (← named Γ l)
  | _ => return .U 0

partial def word (Γ : List String) (w : String) : P Src := do
  let a := atom Γ
  match w with
  | "Nat" => return .base .nat
  | "Bool" => return .base .bool
  | "Unit" => return .base .unit
  | "Empty" => return .base .empty
  | "Level" => return .base .level
  | "lzero" => return .lzero
  | "lsuc" => return .lsuc (← a)
  | "zero" => return .zero
  | "true" => return .tt
  | "false" => return .ff
  | "star" => return .star
  | "succ" => return .succ (← a)
  | "fst" => return .fst (← a)
  | "snd" => return .snd (← a)
  | "refl" => return .refl (← a)
  | "inl" => return .inl (← a)
  | "inr" => return .inr (← a)
  | "sup" => return .sup (← a) (← a)
  | "Sum" => return .sum (← a) (← a)
  | "abort" => return .abort (← a) (← a)
  | "Id" => return .id (← a) (← a) (← a)
  | "unitrec" => return .unitrec (← a) (← a) (← a)
  | "wrec" => return .wrec (← a) (← a) (← a)
  | "natrec" => return .natrec (← a) (← a) (← a) (← a)
  | "boolrec" => return .boolrec (← a) (← a) (← a) (← a)
  | "case" => return .case (← a) (← a) (← a) (← a)
  | "truncrec" => return .truncrec (← a) (← a) (← a) (← a) (← a)
  | "J" => return .J (← a) (← a) (← a) (← a) (← a) (← a)
  | "indrec" =>
    let some (.word F) ← peek | fail "indrec needs the name of a declared type"
    skip
    match defs.lookup F with
    | some (.family F) =>
      let P ← a
      let mut cases := []
      for _ in F.constructors do cases := (← a) :: cases
      return cases.reverse.foldl .app (.elim F.elim (← a) P)
    | some (.outside v) => throw (.outside v)
    | some .rejected => fail s!"{F} was not accepted"
    | _ => fail s!"{F} is not a declared type"
  | "W" => binder Γ .w
  | "Type" => return .U 0
  | "_" => throw (.outside "_ (a term to be found)")
  | _ =>
    if foreign.contains w then throw (.outside w)
    if w.startsWith "Type_" then universe' Γ (w.drop 5).toString else named Γ w

end

def read (s : String) : Except Fault Src := do
  let (t, rest) ← (expr defs []).run (← tokens s.toList)
  unless rest.isEmpty do throw (.bad "something follows after the end of the term")
  return t

/-- `(p : P, q : Q)` -/
partial def params (names : List String) (types : List Src) : P (List String × List Src) := do
  let some (.word x) ← peek | fail "a parameter needs a name"
  skip
  expect ':'
  let types := (← expr defs names) :: types
  let names := x :: names
  if (← peek) == some (.sym ',') then skip; params names types
  else expect ')'; return (names, types.reverse)

/-- The indices, from `I₁ → … → Type`. -/
def indices : Src → P (List Src)
  | .bind .pi A B => return A :: (← indices B)
  | .type .lzero => return []
  | .type _ => throw (.outside "data (a type above Type_0)")
  | _ => fail "a declared type must end in Type"

partial def constructors (F : String) (names : List String) (np ni : Nat) :
    P (List Data.Constructor) := do
  let some (.word c) ← peek | return []
  skip
  expect ':'
  let c ← Data.constructor c np ni (← expr defs (names ++ [F]))
  if (← peek) == some (.sym ';') then
    skip
    return c :: (← constructors F names np ni)
  return [c]

/-- A declaration, without the word `data`. The words before `where` are read on their own. -/
def declaration (number : Nat) (s : String) : Except Fault Data.Decl := do
  let ts ← tokens s.toList
  let (head, rest) := ts.span (· != .word "where")
  let (name, params, names, is) ← run head do
    let some (.word F) ← peek | fail "a declared type needs a name"
    skip
    let (names, ps) ← if (← peek) == some (.sym '(') then skip; params defs [] [] else pure ([], [])
    let is ← if (← peek) == some (.sym ':') then skip; indices (← expr defs names) else pure []
    return (F, ps, names, is)
  if rest.isEmpty then throw (.bad "expected 'where'")
  let cs ← run (rest.drop 1) (constructors defs name names params.length is.length)
  let all := name :: cs.map (·.name)
  if let some c := all.find? fun c => all.count c > 1 then throw (.bad s!"{c} is declared twice")
  return { name, params, indices := is, constructors := cs, number }
where
  run {α} (ts : List Tok) (p : P α) : Except Fault α := do
    let (a, rest) ← p.run ts
    unless rest.isEmpty do throw (.bad "something follows after the end of the declaration")
    return a

/-- The commands of a file, without comments. -/
def commands (s : String) : List String :=
  let lines := (s.splitOn "\n").filter fun l => !l.trimAsciiStart.startsWith "--" && !l.trimAscii.isEmpty
  (lines.foldl (init := []) fun cs l =>
    match cs with
    | c :: cs => if l.startsWith " " then (c ++ "\n" ++ l) :: cs else l :: c :: cs
    | [] => [l]).reverse

/-- The names that a `data` line introduces: the type and its constructors. -/
def introduced (c : String) : List String :=
  let first (s : String) := String.ofList (s.trimAscii.toString.toList.takeWhile isWord)
  let (head, constructors) := match (c.drop 5).toString.splitOn " where " with
    | [h] => (h, [])
    | h :: cs => (h, (" where ".intercalate cs).splitOn ";")
    | [] => ("", [])
  first head :: constructors.map first

end Reader

/-! ## Running a file -/

inductive Verdict
  | accepted (d : Def)
  | rejected (why : Message)
  | outside (word : String)

/-- Read and check one term, given the earlier definitions. -/
def judge (defs : List (String × Entry)) (s : String) : Verdict :=
  match Reader.read defs s with
  | .error (.outside w) => .outside w
  | .error (.bad e) => .rejected fun n => s!"cannot be read: {e n}"
  | .ok t => match infer t with
    | .ok ⟨(t, A), _, h⟩ => .accepted ⟨t, A, h⟩
    | .error e => .rejected e

/-- Read, translate and check a declaration. -/
def judgeData (defs : List (String × Entry)) (c : String) : Verdict × List (String × Entry) :=
  let F := do Data.declare (← Reader.declaration defs defs.length (c.drop 5).toString)
  let names := Reader.introduced c
  match F with
  | .ok F => (.accepted F.type, F.constructors.map (fun (c, d) => (c, .accepted d)) ++
      (names.headD "", .family F) :: defs)
  | .error (.outside w) => (.outside w, names.map (·, .outside w) ++ defs)
  | .error (.bad e) => (.rejected e, names.map (·, .rejected) ++ defs)

def Verdict.entry : Verdict → Entry
  | .accepted d => .accepted d
  | .rejected _ => .rejected
  | .outside w => .outside w

/-- One command: what it is called in the answers, the verdict, and the definitions after it. The
commands `:i` and `:nf` count as the term that they are given. -/
def command (defs : List (String × Entry)) (c : String) : String × Verdict × List (String × Entry) :=
  if c.startsWith ":let " then
    let (name, body) := (c.drop 5).toString.toList.span (· != '=')
    let name := (String.ofList name).trimAscii.toString
    let v := judge defs (String.ofList (body.drop 1))
    (name, v, (name, v.entry) :: defs)
  else if c.startsWith "data " then
    let (v, defs) := judgeData defs c
    (s!"data {(Reader.introduced c).headD ""}", v, defs)
  else if c.startsWith ":i " then (c, judge defs (c.drop 3).toString, defs)
  else if c.startsWith ":nf " then (c, judge defs (c.drop 4).toString, defs)
  else if c.startsWith ":" then (c, .outside c, defs)
  else (c, judge defs c, defs)

/-- The terms that messages show by name: the declared types with their constructors and eliminators,
the functions, and the W-types. -/
def Entry.shown (name : String) : Entry → List (Tm × String)
  | .family F => (F.type.term, name) :: (F.elim.term, s!"(indrec {name})") ::
      F.constructors.map fun (c, d) => (d.term, c)
  | .accepted ⟨t@(.lam _), _, _⟩ | .accepted ⟨t@(.bind .w _ _), _, _⟩ => [(t, name)]
  | _ => []

/-- Check a file, and hand over each answer as it comes. -/
def run [Monad m] (text : String) (answer : Names → String → Verdict → m Unit) : m Unit := do
  let mut defs : List (String × Entry) := []
  let mut shown : Std.HashMap UInt64 (Tm × String) := {}
  for c in Reader.commands text do
    let (name, v, defs') := command defs c
    for (x, e) in defs'.take (defs'.length - defs.length) do
      for (t, x) in e.shown x do
        shown := shown.insertIfNew t.code (t, x)
    defs := defs'
    let table := shown
    answer (fun t => (table[t.code]?).bind fun (u, x) => if t = u then some x else none) name v

end Proof.Lcore
