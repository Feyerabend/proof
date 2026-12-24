import Proof.LcoreChecker

/-! The reader for `lcorecheck`: from text to `Src`. The syntax is that of lcore, with one command
per line; a line that begins with a space continues the command above it. The reader is tested, not
proved. -/

namespace Proof.Lcore

/-- An accepted definition, with its proof. -/
structure Def where
  term : Tm
  type : Tm
  ok : Sem [] term term type

/-- No accepted definition proves `Empty`. -/
theorem Def.consistent (d : Def) : d.type ≠ .base .empty := fun h => (h ▸ d.ok).consistent

/-- What a name stands for: a definition, or the reason that there is none. -/
inductive Entry
  | accepted (d : Def)
  | rejected
  | outside (word : String)

namespace Reader

/-- What lies outside this checker is kept apart from what is wrong. -/
inductive Fault
  | bad (message : String)
  | outside (word : String)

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
    else if "()\\.:,→".contains c then (.sym c :: ·) <$> tokens cs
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
  ["ua", "uabeta", "S1", "base", "loop", "S1rec", "S1ind", "S1indloop", "S1recloop", "fix", "weaken",
   "Level", "lzero", "lsuc", "indrec", "data"]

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

partial def word (Γ : List String) (w : String) : P Src := do
  let a := atom Γ
  match w with
  | "Nat" => return .base .nat
  | "Bool" => return .base .bool
  | "Unit" => return .base .unit
  | "Empty" => return .base .empty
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
  | "W" => binder Γ .w
  | "Type" => return .U 0
  | "_" => throw (.outside "_ (a term to be found)")
  | _ =>
    if foreign.contains w then throw (.outside w)
    if w.startsWith "Type_" then
      match (w.drop 5).toNat? with
      | some i => return .U i
      | none => throw (.outside "level variables")
    if let some i := Γ.findIdx? (· == w) then return .var i
    if let some (_, t) := bare w then return t
    match defs.lookup w with
    | some (.accepted d) => return .defn d.term d.type d.ok
    | some .rejected => fail s!"{w} was not accepted"
    | some (.outside v) => throw (.outside v)
    | none => fail s!"unknown name {w}"

end

def read (s : String) : Except Fault Src := do
  let (t, rest) ← (expr defs []).run (← tokens s.toList)
  unless rest.isEmpty do throw (.bad "something follows after the end of the term")
  return t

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
  | rejected (why : String)
  | outside (word : String)

/-- Read and check one term, given the earlier definitions. -/
def judge (defs : List (String × Entry)) (s : String) : Verdict :=
  match Reader.read defs s with
  | .error (.outside w) => .outside w
  | .error (.bad e) => .rejected s!"cannot be read: {e}"
  | .ok t => match infer t with
    | .ok ⟨A, h⟩ => .accepted ⟨t.erase, A, h⟩
    | .error e => .rejected e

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
    let names := Reader.introduced c
    (s!"data {names.headD ""}", .outside "data", names.map (·, .outside "data") ++ defs)
  else if c.startsWith ":i " then (c, judge defs (c.drop 3).toString, defs)
  else if c.startsWith ":nf " then (c, judge defs (c.drop 4).toString, defs)
  else if c.startsWith ":" then (c, .outside c, defs)
  else (c, judge defs c, defs)

/-- Check a file. The answers come in the order of the commands. -/
def run (text : String) : List (String × Verdict) :=
  let rec go (defs : List (String × Entry)) : List String → List (String × Verdict)
    | [] => []
    | c :: cs => let (name, v, defs) := command defs c; (name, v) :: go defs cs
  go [] (Reader.commands text)

end Proof.Lcore
