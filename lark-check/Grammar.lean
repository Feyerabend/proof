import Reader

/-!
# The grammar of Lark

`Sentence u e` says that the tokens `u` are a way of writing the expression `e`; the other
relations say the same about patterns, types, declarations and programs. The rules are meant to be
read by people. `GrammarProof.lean` proves that `Reader.lean` reads what they allow.
-/

namespace LarkCheck.Grammar

/-- One or more, with commas between. -/
inductive Sep (R : List Tok → α → Prop) : List Tok → List α → Prop
  | one : R u x → Sep R u [x]
  | more : R u x → Sep R v xs → Sep R (u ++ .sym "," :: v) (x :: xs)

/-- Any number, each after the token `t`. -/
inductive Many (t : Tok) (R : List Tok → α → Prop) : List Tok → List α → Prop
  | nil : Many t R [] []
  | cons : R u x → Many t R v xs → Many t R (t :: (u ++ v)) (x :: xs)

/-! ## Patterns -/

inductive PatR : List Tok → Pat → Prop
  | wild : PatR [.sym "_"] .wild
  | var : PatR [.name x] (.var x)
  | int : PatR [.int n] (.int n)
  | flt : PatR [.flt s] (.flt s)
  | negInt : PatR [.sym "-", .int n] (.int (-n))
  | negFlt : PatR [.sym "-", .flt s] (.flt ("-" ++ s))
  | str : PatR [.str s] (.str s)
  | true : PatR [.sym "true"] (.bool true)
  | false : PatR [.sym "false"] (.bool false)
  | unit : PatR [.sym "()"] .unit
  | con0 : PatR [.upper c] (.con c [])
  | con : Sep PatR u ps → PatR (.upper c :: .sym "(" :: (u ++ [.sym ")"])) (.con c ps)
  | group : Sep PatR u ps → PatR (.sym "(" :: (u ++ [.sym ")"])) (group .tup ps)

/-! ## Expressions and types -/

section
variable (E : List Tok → Ex → Prop) (T : List Tok → Typ → Prop)

/-- The arguments of a call, with the brackets. -/
inductive ArgsR : List Tok → List Ex → Prop
  | unit : ArgsR [.sym "()"] []
  | none : ArgsR [.sym "(", .sym ")"] []
  | some : Sep E u as → ArgsR (.sym "(" :: (u ++ [.sym ")"])) as

inductive AtomR : List Tok → Ex → Prop
  | int : AtomR [.int n] (.int n)
  | flt : AtomR [.flt s] (.flt s)
  | str : AtomR [.str s] (.str s)
  | true : AtomR [.sym "true"] (.bool true)
  | false : AtomR [.sym "false"] (.bool false)
  | unit : AtomR [.sym "()"] .unit
  | var : AtomR [.name x] (.var x)
  | con : AtomR [.upper c] (.con c)
  | group : Sep E u es → AtomR (.sym "(" :: (u ++ [.sym ")"])) (group .tup es)

inductive CallR : List Tok → Ex → Prop
  | atom : AtomR E u e → CallR u e
  | call : CallR u f → ArgsR E v as → CallR (u ++ v) (.app f as)

inductive UnaryR : List Tok → Ex → Prop
  | call : CallR E u e → UnaryR u e
  | neg : UnaryR u e → UnaryR (.sym "-" :: u) (.neg e)
  | not : UnaryR u e → UnaryR (.sym "not" :: u) (.not e)

/-- Operators that group to the left: `a - b - c` is `(a - b) - c`. -/
inductive Left (ops : List (String × Bin)) : List Tok → Ex → Prop
  | one : E u e → Left ops u e
  | op : Left ops u a → (s, o) ∈ ops → E v b → Left ops (u ++ .sym s :: v) (.bin o a b)

/-- A type after a colon, if there is one. -/
inductive OptR : List Tok → Option Typ → Prop
  | none : OptR [] none
  | some : T u t → OptR (.sym ":" :: u) (some t)

inductive ParamR : List Tok → String × Option Typ → Prop
  | wild : ParamR [.sym "_"] ("_", none)
  | name : OptR T u t → ParamR (.name x :: u) (x, t)

inductive ParamsR : List Tok → List (String × Option Typ) → Prop
  | unit : ParamsR [.sym "()"] []
  | none : ParamsR [.sym "(", .sym ")"] []
  | some : Sep (ParamR T) u ps → ParamsR (.sym "(" :: (u ++ [.sym ")"])) ps

inductive ArmR : List Tok → Pat × Ex → Prop
  | mk : PatR u p → E v e → ArmR (u ++ .sym "=>" :: v) (p, e)

inductive AtomTR : List Tok → Typ → Prop
  | unit : AtomTR [.sym "()"] .unit
  | var : AtomTR [.name x] (.var x)
  | con0 : AtomTR [.upper c] (.con c [])
  | con : Sep T u ts → AtomTR (.upper c :: .sym "(" :: (u ++ [.sym ")"])) (.con c ts)
  | group : Sep T u ts → AtomTR (.sym "(" :: (u ++ [.sym ")"])) (group .tup ts)
  | refine : T u t → E v p →
      AtomTR (.sym "{" :: .name x :: .sym ":" :: (u ++ .sym "|" :: (v ++ [.sym "}"]))) (.refine x t p)
end

mutual
inductive Sentence : List Tok → Ex → Prop
  | letE : OptR TypR t t' → Sentence u e → Sentence v b →
      Sentence (.sym "let" :: .name x :: (t ++ .sym "=" :: (u ++ .sym "in" :: v))) (.letE x t' e b)
  | ite : Sentence u c → Sentence v a → Sentence w b →
      Sentence (.sym "if" :: (u ++ .sym "then" :: (v ++ .sym "else" :: w))) (.ite c a b)
  | matchE : Sentence u e → Many (.sym "|") (ArmR Sentence) v as →
      Sentence (.sym "match" :: (u ++ .sym "with" :: (v ++ [.sym "end"]))) (.matchE e as)
  | lam : ParamsR TypR u ps → Sentence v b →
      Sentence (.sym "fn" :: (u ++ .sym "=>" :: v)) (.lam ps b)
  /-- `*` and `/` bind the hardest, then `+` and `-`, then comparisons, `and` and `or`. -/
  | ops : Left (Left (Left (Left (Left (UnaryR Sentence)
      mulOps) addOps) cmpOps) andOps) orOps u e → Sentence u e
inductive TypR : List Tok → Typ → Prop
  | atom : AtomTR Sentence TypR u t → TypR u t
  | fn : AtomTR Sentence TypR u a → TypR v b → TypR (u ++ .sym "->" :: v) (.fn a b)
end

/-! ## Declarations -/

/-- The bounds `[Show a, Eq b]` in front of the parameters. -/
inductive BoundsR : List Tok → Bool → Prop
  | none : BoundsR [] false
  | some : Sep (fun v (_ : Unit) => ∃ c x, v = [.upper c, .name x]) u us →
      BoundsR (.sym "[" :: (u ++ [.sym "]"])) true

inductive ConstrR : List Tok → String × List Typ → Prop
  | plain : ConstrR [.upper k] (k, [])
  | of : Sep TypR u ts → ConstrR (.upper k :: .sym "of" :: u) (k, ts)

inductive ExposedR : List Tok → String → Prop
  | upper : ExposedR [.upper c] c
  | name : ExposedR [.name x] x

/-- The types in front of `for` in an `impl`. `C (a)` is one type, not two. -/
inductive HeadsR : List Tok → Prop
  | nil : HeadsR []
  | cons : AtomTR Sentence TypR u t → HeadsR v →
      (∀ c, u = [.upper c] → v.head? ≠ some (.sym "(")) → HeadsR (u ++ v)

inductive MethodR : List Tok → String → Prop
  | mk : TypR u t → MethodR (.name f :: .sym ":" :: u) f

inductive MethodIR : List Tok → String → Prop
  | mk : ParamsR TypR u ps → Sentence v e → MethodIR (.name f :: (u ++ .sym "=" :: v)) f

inductive DeclR : List Tok → Decl → Prop
  | fn : BoundsR b b' → ParamsR TypR u ps → OptR TypR t r → Sentence v e →
      DeclR (.sym "fn" :: .name f :: (b ++ (u ++ (t ++ .sym "=" :: v)))) (.fn f b' ps r e)
  | letD : OptR TypR t t' → Sentence u e →
      DeclR (.sym "let" :: .name x :: (t ++ .sym "=" :: u)) (.letD x t' e)
  | alias {xs : List String} : TypR u t →
      DeclR (.sym "type" :: .upper c :: (xs.map .name ++ .sym "=" :: u)) (.alias c xs t)
  | data {xs : List String} : Many (.sym "|") ConstrR u cs → cs ≠ [] →
      DeclR (.sym "type" :: .upper c :: (xs.map .name ++ .sym "=" :: u)) (.data c xs cs)
  | import0 : DeclR [.sym "import", .upper c] (.other s!"import {c}" [])
  | import : Sep ExposedR u ns →
      DeclR (.sym "import" :: .upper c :: .sym "exposing" :: .sym "(" :: (u ++ [.sym ")"]))
        (.other s!"import {c}" ns)
  | trait {xs : List String} : Many (.sym "fn") MethodR u ns →
      DeclR (.sym "trait" :: .upper c :: (xs.map .name ++ .sym "=" :: .sym "{" :: (u ++ [.sym "}"])))
        (.other s!"trait {c}" ns)
  | impl : HeadsR u → AtomTR Sentence TypR v t → Many (.sym "fn") MethodIR w ns →
      DeclR (.sym "impl" :: .upper c ::
          (u ++ .sym "for" :: (v ++ .sym "=" :: .sym "{" :: (w ++ [.sym "}"]))))
        (.other s!"impl {c}" ns)
  | measure : ParamsR TypR u ps → TypR v t → Sentence w e →
      DeclR (.name "measure" :: .name m :: (u ++ .sym ":" :: (v ++ .sym "=" :: w)))
        (.measure m ps t e)

/-- A declaration, perhaps with `export` in front. -/
inductive ExportR : List Tok → Decl → Prop
  | plain : DeclR u d → ExportR u d
  | export : DeclR u d → ExportR (.sym "export" :: u) d

inductive DeclsR : List Tok → List Decl → Prop
  | nil : DeclsR [.eof] []
  | cons : ExportR u d → DeclsR v ds → DeclsR (u ++ v) (d :: ds)

/-- The rule for a whole file. -/
inductive Program : List Tok → List Decl → Prop
  | plain : DeclsR u ds → Program u ds
  | named : DeclsR u ds → Program (.sym "module" :: .upper m :: u) ds

/-! ## Theorems

What a proof looks like is not described: a proof that is read wrongly can be turned down, but not
make a false theorem accepted. What counts is what the theorem says. -/

inductive SideR : List Tok → Option Ex × Ex → Prop
  | plain : Sentence u e → SideR u (none, e)
  | cond : Sentence u c → Sentence v e → SideR (.sym "if" :: (u ++ .sym "then" :: v)) (some c, e)

/-- `theorem f(x : T) : if c then l = r by` and a proof `w`. -/
inductive ThmR : List Tok → ThmD → Prop
  | mk : ParamsR TypR p T.ps → SideR u (T.cond, T.l) → Sentence v T.r →
      ThmR (.name "theorem" :: .name T.name ::
        (p ++ .sym ":" :: (u ++ .sym "=" :: (v ++ .name "by" :: w)))) T

inductive ThmsR : List Tok → List ThmD → Prop
  | nil : ThmsR [.sym "|*)"] []
  | cons : ThmR u t → ThmsR v ts → ThmsR (u ++ v) (t :: ts)

inductive MixedR : List Tok → List Decl × List ThmD → Prop
  | nil : MixedR [.eof] ([], [])
  | thms : ThmsR u ts → MixedR v (ds, us) → MixedR (.sym "(*|" :: (u ++ v)) (ds, ts ++ us)
  | decl : ExportR u d → MixedR v (ds, ts) → MixedR (u ++ v) (d :: ds, ts)

/-- The rule for a file with theorems. -/
inductive ProgramT : List Tok → List Decl × List ThmD → Prop
  | plain : MixedR u r → ProgramT u r
  | named : MixedR u r → ProgramT (.sym "module" :: .upper m :: u) r

/-! ## Tokens -/

/-- `u` is a comment from where `d` comments are open to the end of the last one. -/
inductive CommentR : Nat → List Char → Prop
  | done : CommentR 0 []
  | close : CommentR d u → CommentR (d + 1) ('*' :: ')' :: u)
  | open : CommentR (d + 2) u → CommentR (d + 1) ('(' :: '*' :: u)
  | char : (∀ v, c :: u ≠ '*' :: ')' :: v) → (∀ v, c :: u ≠ '(' :: '*' :: v) →
      CommentR (d + 1) u → CommentR (d + 1) (c :: u)

/-- The character that stands after a backslash. -/
def escaped : Char → Char
  | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | c => c

/-- `u` writes the string `s`, up to and with the last quotation mark. -/
inductive StringR : List Char → List Char → Prop
  | done : StringR ['"'] []
  | esc : StringR u s → StringR ('\\' :: c :: u) (escaped c :: s)
  | char : c ≠ '"' → c ≠ '\\' → StringR u s → StringR (c :: u) (c :: s)

/-- All of `u` satisfy `p`, and the character after them, in `v`, does not. -/
def Longest (p : Char → Bool) (u v : List Char) : Prop :=
  u ≠ [] ∧ (∀ c ∈ u, p c) ∧ ∀ c, v.head? = some c → p c = false

/-- An exponent: `e` or `E`, perhaps a sign, and digits. -/
inductive ExpoR : List Char → List Char → Prop
  | mk : e = 'e' ∨ e = 'E' → s = [] ∨ s = ['+'] ∨ s = ['-'] → Longest digit d v → ExpoR (e :: s ++ d) v

/-- A decimal number has a fraction, an exponent or both. -/
inductive FloatR : List Char → List Char → Prop
  | frac : Longest digit n ('.' :: m) → Longest digit m v → (∀ e w, ExpoR e w → v ≠ e ++ w) →
      FloatR (n ++ '.' :: m) v
  | fracExpo : Longest digit n ('.' :: m) → Longest digit m (e ++ v) → ExpoR e v →
      FloatR (n ++ '.' :: m ++ e) v
  | expo : Longest digit n (e ++ v) → ExpoR e v → FloatR (n ++ e) v

/-- With `thms`, the characters `u`, with `v` after them, write the token `t`. -/
inductive TokenR (thms : Bool) : List Char → List Char → Tok → Prop
  | int : Longest digit u v → (∀ e w, ExpoR e w → v ≠ e ++ w) → TokenR thms u v (.int (number u))
  | flt : FloatR u v → TokenR thms u v (.flt (String.ofList u))
  | str : StringR u s → TokenR thms ('"' :: u) v (.str (String.ofList s))
  | keyword : Longest wordC (c :: u) v → lower c → String.ofList (c :: u) ∈ keywords →
      TokenR thms (c :: u) v (.sym (String.ofList (c :: u)))
  | name : Longest wordC (c :: u) v → lower c → String.ofList (c :: u) ∉ keywords →
      TokenR thms (c :: u) v (.name (String.ofList (c :: u)))
  | upper : Longest wordC (c :: u) v → upperC c →
      TokenR thms (c :: u) v (.upper (String.ofList (c :: u)))
  | wild : (∀ c, v.head? = some c → wordC c = false) → TokenR thms ['_'] v (.sym "_")
  | unit : TokenR thms ['(', ')'] v (.sym "()")
  | thmsOpen : thms → TokenR thms ['(', '*', '|'] v (.sym "(*|")
  | thmsClose : thms → TokenR thms ['|', '*', ')'] v (.sym "|*)")
  | two : String.ofList [c, d] ∈ two → TokenR thms [c, d] v (.sym (String.ofList [c, d]))
  | one : c ∈ one.toList → (∀ d, v.head? = some d → String.ofList [c, d] ∉ two) →
      (c = '(' → v.head? ≠ some ')' ∧ v.head? ≠ some '*') →
      (thms → c = '|' → v.take 2 ≠ ['*', ')']) →
      TokenR thms [c] v (.sym (String.ofList [c]))

/-- The text is split into these tokens. -/
inductive Text (thms : Bool) : List Char → List Tok → Prop
  | eof : Text thms [] [.eof]
  | blank : c ∈ [' ', '\n', '\t', '\r'] → Text thms cs ts → Text thms (c :: cs) ts
  | comment : CommentR 1 u → Text thms cs ts → (thms → u.head? ≠ some '|') →
      Text thms ('(' :: '*' :: (u ++ cs)) ts
  | token : TokenR thms u cs t → Text thms cs ts → Text thms (u ++ cs) (t :: ts)

end LarkCheck.Grammar
