import While.Check.Reader

/-!
# The grammar of While

`Number u a` says that the tokens `u` are a way of writing the number `a`; `Condition`, `Command`,
`Commands` and `Program` say the same about the rest, and `Text` says which tokens a text consists of.
The rules are meant to be read by people. `GrammarProof.lean` proves that `Reader.lean`
reads exactly what they allow.
-/

namespace Proof.While.Read.Grammar

open Proof.Reading (Longest)

/-! ## Numbers -/

/-- Operators that group to the left: `a - b - c` is `(a - b) - c`. -/
inductive Left (R : List Tok → Exp Name → Prop)
    (ops : List (String × (Exp Name → Exp Name → Exp Name))) :
    List Tok → Exp Name → Prop
  | one : R u a → Left R ops u a
  | op : Left R ops u a → (s, f) ∈ ops → R v b →
      Left R ops (u ++ .sym s :: v) (f a b)

/-- `*` binds harder than `+` and `-`, and a minus sign in front harder than `*`. -/
inductive Factor : List Tok → Exp Name → Prop
  | num : Factor [.num n] (.lit n)
  | var : x ∉ keywords → Factor [.word x] (.var x)
  | minus : Factor u a → Factor (.sym "-" :: u) (minus a)
  | group : Left (Left Factor mulOps) addOps u a →
      Factor (.sym "(" :: (u ++ [.sym ")"])) a

abbrev Number : List Tok → Exp Name → Prop :=
  Left (Left Factor mulOps) addOps

/-! ## Conditions -/

/-- `and` and `or` group to the right. -/
inductive Chain (R : List Tok → Cond Name → Prop) (w : String)
    (f : Cond Name → Cond Name → Cond Name) : List Tok → Cond Name → Prop
  | one : R u p → Chain R w f u p
  | more : R u p → Chain R w f v q →
      Chain R w f (u ++ .word w :: v) (f p q)

/-- `not` binds harder than `and`, and `and` harder than `or`. -/
inductive Test : List Tok → Cond Name → Prop
  | true : Test [.word "true"] .tt
  | false : Test [.word "false"] (.not .tt)
  | compare : Number u a → (s, f) ∈ comparisons → Number v b →
      Test (u ++ .sym s :: v) (f a b)
  | not : Test u p → Test (.word "not" :: u) (.not p)
  | group : Chain (Chain Test "and" .and) "or" .or u p →
      Test (.sym "(" :: (u ++ [.sym ")"])) p

abbrev Condition : List Tok → Cond Name → Prop := Chain (Chain Test "and" .and) "or" .or

/-! ## Programs -/

/-- Any number of conditions, each after the word `w`. -/
inductive Every (w : String) : List Tok → List (Cond Name) → Prop
  | nil : Every w [] []
  | cons : Condition u p → Every w v ps → Every w (.word w :: (u ++ v)) (p :: ps)

/-- The measure of a loop, if there is one. -/
inductive Measure : List Tok → Option (Exp Name) → Prop
  | none : Measure [] none
  | some : Number u a → Measure (.word "measure" :: u) (some a)

mutual
inductive Command : List Tok → Com → Prop
  | skip : Command [.word "skip"] .skip
  | assign : x ∉ keywords → Number u a →
      Command (.word x :: .sym ":=" :: u) (.assign x a)
  | ite : Condition u b → Commands v c → Commands w d →
      Command (.word "if" :: (u ++ .word "then" ::
        (v ++ .word "else" :: (w ++ [.word "end"]))))
        (.ite b c d)
  | ite1 : Condition u b → Commands v c →
      Command (.word "if" :: (u ++ .word "then" :: (v ++ [.word "end"])))
        (.ite b c .skip)
  | loop : Condition u b → Every "invariant" i ps → Measure m e →
      Commands v c →
      Command (.word "while" ::
        (u ++ (i ++ (m ++ .word "do" :: (v ++ [.word "end"])))))
        (.loop b (all ps) e c)
inductive Commands : List Tok → Com → Prop
  | one : Command u c → Commands u c
  | seq : Command u c → Commands v d →
      Commands (u ++ .sym ";" :: v) (.seq c d)
end

inductive Program : List Tok → Spec → Prop
  | mk : Every "requires" u ps → Every "ensures" v qs → Commands w c →
      Program (u ++ (v ++ w)) { pre := all ps, body := c, post := all qs }

/-! ## Tokens -/

/-- `Token u t v`: the characters `u` are the token `t` when the characters `v` come after them. -/
inductive Token : List Char → Tok → List Char → Prop
  | word : isStart c → Longest isWord (c :: u) v →
      Token (c :: u) (.word (String.ofList (c :: u))) v
  | num : Longest Char.isDigit u v →
      (∀ c, v.head? = some c → isStart c = false) →
      Token u (.num (numeral u)) v
  | two : String.ofList [c, d] ∈ two →
      Token [c, d] (.sym (String.ofList [c, d])) v
  /-- `<=` is not `<` and `=`, and `--` begins a comment. -/
  | one : c ∈ one →
      (∀ d, v.head? = some d → String.ofList [c, d] ∉ two) →
      (c = '-' → v.head? ≠ some '-') →
      Token [c] (.sym (String.singleton c)) v

inductive Text : List Char → List Tok → Prop
  | nil : Text [] []
  | blank : c.isWhitespace → Text v ts → Text (c :: v) ts
  | comment : (∀ c ∈ u, c ≠ '\n') →
      (∀ c, v.head? = some c → c = '\n') → Text v ts →
      Text ('-' :: '-' :: (u ++ v)) ts
  | token : Token u t v → Text v ts → Text (u ++ v) (t :: ts)

end Proof.While.Read.Grammar
