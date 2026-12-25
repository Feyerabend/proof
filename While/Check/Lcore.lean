import While.Proof.Question
import Lcore.Prove.Write

/-!
# Questions for lcore

What the arithmetic cannot show about a program is written as a type in lcore, with functions from
`library/int.prove` and `library/logic.prove`. A proof is a term of that type.

`Question.type` is the text of `Question.term` in `While/Proof/Question.lean`, and the table there says
what corresponds to what. A mistake here does no harm: `whilecheck` compares the type that lcore has
read with `Question.term`, and it is that term which is proved to be right.
-/

namespace Proof.While
open Prove.Write

/-- The variables, with their names in lcore. -/
abbrev Names := List (Ref × String)

def Exp.write (lcore : Bool) (names : Names) : Exp Ref → Except String String
  | .lit n => int lcore n
  | .var r => match names.lookup r with
    | some x => return x
    | none => throw "a variable without a name"
  | .add a b => return s!"(int_add {← a.write lcore names} {← b.write lcore names})"
  | .sub a b => return s!"(int_sub {← a.write lcore names} {← b.write lcore names})"
  | .mul a b => return s!"(int_mul {← a.write lcore names} {← b.write lcore names})"

def Cond.write (lcore : Bool) (names : Names) : Cond Ref → Except String String
  | .tt => return "true"
  | .le a b => return s!"(int_leq {← a.write lcore names} {← b.write lcore names})"
  | .eq a b => return s!"(int_same {← a.write lcore names} {← b.write lcore names})"
  | .not p => return s!"(not {← p.write lcore names})"
  | .and p q => return s!"(and {← p.write lcore names} {← q.write lcore names})"
  | .or p q => return s!"(or {← p.write lcore names} {← q.write lcore names})"

/-- The values at the start go first, and then those from later in the program. -/
def Ref.place : Ref → Nat
  | .now _ => 0
  | .old _ => 1
  | .any k _ => k + 2

def Ref.name : Ref → Name
  | .now x | .old x | .any _ x => x

namespace Question

/-- Names for the variables in the question, in the order that they get as parameters. A second value
of `x` is called `x1`, and so on. No name is in `taken`. -/
def names (taken : List String) (q : Question) : Names :=
  let rs := q.refs.eraseDups
  let rs := rs.mergeSort fun r s => r.place ≤ s.place
  rs.foldl (fun names r => names ++ [(r, fresh (names.map (·.2) ++ taken) r.name)]) []

/-- The question as a type in lcore. -/
def type (taken : List String) (q : Question) : Except String String := do
  let names := q.names taken
  let says := fun (p, v) => return s!"Id Bool {← Cond.write true names p} {v}"
  let known ← q.known.mapM says
  return pis (names.map fun (_, x) => (x, "Int")) (pis (known.map ("_", ·)) (← says q.goal))

/-- The question as the beginning of a theorem in the language of `lcoreprove`. -/
def theorem' (taken : List String) (name : String) (q : Question) : Except String String := do
  let names := q.names taken
  let says := fun (p, v) => do
    let p ← Cond.write false names p
    let p := if p.startsWith "(" then ((p.drop 1).dropEnd 1).toString else p
    return s!"{p} = {v}"
  let vars := if names.isEmpty then "" else s!" ({" ".intercalate (names.map (·.2))} : Int)"
  let mut used := names.map (·.2) ++ taken
  let mut known := []
  for p in q.known do
    let h := fresh used "h" 1
    used := h :: used
    known := known ++ [s!"\n  ({h} : {← says p})"]
  return s!"theorem {name}{vars}{String.join known} :\n  {← says q.goal}"

end Question
end Proof.While
