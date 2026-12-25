import Lcore.Prove.Library

/-!
# Writing for lcore

What the programs that write definitions for lcore have in common, whatever language they start from:
names, functions and their types, integers, and which definitions in the library are needed.
Integers are those of `library/int.prove`.
-/

namespace Prove.Write

/-! ## Names -/

/-- The words of lcore. -/
def reserved : List String :=
  ["ua", "uabeta", "funext", "Nat", "zero", "succ", "natrec", "Bool", "true", "false", "boolrec",
   "Id", "refl", "J", "fst", "snd", "Type", "W", "sup", "wrec", "Empty", "abort", "Unit", "star",
   "unitrec", "Sum", "inl", "inr", "case", "trunc", "trint", "squash", "truncrec", "S1", "base",
   "loop", "S1rec", "S1ind", "S1indloop", "S1recloop", "indrec", "data", "where", "Pi", "fn",
   "lzero", "lsuc", "lmax", "Level", "Int", "turn", "tr"]

/-- `x`, or `x` with a number if it is used already. -/
partial def fresh (used : List String) (x : String) (n : Nat := 0) : String :=
  let y := if n == 0 then x else s!"{x}{n}"
  if used.contains y || y.startsWith "Type_" then fresh used x (n + 1) else y

/-! ## Terms -/

def pis (ps : List (String × String)) (r : String) : String :=
  ps.foldr (fun (x, t) r => s!"Π({x} : {t}). {r}") r

def lams (xs : List String) (b : String) : String :=
  if xs.isEmpty then b else s!"\\{" ".intercalate xs}. {b}"

def joined (xs : List String) : String :=
  match xs with
  | [x] => x
  | xs => s!"({" ".intercalate xs})"

partial def nat : Nat → String
  | 0 => "zero"
  | n + 1 => s!"(succ {nat n})"

/-- An integer in lcore, or in the language of `lcoreprove`. -/
def int (lcore : Bool) (n : Int) : Except String String := do
  if n.natAbs > 255 then throw s!"the number {n} is too large"
  let (side, k) := if n < 0 then ("inr", n.natAbs - 1) else ("inl", n.natAbs)
  return if lcore then s!"({side} {nat k} : Int)" else s!"({side} {k})"

/-! ## The library -/

/-- The library: its state, and each definition with the names it introduces. -/
abbrev Library := St × List (List String × String)

/-- The names in a line for lcore. -/
def words (line : String) : List String :=
  line.splitToList fun c => !(c.isAlphanum || c == '_' || c == '\'')

/-- The definitions in `defs` that `lines` need, in order. -/
def needed (defs : List (List String × String)) (lines : List String) : List String := Id.run do
  let mut used : Std.HashSet String := .ofList (lines.flatMap words)
  let mut out := []
  for (xs, line) in defs.reverse do
    if xs.any used.contains then
      used := used.insertMany (words line)
      out := line :: out
  return out

end Prove.Write
