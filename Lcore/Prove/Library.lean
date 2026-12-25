import Lcore.Prove.File

/-! `base.prove` and the library, which are a part of the program. -/

namespace Prove

def baseText : String := include_str "base.prove"

/-- `import` finds these from anywhere. -/
def library : List (String × String) :=
  [ ("equality", include_str "library/equality.prove"),
    ("logic", include_str "library/logic.prove"),
    ("nat", include_str "library/nat.prove"),
    ("order", include_str "library/order.prove"),
    ("int", include_str "library/int.prove"),
    ("list", include_str "library/list.prove"),
    ("sort", include_str "library/sort.prove") ]

/-- The files that `x` needs and `x` itself, each after those it needs. -/
partial def withImports (done : List (String × List Command)) (x : String) :
    Except String (List (String × List Command)) := do
  if (done.lookup x).isSome then return done
  let some text := if x == "base" then some baseText else library.lookup x
    | throw s!"there is no {x}.prove in the library"
  let file ← Parse.file text
  let done ← file.imports.foldlM (fun done (_, y) => withImports done y) done
  return done ++ [(x, file.commands.map (·.2))]

/-- The commands of `base.prove` and of the library's `x`, with all that it needs. -/
def commandsFor (x : String) : Except String (List Command) := do
  return (← withImports (← withImports [] "base") x).flatMap (·.2)

/-- The state after `cs`, and each definition for lcore with the names it introduces. -/
def runAll (cs : List Command) : Except String (St × List (List String × String)) := do
  let mut s ← start
  let mut out := []
  for c in cs do
    let (r, s') ← c.run.run s
    s := s'
    out := (c.introduces, r.line) :: out
  return (s, out.reverse)

end Prove
