import Run

/-! `larkcheck FILE..` checks Lark files. `larkcheck --run FILE..` also runs them and prints
the answers of the functions without parameters. -/

open LarkCheck

def verdict : Verdict → String
  | .ok => "accepted"
  | .no w => s!"rejected: {w}"
  | .out w => s!"outside: {w}"

def one (kor : Bool) (f : String) : IO Unit := do
  IO.println s!"{f}"
  match parse (← IO.FS.readFile f) with
  | .error e => IO.println s!"  = cannot be read: {e}"
  | .ok ds => match judge ds with
    | .error e => IO.println s!"  = outside: {e}"
    | .ok v =>
      for w in v.skipped do IO.println s!"  {w}: outside"
      for r in v.meas do IO.println s!"  measure {r.name}: {verdict r.v}"
      for r in v.reports do
        let ts := r.tys.map (tyName v.env)
        let own := ts.all (·.startsWith "'")
        if own || r.v != .ok then
          let ts := if own then "" else s!" for {", ".intercalate ts}"
          IO.println s!"  {r.name}{ts}: {verdict r.v}"
      IO.println <| "  = " ++ match v.whole with
        | some true => "accepted as a whole"
        | some false => "rejected as a whole"
        | none => if (v.meas ++ v.reports).any fun r => r.v matches .no _ then "rejected" else "partly outside"

      if kor then for (f, x) in runWhole 100000 v do IO.println s!"  {f}() = {x}"

def main : List String → IO Unit
  | "--run" :: fs => fs.forM (one true)
  | fs => fs.forM (one false)
