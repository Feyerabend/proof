import Basal.Check.Reader
import Basal.Proof.Verifier
import Grow.Check.File

/-! `basalcheck program.bas` runs a basal/0 program as `Basal/Proof/Language.lean` says, without
compiling it. `basalcheck -c program.bas program.vm` compiles it instead, with the compiler that
`Basal/Proof/Compile.lean` is about, and says if the theorems of `Basal/Proof/Verifier.lean` hold for
it. -/

open Proof Proof.Basal

/-- Runs until the program stops, and prints what it prints. -/
partial def go (out : IO.FS.Stream) (s : State p) : IO Grow.Status := do
  match next s with
  | none => return s.status
  | some s' =>
    for v in s'.conf.out.reverse do v.write out
    go out (⟨{ s'.conf with out := [] }, s'.status⟩ : State p)

def main (args : List String) : IO UInt32 := do
  let (path, to) ← match args with
    | ["-c", path, to] => pure (path, some to)
    | [path] => pure (path, none)
    | _ => IO.eprintln "usage: basalcheck program.bas, or basalcheck -c program.bas program.vm"; return 2
  let p ← match Read.program (← IO.FS.readFile path) with
    | .ok p => pure p
    | .error (t, why) => IO.eprintln s!"{path}:{t.line}:{t.col}: {why}"; return 1
  unless decide p.Ok do IO.eprintln s!"{path}: the reader gave a program that is not Ok"; return 3
  match to with
  | none =>
    let out ← IO.getStdout
    let status ← go out (start p)
    out.flush
    if let .trapped w := status then IO.eprintln s!"trap: {w.text}"; return 1
    return 0
  | some to =>
    let code := p.compile
    if code.size > Grow.maxCode then IO.eprintln s!"{path}: the code is too long"; return 1
    IO.FS.writeBinFile to (Grow.vmFile code)
    if decide p.Fits then IO.println s!"{path}: the code does what the program does, and is verified"
    else if p.body.need > Grow.limit then
      IO.println s!"{path}: an expression may need more values than the machine has room for"
    else IO.println s!"{path}: a subroutine is also part of something else, so the machine has to check the code as it runs"
    return 0
