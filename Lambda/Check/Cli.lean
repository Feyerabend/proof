import Lambda.Check.Reader
import Lambda.Proof.Verifier
import Grow.Check.File

/-! `lambdacheck program.lam` runs a lambda/0 program as `Lambda/Proof/Language.lean` says, without
compiling it. `lambdacheck -c program.lam program.vm` compiles it instead, with the compiler that
`Lambda/Proof/Compile.lean` is about, and says what the verifier thinks of the code, according to
`Lambda/Proof/Verifier.lean`. -/

open Proof Proof.Lambda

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
    | _ => IO.eprintln "usage: lambdacheck program.lam, or lambdacheck -c program.lam program.vm"; return 2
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
    IO.println <| s!"{path}: the code does what the program does, " ++
      if p.calls then "but the verifier refuses it, since it calls functions"
      else if p.need > Grow.limit then "but may need more values than the machine has room for"
      else "and is verified"
    return 0
