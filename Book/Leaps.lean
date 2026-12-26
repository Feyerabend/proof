import Book.Calls
import Basal.Check.Reader
import Basal.Proof.Verifier

/-!
# Jumps anywhere

The code of chapter 11 of the book: programs with `GOTO` and `GOSUB`, what a
jump into a loop means, a number that is half written, and which code the
verifier accepts. The language is in `Basal/Proof/Language.lean`, and the
proofs about its compiler in `Basal/Proof/Compile.lean` and
`Basal/Proof/Verifier.lean`.
-/

open Proof Proof.Grow
open Proof.Basal (Program Stmt Alike)
open Proof.Enkel (Full)

namespace Book.Leaps
open Book.Traps Book.Trusts
open Book.Calls (columns)

variable {p : Program} {room : Mem → Nat → Bool}

/-! ## Programs as text -/

def into := "
  GOTO MIDDLE
  WHILE N < 3 DO
    PRINT 100
    ! MIDDLE
    LET N = N + 1
    PRINT N
  ENDWHILE"

/-- The program in a text. -/
def read (text : String) : Program :=
  match Basal.Read.program text with
  | .ok p => p
  | .error _ => ⟨.skip⟩

/-- At most `k` steps by the rules of the language. -/
def steps : Nat → Basal.State p → Basal.State p
  | 0, s => s
  | k + 1, s => match Basal.next s with
    | none => s
    | some s' => steps k s'

/-- What has been printed, as text. -/
def printed (out : List Out) : String :=
  String.join (out.reverse.map fun
    | .number n => s!"{n}\n"
    | .byte b => (Char.ofNat b.toNat).toString)

/-- What has been printed, and how it ended. -/
def tell (out : List Out) (status : Status) : IO Unit := do
  let text := printed out
  IO.print text
  unless text.isEmpty || text.endsWith "\n" do IO.println ""
  match status with
  | .running => IO.println "still running"
  | .halted => IO.println "halted"
  | .trapped w => IO.println s!"trap: {w.text}"

/-- By the rules of the language. -/
def rules (text : String) : IO Unit := do
  let s := steps 100000 (Basal.start (read text))
  tell s.conf.out s.status

/-- As code on the machine with checks. -/
def machine (text : String) : IO Unit := do
  let m := run 100000 (start (read text).compile (hasRoom []) true)
  tell m.mem.out m.status

/--
info: 1
100
2
100
3
halted
-/
#guard_msgs in
#eval rules into

/--
info: 1
100
2
100
3
halted
-/
#guard_msgs in
#eval machine into

/--
info: 0    JMP 13             17   LOADM
2    PUSH 0             18   PUSH 1
4    LOADM              20   ADD
5    PUSH 3             21   STOREM
7    LT                 22   PUSH 0
8    JZ 28              24   LOADM
10   PUSH 100           25   PRINT
12   PRINT              26   JMP 2
13   PUSH 0             28   HALT
15   PUSH 0
-/
#guard_msgs in
#eval columns (read into).compile

/-- A jump to a label inside a loop, when `a` does not have the label. -/
theorem into_loop {a b : Stmt} {c : Enkel.Exp}
    (h : ∀ k, a.find l k = none) :
    let loop := Stmt.loop c (.seq a (.seq (.label l) b))
    loop.find l k = some (b :: loop :: k) := by
  simp [Stmt.find, h]

/-! ## A number that is half written -/

/-- `PRINT -120;` -/
def number : Program := ⟨.put (.neg (.num 120))⟩

/--
info: -120
halted
-/
#guard_msgs in
#eval rules "PRINT -120;"

/-- info: true -/
#guard_msgs in
#eval let p := Program.mk (.seq number.body .skip)
  reprStr (read "PRINT -120;") == reprStr p

/-- What the machine has printed after `k` steps. -/
def after (k : Nat) : String :=
  printed (run k (start number.compile (hasRoom []) true)).mem.out

/-- info: ["", "-", "-1", "-12", "-120"] -/
#guard_msgs in
#eval (List.range 100).map after |>.eraseReps

/-- The minus sign and the 1. -/
def half : List Out := [.byte 49, .byte 45]

theorem machine_half :
    (run 45 (start number.compile (hasRoom []) true)).mem.out
      = half := by
  decide +kernel

theorem never_half {s : Basal.State number}
    (r : Reach (Basal.start number) s) : s.conf.out ≠ half := by
  have key := r.keeps (I := fun s => s = steps 0 (Basal.start number)
      ∨ s = steps 1 (Basal.start number)
      ∨ s = steps 2 (Basal.start number)) ?_ (.inl rfl)
  · rcases key with rfl | rfl | rfl <;> decide +kernel
  · intro a b h i
    have h : Basal.next a = some b := h
    rcases i with rfl | rfl | rfl
    · exact .inr (.inl (Option.some.inj h.symm))
    · exact .inr (.inr (Option.some.inj h.symm))
    · cases h

/-! ## Who owns the code -/

def squares := "
  LET N = 3
  GOSUB SQUARE
  LET N = 4
  GOSUB SQUARE
  END
  ! SQUARE
  PRINT N * N
  RETURN"

/-- Says why a program is refused, or whose each instruction is. The main
program is 0, and a subroutine is the number where it begins. -/
def owners (code : Array Int) : IO Unit := do
  match verify code with
  | .error (pc, why) => IO.println s!"refused at {pc}: {why}"
  | .ok t =>
    let mut rows : Array String := #[]
    let mut i := 0
    while i < code.size do
      let some op := Op.ofCode code[i]! | return
      let more := (code.extract (i + 1) (i + 1 + op.operands)).toList
      let n := toString i
      let d := match t.seen[i]? with
        | some (_, r) => toString r
        | none => "-"
      rows := rows.push (n ++ "".pushn ' ' (5 - n.length) ++ d ++
        "".pushn ' ' (4 - d.length) ++
        " ".intercalate (opName op :: more.map toString))
      i := i + 1 + op.operands
    let half := (rows.size + 1) / 2
    for k in List.range half do
      let left := rows[k]!
      match rows[k + half]? with
      | some right =>
        IO.println (left ++ "".pushn ' ' (24 - left.length) ++ right)
      | none => IO.println left

/--
info: 9
16
halted
-/
#guard_msgs in
#eval rules squares

/--
info: 0    0   PUSH 0         18   0   HALT
2    0   PUSH 3         19   19  PUSH 0
4    0   STOREM         21   19  LOADM
5    0   CALL 19 0      22   19  PUSH 0
8    0   DROP           24   19  LOADM
9    0   PUSH 0         25   19  MUL
11   0   PUSH 4         26   19  PRINT
13   0   STOREM         27   19  PUSH 0
14   0   CALL 19 0      29   19  RET
17   0   DROP           30   -   HALT
-/
#guard_msgs in
#eval owners (read squares).compile

/--
info: 9
16
halted
-/
#guard_msgs in
#eval bare (read squares).compile

/-- info: true -/
#guard_msgs in
#eval decide (read squares).Fits

/-- The same without `END`. -/
def through := "
  LET N = 3
  GOSUB SQUARE
  LET N = 4
  GOSUB SQUARE
  ! SQUARE
  PRINT N * N
  RETURN"

/--
info: 9
16
16
trap: return without call
-/
#guard_msgs in
#eval rules through

/--
info: 9
16
16
trap: return without call
-/
#guard_msgs in
#eval machine through

/-- info: refused at 28: RET outside a function -/
#guard_msgs in
#eval owners (read through).compile

/--
info: 9
16
16
no rule at 28
-/
#guard_msgs in
#eval bare (read through).compile

/-- Two subroutines with the same end. -/
def shared := "
  GOSUB ONE
  GOSUB TWO
  END
  ! ONE
  LET X = 1
  GOTO SHOW
  ! TWO
  LET X = 2
  ! SHOW
  PRINT X
  RETURN"

/--
info: 1
2
halted
-/
#guard_msgs in
#eval rules shared

/--
info: 1
2
halted
-/
#guard_msgs in
#eval machine shared

/-- info: refused at 21: code shared by two functions -/
#guard_msgs in
#eval owners (read shared).compile

/--
info: 1
2
halted
-/
#guard_msgs in
#eval bare (read shared).compile

/-- info: (true, false) -/
#guard_msgs in
#eval let p := read shared; (decide p.Ok, decide p.Fits)

/-- If the code halts on the machine with checks, the program does too, and
has printed the same. -/
theorem halted_right (ok : p.Ok) {m : State p.compile room true}
    (r : Reach (start p.compile room true) m) (h : m.status = .halted) :
    ∃ s, Reach (Basal.start p) s ∧ s.status = .halted
      ∧ s.conf.out = m.mem.out := by
  obtain ⟨s, _, hs, _, _, _, h' | h' | ⟨w, h', _⟩⟩ :=
    Basal.compile_backward ok r
  · rw [h] at h'; cases h'
  · exact ⟨s, hs, h'.1.symm.trans h, h'.2.symm⟩
  · rw [h] at h'; cases h'

end Book.Leaps
