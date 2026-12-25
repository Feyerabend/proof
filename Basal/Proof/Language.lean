import Enkel.Proof.Language

/-!
# basal/0

A small Basic, from chapter 11 of *Growing a Machine*, and its compiler to the machine in
`Grow/Proof/Machine.lean`. A program has variables, labels, `IF` and `WHILE`, but also `GOTO` and
`GOSUB`, which go to a label anywhere in the program. It has no procedures and no local variables.

The program is here a tree in which the names have been looked up. A variable is an address in memory and
a label is a number. The expressions are those of enkel, but without arrays and local variables. `FOR`
and `ON` are not in the tree: as in the book, they are only other ways to write `WHILE` and `IF`.
`Basal/Check/` reads the text of a program into this form.

`next` says what a program does. It keeps a list of what is left to do. A jump throws the list away, and
takes the one that begins at the label. So a jump into a loop or into one side of an `IF` means what one
expects: the rest of the body, and then what comes after it.

`Compile.lean` shows that the code does what the program does, and `Verifier.lean` which programs the
verifier accepts.
-/

namespace Proof.Basal
open Std Grow
open Enkel (Exp Rel BinOp Memory fetch store)

/-! ## The language -/

inductive Stmt
  | skip
  | label (l : Nat)
  /-- `LET`. The variable is at address `a`. -/
  | set (a : Nat) (e : Exp)
  /-- `PRINT e`, which ends the line. -/
  | print (e : Exp)
  /-- `PRINT e;`, which does not. -/
  | put (e : Exp)
  /-- `PRINT "..."`, as bytes, with the end of the line if there is one. -/
  | text (bs : List UInt8)
  | seq (s t : Stmt)
  /-- `IF` without `ELSE`. -/
  | when (c : Exp) (s : Stmt)
  | ite (c : Exp) (s t : Stmt)
  | loop (c : Exp) (s : Stmt)
  | goto (l : Nat)
  | gosub (l : Nat)
  /-- `RETURN` -/
  | ret
  /-- `END` -/
  | stop
  deriving Repr, Inhabited

structure Program where
  body : Stmt
  deriving Repr

/-! ## What a program does -/

/-- The digits of a number. The last digit comes first in the list, since the list is what has been
printed with the latest first. -/
def digits (n : Nat) : List UInt8 :=
  if n < 10 then [.ofNat (48 + n)] else .ofNat (48 + n % 10) :: digits (n / 10)

/-- How a number is written, the last digit first. 45 is the minus sign. -/
def decimal (v : Int) : List UInt8 := digits v.natAbs ++ if v < 0 then [45] else []

/-- What is left to do from label `l` in `s`, if the label is there. `k` is what is left after `s`. -/
def Stmt.find (l : Nat) : Stmt → List Stmt → Option (List Stmt)
  | label l', k => if l' = l then some k else none
  | seq s t, k => match s.find l (t :: k) with
    | some r => some r
    | none => t.find l k
  | when _ s, k => s.find l k
  | ite _ s t, k => match s.find l k with
    | some r => some r
    | none => t.find l k
  | loop c s, k => s.find l (loop c s :: k)
  | _, _ => none

/-- What is left to do from label `l`. A program that is `Ok` uses no other labels than those it has. -/
def Program.at (p : Program) (l : Nat) : List Stmt := (p.body.find l []).getD []

structure Conf where
  todo   : List Stmt
  /-- What is left to do after each `GOSUB`, the latest first. -/
  calls  : List (List Stmt) := []
  memory : Memory := {}
  /-- What has been printed, the latest first. -/
  out    : List Out := []

/-- Does a statement, or its first step. `k` is what is left to do after it. -/
def Stmt.next (p : Program) (m : Conf) (k : List Stmt) : Stmt → Except Why Conf
  | skip | label _ | text [] => .ok { m with todo := k }
  | set a e => do
    let v ← e.eval [] m.memory
    return { m with todo := k, memory := ← store m.memory a v }
  | print e => do
    return { m with todo := k, out := .number (← e.eval [] m.memory) :: m.out }
  | put e => do
    return { m with todo := k, out := (decimal (← e.eval [] m.memory)).map .byte ++ m.out }
  | text (b :: bs) => .ok { m with todo := .text bs :: k, out := .byte b :: m.out }
  | seq s t => .ok { m with todo := s :: t :: k }
  | when c s => do
    return { m with todo := if (← c.eval [] m.memory) = 0 then k else s :: k }
  | ite c s t => do
    return { m with todo := if (← c.eval [] m.memory) = 0 then t :: k else s :: k }
  | loop c s => do
    return { m with todo := if (← c.eval [] m.memory) = 0 then k else s :: loop c s :: k }
  | goto l => .ok { m with todo := p.at l }
  | gosub l => .ok { m with todo := p.at l, calls := k :: m.calls }
  | ret => match m.calls with
    | [] => .error .noCall
    | k :: cs => .ok { m with todo := k, calls := cs }
  | stop => .ok { m with todo := [] }

structure State (p : Program) where
  conf   : Conf
  status : Status

/-- The next state, if there is one. The program stops when nothing is left to do, also after a `GOSUB`
that has not returned. -/
def next (s : State p) : Option (State p) :=
  match s.status with
  | .running => match s.conf.todo with
    | [] => some ⟨s.conf, .halted⟩
    | i :: k => match i.next p s.conf k with
      | .ok m => some ⟨m, .running⟩
      | .error w => some ⟨s.conf, .trapped w⟩
  | _ => none

instance : Language (State p) where
  Step s s'   := next s = some s'
  Final s     := s.status ≠ .running
  final_stops := by
    intro s s' h h'
    unfold next at h'
    split at h'
    · next h1 => exact h h1
    · cases h'
  det h h'    := Option.some.inj (h.symm.trans h')

/-- How a program begins. -/
def start (p : Program) : State p := ⟨{ todo := [p.body] }, .running⟩

/-! ## The programs that make sense

These rules are for the compiler to check. -/

/-- The expressions of basal. -/
def plain : Exp → Bool
  | .num n => -2 ^ 31 ≤ n ∧ n < 2 ^ 31
  | .mem a => a < memorySize
  | .neg e => plain e
  | .bin _ a b | .rel _ a b => plain a && plain b
  | .loc _ | .elt _ _ => false

def Program.has (p : Program) (l : Nat) : Bool := (p.body.find l []).isSome

def Stmt.ok (p : Program) : Stmt → Bool
  | skip | label _ | text _ | ret | stop => true
  | set a e => a < memorySize && plain e
  | print e | put e => plain e
  | seq s t => s.ok p && t.ok p
  | when c s | loop c s => plain c && s.ok p
  | ite c s t => plain c && s.ok p && t.ok p
  | goto l | gosub l => p.has l

/-- Constants have 32 bits, the variables have room in memory, and the labels that are used exist. If a
label is there twice, the first one counts, but the reader refuses such a program. -/
def Program.Ok (p : Program) : Prop := p.body.ok p = true

instance (p : Program) : Decidable p.Ok := inferInstanceAs (Decidable (_ = _))

/-! ## The compiler -/

/-- The number of words in the code. -/
def Stmt.size : Stmt → Nat
  | skip | label _ => 0
  | set _ e => e.size + 3
  | print e => e.size + 1
  | put e => e.size + 4
  | text bs => 3 * bs.length
  | seq s t => s.size + t.size
  | when c s => c.size + 2 + s.size
  | ite c s t => c.size + 2 + s.size + 2 + t.size
  | loop c s => c.size + 2 + s.size + 2
  | goto _ => 2
  | gosub _ => 4
  | ret => 3
  | stop => 1

/-- Where label `l` is, if it is in `s`, and `s` stands at position `i`. -/
def Stmt.pos (l : Nat) (i : Nat) : Stmt → Option Nat
  | label l' => if l' = l then some i else none
  | seq s t => match s.pos l i with
    | some r => some r
    | none => t.pos l (i + s.size)
  | when c s | loop c s => s.pos l (i + c.size + 2)
  | ite c s t => match s.pos l (i + c.size + 2) with
    | some r => some r
    | none => t.pos l (i + c.size + 2 + s.size + 2)
  | _ => none

/-- Code that is to stand at position `i`. Label `l` is at `pos l`, and the code that writes a number
without ending the line is at `lib`. -/
def Stmt.code (pos : Nat → Nat) (lib : Nat) (i : Nat) : Stmt → List Int
  | skip | label _ => []
  | set a e => [Op.push.code, ↑a] ++ e.code ++ [Op.storem.code]
  | print e => e.code ++ [Op.print.code]
  | put e => e.code ++ [Op.call.code, lib, 1, Op.drop.code]
  | text bs => bs.flatMap fun b => [Op.push.code, b.toNat, Op.emit.code]
  | seq s t => s.code pos lib i ++ t.code pos lib (i + s.size)
  | when c s =>
    let yes := i + c.size + 2
    c.code ++ [Op.jz.code, ↑(yes + s.size)] ++ s.code pos lib yes
  | ite c s t =>
    let yes := i + c.size + 2
    let no := yes + s.size + 2
    c.code ++ [Op.jz.code, ↑no] ++ s.code pos lib yes ++ [Op.jmp.code, ↑(no + t.size)] ++ t.code pos lib no
  | loop c s =>
    let yes := i + c.size + 2
    c.code ++ [Op.jz.code, ↑(yes + s.size + 2)] ++ s.code pos lib yes ++ [Op.jmp.code, ↑i]
  | goto l => [Op.jmp.code, pos l]
  | gosub l => [Op.call.code, pos l, 0, Op.drop.code]
  | ret => [Op.push.code, 0, Op.ret.code]
  | stop => [Op.halt.code]

/-- Writes a number. The machine can only print a number with the end of the line after it. -/
def putCode (i : Nat) : List Int :=
  [Op.load.code, 0, Op.push.code, 0, Op.lt.code, Op.jz.code, ↑(i + 14),
    Op.push.code, 45, Op.emit.code, Op.load.code, 0, Op.jmp.code, ↑(i + 19),
    -- i + 14: the digits are taken from a negative number, since -2147483648 has no positive partner
    Op.push.code, 0, Op.load.code, 0, Op.sub.code,
    -- i + 19
    Op.call.code, ↑(i + 23), 1, Op.ret.code]

/-- Writes the digits of a number that is not positive. -/
def digitsCode (i : Nat) : List Int :=
  [Op.load.code, 0, Op.push.code, -9, Op.lt.code, Op.jz.code, ↑(i + 16),
    Op.load.code, 0, Op.push.code, 10, Op.div.code, Op.call.code, ↑i, 1, Op.drop.code,
    -- i + 16
    Op.push.code, 48, Op.push.code, 0, Op.load.code, 0, Op.push.code, 10, Op.mod.code, Op.sub.code,
    Op.add.code, Op.emit.code, Op.push.code, 0, Op.ret.code]

/-- The code that writes a number is only there if some statement uses it. -/
def Stmt.puts : Stmt → Bool
  | put _ => true
  | seq s t | ite _ s t => s.puts || t.puts
  | when _ s | loop _ s => s.puts
  | _ => false

def Program.pos (p : Program) (l : Nat) : Nat := (p.body.pos l 0).getD 0

/-- Where the code that writes a number begins. -/
def Program.lib (p : Program) : Nat := p.body.size + 1

def Program.compile (p : Program) : Array Int :=
  (p.body.code p.pos p.lib 0 ++ [Op.halt.code] ++
    if p.body.puts then putCode p.lib ++ digitsCode (p.lib + 23) else []).toArray

@[simp] theorem length_text (bs : List UInt8) :
    (bs.flatMap fun b => [Op.push.code, (b.toNat : Int), Op.emit.code]).length = 3 * bs.length := by
  induction bs <;> simp_all <;> omega

@[simp] theorem Stmt.length_code (s : Stmt) {pos : Nat → Nat} : (s.code pos lib i).length = s.size := by
  induction s generalizing i with
  | text bs => exact length_text bs
  | _ => simp_all [code, size] <;> omega

theorem Program.has_body (p : Program) :
    Enkel.Has p.compile.toList 0 (p.body.code p.pos p.lib 0 ++ [Op.halt.code]) :=
  Enkel.Has.left (Enkel.Has.all (l := p.compile.toList))

theorem Program.has_lib (p : Program) (h : p.body.puts) :
    Enkel.Has p.compile.toList p.lib (putCode p.lib ++ digitsCode (p.lib + 23)) := by
  have := Enkel.Has.all (l := p.compile.toList)
  simpa [h, lib] using Enkel.Has.right (n := p.body.size + 1) this (by simp)

/-! ## How a number is written -/

/-- What is written is what one expects. -/
theorem decimal_eq (v : Int) : (decimal v).reverse.map (Char.ofNat ·.toNat) = (toString v).toList := by
  have key (n : Nat) : (digits n).reverse.map (Char.ofNat ·.toNat) = Nat.toDigits 10 n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      unfold digits
      split
      · next h =>
        rw [Nat.toDigits_of_lt_base h]
        have : ∀ n < 10, [Char.ofNat (UInt8.ofNat (48 + n)).toNat] = [Nat.digitChar n] := by decide
        exact this n h
      · next h =>
        have : ∀ n < 10, Char.ofNat (UInt8.ofNat (48 + n)).toNat = Nat.digitChar n := by decide
        rw [List.reverse_cons, List.map_append, ih _ (by omega), Nat.toDigits_of_base_le (n := n) (by omega) (by omega)]
        simp only [List.map_cons, List.map_nil]
        rw [this _ (Nat.mod_lt _ (by omega))]
  unfold decimal
  simp only [List.reverse_append, List.map_append, key]
  cases v with
  | ofNat n => simp [toString, Int.repr, Nat.repr, show ¬ (n : Int) < 0 by omega]
  | negSucc n => simp [toString, Int.repr, Nat.repr, Int.negSucc_lt_zero]

end Proof.Basal
