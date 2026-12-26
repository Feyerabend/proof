import Grow.Proof.Machine

/-!
# enkel/0

A small language in the family of PL/0 and Pascal, from chapter 10 of *Growing a Machine*, and its
compiler to the machine in `Grow/Proof/Machine.lean`. A program has global variables and arrays,
procedures with arguments and local variables, and a main statement.

The program is here a tree in which the names have been looked up. A constant is a number, a global
variable an address in memory, a local variable its number in the call, and a procedure its number in
the program. An element of an array with a constant index is an address too. `Enkel/Check/` reads the
text of a program into this form.

`next` says what a program does. As in the book, an index is not checked against the size of the array:
`A.i` is what is at the address that comes out, and it is an error only if there is no such address.
The language says nothing about how much room there is for calls, so here there is no limit.

`Compile.lean` shows that the code does what the program does, and `Verifier.lean` that the
verifier accepts it.
-/

namespace Proof.Enkel
open Std Grow

/-! ## The language -/

inductive BinOp
  | add | sub | mul | div | mod | and | or | xor
  deriving DecidableEq, Repr

inductive Rel
  | eq | ne | lt | gt | le | ge
  deriving DecidableEq, Repr

inductive Exp
  | num (n : Int)
  /-- Local variable `k` of the call. The arguments come first. -/
  | loc (k : Nat)
  /-- What is in memory at `a`. -/
  | mem (a : Nat)
  /-- Element `i` of the array that begins at `a`. -/
  | elt (a : Nat) (i : Exp)
  | neg (e : Exp)
  | bin (o : BinOp) (a b : Exp)
  | rel (o : Rel) (a b : Exp)
  deriving Repr, Inhabited

inductive Stmt
  | skip
  | setLoc (k : Nat) (e : Exp)
  | setMem (a : Nat) (e : Exp)
  | setElt (a : Nat) (i e : Exp)
  /-- Calls procedure `j`. -/
  | call (j : Nat) (args : List Exp)
  | seq (s t : Stmt)
  /-- `if` without `else`. -/
  | when (c : Exp) (s : Stmt)
  | ite (c : Exp) (s t : Stmt)
  | loop (c : Exp) (s : Stmt)
  /-- `do s while c` -/
  | doLoop (s : Stmt) (c : Exp)
  | ret
  /-- `return e` -/
  | give (e : Exp)
  | print (e : Exp)
  | emit (e : Exp)
  deriving Repr, Inhabited

structure Proc where
  params : Nat
  /-- The local variables that are not arguments. -/
  locals : Nat
  body   : Stmt
  deriving Repr, Inhabited

structure Program where
  procs : List Proc
  body  : Stmt
  deriving Repr

/-! ## What a program does -/

abbrev Memory := TreeMap Nat Int

/-- What is at an address. It is 0 if nothing has been stored there. -/
def fetch (μ : Memory) (a : Int) : Except Why Int :=
  if 0 ≤ a ∧ a < memorySize then .ok (μ.getD a.toNat 0) else .error .noAddress

def store (μ : Memory) (a v : Int) : Except Why Memory :=
  if 0 ≤ a ∧ a < memorySize then .ok (μ.insert a.toNat v) else .error .noAddress

/-- Numbers have 32 bits, and division rounds towards zero. -/
def BinOp.eval (a b : Int) : BinOp → Except Why Int
  | add => .ok (wrap (a + b))
  | sub => .ok (wrap (a - b))
  | mul => .ok (wrap (a * b))
  | div => if b = 0 then .error .zero else .ok (wrap (a.tdiv b))
  | mod => if b = 0 then .error .zero else .ok (wrap (a - b * a.tdiv b))
  | and => .ok (bits (· &&& ·) a b)
  | or  => .ok (bits (· ||| ·) a b)
  | xor => .ok (bits (· ^^^ ·) a b)

def Rel.holds (a b : Int) : Rel → Bool
  | eq => a = b
  | ne => a ≠ b
  | lt => a < b
  | gt => a > b
  | le => a ≤ b
  | ge => a ≥ b

/-- The value of an expression, with the local variables `ls` and the memory `μ`. -/
def Exp.eval (ls : List Int) (μ : Memory) : Exp → Except Why Int
  | num n     => .ok n
  | loc k     => .ok (ls.getD k 0)
  | mem a     => fetch μ a
  | elt a i   => do fetch μ (wrap (a + (← i.eval ls μ)))
  | neg e     => do return wrap (0 - (← e.eval ls μ))
  | bin o a b => do o.eval (← a.eval ls μ) (← b.eval ls μ)
  | rel o a b => do return bit (o.holds (← a.eval ls μ) (← b.eval ls μ))

/-- The values of the arguments, from left to right. -/
def evalAll (ls : List Int) (μ : Memory) : List Exp → Except Why (List Int)
  | [] => .ok []
  | e :: es => do return (← e.eval ls μ) :: (← evalAll ls μ es)

/-- What is left to do in a call. -/
inductive Item
  | run (s : Stmt)
  /-- The condition at the end of `do s while c`. -/
  | test (s : Stmt) (c : Exp)
  deriving Repr

structure Conf where
  todo   : List Item
  /-- The local variables of the current call. -/
  locs   : List Int := []
  /-- What the callers have left to do, and their local variables,
  the latest first. -/
  calls  : List (List Item × List Int) := []
  memory : Memory := {}
  /-- What has been printed, the latest first. -/
  out    : List Out := []

/-- Procedure `j`. A program that is `Ok` calls no other procedures than those it has. -/
def Program.proc (p : Program) (j : Nat) : Proc := p.procs.getD j default

/-- Does `i`, or its first step. `k` is what is left to do after it. -/
def Item.next (p : Program) (m : Conf) (k : List Item) : Item → Except Why Conf
  | .run .skip => .ok { m with todo := k }
  | .run (.setLoc j e) => do
    return { m with todo := k, locs := m.locs.set j (← e.eval m.locs m.memory) }
  | .run (.setMem a e) => do
    let v ← e.eval m.locs m.memory
    return { m with todo := k, memory := ← store m.memory a v }
  | .run (.setElt a i e) => do
    let i ← i.eval m.locs m.memory
    let v ← e.eval m.locs m.memory
    return { m with todo := k, memory := ← store m.memory (wrap (a + i)) v }
  | .run (.call j args) => do
    let vs ← evalAll m.locs m.memory args
    let q := p.proc j
    return { m with
      todo := [.run q.body], locs := vs ++ .replicate q.locals 0, calls := (k, m.locs) :: m.calls }
  | .run (.seq s t) => .ok { m with todo := .run s :: .run t :: k }
  | .run (.when c s) => do
    return { m with todo := if (← c.eval m.locs m.memory) = 0 then k else .run s :: k }
  | .run (.ite c s t) => do
    return { m with todo := if (← c.eval m.locs m.memory) = 0 then .run t :: k else .run s :: k }
  | .run (.loop c s) => do
    return { m with
      todo := if (← c.eval m.locs m.memory) = 0 then k else .run s :: .run (.loop c s) :: k }
  | .run (.doLoop s c) => .ok { m with todo := .run s :: .test s c :: k }
  | .test s c => do
    return { m with todo := if (← c.eval m.locs m.memory) = 0 then k else .run (.doLoop s c) :: k }
  | .run .ret => .ok { m with todo := [] }
  /- The value of the latest `return` with a value is at address 0, in the variable `rval`. -/
  | .run (.give e) => do
    let v ← e.eval m.locs m.memory
    return { m with todo := [], memory := ← store m.memory 0 v }
  | .run (.print e) => do
    return { m with todo := k, out := .number (← e.eval m.locs m.memory) :: m.out }
  | .run (.emit e) => do
    let v ← e.eval m.locs m.memory
    if 0 ≤ v ∧ v ≤ 255 then .ok { m with todo := k, out := .byte (.ofNat v.toNat) :: m.out }
    else .error .notCharacter

structure State (p : Program) where
  conf   : Conf
  status : Status

/-- The next state, if there is one. -/
def next (s : State p) : Option (State p) :=
  match s.status with
  | .running => match s.conf.todo, s.conf.calls with
    | [], [] => some ⟨s.conf, .halted⟩
    | [], (k, ls) :: cs => some ⟨{ s.conf with todo := k, locs := ls, calls := cs }, .running⟩
    | i :: k, _ => match i.next p s.conf k with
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
def start (p : Program) : State p := ⟨{ todo := [.run p.body] }, .running⟩

/-! ## The programs that make sense

These rules are for the compiler to check. `n` is the number of local variables. -/

def Exp.ok (n : Nat) : Exp → Bool
  | num _ | mem _ => true
  | loc k => k < n
  | elt _ e | neg e => e.ok n
  | bin _ a b | rel _ a b => a.ok n && b.ok n

def Stmt.ok (p : Program) (n : Nat) : Stmt → Bool
  | skip | ret => true
  | setLoc k e => k < n && e.ok n
  | setMem _ e | give e | print e | emit e => e.ok n
  | setElt _ i e => i.ok n && e.ok n
  | call j args => j < p.procs.length && args.length == (p.proc j).params && args.all (·.ok n)
  | seq s t => s.ok p n && t.ok p n
  | when c s | loop c s | doLoop s c => c.ok n && s.ok p n
  | ite c s t => c.ok n && s.ok p n && t.ok p n

/-- Only local variables and procedures that exist are used, and every procedure is called with the
right number of arguments. -/
def Program.Ok (p : Program) : Prop :=
  p.body.ok p 0 = true ∧ ∀ q ∈ p.procs, q.body.ok p (q.params + q.locals) = true

instance (p : Program) : Decidable p.Ok := inferInstanceAs (Decidable (_ ∧ _))

/-! ## The compiler -/

/-- The code of an instruction. -/
def _root_.Proof.Grow.Op.code (o : Op) : Int := (Op.all.idxOf o : Nat)

def BinOp.op : BinOp → Op
  | add => .add | sub => .sub | mul => .mul | div => .div | mod => .mod
  | and => .and | or => .or | xor => .xor

/-- The machine has only `LT` and `EQ`. -/
def Rel.code : Rel → List Int
  | eq => [Op.eq.code]
  | ne => [Op.eq.code, Op.push.code, 0, Op.eq.code]
  | lt => [Op.lt.code]
  | gt => [Op.swap.code, Op.lt.code]
  | le => [Op.swap.code, Op.lt.code, Op.push.code, 0, Op.eq.code]
  | ge => [Op.lt.code, Op.push.code, 0, Op.eq.code]

/-- Code that leaves the value on the stack. -/
def Exp.code : Exp → List Int
  | num n     => [Op.push.code, n]
  | loc k     => [Op.load.code, k]
  | mem a     => [Op.push.code, a, Op.loadm.code]
  | elt a i   => [Op.push.code, ↑a] ++ i.code ++ [Op.add.code, Op.loadm.code]
  | neg e     => [Op.push.code, 0] ++ e.code ++ [Op.sub.code]
  | bin o a b => a.code ++ b.code ++ [o.op.code]
  | rel o a b => a.code ++ b.code ++ o.code

def Rel.size : Rel → Nat
  | eq | lt => 1
  | gt => 2
  | ne | ge => 4
  | le => 5

/-- The number of words in the code. -/
def Exp.size : Exp → Nat
  | num _ | loc _ => 2
  | mem _ => 3
  | elt _ i => i.size + 4
  | neg e => e.size + 3
  | bin _ a b => a.size + b.size + 1
  | rel o a b => a.size + b.size + o.size

def codeAll (es : List Exp) : List Int := (es.map Exp.code).flatten

def sizeAll (es : List Exp) : Nat := (es.map Exp.size).sum

/-- What the code does last. The main program stops, and a procedure returns. What a call leaves is not
used, but the machine wants a value. -/
def finish (main : Bool) : List Int :=
  if main then [Op.halt.code] else [Op.push.code, 0, Op.ret.code]

def finishSize (main : Bool) : Nat := if main then 1 else 3

def Stmt.size (main : Bool) : Stmt → Nat
  | skip => 0
  | setLoc _ e => e.size + 2
  | setMem _ e => e.size + 3
  | setElt _ i e => i.size + e.size + 4
  | call _ args => sizeAll args + 4
  | seq s t => s.size main + t.size main
  | when c s => c.size + 2 + s.size main
  | ite c s t => c.size + 2 + s.size main + 2 + t.size main
  | loop c s => c.size + 2 + s.size main + 2
  | doLoop s c => s.size main + c.size + 5
  | ret => finishSize main
  | give e => e.size + 3 + finishSize main
  | print e | emit e => e.size + 1

/-- Code that is to stand at position `i`. Procedure `j` is at position `at j`. -/
def Stmt.code (pos : Nat → Nat) (main : Bool) (i : Nat) : Stmt → List Int
  | skip => []
  | setLoc k e => e.code ++ [Op.store.code, k]
  | setMem a e => [Op.push.code, ↑a] ++ e.code ++ [Op.storem.code]
  | setElt a j e => [Op.push.code, ↑a] ++ j.code ++ [Op.add.code] ++ e.code ++ [Op.storem.code]
  | call j args => codeAll args ++ [Op.call.code, pos j, args.length, Op.drop.code]
  | seq s t => s.code pos main i ++ t.code pos main (i + s.size main)
  | when c s =>
    let yes := i + c.size + 2
    c.code ++ [Op.jz.code, ↑(yes + s.size main)] ++ s.code pos main yes
  | ite c s t =>
    let yes := i + c.size + 2
    let no := yes + s.size main + 2
    c.code ++ [Op.jz.code, ↑no] ++ s.code pos main yes ++
      [Op.jmp.code, ↑(no + t.size main)] ++ t.code pos main no
  | loop c s =>
    let yes := i + c.size + 2
    c.code ++ [Op.jz.code, ↑(yes + s.size main + 2)] ++ s.code pos main yes ++ [Op.jmp.code, ↑i]
  | doLoop s c =>
    s.code pos main i ++ c.code ++ [Op.push.code, 0, Op.eq.code, Op.jz.code, ↑i]
  | ret => finish main
  | give e => [Op.push.code, 0] ++ e.code ++ [Op.storem.code] ++ finish main
  | print e => e.code ++ [Op.print.code]
  | emit e => e.code ++ [Op.emit.code]

/-- Code that pushes `n` zeros, for the local variables. -/
def zeros (n : Nat) : List Int := (List.replicate n [Op.push.code, 0]).flatten

def Proc.size (q : Proc) : Nat := 2 * q.locals + q.body.size false + 3

def Proc.code (pos : Nat → Nat) (i : Nat) (q : Proc) : List Int :=
  zeros q.locals ++ q.body.code pos false (i + 2 * q.locals) ++ finish false

/-- Procedures, one after the other from position `i`. -/
def procsCode (pos : Nat → Nat) : Nat → List Proc → List Int
  | _, [] => []
  | i, q :: qs => q.code pos i ++ procsCode pos (i + q.size) qs

/-- Where procedure `j` begins. -/
def Program.pos (p : Program) (j : Nat) : Nat :=
  p.body.size true + 1 + ((p.procs.take j).map Proc.size).sum

/-- The main program first, and then the procedures in order. -/
def Program.compile (p : Program) : Array Int :=
  (p.body.code p.pos true 0 ++ [Op.halt.code] ++ procsCode p.pos (p.body.size true + 1) p.procs).toArray

/-! ## Code inside code -/

/-- `is` stands at position `i` in `l`. -/
def Has (l : List α) (i : Nat) (is : List α) : Prop :=
  ∀ k x, is[k]? = some x → l[i + k]? = some x

section
variable {l is js : List α} {i : Nat}

theorem Has.head (h : Has l i (x :: is)) : l[i]? = some x := h 0 x rfl

theorem Has.tail (h : Has l i (x :: is)) : Has l (i + 1) is := fun k y hy => by
  have := h (k + 1) y (by simpa using hy)
  rwa [← Nat.add_assoc, Nat.add_right_comm] at this

theorem Has.left (h : Has l i (is ++ js)) : Has l i is := fun k y hy => by
  have ⟨hk, _⟩ := List.getElem?_eq_some_iff.1 hy
  exact h k y (by rwa [List.getElem?_append_left hk])

theorem Has.right (h : Has l i (is ++ js)) (e : is.length = n) : Has l (i + n) js := fun k y hy => by
  subst e
  have := h (is.length + k) y (by rwa [List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left])
  rwa [← Nat.add_assoc] at this

theorem Has.all : Has l 0 l := fun k x h => by simpa using h

theorem Has.to (h : Has l i is) (e : i = j) : Has l j is := e ▸ h

theorem Has.append (h : Has l i is) (h' : Has l (i + is.length) js) : Has l i (is ++ js) := by
  intro k x hk
  by_cases hl : k < is.length
  · exact h k x (by rwa [List.getElem?_append_left hl] at hk)
  · rw [List.getElem?_append_right (by omega)] at hk
    have := h' _ x hk
    rwa [show i + is.length + (k - is.length) = i + k by omega] at this
end

@[simp] theorem Rel.length_code (o : Rel) : o.code.length = o.size := by cases o <;> rfl

@[simp] theorem Exp.length_code (e : Exp) : e.code.length = e.size := by
  induction e <;> simp_all [code, size] <;> omega

@[simp] theorem length_codeAll (es : List Exp) : (codeAll es).length = sizeAll es := by
  induction es <;> simp_all [codeAll, sizeAll]

@[simp] theorem length_finish : (finish main).length = finishSize main := by cases main <;> rfl

@[simp] theorem Stmt.length_code (s : Stmt) : (s.code pos main i).length = s.size main := by
  induction s generalizing i <;> simp_all [code, size] <;> omega

@[simp] theorem length_zeros : (zeros n).length = 2 * n := by simp [zeros]; omega

@[simp] theorem Proc.length_code (q : Proc) : (q.code pos i).length = q.size := by
  simp [code, size, finishSize]; omega

/-- In a list of parts, each part is where `pos` says. -/
theorem procs_has {l : List α} {f : Nat → Proc → List α} {g : Nat → List Proc → List α}
    (hf : ∀ i q, (f i q).length = q.size) (hg : ∀ i q qs, g i (q :: qs) = f i q ++ g (i + q.size) qs)
    {i : Nat} {qs : List Proc} (h : Has l i (g i qs)) (hj : qs[j]? = some q) :
    Has l (i + ((qs.take j).map Proc.size).sum) (f (i + ((qs.take j).map Proc.size).sum) q) := by
  induction qs generalizing i j with
  | nil => cases hj
  | cons r qs ih =>
    rw [hg] at h
    cases j with
    | zero => cases hj; simpa using h.left
    | succ j => simpa [Nat.add_assoc] using ih (h.right (hf _ _)) hj

theorem Program.has_main (p : Program) :
    Has p.compile.toList 0 (p.body.code p.pos true 0 ++ finish true) := by
  have := Has.all (l := p.compile.toList)
  exact Has.left this

theorem Program.has_proc (p : Program) (h : p.procs[j]? = some q) :
    Has p.compile.toList (p.pos j) (q.code p.pos (p.pos j)) := by
  have := Has.all (l := p.compile.toList)
  refine procs_has (g := procsCode p.pos) (fun _ q => q.length_code) (fun _ _ _ => rfl) ?_ h
  simpa using Has.right (n := p.body.size true + 1) this (by simp)

end Proof.Enkel
