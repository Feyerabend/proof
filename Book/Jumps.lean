import Book.Loops
import While.Proof.Compile

/-!
# From While to a stack machine

The code of chapter 6 of the book: the code of the division, a program that has
no code at all, a loop with a jump that goes one step wrong, and what a yes from
the checker gives for the code. The compiler and its proof are in
`While/Proof/Compile.lean`.
-/

open Proof Proof.While
open Proof.Stack (Instr)

namespace Book.Jumps

open Book.Loops (body loop divide store read)

variable {σ σ' : Store}

/-! ## The code -/

def writeInstr : Instr → String
  | .push n  => s!"push {n}"
  | .load x  => s!"load {x}"
  | .store x => s!"store {x}"
  | .op .add => "add"
  | .op .sub => "sub"
  | .op .mul => "mul"
  | .op .le  => "le"
  | .op .eq  => "eq"
  | .jump j  => s!"jump {j}"
  | .jumpz j => s!"jumpz {j}"

/-- The code with the position before each instruction. -/
def list (code : List Instr) : IO Unit :=
  for (x, i) in code.zipIdx do
    let n := toString i
    IO.println (n ++ "".pushn ' ' (5 - n.length) ++ writeInstr x)

/--
info: 0    push 0
1    store q
2    load a
3    store r
4    load b
5    load r
6    le
7    jumpz 17
8    load r
9    load b
10   sub
11   store r
12   load q
13   push 1
14   add
15   store q
16   jump 4
-/
#guard_msgs in
#eval list divide.compile

/-- The values of some variables when the machine is done, if it is done after
at most 1000 steps. -/
def machine (xs : List Name) (code : List Instr) (σ : Store) :
    Option (List Int) :=
  (Stack.run 1000 (⟨0, [], σ⟩ : Stack.State code)).map
    fun m => xs.map m.store

/-- info: some [3, 2] -/
#guard_msgs in
#eval machine ["q", "r"] divide.compile (store [("a", 17), ("b", 5)])

/-- info: none -/
#guard_msgs in
#eval machine ["q", "r"] divide.compile (store [("a", 17), ("b", 0)])

/-! ## Steps without code -/

/-- `skip; skip` takes a step, and its code is empty. -/
theorem nothing : (Com.seq .skip .skip).compile = [] := rfl

/-- So the machine cannot carry out the program in the sense of chapter 3. When
the machine is done, the program is to be done too, and it is not. -/
theorem not_step_by_step {R : Stack.State [] → State → Prop}
    (sim : Simulation (Stack.State []) State R) :
    ¬ R ⟨0, [], σ⟩ (Com.seq .skip .skip, σ) := by
  intro start
  have stopped : ∀ m',
      ¬ Language.Step (⟨0, [], σ⟩ : Stack.State []) m' := by
    intro m' step
    cases step <;> simp_all
  have done := (sim.stop start stopped).2
  cases done

/-! ## A jump that goes wrong -/

/-- `while not true do skip end` -/
def never : Com := .loop (.not .tt) .tt none .skip

/--
info: 0    push 1
1    push 1
2    sub
3    jumpz 5
4    jump 0
-/
#guard_msgs in
#eval list never.compile

/-- The same code with `jumpz 4` for `jumpz 5`. -/
def wrong : List Instr :=
  [.push 1, .push 1, .op .sub, .jumpz 4, .jump 0]

/-- The states it goes round in. -/
def Round (σ : Store) (m : Stack.State wrong) : Prop :=
  m = ⟨0, [], σ⟩ ∨ m = ⟨1, [1], σ⟩ ∨ m = ⟨2, [1, 1], σ⟩ ∨
    m = ⟨3, [0], σ⟩ ∨ m = ⟨4, [], σ⟩

theorem round_kept {m m' : Stack.State wrong}
    (step : Language.Step m m') (h : Round σ m) : Round σ m' := by
  have step := Stack.next_complete step
  rcases h with rfl | rfl | rfl | rfl | rfl <;> cases step <;>
    simp [Round, Stack.Op.eval]

/-- The program halts at once, and this code never does. -/
theorem wrong_loops (m : Stack.State wrong) :
    ¬ Ev (⟨0, [], σ⟩ : Stack.State wrong) m := by
  intro ⟨done, run⟩
  have round := run.keeps round_kept (.inl rfl : Round σ _)
  rcases round with rfl | rfl | rfl | rfl | rfl <;> cases done

/-! ## From the checker to the code -/

def divideFile : Spec := read (include_str "programs/divide.while")

theorem divide_code (start : 0 ≤ σ "a") (positive : 0 < σ "b") :
    ∃ σ', Ev (divideFile.body.start σ) (divideFile.body.stop σ') ∧
      divideFile.post.eval σ' = true := by
  have yes : divideFile.check = true := by decide +kernel
  have measured : divideFile.body.total = true := by decide +kernel
  have pre : divideFile.pre.eval σ = true := by
    have : divideFile.pre =
      .and (.le (.lit 0) (.var "a")) (.lt (.lit 0) (.var "b")) := by
      decide +kernel
    rw [this]
    simp only [Cond.eval, Exp.eval, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨decide_eq_true start, decide_eq_false (by omega)⟩
  obtain ⟨σ', run, promise⟩ := check_total yes measured pre
  exact ⟨σ', compile_iff.1 run, promise⟩

end Book.Jumps
