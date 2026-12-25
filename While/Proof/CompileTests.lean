import While.Proof.Compile
import While.Proof.CheckerTests

/-!
# Compiled programs

The code of the programs in `CheckerTests.lean` gives the same answers as they do. Then come machines
that are stuck, which no compiled program is.
-/

namespace Proof.While.Tests

open Stack (Instr)

/-- Runs the code of a program and gives the values of some variables at the end. -/
def machine (p : Spec) (vs : List (Name × Int)) (xs : List Name) : Option (List Int) :=
  (Stack.run 10000 (p.body.start (store vs))).map fun m => xs.map m.store

/-- The program and its code give this answer. -/
def both (p : Spec) (vs : List (Name × Int)) (xs : List Name) (r : Option (List Int)) : Bool :=
  answer p vs xs = r && machine p vs xs = r

#guard both max [("a", 3), ("b", 8)] ["r"] (some [8])
#guard both swap [("x", 3), ("y", 8)] ["x", "y"] (some [8, 3])
#guard both sum [("n", 10)] ["s"] (some [55])
#guard both product [("a", 6), ("b", -7)] ["r"] (some [-42])
#guard both divide [("a", 17), ("b", 5)] ["q", "r"] (some [3, 2])
#guard both root [("n", 80)] ["r"] (some [8])
#guard both nested [("n", 7)] ["s"] (some [49])
#guard both euclid [("a", 84), ("b", 36)] ["x"] (some [12])
#guard both forever [] [] none
#guard both divideByZero [("a", 1)] ["r"] none

/-- `while 1 <= x do x := x - 1` -/
example : (Com.loop (.le (.lit 1) (.var "x")) .tt none
      (.assign "x" (.sub (.var "x") (.lit 1)))).compile =
    [.push 1, .load "x", .op .le, .jumpz 9,
     .load "x", .push 1, .op .sub, .store "x", .jump 0] := rfl

/-- What a yes from the checker gives for the code: it ends, with a quotient and a remainder. -/
theorem divide_code (σ : Store) (ha : 0 ≤ σ "a") (hb : 0 < σ "b") :
    ∃ σ', Ev (divide.body.start σ) (divide.body.stop σ') ∧
      σ' "a" = σ' "q" * σ' "b" + σ' "r" ∧ 0 ≤ σ' "r" ∧ σ' "r" < σ' "b" ∧
      σ' "a" = σ "a" ∧ σ' "b" = σ "b" :=
  have ⟨σ', e, h⟩ := divide_ok σ ha hb
  ⟨σ', compile_iff.1 e, h⟩

/-! ## Stuck machines -/

/-- Not done, and without a next step. -/
def stuck (code : List Instr) : Bool :=
  let m : Stack.State code := ⟨0, [], fun _ => 0⟩
  m.pos != code.length && (Stack.next m).isNone

#guard stuck [.op .add]
#guard stuck [.store "x"]
#guard stuck [.jumpz 0]
#guard Stack.run 100 (⟨0, [], fun _ => 0⟩ : Stack.State [.jump 7]) |>.isNone

end Proof.While.Tests
