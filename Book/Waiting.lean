import Book.Stuck
import Lark.Proof.CEK

/-!
# Another way to run it

The code of chapter 15 of the book: Lark's CEK machine, with its state
written out step by step, what it costs to run a program in two ways, and
what follows from the proof that the two give the same answers. The machine
and the proof are in `Lark/Proof/CEK.lean`.
-/

open Proof Proof.Lark

namespace Book.Waiting
open Book.Stuck

/-! ## Writing programs out -/

/-- Numbers are called x, y, z from the outside in, and functions f, g, h. -/
def nameOf : (g : Ctx) → Var g t → String
  | s :: g, .here =>
    let isFn : Ty → Bool := fun | .fn _ _ => true | _ => false
    let place := (g.filter (isFn · == isFn s)).length
    (if isFn s then ["f", "g", "h"] else ["x", "y", "z"]).getD place "?"
  | _ :: g, .there v => nameOf g v

/-- The sign for a function on numbers, found by trying it. -/
def sign (f : Int → Int → Int) : String :=
  if f 7 2 = 9 then "+" else if f 7 2 = 5 then "-" else "?"

def signCmp (f : Int → Int → Bool) : String :=
  if f 1 1 then "<=" else "<"

/-- The text, and whether it needs brackets inside something else. -/
def parts : Expr g t → String × Bool
  | .litInt n => (toString n, false)
  | .litBool b => (toString b, false)
  | .var v => (nameOf _ v, false)
  | .lam (g := g) (a := a) b =>
    (s!"fn {nameOf (a :: g) .here} => {(parts b).1}", true)
  | .recfn _ => ("sum", false)
  | .app f x => (wrap (parts f) ++ s!"({(parts x).1})", false)
  | .arith f x y => (s!"{wrap (parts x)} {sign f} {wrap (parts y)}", true)
  | .cmp f x y => (s!"{wrap (parts x)} {signCmp f} {wrap (parts y)}", true)
  | .ite c x y =>
    (s!"if {(parts c).1} then {(parts x).1} else {(parts y).1}", true)
  | .letE (g := g) (a := a) e b =>
    (s!"let {nameOf (a :: g) .here} = {(parts e).1} in {(parts b).1}", true)
  | _ => ("?", false)
where
  wrap : String × Bool → String
    | (s, true) => s!"({s})"
    | (s, false) => s

def text (e : Expr g t) : String := (parts e).1

/-! ## What the rules do -/

/-- Print the program after each step. -/
def rules (e : Expr [] t) (limit : Nat := 40) : IO Unit := do
  IO.println (text e)
  match limit, LarkCheck.next e with
  | n + 1, .step e' _ => rules e' n
  | _, _ => return

/--
info: (fn x => fn y => if x < y then y else x)(3)(7)
(fn x => if 3 < x then x else 3)(7)
if 3 < 7 then 7 else 3
if true then 7 else 3
7
-/
#guard_msgs in
#eval rules (max 3 7)

/--
info: sum(2)
if 2 <= 0 then 0 else 2 + sum(2 - 1)
if false then 0 else 2 + sum(2 - 1)
2 + sum(2 - 1)
2 + sum(1)
2 + (if 1 <= 0 then 0 else 1 + sum(1 - 1))
2 + (if false then 0 else 1 + sum(1 - 1))
2 + (1 + sum(1 - 1))
2 + (1 + sum(0))
2 + (1 + (if 0 <= 0 then 0 else 0 + sum(0 - 1)))
2 + (1 + (if true then 0 else 0 + sum(0 - 1)))
2 + (1 + 0)
2 + 1
3
-/
#guard_msgs in
#eval rules (sum 2)

/-- How many parts we go through to find where the next step is. -/
def way : Expr [] t → Nat
  | .app f x | .arith _ f x | .cmp _ f x | .pair f x =>
    1 + if done f then way x else way f
  | .ite c _ _ => 1 + way c
  | .letE e _ | .split e _ | .case e _ _ | .open e _ => 1 + way e
  | .prim _ x | .inl x | .inr x | .con x => 1 + way x
  | _ => 0
where
  done {t : Ty} (e : Expr [] t) : Bool :=
    match LarkCheck.next e with
    | .val _ => true
    | .step _ _ => false

/-- The steps to the answer, and all the parts we went through. -/
def cost (e : Expr [] t) (limit : Nat := 10000) (steps parts : Nat := 0) :
    Nat × Nat :=
  match limit, LarkCheck.next e with
  | n + 1, .step e' _ => cost e' n (steps + 1) (parts + way e)
  | _, _ => (steps, parts)

def costs (l : List Int) : IO Unit :=
  for n in l do
    let (steps, parts) := cost (sum n)
    IO.println s!"sum {n}: {steps} steps, through {parts} parts"

/--
info: sum 10: 53 steps, through 339 parts
sum 20: 103 steps, through 1174 parts
sum 40: 203 steps, through 4344 parts
sum 80: 403 steps, through 16684 parts
-/
#guard_msgs in
#eval costs [10, 20, 40, 80]

/-! ## The machine -/

def valueText : Val t → String
  | .int n => toString n
  | .bool b => toString b
  | .clo ρ _ => "fn" ++ inside (names ρ)
  | .recclo ρ _ => "fn" ++ inside (names ρ)
  | _ => "?"
where
  inside (s : String) : String := if s = "" then "" else s!"[{s}]"
  names {g : Ctx} : Env g → String
    | .nil => ""
    | .cons (t := t) v .nil => s!"{nameOf [t] .here} = {valueText v}"
    | .cons (t := t) (g := h) v ρ =>
      s!"{names ρ}, {nameOf (t :: h) .here} = {valueText v}"

def env (ρ : Env g) : String := valueText.names ρ

/-- What waits, the innermost first. `_` is the value it waits for. -/
def waits : Kont t r → List String
  | .appFn x _ k => s!"_({text x})" :: waits k
  | .appArg f k => s!"{valueText f}(_)" :: waits k
  | .letK _ _ k => "let" :: waits k
  | .iteK _ _ _ k => "if _" :: waits k
  | .arithL f y _ k => s!"_ {sign f} {parts.wrap (parts y)}" :: waits k
  | .arithR f v k => s!"{valueText v} {sign f} _" :: waits k
  | .cmpL f y _ k => s!"_ {signCmp f} {parts.wrap (parts y)}" :: waits k
  | .cmpR f v k => s!"{valueText v} {signCmp f} _" :: waits k
  | .nil => []
  | _ => ["?"]

def pad (s : String) (n : Nat) : String :=
  s ++ "".pushn ' ' (n - s.length)

def line : State r → String
  | .eval e ρ k => pad (pad (text e) 36 ++ env ρ) 51 ++ join (waits k)
  | .ret v k => pad ("-> " ++ valueText v) 51 ++ join (waits k)
where join := String.intercalate "; "

/-- Print each state of the machine. -/
def watch (e : Expr [] r) (limit : Nat := 60) : IO Unit :=
  go limit (State.init e)
where
  go (limit : Nat) (s : State r) : IO Unit := do
    IO.println (line s).trimAsciiEnd.toString
    match limit, s.step with
    | n + 1, some s' => go n s'
    | _, _ => return

/-- The name `x` belongs to the `let`, which is over when 5 comes. -/
def kept : Expr [] .int :=
  .app (.letE (.litInt 2)
    (.lam (a := .int)
      (.arith (· + ·) (.var (.there .here)) (.var .here))))
    (.litInt 5)

/--
info: (let x = 2 in fn y => x + y)(5)
let x = 2 in fn y => x + y                         _(5)
2                                                  let; _(5)
-> 2                                               let; _(5)
fn y => x + y                       x = 2          _(5)
-> fn[x = 2]                                       _(5)
5                                                  fn[x = 2](_)
-> 5                                               fn[x = 2](_)
x + y                               x = 2, y = 5
x                                   x = 2, y = 5   _ + y
-> 2                                               _ + y
y                                   x = 2, y = 5   2 + _
-> 5                                               2 + _
-> 7
-/
#guard_msgs in
#eval watch kept

/-! ## A call -/

theorem call (f : Expr g (.fn a b)) (x : Expr g a) (ρ : Env g)
    (k : Kont b r) :
    (State.eval (.app f x) ρ k).step = some (.eval f ρ (.appFn x ρ k)) := by
  simp only [State.step]

theorem got_function (v : Val (.fn a b)) (x : Expr g a) (ρ : Env g)
    (k : Kont b r) :
    (State.ret v (.appFn x ρ k)).step = some (.eval x ρ (.appArg v k)) := by
  simp only [State.step]

theorem got_argument (v : Val a) (b : Expr (a :: g) t) (ρ : Env g)
    (k : Kont t r) :
    (State.ret v (.appArg (.clo ρ b) k)).step =
      some (.eval b (.cons v ρ) k) := by
  simp only [State.step]

theorem got_argument_rec (v : Val a) (b : Expr (a :: .fn a t :: g) t)
    (ρ : Env g) (k : Kont t r) :
    (State.ret v (.appArg (.recclo ρ b) k)).step =
      some (.eval b (.cons v (.cons (.recclo ρ b) ρ)) k) := by
  simp only [State.step]

/--
error: Type mismatch
  Env.cons f (Env.cons v ρ)
has type
  Env (a.fn t :: a :: g)
but is expected to have type
  Env (a :: a.fn t :: g)
-/
#guard_msgs (whitespace := lax) in
def enterWrong (v : Val a) (f : Val (.fn a t)) (ρ : Env g) :
    Env (a :: .fn a t :: g) :=
  (Env.cons f (Env.cons v ρ) :)

/-- `fn f(f) = f`, called with 7 -/
def shadow : Expr [] .int :=
  .app (.recfn (a := .int) (.var .here)) (.litInt 7)

/-! ## What it costs -/

/-- The answer, the steps, and the most that waited at any time. -/
def run (e : Expr [] .int) (limit : Nat := 100000) : String :=
  go limit (State.init e) 0 0
where
  go (limit : Nat) (s : State .int) (taken most : Nat) : String :=
    let most := Nat.max most (match s with
      | .eval _ _ k | .ret _ k => (waits k).length)
    match limit, s.step with
    | _, none => match s with
      | .ret (.int n) _ => s!"{n} after {taken} steps, at most {most} waiting"
      | _ => "no number"
    | 0, _ => s!"no answer after {taken} steps, at most {most} waiting"
    | n + 1, some s' => go n s' (taken + 1) most

def runs (name : String) (f : Int → Expr [] .int) (l : List Int) :
    IO Unit :=
  for n in l do IO.println s!"{name} {n}: {run (f n)}"

/-- info: "7 after 18 steps, at most 2 waiting" -/
#guard_msgs in
#eval run (max 3 7)

/--
info: sum 10: 55 after 213 steps, at most 12 waiting
sum 20: 210 after 413 steps, at most 22 waiting
sum 40: 820 after 813 steps, at most 42 waiting
sum 80: 3240 after 1613 steps, at most 82 waiting
-/
#guard_msgs in
#eval runs "sum" sum [10, 20, 40, 80]

/-- info: "no answer after 100000 steps, at most 1 waiting" -/
#guard_msgs in
#eval run loop

/-- info: "7 after 6 steps, at most 1 waiting" -/
#guard_msgs in
#eval run shadow

/-- The sum again, with what has been added so far as an argument. -/
def total (n : Int) : Expr [] .int :=
  .app (.app (.recfn (a := .int) (.lam (.ite
      (.cmp Examples.le (.var .here) (.litInt 0))
      (.var (.there .here))
      (.app (.app (.var (.there (.there .here)))
          (.arith (· + ·) (.var (.there .here)) (.var .here)))
        (.arith (· - ·) (.var .here) (.litInt 1))))))
    (.litInt 0)) (.litInt n)

/--
info: total 10: 55 after 268 steps, at most 3 waiting
total 20: 210 after 518 steps, at most 3 waiting
total 40: 820 after 1018 steps, at most 3 waiting
total 80: 3240 after 2018 steps, at most 3 waiting
-/
#guard_msgs in
#eval runs "total" total [10, 20, 40, 80]

/-- What waits when the most does. -/
def longest (e : Expr [] .int) (limit : Nat := 1000) : IO Unit :=
  go limit (State.init e) []
where
  go (limit : Nat) (s : State .int) (most : List String) : IO Unit :=
    let now := match s with | .eval _ _ k | .ret _ k => waits k
    let most := if now.length > most.length then now else most
    match limit, s.step with
    | n + 1, some s' => go n s' most
    | _, _ => IO.println (String.intercalate "; " most)

/-- info: _ - 1; fn(_); 1 + _; 2 + _; 3 + _; 4 + _; 5 + _ -/
#guard_msgs in
#eval longest (sum 5)

/-- info: _ + y; fn(_); _(y - 1) -/
#guard_msgs in
#eval longest (total 5)

/-! ## Which program is it? -/

/-- Print each state with the program it stands for and its `work`. -/
def reads (e : Expr [] r) (limit : Nat := 60) : IO Unit :=
  go limit (State.init e)
where
  go (limit : Nat) (s : State r) : IO Unit := do
    IO.println s!"{pad (toString s.work) 4}{text s.unload}"
    match limit, s.step with
    | n + 1, some s' => go n s'
    | _, _ => return

/--
info: 8   (let x = 2 in fn y => x + y)(5)
7   (let x = 2 in fn y => x + y)(5)
5   (let x = 2 in fn y => x + y)(5)
4   (let x = 2 in fn y => x + y)(5)
5   (fn x => 2 + x)(5)
4   (fn x => 2 + x)(5)
2   (fn x => 2 + x)(5)
1   (fn x => 2 + x)(5)
6   2 + 5
5   2 + 5
4   2 + 5
2   2 + 5
1   2 + 5
1   7
-/
#guard_msgs in
#eval reads kept

/-- To read back the environment with one more value is to put the value
into the body, as the rules do. -/
theorem one_more (v : Val a) (ρ : Env g) (b : Expr (a :: g) t) :
    (b.subst ρ.toSubst.lift).inst v.toExpr =
      b.subst (Env.cons v ρ).toSubst := by
  rw [Env.toSubst, subst_inst]

/-- What takes a step on its own does so where others wait for it. -/
theorem inside (k : Kont t r) {e e' : Expr [] t} (s : Step e e') :
    Step (k.plug e) (k.plug e') :=
  k.plug_step s

/-- A step is bookkeeping, or one step of the rules. -/
theorem one_or_none {s s' : State r} (h : s.step = some s') :
    (s'.unload = s.unload ∧ s'.work < s.work) ∨
      Step s.unload s'.unload :=
  simulation h

theorem same_answer {e w : Expr [] r} :
    (∃ v, Halts e v ∧ v.toExpr = w) ↔ Proof.Reach e w ∧ IsVal w :=
  cek_iff_step

/-! ## The same answers -/

theorem same_number {e : Expr [] .int} :
    Halts e (.int n) ↔ Proof.Reach e (.litInt n) := by
  constructor
  · intro h
    exact (cek_iff_step.mp ⟨_, h, rfl⟩).1
  · intro h
    obtain ⟨v, h, hv⟩ := cek_iff_step.mpr ⟨h, .int⟩
    cases v with | int m => cases hv; exact h

theorem machine_keeps {e : Expr [] .int} {p : Int → Prop}
    (d : Checks e (.int fun _ => p)) (h : Halts e (.int n)) : p n := by
  rcases promise_kept d _ (same_number.mp h) with ⟨m, e, hp⟩ | ⟨_, s⟩
  · cases e; exact hp
  · cases s

theorem sum_machine (h : Halts (sum n) (.int v)) : n ≤ v :=
  machine_keeps (sum_type n) h

theorem loop_runs_on (v : Val .int) : ¬ Halts loop v :=
  loop_never_halts v

/-- info: 'Book.Waiting.machine_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms machine_keeps
