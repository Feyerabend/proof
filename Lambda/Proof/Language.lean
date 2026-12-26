import Enkel.Proof.Language

/-!
# lambda/0

A small functional language, from chapter 15 of *Growing a Machine*, and its compiler to the machine in
`Grow/Proof/Machine.lean`. Everything is an expression, and a function is a value like any other: it can
be an argument, a result, or what a name stands for. Every function has one parameter. A function of two
is a function that gives a function, and `Lambda/Check/` reads `fun x y -> e` in that way.

The compiler makes a block on the heap for every function that a program makes, with the address of the
code and the values of the names that the function uses from outside. The code of the functions comes
after the main program, in the order in which the compiler finds them: first those in the main
program, then those in the bodies of these, and so on.

`next` says what a program does, one small step at a time. What is left to do when an expression has got
its value is a list of frames. The language says nothing about how much room there is for values, calls
or functions, so here there is no limit.

`Compile.lean` shows that the code does what the program does. `Verifier.lean` is about the verifier,
which refuses the code of a call, since it does not know where the call goes.
-/

namespace Proof.Lambda
open Std Grow
open Enkel (BinOp Rel Has)

/-! ## The language -/

inductive Oper
  | bin (o : BinOp)
  | rel (o : Rel)
  deriving DecidableEq, Repr

inductive Exp
  | num (n : Int)
  | var (x : String)
  | neg (e : Exp)
  | op (o : Oper) (a b : Exp)
  | ite (c a b : Exp)
  /-- Prints the value of `e`, which is also the value of the expression. -/
  | print (e : Exp)
  /-- `fun x -> b` -/
  | fn (x : String) (b : Exp)
  /-- `f a` -/
  | app (f a : Exp)
  /-- `let x = e in b` -/
  | letIn (x : String) (e b : Exp)
  /-- `let rec f = fun x -> b in e` -/
  | letRec (f x : String) (b e : Exp)
  /-- `a; b` -/
  | seq (a b : Exp)
  deriving Repr, Inhabited

/-! ## Names -/

/-- Puts a name where it belongs in a sorted list. -/
def insertName (x : String) : List String → List String
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertName x ys

def union (xs ys : List String) : List String := xs.foldr insertName ys

@[simp] theorem mem_insertName : y ∈ insertName x ys ↔ y = x ∨ y ∈ ys := by
  induction ys with
  | nil => simp [insertName]
  | cons z zs ih =>
    unfold insertName
    split
    · simp
    · split
      · next h => subst h; simp
      · simp [ih, or_left_comm]

@[simp] theorem mem_union : y ∈ union xs ys ↔ y ∈ xs ∨ y ∈ ys := by
  induction xs with
  | nil => simp [union]
  | cons x xs ih => simp [union] at ih ⊢; rw [ih, or_assoc]

/-- The names that an expression uses and does not define itself, sorted. -/
def Exp.free : Exp → List String
  | num _ => []
  | var x => [x]
  | neg e | print e => e.free
  | op _ a b | app a b | seq a b => union a.free b.free
  | ite c a b => union c.free (union a.free b.free)
  | fn x b => b.free.filter (· ≠ x)
  | letIn x e b => union e.free (b.free.filter (· ≠ x))
  | letRec f x b e => (union (b.free.filter (· ≠ x)) e.free).filter (· ≠ f)

/-- Every name that a program uses is defined. This rule is for the compiler to check. -/
def Exp.Ok (e : Exp) : Prop := e.free = []

instance (e : Exp) : Decidable e.Ok := inferInstanceAs (Decidable (_ = _))

/-! ## What a program does -/

inductive Val
  | num (n : Int)
  /-- The function that was made as number `r`, counted from 0. -/
  | fn (r : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What the names stand for, the latest first. -/
abbrev Env := List (String × Val)

/-- The value of a name. In a program that is `Ok`, the name is always there. -/
def look (ρ : Env) (x : String) : Val := (ρ.lookup x).getD (.num 0)

/-- A function that has been made: `fun param -> body`, where the other names have the values in `env`. -/
structure Closure where
  param : String
  body  : Exp
  env   : Env
  deriving Repr, Inhabited

/-- Two functions are equal if they were made at the same time. Everything else is for numbers. -/
def Oper.apply : Oper → Val → Val → Except Why Val
  | bin o, .num a, .num b => (o.eval a b).map .num
  | rel .eq, v, w => .ok (.num (bit (v = w)))
  | rel .ne, v, w => .ok (.num (bit (v ≠ w)))
  | rel o, .num a, .num b => .ok (.num (bit (o.holds a b)))
  | _, _, _ => .error .notNumber

/-- What is left to do with the value of an expression. -/
inductive Frame
  /-- It is the left operand, and `b` is the right one. -/
  | left (o : Oper) (b : Exp) (ρ : Env)
  /-- It is the right operand, and `v` is the left one. -/
  | right (o : Oper) (v : Val)
  | neg
  | test (a b : Exp) (ρ : Env)
  | print
  /-- It is a function, and `a` is the argument. -/
  | fn (a : Exp) (ρ : Env)
  /-- It is the argument of `f`. -/
  | arg (f : Val)
  | bind (x : String) (b : Exp) (ρ : Env)
  /-- It is not used, and `b` comes next. -/
  | after (b : Exp) (ρ : Env)
  deriving Repr

inductive Now
  | eval (e : Exp) (ρ : Env)
  | give (v : Val)
  deriving Repr

structure Conf where
  now  : Now
  rest : List Frame := []
  /-- The functions that have been made. -/
  funs : Array Closure := #[]
  /-- What has been printed, the latest first. -/
  out  : List Out := []

/-- The next step in finding the value of an expression. -/
def Exp.next (ρ : Env) (s : Conf) : Exp → Conf
  | num n => { s with now := .give (.num n) }
  | var x => { s with now := .give (look ρ x) }
  | neg e => { s with now := .eval e ρ, rest := .neg :: s.rest }
  | op o a b => { s with now := .eval a ρ, rest := .left o b ρ :: s.rest }
  | ite c a b => { s with now := .eval c ρ, rest := .test a b ρ :: s.rest }
  | print e => { s with now := .eval e ρ, rest := .print :: s.rest }
  | fn x b => { s with now := .give (.fn s.funs.size), funs := s.funs.push ⟨x, b, ρ⟩ }
  | app f a => { s with now := .eval f ρ, rest := .fn a ρ :: s.rest }
  | letIn x e b => { s with now := .eval e ρ, rest := .bind x b ρ :: s.rest }
  | letRec f x b e =>
    let ρ := (f, .fn s.funs.size) :: ρ
    { s with now := .eval e ρ, funs := s.funs.push ⟨x, b, ρ⟩ }
  | seq a b => { s with now := .eval a ρ, rest := .after b ρ :: s.rest }

/-- What happens with the value `v`, when `k` is left to do after this. A function in an `if` counts
as true. -/
def Frame.next (v : Val) (s : Conf) (k : List Frame) : Frame → Except Why Conf
  | left o b ρ => .ok { s with now := .eval b ρ, rest := .right o v :: k }
  | right o w => (o.apply w v).map fun u => { s with now := .give u, rest := k }
  | neg => match v with
    | .num n => .ok { s with now := .give (.num (wrap (0 - n))), rest := k }
    | .fn _ => .error .notNumber
  | test a b ρ => .ok { s with now := .eval (if v = .num 0 then b else a) ρ, rest := k }
  | print => match v with
    | .num n => .ok { s with now := .give v, rest := k, out := .number n :: s.out }
    | .fn _ => .error .notNumber
  | fn a ρ => .ok { s with now := .eval a ρ, rest := .arg v :: k }
  | arg f => match f with
    | .num _ => .error .notReference
    | .fn r =>
      let c := s.funs.getD r default
      .ok { s with now := .eval c.body ((c.param, v) :: c.env), rest := k }
  | bind x b ρ => .ok { s with now := .eval b ((x, v) :: ρ), rest := k }
  | after b ρ => .ok { s with now := .eval b ρ, rest := k }

structure State (p : Exp) where
  conf   : Conf
  status : Status

/-- The next state, if there is one. -/
def next (s : State p) : Option (State p) :=
  match s.status with
  | .running => match s.conf.now, s.conf.rest with
    | .eval e ρ, _ => some ⟨e.next ρ s.conf, .running⟩
    | .give _, [] => some ⟨s.conf, .halted⟩
    | .give v, f :: k => match f.next v s.conf k with
      | .ok c => some ⟨c, .running⟩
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
def start (p : Exp) : State p := ⟨{ now := .eval p [] }, .running⟩

/-! ## The compiler

While the code of an expression runs, the values of the names are in two places: on the stack, counted
from where the call begins, and in the block of the function that runs. The block is local 0 of the
call, and the argument is local 1. -/

inductive Place
  | loc (k : Nat)
  /-- Field `i` of the block of the function. -/
  | fld (i : Nat)
  deriving DecidableEq, Repr

/-- Where the names are. -/
abbrev Places := List (String × Place)

def place (Γ : Places) (x : String) : Place := (Γ.lookup x).getD (.loc 0)

def Place.code : Place → List Int
  | loc k => [Op.load.code, k]
  | fld i => [Op.load.code, 0, Op.push.code, i, Op.getf.code]

def Place.size : Place → Nat
  | loc _ => 2
  | fld _ => 5

def Oper.code : Oper → List Int
  | bin o => [o.op.code]
  | rel o => o.code

def Oper.size : Oper → Nat
  | bin _ => 1
  | rel o => o.size

/-- Puts the values of the names in fields `i`, `i + 1` … of a block that is on top of the stack. The
value of `me` is the block itself. -/
def fill (Γ : Places) (me : Option String) (i : Nat) : List String → List Int
  | [] => []
  | y :: ys => [Op.dup.code, Op.push.code, i] ++ (if me = some y then [Op.over.code] else (place Γ y).code) ++
    [Op.setf.code] ++ fill Γ me (i + 1) ys

def fillSize (Γ : Places) (me : Option String) : List String → Nat
  | [] => 0
  | y :: ys => 4 + (if me = some y then 1 else (place Γ y).size) + fillSize Γ me ys

/-- Makes the block of a function whose code is at `t` and which uses the names `ys` from outside. -/
def make (Γ : Places) (me : Option String) (t : Nat) (ys : List String) : List Int :=
  [Op.push.code, (ys.length + 1 : Nat), Op.new.code, Op.dup.code, Op.push.code, 0, Op.push.code, t, Op.setf.code] ++
    fill Γ me 1 ys

def makeSize (Γ : Places) (me : Option String) (ys : List String) : Nat := 9 + fillSize Γ me ys

/-- Calls a function, when the function and its argument are on the stack. -/
def invoke : List Int := [Op.over.code, Op.push.code, 0, Op.getf.code, Op.calli.code, 2]

/-- The number of words in the code. `d` is how many values the call has on the stack. -/
def Exp.size : Exp → Places → Nat → Nat
  | num _, _, _ => 2
  | var x, Γ, _ => (place Γ x).size
  | neg e, Γ, d => e.size Γ (d + 1) + 3
  | op o a b, Γ, d => a.size Γ d + b.size Γ (d + 1) + o.size
  | ite c a b, Γ, d => c.size Γ d + a.size Γ d + b.size Γ d + 4
  | print e, Γ, d => e.size Γ d + 2
  | fn x b, Γ, _ => makeSize Γ none (fn x b).free
  | app f a, Γ, d => f.size Γ d + a.size Γ (d + 1) + 6
  | letIn x e b, Γ, d => e.size Γ d + b.size ((x, .loc d) :: Γ) (d + 1) + 2
  | letRec f x b e, Γ, d => makeSize Γ (some f) (fn x b).free + e.size ((f, .loc d) :: Γ) (d + 1) + 2
  | seq a b, Γ, d => a.size Γ d + b.size Γ d + 1

/-- A function in the text of a program. -/
structure Fn where
  param : String
  body  : Exp
  deriving Repr, Inhabited

/-- The names that a function uses from outside. -/
def Fn.names (f : Fn) : List String := (Exp.fn f.param f.body).free

/-- The names of the fields from field `i`. -/
def fields (i : Nat) : List String → Places
  | [] => []
  | y :: ys => (y, .fld i) :: fields (i + 1) ys

def Fn.places (f : Fn) : Places := (f.param, .loc 1) :: fields 1 f.names

def Fn.size (f : Fn) : Nat := f.body.size f.places 2 + 1

/-- The functions in an expression, but not those in their bodies. -/
def Exp.fns : Exp → List Fn
  | num _ | var _ => []
  | neg e | print e => e.fns
  | op _ a b | app a b | letIn _ a b | seq a b => a.fns ++ b.fns
  | ite c a b => c.fns ++ (a.fns ++ b.fns)
  | fn x b => [⟨x, b⟩]
  | letRec _ x b e => ⟨x, b⟩ :: e.fns

/-- Code that leaves the value on the stack. It begins at `i`, its first function has number `n`, and
the code of function `j` begins at `pos j`. -/
def Exp.code (pos : Nat → Nat) : Exp → Places → (d n i : Nat) → List Int
  | num n, _, _, _, _ => [Op.push.code, n]
  | var x, Γ, _, _, _ => (place Γ x).code
  | neg e, Γ, d, n, i => [Op.push.code, 0] ++ e.code pos Γ (d + 1) n (i + 2) ++ [Op.sub.code]
  | op o a b, Γ, d, n, i =>
    a.code pos Γ d n i ++ b.code pos Γ (d + 1) (n + a.fns.length) (i + a.size Γ d) ++ o.code
  | ite c a b, Γ, d, n, i =>
    let i₁ := i + c.size Γ d + 2
    let i₂ := i₁ + a.size Γ d + 2
    c.code pos Γ d n i ++ [Op.jz.code, i₂] ++ a.code pos Γ d (n + c.fns.length) i₁ ++
      [Op.jmp.code, (i₂ + b.size Γ d : Nat)] ++ b.code pos Γ d (n + c.fns.length + a.fns.length) i₂
  | print e, Γ, d, n, i => e.code pos Γ d n i ++ [Op.dup.code, Op.print.code]
  | fn x b, Γ, _, n, _ => make Γ none (pos n) (fn x b).free
  | app f a, Γ, d, n, i =>
    f.code pos Γ d n i ++ a.code pos Γ (d + 1) (n + f.fns.length) (i + f.size Γ d) ++ invoke
  | letIn x e b, Γ, d, n, i =>
    e.code pos Γ d n i ++ b.code pos ((x, .loc d) :: Γ) (d + 1) (n + e.fns.length) (i + e.size Γ d) ++
      [Op.swap.code, Op.drop.code]
  | letRec f x b e, Γ, d, n, i =>
    make Γ (some f) (pos n) (fn x b).free ++
      e.code pos ((f, .loc d) :: Γ) (d + 1) (n + 1) (i + makeSize Γ (some f) (fn x b).free) ++
      [Op.swap.code, Op.drop.code]
  | seq a b, Γ, d, n, i =>
    a.code pos Γ d n i ++ [Op.drop.code] ++ b.code pos Γ d (n + a.fns.length) (i + a.size Γ d + 1)

/-- The size of the tree. -/
def Exp.weight : Exp → Nat
  | num _ | var _ => 1
  | neg e | print e | fn _ e => e.weight + 1
  | op _ a b | app a b | letIn _ a b | seq a b | letRec _ _ a b => a.weight + b.weight + 2
  | ite c a b => c.weight + a.weight + b.weight + 1

def weights (q : List Fn) : Nat := (q.map (·.body.weight + 1)).sum

theorem Exp.weights_fns (e : Exp) : weights e.fns ≤ e.weight := by
  induction e <;> simp_all [weights, fns, weight] <;> omega

theorem weight_lt {q : List Fn} (h : f ∈ q) : f.body.weight < weights q := by
  induction h <;> simp_all [weights] <;> omega

/-- The functions in `q` and in their bodies, in the order in which they are compiled. The compiler takes
the first in the queue `q`, and puts those that it finds in its body last. -/
def order : List Fn → List Fn
  | [] => []
  | f :: q => f :: order (q ++ f.body.fns)
termination_by q => weights q
decreasing_by
  have := f.body.weights_fns
  simp_all [weights]
  omega

/-- The code of functions. The first begins at `i`, and the first function in its body has number `n`. -/
def fnsCode (pos : Nat → Nat) : (n i : Nat) → List Fn → List Int
  | _, _, [] => []
  | n, i, f :: fs => f.body.code pos f.places 2 n i ++ [Op.ret.code] ++
    fnsCode pos (n + f.body.fns.length) (i + f.size) fs

/-- Where the code of function `j` begins. -/
def Exp.address (p : Exp) (j : Nat) : Nat :=
  p.size [] 0 + 2 + (((order p.fns).take j).map Fn.size).sum

/-- The whole program. -/
def Exp.compile (p : Exp) : Array Int :=
  (p.code p.address [] 0 0 0 ++ [Op.drop.code, Op.halt.code] ++
    fnsCode p.address p.fns.length (p.size [] 0 + 2) (order p.fns)).toArray

/-! ## Where the code stands -/

@[simp] theorem Place.length_code (q : Place) : q.code.length = q.size := by cases q <;> rfl

@[simp] theorem Oper.length_code (o : Oper) : o.code.length = o.size := by
  cases o <;> simp [code, size]

@[simp] theorem length_fill : (fill Γ me i ys).length = fillSize Γ me ys := by
  induction ys generalizing i with
  | nil => rfl
  | cons y ys ih => simp only [fill, fillSize, List.length_append, ih]; split <;> simp <;> omega

@[simp] theorem length_make : (make Γ me t ys).length = makeSize Γ me ys := by
  simp [make, makeSize]; omega

@[simp] theorem Exp.length_code (e : Exp) : (e.code pos Γ d n i).length = e.size Γ d := by
  induction e generalizing Γ d n i <;> simp_all [code, size, invoke] <;> omega

/-- At `i` in `l` stands code that leaves the value of the expression on the stack, and the code of every
function in it stands somewhere. -/
def Stands (l : List Int) : Exp → Places → (d i : Nat) → Prop
  | .num n, _, _, i => Has l i [Op.push.code, n]
  | .var x, Γ, _, i => Has l i (place Γ x).code
  | .neg e, Γ, d, i => Has l i [Op.push.code, 0] ∧ Stands l e Γ (d + 1) (i + 2) ∧
    Has l (i + 2 + e.size Γ (d + 1)) [Op.sub.code]
  | .op o a b, Γ, d, i => Stands l a Γ d i ∧ Stands l b Γ (d + 1) (i + a.size Γ d) ∧
    Has l (i + a.size Γ d + b.size Γ (d + 1)) o.code
  | .ite c a b, Γ, d, i => Stands l c Γ d i ∧ ∃ j, j = i + c.size Γ d + 2 + a.size Γ d + 2 ∧
    Has l (i + c.size Γ d) [Op.jz.code, j] ∧ Stands l a Γ d (i + c.size Γ d + 2) ∧
    Has l (i + c.size Γ d + 2 + a.size Γ d) [Op.jmp.code, (j + b.size Γ d : Nat)] ∧ Stands l b Γ d j
  | .print e, Γ, d, i => Stands l e Γ d i ∧ Has l (i + e.size Γ d) [Op.dup.code, Op.print.code]
  | .fn x b, Γ, _, i => ∃ t, Has l i (make Γ none t (Exp.fn x b).free) ∧
    Stands l b (Fn.places ⟨x, b⟩) 2 t ∧ Has l (t + b.size (Fn.places ⟨x, b⟩) 2) [Op.ret.code]
  | .app f a, Γ, d, i => Stands l f Γ d i ∧ Stands l a Γ (d + 1) (i + f.size Γ d) ∧
    Has l (i + f.size Γ d + a.size Γ (d + 1)) invoke
  | .letIn x e b, Γ, d, i => Stands l e Γ d i ∧ Stands l b ((x, .loc d) :: Γ) (d + 1) (i + e.size Γ d) ∧
    Has l (i + e.size Γ d + b.size ((x, .loc d) :: Γ) (d + 1)) [Op.swap.code, Op.drop.code]
  | .letRec f x b e, Γ, d, i => (∃ t, Has l i (make Γ (some f) t (Exp.fn x b).free) ∧
      Stands l b (Fn.places ⟨x, b⟩) 2 t ∧ Has l (t + b.size (Fn.places ⟨x, b⟩) 2) [Op.ret.code]) ∧
    ∃ j, j = i + makeSize Γ (some f) (Exp.fn x b).free ∧ Stands l e ((f, .loc d) :: Γ) (d + 1) j ∧
    Has l (j + e.size ((f, .loc d) :: Γ) (d + 1)) [Op.swap.code, Op.drop.code]
  | .seq a b, Γ, d, i => Stands l a Γ d i ∧ Has l (i + a.size Γ d) [Op.drop.code] ∧
    Stands l b Γ d (i + a.size Γ d + 1)

/-- The code of the function stands at `t`. -/
def Fn.Stands (l : List Int) (f : Fn) (t : Nat) : Prop :=
  Lambda.Stands l f.body f.places 2 t ∧ Has l (t + f.body.size f.places 2) [Op.ret.code]

theorem order_eq (q : List Fn) : order q = q ++ (order q).flatMap (·.body.fns) := by
  induction q using order.induct with
  | case1 => simp [order]
  | case2 f q ih =>
    rw [order, List.flatMap_cons, List.cons_append, ← List.append_assoc, ← ih]

/-- In the list of all functions, those in the body of function `j` come after those in the main program
and those in the bodies of the functions before `j`. -/
theorem order_get {q : List Fn} (h : (order q)[j]? = some f) (hg : f.body.fns[m]? = some g) :
    (order q)[q.length + (((order q).take j).map (·.body.fns.length)).sum + m]? = some g := by
  have key : ∀ (L : List Fn) (j : Nat), L[j]? = some f →
      (L.flatMap (·.body.fns))[((L.take j).map (·.body.fns.length)).sum + m]? = some g := by
    intro L
    induction L with
    | nil => intro j h; simp at h
    | cons a L ih =>
      intro j h
      cases j with
      | zero =>
        cases h
        have ⟨hk, _⟩ := List.getElem?_eq_some_iff.1 hg
        simpa [List.getElem?_append_left hk] using hg
      | succ j =>
        have := ih j (by simpa using h)
        simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
        rw [List.getElem?_append_right (by omega)]
        rw [← this]
        congr 1
        omega
  have := key _ j h
  have hq (i : Nat) : (order q)[i]? = (q ++ (order q).flatMap (·.body.fns))[i]? := by rw [← order_eq]
  rw [hq, List.getElem?_append_right (by omega), ← this]
  congr 1
  omega

theorem fns_has {l : List Int} (L : List Fn) (h : Has l i (fnsCode pos n i L)) (hj : L[j]? = some f) :
    Has l (i + ((L.take j).map Fn.size).sum)
      (f.body.code pos f.places 2 (n + ((L.take j).map (·.body.fns.length)).sum)
        (i + ((L.take j).map Fn.size).sum) ++ [Op.ret.code]) := by
  induction L generalizing n i j with
  | nil => simp at hj
  | cons a L ih =>
    simp only [fnsCode] at h
    cases j with
    | zero => cases hj; simpa using h.left
    | succ j =>
      have := ih (h.right (n := a.size) (by simp [Fn.size])) (by simpa using hj)
      simpa [Nat.add_assoc] using this

theorem stand_right {l : List Int} {pos : Nat → Nat} {as bs : List Fn} (h : ∀ (j : Nat) (f : Fn), (as ++ bs)[j]? = some f → f.Stands l (pos (n + j)))
    (j : Nat) (f : Fn) (hj : bs[j]? = some f) : f.Stands l (pos (n + as.length + j)) := by
  rw [Nat.add_assoc]
  exact h _ f (by rwa [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left])

theorem stand_left {l : List Int} {pos : Nat → Nat} {as bs : List Fn} (h : ∀ (j : Nat) (f : Fn), (as ++ bs)[j]? = some f → f.Stands l (pos (n + j)))
    (j : Nat) (f : Fn) (hj : as[j]? = some f) : f.Stands l (pos (n + j)) :=
  h j f (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj)

/-- The code of an expression stands where it is put, if the code of its functions does. -/
theorem Exp.stands {l : List Int} (e : Exp) (h : Has l i (e.code pos Γ d n i))
    (hf : ∀ (j : Nat) (f : Fn), e.fns[j]? = some f → f.Stands l (pos (n + j))) : Stands l e Γ d i := by
  induction e generalizing Γ d n i with
  | num | var => exact h
  | neg e ih =>
    simp only [code] at h
    exact ⟨h.left.left, ih (h.left.right rfl) hf, (h.right rfl).to (by simp; omega)⟩
  | print e ih =>
    simp only [code] at h
    exact ⟨ih h.left hf, h.right (by simp)⟩
  | op o a b iha ihb | app a b iha ihb =>
    simp only [code] at h
    exact ⟨iha h.left.left (stand_left hf), ihb (h.left.right (by simp)) (stand_right hf), (h.right rfl).to (by simp; omega)⟩
  | seq a b iha ihb =>
    simp only [code] at h
    exact ⟨iha h.left.left (stand_left hf), h.left.right (by simp),
      ihb ((h.right rfl).to (by simp; omega)) (stand_right hf)⟩
  | letIn x a b iha ihb =>
    simp only [code] at h
    exact ⟨iha h.left.left (stand_left hf), ihb (h.left.right (by simp)) (stand_right hf), (h.right rfl).to (by simp; omega)⟩
  | ite c a b ihc iha ihb =>
    simp only [code] at h
    refine ⟨ihc h.left.left.left.left (stand_left hf), _, rfl, h.left.left.left.right (by simp),
      iha ((h.left.left.right rfl).to (by simp; omega)) (stand_left (stand_right hf)),
      (h.left.right rfl).to (by simp; omega),
      ihb ((h.right rfl).to (by simp; omega)) (stand_right (stand_right hf))⟩
  | fn x b =>
    have := hf 0 _ rfl
    exact ⟨_, h, this⟩
  | letRec f x b e _ ih =>
    simp only [code] at h
    refine ⟨⟨_, h.left.left, hf 0 _ rfl⟩, _, rfl, ih (h.left.right (by simp)) fun j f hj => ?_,
      (h.right rfl).to (by simp; omega)⟩
    have := hf (j + 1) f (by simpa [fns] using hj)
    rwa [Nat.add_comm j, ← Nat.add_assoc] at this

/-- In the code of a program, everything stands where it should: the main program first, and then what
stops the machine. -/
theorem Exp.compile_stands (p : Exp) : Stands p.compile.toList p [] 0 0 ∧
    Has p.compile.toList (p.size [] 0) [Op.drop.code, Op.halt.code] := by
  have h : Has p.compile.toList 0 (p.code p.address [] 0 0 0 ++ [Op.drop.code, Op.halt.code] ++
    fnsCode p.address p.fns.length (p.size [] 0 + 2) (order p.fns)) := Has.all
  have key : ∀ (w j : Nat) (f : Fn), f.body.weight = w → (order p.fns)[j]? = some f →
      f.Stands p.compile.toList (p.address j) := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
    intro j f hw hj
    have := fns_has _ ((h.right rfl).to (by simp)) hj
    refine ⟨f.body.stands this.left fun m g hg => ih _ ?_ _ g rfl (order_get hj hg), (this.right (by simp))⟩
    have h1 := f.body.weights_fns
    have h2 := weight_lt (List.mem_of_getElem? hg)
    omega
  refine ⟨p.stands h.left.left fun j f hf => key _ _ f rfl ?_, (h.left.right rfl).to (by simp)⟩
  rw [order_eq, Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hf).1]
  exact hf

end Proof.Lambda
