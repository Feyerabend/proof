import Book.Verdicts
import Lark.Check.Theorems

/-!
# Theorems in the program

The code of chapter 18 of the book: a small checker for theorems about
`append` and `reverse`, the proof that what it accepts is true, and what
`larkcheck` says about the theorems in some Lark files. The checker for all of
Lark is in `Lark/Proof/Theorems.lean`.
-/

namespace Book.Rewrites

/-! ## What `larkcheck` says -/

/-- The words on lines that are not too long. -/
def fold (width : Nat) (text : String) : List String :=
  let (line, lines) := (text.splitOn " ").foldl (init := ("", []))
    fun (line, lines) word =>
      if line.isEmpty then (word, lines)
      else if line.length + word.length < width then
        (line ++ " " ++ word, lines)
      else (word, line :: lines)
  (line :: lines).reverse

/-- What `larkcheck` says about the theorems in the file. -/
def theorems (file : String) : IO Unit := do
  match LarkCheck.parseThms file >>= fun (ds, ts) =>
      return LarkCheck.checkTheorems ds ts (← LarkCheck.judge ds) with
  | .error e => IO.println e
  | .ok all => for (name, why) in all do
    match why with
    | none => IO.println s!"{name}: proved"
    | some why =>
      IO.println s!"{name}: not proved"
      for line in why.splitOn "\n" do
        if line.startsWith " " then IO.println line
        else for part in fold 66 line do IO.println s!"  {part}"

/--
info: at_once: not proved
  line 17: compute: the sides are different
      reverse(reverse(xs))
      xs
by_parts: not proved
  line 22: compute: the sides are different
      reverse(append(reverse(t), Cons(h, Nil)))
      Cons(h, t)
by_itself: not proved
  line 29: compute: the sides are different
      reverse(append(reverse(t), Cons(h, Nil)))
      Cons(h, t)
-/
#guard_msgs in
#eval theorems (include_str "programs/twice.lark")

/--
info: append_nil: proved
append_assoc: proved
reverse_append: proved
reverse_reverse: proved
-/
#guard_msgs in
#eval theorems (include_str "programs/reverse.lark")

/--
info: circle: not proved
  line 15: rewrite circle: the argument of the induction hypothesis
  is not a part of the variable the induction is on
itself: not proved
  line 19: rewrite itself: there is no proved theorem itself above
before: not proved
  line 22: rewrite after: there is no proved theorem after above
after: not proved
  line 25: rewrite before: there is no proved theorem before above
endless: not proved
  line 27: theorem: it uses a function that is not known to
  terminate, or something else that a theorem cannot speak of
-/
#guard_msgs in
#eval theorems (include_str "programs/refused.lark")

/--
info: total_append: proved
larger_left: proved
larger_same: proved
larger_first: not proved
  line 35: arith: arithmetic does not show that the sides are equal
      (if (a <= b) then b else a)
      a
-/
#guard_msgs in
#eval theorems (include_str "programs/sums.lark")

/-! ## Terms -/

/-- `var 0` is `xs`, `var 1` is `ys` and `var 2` is `zs`. `cons t` is the list
`t` with one more element first, called `h`. -/
inductive Term
  | var (n : Nat)
  | nil
  | cons (t : Term)
  | append (a b : Term)
  | reverse (a : Term)
  deriving DecidableEq, Repr

def Term.text : Term → String
  | var n => ["xs", "ys", "zs"].getD n s!"x{n}"
  | nil => "Nil"
  | cons t => s!"Cons(h, {t.text})"
  | append a b => s!"append({a.text}, {b.text})"
  | reverse a => s!"reverse({a.text})"

/-- The functions of the Lark file, once more. -/
def append : List Int → List Int → List Int
  | [], ys => ys
  | h :: t, ys => h :: append t ys

def reverse : List Int → List Int
  | [] => []
  | h :: t => append (reverse t) [h]

/-- The value, when `h` and the variables have values. -/
def Term.value (h : Int) (lists : Nat → List Int) : Term → List Int
  | var n => lists n
  | nil => []
  | cons t => h :: t.value h lists
  | append a b => Rewrites.append (a.value h lists) (b.value h lists)
  | reverse a => Rewrites.reverse (a.value h lists)

/-! ## Computing -/

/-- `append(a, b)`, as far as it can be computed. -/
def join : Term → Term → Term
  | .nil, b => b
  | .cons a, b => .cons (join a b)
  | a, b => .append a b

/-- `reverse(a)`, as far as it can be computed. -/
def turn : Term → Term
  | .nil => .nil
  | .cons a => join (turn a) (.cons .nil)
  | a => .reverse a

def Term.compute : Term → Term
  | var n => var n
  | nil => nil
  | cons t => cons t.compute
  | append a b => join a.compute b.compute
  | reverse a => turn a.compute

theorem join_right (a b : Term) :
    (join a b).value h lists =
      append (a.value h lists) (b.value h lists) := by
  fun_induction join a b <;> simp_all [Term.value, append]

theorem turn_right (a : Term) :
    (turn a).value h lists = reverse (a.value h lists) := by
  fun_induction turn a <;>
    simp_all [Term.value, reverse, join_right]

theorem compute_right (t : Term) :
    t.compute.value h lists = t.value h lists := by
  induction t <;>
    simp_all [Term.compute, Term.value, join_right, turn_right]

/-! ## Claims -/

/-- That the two sides are equal. -/
structure Claim where
  left : Term
  right : Term
  deriving DecidableEq, Repr

def Claim.True (c : Claim) : Prop :=
  ∀ h lists, c.left.value h lists = c.right.value h lists

def Claim.compute (c : Claim) : Claim :=
  ⟨c.left.compute, c.right.compute⟩

/-- Put other terms in place of the variables. -/
def Term.fill (args : Nat → Term) : Term → Term
  | var n => args n
  | nil => nil
  | cons t => cons (t.fill args)
  | append a b => append (a.fill args) (b.fill args)
  | reverse a => reverse (a.fill args)

def Claim.fill (c : Claim) (args : Nat → Term) : Claim :=
  ⟨c.left.fill args, c.right.fill args⟩

def swap (a b t : Term) : Term := if t = a then b else t

/-- Put `b` wherever there is an `a`. -/
def Term.replace (t a b : Term) : Term :=
  match t with
  | var n => swap a b (var n)
  | nil => swap a b nil
  | cons t => swap a b (cons (t.replace a b))
  | append s t => swap a b (append (s.replace a b) (t.replace a b))
  | reverse t => swap a b (reverse (t.replace a b))

/-- Use the claim `c` on both sides of the goal, from left to right. -/
def Claim.rewrite (goal c : Claim) : Claim :=
  let c := c.compute
  Claim.compute
    ⟨goal.left.replace c.left c.right, goal.right.replace c.left c.right⟩

/-! ## Proofs -/

inductive Step
  /-- Use a theorem that is proved already. -/
  | use (name : String) (args : List Term)
  /-- Use the theorem that is being proved. -/
  | again (args : List Term)

inductive Script
  | direct (steps : List Step)
  /-- By induction on a variable: the steps for `Nil` and for `Cons`. -/
  | induction (n : Nat) (ifNil ifCons : List Step)

/-- The arguments by number. One that is not there is left as it is. -/
def given (args : List Term) (n : Nat) : Term := args.getD n (.var n)

/-- The theorems that are proved already. -/
abbrev Known := List (String × Claim)

/-- What is left to show after the steps. `self` is the theorem that is being
proved, and the variable that the induction is on. -/
def follow (known : Known) (self : Option (Claim × Nat)) :
    List Step → Claim → Option Claim
  | [], goal => some goal
  | .use name args :: steps, goal =>
    match known.lookup name with
    | some c =>
      follow known self steps (goal.rewrite (c.fill (given args)))
    | none => none
  | .again args :: steps, goal =>
    match self with
    | some (c, n) =>
      if given args n = .var n then
        follow known self steps (goal.rewrite (c.fill (given args)))
      else none
    | none => none

/-- Do the steps make the two sides the same? -/
def closes (known : Known) (self : Option (Claim × Nat))
    (steps : List Step) (goal : Claim) : Bool :=
  match follow known self steps goal.compute with
  | some goal => goal.left = goal.right
  | none => false

/-- There is no `h` in the term. -/
def Term.plain : Term → Bool
  | var _ => true
  | nil => true
  | cons _ => false
  | append a b => a.plain && b.plain
  | reverse a => a.plain

/-- The claim with `t` in place of variable number `n`. -/
def Claim.put (c : Claim) (n : Nat) (t : Term) : Claim :=
  c.fill fun m => if m = n then t else .var m

def check (known : Known) (c : Claim) : Script → Bool
  | .direct steps => closes known none steps c
  | .induction n ifNil ifCons =>
    c.left.plain && c.right.plain &&
    closes known none ifNil (c.put n .nil) &&
    closes known (some (c, n)) ifCons (c.put n (.cons (.var n)))

/-! ## What is accepted is true -/

theorem fill_value (t : Term) : (t.fill args).value h lists =
    t.value h (fun n => (args n).value h lists) := by
  induction t <;> simp_all [Term.fill, Term.value]

theorem swap_value (same : a.value h lists = b.value h lists)
    (t : Term) : (swap a b t).value h lists = t.value h lists := by
  unfold swap; split <;> simp_all

theorem replace_value (same : a.value h lists = b.value h lists)
    (t : Term) : (t.replace a b).value h lists = t.value h lists := by
  induction t <;>
    simp_all [Term.replace, swap_value same, Term.value]

theorem plain_value (t : Term) (p : t.plain = true) (h k : Int) :
    t.value h lists = t.value k lists := by
  induction t <;> simp_all [Term.plain, Term.value]

/-- The two sides are equal for these values. -/
def Claim.Holds (c : Claim) (h : Int) (lists : Nat → List Int) : Prop :=
  c.left.value h lists = c.right.value h lists

theorem compute_holds {c : Claim} :
    c.compute.Holds h lists ↔ c.Holds h lists := by
  simp [Claim.Holds, Claim.compute, compute_right]

theorem fill_holds {c : Claim} : (c.fill args).Holds h lists ↔
    c.Holds h (fun n => (args n).value h lists) := by
  simp [Claim.Holds, Claim.fill, fill_value]

theorem rewrite_right {goal c : Claim} (holds : c.Holds h lists) :
    (goal.rewrite c).Holds h lists ↔ goal.Holds h lists := by
  have same := compute_holds.2 holds
  simp only [Claim.rewrite, compute_holds]
  simp only [Claim.Holds, replace_value same]

/-- A step does not make a false goal true. -/
theorem follow_right (known : Known) (all : ∀ k ∈ known, k.2.True)
    (own : ∀ c n, self = some (c, n) →
      ∀ g more, more n = lists n → c.Holds g more)
    (steps : List Step) (goal : Claim)
    (f : follow known self steps goal = some last)
    (holds : last.Holds h lists) : goal.Holds h lists := by
  fun_induction follow known self steps goal with
  | case1 => cases f; exact holds
  | case2 name args steps goal c found ih =>
    refine (rewrite_right ?_).1 (ih f)
    obtain ⟨_, _, e, _⟩ := List.lookup_eq_some_iff.1 found
    exact fill_holds.2 (all (name, c) (by simp [e]) _ _)
  | case3 => cases f
  | case4 args steps goal c n same small ih =>
    subst same
    refine (rewrite_right ?_).1 (ih f)
    exact fill_holds.2 (own c n rfl _ _ (by simp [small, Term.value]))
  | case5 => cases f
  | case6 => cases f

theorem closes_right (all : ∀ k ∈ known, k.2.True)
    (own : ∀ c n, self = some (c, n) →
      ∀ g more, more n = lists n → c.Holds g more)
    (yes : closes known self steps goal = true) : goal.Holds h lists := by
  unfold closes at yes
  split at yes
  · next last f =>
    exact compute_holds.1
      (follow_right known all own steps _ f (by simp_all [Claim.Holds]))
  · cases yes

theorem put_holds {c : Claim} (e : t.value h rest = lists n)
    (others : ∀ m, m ≠ n → rest m = lists m) :
    (c.put n t).Holds h rest ↔ c.Holds h lists := by
  rw [Claim.put, fill_holds]
  have : (fun m => (if m = n then t else .var m).value h rest) = lists := by
    funext m
    split
    · next same => rw [same, e]
    · next other => exact others m other
  rw [this]

/-- What the checker accepts is true, if the theorems it could use are. -/
theorem check_right {known : Known} (all : ∀ k ∈ known, k.2.True)
    (yes : check known c p = true) : c.True := by
  cases p with
  | direct steps =>
    exact fun h lists => closes_right all (fun _ _ e => by cases e) yes
  | induction n ifNil ifCons =>
    simp only [check, Bool.and_eq_true] at yes
    obtain ⟨⟨⟨pl, pr⟩, first⟩, next⟩ := yes
    have by_length : ∀ xs h lists, lists n = xs → c.Holds h lists := by
      intro xs
      induction xs with
      | nil =>
        intro h lists e
        exact (put_holds (t := .nil) e.symm fun _ _ => rfl).1
          (closes_right all (fun _ _ e => by cases e) first)
      | cons a rest ih =>
        intro h lists e
        let shorter := fun m => if m = n then rest else lists m
        have now : c.Holds a lists :=
          (put_holds (rest := shorter) (t := .cons (.var n))
            (by simp [Term.value, shorter, e])
            (fun m other => by simp [shorter, other])).1
          (closes_right all (fun c' n' e g more same => by
            cases e; exact ih g more (by simp [same, shorter])) next)
        unfold Claim.Holds at now ⊢
        rw [plain_value _ pl h a, plain_value _ pr h a, now]
    exact fun h lists => by_length _ h lists rfl

/-! ## The four theorems -/

structure Theorem where
  name : String
  claim : Claim
  proof : Script

/-- The theorems that are accepted. Each may use those before it. -/
def accepted : List Theorem → Known → Known
  | [], known => known
  | t :: ts, known =>
    if check known t.claim t.proof then
      accepted ts ((t.name, t.claim) :: known)
    else accepted ts known

theorem accepted_right (ts : List Theorem) (known : Known)
    (all : ∀ k ∈ known, k.2.True) :
    ∀ k ∈ accepted ts known, k.2.True := by
  induction ts generalizing known with
  | nil => exact all
  | cons t ts ih =>
    unfold accepted
    split
    · next yes =>
      refine ih _ fun k m => ?_
      rcases List.mem_cons.1 m with rfl | m
      · exact check_right all yes
      · exact all k m
    · exact ih known all

abbrev xs : Term := .var 0
abbrev ys : Term := .var 1
abbrev zs : Term := .var 2

def append_nil : Theorem where
  name := "append_nil"
  claim := ⟨.append xs .nil, xs⟩
  proof := .induction 0 [] [.again [xs]]

def append_assoc : Theorem where
  name := "append_assoc"
  claim := ⟨.append (.append xs ys) zs, .append xs (.append ys zs)⟩
  proof := .induction 0 [] [.again [xs, ys, zs]]

def reverse_append : Theorem where
  name := "reverse_append"
  claim := ⟨.reverse (.append xs ys), .append (.reverse ys) (.reverse xs)⟩
  proof := .induction 0
    [.use "append_nil" [.reverse ys]]
    [.again [xs, ys],
     .use "append_assoc" [.reverse ys, .reverse xs, .cons .nil]]

def reverse_reverse : Theorem where
  name := "reverse_reverse"
  claim := ⟨.reverse (.reverse xs), xs⟩
  proof := .induction 0 []
    [.use "reverse_append" [.reverse xs, .cons .nil], .again [xs]]

def four : List Theorem :=
  [append_nil, append_assoc, reverse_append, reverse_reverse]

/-- info: ["reverse_reverse", "reverse_append", "append_assoc", "append_nil"] -/
#guard_msgs in
#eval (accepted four []).map (·.1)

/-- And so it is true of the functions in Lean. -/
theorem reverse_twice (list : List Int) :
    Rewrites.reverse (Rewrites.reverse list) = list :=
  accepted_right four [] (by simp) ("reverse_reverse", _)
    (List.mem_of_mem_head? rfl) 0 fun _ => list

/-- Print the two sides at the start, and after each step. -/
def Theorem.show (t : Theorem) (before : List Theorem) : IO Unit := do
  match t.proof with
  | .direct steps => go none steps t.claim.compute
  | .induction n ifNil ifCons =>
    IO.println "Nil:"
    go none ifNil (t.claim.put n .nil).compute
    IO.println "Cons:"
    go (some (t.claim, n)) ifCons (t.claim.put n (.cons (.var n))).compute
where
  go (self : Option (Claim × Nat)) (steps : List Step) (goal : Claim) :
      IO Unit := do
    IO.println s!"  {goal.left.text}\n    = {goal.right.text}"
    match steps with
    | [] => return
    | s :: steps => match follow (accepted before []) self [s] goal with
      | some goal => go self steps goal
      | none => IO.println "  this step is not allowed"

/--
info: Nil:
  Nil
    = Nil
Cons:
  reverse(append(reverse(xs), Cons(h, Nil)))
    = Cons(h, xs)
  Cons(h, reverse(reverse(xs)))
    = Cons(h, xs)
  Cons(h, xs)
    = Cons(h, xs)
-/
#guard_msgs in
#eval reverse_reverse.show four

/--
info: Nil:
  reverse(ys)
    = append(reverse(ys), Nil)
  reverse(ys)
    = reverse(ys)
Cons:
  append(reverse(append(xs, ys)), Cons(h, Nil))
    = append(reverse(ys), append(reverse(xs), Cons(h, Nil)))
  append(append(reverse(ys), reverse(xs)), Cons(h, Nil))
    = append(reverse(ys), append(reverse(xs), Cons(h, Nil)))
  append(reverse(ys), append(reverse(xs), Cons(h, Nil)))
    = append(reverse(ys), append(reverse(xs), Cons(h, Nil)))
-/
#guard_msgs in
#eval reverse_append.show four

/-! ## In a circle -/

/-- A false theorem, that uses itself for the same list. -/
def empty : Theorem where
  name := "empty"
  claim := ⟨.reverse xs, .nil⟩
  proof := .induction 0 [] [.again [.cons xs]]

/-- info: false -/
#guard_msgs in
#eval check [] empty.claim empty.proof

def cheat : Script := .induction 0 [] [.use "empty" [.cons xs]]

/-- info: true -/
#guard_msgs in
#eval check [("empty", empty.claim)] empty.claim cheat

theorem empty_false : ¬ empty.claim.True :=
  fun all => by cases all 0 fun _ => [1]

/-! ## The checker for all of Lark -/

open Proof.Lark Proof.Lark.Checker
open LarkCheck (Dats AOf declsOf)

/-- For all arguments, the two sides compute to the same value. -/
def SameAnswer : (t : Ty) → Expr [] t → Expr [] t → Prop
  | .fn a b, f, g => ∀ x, IsVal x → Tot a x →
      SameAnswer b (.app f x) (.app g x)
  | _, l, r => ∃ v, Ev l v ∧ Ev r v

theorem same_answer : ∀ {t : Ty} {l r : Expr [] t},
    Same t l r ↔ SameAnswer t l r
  | .fn _ _, _, _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => same_answer
  | .int, _, _ | .float, _, _ | .bool, _, _ | .str, _, _ | .unit, _, _
  | .prod _ _, _, _ | .sum _ _, _, _ | .data _, _, _ => Iff.rfl

theorem lark_theorems_true (D : Dats) (program : AOf D t)
    (names : List String) (theorems : List Thm) :
    letI := declsOf D
    checkThms program names theorems = .ok () →
      Runs (fun functions => ∀ T ∈ theorems, T.True functions)
        program .id [] :=
  letI := declsOf D; checkThms_ok

end Book.Rewrites
