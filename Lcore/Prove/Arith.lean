import Lcore.Prove.Text

/-! `arith`: linear equations and comparisons of numbers. From the facts at hand and the opposite of the
goal it looks for a combination that says `k + 1 + b <= b`. The proof of that is a term built from the
lemmas in `base.prove`.

An integer `x` is the difference between two numbers, `int_pos x` and `int_neg x`. What is said about
integers becomes something about these, by lemmas in the library's `int.prove`. -/

namespace Prove.Arith

/-- `term : left <= right = true`, with the coefficients of both sides. Coefficient 0 is the constant. -/
structure Fact where
  left : T
  right : T
  proof : T

/-- `proof : same left right = false`, which is used by cases on which of the two is smaller. -/
structure Apart where
  left : T
  right : T
  proof : T

structure Facts where
  leqs : List Fact := []
  aparts : List Apart := []

def Facts.append (a b : Facts) : Facts := ⟨a.leqs ++ b.leqs, a.aparts ++ b.aparts⟩

def Facts.shift (a : Facts) : Facts :=
  ⟨a.leqs.map fun f => ⟨f.left.shift 1, f.right.shift 1, f.proof.shift 1⟩,
    a.aparts.map fun f => ⟨f.left.shift 1, f.right.shift 1, f.proof.shift 1⟩⟩

/-- `Σ coef · atom ≥ 0`, and how many times each fact is used in it. -/
structure Row where
  coef : Array Int
  uses : Array Nat
  deriving Inhabited

/-- What the terms of the problem are made of. An atom is a term that is not a sum. -/
structure Atoms where
  terms : Array V := #[]
  /-- the `a` and `b` of each `int_diff a b` that has a part among the atoms -/
  diffs : Array (V × V) := #[]

abbrev A := StateT Atoms M

def same (d : Nat) (a b : V) : M Bool := do
  -- a term that is still to be found is not the same as any other
  let s ← get
  let found (s : St) := (s.holes.filter (·.answer.isSome)).size
  let ok ← attempt (do
    unify d a b
    let s' ← get
    return s'.later.size == s.later.size && found s' == found s)
  set s
  return ok == some true

def atom (d : Nat) (v : V) : A Nat := do
  let as := (← get).terms
  for i in [0:as.size] do if ← same d as[i]! v then return i
  modify fun s => { s with terms := s.terms.push v }
  return as.size

def known (c : String) : M Bool := return (← glob? c).isSome

/-- If the term is a part of a difference of integers, then the difference is noted. -/
def noteDiff (d : Nat) (v : V) : A Unit := do
  let .neu (.glob c) #[x] := v | return
  unless (c == "int_pos" || c == "int_neg") && (← known "int_diff_parts") do return
  let .neu (.glob "int_diff") #[a, b] ← whnf x | return
  for (a', b') in (← get).diffs do
    if (← same d a a') && (← same d b b') then return
  modify fun s => { s with diffs := s.diffs.push (a, b) }

def add (a b : Array Int) : Array Int :=
  (Array.range (max a.size b.size)).map fun i => a.getD i 0 + b.getD i 0

partial def literal (v : V) : M (Option Nat) := do
  match ← whnf v with
  | .neu (.glob "zero") _ => return some 0
  | .neu (.glob "succ") as => return (· + 1) <$> (← literal as[0]!)
  | _ => return none

/-- A number as a term of type `ArithTerm`, and its coefficients. -/
partial def reify (d : Nat) (v : V) : A (T × Array Int) := do
  match ← whnf v with
  | .neu (.glob "zero") _ => return (.glob "arith_zero", #[])
  | .neu (.glob "succ") as =>
    let (t, c) ← reify d as[0]!
    return (.call "arith_succ" [t], add #[1] c)
  | .neu (.glob "add") #[a, b] =>
    let (t, c) ← reify d a
    let (u, e) ← reify d b
    return (.call "arith_plus" [t, u], add c e)
  | w@(.neu (.glob "mul") #[a, b]) =>
    match ← literal b with
    | some k =>
      let (t, c) ← reify d a
      return (.call "arith_times" [t, .num k], c.map (· * k))
    | none => leaf w
  | w => leaf w
where
  leaf (w : V) : A (T × Array Int) := do
    let i ← atom d w
    noteDiff d w
    return (.call "arith_atom" [.num i], (Array.replicate (i + 1) 0).push 1)

/-- Look for a combination with no atoms and a negative constant, by removing one atom at a time. -/
partial def search (rows : List Row) (atoms : Nat) : Option Row :=
  let zero (r : Row) := (r.coef.toList.drop 1).all (· == 0)
  match rows.find? fun r => zero r && r.coef.getD 0 0 < 0 with
  | some r => some r
  | none =>
    let rows := rows.filter (!zero ·)
    -- the atom that gives the fewest new rows
    let cost (i : Nat) :=
      let p := (rows.filter (·.coef.getD i 0 > 0)).length
      let n := (rows.filter (·.coef.getD i 0 < 0)).length
      (p + n, p * n)
    let live := (List.range (atoms + 1)).drop 1 |>.filter (fun i => (cost i).1 > 0)
    match live with
    | [] => none
    | i :: is =>
      let i := is.foldl (fun i j => if (cost j).2 < (cost i).2 then j else i) i
      let (used, rest) := rows.partition (·.coef.getD i 0 != 0)
      let (pos, neg) := used.partition (·.coef.getD i 0 > 0)
      let new := pos.flatMap fun p => neg.map fun n =>
        let a := (p.coef.getD i 0).toNat
        let b := (-n.coef.getD i 0).toNat
        let g := Nat.gcd a b
        let scale (k : Nat) (r : Row) : Row := ⟨r.coef.map (· * k), r.uses.map (· * k)⟩
        let (p, n) := (scale (b / g) p, scale (a / g) n)
        { coef := add p.coef n.coef, uses := (p.uses.zip n.uses).map fun (x, y) => x + y }
      if rest.length + new.length > 400 then none else search (rest ++ new) atoms

def symT (A a b p : T) : T := .call "sym" [.glob "lzero", A, a, b, p]

/-- What `t : a = b` says. -/
def equal (a b t : T) : List Fact :=
  [⟨a, b, .call "leq_of_eq" [a, b, t]⟩, ⟨b, a, .call "leq_of_eq" [b, a, symT (.glob "Nat") a b t]⟩]

def leqT (a b : T) : T := .call "leq" [a, b]

/-- What is known of the parts of `int_diff a b`. -/
def diffFacts (d : Nat) (a b : V) : M (List Fact) := do
  let a ← quote d a
  let b ← quote d b
  let x := T.call "int_diff" [a, b]
  return equal (.call "add" [.call "int_pos" [x], b]) (.call "add" [a, .call "int_neg" [x]])
    (.call "int_diff_parts" [a, b])

/-- A proof of `Empty` from the comparisons. -/
def refuteLeqs (d : Nat) (facts : List Fact) : M (Option T) := do
  let env := variables d
  let row (f : Fact) : A (Fact × Array Int) := do
    let (_, a) ← reify d (← eval env f.left)
    let (_, b) ← reify d (← eval env f.right)
    return (f, add b (a.map (- ·)))
  let rec diffs (i : Nat) (fuel : Nat) : A (List (Fact × Array Int)) := do
    let some (a, b) := (← get).diffs[i]? | return []
    let rows ← (← diffFacts d a b).mapM row
    match fuel with
    | 0 => return rows
    | fuel + 1 => return rows ++ (← diffs (i + 1) fuel)
  let work : A (List (Fact × Array Int)) := do
    let rows ← facts.mapM row
    return rows ++ (← diffs 0 100)
  let (rows, atoms) ← work.run {}
  let n := atoms.terms.size
  -- every atom is at least 0
  let positive ← atoms.terms.toList.zipIdx.mapM fun (v, i) => do
    let t ← quote d v
    return ((⟨.glob "zero", t, .call "refl" [.glob "lzero", .glob "Bool", .glob "true"]⟩ : Fact),
      (Array.replicate (i + 1) (0 : Int)).push 1)
  let all := rows ++ positive
  let start := all.zipIdx.map fun ((_, c), i) =>
    (⟨c, (Array.replicate all.length 0).set! i 1⟩ : Row)
  let some r := search start n | return none
  let used := (all.zip r.uses.toList).flatMap fun ((f, _), k) => List.replicate k f
  let first :: rest := used | return none
  let sum := rest.foldl (init := first) fun f g =>
    { left := .call "add" [f.left, g.left], right := .call "add" [f.right, g.right],
      proof := .call "leq_add" [f.left, f.right, g.left, g.right, f.proof, g.proof] }
  let ((l, u), atoms) ← (do
    let (l, _) ← reify d (← eval env sum.left)
    let (u, _) ← reify d (← eval env sum.right)
    return (l, u) : A (T × T)).run atoms
  let list ← atoms.terms.toList.foldrM (init := T.glob "arith_nil") fun v l =>
    return .call "arith_cons" [← quote d v, l]
  return some (.call "arith_contradiction" [list, l, u, .num ((- r.coef.getD 0 0).toNat - 1),
    .call "refl" [.glob "lzero", .glob "ArithList", .call "arith_vector" [l]], sum.proof])

/-- A proof of `Empty` from the facts. -/
def refute (d : Nat) (known : Facts) : M (Option T) := do
  if let some t ← refuteLeqs d known.leqs then return some t
  -- `n` is the number of cases that remain
  let rec go (n d : Nat) (leqs : List Fact) (aparts : List Apart) : M (Option T) := do
    match n, aparts with
    | n + 1, f :: fs =>
      let side (a b : T) : M (Option T) := do
        let k := (Facts.mk leqs fs).shift
        let new : Fact := ⟨.app (.glob "succ") (a.shift 1), b.shift 1, .var 0⟩
        let some t ← go n (d + 1) (new :: k.leqs) k.aparts | return none
        return some (.lam "h" (.call "Id" [.glob "lzero", .glob "Bool",
          leqT (.app (.glob "succ") a) b, .glob "true"]) t)
      let some p ← side f.left f.right | return none
      let some q ← side f.right f.left | return none
      return some (.call "same_apart" [f.left, f.right, f.proof, p, q])
    | _, _ => refuteLeqs d leqs
  if known.aparts.isEmpty then return none
  go known.aparts.length d known.leqs known.aparts

/-- What a type says. The sides of an equation or a comparison are changed if `swapped`. -/
inductive Claim
  | equal (a b : T)
  | int (a b : T)
  | leq (a b : T) (yes : Bool) (swapped : Bool)
  | same (a b : T) (yes : Bool) (swapped : Bool)
  | empty

/-- Is this a type that `arith` knows? -/
def claim (d : Nat) (A : V) : M (Option Claim) := do
  match ← whnf A with
  | .neu (.glob "Empty") _ => return some .empty
  | .neu (.glob "Id") #[_, B, a, b] =>
    match ← whnf B with
    | .neu (.glob "Nat") _ => return some (.equal (← quote d a) (← quote d b))
    | .neu (.glob "Sum") #[A, B] =>
      unless ← known "int_ext" do return none
      let .neu (.glob "Nat") _ ← whnf A | return none
      let .neu (.glob "Nat") _ ← whnf B | return none
      return some (.int (← quote d a) (← quote d b))
    | .neu (.glob "Bool") _ =>
      match ← whnf a, ← whnf b with
      | .neu (.glob f) #[x, y], .neu (.glob c) #[] => compare f x y c false
      | .neu (.glob c) #[], .neu (.glob f) #[x, y] => compare f x y c true
      | _, _ => return none
    | _ => return none
  | _ => return none
where
  compare (f : String) (x y : V) (c : String) (swapped : Bool) : M (Option Claim) := do
    unless c == "true" || c == "false" do return none
    let x ← quote d x
    let y ← quote d y
    if f == "leq" then return some (.leq x y (c == "true") swapped)
    if f == "same" && (← known "same_apart") then return some (.same x y (c == "true") swapped)
    return none

/-- The equation of numbers that an equation of integers stands for. -/
def intSides (a b : T) : T × T :=
  (.call "add" [.call "int_pos" [a], .call "int_neg" [b]],
    .call "add" [.call "int_pos" [b], .call "int_neg" [a]])

/-- `t`, or the same with its sides changed. -/
def turn (swapped : Bool) (a b t : T) : T := if swapped then symT (.glob "Bool") a b t else t

/-- The facts in a proof `t` of type `A`. -/
def facts (d : Nat) (t : T) (A : V) : M Facts := do
  let truth (yes : Bool) := T.glob (if yes then "true" else "false")
  match ← claim d A with
  | some (.equal a b) => return { leqs := equal a b t }
  | some (.int a b) =>
    let (l, r) := intSides a b
    return { leqs := equal l r (.call "int_parts_eq" [a, b, t]) }
  | some (.leq a b yes swapped) =>
    let t := turn swapped (truth yes) (leqT a b) t
    if yes then return { leqs := [⟨a, b, t⟩] }
    return { leqs := [⟨.app (.glob "succ") b, a, .call "lt_of_not_leq" [a, b, t]⟩] }
  | some (.same a b yes swapped) =>
    let t := turn swapped (truth yes) (.call "same" [a, b]) t
    if yes then return { leqs := equal a b (.call "same_eq" [a, b, t]) }
    return { aparts := [⟨a, b, t⟩] }
  | _ => return {}

/-- A proof of `A` from the facts. -/
def prove (d : Nat) (known : Facts) (A : V) : M (Option T) := do
  let with' (H : T) (new : List Fact) : M (Option T) := do
    let some t ← refute (d + 1) (Facts.append ⟨new, []⟩ known.shift) | return none
    return some (.lam "h" H t)
  let true' (a b : T) := T.call "Id" [.glob "lzero", .glob "Bool", leqT a b, .glob "true"]
  let leq (a b : T) : M (Option T) := do
    let not := T.app (.glob "succ") b
    let some f ← with' (true' not a) [⟨not.shift 1, a.shift 1, .var 0⟩] | return none
    return some (.call "leq_by_contradiction" [a, b, f])
  let equal' (a b : T) : M (Option T) := do
    let some p ← leq a b | return none
    let some q ← leq b a | return none
    return some (.call "leq_antisym" [a, b, p, q])
  match ← claim d A with
  | some (.equal a b) => equal' a b
  | some (.int a b) =>
    let (l, r) := intSides a b
    let some p ← equal' l r | return none
    return some (.call "int_ext" [a, b, p])
  | some (.leq a b true swapped) =>
    let some p ← leq a b | return none
    return some (turn swapped (leqT a b) (.glob "true") p)
  | some (.leq a b false swapped) =>
    let some f ← with' (true' a b) [⟨a.shift 1, b.shift 1, .var 0⟩] | return none
    return some (turn swapped (leqT a b) (.glob "false") (.call "not_leq" [a, b, f]))
  | some (.same a b yes swapped) =>
    let s := T.call "same" [a, b]
    if yes then
      let some p ← equal' a b | return none
      return some (turn swapped s (.glob "true") (.call "same_of_eq" [a, b, p]))
    let H := T.call "Id" [.glob "lzero", .glob "Nat", a, b]
    let some f ← with' H (equal (a.shift 1) (b.shift 1) (.var 0)) | return none
    return some (turn swapped s (.glob "false") (.call "not_same" [a, b, f]))
  | some .empty => refute d known
  | none =>
    let some t ← refute d known | return none
    return some (.split "Empty" false [] (.lam "_" (.glob "Empty") ((← quote d A).shift 1)) [] t)

end Prove.Arith
