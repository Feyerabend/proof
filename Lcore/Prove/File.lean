import Lcore.Prove.Elab

/-! From a file to commands for lcore: recursion becomes induction, and definitions become text. -/

namespace Prove

/-! ## Recursion -/

/-- The answer for `field`, which is a variable, or what it is in an arm of a later `match`. -/
structure Answer where
  field : T
  /-- the type of `field` -/
  type : T
  /-- The variable of the answer, counted from the outside. -/
  answer : Nat
  /-- The answer has the type `motive indices field`. -/
  motive : T
  roles : List (Role × T)
  /-- the number of variables where the answer was bound -/
  depth : Nat
  /-- the number of variables that `motive` and `roles` are under -/
  base : Nat

/-- An error with a list says which parameters must be bound again in the arms. -/
abbrev R := ExceptT (List Nat) M

/-- The indices, if `A` is `F` with parameters and indices. An argument that is a function into `F` is
not counted, since lcore gives no answer for it. -/
def recursive (F : String) (indices : Nat) (A : V) : M (Option (List V)) := do
  match ← whnf A with
  | .neu (.glob F') as =>
    return if F == F' then some (as.extract (as.size - indices) as.size).toList else none
  | _ => return none

/-- Turn calls of `f` into uses of the answers that an eliminator gives. `ρ` says where the variables of
`t` are among the `n` variables of the result. -/
partial def eliminate (f : String) (arity : Nat) (ρ : List Nat) (n : Nat) (answers : List Answer)
    (t : T) : R T := do
  let go := eliminate f arity ρ n answers
  let under (b : T) : R T := eliminate f arity (n :: ρ) (n + 1) answers b
  match t.spine with
  | (.glob c, as) =>
    let as ← as.mapM go
    if c != f then return .call c as
    if as.length < arity then
      throwThe String s!"{f} must have all its arguments where it calls itself"
    let env := variables n
    let mut change := []
    for a in answers do
      let i := a.roles.findIdx (·.1 == .subject)
      unless ← Arith.same n (← eval env as[i]!) (← eval env (a.field.shift (n - a.depth))) do continue
      let mut differ := []
      for ((r, t), j) in a.roles.zipIdx do
        if r == .fixed then
          unless ← Arith.same n (← eval env as[j]!) (← eval env (t.shift (n - a.base))) do
            differ := differ ++ [j]
      if differ.isEmpty then
        let moved := (List.range arity).filterMap fun k =>
          (a.roles.findIdx? (·.1 == .moved k)).map fun j => as[j]!
        return ((T.var (n - 1 - a.answer)).apps moved).apps (as.drop arity)
      if change.isEmpty then change := differ
    if change.isEmpty then
      throwThe String s!"{f} calls itself, but not on a direct part of a parameter"
    throw change
  | (h, as) =>
    let h ← match h with
      | .var i => pure (T.var (n - 1 - ρ.getD i 0))
      | .lam x A b => T.lam x <$> go A <*> under b
      | .bind k x A B => T.bind k x <$> go A <*> under B
      | .pair S a b => T.pair <$> go S <*> go a <*> go b
      | .type l => T.type <$> go l
      | .split F ih roles P arms e =>
        let P ← go P
        let e ← go e
        if F == "Σ" then pure (T.split F ih [] P (← arms.mapM go) e) else
        let some d ← data? F | throwThe String "internal: a declared type"
        let roles ← roles.mapM fun (r, t) => return (r, ← go t)
        -- if `e` has an answer, then so has each form of it
        let v ← eval (variables n) e
        let more ← if arms.any (·.any (fun _ t => match t with | .glob c => c == f | _ => false) 0) then
            answers.filterM fun a => do
              Arith.same n v (← eval (variables n) (a.field.shift (n - a.depth)))
          else pure []
        let k := d.indices + 1
        let rec open' : Nat → T → T
          | j + 1, .lam x A b => .lam x A (open' j b)
          | _, b => pis (more.zipIdx.map fun (a, j) => ("ih", (a.motive.shift (n + k + j - a.base)).apps
              ((List.range k).reverse.map fun i => .var (i + j)))) (b.shift more.length)
        let P' := open' k P
        let arms ← (d.cons.zip arms).mapM fun (c, a) => do
          let con ← match more with
            | [] => pure none
            | m :: _ => do
              let .neu _ ps ← whnf (← eval (variables n) (m.type.shift (n - m.depth)))
                | throwThe String "internal: a type"
              let (con, A) ← conAt c (ps.extract 0 d.params).toList
              pure (some (con, A))
          arm d F roles P' n more con (fieldCount d.params c.type) ρ n answers a
        let ihs := more.map fun a => T.var (n - 1 - a.answer)
        return (T.split F true [] P' arms e).apps (ihs ++ (← as.mapM go))
      | h => pure h
    return h.apps (← as.mapM go)
where
  fieldCount : Nat → T → Nat
    | p, .bind _ _ _ B => fieldCount (p - 1) B + if p == 0 then 1 else 0
    | _, _ => 0
  /-- An arm of the `match` at depth `n`. `con` is the constructor with the fields so far, and its type. -/
  arm (d : Data) (F : String) (roles : List (Role × T)) (P : T) (n : Nat) (more : List Answer)
      (con : Option (V × V)) (fields : Nat) (ρ : List Nat) (m : Nat) (answers : List Answer) (a : T) :
      R T := do
    if fields == 0 then
      let some (con, A) := con | return ← eliminate f arity ρ m answers a
      let A ← whnf A
      let .neu _ is := A | throwThe String "internal: a constructor"
      let is ← (is.extract d.params is.size).toList.mapM (quote m ·)
      let con ← quote m con
      let k := more.length
      let types := more.zipIdx.map fun (a, j) =>
        ("ih", (a.motive.shift (m + j - a.base)).apps ((is ++ [con]).map (·.shift j)))
      let type ← quote m A
      let new := more.zipIdx.map fun (a, j) =>
        { a with field := con.shift k, type := type.shift k, answer := m + j, depth := m + k }
      return lams types (← eliminate f arity ρ (m + k) (answers ++ new) a)
    let .lam x A b := a | throwThe String "internal: an arm"
    let A ← eliminate f arity ρ m answers A
    let env := variables m
    let con ← con.mapM fun (c, C) => do
      let .bind _ _ _ env' B ← whnf C | throwThe String "internal: a constructor"
      return (← apply c (.var m), ← eval (.var m :: env') B)
    match ← recursive F d.indices (← eval env A) with
    | none => return .lam x A (← arm d F roles P n more con (fields - 1) (m :: ρ) (m + 1) answers b)
    | some is =>
      -- the answer comes right after the argument
      let is ← is.mapM (quote (m + 1) ·)
      let new := if roles.isEmpty then answers else
        answers ++ [{
          field := .var 1, type := A.shift 2, answer := m + 1
          motive := P, roles, depth := m + 2, base := n }]
      return .lam x A (.lam s!"{x}_ih" ((P.shift (m + 1 - n)).apps (is ++ [.var 0]))
        (← arm d F roles P n more con (fields - 1) (m :: ρ) (m + 2) new b))

/-! ## Commands -/

def closeType (xs : List (Bool × String × T)) (B : T) : T :=
  xs.foldr (fun (i, x, A) B => .bind (.pi i) x A B) B

def newName (x : String) : M Unit := do
  if reserved.contains x || x.startsWith "Type_" then throw s!"{x} has a meaning already"
  if (← glob? x).isSome then throw s!"{x} is defined already"

def declare (x : String) (type : T) (meaning : Meaning) : M Unit :=
  modify fun s => { s with globs := s.globs.insert x ⟨type, meaning⟩ }

/-- The parameters, with everything found. -/
def parameters (bs : List Binder) : M (Ctx × List (Bool × String × T)) := do
  let mut Γ : Ctx := {}
  let mut out := []
  for b in bs do
    if b.name != "_" && Γ.names.contains b.name then throw s!"two parameters are called {b.name}"
    let A ← type Γ b.type
    settle
    let A ← finish A
    out := (b.implicit, b.name, A) :: out
    Γ ← Γ.push b.name (← Γ.eval A)
  return (Γ, out.reverse)

def clear : M Unit := modify ({ · with holes := #[], later := #[] })

/-- What a theorem or a definition says, for the answer. -/
structure Result where
  line : String
  shown : String

partial def define (isTheorem : Bool) (name : String) (params : List Binder) (type' body : Syn) :
    M Result := do
  newName name
  let (Γ, xs) ← parameters params
  let B ← type Γ type'
  settle
  let B ← finish B
  let whole := closeType xs B
  let lambdas (b : T) : T := xs.foldr (fun (_, x, A) b => .lam x A b) b
  clear
  declare name whole .opaque
  let start ← get
  let n := xs.length
  let rec attempt' (moved : List Nat) : M (T × T) := do
    set start
    let Γ := { Γ with self := some { params := (List.range n).map .var, result := B, moved } }
    let b ← check Γ body (← Γ.eval B)
    settle
    let b ← finish b
    clear
    match ← (eliminate name n (List.range n).reverse n [] b).run with
    | .ok c => return (b, c)
    | .error js =>
      let new := js.filter (!moved.contains ·)
      if new.isEmpty then throw s!"{name} calls itself with other arguments, which is not supported here"
      attempt' (moved ++ new)
  let (b, c) ← attempt' []
  let line := s!":let {name} = ({← emit [] #[] true (lambdas c)} : {← emit [] #[] false whole})"
  declare name whole (if isTheorem then .opaque else .defn n (lambdas b))
  return { line, shown := ← pretty [] 0 whole }

def declareData (F : String) (params : List Binder) (type' : Option Syn) (cons : List (String × Syn)) :
    M Result := do
  newName F
  let (Γ, xs) ← parameters params
  let I ← match type' with
    | some A => type Γ A
    | none => pure (.type (.glob "lzero"))
  settle
  let I ← finish I
  let whole := closeType xs I
  let rec count : T → M Nat
    | .bind (.pi _) _ _ B => (· + 1) <$> count B
    | .type _ => return 0
    | _ => throw "a declared type must end in Type"
  let data : Data := { params := xs.length, indices := ← count I, cons := [] }
  declare F whole (.data data)
  let cons ← cons.mapM fun (c, A) => do
    newName c
    let A ← type Γ A
    settle
    return (c, ← finish A)
  for (c, A) in cons do
    if (← glob? c).isSome then throw s!"{c} is declared twice"
    declare c (closeType (xs.map fun (_, x) => (true, x)) A) (.con F)
  clear
  let all := cons.map fun (c, A) => Con.mk c (closeType (xs.map fun (_, x) => (true, x)) A)
  declare F whole (.data { data with cons := all })
  -- the names of the parameters, as lcore will see them
  let mut names := []
  let mut tys := #[]
  let mut ps := []
  for (_, x, A) in xs do
    let y ← fresh names x
    ps := s!"{y} : {← emit names tys false A}" :: ps
    tys := tys.push (← eval (variables tys.size) A)
    names := y :: names
  let head := if ps.isEmpty then "" else s!" ({", ".intercalate ps.reverse})"
  let is ← if data.indices == 0 then pure "" else pure s!" : {← emit names tys false I}"
  let cs ← cons.mapM fun (c, A) => return s!" {c} : {← emit names tys false A}"
  return { line := s!"data {F}{head}{is} where{" ;".intercalate cs}", shown := ← pretty [] 0 whole }

def Command.name : Command → String
  | .define _ x .. => x
  | .data x .. => s!"data {x}"

/-- The names that a command introduces. -/
def Command.introduces : Command → List String
  | .define _ x .. => [x]
  | .data x _ _ cs => x :: cs.map (·.1)

def Command.run : Command → M Result
  | .define th x ps A b => Prove.define th x ps A b
  | .data x ps A cs => declareData x ps A cs

/-! ## What is there from the start -/

/-- The words of lcore, with their types in the language of `lcoreprove`. -/
def builtin : List (String × String × Meaning) :=
  let data (ps : Nat) (cs : List String) : Meaning := .data ⟨ps, 0, cs.map (⟨·, .glob ""⟩)⟩
  [ ("lsuc", "Level → Level", .prim),
    ("lomega", "Level", .prim), ("lmax", "Level → Level → Level", .prim),
    ("Nat", "Type", data 0 ["zero", "succ"]), ("zero", "Nat", .con "Nat"),
    ("succ", "Nat → Nat", .con "Nat"),
    ("Bool", "Type", data 0 ["true", "false"]), ("true", "Bool", .con "Bool"),
    ("false", "Bool", .con "Bool"),
    ("Unit", "Type", data 0 ["star"]), ("star", "Unit", .con "Unit"),
    ("Empty", "Type", data 0 []),
    ("Sum", "Type → Type → Type", data 2 ["inl", "inr"]),
    ("inl", "{A B : Type} → A → Sum A B", .con "Sum"),
    ("inr", "{A B : Type} → B → Sum A B", .con "Sum"),
    ("Id", "{l : Level} → (A : Type_l) → A → A → Type_l", .prim),
    ("refl", "{l : Level} → {A : Type_l} → (a : A) → Id A a a", .prim),
    ("fst", "{A : Type} → {B : A → Type} → (Σ(x : A). B x) → A", .prim),
    ("snd", "{A : Type} → {B : A → Type} → (p : Σ(x : A). B x) → B (fst p)", .prim),
    ("J", "{l m : Level} → {A : Type_l} → {x : A} → (P : (y : A) → Id A x y → Type_m) → P x (refl x) → {y : A} → (p : Id A x y) → P y p", .prim),
    ("trunc", "{l : Level} → Type_l → Type_l", .prim),
    ("trint", "{l : Level} → {A : Type_l} → A → trunc A", .prim),
    ("squash", "{l : Level} → {A : Type_l} → (x y : trunc A) → Id (trunc A) x y", .prim),
    ("truncrec", "{l m : Level} → {A : Type_l} → {B : Type_m} → ((x y : B) → Id B x y) → (A → B) → trunc A → B", .prim),
    ("funext", "{l m : Level} → {A : Type_l} → {B : A → Type_m} → {f g : (x : A) → B x} → ((x : A) → Id (B x) (f x) (g x)) → Id ((x : A) → B x) f g", .prim) ]

def start : Except String St := do
  let act : M Unit := do
    declare "Level" (.type (.glob "lzero")) .prim
    declare "lzero" (.glob "Level") .prim
    for (x, A, m) in builtin do
      let (A, _) ← Parse.expr.run (← Parse.tokens 1 A.toList)
      -- a pair may lie in any universe
      let A ← if x == "fst" || x == "snd" then pure (T.glob "Unit") else do
        let A ← (type {} A : M T)
        settle
        finish A
      clear
      declare x A m
    -- the types of the constructors
    for F in ["Nat", "Bool", "Unit", "Sum"] do
      let some d ← data? F | throw "internal: a type"
      let cons ← d.cons.mapM fun c => return { c with type := ((← glob? c.name).map (·.type)).getD c.type }
      let some g ← glob? F | throw "internal: a type"
      declare F g.type (.data { d with cons })
    let S := T.bind .sig "x" (.var 1) (.app (.var 1) (.var 0))
    let pre (B : T) : T := .bind (.pi true) "A" (.type (.glob "lzero"))
      (.bind (.pi true) "B" (.bind (.pi false) "_" (.var 0) (.type (.glob "lzero")))
        (.bind (.pi false) "p" S B))
    declare "fst" (pre (.var 2)) .prim
    declare "snd" (pre (.app (.var 1) (.call "fst" [.var 2, .var 1, .var 0]))) .prim
  return (← act.run {}).2

end Prove
