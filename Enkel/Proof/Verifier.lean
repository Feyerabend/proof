import Enkel.Proof.Compile

/-!
# The verifier accepts the code of an enkel program

The compiler knows how many values a call has on the stack at every instruction that it writes. Here
that is a list of marks beside the code: `some (d, f)` where an instruction begins, if the call has `d`
values there and belongs to the function at `f`, and `none` for an operand. Every instruction fits its
own mark and the marks of those that can come after it. So the verifier never finds anything else than
what the marks say, and never a reason to refuse.

The machine has room for 256 values, and the verifier refuses a program that needs more in one call.
`Program.Fits` counts that beforehand.

* `compile_verified`: the verifier accepts the code of every program that makes sense and fits.
* `enkel_forward`, `enkel_backward`: so the machine without checks does what the program does.
-/

namespace Proof.Enkel
open Std Grow

/-- What the compiler knows beside every word of the code. -/
abbrev Marks := List (Option (Nat × Nat))

/-! ## Marks that fit are accepted -/

section
variable {code : Array Int} {ms : Marks} {d fn i : Nat}

variable (code ms) in
/-- The instruction at `i` fits the marks. -/
def Good (i : Nat) : Prop := ∀ d fn, ms[i]? = some (some (d, fn)) → ∃ fl, flow code i d fn = .ok fl ∧
  (∀ p d', (p, d') ∈ fl.next → ms[p]? = some (some (d', fn))) ∧
  ∀ f k, fl.call = some (f, k) → ms[f]? = some (some (k, f))

variable (ms) in
/-- What the verifier has found out is what the marks say. -/
structure Agrees (t : Table) (work : Work) : Prop where
  seen : ∀ (p : Nat) (x : Nat × Nat), t.seen[p]? = some x → ms[p]? = some (some x)
  args : ∀ f k : Nat, t.args[f]? = some k → ms[f]? = some (some (k, f))
  work : ∀ (p : Nat) (x : Nat × Nat), (p, x) ∈ work → ms[p]? = some (some x)

theorem visit_ok (hl : ms.length = code.size) (hg : ∀ i, Good code ms i)
    (hb : ∀ p x, ms[p]? = some (some x) → p ∈ starts) (h : Agrees ms t ((pc, d, fn) :: work)) :
    ∃ t' work', visit code starts t pc d fn work = .ok (t', work') ∧ Agrees ms t' work' := by
  have hm := h.work pc (d, fn) List.mem_cons_self
  have hw : ∀ (p : Nat) (x : Nat × Nat), (p, x) ∈ work → ms[p]? = some (some x) := fun p x hx => h.work p x (List.mem_cons_of_mem _ hx)
  have hs : pc < code.size := hl ▸ (List.getElem?_eq_some_iff.1 hm).1
  have h2 := hb _ _ hm
  unfold visit
  simp only [ge_iff_le, Nat.not_le.mpr hs, ite_false, h2, not_true_eq_false]
  split
  · next d' fn' h3 =>
    have := h.seen _ _ h3
    rw [hm] at this
    cases this
    exact ⟨t, work, by simp, h.seen, h.args, hw⟩
  · obtain ⟨fl, h4, h5, h6⟩ := hg _ _ _ hm
    simp only [h4]
    have seen : ∀ (p : Nat) (x : Nat × Nat), (t.seen.insert pc (d, fn))[p]? = some x → ms[p]? = some (some x) := by
      intro p x hx
      rw [HashMap.getElem?_insert] at hx
      split at hx
      · next e => cases hx; exact beq_iff_eq.1 e ▸ hm
      · exact h.seen _ _ hx
    have new : ∀ (p : Nat) (x : Nat × Nat), (p, x) ∈ (fl.next.map fun (p, d') => (p, d', fn)) → ms[p]? = some (some x) := by
      intro p x hx
      obtain ⟨⟨q, d'⟩, h7, h8⟩ := List.mem_map.1 hx
      cases h8
      exact h5 _ _ h7
    split
    · exact ⟨_, _, rfl, seen, h.args, fun p x hx => (List.mem_append.1 hx).elim (new p x) (hw p x)⟩
    · next f k hc =>
      have hf := h6 _ _ hc
      split
      · next k' hk =>
        have := h.args _ _ hk
        rw [hf] at this
        cases this
        exact ⟨{ t with seen := t.seen.insert pc (d, fn) }, _, by simp only [ne_eq, not_true_eq_false, ite_false], seen, h.args,
          fun p x hx => (List.mem_append.1 hx).elim (new p x) (hw p x)⟩
      · refine ⟨_, _, rfl, seen, fun g j hj => ?_, fun p x hx => ?_⟩
        · simp only [HashMap.getElem?_insert] at hj
          split at hj
          · next e => cases hj; exact beq_iff_eq.1 e ▸ hf
          · exact h.args _ _ hj
        · rcases List.mem_append.1 hx with hx | hx
          · exact new p x hx
          · rcases List.mem_cons.1 hx with hx | hx
            · cases hx; exact hf
            · exact hw p x hx

theorem follow_ok (hl : ms.length = code.size) (hg : ∀ i, Good code ms i)
    (hb : ∀ p x, ms[p]? = some (some x) → p ∈ starts) (h : Agrees ms t work) :
    ∃ t', follow code starts t work = .ok t' := by
  fun_induction follow code starts t work with
  | case1 t => exact ⟨t, rfl⟩
  | case2 t pc d fn work why hv =>
    obtain ⟨_, _, h1, _⟩ := visit_ok hl hg hb h
    cases hv.symm.trans h1
  | case3 t pc d fn work t1 work1 hv ih =>
    obtain ⟨_, _, h1, h2⟩ := visit_ok hl hg hb h
    cases hv.symm.trans h1
    exact ih h2

end

/-! ## Where instructions begin -/

/-- The marks stand where the instructions begin. -/
inductive Row : List Int → Marks → Prop
  | nil : Row [] []
  | zero (o : Op) (h : o.operands = 0) (r : Row is ms) : Row (o.code :: is) (x :: ms)
  | one (o : Op) (h : o.operands = 1) (r : Row is ms) : Row (o.code :: a :: is) (x :: none :: ms)
  | two (o : Op) (h : o.operands = 2) (r : Row is ms) : Row (o.code :: a :: b :: is) (x :: none :: none :: ms)

section
variable {code : Array Int} {ms ns : Marks} {is js : List Int}

theorem Row.append (h : Row is ms) (h' : Row js ns) : Row (is ++ js) (ms ++ ns) := by
  induction h with
  | nil => exact h'
  | zero o h _ ih => exact .zero o h ih
  | one o h _ ih => exact .one o h ih
  | two o h _ ih => exact .two o h ih

theorem Row.length (h : Row is ms) : ms.length = is.length := by
  induction h <;> simp_all

theorem Row.go (r : Row is ms) (h : Has code.toList a is) (he : a + is.length = code.size) (hf : is.length ≤ n)
    (t : HashMap Nat Unit) : (∀ p, p ∈ t → p ∈ begins.go code n a t) ∧
      ∀ k x, ms[k]? = some (some x) → a + k ∈ begins.go code n a t := by
  have step (o : Op) {n a : Nat} {t : HashMap Nat Unit} (h : code[a]? = some o.code) :
      begins.go code (n + 1) a t = begins.go code n (a + 1 + o.operands) (t.insert a ()) := by
    obtain ⟨ha, h⟩ := Array.getElem?_eq_some_iff.1 h
    simp [begins.go, ha, h, ofCode_code]
  induction r generalizing a n t with
  | nil =>
    refine ⟨fun p hp => ?_, by simp⟩
    simp only [List.length_nil, Nat.add_zero] at he
    cases n <;> simp [begins.go, he, hp]
  | zero o ho r ih | one o ho r ih | two o ho r ih =>
    cases n with
    | zero => simp at hf
    | succ n =>
      simp only [List.length_cons] at hf he
      rw [step o h.at, ho]
      have ih := ih (by first | exact h.tail | exact h.tail.tail | exact h.tail.tail.tail) (by omega) (by omega)
        (n := n) (t.insert a ())
      refine ⟨fun p hp => ih.1 p (by simp [hp]), fun k x hk => ?_⟩
      match k, hk with
      | 0, _ => exact ih.1 a (by simp)
      | k + 1, hk =>
        first
        | · have := ih.2 k x (by simpa using hk)
            rwa [show a + 1 + 0 + k = a + (k + 1) by omega] at this
        | match k, hk with
          | k + 1, hk =>
            first
            | · have := ih.2 k x (by simpa using hk)
                rwa [show a + 1 + 1 + k = a + (k + 1 + 1) by omega] at this
            | match k, hk with
              | k + 1, hk =>
                have := ih.2 k x (by simpa using hk)
                rwa [show a + 1 + 2 + k = a + (k + 1 + 1 + 1) by omega] at this

/-- If all the marks fit, the verifier accepts the code. -/
theorem marks_verified (r : Row code.toList ms) (hg : ∀ i, Good code ms i) (h0 : ms[0]? = some (some (0, 0))) :
    ∃ t, verify code = .ok t := by
  refine follow_ok (ms := ms) (by simpa using r.length) hg (fun p x hx => ?_) ⟨by simp, fun f k h => ?_, ?_⟩
  · have := (r.go (a := 0) (n := code.size) .all (by simp) (by simp) {}).2 p x hx
    rwa [Nat.zero_add] at this
  · simp only [HashMap.getElem?_insert] at h
    split at h
    · next e => cases h; exact beq_iff_eq.1 e ▸ h0
    · simp at h
  · intro p x hx
    simp only [List.mem_singleton] at hx
    cases hx
    exact h0
end

/-! ## The marks beside the code -/

def Rel.marks (d f : Nat) : Rel → Marks
  | eq | lt => [some (d + 2, f)]
  | gt => [some (d + 2, f), some (d + 2, f)]
  | ne | ge => [some (d + 2, f), some (d + 1, f), none, some (d + 2, f)]
  | le => [some (d + 2, f), some (d + 2, f), some (d + 1, f), none, some (d + 2, f)]

/-- There are `d` values when the code begins, and one more when it ends. -/
def Exp.marks (f : Nat) (d : Nat) : Exp → Marks
  | num _ | loc _ => [some (d, f), none]
  | mem _ => [some (d, f), none, some (d + 1, f)]
  | elt _ i => [some (d, f), none] ++ i.marks f (d + 1) ++ [some (d + 2, f), some (d + 1, f)]
  | neg e => [some (d, f), none] ++ e.marks f (d + 1) ++ [some (d + 2, f)]
  | bin _ a b => a.marks f d ++ b.marks f (d + 1) ++ [some (d + 2, f)]
  | rel o a b => a.marks f d ++ b.marks f (d + 1) ++ o.marks d f

def marksAll (f : Nat) : Nat → List Exp → Marks
  | _, [] => []
  | d, e :: es => e.marks f d ++ marksAll f (d + 1) es

def finishMarks (main : Bool) (f d : Nat) : Marks :=
  if main then [some (d, f)] else [some (d, f), none, some (d + 1, f)]

/-- There are `d` values when the code begins, and as many when it ends. -/
def Stmt.marks (main : Bool) (f d : Nat) : Stmt → Marks
  | skip => []
  | setLoc _ e => e.marks f d ++ [some (d + 1, f), none]
  | setMem _ e => [some (d, f), none] ++ e.marks f (d + 1) ++ [some (d + 2, f)]
  | setElt _ i e => [some (d, f), none] ++ i.marks f (d + 1) ++ [some (d + 2, f)] ++ e.marks f (d + 1) ++
      [some (d + 2, f)]
  | call _ args => marksAll f d args ++ [some (d + args.length, f), none, none, some (d + 1, f)]
  | seq s t => s.marks main f d ++ t.marks main f d
  | when c s => c.marks f d ++ [some (d + 1, f), none] ++ s.marks main f d
  | ite c s t => c.marks f d ++ [some (d + 1, f), none] ++ s.marks main f d ++ [some (d, f), none] ++
      t.marks main f d
  | loop c s => c.marks f d ++ [some (d + 1, f), none] ++ s.marks main f d ++ [some (d, f), none]
  | doLoop s c => s.marks main f d ++ c.marks f d ++
      [some (d + 1, f), none, some (d + 2, f), some (d + 1, f), none]
  | ret => finishMarks main f d
  | give e => [some (d, f), none] ++ e.marks f (d + 1) ++ [some (d + 2, f)] ++ finishMarks main f d
  | print e | emit e => e.marks f d ++ [some (d + 1, f)]

def zerosMarks (f : Nat) : Nat → Nat → Marks
  | _, 0 => []
  | d, n + 1 => some (d, f) :: none :: zerosMarks f (d + 1) n

/-- A procedure begins with its arguments on the stack. -/
def Proc.marks (f : Nat) (q : Proc) : Marks :=
  zerosMarks f q.params q.locals ++ q.body.marks false f (q.params + q.locals) ++
    finishMarks false f (q.params + q.locals)

def procsMarks : Nat → List Proc → Marks
  | _, [] => []
  | i, q :: qs => q.marks i ++ procsMarks (i + q.size) qs

def Program.marks (p : Program) : Marks :=
  p.body.marks true 0 0 ++ [some (0, 0)] ++ procsMarks (p.body.size true + 1) p.procs

/-! ## They stand where the instructions begin -/

theorem Rel.row (o : Rel) : Row o.code (o.marks d f) := by
  cases o <;> repeat first | exact .nil | refine .zero _ rfl ?_ | refine .one .push rfl ?_

theorem Exp.row (e : Exp) : Row e.code (e.marks f d) := by
  induction e generalizing d with
  | num | loc => exact .one _ rfl .nil
  | mem => exact .one _ rfl (.zero _ rfl .nil)
  | elt _ _ ih => exact ((Row.one _ rfl .nil).append ih).append (.zero _ rfl (.zero _ rfl .nil))
  | neg _ ih => exact ((Row.one _ rfl .nil).append ih).append (.zero _ rfl .nil)
  | bin o _ _ iha ihb => exact (iha.append ihb).append (.zero _ (by cases o <;> rfl) .nil)
  | rel o _ _ iha ihb => exact (iha.append ihb).append o.row

theorem row_all (es : List Exp) : Row (codeAll es) (marksAll f d es) := by
  induction es generalizing d with
  | nil => exact .nil
  | cons e es ih => exact e.row.append ih

theorem finish_row : Row (finish main) (finishMarks main f d) := by
  cases main
  · exact .one _ rfl (.zero _ rfl .nil)
  · exact .zero _ rfl .nil

theorem Stmt.row (s : Stmt) : Row (s.code pos main i) (s.marks main f d) := by
  induction s generalizing i with
  | skip => exact .nil
  | setLoc _ e => exact e.row.append (.one _ rfl .nil)
  | setMem _ e => exact ((Row.one _ rfl .nil).append e.row).append (.zero _ rfl .nil)
  | setElt _ j e =>
    exact ((((Row.one _ rfl .nil).append j.row).append (.zero _ rfl .nil)).append e.row).append (.zero _ rfl .nil)
  | call _ args => exact (row_all args).append (.two _ rfl (.zero _ rfl .nil))
  | seq _ _ ihs iht => exact ihs.append iht
  | when c _ ihs => exact (c.row.append (.one _ rfl .nil)).append ihs
  | ite c _ _ ihs iht =>
    exact (((c.row.append (.one _ rfl .nil)).append ihs).append (.one _ rfl .nil)).append iht
  | loop c _ ihs => exact ((c.row.append (.one _ rfl .nil)).append ihs).append (.one _ rfl .nil)
  | doLoop _ c ihs => exact (ihs.append c.row).append (.one _ rfl (.zero _ rfl (.one _ rfl .nil)))
  | ret => exact finish_row
  | give e => exact (((Row.one _ rfl .nil).append e.row).append (.zero _ rfl .nil)).append finish_row
  | print e | emit e => exact e.row.append (.zero _ rfl .nil)

theorem zeros_row : Row (zeros n) (zerosMarks f d n) := by
  induction n generalizing d with
  | zero => exact .nil
  | succ n ih => rw [zeros, List.replicate_succ]; exact .one _ rfl ih

theorem Proc.row (q : Proc) : Row (q.code pos i) (q.marks f) := (zeros_row.append q.body.row).append finish_row

theorem procs_row : Row (procsCode pos i qs) (procsMarks i qs) := by
  induction qs generalizing i with
  | nil => exact .nil
  | cons q qs ih => exact q.row.append ih

theorem Program.row (p : Program) : Row p.compile.toList p.marks :=
  (p.body.row.append (.zero _ rfl .nil)).append procs_row

@[simp] theorem Rel.length_marks (o : Rel) : (o.marks d f).length = o.size := by simp [o.row.length]
@[simp] theorem Exp.length_marks (e : Exp) : (e.marks f d).length = e.size := by simp [e.row.length]
@[simp] theorem length_marksAll : (marksAll f d es).length = sizeAll es := by simp [(row_all es).length]
@[simp] theorem Stmt.length_marks (s : Stmt) : (s.marks main f d).length = s.size main := by
  simp [(s.row (pos := id) (i := 0)).length]
@[simp] theorem length_zerosMarks : (zerosMarks f d n).length = 2 * n := by simp [zeros_row.length]
@[simp] theorem Proc.length_marks (q : Proc) : (q.marks f).length = q.size := by
  simp [(q.row (pos := id) (i := 0)).length]

/-! ## How much room the code needs -/

/-- How many values the code puts on top of those that are there. -/
def Exp.need : Exp → Nat
  | num _ | loc _ | mem _ => 1
  | elt _ e | neg e => e.need + 1
  | bin _ a b | rel _ a b => max a.need (b.need + 1)

def needAll : List Exp → Nat
  | [] => 1
  | e :: es => max e.need (needAll es + 1)

def Stmt.need : Stmt → Nat
  | skip => 0
  | ret => 1
  | setLoc _ e | print e | emit e => e.need
  | setMem _ e | give e => e.need + 1
  | setElt _ i e => max i.need e.need + 1
  | call _ args => needAll args
  | seq s t => max s.need t.need
  | when c s | loop c s => max c.need s.need
  | ite c s t => max c.need (max s.need t.need)
  | doLoop s c => max (max s.need c.need) 2

/-- Every call has room for its values. -/
def Program.Fits (p : Program) : Prop :=
  p.body.need ≤ limit ∧
  ∀ q ∈ p.procs, q.params + q.locals + max q.body.need 1 ≤ limit

instance (p : Program) : Decidable p.Fits := inferInstanceAs (Decidable (_ ∧ _))

theorem Exp.need_pos (e : Exp) : 1 ≤ e.need := by induction e <;> simp [need] <;> omega

/-! ## Every instruction fits its marks -/

section
variable {code : Array Int} {ms : Marks} {d fn i j n m : Nat}

variable (ms) in
/-- An instruction begins at `i`, with `d` values, in the function at `f`. -/
def Mark (i d f : Nat) : Prop := ms[i]? = some (some (d, f))

variable (code ms) in
/-- The `n` words from `i` fit the marks. -/
def Fine (i n : Nat) : Prop := ∀ k, i ≤ k → k < i + n → Good code ms k

theorem Fine.append (h : Fine code ms i n) (h' : Fine code ms (i + n) m) : Fine code ms i (n + m) := fun k h1 h2 =>
  if h3 : k < i + n then h k h1 h3 else h' k (by omega) (by omega)

theorem Fine.zero : Fine code ms i 0 := fun _ _ _ => by omega

theorem Good.fine (h : Good code ms i) : Fine code ms i 1 := fun k _ _ => (show k = i by omega) ▸ h

theorem none_fine (h : ms[i]? = some none) : Fine code ms i 1 := Good.fine fun _ _ h' => by simp [h] at h'

theorem Mark.good (h : Mark ms i d fn) (h' : ∃ fl, flow code i d fn = .ok fl ∧
    (∀ p d', (p, d') ∈ fl.next → Mark ms p d' fn) ∧ ∀ f k, fl.call = some (f, k) → Mark ms f k f) :
    Good code ms i := fun d' fn' h2 => by
  cases h.symm.trans h2; exact h'

theorem Mark.lt (hl : ms.length = code.size) (h : Mark ms i d f) : i < code.size :=
  hl ▸ (List.getElem?_eq_some_iff.1 h).1

/-- An instruction that goes on to the next one, whatever its operand is. -/
def _root_.Proof.Grow.Op.plain : Op → Bool
  | .halt | .jmp | .jz | .call | .calli | .ret | .load | .store => false
  | _ => true

theorem good_plain (o : Op) (hl : ms.length = code.size) (h : code[i]? = some o.code) (hm : Mark ms i d fn)
    (hn : Mark ms (i + 1 + o.operands) (d - o.takes + o.leaves) fn) (ht : o.takes ≤ d)
    (hr : d - o.takes + o.leaves ≤ limit) (ho : o.plain = true := by rfl) : Good code ms i := by
  have := hn.lt hl
  refine hm.good ⟨{ next := [(i + 1 + o.operands, d - o.takes + o.leaves)] }, ?_, ?_, nofun⟩
  · unfold flow
    simp only [Array.getD_eq_getD_getElem?, h, Option.getD_some, ofCode_code]
    cases o <;> first | exact absurd ho (by decide) | (simp_all [Op.operands, Op.takes, Op.leaves] <;> (repeat' split) <;> first | rfl | omega)
  · intro p d' h
    simp only [List.mem_singleton] at h
    cases h; exact hn

theorem good_load {k : Nat} (hl : ms.length = code.size) (h : code[i]? = some Op.load.code)
    (h' : code[i + 1]? = some (k : Int)) (hm : Mark ms i d fn) (hn : Mark ms (i + 2) (d + 1) fn) (hk : k < d)
    (hr : d + 1 ≤ limit) : Good code ms i := by
  have := hn.lt hl
  refine hm.good ⟨{ next := [(i + 2, d + 1)] }, ?_, ?_, nofun⟩
  · unfold flow
    simp only [Array.getD_eq_getD_getElem?, h, h', Option.getD_some, ofCode_code]
    simp [Op.operands, Op.takes, Op.leaves]
    (repeat' split) <;> first | rfl | omega
  · intro p d' h
    simp only [List.mem_singleton] at h
    cases h; exact hn

theorem good_store {k : Nat} (hl : ms.length = code.size) (h : code[i]? = some Op.store.code)
    (h' : code[i + 1]? = some (k : Int)) (hm : Mark ms i (d + 1) fn) (hn : Mark ms (i + 2) d fn) (hk : k < d)
    (hr : d ≤ limit) : Good code ms i := by
  have := hn.lt hl
  refine hm.good ⟨{ next := [(i + 2, d)] }, ?_, ?_, nofun⟩
  · unfold flow
    simp only [Array.getD_eq_getD_getElem?, h, h', Option.getD_some, ofCode_code]
    simp [Op.operands, Op.takes, Op.leaves]
    (repeat' split) <;> first | rfl | omega
  · intro p d' h
    simp only [List.mem_singleton] at h
    cases h; exact hn

theorem good_jmp {k : Nat} (hl : ms.length = code.size) (h : code[i]? = some Op.jmp.code)
    (h' : code[i + 1]? = some (k : Int)) (hm : Mark ms i d fn) (hn : Mark ms k d fn)
    (hr : d ≤ limit) : Good code ms i := by
  have := hn.lt hl
  have := (Array.getElem?_eq_some_iff.1 h').1
  refine hm.good ⟨{ next := [(k, d)] }, ?_, ?_, nofun⟩
  · unfold flow
    simp only [Array.getD_eq_getD_getElem?, h, h', Option.getD_some, ofCode_code]
    simp [Op.operands, Op.takes, Op.leaves]
    (repeat' split) <;> first | rfl | omega
  · intro p d' h
    simp only [List.mem_singleton] at h
    cases h; exact hn

theorem good_jz {k : Nat} (hl : ms.length = code.size) (h : code[i]? = some Op.jz.code)
    (h' : code[i + 1]? = some (k : Int)) (hm : Mark ms i (d + 1) fn) (hn : Mark ms (i + 2) d fn)
    (hn' : Mark ms k d fn) (hr : d ≤ limit) : Good code ms i := by
  have := hn.lt hl
  have := hn'.lt hl
  refine hm.good ⟨{ next := [(i + 2, d), (k, d)] }, ?_, ?_, nofun⟩
  · unfold flow
    simp only [Array.getD_eq_getD_getElem?, h, h', Option.getD_some, ofCode_code]
    simp [Op.operands, Op.takes, Op.leaves]
    (repeat' split) <;> first | rfl | omega
  · intro p d' h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> cases h
    · exact hn
    · exact hn'

theorem good_call {k f : Nat} (hl : ms.length = code.size) (h : code[i]? = some Op.call.code)
    (h' : code[i + 1]? = some (f : Int)) (h'' : code[i + 2]? = some (k : Int)) (hm : Mark ms i (d + k) fn)
    (hn : Mark ms (i + 3) (d + 1) fn) (hf : Mark ms f k f) : Good code ms i := by
  have := hn.lt hl
  have := hf.lt hl
  refine hm.good ⟨{ next := [(i + 3, d + 1)], call := some (f, k) }, ?_, ?_, ?_⟩
  · unfold flow
    simp only [Array.getD_eq_getD_getElem?, h, h', h'', Option.getD_some, ofCode_code]
    simp [Op.operands]
    (repeat' split) <;> first | rfl | omega
  · intro p d' h
    simp only [List.mem_singleton] at h
    cases h; exact hn
  · intro p d' h
    cases h; exact hf

theorem good_halt (h : code[i]? = some Op.halt.code) (hm : Mark ms i d fn) (hr : d ≤ limit) : Good code ms i := by
  have := (Array.getElem?_eq_some_iff.1 h).1
  refine hm.good ⟨{ next := [] }, ?_, by simp, nofun⟩
  unfold flow
  simp only [Array.getD_eq_getD_getElem?, h, Option.getD_some, ofCode_code]
  simp [Op.operands, Op.takes, Op.leaves]
  (repeat' split) <;> first | rfl | omega

theorem good_ret (h : code[i]? = some Op.ret.code) (hm : Mark ms i (d + 1) fn) (hf : fn ≠ 0) (hr : d ≤ limit) :
    Good code ms i := by
  have := (Array.getElem?_eq_some_iff.1 h).1
  refine hm.good ⟨{ next := [] }, ?_, by simp, nofun⟩
  unfold flow
  simp only [Array.getD_eq_getD_getElem?, h, Option.getD_some, ofCode_code]
  simp [Op.operands, Op.takes, Op.leaves, hf]
  (repeat' split) <;> first | rfl | omega

/-! The same for a whole instruction with its operands. -/

theorem fine_zero (o : Op) (hl : ms.length = code.size) (h : Has code.toList i (o.code :: is))
    (hm : Has ms i (some (d, fn) :: ns)) (hn : Mark ms (i + 1) e fn) (ht : o.takes ≤ d) (hr : e ≤ limit)
    (he : d - o.takes + o.leaves = e := by rfl) (ho : o.plain = true := by rfl) (h0 : o.operands = 0 := by rfl) :
    Fine code ms i 1 :=
  (good_plain o hl h.at hm.head (by rw [h0, he]; exact hn) ht (he ▸ hr) ho).fine

theorem fine_push (hl : ms.length = code.size) (h : Has code.toList i (Op.push.code :: is))
    (hm : Has ms i (some (d, fn) :: none :: ns)) (hn : Mark ms (i + 2) (d + 1) fn) (hr : d + 1 ≤ limit) :
    Fine code ms i 2 :=
  (good_plain .push hl h.at hm.head hn (Nat.zero_le _) hr).fine.append (none_fine hm.tail.head)

theorem Exp.marks_cons (e : Exp) : ∃ ns, e.marks fn d = some (d, fn) :: ns := by
  induction e generalizing d with
  | bin _ _ _ ih | rel _ _ _ ih => obtain ⟨ns, h⟩ := ih (d := d); exact ⟨_, by simp only [marks, h]; rfl⟩
  | _ => exact ⟨_, rfl⟩

theorem Exp.mark (e : Exp) (h : Has ms i (e.marks fn d)) : Mark ms i d fn := by
  obtain ⟨ns, h'⟩ := e.marks_cons (fn := fn) (d := d)
  exact (h' ▸ h).head

theorem Rel.fine (o : Rel) (hl : ms.length = code.size) (h : Has code.toList i o.code) (hm : Has ms i (o.marks d fn))
    (hn : Mark ms (i + o.size) (d + 1) fn) (hr : d + 2 ≤ limit) : Fine code ms i o.size := by
  have two : 2 ≤ d + 2 := by omega
  cases o with
  | eq => exact fine_zero .eq hl h hm hn two (by omega)
  | lt => exact fine_zero .lt hl h hm hn two (by omega)
  | gt => exact (fine_zero .swap hl h hm hm.tail.head two hr).append (fine_zero .lt hl h.tail hm.tail hn two (by omega))
  | ne =>
    exact (fine_zero .eq hl h hm hm.tail.head two (by omega)).append ((fine_push hl h.tail hm.tail hm.tail.tail.tail.head hr).append
      (fine_zero .eq hl h.tail.tail.tail hm.tail.tail.tail hn two (by omega)))
  | ge =>
    exact (fine_zero .lt hl h hm hm.tail.head two (by omega)).append ((fine_push hl h.tail hm.tail hm.tail.tail.tail.head hr).append
      (fine_zero .eq hl h.tail.tail.tail hm.tail.tail.tail hn two (by omega)))
  | le =>
    exact (fine_zero .swap hl h hm hm.tail.head two hr).append ((fine_zero .lt hl h.tail hm.tail hm.tail.tail.head two (by omega)).append
      ((fine_push hl h.tail.tail hm.tail.tail hm.tail.tail.tail.tail.head hr).append
      (fine_zero .eq hl h.tail.tail.tail.tail hm.tail.tail.tail.tail hn two (by omega))))

theorem Fine.to (h : Fine code ms i n) (e : n = m) : Fine code ms i m := e ▸ h
theorem Mark.to (h : Mark ms i d fn) (e : i = j) : Mark ms j d fn := e ▸ h

theorem Exp.fine (e : Exp) (hl : ms.length = code.size) (hk : e.ok n = true) (hd : n ≤ d) (hr : d + e.need ≤ limit)
    (h : Has code.toList i e.code) (hm : Has ms i (e.marks fn d)) (hn : Mark ms (i + e.size) (d + 1) fn) :
    Fine code ms i e.size := by
  induction e generalizing i d with
  | num => exact fine_push hl h hm hn hr
  | loc k =>
    simp only [Exp.ok, decide_eq_true_eq] at hk
    exact (good_load hl h.at h.at' hm.head hn (by omega) hr).fine.append (none_fine hm.tail.head)
  | mem =>
    exact (fine_push hl h hm hm.tail.tail.head hr).append (fine_zero .loadm hl h.tail.tail hm.tail.tail hn (by simp [Op.takes]) hr)
  | elt a e ih =>
    simp only [Exp.need] at hr
    simp only [Exp.code, Exp.marks, List.append_assoc] at h hm
    have h1 := h.right (n := 2) rfl
    have m1 := hm.right (n := 2) rfl
    have h2 := h1.right (n := e.size) (by simp)
    have m2 := m1.right (n := e.size) (by simp)
    have := e.need_pos
    exact ((fine_push hl h hm (e.mark m1.left) (by omega)).append ((ih hk (by omega) (by omega) h1.left m1.left m2.head).append
      ((fine_zero .add hl h2 m2 m2.tail.head (by simp [Op.takes]) (by omega)).append
        (fine_zero .loadm hl h2.tail m2.tail (hn.to (by simp only [Exp.size]; omega)) (by simp [Op.takes]) (by omega))))).to
        (by simp only [Exp.size]; omega)
  | neg e ih =>
    simp only [Exp.need] at hr
    simp only [Exp.code, Exp.marks, List.append_assoc] at h hm
    have h1 := h.right (n := 2) rfl
    have m1 := hm.right (n := 2) rfl
    have h2 := h1.right (n := e.size) (by simp)
    have m2 := m1.right (n := e.size) (by simp)
    have := e.need_pos
    exact ((fine_push hl h hm (e.mark m1.left) (by omega)).append ((ih hk (by omega) (by omega) h1.left m1.left m2.head).append
      (fine_zero .sub hl h2 m2 (hn.to (by simp only [Exp.size]; omega)) (by simp [Op.takes]) (by omega)))).to
        (by simp only [Exp.size]; omega)
  | bin o a b iha ihb =>
    simp only [Exp.need] at hr
    simp only [Exp.ok, Bool.and_eq_true] at hk
    simp only [Exp.code, Exp.marks, List.append_assoc] at h hm
    have h1 := h.right (n := a.size) (by simp)
    have m1 := hm.right (n := a.size) (by simp)
    have h2 := h1.right (n := b.size) (by simp)
    have m2 := m1.right (n := b.size) (by simp)
    exact ((iha hk.1 hd (by omega) h.left hm.left (b.mark m1.left)).append
      ((ihb hk.2 (by omega) (by omega) h1.left m1.left m2.head).append
      (fine_zero o.op hl h2 m2 (hn.to (by simp only [Exp.size]; omega)) (by cases o <;> simp [BinOp.op, Op.takes]) (by omega)
        (by cases o <;> rfl) (by cases o <;> rfl) (by cases o <;> rfl)))).to (by simp only [Exp.size]; omega)
  | rel o a b iha ihb =>
    simp only [Exp.need] at hr
    simp only [Exp.ok, Bool.and_eq_true] at hk
    simp only [Exp.code, Exp.marks, List.append_assoc] at h hm
    have h1 := h.right (n := a.size) (by simp)
    have m1 := hm.right (n := a.size) (by simp)
    have h2 := h1.right (n := b.size) (by simp)
    have m2 := m1.right (n := b.size) (by simp)
    have := b.need_pos
    have m3 : Mark ms (i + a.size + b.size) (d + 2) fn := by cases o <;> exact m2.head
    exact ((iha hk.1 hd (by omega) h.left hm.left (b.mark m1.left)).append
      ((ihb hk.2 (by omega) (by omega) h1.left m1.left m3).append
      (o.fine hl h2 m2 (hn.to (by simp only [Exp.size]; omega)) (by omega)))).to (by simp only [Exp.size]; omega)

theorem marksAll_mark {es : List Exp} (h : Has ms i (marksAll fn d es ++ some (d + es.length, fn) :: ns)) :
    Mark ms i d fn := by
  cases es with
  | nil => exact h.head
  | cons e es => exact e.mark h.left.left

theorem all_fine {es : List Exp} (hl : ms.length = code.size) (hk : es.all (·.ok n) = true) (hd : n ≤ d)
    (hr : d + needAll es ≤ limit) (h : Has code.toList i (codeAll es))
    (hm : Has ms i (marksAll fn d es ++ some (d + es.length, fn) :: ns)) : Fine code ms i (sizeAll es) := by
  induction es generalizing i d with
  | nil => exact .zero
  | cons e es ih =>
    simp only [needAll] at hr
    simp only [List.all_cons, Bool.and_eq_true] at hk
    simp only [marksAll, List.append_assoc] at hm
    have h' : Has code.toList i (e.code ++ codeAll es) := by simpa [codeAll] using h
    have m1 := hm.right (n := e.size) (by simp)
    rw [show d + (e :: es).length = d + 1 + es.length by simp; omega] at m1
    exact ((e.fine hl hk.1 hd (by omega) h'.left hm.left (marksAll_mark m1)).append
      (ih hk.2 (by omega) (by omega) (h'.right (by simp)) m1)).to (by simp [sizeAll])

theorem finish_mark (h : Has ms i (finishMarks main fn d)) : Mark ms i d fn := by
  cases main <;> exact h.head

theorem finish_fine (hl : ms.length = code.size) (hf : main = false → fn ≠ 0) (hr : d + 1 ≤ limit)
    (h : Has code.toList i (finish main)) (hm : Has ms i (finishMarks main fn d)) :
    Fine code ms i (finishSize main) := by
  cases main with
  | true => exact (good_halt h.at hm.head (by omega)).fine
  | false =>
    exact (fine_push hl h hm hm.tail.tail.head hr).append
      (good_ret h.tail.tail.at hm.tail.tail.head (hf rfl) (by omega)).fine

/-- Where a statement ends, there are as many values as where it begins. -/
theorem Stmt.mark (s : Stmt) (h : Has ms i (s.marks main fn d)) (hn : Mark ms (i + s.size main) d fn) :
    Mark ms i d fn := by
  induction s generalizing i with
  | skip => exact hn
  | setLoc _ e | print e | emit e => exact e.mark h.left
  | setMem | setElt | give => simp only [marks, List.append_assoc] at h; exact h.head
  | call => exact marksAll_mark h
  | seq s t ihs iht =>
    exact ihs h.left (iht (h.right (by simp)) (hn.to (by simp only [size]; omega)))
  | when c | ite c | loop c => simp only [marks, List.append_assoc] at h; exact c.mark h.left
  | doLoop s c ihs =>
    simp only [marks, List.append_assoc] at h
    exact ihs h.left (c.mark (h.right (n := s.size main) (by simp)).left)
  | ret => exact finish_mark h

theorem Stmt.fine {p : Program} {pos : Nat → Nat} (s : Stmt) (hl : ms.length = code.size)
    (hp : ∀ j q, p.procs[j]? = some q → Mark ms (pos j) q.params (pos j)) (hf : main = false → fn ≠ 0)
    (hk : s.ok p d = true) (hr : d + s.need ≤ limit) (h : Has code.toList i (s.code pos main i))
    (hm : Has ms i (s.marks main fn d)) (hn : Mark ms (i + s.size main) d fn) :
    Fine code ms i (s.size main) := by
  induction s generalizing i with
  | skip => exact .zero
  | setLoc k e =>
    simp only [Stmt.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [Stmt.need] at hr
    have h1 := h.right (n := e.size) (by simp)
    have m1 := hm.right (n := e.size) (by simp)
    exact (e.fine hl hk.2 (Nat.le_refl _) hr h.left hm.left m1.head).append
      ((good_store hl h1.at h1.at' m1.head hn hk.1 (by omega)).fine.append (none_fine m1.tail.head))
  | setMem a e =>
    simp only [Stmt.need] at hr
    simp only [Stmt.code, Stmt.marks, List.append_assoc] at h hm
    have h1 := h.right (n := 2) rfl
    have m1 := hm.right (n := 2) rfl
    have h2 := h1.right (n := e.size) (by simp)
    have m2 := m1.right (n := e.size) (by simp)
    exact ((fine_push hl h hm (e.mark m1.left) (by omega)).append
      ((e.fine hl hk (by omega) (by omega) h1.left m1.left m2.head).append
      (fine_zero .storem hl h2 m2 (hn.to (by simp only [Stmt.size]; omega)) (by simp [Op.takes]) (by omega)))).to
        (by simp only [Stmt.size]; omega)
  | setElt a j e =>
    simp only [Stmt.ok, Bool.and_eq_true] at hk
    simp only [Stmt.need] at hr
    simp only [Stmt.code, Stmt.marks, List.append_assoc] at h hm
    have := e.need_pos
    have h1 := h.right (n := 2) rfl
    have m1 := hm.right (n := 2) rfl
    have h2 := h1.right (n := j.size) (by simp)
    have m2 := m1.right (n := j.size) (by simp)
    have h3 := h2.right (n := 1) rfl
    have m3 := m2.right (n := 1) rfl
    have h4 := h3.right (n := e.size) (by simp)
    have m4 := m3.right (n := e.size) (by simp)
    exact ((fine_push hl h hm (j.mark m1.left) (by omega)).append
      ((j.fine hl hk.1 (by omega) (by omega) h1.left m1.left m2.head).append
      ((fine_zero .add hl h2 m2 (e.mark m3.left) (by simp [Op.takes]) (by omega)).append
      ((e.fine hl hk.2 (by omega) (by omega) h3.left m3.left m4.head).append
      (fine_zero .storem hl h4 m4 (hn.to (by simp only [Stmt.size]; omega)) (by simp [Op.takes]) (by omega)))))).to
        (by simp only [Stmt.size]; omega)
  | call j args =>
    simp only [Stmt.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    simp only [Stmt.need] at hr
    obtain ⟨⟨hj, ha⟩, hk⟩ := hk
    have hr' : d + 1 ≤ limit := by cases args <;> simp only [needAll] at hr <;> omega
    have h1 := h.right (n := sizeAll args) (by simp)
    have m1 := hm.right (n := sizeAll args) (by simp)
    have target : Mark ms (pos j) args.length (pos j) := by
      rw [ha, Program.proc]
      simpa [hj] using hp j _ (List.getElem?_eq_getElem hj)
    exact (all_fine hl hk (Nat.le_refl _) hr h.left hm).append
      (((good_call hl h1.at h1.at' h1.tail.tail.at m1.head m1.tail.tail.tail.head target).fine.append
        ((none_fine m1.tail.head).append (none_fine m1.tail.tail.head))).append
      (fine_zero .drop hl h1.tail.tail.tail m1.tail.tail.tail hn (by simp [Op.takes]) (by omega)))
  | seq s t ihs iht =>
    simp only [Stmt.ok, Bool.and_eq_true] at hk
    simp only [Stmt.need] at hr
    have m1 := hm.right (n := s.size main) (by simp)
    have hn := hn.to (j := i + s.size main + t.size main) (by simp only [Stmt.size]; omega)
    exact (ihs hk.1 (by omega) h.left hm.left (t.mark m1 hn)).append (iht hk.2 (by omega) (h.right (by simp)) m1 hn)
  | when c s ihs =>
    simp only [Stmt.ok, Bool.and_eq_true] at hk
    simp only [Stmt.need] at hr
    simp only [Stmt.code, Stmt.marks, List.append_assoc] at h hm
    have h1 := h.right (n := c.size) (by simp)
    have m1 := hm.right (n := c.size) (by simp)
    have h2 := h1.right (n := 2) rfl
    have m2 := m1.right (n := 2) rfl
    have hn := hn.to (j := i + c.size + 2 + s.size main) (by simp only [Stmt.size]; omega)
    exact ((c.fine hl hk.1 (Nat.le_refl _) (by omega) h.left hm.left m1.head).append
      (((good_jz hl h1.at h1.at' m1.head (s.mark m2 hn) hn (by omega)).fine.append (none_fine m1.tail.head)).append
      (ihs hk.2 (by omega) h2 m2 hn))).to (by simp only [Stmt.size]; omega)
  | ite c s t ihs iht =>
    simp only [Stmt.ok, Bool.and_eq_true] at hk
    simp only [Stmt.need] at hr
    simp only [Stmt.code, Stmt.marks, List.append_assoc] at h hm
    have h1 := h.right (n := c.size) (by simp)
    have m1 := hm.right (n := c.size) (by simp)
    have h2 := h1.right (n := 2) rfl
    have m2 := m1.right (n := 2) rfl
    have h3 := h2.right (n := s.size main) (by simp)
    have m3 := m2.right (n := s.size main) (by simp)
    have h4 := h3.right (n := 2) rfl
    have m4 := m3.right (n := 2) rfl
    have hn := hn.to (j := i + c.size + 2 + s.size main + 2 + t.size main) (by simp only [Stmt.size]; omega)
    have no := t.mark m4 hn
    exact ((c.fine hl hk.1.1 (Nat.le_refl _) (by omega) h.left hm.left m1.head).append
      (((good_jz hl h1.at h1.at' m1.head (s.mark m2.left m3.head) no (by omega)).fine.append (none_fine m1.tail.head)).append
      ((ihs hk.1.2 (by omega) h2.left m2.left m3.head).append
      (((good_jmp hl h3.at h3.at' m3.head hn (by omega)).fine.append (none_fine m3.tail.head)).append
      (iht hk.2 (by omega) h4 m4 hn))))).to (by simp only [Stmt.size]; omega)
  | loop c s ihs =>
    simp only [Stmt.ok, Bool.and_eq_true] at hk
    simp only [Stmt.need] at hr
    simp only [Stmt.code, Stmt.marks, List.append_assoc] at h hm
    have h1 := h.right (n := c.size) (by simp)
    have m1 := hm.right (n := c.size) (by simp)
    have h2 := h1.right (n := 2) rfl
    have m2 := m1.right (n := 2) rfl
    have h3 := h2.right (n := s.size main) (by simp)
    have m3 := m2.right (n := s.size main) (by simp)
    have hn := hn.to (j := i + c.size + 2 + s.size main + 2) (by simp only [Stmt.size]; omega)
    exact ((c.fine hl hk.1 (Nat.le_refl _) (by omega) h.left hm.left m1.head).append
      (((good_jz hl h1.at h1.at' m1.head (s.mark m2.left m3.head) hn (by omega)).fine.append (none_fine m1.tail.head)).append
      ((ihs hk.2 (by omega) h2.left m2.left m3.head).append
      ((good_jmp hl h3.at h3.at' m3.head (c.mark hm.left) (by omega)).fine.append (none_fine m3.tail.head))))).to
        (by simp only [Stmt.size]; omega)
  | doLoop s c ihs =>
    simp only [Stmt.ok, Bool.and_eq_true] at hk
    simp only [Stmt.need] at hr
    simp only [Stmt.code, Stmt.marks, List.append_assoc] at h hm
    have h1 := h.right (n := s.size main) (by simp)
    have m1 := hm.right (n := s.size main) (by simp)
    have h2 := h1.right (n := c.size) (by simp)
    have m2 := m1.right (n := c.size) (by simp)
    have hn := hn.to (j := i + s.size main + c.size + 5) (by simp only [Stmt.size]; omega)
    have hc := c.mark m1.left
    exact ((ihs hk.2 (by omega) h.left hm.left hc).append
      ((c.fine hl hk.1 (Nat.le_refl _) (by omega) h1.left m1.left m2.head).append
      ((fine_push hl h2 m2 m2.tail.tail.head (by omega)).append
      ((fine_zero .eq hl h2.tail.tail m2.tail.tail m2.tail.tail.tail.head (by simp [Op.takes]) (by omega)).append
      ((good_jz hl h2.tail.tail.tail.at h2.tail.tail.tail.at' m2.tail.tail.tail.head hn (s.mark hm.left hc) (by omega)).fine.append
        (none_fine m2.tail.tail.tail.tail.head)))))).to (by simp only [Stmt.size]; omega)
  | ret => exact finish_fine hl hf hr h hm
  | give e =>
    simp only [Stmt.need] at hr
    simp only [Stmt.code, Stmt.marks, List.append_assoc] at h hm
    have h1 := h.right (n := 2) rfl
    have m1 := hm.right (n := 2) rfl
    have h2 := h1.right (n := e.size) (by simp)
    have m2 := m1.right (n := e.size) (by simp)
    have m3 := m2.right (n := 1) rfl
    exact ((fine_push hl h hm (e.mark m1.left) (by omega)).append
      ((e.fine hl hk (by omega) (by omega) h1.left m1.left m2.head).append
      ((fine_zero .storem hl h2 m2 (finish_mark m3) (by simp [Op.takes]) (by omega)).append
      (finish_fine hl hf (by omega) (h2.right (n := 1) rfl) m3)))).to (by simp only [Stmt.size]; omega)
  | print e =>
    simp only [Stmt.need] at hr
    have h1 := h.right (n := e.size) (by simp)
    have m1 := hm.right (n := e.size) (by simp)
    exact (e.fine hl hk (Nat.le_refl _) hr h.left hm.left m1.head).append
      (fine_zero .print hl h1 m1 hn (by simp [Op.takes]) (by omega))
  | emit e =>
    simp only [Stmt.need] at hr
    have h1 := h.right (n := e.size) (by simp)
    have m1 := hm.right (n := e.size) (by simp)
    exact (e.fine hl hk (Nat.le_refl _) hr h.left hm.left m1.head).append
      (fine_zero .emit hl h1 m1 hn (by simp [Op.takes]) (by omega))

theorem zeros_mark (h : Has ms i (zerosMarks fn d n)) (hn : Mark ms (i + 2 * n) (d + n) fn) : Mark ms i d fn := by
  cases n with
  | zero => exact hn
  | succ => exact h.head

theorem zeros_fine (hl : ms.length = code.size) (hr : d + n ≤ limit) (h : Has code.toList i (zeros n))
    (hm : Has ms i (zerosMarks fn d n)) (hn : Mark ms (i + 2 * n) (d + n) fn) : Fine code ms i (2 * n) := by
  induction n generalizing i d with
  | zero => exact .zero
  | succ n ih =>
    rw [zeros, List.replicate_succ] at h
    have hn : Mark ms (i + 2 + 2 * n) (d + 1 + n) fn := by
      rwa [show i + 2 + 2 * n = i + 2 * (n + 1) by omega, show d + 1 + n = d + (n + 1) by omega]
    exact ((fine_push hl h hm (zeros_mark hm.tail.tail hn) (by omega)).append
      (ih (by omega) h.tail.tail hm.tail.tail hn)).to (by omega)

theorem Proc.mark (q : Proc) (h : Has ms i (q.marks f)) : Mark ms i q.params f := by
  simp only [marks, List.append_assoc] at h
  have h1 := h.right (n := 2 * q.locals) (by simp)
  exact zeros_mark h.left (q.body.mark h1.left (finish_mark (h1.right (by simp))))

theorem Proc.fine {p : Program} {pos : Nat → Nat} (q : Proc) (hl : ms.length = code.size)
    (hp : ∀ j q, p.procs[j]? = some q → Mark ms (pos j) q.params (pos j)) (hf : i ≠ 0)
    (hk : q.body.ok p (q.params + q.locals) = true) (hr : q.params + q.locals + max q.body.need 1 ≤ limit)
    (h : Has code.toList i (q.code pos i)) (hm : Has ms i (q.marks i)) : Fine code ms i q.size := by
  simp only [marks, Proc.code, List.append_assoc] at h hm
  have h1 := h.right (n := 2 * q.locals) (by simp)
  have m1 := hm.right (n := 2 * q.locals) (by simp)
  have m2 := m1.right (n := q.body.size false) (by simp)
  have hn := finish_mark m2
  exact ((zeros_fine hl (by omega) h.left hm.left (q.body.mark m1.left hn)).append
    ((q.body.fine hl hp (fun _ => hf) hk (by omega) h1.left m1.left hn).append
    (finish_fine hl (fun _ => hf) (by omega) (h1.right (by simp)) m2))).to (by simp only [size, finishSize]; simp; omega)

theorem procs_fine {p : Program} {pos : Nat → Nat} {qs : List Proc} (hl : ms.length = code.size)
    (hp : ∀ j q, p.procs[j]? = some q → Mark ms (pos j) q.params (pos j)) (hf : i ≠ 0)
    (hk : ∀ q ∈ qs, q.body.ok p (q.params + q.locals) = true ∧ q.params + q.locals + max q.body.need 1 ≤ limit)
    (h : Has code.toList i (procsCode pos i qs)) (hm : Has ms i (procsMarks i qs)) :
    Fine code ms i (qs.map Proc.size).sum := by
  induction qs generalizing i with
  | nil => exact .zero
  | cons q qs ih =>
    have hq := hk q List.mem_cons_self
    exact (q.fine hl hp hf hq.1 hq.2 h.left hm.left).append
      (ih (by omega) (fun q hq => hk q (List.mem_cons_of_mem _ hq)) (h.right (by simp)) (hm.right (by simp)))
end

@[simp] theorem length_procsCode {pos : Nat → Nat} : (procsCode pos i qs).length = (qs.map Proc.size).sum := by
  induction qs generalizing i <;> simp_all [procsCode]

theorem Program.good (p : Program) (ok : p.Ok) (fits : p.Fits) (i : Nat) : Good p.compile p.marks i := by
  have hl : p.marks.length = p.compile.size := by simpa using p.row.length
  have h : Has p.compile.toList 0 (p.body.code p.pos true 0 ++ ([Op.halt.code] ++ procsCode p.pos (p.body.size true + 1) p.procs)) := by
    rw [← List.append_assoc]; exact .all
  have hm : Has p.marks 0 (p.body.marks true 0 0 ++ ([some (0, 0)] ++ procsMarks (p.body.size true + 1) p.procs)) := by
    rw [← List.append_assoc]; exact .all
  have h1 := h.right (n := p.body.size true) (by simp)
  have m1 := hm.right (n := p.body.size true) (by simp)
  have h2 := (h1.right (n := 1) rfl).to (j := p.body.size true + 1) (by omega)
  have m2 : Has p.marks (p.body.size true + 1) (procsMarks (p.body.size true + 1) p.procs) := by
    have := m1.right (n := 1) rfl
    rwa [Nat.zero_add] at this
  have hp : ∀ j q, p.procs[j]? = some q → Mark p.marks (p.pos j) q.params (p.pos j) := fun j q hq =>
    q.mark (procs_has (f := fun i q => q.marks i) (g := procsMarks) (fun _ q => q.length_marks) (fun _ _ _ => rfl) m2 hq)
  have all := ((p.body.fine (main := true) hl hp (fun h => absurd h (by decide)) ok.1 (by have := fits.1; omega) h.left hm.left m1.head).append
    (good_halt h1.at m1.head (Nat.zero_le _)).fine).append
    (by rw [Nat.zero_add]; exact procs_fine hl hp (by omega) (fun q hq => ⟨ok.2 q hq, fits.2 q hq⟩) h2 m2)
  intro d fn hi
  refine all i (Nat.zero_le _) ?_ d fn hi
  have := (List.getElem?_eq_some_iff.1 hi).1
  rw [p.row.length] at this
  simp [Program.compile] at this
  omega

/-- The verifier accepts the code of every program that makes sense and fits. -/
theorem compile_verified {p : Program} (ok : p.Ok) (fits : p.Fits) :
    ∃ t, verify p.compile = .ok t :=
  marks_verified p.row (p.good ok fits) <| by
    have hm : Has p.marks 0 (p.body.marks true 0 0 ++ ([some (0, 0)] ++ procsMarks (p.body.size true + 1) p.procs)) := by
      rw [← List.append_assoc]; exact .all
    exact p.body.mark hm.left (hm.right (n := p.body.size true) (by simp)).head

/-! ## The machine without checks -/

variable {p : Program} {room : Mem → Nat → Bool}

/-- What the program does, the machine without checks does too, unless it is full first. Then it has
printed the beginning of what the program prints. -/
theorem enkel_forward (ok : p.Ok) (fits : p.Fits) {s : State p}
    (r : Reach (start p) s) :
    ∃ m, Reach (Grow.start p.compile room false) m ∧
      (Alike s m ∨ Full m ∧ m.mem.out <:+ s.conf.out) :=
  have ⟨_, hv⟩ := compile_verified ok fits
  unchecked_forward ok hv r

/-- What the machine without checks does, the program does too: it prints the same, and if the machine
stops, the program stops for the same reason, unless the machine is full. -/
theorem enkel_backward (ok : p.Ok) (fits : p.Fits)
    {m : Grow.State p.compile room false}
    (r : Reach (Grow.start p.compile room false) m) :
    ∃ s, Reach (start p) s ∧ m.mem.out = s.conf.out ∧
      (m.status = .running ∨ m.status = s.status ∨ Full m) :=
  have ⟨_, hv⟩ := compile_verified ok fits
  unchecked_backward ok hv r

end Proof.Enkel
