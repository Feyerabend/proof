/-!
# Reading a file

What the readers of the languages have in common. A reader takes tokens from the front of a list,
where each token has the number of its line, and gives an answer or an error.

* `Sound p R`: what `p` reads is what the rules `R` allow.
* `Comp p R F N`: `p` reads all that `R` allows, up to `N` tokens, when `F` holds for what follows.
* `Longest`: the longest run of characters of one sort.

Each language has its own tokens, rules and proofs. For Lark they are in `lark-check/`, and for While
in `while-check/`.
-/

namespace Proof.Reading

abbrev Toks (τ : Type) := List (τ × Nat)
abbrev Ps (τ : Type) := StateT (Toks τ) (Except String)

/-- The line of the next token. -/
def line : Ps τ Nat := fun s => .ok ((s.head?.map (·.2)).getD 0, s)
/-- Take the next token. -/
def pop : Ps τ τ
  | [] => .error "the text has no end"
  | (t, _) :: s => .ok (t, s)
/-- The answer when a limit for the depth is reached. -/
def deep : Ps τ α := do let l ← line; fun _ => .error s!"line {l}: the text is too deep"
/-- Take the next token if it is `t`. -/
def tryT [BEq τ] (t : τ) : Ps τ Bool
  | (u, l) :: s => if u == t then .ok (true, s) else .ok (false, (u, l) :: s)
  | [] => .ok (false, [])

/-! ## What a reader takes and what it leaves -/

abbrev toks (s : Toks τ) : List τ := s.map (·.1)

/-- `p` can go from the tokens `t` to the tokens `r` with the answer `a`. -/
def Run (p : Ps τ α) (t r : List τ) (a : α) : Prop :=
  ∃ s s', toks s = t ∧ p s = .ok (a, s') ∧ toks s' = r

/-- `p` always goes from `t` to `r` with the answer `a`. -/
def Eats (p : Ps τ α) (t r : List τ) (a : α) : Prop :=
  ∀ s, toks s = t → ∃ s', p s = .ok (a, s') ∧ toks s' = r

def Sound (p : Ps τ α) (R : List τ → α → Prop) : Prop :=
  ∀ t r a, Run p t r a → ∃ u, t = u ++ r ∧ R u a

theorem Run.bind {p : Ps τ α} {f : α → Ps τ β} (h : Run (p >>= f) t r b) :
    ∃ a t', Run p t t' a ∧ Run (f a) t' r b := by
  obtain ⟨s, s', h1, h2, h3⟩ := h
  simp only [Bind.bind, StateT.bind, Except.bind] at h2
  split at h2
  · cases h2
  · next v hv => exact ⟨v.1, _, ⟨s, v.2, h1, hv, rfl⟩, ⟨v.2, s', rfl, h2, h3⟩⟩

theorem Run.ret {a : α} (h : Run (pure a : Ps τ α) t r b) : a = b ∧ t = r := by
  obtain ⟨s, s', h1, h2, h3⟩ := h
  cases h2; exact ⟨rfl, h1.symm.trans h3⟩

theorem Run.no {f : Toks τ → String} (h : Run (fun s => .error (f s) : Ps τ α) t r b) : False := by
  obtain ⟨s, s', h1, h2, h3⟩ := h; cases h2

theorem Run.line {f : Nat → Ps τ β} (h : Run (line >>= f) t r b) : ∃ l, Run (f l) t r b := by
  replace h := h.bind
  obtain ⟨a, t', ⟨s, s', h1, h2, h3⟩, h⟩ := h
  cases h2; subst h1 h3; exact ⟨_, h⟩

theorem Run.notDeep (h : Run (deep : Ps τ α) t r b) : False := by
  replace h := h.line
  obtain ⟨l, h⟩ := h
  exact h.no (f := fun _ => _)

theorem Run.pop {f : τ → Ps τ β} (h : Run (pop >>= f) t r b) :
    ∃ a t', t = a :: t' ∧ Run (f a) t' r b := by
  replace h := h.bind
  obtain ⟨a, t', ⟨s, s', h1, h2, h3⟩, h⟩ := h
  cases s with
  | nil => cases h2
  | cons x s => cases h2; exact ⟨_, _, by rw [← h1, ← h3]; rfl, h⟩

theorem Run.snd {p : Ps τ α} {f : α → Ps τ β} (hp : Sound p R) (h : Run (p >>= f) t r b) :
    ∃ a u t', t = u ++ t' ∧ R u a ∧ Run (f a) t' r b := by
  replace h := h.bind
  obtain ⟨a, t', h1, h⟩ := h
  obtain ⟨u, h2, h3⟩ := hp _ _ _ h1
  exact ⟨a, u, t', h2, h3, h⟩

theorem Run.tryT [BEq τ] [LawfulBEq τ] {u : τ} {f : Bool → Ps τ β} (h : Run (tryT u >>= f) t r b) :
    (∃ t', t = u :: t' ∧ Run (f true) t' r b) ∨ (t.head? ≠ some u ∧ Run (f false) t r b) := by
  replace h := h.bind
  obtain ⟨a, t', ⟨s, s', h1, h2, h3⟩, h⟩ := h
  cases s with
  | nil => cases h2; subst h1 h3; exact .inr ⟨by simp, h⟩
  | cons x s =>
    simp only [Reading.tryT] at h2
    split at h2
    · next he => cases h2; subst h1 h3; exact .inl ⟨_, by simp_all, h⟩
    · next he => cases h2; subst h1 h3; exact .inr ⟨by simp_all, h⟩

/-! ## What is allowed is read -/

/-- `p` reads all that `R` allows, up to `N` tokens, when `F` holds for what follows. -/
def Comp (p : Ps τ α) (R : List τ → α → Prop) (F : List τ → Prop) (N : Nat) : Prop :=
  ∀ u r a, R u a → u.length ≤ N → F r → Eats p (u ++ r) r a

theorem Eats.ret : Eats (pure a : Ps τ α) r r a := fun s h => ⟨s, rfl, h⟩

theorem Eats.bind {p : Ps τ α} {f : α → Ps τ β} (h : Eats p t t' a) (h' : Eats (f a) t' r b) :
    Eats (p >>= f) t r b := by
  intro s hs
  obtain ⟨s1, h1, h2⟩ := h s hs
  obtain ⟨s2, h3, h4⟩ := h' s1 h2
  exact ⟨s2, by simp only [Bind.bind, StateT.bind, Except.bind, h1]; exact h3, h4⟩

theorem Eats.line {f : Nat → Ps τ β} (h : ∀ l, Eats (f l) t r b) : Eats (line >>= f) t r b := by
  intro s hs
  obtain ⟨s', h1, h2⟩ := h _ s hs
  exact ⟨s', h1, h2⟩

theorem Eats.pop {f : τ → Ps τ β} (h : Eats (f a) t r b) : Eats (pop >>= f) (a :: t) r b := by
  intro s hs
  cases s with
  | nil => cases hs
  | cons x s =>
    simp only [toks, List.map_cons, List.cons.injEq] at hs
    obtain ⟨rfl, hs⟩ := hs
    exact h s hs

theorem Eats.tryY [BEq τ] [LawfulBEq τ] {w : τ} {f : Bool → Ps τ β}
    (h : Eats (f true) t r b) : Eats (tryT w >>= f) (w :: t) r b := by
  refine .bind (a := true) (t' := t) (fun s hs => ?_) h
  cases s with
  | nil => cases hs
  | cons x s =>
    simp only [toks, List.map_cons, List.cons.injEq] at hs
    exact ⟨s, by simp [tryT, hs.1], hs.2⟩

theorem Eats.tryF [BEq τ] [LawfulBEq τ] {w : τ} {f : Bool → Ps τ β}
    (hw : t.head? ≠ some w) (h : Eats (f false) t r b) : Eats (tryT w >>= f) t r b := by
  refine .bind (a := false) (t' := t) (fun s hs => ?_) h
  cases s with
  | nil => exact ⟨[], rfl, hs⟩
  | cons x s => subst hs; exact ⟨x :: s, by simp_all [tryT], rfl⟩

/-! ## Characters -/

/-- All of `u` satisfy `p`, and the character after them, in `v`, does not. -/
def Longest (p : Char → Bool) (u v : List Char) : Prop :=
  u ≠ [] ∧ (∀ c ∈ u, p c) ∧ ∀ c, v.head? = some c → p c = false

theorem span_eq (p : α → Bool) (l : List α) : l.span p = (l.takeWhile p, l.dropWhile p) := by
  have key : ∀ l acc, List.span.loop p l acc = (acc.reverse ++ l.takeWhile p, l.dropWhile p) := by
    intro l
    induction l with
    | nil => simp [List.span.loop]
    | cons x l ih => intro acc; cases h : p x <;> simp [List.span.loop, h, ih]
  simp [List.span, key]

theorem longest_span (h : ∃ c cs', cs = c :: cs' ∧ p c) :
    Longest p (cs.takeWhile p) (cs.dropWhile p) := by
  obtain ⟨c, cs', rfl, hc⟩ := h
  refine ⟨by simp [hc], fun x hx => ?_, fun x hx => ?_⟩
  · exact List.all_eq_true.1 List.all_takeWhile x hx
  · have := List.head?_dropWhile_not p (c :: cs')
    rw [hx] at this; simpa using this

theorem Longest.span (h : Longest p u v) : (u ++ v).span p = (u, v) := by
  obtain ⟨-, h1, h2⟩ := h
  have hv : v.takeWhile p = [] ∧ v.dropWhile p = v := by
    cases v with
    | nil => simp
    | cons c v => simp [h2 c rfl]
  rw [span_eq, List.takeWhile_append_of_pos h1, List.dropWhile_append_of_pos h1, hv.1,
    hv.2, List.append_nil]

end Proof.Reading
