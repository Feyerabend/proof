import Lark.Proof.Theorems

/-!
# The calls of a computation

A computation in Lark that ends has only made a few calls. Here a computation is written with a
list of them. Two values that cannot be told apart by those calls also give results that cannot
be told apart.
-/

namespace Proof.Lark

/-! ## Computing with a list of the calls -/

variable [Decls]

/-- A function and what it is called with. -/
structure Call where
  {a b : Ty}
  f : Expr [] (.fn a b)
  x : Expr [] a

/-- `e` computes to `v` with `n` calls of functions, and all of them are in `L`. -/
inductive Big (L : List Call) : Nat → Expr [] t → Expr [] t → Prop
  | int   : Big L 0 (.litInt n) (.litInt n)
  | flt   : Big L 0 .litFlt .litFlt
  | bool  : Big L 0 (.litBool b) (.litBool b)
  | str   : Big L 0 (.litStr s) (.litStr s)
  | unit  : Big L 0 .unit .unit
  | lam   : Big L 0 (.lam b) (.lam b)
  | recfn : Big L 0 (.recfn b) (.recfn b)
  | beta  : Big L i f (.lam b) → Big L j x y → Big L k (b.inst y) v → ⟨.lam b, y⟩ ∈ L → Big L (i + j + k + 1) (.app f x) v
  | betaRec : Big L i f (.recfn b) → Big L j x y → Big L k (b.inst₂ y (.recfn b)) v → ⟨.recfn b, y⟩ ∈ L →
      Big L (i + j + k + 1) (.app f x) v
  | letE  : Big L i e w → Big L j (b.inst w) v → Big L (i + j) (.letE e b) v
  | iteT  : Big L i c (.litBool true) → Big L j x v → Big L (i + j) (.ite c x y) v
  | iteF  : Big L i c (.litBool false) → Big L j y v → Big L (i + j) (.ite c x y) v
  | arith : Big L i x (.litInt m) → Big L j y (.litInt n) → Big L (i + j) (.arith f x y) (.litInt (f m n))
  | cmp   : Big L i x (.litInt m) → Big L j y (.litInt n) → Big L (i + j) (.cmp f x y) (.litBool (f m n))
  | prim  : Big L i x w → Big L i (.prim p x) (p.eval w)
  | pair  : Big L i x v → Big L j y w → Big L (i + j) (.pair x y) (.pair v w)
  | inl   : Big L i x v → Big L i (.inl x) (.inl v)
  | inr   : Big L i x v → Big L i (.inr x) (.inr v)
  | con   : Big L i x v → Big L i (.con x) (.con v)
  | split : Big L i e (.pair x y) → Big L j (b.inst₂ y x) v → Big L (i + j) (.split e b) v
  | caseL : Big L i e (.inl x) → Big L j (l.inst x) v → Big L (i + j) (.case e l r) v
  | caseR : Big L i e (.inr x) → Big L j (r.inst x) v → Big L (i + j) (.case e l r) v
  | «open» : Big L i e (.con x) → Big L j (b.inst x) v → Big L (i + j) (.open e b) v

namespace Big

theorem val {v : Expr [] t} (h : IsVal v) : Big L 0 v v := by
  induction h with
  | pair _ _ hx hy => exact .pair hx hy
  | inl _ h => exact .inl h
  | inr _ h => exact .inr h
  | con _ h => exact .con h
  | _ => constructor

theorem isVal {e v : Expr [] t} (h : Big L n e v) : IsVal v := by
  induction h with
  | pair _ _ hx hy => exact .pair hx hy
  | inl _ h => exact .inl h
  | inr _ h => exact .inr h
  | con _ h => exact .con h
  | prim => exact Prim.eval_isVal ..
  | _ => first | assumption | constructor

theorem of_val {v w : Expr [] t} (hv : IsVal v) (h : Big L n v w) : n = 0 ∧ w = v := by
  induction hv generalizing n with
  | pair _ _ hx hy =>
    cases h with
    | pair h k => obtain ⟨rfl, rfl⟩ := hx h; obtain ⟨rfl, rfl⟩ := hy k; exact ⟨rfl, rfl⟩
  | inl _ ih => cases h with | inl h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | inr _ ih => cases h with | inr h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | con _ ih => cases h with | con h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | _ => cases h; exact ⟨rfl, rfl⟩

theorem mono {M : List Call} {e v : Expr [] t} (h : Big L n e v) (k : L ⊆ M) : Big M n e v := by
  induction h with
  | beta _ _ _ m a b c => exact .beta a b c (k m)
  | betaRec _ _ _ m a b c => exact .betaRec a b c (k m)
  | iteT _ _ a b => exact .iteT a b
  | iteF _ _ a b => exact .iteF a b
  | caseL _ _ a b => exact .caseL a b
  | caseR _ _ a b => exact .caseR a b
  | _ => constructor <;> assumption

theorem called {v : Expr [] (.fn a b)} (hv : IsVal v) (hx : IsVal x) (h : Big L n (.app v x) w) :
    ⟨v, x⟩ ∈ L := by
  cases h with
  | beta p q _ m => cases (of_val hv p).2; cases (of_val hx q).2; exact m
  | betaRec p q _ m => cases (of_val hv p).2; cases (of_val hx q).2; exact m

theorem before {e e' v : Expr [] t} (s : Step e e') (h : Big L n e' v) : ∃ M : List Call, L ⊆ M ∧ ∃ m, Big M m e v := by
  induction s generalizing n with
  | beta hx => exact ⟨_ :: _, List.subset_cons_self .., _,
      .beta .lam (.val hx) (h.mono (List.subset_cons_self ..)) List.mem_cons_self⟩
  | betaRec hx => exact ⟨_ :: _, List.subset_cons_self .., _,
      .betaRec .recfn (.val hx) (h.mono (List.subset_cons_self ..)) List.mem_cons_self⟩
  | iteT => exact ⟨_, fun _ h => h, _, .iteT .bool h⟩
  | iteF => exact ⟨_, fun _ h => h, _, .iteF .bool h⟩
  | letV hx => exact ⟨_, fun _ h => h, _, .letE (.val hx) h⟩
  | arithV => cases h; exact ⟨_, fun _ h => h, _, .arith .int .int⟩
  | cmpV => cases h; exact ⟨_, fun _ h => h, _, .cmp .int .int⟩
  | primV hx =>
    obtain ⟨rfl, rfl⟩ := of_val (Prim.eval_isVal ..) h
    exact ⟨_, fun _ h => h, _, .prim (.val hx)⟩
  | splitV hx hy => exact ⟨_, fun _ h => h, _, .split (.pair (.val hx) (.val hy)) h⟩
  | caseL hx => exact ⟨_, fun _ h => h, _, .caseL (.inl (.val hx)) h⟩
  | caseR hx => exact ⟨_, fun _ h => h, _, .caseR (.inr (.val hx)) h⟩
  | openV hx => exact ⟨_, fun _ h => h, _, .open (.con (.val hx)) h⟩
  | app₁ _ ih | app₂ _ _ ih =>
    cases h with
    | beta a b c m =>
      first
      | obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .beta a (b.mono s) (c.mono s) (s m)⟩
      | obtain ⟨_, s, _, b⟩ := ih b; exact ⟨_, s, _, .beta (a.mono s) b (c.mono s) (s m)⟩
    | betaRec a b c m =>
      first
      | obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .betaRec a (b.mono s) (c.mono s) (s m)⟩
      | obtain ⟨_, s, _, b⟩ := ih b; exact ⟨_, s, _, .betaRec (a.mono s) b (c.mono s) (s m)⟩
  | ite _ ih =>
    cases h with
    | iteT a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .iteT a (b.mono s)⟩
    | iteF a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .iteF a (b.mono s)⟩
  | letE _ ih => cases h with | letE a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .letE a (b.mono s)⟩
  | arith₁ _ ih => cases h with | arith a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .arith a (b.mono s)⟩
  | arith₂ _ _ ih => cases h with | arith a b => obtain ⟨_, s, _, b⟩ := ih b; exact ⟨_, s, _, .arith (a.mono s) b⟩
  | cmp₁ _ ih => cases h with | cmp a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .cmp a (b.mono s)⟩
  | cmp₂ _ _ ih => cases h with | cmp a b => obtain ⟨_, s, _, b⟩ := ih b; exact ⟨_, s, _, .cmp (a.mono s) b⟩
  | prim _ ih => cases h with | prim a => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .prim a⟩
  | pair₁ _ ih => cases h with | pair a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .pair a (b.mono s)⟩
  | pair₂ _ _ ih => cases h with | pair a b => obtain ⟨_, s, _, b⟩ := ih b; exact ⟨_, s, _, .pair (a.mono s) b⟩
  | inl _ ih => cases h with | inl a => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .inl a⟩
  | inr _ ih => cases h with | inr a => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .inr a⟩
  | con _ ih => cases h with | con a => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .con a⟩
  | split _ ih => cases h with | split a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .split a (b.mono s)⟩
  | case _ ih =>
    cases h with
    | caseL a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .caseL a (b.mono s)⟩
    | caseR a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .caseR a (b.mono s)⟩
  | «open» _ ih => cases h with | «open» a b => obtain ⟨_, s, _, a⟩ := ih a; exact ⟨_, s, _, .open a (b.mono s)⟩

theorem of_ev {e v : Expr [] t} (h : Ev e v) : ∃ (L : List Call) (n : Nat), Big L n e v := by
  obtain ⟨hv, k, s⟩ := h
  induction s with
  | refl => exact ⟨[], _, .val hv⟩
  | cons s _ ih => obtain ⟨_, _, b⟩ := ih hv; obtain ⟨M, _, m, b⟩ := before s b; exact ⟨M, m, b⟩

theorem det {M : List Call} {e v w : Expr [] t} (h : Big L n e v) (k : Big M m e w) : v = w := by
  induction h generalizing m with
  | beta _ _ _ _ ha hb hc =>
    cases k with
    | beta a b c => cases ha a; cases hb b; exact hc c
    | betaRec a b c => cases ha a
  | betaRec _ _ _ _ ha hb hc =>
    cases k with
    | beta a b c => cases ha a
    | betaRec a b c => cases ha a; cases hb b; exact hc c
  | letE _ _ ha hb => cases k with | letE a b => cases ha a; exact hb b
  | iteT _ _ ha hb => cases k with
    | iteT a b => exact hb b
    | iteF a b => cases ha a
  | iteF _ _ ha hb => cases k with
    | iteT a b => cases ha a
    | iteF a b => exact hb b
  | arith _ _ ha hb => cases k with | arith a b => cases ha a; cases hb b; rfl
  | cmp _ _ ha hb => cases k with | cmp a b => cases ha a; cases hb b; rfl
  | prim _ ha => cases k with | prim a => cases ha a; rfl
  | pair _ _ ha hb => cases k with | pair a b => cases ha a; cases hb b; rfl
  | inl _ ha => cases k with | inl a => cases ha a; rfl
  | inr _ ha => cases k with | inr a => cases ha a; rfl
  | con _ ha => cases k with | con a => cases ha a; rfl
  | split _ _ ha hb => cases k with | split a b => cases ha a; exact hb b
  | caseL _ _ ha hb => cases k with
    | caseL a b => cases ha a; exact hb b
    | caseR a b => cases ha a
  | caseR _ _ ha hb => cases k with
    | caseL a b => cases ha a
    | caseR a b => cases ha a; exact hb b
  | «open» _ _ ha hb => cases k with | «open» a b => cases ha a; exact hb b
  | _ => cases k; rfl

end Big

/-! ## Values that cannot be told apart -/

/-- Two values with the same shape, whose functions are related by `R`. -/
inductive Lift (R : ∀ a b, Expr [] (.fn a b) → Expr [] (.fn a b) → Prop) : {t : Ty} → Expr [] t → Expr [] t → Prop
  | int  : Lift R (.litInt n) (.litInt n)
  | flt  : Lift R .litFlt .litFlt
  | bool : Lift R (.litBool b) (.litBool b)
  | str  : Lift R (.litStr s) (.litStr s)
  | unit : Lift R .unit .unit
  | fn {a b : Ty} {v w : Expr [] (.fn a b)} : IsVal v → IsVal w → R a b v w → Lift R v w
  | pair : Lift R x x' → Lift R y y' → Lift R (.pair x y) (.pair x' y')
  | inl  : Lift R x x' → Lift R (.inl x) (.inl x')
  | inr  : Lift R x x' → Lift R (.inr x) (.inr x')
  | con  : Lift R x x' → Lift R (.con x) (.con x')

/-- The two values cannot be told apart by the calls in `L`, with `n` calls for the first and
`m` for the second. -/
def W (L : List Call) (n m : Nat) {t : Ty} (v w : Expr [] t) : Prop :=
  Lift (fun _ _ v v' => ∀ k, (_ : k < n) → ∀ j < m, ∀ x y, W L k j x y → ∀ c ≤ k, ∀ d ≤ j, ∀ w w',
    Big L (c + 1) (.app v x) w → Big L (d + 1) (.app v' y) w' → W L (k - c) (j - d) w w') v w
termination_by n

theorem Lift.map (h : ∀ a b v w, R a b v w → R' a b v w) {v w : Expr [] t} (k : Lift R v w) : Lift R' v w := by
  induction k with
  | fn a b r => exact .fn a b (h _ _ _ _ r)
  | _ => constructor <;> assumption

theorem Lift.vals {v w : Expr [] t} (k : Lift R v w) : IsVal v ∧ IsVal w := by
  induction k with
  | fn a b => exact ⟨a, b⟩
  | pair _ _ a b => exact ⟨.pair a.1 b.1, .pair a.2 b.2⟩
  | inl _ a => exact ⟨.inl a.1, .inl a.2⟩
  | inr _ a => exact ⟨.inr a.1, .inr a.2⟩
  | con _ a => exact ⟨.con a.1, .con a.2⟩
  | _ => constructor <;> constructor

theorem W.vals {v w : Expr [] t} (h : W L n m v w) : IsVal v ∧ IsVal w := by
  rw [W] at h; exact h.vals

theorem W.mono {v w : Expr [] t} (h : W L n m v w) (a : n' ≤ n) (b : m' ≤ m) : W L n' m' v w := by
  rw [W] at h ⊢
  exact h.map fun _ _ _ _ r k hk j hj => r k (by omega) j (by omega)

theorem Lift.flip {v w : Expr [] t} (k : Lift R v w) (h : ∀ a b v w, R a b v w → R' a b w v) : Lift R' w v := by
  induction k with
  | fn a b r => exact .fn b a (h _ _ _ _ r)
  | _ => constructor <;> assumption

theorem W.symm {v w : Expr [] t} (h : W L n m v w) : W L m n w v := by
  generalize e : n + m = s
  induction s using Nat.strongRecOn generalizing n m t with
  | ind s ih =>
    rw [W] at h ⊢
    exact h.flip fun _ _ _ _ r k hk j hj x y q c hc d hd w w' p p' =>
      ih _ (by omega) (r j hj k hk y x (ih _ (by omega) q rfl) d hd c hc w' w p' p) rfl

theorem W.call {v v' : Expr [] (.fn a b)} (h : W L n m v v') (hk : k < n) (hj : j < m) (q : W L k j x y)
    (hc : c ≤ k) (hd : d ≤ j) (p : Big L (c + 1) (.app v x) w) (p' : Big L (d + 1) (.app v' y) w') :
    W L (k - c) (j - d) w w' := by
  rw [W] at h
  cases h with
  | fn _ _ r => exact r k hk j hj _ _ q c hc d hd _ _ p p'

theorem Prim.eval_same (p : Prim a b) {v w : Expr [] a} (h : W L n m v w) : W L n m (p.eval v) (p.eval w) := by
  have i : ∀ {R} {v w : Expr [] .int}, Lift R v w → v = w := fun h => by cases h; rfl
  have s : ∀ {R} {v w : Expr [] .str}, Lift R v w → v = w := fun h => by cases h; rfl
  have e : v = w := by
    rw [W] at h
    cases p with
    | len => exact s h
    | chr => exact i h
    | index => cases h with | pair a b => rw [s a, i b]
    | slice => cases h with | pair a b => cases b with | pair b c => rw [s a, i b, i c]
    | cat | same | scmp => cases h with | pair a b => rw [s a, s b]
  subst e
  rw [W]
  cases p <;> simp only [Prim.eval] <;> constructor

/-- Values for the variables that cannot be told apart. -/
def Alike (L : List Call) (n m : Nat) (γ γ' : Subst g []) : Prop := ∀ t (v : Var g t), W L n m (γ t v) (γ' t v)

theorem Alike.mono {γ γ' : Subst g []} (h : Alike L n m γ γ') (a : n' ≤ n) (b : m' ≤ m) : Alike L n' m' γ γ' :=
  fun t v => (h t v).mono a b

theorem Alike.push {γ γ' : Subst g []} (h : Alike L n m γ γ') {x y : Expr [] a} (k : W L n m x y) :
    Alike L n m (γ.cons x) (γ'.cons y) := by
  intro t v
  cases v with
  | here => exact k
  | there v => exact h t v

theorem W.app {f f' : Expr [] (.fn a b)} (hf : W L (n - i) (m - i') f f') (hx : W L (n - j) (m - j') x y)
    (p : Big L (k + 1) (.app f x) w) (p' : Big L (k' + 1) (.app f' y) w')
    (l : i + j + k + 1 ≤ n) (l' : i' + j' + k' + 1 ≤ m) :
    W L (n - (i + j + k + 1)) (m - (i' + j' + k' + 1)) w w' := by
  have := hf.call (k := n - (i + j) - 1) (j := m - (i' + j') - 1) (by omega) (by omega)
    (hx.mono (by omega) (by omega)) (by omega) (by omega) p p'
  rwa [show n - (i + j) - 1 - k = n - (i + j + k + 1) by omega,
    show m - (i' + j') - 1 - k' = m - (i' + j' + k' + 1) by omega] at this

/-- Every call takes a step. -/
theorem Big.app_pos {f : Expr [] (.fn a b)} (h : Big L c (.app f x) w) : ∃ k, c = k + 1 := by
  cases h <;> exact ⟨_, rfl⟩

theorem Big.beta_val {b : Expr [a] t} (hx : IsVal x) (h : Big L (k + 1) (.app (.lam b) x) w) : Big L k (b.inst x) w := by
  generalize e : k + 1 = c at h
  cases h with
  | beta p q r _ =>
    cases p; obtain ⟨rfl, rfl⟩ := Big.of_val hx q
    obtain rfl : k = _ := by simpa using e
    exact r
  | betaRec p => cases p

theorem Big.betaRec_val {b : Expr [a, .fn a t] t} (hx : IsVal x) (h : Big L (k + 1) (.app (.recfn b) x) w) :
    Big L k (b.inst₂ x (.recfn b)) w := by
  generalize e : k + 1 = c at h
  cases h with
  | betaRec p q r _ =>
    cases p; obtain ⟨rfl, rfl⟩ := Big.of_val hx q
    obtain rfl : k = _ := by simpa using e
    exact r
  | beta p => cases p

/-- What is a call, whatever the function looks like. -/
theorem Big.app_inv {f : Expr [] (.fn a b)} (h : Big L c (.app f x) w) : ∃ i j k v y, c = i + j + k + 1 ∧
    Big L i f v ∧ Big L j x y ∧ Big L (k + 1) (.app v y) w := by
  cases h with
  | beta p q r m => exact ⟨_, _, _, _, _, rfl, p, q, by simpa using Big.beta .lam (.val q.isVal) r m⟩
  | betaRec p q r m => exact ⟨_, _, _, _, _, rfl, p, q, by simpa using Big.betaRec .recfn (.val q.isVal) r m⟩

/-- The same program with values that cannot be told apart gives results that cannot be told
apart. -/
theorem alike (e : Expr g t) {γ γ' : Subst g []} (H : Alike L n m γ γ')
    (B : Big L c (e.subst γ) w) (B' : Big L d (e.subst γ') w') (l : c ≤ n) (l' : d ≤ m) :
    W L (n - c) (m - d) w w' := by
  induction e generalizing n m c d with
  | litInt | litFlt | litBool | litStr | unit => cases B; cases B'; rw [W]; constructor
  | var v =>
    have k := H _ v
    obtain ⟨rfl, rfl⟩ := Big.of_val k.vals.1 B
    obtain ⟨rfl, rfl⟩ := Big.of_val k.vals.2 B'
    exact k
  | lam b ih =>
    cases B; cases B'
    rw [W]
    refine .fn .lam .lam fun k hk j hj x y q c hc d hd w w' p p' => ?_
    have p := Big.beta_val q.vals.1 p
    have p' := Big.beta_val q.vals.2 p'
    rw [subst_inst] at p p'
    exact ih ((H.mono (by omega) (by omega)).push q) p p' hc hd
  | recfn b ih =>
    cases B; cases B'
    simp only [Nat.sub_zero]
    clear l l'
    induction n using Nat.strongRecOn generalizing m with
    | ind n ih' =>
    rw [W]
    refine .fn .recfn .recfn fun k hk j hj x y q c hc d hd w w' p p' => ?_
    have p := Big.betaRec_val q.vals.1 p
    have p' := Big.betaRec_val q.vals.2 p'
    rw [subst_inst₂] at p p'
    have H := H.mono (Nat.le_of_lt hk) (Nat.le_of_lt hj)
    exact ih ((H.push (ih' k hk H)).push q) p p' hc hd
  | app f x hf hx =>
    obtain ⟨_, _, _, _, _, rfl, p, q, r⟩ := B.app_inv
    obtain ⟨_, _, _, _, _, rfl, p', q', r'⟩ := B'.app_inv
    exact (hf H p p' (by omega) (by omega)).app (hx H q q' (by omega) (by omega)) r r' l l'
  | letE e b he hb =>
    cases B with | letE p q =>
    cases B' with | letE p' q' =>
    rw [subst_inst] at q q'
    have := hb ((H.mono (Nat.sub_le ..) (Nat.sub_le ..)).push (he H p p' (by omega) (by omega))) q q' (by omega) (by omega)
    rwa [Nat.sub_sub, Nat.sub_sub] at this
  | ite c x y hc hx hy =>
    cases B with
    | iteT p q =>
      cases B' with
      | iteT p' q' => exact (hx H q q' (by omega) (by omega)).mono (by omega) (by omega)
      | iteF p' q' => have := hc H p p' (by omega) (by omega); rw [W] at this; cases this
    | iteF p q =>
      cases B' with
      | iteF p' q' => exact (hy H q q' (by omega) (by omega)).mono (by omega) (by omega)
      | iteT p' q' => have := hc H p p' (by omega) (by omega); rw [W] at this; cases this
  | arith f x y hx hy =>
    cases B with | arith p q =>
    cases B' with | arith p' q' =>
    have a := hx H p p' (by omega) (by omega); have b := hy H q q' (by omega) (by omega)
    rw [W] at a b ⊢; cases a; cases b; constructor
  | cmp f x y hx hy =>
    cases B with | cmp p q =>
    cases B' with | cmp p' q' =>
    have a := hx H p p' (by omega) (by omega); have b := hy H q q' (by omega) (by omega)
    rw [W] at a b ⊢; cases a; cases b; constructor
  | prim p x hx =>
    cases B with | prim q =>
    cases B' with | prim q' => exact p.eval_same (hx H q q' l l')
  | pair x y hx hy =>
    cases B with | pair p q =>
    cases B' with | pair p' q' =>
    rename_i i j _ _ i' j' _ _
    have a := (hx H p p' (by omega) (by omega)).mono (n' := n - (i + j)) (m' := m - (i' + j')) (by omega) (by omega)
    have b := (hy H q q' (by omega) (by omega)).mono (n' := n - (i + j)) (m' := m - (i' + j')) (by omega) (by omega)
    rw [W] at a b ⊢; exact .pair a b
  | inl x hx =>
    cases B with | inl p =>
    cases B' with | inl p' => have a := hx H p p' l l'; rw [W] at a ⊢; exact .inl a
  | inr x hx =>
    cases B with | inr p =>
    cases B' with | inr p' => have a := hx H p p' l l'; rw [W] at a ⊢; exact .inr a
  | con x hx =>
    cases B with | con p =>
    cases B' with | con p' => have a := hx H p p' l l'; rw [W] at a ⊢; exact .con a
  | split e b he hb =>
    cases B with | split p q =>
    cases B' with | split p' q' =>
    have a := he H p p' (by omega) (by omega)
    rw [W] at a
    cases a with | pair a a' =>
    rw [subst_inst₂] at q q'
    have := hb (((H.mono (Nat.sub_le ..) (Nat.sub_le ..)).push (by rw [W]; exact a)).push (by rw [W]; exact a'))
      q q' (by omega) (by omega)
    rwa [Nat.sub_sub, Nat.sub_sub] at this
  | case e x y he hx hy =>
    cases B with
    | caseL p q =>
      cases B' with
      | caseL p' q' =>
        have a := he H p p' (by omega) (by omega)
        rw [W] at a
        cases a with | inl a =>
        rw [subst_inst] at q q'
        have := hx ((H.mono (Nat.sub_le ..) (Nat.sub_le ..)).push (by rw [W]; exact a)) q q' (by omega) (by omega)
        rwa [Nat.sub_sub, Nat.sub_sub] at this
      | caseR p' q' => have := he H p p' (by omega) (by omega); rw [W] at this; cases this
    | caseR p q =>
      cases B' with
      | caseR p' q' =>
        have a := he H p p' (by omega) (by omega)
        rw [W] at a
        cases a with | inr a =>
        rw [subst_inst] at q q'
        have := hy ((H.mono (Nat.sub_le ..) (Nat.sub_le ..)).push (by rw [W]; exact a)) q q' (by omega) (by omega)
        rwa [Nat.sub_sub, Nat.sub_sub] at this
      | caseL p' q' => have := he H p p' (by omega) (by omega); rw [W] at this; cases this
  | «open» e b he hb =>
    cases B with | «open» p q =>
    cases B' with | «open» p' q' =>
    have a := he H p p' (by omega) (by omega)
    rw [W] at a
    cases a with | con a =>
    rw [subst_inst] at q q'
    have := hb ((H.mono (Nat.sub_le ..) (Nat.sub_le ..)).push (by rw [W]; exact a)) q q' (by omega) (by omega)
    rwa [Nat.sub_sub, Nat.sub_sub] at this

theorem W.refl {v : Expr [] t} (hv : IsVal v) : W L n m v v := by
  have := alike (L := L) (n := n) (m := m) v (γ := .id) (γ' := .id) (fun _ v => nomatch v)
    (by rw [Expr.subst_id]; exact .val hv) (by rw [Expr.subst_id]; exact .val hv) (Nat.zero_le _) (Nat.zero_le _)
  exact this
end Proof.Lark
