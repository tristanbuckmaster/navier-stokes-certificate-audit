import Audit.holds.EnclosuresErrorsDefs

/-!
# `holds/enclosures.py`: `family_part` (line 774) and `HoldErrors.form`

Page: `enclosures.md`. The definitions and the statements are in `EnclosuresErrorsDefs.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

/-! ## `family_part` -/

private lemma fold_nni (M : ArithModel) {α : Type} (f : α → Float64Val) (l : List α) (init : Float64Val)
    (hi : NonNegOrInf init) (h : ∀ x ∈ l, NonNegOrInf (f x)) :
    NonNegOrInf (l.foldl (fun s x => M.add_rn s (f x)) init) := by
  induction l generalizing init with
  | nil => exact hi
  | cons a l ih =>
    exact ih _ (nonNegOrInf_add_rn M hi (h a (by simp))) fun x hx => h x (by simp [hx])

private lemma fold_part (M : ArithModel) (l : List (Float64Val × Float64Val))
    (f : Float64Val × Float64Val → Float64Val) (hf : ∀ e ∈ l, NonNegOrInf (f e)) :
    let R := l.foldl (fun s e => M.add_rn s (f e)) float64Zero
    NonNegOrInf R ∧ (R.IsFin → (∀ e ∈ l, (f e).IsFin) ∧ (1 - u) ^ l.length * (l.map fun e => (f e).val).sum ≤ R.val ∧
      (l.length ≤ 8000 → (l.map fun e => (f e).val).sum ≤ (1 + 1 / 10 ^ 11) * R.val)) := by
  intro R
  refine ⟨fold_nni M f l _ nonNegOrInf_zero hf, fun hR => ?_⟩
  have hfin := (foldl_add_rn_isFin_args M l f float64Zero hR).2
  have h0 : ∀ e ∈ l, 0 ≤ (f e).val := fun e he => (hf e he).2 (hfin e he)
  have hb := (foldl_add_rn_bounds M l f float64Zero hR (by rw [val_float64Zero]) h0).1
  rw [val_float64Zero, zero_add] at hb
  refine ⟨hfin, hb, fun hlen => ?_⟩
  set S := (l.map fun e => (f e).val).sum with hS
  have hS0 : 0 ≤ S := List.sum_nonneg fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact h0 e he
  have h1 : 1 - (8000 : ℝ) * u ≤ (1 - u) ^ l.length := by
    refine le_trans ?_ (bernoulli_one_sub_u l.length)
    have : (l.length : ℝ) ≤ 8000 := by exact_mod_cast hlen
    have := mul_le_mul_of_nonneg_right this u_nonneg
    linarith
  have h2 : (1 - (8000 : ℝ) * u) * S ≤ R.val := le_trans (mul_le_mul_of_nonneg_right h1 hS0) hb
  have h3 : (1 : ℝ) ≤ (1 + 1 / 10 ^ 11) * (1 - 8000 * u) := by unfold u; norm_num
  calc S = 1 * S := (one_mul S).symm
    _ ≤ (1 + 1 / 10 ^ 11) * (1 - 8000 * u) * S := mul_le_mul_of_nonneg_right h3 hS0
    _ = (1 + 1 / 10 ^ 11) * ((1 - 8000 * u) * S) := by ring
    _ ≤ (1 + 1 / 10 ^ 11) * R.val := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem family_part.contract : family_part.Contract := by
  intro M err2 h
  have h1 := fold_part M err2 Prod.fst fun e he => (h e he).1
  have h2 := fold_part M err2 Prod.snd fun e he => (h e he).2
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-! ## `HoldErrors.form`: the count of the operations -/

namespace HoldErrors.form

/-- For a formula: the number of held arguments, of jets, of `s ** gamma` in one product, and of roundings. -/
def cnt : Expr → ℕ × ℕ × ℕ × ℕ
  | .v .t => (1, 0, 0, 0)
  | .v .s => (1, 0, 0, 0)
  | .v .x => (1, 0, 0, 0)
  | .v .Q => (1, 0, 0, 0)
  | .v .ri => (1, 0, 0, 0)
  | .v .chi => (1, 0, 0, 0)
  | .v .ch1 => (1, 0, 0, 0)
  | .v .sg => (0, 0, 1, 5)
  | .v .iok => (0, 0, 0, 16)
  | .v .epsgam => (0, 0, 0, 1)
  | .v (.jet _ _ _) => (0, 1, 0, 0)
  | .v _ => (0, 0, 0, 0)
  | .add a b => (max (cnt a).1 (cnt b).1, max (cnt a).2.1 (cnt b).2.1, max (cnt a).2.2.1 (cnt b).2.2.1,
      max (cnt a).2.2.2 (cnt b).2.2.2 + 1)
  | .mul a b => ((cnt a).1 + (cnt b).1, (cnt a).2.1 + (cnt b).2.1, (cnt a).2.2.1 + (cnt b).2.2.1,
      (cnt a).2.2.2 + (cnt b).2.2.2 + 3)
  | .sgn a => cnt a

/-- Sums have terms with the same number of jets, products have at most one jet. -/
def homog : Expr → Bool
  | .v _ => true
  | .add a b => homog a && homog b && ((cnt a).2.1 == (cnt b).2.1)
  | .mul a b => homog a && homog b && decide ((cnt a).2.1 + (cnt b).2.1 ≤ 1)
  | .sgn a => homog a

/-- Every entry of `U` and `D` reads at most 14 held arguments, one jet and one `s ** gamma` in a product, and has at
most 83 roundings in a row. -/
theorem cnt_tree : ∀ (mean : Bool) (o : Fin 3 ⊕ Fin 3 × Fin 3),
    (cnt (tree mean o)).1 ≤ 14 ∧ (cnt (tree mean o)).2.1 = 1 ∧ (cnt (tree mean o)).2.2.1 ≤ 1 ∧
      (cnt (tree mean o)).2.2.2 ≤ 83 ∧ homog (tree mean o) = true := by
  decide +kernel

/-! ## Values -/

private noncomputable def W (etaA etaJ : ℝ) (gam : ℕ) (c : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  (1 + u) ^ c.2.2.2 * (1 + etaA) ^ (c.1 + c.2.2.1 * gam) * (1 + etaJ) ^ c.2.1

private lemma one_le_u1 : (1 : ℝ) ≤ 1 + u := le_add_of_nonneg_right u_nonneg

private lemma W_nonneg {etaA etaJ : ℝ} (ha : 0 ≤ etaA) (hj : 0 ≤ etaJ) (gam : ℕ) (c : ℕ × ℕ × ℕ × ℕ) :
    0 ≤ W etaA etaJ gam c := by
  have := u_nonneg
  unfold W
  positivity

private lemma W_mono {etaA etaJ : ℝ} (ha : 0 ≤ etaA) (hj : 0 ≤ etaJ) (gam : ℕ) {c d : ℕ × ℕ × ℕ × ℕ}
    (h1 : c.1 ≤ d.1) (h2 : c.2.1 ≤ d.2.1) (h3 : c.2.2.1 ≤ d.2.2.1) (h4 : c.2.2.2 ≤ d.2.2.2) :
    W etaA etaJ gam c ≤ W etaA etaJ gam d := by
  have := u_nonneg
  have h1a : (1 : ℝ) ≤ 1 + etaA := le_add_of_nonneg_right ha
  have h1j : (1 : ℝ) ≤ 1 + etaJ := le_add_of_nonneg_right hj
  unfold W
  refine mul_le_mul (mul_le_mul (pow_le_pow_right₀ one_le_u1 h4)
    (pow_le_pow_right₀ h1a (Nat.add_le_add h1 (Nat.mul_le_mul_right _ h3))) (by positivity) (by positivity))
    (pow_le_pow_right₀ h1j h2) (by positivity) (by positivity)

private lemma values_bound {etaA etaJ : ℝ} (ha : 0 ≤ etaA) (hj : 0 ≤ etaJ) (gam : ℕ) (ex env : Leaf → ℂ)
    (B : Leaf → ℝ) (hex : ∀ l, ‖ex l‖ ≤ B l) (henv : ∀ l, ‖env l - ex l‖ ≤ (weight etaA etaJ gam l - 1) * B l)
    (e : Expr) : ‖exact ex e‖ ≤ dom B e ∧
      ∀ r ∈ values env e, ‖r - exact ex e‖ ≤ (W etaA etaJ gam (cnt e) - 1) * dom B e := by
  have hu := u_nonneg
  induction e with
  | v l =>
    refine ⟨hex l, fun r hr => ?_⟩
    rw [values, Prog.mem_pure] at hr
    subst hr
    refine (henv l).trans (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans (hex l)))
    refine sub_le_sub_right ?_ 1
    have h5 : 1 + 5 * u ≤ (1 + u) ^ 5 := by
      simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ u by linarith) 5
    have h16 : 1 + 16 * u ≤ (1 + u) ^ 16 := by
      simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ u by linarith) 16
    cases l
    case sg =>
      simp only [weight, cnt, W, Nat.zero_add, Nat.one_mul, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    case iok => simpa [weight, cnt, W] using h16
    all_goals simp [weight, cnt, W]
  | add a b iha ihb =>
    refine ⟨(norm_add_le _ _).trans (add_le_add iha.1 ihb.1), fun r hr => ?_⟩
    rw [values, Prog.mem_bind] at hr
    obtain ⟨x, hx, hr⟩ := hr
    rw [Prog.mem_bind] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rw [Prog.mem_any] at hr
    set c : ℕ × ℕ × ℕ × ℕ := (max (cnt a).1 (cnt b).1, max (cnt a).2.1 (cnt b).2.1,
      max (cnt a).2.2.1 (cnt b).2.2.1, max (cnt a).2.2.2 (cnt b).2.2.2) with hc
    have hW : W etaA etaJ gam (cnt (a.add b)) = (1 + u) * W etaA etaJ gam c := by
      simp only [cnt, W, hc, pow_succ]; ring
    have hWa : W etaA etaJ gam (cnt a) ≤ W etaA etaJ gam c :=
      W_mono ha hj gam (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    have hWb : W etaA etaJ gam (cnt b) ≤ W etaA etaJ gam c :=
      W_mono ha hj gam (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    have hA : 0 ≤ dom B a := (norm_nonneg _).trans iha.1
    have hA' : 0 ≤ dom B b := (norm_nonneg _).trans ihb.1
    have dx : ‖x - exact ex a‖ ≤ (W etaA etaJ gam c - 1) * dom B a :=
      (iha.2 x hx).trans (mul_le_mul_of_nonneg_right (by linarith) hA)
    have dy : ‖y - exact ex b‖ ≤ (W etaA etaJ gam c - 1) * dom B b :=
      (ihb.2 y hy).trans (mul_le_mul_of_nonneg_right (by linarith) hA')
    have nx : ‖x‖ ≤ W etaA etaJ gam c * dom B a := by
      have := norm_le_norm_add_norm_sub' x (exact ex a)
      have := iha.1
      linarith
    have ny : ‖y‖ ≤ W etaA etaJ gam c * dom B b := by
      have := norm_le_norm_add_norm_sub' y (exact ex b)
      have := ihb.1
      linarith
    have s1 : ‖r - (x + y)‖ ≤ u * (W etaA etaJ gam c * dom B a + W etaA etaJ gam c * dom B b) :=
      hr.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add nx ny)) hu)
    have s2 : ‖(x - exact ex a) + (y - exact ex b)‖
        ≤ (W etaA etaJ gam c - 1) * dom B a + (W etaA etaJ gam c - 1) * dom B b :=
      (norm_add_le _ _).trans (add_le_add dx dy)
    have s3 : r - exact ex (a.add b) = (r - (x + y)) + ((x - exact ex a) + (y - exact ex b)) := by
      simp only [exact]; ring
    rw [hW, s3]
    refine (norm_add_le _ _).trans ((add_le_add s1 s2).trans (le_of_eq ?_))
    simp only [dom]; ring
  | mul a b iha ihb =>
    have hA : 0 ≤ dom B a := (norm_nonneg _).trans iha.1
    have hA' : 0 ≤ dom B b := (norm_nonneg _).trans ihb.1
    refine ⟨?_, fun r hr => ?_⟩
    · simp only [exact, dom, norm_mul]
      exact mul_le_mul iha.1 ihb.1 (norm_nonneg _) hA
    rw [values, Prog.mem_bind] at hr
    obtain ⟨x, hx, hr⟩ := hr
    rw [Prog.mem_bind] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rw [Prog.mem_any] at hr
    set P := W etaA etaJ gam (cnt a) with hP
    set Q := W etaA etaJ gam (cnt b) with hQ
    have hP0 : 0 ≤ P := W_nonneg ha hj _ _
    have hQ0 : 0 ≤ Q := W_nonneg ha hj _ _
    have hW : W etaA etaJ gam (cnt (a.mul b)) = P * Q * (1 + u) ^ 3 := by
      rw [hP, hQ]
      simp only [cnt, W, Nat.add_mul, pow_add]; ring
    have dx := iha.2 x hx
    have dy := ihb.2 y hy
    have nx : ‖x‖ ≤ P * dom B a := by
      have := norm_le_norm_add_norm_sub' x (exact ex a)
      have := iha.1
      linarith
    have ny : ‖y‖ ≤ Q * dom B b := by
      have := norm_le_norm_add_norm_sub' y (exact ex b)
      have := ihb.1
      linarith
    have s1 : ‖r - x * y‖ ≤ 3 * u * ((P * dom B a) * (Q * dom B b)) :=
      hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul nx ny (norm_nonneg _) (mul_nonneg hP0 hA))
        (by linarith))
    have s2 : ‖(x - exact ex a) * y‖ ≤ ((P - 1) * dom B a) * (Q * dom B b) := by
      rw [norm_mul]; exact mul_le_mul dx ny (norm_nonneg _) ((norm_nonneg _).trans dx)
    have s3 : ‖exact ex a * (y - exact ex b)‖ ≤ dom B a * ((Q - 1) * dom B b) := by
      rw [norm_mul]; exact mul_le_mul iha.1 dy (norm_nonneg _) hA
    have s4 : r - exact ex (a.mul b)
        = (r - x * y) + ((x - exact ex a) * y + exact ex a * (y - exact ex b)) := by
      simp only [exact]; ring
    have h3 : 1 + 3 * u ≤ (1 + u) ^ 3 := by
      simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ u by linarith) 3
    rw [hW, s4]
    refine (norm_add_le _ _).trans ((add_le_add s1 ((norm_add_le _ _).trans (add_le_add s2 s3))).trans ?_)
    simp only [dom]
    have : 0 ≤ P * Q * (dom B a * dom B b) := by positivity
    have := mul_le_mul_of_nonneg_left h3 this
    nlinarith
  | sgn a ih =>
    refine ⟨by simpa [exact, dom] using ih.1, fun r hr => ?_⟩
    rw [values, Prog.mem_bind] at hr
    obtain ⟨x, hx, hr⟩ := hr
    rw [Prog.mem_pure] at hr
    subst hr
    have e : -x - exact ex a.sgn = -(x - exact ex a) := by simp only [exact]; ring
    rw [e, norm_neg]
    exact ih.2 x hx

private lemma values_tree {mean : Bool} {gam : ℕ} {etaA etaJ : ℝ} (ha : 0 ≤ etaA) (hj : 0 ≤ etaJ)
    (ex env : Leaf → ℂ) (B : Leaf → ℝ) (hex : ∀ l, ‖ex l‖ ≤ B l)
    (henv : ∀ l, ‖env l - ex l‖ ≤ (weight etaA etaJ gam l - 1) * B l) (o : Fin 3 ⊕ Fin 3 × Fin 3) :
    ∀ r ∈ values env (tree mean o), ‖r - exact ex (tree mean o)‖ ≤
      ((1 + u) ^ 83 * (1 + etaA) ^ (14 + gam) * (1 + etaJ) - 1) * dom B (tree mean o) := by
  intro r hr
  have h := values_bound ha hj gam ex env B hex henv (tree mean o)
  refine (h.2 r hr).trans (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans h.1))
  refine sub_le_sub_right ?_ 1
  obtain ⟨c1, c2, c3, c4, -⟩ := cnt_tree mean o
  have hu := u_nonneg
  have h1a : (1 : ℝ) ≤ 1 + etaA := le_add_of_nonneg_right ha
  unfold W
  rw [c2, pow_one]
  refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ one_le_u1 c4)
    (pow_le_pow_right₀ h1a (Nat.add_le_add c1 ?_)) (by positivity) (by positivity)) (by linarith)
  simpa using Nat.mul_le_mul_right gam c3

theorem values_contract : ValuesContract := by
  intro mean gam etaA etaJ ha hj ex env B hex henv out hout
  rw [HoldErrors.form, Prog.mem_bind] at hout
  obtain ⟨U, hU, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨D, hD, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  subst hout
  rw [Prog.mem_each] at hU hD
  refine ⟨fun i => values_tree ha hj ex env B hex henv _ _ (hU i), fun i j => ?_⟩
  have := hD i
  rw [Prog.mem_each] at this
  exact values_tree ha hj ex env B hex henv _ _ (this j)

/-- There is a result. -/
theorem values_exists (env : Leaf → ℂ) (e : Expr) : ∃ r, r ∈ values env e := by
  have hu := u_nonneg
  induction e with
  | v l => exact ⟨env l, by rw [values, Prog.mem_pure]⟩
  | add a b iha ihb =>
    obtain ⟨x, hx⟩ := iha
    obtain ⟨y, hy⟩ := ihb
    refine ⟨x + y, ?_⟩
    rw [values, Prog.mem_bind]
    refine ⟨x, hx, ?_⟩
    rw [Prog.mem_bind]
    refine ⟨y, hy, ?_⟩
    rw [Prog.mem_any, sub_self, norm_zero]
    positivity
  | mul a b iha ihb =>
    obtain ⟨x, hx⟩ := iha
    obtain ⟨y, hy⟩ := ihb
    refine ⟨x * y, ?_⟩
    rw [values, Prog.mem_bind]
    refine ⟨x, hx, ?_⟩
    rw [Prog.mem_bind]
    refine ⟨y, hy, ?_⟩
    rw [Prog.mem_any, sub_self, norm_zero]
    positivity
  | sgn a ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨-x, ?_⟩
    rw [values, Prog.mem_bind]
    exact ⟨x, hx, by rw [Prog.mem_pure]⟩

theorem exists_result (mean : Bool) (env : Leaf → ℂ) : ∃ out, out ∈ HoldErrors.form mean env := by
  choose U hU using fun i => values_exists env (tree mean (.inl i))
  choose D hD using fun p : Fin 3 × Fin 3 => values_exists env (tree mean (.inr p))
  refine ⟨(U, fun i j => D (i, j)), ?_⟩
  rw [HoldErrors.form, Prog.mem_bind]
  refine ⟨U, by rw [Prog.mem_each]; exact hU, ?_⟩
  rw [Prog.mem_bind]
  refine ⟨fun i j => D (i, j), ?_, by rw [Prog.mem_pure]⟩
  rw [Prog.mem_each]
  intro i
  rw [Prog.mem_each]
  exact fun j => hD (i, j)

/-- The hypotheses of the statement on values can hold together. -/
example : ∃ (ex env : Leaf → ℂ) (B : Leaf → ℝ), (∀ l, ‖ex l‖ ≤ B l) ∧
    (∀ l, ‖env l - ex l‖ ≤ (weight 0 0 2 l - 1) * B l) ∧ ∃ out, out ∈ HoldErrors.form true env :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, by simp, by simp, exists_result _ _⟩

/-! ## Bounds: the rounding -/

/-- The number of roundings in a row, in the version for bounds. A product counts 1. -/
def depth : Expr → ℕ
  | .v l => leafCost l
  | .add a b => max (depth a) (depth b) + 1
  | .mul a b => depth a + depth b + 1
  | .sgn a => depth a

theorem depth_tree : ∀ (mean : Bool) (o : Fin 3 ⊕ Fin 3 × Fin 3), depth (tree mean o) ≤ 100 := by
  decide +kernel

/-- The library bound `1 - 5u` of `s ** gamma` gives the hypothesis on the leaf `sg`. -/
lemma supply_sg : (1 - u) ^ leafCost .sg ≤ 1 - 5 * u := by
  unfold u leafCost; norm_num

/-- The library bound `1 - 16u` of `1. / k_theta` gives the hypothesis on the leaf `iok`. -/
lemma supply_iok : (1 - u) ^ leafCost .iok ≤ 1 - 16 * u := by
  unfold u leafCost; norm_num

lemma quiet_mul (M : ArithModel) (a b : Float64Val) (h : (M.mul_rn a b).IsFin)
    (q : Monitor.small (a.val * b.val) (M.mul_rn a b) = false) (h0 : 0 ≤ a.val * b.val) :
    (1 - u) * (a.val * b.val) ≤ (M.mul_rn a b).val := by
  have hv := mul_rn_val M h
  rw [Monitor.small_eq_false] at q
  rcases h0.lt_or_eq with hp | hp
  swap
  · rw [hv, ← hp, mul_zero, rn_zero]
  rw [hv]
  refine rn_ge_of_normal M (le_of_not_gt fun hc => ?_)
  have h1 : M.rn (a.val * b.val) ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
    refine (rn_mono M hc.le).trans (le_of_eq ?_)
    exact rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))
  have h2 : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (-1000 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have h3 : |(M.mul_rn a b).val| < (2 : ℝ) ^ (-1000 : ℤ) := by
    rw [hv, abs_of_nonneg (rn_nonneg M h0)]; exact h1.trans_lt h2
  exact hp.ne' (q h h3)

lemma dom_nonneg {B : Leaf → ℝ} (hB : ∀ l, 0 ≤ B l) (e : Expr) : 0 ≤ dom B e := by
  induction e with
  | v l => exact hB l
  | add a b iha ihb => exact add_nonneg iha ihb
  | mul a b iha ihb => exact mul_nonneg iha ihb
  | sgn a ih => exact ih

lemma rounded_bound (M : ArithModel) (env : Leaf → Float64Val) (B : Leaf → ℝ) (hB : ∀ l, 0 ≤ B l)
    (henv : ∀ l, NonNegOrInf (env l) ∧ ((env l).IsFin → (1 - u) ^ leafCost l * B l ≤ (env l).val)) (e : Expr) :
    NonNegOrInf (rounded M env e) ∧ (Quiet M env e → (rounded M env e).IsFin →
      (1 - u) ^ depth e * dom B e ≤ (rounded M env e).val) := by
  have h0 := one_sub_u_nonneg
  have h1 := one_sub_u_le_one
  induction e with
  | v l =>
    exact ⟨(henv l).1, fun _ hf => (henv l).2 hf⟩
  | add a b iha ihb =>
    refine ⟨nonNegOrInf_add_rn M iha.1 ihb.1, fun q hf => ?_⟩
    rw [rounded] at hf ⊢
    have hargs := add_rn_isFin_args M hf
    have va := iha.2 q.1 hargs.1
    have vb := ihb.2 q.2 hargs.2
    have na := iha.1.2 hargs.1
    have nb := ihb.1.2 hargs.2
    rw [add_rn_val M hf]
    refine le_trans ?_ (rn_add_ge M (isFloat64Unbounded_val hargs.1) (isFloat64Unbounded_val hargs.2)
      (add_nonneg na nb))
    have pa : (1 - u) ^ max (depth a) (depth b) * dom B a ≤ (rounded M env a).val :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 (le_max_left _ _)) (dom_nonneg hB a)) va
    have pb : (1 - u) ^ max (depth a) (depth b) * dom B b ≤ (rounded M env b).val :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 (le_max_right _ _)) (dom_nonneg hB b)) vb
    have := mul_le_mul_of_nonneg_left (add_le_add pa pb) h0
    refine le_trans (le_of_eq ?_) this
    simp only [depth, dom, pow_succ]; ring
  | mul a b iha ihb =>
    refine ⟨nonNegOrInf_mul_rn M iha.1 ihb.1, fun q hf => ?_⟩
    rw [rounded] at hf ⊢
    have hargs := mul_rn_isFin_args M hf
    have va := iha.2 q.1 hargs.1
    have vb := ihb.2 q.2.1 hargs.2
    have na := iha.1.2 hargs.1
    have nb := ihb.1.2 hargs.2
    refine le_trans ?_ (quiet_mul M _ _ hf q.2.2 (mul_nonneg na nb))
    have hAa := dom_nonneg hB a
    have hAb := dom_nonneg hB b
    have hm := mul_le_mul va vb (mul_nonneg (pow_nonneg h0 _) hAb) na
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm h0)
    simp only [depth, dom, pow_succ, pow_add]; ring
  | sgn a ih => exact ih

/-! ## Bounds: the `l^2` norm over the holds -/

noncomputable def l2 {H : ℕ} (v : Fin H → ℂ) : ℝ := Real.sqrt (∑ h, ‖v h‖ ^ 2)

private lemma l2_eq {H : ℕ} (v : Fin H → ℂ) : l2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin H))‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

private lemma l2_add {H : ℕ} (v w : Fin H → ℂ) : l2 (fun h => v h + w h) ≤ l2 v + l2 w := by
  rw [l2_eq, l2_eq, l2_eq]
  exact norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin H)) (WithLp.toLp 2 w)

private lemma l2_mul {H : ℕ} (v w : Fin H → ℂ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ h, ‖w h‖ ≤ C) :
    l2 (fun h => v h * w h) ≤ C * l2 v := by
  unfold l2
  have : C * Real.sqrt (∑ h, ‖v h‖ ^ 2) = Real.sqrt (C ^ 2 * ∑ h, ‖v h‖ ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
  rw [this, Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun h _ => ?_)
  rw [norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw h) 2) (sq_nonneg _)

lemma norm_bound {H : ℕ} (B : Leaf → ℝ) (ex : Fin H → Leaf → ℂ) (hB : ∀ l, 0 ≤ B l)
    (h1 : ∀ h l, isJet l = false → ‖ex h l‖ ≤ B l)
    (h2 : ∀ a b f, Real.sqrt (∑ h, ‖ex h (.jet a b f)‖ ^ 2) ≤ B (.jet a b f)) (e : Expr) (he : homog e = true) :
    ((cnt e).2.1 = 0 → ∀ h, ‖exact (ex h) e‖ ≤ dom B e) ∧
      ((cnt e).2.1 = 1 → l2 (fun h => exact (ex h) e) ≤ dom B e) := by
  induction e with
  | v l =>
    cases l
    case jet a b f => exact ⟨fun h => by simp [cnt] at h, fun _ => h2 a b f⟩
    all_goals exact ⟨fun _ h => h1 h _ rfl, fun h => by simp [cnt] at h⟩
  | add a b iha ihb =>
    simp only [homog, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨⟨ha, hb⟩, hj⟩ := he
    have hc : (cnt (a.add b)).2.1 = (cnt a).2.1 := by simp [cnt, ← hj]
    refine ⟨fun h0 h => ?_, fun h0 => ?_⟩
    · rw [hc] at h0
      exact (norm_add_le _ _).trans (add_le_add ((iha ha).1 h0 h) ((ihb hb).1 (hj ▸ h0) h))
    · rw [hc] at h0
      exact (l2_add _ _).trans (add_le_add ((iha ha).2 h0) ((ihb hb).2 (hj ▸ h0)))
  | mul a b iha ihb =>
    simp only [homog, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨ha, hb⟩, hj⟩ := he
    have hc : (cnt (a.mul b)).2.1 = (cnt a).2.1 + (cnt b).2.1 := rfl
    refine ⟨fun h0 h => ?_, fun h0 => ?_⟩
    · rw [hc] at h0
      simp only [exact, dom, norm_mul]
      exact mul_le_mul ((iha ha).1 (by omega) h) ((ihb hb).1 (by omega) h) (norm_nonneg _) (dom_nonneg hB a)
    · rw [hc] at h0
      simp only [exact, dom]
      rcases Nat.eq_zero_or_pos (cnt a).2.1 with h3 | h3
      · have := l2_mul (fun h => exact (ex h) b) (fun h => exact (ex h) a) (dom_nonneg hB a) ((iha ha).1 h3)
        simp only [mul_comm (exact (ex _) b)] at this
        exact this.trans (mul_le_mul_of_nonneg_left ((ihb hb).2 (by omega)) (dom_nonneg hB a))
      · have := l2_mul (fun h => exact (ex h) a) (fun h => exact (ex h) b) (dom_nonneg hB b)
          ((ihb hb).1 (by omega))
        refine this.trans (le_of_le_of_eq
          (mul_le_mul_of_nonneg_left ((iha ha).2 (by omega)) (dom_nonneg hB b)) (mul_comm _ _))
  | sgn a ih =>
    have h := ih he
    refine ⟨fun h0 i => ?_, fun h0 => ?_⟩
    · simpa [exact, dom] using h.1 h0 i
    · have := h.2 h0
      simpa [exact, dom, l2] using this

theorem bounds_contract : BoundsContract := by
  intro M mean H env B ex hB h1 h2 henv o q hf
  obtain ⟨-, c2, -, -, c5⟩ := cnt_tree mean o
  have hr := (rounded_bound M env B hB henv (tree mean o)).2 q hf
  have hn := (norm_bound B ex hB h1 h2 (tree mean o) c5).2 c2
  have h0 := one_sub_u_nonneg
  have hp : 1 - 100 * u ≤ (1 - u) ^ depth (tree mean o) := by
    refine le_trans ?_ (pow_le_pow_of_le_one h0 one_sub_u_le_one (depth_tree mean o))
    refine le_trans ?_ (bernoulli_one_sub_u 100)
    push_cast; linarith
  have h100 : 0 ≤ 1 - 100 * u := by unfold u; norm_num
  exact le_trans (mul_le_mul hp hn (Real.sqrt_nonneg _) (pow_nonneg h0 _)) hr

theorem contract : Contract := ⟨values_contract, bounds_contract⟩

/-- The hypotheses of the statement on bounds can hold together, with quiet and finite results. -/
example (M : ArithModel) : ∃ (env : Leaf → Float64Val) (B : Leaf → ℝ) (ex : Fin 3 → Leaf → ℂ),
    (∀ l, 0 ≤ B l) ∧ (∀ h l, isJet l = false → ‖ex h l‖ ≤ B l) ∧
    (∀ a b f, Real.sqrt (∑ h, ‖ex h (.jet a b f)‖ ^ 2) ≤ B (.jet a b f)) ∧
    (∀ l, NonNegOrInf (env l) ∧ ((env l).IsFin → (1 - u) ^ leafCost l * B l ≤ (env l).val)) ∧
    ∀ e, Quiet M env e ∧ (rounded M env e).IsFin := by
  refine ⟨fun _ => float64Zero, fun _ => 0, fun _ _ => 0, by simp, by simp, by simp,
    fun _ => ⟨nonNegOrInf_zero, fun _ => by rw [val_float64Zero, mul_zero]⟩, fun e => ?_⟩
  have zero : |M.rn 0| ≤ omegaMax := by rw [rn_zero, abs_zero]; exact omegaMax_nonneg
  have key : ∀ e, Quiet M (fun _ => float64Zero) e ∧ (rounded M (fun _ => float64Zero) e).IsFin ∧
      (rounded M (fun _ => float64Zero) e).val = 0 := by
    intro e
    induction e with
    | v l => exact ⟨trivial, isFin_float64Zero, val_float64Zero⟩
    | add a b iha ihb =>
      have hf : (M.add_rn (rounded M (fun _ => float64Zero) a) (rounded M (fun _ => float64Zero) b)).IsFin :=
        (add_rn_isFin_iff M).2 ⟨iha.2.1, ihb.2.1, by rw [iha.2.2, ihb.2.2, add_zero]; exact zero⟩
      refine ⟨⟨iha.1, ihb.1⟩, hf, ?_⟩
      rw [rounded, add_rn_val M hf, iha.2.2, ihb.2.2, add_zero, rn_zero]
    | mul a b iha ihb =>
      have hf : (M.mul_rn (rounded M (fun _ => float64Zero) a) (rounded M (fun _ => float64Zero) b)).IsFin :=
        (mul_rn_isFin_iff M).2 ⟨iha.2.1, ihb.2.1, by rw [iha.2.2, ihb.2.2, mul_zero]; exact zero⟩
      refine ⟨⟨iha.1, ihb.1, ?_⟩, hf, ?_⟩
      · rw [Monitor.small_eq_false, iha.2.2, zero_mul]
        exact fun _ _ => rfl
      · rw [rounded, mul_rn_val M hf, iha.2.2, ihb.2.2, mul_zero, rn_zero]
    | sgn a ih => exact ih
  exact ⟨(key e).1, (key e).2.1⟩

end HoldErrors.form

end holds.enclosures

#print axioms holds.enclosures.family_part.contract
#print axioms holds.enclosures.HoldErrors.form.contract
#print axioms holds.enclosures.HoldErrors.form.exists_result
