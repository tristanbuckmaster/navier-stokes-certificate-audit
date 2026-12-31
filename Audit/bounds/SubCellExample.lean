import Audit.bounds.SubCellContract

/-!
# `_sub_cell_suprema`: an example that meets all hypotheses of the partial contract

Page: `second_model_suprema.md`, section `_sub_cell_suprema`. In every model of the arithmetic: one label `(0,0)`,
coefficients 0 with the stored error bound `e = 1`, powers that cancel those of `SCALING`, so the exact amplitude is 0.
The sub-cell is `t ∈ [1/4, 3/4]`, `θ ∈ [1/2, 3/2]` in the mesh cell `[0,1] × [0,1]`, and `L0 = rc = a = 1`.
`C` and `T` are results of `coefs` and `tables`, `L` is a result of `label`. The values of the field at the samples
are 0. So `Run`, `FirstRun` and `Ok` can hold together. The second example does this for `noLabel_speed`.

The example does not meet the data limits `10 ≤ L0`, `10 ≤ rc` of the page; the contract does not assume them.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)
open NSOrbit.OutsideFactsV2 (SumTree leafPairs)

namespace bounds.second_model_suprema.SubCell.Ex

open bounds.second_model_suprema bounds.second_model_suprema.SubCell

variable (M : ArithModel)

/-! ## Numbers between two powers of 2 -/

/-- `x` is finite and between `2^a` and `2^b`. -/
def P (x : Float64Val) (a b : ℤ) : Prop := x.IsFin ∧ (2 : ℝ) ^ a ≤ x.val ∧ x.val ≤ (2 : ℝ) ^ b

lemma dyad (m e : ℤ) (hm : |m| ≤ 100000) (he : -1074 ≤ e) : IsFloat64Unbounded ((m : ℝ) * 2 ^ e) :=
  ⟨m, e, le_trans hm (by norm_num), he, rfl⟩

lemma dyad1 (e : ℤ) (he : -1074 ≤ e) : IsFloat64Unbounded ((2 : ℝ) ^ e) := by
  have h := dyad 1 e (by norm_num) he
  rwa [Int.cast_one, one_mul] at h

lemma two_le {a : ℤ} (h : a ≤ 90) : (2 : ℝ) ^ a ≤ 10 ^ 30 := by
  have h1 : (2 : ℝ) ^ a ≤ 2 ^ (90 : ℤ) := zpow_le_zpow_right₀ one_le_two h
  exact h1.trans (by norm_num)

lemma rn_between {x : ℝ} {a b : ℤ} (ha : -1074 ≤ a) (hb : -1074 ≤ b) (h1 : (2 : ℝ) ^ a ≤ x) (h2 : x ≤ 2 ^ b) :
    (2 : ℝ) ^ a ≤ M.rn x ∧ M.rn x ≤ 2 ^ b := by
  have l := rn_mono M h1
  have r := rn_mono M h2
  rw [rn_of_unbounded M (dyad1 a ha)] at l
  rw [rn_of_unbounded M (dyad1 b hb)] at r
  exact ⟨l, r⟩

lemma val_abs {x : Float64Val} {a b : ℤ} (h : P x a b) : |x.val| ≤ 2 ^ b := by
  rw [abs_of_nonneg (le_trans (zpow_nonneg zero_le_two a) h.2.1)]; exact h.2.2

lemma val_nonneg {x : Float64Val} {a b : ℤ} (h : P x a b) : 0 ≤ x.val :=
  le_trans (zpow_nonneg zero_le_two a) h.2.1

lemma P_mono {x : Float64Val} {a b a' b' : ℤ} (h : P x a b) (ha : a' ≤ a) (hb : b ≤ b') : P x a' b' :=
  ⟨h.1, le_trans (zpow_le_zpow_right₀ one_le_two ha) h.2.1, le_trans h.2.2 (zpow_le_zpow_right₀ one_le_two hb)⟩

lemma P_mul {x y : Float64Val} {a b c d : ℤ} (hx : P x a b) (hy : P y c d) (h1 : -1074 ≤ a + c)
    (h2 : -1074 ≤ b + d) (h3 : b + d ≤ 90) : P (M.mul_rn x y) (a + c) (b + d) := by
  have lo : (2 : ℝ) ^ (a + c) ≤ x.val * y.val := by
    rw [zpow_add₀ two_ne_zero]
    exact mul_le_mul hx.2.1 hy.2.1 (zpow_nonneg zero_le_two _) (val_nonneg hx)
  have hi : x.val * y.val ≤ 2 ^ (b + d) := by
    rw [zpow_add₀ two_ne_zero]
    exact mul_le_mul hx.2.2 hy.2.2 (val_nonneg hy) (zpow_nonneg zero_le_two _)
  have n : 0 ≤ x.val * y.val := le_trans (zpow_nonneg zero_le_two _) lo
  obtain ⟨f, v⟩ := mul_ok M hx.1 hy.1 (by rw [abs_of_nonneg n]; exact hi.trans (two_le h3))
  refine ⟨f, ?_⟩
  rw [v]
  exact rn_between M h1 h2 lo hi

lemma P_add {x y : Float64Val} {a b c d : ℤ} (hx : P x a b) (hy : P y c d) (h1 : -1074 ≤ a) (h2 : -1074 ≤ b)
    (h3 : b ≤ 80) (h4 : d ≤ 80) : P (M.add_rn x y) (max a c) (max b d + 1) := by
  have x0 := val_nonneg hx
  have y0 := val_nonneg hy
  have lo : (2 : ℝ) ^ (max a c) ≤ x.val + y.val := by
    rcases le_total a c with h | h
    · rw [max_eq_right h]; linarith [hy.2.1]
    · rw [max_eq_left h]; linarith [hx.2.1]
  have hi : x.val + y.val ≤ 2 ^ (max b d + 1) := by
    have p : (2 : ℝ) ^ b ≤ 2 ^ (max b d) := zpow_le_zpow_right₀ one_le_two (le_max_left _ _)
    have q : (2 : ℝ) ^ d ≤ 2 ^ (max b d) := zpow_le_zpow_right₀ one_le_two (le_max_right _ _)
    rw [zpow_add_one₀ two_ne_zero]
    linarith [hx.2.2, hy.2.2]
  have m90 : max b d + 1 ≤ 90 := by omega
  obtain ⟨f, v⟩ := add_ok M hx.1 hy.1 (by
    rw [abs_of_nonneg (add_nonneg x0 y0)]; exact hi.trans (two_le m90))
  refine ⟨f, ?_⟩
  rw [v]
  exact rn_between M (le_trans h1 (le_max_left _ _)) (by omega) lo hi

lemma P_div {x y : Float64Val} {a b c d : ℤ} (hx : P x a b) (hy : P y c d) (h1 : -1074 ≤ a - d)
    (h2 : -1074 ≤ b - c) (h3 : b - c ≤ 90) : P (M.div_rn x y) (a - d) (b - c) := by
  have y0 : 0 < y.val := lt_of_lt_of_le (zpow_pos two_pos c) hy.2.1
  have lo : (2 : ℝ) ^ (a - d) ≤ x.val / y.val := by
    rw [zpow_sub₀ two_ne_zero, div_le_div_iff₀ (zpow_pos two_pos d) y0]
    exact mul_le_mul hx.2.1 hy.2.2 y0.le (val_nonneg hx)
  have hi : x.val / y.val ≤ 2 ^ (b - c) := by
    rw [zpow_sub₀ two_ne_zero, div_le_div_iff₀ y0 (zpow_pos two_pos c)]
    exact mul_le_mul hx.2.2 hy.2.1 (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _)
  have n : 0 ≤ x.val / y.val := le_trans (zpow_nonneg zero_le_two _) lo
  have t : |M.rn (x.val / y.val)| ≤ omegaMax := fin_rn M (by
    rw [abs_of_nonneg n]; exact hi.trans (two_le h3))
  have f : (M.div_rn x y).IsFin := by
    rw [div_rn_finite M hx.1 hy.1 y0.ne', roundRNVal_isFin_iff]; exact t
  refine ⟨f, ?_⟩
  rw [div_rn_val M hx.1 hy.1 f]
  exact rn_between M h1 h2 lo hi

lemma P_lit {r : ℝ} {a b : ℤ} (ha : -1074 ≤ a) (hb : -1074 ≤ b) (h3 : b ≤ 90) (h1 : (2 : ℝ) ^ a ≤ r)
    (h2 : r ≤ 2 ^ b) : P (lit M r) a b := by
  obtain ⟨f, v⟩ := lit_small M (x := r) (by
    rw [abs_of_nonneg (le_trans (zpow_nonneg zero_le_two _) h1)]; exact h2.trans (two_le h3))
  refine ⟨f, ?_⟩
  rw [v]
  exact rn_between M ha hb h1 h2

lemma kept {x y : Float64Val} {a b c d : ℤ} (hx : P x a b) (hy : P y c d) (h : -1022 ≤ a + c) :
    Kept (x.val * y.val) := by
  right
  have lo : (2 : ℝ) ^ (a + c) ≤ x.val * y.val := by
    rw [zpow_add₀ two_ne_zero]
    exact mul_le_mul hx.2.1 hy.2.1 (zpow_nonneg zero_le_two _) (val_nonneg hx)
  rw [abs_of_nonneg (le_trans (zpow_nonneg zero_le_two _) lo)]
  exact le_trans (zpow_le_zpow_right₀ one_le_two h) lo

/-! ## Numbers that are stored exactly -/

lemma eq_of_val {x y : Float64Val} (hx : x.IsFin) (hy : y.IsFin) (h : x.val = y.val) : x = y := by
  obtain ⟨p, hp, ex⟩ := exists_finite_of_isFin hx
  obtain ⟨q, hq, ey⟩ := exists_finite_of_isFin hy
  subst ex ey
  change p = q at h
  subst h
  rfl

lemma one_P : P float64One 0 0 := ⟨trivial, by rw [val_float64One]; simp, by rw [val_float64One]; simp⟩

lemma zero_val : (float64Zero : Float64Val).val = 0 := rfl

lemma mul_zero_left {y : Float64Val} (hy : y.IsFin) : M.mul_rn float64Zero y = float64Zero := by
  obtain ⟨f, v⟩ := mul_ok M (a := float64Zero) (b := y) trivial hy (by rw [zero_val, zero_mul, abs_zero]; positivity)
  refine eq_of_val f trivial ?_
  rw [v, zero_val, zero_mul, rn_zero]

lemma val_bound (x : Float64Val) (hx : x.IsFin) : |x.val| ≤ omegaMax ∧ IsFloat64Unbounded x.val :=
  ⟨abs_val_le_omegaMax hx, isFloat64Unbounded_val hx⟩

lemma mul_one_left {y : Float64Val} (hy : y.IsFin) : M.mul_rn float64One y = y := by
  have r : M.rn y.val = y.val := rn_of_unbounded M (isFloat64Unbounded_val hy)
  have f : (M.mul_rn float64One y).IsFin := by
    rw [mul_rn_isFin_iff]
    refine ⟨trivial, hy, ?_⟩
    rw [val_float64One, one_mul, r]
    exact (val_bound y hy).1
  refine eq_of_val f hy ?_
  rw [mul_rn_val M f, val_float64One, one_mul, r]

lemma mul_one_right {y : Float64Val} (hy : y.IsFin) : M.mul_rn y float64One = y := by
  have r : M.rn y.val = y.val := rn_of_unbounded M (isFloat64Unbounded_val hy)
  have f : (M.mul_rn y float64One).IsFin := by
    rw [mul_rn_isFin_iff]
    refine ⟨hy, trivial, ?_⟩
    rw [val_float64One, mul_one, r]
    exact (val_bound y hy).1
  refine eq_of_val f hy ?_
  rw [mul_rn_val M f, val_float64One, mul_one, r]

lemma add_zero_left {y : Float64Val} (hy : y.IsFin) : M.add_rn float64Zero y = y := by
  have r : M.rn y.val = y.val := rn_of_unbounded M (isFloat64Unbounded_val hy)
  have f : (M.add_rn float64Zero y).IsFin := by
    rw [add_rn_isFin_iff]
    refine ⟨trivial, hy, ?_⟩
    rw [zero_val, zero_add, r]
    exact (val_bound y hy).1
  refine eq_of_val f hy ?_
  rw [add_rn_val M f, zero_val, zero_add, r]

lemma add_zero_right {y : Float64Val} (hy : y.IsFin) : M.add_rn y float64Zero = y := by
  have r : M.rn y.val = y.val := rn_of_unbounded M (isFloat64Unbounded_val hy)
  have f : (M.add_rn y float64Zero).IsFin := by
    rw [add_rn_isFin_iff]
    refine ⟨hy, trivial, ?_⟩
    rw [zero_val, add_zero, r]
    exact (val_bound y hy).1
  refine eq_of_val f hy ?_
  rw [add_rn_val M f, zero_val, add_zero, r]

/-- A number `m * 2^e` in the text. -/
lemma lit_ex (m e : ℤ) {r : ℝ} (hr : r = (m : ℝ) * 2 ^ e) (hm : |m| ≤ 100000) (he : -1074 ≤ e)
    (hs : |r| ≤ 10 ^ 30) : (lit M r).IsFin ∧ (lit M r).val = r := by
  obtain ⟨f, v⟩ := lit_small M hs
  refine ⟨f, ?_⟩
  rw [v, rn_of_unbounded M]
  rw [hr]; exact dyad m e hm he

lemma sub_ex {x y : Float64Val} (hx : x.IsFin) (hy : y.IsFin) (m e : ℤ) (h : x.val - y.val = (m : ℝ) * 2 ^ e)
    (hm : |m| ≤ 100000) (he : -1074 ≤ e) (hs : |x.val - y.val| ≤ 10 ^ 30) :
    (M.sub_rn x y).IsFin ∧ (M.sub_rn x y).val = x.val - y.val := by
  obtain ⟨f, v⟩ := sub_ok M hx hy hs
  refine ⟨f, ?_⟩
  rw [v, rn_of_unbounded M]
  rw [h]; exact dyad m e hm he

lemma add_ex {x y : Float64Val} (hx : x.IsFin) (hy : y.IsFin) (m e : ℤ) (h : x.val + y.val = (m : ℝ) * 2 ^ e)
    (hm : |m| ≤ 100000) (he : -1074 ≤ e) (hs : |x.val + y.val| ≤ 10 ^ 30) :
    (M.add_rn x y).IsFin ∧ (M.add_rn x y).val = x.val + y.val := by
  obtain ⟨f, v⟩ := add_ok M hx hy hs
  refine ⟨f, ?_⟩
  rw [v, rn_of_unbounded M]
  rw [h]; exact dyad m e hm he

lemma div_ex {x y : Float64Val} (hx : x.IsFin) (hy : y.IsFin) (y0 : y.val ≠ 0) (m e : ℤ)
    (h : x.val / y.val = (m : ℝ) * 2 ^ e) (hm : |m| ≤ 100000) (he : -1074 ≤ e) (hs : |x.val / y.val| ≤ 10 ^ 30) :
    (M.div_rn x y).IsFin ∧ (M.div_rn x y).val = x.val / y.val := by
  have r : M.rn (x.val / y.val) = x.val / y.val := by
    refine rn_of_unbounded M ?_
    rw [h]; exact dyad m e hm he
  have f : (M.div_rn x y).IsFin := by
    rw [div_rn_finite M hx hy y0, roundRNVal_isFin_iff]; exact fin_rn M hs
  exact ⟨f, by rw [div_rn_val M hx hy f, r]⟩

/-! ## Sums, roots, maxima -/

lemma tree_zero (T : SumTree) (h : ∀ v ∈ T.leafVals, v = float64Zero) : T.evalRN M = float64Zero := by
  induction T with
  | leaf x => exact h x (by simp [SumTree.leafVals])
  | add s t hs ht =>
    have a := hs fun v hv => h v (by simp [SumTree.leafVals, hv])
    have b := ht fun v hv => h v (by simp [SumTree.leafVals, hv])
    change M.add_rn (s.evalRN M) (t.evalRN M) = float64Zero
    rw [a, b, add_zero_left M (y := float64Zero) trivial]

lemma zero_sum (n : ℕ) : float64Zero ∈ Assume.torch.sum M (fun _ : Fin n => float64Zero) := by
  obtain ⟨r, hr⟩ := Assume.torch.exists_sum M (fun _ : Fin n => float64Zero)
  have e : r = float64Zero := by
    rcases hr with ⟨t, perm, rfl⟩ | ⟨-, e⟩
    · refine tree_zero M t fun v hv => ?_
      have := perm.mem_iff.1 hv
      simpa using (List.mem_ofFn.1 this).choose_spec.symm
    · exact e
  exact e ▸ hr

lemma one_sum {n : ℕ} (hn : n = 1) (c : Float64Val) : c ∈ Assume.torch.sum M (fun _ : Fin n => c) := by
  subst hn
  exact Or.inl ⟨.leaf c, by simp [SumTree.leafVals, List.ofFn_succ], rfl⟩

lemma tree_P {a b : ℤ} (a0 : -900 ≤ a) (ab : a ≤ b) (b0 : b ≤ 40) (T : SumTree)
    (h : ∀ v ∈ T.leafVals, P v a b) (len : T.leafVals.length ≤ 10) :
    1 ≤ T.leafVals.length ∧ P (T.evalRN M) a (b + (T.leafVals.length : ℤ) - 1) := by
  induction T with
  | leaf x =>
    refine ⟨by simp [SumTree.leafVals], ?_⟩
    have e : b + ((SumTree.leaf x).leafVals.length : ℤ) - 1 = b := by simp [SumTree.leafVals]
    rw [e]
    exact h x (by simp [SumTree.leafVals])
  | add s t hs ht =>
    have l : (SumTree.add s t).leafVals.length = s.leafVals.length + t.leafVals.length := by
      simp [SumTree.leafVals]
    rw [l] at len ⊢
    obtain ⟨s1, sp⟩ := hs (fun v hv => h v (by simp [SumTree.leafVals, hv])) (by omega)
    obtain ⟨t1, tp⟩ := ht (fun v hv => h v (by simp [SumTree.leafVals, hv])) (by omega)
    refine ⟨by omega, ?_⟩
    have p := P_add M sp tp (by omega) (by omega) (by omega) (by omega)
    change P (M.add_rn (s.evalRN M) (t.evalRN M)) a _
    refine P_mono p (by simp) ?_
    push_cast
    omega

lemma sum_P {n : ℕ} (n0 : 0 < n) (n1 : n ≤ 9) {a b : ℤ} (a0 : -900 ≤ a) (ab : a ≤ b) (b0 : b ≤ 40)
    {x : Fin n → Float64Val} (h : ∀ i, P (x i) a b) {r : Float64Val} (hr : r ∈ Assume.torch.sum M x) :
    P r a (b + 9) := by
  rcases hr with ⟨t, perm, rfl⟩ | ⟨z, -⟩
  swap
  · omega
  have len : t.leafVals.length = n := by rw [perm.length_eq, List.length_ofFn]
  have all : ∀ v ∈ t.leafVals, P v a b := by
    intro v hv
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hv)
    rw [← hi]; exact h i
  obtain ⟨-, p⟩ := tree_P M a0 ab b0 t all (by omega)
  exact P_mono p le_rfl (by omega)

lemma sqrt_P {x : Float64Val} {a b : ℤ} (h : P x (2 * a) (2 * b)) (a0 : -500 ≤ a) (ab : a ≤ b) (b0 : b ≤ 40) :
    P (M.sqrt_rn x) a b := by
  have x0 := val_nonneg h
  have sq : ∀ k : ℤ, Real.sqrt ((2 : ℝ) ^ (2 * k)) = 2 ^ k := by
    intro k
    rw [show (2 : ℝ) ^ (2 * k) = (2 ^ k) ^ 2 by rw [two_mul, sq, ← zpow_add₀ two_ne_zero],
      Real.sqrt_sq (zpow_nonneg zero_le_two _)]
  have lo : (2 : ℝ) ^ a ≤ Real.sqrt x.val := by rw [← sq a]; exact Real.sqrt_le_sqrt h.2.1
  have hi : Real.sqrt x.val ≤ 2 ^ b := by rw [← sq b]; exact Real.sqrt_le_sqrt h.2.2
  have b90 : b ≤ 90 := by omega
  have f : (M.sqrt_rn x).IsFin := by
    rw [sqrt_rn_finite M h.1 x0, roundRNVal_isFin_iff]
    refine fin_rn M ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hi.trans (two_le b90)
  refine ⟨f, ?_⟩
  rw [sqrt_rn_val M f]
  exact rn_between M (by omega) (by omega) lo hi

lemma rss_P {n : ℕ} (n0 : 0 < n) (n1 : n ≤ 9) {a b : ℤ} (a0 : -400 ≤ a) (ab : a ≤ b) (b0 : b ≤ 20)
    {x : Fin n → Float64Val} (h : ∀ i, P (x i) a b) {r : Float64Val} (hr : r ∈ rss M x) : P r a (b + 5) := by
  unfold rss at hr
  simp only [Prog.mem_bind, Prog.mem_pure] at hr
  obtain ⟨s, hs, rfl⟩ := hr
  have sq : ∀ i, P (M.mul_rn (x i) (x i)) (2 * a) (2 * b) := by
    intro i
    have p := P_mul M (h i) (h i) (by omega) (by omega) (by omega)
    rwa [← two_mul, ← two_mul] at p
  have p := sum_P M n0 n1 (a := 2 * a) (b := 2 * b) (by omega) (by omega) (by omega) sq hs
  exact sqrt_P M (P_mono p le_rfl (by omega)) (by omega) (by omega) (by omega)

lemma ex_rss {n : ℕ} (x : Fin n → Float64Val) : ∃ r, r ∈ rss M x := by
  obtain ⟨s, hs⟩ := Assume.torch.exists_sum M fun i => M.mul_rn (x i) (x i)
  refine ⟨M.sqrt_rn s, ?_⟩
  unfold rss
  simp only [Prog.mem_bind, Prog.mem_pure]
  exact ⟨s, hs, rfl⟩

lemma sqrt_zero : M.sqrt_rn float64Zero = float64Zero := by
  have f : (M.sqrt_rn float64Zero).IsFin := by
    rw [sqrt_rn_finite M (a := float64Zero) trivial (le_of_eq zero_val.symm), roundRNVal_isFin_iff, zero_val,
      Real.sqrt_zero, rn_zero, abs_zero]
    exact omegaMax_nonneg
  refine eq_of_val f trivial ?_
  rw [sqrt_rn_val M f, zero_val, Real.sqrt_zero, rn_zero]

lemma zero_rss (n : ℕ) : float64Zero ∈ rss M (fun _ : Fin n => float64Zero) := by
  unfold rss
  simp only [Prog.mem_bind, Prog.mem_pure]
  refine ⟨float64Zero, ?_, (sqrt_zero M).symm⟩
  have e : (fun _ : Fin n => M.mul_rn float64Zero float64Zero) = fun _ => float64Zero := by
    funext _; exact mul_zero_left M (y := float64Zero) trivial
  rw [e]
  exact zero_sum M n

lemma const_max {n : ℕ} (hn : 0 < n) {c : Float64Val} (hc : c.IsFin) :
    c ∈ Assume.torch.max (fun _ : Fin n => c) := by
  refine ⟨⟨⟨0, hn⟩, rfl⟩, Or.inr fun _ => ?_⟩
  obtain ⟨p, hp, ex⟩ := exists_finite_of_isFin hc
  rw [ex]
  exact le_refl p

lemma ex_tmin {n : ℕ} (n0 : 0 < n) {a b : ℤ} {x : Fin n → Float64Val} (h : ∀ i, P (x i) a b) :
    ∃ r, r ∈ tmin x ∧ P r a b := by
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => (x i).val) Finset.univ_nonempty
  refine ⟨x i, ⟨⟨i, rfl⟩, Or.inr fun j => ?_⟩, h i⟩
  have le := hi j (Finset.mem_univ _)
  obtain ⟨p, hp, ep⟩ := exists_finite_of_isFin (h i).1
  obtain ⟨q, hq, eq⟩ := exists_finite_of_isFin (h j).1
  rw [ep, eq] at le ⊢
  exact le

/-! ## Library results -/

lemma powc_zero {x p : Float64Val} (p0 : p.val = 0) : float64One ∈ powc x p :=
  ⟨fun _ _ => rfl, fun _ h => absurd p0 h⟩

lemma powc_one {p : Float64Val} : float64One ∈ powc float64One p := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => ⟨fun _ => trivial, fun _ => ?_⟩⟩
  rw [val_float64One, Real.one_rpow]
  simp [u_pos.le]

lemma power_zero {U I e : Float64Val} (ef : e.IsFin) (e0 : e.val = 0) : float64One ∈ power_bound U I e := by
  have le : Float64Val.le float64Zero e := by
    have h : e = float64Zero := eq_of_val ef trivial (by rw [e0, zero_val])
    rw [h]
    exact le_refl (0 : ℝ)
  unfold power_bound
  rw [if_pos le]
  exact powc_zero e0

lemma exp_one {y : Float64Val} (yf : y.IsFin) (y0 : y.val = 0) : float64One ∈ expc y := by
  intro _
  refine ⟨Or.inl yf, fun h => ?_, fun _ _ => ?_⟩
  · rw [h] at yf; exact yf.elim
  · rw [val_float64One, y0, Real.exp_zero]
    simp [u_pos.le]

/-- A library result for a number of moderate size can be chosen finite. -/
lemma ex_libf (M : ArithModel) {ok : Prop} {e y : ℝ} (hok : ok) (he : u ≤ e) (hs : |y| ≤ 10 ^ 30) :
    ∃ r : Float64Val, r ∈ libf ok e y ∧ r.IsFin := by
  obtain ⟨f, v⟩ := lit_small M hs
  refine ⟨lit M y, fun _ => ⟨hok, fun h => ?_⟩, f⟩
  rw [v]
  exact (rn_rel_err M h).trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))

lemma log_small {x : ℝ} (lo : 1 / 1000 ≤ x) (hi : x ≤ 1000) : |Real.log x| ≤ 1000 := by
  have x0 : 0 < x := lt_of_lt_of_le (by norm_num) lo
  have a := Real.log_le_sub_one_of_pos x0
  have b := Real.log_le_sub_one_of_pos (inv_pos.2 x0)
  rw [Real.log_inv] at b
  have c : x⁻¹ ≤ 1000 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 1000) lo
    exact this.trans (by norm_num)
  rw [abs_le]; constructor <;> linarith

lemma ex_log (M : ArithModel) {x : Float64Val} (xf : x.IsFin) (lo : 1 / 1000 ≤ x.val) (hi : x.val ≤ 1000) :
    ∃ l : Float64Val, l ∈ libf x.IsFin (3 * u) (Real.log x.val) ∧ l.IsFin :=
  ex_libf M xf (by linarith [u_pos]) ((log_small lo hi).trans (by norm_num))

end bounds.second_model_suprema.SubCell.Ex
