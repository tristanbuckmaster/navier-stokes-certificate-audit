import Audit.defect.ProjectedBoundRun

/-!
# `projected_bound`: the constraint matrices

The rounded constraint matrix (`projected.py:852-856, 862`) against the exact one `C^H`: every entry is near (`chat_near`),
`1 <= ||C||_F` (`Cx_one`) and the entries are at most `1e8` (`Cx_norm`).
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)
open scoped ComplexConjugate

namespace defect.projected.Bound

/-! ### The constraint matrices -/

lemma Gn_bound {r0 r1 : ℝ} (h0 : 0 ≤ r0) (h : r0 ≤ r1) (top : r1 ≤ 60000) (i j : ℕ) :
    0 ≤ Gn r0 r1 i j ∧ Gn r0 r1 i j ≤ 60000 := by
  have off : ∀ k : ℕ, 0 ≤ (r1 - r0) / 2 * ((k : ℝ) + 1) / Real.sqrt (4 * ((k : ℝ) + 1) ^ 2 - 1) ∧
      (r1 - r0) / 2 * ((k : ℝ) + 1) / Real.sqrt (4 * ((k : ℝ) + 1) ^ 2 - 1) ≤ 60000 := by
    intro k
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have d0 : 0 ≤ (r1 - r0) / 2 := by linarith
    have s : (k : ℝ) + 1 ≤ Real.sqrt (4 * ((k : ℝ) + 1) ^ 2 - 1) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : 1 ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      linarith
    have s0 : 0 < Real.sqrt (4 * ((k : ℝ) + 1) ^ 2 - 1) := lt_of_lt_of_le (by positivity) s
    refine ⟨div_nonneg (mul_nonneg d0 (by positivity)) s0.le, ?_⟩
    rw [div_le_iff₀ s0]
    exact mul_le_mul (by linarith) s (by positivity) (by norm_num)
  unfold Gn
  split_ifs
  · constructor <;> linarith
  · exact off i
  · exact off j
  · exact ⟨le_rfl, by norm_num⟩

lemma dv_bound {a k : ℕ} (ha : a ≤ 11) (hk : k ≤ 12) : 0 ≤ dv a k ∧ dv a k ≤ 25 := by
  unfold dv
  split_ifs
  · refine ⟨Real.sqrt_nonneg _, (Real.sqrt_le_left (by norm_num)).2 ?_⟩
    have : (2 * a + 1) * (2 * k + 1) ≤ 23 * 25 := Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast le_trans this (by norm_num : 23 * 25 ≤ 25 ^ 2)
  · exact ⟨le_rfl, by norm_num⟩

lemma dG_bound {q a0 a : ℕ} (q10 : q ≤ 10) (h0 : a0 ≤ 11) {r0 r1 : ℝ} (r00 : 0 ≤ r0) (h : r0 ≤ r1)
    (top : r1 ≤ 60000) : 0 ≤ dG q r0 r1 a0 a ∧ dG q r0 r1 a0 a ≤ 18000000 := by
  have each : ∀ k : Fin (q + 2), 0 ≤ dv a0 k * Gn r0 r1 k a ∧ dv a0 k * Gn r0 r1 k a ≤ 1500000 := by
    intro k
    have d := dv_bound h0 (show (k : ℕ) ≤ 12 by have := k.isLt; omega)
    have g := Gn_bound r00 h top k a
    refine ⟨mul_nonneg d.1 g.1, (mul_le_mul d.2 g.2 g.1 (by norm_num)).trans (by norm_num)⟩
  refine ⟨Finset.sum_nonneg fun k _ => (each k).1, (Finset.sum_le_sum fun k _ => (each k).2).trans ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((q + 2 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast (show q + 2 ≤ 12 by omega)
  linarith

/-- The test at `:423` sees the rounded side, so the exact side can be below `5/4` by one rounding. -/
lemma side_wide (M : ArithModel) {d : ℝ} (h : 5 / 4 ≤ M.rn d) : 6 / 5 ≤ d := by
  by_contra c
  have f : IsFloat64Unbounded (39 / 32) := ⟨39, -5, by norm_num, by norm_num, by norm_num⟩
  have := rn_le_of_le M f (show d ≤ 39 / 32 by linarith only [not_le.1 c])
  linarith only [h, this]

lemma Cx_norm {q nm : ℕ} (q10 : q ≤ 10) (nm6 : nm ≤ 10 ^ 6) {r0 r1 z0 z1 : ℝ} (r00 : 0 ≤ r0)
    (hr : 6 / 5 ≤ r1 - r0) (top : r1 ≤ 60000) (hz : 6 / 5 ≤ z1 - z0) (s : Al q) (j : Jc q) :
    ‖Cx q nm r0 r1 z0 z1 s j‖ ≤ 100000000 := by
  have h : r0 ≤ r1 := by linarith
  obtain ⟨i, c⟩ := s
  have b1 : (c.1 : ℕ) ≤ q := by
    have h1 := c.1.isLt
    have h2 := gOrd_le q i
    omega
  have b2 : (c.2 : ℕ) ≤ q := by
    have h1 := c.2.isLt
    have h2 := bOrder_le q i
    omega
  have j1 : (j.1 : ℕ) ≤ 11 := by have := j.1.isLt; omega
  have j2 : (j.2 : ℕ) ≤ 11 := by have := j.2.isLt; omega
  match i, c, b1, b2 with
  | ⟨0, _⟩, c, b1, b2 =>
    change ‖if (c.2 : ℕ) = (j.2 : ℕ) then (cR q r0 r1 j.1 c.1 : ℂ) else 0‖ ≤ _
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have d := dG_bound (a := c.1) q10 j1 r00 h top
      unfold cR
      have p : 0 < (r1 - r0) / 2 := by linarith
      rw [abs_of_nonneg (div_nonneg d.1 p.le), div_le_iff₀ p]
      linarith [d.2]
    · simp
  | ⟨1, _⟩, c, _, _ =>
    change ‖if (c.1 : ℕ) = (j.1 : ℕ) ∧ (c.2 : ℕ) = (j.2 : ℕ) then (⟨0, -(nm : ℝ)⟩ : ℂ) else 0‖ ≤ _
    split_ifs
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have : (nm : ℝ) ≤ 10 ^ 6 := by exact_mod_cast nm6
      simp only [abs_zero, zero_add, abs_neg, Nat.abs_cast]
      linarith
    · simp
  | ⟨2, _⟩, c, b1, b2 =>
    change ‖(cZ r0 r1 z0 z1 j.1 c.1 j.2 c.2 : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    have g := Gn_bound r00 h top j.1 c.1
    have d := dv_bound j2 (show (c.2 : ℕ) ≤ 12 by omega)
    have p : 0 < (z1 - z0) / 2 := by linarith
    unfold cZ
    have dz : dv j.2 c.2 / ((z1 - z0) / 2) ≤ 42 := by
      rw [div_le_iff₀ p]
      linarith [d.2]
    rw [abs_of_nonneg (mul_nonneg g.1 (div_nonneg d.1 p.le))]
    exact (mul_le_mul g.2 dz (div_nonneg d.1 p.le) (by norm_num)).trans (by norm_num)

lemma Cx_one {q nm : ℕ} (q2 : 2 ≤ q) {r0 r1 z0 z1 : ℝ} (hr : 6 / 5 ≤ r1 - r0) :
    1 ≤ n2 (fun p : Al q × Jc q => Cx q nm r0 r1 z0 z1 p.1 p.2) := by
  set s : Al q := ⟨0, (⟨0, Nat.succ_pos q⟩, ⟨0, show 0 < q by omega⟩)⟩ with hs
  set j : Jc q := (⟨0, Nat.succ_pos q⟩, ⟨0, Nat.succ_pos q⟩) with hj
  have e : Cx q nm r0 r1 z0 z1 s j = 1 := by
    change (if (0 : ℕ) = 0 then (cR q r0 r1 0 0 : ℂ) else 0) = 1
    rw [if_pos rfl]
    have d : dG q r0 r1 0 0 = (r1 - r0) / 2 := by
      unfold dG
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (q + 2))]
      · have d1 : dv 0 1 = Real.sqrt 3 := by
          unfold dv
          rw [if_pos (by norm_num)]
          norm_num
        have g1 : Gn r0 r1 1 0 = (r1 - r0) / 2 / Real.sqrt 3 := by
          unfold Gn
          rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
          norm_num
        change dv 0 1 * Gn r0 r1 1 0 = _
        rw [d1, g1]
        have : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
        field_simp
      · intro k _ hk
        have k1 : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h)
        rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
        · have : dv 0 k = 0 := by
            unfold dv
            rw [h, if_neg (by omega)]
          rw [this, zero_mul]
        · have : Gn r0 r1 k 0 = 0 := by
            unfold Gn
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have p : (r1 - r0) / 2 ≠ 0 := by
      have : 0 < (r1 - r0) / 2 := by linarith
      exact this.ne'
    unfold cR
    rw [d, div_self p, Complex.ofReal_one]
  have le : ‖Cx q nm r0 r1 z0 z1 s j‖ ^ 2 ≤ ∑ p : Al q × Jc q, ‖Cx q nm r0 r1 z0 z1 p.1 p.2‖ ^ 2 :=
    Finset.single_le_sum (f := fun p : Al q × Jc q => ‖Cx q nm r0 r1 z0 z1 p.1 p.2‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (s, j))
  rw [e, norm_one, one_pow] at le
  exact Real.le_sqrt_of_sq_le (by rwa [one_pow])

lemma hr_facts (M : ArithModel) {r0 r1 : Float64Val} (f0 : r0.IsFin) (f1 : r1.IsFin) (r00 : 0 ≤ |r0.val|)
    (h : 6 / 5 ≤ r1.val - r0.val) (top : r1.val - r0.val ≤ 200000) :
    (hr M r0 r1).IsFin ∧ |(hr M r0 r1).val - (r1.val - r0.val) / 2| ≤ 3 * u * ((r1.val - r0.val) / 2) := by
  have um := u_num
  have u0 := u_nonneg
  set d := r1.val - r0.val with hd
  have d0 : 0 ≤ d := by linarith only [h]
  have om : |d| ≤ omegaMax := by
    rw [abs_of_nonneg d0]
    exact top.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax)
  have es : M.sub_rn r1 r0 = lit M d := sub_rn_finite M f1 f0
  obtain ⟨sf, sv⟩ := lit_val M om
  have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -1)) (le_of_eq ?_)
    norm_num
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ d := n2.trans (by linarith only [h])
  have dl : (1 - u) * d ≤ M.rn d := rn_ge_of_normal M big
  have dh : M.rn d ≤ (1 + u) * d := rn_le_of_normal M big
  set e := M.rn d with he
  have us : u ≤ 1 / 1000 := um.trans (by norm_num)
  have el : 1 ≤ e := by
    refine le_trans ?_ dl
    have := mul_le_mul (show (999 : ℝ) / 1000 ≤ 1 - u by linarith only [us]) h (by norm_num)
      (by linarith only [us])
    linarith only [this]
  have eh : e ≤ 300000 := by
    refine dh.trans ?_
    exact (mul_le_mul (show 1 + u ≤ 3 / 2 by linarith only [us]) top d0 (by norm_num)).trans (by norm_num)
  have two : float64Two.val = 2 := val_float64Two
  have q : M.div_rn (M.sub_rn r1 r0) float64Two = lit M (e / 2) := by
    rw [es, div_rn_finite M sf isFin_float64Two (by rw [two]; norm_num), sv, two]; rfl
  have om2 : |e / 2| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith only [el])]
    exact (by linarith only [eh] : e / 2 ≤ 200000).trans (le_trans (by norm_num) ten_pow_100_le_omegaMax)
  obtain ⟨qf, qv⟩ := lit_val M om2
  have big2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ e / 2 := n2.trans (by linarith only [el])
  have a : (1 - u) * (e / 2) ≤ M.rn (e / 2) := rn_ge_of_normal M big2
  have b : M.rn (e / 2) ≤ (1 + u) * (e / 2) := rn_le_of_normal M big2
  unfold hr
  rw [q, qv]
  refine ⟨qf, abs_le.2 ⟨?_, ?_⟩⟩
  · have c := mul_le_mul_of_nonneg_left (show (1 - u) * d / 2 ≤ e / 2 by linarith only [dl])
      (show (0 : ℝ) ≤ 1 - u by linarith only [us])
    have z : 0 ≤ u * u * d := mul_nonneg (mul_nonneg u0 u0) d0
    have ud : 0 ≤ u * d := mul_nonneg u0 d0
    have e1 : (1 - u) * ((1 - u) * d / 2) = d / 2 - u * d + u * u * d / 2 := by ring
    linarith only [a, c, z, ud, e1]
  · have c := mul_le_mul_of_nonneg_left (show e / 2 ≤ (1 + u) * d / 2 by linarith only [dh])
      (show (0 : ℝ) ≤ 1 + u by linarith only [u0])
    have z : u * u * d ≤ u * d := by
      have : u * (u * d) ≤ 1 * (u * d) := mul_le_mul_of_nonneg_right (by linarith only [us]) (mul_nonneg u0 d0)
      linarith only [this]
    have ud : 0 ≤ u * d := mul_nonneg u0 d0
    have e1 : (1 + u) * ((1 + u) * d / 2) = d / 2 + u * d + u * u * d / 2 := by ring
    linarith only [b, c, z, ud, e1]

lemma derivH_facts (M : ArithModel) {a k : ℕ} (ha : a ≤ 11) (hk : k ≤ 12) :
    (derivH M a k).IsFin ∧ |(derivH M a k).val - dv a k| ≤ u * dv a k := by
  unfold derivH dv
  split_ifs with h
  · set n := (2 * a + 1) * (2 * k + 1) with hn
    have nb : n ≤ 625 := le_trans (Nat.mul_le_mul (show 2 * a + 1 ≤ 25 by omega) (show 2 * k + 1 ≤ 25 by omega))
      (by norm_num)
    have n1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by rw [hn]; positivity)
    have nl := Rel.natLit M (n := n) (le_trans nb (by norm_num))
    have s0 : 0 ≤ (lit M (n : ℝ)).val := by rw [nl.2]; exact Nat.cast_nonneg _
    have f : (M.sqrt_rn (lit M (n : ℝ))).IsFin := by
      rw [sqrt_rn_finite M nl.1 s0, nl.2]
      refine (lit_val M ?_).1
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have : Real.sqrt n ≤ 25 := (Real.sqrt_le_left (by norm_num)).2 (by exact_mod_cast nb)
      exact this.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax)
    refine ⟨f, ?_⟩
    rw [sqrt_rn_val M f, nl.2]
    have r1 : 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast n1)
    have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt n :=
      le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ 0))
        (le_of_eq (zpow_zero _))) r1
    have l : (1 - u) * Real.sqrt n ≤ M.rn (Real.sqrt n) := rn_ge_of_normal M big
    have h' : M.rn (Real.sqrt n) ≤ (1 + u) * Real.sqrt n := rn_le_of_normal M big
    exact abs_le.2 ⟨by linarith only [l], by linarith only [h']⟩
  · exact ⟨isFin_float64Zero, by simp [val_float64Zero]⟩

/-- The rounded matrix is near the exact one. -/
lemma chat_near (M : ArithModel) {q nm : ℕ} (q10 : q ≤ 10) (nm6 : nm ≤ 10 ^ 6)
    {gram : Fin (q + 2) → Fin (q + 2) → Float64Val} {r0 r1 z0 z1 : Float64Val}
    {P : Fin (q + 1) → Fin (q + 1) → Float64Val} (hP : P ∈ derivGram M q gram)
    (f0 : r0.IsFin) (f1 : r1.IsFin) (g0 : z0.IsFin) (g1 : z1.IsFin) (r00 : 0 ≤ r0.val)
    (hr5 : 6 / 5 ≤ r1.val - r0.val) (top : r1.val ≤ 60000) (hz : 6 / 5 ≤ z1.val - z0.val)
    (ztop : z1.val - z0.val ≤ 200000)
    (hg : ∀ i j, (gram i j).IsFin ∧ 0 ≤ (gram i j).val ∧
      |(gram i j).val - gammaExact r0.val r1.val (q + 2) i j| ≤ 6 * u * gammaExact r0.val r1.val (q + 2) i j)
    (s : Al q) (j : Jc q) (fin : CFin (chat M q nm gram r0 r1 z0 z1 P s j)) :
    ‖cv (chat M q nm gram r0 r1 z0 z1 P s j) - Cx q nm r0.val r1.val z0.val z1.val s j‖
      ≤ 40 * u * ‖Cx q nm r0.val r1.val z0.val z1.val s j‖ + 1 / (10 ^ 140) ^ 2 := by
  have um := u_num
  have u0 := u_nonneg
  have us : u ≤ 1 / 100000 := um.trans (by norm_num)
  have h01 : r0.val ≤ r1.val := by linarith only [hr5]
  have zero : ∀ z : CF, z = (float64Zero, float64Zero) → cv z = 0 := by
    intro z hz'
    rw [hz']
    exact Complex.ext val_float64Zero val_float64Zero
  have triv : ∀ x : ℂ, x = 0 → ‖x - 0‖ ≤ 40 * u * ‖(0 : ℂ)‖ + 1 / (10 ^ 140) ^ 2 := by
    intro x hx
    rw [hx, sub_zero, norm_zero, mul_zero, zero_add]
    positivity
  have realcase : ∀ (a : Float64Val) (c : ℝ), |a.val - c| ≤ 40 * u * |c| + 1 / (10 ^ 140) ^ 2 →
      ‖cv (a, float64Zero) - (c : ℂ)‖ ≤ 40 * u * ‖(c : ℂ)‖ + 1 / (10 ^ 140) ^ 2 := by
    intro a c h
    have e : cv (a, float64Zero) = (a.val : ℂ) := Complex.ext rfl val_float64Zero
    rw [e, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact h
  have eta : etaMin ≤ 1 / (10 ^ 150) ^ 2 := by
    rw [etaMin_eq, zpow_neg, ← one_div, show (1074 : ℤ) = ((1074 : ℕ) : ℤ) from rfl, zpow_natCast]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc ((10 : ℝ) ^ 150) ^ 2 = (10 ^ 3) ^ 100 := by rw [← pow_mul, ← pow_mul]
      _ ≤ (2 ^ 10) ^ 100 := pow_le_pow_left₀ (by positivity) (by norm_num) 100
      _ = 2 ^ 1000 := by rw [← pow_mul]
      _ ≤ 2 ^ 1074 := pow_le_pow_right₀ one_le_two (by norm_num)
  have rnerr : ∀ x : ℝ, |M.rn x - x| ≤ u * |x| + 1 / (10 ^ 150) ^ 2 := by
    intro x
    refine (abs_rn_sub_le M x).trans (add_le_add le_rfl ?_)
    have := etaMin_nonneg
    linarith only [eta, this]
  have gg : ∀ (i k : Fin (q + 2)), (gram i k).IsFin ∧ 0 ≤ (gram i k).val ∧
      |(gram i k).val - Gn r0.val r1.val i k| ≤ 6 * u * Gn r0.val r1.val i k := by
    intro i k
    have h := hg i k
    rwa [gammaExact_eq] at h
  obtain ⟨i, c⟩ := s
  have b1 : (c.1 : ℕ) ≤ q := by
    have h1 := c.1.isLt
    have h2 := gOrd_le q i
    omega
  have b2 : (c.2 : ℕ) ≤ q := by
    have h1 := c.2.isLt
    have h2 := bOrder_le q i
    omega
  have j1 : (j.1 : ℕ) ≤ 11 := by have := j.1.isLt; omega
  have j2 : (j.2 : ℕ) ≤ 11 := by have := j.2.isLt; omega
  match i, c, b1, b2, fin with
  | ⟨0, _⟩, c, b1, b2, fin =>
    by_cases hc : (c.2 : ℕ) = (j.2 : ℕ)
    swap
    · have e1 : Cx q nm r0.val r1.val z0.val z1.val ⟨0, c⟩ j = 0 := if_neg hc
      have e2 : chat M q nm gram r0 r1 z0 z1 P ⟨0, c⟩ j = (float64Zero, float64Zero) := if_neg hc
      erw [e1]
      exact triv _ (zero _ e2)
    set a : Fin (q + 1) := ⟨(c.1 : ℕ), lt_of_lt_of_le c.1.isLt (gOrd_le q 0)⟩ with ha
    have e1 : Cx q nm r0.val r1.val z0.val z1.val ⟨0, c⟩ j = (cR q r0.val r1.val j.1 c.1 : ℂ) := if_pos hc
    have e2 : chat M q nm gram r0 r1 z0 z1 P ⟨0, c⟩ j = (M.div_rn (P j.1 a) (hr M r0 r1), float64Zero) :=
      if_pos hc
    erw [e2] at fin ⊢
    erw [e1]
    refine realcase _ _ ?_
    obtain ⟨hf, herr⟩ := hr_facts M f0 f1 (abs_nonneg _) hr5 (by linarith only [top, r00])
    set h := (r1.val - r0.val) / 2 with hh
    have h6 : 3 / 5 ≤ h := by rw [hh]; linarith only [hr5]
    have hb := abs_le.1 herr
    have uh : u * h ≤ 1 / 100000 * h := mul_le_mul_of_nonneg_right us (by linarith only [h6])
    have hrl : 1 / 2 ≤ (hr M r0 r1).val := by linarith only [hb.1, uh, h6]
    have hr0 : (hr M r0 r1).val ≠ 0 := (lt_of_lt_of_le (by norm_num) hrl).ne'
    have Pf : (P j.1 a).IsFin := div_dividend_fin M hf hr0 fin.1
    have hPa : (P j.1 a).IsFin → (∀ k : Fin (q + 2), (derivH M j.1 k).IsFin ∧ (gram k a.castSucc).IsFin) ∧
        |(P j.1 a).val - ∑ k : Fin (q + 2), (derivH M j.1 k).val * (gram k a.castSucc).val|
          ≤ 14 * u * ∑ k : Fin (q + 2), |(derivH M j.1 k).val| * |(gram k a.castSucc).val| + 1 / (10 ^ 145) ^ 2 :=
      hP j.1 a
    have hp := (hPa Pf).2
    set D := dG q r0.val r1.val j.1 c.1 with hD
    have D0 : 0 ≤ D := (dG_bound q10 j1 r00 h01 top).1
    have term : ∀ k : Fin (q + 2),
        |(derivH M j.1 k).val * (gram k a.castSucc).val - dv j.1 k * Gn r0.val r1.val k c.1|
          ≤ 8 * u * (dv j.1 k * Gn r0.val r1.val k c.1) ∧
        |(derivH M j.1 k).val| * |(gram k a.castSucc).val| ≤ (1 + 8 * u) * (dv j.1 k * Gn r0.val r1.val k c.1) := by
      intro k
      have k12 : (k : ℕ) ≤ 12 := by have := k.isLt; omega
      have dh := (derivH_facts M j1 k12).2
      have gk := gg k a.castSucc
      have ak : ((a.castSucc : Fin (q + 2)) : ℕ) = (c.1 : ℕ) := rfl
      rw [ak] at gk
      have d0 := (dv_bound j1 k12).1
      have G0 := (Gn_bound r00 h01 top k c.1).1
      set d := dv j.1 k
      set G := Gn r0.val r1.val k c.1
      set x := (derivH M j.1 k).val with hx
      set y := (gram k a.castSucc).val with hy
      have dG0 : 0 ≤ d * G := mul_nonneg d0 G0
      have udG : 0 ≤ u * (d * G) := mul_nonneg u0 dG0
      have diff : |x * y - d * G| ≤ 8 * u * (d * G) := by
        have e : x * y - d * G = (x - d) * G + x * (y - G) := by ring
        have xa : |x| ≤ (1 + u) * d := by
          have t := abs_sub_abs_le_abs_sub x d
          rw [abs_of_nonneg d0] at t
          linarith only [t, dh]
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg G0]
        have p1 := mul_le_mul_of_nonneg_right dh G0
        have p2 := mul_le_mul xa gk.2.2 (abs_nonneg _) (mul_nonneg (by linarith only [u0]) d0)
        have uu : u * (u * (d * G)) ≤ 1 / 100000 * (u * (d * G)) := mul_le_mul_of_nonneg_right us udG
        have e2 : (1 + u) * d * (6 * u * G) = 6 * (u * (d * G)) + 6 * (u * (u * (d * G))) := by ring
        have e3 : u * d * G = u * (d * G) := mul_assoc _ _ _
        linarith only [p1, p2, uu, e2, e3, udG]
      refine ⟨diff, ?_⟩
      rw [← abs_mul]
      have t := abs_sub_abs_le_abs_sub (x * y) (d * G)
      rw [abs_of_nonneg dG0] at t
      linarith only [t, diff]
    have S1 : |∑ k : Fin (q + 2), (derivH M j.1 k).val * (gram k a.castSucc).val - D| ≤ 8 * u * D := by
      rw [hD]
      unfold dG
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => (term k).1)
    have S2 : ∑ k : Fin (q + 2), |(derivH M j.1 k).val| * |(gram k a.castSucc).val| ≤ (1 + 8 * u) * D := by
      rw [hD]
      unfold dG
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => (term k).2
    have Pn : |(P j.1 a).val - D| ≤ 23 * u * D + 1 / (10 ^ 145) ^ 2 := by
      have tri := abs_sub_le (P j.1 a).val (∑ k : Fin (q + 2), (derivH M j.1 k).val * (gram k a.castSucc).val) D
      have m := mul_le_mul_of_nonneg_left S2 (show (0 : ℝ) ≤ 14 * u by linarith only [u0])
      have uD : 0 ≤ u * D := mul_nonneg u0 D0
      have uu : u * (u * D) ≤ 1 / 100000 * (u * D) := mul_le_mul_of_nonneg_right us uD
      have e : 14 * u * ((1 + 8 * u) * D) = 14 * (u * D) + 112 * (u * (u * D)) := by ring
      linarith only [tri, hp, S1, m, uu, e, uD]
    set p := (P j.1 a).val with hpv
    set g := (hr M r0 r1).val with hgv
    set Q := D / h with hQ
    have h0 : 0 < h := lt_of_lt_of_le (by norm_num) h6
    have Q0 : 0 ≤ Q := div_nonneg D0 h0.le
    have DQ : D = Q * h := by rw [hQ, div_mul_cancel₀ _ h0.ne']
    have g0' : 0 < g := lt_of_lt_of_le (by norm_num) hrl
    have quot : |p / g - Q| ≤ 27 * u * Q + 3 / (10 ^ 145) ^ 2 := by
      have e : p / g - Q = (p - Q * g) / g := by rw [sub_div, mul_div_cancel_right₀ _ g0'.ne']
      rw [e, abs_div, abs_of_pos g0', div_le_iff₀ g0']
      have n1 : |p - Q * g| ≤ 26 * u * D + 1 / (10 ^ 145) ^ 2 := by
        have tri := abs_sub_le p D (Q * g)
        have e2 : D - Q * g = Q * (h - g) := by rw [DQ]; ring
        have n2 : |D - Q * g| ≤ 3 * u * D := by
          rw [e2, abs_mul, abs_of_nonneg Q0, abs_sub_comm]
          refine (mul_le_mul_of_nonneg_left herr Q0).trans (le_of_eq ?_)
          rw [DQ]; ring
        linarith only [tri, n2, Pn]
      refine n1.trans ?_
      have gl : (1 - 3 * u) * h ≤ g := by
        have e2 : (1 - 3 * u) * h = h - 3 * u * h := by ring
        linarith only [hb.1, e2]
      have k : 26 * u * D ≤ 27 * u * Q * g := by
        have c : 26 * u ≤ 27 * u * (1 - 3 * u) := by
          have e2 : 27 * u * (1 - 3 * u) = 26 * u + u * (1 - 81 * u) := by ring
          rw [e2]
          exact le_add_of_nonneg_right (mul_nonneg u0 (by linarith only [us]))
        have m := mul_le_mul_of_nonneg_right c (mul_nonneg Q0 h0.le)
        have m2 := mul_le_mul_of_nonneg_left gl (mul_nonneg (show (0 : ℝ) ≤ 27 * u by linarith only [u0]) Q0)
        rw [DQ]
        refine le_trans (le_of_eq (by ring)) (m.trans (le_trans (le_of_eq (by ring)) m2))
      have t : (1 : ℝ) / (10 ^ 145) ^ 2 ≤ 3 / (10 ^ 145) ^ 2 * g := by
        have := mul_le_mul_of_nonneg_left hrl (show (0 : ℝ) ≤ 3 / (10 ^ 145) ^ 2 by positivity)
        refine le_trans ?_ this
        norm_num
      rw [add_mul]
      exact add_le_add k t
    have v := div_rn_val M Pf hf fin.1
    rw [v, ← hpv, ← hgv]
    change |M.rn (p / g) - cR q r0.val r1.val j.1 c.1| ≤ 40 * u * |cR q r0.val r1.val j.1 c.1| + 1 / (10 ^ 140) ^ 2
    have cr : cR q r0.val r1.val j.1 c.1 = Q := rfl
    rw [cr, abs_of_nonneg Q0]
    have tri := abs_sub_le (M.rn (p / g)) (p / g) Q
    have r := rnerr (p / g)
    have pq : |p / g| ≤ Q + (27 * u * Q + 3 / (10 ^ 145) ^ 2) := by
      have t := abs_sub_abs_le_abs_sub (p / g) Q
      rw [abs_of_nonneg Q0] at t
      linarith only [t, quot]
    have m := mul_le_mul_of_nonneg_left pq u0
    have uQ : 0 ≤ u * Q := mul_nonneg u0 Q0
    have uu : u * (u * Q) ≤ 1 / 100000 * (u * Q) := mul_le_mul_of_nonneg_right us uQ
    have ut : u * (3 / (10 ^ 145) ^ 2) ≤ 3 / (10 ^ 145) ^ 2 := mul_le_of_le_one_left (by positivity) (by linarith only [us])
    have e : u * (Q + (27 * u * Q + 3 / (10 ^ 145) ^ 2)) = u * Q + 27 * (u * (u * Q)) + u * (3 / (10 ^ 145) ^ 2) := by ring
    have tt : (3 : ℝ) / (10 ^ 145) ^ 2 + 3 / (10 ^ 145) ^ 2 + 1 / (10 ^ 150) ^ 2 ≤ 1 / (10 ^ 140) ^ 2 := by norm_num
    linarith only [tri, r, m, e, uu, ut, quot, uQ, tt]
  | ⟨1, _⟩, c, _, _, fin =>
    by_cases hc : (c.1 : ℕ) = (j.1 : ℕ) ∧ (c.2 : ℕ) = (j.2 : ℕ)
    swap
    · have e1 : Cx q nm r0.val r1.val z0.val z1.val ⟨1, c⟩ j = 0 := if_neg hc
      have e2 : chat M q nm gram r0 r1 z0 z1 P ⟨1, c⟩ j = (float64Zero, float64Zero) := if_neg hc
      erw [e1]
      exact triv _ (zero _ e2)
    have e1 : Cx q nm r0.val r1.val z0.val z1.val ⟨1, c⟩ j = ⟨0, -(nm : ℝ)⟩ := if_pos hc
    have e2 : chat M q nm gram r0 r1 z0 z1 P ⟨1, c⟩ j = (float64Zero, lit M (-(nm : ℝ))) := if_pos hc
    erw [e1, e2]
    have nl := Rel.natLit M (n := nm) (le_trans nm6 (by norm_num))
    have nb : (nm : ℝ) ≤ 10 ^ 6 := by exact_mod_cast nm6
    have om : |-(nm : ℝ)| ≤ omegaMax := by
      rw [abs_neg, Nat.abs_cast]
      exact nb.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax)
    have neg : IsFloat64Unbounded (-(nm : ℝ)) := by
      refine ⟨-(nm : ℤ), 0, ?_, by norm_num, by push_cast; simp⟩
      rw [abs_neg, Nat.abs_cast]
      have h6 : (nm : ℤ) ≤ 10 ^ 6 := by exact_mod_cast nm6
      exact h6.trans (by norm_num)
    have v : (lit M (-(nm : ℝ))).val = -(nm : ℝ) := by
      rw [(lit_val M om).2, rn_of_unbounded M neg]
    have e : cv (float64Zero, lit M (-(nm : ℝ))) = ⟨0, -(nm : ℝ)⟩ := Complex.ext val_float64Zero v
    rw [e, sub_self, norm_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) u0) (norm_nonneg _)) (by positivity)
  | ⟨2, _⟩, c, b1, b2, fin =>
    have e1 : Cx q nm r0.val r1.val z0.val z1.val ⟨2, c⟩ j = (cZ r0.val r1.val z0.val z1.val j.1 c.1 j.2 c.2 : ℂ) := rfl
    set k : Fin (q + 2) := ⟨(c.1 : ℕ), by
        have := lt_of_lt_of_le c.1.isLt (gOrd_le q 2); omega⟩ with hk
    have e2 : chat M q nm gram r0 r1 z0 z1 P ⟨2, c⟩ j
        = (M.mul_rn (gram j.1.castSucc k) (M.div_rn (derivH M j.2 c.2) (hr M z0 z1)), float64Zero) := rfl
    erw [e2] at fin ⊢
    erw [e1]
    refine realcase _ _ ?_
    obtain ⟨hf, herr⟩ := hr_facts M g0 g1 (abs_nonneg _) hz ztop
    set h := (z1.val - z0.val) / 2 with hh
    have h6 : 3 / 5 ≤ h := by rw [hh]; linarith only [hz]
    have h0 : 0 < h := lt_of_lt_of_le (by norm_num) h6
    have hb := abs_le.1 herr
    have uh : u * h ≤ 1 / 100000 * h := mul_le_mul_of_nonneg_right us h0.le
    set g := (hr M z0 z1).val with hgv
    have hrl : 1 / 2 ≤ g := by linarith only [hb.1, uh, h6]
    have g0' : 0 < g := lt_of_lt_of_le (by norm_num) hrl
    have af := mul_rn_isFin_args M fin.1
    have df := derivH_facts M j2 (show (c.2 : ℕ) ≤ 12 by omega)
    have d0 := (dv_bound j2 (show (c.2 : ℕ) ≤ 12 by omega)).1
    set d := dv j.2 c.2 with hd
    set x := (derivH M j.2 c.2).val with hx
    set w := d / h with hw
    have w0 : 0 ≤ w := div_nonneg d0 h0.le
    have dw : d = w * h := by rw [hw, div_mul_cancel₀ _ h0.ne']
    have quot : |x / g - w| ≤ 5 * u * w := by
      have e : x / g - w = (x - w * g) / g := by rw [sub_div, mul_div_cancel_right₀ _ g0'.ne']
      rw [e, abs_div, abs_of_pos g0', div_le_iff₀ g0']
      have n1 : |x - w * g| ≤ 4 * u * d := by
        have tri := abs_sub_le x d (w * g)
        have e2 : d - w * g = w * (h - g) := by rw [dw]; ring
        have n2 : |d - w * g| ≤ 3 * u * d := by
          rw [e2, abs_mul, abs_of_nonneg w0, abs_sub_comm]
          refine (mul_le_mul_of_nonneg_left herr w0).trans (le_of_eq ?_)
          rw [dw]; ring
        linarith only [tri, n2, df.2]
      refine n1.trans ?_
      have gl : (1 - 3 * u) * h ≤ g := by
        have e2 : (1 - 3 * u) * h = h - 3 * u * h := by ring
        linarith only [hb.1, e2]
      have c' : 4 * u ≤ 5 * u * (1 - 3 * u) := by
        have e2 : 5 * u * (1 - 3 * u) = 4 * u + u * (1 - 15 * u) := by ring
        rw [e2]
        exact le_add_of_nonneg_right (mul_nonneg u0 (by linarith only [us]))
      have m := mul_le_mul_of_nonneg_right c' (mul_nonneg w0 h0.le)
      have m2 := mul_le_mul_of_nonneg_left gl (mul_nonneg (show (0 : ℝ) ≤ 5 * u by linarith only [u0]) w0)
      rw [dw]
      refine le_trans (le_of_eq (by ring)) (m.trans (le_trans (le_of_eq (by ring)) m2))
    have dzv := div_rn_val M df.1 hf af.2
    rw [← hx, ← hgv] at dzv
    set y := (M.div_rn (derivH M j.2 c.2) (hr M z0 z1)).val with hy
    have yw : |y - w| ≤ 7 * u * w + 1 / (10 ^ 150) ^ 2 := by
      rw [dzv]
      have tri := abs_sub_le (M.rn (x / g)) (x / g) w
      have r := rnerr (x / g)
      have pq : |x / g| ≤ w + 5 * u * w := by
        have t := abs_sub_abs_le_abs_sub (x / g) w
        rw [abs_of_nonneg w0] at t
        linarith only [t, quot]
      have m := mul_le_mul_of_nonneg_left pq u0
      have uw : 0 ≤ u * w := mul_nonneg u0 w0
      have uu : u * (u * w) ≤ 1 / 100000 * (u * w) := mul_le_mul_of_nonneg_right us uw
      have e : u * (w + 5 * u * w) = u * w + 5 * (u * (u * w)) := by ring
      linarith only [tri, r, m, e, uu, quot, uw]
    have gk := gg j.1.castSucc k
    have ek : ((j.1.castSucc : Fin (q + 2)) : ℕ) = (j.1 : ℕ) ∧ ((k : Fin (q + 2)) : ℕ) = (c.1 : ℕ) := ⟨rfl, rfl⟩
    rw [ek.1, ek.2] at gk
    have G := Gn_bound r00 h01 top j.1 c.1
    set G' := Gn r0.val r1.val j.1 c.1 with hG'
    set a := (gram j.1.castSucc k).val with ha
    have v := mul_rn_val M fin.1
    rw [v, ← ha, ← hy]
    have cz : cZ r0.val r1.val z0.val z1.val j.1 c.1 j.2 c.2 = G' * w := rfl
    rw [cz, abs_of_nonneg (mul_nonneg G.1 w0)]
    have Gw : 0 ≤ G' * w := mul_nonneg G.1 w0
    have uGw : 0 ≤ u * (G' * w) := mul_nonneg u0 Gw
    have uuGw : u * (u * (G' * w)) ≤ 1 / 100000 * (u * (G' * w)) := mul_le_mul_of_nonneg_right us uGw
    have aa : |a| ≤ (1 + 6 * u) * G' := by
      have t := abs_sub_abs_le_abs_sub a G'
      rw [abs_of_nonneg G.1] at t
      linarith only [t, gk.2.2]
    have prod : |a * y - G' * w| ≤ 14 * u * (G' * w) + 100000 * (1 / (10 ^ 150) ^ 2) := by
      have e : a * y - G' * w = (a - G') * w + a * (y - w) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg w0]
      have p1 := mul_le_mul_of_nonneg_right gk.2.2 w0
      have p2 := mul_le_mul aa yw (abs_nonneg _) (mul_nonneg (by linarith only [u0]) G.1)
      have e2 : (1 + 6 * u) * G' * (7 * u * w + 1 / (10 ^ 150) ^ 2)
          = 7 * (u * (G' * w)) + 42 * (u * (u * (G' * w))) + (1 + 6 * u) * G' * (1 / (10 ^ 150) ^ 2) := by ring
      have t : (1 + 6 * u) * G' * (1 / (10 ^ 150) ^ 2) ≤ 100000 * (1 / (10 ^ 150) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (mul_le_mul (show 1 + 6 * u ≤ 3 / 2 by linarith only [us]) G.2 G.1 (by norm_num)).trans
          (by norm_num)
      have e3 : 6 * u * G' * w = 6 * (u * (G' * w)) := by ring
      linarith only [p1, p2, e2, t, e3, uuGw, uGw]
    have tri := abs_sub_le (M.rn (a * y)) (a * y) (G' * w)
    have r := rnerr (a * y)
    have pq : |a * y| ≤ G' * w + (14 * u * (G' * w) + 100000 * (1 / (10 ^ 150) ^ 2)) := by
      have t := abs_sub_abs_le_abs_sub (a * y) (G' * w)
      rw [abs_of_nonneg Gw] at t
      linarith only [t, prod]
    have m := mul_le_mul_of_nonneg_left pq u0
    have ut : u * (100000 * (1 / (10 ^ 150) ^ 2)) ≤ 100000 * (1 / (10 ^ 150) ^ 2) :=
      mul_le_of_le_one_left (by positivity) (by linarith only [us])
    have e : u * (G' * w + (14 * u * (G' * w) + 100000 * (1 / (10 ^ 150) ^ 2)))
        = u * (G' * w) + 14 * (u * (u * (G' * w))) + u * (100000 * (1 / (10 ^ 150) ^ 2)) := by ring
    have tt : (100000 : ℝ) * (1 / (10 ^ 150) ^ 2) + 100000 * (1 / (10 ^ 150) ^ 2) + 1 / (10 ^ 150) ^ 2 ≤ 1 / (10 ^ 140) ^ 2 := by norm_num
    linarith only [tri, r, m, e, uuGw, ut, prod, uGw, tt]

end defect.projected.Bound
