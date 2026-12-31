import Audit.holds.EnclosuresCell

/-!
# The step of `Mesh.__init__`: the proof

Statement and definition: `EnclosuresCell.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

open models.cell_models (half_diff half_t_of unb_of_grid unb_one_sub grid_of_half)

private lemma lt_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : Float64Val.lt a b ↔ a.val < b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact Iff.rfl

/-! ### `Mesh.__init__` -/

/-- Halving is exact for a double of size at least `2^-1021`. -/
private lemma half_exact (M : ArithModel) {d : ℝ} (hd : IsFloat64Unbounded d) (lo : (2 : ℝ) ^ (-1021 : ℤ) ≤ d) :
    M.rn (d / 2) = d / 2 := by
  refine rn_of_unbounded M ?_
  obtain ⟨m, e, hm, he, rfl⟩ := hd
  have m53 : (m : ℝ) ≤ 2 ^ 53 - 1 := by
    have : m ≤ 2 ^ 53 - 1 := le_trans (le_abs_self m) hm
    exact_mod_cast this
  have e1 : -1073 ≤ e := by
    by_contra h
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
    have h2 : (m : ℝ) * 2 ^ e ≤ (2 ^ 53 - 1) * 2 ^ (-1074 : ℤ) :=
      mul_le_mul m53 h1 (zpow_nonneg zero_le_two _) (by norm_num)
    have h3 : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) = 2 ^ (-1021 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ two_ne_zero]; norm_num
    have h4 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := zpow_pos two_pos _
    rw [sub_mul, one_mul, h3] at h2
    linarith
  refine ⟨m, e - 1, hm, by omega, ?_⟩
  rw [zpow_sub_one₀ (two_ne_zero' ℝ)]; ring

/-- `half_diff` of two numbers whose exact difference is in `[2^-1021, 1]`. -/
private lemma half_facts (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (lo : (2 : ℝ) ^ (-1021 : ℤ) ≤ a.val - b.val) (hi : a.val - b.val ≤ 1) :
    (half_diff M a b).IsFin ∧ (half_diff M a b).val = M.rn (a.val - b.val) / 2 ∧ 0 < M.rn (a.val - b.val) ∧
      |M.rn (a.val - b.val) - (a.val - b.val)| ≤ u * (a.val - b.val) := by
  have pos : 0 < a.val - b.val := lt_of_lt_of_le (zpow_pos two_pos _) lo
  have z1 : IsFloat64Unbounded ((2 : ℝ) ^ (-1021 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
  have big : |a.val - b.val| ≤ omegaMax := by
    rw [abs_of_pos pos]; exact hi.trans one_le_omegaMax
  have dlo : (2 : ℝ) ^ (-1021 : ℤ) ≤ M.rn (a.val - b.val) := le_rn_of_le M z1 lo
  have dhi : M.rn (a.val - b.val) ≤ 1 := rn_le_of_le M isFloat64Unbounded_one hi
  have d0 : 0 < M.rn (a.val - b.val) := lt_of_lt_of_le (zpow_pos two_pos _) dlo
  have sub : M.sub_rn a b = lit M (a.val - b.val) := by rw [sub_rn_finite M ha hb]; rfl
  obtain ⟨sf, sv⟩ := lit_val M big
  have two : float64Two.val = 2 := rfl
  have qbig : |M.rn (a.val - b.val) / 2| ≤ omegaMax := by
    rw [abs_of_pos (by linarith)]
    exact le_trans (by linarith) one_le_omegaMax
  have dv : half_diff M a b = lit M (M.rn (a.val - b.val) / 2) := by
    unfold half_diff
    rw [sub, div_rn_finite M sf isFin_float64Two (by rw [two]; norm_num), sv, two]; rfl
  obtain ⟨qf, qv⟩ := lit_val M qbig
  refine ⟨dv ▸ qf, ?_, d0, ?_⟩
  · rw [dv, qv, half_exact M (M.rn_mem _) dlo]
  · have h := rn_add_err M (a := a.val) (b := -b.val) (isFloat64Unbounded_val ha)
      (isFloat64Unbounded_neg (isFloat64Unbounded_val hb))
    rwa [← sub_eq_add_neg, abs_of_pos pos] at h

/-- A double below 1 is at least `2^-53` below 1. -/
private lemma gap_below_one {t : ℝ} (ht : IsFloat64Unbounded t) (h : t < 1) : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 - t := by
  rcases lt_or_ge t (1 / 2) with c | c
  · have h1 : (2 : ℝ) ^ (-53 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by rw [zpow_neg_one, one_div]
    exact h1.trans (h2 ▸ by linarith only [c])
  obtain ⟨m, e⟩ := grid_of_half ht c h.le
  have p : (9007199254740992 : ℝ) * 2 ^ (-53 : ℤ) = 1 := by norm_num
  have q : (0 : ℝ) < 2 ^ (-53 : ℤ) := zpow_pos two_pos _
  have lt : (m : ℝ) < 9007199254740992 := by
    refine lt_of_mul_lt_mul_right (a := (2 : ℝ) ^ (-53 : ℤ)) ?_ q.le
    rw [p, ← e]; exact h
  have le : (m : ℝ) ≤ 9007199254740992 - 1 := by
    have : m < 9007199254740992 := by exact_mod_cast lt
    have : m ≤ 9007199254740992 - 1 := by omega
    exact_mod_cast this
  have := mul_le_mul_of_nonneg_right le q.le
  rw [← e, sub_mul, p, one_mul] at this
  linarith

private lemma huge_le_omega : (10 : ℝ) ^ 308 * (1001 / 1000) ≤ omegaMax := by
  have h1 : (10 : ℝ) ^ 28 ≤ 2 ^ 93 * (101 / 100) := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 11
  rw [← pow_mul, mul_pow, ← pow_mul] at h2
  have h3 : ((101 : ℝ) / 100) ^ 11 * (1001 / 1000) ≤ 3 / 2 := by norm_num
  have h4 : (10 : ℝ) ^ (28 * 11) * (1001 / 1000) ≤ 2 ^ (93 * 11) * (3 / 2) := by
    refine (mul_le_mul_of_nonneg_right h2 (by norm_num)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (pow_nonneg zero_le_two _)
  have h5 : (2 : ℝ) ^ (93 * 11) * (3 / 2) ≤ omegaMax := by
    have a : (2 : ℝ) ^ 971 ≤ 2 ^ 1022 := pow_le_pow_right₀ one_le_two (by norm_num)
    have b : (2 : ℝ) ^ 1023 = 2 ^ 1022 * 2 := pow_succ _ _
    have c : (2 : ℝ) ^ 1024 = 2 ^ 1023 * 2 := pow_succ _ _
    have d : (2 : ℝ) ^ (93 * 11) = 2 ^ 1022 * 2 := b
    have e : omegaMax = 2 ^ 1024 - 2 ^ 971 := by unfold omegaMax; rfl
    have p : (0 : ℝ) ≤ 2 ^ 1022 := pow_nonneg zero_le_two _
    have key : ∀ P Q : ℝ, Q ≤ P → 0 ≤ P → P * 2 * (3 / 2) ≤ P * 2 * 2 - Q := fun P Q h1 h2 => by
      linarith only [h1, h2]
    rw [e, d, c, b]
    exact key _ _ a p
  exact h4.trans h5

private lemma three_roundings {A B p s r : ℝ} (A0 : 0 ≤ A) (B0 : 0 < B) (hp : |p - A| ≤ u * A)
    (hs : |s - B| ≤ u * B) (hr : |r - p / s| ≤ u * (p / s)) : |r - A / B| ≤ 301 / 100 * u * (A / B) := by
  have hu0 := u_pos
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have uu : u * u ≤ u * (1 / 10 ^ 15) := mul_le_mul_of_nonneg_left hu hu0.le
  have u1 : (0 : ℝ) < 1 - u := one_sub_u_pos
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have s0 : 0 < s := lt_of_lt_of_le (mul_pos u1 B0) (by linarith)
  have pA : (1 - u) * A ≤ p := by linarith
  have pA' : p ≤ (1 + u) * A := by linarith
  have p0 : 0 ≤ p := le_trans (mul_nonneg u1.le A0) pA
  have R0 : 0 ≤ A / B := div_nonneg A0 B0.le
  have up : p / s ≤ (1 + u) / (1 - u) * (A / B) := by
    rw [div_mul_div_comm]
    exact div_le_div₀ (mul_nonneg (by linarith) A0) pA' (mul_pos u1 B0) (by linarith)
  have dn : (1 - u) / (1 + u) * (A / B) ≤ p / s := by
    rw [div_mul_div_comm]
    exact div_le_div₀ p0 pA s0 (by linarith)
  have u2 : 0 ≤ u * u := mul_nonneg hu0.le hu0.le
  have c1 : (1 + u) * ((1 + u) / (1 - u)) ≤ 1 + 301 / 100 * u := by
    rw [mul_div_assoc', div_le_iff₀ u1]; linarith
  have c2 : 1 - 301 / 100 * u ≤ (1 - u) * ((1 - u) / (1 + u)) := by
    have : (0 : ℝ) < 1 + u := by linarith
    rw [mul_div_assoc', le_div_iff₀ this]; linarith
  have h1 : r ≤ (1 + 301 / 100 * u) * (A / B) := by
    refine le_trans (show r ≤ (1 + u) * (p / s) by linarith) ?_
    refine le_trans (mul_le_mul_of_nonneg_left up (by linarith)) ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right c1 R0
  have h2 : (1 - 301 / 100 * u) * (A / B) ≤ r := by
    refine le_trans ?_ (show (1 - u) * (p / s) ≤ r by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left dn u1.le)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right c2 R0
  rw [abs_le]; constructor <;> linarith

theorem Mesh.__init__.contract : Mesh.__init__.Contract := by
  classical
  intro M L0 r_c beta nt nx t x a G
  have hu0 := u_pos
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have tm : StrictMono fun i => (t i).val := Fin.strictMono_iff_lt_succ.2 fun i => by
    have := a.t_wide i
    have p : (0 : ℝ) < 2 ^ (-1021 : ℤ) := zpow_pos two_pos _
    change (t i.castSucc).val < (t i.succ).val
    linarith
  have xm : StrictMono fun j => (x j).val := Fin.strictMono_iff_lt_succ.2 fun j => by
    have := a.x_wide j
    have p : (0 : ℝ) < 2 ^ (-1021 : ℤ) := zpow_pos two_pos _
    change (x j.castSucc).val < (x j.succ).val
    linarith
  have tr : ∀ i, 0 ≤ (t i).val ∧ (t i).val ≤ 1 := fun i =>
    ⟨a.t_first ▸ tm.monotone (Fin.zero_le i), a.t_last ▸ tm.monotone (Fin.le_last i)⟩
  have xr : ∀ j, 0 ≤ (x j).val ∧ (x j).val ≤ 1 := fun j =>
    ⟨a.x_first ▸ xm.monotone (Fin.zero_le j), a.x_last ▸ xm.monotone (Fin.le_last j)⟩
  have one : float64One.val = 1 := rfl
  have zero : float64Zero.val = 0 := rfl
  have tu : ∀ i, IsFloat64Unbounded (t i).val := fun i => isFloat64Unbounded_val (a.t_fin i)
  -- `s_knots`
  have S : ∀ i, (M.sub_rn float64One (t i)).IsFin ∧ (M.sub_rn float64One (t i)).val = M.rn (1 - (t i).val) ∧
      |M.rn (1 - (t i).val) - (1 - (t i).val)| ≤ u * (1 - (t i).val) := by
    intro i
    obtain ⟨t0, t1⟩ := tr i
    have big : |1 - (t i).val| ≤ omegaMax := by
      rw [abs_of_nonneg (by linarith)]; exact le_trans (by linarith) one_le_omegaMax
    have e : M.sub_rn float64One (t i) = lit M (1 - (t i).val) := by
      rw [sub_rn_finite M isFin_float64One (a.t_fin i)]; rfl
    obtain ⟨f, v⟩ := lit_val M big
    refine ⟨e ▸ f, e ▸ v, ?_⟩
    have h := rn_add_err M (a := 1) (b := -(t i).val) isFloat64Unbounded_one (isFloat64Unbounded_neg (tu i))
    rwa [← sub_eq_add_neg, abs_of_nonneg (show (0 : ℝ) ≤ 1 - (t i).val by linarith)] at h
  have Sx : ∀ i, 1 / 2 ≤ (t i).val → (M.sub_rn float64One (t i)).val = 1 - (t i).val := fun i h => by
    rw [(S i).2.1, rn_of_unbounded M (unb_one_sub (tu i) h (tr i).2)]
  -- the radii below the last knot
  have R : ∀ i, (t i).val < 1 → (G.r_knots i).IsFin ∧
      (G.r_knots i).val = M.rn (M.rn (L0.val * (t i).val) / M.rn (1 - (t i).val)) ∧
      |(G.r_knots i).val - L0.val * (t i).val / (1 - (t i).val)|
        ≤ 301 / 100 * u * (L0.val * (t i).val / (1 - (t i).val)) := by
    intro i hi
    obtain ⟨t0, t1⟩ := tr i
    obtain ⟨sf, sv, se⟩ := S i
    set A := L0.val * (t i).val with hA
    set B := 1 - (t i).val with hB
    have B0 : 0 < B := by linarith
    have A0 : 0 ≤ A := mul_nonneg a.L0_pos.le t0
    have Ahi : A ≤ 10 ^ 8 := le_trans (mul_le_of_le_one_right a.L0_pos.le t1) a.L0_le
    have s1 := (abs_le.1 se).1
    have slo : (2 : ℝ) ^ (-54 : ℤ) ≤ M.rn B := by
      refine le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (le_trans ?_ (gap_below_one (tu i) hi))
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have shi : M.rn B ≤ 1 := rn_le_of_le M isFloat64Unbounded_one (by linarith)
    have s0 : 0 < M.rn B := lt_of_lt_of_le (zpow_pos two_pos _) slo
    have Abig : |A| ≤ omegaMax := by
      rw [abs_of_nonneg A0]; exact le_trans Ahi (le_trans (by norm_num) (two_zpow_le_omegaMax (e := 100) (by norm_num)))
    obtain ⟨pf, pv⟩ := lit_val M Abig
    have mul : M.mul_rn L0 (t i) = lit M A := by rw [mul_rn_finite M a.L0_fin (a.t_fin i)]; rfl
    have perr : |M.rn A - A| ≤ u * A := by
      have h : A = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |A| := by
        rcases a.products i with z | n
        · left; rw [hA, z, mul_zero]
        · right; rwa [abs_of_nonneg A0]
      have := rn_rel_err M h
      rwa [abs_of_nonneg A0] at this
    have p0 : 0 ≤ M.rn A := rn_nonneg M A0
    have phi : M.rn A ≤ 2 ^ 27 := by
      refine rn_le_of_le M ?_ (le_trans Ahi (by norm_num))
      rw [← zpow_natCast (2 : ℝ) 27]; exact isFloat64Unbounded_zpow (by norm_num)
    have q0 : 0 ≤ M.rn A / M.rn B := div_nonneg p0 s0.le
    have qhi : M.rn A / M.rn B ≤ 2 ^ (81 : ℤ) := by
      rw [div_le_iff₀ s0]
      refine phi.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left slo (zpow_nonneg zero_le_two _)))
      rw [← zpow_add₀ two_ne_zero]; norm_num
    have qbig : |M.rn A / M.rn B| ≤ omegaMax := by
      rw [abs_of_nonneg q0]; exact qhi.trans (two_zpow_le_omegaMax (by norm_num))
    obtain ⟨rf, rv⟩ := lit_val M qbig
    have pos : Float64Val.lt float64Zero (M.sub_rn float64One (t i)) := by
      rw [lt_fin isFin_float64Zero sf, zero, sv]; exact s0
    have eq : G.r_knots i = lit M (M.rn A / M.rn B) := by
      change M.div_rn (M.mul_rn L0 (t i))
        (if Float64Val.lt float64Zero (M.sub_rn float64One (t i)) then M.sub_rn float64One (t i)
          else lit M (1 / 10 ^ 300)) = _
      rw [if_pos pos, mul, div_rn_finite M pf sf (by rw [sv]; exact s0.ne'), pv, sv]; rfl
    have rerr : |M.rn (M.rn A / M.rn B) - M.rn A / M.rn B| ≤ u * (M.rn A / M.rn B) := by
      have h : M.rn A / M.rn B = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |M.rn A / M.rn B| := by
        rcases a.products i with z | n
        · left; rw [hA, z, mul_zero, rn_zero, zero_div]
        · right
          rw [abs_of_nonneg q0]
          have p1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn A := le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) n
          exact p1.trans (le_div_self p0 s0 shi)
      have := rn_rel_err M h
      rwa [abs_of_nonneg q0] at this
    refine ⟨eq ▸ rf, eq ▸ rv, ?_⟩
    rw [eq, rv]
    exact three_roundings A0 B0 perr se rerr
  -- the last radius
  have L : (G.r_knots (Fin.last nt)).IsFin ∧ 10 ^ 299 * L0.val ≤ (G.r_knots (Fin.last nt)).val := by
    have tl := a.t_last
    obtain ⟨sf, sv, -⟩ := S (Fin.last nt)
    have s0 : (M.sub_rn float64One (t (Fin.last nt))).val = 0 := by rw [sv, tl, sub_self, rn_zero]
    have npos : ¬Float64Val.lt float64Zero (M.sub_rn float64One (t (Fin.last nt))) := by
      rw [lt_fin isFin_float64Zero sf, zero, s0]; exact lt_irrefl _
    have t300 : (10 : ℝ) ^ 300 ≤ 2 ^ 1022 := by
      have h := pow_le_pow_left₀ (by positivity) (show (10 : ℝ) ^ 3 ≤ 2 ^ 10 by norm_num) 100
      rw [← pow_mul, ← pow_mul] at h
      exact h.trans (pow_le_pow_right₀ one_le_two (by norm_num))
    have small : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 300 := by
      rw [zpow_neg, one_div]
      exact inv_anti₀ (pow_pos (by norm_num) _) t300
    have one300 : (1 : ℝ) / 10 ^ 300 ≤ 1 := by
      rw [div_le_one (pow_pos (by norm_num) _)]; exact one_le_pow₀ (by norm_num)
    have ebig : |(1 : ℝ) / 10 ^ 300| ≤ omegaMax := by
      rw [abs_of_nonneg (div_nonneg zero_le_one (pow_nonneg (by norm_num) _))]
      exact one300.trans one_le_omegaMax
    obtain ⟨ef, ev⟩ := lit_val M ebig
    have elo := rn_ge_of_normal M small
    have ehi := rn_le_of_normal M small
    set e := M.rn (1 / 10 ^ 300) with he
    have e0 : 0 < e := lt_of_lt_of_le (mul_pos one_sub_u_pos (by positivity)) elo
    have Lbig : |L0.val| ≤ omegaMax := abs_val_le_omegaMax a.L0_fin
    have L22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ L0.val := by
      rcases a.products (Fin.last nt) with z | n
      · rw [tl] at z; exact absurd z one_ne_zero
      · rwa [tl, mul_one] at n
    have mul : M.mul_rn L0 (t (Fin.last nt)) = lit M L0.val := by
      rw [mul_rn_finite M a.L0_fin (a.t_fin _), tl, mul_one]; rfl
    obtain ⟨pf, pv⟩ := lit_val M Lbig
    rw [rn_of_unbounded M (isFloat64Unbounded_val a.L0_fin)] at pv
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 10 ^ 299 := ⟨_, rfl⟩
    have S0 : 0 < S := hS ▸ pow_pos (by norm_num) _
    have S1 : 1 ≤ S := hS ▸ one_le_pow₀ (by norm_num)
    have p300 : (10 : ℝ) ^ 300 = S * 10 := by rw [hS]; exact pow_succ _ _
    have p308 : (10 : ℝ) ^ 308 = S * 10 ^ 9 := by rw [hS, ← pow_add]
    have p299 : (10 : ℝ) ^ 299 = S := hS.symm
    have es : (1 : ℝ) / 10 ^ 300 = 1 / (S * 10) := by rw [p300]
    rw [es] at elo ehi
    have S10 : 0 < S * 10 := mul_pos S0 (by norm_num)
    have qlo : S * 10 * L0.val / (1 + u) ≤ L0.val / e := by
      rw [div_le_div_iff₀ one_add_u_pos e0]
      have := mul_le_mul_of_nonneg_left ehi (show (0 : ℝ) ≤ S * 10 * L0.val from
        mul_nonneg S10.le a.L0_pos.le)
      refine this.trans (le_of_eq ?_)
      field_simp
    have qhi : L0.val / e ≤ S * 10 ^ 9 * (1001 / 1000) := by
      rw [div_le_iff₀ e0]
      refine a.L0_le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left elo
        (mul_nonneg (mul_nonneg S0.le (by norm_num)) (by norm_num))))
      have : S * 10 ^ 9 * (1001 / 1000) * ((1 - u) * (1 / (S * 10))) = 10 ^ 8 * (1001 / 1000 * (1 - u)) := by
        field_simp
      rw [this]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    have q0 : 0 ≤ L0.val / e := div_nonneg a.L0_pos.le e0.le
    have qbig : |L0.val / e| ≤ omegaMax := by
      rw [abs_of_nonneg q0]
      have := huge_le_omega
      rw [p308] at this
      exact qhi.trans this
    obtain ⟨rf, rv⟩ := lit_val M qbig
    have eq : G.r_knots (Fin.last nt) = lit M (L0.val / e) := by
      change M.div_rn (M.mul_rn L0 (t (Fin.last nt)))
        (if Float64Val.lt float64Zero (M.sub_rn float64One (t (Fin.last nt)))
          then M.sub_rn float64One (t (Fin.last nt)) else lit M (1 / 10 ^ 300)) = _
      rw [if_neg npos, mul, div_rn_finite M pf ef (by rw [ev]; exact e0.ne'), pv, ev]; rfl
    refine ⟨eq ▸ rf, ?_⟩
    rw [eq, rv, p299]
    have big : S * L0.val ≤ (1 - u) * (S * 10 * L0.val / (1 + u)) := by
      rw [mul_div_assoc', le_div_iff₀ one_add_u_pos]
      have h : 1 + u ≤ 10 * (1 - u) := by linarith
      have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ S * L0.val from mul_nonneg S0.le a.L0_pos.le)
      refine this.trans (le_of_eq ?_)
      ring
    have nrm : (2 : ℝ) ^ (-1022 : ℤ) ≤ L0.val / e := by
      refine L22.trans (le_div_self a.L0_pos.le e0 (ehi.trans ?_))
      have h : (1 + u) * (1 / (S * 10)) ≤ 2 * (1 / (S * 10)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg zero_le_one S10.le)
      refine h.trans ?_
      rw [mul_one_div, div_le_one S10]; linarith only [S1]
    exact big.trans ((mul_le_mul_of_nonneg_left qlo one_sub_u_pos.le).trans (rn_ge_of_normal M nrm))
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ⟨(R i hi).1, (R i hi).2.2⟩, L.1, L.2, ?_⟩
  · intro i
    obtain ⟨sf, sv, se⟩ := S i
    refine ⟨sf, sv, ?_, Sx i⟩
    change |(M.sub_rn float64One (t i)).val - (1 - (t i).val)| ≤ _
    rw [sv]; exact se
  · change (M.sub_rn float64One (t (Fin.last nt))).val = 0
    rw [(S _).2.1, a.t_last, sub_self, rn_zero]
  · intro i
    change (half_t_of M t i).IsFin ∧ 0 < (half_t_of M t i).val ∧
      |(half_t_of M t i).val - ((t i.succ).val - (t i.castSucc).val) / 2|
        ≤ u * (((t i.succ).val - (t i.castSucc).val) / 2) ∧
      (1 / 2 ≤ (t i.castSucc).val → (half_t_of M t i).val = ((t i.succ).val - (t i.castSucc).val) / 2)
    have wide := a.t_wide i
    have w0 : (0 : ℝ) < 2 ^ (-1021 : ℤ) := zpow_pos two_pos _
    obtain ⟨c0, c1⟩ := tr i.castSucc
    obtain ⟨d0, d1⟩ := tr i.succ
    have half : (lit M (1 / 2)).IsFin ∧ (lit M (1 / 2)).val = 1 / 2 := by
      have h := lit_val M (x := 1 / 2) (by
        rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax)
      exact ⟨h.1, h.2.trans (rn_of_isFloat64 M isFloat64_half)⟩
    have test : Float64Val.le (lit M (1 / 2)) (t i.castSucc) ↔ 1 / 2 ≤ (t i.castSucc).val := by
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin half.1
      obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin (a.t_fin i.castSucc)
      have hv := half.2
      rw [ey] at hv
      rw [ey, ez, ← show y = 1 / 2 from hv]
      exact Iff.rfl
    unfold half_t_of
    split_ifs with c
    · have c' := test.1 c
      have d' : 1 / 2 ≤ (t i.succ).val := by linarith
      have diff : (M.sub_rn float64One (t i.castSucc)).val - (M.sub_rn float64One (t i.succ)).val
          = (t i.succ).val - (t i.castSucc).val := by
        rw [Sx _ c', Sx _ d']; ring
      obtain ⟨f, v, p, -⟩ := half_facts M (S i.castSucc).1 (S i.succ).1 (by rw [diff]; exact wide)
        (by rw [diff]; linarith)
      have exact_diff : M.rn ((t i.succ).val - (t i.castSucc).val) = (t i.succ).val - (t i.castSucc).val := by
        refine rn_of_unbounded M ?_
        obtain ⟨m, hm⟩ := grid_of_half (tu i.castSucc) c' c1
        obtain ⟨n, hn⟩ := grid_of_half (tu i.succ) d' d1
        refine unb_of_grid (n - m) (by rw [hn, hm]; push_cast; ring) ?_
        rw [abs_of_nonneg (by linarith)]; linarith
      rw [diff] at v p
      rw [exact_diff] at v p
      refine ⟨f, by rw [v]; linarith, ?_, fun _ => v⟩
      rw [v, sub_self, abs_zero]
      exact mul_nonneg hu0.le (by linarith)
    · obtain ⟨f, v, p, err⟩ := half_facts M (a.t_fin i.succ) (a.t_fin i.castSucc) wide (by linarith)
      refine ⟨f, by rw [v]; linarith, ?_, fun h => absurd (test.2 h) c⟩
      rw [v, ← sub_div, abs_div, abs_two, mul_div_assoc']
      exact div_le_div_of_nonneg_right err zero_le_two
  · intro j
    change (half_diff M (x j.succ) (x j.castSucc)).IsFin ∧ 0 < (half_diff M (x j.succ) (x j.castSucc)).val ∧
      |(half_diff M (x j.succ) (x j.castSucc)).val - ((x j.succ).val - (x j.castSucc).val) / 2|
        ≤ u * (((x j.succ).val - (x j.castSucc).val) / 2)
    obtain ⟨c0, c1⟩ := xr j.castSucc
    obtain ⟨d0, d1⟩ := xr j.succ
    obtain ⟨f, v, p, err⟩ := half_facts M (a.x_fin j.succ) (a.x_fin j.castSucc) (a.x_wide j) (by linarith)
    refine ⟨f, by rw [v]; linarith, ?_⟩
    rw [v, ← sub_div, abs_div, abs_two, mul_div_assoc']
    exact div_le_div_of_nonneg_right err zero_le_two
  · refine Fin.monotone_iff_le_succ.2 fun i => ?_
    change (G.r_knots i.castSucc).val ≤ (G.r_knots i.succ).val
    have lt : (t i.castSucc).val < (t i.succ).val := tm i.castSucc_lt_succ
    obtain ⟨c0, c1⟩ := tr i.castSucc
    obtain ⟨d0, d1⟩ := tr i.succ
    have c1' : (t i.castSucc).val < 1 := lt_of_lt_of_le lt d1
    rcases d1.lt_or_eq with h | h
    · rw [(R _ c1').2.1, (R _ h).2.1]
      refine rn_mono M ?_
      have s0 : 0 < M.rn (1 - (t i.succ).val) := by
        have p : (0 : ℝ) < 2 ^ (-53 : ℤ) := zpow_pos two_pos _
        exact lt_of_lt_of_le p (le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (gap_below_one (tu _) h))
      exact div_le_div₀ (rn_nonneg M (mul_nonneg a.L0_pos.le d0))
        (rn_mono M (mul_le_mul_of_nonneg_left lt.le a.L0_pos.le)) s0 (rn_mono M (by linarith))
    · have last : i.succ = Fin.last nt := tm.injective (by change (t i.succ).val = (t (Fin.last nt)).val
                                                           rw [h, a.t_last])
      rw [last]
      refine le_trans ?_ L.2
      have err := (abs_le.1 (R _ c1').2.2).2
      have gap := gap_below_one (tu i.castSucc) c1'
      have B0 : 0 < 1 - (t i.castSucc).val := by linarith
      have q : L0.val * (t i.castSucc).val / (1 - (t i.castSucc).val) ≤ 2 ^ 53 * L0.val := by
        rw [div_le_iff₀ B0]
        have p : (2 : ℝ) ^ 53 * 2 ^ (-53 : ℤ) = 1 := by norm_num
        have h1 := mul_le_mul_of_nonneg_left gap (show (0 : ℝ) ≤ 2 ^ 53 * L0.val from
          mul_nonneg (by positivity) a.L0_pos.le)
        have e : (2 : ℝ) ^ 53 * L0.val * 2 ^ (-53 : ℤ) = L0.val := by
          rw [mul_right_comm, p, one_mul]
        rw [e] at h1
        exact (mul_le_of_le_one_right a.L0_pos.le c1).trans h1
      have q0 : 0 ≤ L0.val * (t i.castSucc).val / (1 - (t i.castSucc).val) :=
        div_nonneg (mul_nonneg a.L0_pos.le c0) B0.le
      have k : 301 / 100 * u * (L0.val * (t i.castSucc).val / (1 - (t i.castSucc).val))
          ≤ L0.val * (t i.castSucc).val / (1 - (t i.castSucc).val) :=
        mul_le_of_le_one_left q0 (by linarith)
      have big : 2 * (2 ^ 53 * L0.val) ≤ 10 ^ 299 * L0.val := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ a.L0_pos.le
        have h : (2 : ℝ) * 2 ^ 53 ≤ 10 ^ 20 := by norm_num
        exact h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have key : ∀ r X c w : ℝ, r - X ≤ c → c ≤ X → X ≤ w → 2 * w ≤ 10 ^ 299 * L0.val →
          r ≤ 10 ^ 299 * L0.val := fun r X c w h1 h2 h3 h4 => by
        generalize (10 : ℝ) ^ 299 * L0.val = Y at h4 ⊢
        linarith only [h1, h2, h3, h4]
      exact key _ _ _ _ err k q big

/-- The assumptions of `Mesh.__init__` can hold together: `L0 = 10` and one mesh cell. -/
theorem Mesh.__init__.exists_example (M : ArithModel) : ∃ (L0 : Float64Val) (t x : Fin 2 → Float64Val),
    MeshArgs L0 (nt := 1) (nx := 1) t x := by
  have ten : (lit M 10).IsFin ∧ (lit M 10).val = 10 := by
    simpa using holds.fields.lit_nat M (k := 10) (by norm_num)
  have small : (2 : ℝ) ^ (-1021 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have small2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 10 * 1 :=
    le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) (by norm_num)
  have o : float64One.val = 1 := rfl
  have z : float64Zero.val = 0 := rfl
  have width : ∀ w : ℝ, w ≤ 1 → ∀ i : Fin 1,
      w ≤ (![float64Zero, float64One] i.succ).val - (![float64Zero, float64One] i.castSucc).val := by
    intro w hw i
    fin_cases i
    change w ≤ (1 : ℝ) - 0
    rwa [sub_zero]
  refine ⟨lit M 10, ![float64Zero, float64One], ![float64Zero, float64One], ten.1, by rw [ten.2]; norm_num,
    by rw [ten.2]; norm_num, ?_, z, o, ?_, ?_, z, o, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [isFin_float64Zero, isFin_float64One]
  · exact width _ small
  · intro i; fin_cases i
    exacts [isFin_float64Zero, isFin_float64One]
  · exact width _ small
  · intro i; fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (by rw [ten.2]; exact small2)

end holds.enclosures

#print axioms holds.enclosures.Mesh.__init__.contract
#print axioms holds.enclosures.Mesh.__init__.exists_example
