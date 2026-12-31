import NSOrbit.Statements.Rnd5aV2
import NSOrbit.Proofs.Rnd200Main
import NSOrbit.Proofs.Rnd01Main

open scoped BigOperators Classical
open NSOrbit.Rnd3a NSOrbit.Rnd5a NSOrbit.Rnd5aA

namespace NSOrbit.Rnd400V2Main

private lemma u_pos : (0 : ℝ) < u := by
  unfold u; positivity

private lemma u_lt_one : u < 1 := by
  unfold u; norm_num

private lemma one_sub_u_pos : 0 < 1 - u := by
  linarith [u_lt_one]

private lemma one_sub_u_le_one : 1 - u ≤ 1 := by
  linarith [u_pos]

private lemma one_sub_u_pow_pos (k : ℕ) : 0 < (1 - u) ^ k :=
  pow_pos one_sub_u_pos k

private lemma one_sub_u_pow_le_one (k : ℕ) : (1 - u) ^ k ≤ 1 :=
  pow_le_one₀ one_sub_u_pos.le one_sub_u_le_one

private lemma hasCount_mono {j k : ℕ} {y y' : ℝ} (hjk : j ≤ k) (h : HasCount j y y') :
    HasCount k y y' := by
  rcases h with ⟨rho, hlo, hhi, hEq⟩
  have hpow : (1 - u) ^ k ≤ (1 - u) ^ j :=
    pow_le_pow_of_le_one one_sub_u_pos.le one_sub_u_le_one hjk
  have hinv : ((1 - u) ^ j)⁻¹ ≤ ((1 - u) ^ k)⁻¹ :=
    inv_anti₀ (one_sub_u_pow_pos k) hpow
  exact ⟨rho, le_trans hpow hlo, le_trans hhi hinv, hEq⟩

private lemma hasCount_trans {j k : ℕ} {y y' y'' : ℝ}
    (h1 : HasCount j y y') (h2 : HasCount k y' y'') :
    HasCount (j + k) y y'' := by
  rcases h1 with ⟨r1, h1lo, h1hi, h1eq⟩
  rcases h2 with ⟨r2, h2lo, h2hi, h2eq⟩
  have h1p : 0 < r1 := lt_of_lt_of_le (one_sub_u_pow_pos j) h1lo
  have h2p : 0 < r2 := lt_of_lt_of_le (one_sub_u_pow_pos k) h2lo
  refine ⟨r1 * r2, ?_, ?_, by rw [h2eq, h1eq]; ring⟩
  · rw [pow_add]
    exact mul_le_mul h1lo h2lo (one_sub_u_pow_pos k).le h1p.le
  · rw [pow_add, mul_inv]
    exact mul_le_mul h1hi h2hi h2p.le (inv_nonneg.mpr (one_sub_u_pow_pos j).le)

private lemma hasCount_nonneg {k : ℕ} {y y' : ℝ} (hy : 0 ≤ y) (h : HasCount k y y') : 0 ≤ y' := by
  rcases h with ⟨r, hlo, _, hEq⟩
  rw [hEq]
  exact mul_nonneg hy (le_trans (one_sub_u_pow_pos k).le hlo)

private lemma hasCount_sqrt {k : ℕ} {y y' : ℝ} (hy : 0 ≤ y) (h : HasCount k y y') :
    HasCount ((k + 1) / 2) (Real.sqrt y) (Real.sqrt y') := by
  rcases h with ⟨r, hlo, hhi, hEq⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (one_sub_u_pow_pos k) hlo
  refine ⟨Real.sqrt r, ?_, ?_, ?_⟩
  · have h1 : (1 - u) ^ (2 * ((k + 1) / 2)) ≤ (1 - u) ^ k :=
      pow_le_pow_of_le_one one_sub_u_pos.le one_sub_u_le_one (by omega)
    have h2 : ((1 - u) ^ ((k + 1) / 2)) ^ 2 ≤ r := by
      rw [← pow_mul, mul_comm]
      exact le_trans h1 hlo
    calc (1 - u) ^ ((k + 1) / 2)
        = Real.sqrt (((1 - u) ^ ((k + 1) / 2)) ^ 2) := (Real.sqrt_sq (one_sub_u_pow_pos _).le).symm
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt h2
  · have h1 : (1 - u) ^ (2 * ((k + 1) / 2)) ≤ (1 - u) ^ k :=
      pow_le_pow_of_le_one one_sub_u_pos.le one_sub_u_le_one (by omega)
    have h2 : ((1 - u) ^ k)⁻¹ ≤ ((1 - u) ^ (2 * ((k + 1) / 2)))⁻¹ :=
      inv_anti₀ (one_sub_u_pow_pos _) h1
    have h3 : r ≤ (((1 - u) ^ ((k + 1) / 2))⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul, mul_comm]
      exact le_trans hhi h2
    calc Real.sqrt r
        ≤ Real.sqrt ((((1 - u) ^ ((k + 1) / 2))⁻¹) ^ 2) := Real.sqrt_le_sqrt h3
      _ = ((1 - u) ^ ((k + 1) / 2))⁻¹ :=
          Real.sqrt_sq (inv_nonneg.mpr (one_sub_u_pow_pos _).le)
  · rw [hEq, Real.sqrt_mul hy]

private lemma hasCount_pow {j : ℕ} (p : ℕ) {y y' : ℝ} (h : HasCount j y y') :
    HasCount (p * j) (y ^ p) (y' ^ p) := by
  rcases h with ⟨r, hlo, hhi, hEq⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (one_sub_u_pow_pos j) hlo
  refine ⟨r ^ p, ?_, ?_, by rw [hEq, mul_pow]⟩
  · rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (one_sub_u_pow_pos j).le hlo p
  · rw [mul_comm, pow_mul, ← inv_pow]
    exact pow_le_pow_left₀ hr_pos.le hhi p

private lemma rn_abs_le_omegaMax (M : ArithModel) {x : ℝ} (hx : |x| ≤ omegaMax) :
    |M.rn x| ≤ omegaMax := by
  have h01 := rnd_01 M
  have ho : M.rn omegaMax = omegaMax :=
    h01.1.2.2.1 omegaMax RoundingBallsAux.isFloat64_omegaMax.1
  have hno : M.rn (-omegaMax) = -omegaMax := by
    rw [h01.1.2.1, ho]
  have h := abs_le.mp hx
  rw [abs_le]
  exact ⟨by rw [← hno]; exact h01.1.1 h.1, by rw [← ho]; exact h01.1.1 h.2⟩

private lemma roundRNVal_val (M : ArithModel) {x : ℝ} (hx : |x| ≤ omegaMax) :
    (roundRNVal M.rn M.rn_mem x).val = M.rn x := by
  unfold roundRNVal
  have habs := rn_abs_le_omegaMax M hx
  simp [habs, Float64Val.val]

private lemma hasCount_one_of_abs_le {y y' : ℝ} (hy : 0 ≤ y) (h : |y' - y| ≤ u * y) :
    HasCount 1 y y' := by
  by_cases hy0 : y = 0
  · subst hy0
    simp only [sub_zero, mul_zero] at h
    have hy'0 : y' = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    exact ⟨1, by simpa using one_sub_u_le_one,
      by simpa using (one_le_inv₀ one_sub_u_pos).mpr one_sub_u_le_one, by simp [hy'0]⟩
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have hbounds := abs_le.mp h
    refine ⟨y' / y, ?_, ?_, by field_simp⟩
    · rw [pow_one, le_div_iff₀ hypos]
      linarith
    · rw [pow_one, div_le_iff₀ hypos]
      have hmul_le : (1 + u) * (1 - u) ≤ 1 := by nlinarith [sq_nonneg u]
      have h1u : 1 + u ≤ (1 - u)⁻¹ := by
        calc 1 + u = ((1 + u) * (1 - u)) * (1 - u)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ one_sub_u_pos.ne', mul_one]
          _ ≤ 1 * (1 - u)⁻¹ := mul_le_mul_of_nonneg_right hmul_le (inv_nonneg.mpr one_sub_u_pos.le)
          _ = (1 - u)⁻¹ := one_mul _
      have htop : y' ≤ (1 + u) * y := by linarith
      exact le_trans htop (mul_le_mul_of_nonneg_right h1u hy)

private lemma hasCount_add {j k : ℕ} {y z y' z' : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hcy : HasCount j y y') (hcz : HasCount k z z') :
    HasCount (max j k) (y + z) (y' + z') := by
  exact rnd_200.2.2.1 j k y z y' z' hy hz hcy hcz

end NSOrbit.Rnd400V2Main

namespace NSOrbit

theorem rnd_400_v2 : RND_400_V2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro M j k X Y X' Y' hX hY hXfin hYfin hXc hYc
    refine ⟨?_, ?_⟩
    · intro hrange
      have hmul : (M.mul_rn X' Y').val = M.rn (X'.val * Y'.val) := by
        cases X' with
        | finite x hx =>
          cases Y' with
          | finite y hy =>
            simp only [Float64Val.val] at hrange ⊢
            rw [M.mul_rn_eq, ieeeMul]
            exact Rnd400V2Main.roundRNVal_val M hrange.2
          | posInf => cases hYfin
          | negInf => cases hYfin
          | nan => cases hYfin
        | posInf => cases hXfin
        | negInf => cases hXfin
        | nan => cases hXfin
      rw [hmul]
      have hprod := (rnd_200.2.1 j k X Y X'.val Y'.val hX hY hXc hYc).1
      exact rnd_200.1 M (j + k) (X * Y) (X'.val * Y'.val) (mul_nonneg hX hY) hprod
        hrange.1 hrange.2
    · intro hYpos hrange
      have hdiv : (M.div_rn X' Y').val = M.rn (X'.val / Y'.val) := by
        cases X' with
        | finite x hx =>
          cases Y' with
          | finite y hy =>
            have hy_pos : 0 < y := by
              rcases hYc with ⟨r, hrlo, _, hreq⟩
              simp only [Float64Val.val] at hreq
              rw [hreq]
              exact mul_pos hYpos (lt_of_lt_of_le (Rnd400V2Main.one_sub_u_pow_pos k) hrlo)
            simp only [Float64Val.val] at hrange ⊢
            rw [M.div_rn_fin x hx y hy hy_pos.ne']
            exact Rnd400V2Main.roundRNVal_val M hrange.2
          | posInf => cases hYfin
          | negInf => cases hYfin
          | nan => cases hYfin
        | posInf => cases hXfin
        | negInf => cases hXfin
        | nan => cases hXfin
      rw [hdiv]
      have hquot := (rnd_200.2.1 j k X Y X'.val Y'.val hX hY hXc hYc).2 hYpos
      exact rnd_200.1 M (j + k) (X / Y) (X'.val / Y'.val) (div_nonneg hX hY) hquot
        hrange.1 hrange.2
  ·
    intro M j k X Y X' Y' hX hY hXfin hYfin hXc hYc homega
    have hadd : (M.add_rn X' Y').val = M.rn (X'.val + Y'.val) := by
      cases X' with
      | finite x hx =>
        cases Y' with
        | finite y hy =>
          simp only [Float64Val.val] at homega ⊢
          rw [M.add_rn_eq, ieeeAdd]
          exact Rnd400V2Main.roundRNVal_val M homega
        | posInf => cases hYfin
        | negInf => cases hYfin
        | nan => cases hYfin
      | posInf => cases hXfin
      | negInf => cases hXfin
      | nan => cases hXfin
    rw [hadd]
    have hsum := rnd_200.2.2.1 j k X Y X'.val Y'.val hX hY hXc hYc
    have hsum_nn : 0 ≤ X'.val + Y'.val :=
      add_nonneg (Rnd400V2Main.hasCount_nonneg hX hXc) (Rnd400V2Main.hasCount_nonneg hY hYc)
    have h01 := rnd_01 M
    have hround : |M.rn (X'.val + Y'.val) - (X'.val + Y'.val)| ≤ u * (X'.val + Y'.val) := by
      cases X' with
      | finite x hx =>
        cases Y' with
        | finite y hy =>
          simp only [Float64Val.val] at hsum_nn ⊢
          by_cases hsmall : |x + y| ≤ (2 : ℝ) ^ (-1021 : ℤ)
          · have hd := (h01.2.2.2.2 x y hx.1 hy.1).2.2.2.2 hsmall
            have heq : M.rn (x + y) = x + y := by linarith
            rw [heq, sub_self, abs_zero]
            exact mul_nonneg Rnd400V2Main.u_pos.le hsum_nn
          · push Not at hsmall
            have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x + y| := by
              have hhalf : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1021 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by norm_num)
              linarith
            have herr := (h01.2.2.2.1 (x + y)).1 (Or.inl hge)
            rwa [abs_of_nonneg hsum_nn] at herr
        | posInf => cases hYfin
        | negInf => cases hYfin
        | nan => cases hYfin
      | posInf => cases hXfin
      | negInf => cases hXfin
      | nan => cases hXfin
    have hone := Rnd400V2Main.hasCount_one_of_abs_le hsum_nn hround
    exact Rnd400V2Main.hasCount_trans hsum hone
  ·
    exact rnd_200.2.2.2.1
  ·
    intro M k X X' hX hXfin hXc
    refine ⟨?_, ?_⟩
    · intro hrange
      have hsq : (M.sqrt_rn X').val = M.rn (Real.sqrt X'.val) := by
        cases X' with
        | finite x hx =>
          have hx_nn : 0 ≤ x := Rnd400V2Main.hasCount_nonneg hX hXc
          simp only [Float64Val.val] at hrange ⊢
          simp only [M.sqrt_rn_eq, if_pos hx_nn]
          exact Rnd400V2Main.roundRNVal_val M hrange.2
        | posInf => cases hXfin
        | negInf => cases hXfin
        | nan => cases hXfin
      rw [hsq]
      have hs := Rnd400V2Main.hasCount_sqrt hX hXc
      exact rnd_200.1 M ((k + 1) / 2) (Real.sqrt X) (Real.sqrt X'.val) (Real.sqrt_nonneg X) hs
        hrange.1 hrange.2
    · intro hrange
      have hmul : (M.mul_rn X' X').val = M.rn (X'.val * X'.val) := by
        cases X' with
        | finite x hx =>
          simp only [Float64Val.val] at hrange ⊢
          rw [M.mul_rn_eq, ieeeMul]
          exact Rnd400V2Main.roundRNVal_val M hrange.2
        | posInf => cases hXfin
        | negInf => cases hXfin
        | nan => cases hXfin
      rw [hmul]
      have hprod := (rnd_200.2.1 k k X X X'.val X'.val hX hX hXc hXc).1
      rw [show k + k = 2 * k by omega] at hprod
      exact rnd_200.1 M (2 * k) (X * X) (X'.val * X'.val) (mul_nonneg hX hX) hprod
        hrange.1 hrange.2
  ·
    intro M L site j k X Y X' Y' hL hX hY _hXfin _hYfin hXc hYc
    have hX'_nn : 0 ≤ X'.val := Rnd400V2Main.hasCount_nonneg hX hXc
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have h1 := Rnd400V2Main.hasCount_pow p hXc
      have h2 := hL.powInt_count site X'.val p hX'_nn hp
      exact Rnd400V2Main.hasCount_trans h1 h2
    · have h1 := Rnd400V2Main.hasCount_sqrt hX hXc
      have h2 := hL.powHalf_count site X'.val hX'_nn
      exact Rnd400V2Main.hasCount_trans h1 h2
    · have hX2 : HasCount (2 * j) (X ^ 2) (X'.val ^ 2) := Rnd400V2Main.hasCount_pow 2 hXc
      have hY2 : HasCount (2 * k) (Y ^ 2) (Y'.val ^ 2) := Rnd400V2Main.hasCount_pow 2 hYc
      have hsum := Rnd400V2Main.hasCount_add (sq_nonneg X) (sq_nonneg Y) hX2 hY2
      have hsum' : HasCount (2 * max j k) (X ^ 2 + Y ^ 2) (X'.val ^ 2 + Y'.val ^ 2) :=
        Rnd400V2Main.hasCount_mono (by omega) hsum
      have hrt := Rnd400V2Main.hasCount_sqrt (add_nonneg (sq_nonneg X) (sq_nonneg Y)) hsum'
      have hrt' : HasCount (max j k) (Real.sqrt (X ^ 2 + Y ^ 2))
          (Real.sqrt (X'.val ^ 2 + Y'.val ^ 2)) :=
        Rnd400V2Main.hasCount_mono (by omega) hrt
      have hlib := hL.hypot_count site X'.val Y'.val
      exact Rnd400V2Main.hasCount_trans hrt' hlib
  ·
    intro n hn
    have h2 : 2 * (n : ℝ) * u ≤ 1 := by linarith
    have hres := rnd_200.2.2.2.2.1 n ((1 - u) ^ n) h2 le_rfl (by
      calc (1 - u) ^ n ≤ 1 := Rnd400V2Main.one_sub_u_pow_le_one n
        _ ≤ ((1 - u) ^ n)⁻¹ := (one_le_inv₀ (Rnd400V2Main.one_sub_u_pow_pos n)).mpr
            (Rnd400V2Main.one_sub_u_pow_le_one n))
    refine ⟨hres.1, ?_⟩
    exact (rnd_200.2.2.2.2.1 n (((1 - u) ^ n)⁻¹) h2 (by
      calc (1 - u) ^ n ≤ 1 := Rnd400V2Main.one_sub_u_pow_le_one n
        _ ≤ ((1 - u) ^ n)⁻¹ := (one_le_inv₀ (Rnd400V2Main.one_sub_u_pow_pos n)).mpr
            (Rnd400V2Main.one_sub_u_pow_le_one n)) le_rfl).2

end NSOrbit
