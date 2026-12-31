import NSOrbit.Statements.Rnd4cA
import NSOrbit.Proofs.Rnd01Main

open scoped BigOperators Classical
open NSOrbit.Rnd4a (leF ltF)
open NSOrbit.Rnd4c
open NSOrbit.OutsideFactsV3 (csqrtExact)

namespace NSOrbit.Rnd361Main

private lemma exists_finite_of_isFin {x : Float64Val} (hx : x.IsFin) :
    ∃ v hv, x = .finite v hv := by
  cases x with
  | finite v hv => exact ⟨v, hv, rfl⟩
  | posInf => exact False.elim hx
  | negInf => exact False.elim hx
  | nan => exact False.elim hx

private lemma isFloat64_zero : IsFloat64 0 := RoundingBallsAux.isFloat64_zero
private lemma isFloat64_one : IsFloat64 1 := RoundingBallsAux.isFloat64_one
private lemma isFloat64_two : IsFloat64 2 := RoundingBallsAux.isFloat64_two

private lemma isFloat64_pow2_neg1000 : IsFloat64 ((2 : ℝ) ^ (-1000 : ℤ)) :=
  RoundingBallsAux.isFloat64_zpow (-1000) (by norm_num) (by norm_num)

private lemma isFloat64_neg_of_isFloat64 {x : ℝ} (hx : IsFloat64 x) : IsFloat64 (-x) := by
  obtain ⟨⟨m, e, hm, he, hval⟩, hb⟩ := hx
  exact ⟨⟨-m, e, by simpa using hm, he, by rw [hval]; push_cast; ring⟩, by simpa using hb⟩

private lemma u_eq : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
private lemma u_pos : (0 : ℝ) < u := by rw [u_eq]; positivity
private lemma u_lt : u < (1 : ℝ) / 10 ^ 15 := by rw [u_eq]; norm_num
private lemma u_lt_2 : u < (2 : ℝ) / 10 ^ 16 := by rw [u_eq]; norm_num
private lemma etaMin_eq : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := rfl
private lemma etaMin_pos : (0 : ℝ) < etaMin := by rw [etaMin_eq]; positivity

private lemma zpow_mul_two_pow (a : ℤ) (b : ℕ) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ (a + b) := by
  rw [← zpow_natCast (2 : ℝ) b, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma pow2_neg1000_le_omegaMax : (2 : ℝ) ^ (-1000 : ℤ) ≤ omegaMax := by
  unfold omegaMax
  have h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (971 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    have : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (972 : ℤ) := by
      rw [← two_mul, show (972 : ℤ) = 1 + 971 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact le_sub_iff_add_le.mpr ((add_le_add_left h1 _).trans h2)

private lemma pow2_990_le_omegaMax : (2 : ℝ) ^ (990 : ℤ) ≤ omegaMax := by
  unfold omegaMax
  have h1 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (990 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (990 : ℤ) + (2 : ℝ) ^ (990 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    have : (2 : ℝ) ^ (990 : ℤ) + (2 : ℝ) ^ (990 : ℤ) = (2 : ℝ) ^ (991 : ℤ) := by
      rw [← two_mul, show (991 : ℤ) = 1 + 990 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact le_sub_iff_add_le.mpr ((add_le_add_right h1 _).trans h2)

private lemma pow2_neg980_le_floor : (2 : ℝ) ^ (-980 : ℤ) ≤ (1 / 100 : ℝ) * (1 / 10 ^ 140) := by
  have h1 : (100 : ℝ) * (10 : ℝ) ^ 140 ≤ (2 : ℝ) ^ (980 : ℕ) := by
    have h10 : (10 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
    have h100 : (100 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
    calc (100 : ℝ) * (10 : ℝ) ^ 140 ≤ (2 : ℝ) ^ 7 * ((2 : ℝ) ^ 4) ^ 140 :=
          mul_le_mul h100 (pow_le_pow_left₀ (by norm_num) h10 140) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ 567 := by rw [← pow_mul, ← pow_add]
      _ ≤ (2 : ℝ) ^ 980 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [show (1 / 100 : ℝ) * (1 / 10 ^ 140) = ((100 : ℝ) * (10 : ℝ) ^ 140)⁻¹ by ring]
  exact inv_anti₀ (by positivity) h1

private lemma etaMin_le_pow2_neg999 : etaMin ≤ (2 : ℝ) ^ (-999 : ℤ) := by
  rw [etaMin_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private lemma etaMin_le_floor_tiny : etaMin ≤ (1 / 1000 : ℝ) * (1 / 10 ^ 140) := by
  have h1 : etaMin ≤ (2 : ℝ) ^ (-990 : ℤ) := by
    rw [etaMin_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (-990 : ℤ) ≤ (1 / 10 : ℝ) * (2 : ℝ) ^ (-980 : ℤ) := by
    rw [show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num]
    have : (10 : ℝ) * (2 : ℝ) ^ (-990 : ℤ) ≤ (2 : ℝ) ^ (-980 : ℤ) := by
      have h10 : (10 : ℝ) ≤ (2 : ℝ) ^ (10 : ℤ) := by norm_num
      calc (10 : ℝ) * (2 : ℝ) ^ (-990 : ℤ)
          ≤ (2 : ℝ) ^ (10 : ℤ) * (2 : ℝ) ^ (-990 : ℤ) := mul_le_mul_of_nonneg_right h10 (by positivity)
        _ = (2 : ℝ) ^ (-980 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    linarith
  linarith [pow2_neg980_le_floor, h1, h2]

private lemma pow2_neg1022_le_pow2_neg1000 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1000 : ℤ) :=
  zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private lemma rn_abs_sub_le (M : ArithModel) (x : ℝ) :
    |M.rn x - x| ≤ u * |x| + etaMin / 2 := by
  have hmax := ((rnd_01 M).2.2.2.1 x).2
  exact hmax.trans (max_le (le_add_of_nonneg_right (by linarith [etaMin_pos]))
    (le_add_of_nonneg_left (mul_nonneg u_pos.le (abs_nonneg x))))

private lemma rn_abs_sub_le_of_ge (M : ArithModel) {x : ℝ} (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|) :
    |M.rn x - x| ≤ u * |x| :=
  ((rnd_01 M).2.2.2.1 x).1 (Or.inl hx)

private lemma rn_abs_sub_le_of_half_ge (M : ArithModel) {x : ℝ}
    (hx : (1 / 2 : ℝ) * (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|) :
    |M.rn x - x| ≤ 2 * u * |x| := by
  have hmax := ((rnd_01 M).2.2.2.1 x).2
  have heq : etaMin / 2 = 2 * u * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-1022 : ℤ)) := by
    rw [u_eq, etaMin_eq]
    rw [show 2 * (2 : ℝ) ^ (-53 : ℤ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-1022 : ℤ)) =
      (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (-1022 : ℤ) by ring]
    rw [show (2 : ℝ) ^ (-1074 : ℤ) / 2 = (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) by ring]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
  have h1 : etaMin / 2 ≤ 2 * u * |x| := by rw [heq]; exact mul_le_mul_of_nonneg_left hx (by linarith [u_pos])
  exact hmax.trans (max_le (by nlinarith [u_pos, abs_nonneg x]) h1)

private lemma rn_abs_sub_le_two_u_rn (M : ArithModel) (x : ℝ) :
    |M.rn x - x| ≤ 2 * u * |M.rn x| + etaMin := by
  by_cases hbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|
  · have h1 := rn_abs_sub_le_of_ge M hbig
    have h2 : (1 - u) * |x| ≤ |M.rn x| := by
      have : |x| - |M.rn x| ≤ |M.rn x - x| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      nlinarith [h1]
    have h3 : u * |x| ≤ 2 * u * |M.rn x| := by
      have hu_half : u ≤ 1 / 2 := by linarith [u_lt]
      have h12 : (1 / 2 : ℝ) * |x| ≤ |M.rn x| := by nlinarith [h2, hu_half, abs_nonneg x]
      nlinarith [h12, u_pos]
    linarith [etaMin_pos]
  · push Not at hbig
    have hc := (rnd_01 M).2.2.1 (-1022) x le_rfl
      (hbig.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have heq : u * (2 : ℝ) ^ (-1022 : ℤ) = etaMin / 2 := by
      rw [u_eq, etaMin_eq, show (2 : ℝ) ^ (-1074 : ℤ) / 2 = (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) by ring]
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    linarith [mul_nonneg u_pos.le (abs_nonneg (M.rn x)), etaMin_pos]

private lemma rn_add_abs_sub_le_rn (M : ArithModel) (a b : Float64Val)
    (ha : a.IsFin) (hb : b.IsFin) :
    |M.rn (a.val + b.val) - (a.val + b.val)| ≤ u * |M.rn (a.val + b.val)| := by
  obtain ⟨av, hav, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨bv, hbv, rfl⟩ := exists_finite_of_isFin hb
  have h := (rnd_01 M).2.2.2.2 av bv hav.1 hbv.1
  rw [abs_sub_comm]; exact h.2.2.2.1

private lemma rn_nonneg {M : ArithModel} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.rn x := by
  calc (0 : ℝ) = M.rn 0 := ((rnd_01 M).1.2.2.1 0 isFloat64_zero.1).symm
    _ ≤ M.rn x := (rnd_01 M).1.1 hx

private lemma toFloat_isFin_of_abs_le {M : ArithModel} {x b : ℝ}
    (hb : IsFloat64 b) (hx : |x| ≤ b) :
    ∃ y hy, toFloat M x = .finite y hy ∧ y = M.rn x ∧ |y| ≤ b := by
  have hmono := (rnd_01 M).1.1
  have hrn_id := (rnd_01 M).1.2.2.1
  have hhi : M.rn x ≤ b := (hmono (le_of_abs_le hx)).trans_eq (hrn_id b hb.1)
  have hlo : -b ≤ M.rn x :=
    (hrn_id (-b) (isFloat64_neg_of_isFloat64 hb).1).symm.trans_le (hmono (neg_le_of_abs_le hx))
  have habs : |M.rn x| ≤ b := abs_le.mpr ⟨hlo, hhi⟩
  have hfin : |M.rn x| ≤ omegaMax := habs.trans ((le_abs_self b).trans hb.2)
  exact ⟨M.rn x, ⟨M.rn_mem x, hfin⟩, by simp [toFloat, roundRNVal, hfin], rfl, habs⟩

private lemma toFloat_val_of_abs_le_omega {M : ArithModel} {x : ℝ} (hx : |x| ≤ omegaMax) :
    (toFloat M x).IsFin ∧ (toFloat M x).val = M.rn x := by
  obtain ⟨y, hy, heq, hyrn, _⟩ :=
    toFloat_isFin_of_abs_le (M := M) RoundingBallsAux.isFloat64_omegaMax hx
  rw [heq]; exact ⟨trivial, hyrn⟩

private lemma toFloat_fin_val {M : ArithModel} {x : ℝ} (hf : (toFloat M x).IsFin) :
    (toFloat M x).val = M.rn x := by
  unfold toFloat roundRNVal at hf ⊢
  by_cases h : |M.rn x| ≤ omegaMax
  · simp [h, Float64Val.val]
  · simp only [h, ↓reduceDIte] at hf ⊢
    by_cases hx : 0 < x <;> simp [hx, Float64Val.IsFin] at hf

private lemma rn_add_fin {M : ArithModel} {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : a.IsFin ∧ b.IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  rw [M.add_rn_eq] at h ⊢
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv => exact ⟨trivial, trivial, toFloat_fin_val h⟩
    | posInf => exact False.elim h
    | negInf => exact False.elim h
    | nan => exact False.elim h
  | posInf => cases b <;> exact False.elim h
  | negInf => cases b <;> exact False.elim h
  | nan => cases b <;> exact False.elim h

private lemma rn_sub_fin {M : ArithModel} {a b : Float64Val}
    (h : (M.sub_rn a b).IsFin) : a.IsFin ∧ b.IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  rw [M.sub_rn_eq] at h ⊢
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      refine ⟨trivial, trivial, ?_⟩
      simpa [sub_eq_add_neg, Float64Val.neg, Float64Val.val, ieeeAdd, toFloat] using
        toFloat_fin_val (M := M) (x := av + -bv) h
    | posInf => exact False.elim h
    | negInf => exact False.elim h
    | nan => exact False.elim h
  | posInf => cases b <;> exact False.elim h
  | negInf => cases b <;> exact False.elim h
  | nan => cases b <;> exact False.elim h

private lemma rn_mul_fin {M : ArithModel} {a b : Float64Val}
    (h : (M.mul_rn a b).IsFin) : a.IsFin ∧ b.IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  rw [M.mul_rn_eq] at h ⊢
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv => exact ⟨trivial, trivial, toFloat_fin_val h⟩
    | posInf => simp only [ieeeMul] at h; split_ifs at h <;> exact False.elim h
    | negInf => simp only [ieeeMul] at h; split_ifs at h <;> exact False.elim h
    | nan => exact False.elim h
  | posInf =>
    cases b with
    | finite bv hbv => simp only [ieeeMul] at h; split_ifs at h <;> exact False.elim h
    | posInf => exact False.elim h
    | negInf => exact False.elim h
    | nan => exact False.elim h
  | negInf =>
    cases b with
    | finite bv hbv => simp only [ieeeMul] at h; split_ifs at h <;> exact False.elim h
    | posInf => exact False.elim h
    | negInf => exact False.elim h
    | nan => exact False.elim h
  | nan => cases b <;> exact False.elim h

private lemma rn_div_fin {M : ArithModel} {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0) (h : (M.div_rn a b).IsFin) :
    (M.div_rn a b).val = M.rn (a.val / b.val) := by
  obtain ⟨av, hav, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨bv, hbv, rfl⟩ := exists_finite_of_isFin hb
  rw [M.div_rn_fin av hav bv hbv hb0] at h ⊢
  exact toFloat_fin_val h

private lemma rn_sqrt_fin {M : ArithModel} {a : Float64Val}
    (ha : a.IsFin) (ha0 : 0 ≤ a.val) (h : (M.sqrt_rn a).IsFin) :
    (M.sqrt_rn a).val = M.rn (Real.sqrt a.val) := by
  obtain ⟨av, hav, rfl⟩ := exists_finite_of_isFin ha
  dsimp only [Float64Val.val] at ha0 ⊢
  rw [M.sqrt_rn_eq] at h ⊢
  dsimp only at h ⊢
  rw [if_pos ha0] at h ⊢
  exact toFloat_fin_val h

private lemma add_rn_posInf_fin (M : ArithModel) {a : Float64Val} (ha : a.IsFin) :
    M.add_rn .posInf a = .posInf := by
  obtain ⟨av, hav, rfl⟩ := exists_finite_of_isFin ha
  rw [M.add_rn_eq]; rfl

private lemma mul_rn_posInf_pos_fin (M : ArithModel) {a : Float64Val} (ha : a.IsFin) (hpos : 0 < a.val) :
    M.mul_rn .posInf a = .posInf := by
  obtain ⟨av, hav, rfl⟩ := exists_finite_of_isFin ha
  dsimp only [Float64Val.val] at hpos
  rw [M.mul_rn_eq]; simp [ieeeMul, ne_of_gt hpos, hpos]

private lemma toFloat_pos_const (M : ArithModel) {c : ℝ}
    (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ c) (hhi : c ≤ omegaMax) :
    (toFloat M c).IsFin ∧ (1 - u) * c ≤ (toFloat M c).val ∧ (toFloat M c).val ≤ (1 + u) * c := by
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨hf, hv⟩ := toFloat_val_of_abs_le_omega (M := M) (by rw [abs_of_pos hc_pos]; exact hhi)
  have herr := rn_abs_sub_le_of_ge M (x := c) (by rw [abs_of_pos hc_pos]; exact hlo)
  rw [abs_of_pos hc_pos, abs_le] at herr
  exact ⟨hf, by rw [hv]; linarith, by rw [hv]; linarith⟩

private lemma le_pow2_990_of_le_one {x : ℝ} (hx : x ≤ 1) : x ≤ (2 : ℝ) ^ (990 : ℤ) :=
  hx.trans (by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 990)
    simpa using this)

private lemma toFloat_one_add_tight (M : ArithModel) {c : ℝ}
    (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ c) (hhi : c ≤ 1 / 10 ^ 8) :
    (M.add_rn float64One (toFloat M c)).IsFin ∧
    (1 - u) * (1 + (1 - u) * c) ≤ (M.add_rn float64One (toFloat M c)).val ∧
    (M.add_rn float64One (toFloat M c)).val ≤ (1 + u) * (1 + (1 + u) * c) := by
  have hc_omega : c ≤ omegaMax :=
    (le_pow2_990_of_le_one (hhi.trans (by norm_num))).trans pow2_990_le_omegaMax
  obtain ⟨hcf, hclo, hchi⟩ := toFloat_pos_const M hlo hc_omega
  obtain ⟨cv, hcv, hceq⟩ := exists_finite_of_isFin hcf
  rw [hceq] at hclo hchi; dsimp only [Float64Val.val] at hclo hchi
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hlo
  have hsum_lo : 1 ≤ 1 + cv := by nlinarith [u_lt, hc_pos]
  have hsum_hi : 1 + cv ≤ 2 := by nlinarith [u_lt, hhi]
  obtain ⟨yv, hyv, heq, hyrn, _⟩ :=
    toFloat_isFin_of_abs_le (M := M) (x := 1 + cv) isFloat64_two (by rw [abs_of_pos (by linarith)]; exact hsum_hi)
  have hval_eq : M.add_rn float64One (toFloat M c) = .finite yv hyv := by
    rw [hceq, M.add_rn_eq]; exact heq
  rw [hval_eq]
  have herr := rn_abs_sub_le_of_ge M (x := 1 + cv) (by
    rw [abs_of_pos (by linarith)]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ 0)).trans (by simpa using hsum_lo))
  rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + cv), abs_le] at herr
  refine ⟨trivial, ?_, ?_⟩ <;> dsimp only [Float64Val.val] <;> rw [hyrn]
  · calc (1 - u) * (1 + (1 - u) * c) ≤ (1 - u) * (1 + cv) :=
          mul_le_mul_of_nonneg_left (by linarith [hclo]) (by linarith [u_lt])
      _ ≤ M.rn (1 + cv) := by linarith [herr.1]
  · calc M.rn (1 + cv) ≤ (1 + u) * (1 + cv) := by linarith [herr.2]
      _ ≤ (1 + u) * (1 + (1 + u) * c) :=
          mul_le_mul_of_nonneg_left (by linarith [hchi]) (by linarith [u_pos])

private lemma toFloat_one_sub_tight (M : ArithModel) {c : ℝ}
    (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ c) (hhi : c ≤ 1 / 10 ^ 8) :
    (M.sub_rn float64One (toFloat M c)).IsFin ∧
    (1 - u) * (1 - (1 + u) * c) ≤ (M.sub_rn float64One (toFloat M c)).val ∧
    (M.sub_rn float64One (toFloat M c)).val ≤ (1 + u) * (1 - (1 - u) * c) := by
  have hc_omega : c ≤ omegaMax :=
    (le_pow2_990_of_le_one (hhi.trans (by norm_num))).trans pow2_990_le_omegaMax
  obtain ⟨hcf, hclo, hchi⟩ := toFloat_pos_const M hlo hc_omega
  obtain ⟨cv, hcv, hceq⟩ := exists_finite_of_isFin hcf
  rw [hceq] at hclo hchi; dsimp only [Float64Val.val] at hclo hchi
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hlo
  have hsum_lo : (1 / 2 : ℝ) ≤ 1 - cv := by nlinarith [u_lt, hhi]
  have hsum_hi : 1 - cv ≤ 1 := by nlinarith [u_lt, hc_pos]
  obtain ⟨yv, hyv, heq, hyrn, _⟩ :=
    toFloat_isFin_of_abs_le (M := M) (x := 1 - cv) isFloat64_one (by rw [abs_of_pos (by linarith)]; exact hsum_hi)
  have hval_eq : M.sub_rn float64One (toFloat M c) = .finite yv hyv := by
    rw [hceq, M.sub_rn_eq]
    change roundRNVal M.rn M.rn_mem (1 + -cv) = .finite yv hyv
    rw [← sub_eq_add_neg]; exact heq
  rw [hval_eq]
  have herr := rn_abs_sub_le_of_ge M (x := 1 - cv) (by
    rw [abs_of_pos (by linarith)]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -1)).trans (by norm_num; linarith))
  rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - cv), abs_le] at herr
  refine ⟨trivial, ?_, ?_⟩ <;> dsimp only [Float64Val.val] <;> rw [hyrn]
  · calc (1 - u) * (1 - (1 + u) * c) ≤ (1 - u) * (1 - cv) :=
          mul_le_mul_of_nonneg_left (by linarith [hchi]) (by linarith [u_lt])
      _ ≤ M.rn (1 - cv) := by linarith [herr.1]
  · calc M.rn (1 - cv) ≤ (1 + u) * (1 - cv) := by linarith [herr.2]
      _ ≤ (1 + u) * (1 - (1 - u) * c) :=
          mul_le_mul_of_nonneg_left (by linarith [hclo]) (by linarith [u_pos])

private lemma const_4e15_ge : (36.028 : ℝ) * u ≤ 4 / 10 ^ 15 := by rw [u_eq]; norm_num
private lemma const_4e15_le : (4 : ℝ) / 10 ^ 15 ≤ 37 * u := by rw [u_eq]; norm_num
private lemma const_2e15_ge : (18 : ℝ) * u ≤ 2 / 10 ^ 15 := by rw [u_eq]; norm_num
private lemma const_2e15_le : (2 : ℝ) / 10 ^ 15 ≤ 19 * u := by rw [u_eq]; norm_num
private lemma const_1e14_ge : (90 : ℝ) * u ≤ 1 / 10 ^ 14 := by rw [u_eq]; norm_num
private lemma const_1e14_le : (1 : ℝ) / 10 ^ 14 ≤ 91 * u := by rw [u_eq]; norm_num
private lemma const_1e13_ge : (900 : ℝ) * u ≤ 1 / 10 ^ 13 := by rw [u_eq]; norm_num
private lemma const_1e9_ge : (9000000 : ℝ) * u ≤ 1 / 10 ^ 9 := by rw [u_eq]; norm_num

private lemma pow2_neg1022_le_4e15 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 4 / 10 ^ 15 :=
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)).trans (by norm_num)
private lemma pow2_neg1022_le_2e15 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 / 10 ^ 15 :=
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)).trans (by norm_num)
private lemma pow2_neg1022_le_1e14 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 14 :=
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)).trans (by norm_num)
private lemma pow2_neg1022_le_1e13 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 13 :=
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)).trans (by norm_num)
private lemma pow2_neg1022_le_1e9 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 9 :=
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)).trans (by norm_num)
private lemma pow2_neg1022_le_1e140 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 140 := by
  have h1 : (10 : ℝ) ^ 140 ≤ (2 : ℝ) ^ (1022 : ℕ) := by
    calc (10 : ℝ) ^ 140 ≤ ((2 : ℝ) ^ 4) ^ 140 := pow_le_pow_left₀ (by norm_num) (by norm_num) 140
      _ = (2 : ℝ) ^ 560 := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ 1022 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [one_div]; exact inv_anti₀ (by positivity) h1

private lemma out10_hypot {M : ArithModel} {L : ArithLibsV5} (hO : OutsideFactsV5 M L)
    (site : ℕ) (x y : ℝ) :
    OutsideFactsV2.RelErrBound 4 (Real.sqrt (x ^ 2 + y ^ 2)) (L.hypot site x y) :=
  hO.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.1 site x y

private lemma out10_csqrt {M : ArithModel} {L : ArithLibsV5} (hO : OutsideFactsV5 M L)
    (site : ℕ) (z : ℂ) :
    (z.im = 0 ∧ z.re < 0 →
      OutsideFactsV2.ComplexRelErrBound 4 (csqrtExact z) (L.csqrt site z) ∨
      OutsideFactsV2.ComplexRelErrBound 4 (-csqrtExact z) (L.csqrt site z)) ∧
    (¬(z.im = 0 ∧ z.re < 0) →
      OutsideFactsV2.ComplexRelErrBound 4 (csqrtExact z) (L.csqrt site z)) :=
  hO.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 site z

private lemma out10_cmul {M : ArithModel} {L : ArithLibsV5} (hO : OutsideFactsV5 M L)
    (site : ℕ) (z w : ℂ) :
    OutsideFactsV2.ComplexRelErrBound 4 (z * w) (L.cmul site z w) :=
  hO.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 site z w

private lemma out10_cdiv {M : ArithModel} {L : ArithLibsV5} (hO : OutsideFactsV5 M L)
    (site : ℕ) (z w : ℂ)
    (hz : z = 0 ∨ ((2 : ℝ) ^ (-500 : ℤ) ≤ ‖z‖ ∧ ‖z‖ ≤ (2 : ℝ) ^ (500 : ℤ)))
    (hwlo : (2 : ℝ) ^ (-500 : ℤ) ≤ ‖w‖) (hwhi : ‖w‖ ≤ (2 : ℝ) ^ (500 : ℤ)) :
    OutsideFactsV2.ComplexRelErrBound 8 (z / w) (L.cdiv site z w) :=
  hO.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 site z w hz hwlo hwhi

private lemma cabs_of_fin (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (site : ℕ) (c : CF) (hc : c.IsFin) (hcm : ‖c.val‖ ≤ omegaMax)
    (hfin : (cabs M L site c).IsFin) :
    (c.val = 0 → (cabs M L site c).val = 0) ∧
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ ‖c.val‖ →
      (1 - 5 * u) * ‖c.val‖ ≤ (cabs M L site c).val ∧
      (cabs M L site c).val ≤ (1 + 6 * u) * ‖c.val‖) ∧
    |(cabs M L site c).val - ‖c.val‖| ≤ 6 * u * ‖c.val‖ + (2 : ℝ) ^ (-999 : ℤ) := by
  obtain ⟨x, hx, hx_eq⟩ := exists_finite_of_isFin hc.1
  obtain ⟨y, hy, hy_eq⟩ := exists_finite_of_isFin hc.2
  have hnorm_eq : Real.sqrt (x ^ 2 + y ^ 2) = ‖c.val‖ := by
    have : c.val = ⟨x, y⟩ := by simp [CF.val, hx_eq, hy_eq, Float64Val.val]
    rw [this, Complex.norm_def, Complex.normSq_apply]; congr 1; ring
  have hhyp := out10_hypot hO site x y
  rw [hnorm_eq] at hhyp
  have hcabs_eq : cabs M L site c = toFloat M (L.hypot site x y) := by simp [cabs, hx_eq, hy_eq]
  rw [hcabs_eq] at hfin ⊢
  rw [toFloat_fin_val hfin]
  by_cases h0 : ‖c.val‖ = 0
  · have hlh : L.hypot site x y = 0 := hhyp.1 h0
    rw [hlh, (rnd_01 M).1.2.2.1 0 isFloat64_zero.1]
    refine ⟨fun _ => rfl, fun hge => by exfalso; linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-1022 : ℤ)], ?_⟩
    simp [h0]
  · have hpos : 0 < ‖c.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    by_cases hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖c.val‖
    · have herr := hhyp.2.1 (by rw [abs_of_pos hpos]; exact hge) (by rw [abs_of_pos hpos]; exact hcm)
      rw [abs_of_pos hpos] at herr
      have hlh_lo : (1 - 4 * u) * ‖c.val‖ ≤ L.hypot site x y := by linarith [(abs_le.mp herr).1]
      have hlh_hi : L.hypot site x y ≤ (1 + 4 * u) * ‖c.val‖ := by linarith [(abs_le.mp herr).2]
      have hlh_half : (1 / 2 : ℝ) * (2 : ℝ) ^ (-1022 : ℤ) ≤ |L.hypot site x y| := by
        have h1 : (1 / 2 : ℝ) ≤ 1 - 4 * u := by linarith [u_lt]
        have h2 : (1 / 2 : ℝ) * ‖c.val‖ ≤ L.hypot site x y := by nlinarith
        have h3 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 / 2 : ℝ) * ‖c.val‖ := by linarith
        exact (h3.trans h2).trans (le_abs_self _)
      have hlh_pos : 0 < L.hypot site x y := by
        have h1 : (0 : ℝ) < 1 - 4 * u := by linarith [u_lt]
        nlinarith
      have hmax := ((rnd_01 M).2.2.2.1 (L.hypot site x y)).2
      rw [abs_of_pos hlh_pos] at hmax
      have heq_e : etaMin / 2 = u * (2 : ℝ) ^ (-1022 : ℤ) := by
        rw [u_eq, etaMin_eq, show (2 : ℝ) ^ (-1074 : ℤ) / 2 = (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) by ring]
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
      have he_le : etaMin / 2 ≤ u * ‖c.val‖ := by
        rw [heq_e]; exact mul_le_mul_of_nonneg_left hge u_pos.le
      have hlo : (1 - 5 * u) * ‖c.val‖ ≤ M.rn (L.hypot site x y) := by
        by_cases hle : L.hypot site x y ≤ ‖c.val‖
        · have h1 : max (u * L.hypot site x y) (etaMin / 2) ≤ u * ‖c.val‖ :=
            max_le (mul_le_mul_of_nonneg_left hle u_pos.le) he_le
          linarith [(abs_le.mp (hmax.trans h1)).1, hlh_lo]
        · have h1 : max (u * L.hypot site x y) (etaMin / 2) ≤ u * L.hypot site x y :=
            max_le le_rfl (he_le.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hle) u_pos.le))
          have h2 : (1 - u) * L.hypot site x y ≤ M.rn (L.hypot site x y) := by
            linarith [(abs_le.mp (hmax.trans h1)).1]
          calc (1 - 5 * u) * ‖c.val‖ ≤ (1 - u) * ‖c.val‖ := by nlinarith [u_pos, norm_nonneg c.val]
            _ ≤ (1 - u) * L.hypot site x y := mul_le_mul_of_nonneg_left (le_of_not_ge hle) (by linarith [u_lt])
            _ ≤ M.rn (L.hypot site x y) := h2
      have hhi : M.rn (L.hypot site x y) ≤ (1 + 6 * u) * ‖c.val‖ := by
        have h1 : max (u * L.hypot site x y) (etaMin / 2) ≤ u * (1 + 4 * u) * ‖c.val‖ :=
          max_le (by nlinarith [hlh_hi, u_pos]) (he_le.trans (by nlinarith [u_pos, norm_nonneg c.val]))
        nlinarith [(abs_le.mp (hmax.trans h1)).2, hlh_hi, u_pos, u_lt, norm_nonneg c.val]
      refine ⟨fun hz => absurd (norm_eq_zero.mpr hz) h0, fun _ => ⟨hlo, hhi⟩, ?_⟩
      rw [abs_le]; constructor <;> nlinarith [u_pos, norm_nonneg c.val, zpow_pos (by norm_num : (0 : ℝ) < 2) (-999 : ℤ)]
    · push Not at hge
      have hsmall := hhyp.2.2 (by rw [abs_of_pos hpos]; exact hpos) (by rw [abs_of_pos hpos]; exact hge)
      obtain ⟨_, _, _, hyrn, habs⟩ := toFloat_isFin_of_abs_le (M := M) isFloat64_pow2_neg1000 hsmall.le
      have hrv : |M.rn (L.hypot site x y)| ≤ (2 : ℝ) ^ (-1000 : ℤ) := by rwa [← hyrn]
      refine ⟨fun hz => absurd (norm_eq_zero.mpr hz) h0, fun h => absurd h (not_le.mpr hge), ?_⟩
      calc |M.rn (L.hypot site x y) - ‖c.val‖|
          ≤ |M.rn (L.hypot site x y)| + |‖c.val‖| := abs_sub _ _
        _ = |M.rn (L.hypot site x y)| + ‖c.val‖ := by rw [abs_of_pos hpos]
        _ ≤ (2 : ℝ) ^ (-1000 : ℤ) + (2 : ℝ) ^ (-1022 : ℤ) := add_le_add hrv hge.le
        _ ≤ (2 : ℝ) ^ (-999 : ℤ) := by
            have h1 := pow2_neg1022_le_pow2_neg1000
            have h2 : (2 : ℝ) ^ (-1000 : ℤ) + (2 : ℝ) ^ (-1000 : ℤ) = (2 : ℝ) ^ (-999 : ℤ) := by
              rw [← two_mul, show (-999 : ℤ) = 1 + (-1000) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              norm_num
            linarith
        _ ≤ 6 * u * ‖c.val‖ + (2 : ℝ) ^ (-999 : ℤ) :=
            le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) u_pos.le) (norm_nonneg _))

private lemma cabs_fin_of_norm_le (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (site : ℕ) (c : CF) (hc : c.IsFin) (hcm : ‖c.val‖ ≤ (2 : ℝ) ^ (500 : ℤ)) :
    (cabs M L site c).IsFin := by
  obtain ⟨x, hx, hx_eq⟩ := exists_finite_of_isFin hc.1
  obtain ⟨y, hy, hy_eq⟩ := exists_finite_of_isFin hc.2
  have hnorm_eq : Real.sqrt (x ^ 2 + y ^ 2) = ‖c.val‖ := by
    have : c.val = ⟨x, y⟩ := by simp [CF.val, hx_eq, hy_eq, Float64Val.val]
    rw [this, Complex.norm_def, Complex.normSq_apply]; congr 1; ring
  have hhyp := out10_hypot hO site x y
  rw [hnorm_eq] at hhyp
  have hle500 : (2 : ℝ) ^ (500 : ℤ) ≤ omegaMax :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (500 : ℤ) ≤ 990)).trans pow2_990_le_omegaMax
  have hlt_om : |L.hypot site x y| ≤ omegaMax := by
    by_cases h0 : ‖c.val‖ = 0
    · have := hhyp.1 h0
      rw [this, abs_zero]; exact le_trans (by positivity) pow2_neg1000_le_omegaMax
    · have hpos : 0 < ‖c.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      by_cases hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖c.val‖
      · have herr := hhyp.2.1 (by rw [abs_of_pos hpos]; exact hge) (by rw [abs_of_pos hpos]; exact hcm.trans hle500)
        rw [abs_of_pos hpos] at herr
        have hhi : |L.hypot site x y| ≤ (1 + 4 * u) * ‖c.val‖ := by
          have := (abs_sub_abs_le_abs_sub (L.hypot site x y) ‖c.val‖).trans herr
          rw [abs_of_pos hpos] at this; linarith
        have h2 : (1 + 4 * u) * (2 : ℝ) ^ (500 : ℤ) ≤ (2 : ℝ) ^ (990 : ℤ) := by
          have h1u : (1 + 4 * u) ≤ 2 := by linarith [u_lt]
          have h501 : 2 * (2 : ℝ) ^ (500 : ℤ) = (2 : ℝ) ^ (501 : ℤ) := by
            rw [show (501 : ℤ) = 1 + 500 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
          calc (1 + 4 * u) * (2 : ℝ) ^ (500 : ℤ)
              ≤ 2 * (2 : ℝ) ^ (500 : ℤ) := mul_le_mul_of_nonneg_right h1u (by positivity)
            _ = (2 : ℝ) ^ (501 : ℤ) := h501
            _ ≤ (2 : ℝ) ^ (990 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        exact (hhi.trans (mul_le_mul_of_nonneg_left hcm (by linarith [u_pos]))).trans (h2.trans pow2_990_le_omegaMax)
      · push Not at hge
        exact (hhyp.2.2 (by rw [abs_of_pos hpos]; exact hpos) (by rw [abs_of_pos hpos]; exact hge)).le.trans
          pow2_neg1000_le_omegaMax
  have hcabs_eq : cabs M L site c = toFloat M (L.hypot site x y) := by simp [cabs, hx_eq, hy_eq]
  rw [hcabs_eq]; exact (toFloat_val_of_abs_le_omega hlt_om).1

private lemma complex_rn_err (M : ArithModel) (z : ℂ) (hr : (toFloat M z.re).IsFin) (hi : (toFloat M z.im).IsFin) :
    ‖(⟨(toFloat M z.re).val, (toFloat M z.im).val⟩ : ℂ) - z‖ ≤ u * ‖z‖ + etaMin := by
  have h1 := rn_abs_sub_le M z.re
  have h2 := rn_abs_sub_le M z.im
  rw [toFloat_fin_val hr, toFloat_fin_val hi]
  have hsq : ‖(⟨M.rn z.re, M.rn z.im⟩ : ℂ) - z‖ ^ 2 ≤ (u * ‖z‖ + etaMin) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have ha : |z.re| ^ 2 + |z.im| ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq_abs]; ring
    have hre' : ((⟨M.rn z.re, M.rn z.im⟩ : ℂ) - z).re ^ 2 ≤ (u * |z.re| + etaMin / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have him' : ((⟨M.rn z.re, M.rn z.im⟩ : ℂ) - z).im ^ 2 ≤ (u * |z.im| + etaMin / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hab : |z.re| + |z.im| ≤ 2 * ‖z‖ := by
      linarith [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]
    have he := etaMin_pos; have hu := u_pos
    rw [pow_two] at hre' him' ha
    have hre_a : ((⟨M.rn z.re, M.rn z.im⟩ : ℂ) - z).re * ((⟨M.rn z.re, M.rn z.im⟩ : ℂ) - z).re ≤
        u ^ 2 * (|z.re| * |z.re|) + u * |z.re| * etaMin + (etaMin / 2) ^ 2 := by
      have : (u * |z.re| + etaMin / 2) ^ 2 = u ^ 2 * (|z.re| * |z.re|) + u * |z.re| * etaMin + (etaMin / 2) ^ 2 := by ring
      linarith
    have him_a : ((⟨M.rn z.re, M.rn z.im⟩ : ℂ) - z).im * ((⟨M.rn z.re, M.rn z.im⟩ : ℂ) - z).im ≤
        u ^ 2 * (|z.im| * |z.im|) + u * |z.im| * etaMin + (etaMin / 2) ^ 2 := by
      have : (u * |z.im| + etaMin / 2) ^ 2 = u ^ 2 * (|z.im| * |z.im|) + u * |z.im| * etaMin + (etaMin / 2) ^ 2 := by ring
      linarith
    have hmid : u * (|z.re| + |z.im|) * etaMin ≤ 2 * u * ‖z‖ * etaMin := by
      have h1 : u * (|z.re| + |z.im|) ≤ 2 * u * ‖z‖ := by
        calc u * (|z.re| + |z.im|) ≤ u * (2 * ‖z‖) := mul_le_mul_of_nonneg_left hab hu.le
          _ = 2 * u * ‖z‖ := by ring
      exact mul_le_mul_of_nonneg_right h1 he.le
    calc ((⟨M.rn z.re, M.rn z.im⟩ : ℂ) - z).re * ((⟨M.rn z.re, M.rn z.im⟩ : ℂ) - z).re +
          ((⟨M.rn z.re, M.rn z.im⟩ : ℂ) - z).im * ((⟨M.rn z.re, M.rn z.im⟩ : ℂ) - z).im
        ≤ u ^ 2 * (|z.re| * |z.re| + |z.im| * |z.im|) + u * (|z.re| + |z.im|) * etaMin + 2 * (etaMin / 2) ^ 2 := by linarith
      _ = u ^ 2 * (‖z‖ * ‖z‖) + u * (|z.re| + |z.im|) * etaMin + etaMin ^ 2 / 2 := by
          rw [show |z.re| * |z.re| + |z.im| * |z.im| = ‖z‖ * ‖z‖ by nlinarith [ha]]; ring
      _ ≤ u ^ 2 * (‖z‖ * ‖z‖) + 2 * u * ‖z‖ * etaMin + etaMin ^ 2 := by linarith [sq_nonneg etaMin]
      _ = (u * ‖z‖ + etaMin) ^ 2 := by ring
  have := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity [u_pos, etaMin_pos])] at this

private lemma complex_rn_err_of_rel (M : ArithModel) (z exact : ℂ) (k : ℝ)
    (_hk : 0 ≤ k) (hku : k * u ≤ 1 / 100)
    (herr : ‖z - exact‖ ≤ k * u * ‖exact‖)
    (hr : (toFloat M z.re).IsFin) (hi : (toFloat M z.im).IsFin) :
    ‖(⟨(toFloat M z.re).val, (toFloat M z.im).val⟩ : ℂ) - exact‖ ≤
      (k + 2) * u * ‖exact‖ + etaMin := by
  have h1 := complex_rn_err M z hr hi
  have hzn : ‖z‖ ≤ (1 + k * u) * ‖exact‖ := by
    have := norm_sub_norm_le z exact; linarith
  calc ‖(⟨(toFloat M z.re).val, (toFloat M z.im).val⟩ : ℂ) - exact‖
      ≤ ‖(⟨(toFloat M z.re).val, (toFloat M z.im).val⟩ : ℂ) - z‖ + ‖z - exact‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (u * ‖z‖ + etaMin) + k * u * ‖exact‖ := add_le_add h1 herr
    _ ≤ (u * ((1 + k * u) * ‖exact‖) + etaMin) + k * u * ‖exact‖ := by
        have := mul_le_mul_of_nonneg_left hzn u_pos.le; linarith
    _ ≤ (k + 2) * u * ‖exact‖ + etaMin := by
        have h1ku : (1 + k * u) ≤ 2 := by linarith
        calc u * ((1 + k * u) * ‖exact‖) + etaMin + k * u * ‖exact‖
            ≤ u * (2 * ‖exact‖) + etaMin + k * u * ‖exact‖ := by
              nlinarith [mul_le_mul_of_nonneg_right h1ku (norm_nonneg exact), u_pos]
          _ = (k + 2) * u * ‖exact‖ + etaMin := by ring

private lemma disc_mk'_posInf_of_ne_nan (M : ArithModel) (L : ArithLibsV5) (_hO : OutsideFactsV5 M L)
    (site : ℕ) (c : CF) (hfin : (Disc.mk' M L site c .posInf).r = .posInf ∨ (Disc.mk' M L site c .posInf).r.IsFin) :
    (Disc.mk' M L site c .posInf).r = .posInf := by
  unfold Disc.mk' at hfin ⊢; dsimp only at hfin ⊢
  have hinf_b := toFloat_pos_const M pow2_neg1022_le_4e15
    (le_trans (le_pow2_990_of_le_one (by norm_num)) pow2_990_le_omegaMax)
  have hfl_b := toFloat_pos_const M pow2_neg1022_le_1e140
    (le_trans (le_pow2_990_of_le_one (by norm_num)) pow2_990_le_omegaMax)
  have hoi_b := toFloat_one_add_tight M pow2_neg1022_le_4e15 (by norm_num : (4 : ℝ) / 10 ^ 15 ≤ 1 / 10 ^ 8)
  have hinf_pos : 0 < (toFloat M (4 / 10 ^ 15)).val := by
    nlinarith [hinf_b.2.1, const_4e15_ge, u_pos, u_lt]
  have hoi_pos : 0 < (M.add_rn float64One (toFloat M (4 / 10 ^ 15))).val := by
    nlinarith [hoi_b.2.1, const_4e15_ge, u_pos, u_lt]
  obtain ⟨ov, hov, ho_eq⟩ := exists_finite_of_isFin hoi_b.1
  obtain ⟨fv, hfv, hf_eq⟩ := exists_finite_of_isFin hfl_b.1
  rw [ho_eq] at hoi_pos; dsimp only [Float64Val.val] at hoi_pos
  cases ht1 : M.mul_rn (toFloat M (4 / 10 ^ 15)) (cabs M L site c) with
  | finite tv htv =>
    rw [add_rn_posInf_fin M (show (Float64Val.finite tv htv).IsFin from trivial),
      mul_rn_posInf_pos_fin M hoi_b.1 (by rw [ho_eq]; exact hoi_pos), add_rn_posInf_fin M hfl_b.1]
  | posInf =>
    rw [show M.add_rn .posInf .posInf = .posInf by rw [M.add_rn_eq]; rfl,
      mul_rn_posInf_pos_fin M hoi_b.1 (by rw [ho_eq]; exact hoi_pos), add_rn_posInf_fin M hfl_b.1]
  | negInf =>
    rw [ht1] at hfin
    have hnan : M.add_rn .posInf .negInf = .nan := by rw [M.add_rn_eq]; rfl
    have hnan2 : M.mul_rn .nan (M.add_rn float64One (toFloat M (4 / 10 ^ 15))) = .nan := by rw [M.mul_rn_eq]; rfl
    have hnan3 : M.add_rn .nan (toFloat M (1 / 10 ^ 140)) = .nan := by rw [M.add_rn_eq]; rfl
    rw [hnan, hnan2, hnan3] at hfin
    rcases hfin with h | h <;> simp [Float64Val.IsFin] at h
  | nan =>
    rw [ht1] at hfin
    have hnan : M.add_rn .posInf .nan = .nan := by rw [M.add_rn_eq]; rfl
    have hnan2 : M.mul_rn .nan (M.add_rn float64One (toFloat M (4 / 10 ^ 15))) = .nan := by rw [M.mul_rn_eq]; rfl
    have hnan3 : M.add_rn .nan (toFloat M (1 / 10 ^ 140)) = .nan := by rw [M.add_rn_eq]; rfl
    rw [hnan, hnan2, hnan3] at hfin
    rcases hfin with h | h <;> simp [Float64Val.IsFin] at h

private lemma val_nonneg_of_not_isFin {x : Float64Val} (hx : ¬ x.IsFin) : 0 ≤ x.val := by
  cases x with
  | finite _ _ => exact False.elim (hx trivial)
  | posInf => simp [Float64Val.val]
  | negInf => simp [Float64Val.val]
  | nan => simp [Float64Val.val]

private lemma coeff_mk1 : 35.8 ≤ (1 - u) * (36.028 * (1 - u) * (1 - 6 * u)) := by
  have hu := u_pos; have hlt := u_lt
  have h1 : 36.028 - 37 * u ≤ 36.028 * (1 - u) := by linarith only [hu]
  have h2 : 35.9 ≤ (36.028 - 37 * u) * (1 - 6 * u) := by
    have h2a : (36.028 - 37 * u) * (1 - 6 * u) = 36.028 - 253.168 * u + 222 * u ^ 2 := by ring
    linarith only [h2a, hlt, sq_nonneg u]
  have h3 : 35.9 ≤ 36.028 * (1 - u) * (1 - 6 * u) :=
    h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith only [hlt]))
  have h4 : (1 - u) * 35.9 ≤ (1 - u) * (36.028 * (1 - u) * (1 - 6 * u)) :=
    mul_le_mul_of_nonneg_left h3 (by linarith only [hlt])
  linarith only [h4, hlt]

private lemma coeff_mk2' : 1 + 33.01 * u ≤ (1 - u) * ((1 - u) * (1 + 35.02 * u)) := by
  have hu := u_pos; have hlt := u_lt
  have h1 : 1 - 2 * u ≤ (1 - u) * (1 - u) := by
    have : (1 - u) * (1 - u) - (1 - 2 * u) = u ^ 2 := by ring
    linarith only [this, sq_nonneg u]
  have h2 : 1 + 33.01 * u ≤ (1 - 2 * u) * (1 + 35.02 * u) := by
    have h2a : (1 - 2 * u) * (1 + 35.02 * u) - (1 + 33.01 * u) = u * (0.01 - 70.04 * u) := by ring
    have h2b : 0 ≤ 0.01 - 70.04 * u := by linarith only [hlt]
    linarith only [h2a, mul_nonneg hu.le h2b]
  have h3 : (1 - 2 * u) * (1 + 35.02 * u) ≤ (1 - u) * (1 - u) * (1 + 35.02 * u) :=
    mul_le_mul_of_nonneg_right h1 (by linarith only [hu])
  linarith only [h2, h3]

private lemma coeff_mk3' : 1 + 32 * u ≤ (1 - u) * (1 + 33.01 * u) := by
  have hu := u_pos; have hlt := u_lt
  have h1 : (1 - u) * (1 + 33.01 * u) - (1 + 32 * u) = u * (0.01 - 33.01 * u) := by ring
  have h2 : 0 ≤ 0.01 - 33.01 * u := by linarith only [hlt]
  linarith only [h1, mul_nonneg hu.le h2]

private lemma coeff_1m_u_5 : 1 - 6 * u ≤ (1 - u) * (1 - 5 * u) := by
  have : (1 - u) * (1 - 5 * u) - (1 - 6 * u) = 5 * u ^ 2 := by ring
  linarith only [this, sq_nonneg u]

private lemma coeff_1m_u_6 : 1 - 7 * u ≤ (1 - u) * (1 - 6 * u) := by
  have : (1 - u) * (1 - 6 * u) - (1 - 7 * u) = 6 * u ^ 2 := by ring
  linarith only [this, sq_nonneg u]

private lemma coeff_1m_u_7 : 1 - 8 * u ≤ (1 - u) * (1 - 7 * u) := by
  have : (1 - u) * (1 - 7 * u) - (1 - 8 * u) = 7 * u ^ 2 := by ring
  linarith only [this, sq_nonneg u]

private lemma coeff_hoi_lo : 1 + 35.02 * u ≤ (1 - u) * (1 + (1 - u) * (36.028 * u)) := by
  have h1 : (1 - u) * (1 + (1 - u) * (36.028 * u)) - (1 + 35.02 * u) =
      u * (0.008 - 72.056 * u + 36.028 * u ^ 2) := by ring
  have h2 : 0 ≤ 0.008 - 72.056 * u + 36.028 * u ^ 2 := by
    have := u_lt; have := sq_nonneg u; nlinarith only [this, u_lt]
  have h3 := mul_nonneg u_pos.le h2
  linarith only [h1, h3]

private lemma coeff_up_lo : 1 + 88 * u ≤ (1 - u) * (1 + (1 - u) * (90 * u)) := by
  have h1 : (1 - u) * (1 + (1 - u) * (90 * u)) - (1 + 88 * u) =
      u * (1 - 180 * u + 90 * u ^ 2) := by ring
  have h2 : 0 ≤ 1 - 180 * u + 90 * u ^ 2 := by nlinarith only [u_lt, sq_nonneg u]
  have h3 := mul_nonneg u_pos.le h2
  linarith only [h1, h3]

private lemma coeff_one_add_le2 : (1 + u) * (1 + (1 + u) * (1 / 2)) ≤ 2 := by
  nlinarith only [u_lt, u_pos]

private lemma coeff_mul_9 : 1 + 70 * u ≤ (1 - u) * (1 + 88 * u) * (1 - 8 * u) := by
  have ha : 1 - 9 * u ≤ (1 - u) * (1 - 8 * u) := by
    have : (1 - u) * (1 - 8 * u) - (1 - 9 * u) = 8 * u ^ 2 := by ring
    linarith only [this, sq_nonneg u]
  have hb : 1 + 70 * u ≤ (1 - 9 * u) * (1 + 88 * u) := by
    have h1 : (1 - 9 * u) * (1 + 88 * u) - (1 + 70 * u) = u * (9 - 792 * u) := by ring
    have h2 : 0 ≤ 9 - 792 * u := by linarith only [u_lt]
    have h3 := mul_nonneg u_pos.le h2
    linarith only [h1, h3]
  have hm := mul_le_mul_of_nonneg_right ha (by linarith only [u_pos] : 0 ≤ 1 + 88 * u)
  linarith only [hb, hm]

private lemma rn_ge_of_sub (M : ArithModel) (x A e : ℝ) (hA : 0 ≤ A) (he : 0 ≤ e) (hx : A - e ≤ x) :
    (1 - u) * A - 2 * e - etaMin / 2 ≤ M.rn x := by
  have herr := rn_abs_sub_le M x
  rcases le_or_gt 0 x with hnn | hneg
  · rw [abs_of_nonneg hnn] at herr
    have h1 : (1 - u) * (A - e) ≤ (1 - u) * x := mul_le_mul_of_nonneg_left hx (by linarith only [u_lt])
    have h2 : (1 - u) * (A - e) = (1 - u) * A - (1 - u) * e := by ring
    have h3 : (1 - u) * e ≤ 2 * e := by nlinarith only [he, u_pos]
    linarith only [(abs_le.mp herr).1, h1, h2, h3]
  · rw [abs_of_neg hneg] at herr
    have h1 : (1 + u) * x - etaMin / 2 ≤ M.rn x := by linarith only [(abs_le.mp herr).1]
    have h2 : (1 + u) * (A - e) ≤ (1 + u) * x := mul_le_mul_of_nonneg_left hx (by linarith only [u_pos])
    have h3 : (1 - u) * A ≤ (1 + u) * A := mul_le_mul_of_nonneg_right (by linarith only [u_pos]) hA
    have h4 : (1 + u) * e ≤ 2 * e := by nlinarith only [he, u_lt]
    linarith only [h1, h2, h3, h4]

private lemma pow2_neg999_step : 2 * (2 : ℝ) ^ (-999 : ℤ) + etaMin / 2 ≤ (2 : ℝ) ^ (-997 : ℤ) := by
  have he : etaMin ≤ (2 : ℝ) ^ (-999 : ℤ) := etaMin_le_pow2_neg999
  have h4 : 4 * (2 : ℝ) ^ (-999 : ℤ) = (2 : ℝ) ^ (-997 : ℤ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-999 : ℤ) := by positivity
  linarith only [he, h4, hpos, etaMin_pos]

private lemma pow2_neg997_step : 2 * (2 : ℝ) ^ (-997 : ℤ) + etaMin / 2 ≤ (2 : ℝ) ^ (-995 : ℤ) := by
  have he : etaMin ≤ (2 : ℝ) ^ (-997 : ℤ) :=
    etaMin_le_pow2_neg999.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have h4 : 4 * (2 : ℝ) ^ (-997 : ℤ) = (2 : ℝ) ^ (-995 : ℤ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-997 : ℤ) := by positivity
  linarith only [he, h4, hpos, etaMin_pos]

private lemma pow2_neg995_step : 2 * (2 * (2 : ℝ) ^ (-995 : ℤ)) + etaMin / 2 ≤ (2 : ℝ) ^ (-992 : ℤ) := by
  have he : etaMin ≤ (2 : ℝ) ^ (-995 : ℤ) :=
    etaMin_le_pow2_neg999.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have h8 : 8 * (2 : ℝ) ^ (-995 : ℤ) = (2 : ℝ) ^ (-992 : ℤ) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-995 : ℤ) := by positivity
  linarith only [he, h8, hpos, etaMin_pos]

private lemma disc_mk'_spec (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (site : ℕ) (c : CF) (rho : Float64Val)
    (hc : c.IsFin) (hcm : ‖c.val‖ ≤ omegaMax) (hrho_nn : 0 ≤ rho.val)
    (hr_fin : (Disc.mk' M L site c rho).r.IsFin) :
    rho.IsFin ∧
    (1 + 32 * u) * rho.val + 35 * u * ‖c.val‖ + (1 / 2 : ℝ) * (1 / 10 ^ 140) ≤
      (Disc.mk' M L site c rho).r.val := by
  unfold Disc.mk' at hr_fin ⊢
  dsimp only at hr_fin ⊢
  obtain ⟨ht3_fin, hfl_fin, hr_eq⟩ := rn_add_fin hr_fin
  obtain ⟨ht2_fin, hoi_fin, ht3_eq⟩ := rn_mul_fin ht3_fin
  obtain ⟨hrho_fin, ht1_fin, ht2_eq⟩ := rn_add_fin ht2_fin
  obtain ⟨hinf_fin, hsize_fin, ht1_eq⟩ := rn_mul_fin ht1_fin
  have hinf_b := toFloat_pos_const M pow2_neg1022_le_4e15
    (le_trans (le_pow2_990_of_le_one (by norm_num)) pow2_990_le_omegaMax)
  have hoi_b := toFloat_one_add_tight M pow2_neg1022_le_4e15 (by norm_num : (4 : ℝ) / 10 ^ 15 ≤ 1 / 10 ^ 8)
  have hfl_b := toFloat_pos_const M pow2_neg1022_le_1e140
    (le_trans (le_pow2_990_of_le_one (by norm_num)) pow2_990_le_omegaMax)
  have hinf_lo : 36.028 * u * (1 - u) ≤ (toFloat M (4 / 10 ^ 15)).val := by
    calc 36.028 * u * (1 - u) ≤ (1 - u) * (4 / 10 ^ 15) := by
          rw [mul_comm (1 - u)]; exact mul_le_mul_of_nonneg_right const_4e15_ge (by linarith only [u_lt])
      _ ≤ _ := hinf_b.2.1
  have hinf_hi : (toFloat M (4 / 10 ^ 15)).val ≤ 37 * u * (1 + u) := by
    calc _ ≤ (1 + u) * (4 / 10 ^ 15) := hinf_b.2.2
      _ ≤ 37 * u * (1 + u) := by
          rw [mul_comm (1 + u)]; exact mul_le_mul_of_nonneg_right const_4e15_le (by linarith only [u_pos])
  have hoi_lo : 1 + 35.02 * u ≤ (M.add_rn float64One (toFloat M (4 / 10 ^ 15))).val := by
    have h1 := hoi_b.2.1
    have h2 : (1 - u) * (1 + (1 - u) * (36.028 * u)) ≤ (1 - u) * (1 + (1 - u) * (4 / 10 ^ 15)) := by
      have hm := mul_le_mul_of_nonneg_left const_4e15_ge (by linarith only [u_lt] : 0 ≤ 1 - u)
      exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by linarith only [u_lt])
    exact (coeff_hoi_lo.trans h2).trans h1
  have hsz_b := cabs_of_fin M L hO site c hc hcm hsize_fin
  have hsz_lo : (1 - 6 * u) * ‖c.val‖ - (2 : ℝ) ^ (-999 : ℤ) ≤ (cabs M L site c).val := by
    linarith only [(abs_le.mp hsz_b.2.2).1]
  set infv := (toFloat M (4 / 10 ^ 15)).val
  set szv := (cabs M L site c).val
  set t1v := (M.mul_rn (toFloat M (4 / 10 ^ 15)) (cabs M L site c)).val
  set t2v := (M.add_rn rho (M.mul_rn (toFloat M (4 / 10 ^ 15)) (cabs M L site c))).val
  set hoiv := (M.add_rn float64One (toFloat M (4 / 10 ^ 15))).val
  set t3v := (M.mul_rn (M.add_rn rho (M.mul_rn (toFloat M (4 / 10 ^ 15)) (cabs M L site c)))
    (M.add_rn float64One (toFloat M (4 / 10 ^ 15)))).val
  set flv := (toFloat M (1 / 10 ^ 140)).val
  have hinf_pos : 0 < infv := lt_of_lt_of_le (by nlinarith only [u_pos, u_lt]) hinf_lo
  have hinf_le1 : infv ≤ 1 := hinf_hi.trans (by nlinarith only [u_lt, u_pos])
  have hoi_pos : 0 < hoiv := by linarith only [hoi_lo, u_pos]
  have hoi_le2 : hoiv ≤ 2 := hoi_b.2.2.trans (by
    have h2 : (4 : ℝ) / 10 ^ 15 ≤ 1 / 2 := by norm_num
    have h3 : (1 + u) * (1 + (1 + u) * (4 / 10 ^ 15)) ≤ (1 + u) * (1 + (1 + u) * (1 / 2)) := by
      have hm := mul_le_mul_of_nonneg_left h2 (by linarith only [u_pos] : 0 ≤ 1 + u)
      exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by linarith only [u_pos])
    exact h3.trans coeff_one_add_le2)
  have h2999_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-999 : ℤ) := by positivity
  have h2995_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-995 : ℤ) := by positivity
  have h2997_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-997 : ℤ) := by positivity

  have hcoeff1 : 35.8 * u ≤ (1 - u) * (infv * (1 - 6 * u)) := by
    have h1 := coeff_mk1
    have h2 : 36.028 * (1 - u) * u * (1 - 6 * u) ≤ infv * (1 - 6 * u) := by
      have hinf_lo' : 36.028 * (1 - u) * u ≤ infv := by rw [mul_right_comm]; exact hinf_lo
      exact mul_le_mul_of_nonneg_right hinf_lo' (by linarith only [u_lt])
    calc 35.8 * u ≤ (1 - u) * (36.028 * (1 - u) * (1 - 6 * u)) * u := mul_le_mul_of_nonneg_right h1 u_pos.le
      _ = (1 - u) * (36.028 * (1 - u) * u * (1 - 6 * u)) := by ring
      _ ≤ (1 - u) * (infv * (1 - 6 * u)) := mul_le_mul_of_nonneg_left h2 (by linarith only [u_lt])
  have ht1_lo : 35.8 * u * ‖c.val‖ - (2 : ℝ) ^ (-997 : ℤ) ≤ t1v := by
    have hprod_lo : infv * (1 - 6 * u) * ‖c.val‖ - (2 : ℝ) ^ (-999 : ℤ) ≤ infv * szv := by
      have h1 : infv * ((1 - 6 * u) * ‖c.val‖ - (2 : ℝ) ^ (-999 : ℤ)) ≤ infv * szv :=
        mul_le_mul_of_nonneg_left hsz_lo hinf_pos.le
      have h2 : infv * (2 : ℝ) ^ (-999 : ℤ) ≤ (2 : ℝ) ^ (-999 : ℤ) := by
        calc infv * (2 : ℝ) ^ (-999 : ℤ) ≤ 1 * (2 : ℝ) ^ (-999 : ℤ) := mul_le_mul_of_nonneg_right hinf_le1 h2999_nn
          _ = _ := one_mul _
      linarith only [h1, h2]
    have hstep := rn_ge_of_sub M (infv * szv) (infv * (1 - 6 * u) * ‖c.val‖) ((2 : ℝ) ^ (-999 : ℤ))
      (mul_nonneg (mul_nonneg hinf_pos.le (by linarith only [u_lt])) (norm_nonneg _)) h2999_nn hprod_lo
    rw [ht1_eq]
    have hmul : 35.8 * u * ‖c.val‖ ≤ (1 - u) * (infv * (1 - 6 * u) * ‖c.val‖) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff1 (norm_nonneg _)
    linarith only [hstep, hmul, pow2_neg999_step]

  have ht2_lo : (1 - u) * rho.val + (1 - u) * (35.8 * u * ‖c.val‖) - (2 : ℝ) ^ (-995 : ℤ) ≤ t2v := by
    have hstep := rn_ge_of_sub M (rho.val + t1v) (rho.val + 35.8 * u * ‖c.val‖) ((2 : ℝ) ^ (-997 : ℤ))
      (add_nonneg hrho_nn (mul_nonneg (mul_nonneg (by norm_num) u_pos.le) (norm_nonneg _))) h2997_nn (by linarith only [ht1_lo])
    rw [ht2_eq]; linarith only [hstep, pow2_neg997_step]

  have ht3_lo : (1 + 33.01 * u) * rho.val + 35.5 * u * ‖c.val‖ - (2 : ℝ) ^ (-992 : ℤ) ≤ t3v := by
    set A2 := (1 - u) * rho.val + (1 - u) * (35.8 * u * ‖c.val‖)
    have hA2_nn : 0 ≤ A2 := add_nonneg (mul_nonneg (by linarith only [u_lt]) hrho_nn)
      (mul_nonneg (by linarith only [u_lt]) (mul_nonneg (mul_nonneg (by norm_num) u_pos.le) (norm_nonneg _)))
    have hprod_lo : A2 * hoiv - 2 * (2 : ℝ) ^ (-995 : ℤ) ≤ t2v * hoiv := by
      have h1 : (A2 - (2 : ℝ) ^ (-995 : ℤ)) * hoiv ≤ t2v * hoiv := mul_le_mul_of_nonneg_right ht2_lo hoi_pos.le
      have h2 : (2 : ℝ) ^ (-995 : ℤ) * hoiv ≤ 2 * (2 : ℝ) ^ (-995 : ℤ) := by
        rw [mul_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left hoi_le2 h2995_nn
      linarith only [h1, h2]
    have hstep := rn_ge_of_sub M (t2v * hoiv) (A2 * hoiv) (2 * (2 : ℝ) ^ (-995 : ℤ))
      (mul_nonneg hA2_nn hoi_pos.le) (by linarith only [h2995_nn]) hprod_lo
    have hc1 : 1 + 33.01 * u ≤ (1 - u) * ((1 - u) * hoiv) := by
      have h1 : (1 - u) * ((1 - u) * (1 + 35.02 * u)) ≤ (1 - u) * ((1 - u) * hoiv) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hoi_lo (by linarith only [u_lt])) (by linarith only [u_lt])
      exact coeff_mk2'.trans h1
    have hc2 : 35.5 * u ≤ (1 - u) * ((1 - u) * (35.8 * u) * hoiv) := by
      have h1 : (1 + 33.01 * u) * (35.8 * u) ≤ (1 - u) * ((1 - u) * hoiv) * (35.8 * u) :=
        mul_le_mul_of_nonneg_right hc1 (mul_nonneg (by norm_num) u_pos.le)
      have h2 : 35.5 * u ≤ (1 + 33.01 * u) * (35.8 * u) := by
        have : 35.5 ≤ (1 + 33.01 * u) * 35.8 := by linarith only [u_pos]
        calc 35.5 * u ≤ (1 + 33.01 * u) * 35.8 * u := mul_le_mul_of_nonneg_right this u_pos.le
          _ = _ := by ring
      linarith only [h1, h2]
    have hmul_A2 : (1 + 33.01 * u) * rho.val + 35.5 * u * ‖c.val‖ ≤ (1 - u) * (A2 * hoiv) := by
      have hr : (1 + 33.01 * u) * rho.val ≤ (1 - u) * ((1 - u) * hoiv) * rho.val :=
        mul_le_mul_of_nonneg_right hc1 hrho_nn
      have hcc : 35.5 * u * ‖c.val‖ ≤ (1 - u) * ((1 - u) * (35.8 * u) * hoiv) * ‖c.val‖ :=
        mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)
      have heq : (1 - u) * (A2 * hoiv) = (1 - u) * ((1 - u) * hoiv) * rho.val +
          (1 - u) * ((1 - u) * (35.8 * u) * hoiv) * ‖c.val‖ := by dsimp only [A2]; ring
      linarith only [hr, hcc, heq]
    rw [ht3_eq]; linarith only [hstep, hmul_A2, pow2_neg995_step]

  have hfl_ge : (9 / 10 : ℝ) * (1 / 10 ^ 140) ≤ flv := by
    calc (9 / 10 : ℝ) * (1 / 10 ^ 140) ≤ (1 - u) * (1 / 10 ^ 140) :=
          mul_le_mul_of_nonneg_right (by linarith only [u_lt]) (by positivity)
      _ ≤ flv := hfl_b.2.1
  have h2992 : (2 : ℝ) ^ (-992 : ℤ) ≤ (1 / 100 : ℝ) * (1 / 10 ^ 140) :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-992 : ℤ) ≤ -980)).trans pow2_neg980_le_floor
  have he_fl : etaMin ≤ (2 : ℝ) ^ (-992 : ℤ) :=
    etaMin_le_pow2_neg999.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hsum_pos : 0 ≤ t3v + flv := by
    have : 0 ≤ (1 + 33.01 * u) * rho.val + 35.5 * u * ‖c.val‖ :=
      add_nonneg (mul_nonneg (by linarith only [u_pos]) hrho_nn) (mul_nonneg (mul_nonneg (by norm_num) u_pos.le) (norm_nonneg _))
    linarith only [this, ht3_lo, hfl_ge, h2992]
  have hr_err := rn_abs_sub_le M (t3v + flv)
  rw [abs_of_nonneg hsum_pos] at hr_err
  refine ⟨hrho_fin, ?_⟩
  have hstep : (1 - u) * (t3v + flv) - etaMin / 2 ≤
      (M.add_rn (M.mul_rn (M.add_rn rho (M.mul_rn (toFloat M (4 / 10 ^ 15)) (cabs M L site c)))
        (M.add_rn float64One (toFloat M (4 / 10 ^ 15)))) (toFloat M (1 / 10 ^ 140))).val := by
    rw [hr_eq]; linarith only [(abs_le.mp hr_err).1]
  have hc1 := coeff_mk3'
  have hc2 : 35 * u ≤ (1 - u) * (35.5 * u) := by
    have : 35 ≤ (1 - u) * 35.5 := by linarith only [u_lt]
    calc 35 * u ≤ (1 - u) * 35.5 * u := mul_le_mul_of_nonneg_right this u_pos.le
      _ = _ := by ring
  have h1 : (1 + 32 * u) * rho.val + 35 * u * ‖c.val‖ ≤ (1 - u) * ((1 + 33.01 * u) * rho.val + 35.5 * u * ‖c.val‖) := by
    have hrr := mul_le_mul_of_nonneg_right hc1 hrho_nn
    have hcc := mul_le_mul_of_nonneg_right hc2 (norm_nonneg c.val)
    linarith only [hrr, hcc]
  have h2 : (1 - u) * ((1 + 33.01 * u) * rho.val + 35.5 * u * ‖c.val‖) + (1 - u) * (flv - (2 : ℝ) ^ (-992 : ℤ)) - etaMin / 2 ≤
      (1 - u) * (t3v + flv) - etaMin / 2 := by
    have hm := mul_le_mul_of_nonneg_left (show (1 + 33.01 * u) * rho.val + 35.5 * u * ‖c.val‖ + (flv - (2 : ℝ) ^ (-992 : ℤ)) ≤ t3v + flv by linarith only [ht3_lo]) (by linarith only [u_lt] : 0 ≤ 1 - u)
    linarith only [hm]
  have hfl_final : (1 / 2 : ℝ) * (1 / 10 ^ 140) ≤ (1 - u) * (flv - (2 : ℝ) ^ (-992 : ℤ)) - etaMin / 2 := by
    have hf1 : (89 / 100 : ℝ) * (1 / 10 ^ 140) ≤ flv - (2 : ℝ) ^ (-992 : ℤ) := by linarith only [hfl_ge, h2992]
    have hf2 : (1 - u) * ((89 / 100 : ℝ) * (1 / 10 ^ 140)) ≤ (1 - u) * (flv - (2 : ℝ) ^ (-992 : ℤ)) :=
      mul_le_mul_of_nonneg_left hf1 (by linarith only [u_lt])
    have hf3 : (8 / 10 : ℝ) * (1 / 10 ^ 140) ≤ (1 - u) * ((89 / 100 : ℝ) * (1 / 10 ^ 140)) := by
      have : (8 / 10 : ℝ) ≤ (1 - u) * (89 / 100) := by linarith only [u_lt]
      calc (8 / 10 : ℝ) * (1 / 10 ^ 140) ≤ (1 - u) * (89 / 100) * (1 / 10 ^ 140) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    linarith only [hf2, hf3, he_fl, h2992]
  linarith only [hstep, h1, h2, hfl_final]

private lemma inDisc_of_mk'_bound (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (site : ℕ) (c : CF) (rho : Float64Val) (z : ℂ)
    (hc : c.IsFin) (hcm : ‖c.val‖ ≤ omegaMax) (hrho_nn : 0 ≤ rho.val)
    (hr_fin : (Disc.mk' M L site c rho).r.IsFin)
    (hdist : ‖z - c.val‖ ≤ (1 + 32 * u) * rho.val + 35 * u * ‖c.val‖ + (1 / 2 : ℝ) * (1 / 10 ^ 140)) :
    (Disc.mk' M L site c rho).InDisc z :=
  ⟨hc, hr_fin, hdist.trans (disc_mk'_spec M L hO site c rho hc hcm hrho_nn hr_fin).2⟩

private lemma csqrtExact_sq_and_re {z : ℂ} (hz : 0 < z.re) :
    csqrtExact z ^ 2 = z ∧ 0 < (csqrtExact z).re ∧ ‖csqrtExact z‖ = Real.sqrt ‖z‖ ∧
    |((csqrtExact z).im)| < (csqrtExact z).re := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have harg_lt : |Complex.arg z| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hsq : csqrtExact z ^ 2 = z := by
    unfold csqrtExact
    rw [Complex.cpow_def_of_ne_zero hz0, ← Complex.exp_nat_mul]
    have hmul : (2 : ℂ) * (Complex.log z * (1 / 2 : ℂ)) = Complex.log z := by ring
    rw [show (2 : ℕ) * (Complex.log z * (1 / 2 : ℂ)) = Complex.log z by push_cast; exact hmul]
    exact Complex.exp_log hz0
  have hnorm : ‖csqrtExact z‖ = Real.sqrt ‖z‖ := by
    have := congr_arg norm hsq
    rw [norm_pow] at this
    rw [← this, Real.sqrt_sq (norm_nonneg _)]
  have hre : 0 < (csqrtExact z).re := by
    unfold csqrtExact
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re]
    apply mul_pos (Real.exp_pos _)
    have him : (Complex.log z * (1 / 2 : ℂ)).im = Complex.arg z / 2 := by
      simp [Complex.mul_im, Complex.log_im]; ring
    rw [him]
    apply Real.cos_pos_of_mem_Ioo
    have := abs_lt.mp harg_lt; constructor <;> linarith
  have him_lt : |(csqrtExact z).im| < (csqrtExact z).re := by
    have hre_sq : (csqrtExact z).re ^ 2 - (csqrtExact z).im ^ 2 = z.re := by
      have := congr_arg Complex.re hsq
      rw [sq, Complex.mul_re] at this; linarith
    have hlt : (csqrtExact z).im ^ 2 < (csqrtExact z).re ^ 2 := by linarith
    have := sq_lt_sq.mp hlt
    rwa [abs_of_pos hre] at this
  exact ⟨hsq, hre, hnorm, him_lt⟩

private lemma csqrt_perturbation_bound {c z : ℂ} {r : ℝ}
    (hc : 0 < c.re) (hz : 0 < z.re) (hr0 : 0 ≤ r) (hd : ‖z - c‖ ≤ r) (hrc : r < ‖c‖) :
    ‖csqrtExact z - csqrtExact c‖ ≤ ‖csqrtExact c‖ * (1 - Real.sqrt (1 - r / ‖c‖)) := by
  obtain ⟨hs_sq, hs_re, hs_norm, h1⟩ := csqrtExact_sq_and_re hc
  obtain ⟨hu_sq, hu_re, hu_norm, h2⟩ := csqrtExact_sq_and_re hz
  have hc0 : ‖c‖ ≠ 0 := ne_of_gt (lt_of_le_of_lt hr0 hrc)
  have hs0 : csqrtExact c ≠ 0 := by intro h; rw [h] at hs_re; simp at hs_re
  have hsn_pos : 0 < ‖csqrtExact c‖ := norm_pos_iff.mpr hs0
  set v : ℂ := csqrtExact z / csqrtExact c
  have hv_sq : v ^ 2 = z / c := by dsimp only [v]; rw [div_pow, hu_sq, hs_sq]
  have hv_re : 0 < v.re := by
    dsimp only [v]
    have hre_div : (csqrtExact z / csqrtExact c).re =
        ((csqrtExact z).re * (csqrtExact c).re + (csqrtExact z).im * (csqrtExact c).im) /
        Complex.normSq (csqrtExact c) := by simp [Complex.div_re]; ring
    rw [hre_div]
    apply div_pos _ (Complex.normSq_pos.mpr hs0)
    have hmul : |(csqrtExact z).im * (csqrtExact c).im| < (csqrtExact z).re * (csqrtExact c).re := by
      rw [abs_mul]; exact mul_lt_mul'' h2 h1 (abs_nonneg _) (abs_nonneg _)
    linarith [neg_abs_le ((csqrtExact z).im * (csqrtExact c).im)]
  have hw_le : ‖v ^ 2 - 1‖ ≤ r / ‖c‖ := by
    rw [hv_sq, show z / c - 1 = (z - c) / c by field_simp [norm_ne_zero_iff.mp hc0], norm_div]
    exact div_le_div_of_nonneg_right hd (norm_nonneg c)
  have hprod : ‖v - 1‖ * ‖v + 1‖ = ‖v ^ 2 - 1‖ := by rw [← norm_mul]; congr 1; ring
  have hlt_plus : ‖v - 1‖ < ‖v + 1‖ := by
    have hsq : ‖v - 1‖ ^ 2 < ‖v + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]; linarith
    nlinarith [norm_nonneg (v - 1), norm_nonneg (v + 1)]
  set t : ℝ := ‖v - 1‖
  have ht_lt_one : t < 1 := by
    have h1 : t ^ 2 ≤ r / ‖c‖ := by
      by_cases ht0 : t = 0
      · rw [ht0, sq, zero_mul]; exact div_nonneg hr0 (norm_nonneg _)
      · have hlt : t ^ 2 < t * ‖v + 1‖ := by
          rw [sq]; exact mul_lt_mul_of_pos_left hlt_plus (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht0))
        exact hlt.le.trans (hprod.le.trans hw_le)
    have h2 : r / ‖c‖ < 1 := (div_lt_one (lt_of_le_of_lt hr0 hrc)).mpr hrc
    nlinarith [norm_nonneg (v - 1)]
  have h2mt_le : 2 - t ≤ ‖v + 1‖ := by
    have := norm_sub_norm_le (2 : ℂ) (1 - v)
    rw [show (2 : ℂ) - (1 - v) = v + 1 by ring, norm_sub_rev (1 : ℂ) v] at this
    simpa [t] using this
  have hsq_ge : 1 - r / ‖c‖ ≤ (1 - t) ^ 2 := by
    have h1 : t * (2 - t) ≤ r / ‖c‖ :=
      (mul_le_mul_of_nonneg_left h2mt_le (norm_nonneg _)).trans (hprod.le.trans hw_le)
    nlinarith
  have ht_le : t ≤ 1 - Real.sqrt (1 - r / ‖c‖) := by
    have h1 : Real.sqrt (1 - r / ‖c‖) ≤ 1 - t :=
      (Real.sqrt_le_sqrt hsq_ge).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  have heq : ‖csqrtExact z - csqrtExact c‖ = ‖csqrtExact c‖ * t := by
    dsimp only [t, v]
    rw [show csqrtExact z / csqrtExact c - 1 = (csqrtExact z - csqrtExact c) / csqrtExact c by
      field_simp [hs0], norm_div, mul_div_cancel₀ _ (ne_of_gt hsn_pos)]
  rw [heq]; exact mul_le_mul_of_nonneg_left ht_le hsn_pos.le

end NSOrbit.Rnd361Main

namespace NSOrbit

open NSOrbit.Rnd361Main

private lemma rnd_361_asm
    (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (s1 s2 s3 s4 : ℕ) (d1 d2 : Disc) (z w : ℂ)
    (hmc1 : Rnd4cA.DiscMonCentre d1) (hmc2 : Rnd4cA.DiscMonCentre d2) (hz : d1.InDisc z) (hw : d2.InDisc w) :
    ((d1.add M L s1 d2).c.IsFin ∧ (d1.add M L s1 d2).r.IsFin ∧ ‖(d1.add M L s1 d2).c.val‖ ≤ omegaMax →
      (d1.add M L s1 d2).InDisc (z + w)) ∧
    ((d1.sub M L s1 d2).c.IsFin ∧ (d1.sub M L s1 d2).r.IsFin ∧ ‖(d1.sub M L s1 d2).c.val‖ ≤ omegaMax →
      (d1.sub M L s1 d2).InDisc (z - w)) ∧
    (‖d1.c.val‖ ≤ omegaMax ∧ ‖d2.c.val‖ ≤ omegaMax ∧ ‖d1.c.val * d2.c.val‖ ≤ omegaMax ∧
      (d1.mul M L s1 s2 s3 s4 d2).c.IsFin ∧ (d1.mul M L s1 s2 s3 s4 d2).r.IsFin ∧
      ‖(d1.mul M L s1 s2 s3 s4 d2).c.val‖ ≤ omegaMax →
      (d1.mul M L s1 s2 s3 s4 d2).InDisc (z * w)) := by
  obtain ⟨hc1, hr1, hr1_nn, hc1_mon⟩ := hmc1
  obtain ⟨hc2, hr2, hr2_nn, hc2_mon⟩ := hmc2
  obtain ⟨_, _, hzd⟩ := hz
  obtain ⟨_, _, hwd⟩ := hw
  refine ⟨?_, ?_, ?_⟩

  · rintro ⟨hc_fin, hr_fin, hcm⟩
    unfold Disc.add at hc_fin hr_fin hcm ⊢
    obtain ⟨_, _, hc1_eq⟩ := rn_add_fin hc_fin.1
    obtain ⟨_, _, hc2_eq⟩ := rn_add_fin hc_fin.2
    have hrr_nn : 0 ≤ (M.add_rn d1.r d2.r).val := by
      by_cases h : (M.add_rn d1.r d2.r).IsFin
      · rw [(rn_add_fin h).2.2]; exact rn_nonneg (add_nonneg hr1_nn hr2_nn)
      · exact val_nonneg_of_not_isFin h
    have hrho_fin := (disc_mk'_spec M L hO s1 _ (M.add_rn d1.r d2.r) hc_fin hcm hrr_nn hr_fin).1
    have hrho_val : (M.add_rn d1.r d2.r).val = M.rn (d1.r.val + d2.r.val) := (rn_add_fin hrho_fin).2.2
    have hrho_lo : (1 - u) * (d1.r.val + d2.r.val) - etaMin / 2 ≤ (M.add_rn d1.r d2.r).val := by
      rw [hrho_val]
      have := rn_abs_sub_le M (d1.r.val + d2.r.val)
      rw [abs_of_nonneg (add_nonneg hr1_nn hr2_nn)] at this
      linarith [(abs_le.mp this).1]
    have hc_err : ‖(⟨(M.add_rn d1.c.1 d2.c.1).val, (M.add_rn d1.c.2 d2.c.2).val⟩ : ℂ) -
        (d1.c.val + d2.c.val)‖ ≤ u * ‖CF.val (M.add_rn d1.c.1 d2.c.1, M.add_rn d1.c.2 d2.c.2)‖ + etaMin := by
      have e1 := rn_add_abs_sub_le_rn M d1.c.1 d2.c.1 hc1.1 hc2.1
      have e2 := rn_add_abs_sub_le_rn M d1.c.2 d2.c.2 hc1.2 hc2.2
      rw [← hc1_eq] at e1; rw [← hc2_eq] at e2
      have hsq : ‖(⟨(M.add_rn d1.c.1 d2.c.1).val, (M.add_rn d1.c.2 d2.c.2).val⟩ : ℂ) -
          (d1.c.val + d2.c.val)‖ ^ 2 ≤
          (u * ‖(⟨(M.add_rn d1.c.1 d2.c.1).val, (M.add_rn d1.c.2 d2.c.2).val⟩ : ℂ)‖) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
        have h1 : ((M.add_rn d1.c.1 d2.c.1).val - (d1.c.val.re + d2.c.val.re)) ^ 2 ≤
            (u * |(M.add_rn d1.c.1 d2.c.1).val|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
        have h2 : ((M.add_rn d1.c.2 d2.c.2).val - (d1.c.val.im + d2.c.val.im)) ^ 2 ≤
            (u * |(M.add_rn d1.c.2 d2.c.2).val|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e2 2
        rw [mul_pow, sq_abs, pow_two, pow_two] at h1 h2
        linarith only [h1, h2]
      have hle := sq_le_sq.mp hsq
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity [u_pos])] at hle
      exact hle.trans (le_add_of_nonneg_right etaMin_pos.le)
    apply inDisc_of_mk'_bound M L hO s1 _ _ (z + w) hc_fin hcm hrr_nn hr_fin
    dsimp only [Disc.mk']
    have htri : ‖z + w - CF.val (M.add_rn d1.c.1 d2.c.1, M.add_rn d1.c.2 d2.c.2)‖ ≤
        ‖z - d1.c.val‖ + ‖w - d2.c.val‖ +
        ‖(⟨(M.add_rn d1.c.1 d2.c.1).val, (M.add_rn d1.c.2 d2.c.2).val⟩ : ℂ) - (d1.c.val + d2.c.val)‖ := by
      have : z + w - CF.val (M.add_rn d1.c.1 d2.c.1, M.add_rn d1.c.2 d2.c.2) =
          ((z - d1.c.val) + (w - d2.c.val)) -
          ((⟨(M.add_rn d1.c.1 d2.c.1).val, (M.add_rn d1.c.2 d2.c.2).val⟩ : ℂ) - (d1.c.val + d2.c.val)) := by
        simp [CF.val]; ring
      rw [this]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hc12 : 1 ≤ (1 + 32 * u) * (1 - u) := by
      have : (1 + 32 * u) * (1 - u) - 1 = u * (31 - 32 * u) := by ring
      nlinarith [u_pos, u_lt]
    have htiny : etaMin + (1 + 32 * u) * (etaMin / 2) ≤ (1 / 2 : ℝ) * (1 / 10 ^ 140) := by
      have h1 := mul_le_mul_of_nonneg_left (show 1 + 32 * u ≤ 2 by linarith [u_lt]) (show 0 ≤ etaMin / 2 by linarith [etaMin_pos])
      linarith [etaMin_le_floor_tiny]
    have hrmul : d1.r.val + d2.r.val ≤ (1 + 32 * u) * ((1 - u) * (d1.r.val + d2.r.val)) := by
      rw [← mul_assoc]
      calc d1.r.val + d2.r.val = 1 * (d1.r.val + d2.r.val) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hc12 (add_nonneg hr1_nn hr2_nn)
    have hrho_m : (1 + 32 * u) * ((1 - u) * (d1.r.val + d2.r.val) - etaMin / 2) ≤ (1 + 32 * u) * (M.add_rn d1.r d2.r).val :=
      mul_le_mul_of_nonneg_left hrho_lo (by linarith [u_pos])
    have hu35 : u * ‖CF.val (M.add_rn d1.c.1 d2.c.1, M.add_rn d1.c.2 d2.c.2)‖ ≤
        35 * u * ‖CF.val (M.add_rn d1.c.1 d2.c.1, M.add_rn d1.c.2 d2.c.2)‖ := by
      nlinarith [u_pos, norm_nonneg (CF.val (M.add_rn d1.c.1 d2.c.1, M.add_rn d1.c.2 d2.c.2))]
    linarith [htri, hzd, hwd, hc_err, hrmul, hrho_m, htiny, hu35]

  · rintro ⟨hc_fin, hr_fin, hcm⟩
    unfold Disc.sub at hc_fin hr_fin hcm ⊢
    obtain ⟨_, _, hc1_eq⟩ := rn_sub_fin hc_fin.1
    obtain ⟨_, _, hc2_eq⟩ := rn_sub_fin hc_fin.2
    have hrr_nn : 0 ≤ (M.add_rn d1.r d2.r).val := by
      by_cases h : (M.add_rn d1.r d2.r).IsFin
      · rw [(rn_add_fin h).2.2]; exact rn_nonneg (add_nonneg hr1_nn hr2_nn)
      · exact val_nonneg_of_not_isFin h
    have hrho_fin := (disc_mk'_spec M L hO s1 _ (M.add_rn d1.r d2.r) hc_fin hcm hrr_nn hr_fin).1
    have hrho_val : (M.add_rn d1.r d2.r).val = M.rn (d1.r.val + d2.r.val) := (rn_add_fin hrho_fin).2.2
    have hrho_lo : (1 - u) * (d1.r.val + d2.r.val) - etaMin / 2 ≤ (M.add_rn d1.r d2.r).val := by
      rw [hrho_val]
      have := rn_abs_sub_le M (d1.r.val + d2.r.val)
      rw [abs_of_nonneg (add_nonneg hr1_nn hr2_nn)] at this
      linarith [(abs_le.mp this).1]
    have hc_err : ‖(⟨(M.sub_rn d1.c.1 d2.c.1).val, (M.sub_rn d1.c.2 d2.c.2).val⟩ : ℂ) -
        (d1.c.val - d2.c.val)‖ ≤ u * ‖CF.val (M.sub_rn d1.c.1 d2.c.1, M.sub_rn d1.c.2 d2.c.2)‖ + etaMin := by
      have e1 := rn_add_abs_sub_le_rn M d1.c.1 d2.c.1.neg hc1.1
        (by obtain ⟨_, _, h⟩ := exists_finite_of_isFin hc2.1; rw [h]; trivial)
      have e2 := rn_add_abs_sub_le_rn M d1.c.2 d2.c.2.neg hc1.2
        (by obtain ⟨_, _, h⟩ := exists_finite_of_isFin hc2.2; rw [h]; trivial)
      have hneg1 : d2.c.1.neg.val = -d2.c.1.val := by cases d2.c.1 <;> simp [Float64Val.neg, Float64Val.val]
      have hneg2 : d2.c.2.neg.val = -d2.c.2.val := by cases d2.c.2 <;> simp [Float64Val.neg, Float64Val.val]
      rw [hneg1, ← sub_eq_add_neg, ← hc1_eq] at e1
      rw [hneg2, ← sub_eq_add_neg, ← hc2_eq] at e2
      have hsq : ‖(⟨(M.sub_rn d1.c.1 d2.c.1).val, (M.sub_rn d1.c.2 d2.c.2).val⟩ : ℂ) -
          (d1.c.val - d2.c.val)‖ ^ 2 ≤
          (u * ‖(⟨(M.sub_rn d1.c.1 d2.c.1).val, (M.sub_rn d1.c.2 d2.c.2).val⟩ : ℂ)‖) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        have h1 : ((M.sub_rn d1.c.1 d2.c.1).val - (d1.c.val.re - d2.c.val.re)) ^ 2 ≤
            (u * |(M.sub_rn d1.c.1 d2.c.1).val|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
        have h2 : ((M.sub_rn d1.c.2 d2.c.2).val - (d1.c.val.im - d2.c.val.im)) ^ 2 ≤
            (u * |(M.sub_rn d1.c.2 d2.c.2).val|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e2 2
        rw [mul_pow, sq_abs, pow_two, pow_two] at h1 h2
        linarith only [h1, h2]
      have hle := sq_le_sq.mp hsq
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity [u_pos])] at hle
      exact hle.trans (le_add_of_nonneg_right etaMin_pos.le)
    apply inDisc_of_mk'_bound M L hO s1 _ _ (z - w) hc_fin hcm hrr_nn hr_fin
    dsimp only [Disc.mk']
    have htri : ‖z - w - CF.val (M.sub_rn d1.c.1 d2.c.1, M.sub_rn d1.c.2 d2.c.2)‖ ≤
        ‖z - d1.c.val‖ + ‖w - d2.c.val‖ +
        ‖(⟨(M.sub_rn d1.c.1 d2.c.1).val, (M.sub_rn d1.c.2 d2.c.2).val⟩ : ℂ) - (d1.c.val - d2.c.val)‖ := by
      have : z - w - CF.val (M.sub_rn d1.c.1 d2.c.1, M.sub_rn d1.c.2 d2.c.2) =
          ((z - d1.c.val) - (w - d2.c.val)) -
          ((⟨(M.sub_rn d1.c.1 d2.c.1).val, (M.sub_rn d1.c.2 d2.c.2).val⟩ : ℂ) - (d1.c.val - d2.c.val)) := by
        simp [CF.val]; ring
      rw [this]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hc12 : 1 ≤ (1 + 32 * u) * (1 - u) := by
      have : (1 + 32 * u) * (1 - u) - 1 = u * (31 - 32 * u) := by ring
      nlinarith [u_pos, u_lt]
    have htiny : etaMin + (1 + 32 * u) * (etaMin / 2) ≤ (1 / 2 : ℝ) * (1 / 10 ^ 140) := by
      have h1 := mul_le_mul_of_nonneg_left (show 1 + 32 * u ≤ 2 by linarith [u_lt]) (show 0 ≤ etaMin / 2 by linarith [etaMin_pos])
      linarith [etaMin_le_floor_tiny]
    have hrmul : d1.r.val + d2.r.val ≤ (1 + 32 * u) * ((1 - u) * (d1.r.val + d2.r.val)) := by
      rw [← mul_assoc]
      calc d1.r.val + d2.r.val = 1 * (d1.r.val + d2.r.val) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hc12 (add_nonneg hr1_nn hr2_nn)
    have hrho_m : (1 + 32 * u) * ((1 - u) * (d1.r.val + d2.r.val) - etaMin / 2) ≤ (1 + 32 * u) * (M.add_rn d1.r d2.r).val :=
      mul_le_mul_of_nonneg_left hrho_lo (by linarith [u_pos])
    have hu35 : u * ‖CF.val (M.sub_rn d1.c.1 d2.c.1, M.sub_rn d1.c.2 d2.c.2)‖ ≤
        35 * u * ‖CF.val (M.sub_rn d1.c.1 d2.c.1, M.sub_rn d1.c.2 d2.c.2)‖ := by
      nlinarith [u_pos, norm_nonneg (CF.val (M.sub_rn d1.c.1 d2.c.1, M.sub_rn d1.c.2 d2.c.2))]
    linarith [htri, hzd, hwd, hc_err, hrmul, hrho_m, htiny, hu35]

  · rintro ⟨hc1m, hc2m, hprodm, hc_fin, hr_fin, hcm⟩
    unfold Disc.mul at hc_fin hr_fin hcm ⊢
    dsimp only at hc_fin hr_fin hcm ⊢
    set sa := cabs M L s2 d1.c
    set sb := cabs M L s3 d2.c
    set oneUp := M.add_rn float64One (toFloat M (1 / 10 ^ 14))
    set raw := M.mul_rn (M.add_rn (M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)) (M.mul_rn d1.r d2.r)) oneUp
    have hup_b := toFloat_one_add_tight M pow2_neg1022_le_1e14 (by norm_num : (1 : ℝ) / 10 ^ 14 ≤ 1 / 10 ^ 8)
    have hup_lo : 1 + 88 * u ≤ oneUp.val := by
      dsimp only [oneUp]
      have h1 := hup_b.2.1
      have h2 : (1 - u) * (1 + (1 - u) * (90 * u)) ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 14)) := by
        have hm := mul_le_mul_of_nonneg_left const_1e14_ge (by linarith only [u_lt] : 0 ≤ 1 - u)
        exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by linarith only [u_lt])
      exact (coeff_up_lo.trans h2).trans h1
    have hraw_nn : 0 ≤ raw.val := by
      by_cases h : raw.IsFin
      · obtain ⟨ht_fin, _, hraw_eq⟩ := rn_mul_fin h
        obtain ⟨ht12_fin, ht3_fin, ht_eq⟩ := rn_add_fin ht_fin
        obtain ⟨ht1_fin, ht2_fin, ht12_eq⟩ := rn_add_fin ht12_fin
        obtain ⟨hsa_fin, _, ht1_eq⟩ := rn_mul_fin ht1_fin
        obtain ⟨hsb_fin, _, ht2_eq⟩ := rn_mul_fin ht2_fin
        obtain ⟨_, _, ht3_eq⟩ := rn_mul_fin ht3_fin
        have hsa_b := cabs_of_fin M L hO s2 d1.c hc1 hc1m hsa_fin
        have hsb_b := cabs_of_fin M L hO s3 d2.c hc2 hc2m hsb_fin
        have hsa_nn : 0 ≤ sa.val := by
          rcases hc1_mon with hz1 | hge1
          · rw [hsa_b.1 hz1]
          · have hlo := (hsa_b.2.1 ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -300)).trans hge1)).1
            exact le_trans (mul_nonneg (by linarith only [u_lt]) (norm_nonneg _)) hlo
        have hsb_nn : 0 ≤ sb.val := by
          rcases hc2_mon with hz2 | hge2
          · rw [hsb_b.1 hz2]
          · have hlo := (hsb_b.2.1 ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -300)).trans hge2)).1
            exact le_trans (mul_nonneg (by linarith only [u_lt]) (norm_nonneg _)) hlo
        rw [hraw_eq]; apply rn_nonneg; apply mul_nonneg _ (by linarith only [hup_lo, u_pos])
        rw [ht_eq]; apply rn_nonneg; apply add_nonneg
        · rw [ht12_eq]; apply rn_nonneg; apply add_nonneg
          · rw [ht1_eq]; exact rn_nonneg (mul_nonneg hsa_nn hr2_nn)
          · rw [ht2_eq]; exact rn_nonneg (mul_nonneg hsb_nn hr1_nn)
        · rw [ht3_eq]; exact rn_nonneg (mul_nonneg hr1_nn hr2_nn)
      · exact val_nonneg_of_not_isFin h
    have hraw_fin := (disc_mk'_spec M L hO s4 _ raw hc_fin hcm hraw_nn hr_fin).1
    obtain ⟨ht_fin, _, hraw_eq⟩ := rn_mul_fin hraw_fin
    obtain ⟨ht12_fin, ht3_fin, ht_eq⟩ := rn_add_fin ht_fin
    obtain ⟨ht1_fin, ht2_fin, ht12_eq⟩ := rn_add_fin ht12_fin
    obtain ⟨hsa_fin, _, ht1_eq⟩ := rn_mul_fin ht1_fin
    obtain ⟨hsb_fin, _, ht2_eq⟩ := rn_mul_fin ht2_fin
    obtain ⟨_, _, ht3_eq⟩ := rn_mul_fin ht3_fin
    have hsa_b := cabs_of_fin M L hO s2 d1.c hc1 hc1m hsa_fin
    have hsb_b := cabs_of_fin M L hO s3 d2.c hc2 hc2m hsb_fin
    have hsa_lo : (1 - 5 * u) * ‖d1.c.val‖ ≤ sa.val := by
      rcases hc1_mon with hz1 | hge1
      · rw [hsa_b.1 hz1, hz1, norm_zero, mul_zero]
      · exact (hsa_b.2.1 ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -300)).trans hge1)).1
    have hsb_lo : (1 - 5 * u) * ‖d2.c.val‖ ≤ sb.val := by
      rcases hc2_mon with hz2 | hge2
      · rw [hsb_b.1 hz2, hz2, norm_zero, mul_zero]
      · exact (hsb_b.2.1 ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -300)).trans hge2)).1
    have hsa_nn : 0 ≤ sa.val := le_trans (mul_nonneg (by linarith only [u_lt]) (norm_nonneg _)) hsa_lo
    have hsb_nn : 0 ≤ sb.val := le_trans (mul_nonneg (by linarith only [u_lt]) (norm_nonneg _)) hsb_lo

    have hraw_lo : (1 + 70 * u) * (‖d1.c.val‖ * d2.r.val + ‖d2.c.val‖ * d1.r.val + d1.r.val * d2.r.val) -
        8 * etaMin ≤ raw.val := by
      have ht1_lo : (1 - 6 * u) * (‖d1.c.val‖ * d2.r.val) - etaMin / 2 ≤ (M.mul_rn sa d2.r).val := by
        rw [ht1_eq]
        have hrr := rn_abs_sub_le M (sa.val * d2.r.val)
        rw [abs_of_nonneg (mul_nonneg hsa_nn hr2_nn)] at hrr
        have h1 : (1 - u) * (sa.val * d2.r.val) - etaMin / 2 ≤ M.rn (sa.val * d2.r.val) := by
          linarith only [(abs_le.mp hrr).1]
        have h2 : (1 - u) * ((1 - 5 * u) * ‖d1.c.val‖ * d2.r.val) ≤ (1 - u) * (sa.val * d2.r.val) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsa_lo hr2_nn) (by linarith only [u_lt])
        have h3 : (1 - 6 * u) * (‖d1.c.val‖ * d2.r.val) ≤ (1 - u) * (1 - 5 * u) * (‖d1.c.val‖ * d2.r.val) :=
          mul_le_mul_of_nonneg_right coeff_1m_u_5 (mul_nonneg (norm_nonneg _) hr2_nn)
        linarith only [h1, h2, h3]
      have ht2_lo : (1 - 6 * u) * (‖d2.c.val‖ * d1.r.val) - etaMin / 2 ≤ (M.mul_rn sb d1.r).val := by
        rw [ht2_eq]
        have hrr := rn_abs_sub_le M (sb.val * d1.r.val)
        rw [abs_of_nonneg (mul_nonneg hsb_nn hr1_nn)] at hrr
        have h1 : (1 - u) * (sb.val * d1.r.val) - etaMin / 2 ≤ M.rn (sb.val * d1.r.val) := by
          linarith only [(abs_le.mp hrr).1]
        have h2 : (1 - u) * ((1 - 5 * u) * ‖d2.c.val‖ * d1.r.val) ≤ (1 - u) * (sb.val * d1.r.val) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsb_lo hr1_nn) (by linarith only [u_lt])
        have h3 : (1 - 6 * u) * (‖d2.c.val‖ * d1.r.val) ≤ (1 - u) * (1 - 5 * u) * (‖d2.c.val‖ * d1.r.val) :=
          mul_le_mul_of_nonneg_right coeff_1m_u_5 (mul_nonneg (norm_nonneg _) hr1_nn)
        linarith only [h1, h2, h3]
      have ht3_lo : (1 - u) * (d1.r.val * d2.r.val) - etaMin / 2 ≤ (M.mul_rn d1.r d2.r).val := by
        rw [ht3_eq]
        have hrr := rn_abs_sub_le M (d1.r.val * d2.r.val)
        rw [abs_of_nonneg (mul_nonneg hr1_nn hr2_nn)] at hrr
        linarith only [(abs_le.mp hrr).1]
      set R := ‖d1.c.val‖ * d2.r.val + ‖d2.c.val‖ * d1.r.val + d1.r.val * d2.r.val
      have hR_nn : 0 ≤ R := by positivity [hr1_nn, hr2_nn]
      have ht12_lo : (1 - 7 * u) * (‖d1.c.val‖ * d2.r.val + ‖d2.c.val‖ * d1.r.val) - 2 * etaMin ≤
          (M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)).val := by
        rw [ht12_eq]
        have hsum_nn : 0 ≤ (M.mul_rn sa d2.r).val + (M.mul_rn sb d1.r).val :=
          add_nonneg (by rw [ht1_eq]; exact rn_nonneg (mul_nonneg hsa_nn hr2_nn))
            (by rw [ht2_eq]; exact rn_nonneg (mul_nonneg hsb_nn hr1_nn))
        have hrr := rn_abs_sub_le M ((M.mul_rn sa d2.r).val + (M.mul_rn sb d1.r).val)
        rw [abs_of_nonneg hsum_nn] at hrr
        have h1 : (1 - u) * ((M.mul_rn sa d2.r).val + (M.mul_rn sb d1.r).val) - etaMin / 2 ≤
            M.rn ((M.mul_rn sa d2.r).val + (M.mul_rn sb d1.r).val) := by linarith only [(abs_le.mp hrr).1]
        have h2 : (1 - u) * ((1 - 6 * u) * (‖d1.c.val‖ * d2.r.val + ‖d2.c.val‖ * d1.r.val) - etaMin) ≤
            (1 - u) * ((M.mul_rn sa d2.r).val + (M.mul_rn sb d1.r).val) :=
          mul_le_mul_of_nonneg_left (by linarith only [ht1_lo, ht2_lo]) (by linarith only [u_lt])
        have h3 := mul_le_mul_of_nonneg_right coeff_1m_u_6 (add_nonneg (mul_nonneg (norm_nonneg d1.c.val) hr2_nn)
          (mul_nonneg (norm_nonneg d2.c.val) hr1_nn))
        have he : (1 - u) * etaMin ≤ etaMin := by
          calc (1 - u) * etaMin ≤ 1 * etaMin := mul_le_mul_of_nonneg_right (by linarith only [u_pos]) etaMin_pos.le
            _ = etaMin := one_mul _
        linarith only [h1, h2, h3, he, etaMin_pos]
      have ht_lo : (1 - 8 * u) * R - 4 * etaMin ≤
          (M.add_rn (M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)) (M.mul_rn d1.r d2.r)).val := by
        rw [ht_eq]
        have hsum_nn : 0 ≤ (M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)).val + (M.mul_rn d1.r d2.r).val := by
          apply add_nonneg
          · rw [ht12_eq]; apply rn_nonneg; apply add_nonneg
            · rw [ht1_eq]; exact rn_nonneg (mul_nonneg hsa_nn hr2_nn)
            · rw [ht2_eq]; exact rn_nonneg (mul_nonneg hsb_nn hr1_nn)
          · rw [ht3_eq]; exact rn_nonneg (mul_nonneg hr1_nn hr2_nn)
        have hrr := rn_abs_sub_le M ((M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)).val + (M.mul_rn d1.r d2.r).val)
        rw [abs_of_nonneg hsum_nn] at hrr
        have h1 : (1 - u) * ((M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)).val + (M.mul_rn d1.r d2.r).val) - etaMin / 2 ≤
            M.rn ((M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)).val + (M.mul_rn d1.r d2.r).val) := by linarith only [(abs_le.mp hrr).1]
        have ht3_lo' : (1 - 7 * u) * (d1.r.val * d2.r.val) - etaMin / 2 ≤ (M.mul_rn d1.r d2.r).val := by
          have : (1 - 7 * u) * (d1.r.val * d2.r.val) ≤ (1 - u) * (d1.r.val * d2.r.val) :=
            mul_le_mul_of_nonneg_right (by linarith only [u_pos]) (mul_nonneg hr1_nn hr2_nn)
          linarith only [ht3_lo, this]
        have h2 : (1 - u) * ((1 - 7 * u) * R - 3 * etaMin) ≤
            (1 - u) * ((M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)).val + (M.mul_rn d1.r d2.r).val) :=
          mul_le_mul_of_nonneg_left (by dsimp only [R]; linarith only [ht12_lo, ht3_lo', etaMin_pos]) (by linarith only [u_lt])
        have h3 := mul_le_mul_of_nonneg_right coeff_1m_u_7 hR_nn
        have he : (1 - u) * (3 * etaMin) ≤ 3 * etaMin := by
          calc (1 - u) * (3 * etaMin) ≤ 1 * (3 * etaMin) := mul_le_mul_of_nonneg_right (by linarith only [u_pos]) (by linarith only [etaMin_pos])
            _ = 3 * etaMin := one_mul _
        linarith only [h1, h2, h3, he, etaMin_pos]
      rw [hraw_eq]
      have htv_nn : 0 ≤ (M.add_rn (M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)) (M.mul_rn d1.r d2.r)).val := by
        rw [ht_eq]; apply rn_nonneg; apply add_nonneg
        · rw [ht12_eq]; apply rn_nonneg; apply add_nonneg
          · rw [ht1_eq]; exact rn_nonneg (mul_nonneg hsa_nn hr2_nn)
          · rw [ht2_eq]; exact rn_nonneg (mul_nonneg hsb_nn hr1_nn)
        · rw [ht3_eq]; exact rn_nonneg (mul_nonneg hr1_nn hr2_nn)
      have hrr := rn_abs_sub_le M ((M.add_rn (M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)) (M.mul_rn d1.r d2.r)).val * oneUp.val)
      rw [abs_of_nonneg (mul_nonneg htv_nn (by linarith only [hup_lo, u_pos]))] at hrr
      have h1 : (1 - u) * ((M.add_rn (M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)) (M.mul_rn d1.r d2.r)).val * oneUp.val) - etaMin / 2 ≤
          M.rn ((M.add_rn (M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)) (M.mul_rn d1.r d2.r)).val * oneUp.val) := by linarith only [(abs_le.mp hrr).1]
      have h2 : ((1 - 8 * u) * R - 4 * etaMin) * oneUp.val ≤
          (M.add_rn (M.add_rn (M.mul_rn sa d2.r) (M.mul_rn sb d1.r)) (M.mul_rn d1.r d2.r)).val * oneUp.val :=
        mul_le_mul_of_nonneg_right ht_lo (by linarith only [hup_lo, u_pos])
      have h4 : (1 + 70 * u) * R ≤ (1 - u) * (1 - 8 * u) * oneUp.val * R := by
        have hm : (1 - u) * (1 + 88 * u) * (1 - 8 * u) ≤ (1 - u) * oneUp.val * (1 - 8 * u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup_lo (by linarith only [u_lt])) (by linarith only [u_lt])
        have h' : 1 + 70 * u ≤ (1 - u) * (1 - 8 * u) * oneUp.val := by linarith only [coeff_mul_9, hm]
        exact mul_le_mul_of_nonneg_right h' hR_nn
      have hup1 : oneUp.val ≤ 1.001 := hup_b.2.2.trans (by
        have h1e : (1 + u) * (1 / 10 ^ 14) ≤ 2 / 10 ^ 14 := by linarith only [u_lt]
        have h2e : (1 + u) * (1 + (1 + u) * (1 / 10 ^ 14)) ≤ (1 + u) * (1 + 2 / 10 ^ 14) :=
          mul_le_mul_of_nonneg_left (by linarith only [h1e]) (by linarith only [u_pos])
        linarith only [h2e, u_lt])
      have he : (1 - u) * (4 * etaMin * oneUp.val) ≤ 8 * etaMin - etaMin / 2 := by
        have hnn : 0 ≤ 4 * etaMin * oneUp.val := mul_nonneg (by linarith only [etaMin_pos]) (by linarith only [hup_lo, u_pos])
        have hstep1 : (1 - u) * (4 * etaMin * oneUp.val) ≤ 1 * (4 * etaMin * oneUp.val) :=
          mul_le_mul_of_nonneg_right (by linarith only [u_pos]) hnn
        have hstep2 : 4 * etaMin * oneUp.val ≤ 4 * etaMin * 1.001 :=
          mul_le_mul_of_nonneg_left hup1 (by linarith only [etaMin_pos])
        linarith only [hstep1, hstep2, etaMin_pos]
      have h5 := mul_le_mul_of_nonneg_left h2 (by linarith only [u_lt] : 0 ≤ 1 - u)
      linarith only [h1, h5, h4, he]

    set c' := libCValue2 M (L.cmul s1) d1.c d2.c
    have hc'_err : ‖c'.val - d1.c.val * d2.c.val‖ ≤ 7 * u * ‖c'.val‖ + (2 : ℝ) ^ (-998 : ℤ) := by
      obtain ⟨x1, hx1, hx1_eq⟩ := exists_finite_of_isFin hc1.1
      obtain ⟨y1, hy1, hy1_eq⟩ := exists_finite_of_isFin hc1.2
      obtain ⟨x2, hx2, hx2_eq⟩ := exists_finite_of_isFin hc2.1
      obtain ⟨y2, hy2, hy2_eq⟩ := exists_finite_of_isFin hc2.2
      have hv1 : d1.c.val = ⟨x1, y1⟩ := by simp [CF.val, hx1_eq, hy1_eq, Float64Val.val]
      have hv2 : d2.c.val = ⟨x2, y2⟩ := by simp [CF.val, hx2_eq, hy2_eq, Float64Val.val]
      have hc'_eq : c' = (toFloat M (L.cmul s1 d1.c.val d2.c.val).re, toFloat M (L.cmul s1 d1.c.val d2.c.val).im) := by
        simp [c', libCValue2, hx1_eq, hy1_eq, hx2_eq, hy2_eq, hv1, hv2]
      rw [hc'_eq] at hc_fin ⊢
      have hcmul := out10_cmul hO s1 d1.c.val d2.c.val
      by_cases h0 : ‖d1.c.val * d2.c.val‖ = 0
      · have hz12 : d1.c.val * d2.c.val = 0 := norm_eq_zero.mp h0
        have hl0 : L.cmul s1 d1.c.val d2.c.val = 0 := hcmul.1 hz12
        rw [hl0] at hc_fin ⊢
        rw [hz12]
        have hr0 : M.rn 0 = 0 := (rnd_01 M).1.2.2.1 0 isFloat64_zero.1
        have htf0 : (toFloat M 0).val = 0 := by
          dsimp only [Disc.mk'] at hc_fin
          have := toFloat_fin_val (show (toFloat M 0).IsFin by simpa using hc_fin.1)
          rw [this, hr0]
        simp [CF.val, htf0, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
      · have hpos : 0 < ‖d1.c.val * d2.c.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        by_cases hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖d1.c.val * d2.c.val‖
        · have herr := hcmul.2.1 hge hprodm
          have h1 := complex_rn_err_of_rel M (L.cmul s1 d1.c.val d2.c.val) (d1.c.val * d2.c.val) 4
            (by norm_num) (by linarith only [u_lt]) herr hc_fin.1 hc_fin.2
          set X := ‖d1.c.val * d2.c.val‖
          set Y := ‖(⟨(toFloat M (L.cmul s1 d1.c.val d2.c.val).re).val, (toFloat M (L.cmul s1 d1.c.val d2.c.val).im).val⟩ : ℂ)‖
          have hlo : (1 - 6 * u) * X - etaMin ≤ Y := by
            have hn := norm_sub_norm_le (d1.c.val * d2.c.val)
              (⟨(toFloat M (L.cmul s1 d1.c.val d2.c.val).re).val, (toFloat M (L.cmul s1 d1.c.val d2.c.val).im).val⟩ : ℂ)
            rw [norm_sub_rev] at hn
            linarith only [hn, h1]
          have he : etaMin ≤ (2 : ℝ) ^ (-999 : ℤ) := etaMin_le_pow2_neg999
          have h2999 : 2 * (2 : ℝ) ^ (-999 : ℤ) = (2 : ℝ) ^ (-998 : ℤ) := by
            rw [show (-998 : ℤ) = 1 + (-999) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          have hc67 : 6 ≤ 7 * (1 - 6 * u) := by linarith only [u_lt]
          have hX : 6 * u * X ≤ 7 * u * (Y + etaMin) := by
            have hm1 : 6 * u * X ≤ 7 * (1 - 6 * u) * u * X := by
              calc 6 * u * X = 6 * (u * X) := by ring
                _ ≤ 7 * (1 - 6 * u) * (u * X) := mul_le_mul_of_nonneg_right hc67 (mul_nonneg u_pos.le (norm_nonneg _))
                _ = _ := by ring
            have hm2 : 7 * u * ((1 - 6 * u) * X) ≤ 7 * u * (Y + etaMin) :=
              mul_le_mul_of_nonneg_left (by linarith only [hlo]) (by linarith only [u_pos])
            linarith only [hm1, hm2]
          have hue : 7 * u * etaMin ≤ etaMin := by
            calc 7 * u * etaMin ≤ 1 * etaMin := mul_le_mul_of_nonneg_right (by linarith only [u_lt]) etaMin_pos.le
              _ = etaMin := one_mul _
          change ‖(⟨(toFloat M (L.cmul s1 d1.c.val d2.c.val).re).val, (toFloat M (L.cmul s1 d1.c.val d2.c.val).im).val⟩ : ℂ) -
              d1.c.val * d2.c.val‖ ≤ 7 * u * Y + (2 : ℝ) ^ (-998 : ℤ)
          linarith only [h1, hX, hue, he, h2999]
        · push Not at hge
          have hsm := hcmul.2.2 hpos hge
          have h1 := complex_rn_err M (L.cmul s1 d1.c.val d2.c.val) hc_fin.1 hc_fin.2
          set w' : ℂ := ⟨(toFloat M (L.cmul s1 d1.c.val d2.c.val).re).val, (toFloat M (L.cmul s1 d1.c.val d2.c.val).im).val⟩
          have h1' : ‖w' - L.cmul s1 d1.c.val d2.c.val‖ ≤ u * ‖L.cmul s1 d1.c.val d2.c.val‖ + etaMin := h1
          have h2 : ‖w' - d1.c.val * d2.c.val‖ ≤
              ‖w' - L.cmul s1 d1.c.val d2.c.val‖ + ‖L.cmul s1 d1.c.val d2.c.val‖ + ‖d1.c.val * d2.c.val‖ :=
            (norm_sub_le_norm_sub_add_norm_sub _ (L.cmul s1 d1.c.val d2.c.val) _).trans
              (by rw [add_assoc]; exact add_le_add le_rfl (norm_sub_le _ _))
          have h3 : (1 + u) * (2 : ℝ) ^ (-1000 : ℤ) + etaMin + (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-998 : ℤ) := by
            have hA : etaMin ≤ (2 : ℝ) ^ (-1000 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1074 : ℤ) ≤ -1000)
            have hB := pow2_neg1022_le_pow2_neg1000
            have hC : (2 : ℝ) ^ (-998 : ℤ) = 4 * (2 : ℝ) ^ (-1000 : ℤ) := by
              rw [show (-998 : ℤ) = 2 + (-1000) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            have hpos1000 : (0 : ℝ) ≤ (2 : ℝ) ^ (-1000 : ℤ) := by positivity
            have hu1000 : u * (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
              calc u * (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 * (2 : ℝ) ^ (-1000 : ℤ) :=
                    mul_le_mul_of_nonneg_right (by linarith only [u_lt]) hpos1000
                _ = _ := one_mul _
            linarith only [hA, hB, hC, hu1000]
          have h4 : u * ‖L.cmul s1 d1.c.val d2.c.val‖ ≤ u * (2 : ℝ) ^ (-1000 : ℤ) :=
            mul_le_mul_of_nonneg_left hsm.le u_pos.le
          have h5 : 0 ≤ 7 * u * ‖w'‖ := mul_nonneg (mul_nonneg (by norm_num) u_pos.le) (norm_nonneg _)
          change ‖w' - d1.c.val * d2.c.val‖ ≤ 7 * u * ‖w'‖ + (2 : ℝ) ^ (-998 : ℤ)
          linarith only [h1', h2, h3, h4, h5, hsm, hge]
    apply inDisc_of_mk'_bound M L hO s4 c' raw (z * w) hc_fin hcm hraw_nn hr_fin
    have hpert : ‖z * w - d1.c.val * d2.c.val‖ ≤
        ‖d1.c.val‖ * d2.r.val + ‖d2.c.val‖ * d1.r.val + d1.r.val * d2.r.val := by
      have : z * w - d1.c.val * d2.c.val =
          d1.c.val * (w - d2.c.val) + d2.c.val * (z - d1.c.val) + (z - d1.c.val) * (w - d2.c.val) := by ring
      rw [this]
      calc ‖d1.c.val * (w - d2.c.val) + d2.c.val * (z - d1.c.val) + (z - d1.c.val) * (w - d2.c.val)‖
          ≤ ‖d1.c.val‖ * ‖w - d2.c.val‖ + ‖d2.c.val‖ * ‖z - d1.c.val‖ + ‖z - d1.c.val‖ * ‖w - d2.c.val‖ :=
            (norm_add_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (by rw [norm_mul, norm_mul])) (by rw [norm_mul]))
        _ ≤ _ := add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hwd (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hzd (norm_nonneg _)))
            (mul_le_mul hzd hwd (norm_nonneg _) hr1_nn)
    have htiny : (2 : ℝ) ^ (-998 : ℤ) + (1 + 32 * u) * (8 * etaMin) ≤ (1 / 2 : ℝ) * (1 / 10 ^ 140) := by
      have h1 : (2 : ℝ) ^ (-998 : ℤ) ≤ (1 / 100 : ℝ) * (1 / 10 ^ 140) :=
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-998 : ℤ) ≤ -980)).trans pow2_neg980_le_floor
      have h2 : (1 + 32 * u) * (8 * etaMin) ≤ 2 * (8 * etaMin) :=
        mul_le_mul_of_nonneg_right (by linarith only [u_lt]) (by linarith only [etaMin_pos])
      linarith only [h1, h2, etaMin_le_floor_tiny]
    have hcoef : 1 ≤ (1 + 32 * u) * (1 + 70 * u) := by nlinarith only [u_pos]
    have htri := norm_sub_le_norm_sub_add_norm_sub (z * w) (d1.c.val * d2.c.val) c'.val
    rw [norm_sub_rev (d1.c.val * d2.c.val) c'.val] at htri
    set R := ‖d1.c.val‖ * d2.r.val + ‖d2.c.val‖ * d1.r.val + d1.r.val * d2.r.val
    have hR_nn : 0 ≤ R := add_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) hr2_nn) (mul_nonneg (norm_nonneg _) hr1_nn)) (mul_nonneg hr1_nn hr2_nn)
    have hA : R ≤ (1 + 32 * u) * ((1 + 70 * u) * R) := by
      have := mul_le_mul_of_nonneg_right hcoef hR_nn
      linarith only [this]
    have hB : 7 * u * ‖c'.val‖ ≤ 35 * u * ‖c'.val‖ := by
      have := mul_le_mul_of_nonneg_right (show 7 * u ≤ 35 * u by linarith only [u_pos]) (norm_nonneg c'.val)
      linarith only [this]
    have hC := mul_le_mul_of_nonneg_left hraw_lo (by linarith only [u_pos] : 0 ≤ 1 + 32 * u)
    linarith only [htri, hpert, hc'_err, hA, hB, hC, htiny]

private lemma rnd_361_mulReal
    (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (s1 : ℕ) (d1 : Disc) (z : ℂ) (o : ℝ) (oh : Float64Val)
    (hmc1 : Rnd4cA.DiscMonCentre d1) (hz : d1.InDisc z) :
    Rnd4cA.RealFactorMon oh → |oh.val - o| ≤ 3 * u * |o| →
      (d1.mulReal M L s1 oh).c.IsFin ∧ (d1.mulReal M L s1 oh).r.IsFin ∧
      ‖(d1.mulReal M L s1 oh).c.val‖ ≤ omegaMax →
      (d1.mulReal M L s1 oh).InDisc (z * (o : ℂ)) := by
  obtain ⟨hc1, hr1, hr1_nn, hc1_mon⟩ := hmc1
  obtain ⟨_, _, hzd⟩ := hz
  rintro ⟨hoh_fin, hoh_mon⟩ ho ⟨hc_fin, hr_fin, hcm⟩
  unfold Disc.mulReal at hc_fin hr_fin hcm ⊢
  dsimp only at hc_fin hr_fin hcm ⊢
  set oneUp := M.add_rn float64One (toFloat M (1 / 10 ^ 14))
  set raw := M.mul_rn (M.mul_rn d1.r oh.abs) oneUp
  have hup_b := toFloat_one_add_tight M pow2_neg1022_le_1e14 (by norm_num : (1 : ℝ) / 10 ^ 14 ≤ 1 / 10 ^ 8)
  have hup_lo : 1 + 88 * u ≤ oneUp.val := by
    dsimp only [oneUp]
    have h1 := hup_b.2.1
    have h2 : (1 - u) * (1 + (1 - u) * (90 * u)) ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 14)) := by
      have hm := mul_le_mul_of_nonneg_left const_1e14_ge (by linarith only [u_lt] : 0 ≤ 1 - u)
      exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by linarith only [u_lt])
    exact (coeff_up_lo.trans h2).trans h1
  have hoh_abs_fin : oh.abs.IsFin := by cases oh <;> simp [Float64Val.abs, Float64Val.IsFin] at hoh_fin ⊢
  have hoh_abs_val : oh.abs.val = |oh.val| := by cases oh <;> simp [Float64Val.abs, Float64Val.val]
  have hraw_nn : 0 ≤ raw.val := by
    by_cases h : raw.IsFin
    · obtain ⟨ht_fin, _, hraw_eq⟩ := rn_mul_fin h
      obtain ⟨_, _, ht_eq⟩ := rn_mul_fin ht_fin
      rw [hraw_eq]; apply rn_nonneg; apply mul_nonneg _ (by linarith [hup_lo, u_pos])
      rw [ht_eq, hoh_abs_val]; exact rn_nonneg (mul_nonneg hr1_nn (abs_nonneg _))
    · exact val_nonneg_of_not_isFin h
  have hraw_fin := (disc_mk'_spec M L hO s1 _ raw hc_fin hcm hraw_nn hr_fin).1
  obtain ⟨ht_fin, _, hraw_eq⟩ := rn_mul_fin hraw_fin
  obtain ⟨_, _, ht_eq⟩ := rn_mul_fin ht_fin
  have hoh_lo : (1 - 3 * u) * |o| ≤ |oh.val| := by
    have h := abs_sub_abs_le_abs_sub o oh.val; rw [abs_sub_comm] at h; linarith only [h, ho]
  have ho_le : |o| ≤ (1 + 4 * u) * |oh.val| := by
    have h1 : 1 ≤ (1 - 3 * u) * (1 + 4 * u) := by
      have : (1 - 3 * u) * (1 + 4 * u) - 1 = u * (1 - 12 * u) := by ring
      have h2 := mul_nonneg u_pos.le (show 0 ≤ 1 - 12 * u by linarith only [u_lt])
      linarith only [this, h2]
    have h2 := mul_le_mul_of_nonneg_left hoh_lo (by linarith only [u_pos] : 0 ≤ 1 + 4 * u)
    have h3 := mul_le_mul_of_nonneg_right h1 (abs_nonneg o)
    linarith only [h2, h3]
  have ho_diff : |oh.val - o| ≤ 4 * u * |oh.val| := by
    have hc : 3 * (1 + 4 * u) ≤ 4 := by linarith only [u_lt]
    calc |oh.val - o| ≤ 3 * u * |o| := ho
      _ ≤ 3 * u * ((1 + 4 * u) * |oh.val|) := mul_le_mul_of_nonneg_left ho_le (by linarith only [u_pos])
      _ = 3 * (1 + 4 * u) * (u * |oh.val|) := by ring
      _ ≤ 4 * (u * |oh.val|) := mul_le_mul_of_nonneg_right hc (mul_nonneg u_pos.le (abs_nonneg _))
      _ = 4 * u * |oh.val| := by ring
  have hraw_lo : (1 + 80 * u) * (d1.r.val * |oh.val|) - 3 * etaMin ≤ raw.val := by
    have ht_lo : (1 - u) * (d1.r.val * |oh.val|) - etaMin / 2 ≤ (M.mul_rn d1.r oh.abs).val := by
      rw [ht_eq, hoh_abs_val]
      have h := rn_abs_sub_le M (d1.r.val * |oh.val|)
      rw [abs_of_nonneg (mul_nonneg hr1_nn (abs_nonneg _))] at h; linarith only [(abs_le.mp h).1]
    rw [hraw_eq]
    have htv_nn : 0 ≤ (M.mul_rn d1.r oh.abs).val := by
      rw [ht_eq, hoh_abs_val]; exact rn_nonneg (mul_nonneg hr1_nn (abs_nonneg _))
    have hrr := rn_abs_sub_le M ((M.mul_rn d1.r oh.abs).val * oneUp.val)
    rw [abs_of_nonneg (mul_nonneg htv_nn (by linarith only [hup_lo, u_pos]))] at hrr
    have hc : 1 + 80 * u ≤ (1 - u) * (1 + 88 * u) * (1 - u) := by
      have h1 : 1 - 2 * u ≤ (1 - u) * (1 - u) := by
        have : (1 - u) * (1 - u) - (1 - 2 * u) = u ^ 2 := by ring
        linarith only [this, sq_nonneg u]
      have h2 : 1 + 80 * u ≤ (1 - 2 * u) * (1 + 88 * u) := by
        have : (1 - 2 * u) * (1 + 88 * u) - (1 + 80 * u) = u * (6 - 176 * u) := by ring
        have h3 := mul_nonneg u_pos.le (show 0 ≤ 6 - 176 * u by linarith only [u_lt])
        linarith only [this, h3]
      have hm := mul_le_mul_of_nonneg_right h1 (by linarith only [u_pos] : 0 ≤ 1 + 88 * u)
      linarith only [h2, hm]
    have hup_hi : oneUp.val ≤ 2 := hup_b.2.2.trans (by
      have h1e : (1 : ℝ) / 10 ^ 14 ≤ 1 / 2 := by norm_num
      have h2e : (1 + u) * (1 + (1 + u) * (1 / 10 ^ 14)) ≤ (1 + u) * (1 + (1 + u) * (1 / 2)) := by
        have hm := mul_le_mul_of_nonneg_left h1e (by linarith only [u_pos] : 0 ≤ 1 + u)
        exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by linarith only [u_pos])
      exact h2e.trans coeff_one_add_le2)
    have h1 : (1 - u) * ((M.mul_rn d1.r oh.abs).val * oneUp.val) - etaMin / 2 ≤
        M.rn ((M.mul_rn d1.r oh.abs).val * oneUp.val) := by linarith only [(abs_le.mp hrr).1]
    have h2 : (1 - u) * (((1 - u) * (d1.r.val * |oh.val|) - etaMin / 2) * oneUp.val) ≤
        (1 - u) * ((M.mul_rn d1.r oh.abs).val * oneUp.val) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_lo (by linarith only [hup_lo, u_pos])) (by linarith only [u_lt])
    have h3 : (1 + 80 * u) * (d1.r.val * |oh.val|) ≤
        (1 - u) * (1 - u) * oneUp.val * (d1.r.val * |oh.val|) := by
      have hm : (1 - u) * (1 + 88 * u) * (1 - u) ≤ (1 - u) * oneUp.val * (1 - u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup_lo (by linarith only [u_lt])) (by linarith only [u_lt])
      exact mul_le_mul_of_nonneg_right (by linarith only [hc, hm]) (mul_nonneg hr1_nn (abs_nonneg _))
    have he : (1 - u) * (etaMin / 2 * oneUp.val) ≤ etaMin := by
      have hm1 : (1 - u) * (etaMin / 2 * oneUp.val) ≤ 1 * (etaMin / 2 * 2) :=
        mul_le_mul (by linarith only [u_pos]) (mul_le_mul_of_nonneg_left hup_hi (by linarith only [etaMin_pos]))
          (mul_nonneg (by linarith only [etaMin_pos]) (by linarith only [hup_lo, u_pos])) (by norm_num)
      linarith only [hm1]
    linarith only [h1, h2, h3, he, etaMin_pos]
  obtain ⟨_, _, hc1_eq⟩ := rn_mul_fin hc_fin.1
  obtain ⟨_, _, hc2_eq⟩ := rn_mul_fin hc_fin.2
  have hmul_err : ‖CF.val (M.mul_rn d1.c.1 oh, M.mul_rn d1.c.2 oh) - d1.c.val * (oh.val : ℂ)‖ ≤
      2 * u * ‖CF.val (M.mul_rn d1.c.1 oh, M.mul_rn d1.c.2 oh)‖ + 2 * etaMin := by
    have e1 := rn_abs_sub_le_two_u_rn M (d1.c.1.val * oh.val)
    have e2 := rn_abs_sub_le_two_u_rn M (d1.c.2.val * oh.val)
    rw [← hc1_eq] at e1; rw [← hc2_eq] at e2
    have hsq : ‖CF.val (M.mul_rn d1.c.1 oh, M.mul_rn d1.c.2 oh) - d1.c.val * (oh.val : ℂ)‖ ^ 2 ≤
        (2 * u * ‖CF.val (M.mul_rn d1.c.1 oh, M.mul_rn d1.c.2 oh)‖ + 2 * etaMin) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [CF.val, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
      set a := (M.mul_rn d1.c.1 oh).val
      set b := (M.mul_rn d1.c.2 oh).val
      set N := ‖(⟨a, b⟩ : ℂ)‖
      have h1 : (a - d1.c.1.val * oh.val) ^ 2 ≤ (2 * u * |a| + etaMin) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
      have h2 : (b - d1.c.2.val * oh.val) ^ 2 ≤ (2 * u * |b| + etaMin) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e2 2
      have hn : N ^ 2 = |a| ^ 2 + |b| ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq_abs]; ring
      have hab : |a| + |b| ≤ 2 * N := by
        have hra : |a| ≤ N := Complex.abs_re_le_norm (⟨a, b⟩ : ℂ)
        have hib : |b| ≤ N := Complex.abs_im_le_norm (⟨a, b⟩ : ℂ)
        linarith only [hra, hib]
      have hsum_sq : (a - d1.c.1.val * oh.val) ^ 2 + (b - d1.c.2.val * oh.val) ^ 2 ≤
          4 * u ^ 2 * (|a| ^ 2 + |b| ^ 2) + 4 * u * etaMin * (|a| + |b|) + 2 * etaMin ^ 2 := by
        linarith only [h1, h2]
      have hcross : 4 * u * etaMin * (|a| + |b|) ≤ 4 * u * etaMin * (2 * N) :=
        mul_le_mul_of_nonneg_left hab (mul_nonneg (mul_nonneg (by norm_num) u_pos.le) etaMin_pos.le)
      have he2 : 2 * etaMin ^ 2 ≤ 4 * etaMin ^ 2 := by linarith only [sq_nonneg etaMin]
      have hgoal : 4 * u ^ 2 * N ^ 2 + 4 * u * etaMin * (2 * N) + 4 * etaMin ^ 2 = (2 * u * N + 2 * etaMin) ^ 2 := by ring
      have hsq_eq : (a - d1.c.1.val * oh.val) * (a - d1.c.1.val * oh.val) +
          (b - d1.c.2.val * oh.val) * (b - d1.c.2.val * oh.val) =
          (a - d1.c.1.val * oh.val) ^ 2 + (b - d1.c.2.val * oh.val) ^ 2 := by ring
      rw [hsq_eq]
      change (a - d1.c.1.val * oh.val) ^ 2 + (b - d1.c.2.val * oh.val) ^ 2 ≤ (2 * u * N + 2 * etaMin) ^ 2
      rw [← hgoal, hn]; linarith only [hsum_sq, hcross, he2]
    have hle := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity [u_pos, etaMin_pos])] at hle
  have hc'_err : ‖CF.val (M.mul_rn d1.c.1 oh, M.mul_rn d1.c.2 oh) - d1.c.val * (o : ℂ)‖ ≤
      8 * u * ‖CF.val (M.mul_rn d1.c.1 oh, M.mul_rn d1.c.2 oh)‖ + 12 * etaMin := by
    set N := ‖CF.val (M.mul_rn d1.c.1 oh, M.mul_rn d1.c.2 oh)‖
    have hN_nn : 0 ≤ N := norm_nonneg _
    have hnorm_coh : ‖d1.c.val * (oh.val : ℂ)‖ ≤ (1 + 2 * u) * N + 2 * etaMin := by
      have hn := norm_sub_norm_le (d1.c.val * (oh.val : ℂ)) (CF.val (M.mul_rn d1.c.1 oh, M.mul_rn d1.c.2 oh))
      rw [norm_sub_rev] at hn; linarith only [hn, hmul_err]
    have hdiff_oh : ‖d1.c.val * (oh.val : ℂ) - d1.c.val * (o : ℂ)‖ ≤ 4 * u * ‖d1.c.val * (oh.val : ℂ)‖ := by
      rw [← mul_sub, norm_mul, show (oh.val : ℂ) - (o : ℂ) = ((oh.val - o : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖d1.c.val‖ * |oh.val - o| ≤ ‖d1.c.val‖ * (4 * u * |oh.val|) :=
            mul_le_mul_of_nonneg_left ho_diff (norm_nonneg _)
        _ = 4 * u * (‖d1.c.val‖ * |oh.val|) := by ring
    have htri := norm_sub_le_norm_sub_add_norm_sub (CF.val (M.mul_rn d1.c.1 oh, M.mul_rn d1.c.2 oh))
      (d1.c.val * (oh.val : ℂ)) (d1.c.val * (o : ℂ))
    have hstep1 : 4 * u * ‖d1.c.val * (oh.val : ℂ)‖ ≤ 4 * u * ((1 + 2 * u) * N + 2 * etaMin) :=
      mul_le_mul_of_nonneg_left hnorm_coh (by linarith only [u_pos])
    have hstep2 : 4 * (1 + 2 * u) ≤ 6 := by linarith only [u_lt]
    have hstep3 : 4 * u * (1 + 2 * u) * N ≤ 6 * u * N := by
      calc 4 * u * (1 + 2 * u) * N = 4 * (1 + 2 * u) * (u * N) := by ring
        _ ≤ 6 * (u * N) := mul_le_mul_of_nonneg_right hstep2 (mul_nonneg u_pos.le hN_nn)
        _ = 6 * u * N := by ring
    have hstep4 : 8 * u * etaMin ≤ 10 * etaMin :=
      mul_le_mul_of_nonneg_right (by linarith only [u_lt]) etaMin_pos.le
    linarith only [htri, hmul_err, hdiff_oh, hstep1, hstep3, hstep4]
  apply inDisc_of_mk'_bound M L hO s1 _ _ (z * (o : ℂ)) hc_fin hcm hraw_nn hr_fin
  have hpert : ‖z * (o : ℂ) - d1.c.val * (o : ℂ)‖ ≤ d1.r.val * |o| := by
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hzd (abs_nonneg o)
  have htri := norm_sub_le_norm_sub_add_norm_sub (z * (o : ℂ)) (d1.c.val * (o : ℂ))
    (CF.val (M.mul_rn d1.c.1 oh, M.mul_rn d1.c.2 oh))
  rw [norm_sub_rev (d1.c.val * (o : ℂ)) _] at htri
  have hcoef : 1 + 4 * u ≤ (1 + 32 * u) * (1 + 80 * u) := by
    have : (1 + 32 * u) * (1 + 80 * u) - (1 + 4 * u) = 108 * u + 2560 * u ^ 2 := by ring
    linarith only [this, u_pos, sq_nonneg u]
  have htiny : 12 * etaMin + (1 + 32 * u) * (3 * etaMin) ≤ (1 / 2 : ℝ) * (1 / 10 ^ 140) := by
    have h1 : (1 + 32 * u) * (3 * etaMin) ≤ 2 * (3 * etaMin) :=
      mul_le_mul_of_nonneg_right (by linarith only [u_lt]) (by linarith only [etaMin_pos])
    linarith only [h1, etaMin_le_floor_tiny]
  have hA : d1.r.val * |o| ≤ (1 + 4 * u) * (d1.r.val * |oh.val|) := by
    have hm := mul_le_mul_of_nonneg_left ho_le hr1_nn; linarith only [hm]
  have hB : (1 + 4 * u) * (d1.r.val * |oh.val|) ≤ (1 + 32 * u) * ((1 + 80 * u) * (d1.r.val * |oh.val|)) := by
    have hm := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hr1_nn (abs_nonneg oh.val)); linarith only [hm]
  have hC := mul_le_mul_of_nonneg_left hraw_lo (by linarith only [u_pos] : 0 ≤ 1 + 32 * u)
  have hD : 8 * u * ‖CF.val (M.mul_rn d1.c.1 oh, M.mul_rn d1.c.2 oh)‖ ≤
      35 * u * ‖CF.val (M.mul_rn d1.c.1 oh, M.mul_rn d1.c.2 oh)‖ :=
    mul_le_mul_of_nonneg_right (by linarith only [u_pos]) (norm_nonneg _)
  dsimp only [Disc.mk']
  linarith only [htri, hpert, hc'_err, hA, hB, hC, hD, htiny]

private lemma rnd_361_addsubReal
    (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (s1 : ℕ) (d1 : Disc) (z : ℂ) (oh : Float64Val)
    (hmc1 : Rnd4cA.DiscMonCentre d1) (hz : d1.InDisc z) :
    oh.IsFin →
      ((d1.addReal M L s1 oh).c.IsFin ∧ (d1.addReal M L s1 oh).r.IsFin ∧
        ‖(d1.addReal M L s1 oh).c.val‖ ≤ omegaMax →
        (d1.addReal M L s1 oh).InDisc (z + (oh.val : ℂ))) ∧
      ((d1.subReal M L s1 oh).c.IsFin ∧ (d1.subReal M L s1 oh).r.IsFin ∧
        ‖(d1.subReal M L s1 oh).c.val‖ ≤ omegaMax →
        (d1.subReal M L s1 oh).InDisc (z - (oh.val : ℂ))) := by
  obtain ⟨hc1, hr1, hr1_nn, hc1_mon⟩ := hmc1
  obtain ⟨_, _, hzd⟩ := hz
  intro hoh_fin
  refine ⟨?_, ?_⟩
  · rintro ⟨hc_fin, hr_fin, hcm⟩
    unfold Disc.addReal at hc_fin hr_fin hcm ⊢
    obtain ⟨_, _, hc1_eq⟩ := rn_add_fin hc_fin.1
    have e1 := rn_add_abs_sub_le_rn M d1.c.1 oh hc1.1 hoh_fin
    rw [← hc1_eq] at e1
    apply inDisc_of_mk'_bound M L hO s1 _ d1.r (z + (oh.val : ℂ)) hc_fin hcm hr1_nn hr_fin
    have hc_err : ‖CF.val (M.add_rn d1.c.1 oh, d1.c.2) - (d1.c.val + (oh.val : ℂ))‖ ≤
        u * ‖CF.val (M.add_rn d1.c.1 oh, d1.c.2)‖ := by
      have : CF.val (M.add_rn d1.c.1 oh, d1.c.2) - (d1.c.val + (oh.val : ℂ)) =
          (((M.add_rn d1.c.1 oh).val - (d1.c.1.val + oh.val) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [CF.val]
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      exact e1.trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (CF.val (M.add_rn d1.c.1 oh, d1.c.2))) u_pos.le)
    have htri : ‖z + (oh.val : ℂ) - CF.val (M.add_rn d1.c.1 oh, d1.c.2)‖ ≤
        ‖z - d1.c.val‖ + ‖CF.val (M.add_rn d1.c.1 oh, d1.c.2) - (d1.c.val + (oh.val : ℂ))‖ := by
      rw [show z + (oh.val : ℂ) - CF.val (M.add_rn d1.c.1 oh, d1.c.2) =
        (z - d1.c.val) - (CF.val (M.add_rn d1.c.1 oh, d1.c.2) - (d1.c.val + (oh.val : ℂ))) by ring]
      exact norm_sub_le _ _
    dsimp only [Disc.mk']
    nlinarith only [htri, hzd, hc_err, hr1_nn, u_pos, norm_nonneg (CF.val (M.add_rn d1.c.1 oh, d1.c.2)),
      show (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 10 ^ 140) by positivity]
  · rintro ⟨hc_fin, hr_fin, hcm⟩
    unfold Disc.subReal at hc_fin hr_fin hcm ⊢
    obtain ⟨_, _, hc1_eq⟩ := rn_sub_fin hc_fin.1
    have hneg_fin : oh.neg.IsFin := by cases oh <;> simp [Float64Val.neg, Float64Val.IsFin] at hoh_fin ⊢
    have hneg_val : oh.neg.val = -oh.val := by cases oh <;> simp [Float64Val.neg, Float64Val.val]
    have e1 := rn_add_abs_sub_le_rn M d1.c.1 oh.neg hc1.1 hneg_fin
    rw [hneg_val, ← sub_eq_add_neg, ← hc1_eq] at e1
    apply inDisc_of_mk'_bound M L hO s1 _ d1.r (z - (oh.val : ℂ)) hc_fin hcm hr1_nn hr_fin
    have hc_err : ‖CF.val (M.sub_rn d1.c.1 oh, d1.c.2) - (d1.c.val - (oh.val : ℂ))‖ ≤
        u * ‖CF.val (M.sub_rn d1.c.1 oh, d1.c.2)‖ := by
      have : CF.val (M.sub_rn d1.c.1 oh, d1.c.2) - (d1.c.val - (oh.val : ℂ)) =
          (((M.sub_rn d1.c.1 oh).val - (d1.c.1.val - oh.val) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [CF.val]
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      exact e1.trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (CF.val (M.sub_rn d1.c.1 oh, d1.c.2))) u_pos.le)
    have htri : ‖z - (oh.val : ℂ) - CF.val (M.sub_rn d1.c.1 oh, d1.c.2)‖ ≤
        ‖z - d1.c.val‖ + ‖CF.val (M.sub_rn d1.c.1 oh, d1.c.2) - (d1.c.val - (oh.val : ℂ))‖ := by
      rw [show z - (oh.val : ℂ) - CF.val (M.sub_rn d1.c.1 oh, d1.c.2) =
        (z - d1.c.val) - (CF.val (M.sub_rn d1.c.1 oh, d1.c.2) - (d1.c.val - (oh.val : ℂ))) by ring]
      exact norm_sub_le _ _
    dsimp only [Disc.mk']
    nlinarith only [htri, hzd, hc_err, hr1_nn, u_pos, norm_nonneg (CF.val (M.sub_rn d1.c.1 oh, d1.c.2)),
      show (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 10 ^ 140) by positivity]
private lemma ltF_mul_rn_nonneg (M : ArithModel) {r a b : Float64Val}
    (hr : r.IsFin) (hr_nn : 0 ≤ r.val) (ha : a.IsFin) (ha_pos : 0 < a.val) (hb : b.IsFin)
    (hlt : ltF (M.mul_rn r a) b) :
    ∃ lv hlv, M.mul_rn r a = Float64Val.finite lv hlv ∧ 0 ≤ lv ∧ lv < b.val := by
  obtain ⟨rv, hrv, hr_eq⟩ := exists_finite_of_isFin hr
  obtain ⟨av, hav, ha_eq⟩ := exists_finite_of_isFin ha
  obtain ⟨bv, hbv, hb_eq⟩ := exists_finite_of_isFin hb
  rw [hr_eq] at hr_nn; rw [ha_eq] at ha_pos
  dsimp only [Float64Val.val] at hr_nn ha_pos
  have hprod_nn : 0 ≤ rv * av := mul_nonneg hr_nn ha_pos.le
  rw [hb_eq] at hlt ⊢
  cases hl : M.mul_rn r a with
  | finite lv hlv =>
    have hval := (rn_mul_fin (show (M.mul_rn r a).IsFin by rw [hl]; trivial)).2.2
    rw [hl, hr_eq, ha_eq] at hval; dsimp only [Float64Val.val] at hval
    have hlv_nn : 0 ≤ lv := by rw [hval]; exact rn_nonneg hprod_nn
    simp only [hl, ltF, leF] at hlt
    exact ⟨lv, hlv, rfl, hlv_nn, lt_of_le_of_ne hlt.1 (fun heq => hlt.2 heq.ge)⟩
  | posInf => simp [hl, ltF, leF] at hlt
  | negInf =>
    rw [hr_eq, ha_eq, M.mul_rn_eq] at hl
    simp only [ieeeMul, roundRNVal] at hl
    split_ifs at hl with h1 h2
    have hzero : rv * av = 0 := le_antisymm (not_lt.mp h2) hprod_nn
    rw [hzero, (rnd_01 M).1.2.2.1 0 isFloat64_zero.1] at h1
    exact False.elim (h1 isFloat64_zero.2)
  | nan => simp [hl, ltF, leF] at hlt

private lemma up9_lo_bound (M : ArithModel) :
    1 + (8 / 10 : ℝ) * (1 / 10 ^ 9) ≤ (M.add_rn float64One (toFloat M (1 / 10 ^ 9))).val := by
  have hup9_b := toFloat_one_add_tight M pow2_neg1022_le_1e9 (by norm_num : (1 : ℝ) / 10 ^ 9 ≤ 1 / 10 ^ 8)
  have h1 : 1 + (8 / 10 : ℝ) * (1 / 10 ^ 9) ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 9)) := by
    have h2 : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 9)) - (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9)) =
        (2 / 10 : ℝ) * (1 / 10 ^ 9) - (1 + 2 / 10 ^ 9) * u + (1 / 10 ^ 9) * u ^ 2 := by ring
    have h3 : (1 + 2 / 10 ^ 9) * u ≤ (2 / 10 : ℝ) * (1 / 10 ^ 9) := by
      calc (1 + 2 / 10 ^ 9) * u ≤ 2 * (1 / 10 ^ 15) := by nlinarith only [u_lt, u_pos]
        _ ≤ (2 / 10 : ℝ) * (1 / 10 ^ 9) := by norm_num
    linarith only [h2, h3, sq_nonneg u]
  exact h1.trans hup9_b.2.1

private lemma up13_lo_bound (M : ArithModel) :
    1 + 890 * u ≤ (M.add_rn float64One (toFloat M (1 / 10 ^ 13))).val := by
  have hup13_b := toFloat_one_add_tight M pow2_neg1022_le_1e13 (by norm_num : (1 : ℝ) / 10 ^ 13 ≤ 1 / 10 ^ 8)
  have h1 : (1 - u) * (1 + (1 - u) * (900 * u)) ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 13)) := by
    have hm := mul_le_mul_of_nonneg_left const_1e13_ge (by linarith only [u_lt] : 0 ≤ 1 - u)
    exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by linarith only [u_lt])
  have h2 : 1 + 890 * u ≤ (1 - u) * (1 + (1 - u) * (900 * u)) := by
    have heq : (1 - u) * (1 + (1 - u) * (900 * u)) - (1 + 890 * u) = u * (9 - 1800 * u + 900 * u ^ 2) := by ring
    have h3 := mul_nonneg u_pos.le (show 0 ≤ 9 - 1800 * u + 900 * u ^ 2 by linarith only [u_lt, sq_nonneg u])
    linarith only [heq, h3]
  exact (h2.trans h1).trans hup13_b.2.1

private lemma inv_coeff_den : (1 + 2 * u) * (1 + u) ≤ (1 - u) * (1 + 890 * u) * (1 - u) := by
  have h1 : (1 + 2 * u) * (1 + u) ≤ 1 + 4 * u := by
    have : (1 + 4 * u) - (1 + 2 * u) * (1 + u) = u * (1 - 2 * u) := by ring
    linarith only [this, mul_nonneg u_pos.le (show 0 ≤ 1 - 2 * u by linarith only [u_lt])]
  have h2 : 1 - 2 * u ≤ (1 - u) * (1 - u) := by
    have : (1 - u) * (1 - u) - (1 - 2 * u) = u ^ 2 := by ring
    linarith only [this, sq_nonneg u]
  have h3 : 1 + 4 * u ≤ (1 - 2 * u) * (1 + 890 * u) := by
    have : (1 - 2 * u) * (1 + 890 * u) - (1 + 4 * u) = u * (884 - 1780 * u) := by ring
    linarith only [this, mul_nonneg u_pos.le (show 0 ≤ 884 - 1780 * u by linarith only [u_lt])]
  have hm := mul_le_mul_of_nonneg_right h2 (by linarith only [u_pos] : 0 ≤ 1 + 890 * u)
  linarith only [h1, h3, hm]

private lemma inv_pert_bound {c z : ℂ} {r : ℝ}
    (hc_ne : c ≠ 0) (hz_ne : z ≠ 0) (hr_nn : 0 ≤ r) (hr_lt : r < ‖c‖) (hzd : ‖z - c‖ ≤ r) :
    ‖z⁻¹ - c⁻¹‖ ≤ r / (‖c‖ * (‖c‖ - r)) := by
  have hnorm_z : ‖c‖ - r ≤ ‖z‖ := by
    have hn := norm_sub_norm_le c z; rw [norm_sub_rev] at hn; linarith only [hn, hzd]
  rw [show z⁻¹ - c⁻¹ = (c - z) / (z * c) by field_simp [hz_ne, hc_ne],
    norm_div, norm_mul, norm_sub_rev]
  exact div_le_div₀ hr_nn hzd (mul_pos (norm_pos_iff.mpr hc_ne) (by linarith only [hr_lt]))
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnorm_z (norm_nonneg c))

private lemma inv_size_bounds (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (s1 : ℕ) (d1 : Disc) (hc1 : d1.c.IsFin) (hc1_lo : (2 : ℝ) ^ (-300 : ℤ) ≤ ‖d1.c.val‖)
    (hc1_hi : ‖d1.c.val‖ ≤ (2 : ℝ) ^ (200 : ℤ))
    (hsize_fin : (M.mul_rn (cabs M L s1 d1.c) (M.sub_rn float64One (toFloat M (2 / 10 ^ 15)))).IsFin) :
    (1 - 28 * u) * ‖d1.c.val‖ ≤ (M.mul_rn (cabs M L s1 d1.c) (M.sub_rn float64One (toFloat M (2 / 10 ^ 15)))).val ∧
    (M.mul_rn (cabs M L s1 d1.c) (M.sub_rn float64One (toFloat M (2 / 10 ^ 15)))).val ≤ (1 - 8 * u) * ‖d1.c.val‖ := by
  have h200_500 : (2 : ℝ) ^ (200 : ℤ) ≤ (2 : ℝ) ^ (500 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h500_om : (2 : ℝ) ^ (500 : ℤ) ≤ omegaMax :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (500 : ℤ) ≤ 990)).trans pow2_990_le_omegaMax
  have hc1_nrm : (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖d1.c.val‖ :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -300)).trans hc1_lo
  set om := M.sub_rn float64One (toFloat M (2 / 10 ^ 15))
  have hom_b := toFloat_one_sub_tight M pow2_neg1022_le_2e15 (by norm_num : (2 : ℝ) / 10 ^ 15 ≤ 1 / 10 ^ 8)
  have hom_lo : 1 - 21 * u ≤ om.val := by
    dsimp only [om]
    have h1 : (1 - u) * (1 - (1 + u) * (19 * u)) ≤ (1 - u) * (1 - (1 + u) * (2 / 10 ^ 15)) := by
      have hm := mul_le_mul_of_nonneg_left const_2e15_le (by linarith only [u_pos] : 0 ≤ 1 + u)
      exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by linarith only [u_lt])
    have h2 : 1 - 21 * u ≤ (1 - u) * (1 - (1 + u) * (19 * u)) := by
      have heq : (1 - u) * (1 - (1 + u) * (19 * u)) - (1 - 21 * u) = u * (1 + 19 * u ^ 2) := by ring
      have h3 := mul_nonneg u_pos.le (add_nonneg zero_le_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 19) (sq_nonneg u)))
      linarith only [heq, h3]
    exact (h2.trans h1).trans hom_b.2.1
  have hom_hi : om.val ≤ 1 - 16 * u := by
    dsimp only [om]
    have h1 : (1 + u) * (1 - (1 - u) * (2 / 10 ^ 15)) ≤ (1 + u) * (1 - (1 - u) * (18 * u)) := by
      have hm := mul_le_mul_of_nonneg_left const_2e15_ge (by linarith only [u_lt] : 0 ≤ 1 - u)
      exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by linarith only [u_pos])
    have h2 : (1 + u) * (1 - (1 - u) * (18 * u)) ≤ 1 - 16 * u := by
      have heq : (1 - 16 * u) - (1 + u) * (1 - (1 - u) * (18 * u)) = u * (1 - 18 * u ^ 2) := by ring
      have hu2 : u ^ 2 ≤ 1 / 100 := by
        have := mul_le_mul (show u ≤ 1 / 10 by linarith only [u_lt]) (show u ≤ 1 / 10 by linarith only [u_lt]) u_pos.le (by norm_num)
        linarith only [this]
      have h3 := mul_nonneg u_pos.le (show 0 ≤ 1 - 18 * u ^ 2 by linarith only [hu2])
      linarith only [heq, h3]
    exact hom_b.2.2.trans (h1.trans h2)
  have hom_pos : 0 < om.val := by linarith only [hom_lo, u_lt]
  set sz0 := cabs M L s1 d1.c
  have hsz0_fin := cabs_fin_of_norm_le M L hO s1 d1.c hc1 (hc1_hi.trans h200_500)
  have hsz_b := (cabs_of_fin M L hO s1 d1.c hc1 (hc1_hi.trans (h200_500.trans h500_om)) hsz0_fin).2.1 hc1_nrm
  have hsz_lo : (1 - 5 * u) * ‖d1.c.val‖ ≤ sz0.val := hsz_b.1
  have hsz_hi : sz0.val ≤ (1 + 6 * u) * ‖d1.c.val‖ := hsz_b.2
  have hsz0_nn : 0 ≤ sz0.val := le_trans (mul_nonneg (by linarith only [u_lt]) (norm_nonneg _)) hsz_lo
  have hprod_lo : (1 - 5 * u) * (1 - 21 * u) * ‖d1.c.val‖ ≤ sz0.val * om.val := by
    calc (1 - 5 * u) * (1 - 21 * u) * ‖d1.c.val‖
        = ((1 - 5 * u) * ‖d1.c.val‖) * (1 - 21 * u) := by ring
      _ ≤ sz0.val * om.val := mul_le_mul hsz_lo hom_lo (by linarith only [u_lt]) hsz0_nn
  have hge : (1 / 2 : ℝ) * (2 : ℝ) ^ (-1022 : ℤ) ≤ |sz0.val * om.val| := by
    rw [abs_of_nonneg (mul_nonneg hsz0_nn hom_pos.le)]
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-1022 : ℤ)
        ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-300 : ℤ) := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by norm_num)
      _ ≤ (1 - 5 * u) * (1 - 21 * u) * ‖d1.c.val‖ := by
          have hc : (1 / 2 : ℝ) ≤ (1 - 5 * u) * (1 - 21 * u) := by nlinarith only [u_lt]
          exact mul_le_mul hc hc1_lo (by positivity) (by linarith only [hc])
      _ ≤ sz0.val * om.val := hprod_lo
  have hrr := rn_abs_sub_le_of_half_ge M hge
  rw [abs_of_nonneg (mul_nonneg hsz0_nn hom_pos.le), abs_le] at hrr
  rw [(rn_mul_fin hsize_fin).2.2]
  constructor
  · have h1 : (1 - 2 * u) * (sz0.val * om.val) ≤ M.rn (sz0.val * om.val) := by linarith only [hrr.1]
    have h2 := mul_le_mul_of_nonneg_left hprod_lo (by linarith only [u_lt] : 0 ≤ 1 - 2 * u)
    have hc : 1 - 28 * u ≤ (1 - 2 * u) * ((1 - 5 * u) * (1 - 21 * u)) := by
      have hsub : (1 - 2 * u) * ((1 - 5 * u) * (1 - 21 * u)) - (1 - 28 * u) = u ^ 2 * (157 - 210 * u) := by ring
      linarith only [hsub, mul_nonneg (sq_nonneg u) (show 0 ≤ 157 - 210 * u by linarith only [u_lt])]
    linarith only [h1, h2, mul_le_mul_of_nonneg_right hc (norm_nonneg d1.c.val)]
  · have h1 : M.rn (sz0.val * om.val) ≤ (1 + 2 * u) * (sz0.val * om.val) := by linarith only [hrr.2]
    have hprod_hi : sz0.val * om.val ≤ (1 + 6 * u) * (1 - 16 * u) * ‖d1.c.val‖ := by
      calc sz0.val * om.val ≤ ((1 + 6 * u) * ‖d1.c.val‖) * (1 - 16 * u) :=
            mul_le_mul hsz_hi hom_hi hom_pos.le (mul_nonneg (by linarith only [u_pos]) (norm_nonneg _))
        _ = (1 + 6 * u) * (1 - 16 * u) * ‖d1.c.val‖ := by ring
    have h2 := mul_le_mul_of_nonneg_left hprod_hi (by linarith only [u_pos] : 0 ≤ 1 + 2 * u)
    have hc : (1 + 2 * u) * ((1 + 6 * u) * (1 - 16 * u)) ≤ 1 - 8 * u := by
      have hsub : (1 - 8 * u) - (1 + 2 * u) * ((1 + 6 * u) * (1 - 16 * u)) = u ^ 2 * (116 + 192 * u) := by ring
      linarith only [hsub, mul_nonneg (sq_nonneg u) (show 0 ≤ 116 + 192 * u by linarith only [u_pos])]
    linarith only [h1, h2, mul_le_mul_of_nonneg_right hc (norm_nonneg d1.c.val)]

private lemma rnd_361_inv
    (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (s1 s2 s3 : ℕ) (d1 : Disc) (z : ℂ)
    (hmc1 : Rnd4cA.DiscMonCentre d1) (hz : d1.InDisc z) :
    Rnd4cA.DiscMonInvSqrt d1 → let di := d1.inv M L s1 s2 s3
      di.c.IsFin ∧ (di.r = .posInf ∨ di.r.IsFin) →
      di.InDiscOrInf z⁻¹ ∧ (di.r ≠ .posInf → ∀ q : ℂ, d1.InDisc q → q ≠ 0) := by
  obtain ⟨hc1, hr1, hr1_nn, hc1_mon⟩ := hmc1
  obtain ⟨_, _, hzd⟩ := hz
  rintro ⟨_, hc1_hi⟩
  dsimp only
  rintro ⟨hc_fin, hr_fin⟩
  unfold Disc.inv at hc_fin hr_fin ⊢
  dsimp only at hc_fin hr_fin ⊢
  have h200_500 : (2 : ℝ) ^ (200 : ℤ) ≤ (2 : ℝ) ^ (500 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h500_om : (2 : ℝ) ^ (500 : ℤ) ≤ omegaMax :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (500 : ℤ) ≤ 990)).trans pow2_990_le_omegaMax
  set om := M.sub_rn float64One (toFloat M (2 / 10 ^ 15))
  have hom_b := toFloat_one_sub_tight M pow2_neg1022_le_2e15 (by norm_num : (2 : ℝ) / 10 ^ 15 ≤ 1 / 10 ^ 8)
  have hom_lo : 1 - 21 * u ≤ om.val := by
    dsimp only [om]
    have h1 : (1 - u) * (1 - (1 + u) * (19 * u)) ≤ (1 - u) * (1 - (1 + u) * (2 / 10 ^ 15)) := by
      have hm := mul_le_mul_of_nonneg_left const_2e15_le (by linarith only [u_pos] : 0 ≤ 1 + u)
      exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by linarith only [u_lt])
    have h2 : 1 - 21 * u ≤ (1 - u) * (1 - (1 + u) * (19 * u)) := by
      have heq : (1 - u) * (1 - (1 + u) * (19 * u)) - (1 - 21 * u) = u * (1 + 19 * u ^ 2) := by ring
      have h3 := mul_nonneg u_pos.le (add_nonneg zero_le_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 19) (sq_nonneg u)))
      linarith only [heq, h3]
    exact (h2.trans h1).trans hom_b.2.1
  have hom_hi : om.val ≤ 1 - 16 * u := by
    dsimp only [om]
    have h1 : (1 + u) * (1 - (1 - u) * (2 / 10 ^ 15)) ≤ (1 + u) * (1 - (1 - u) * (18 * u)) := by
      have hm := mul_le_mul_of_nonneg_left const_2e15_ge (by linarith only [u_lt] : 0 ≤ 1 - u)
      exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by linarith only [u_pos])
    have h2 : (1 + u) * (1 - (1 - u) * (18 * u)) ≤ 1 - 16 * u := by
      have heq : (1 - 16 * u) - (1 + u) * (1 - (1 - u) * (18 * u)) = u * (1 - 18 * u ^ 2) := by ring
      have hu2 : u ^ 2 ≤ 1 / 100 := by
        have := mul_le_mul (show u ≤ 1 / 10 by linarith only [u_lt]) (show u ≤ 1 / 10 by linarith only [u_lt]) u_pos.le (by norm_num)
        linarith only [this]
      have h3 := mul_nonneg u_pos.le (show 0 ≤ 1 - 18 * u ^ 2 by linarith only [hu2])
      linarith only [heq, h3]
    exact hom_b.2.2.trans (h1.trans h2)
  have hom_pos : 0 < om.val := by linarith only [hom_lo, u_lt]
  set sz0 := cabs M L s1 d1.c
  have hsz0_fin := cabs_fin_of_norm_le M L hO s1 d1.c hc1 (hc1_hi.trans h200_500)
  have hsz0_b := cabs_of_fin M L hO s1 d1.c hc1 (hc1_hi.trans (h200_500.trans h500_om)) hsz0_fin
  set size := M.mul_rn sz0 om
  have hsz0_le : |sz0.val| ≤ (2 : ℝ) ^ (201 : ℤ) := by
    rcases hc1_mon with hz1 | hge1
    · rw [hsz0_b.1 hz1, abs_zero]; positivity
    · have hhi := (hsz0_b.2.1 ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -300)).trans hge1)).2
      have hlo := (hsz0_b.2.1 ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -300)).trans hge1)).1
      rw [abs_of_nonneg (by nlinarith [u_lt, norm_nonneg d1.c.val])]
      calc sz0.val ≤ (1 + 6 * u) * ‖d1.c.val‖ := hhi
        _ ≤ 2 * (2 : ℝ) ^ (200 : ℤ) := mul_le_mul (by linarith [u_lt]) hc1_hi (norm_nonneg _) (by norm_num)
        _ = (2 : ℝ) ^ (201 : ℤ) := by
            rw [show (201 : ℤ) = 1 + 200 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hsize_fin : size.IsFin := by
    obtain ⟨sv, hsv, hs_eq⟩ := exists_finite_of_isFin hsz0_fin
    obtain ⟨ov, hov, ho_eq⟩ := exists_finite_of_isFin hom_b.1
    dsimp only [sz0, om] at hsz0_le hom_pos hom_hi
    rw [hs_eq] at hsz0_le; rw [ho_eq] at hom_pos hom_hi
    dsimp only [Float64Val.val] at hsz0_le hom_pos hom_hi
    have hpr : |sv * ov| ≤ omegaMax := by
      rw [abs_mul, abs_of_pos hom_pos]
      calc |sv| * ov ≤ (2 : ℝ) ^ (201 : ℤ) * 1 := mul_le_mul hsz0_le (by linarith [u_pos]) hom_pos.le (by positivity)
        _ ≤ omegaMax := by
            rw [mul_one]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (201 : ℤ) ≤ 990)).trans pow2_990_le_omegaMax
    dsimp only [size, sz0, om]; rw [hs_eq, ho_eq, M.mul_rn_eq]; exact (toFloat_val_of_abs_le_omega hpr).1
  have hup9_b := toFloat_one_add_tight M pow2_neg1022_le_1e9 (by norm_num : (1 : ℝ) / 10 ^ 9 ≤ 1 / 10 ^ 8)
  have hup9_lo := up9_lo_bound M
  set apart := ltF (M.mul_rn d1.r (M.add_rn float64One (toFloat M (1 / 10 ^ 9)))) size

  by_cases hap : apart
  · simp only [hap, if_true] at hr_fin ⊢
    have hc1_ne : d1.c.val ≠ 0 := by
      intro hz1
      have hsz_z : size.val = 0 := by
        have := (rn_mul_fin hsize_fin).2.2
        rw [hsz0_b.1 hz1, zero_mul, (rnd_01 M).1.2.2.1 0 isFloat64_zero.1] at this; exact this
      obtain ⟨lv, hlv, _, hlv_nn, hlv_lt⟩ :=
        ltF_mul_rn_nonneg M hr1 hr1_nn hup9_b.1 (by linarith only [hup9_lo]) hsize_fin hap
      linarith only [hlv_nn, hlv_lt, hsz_z]
    have hc1_lo : (2 : ℝ) ^ (-300 : ℤ) ≤ ‖d1.c.val‖ := hc1_mon.resolve_left hc1_ne
    obtain ⟨hsize_lo0, hsize_hi0⟩ := inv_size_bounds M L hO s1 d1 hc1 hc1_lo hc1_hi hsize_fin
    have hsize_lo : (1 - 28 * u) * ‖d1.c.val‖ ≤ size.val := hsize_lo0
    have hsize_hi : size.val ≤ (1 - 8 * u) * ‖d1.c.val‖ := hsize_hi0
    have hsize_lt_c : size.val < ‖d1.c.val‖ := by
      have : 0 < u * ‖d1.c.val‖ := mul_pos u_pos (norm_pos_iff.mpr hc1_ne)
      linarith only [hsize_hi, this]
    have hsize_pos : 0 < size.val := by
      have : 0 < (1 - 28 * u) * ‖d1.c.val‖ := mul_pos (by linarith only [u_lt]) (norm_pos_iff.mpr hc1_ne)
      linarith only [hsize_lo, this]
    have hr_lt_size : d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) < size.val := by
      obtain ⟨lv, hlv, hl, hlv_nn, hlv_lt⟩ :=
        ltF_mul_rn_nonneg M hr1 hr1_nn hup9_b.1 (by linarith only [hup9_lo]) hsize_fin hap
      have hval : lv = M.rn (d1.r.val * (M.add_rn float64One (toFloat M (1 / 10 ^ 9))).val) := by
        have h := (rn_mul_fin (show (M.mul_rn d1.r (M.add_rn float64One (toFloat M (1 / 10 ^ 9)))).IsFin by rw [hl]; trivial)).2.2
        rw [hl] at h; exact h
      have hcoef : 1 + (7 / 10 : ℝ) * (1 / 10 ^ 9) ≤ (1 - u) * (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9)) := by
        nlinarith only [u_lt]
      by_cases hb : d1.r.val < (2 : ℝ) ^ (-500 : ℤ)
      · have hsz_big : (2 : ℝ) ^ (-301 : ℤ) ≤ size.val := by
          calc (2 : ℝ) ^ (-301 : ℤ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-300 : ℤ) := by
                rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            _ ≤ (1 - 28 * u) * ‖d1.c.val‖ := mul_le_mul (by linarith only [u_lt]) hc1_lo (by positivity) (by linarith only [u_lt])
            _ ≤ size.val := hsize_lo
        have h500 : (2 : ℝ) ^ (-500 : ℤ) * 2 ≤ (2 : ℝ) ^ (-301 : ℤ) := by
          rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have hup : d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) ≤ d1.r.val * 2 :=
          mul_le_mul_of_nonneg_left (by norm_num) hr1_nn
        linarith only [hb, hsz_big, h500, hup]
      · set u9 := (M.add_rn float64One (toFloat M (1 / 10 ^ 9))).val
        have hu9_lo : 1 + (8 / 10 : ℝ) * (1 / 10 ^ 9) ≤ u9 := hup9_lo
        have hbig : (2 : ℝ) ^ (-500 : ℤ) ≤ d1.r.val * u9 := by
          calc (2 : ℝ) ^ (-500 : ℤ) ≤ d1.r.val := not_lt.mp hb
            _ = d1.r.val * 1 := (mul_one _).symm
            _ ≤ d1.r.val * u9 := mul_le_mul_of_nonneg_left (by linarith only [hu9_lo]) hr1_nn
        have hrr' := rn_abs_sub_le_of_ge M (x := d1.r.val * u9) (by
          rw [abs_of_nonneg (mul_nonneg hr1_nn (by linarith only [hu9_lo]))]
          exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -500)).trans hbig)
        rw [abs_of_nonneg (mul_nonneg hr1_nn (by linarith only [hu9_lo])), abs_le] at hrr'
        have h1 : (1 - u) * (d1.r.val * u9) ≤ lv := by rw [hval]; linarith only [hrr'.1]
        have h2 : d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) ≤ (1 - u) * (d1.r.val * u9) := by
          calc d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9))
              ≤ d1.r.val * ((1 - u) * (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9))) := mul_le_mul_of_nonneg_left hcoef hr1_nn
            _ = (1 - u) * (d1.r.val * (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9))) := by ring
            _ ≤ (1 - u) * (d1.r.val * u9) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu9_lo hr1_nn) (by linarith only [u_lt])
        linarith only [h1, h2, hlv_lt]
    have hr_lt_c : d1.r.val < ‖d1.c.val‖ := by
      have : d1.r.val ≤ d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) :=
        le_mul_of_one_le_right hr1_nn (by norm_num)
      linarith only [this, hr_lt_size, hsize_lt_c]
    have hq_ne : ∀ q : ℂ, d1.InDisc q → q ≠ 0 := by
      rintro q ⟨_, _, hqd⟩ hq0
      rw [hq0, zero_sub, norm_neg] at hqd; linarith only [hqd, hr_lt_c]
    have hcdiv := out10_cdiv hO s2 1 d1.c.val
      (Or.inr (by
        rw [norm_one]
        exact ⟨by simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-500 : ℤ) ≤ 0),
          by simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 500)⟩))
      ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -300)).trans hc1_lo)
      (hc1_hi.trans h200_500)
    have hinv_norm_lo : (2 : ℝ) ^ (-200 : ℤ) ≤ ‖(1 : ℂ) / d1.c.val‖ := by
      rw [one_div, norm_inv, show (2 : ℝ) ^ (-200 : ℤ) = ((2 : ℝ) ^ (200 : ℤ))⁻¹ by rw [zpow_neg]]
      exact inv_anti₀ (norm_pos_iff.mpr hc1_ne) hc1_hi
    have hinv_norm_hi : ‖(1 : ℂ) / d1.c.val‖ ≤ (2 : ℝ) ^ (300 : ℤ) := by
      rw [one_div, norm_inv, show (2 : ℝ) ^ (300 : ℤ) = ((2 : ℝ) ^ (-300 : ℤ))⁻¹ by rw [zpow_neg, inv_inv]]
      exact inv_anti₀ (by positivity) hc1_lo
    have hcd_err := hcdiv.2.1
      ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -200)).trans hinv_norm_lo)
      (hinv_norm_hi.trans ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (300 : ℤ) ≤ 990)).trans pow2_990_le_omegaMax))
    set c' := libCValue M (fun z => L.cdiv s2 1 z) d1.c
    have hc'_err : ‖c'.val - d1.c.val⁻¹‖ ≤ 12 * u * ‖c'.val‖ := by
      obtain ⟨x1, hx1, hx1_eq⟩ := exists_finite_of_isFin hc1.1
      obtain ⟨y1, hy1, hy1_eq⟩ := exists_finite_of_isFin hc1.2
      have hv1 : d1.c.val = ⟨x1, y1⟩ := by simp [CF.val, hx1_eq, hy1_eq, Float64Val.val]
      have hc'_eq : c' = (toFloat M (L.cdiv s2 1 d1.c.val).re, toFloat M (L.cdiv s2 1 d1.c.val).im) := by
        simp [c', libCValue, hx1_eq, hy1_eq, hv1]
      rw [hc'_eq] at hc_fin ⊢
      have h1 := complex_rn_err_of_rel M (L.cdiv s2 1 d1.c.val) (1 / d1.c.val) 8
        (by norm_num) (by linarith [u_lt]) hcd_err hc_fin.1 hc_fin.2
      rw [one_div] at h1 hinv_norm_lo
      have he_small : etaMin ≤ u * ‖d1.c.val⁻¹‖ := by
        calc etaMin = (2 : ℝ) ^ (-1074 : ℤ) := rfl
          _ ≤ (2 : ℝ) ^ (-253 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ = u * (2 : ℝ) ^ (-200 : ℤ) := by rw [u_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ u * ‖d1.c.val⁻¹‖ := mul_le_mul_of_nonneg_left hinv_norm_lo u_pos.le
      set X := ‖d1.c.val⁻¹‖
      set Y := ‖(⟨(toFloat M (L.cdiv s2 1 d1.c.val).re).val, (toFloat M (L.cdiv s2 1 d1.c.val).im).val⟩ : ℂ)‖
      have hlo : (1 - 11 * u) * X ≤ Y := by
        have hn := norm_sub_norm_le d1.c.val⁻¹
          (⟨(toFloat M (L.cdiv s2 1 d1.c.val).re).val, (toFloat M (L.cdiv s2 1 d1.c.val).im).val⟩ : ℂ)
        rw [norm_sub_rev] at hn; linarith only [hn, h1, he_small]
      have hc11 : 11 ≤ 12 * (1 - 11 * u) := by linarith only [u_lt]
      have hX : 11 * u * X ≤ 12 * u * Y := by
        have hm1 : 11 * u * X ≤ 12 * (1 - 11 * u) * u * X := by
          calc 11 * u * X = 11 * (u * X) := by ring
            _ ≤ 12 * (1 - 11 * u) * (u * X) := mul_le_mul_of_nonneg_right hc11 (mul_nonneg u_pos.le (norm_nonneg _))
            _ = _ := by ring
        have hm2 : 12 * u * ((1 - 11 * u) * X) ≤ 12 * u * Y :=
          mul_le_mul_of_nonneg_left hlo (by linarith only [u_pos])
        linarith only [hm1, hm2]
      change ‖(⟨(toFloat M (L.cdiv s2 1 d1.c.val).re).val, (toFloat M (L.cdiv s2 1 d1.c.val).im).val⟩ : ℂ) - d1.c.val⁻¹‖ ≤
        12 * u * Y
      linarith only [h1, he_small, hX]
    have hdiff_pos : 0 < size.val - d1.r.val := by nlinarith [hr_lt_size, hr1_nn]
    have hdiff_ge : (1 / 2 : ℝ) * (1 / 10 ^ 9) * size.val ≤ size.val - d1.r.val := by
      nlinarith [hr_lt_size, hr1_nn]
    have hdiff_nrm : (2 : ℝ) ^ (-1022 : ℤ) ≤ size.val - d1.r.val := by
      have hsz_301 : (2 : ℝ) ^ (-301 : ℤ) ≤ size.val := by
        calc (2 : ℝ) ^ (-301 : ℤ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-300 : ℤ) := by
              rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ (1 - 28 * u) * ‖d1.c.val‖ := mul_le_mul (by linarith only [u_lt]) hc1_lo (by positivity) (by linarith only [u_lt])
          _ ≤ size.val := hsize_lo
      have hconst : (2 : ℝ) ^ (-31 : ℤ) ≤ (1 / 2 : ℝ) * (1 / 10 ^ 9) := by norm_num
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-332 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ (-31 : ℤ) * (2 : ℝ) ^ (-301 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (1 / 2 : ℝ) * (1 / 10 ^ 9) * size.val := mul_le_mul hconst hsz_301 (by positivity) (by positivity)
        _ ≤ size.val - d1.r.val := hdiff_ge
    have hden_nrm : (2 : ℝ) ^ (-1022 : ℤ) ≤ size.val * (size.val - d1.r.val) := by
      have hsz_301 : (2 : ℝ) ^ (-301 : ℤ) ≤ size.val := by
        calc (2 : ℝ) ^ (-301 : ℤ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-300 : ℤ) := by
              rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ (1 - 28 * u) * ‖d1.c.val‖ := mul_le_mul (by linarith only [u_lt]) hc1_lo (by positivity) (by linarith only [u_lt])
          _ ≤ size.val := hsize_lo
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-633 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ (-301 : ℤ) * (2 : ℝ) ^ (-332 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ size.val * (size.val - d1.r.val) :=
            mul_le_mul hsz_301 ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-332 : ℤ) ≤ -332)).trans
              (by
                have hconst : (2 : ℝ) ^ (-31 : ℤ) ≤ (1 / 2 : ℝ) * (1 / 10 ^ 9) := by norm_num
                calc (2 : ℝ) ^ (-332 : ℤ) = (2 : ℝ) ^ (-31 : ℤ) * (2 : ℝ) ^ (-301 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
                  _ ≤ (1 / 2 : ℝ) * (1 / 10 ^ 9) * size.val := mul_le_mul hconst hsz_301 (by positivity) (by positivity)
                  _ ≤ size.val - d1.r.val := hdiff_ge)) (by positivity) hsize_pos.le
    set up13 := M.add_rn float64One (toFloat M (1 / 10 ^ 13))
    have hup13_b := toFloat_one_add_tight M pow2_neg1022_le_1e13 (by norm_num : (1 : ℝ) / 10 ^ 13 ≤ 1 / 10 ^ 8)
    have hup13_lo : 1 + 890 * u ≤ up13.val := up13_lo_bound M
    set rad := M.mul_rn (M.div_rn d1.r (M.mul_rn size (M.sub_rn size d1.r))) up13
    have hdiff_fin : (M.sub_rn size d1.r).IsFin := by
      obtain ⟨sv, hsv, hsq⟩ := exists_finite_of_isFin hsize_fin
      obtain ⟨rv, hrv, hrq⟩ := exists_finite_of_isFin hr1
      rw [hsq] at hdiff_pos hsize_lt_c
      rw [hrq] at hdiff_pos hr1_nn
      dsimp only [Float64Val.val] at hdiff_pos hsize_lt_c hr1_nn
      have hle : |sv - rv| ≤ omegaMax := by
        rw [abs_of_pos hdiff_pos]
        calc sv - rv ≤ sv := by linarith only [hr1_nn]
          _ ≤ (2 : ℝ) ^ (200 : ℤ) := hsize_lt_c.le.trans hc1_hi
          _ ≤ omegaMax := (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (200 : ℤ) ≤ 990)).trans pow2_990_le_omegaMax
      rw [hsq, hrq, M.sub_rn_eq]; simpa [Float64Val.neg, ieeeAdd, toFloat, sub_eq_add_neg] using (toFloat_val_of_abs_le_omega hle).1
    have hdiff_b := rn_abs_sub_le_of_ge M (x := size.val - d1.r.val) (by rw [abs_of_pos hdiff_pos]; exact hdiff_nrm)
    rw [← (rn_sub_fin hdiff_fin).2.2, abs_of_pos hdiff_pos, abs_le] at hdiff_b
    have hdiff_val_pos : 0 < (M.sub_rn size d1.r).val := by
      have : 0 < (1 - u) * (size.val - d1.r.val) := mul_pos (by linarith only [u_lt]) hdiff_pos
      linarith only [hdiff_b.1, this]
    have hdiff_val_hi : (M.sub_rn size d1.r).val ≤ (1 + u) * (size.val - d1.r.val) := by linarith only [hdiff_b.2]
    have hden_fin : (M.mul_rn size (M.sub_rn size d1.r)).IsFin := by
      obtain ⟨sv, hsv, hsq⟩ := exists_finite_of_isFin hsize_fin
      obtain ⟨dv, hdv, hdq⟩ := exists_finite_of_isFin hdiff_fin
      have hpr_le : |sv * dv| ≤ omegaMax := by
        obtain ⟨rv, hrv, hrq⟩ := exists_finite_of_isFin hr1
        rw [hdq] at hdiff_val_pos hdiff_val_hi
        rw [hsq] at hsize_pos hsize_lt_c hdiff_val_hi
        rw [hrq] at hr1_nn hdiff_val_hi
        dsimp only [Float64Val.val] at hsize_pos hsize_lt_c hdiff_val_pos hdiff_val_hi hr1_nn
        rw [abs_of_pos (mul_pos hsize_pos hdiff_val_pos)]
        have h200 : sv ≤ (2 : ℝ) ^ (200 : ℤ) := hsize_lt_c.le.trans hc1_hi
        have hdv_hi : dv ≤ (1 + u) * (2 : ℝ) ^ (200 : ℤ) :=
          hdiff_val_hi.trans (mul_le_mul_of_nonneg_left (by linarith only [hr1_nn, h200]) (by linarith only [u_pos]))
        calc sv * dv ≤ (2 : ℝ) ^ (200 : ℤ) * ((1 + u) * (2 : ℝ) ^ (200 : ℤ)) :=
              mul_le_mul h200 hdv_hi hdiff_val_pos.le (by positivity)
          _ ≤ (2 : ℝ) ^ (200 : ℤ) * (2 * (2 : ℝ) ^ (200 : ℤ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [u_lt]) (by positivity)) (by positivity)
          _ = (2 : ℝ) ^ (401 : ℤ) := by
              rw [show (401 : ℤ) = 200 + (1 + 200) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ omegaMax := (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (401 : ℤ) ≤ 990)).trans pow2_990_le_omegaMax
      rw [hdq, hsq, M.mul_rn_eq]; exact (toFloat_val_of_abs_le_omega hpr_le).1
    have hden_err := rn_abs_sub_le_of_half_ge M (x := size.val * (M.sub_rn size d1.r).val) (by
      rw [abs_of_pos (mul_pos hsize_pos hdiff_val_pos)]
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * (2 : ℝ) ^ (-1022 : ℤ) :=
            mul_le_mul_of_nonneg_right (by linarith only [u_lt]) (by positivity)
        _ ≤ (1 - u) * (size.val * (size.val - d1.r.val)) :=
            mul_le_mul_of_nonneg_left hden_nrm (by linarith only [u_lt])
        _ = size.val * ((1 - u) * (size.val - d1.r.val)) := by ring
        _ ≤ size.val * (M.sub_rn size d1.r).val :=
            mul_le_mul_of_nonneg_left (by linarith only [hdiff_b.1]) hsize_pos.le)
    rw [← (rn_mul_fin hden_fin).2.2, abs_of_pos (mul_pos hsize_pos hdiff_val_pos), abs_le] at hden_err
    have hden_val_pos : 0 < (M.mul_rn size (M.sub_rn size d1.r)).val := by
      have : 0 < (1 - 2 * u) * (size.val * (M.sub_rn size d1.r).val) :=
        mul_pos (by linarith only [u_lt]) (mul_pos hsize_pos hdiff_val_pos)
      linarith only [hden_err.1, this]
    have hden_val_hi : (M.mul_rn size (M.sub_rn size d1.r)).val ≤ (1 + 2 * u) * (1 + u) * (size.val * (size.val - d1.r.val)) := by
      have h1 : (M.mul_rn size (M.sub_rn size d1.r)).val ≤ (1 + 2 * u) * (size.val * (M.sub_rn size d1.r).val) := by
        linarith only [hden_err.2]
      have h2 : size.val * (M.sub_rn size d1.r).val ≤ size.val * ((1 + u) * (size.val - d1.r.val)) :=
        mul_le_mul_of_nonneg_left hdiff_val_hi hsize_pos.le
      have h3 := mul_le_mul_of_nonneg_left h2 (by linarith only [u_pos] : 0 ≤ 1 + 2 * u)
      linarith only [h1, h3]
    have hrad_nn : 0 ≤ rad.val := by
      by_cases hrf : rad.IsFin
      · obtain ⟨hq_fin, _, hrad_eq⟩ := rn_mul_fin hrf
        rw [hrad_eq]; apply rn_nonneg; apply mul_nonneg _ (by linarith only [hup13_lo, u_pos])
        rw [rn_div_fin hr1 hden_fin (ne_of_gt hden_val_pos) hq_fin]
        exact rn_nonneg (div_nonneg hr1_nn hden_val_pos.le)
      · exact val_nonneg_of_not_isFin hrf
    have hcm' : ‖c'.val‖ ≤ omegaMax := by
      have hsub := norm_sub_norm_le c'.val d1.c.val⁻¹
      have h2c : ‖c'.val‖ ≤ 2 * ‖d1.c.val⁻¹‖ := by
        have h1 : (1 - 12 * u) * ‖c'.val‖ ≤ ‖d1.c.val⁻¹‖ := by linarith only [hsub, hc'_err]
        have h2 : (1 / 2 : ℝ) * ‖c'.val‖ ≤ (1 - 12 * u) * ‖c'.val‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [u_lt]) (norm_nonneg _)
        linarith only [h1, h2]
      have h301 : ‖c'.val‖ ≤ (2 : ℝ) ^ (301 : ℤ) := by
        calc ‖c'.val‖ ≤ 2 * (2 : ℝ) ^ (300 : ℤ) := by rw [one_div, norm_inv] at hinv_norm_hi; rw [norm_inv] at h2c; linarith only [h2c, hinv_norm_hi]
          _ = (2 : ℝ) ^ (301 : ℤ) := by rw [show (301 : ℤ) = 1 + 300 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      exact h301.trans ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (301 : ℤ) ≤ 990)).trans pow2_990_le_omegaMax)
    rcases hr_fin with hinf | hfin
    · exact ⟨Or.inl hinf, fun h => absurd hinf h⟩
    · have hrad_fin := (disc_mk'_spec M L hO s3 c' rad hc_fin hcm' hrad_nn hfin).1
      obtain ⟨hq_fin, _, hrad_eq⟩ := rn_mul_fin hrad_fin
      have hq_val := rn_div_fin hr1 hden_fin (ne_of_gt hden_val_pos) hq_fin
      have hrad_lo : d1.r.val / (‖d1.c.val‖ * (‖d1.c.val‖ - d1.r.val)) - 3 * etaMin ≤ rad.val := by
        have hq_err := rn_abs_sub_le M (d1.r.val / (M.mul_rn size (M.sub_rn size d1.r)).val)
        rw [← hq_val, abs_of_nonneg (div_nonneg hr1_nn hden_val_pos.le)] at hq_err
        have hq_lo : (1 - u) * (d1.r.val / (M.mul_rn size (M.sub_rn size d1.r)).val) - etaMin / 2 ≤
            (M.div_rn d1.r (M.mul_rn size (M.sub_rn size d1.r))).val := by linarith only [(abs_le.mp hq_err).1]
        have hq_nn : 0 ≤ (M.div_rn d1.r (M.mul_rn size (M.sub_rn size d1.r))).val := by
          rw [hq_val]; exact rn_nonneg (div_nonneg hr1_nn hden_val_pos.le)
        have hr_err := rn_abs_sub_le M ((M.div_rn d1.r (M.mul_rn size (M.sub_rn size d1.r))).val * up13.val)
        rw [← hrad_eq, abs_of_nonneg (mul_nonneg hq_nn (by linarith only [hup13_lo, u_pos]))] at hr_err
        have hstep : d1.r.val / (size.val * (size.val - d1.r.val)) ≤
            ((1 - u) * (1 + 890 * u) * (1 - u)) * (d1.r.val / (M.mul_rn size (M.sub_rn size d1.r)).val) := by
          have hp : 0 < (1 + 2 * u) * (1 + u) := mul_pos (by linarith only [u_pos]) (by linarith only [u_pos])
          calc d1.r.val / (size.val * (size.val - d1.r.val))
              = ((1 + 2 * u) * (1 + u)) * (d1.r.val / (((1 + 2 * u) * (1 + u)) * (size.val * (size.val - d1.r.val)))) := by
                rw [← mul_div_assoc, mul_div_mul_left _ _ (ne_of_gt hp)]
            _ ≤ ((1 + 2 * u) * (1 + u)) * (d1.r.val / (M.mul_rn size (M.sub_rn size d1.r)).val) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr1_nn hden_val_pos hden_val_hi) hp.le
            _ ≤ _ := mul_le_mul_of_nonneg_right inv_coeff_den (div_nonneg hr1_nn hden_val_pos.le)
        have hmono : d1.r.val / (‖d1.c.val‖ * (‖d1.c.val‖ - d1.r.val)) ≤
            d1.r.val / (size.val * (size.val - d1.r.val)) :=
          div_le_div_of_nonneg_left hr1_nn (mul_pos hsize_pos hdiff_pos)
            (mul_le_mul hsize_lt_c.le (by linarith only [hsize_lt_c]) hdiff_pos.le (norm_nonneg _))
        have hup13_hi : up13.val ≤ 2 := hup13_b.2.2.trans (by
          have h1e : (1 : ℝ) / 10 ^ 13 ≤ 1 / 2 := by norm_num
          have h2e : (1 + u) * (1 + (1 + u) * (1 / 10 ^ 13)) ≤ (1 + u) * (1 + (1 + u) * (1 / 2)) := by
            have hm := mul_le_mul_of_nonneg_left h1e (by linarith only [u_pos] : 0 ≤ 1 + u)
            exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by linarith only [u_pos])
          exact h2e.trans coeff_one_add_le2)
        have h1 : (1 - u) * ((M.div_rn d1.r (M.mul_rn size (M.sub_rn size d1.r))).val * up13.val) - etaMin / 2 ≤ rad.val := by
          linarith only [(abs_le.mp hr_err).1]
        have h2 : (1 - u) * (((1 - u) * (d1.r.val / (M.mul_rn size (M.sub_rn size d1.r)).val) - etaMin / 2) * up13.val) ≤
            (1 - u) * ((M.div_rn d1.r (M.mul_rn size (M.sub_rn size d1.r))).val * up13.val) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq_lo (by linarith only [hup13_lo, u_pos])) (by linarith only [u_lt])
        have h3 : ((1 - u) * (1 + 890 * u) * (1 - u)) * (d1.r.val / (M.mul_rn size (M.sub_rn size d1.r)).val) ≤
            ((1 - u) * up13.val * (1 - u)) * (d1.r.val / (M.mul_rn size (M.sub_rn size d1.r)).val) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup13_lo (by linarith only [u_lt])) (by linarith only [u_lt]))
            (div_nonneg hr1_nn hden_val_pos.le)
        have he : (1 - u) * (etaMin / 2 * up13.val) ≤ etaMin := by
          have hm1 : (1 - u) * (etaMin / 2 * up13.val) ≤ 1 * (etaMin / 2 * 2) :=
            mul_le_mul (by linarith only [u_pos]) (mul_le_mul_of_nonneg_left hup13_hi (by linarith only [etaMin_pos]))
              (mul_nonneg (by linarith only [etaMin_pos]) (by linarith only [hup13_lo, u_pos])) (by norm_num)
          linarith only [hm1]
        linarith only [h1, h2, h3, hstep, hmono, he, etaMin_pos]
      have hz_ne : z ≠ 0 := hq_ne z ⟨hc1, hr1, hzd⟩
      have hpert := inv_pert_bound hc1_ne hz_ne hr1_nn hr_lt_c hzd
      refine ⟨Or.inr (inDisc_of_mk'_bound M L hO s3 c' rad z⁻¹ hc_fin hcm' hrad_nn hfin ?_), fun _ => hq_ne⟩
      have htri := norm_sub_le_norm_sub_add_norm_sub z⁻¹ d1.c.val⁻¹ c'.val
      rw [norm_sub_rev d1.c.val⁻¹ c'.val] at htri
      have htiny : (1 + 32 * u) * (3 * etaMin) ≤ (1 / 2 : ℝ) * (1 / 10 ^ 140) := by
        have h1 : (1 + 32 * u) * (3 * etaMin) ≤ 2 * (3 * etaMin) :=
          mul_le_mul_of_nonneg_right (by linarith only [u_lt]) (by linarith only [etaMin_pos])
        linarith only [h1, etaMin_le_floor_tiny]
      have hR_nn : 0 ≤ d1.r.val / (‖d1.c.val‖ * (‖d1.c.val‖ - d1.r.val)) :=
        div_nonneg hr1_nn (mul_pos (norm_pos_iff.mpr hc1_ne) (by linarith only [hr_lt_c])).le
      have hA := mul_le_mul_of_nonneg_left hrad_lo (by linarith only [u_pos] : 0 ≤ 1 + 32 * u)
      have hB : d1.r.val / (‖d1.c.val‖ * (‖d1.c.val‖ - d1.r.val)) ≤ (1 + 32 * u) * (d1.r.val / (‖d1.c.val‖ * (‖d1.c.val‖ - d1.r.val))) :=
        le_mul_of_one_le_left hR_nn (by linarith only [u_pos])
      have hC : 12 * u * ‖c'.val‖ ≤ 35 * u * ‖c'.val‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [u_pos]) (norm_nonneg _)
      linarith only [htri, hpert, hc'_err, hA, hB, hC, htiny]
  · simp only [hap, if_false] at hr_fin ⊢
    have hposInf := disc_mk'_posInf_of_ne_nan M L hO s3 _ hr_fin
    exact ⟨Or.inl hposInf, fun h => absurd hposInf h⟩
private lemma sterbenz_one_sub {tv : ℝ} (htv : IsFloat64 tv)
    (htv_gt : (1 / 2 : ℝ) < tv) (htv_le : tv ≤ 1) :
    IsFloat64Unbounded (1 - tv) := by
  obtain ⟨mt, et, hmt, het, htv_eq⟩ := htv.1
  have he : (-53 : ℤ) ≤ et := by
    by_contra hlt; push Not at hlt
    have h1 : |tv| ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ et := by
      rw [htv_eq, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) et)]
      apply mul_le_mul_of_nonneg_right _ (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) et)
      have hmt' : |(mt : ℝ)| ≤ ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast (show |mt| ≤ (2 : ℤ) ^ 53 by omega)
      exact hmt'.trans (by norm_num)
    have h2 : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ et ≤ 1 / 2 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact (zpow_le_zpow_right₀ (by norm_num) (by omega : 53 + et ≤ -1)).trans (by norm_num)
    rw [abs_of_pos (by linarith only [htv_gt])] at h1; linarith only [h1, h2, htv_gt]
  set m : ℤ := mt * 2 ^ (et + 53).toNat
  have hmul53 : tv = (m : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    dsimp only [m]; rw [htv_eq]; push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) _, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; omega
  have hhalf : (2 : ℝ) ^ (52 : ℕ) * (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 := by
    rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hone : (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (-53 : ℤ) = 1 := by
    rw [← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hm_lo : (2 : ℤ) ^ 52 < m := by
    have h1 : ((2 : ℝ) ^ (52 : ℕ)) * (2 : ℝ) ^ (-53 : ℤ) < (m : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
      rw [← hmul53]; exact hhalf.trans_lt htv_gt
    exact_mod_cast (lt_of_mul_lt_mul_right h1 (by positivity))
  have hm_hi : m ≤ (2 : ℤ) ^ 53 := by
    have h1 : (m : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ≤ ((2 : ℝ) ^ (53 : ℕ)) * (2 : ℝ) ^ (-53 : ℤ) := by
      rw [← hmul53]; exact htv_le.trans_eq hone.symm
    exact_mod_cast (le_of_mul_le_mul_right h1 (by positivity))
  refine ⟨(2 : ℤ) ^ 53 - m, -53, by rw [abs_le]; constructor <;> omega, by norm_num, ?_⟩
  rw [hmul53, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  calc 1 - (m : ℝ) * (2 : ℝ) ^ (-53 : ℤ)
      = (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (-53 : ℤ) - (m : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by rw [hone]
    _ = ((2 : ℝ) ^ (53 : ℕ) - (m : ℝ)) * (2 : ℝ) ^ (-53 : ℤ) := by ring

private lemma sqrt_coeff_88 : 88 * u ≤ (1 - u) * (1 - u) * (90 * u) * (1 - 14 * u) := by
  have h1 : 1 - 16 * u ≤ (1 - u) * (1 - u) * (1 - 14 * u) := by
    have ha : 1 - 2 * u ≤ (1 - u) * (1 - u) := by
      have : (1 - u) * (1 - u) - (1 - 2 * u) = u ^ 2 := by ring
      linarith only [this, sq_nonneg u]
    have hb : 1 - 16 * u ≤ (1 - 2 * u) * (1 - 14 * u) := by
      have : (1 - 2 * u) * (1 - 14 * u) - (1 - 16 * u) = 28 * u ^ 2 := by ring
      linarith only [this, sq_nonneg u]
    have hm := mul_le_mul_of_nonneg_right ha (by linarith only [u_lt] : 0 ≤ 1 - 14 * u)
    linarith only [hb, hm]
  have h2 : 88 ≤ (1 - 16 * u) * 90 := by linarith only [u_lt]
  have hm1 := mul_le_mul_of_nonneg_right h2 u_pos.le
  have hm2 := mul_le_mul_of_nonneg_right h1 (by linarith only [u_pos] : 0 ≤ 90 * u)
  linarith only [hm1, hm2]

private lemma sqrt_coeff_main :
    1 ≤ (1 - u) * (1 - u) * (1 - u) * (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9)) *
      (1 - 14 * u) * (1 - u) * (1 - 10 * (1 / 10 ^ 11 : ℝ)) := by
  have ha : 1 - 18 * u ≤ (1 - u) * (1 - u) * (1 - u) * (1 - 14 * u) * (1 - u) := by
    have h1 : 1 - 2 * u ≤ (1 - u) * (1 - u) := by
      have : (1 - u) * (1 - u) - (1 - 2 * u) = u ^ 2 := by ring
      linarith only [this, sq_nonneg u]
    have h2 : 1 - 3 * u ≤ (1 - u) * (1 - u) * (1 - u) := by
      have : (1 - 2 * u) * (1 - u) - (1 - 3 * u) = 2 * u ^ 2 := by ring
      have hm := mul_le_mul_of_nonneg_right h1 (by linarith only [u_lt] : 0 ≤ 1 - u)
      linarith only [this, sq_nonneg u, hm]
    have h3 : 1 - 17 * u ≤ (1 - u) * (1 - u) * (1 - u) * (1 - 14 * u) := by
      have : (1 - 3 * u) * (1 - 14 * u) - (1 - 17 * u) = 42 * u ^ 2 := by ring
      have hm := mul_le_mul_of_nonneg_right h2 (by linarith only [u_lt] : 0 ≤ 1 - 14 * u)
      linarith only [this, sq_nonneg u, hm]
    have h4 : 1 - 18 * u ≤ (1 - 17 * u) * (1 - u) := by
      have : (1 - 17 * u) * (1 - u) - (1 - 18 * u) = 17 * u ^ 2 := by ring
      linarith only [this, sq_nonneg u]
    have hm := mul_le_mul_of_nonneg_right h3 (by linarith only [u_lt] : 0 ≤ 1 - u)
    linarith only [h4, hm]
  have hb : 1 + (5 / 10 : ℝ) * (1 / 10 ^ 9) ≤ (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9)) * (1 - 10 * (1 / 10 ^ 11 : ℝ)) := by norm_num
  have hc : 1 ≤ (1 - 18 * u) * (1 + (5 / 10 : ℝ) * (1 / 10 ^ 9)) := by
    have : (1 - 18 * u) * (1 + (5 / 10 : ℝ) * (1 / 10 ^ 9)) - 1 =
        (5 / 10 : ℝ) * (1 / 10 ^ 9) - 18 * (1 + (5 / 10 : ℝ) * (1 / 10 ^ 9)) * u := by ring
    have hu : 18 * (1 + (5 / 10 : ℝ) * (1 / 10 ^ 9)) * u ≤ 36 * (1 / 10 ^ 15) := by
      calc 18 * (1 + (5 / 10 : ℝ) * (1 / 10 ^ 9)) * u ≤ 36 * u := by linarith only [u_pos]
        _ ≤ 36 * (1 / 10 ^ 15) := by linarith only [u_lt]
    have hnum : (36 : ℝ) * (1 / 10 ^ 15) ≤ (5 / 10 : ℝ) * (1 / 10 ^ 9) := by norm_num
    linarith only [this, hu, hnum]
  have hm := mul_le_mul ha hb (by norm_num) (by linarith only [u_lt, ha])
  have heq : (1 - u) * (1 - u) * (1 - u) * (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9)) *
      (1 - 14 * u) * (1 - u) * (1 - 10 * (1 / 10 ^ 11 : ℝ)) =
      ((1 - u) * (1 - u) * (1 - u) * (1 - 14 * u) * (1 - u)) *
      ((1 + (8 / 10 : ℝ) * (1 / 10 ^ 9)) * (1 - 10 * (1 / 10 ^ 11 : ℝ))) := by ring
  rw [heq]; exact hc.trans hm

private lemma sqrt_omr_lo (M : ArithModel)
    {ratio oneSub rt omr : Float64Val} {y : ℝ}
    (hratio_fin : ratio.IsFin) (hratio_nn : 0 ≤ ratio.val) (hratio_le1 : ratio.val ≤ 1)
    (hfratio_ge : (1 - 10 * (1 / 10 ^ 11 : ℝ)) * (1 - Real.sqrt (1 - y)) - 10 ^ 5 * etaMin ≤ 1 - Real.sqrt (1 - ratio.val))
    (honeSub_eq : oneSub.val = M.rn (1 - ratio.val))
    (hrt_eq : rt.val = M.rn (Real.sqrt oneSub.val))
    (hrt_le1 : rt.val ≤ 1)
    (homr_eq : omr.val = M.rn (1 - rt.val)) :
    (1 - u) * ((1 - 10 * (1 / 10 ^ 11 : ℝ)) * (1 - Real.sqrt (1 - y)) - 10 ^ 5 * etaMin) - 4 * u - 4 * etaMin ≤ omr.val := by
  have hrt_sq_le : Real.sqrt oneSub.val ≤ Real.sqrt (1 - ratio.val) + u := by
    have hsq : oneSub.val ≤ (Real.sqrt (1 - ratio.val) + u) ^ 2 := by
      have hms := Real.mul_self_sqrt (show 0 ≤ 1 - ratio.val by linarith only [hratio_le1])
      have hsr_le1 : Real.sqrt (1 - ratio.val) ≤ 1 :=
        (Real.sqrt_le_sqrt (show 1 - ratio.val ≤ 1 by linarith only [hratio_nn])).trans_eq Real.sqrt_one
      by_cases hbig : (1 / 2 : ℝ) ≤ 1 - ratio.val
      · have hs_err := rn_abs_sub_le_of_ge M (x := 1 - ratio.val) (by
          rw [abs_of_nonneg (show 0 ≤ 1 - ratio.val by linarith only [hbig])]
          exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -1)).trans (by norm_num; linarith only [hbig]))
        rw [abs_of_nonneg (show 0 ≤ 1 - ratio.val by linarith only [hbig])] at hs_err
        rw [← honeSub_eq, abs_le] at hs_err
        have h1 : oneSub.val ≤ (1 + u) * (1 - ratio.val) := by linarith only [hs_err.2]
        have hsr_lo : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ratio.val) := by
          calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt (1 - ratio.val) := Real.sqrt_le_sqrt (by linarith only [hbig])
        have h2 : u * (1 - ratio.val) ≤ 2 * u * Real.sqrt (1 - ratio.val) := by
          have : 1 - ratio.val ≤ 1 := by linarith only [hratio_nn]
          have : 1 - ratio.val ≤ 2 * Real.sqrt (1 - ratio.val) := by linarith only [this, hsr_lo]
          calc u * (1 - ratio.val) ≤ u * (2 * Real.sqrt (1 - ratio.val)) := mul_le_mul_of_nonneg_left this u_pos.le
            _ = 2 * u * Real.sqrt (1 - ratio.val) := by ring
        have hexp : (Real.sqrt (1 - ratio.val) + u) ^ 2 = (1 - ratio.val) + 2 * u * Real.sqrt (1 - ratio.val) + u ^ 2 := by
          nlinarith only [hms]
        linarith only [h1, h2, hexp, sq_nonneg u]
      · push Not at hbig
        obtain ⟨tv, htv, htq⟩ := exists_finite_of_isFin hratio_fin
        rw [htq] at hbig hratio_le1 honeSub_eq; dsimp only [Float64Val.val] at hbig hratio_le1 honeSub_eq
        have hster := sterbenz_one_sub htv (by linarith only [hbig]) hratio_le1
        have heq : oneSub.val = 1 - tv := by
          change oneSub.val = M.rn (1 - tv) at honeSub_eq
          rw [honeSub_eq]; exact (rnd_01 M).1.2.2.1 (1 - tv) hster
        rw [heq, htq]; dsimp only [Float64Val.val]
        have hexp : (Real.sqrt (1 - tv) + u) ^ 2 = (1 - tv) + 2 * u * Real.sqrt (1 - tv) + u ^ 2 := by
          have hms' : Real.sqrt (1 - tv) * Real.sqrt (1 - tv) = 1 - tv :=
            Real.mul_self_sqrt (by linarith only [hratio_le1])
          nlinarith only [hms']
        have hcross : 0 ≤ 2 * u * Real.sqrt (1 - tv) := mul_nonneg (by linarith only [u_pos]) (Real.sqrt_nonneg _)
        linarith only [hexp, hcross, sq_nonneg u]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith only [Real.sqrt_nonneg (1 - ratio.val), u_pos]))
  have hrt_err := rn_abs_sub_le M (Real.sqrt oneSub.val)
  rw [← hrt_eq, abs_of_nonneg (Real.sqrt_nonneg _)] at hrt_err
  have hrt_hi : rt.val ≤ Real.sqrt (1 - ratio.val) + 3 * u + 2 * etaMin := by
    have hsr_le1 : Real.sqrt (1 - ratio.val) ≤ 1 :=
      (Real.sqrt_le_sqrt (show 1 - ratio.val ≤ 1 by linarith only [hratio_nn])).trans_eq Real.sqrt_one
    have h1 : rt.val ≤ (1 + u) * Real.sqrt oneSub.val + etaMin / 2 := by linarith only [(abs_le.mp hrt_err).2]
    have h2 : (1 + u) * Real.sqrt oneSub.val ≤ (1 + u) * (Real.sqrt (1 - ratio.val) + u) :=
      mul_le_mul_of_nonneg_left hrt_sq_le (by linarith only [u_pos])
    have h3 : u * Real.sqrt (1 - ratio.val) ≤ u := by
      calc u * Real.sqrt (1 - ratio.val) ≤ u * 1 := mul_le_mul_of_nonneg_left hsr_le1 u_pos.le
        _ = u := mul_one _
    have h4 : u ^ 2 ≤ u := by
      have := mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith only [u_lt]) u_pos.le; linarith only [this]
    linarith only [h1, h2, h3, h4, etaMin_pos]
  have ho_err := rn_abs_sub_le M (1 - rt.val)
  rw [abs_of_nonneg (show 0 ≤ 1 - rt.val by linarith only [hrt_le1])] at ho_err
  rw [← homr_eq, abs_le] at ho_err
  have h1 : (1 - u) * (1 - rt.val) - etaMin / 2 ≤ omr.val := by linarith only [ho_err.1]
  have h2 : (1 - u) * (1 - (Real.sqrt (1 - ratio.val) + 3 * u + 2 * etaMin)) ≤ (1 - u) * (1 - rt.val) :=
    mul_le_mul_of_nonneg_left (by linarith only [hrt_hi]) (by linarith only [u_lt])
  have h3 : (1 - u) * (3 * u + 2 * etaMin) ≤ 4 * u + 3 * etaMin := by
    have ha : (1 - u) * (3 * u) ≤ 3 * u := by
      calc (1 - u) * (3 * u) ≤ 1 * (3 * u) := mul_le_mul_of_nonneg_right (by linarith only [u_pos]) (by linarith only [u_pos])
        _ = 3 * u := one_mul _
    have hb : (1 - u) * (2 * etaMin) ≤ 2 * etaMin := by
      calc (1 - u) * (2 * etaMin) ≤ 1 * (2 * etaMin) := mul_le_mul_of_nonneg_right (by linarith only [u_pos]) (by linarith only [etaMin_pos])
        _ = 2 * etaMin := one_mul _
    linarith only [ha, hb, u_pos, etaMin_pos]
  have h4 : (1 - u) * ((1 - 10 * (1 / 10 ^ 11 : ℝ)) * (1 - Real.sqrt (1 - y)) - 10 ^ 5 * etaMin) ≤
      (1 - u) * (1 - Real.sqrt (1 - ratio.val)) :=
    mul_le_mul_of_nonneg_left hfratio_ge (by linarith only [u_lt])
  linarith only [h1, h2, h3, h4, etaMin_pos]

private lemma sqrt_fratio_ge (M : ArithModel)
    {r1 cnorm sv rv : ℝ}
    (hr1_nn : 0 ≤ r1) (hcn_pos : 0 < cnorm) (hsz_pos : 0 < sv) (hsz_hi : sv ≤ (1 + 6 * u) * cnorm)
    (h1my_ge : (1 / 2 : ℝ) * (1 / 10 ^ 9) ≤ 1 - r1 / cnorm)
    (hrv_le1 : rv ≤ 1)
    (hcase : r1 / cnorm ≤ rv ∨ rv = M.rn (r1 / sv)) :
    (1 - 10 * (1 / 10 ^ 11 : ℝ)) * (1 - Real.sqrt (1 - r1 / cnorm)) - 10 ^ 5 * etaMin ≤
      1 - Real.sqrt (1 - rv) := by
  set y : ℝ := r1 / cnorm
  have hy_nn : 0 ≤ y := div_nonneg hr1_nn hcn_pos.le
  have hsqrt_1my_ge : (2 : ℝ) / 10 ^ 5 ≤ Real.sqrt (1 - y) := by
    calc (2 : ℝ) / 10 ^ 5 = Real.sqrt (((2 : ℝ) / 10 ^ 5) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - y) := Real.sqrt_le_sqrt (by linarith only [h1my_ge])
  rcases hcase with hcmp | hrv_eq
  · have hsr : Real.sqrt (1 - rv) ≤ Real.sqrt (1 - y) := Real.sqrt_le_sqrt (by linarith only [hcmp])
    have hfy_nn : 0 ≤ 1 - Real.sqrt (1 - y) := by
      have := (Real.sqrt_le_sqrt (show 1 - y ≤ 1 by linarith only [hy_nn])).trans_eq Real.sqrt_one
      linarith only [this]
    have hmul : (1 - 10 * (1 / 10 ^ 11 : ℝ)) * (1 - Real.sqrt (1 - y)) ≤ 1 - Real.sqrt (1 - y) := by
      calc (1 - 10 * (1 / 10 ^ 11 : ℝ)) * (1 - Real.sqrt (1 - y))
          ≤ 1 * (1 - Real.sqrt (1 - y)) := mul_le_mul_of_nonneg_right (by norm_num) hfy_nn
        _ = 1 - Real.sqrt (1 - y) := one_mul _
    linarith only [hsr, hmul, etaMin_pos]
  · by_cases hcmp : y ≤ rv
    · have hsr : Real.sqrt (1 - rv) ≤ Real.sqrt (1 - y) := Real.sqrt_le_sqrt (by linarith only [hcmp])
      have hfy_nn : 0 ≤ 1 - Real.sqrt (1 - y) := by
        have := (Real.sqrt_le_sqrt (show 1 - y ≤ 1 by linarith only [hy_nn])).trans_eq Real.sqrt_one
        linarith only [this]
      have hmul : (1 - 10 * (1 / 10 ^ 11 : ℝ)) * (1 - Real.sqrt (1 - y)) ≤ 1 - Real.sqrt (1 - y) := by
        calc (1 - 10 * (1 / 10 ^ 11 : ℝ)) * (1 - Real.sqrt (1 - y))
            ≤ 1 * (1 - Real.sqrt (1 - y)) := mul_le_mul_of_nonneg_right (by norm_num) hfy_nn
          _ = 1 - Real.sqrt (1 - y) := one_mul _
      linarith only [hsr, hmul, etaMin_pos]
    · push Not at hcmp
      have hdiv_err := rn_abs_sub_le M (r1 / sv)
      rw [← hrv_eq, abs_of_nonneg (div_nonneg hr1_nn hsz_pos.le), abs_le] at hdiv_err
      have hratio_lo : (1 - 8 * u) * y - etaMin / 2 ≤ rv := by
        have h1 : (1 - u) * (r1 / sv) - etaMin / 2 ≤ rv := by linarith only [hdiv_err.1]
        have h2 : y / (1 + 6 * u) ≤ r1 / sv := by
          rw [show y / (1 + 6 * u) = r1 / ((1 + 6 * u) * cnorm) by dsimp only [y]; field_simp]
          exact div_le_div_of_nonneg_left hr1_nn hsz_pos hsz_hi
        have h3 : (1 - 8 * u) ≤ (1 - u) / (1 + 6 * u) := by
          rw [le_div_iff₀ (by linarith only [u_pos])]
          have heq : (1 - u) - (1 - 8 * u) * (1 + 6 * u) = u * (1 + 48 * u) := by ring
          linarith only [heq, mul_nonneg u_pos.le (show 0 ≤ 1 + 48 * u by linarith only [u_pos])]
        have h4 : (1 - 8 * u) * y ≤ (1 - u) * (r1 / sv) := by
          calc (1 - 8 * u) * y ≤ ((1 - u) / (1 + 6 * u)) * y := mul_le_mul_of_nonneg_right h3 hy_nn
            _ = (1 - u) * (y / (1 + 6 * u)) := by ring
            _ ≤ (1 - u) * (r1 / sv) := mul_le_mul_of_nonneg_left h2 (by linarith only [u_lt])
        linarith only [h1, h4]
      have hdiff_r : y - rv ≤ 8 * u * y + etaMin / 2 := by linarith only [hratio_lo]
      have hsq_diff : Real.sqrt (1 - rv) - Real.sqrt (1 - y) ≤
          (y - rv) / (2 * Real.sqrt (1 - y)) := by
        have hpos : 0 < Real.sqrt (1 - rv) + Real.sqrt (1 - y) := by
          linarith only [Real.sqrt_nonneg (1 - rv), hsqrt_1my_ge]
        have hprod : (Real.sqrt (1 - rv) - Real.sqrt (1 - y)) *
            (Real.sqrt (1 - rv) + Real.sqrt (1 - y)) = y - rv := by
          have hsq1 := Real.mul_self_sqrt (show 0 ≤ 1 - rv by linarith only [hrv_le1])
          have hsq2 := Real.mul_self_sqrt (show 0 ≤ 1 - y by linarith only [h1my_ge])
          linarith only [hsq1, hsq2, show (Real.sqrt (1 - rv) - Real.sqrt (1 - y)) *
            (Real.sqrt (1 - rv) + Real.sqrt (1 - y)) =
            Real.sqrt (1 - rv) * Real.sqrt (1 - rv) - Real.sqrt (1 - y) * Real.sqrt (1 - y) by ring]
        calc Real.sqrt (1 - rv) - Real.sqrt (1 - y)
            = (y - rv) / (Real.sqrt (1 - rv) + Real.sqrt (1 - y)) := by
              rw [eq_div_iff (ne_of_gt hpos)]; exact hprod
          _ ≤ (y - rv) / (2 * Real.sqrt (1 - y)) :=
              div_le_div_of_nonneg_left (by linarith only [hcmp]) (by linarith only [hsqrt_1my_ge])
                (by linarith only [Real.sqrt_le_sqrt (show 1 - y ≤ 1 - rv by linarith only [hcmp])])
      have hfy_ge : y / 2 ≤ 1 - Real.sqrt (1 - y) := by
        have hle2 : 1 + Real.sqrt (1 - y) ≤ 2 := by
          linarith only [(Real.sqrt_le_sqrt (show 1 - y ≤ 1 by linarith only [hy_nn])).trans_eq Real.sqrt_one]
        have hprod : (1 - Real.sqrt (1 - y)) * (1 + Real.sqrt (1 - y)) = y := by
          have hsq := Real.mul_self_sqrt (show 0 ≤ 1 - y by linarith only [h1my_ge])
          linarith only [hsq, show (1 - Real.sqrt (1 - y)) * (1 + Real.sqrt (1 - y)) =
            1 - Real.sqrt (1 - y) * Real.sqrt (1 - y) by ring]
        have hfy_nn : 0 ≤ 1 - Real.sqrt (1 - y) := by
          have := (Real.sqrt_le_sqrt (show 1 - y ≤ 1 by linarith only [hy_nn])).trans_eq Real.sqrt_one
          linarith only [this]
        have hm := mul_le_mul_of_nonneg_left hle2 hfy_nn
        linarith only [hprod, hm]
      have h7u : 8 * u / Real.sqrt (1 - y) ≤ 10 * (1 / 10 ^ 11 : ℝ) := by
        rw [div_le_iff₀ (by linarith only [hsqrt_1my_ge])]
        have hm := mul_le_mul_of_nonneg_left hsqrt_1my_ge (by norm_num : (0 : ℝ) ≤ 10 * (1 / 10 ^ 11 : ℝ))
        linarith only [hm, u_lt_2]
      have hstep : (y - rv) / (2 * Real.sqrt (1 - y)) ≤
          10 * (1 / 10 ^ 11 : ℝ) * (1 - Real.sqrt (1 - y)) + (etaMin / 2) / (2 * (2 / 10 ^ 5)) := by
        calc (y - rv) / (2 * Real.sqrt (1 - y))
            ≤ (8 * u * y + etaMin / 2) / (2 * Real.sqrt (1 - y)) :=
              div_le_div_of_nonneg_right hdiff_r (by linarith only [hsqrt_1my_ge])
          _ = (8 * u / Real.sqrt (1 - y)) * (y / 2) + (etaMin / 2) / (2 * Real.sqrt (1 - y)) := by ring
          _ ≤ 10 * (1 / 10 ^ 11 : ℝ) * (1 - Real.sqrt (1 - y)) + (etaMin / 2) / (2 * (2 / 10 ^ 5)) :=
              add_le_add (mul_le_mul h7u hfy_ge (by linarith only [hy_nn]) (by norm_num))
                (div_le_div_of_nonneg_left (by linarith only [etaMin_pos]) (by norm_num) (by linarith only [hsqrt_1my_ge]))
      have he_bd : (etaMin / 2) / (2 * (2 / 10 ^ 5)) ≤ 10 ^ 5 * etaMin := by
        have heq : (etaMin / 2) / (2 * (2 / 10 ^ 5)) = ((10 ^ 5 : ℝ) / 8) * etaMin := by ring
        linarith only [heq, etaMin_pos]
      linarith only [hsq_diff, hstep, he_bd]

private lemma sqrt_sp_lo
    {sc rtN raV omrV u9 sp sp1a sp1 sp2 cf14 y : ℝ}
    (hsc_nn : 0 ≤ sc) (hsc_lo : (2 : ℝ) ^ (-150 : ℤ) ≤ sc)
    (hrtN_nn : 0 ≤ rtN) (hroot_err : rtN - sc ≤ 8 * u * rtN)
    (hra_nn : 0 ≤ raV) (hra_lo : (1 - 14 * u) * sc ≤ raV) (hra_hi_raw : raV ≤ (1 + 6 * u) * rtN)
    (homr_nn : 0 ≤ omrV)
    (homr_lo : (1 - u) * ((1 - 10 * (1 / 10 ^ 11 : ℝ)) * (1 - Real.sqrt (1 - y)) - 10 ^ 5 * etaMin) - 4 * u - 4 * etaMin ≤ omrV)
    (hu9_lo : 1 + (8 / 10 : ℝ) * (1 / 10 ^ 9) ≤ u9) (hu9_hi : u9 ≤ 1.001)
    (hcf_lo : (1 - u) * (90 * u) ≤ cf14) (hcf_nn : 0 ≤ cf14)
    (hy_nn : 0 ≤ y)
    (hsp1a_lo : (1 - u) * (raV * omrV) - etaMin / 2 ≤ sp1a)
    (hsp1_lo : (1 - u) * sp1a * u9 - etaMin / 2 ≤ sp1)
    (hsp2_lo : (1 - u) * (cf14 * raV) - etaMin / 2 ≤ sp2)
    (hsp_raw : (1 - u) * (sp1 + sp2) - etaMin / 2 ≤ sp) :
    sc * (1 - Real.sqrt (1 - y)) ≤ sp := by
  have hsp2_lo' : 88 * u * sc - etaMin / 2 ≤ sp2 := by
    have hprod : (1 - u) * (90 * u) * ((1 - 14 * u) * sc) ≤ cf14 * raV :=
      mul_le_mul hcf_lo hra_lo (mul_nonneg (by linarith only [u_lt]) hsc_nn) hcf_nn
    have h2 := mul_le_mul_of_nonneg_left hprod (by linarith only [u_lt] : 0 ≤ 1 - u)
    have h3 := mul_le_mul_of_nonneg_right sqrt_coeff_88 hsc_nn
    linarith only [hsp2_lo, h2, h3]
  have hfy_nn : 0 ≤ 1 - Real.sqrt (1 - y) := by
    have := (Real.sqrt_le_sqrt (show 1 - y ≤ 1 by linarith only [hy_nn])).trans_eq Real.sqrt_one
    linarith only [this]
  have hsn_2 : etaMin ≤ (10 : ℝ) ^ (-6 : ℤ) * u * sc := by
    have h1 : (2 : ℝ) ^ (-203 : ℤ) = u * (2 : ℝ) ^ (-150 : ℤ) := by
      rw [u_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h2 : etaMin ≤ (10 : ℝ) ^ (-6 : ℤ) * (2 : ℝ) ^ (-203 : ℤ) := by
      have h10 : (2 : ℝ) ^ (-20 : ℤ) ≤ (10 : ℝ) ^ (-6 : ℤ) := by norm_num
      calc etaMin = (2 : ℝ) ^ (-1074 : ℤ) := etaMin_eq
        _ ≤ (2 : ℝ) ^ (-223 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ (-20 : ℤ) * (2 : ℝ) ^ (-203 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (10 : ℝ) ^ (-6 : ℤ) * (2 : ℝ) ^ (-203 : ℤ) :=
            mul_le_mul_of_nonneg_right h10 (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hsc_lo (mul_nonneg (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ (-6 : ℤ)) u_pos.le)
    rw [h1, ← mul_assoc] at h2
    linarith only [h2, h3]
  have hsp_comb :
      (1 - u) * ((1 - u) * ((1 - u) * (raV * omrV) - etaMin / 2) * u9 - etaMin / 2) +
      (1 - u) * (88 * u * sc - etaMin / 2) - etaMin / 2 ≤ sp := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsp1a_lo (by linarith only [u_lt] : 0 ≤ 1 - u))
      (by linarith only [hu9_lo] : 0 ≤ u9)
    have h1 : (1 - u) * ((1 - u) * (raV * omrV) - etaMin / 2) * u9 - etaMin / 2 ≤ sp1 := by
      linarith only [hsp1_lo, hm]
    have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 hsp2_lo') (by linarith only [u_lt] : 0 ≤ 1 - u)
    linarith only [hsp_raw, h2]
  have h1_term :
      sc * (1 - Real.sqrt (1 - y)) - 6 * u * sc ≤
      (1 - u) * (1 - u) * (1 - u) * (raV * omrV) * u9 := by
    have hra_hi : raV ≤ 1.001 * sc := by
      have hrb : rtN ≤ (1 + 9 * u) * sc := by
        have h1 : (1 - 8 * u) * rtN ≤ sc := by linarith only [hroot_err]
        have h2 : 1 ≤ (1 - 8 * u) * (1 + 9 * u) := by
          have : (1 - 8 * u) * (1 + 9 * u) - 1 = u * (1 - 72 * u) := by ring
          linarith only [this, mul_nonneg u_pos.le (show 0 ≤ 1 - 72 * u by linarith only [u_lt])]
        linarith only [mul_le_mul_of_nonneg_left h1 (by linarith only [u_pos] : 0 ≤ 1 + 9 * u),
          mul_le_mul_of_nonneg_right h2 hrtN_nn]
      have h1 := mul_le_mul_of_nonneg_left hrb (by linarith only [u_pos] : 0 ≤ 1 + 6 * u)
      have hc : (1 + 6 * u) * (1 + 9 * u) ≤ 1.001 := by
        have : (1 + 6 * u) * (1 + 9 * u) = 1 + 15 * u + 54 * u ^ 2 := by ring
        have hu2 : u ^ 2 ≤ u := by
          have := mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith only [u_lt]) u_pos.le; linarith only [this]
        linarith only [this, hu2, u_lt]
      linarith only [hra_hi_raw, h1, mul_le_mul_of_nonneg_right hc hsc_nn]
    have hromr : (1 - 14 * u) * (1 - u) * (1 - 10 * (1 / 10 ^ 11 : ℝ)) *
        (sc * (1 - Real.sqrt (1 - y))) -
        (4 * u + (10 ^ 5 + 4) * etaMin) * raV ≤ raV * omrV := by
      have h1 : (1 - u) * (1 - 10 * (1 / 10 ^ 11 : ℝ)) * (1 - Real.sqrt (1 - y)) -
          (4 * u + (10 ^ 5 + 4) * etaMin) ≤ omrV := by
        have he1 : (1 - u) * (10 ^ 5 * etaMin) ≤ 10 ^ 5 * etaMin := by
          calc (1 - u) * (10 ^ 5 * etaMin) ≤ 1 * (10 ^ 5 * etaMin) :=
                mul_le_mul_of_nonneg_right (by linarith only [u_pos]) (by linarith only [etaMin_pos])
            _ = 10 ^ 5 * etaMin := one_mul _
        linarith only [homr_lo, he1]
      have h2 := mul_le_mul_of_nonneg_left h1 hra_nn
      have hc_nn : 0 ≤ (1 - u) * (1 - 10 * (1 / 10 ^ 11 : ℝ)) * (1 - Real.sqrt (1 - y)) :=
        mul_nonneg (mul_nonneg (by linarith only [u_lt]) (by norm_num)) hfy_nn
      have h3 := mul_le_mul_of_nonneg_right hra_lo hc_nn
      linarith only [h2, h3]
    have hmain := mul_le_mul_of_nonneg_right sqrt_coeff_main (mul_nonneg hsc_nn hfy_nn)
    have hpos_m : 0 ≤ (1 - u) * (1 - u) * (1 - u) * u9 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [u_lt]) (by linarith only [u_lt])) (by linarith only [u_lt])) (by linarith only [hu9_lo])
    have hstep1 := mul_le_mul_of_nonneg_left hromr hpos_m
    have hstep2 : (1 - u) * (1 - u) * (1 - u) * (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9)) * (1 - 14 * u) * (1 - u) * (1 - 10 * (1 / 10 ^ 11 : ℝ)) *
        (sc * (1 - Real.sqrt (1 - y))) ≤
        (1 - u) * (1 - u) * (1 - u) * u9 * ((1 - 14 * u) * (1 - u) * (1 - 10 * (1 / 10 ^ 11 : ℝ)) *
        (sc * (1 - Real.sqrt (1 - y)))) := by
      have hrest_nn : 0 ≤ (1 - u) * (1 - u) * (1 - u) * ((1 - 14 * u) * (1 - u) * (1 - 10 * (1 / 10 ^ 11 : ℝ)) *
          (sc * (1 - Real.sqrt (1 - y)))) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [u_lt]) (by linarith only [u_lt])) (by linarith only [u_lt]))
          (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [u_lt]) (by linarith only [u_lt])) (by norm_num))
            (mul_nonneg hsc_nn hfy_nn))
      have hm := mul_le_mul_of_nonneg_right hu9_lo hrest_nn
      linarith only [hm]
    have h1_4 : (1 - u) * (1 - u) * (1 - u) * u9 * ((4 * u + (10 ^ 5 + 4) * etaMin) * raV) ≤ 6 * u * sc := by
      have hfac : (1 - u) * (1 - u) * (1 - u) ≤ 1 := by
        have h1 : (1 - u) * (1 - u) ≤ 1 := by
          have := mul_le_mul (show 1 - u ≤ 1 by linarith only [u_pos]) (show 1 - u ≤ 1 by linarith only [u_pos]) (by linarith only [u_lt]) zero_le_one
          linarith only [this]
        have := mul_le_mul h1 (show 1 - u ≤ 1 by linarith only [u_pos]) (by linarith only [u_lt]) zero_le_one
        linarith only [this]
      have h5e : (10 ^ 5 + 4) * etaMin ≤ u := by
        have h5 : (10 ^ 5 + 4 : ℝ) * (2 : ℝ) ^ (-147 : ℤ) ≤ 1 := by norm_num
        have h6 : etaMin ≤ (2 : ℝ) ^ (-147 : ℤ) * u := by
          calc etaMin = (2 : ℝ) ^ (-1074 : ℤ) := etaMin_eq
            _ ≤ (2 : ℝ) ^ (-200 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            _ = (2 : ℝ) ^ (-147 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            _ = (2 : ℝ) ^ (-147 : ℤ) * u := by rw [u_eq]
        have h7 := mul_le_mul_of_nonneg_left h6 (by norm_num : (0 : ℝ) ≤ 10 ^ 5 + 4)
        have h8 := mul_le_mul_of_nonneg_right h5 u_pos.le
        linarith only [h7, h8]
      have hm1 : (1 - u) * (1 - u) * (1 - u) * u9 ≤ 1.001 := by
        have := mul_le_mul hfac hu9_hi (by linarith only [hu9_lo]) zero_le_one; linarith only [this]
      have hm2 : (4 * u + (10 ^ 5 + 4) * etaMin) * raV ≤ (5 * u) * (1.001 * sc) :=
        mul_le_mul (by linarith only [h5e]) hra_hi hra_nn (by linarith only [u_pos])
      have hm3 := mul_le_mul hm1 hm2 (mul_nonneg (by linarith only [u_pos, etaMin_pos]) hra_nn) (by norm_num)
      have hnum : (1.001 : ℝ) * (5 * 1.001) ≤ 6 := by norm_num
      have hm4 := mul_le_mul_of_nonneg_right hnum (mul_nonneg u_pos.le hsc_nn)
      linarith only [hm3, hm4]
    linarith only [hmain, hstep1, hstep2, h1_4]
  have htail : (1 - u) * ((1 - u) * (etaMin / 2) * u9 + etaMin / 2) + (1 - u) * (etaMin / 2) + etaMin / 2 ≤ 4 * etaMin := by
    have ha : (1 - u) * (etaMin / 2) * u9 ≤ etaMin := by
      have h1 := mul_le_mul (show 1 - u ≤ 1 by linarith only [u_pos]) hu9_hi (by linarith only [hu9_lo]) zero_le_one
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [etaMin_pos] : 0 ≤ etaMin / 2)
      linarith only [h2, etaMin_pos]
    have hb : (1 - u) * (etaMin / 2) ≤ etaMin / 2 := by
      calc (1 - u) * (etaMin / 2) ≤ 1 * (etaMin / 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [u_pos]) (by linarith only [etaMin_pos])
        _ = etaMin / 2 := one_mul _
    have hc : (1 - u) * ((1 - u) * (etaMin / 2) * u9 + etaMin / 2) ≤ 1 * (etaMin + etaMin / 2) :=
      mul_le_mul (by linarith only [u_pos]) (add_le_add ha le_rfl)
        (add_nonneg (mul_nonneg (mul_nonneg (by linarith only [u_lt]) (by linarith only [etaMin_pos])) (by linarith only [hu9_lo])) (by linarith only [etaMin_pos]))
        zero_le_one
    linarith only [hb, hc, etaMin_pos]
  have h1_6 : 6 * u * sc + 4 * etaMin ≤ (1 - u) * (88 * u * sc) := by
    have h1 : 4 * etaMin ≤ u * sc := by
      have := mul_le_mul_of_nonneg_right (show (4 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) ≤ 1 by norm_num) (mul_nonneg u_pos.le hsc_nn)
      linarith only [hsn_2, this]
    have h2 : 7 * u ≤ (1 - u) * (88 * u) := by
      have := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ (1 - u) * 88 by linarith only [u_lt]) u_pos.le
      linarith only [this]
    linarith only [h1, mul_le_mul_of_nonneg_right h2 hsc_nn]
  linarith only [hsp_comb, h1_term, htail, h1_6]

private lemma sqrt_sp_lo_wrap (M : ArithModel)
    {sc rtN y : ℝ} {ra omr u9F cf14F sp1a sp1 sp2 spread : Float64Val}
    (hsc_nn : 0 ≤ sc) (hsc_lo : (2 : ℝ) ^ (-150 : ℤ) ≤ sc)
    (hrtN_nn : 0 ≤ rtN) (hroot_err : rtN - sc ≤ 8 * u * rtN)
    (hra_nn : 0 ≤ ra.val) (hra_lo : (1 - 14 * u) * sc ≤ ra.val) (hra_hi_raw : ra.val ≤ (1 + 6 * u) * rtN)
    (homr_nn : 0 ≤ omr.val)
    (homr_lo : (1 - u) * ((1 - 10 * (1 / 10 ^ 11 : ℝ)) * (1 - Real.sqrt (1 - y)) - 10 ^ 5 * etaMin) - 4 * u - 4 * etaMin ≤ omr.val)
    (hu9_lo : 1 + (8 / 10 : ℝ) * (1 / 10 ^ 9) ≤ u9F.val)
    (hu9_hi_raw : u9F.val ≤ (1 + u) * (1 + (1 + u) * (1 / 10 ^ 9)))
    (hcf_b : (1 - u) * (1 / 10 ^ 14 : ℝ) ≤ cf14F.val)
    (hy_nn : 0 ≤ y)
    (hsp1a_eq : sp1a.val = M.rn (ra.val * omr.val))
    (hsp1_eq : sp1.val = M.rn (sp1a.val * u9F.val))
    (hsp2_eq : sp2.val = M.rn (cf14F.val * ra.val))
    (hsp_eq : spread.val = M.rn (sp1.val + sp2.val)) :
    sc * (1 - Real.sqrt (1 - y)) ≤ spread.val := by
  have hcf_nn : 0 ≤ cf14F.val := by
    have : 0 ≤ (1 - u) * (1 / 10 ^ 14 : ℝ) := mul_nonneg (by linarith only [u_lt]) (by norm_num)
    linarith only [hcf_b, this]
  have hcf_lo : (1 - u) * (90 * u) ≤ cf14F.val :=
    (mul_le_mul_of_nonneg_left const_1e14_ge (by linarith only [u_lt])).trans hcf_b
  have hsp1a_lo : (1 - u) * (ra.val * omr.val) - etaMin / 2 ≤ sp1a.val := by
    rw [hsp1a_eq]; have h := rn_abs_sub_le M (ra.val * omr.val)
    rw [abs_of_nonneg (mul_nonneg hra_nn homr_nn), abs_le] at h; linarith only [h.1]
  have hsp1a_nn : 0 ≤ sp1a.val := by rw [hsp1a_eq]; exact rn_nonneg (mul_nonneg hra_nn homr_nn)
  have hu9_nn : 0 ≤ u9F.val := by linarith only [hu9_lo]
  have hsp1_lo : (1 - u) * sp1a.val * u9F.val - etaMin / 2 ≤ sp1.val := by
    rw [hsp1_eq]; have h := rn_abs_sub_le M (sp1a.val * u9F.val)
    rw [abs_of_nonneg (mul_nonneg hsp1a_nn hu9_nn), abs_le] at h; linarith only [h.1]
  have hsp2_lo : (1 - u) * (cf14F.val * ra.val) - etaMin / 2 ≤ sp2.val := by
    rw [hsp2_eq]; have h := rn_abs_sub_le M (cf14F.val * ra.val)
    rw [abs_of_nonneg (mul_nonneg hcf_nn hra_nn), abs_le] at h; linarith only [h.1]
  have hsp_nn : 0 ≤ sp1.val + sp2.val :=
    add_nonneg (by rw [hsp1_eq]; exact rn_nonneg (mul_nonneg hsp1a_nn hu9_nn))
      (by rw [hsp2_eq]; exact rn_nonneg (mul_nonneg hcf_nn hra_nn))
  have hsp_raw : (1 - u) * (sp1.val + sp2.val) - etaMin / 2 ≤ spread.val := by
    have h := rn_abs_sub_le M (sp1.val + sp2.val)
    rw [← hsp_eq, abs_of_nonneg hsp_nn, abs_le] at h; linarith only [h.1]
  have hup9_hi : u9F.val ≤ 1.001 := hu9_hi_raw.trans (by
    have h1 : (1 + u) * (1 / 10 ^ 9) ≤ 2 / 10 ^ 9 := by linarith only [u_lt]
    have h2 : (1 + u) * (1 + (1 + u) * (1 / 10 ^ 9)) ≤ (1 + u) * (1 + 2 / 10 ^ 9) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) (by linarith only [u_pos])
    linarith only [h2, u_lt])
  exact sqrt_sp_lo hsc_nn hsc_lo hrtN_nn hroot_err
    hra_nn hra_lo hra_hi_raw homr_nn homr_lo hu9_lo hup9_hi hcf_lo hcf_nn hy_nn
    hsp1a_lo hsp1_lo hsp2_lo hsp_raw

private lemma rnd_361_sqrt
    (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (s1 s2 s3 s4 : ℕ) (d1 : Disc) (z : ℂ)
    (hmc1 : Rnd4cA.DiscMonCentre d1) (hz : d1.InDisc z) :
    Rnd4cA.DiscMonInvSqrt d1 → let ds := d1.sqrt M L s1 s2 s3 s4
      ds.c.IsFin ∧ (ds.r = .posInf ∨ ds.r.IsFin) →
      ds.InDiscOrInf (csqrtExact z) ∧ (ds.r ≠ .posInf → ∀ q : ℂ, d1.InDisc q → 0 < q.re) := by
  obtain ⟨hc1, hr1, hr1_nn, hc1_mon⟩ := hmc1
  obtain ⟨_, _, hzd⟩ := hz
  rintro ⟨_, hc1_hi⟩
  dsimp only
  rintro ⟨hc_fin, hr_fin⟩
  unfold Disc.sqrt at hc_fin hr_fin ⊢
  dsimp only at hc_fin hr_fin ⊢
  have hup9_b := toFloat_one_add_tight M pow2_neg1022_le_1e9 (by norm_num : (1 : ℝ) / 10 ^ 9 ≤ 1 / 10 ^ 8)
  have hup9_lo := up9_lo_bound M
  set right := ltF (M.mul_rn d1.r (M.add_rn float64One (toFloat M (1 / 10 ^ 9)))) d1.c.1
  by_cases hrt : right
  · simp only [hrt, if_true] at hr_fin ⊢
    have hc1_re_pos : 0 < d1.c.val.re := by
      obtain ⟨lv, hlv, _, hlv_nn, hlv_lt⟩ :=
        ltF_mul_rn_nonneg M hr1 hr1_nn hup9_b.1 (by linarith only [hup9_lo]) hc1.1 hrt
      change 0 < d1.c.1.val
      linarith only [hlv_nn, hlv_lt]
    have hc1_ne : d1.c.val ≠ 0 := by intro h; rw [h] at hc1_re_pos; simp at hc1_re_pos
    have hc1_lo : (2 : ℝ) ^ (-300 : ℤ) ≤ ‖d1.c.val‖ := hc1_mon.resolve_left hc1_ne
    have hc1_nrm : (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖d1.c.val‖ :=
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -300)).trans hc1_lo
    have hr_lt_re : d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) < d1.c.val.re := by
      obtain ⟨lv, hlv, hl, hlv_nn, hlv_lt⟩ :=
        ltF_mul_rn_nonneg M hr1 hr1_nn hup9_b.1 (by linarith only [hup9_lo]) hc1.1 hrt
      obtain ⟨cv, hcv, hcq⟩ := exists_finite_of_isFin hc1.1
      change d1.r.val * _ < d1.c.1.val
      rw [hcq] at hlv_lt ⊢; dsimp only [Float64Val.val] at hlv_lt ⊢
      have hval : lv = M.rn (d1.r.val * (M.add_rn float64One (toFloat M (1 / 10 ^ 9))).val) := by
        have h := (rn_mul_fin (show (M.mul_rn d1.r (M.add_rn float64One (toFloat M (1 / 10 ^ 9)))).IsFin by rw [hl]; trivial)).2.2
        rw [hl] at h; exact h
      have hcoef : 1 + (7 / 10 : ℝ) * (1 / 10 ^ 9) ≤ (1 - u) * (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9)) := by nlinarith only [u_lt]
      by_cases hbig : (2 : ℝ) ^ (-500 : ℤ) ≤ d1.r.val
      · set u9 := (M.add_rn float64One (toFloat M (1 / 10 ^ 9))).val
        have hu9_lo : 1 + (8 / 10 : ℝ) * (1 / 10 ^ 9) ≤ u9 := hup9_lo
        have hbig' : (2 : ℝ) ^ (-500 : ℤ) ≤ d1.r.val * u9 := by
          calc (2 : ℝ) ^ (-500 : ℤ) ≤ d1.r.val := hbig
            _ = d1.r.val * 1 := (mul_one _).symm
            _ ≤ d1.r.val * u9 := mul_le_mul_of_nonneg_left (by linarith only [hu9_lo]) hr1_nn
        have hrr' := rn_abs_sub_le_of_ge M (x := d1.r.val * u9) (by
          rw [abs_of_nonneg (mul_nonneg hr1_nn (by linarith only [hu9_lo]))]
          exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -500)).trans hbig')
        rw [abs_of_nonneg (mul_nonneg hr1_nn (by linarith only [hu9_lo])), abs_le] at hrr'
        have h1 : (1 - u) * (d1.r.val * u9) ≤ lv := by rw [hval]; linarith only [hrr'.1]
        have h2 : d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) ≤ (1 - u) * (d1.r.val * u9) := by
          calc d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9))
              ≤ d1.r.val * ((1 - u) * (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9))) := mul_le_mul_of_nonneg_left hcoef hr1_nn
            _ = (1 - u) * (d1.r.val * (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9))) := by ring
            _ ≤ (1 - u) * (d1.r.val * u9) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu9_lo hr1_nn) (by linarith only [u_lt])
        change d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) < cv
        linarith only [h1, h2, hlv_lt]
      · push Not at hbig
        by_cases hcv_sm : cv < (2 : ℝ) ^ (-498 : ℤ)
        · set u9 := (M.add_rn float64One (toFloat M (1 / 10 ^ 9))).val
          have hu9_lo : 1 + (8 / 10 : ℝ) * (1 / 10 ^ 9) ≤ u9 := hup9_lo
          by_cases hr_nrm : (2 : ℝ) ^ (-1022 : ℤ) ≤ d1.r.val * u9
          · have hrr' := rn_abs_sub_le_of_ge M (x := d1.r.val * u9) (by
              rw [abs_of_nonneg (mul_nonneg hr1_nn (by linarith only [hu9_lo]))]; exact hr_nrm)
            rw [abs_of_nonneg (mul_nonneg hr1_nn (by linarith only [hu9_lo])), abs_le] at hrr'
            have h1 : (1 - u) * (d1.r.val * u9) ≤ lv := by rw [hval]; linarith only [hrr'.1]
            have h2 : d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) ≤ (1 - u) * (d1.r.val * u9) := by
              calc d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9))
                  ≤ d1.r.val * ((1 - u) * (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9))) := mul_le_mul_of_nonneg_left hcoef hr1_nn
                _ = (1 - u) * (d1.r.val * (1 + (8 / 10 : ℝ) * (1 / 10 ^ 9))) := by ring
                _ ≤ (1 - u) * (d1.r.val * u9) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu9_lo hr1_nn) (by linarith only [u_lt])
            change d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) < cv
            linarith only [h1, h2, hlv_lt]
          · push Not at hr_nrm
            have hlv_mul : ∃ ml : ℤ, lv = (ml : ℝ) * etaMin := by
              obtain ⟨ml, el, _, hel, hmlv⟩ := hlv.1
              refine ⟨ml * 2 ^ (el + 1074).toNat, ?_⟩
              rw [hmlv, etaMin_eq]; push_cast
              rw [mul_assoc, ← zpow_natCast (2 : ℝ) _, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 2; omega
            have hcv_mul : ∃ mc : ℤ, cv = (mc : ℝ) * etaMin := by
              obtain ⟨mc, ec, _, hec, hmcv⟩ := hcv.1
              refine ⟨mc * 2 ^ (ec + 1074).toNat, ?_⟩
              rw [hmcv, etaMin_eq]; push_cast
              rw [mul_assoc, ← zpow_natCast (2 : ℝ) _, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 2; omega
            obtain ⟨ml, hml⟩ := hlv_mul
            obtain ⟨mc, hmc⟩ := hcv_mul
            have hlt_m : ml < mc := by
              rw [hml, hmc] at hlv_lt
              exact_mod_cast (lt_of_mul_lt_mul_right hlv_lt etaMin_pos.le)
            have hgap : lv + etaMin ≤ cv := by
              rw [hml, hmc]; have : ((ml + 1 : ℤ) : ℝ) ≤ (mc : ℝ) := by exact_mod_cast (show ml + 1 ≤ mc by omega)
              push_cast at this; nlinarith only [this, etaMin_pos]
            have hsub_half : |lv - d1.r.val * u9| ≤ etaMin / 2 := by
              rw [hval]
              have hx_le : |d1.r.val * u9| ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
                rw [abs_of_nonneg (mul_nonneg hr1_nn (by linarith only [hu9_lo]))]; exact hr_nrm.le
              have hnear := (rnd_01 M).1.2.2.2 (d1.r.val * u9)
              set x := d1.r.val * u9
              set m : ℤ := ⌊x / etaMin + 1 / 2⌋
              have hm_bd : |m| ≤ (2 : ℤ) ^ 53 - 1 := by
                have hxe : |x / etaMin| ≤ (2 : ℝ) ^ (52 : ℤ) := by
                  rw [abs_div, abs_of_pos etaMin_pos, div_le_iff₀ etaMin_pos, etaMin_eq,
                    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                  norm_num at hx_le ⊢; exact hx_le
                have h1 : ((m : ℤ) : ℝ) ≤ (2 : ℝ) ^ (52 : ℤ) + 1 / 2 := by
                  have hfl := Int.floor_le (x / etaMin + 1 / 2); linarith only [hfl, (abs_le.mp hxe).2]
                have h2 : -((2 : ℝ) ^ (52 : ℤ) + 1 / 2) ≤ ((m : ℤ) : ℝ) := by
                  have hfl := Int.lt_floor_add_one (x / etaMin + 1 / 2); linarith only [hfl, (abs_le.mp hxe).1]
                have hc52 : (2 : ℝ) ^ (52 : ℤ) + 1 / 2 ≤ ((2 : ℤ) ^ 53 - 1 : ℝ) := by norm_num
                have h3 : |(m : ℝ)| ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by
                  rw [abs_le]; push_cast at hc52 ⊢; exact ⟨by linarith only [hc52, h2], by linarith only [hc52, h1]⟩
                exact_mod_cast h3
              have hmf : IsFloat64Unbounded ((m : ℝ) * etaMin) :=
                ⟨m, -1074, hm_bd, le_rfl, rfl⟩
              have hdist : |(m : ℝ) * etaMin - x| ≤ etaMin / 2 := by
                have h1 := Int.floor_le (x / etaMin + 1 / 2)
                have h2 := Int.lt_floor_add_one (x / etaMin + 1 / 2)
                have : |(m : ℝ) - x / etaMin| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩
                calc |(m : ℝ) * etaMin - x| = |((m : ℝ) - x / etaMin) * etaMin| := by
                      congr 1; field_simp [ne_of_gt etaMin_pos]
                  _ = |(m : ℝ) - x / etaMin| * etaMin := by rw [abs_mul, abs_of_pos etaMin_pos]
                  _ ≤ (1 / 2) * etaMin := mul_le_mul_of_nonneg_right this etaMin_pos.le
                  _ = etaMin / 2 := by ring
              exact (hnear _ hmf).trans hdist
            have hr_up_lt : d1.r.val * u9 < cv := by
              linarith only [(abs_le.mp hsub_half).1, hgap, etaMin_pos]
            have hup : d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) ≤ d1.r.val * u9 :=
              mul_le_mul_of_nonneg_left (by linarith only [hu9_lo]) hr1_nn
            change d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) < cv
            linarith only [hr_up_lt, hup]
        · have h500 : (2 : ℝ) ^ (-500 : ℤ) * 2 ≤ (2 : ℝ) ^ (-498 : ℤ) := by
            rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
            exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          have hup : d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) ≤ d1.r.val * 2 :=
            mul_le_mul_of_nonneg_left (by norm_num) hr1_nn
          change d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) < cv
          linarith only [hbig, not_lt.mp hcv_sm, h500, hup]
    have hr_lt_c : d1.r.val < ‖d1.c.val‖ := by
      calc d1.r.val ≤ d1.r.val * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) := by nlinarith [hr1_nn]
        _ < d1.c.val.re := hr_lt_re
        _ ≤ ‖d1.c.val‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hq_re_pos : ∀ q : ℂ, d1.InDisc q → 0 < q.re := by
      rintro q ⟨_, _, hqd⟩
      have h1 : |q.re - d1.c.val.re| ≤ ‖q - d1.c.val‖ := Complex.abs_re_le_norm (q - d1.c.val)
      have h2 : d1.c.val.re - q.re ≤ d1.r.val := by linarith [(abs_le.mp h1).1]
      linarith [hr_lt_re, hr1_nn]
    obtain ⟨hs_sq, hs_re, hs_norm, _⟩ := csqrtExact_sq_and_re hc1_re_pos
    have hs_lo : (2 : ℝ) ^ (-150 : ℤ) ≤ ‖csqrtExact d1.c.val‖ := by
      rw [hs_norm]
      calc (2 : ℝ) ^ (-150 : ℤ) = Real.sqrt (((2 : ℝ) ^ (-150 : ℤ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt ((2 : ℝ) ^ (-300 : ℤ)) := by
            congr 1; rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ Real.sqrt ‖d1.c.val‖ := Real.sqrt_le_sqrt hc1_lo
    have hs_hi : ‖csqrtExact d1.c.val‖ ≤ (2 : ℝ) ^ (100 : ℤ) := by
      rw [hs_norm]
      calc Real.sqrt ‖d1.c.val‖ ≤ Real.sqrt ((2 : ℝ) ^ (200 : ℤ)) := Real.sqrt_le_sqrt hc1_hi
        _ = Real.sqrt (((2 : ℝ) ^ (100 : ℤ)) ^ 2) := by
            congr 1; rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ = (2 : ℝ) ^ (100 : ℤ) := Real.sqrt_sq (by positivity)
    set root := libCValue M (L.csqrt s2) d1.c
    have hcs := (out10_csqrt hO s2 d1.c.val).2
      (by intro ⟨_, hlt⟩; linarith)
    have hcs_err := hcs.2.1
      ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -150)).trans hs_lo)
      (hs_hi.trans ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (100 : ℤ) ≤ 990)).trans pow2_990_le_omegaMax))
    have hroot_err : ‖root.val - csqrtExact d1.c.val‖ ≤ 8 * u * ‖root.val‖ := by
      obtain ⟨x1, hx1, hx1_eq⟩ := exists_finite_of_isFin hc1.1
      obtain ⟨y1, hy1, hy1_eq⟩ := exists_finite_of_isFin hc1.2
      have hv1 : d1.c.val = ⟨x1, y1⟩ := by simp [CF.val, hx1_eq, hy1_eq, Float64Val.val]
      have hroot_eq : root = (toFloat M (L.csqrt s2 d1.c.val).re, toFloat M (L.csqrt s2 d1.c.val).im) := by
        simp [root, libCValue, hx1_eq, hy1_eq, hv1]
      rw [hroot_eq] at hc_fin ⊢
      have h1 := complex_rn_err_of_rel M (L.csqrt s2 d1.c.val) (csqrtExact d1.c.val) 4
        (by norm_num) (by linarith [u_lt]) hcs_err hc_fin.1 hc_fin.2
      have he_sm : etaMin ≤ u * ‖csqrtExact d1.c.val‖ := by
        calc etaMin = (2 : ℝ) ^ (-1074 : ℤ) := rfl
          _ ≤ (2 : ℝ) ^ (-203 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ = u * (2 : ℝ) ^ (-150 : ℤ) := by rw [u_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ u * ‖csqrtExact d1.c.val‖ := mul_le_mul_of_nonneg_left hs_lo u_pos.le
      set X := ‖csqrtExact d1.c.val‖
      set Y := ‖(⟨(toFloat M (L.csqrt s2 d1.c.val).re).val, (toFloat M (L.csqrt s2 d1.c.val).im).val⟩ : ℂ)‖
      have hlo : (1 - 7 * u) * X ≤ Y := by
        have hn := norm_sub_norm_le (csqrtExact d1.c.val)
          (⟨(toFloat M (L.csqrt s2 d1.c.val).re).val, (toFloat M (L.csqrt s2 d1.c.val).im).val⟩ : ℂ)
        rw [norm_sub_rev] at hn; linarith only [hn, h1, he_sm]
      have hc78 : 7 ≤ 8 * (1 - 7 * u) := by linarith only [u_lt]
      have hX : 7 * u * X ≤ 8 * u * Y := by
        have hm1 : 7 * u * X ≤ 8 * (1 - 7 * u) * u * X := by
          calc 7 * u * X = 7 * (u * X) := by ring
            _ ≤ 8 * (1 - 7 * u) * (u * X) := mul_le_mul_of_nonneg_right hc78 (mul_nonneg u_pos.le (norm_nonneg _))
            _ = _ := by ring
        have hm2 : 8 * u * ((1 - 7 * u) * X) ≤ 8 * u * Y :=
          mul_le_mul_of_nonneg_left hlo (by linarith only [u_pos])
        linarith only [hm1, hm2]
      change ‖(⟨(toFloat M (L.csqrt s2 d1.c.val).re).val, (toFloat M (L.csqrt s2 d1.c.val).im).val⟩ : ℂ) - csqrtExact d1.c.val‖ ≤
        8 * u * Y
      linarith only [h1, he_sm, hX]
    have hroot_cm : ‖root.val‖ ≤ omegaMax := by
      have : ‖root.val‖ ≤ 2 * ‖csqrtExact d1.c.val‖ := by
        have := norm_sub_norm_le root.val (csqrtExact d1.c.val); nlinarith [hroot_err, u_lt, norm_nonneg root.val]
      calc ‖root.val‖ ≤ 2 * (2 : ℝ) ^ (100 : ℤ) := by linarith
        _ = (2 : ℝ) ^ (101 : ℤ) := by rw [show (101 : ℤ) = 1 + 100 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ omegaMax := (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (101 : ℤ) ≤ 990)).trans pow2_990_le_omegaMax
    have hroot_lo : (1 - 9 * u) * ‖csqrtExact d1.c.val‖ ≤ ‖root.val‖ := by
      have hn := norm_sub_norm_le (csqrtExact d1.c.val) root.val
      rw [norm_sub_rev] at hn
      have h1 : ‖csqrtExact d1.c.val‖ ≤ (1 + 8 * u) * ‖root.val‖ := by linarith only [hn, hroot_err]
      have h2 : (1 - 9 * u) * (1 + 8 * u) ≤ 1 := by
        have : 1 - (1 - 9 * u) * (1 + 8 * u) = u + 72 * u ^ 2 := by ring
        linarith only [this, u_pos, sq_nonneg u]
      have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith only [u_lt] : 0 ≤ 1 - 9 * u)
      have hm2 := mul_le_mul_of_nonneg_right h2 (norm_nonneg root.val)
      linarith only [hm1, hm2]
    have hroot_nrm : (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖root.val‖ := by
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-151 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-150 : ℤ) := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (1 - 9 * u) * ‖csqrtExact d1.c.val‖ :=
            mul_le_mul (by linarith only [u_lt]) hs_lo (by positivity) (by linarith only [u_lt])
        _ ≤ ‖root.val‖ := hroot_lo
    set size := cabs M L s1 d1.c
    set ra := cabs M L s3 root
    have hsize_fin := cabs_fin_of_norm_le M L hO s1 d1.c hc1 (hc1_hi.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have hsize_b := (cabs_of_fin M L hO s1 d1.c hc1 (hc1_hi.trans ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (200 : ℤ) ≤ 990)).trans pow2_990_le_omegaMax)) hsize_fin).2.1 hc1_nrm
    have hroot_hi_2 : ‖root.val‖ ≤ 2 * ‖csqrtExact d1.c.val‖ := by
      have hn := norm_sub_norm_le root.val (csqrtExact d1.c.val)
      have h1 : (1 - 8 * u) * ‖root.val‖ ≤ ‖csqrtExact d1.c.val‖ := by linarith only [hn, hroot_err]
      have h2 : (1 / 2 : ℝ) * ‖root.val‖ ≤ (1 - 8 * u) * ‖root.val‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [u_lt]) (norm_nonneg _)
      linarith only [h1, h2]
    have hra_fin := cabs_fin_of_norm_le M L hO s3 root hc_fin (by
      calc ‖root.val‖ ≤ 2 * (2 : ℝ) ^ (100 : ℤ) := by linarith only [hroot_hi_2, hs_hi]
        _ = (2 : ℝ) ^ (101 : ℤ) := by rw [show (101 : ℤ) = 1 + 100 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (2 : ℝ) ^ (500 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have hra_b := (cabs_of_fin M L hO s3 root hc_fin hroot_cm hra_fin).2.1 hroot_nrm
    have hra_lo : (1 - 14 * u) * ‖csqrtExact d1.c.val‖ ≤ ra.val := by
      have h1 : (1 - 5 * u) * ((1 - 9 * u) * ‖csqrtExact d1.c.val‖) ≤ (1 - 5 * u) * ‖root.val‖ :=
        mul_le_mul_of_nonneg_left hroot_lo (by linarith only [u_lt])
      have hc : 1 - 14 * u ≤ (1 - 5 * u) * (1 - 9 * u) := by
        have : (1 - 5 * u) * (1 - 9 * u) - (1 - 14 * u) = 45 * u ^ 2 := by ring
        linarith only [this, sq_nonneg u]
      have h2 := mul_le_mul_of_nonneg_right hc (norm_nonneg (csqrtExact d1.c.val))
      linarith only [hra_b.1, h1, h2]
    have hra_nn : 0 ≤ ra.val := le_trans (mul_nonneg (by linarith only [u_lt]) (norm_nonneg _)) hra_lo
    set ratio := NSOrbit.Rnd4c.clampMax (M.div_rn d1.r size) float64One
    set oneSub := M.sub_rn float64One ratio
    set rt := M.sqrt_rn oneSub
    set omr := M.sub_rn float64One rt
    set spread := M.add_rn (M.mul_rn (M.mul_rn ra omr) (M.add_rn float64One (toFloat M (1 / 10 ^ 9))))
      (M.mul_rn (toFloat M (1 / 10 ^ 14)) ra)

    have hsize_pos : 0 < size.val := by nlinarith [hsize_b.1, u_lt, hs_lo, norm_pos_iff.mpr hc1_ne]
    have hdiv_fin : (M.div_rn d1.r size).IsFin := by
      obtain ⟨rv, hrv, hrq⟩ := exists_finite_of_isFin hr1
      obtain ⟨sv, hsv, hsq⟩ := exists_finite_of_isFin hsize_fin
      dsimp only [size] at hsize_pos hsize_b ⊢
      rw [hrq] at hr1_nn hr_lt_c; rw [hsq] at hsize_pos hsize_b
      dsimp only [Float64Val.val] at hr1_nn hr_lt_c hsize_pos hsize_b
      have hle : |rv / sv| ≤ omegaMax := by
        rw [abs_of_nonneg (div_nonneg hr1_nn hsize_pos.le)]
        calc rv / sv ≤ ‖d1.c.val‖ / ((1 - 5 * u) * ‖d1.c.val‖) :=
              div_le_div₀ (norm_nonneg _) hr_lt_c.le (mul_pos (by linarith only [u_lt]) (norm_pos_iff.mpr hc1_ne)) hsize_b.1
          _ ≤ 2 := by
              rw [div_le_iff₀ (mul_pos (by linarith only [u_lt]) (norm_pos_iff.mpr hc1_ne))]
              have : ‖d1.c.val‖ ≤ 2 * ((1 - 5 * u) * ‖d1.c.val‖) := by
                have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (1 - 5 * u) by linarith only [u_lt]) (norm_nonneg d1.c.val)
                linarith only [this]
              linarith only [this]
          _ ≤ omegaMax := le_trans (by
              have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 990)
              simpa using this) pow2_990_le_omegaMax
      rw [hrq, hsq, M.div_rn_fin rv hrv sv hsv (ne_of_gt hsize_pos)]; exact (toFloat_val_of_abs_le_omega hle).1
    have hdiv_val := rn_div_fin hr1 hsize_fin (ne_of_gt hsize_pos) hdiv_fin
    have hdiv_nn : 0 ≤ (M.div_rn d1.r size).val := by
      change 0 ≤ (M.div_rn d1.r (cabs M L s1 d1.c)).val
      rw [hdiv_val]; exact rn_nonneg (div_nonneg hr1_nn hsize_pos.le)
    have hratio_fin : ratio.IsFin := by
      dsimp only [ratio, NSOrbit.Rnd4c.clampMax]
      obtain ⟨qv, hqv, hqq⟩ := exists_finite_of_isFin hdiv_fin
      rw [hqq]; simp only [reduceCtorEq, if_false]; split_ifs <;> trivial
    have hratio_nn : 0 ≤ ratio.val := by
      dsimp only [ratio, NSOrbit.Rnd4c.clampMax]
      obtain ⟨qv, hqv, hqq⟩ := exists_finite_of_isFin hdiv_fin
      rw [hqq] at hdiv_nn ⊢; dsimp only [Float64Val.val] at hdiv_nn
      simp only [reduceCtorEq, if_false]; split_ifs
      · simp [float64One, Float64Val.val]
      · exact hdiv_nn
    have hratio_le1 : ratio.val ≤ 1 := by
      dsimp only [ratio, NSOrbit.Rnd4c.clampMax]
      obtain ⟨qv, hqv, hqq⟩ := exists_finite_of_isFin hdiv_fin
      rw [hqq]; simp only [reduceCtorEq, if_false]
      by_cases hgt : 1 < qv
      · have hlt : ltF float64One (Float64Val.finite qv hqv) := by
          simp only [ltF, leF, float64One]; exact ⟨hgt.le, not_le.mpr hgt⟩
        rw [if_pos hlt]; simp [float64One, Float64Val.val]
      · have hnl : ¬ ltF float64One (Float64Val.finite qv hqv) := by
          simp only [ltF, leF, float64One]; intro ⟨_, hn⟩; exact hn (not_lt.mp hgt)
        rw [if_neg hnl]; simp only [Float64Val.val]; exact not_lt.mp hgt
    have hone_om : (1 : ℝ) ≤ omegaMax := by simpa using isFloat64_one.2
    have honeSub_fin : oneSub.IsFin := by
      obtain ⟨tv, htv, htq⟩ := exists_finite_of_isFin hratio_fin
      rw [htq] at hratio_nn hratio_le1; dsimp only [Float64Val.val] at hratio_nn hratio_le1
      have hle : |1 - tv| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
      dsimp only [oneSub]; rw [htq, M.sub_rn_eq]; simpa [float64One, Float64Val.neg, ieeeAdd, toFloat, sub_eq_add_neg] using
        (toFloat_val_of_abs_le_omega (hle.trans hone_om)).1
    have honeSub_nn : 0 ≤ oneSub.val := by
      rw [(rn_sub_fin honeSub_fin).2.2, show float64One.val = 1 from rfl]
      exact rn_nonneg (by linarith [hratio_le1])
    have honeSub_le1 : oneSub.val ≤ 1 := by
      rw [(rn_sub_fin honeSub_fin).2.2, show float64One.val = 1 from rfl]
      exact ((rnd_01 M).1.1 (by linarith [hratio_nn])).trans_eq ((rnd_01 M).1.2.2.1 1 isFloat64_one.1)
    have hrt_fin : rt.IsFin := by
      obtain ⟨ov, hov, hoq⟩ := exists_finite_of_isFin honeSub_fin
      rw [hoq] at honeSub_nn honeSub_le1; dsimp only [Float64Val.val] at honeSub_nn honeSub_le1
      dsimp only [rt]; rw [hoq, M.sqrt_rn_eq]
      change (if 0 ≤ ov then toFloat M (Real.sqrt ov) else Float64Val.nan).IsFin
      rw [if_pos honeSub_nn]
      have hsq_le : |Real.sqrt ov| ≤ 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (Real.sqrt_le_sqrt honeSub_le1).trans_eq Real.sqrt_one
      exact (toFloat_val_of_abs_le_omega (hsq_le.trans hone_om)).1
    have hrt_nn : 0 ≤ rt.val := by
      rw [rn_sqrt_fin honeSub_fin honeSub_nn hrt_fin]; exact rn_nonneg (Real.sqrt_nonneg _)
    have hrt_le1 : rt.val ≤ 1 := by
      rw [rn_sqrt_fin honeSub_fin honeSub_nn hrt_fin]
      exact ((rnd_01 M).1.1 ((Real.sqrt_le_sqrt honeSub_le1).trans_eq Real.sqrt_one)).trans_eq
        ((rnd_01 M).1.2.2.1 1 isFloat64_one.1)
    have homr_fin : omr.IsFin := by
      obtain ⟨rv, hrv, hrq⟩ := exists_finite_of_isFin hrt_fin
      rw [hrq] at hrt_nn hrt_le1; dsimp only [Float64Val.val] at hrt_nn hrt_le1
      dsimp only [omr]; rw [hrq, M.sub_rn_eq]; simpa [float64One, Float64Val.neg, ieeeAdd, toFloat, sub_eq_add_neg] using
        (toFloat_val_of_abs_le_omega (by rw [abs_of_nonneg (by linarith)]; linarith [hone_om])).1
    have homr_nn : 0 ≤ omr.val := by
      rw [(rn_sub_fin homr_fin).2.2, show float64One.val = 1 from rfl]
      exact rn_nonneg (by linarith [hrt_le1])
    have hspread_nn : 0 ≤ spread.val := by
      by_cases hsf : spread.IsFin
      · obtain ⟨hsp1, hsp2, hsp_eq⟩ := rn_add_fin hsf
        obtain ⟨hsp1a, _, hsp1_eq⟩ := rn_mul_fin hsp1
        obtain ⟨_, _, hsp1a_eq⟩ := rn_mul_fin hsp1a
        obtain ⟨_, _, hsp2_eq⟩ := rn_mul_fin hsp2
        have hc14 := (toFloat_pos_const M pow2_neg1022_le_1e14
          (le_trans (le_pow2_990_of_le_one (by norm_num)) pow2_990_le_omegaMax)).2.1
        rw [hsp_eq]; apply rn_nonneg; apply add_nonneg
        · rw [hsp1_eq]; apply rn_nonneg; apply mul_nonneg _ (by linarith [hup9_lo])
          rw [hsp1a_eq]; exact rn_nonneg (mul_nonneg hra_nn homr_nn)
        · rw [hsp2_eq]; exact rn_nonneg (mul_nonneg (by nlinarith [hc14, u_lt]) hra_nn)
      · exact val_nonneg_of_not_isFin hsf
    rcases hr_fin with hinf | hfin
    · exact ⟨Or.inl hinf, fun h => absurd hinf h⟩
    · have hsp_fin := (disc_mk'_spec M L hO s4 root spread hc_fin hroot_cm hspread_nn hfin).1
      obtain ⟨hsp1, hsp2, hsp_eq⟩ := rn_add_fin hsp_fin
      obtain ⟨hsp1a, _, hsp1_eq⟩ := rn_mul_fin hsp1
      obtain ⟨_, _, hsp1a_eq⟩ := rn_mul_fin hsp1a
      obtain ⟨_, _, hsp2_eq⟩ := rn_mul_fin hsp2
      set y : ℝ := d1.r.val / ‖d1.c.val‖
      have hy_nn : 0 ≤ y := div_nonneg hr1_nn (norm_nonneg _)
      have h1my_ge' : (1 / 2 : ℝ) * (1 / 10 ^ 9) ≤ 1 - y := by
        have hc_re_le : d1.c.val.re ≤ ‖d1.c.val‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
        have h1 : y * (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) ≤ 1 := by
          dsimp only [y]; rw [div_mul_eq_mul_div, div_le_one (norm_pos_iff.mpr hc1_ne)]
          exact hr_lt_re.le.trans hc_re_le
        have h2 : y ≤ 1 / (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) := (le_div_iff₀ (by norm_num)).mpr h1
        have h3 : (1 / 2 : ℝ) * (1 / 10 ^ 9) ≤ 1 - 1 / (1 + (7 / 10 : ℝ) * (1 / 10 ^ 9)) := by norm_num
        linarith only [h2, h3]
      have hdiv_case : y ≤ ratio.val ∨ ratio.val = M.rn (d1.r.val / size.val) := by
        dsimp only [ratio, NSOrbit.Rnd4c.clampMax]
        obtain ⟨qv, hqv, hqq⟩ := exists_finite_of_isFin hdiv_fin
        rw [hqq]; simp only [reduceCtorEq, if_false]
        by_cases hgt : 1 < qv
        · have hlt : ltF float64One (Float64Val.finite qv hqv) := by
            simp only [ltF, leF, float64One]; exact ⟨hgt.le, not_le.mpr hgt⟩
          rw [if_pos hlt]; left
          simp only [float64One, Float64Val.val]; linarith only [h1my_ge']
        · have hnl : ¬ ltF float64One (Float64Val.finite qv hqv) := by
            simp only [ltF, leF, float64One]; intro ⟨_, hn⟩; exact hn (not_lt.mp hgt)
          rw [if_neg hnl]; right
          have := hdiv_val; change (M.div_rn d1.r size).val = M.rn (d1.r.val / size.val) at this
          rw [hqq] at this; exact this
      have hfratio_ge := sqrt_fratio_ge M hr1_nn (norm_pos_iff.mpr hc1_ne) hsize_pos hsize_b.2
        h1my_ge' hratio_le1 hdiv_case
      have homr_lo := sqrt_omr_lo M hratio_fin hratio_nn hratio_le1 hfratio_ge
        (rn_sub_fin honeSub_fin).2.2
        (rn_sqrt_fin honeSub_fin honeSub_nn hrt_fin) hrt_le1
        (rn_sub_fin homr_fin).2.2

      have hsp_lo : ‖csqrtExact d1.c.val‖ * (1 - Real.sqrt (1 - y)) ≤ spread.val := by
        have hc14_b := toFloat_pos_const M pow2_neg1022_le_1e14
          (le_trans (le_pow2_990_of_le_one (by norm_num)) pow2_990_le_omegaMax)
        have hroot_err' : ‖root.val‖ - ‖csqrtExact d1.c.val‖ ≤ 8 * u * ‖root.val‖ :=
          (norm_sub_norm_le root.val (csqrtExact d1.c.val)).trans hroot_err
        exact sqrt_sp_lo_wrap M (norm_nonneg _) hs_lo (norm_nonneg _) hroot_err'
          hra_nn hra_lo hra_b.2 homr_nn homr_lo hup9_lo hup9_b.2.2 hc14_b.2.1 hy_nn
          hsp1a_eq hsp1_eq hsp2_eq hsp_eq
      refine ⟨Or.inr (inDisc_of_mk'_bound M L hO s4 root spread (csqrtExact z) hc_fin hroot_cm hspread_nn hfin ?_),
        fun _ => hq_re_pos⟩
      have hpert := csqrt_perturbation_bound hc1_re_pos (hq_re_pos z ⟨hc1, hr1, hzd⟩) hr1_nn hzd hr_lt_c
      have htri := norm_sub_le_norm_sub_add_norm_sub (csqrtExact z) (csqrtExact d1.c.val) root.val
      rw [norm_sub_rev (csqrtExact d1.c.val) root.val] at htri
      have hA : spread.val ≤ (1 + 32 * u) * spread.val := le_mul_of_one_le_left hspread_nn (by linarith only [u_pos])
      have hB : 8 * u * ‖root.val‖ ≤ 35 * u * ‖root.val‖ := mul_le_mul_of_nonneg_right (by linarith only [u_pos]) (norm_nonneg _)
      have hC : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 10 ^ 140) := by positivity
      linarith only [htri, hpert, hroot_err, hsp_lo, hA, hB, hC]
  · simp only [hrt, if_false] at hr_fin ⊢
    have hposInf := disc_mk'_posInf_of_ne_nan M L hO s4 _ hr_fin
    exact ⟨Or.inl hposInf, fun h => absurd hposInf h⟩

theorem rnd_361 : RND_361 := by
  intro M L hO s1 s2 s3 s4 d1 d2 z w o oh hmc1 hmc2 hz hw
  obtain ⟨hadd, hsub, hmul⟩ := rnd_361_asm M L hO s1 s2 s3 s4 d1 d2 z w hmc1 hmc2 hz hw
  exact ⟨hadd, hsub, hmul,
    rnd_361_mulReal M L hO s1 d1 z o oh hmc1 hz,
    rnd_361_addsubReal M L hO s1 d1 z oh hmc1 hz,
    rnd_361_inv M L hO s1 s2 s3 d1 z hmc1 hz,
    rnd_361_sqrt M L hO s1 s2 s3 s4 d1 z hmc1 hz⟩

end NSOrbit
