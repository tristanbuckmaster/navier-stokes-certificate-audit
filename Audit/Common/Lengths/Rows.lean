import Audit.orbit.box
import Audit.Common.Lengths.BallSizesRound

/-!
# The lengths of rows: the part that does not depend on the values

Page: `Common/Lengths.md`, section 5. **This is not the theorem `Common.Lengths.rows`.** Here are:
* the eight kinds of rows of the five tables and a limit for each;
* the length of a row from a bound for its entries;
* the error lengths that `cell_linear` and `cell_quadratic.cross_error` compute, from the sizes of their balls;
* the length of the real row of `cell_linear` (real and imaginary parts in one row), as `add_pairing` gets it.

Not here: the error lengths of `analyse_samples` and `test_field_analysis` (kinds `fCentre`, `fTangent`, `zetaSamples`),
the error length of `cell_quadratic.curl_error` (kind `curl`), and the sizes of the balls of the rows other than the
velocity (`Result.lean`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common orbit.box

namespace Common.Lengths

/-- The eight kinds of rows, by the lines of `orbit/box.py`: F of the centre (:1067-1071) and of a tangent (:464-476),
ζ by samples (:507-512), R·curl (:784-787), the cross products (:789-799), the velocity of tangents and forces (:862),
the velocity times `w/2` (:864-865), ζ by keys (:863). -/
inductive RowKind
  | fCentre | fTangent | zetaSamples | curl | cross | velocity | velocityW | zetaKeys
  deriving DecidableEq

/-- The limit for the length and the error length of a row. Cruder than the page; all are at most `10^96`. -/
noncomputable def RowKind.limit : RowKind → ℝ
  | .fCentre => 10 ^ 88
  | .fTangent => 10 ^ 88
  | .zetaSamples => 10 ^ 56
  | .curl => 10 ^ 48
  | .cross => 10 ^ 96
  | .velocity => 10 ^ 32
  | .velocityW => 10 ^ 35
  | .zetaKeys => 10 ^ 56

lemma RowKind.limit_le (k : RowKind) : 1 ≤ k.limit ∧ k.limit ≤ 10 ^ 98 := by
  cases k <;> constructor <;> norm_num [RowKind.limit]

/-! ### Lengths -/

/-- A row with at most `2·10^8` entries of size at most `A` has length at most `14143 A`. -/
lemma length_le {n : ℕ} (small : n ≤ 2 * 10 ^ 8) (f : Fin n → ℝ) {A : ℝ} (A0 : 0 ≤ A) (h : ∀ i, |f i| ≤ A) :
    l2 f ≤ 14143 * A := by
  unfold l2
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : ∑ i, f i ^ 2 ≤ ∑ _i : Fin n, A ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have nR : (n : ℝ) ≤ 2 * 10 ^ 8 := by exact_mod_cast small
  have h2 := mul_le_mul_of_nonneg_right nR (sq_nonneg A)
  have e : (14143 * A) ^ 2 = 200024449 * A ^ 2 := by ring
  have h3 := mul_le_mul_of_nonneg_right (show (2 * 10 ^ 8 : ℝ) ≤ 200024449 by norm_num) (sq_nonneg A)
  rw [e]; exact h1.trans (h2.trans h3)

private lemma eta_small : etaMin ≤ 1 / 10 ^ 200 := by
  have h : etaMin ≤ (2 : ℝ) ^ (-700 : ℤ) := by
    unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e : (2 : ℝ) ^ (-700 : ℤ) = ((2 ^ 10) ^ 70)⁻¹ := by
    rw [← pow_mul, zpow_neg]; norm_cast
  have h2 : ((10 : ℝ) ^ 3) ^ 70 ≤ (2 ^ 10) ^ 70 := pow_le_pow_left₀ (by norm_num) (by norm_num) 70
  have h3 : (10 : ℝ) ^ 200 ≤ (10 ^ 3) ^ 70 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [e] at h
  refine h.trans ?_
  rw [one_div]
  exact inv_anti₀ (by positivity) (h3.trans h2)

private lemma u_small : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num

/-- `u`-rounding of a number that is at least 0. -/
private lemma rn_up (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) : M.rn x ≤ 101 / 100 * x + 1 / 10 ^ 200 := by
  have h := rn_le M x x0
  have u1 := u_small
  have e := eta_small
  have e0 := etaMin_pos
  have h2 := mul_le_mul_of_nonneg_right (show 1 + u ≤ 101 / 100 by
    have : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100 := by norm_num
    linarith) x0
  linarith

/-! ### The rounded sum of a row of squares -/

/-- The computed sum of the squares of a row of numbers of size at most `B`. -/
lemma row_square_le (M : ArithModel) {m n : ℕ} {rows : Fin m → Fin n → Float64Val} {s : Fin m → Float64Val}
    (result : s ∈ row_square M rows) (small : n ≤ 2 * 10 ^ 8) (i : Fin m) (f : (s i).IsFin) {B : ℝ} (B0 : 0 ≤ B)
    (h : (∀ k, (rows i k).IsFin) → ∀ k, |(rows i k).val| ≤ B) :
    0 ≤ (s i).val ∧ (s i).val ≤ 101 / 100 * (n * B ^ 2) + 1 / 10 ^ 190 := by
  obtain ⟨nn, hf⟩ := row_square.contract M result small i
  obtain ⟨fin, err, -⟩ := hf f
  refine ⟨nn.2 f, ?_⟩
  have u0 := u_nonneg
  set X := ∑ k, (rows i k).val ^ 2 with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun k _ => sq_nonneg _
  have XB : X ≤ n * B ^ 2 := by
    have h1 : X ≤ ∑ _k : Fin n, B ^ 2 := Finset.sum_le_sum fun k _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h fin k) 2
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have nR : (n : ℝ) ≤ 2 * 10 ^ 8 := by exact_mod_cast small
  have nu : (n : ℝ) * u ≤ 2 / 10 ^ 7 :=
    le_trans (mul_le_mul nR u_small u0 (by norm_num)) (by norm_num)
  have pw : (1 + u) ^ n - 1 ≤ 1 / 100 := by
    have h1 : (1 + u) ^ n ≤ Real.exp (n * u) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by rw [add_comm]; exact Real.add_one_le_exp u) n
    have nu0 : (0 : ℝ) ≤ n * u := mul_nonneg (Nat.cast_nonneg _) u0
    have y1 : |(n : ℝ) * u| ≤ 1 := by rw [abs_of_nonneg nu0]; exact nu.trans (by norm_num)
    have h2 := (abs_le.1 (Real.abs_exp_sub_one_le y1)).2
    rw [abs_of_nonneg nu0] at h2
    have h3 : (2 : ℝ) / 10 ^ 7 * 2 ≤ 1 / 100 := by norm_num
    linarith
  have e1075 : (2 : ℝ) ^ (-1075 : ℤ) ≤ etaMin := by
    unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have tail : 101 / 100 * (n : ℝ) * 2 ^ (-1075 : ℤ) ≤ 1 / 10 ^ 190 := by
    have h1 : 101 / 100 * (n : ℝ) ≤ 10 ^ 10 := by
      have : (101 : ℝ) / 100 * (2 * 10 ^ 8) ≤ 10 ^ 10 := by norm_num
      linarith
    have h2 := mul_le_mul h1 (e1075.trans eta_small) (by positivity) (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    exact h2.trans (by norm_num)
  have h4 := (abs_le.1 err).2
  have h5 := mul_le_mul_of_nonneg_right pw X0
  linarith

/-- The rounded root. -/
lemma sqrt_rn_le (M : ArithModel) {x : Float64Val} (f : (M.sqrt_rn x).IsFin) {Y : ℝ} (Y0 : 0 ≤ Y)
    (h : x.IsFin → x.val ≤ Y ^ 2) : (M.sqrt_rn x).val ≤ 101 / 100 * Y + 1 / 10 ^ 200 := by
  have xf := sqrt_rn_isFin_args M f
  rw [sqrt_rn_val M f]
  have h1 : Real.sqrt x.val ≤ Y := by
    rw [Real.sqrt_le_left Y0]; exact h xf.1
  refine (rn_up M (Real.sqrt_nonneg _)).trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) le_rfl)

/-- `|low| + radius` of a ball of size at most `A`, after the card's modulus and one rounded sum. -/
lemma low_rad_le (M : ArithModel) {l r : Float64Val} (f : (M.add_rn l r).IsFin) {L R : ℝ} (L0 : 0 ≤ L)
    (R0 : 0 ≤ r.val) (hR : r.val ≤ R) (l0 : NonNegOrInf l) (h : l.IsFin → l.val ≤ 102 / 100 * L + 1 / 10 ^ 190) :
    |(M.add_rn l r).val| ≤ 104 / 100 * (L + R) + 1 / 10 ^ 180 := by
  have a := add_rn_isFin_args M f
  have lv := h a.1
  have l00 := l0.2 a.1
  rw [add_rn_val M f]
  have s0 : 0 ≤ l.val + r.val := add_nonneg l00 R0
  rw [abs_of_nonneg (rn_nonneg M s0)]
  refine (rn_up M s0).trans ?_
  have e1 : (101 : ℝ) / 100 * (1 / 10 ^ 190) + 1 / 10 ^ 200 ≤ 1 / 10 ^ 180 := by norm_num
  have R00 : 0 ≤ R := R0.trans hR
  linarith

private lemma abs_le_of_mem (M : ArithModel) {z : ComplexF} {l : Float64Val} (h : l ∈ Assume.cuda.abs M z) :
    NonNegOrInf l ∧ (l.IsFin → l.val ≤ 102 / 100 * (|z.1.val| + |z.2.val|) + 1 / 10 ^ 190) := by
  refine ⟨h.1, fun f => ?_⟩
  have h1 := (abs_le.1 (h.2 f).2).2
  have n : ‖z.val‖ ≤ |z.1.val| + |z.2.val| := Complex.norm_le_abs_re_add_abs_im _
  have n0 := norm_nonneg z.val
  have r := rn_up M n0
  have r0 := rn_nonneg M n0
  have u1 : u ≤ 1 / 1000 := u_small.trans (by norm_num)
  have h2 : 4 * u * M.rn ‖z.val‖ ≤ 4 / 1000 * M.rn ‖z.val‖ := mul_le_mul_of_nonneg_right (by linarith) r0
  have e : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 ^ 195 := by
    have e0 : (2 : ℝ) ^ (-1000 : ℤ) = ((2 ^ 10) ^ 100)⁻¹ := by rw [← pow_mul, zpow_neg]; norm_cast
    have h2 : ((10 : ℝ) ^ 3) ^ 100 ≤ (2 ^ 10) ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
    have h3 : (10 : ℝ) ^ 195 ≤ (10 ^ 3) ^ 100 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [e0, one_div]
    exact inv_anti₀ (by positivity) (h3.trans h2)
  have e2 : (2 : ℝ) * (1 / 10 ^ 200) + 1 / 10 ^ 195 ≤ 1 / 10 ^ 190 := by norm_num
  linarith

/-! ### The three error lengths -/

private lemma root_total {N B Y : ℝ} (N0 : 0 ≤ N) (N1 : N ≤ 2 * 10 ^ 8) (B0 : 0 ≤ B) (hY : Y = 14500 * B + 1 / 10 ^ 90) :
    101 / 100 * (N * B ^ 2) + 1 / 10 ^ 190 ≤ Y ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right N1 (sq_nonneg B)
  have e : ((1 : ℝ) / 10 ^ 90) ^ 2 = 1 / 10 ^ 180 := by norm_num
  have e' : (1 : ℝ) / 10 ^ 190 ≤ 1 / 10 ^ 180 := by norm_num
  have c : (101 : ℝ) / 100 * (2 * 10 ^ 8) ≤ 14500 ^ 2 := by norm_num
  have h2 := mul_le_mul_of_nonneg_right c (sq_nonneg B)
  have x : 0 ≤ 2 * (14500 * B) * (1 / 10 ^ 90) := by positivity
  have s : Y ^ 2 = 14500 ^ 2 * B ^ 2 + 2 * (14500 * B) * (1 / 10 ^ 90) + (1 / 10 ^ 90) ^ 2 := by rw [hY]; ring
  rw [s, e]
  linarith

/-- **`cell_linear`** (`as_rows`, lines 847-848): the rows of the kinds `velocity`, `velocityW`, `zetaKeys`. -/
theorem cell_linear_lengths (M : ArithModel) {N : ℕ} (small : N ≤ 2 * 10 ^ 8) (b : Fin N → ComplexBall) {A : ℝ}
    (A0 : 0 ≤ A) (hb : ∀ i, BoundC (b i) A) {z : Fin N → ComplexF} {err : Float64Val}
    (result : (z, err) ∈ cell_linear M b) :
    l2 (fun i => (z i).1.val) ≤ 14143 * A ∧ l2 (fun i => (z i).2.val) ≤ 14143 * A ∧
      (err.IsFin → err.val ≤ 16000 * A + 1) := by
  rw [cell_linear_def] at result
  obtain ⟨low, hlow, result⟩ := Prog.mem_bind.1 result
  obtain ⟨s, hs, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  obtain ⟨rfl, rfl⟩ := result
  rw [Prog.mem_each] at hlow
  have parts : ∀ i, |(b i).hi.val| ≤ A ∧ |(b i).ihi.val| ≤ A ∧
      |(b i).lo.val| + |(b i).ilo.val| + (b i).rad.val ≤ A := by
    intro i
    obtain ⟨-, -, -, -, -, r0, size⟩ := hb i
    unfold sizeC at size
    have a := abs_nonneg (b i).hi.val
    have c := abs_nonneg (b i).ihi.val
    have d := abs_nonneg (b i).lo.val
    have e := abs_nonneg (b i).ilo.val
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨length_le small _ A0 fun i => (parts i).1, length_le small _ A0 fun i => (parts i).2.1, fun f => ?_⟩
  have sq : (s 0).IsFin → (s 0).val ≤ (14500 * (104 / 100 * A + 1 / 10 ^ 180) + 1 / 10 ^ 90) ^ 2 := by
    intro sf
    have B0 : (0 : ℝ) ≤ 104 / 100 * A + 1 / 10 ^ 180 := by positivity
    have h := (row_square_le M hs small 0 sf B0 fun fin i => by
      have h1 := abs_le_of_mem M (hlow i)
      have r0 := (hb i).2.2.2.2.2.1
      have d := abs_nonneg (b i).lo.val
      have e := abs_nonneg (b i).ilo.val
      have p := (parts i).2.2
      refine (low_rad_le M (fin i) (L := |(b i).lo.val| + |(b i).ilo.val|) (R := (b i).rad.val)
        (by positivity) r0 le_rfl h1.1 h1.2).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_left p (by norm_num)) le_rfl).2
    exact h.trans (root_total (Nat.cast_nonneg _) (by exact_mod_cast small) B0 rfl)
  refine (sqrt_rn_le M f (by positivity) sq).trans ?_
  have e1 : (101 : ℝ) / 100 * (14500 * (1 / 10 ^ 180) + 1 / 10 ^ 90) + 1 / 10 ^ 200 ≤ 1 := by norm_num
  have k : (101 : ℝ) / 100 * (14500 * (104 / 100)) ≤ 16000 := by norm_num
  have h := mul_le_mul_of_nonneg_right k A0
  linarith

/-- The row as `add_pairing` gets it (`torch.view_as_real`, line 848): the real and the imaginary part of the entry `i`
at the places `2i` and `2i+1`. -/
noncomputable def realRow {N : ℕ} (z : Fin N → ComplexF) : Fin (N * 2) → Float64Val :=
  fun j => ![(z (finProdFinEquiv.symm j).1).1, (z (finProdFinEquiv.symm j).1).2] (finProdFinEquiv.symm j).2

/-- The length of the whole real row. It has `2N < 2·10^8` entries (test `:546`), so `N ≤ 10^8`. -/
theorem cell_linear_real_row (M : ArithModel) {N : ℕ} (small : N ≤ 10 ^ 8) (b : Fin N → ComplexBall) {A : ℝ}
    (A0 : 0 ≤ A) (hb : ∀ i, BoundC (b i) A) {z : Fin N → ComplexF} {err : Float64Val}
    (result : (z, err) ∈ cell_linear M b) : l2 (fun j => (realRow z j).val) ≤ 14143 * A := by
  rw [cell_linear_def] at result
  obtain ⟨low, -, result⟩ := Prog.mem_bind.1 result
  obtain ⟨s, -, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  obtain ⟨rfl, -⟩ := result
  have key : ∀ (i : Fin N) (c : Fin 2), |(![(b i).hi, (b i).ihi] c).val| ≤ A := by
    intro i c
    obtain ⟨-, -, -, -, -, r0, size⟩ := hb i
    unfold sizeC at size
    have a := abs_nonneg (b i).hi.val
    have c' := abs_nonneg (b i).ihi.val
    have d := abs_nonneg (b i).lo.val
    have e := abs_nonneg (b i).ilo.val
    fin_cases c
    · change |(b i).hi.val| ≤ A
      linarith
    · change |(b i).ihi.val| ≤ A
      linarith
  exact length_le (by omega) _ A0 fun j => key (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- **`cell_quadratic.cross_error`** (line 800 and the root in 802): the rows of the kind `cross`. -/
theorem cross_error_length (M : ArithModel) {N : ℕ} (small : N ≤ 2 * 10 ^ 8) (b : Fin N → RealBall) {A : ℝ}
    (A0 : 0 ≤ A) (hb : ∀ i, BoundR (b i) A) {err : Float64Val} (result : err ∈ cell_quadratic.cross_error M b)
    (f : err.IsFin) : l2 (fun i => (b i).hi.val) ≤ 14143 * A ∧ err.val ≤ 16000 * A + 1 := by
  rw [cell_quadratic.cross_error_def] at result
  obtain ⟨s, hs, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  have parts : ∀ i, |(b i).hi.val| ≤ A ∧ |(b i).lo.val| + (b i).rad.val ≤ A := by
    intro i
    obtain ⟨-, -, -, r0, size⟩ := hb i
    unfold sizeR at size
    have a := abs_nonneg (b i).hi.val
    have d := abs_nonneg (b i).lo.val
    exact ⟨by linarith, by linarith⟩
  refine ⟨length_le small _ A0 fun i => (parts i).1, ?_⟩
  have sq : (s 0).IsFin → (s 0).val ≤ (14500 * (104 / 100 * A + 1 / 10 ^ 180) + 1 / 10 ^ 90) ^ 2 := by
    intro sf
    have B0 : (0 : ℝ) ≤ 104 / 100 * A + 1 / 10 ^ 180 := by positivity
    have h := (row_square_le M hs small 0 sf B0 fun fin i => by
      have r0 := (hb i).2.2.2.1
      have d := abs_nonneg (b i).lo.val
      have p := (parts i).2
      have l0 : NonNegOrInf (b i).lo.abs := nonNegOrInf_abs _
      refine (low_rad_le M (fin i) (L := |(b i).lo.val|) (R := (b i).rad.val) d r0 le_rfl l0 fun lf => ?_).trans ?_
      · have e : (b i).lo.abs.val = |(b i).lo.val| := by rw [val_abs]
        have k : |(b i).lo.val| ≤ 102 / 100 * |(b i).lo.val| := le_mul_of_one_le_left d (by norm_num)
        have t : (0 : ℝ) ≤ 1 / 10 ^ 190 := by positivity
        rw [e]; linarith
      · exact add_le_add (mul_le_mul_of_nonneg_left p (by norm_num)) le_rfl).2
    exact h.trans (root_total (Nat.cast_nonneg _) (by exact_mod_cast small) B0 rfl)
  refine (sqrt_rn_le M f (by positivity) sq).trans ?_
  have e1 : (101 : ℝ) / 100 * (14500 * (1 / 10 ^ 180) + 1 / 10 ^ 90) + 1 / 10 ^ 200 ≤ 1 := by norm_num
  have k : (101 : ℝ) / 100 * (14500 * (104 / 100)) ≤ 16000 := by norm_num
  have h := mul_le_mul_of_nonneg_right k A0
  linarith

end Common.Lengths
