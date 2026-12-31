import Audit.cells.FrequencyForm

/-! # Helpers of the proof of `FrequencyForm.block.Contract`: forms, numbers, and the loss of lines 485 and 487 -/

open NSOrbit NSOrbit.KitFloat Common Assume arith.backends arith.kernels.balls
open cells.band_closing (LineSumsLe)
open scoped Matrix ComplexOrder

namespace cells.elimination.blockAux

/-! ### Forms and norms -/

lemma bqf_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf (A + B) x = Cells.qf A x + Cells.qf B x := by
  unfold Cells.qf
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma bqf_diag {n : ℕ} (d : Fin n → ℝ) (z : Fin n → ℂ) :
    Cells.qf (Matrix.diagonal fun i => (d i : ℂ)) z = ∑ i, d i * ‖z i‖ ^ 2 := by
  unfold Cells.qf
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : star (z i) * ((d i : ℂ) * z i) = ((d i * ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star (z i) * ((d i : ℂ) * z i) = (d i : ℂ) * (star (z i) * z i) by ring, Complex.star_def,
      Complex.conj_mul']
    push_cast
    ring
  rw [e, Complex.ofReal_re]

/-- Line sums at most `c` bound the form by `c |y|²`. -/
lemma qf_le_of_line_sums {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}
    (h : LineSumsLe V c) (y : Fin n → ℂ) : Cells.qf V y ≤ c * ∑ i, ‖y i‖ ^ 2 := by
  have e : Cells.qf V y ≤ ∑ i, ∑ j, ‖V i j‖ * ((‖y i‖ ^ 2 + ‖y j‖ ^ 2) / 2) := by
    unfold Cells.qf
    refine le_trans (Complex.re_le_norm _) ?_
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, norm_mul, norm_star]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    nlinarith [mul_nonneg (norm_nonneg (V i j)) (sq_nonneg (‖y i‖ - ‖y j‖))]
  have A : ∑ i, ∑ j, ‖V i j‖ * ‖y i‖ ^ 2 ≤ c * ∑ i, ‖y i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.1 i) (sq_nonneg _)
  have B : ∑ i, ∑ j, ‖V i j‖ * ‖y j‖ ^ 2 ≤ c * ∑ i, ‖y i‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.2 j) (sq_nonneg _)
  have s : ∑ i, ∑ j, ‖V i j‖ * ((‖y i‖ ^ 2 + ‖y j‖ ^ 2) / 2)
      = ((∑ i, ∑ j, ‖V i j‖ * ‖y i‖ ^ 2) + ∑ i, ∑ j, ‖V i j‖ * ‖y j‖ ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma norm_add_sq_split (a b : ℂ) (η : ℝ) (hη : 0 < η) :
    ‖a + b‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + 1 / η) * ‖b‖ ^ 2 := by
  have h : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have key : 2 * ‖a‖ * ‖b‖ ≤ η * ‖a‖ ^ 2 + ‖b‖ ^ 2 / η := by
    have h0 : 0 ≤ (η * ‖a‖ - ‖b‖) ^ 2 / η := by positivity
    have e : (η * ‖a‖ - ‖b‖) ^ 2 / η = η * ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖ + ‖b‖ ^ 2 / η := by
      field_simp
      ring
    linarith
  have e1 : (1 + η) * ‖a‖ ^ 2 + (1 + 1 / η) * ‖b‖ ^ 2
      = ‖a‖ ^ 2 + η * ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖b‖ ^ 2 / η := by ring
  have e2 : (‖a‖ + ‖b‖) ^ 2 = ‖a‖ ^ 2 + 2 * ‖a‖ * ‖b‖ + ‖b‖ ^ 2 := by ring
  linarith

lemma sum_column_bound {m n : ℕ} (d : Fin m → Fin n → ℂ) (z : Fin n → ℂ) :
    ∑ a, ‖∑ i, d a i * z i‖ ^ 2 ≤ n * ∑ i, ‖z i‖ ^ 2 * ∑ a, ‖d a i‖ ^ 2 := by
  have one : ∀ a, ‖∑ i, d a i * z i‖ ^ 2 ≤ n * ∑ i, ‖d a i‖ ^ 2 * ‖z i‖ ^ 2 := by
    intro a
    have h1 : ‖∑ i, d a i * z i‖ ≤ ∑ i, ‖d a i‖ * ‖z i‖ :=
      le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) ?_
    refine le_trans (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖d a i‖ * ‖z i‖)) ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ => by ring))
  refine le_trans (Finset.sum_le_sum fun a _ => one a) (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-! ### Numbers -/

lemma lit_exact (M : ArithModel) (m e : ℤ) (hm : |m| ≤ 2 ^ 53 - 1) (lo : -1074 ≤ e) (hi : e ≤ 971)
    (x : ℝ) (h : x = (m : ℝ) * (2 : ℝ) ^ e) : (lit M x).IsFin ∧ (lit M x).val = x := by
  have f : IsFloat64 x := h ▸ isFloat64_dyadic hm lo hi
  have l := lit_val M f.2
  exact ⟨l.1, l.2.trans (rn_of_isFloat64 M f)⟩

lemma le_omega {x : ℝ} (hx : |x| ≤ (2 : ℝ) ^ (100 : ℤ)) : |x| ≤ omegaMax := by
  have h := (isFloat64_zpow (e := 100) (by norm_num) (by norm_num)).2
  rw [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)] at h
  exact hx.trans h

lemma sq_nni (M : ArithModel) (y : Float64Val) : NonNegOrInf (M.mul_rn y y) := by
  cases y with
  | finite v hv =>
    have av : IsFloat64 |v| := isFloat64_abs hv
    have e : M.mul_rn (.finite v hv) (.finite v hv) = M.mul_rn (.finite |v| av) (.finite |v| av) := by
      rw [mul_rn_finite M (a := .finite v hv) (b := .finite v hv) trivial trivial,
        mul_rn_finite M (a := .finite |v| av) (b := .finite |v| av) trivial trivial]
      simp [Float64Val.val, abs_mul_abs_self]
    rw [e]
    have n : NonNegOrInf (.finite |v| av) := nonNegOrInf_of_fin trivial (abs_nonneg v)
    exact nonNegOrInf_mul_rn M n n
  | posInf => rw [M.mul_rn_eq]; simp [ieeeMul, NonNegOrInf, Float64Val.IsFin]
  | negInf => rw [M.mul_rn_eq]; simp [ieeeMul, NonNegOrInf, Float64Val.IsFin]
  | nan => rw [M.mul_rn_eq]; simp [ieeeMul, NonNegOrInf, Float64Val.IsFin]

lemma lt_fin {x c : Float64Val} (nn : NonNegOrInf x) (cf : c.IsFin) (h : x.lt c) :
    x.IsFin ∧ x.val < c.val := by
  cases c with
  | finite w hw =>
    cases x with
    | finite v hv => exact ⟨trivial, h⟩
    | posInf => exact h.elim
    | negInf => exact absurd rfl nn.1
    | nan => exact h.elim
  | _ => exact cf.elim

lemma not_lt_fin {x c : Float64Val} (xf : x.IsFin) (cf : c.IsFin) (h : ¬ x.lt c) : c.val ≤ x.val := by
  cases c with
  | finite w hw =>
    cases x with
    | finite v hv => exact not_lt.1 h
    | _ => exact xf.elim
  | _ => exact cf.elim

open Classical in
/-- Lines 485 and 487: a finite loss shows finite `e` and `q`, and the loss is at least `(2^36 + 1) n 2 (e + q)²`. -/
lemma loss_ok (M : ArithModel) {n : ℕ} (hn1 : 1 ≤ n) (hn : n < 2 ^ 22) (e q : Float64Val)
    (e0 : e.IsFin → 0 ≤ e.val) (q0 : q.IsFin → 0 ≤ q.val) (y x c : Float64Val)
    (hy : y = M.mul_rn (M.add_rn e q) (lit M (1 + (2 : ℝ) ^ (-50 : ℤ))))
    (hc : c = lit M ((2 : ℝ) ^ (-600 : ℤ)))
    (hx : x = M.mul_rn (M.mul_rn y y)
      (M.mul_rn (M.mul_rn (lit M (201 / 100 * 2 ^ 36)) (lit M n)) (lit M (1 + (2 : ℝ) ^ (-40 : ℤ)))))
    (fin : (if x.lt c then c else x).IsFin) :
    e.IsFin ∧ q.IsFin ∧ (1 + 2 ^ 36) * n * (2 * (e.val + q.val) ^ 2) ≤ (if x.lt c then c else x).val := by
  have hc' : c.IsFin ∧ c.val = (2 : ℝ) ^ (-600 : ℤ) := by
    rw [hc]
    exact lit_exact M 1 (-600) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
  have h50 := lit_exact M (2 ^ 50 + 1) (-50) (by norm_num) (by norm_num) (by norm_num)
    (1 + (2 : ℝ) ^ (-50 : ℤ)) (by norm_num)
  have h40 := lit_exact M (2 ^ 40 + 1) (-40) (by norm_num) (by norm_num) (by norm_num)
    (1 + (2 : ℝ) ^ (-40 : ℤ)) (by norm_num)
  have hnn : (lit M n).IsFin ∧ (lit M n).val = (n : ℝ) := by
    refine lit_exact M n 0 ?_ (by norm_num) (by norm_num) _ (by simp)
    rw [Nat.abs_cast]
    omega
  have hK : (lit M (201 / 100 * 2 ^ 36)).IsFin ∧
      (lit M (201 / 100 * 2 ^ 36)).val = M.rn (201 / 100 * 2 ^ 36) :=
    lit_val M (le_omega (by rw [abs_of_pos (by norm_num)]; norm_num))
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set Kc := lit M (201 / 100 * 2 ^ 36) with hKc
  set nn := lit M n with hnndef
  set c40 := lit M (1 + (2 : ℝ) ^ (-40 : ℤ)) with hc40
  set F := M.mul_rn (M.mul_rn Kc nn) c40 with hF
  have Knn : NonNegOrInf Kc := nonNegOrInf_of_fin hK.1 (by rw [hK.2]; exact rn_nonneg M (by norm_num))
  have nnn : NonNegOrInf nn := nonNegOrInf_of_fin hnn.1 (by rw [hnn.2]; exact Nat.cast_nonneg n)
  have cnn : NonNegOrInf c40 := nonNegOrInf_of_fin h40.1 (by rw [h40.2]; positivity)
  have Fnn : NonNegOrInf F := nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M Knn nnn) cnn
  have xnn : NonNegOrInf x := by
    rw [hx]
    exact nonNegOrInf_mul_rn M (sq_nni M y) Fnn
  have cf := hc'.1
  have xfin : x.IsFin := by
    by_cases hlt : x.lt c
    · exact (lt_fin xnn cf hlt).1
    · rwa [if_neg hlt] at fin
  have big : x.val ≤ (if x.lt c then c else x).val ∧ (2 : ℝ) ^ (-600 : ℤ) ≤ (if x.lt c then c else x).val := by
    have cv := hc'.2
    by_cases hlt : x.lt c
    · rw [if_pos hlt]
      exact ⟨(lt_fin xnn cf hlt).2.le, cv.symm.le⟩
    · rw [if_neg hlt]
      exact ⟨le_rfl, cv ▸ not_lt_fin xfin cf hlt⟩
  have xargs : (M.mul_rn (M.mul_rn y y) F).IsFin := hx ▸ xfin
  have mF := mul_rn_isFin_args M xargs
  have yf : y.IsFin := (mul_rn_isFin_args M mF.1).1
  have yargs : (M.mul_rn (M.add_rn e q) (lit M (1 + (2 : ℝ) ^ (-50 : ℤ)))).IsFin := by
    rw [← hy]
    exact yf
  have sf := (mul_rn_isFin_args M yargs).1
  obtain ⟨ef, qf'⟩ := add_rn_isFin_args M sf
  refine ⟨ef, qf', ?_⟩
  set δ := e.val + q.val with hδ
  have δ0 : 0 ≤ δ := add_nonneg (e0 ef) (q0 qf')
  have hγ : (999999 / 1000000 : ℝ) ≤ 1 - u := by unfold u; norm_num
  have sv : (M.add_rn e q).val = M.rn δ := add_rn_val M sf
  have sge : 999999 / 1000000 * δ ≤ (M.add_rn e q).val := by
    rw [sv]
    exact le_trans (mul_le_mul_of_nonneg_right hγ δ0)
      (rn_add_ge M (isFloat64Unbounded_val ef) (isFloat64Unbounded_val qf') δ0)
  have s0 : 0 ≤ (M.add_rn e q).val := le_trans (mul_nonneg (by norm_num) δ0) sge
  have yge : 999999 / 1000000 * δ ≤ y.val := by
    have v : y.val = M.rn ((M.add_rn e q).val * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
      rw [hy, mul_rn_val M yargs, h50.2]
    rw [v]
    refine sge.trans (le_rn_of_le M (isFloat64Unbounded_val sf) ?_)
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (-50 : ℤ) := by positivity
    nlinarith
  have y0 : 0 ≤ y.val := le_trans (mul_nonneg (by norm_num) δ0) yge
  by_cases small : y.val * y.val < (2 : ℝ) ^ (-1021 : ℤ)
  · have d1 : (999999 / 1000000 * δ) * (999999 / 1000000 * δ) ≤ y.val * y.val :=
      mul_le_mul yge yge (mul_nonneg (by norm_num) δ0) y0
    have d2 : δ ^ 2 ≤ 2 * (2 : ℝ) ^ (-1021 : ℤ) := by nlinarith
    have nb : (n : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hn.le
    have d3 : (1 + 2 ^ 36) * (n : ℝ) * (2 * δ ^ 2)
        ≤ (1 + 2 ^ 36) * 2 ^ 22 * (2 * (2 * (2 : ℝ) ^ (-1021 : ℤ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left nb (by norm_num)) (mul_le_mul_of_nonneg_left d2 (by norm_num))
        (by positivity) (by positivity)
    have d4 : (1 + 2 ^ 36) * 2 ^ 22 * (2 * (2 * (2 : ℝ) ^ (-1021 : ℤ))) ≤ (2 : ℝ) ^ (-600 : ℤ) := by
      have e1 : (2 : ℝ) ^ (-600 : ℤ) = (2 : ℝ) ^ (421 : ℤ) * (2 : ℝ) ^ (-1021 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have e2 : (1 + 2 ^ 36) * 2 ^ 22 * 4 ≤ (2 : ℝ) ^ (421 : ℤ) := by
        refine le_trans (show (1 + 2 ^ 36) * 2 ^ 22 * 4 ≤ (2 : ℝ) ^ (61 : ℤ) by norm_num) ?_
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [e1]
      calc (1 + 2 ^ 36) * 2 ^ 22 * (2 * (2 * (2 : ℝ) ^ (-1021 : ℤ)))
          = ((1 + 2 ^ 36) * 2 ^ 22 * 4) * (2 : ℝ) ^ (-1021 : ℤ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right e2 (by positivity)
    exact d3.trans (d4.trans big.2)
  · have normal : (2 : ℝ) ^ (-1021 : ℤ) ≤ y.val * y.val := not_lt.1 small
    have p22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have mv : (M.mul_rn y y).val = M.rn (y.val * y.val) := mul_rn_val M mF.1
    have mge0 : 999999 / 1000000 * (y.val * y.val) ≤ (M.mul_rn y y).val := by
      rw [mv]
      exact le_trans (mul_le_mul_of_nonneg_right hγ (mul_nonneg y0 y0)) (rn_ge_of_normal M (p22.trans normal))
    have mge : (999999 / 1000000) ^ 3 * δ ^ 2 ≤ (M.mul_rn y y).val := by
      refine le_trans ?_ mge0
      have d1 : (999999 / 1000000 * δ) * (999999 / 1000000 * δ) ≤ y.val * y.val :=
        mul_le_mul yge yge (mul_nonneg (by norm_num) δ0) y0
      calc (999999 / 1000000) ^ 3 * δ ^ 2
          = 999999 / 1000000 * ((999999 / 1000000 * δ) * (999999 / 1000000 * δ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left d1 (by norm_num)
    have Kge : 999999 / 1000000 * (201 / 100 * 2 ^ 36) ≤ Kc.val := by
      rw [hK.2]
      refine le_trans (mul_le_mul_of_nonneg_right hγ (by norm_num)) (rn_ge_of_normal M ?_)
      exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) (by norm_num)
    have Kge1 : (1 : ℝ) ≤ Kc.val := le_trans (by norm_num) Kge
    have Ff : (M.mul_rn (M.mul_rn Kc nn) c40).IsFin := mF.2
    have iF := mul_rn_isFin_args M Ff
    have iv : (M.mul_rn Kc nn).val = M.rn (Kc.val * n) := by rw [mul_rn_val M iF.1, hnn.2]
    have Kn1 : (1 : ℝ) ≤ Kc.val * n := by nlinarith
    have ige : 999999 / 1000000 * (Kc.val * n) ≤ (M.mul_rn Kc nn).val := by
      rw [iv]
      refine le_trans (mul_le_mul_of_nonneg_right hγ (le_trans zero_le_one Kn1)) (rn_ge_of_normal M ?_)
      exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) Kn1
    have i0 : 0 ≤ (M.mul_rn Kc nn).val :=
      le_trans (mul_nonneg (by norm_num) (le_trans zero_le_one Kn1)) ige
    have Fv : F.val = M.rn ((M.mul_rn Kc nn).val * (1 + (2 : ℝ) ^ (-40 : ℤ))) := by
      show (M.mul_rn (M.mul_rn Kc nn) c40).val = _
      rw [mul_rn_val M Ff, h40.2]
    have Fge0 : (M.mul_rn Kc nn).val ≤ F.val := by
      rw [Fv]
      refine le_rn_of_le M (isFloat64Unbounded_val iF.1) ?_
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (-40 : ℤ) := by positivity
      nlinarith
    have Fge : (999999 / 1000000) ^ 2 * (201 / 100 * 2 ^ 36) * n ≤ F.val := by
      refine le_trans ?_ (ige.trans Fge0)
      calc (999999 / 1000000) ^ 2 * (201 / 100 * 2 ^ 36) * (n : ℝ)
          = 999999 / 1000000 * ((999999 / 1000000 * (201 / 100 * 2 ^ 36)) * n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Kge (Nat.cast_nonneg n)) (by norm_num)
    have F1 : (1 : ℝ) ≤ F.val := by
      refine le_trans ?_ Fge
      exact le_trans (show (1 : ℝ) ≤ (999999 / 1000000) ^ 2 * (201 / 100 * 2 ^ 36) * 1 by norm_num)
        (mul_le_mul_of_nonneg_left n1 (by norm_num))
    have m22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.mul_rn y y).val := by
      refine le_trans ?_ mge0
      have h2 : (2 : ℝ) ^ (-1021 : ℤ) = 2 * (2 : ℝ) ^ (-1022 : ℤ) := by
        rw [show (-1021 : ℤ) = -1022 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      have p0 : (0 : ℝ) < (2 : ℝ) ^ (-1022 : ℤ) := by positivity
      nlinarith
    have m0 : 0 ≤ (M.mul_rn y y).val := le_trans (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) _)) m22
    have mF22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.mul_rn y y).val * F.val :=
      m22.trans (le_mul_of_one_le_right m0 F1)
    have xge : 999999 / 1000000 * (((999999 / 1000000) ^ 3 * δ ^ 2) *
        ((999999 / 1000000) ^ 2 * (201 / 100 * 2 ^ 36) * n)) ≤ x.val := by
      have xv : x.val = M.rn ((M.mul_rn y y).val * F.val) := by rw [hx, mul_rn_val M xargs]
      rw [xv]
      refine le_trans ?_ (rn_ge_of_normal M mF22)
      exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul mge Fge (by positivity) m0) (by norm_num))
        (mul_le_mul_of_nonneg_right hγ (mul_nonneg m0 (le_trans zero_le_one F1)))
    refine le_trans ?_ (xge.trans big.1)
    have num : 2 * (1 + 2 ^ 36) ≤ (999999 / 1000000 : ℝ) ^ 6 * (201 / 100 * 2 ^ 36) := by norm_num
    calc (1 + 2 ^ 36) * (n : ℝ) * (2 * δ ^ 2)
        = (2 * (1 + 2 ^ 36)) * (n * δ ^ 2) := by ring
      _ ≤ ((999999 / 1000000) ^ 6 * (201 / 100 * 2 ^ 36)) * (n * δ ^ 2) :=
          mul_le_mul_of_nonneg_right num (by positivity)
      _ = _ := by ring

/-- One ball of the factor against its stored midpoint. -/
lemma ofBall_error (b : ComplexBall) (x : ℂ) (h : BallOf.Encloses (k := .complex) b x)
    (hf : (PairOf.ofBall (k := .complex) b).IsFin) (hr : b.rad.IsFin) :
    ‖x - (PairOf.ofBall (k := .complex) b).val‖ ≤ b.rad.val := by
  have f := (show EnclosesC b x from h).finite hr hf.1.1 hf.1.2
  have e : (PairOf.ofBall (k := .complex) b).val
      = ⟨b.hi.val + b.lo.val, b.ihi.val + b.ilo.val⟩ := by
    apply Complex.ext <;> simp [PairOf.val, PairOf.ofBall, NumOf.val, ComplexF.val, BallOf.hi, BallOf.lo]
  rw [e]
  exact f.2.2.2.2

end cells.elimination.blockAux
