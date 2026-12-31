import Audit.Common.Cells
import Audit.Common.Library
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# `holds/fields.py`: the change to Legendre polynomials and their values on the card

Page: `fields.md`. `hermite_legendre_table` and `_legendre_values`.

Neither proof is an old one. The old Lean has no statement on the table. `RND-251` bounds the recurrence only for
`|x| <= 1 + 2 10^-5` and degrees up to 100, with a larger constant; the page claims it for every `x`.
-/

open NSOrbit NSOrbit.KitFloat Common Polynomial

namespace holds.fields

/-! ### To be replaced by `Audit/Common`: a quotient on the card with at most two roundings -/

/-- `a / b` where one side is an array on the card and the other a number of Python or NumPy (`Assumptions.md`,
sections 5 and 8, L5): two roundings, as if `a` were multiplied by the rounded reciprocal of `b`, or one true division.
`defect/projected.lean` has the same object under the name `torch_div_number`. -/
def torch_quotient (M : ArithModel) (a b : Float64Val) : Prog Float64Val :=
  Prog.any fun r => r = M.mul_rn a (M.div_rn float64One b) ∨ r = M.div_rn a b

theorem exists_torch_quotient (M : ArithModel) (a b : Float64Val) : ∃ r, r ∈ torch_quotient M a b :=
  ⟨_, Or.inl rfl⟩

/-! ### One rounded operation on finite numbers of moderate size -/

/-- The smallest positive number is far below `u`. -/
lemma eta_le_u : etaMin ≤ u / 10 ^ 40 := by
  have h : etaMin ≤ (2 : ℝ) ^ (-200 : ℤ) := by
    unfold etaMin; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  refine h.trans ?_
  unfold u; norm_num

lemma eta_le_one : etaMin ≤ 1 := by
  refine eta_le_u.trans ?_
  have := u_lt_one
  rw [div_le_one (by norm_num)]
  exact this.le.trans (one_le_pow₀ (by norm_num))

lemma big_le : (2 : ℝ) ^ (1000 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)

lemma unb_big : IsFloat64Unbounded ((2 : ℝ) ^ (1000 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)

lemma round_ok (M : ArithModel) {x : ℝ} (h : |x| ≤ 2 ^ (1000 : ℤ)) :
    (roundRNVal M.rn M.rn_mem x).IsFin ∧ (roundRNVal M.rn M.rn_mem x).val = M.rn x := by
  have hf : (roundRNVal M.rn M.rn_mem x).IsFin :=
    (roundRNVal_isFin_iff M).2 ((abs_rn_le_of_abs_le M unb_big h).trans big_le)
  exact ⟨hf, roundRNVal_val M hf⟩

lemma add_ok (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val + b.val| ≤ 2 ^ (1000 : ℤ)) :
    (M.add_rn a b).IsFin ∧ |(M.add_rn a b).val - (a.val + b.val)| ≤ u * |a.val + b.val| := by
  obtain ⟨hf, hv⟩ := round_ok M h
  rw [add_rn_finite M ha hb]
  exact ⟨hf, by rw [hv]; exact rn_add_err M (isFloat64Unbounded_val ha) (isFloat64Unbounded_val hb)⟩

lemma sub_ok (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val - b.val| ≤ 2 ^ (1000 : ℤ)) :
    (M.sub_rn a b).IsFin ∧ |(M.sub_rn a b).val - (a.val - b.val)| ≤ u * |a.val - b.val| := by
  obtain ⟨hf, hv⟩ := round_ok M h
  rw [sub_rn_finite M ha hb]
  refine ⟨hf, ?_⟩
  rw [hv, sub_eq_add_neg]
  exact rn_add_err M (isFloat64Unbounded_val ha) (isFloat64Unbounded_neg (isFloat64Unbounded_val hb))

lemma mul_ok (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val * b.val| ≤ 2 ^ (1000 : ℤ)) :
    (M.mul_rn a b).IsFin ∧ |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val| + etaMin := by
  obtain ⟨hf, hv⟩ := round_ok M h
  rw [mul_rn_finite M ha hb]
  refine ⟨hf, ?_⟩
  rw [hv]
  exact (abs_rn_sub_le M _).trans (by linarith [etaMin_pos])

lemma div_ok (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0)
    (h : |a.val / b.val| ≤ 2 ^ (1000 : ℤ)) :
    (M.div_rn a b).IsFin ∧ |(M.div_rn a b).val - a.val / b.val| ≤ u * |a.val / b.val| + etaMin := by
  obtain ⟨hf, hv⟩ := round_ok M h
  rw [div_rn_finite M ha hb hb0]
  refine ⟨hf, ?_⟩
  rw [hv]
  exact (abs_rn_sub_le M _).trans (by linarith [etaMin_pos])

/-- The quotient with at most two roundings, for a divisor of moderate size. -/
lemma quot_ok (M : ArithModel) {a b r : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (hlo : (2 : ℝ) ^ (-900 : ℤ) ≤ |b.val|) (hhi : |b.val| ≤ 2 ^ (900 : ℤ))
    (h : |a.val / b.val| ≤ 2 ^ (998 : ℤ)) (hr : r ∈ torch_quotient M a b) :
    r.IsFin ∧ |r.val - a.val / b.val| ≤ (2 * u + u ^ 2) * |a.val / b.val| + 2 * etaMin := by
  have hbpos : 0 < |b.val| := lt_of_lt_of_le (zpow_pos two_pos _) hlo
  have hb0 : b.val ≠ 0 := abs_pos.1 hbpos
  have hu := u_nonneg
  have hu1 : u ≤ 1 := u_lt_one.le
  have heta := etaMin_pos
  have e998 : (2 : ℝ) ^ (1000 : ℤ) = 4 * 2 ^ (998 : ℤ) := by
    rw [show (1000 : ℤ) = 2 + 998 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have p998 : (0 : ℝ) ≤ 2 ^ (998 : ℤ) := zpow_nonneg zero_le_two _
  have double : 2 * (2 : ℝ) ^ (998 : ℤ) ≤ 2 ^ (1000 : ℤ) := by
    rw [e998]; exact mul_le_mul_of_nonneg_right (by norm_num) p998
  rcases hr with rfl | rfl
  · have inv_hi : |1 / b.val| ≤ 2 ^ (900 : ℤ) := by
      rw [abs_div, abs_one, div_le_iff₀ hbpos]
      calc (1 : ℝ) = 2 ^ (900 : ℤ) * 2 ^ (-900 : ℤ) := by
            rw [← zpow_add₀ two_ne_zero]; norm_num
        _ ≤ 2 ^ (900 : ℤ) * |b.val| := mul_le_mul_of_nonneg_left hlo (zpow_nonneg zero_le_two _)
    have inv_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |1 / b.val| := by
      rw [abs_div, abs_one, le_div_iff₀ hbpos]
      calc (2 : ℝ) ^ (-1022 : ℤ) * |b.val| ≤ 2 ^ (-1022 : ℤ) * 2 ^ (900 : ℤ) :=
            mul_le_mul_of_nonneg_left hhi (zpow_nonneg zero_le_two _)
        _ = 2 ^ (-122 : ℤ) := by rw [← zpow_add₀ two_ne_zero]; norm_num
        _ ≤ 1 := by norm_num
    have i1 : |float64One.val / b.val| ≤ 2 ^ (1000 : ℤ) := by
      rw [val_float64One]
      exact inv_hi.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
    have q := div_ok M isFin_float64One hb hb0 i1
    have qv : (M.div_rn float64One b).val = M.rn (1 / b.val) := by
      rw [div_rn_val M isFin_float64One hb q.1, val_float64One]
    have qe : |(M.div_rn float64One b).val - 1 / b.val| ≤ u * |1 / b.val| := by
      rw [qv]; exact rn_rel_err_of_ge M inv_lo
    set q' := (M.div_rn float64One b).val with hq'
    have aq : |a.val * q' - a.val / b.val| ≤ u * |a.val / b.val| := by
      have : a.val * q' - a.val / b.val = a.val * (q' - 1 / b.val) := by ring
      rw [this, abs_mul]
      refine (mul_le_mul_of_nonneg_left qe (abs_nonneg _)).trans_eq ?_
      rw [abs_div, abs_div, abs_one]; ring
    have aqsize : |a.val * q'| ≤ (1 + u) * |a.val / b.val| := by
      have := abs_sub_abs_le_abs_sub (a.val * q') (a.val / b.val)
      linarith
    have m1 : |a.val * q'| ≤ 2 ^ (1000 : ℤ) := by
      refine aqsize.trans ?_
      have : (1 + u) * |a.val / b.val| ≤ 2 * 2 ^ (998 : ℤ) :=
        mul_le_mul (by linarith) h (abs_nonneg _) zero_le_two
      exact this.trans double
    have m := mul_ok M ha q.1 (hq' ▸ m1)
    refine ⟨m.1, ?_⟩
    have me := m.2
    rw [← hq'] at me
    have tri := abs_sub_le (M.mul_rn a (M.div_rn float64One b)).val (a.val * q') (a.val / b.val)
    have s := mul_le_mul_of_nonneg_left aqsize hu
    linarith
  · have h' : |a.val / b.val| ≤ 2 ^ (1000 : ℤ) :=
      h.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
    have q := div_ok M ha hb hb0 h'
    refine ⟨q.1, q.2.trans ?_⟩
    have : u * |a.val / b.val| ≤ (2 * u + u ^ 2) * |a.val / b.val| :=
      mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    linarith

/-! ### `hermite_legendre_table` -/

/-- The Legendre polynomial `P_n` as a polynomial over the real numbers. -/
noncomputable def legP (n : ℕ) : ℝ[X] := aeval (C (1 / 2 : ℝ) * (1 - X)) (shiftedLegendre n)

theorem legP_eval (n : ℕ) (x : ℝ) : (legP n).eval x = Cells.legendre n x := by
  have := (aeval_algHom_apply (aeval x : ℝ[X] →ₐ[ℝ] ℝ).toRingHom.toIntAlgHom (C (1 / 2 : ℝ) * (1 - X))
    (shiftedLegendre n)).symm
  simp only [RingHom.toIntAlgHom_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_aeval_eq_eval] at this
  have e : eval x (C (1 / 2 : ℝ) * (1 - X)) = (1 - x) / 2 := by
    simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X]; ring
  rw [e] at this
  exact this

lemma legP_comp (n : ℕ) :
    legP n = ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp (C (1 / 2 : ℝ) * (1 - X)) := by
  rw [legP, aeval_def, comp, eval₂_map]
  congr 1

lemma legP_natDegree (n : ℕ) : (legP n).natDegree = n := by
  have lin : (C (1 / 2 : ℝ) * (1 - X)).natDegree = 1 := by
    rw [natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0),
      show (1 : ℝ[X]) - X = -(X - C 1) by simp, natDegree_neg, natDegree_X_sub_C]
  rw [legP_comp, natDegree_comp, lin, mul_one,
    natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_shiftedLegendre]

lemma legP_coeff_ne (n : ℕ) : (legP n).coeff n ≠ 0 := by
  have h : (legP n).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_ne_zero]
    intro h0
    have := legP_natDegree n
    rw [h0, natDegree_zero] at this
    subst this
    have e : legP 0 = 1 := by simp [legP, shiftedLegendre]
    rw [e] at h0
    exact one_ne_zero h0
  rwa [leadingCoeff, legP_natDegree] at h

/-- Lines 72-74: from the highest degree down, divide the leading coefficient by that of `P_k` and subtract.
`reduce n f` treats the degrees `n - 1, ..., 0` and returns what is left and the coefficients. -/
noncomputable def reduce : ℕ → ℝ[X] → ℝ[X] × (ℕ → ℝ)
  | 0, f => (f, fun _ => 0)
  | n + 1, f =>
    let c := f.coeff n / (legP n).coeff n
    let r := reduce n (f - C c * legP n)
    (r.1, Function.update r.2 n c)

lemma reduce_above : ∀ (n : ℕ) (f : ℝ[X]) (k : ℕ), n ≤ k → (reduce n f).2 k = 0
  | 0, _, _, _ => rfl
  | n + 1, f, k, h => by
    simp only [reduce]
    rw [Function.update_of_ne (by omega)]
    exact reduce_above n _ k (by omega)

lemma reduce_sum : ∀ (n : ℕ) (f : ℝ[X]),
    f = (reduce n f).1 + ∑ k ∈ Finset.range n, C ((reduce n f).2 k) * legP k
  | 0, f => by simp [reduce]
  | n + 1, f => by
    have ih := reduce_sum n (f - C (f.coeff n / (legP n).coeff n) * legP n)
    simp only [reduce]
    rw [Finset.sum_range_succ, Function.update_self]
    have e : ∑ k ∈ Finset.range n,
        C (Function.update (reduce n (f - C (f.coeff n / (legP n).coeff n) * legP n)).2 n
          (f.coeff n / (legP n).coeff n) k) * legP k =
        ∑ k ∈ Finset.range n, C ((reduce n (f - C (f.coeff n / (legP n).coeff n) * legP n)).2 k) * legP k :=
      Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.mem_range.1 hk).ne]
    rw [e, ← add_assoc, ← ih, sub_add_cancel]

/-- Nothing is left: the test of line 75 cannot fail. -/
lemma reduce_zero : ∀ (n : ℕ) (f : ℝ[X]), f.degree < (n : WithBot ℕ) → (reduce n f).1 = 0
  | 0, f, h => by
    have : f = 0 := by
      ext k
      rw [coeff_zero]
      exact (degree_lt_iff_coeff_zero f 0).1 h k (Nat.zero_le _)
    simpa [reduce] using this
  | n + 1, f, h => by
    simp only [reduce]
    refine reduce_zero n _ ((degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_)
    rw [coeff_sub, coeff_C_mul]
    rcases hm.eq_or_lt with rfl | hm
    · rw [div_mul_cancel₀ _ (legP_coeff_ne _), sub_self]
    · rw [(degree_lt_iff_coeff_zero f (n + 1)).1 h m hm,
        coeff_eq_zero_of_natDegree_lt (p := legP n) (n := m) (by rw [legP_natDegree]; exact hm), mul_zero, sub_zero]

/-- `rows`, lines 36-37: derivative number `d` of `x^j` at `e`, for `e = -1, 1` and `d < nl`. -/
noncomputable def vertex_rows (nl : ℕ) : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ := fun r j =>
  (Nat.descFactorial j.val (r.val % nl) : ℝ) * (if r.val < nl then -1 else 1) ^ (j.val - r.val % nl)

/-- `_vertex_functions`, lines 33-40: the polynomial number `col`, from the inverse `W` of `vertex_rows`. -/
noncomputable def vertex {nl : ℕ} (W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ) (col : Fin (2 * nl)) : ℝ[X] :=
  ∑ j : Fin (2 * nl), C (W j col) * X ^ j.val

/-- The derivatives of a vertex function at the two ends. -/
lemma vertex_derivative {nl : ℕ} {W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ} (hW : vertex_rows nl * W = 1)
    (col r : Fin (2 * nl)) :
    ((derivative^[r.val % nl]) (vertex W col)).eval (if r.val < nl then -1 else 1) =
      (1 : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ) r col := by
  rw [← hW, Matrix.mul_apply, vertex, iterate_derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C, eval_mul,
    eval_natCast, eval_pow, eval_X, vertex_rows]
  ring

lemma vertex_natDegree {nl : ℕ} (W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ) (col : Fin (2 * nl)) :
    (vertex W col).natDegree ≤ 2 * nl - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := j.isLt
  omega

/-- The norm square `h_k` of line 51. -/
noncomputable def bubble_norm (nl k : ℕ) : ℝ :=
  (2 ^ (2 * (2 * nl) + 1) * (k + 2 * nl).factorial * (k + 2 * nl).factorial : ℝ) /
    ((2 * k + 2 * (2 * nl) + 1) * k.factorial * (k + 2 * (2 * nl)).factorial)

/-- The Jacobi polynomial of degree `k` with both parameters `a`, as the sum of lines 46-49 and line 53. -/
noncomputable def jacobi (a k : ℕ) : ℝ[X] :=
  C (1 / 2 ^ k : ℝ) * ∑ i ∈ Finset.range (k + 1),
    C (((k + a).choose i : ℝ) * ((k + a).choose (k - i) : ℝ)) * (X + 1) ^ i * (X - 1) ^ (k - i)

/-- `_bubble`, lines 43-54, with the double `c` of line 52. -/
noncomputable def bubble (nl k : ℕ) (c : ℝ) : ℝ[X] := jacobi (2 * nl) k * (1 - X ^ 2) ^ nl * C c

lemma jacobi_natDegree (a k : ℕ) : (jacobi a k).natDegree ≤ k := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : ((X + 1 : ℝ[X]) ^ i).natDegree ≤ i := by
    refine natDegree_pow_le.trans ?_
    rw [show (X + 1 : ℝ[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]
  have h2 : ((X - 1 : ℝ[X]) ^ (k - i)).natDegree ≤ k - i := by
    refine natDegree_pow_le.trans ?_
    rw [show (X - 1 : ℝ[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
  refine natDegree_mul_le.trans ?_
  have h3 := natDegree_C_mul_le (((k + a).choose i : ℝ) * ((k + a).choose (k - i) : ℝ)) ((X + 1 : ℝ[X]) ^ i)
  omega

lemma bubble_natDegree (nl k : ℕ) (c : ℝ) : (bubble nl k c).natDegree ≤ k + 2 * nl := by
  have h1 : ((1 - X ^ 2 : ℝ[X]) ^ nl).natDegree ≤ 2 * nl := by
    refine natDegree_pow_le.trans ?_
    have : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (by rw [natDegree_one, natDegree_X_pow]; exact max_le (by omega) le_rfl)
    rw [mul_comm 2 nl]
    exact Nat.mul_le_mul_left _ this
  rw [bubble]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, add_zero]
  exact natDegree_mul_le.trans (add_le_add (jacobi_natDegree _ _) h1)

/-- `vertex[:nl] + bubbles + vertex[nl:]`, line 71: the basis function number `j`. -/
noncomputable def basis (nl p : ℕ) (W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ) (c : ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  if h : j < nl then vertex W ⟨j, by omega⟩
  else if j < p - 1 then bubble nl (j - nl) (c (j - nl))
  else if h' : j - (p - 1) + nl < 2 * nl then vertex W ⟨j - (p - 1) + nl, h'⟩ else 0

/-- `float(flint.arb(y).mid())` at 300 bits (lines 52-53 and 74): the midpoint is within `2^-290 |y|` of `y` (page, "Why");
then the nearest double (`Assumptions.md`, section 8, L3). -/
noncomputable def float_mid (M : ArithModel) (y : ℝ) : Prog Float64Val := do
  let m ← Prog.any fun m : ℝ => |m - y| ≤ 2 ^ (-290 : ℤ) * |y|
  Arb.toNearest M m

theorem exists_float_mid (M : ArithModel) (y : ℝ) : ∃ f, f ∈ float_mid M y :=
  Prog.exists_bind ⟨y, by simp only [Prog.mem_any, sub_self, abs_zero]; positivity⟩
    fun _ _ => Arb.exists_toNearest M _

theorem exists_float_mid_fin (M : ArithModel) (y : ℝ) : ∃ f, f ∈ float_mid M y ∧ f.IsFin := by
  have self : y ∈ Prog.any fun m : ℝ => |m - y| ≤ 2 ^ (-290 : ℤ) * |y| := by
    simp only [Prog.mem_any, sub_self, abs_zero]; positivity
  by_cases h : |y| ≤ omegaMax
  · exact ⟨lit M y, Prog.mem_bind.2 ⟨y, self, fun _ => rfl⟩, (lit_val M h).1⟩
  · exact ⟨float64Zero, Prog.mem_bind.2 ⟨y, self, fun h' => absurd h' h⟩, isFin_float64Zero⟩

/-- `hermite_legendre_table`, lines 58-76, with `N = p + nl - 1`. FLINT computes with rational numbers exactly, so
the exact steps are taken in the real numbers. `W` is the inverse of line 39, `c k` the double of line 52. -/
noncomputable irreducible_def hermite_legendre_table (M : ArithModel) (nl p : ℕ) :
    Prog (Fin (p + nl - 1) → Fin (p + nl - 1) → Float64Val) := do
  let W ← Prog.any fun W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ => vertex_rows nl * W = 1
  let c ← Prog.each fun k : ℕ => float_mid M (1 / Real.sqrt (bubble_norm nl k))
  Prog.require (∀ k < p - nl - 1, (c k).IsFin)
  let f := fun col : Fin (p + nl - 1) => basis nl p W (fun k => (c k).val) col.val
  Prog.require (∀ col, (f col).natDegree < p + nl - 1)
  Prog.require (∀ col, (reduce ((f col).natDegree + 1) (f col)).1 = 0)
  Prog.each fun k => Prog.each fun col =>
    if k.val < (f col).natDegree + 1 then float_mid M ((reduce ((f col).natDegree + 1) (f col)).2 k.val)
    else pure float64Zero

lemma basis_natDegree {nl p : ℕ} (h : nl + 1 ≤ p) (W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ) (c : ℕ → ℝ)
    {j : ℕ} (hj : j < p + nl - 1) (hnl : 1 ≤ nl) : (basis nl p W c j).natDegree < p + nl - 1 := by
  unfold basis
  split_ifs with h1 h2 h3
  · exact lt_of_le_of_lt (vertex_natDegree _ _) (by omega)
  · exact lt_of_le_of_lt (bubble_natDegree _ _ _) (by omega)
  · exact lt_of_le_of_lt (vertex_natDegree _ _) (by omega)
  · rw [natDegree_zero]; omega

/-- There is a result, if the matrix of line 39 has an inverse. -/
theorem hermite_legendre_table.exists_of_inverse (M : ArithModel) {nl p : ℕ} (hnl : 1 ≤ nl) (h : nl + 1 ≤ p)
    (inv : ∃ W, vertex_rows nl * W = 1) : ∃ r, r ∈ hermite_legendre_table M nl p := by
  rw [hermite_legendre_table_def]
  obtain ⟨W, hW⟩ := inv
  choose c hc hfin using fun k => exists_float_mid_fin M (1 / Real.sqrt (bubble_norm nl k))
  choose g hg using fun y => exists_float_mid M y
  set f := fun col : Fin (p + nl - 1) => basis nl p W (fun k => (c k).val) col.val with hf
  have deg : ∀ col, (f col).natDegree < p + nl - 1 := fun col => basis_natDegree h _ _ col.isLt hnl
  have left : ∀ col, (reduce ((f col).natDegree + 1) (f col)).1 = 0 := fun col =>
    reduce_zero _ _ (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _))
  refine ⟨fun k col => if k.val < (f col).natDegree + 1 then g ((reduce ((f col).natDegree + 1) (f col)).2 k.val)
    else float64Zero, ?_⟩
  refine Prog.mem_bind.2 ⟨W, hW, ?_⟩
  refine Prog.mem_bind.2 ⟨c, hc, ?_⟩
  refine Prog.mem_bind.2 ⟨(), fun k _ => hfin k, ?_⟩
  refine Prog.mem_bind.2 ⟨(), deg, ?_⟩
  refine Prog.mem_bind.2 ⟨(), left, ?_⟩
  refine Prog.mem_each.2 fun k => Prog.mem_each.2 fun col => ?_
  split_ifs
  · exact hg _
  · rfl

/-- The inverses for the two numbers of the program, `nl = 2` and `nl = 3` (`holds/enclosures.py:256`). -/
theorem vertex_rows_inverse_two : ∃ W, vertex_rows 2 * W = 1 := by
  refine ⟨!![1/2, 1/4, 1/2, -1/4; -3/4, -1/4, 3/4, -1/4; 0, -1/4, 0, 1/4; 1/4, 1/4, -1/4, 1/4], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vertex_rows, Matrix.mul_apply, Fin.sum_univ_four, Nat.descFactorial] <;> norm_num

theorem vertex_rows_inverse_three : ∃ W, vertex_rows 3 * W = 1 := by
  refine ⟨!![1/2, 5/16, 1/16, 1/2, -5/16, 1/16; -15/16, -7/16, -1/16, 15/16, -7/16, 1/16;
    0, -3/8, -1/8, 0, 3/8, -1/8; 5/8, 5/8, 1/8, -5/8, 5/8, -1/8; 0, 1/16, 1/16, 0, -1/16, 1/16;
    -3/16, -3/16, -1/16, 3/16, -3/16, 1/16], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vertex_rows, Matrix.mul_apply, Fin.sum_univ_six, Nat.descFactorial] <;> norm_num

theorem hermite_legendre_table.exists_result (M : ArithModel) {nl p : ℕ} (nl_two_or_three : nl = 2 ∨ nl = 3)
    (order : nl + 1 ≤ p) : ∃ r, r ∈ hermite_legendre_table M nl p := by
  refine hermite_legendre_table.exists_of_inverse M (by omega) order ?_
  rcases nl_two_or_three with rfl | rfl
  exacts [vertex_rows_inverse_two, vertex_rows_inverse_three]

/-- One entry: the nearest double of the midpoint has the error of the page. -/
lemma float_mid_rel (M : ArithModel) {y : ℝ} {f : Float64Val} (hf : f ∈ float_mid M y) :
    (y = 0 → f = float64Zero) ∧ ((2 : ℝ) ^ (-1000 : ℤ) ≤ |y| → |y| ≤ 2 ^ (1000 : ℤ) →
      f.IsFin ∧ |f.val - y| ≤ 101 / 100 * u * |y|) := by
  obtain ⟨m, hm, hf⟩ := Prog.mem_bind.1 hf
  simp only [Prog.mem_any] at hm
  have hu := u_nonneg
  refine ⟨fun h0 => ?_, fun lo hi => ?_⟩
  · subst h0
    rw [abs_zero, mul_zero, sub_zero] at hm
    have : m = 0 := abs_nonpos_iff.1 hm
    subst this
    have := hf (by rw [abs_zero]; exact omegaMax_nonneg)
    rw [this, lit, roundRNVal_eq_self M isFloat64_zero]; rfl
  have tiny : (2 : ℝ) ^ (-290 : ℤ) ≤ u / 1000 := by
    refine (zpow_le_zpow_right₀ one_le_two (by norm_num : (-290 : ℤ) ≤ -70)).trans ?_
    unfold u; norm_num
  have tiny1 : (2 : ℝ) ^ (-290 : ℤ) ≤ 1 / 1000 := tiny.trans (by linarith [u_lt_one])
  have ypos := abs_nonneg y
  have msub : |m - y| ≤ u / 1000 * |y| := hm.trans (mul_le_mul_of_nonneg_right tiny ypos)
  have msub1 : |m - y| ≤ 1 / 1000 * |y| := hm.trans (mul_le_mul_of_nonneg_right tiny1 ypos)
  have mhi : |m| ≤ 1001 / 1000 * |y| := by
    have := abs_sub_abs_le_abs_sub m y
    linarith
  have mlo : 999 / 1000 * |y| ≤ |m| := by
    have := abs_sub_abs_le_abs_sub y m
    rw [abs_sub_comm] at this
    linarith
  have e1001 : (2 : ℝ) ^ (1001 : ℤ) = 2 * 2 ^ (1000 : ℤ) := by
    rw [show (1001 : ℤ) = 1 + 1000 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have m1001 : |m| ≤ 2 ^ (1001 : ℤ) := by
    rw [e1001]; refine mhi.trans ?_
    exact mul_le_mul (by norm_num) hi ypos zero_le_two
  have mΩ : |m| ≤ omegaMax := m1001.trans (two_zpow_le_omegaMax (by norm_num))
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ |m| := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-22 : ℤ) * 2 ^ (-1000 : ℤ) := by
      rw [← zpow_add₀ two_ne_zero]; norm_num
    have h2 : (2 : ℝ) ^ (-22 : ℤ) ≤ 999 / 1000 := by norm_num
    rw [h1]
    exact (mul_le_mul h2 lo (zpow_nonneg zero_le_two _) (by norm_num)).trans mlo
  have fe := hf mΩ
  obtain ⟨ffin, fv⟩ := lit_val M mΩ
  rw [fe]
  refine ⟨ffin, ?_⟩
  rw [fv]
  have r := rn_rel_err_of_ge M normal
  have tri := abs_sub_le (M.rn m) m y
  have s := mul_le_mul_of_nonneg_left mhi hu
  have z := mul_nonneg hu ypos
  linarith

/-- The table of line 61-76 for any `nl ≥ 1` and `p ≥ nl + 1`, with the range `2^-1000 ≤ |t i j| ≤ 2^1000` of an
exact coefficient as a condition of the error bound. `hermite_legendre_table.contract` at the end of this file proves
the range for the numbers of the program. -/
theorem hermite_legendre_table.contract_of_range (M : ArithModel) {nl p : ℕ} (order : nl + 1 ≤ p) (nl_pos : 1 ≤ nl)
    {T : Fin (p + nl - 1) → Fin (p + nl - 1) → Float64Val} (call : T ∈ hermite_legendre_table M nl p) :
    ∃ (W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ) (c : ℕ → Float64Val),
      (∀ col r : Fin (2 * nl), ((derivative^[r.val % nl]) (vertex W col)).eval (if r.val < nl then -1 else 1) =
        (1 : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ) r col) ∧
      (∀ k, c k ∈ float_mid M (1 / Real.sqrt (bubble_norm nl k))) ∧ (∀ k < p - nl - 1, (c k).IsFin) ∧
      ∃ t : Fin (p + nl - 1) → Fin (p + nl - 1) → ℝ,
        (∀ j, basis nl p W (fun k => (c k).val) j.val = ∑ i, C (t i j) * legP i.val) ∧
        ∀ i j, (t i j = 0 → T i j = float64Zero) ∧
          ((2 : ℝ) ^ (-1000 : ℤ) ≤ |t i j| → |t i j| ≤ 2 ^ (1000 : ℤ) →
            (T i j).IsFin ∧ |(T i j).val - t i j| ≤ 101 / 100 * u * |t i j|) := by
  rw [hermite_legendre_table_def] at call
  obtain ⟨W, hW, call⟩ := Prog.mem_bind.1 call
  obtain ⟨c, hc, call⟩ := Prog.mem_bind.1 call
  obtain ⟨_, cfin, call⟩ := Prog.mem_bind.1 call
  obtain ⟨_, deg, call⟩ := Prog.mem_bind.1 call
  obtain ⟨_, left, call⟩ := Prog.mem_bind.1 call
  simp only [Prog.mem_require] at cfin deg left
  refine ⟨W, c, fun col r => vertex_derivative hW col r, hc, cfin, ?_⟩
  set f := fun col : Fin (p + nl - 1) => basis nl p W (fun k => (c k).val) col.val with hf
  refine ⟨fun i j => (reduce ((f j).natDegree + 1) (f j)).2 i.val, fun j => ?_, fun i j => ?_⟩
  · have s := reduce_sum ((f j).natDegree + 1) (f j)
    rw [left j, zero_add] at s
    refine s.trans ?_
    rw [Fin.sum_univ_eq_sum_range fun i => C ((reduce ((f j).natDegree + 1) (f j)).2 i) * legP i]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (deg j))) fun k _ hk => ?_
    rw [reduce_above _ _ _ (by simpa using hk), C_0, zero_mul]
  · have e := Prog.mem_each.1 (Prog.mem_each.1 call i) j
    change T i j ∈ (if i.val < (f j).natDegree + 1 then _ else _) at e
    split_ifs at e with hi
    · exact float_mid_rel M e
    · rw [Prog.mem_pure] at e
      have z : (reduce ((f j).natDegree + 1) (f j)).2 i.val = 0 := reduce_above _ _ _ (not_lt.1 hi)
      refine ⟨fun _ => e, fun lo _ => ?_⟩
      simp only [z, abs_zero] at lo
      exact absurd lo (not_le.2 (zpow_pos two_pos _))

/-- The assumptions can all hold: `nl = 2`, `p = 3`. -/
example (M : ArithModel) : (2 : ℕ) + 1 ≤ 3 ∧ (1 : ℕ) ≤ 2 ∧ ∃ T, T ∈ hermite_legendre_table M 2 3 :=
  ⟨le_rfl, by norm_num, hermite_legendre_table.exists_result M (Or.inl rfl) le_rfl⟩

/-! ### `_legendre_values` -/

/-- Line 93 for `k ≥ 2`, one entry: `(((2 k - 1) x) p1 - (k - 1) p2) / k`, with `p1 = P[k-1]` and `p2 = P[k-2]`. -/
noncomputable def legendre_step (M : ArithModel) (x : Float64Val) (k : ℕ) (p2 p1 : Float64Val) : Prog Float64Val :=
  torch_quotient M
    (M.sub_rn (M.mul_rn (M.mul_rn (lit M ((2 * k - 1 : ℕ) : ℝ)) x) p1) (M.mul_rn (lit M ((k - 1 : ℕ) : ℝ)) p2))
    (lit M (k : ℝ))

/-- The loop of lines 90-93 for one entry `x`: the entries `P[0], ..., P[m]`. -/
noncomputable def legendre_list (M : ArithModel) (x : Float64Val) : ℕ → Prog (ℕ → Float64Val)
  | 0 => pure fun _ => float64One
  | 1 => pure (Function.update (fun _ => float64One) 1 x)
  | m + 2 => do
    let p ← legendre_list M x (m + 1)
    let next ← legendre_step M x (m + 2) (p m) (p (m + 1))
    pure (Function.update p (m + 2) next)

/-- `_legendre_values`, lines 87-95, run as `legendre_values` (line 98: the same, with the watcher off). `x` is the
array; `out i k` is `P[i, k]`. The number test of line 94 changes nothing. -/
noncomputable irreducible_def _legendre_values (M : ArithModel) {ι : Type} (x : ι → Float64Val) (n : ℕ) :
    Prog (ι → Fin n → Float64Val) :=
  Prog.each fun i => do
    let p ← legendre_list M (x i) (n - 1)
    pure fun k => p k.val

lemma exists_legendre_list (M : ArithModel) (x : Float64Val) : ∀ m, ∃ p, p ∈ legendre_list M x m
  | 0 => Prog.exists_pure _
  | 1 => Prog.exists_pure _
  | m + 2 => by
    rw [legendre_list]
    exact Prog.exists_bind (exists_legendre_list M x (m + 1)) fun _ _ =>
      Prog.exists_bind (exists_torch_quotient M _ _) fun _ _ => Prog.exists_pure _

theorem _legendre_values.exists_result (M : ArithModel) {ι : Type} (x : ι → Float64Val) (n : ℕ) :
    ∃ r, r ∈ _legendre_values M x n := by
  rw [_legendre_values_def]
  exact Prog.exists_each fun i => Prog.exists_bind (exists_legendre_list M _ _) fun _ _ => Prog.exists_pure _

lemma legendre_list_spec (M : ArithModel) (x : Float64Val) : ∀ (m : ℕ) (p : ℕ → Float64Val),
    p ∈ legendre_list M x m → p 0 = float64One ∧ (1 ≤ m → p 1 = x) ∧
      ∀ k, 2 ≤ k → k ≤ m → p k ∈ legendre_step M x k (p (k - 2)) (p (k - 1))
  | 0, p, h => by
    rw [legendre_list, Prog.mem_pure] at h
    subst h
    exact ⟨rfl, fun h => by omega, fun k h1 h2 => by omega⟩
  | 1, p, h => by
    rw [legendre_list, Prog.mem_pure] at h
    subst h
    refine ⟨by simp [Function.update], fun _ => by simp, fun k h1 h2 => by omega⟩
  | m + 2, p, h => by
    rw [legendre_list] at h
    obtain ⟨q, hq, h⟩ := Prog.mem_bind.1 h
    obtain ⟨t, ht, h⟩ := Prog.mem_bind.1 h
    rw [Prog.mem_pure] at h
    obtain ⟨a, b, c⟩ := legendre_list_spec M x (m + 1) q hq
    have same : ∀ k, k < m + 2 → p k = q k := fun k hk => by rw [h, Function.update_of_ne hk.ne]
    refine ⟨by rw [same 0 (by omega), a], fun _ => by rw [same 1 (by omega), b (by omega)], fun k h1 h2 => ?_⟩
    rcases h2.eq_or_lt with rfl | hlt
    · rw [show p (m + 2) = t by rw [h, Function.update_self], show m + 2 - 2 = m by omega,
        show m + 2 - 1 = m + 1 by omega, same m (by omega), same (m + 1) (by omega)]
      exact ht
    · rw [same k hlt, same (k - 2) (by omega), same (k - 1) (by omega)]
      exact c k h1 (by omega)

/-! #### The exact polynomials -/

private lemma cast_choose' (a b n : ℕ) (h : a + b = n) :
    (n.choose a : ℝ) = n.factorial / (a.factorial * b.factorial) := by
  subst h; exact Nat.cast_add_choose ℝ

/-- The recurrence of Bonnet for the coefficients. -/
private lemma choose_rec (k i : ℕ) :
    ((k : ℝ) + 2) * (k + 2).choose (i + 1) * (k + 2 + (i + 1)).choose (k + 2)
      + ((k : ℝ) + 1) * k.choose (i + 1) * (k + (i + 1)).choose k
    = (2 * (k : ℝ) + 3) * ((k + 1).choose (i + 1) * (k + 1 + (i + 1)).choose (k + 1)
        + 2 * ((k + 1).choose i * (k + 1 + i).choose (k + 1))) := by
  rcases lt_trichotomy i k with h | rfl | h
  · obtain ⟨t, rfl⟩ : ∃ t, k = i + 1 + t := ⟨k - (i + 1), by omega⟩
    rw [cast_choose' (i + 1) (t + 2) (i + 1 + t + 2) (by omega),
      cast_choose' (i + 1 + t + 2) (i + 1) (i + 1 + t + 2 + (i + 1)) (by omega),
      cast_choose' (i + 1) t (i + 1 + t) (by omega),
      cast_choose' (i + 1 + t) (i + 1) (i + 1 + t + (i + 1)) (by omega),
      cast_choose' (i + 1) (t + 1) (i + 1 + t + 1) (by omega),
      cast_choose' (i + 1 + t + 1) (i + 1) (i + 1 + t + 1 + (i + 1)) (by omega),
      cast_choose' i (t + 2) (i + 1 + t + 1) (by omega),
      cast_choose' (i + 1 + t + 1) i (i + 1 + t + 1 + i) (by omega)]
    have a1 : (i + 1).factorial = (i + 1) * i.factorial := Nat.factorial_succ i
    have t1 : (t + 1).factorial = (t + 1) * t.factorial := Nat.factorial_succ t
    have t2 : (t + 2).factorial = (t + 2) * ((t + 1) * t.factorial) := by
      rw [show t + 2 = (t + 1) + 1 by omega, Nat.factorial_succ, t1]
    set m := i + 1 + t with hm
    have m1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
    have m2 : (m + 2).factorial = (m + 2) * ((m + 1) * m.factorial) := by
      rw [show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ, m1]
    set n := m + (i + 1) with hn
    have n1 : (m + 1 + (i + 1)).factorial = (n + 1) * n.factorial := by
      rw [show m + 1 + (i + 1) = n + 1 by omega, Nat.factorial_succ]
    have n2 : (m + 2 + (i + 1)).factorial = (n + 2) * ((n + 1) * n.factorial) := by
      rw [show m + 2 + (i + 1) = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    have n3 : (m + 1 + i).factorial = n.factorial := by rw [show m + 1 + i = n by omega]
    rw [a1, t1, t2, m1, m2, n1, n2, n3]
    have nm : (n : ℝ) = m + i + 1 := by rw [hn]; push_cast; ring
    have mt : (m : ℝ) = i + 1 + t := by rw [hm]; push_cast; ring
    have f1 : (i.factorial : ℝ) ≠ 0 := by positivity
    have f2 : (t.factorial : ℝ) ≠ 0 := by positivity
    have f3 : (m.factorial : ℝ) ≠ 0 := by positivity
    have f4 : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    rw [nm, mt]
    ring
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i), Nat.choose_succ_self_right (i + 1),
      cast_choose' (i + 2) (i + 1) (i + 2 + (i + 1)) (by omega),
      cast_choose' (i + 1) 0 (i + 1) (by omega),
      cast_choose' (i + 1) (i + 1) (i + 1 + (i + 1)) (by omega),
      cast_choose' i 1 (i + 1) (by omega),
      cast_choose' (i + 1) i (i + 1 + i) (by omega)]
    have a1 : (i + 1).factorial = (i + 1) * i.factorial := Nat.factorial_succ i
    have a2 : (i + 2).factorial = (i + 2) * ((i + 1) * i.factorial) := by
      rw [show i + 2 = (i + 1) + 1 by omega, Nat.factorial_succ, a1]
    set n := i + 1 + i with hn
    have n1 : (i + 1 + (i + 1)).factorial = (n + 1) * n.factorial := by
      rw [show i + 1 + (i + 1) = n + 1 by omega, Nat.factorial_succ]
    have n2 : (i + 2 + (i + 1)).factorial = (n + 2) * ((n + 1) * n.factorial) := by
      rw [show i + 2 + (i + 1) = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [a1, a2, n1, n2]
    have ni : (n : ℝ) = 2 * i + 1 := by rw [hn]; push_cast; ring
    have f1 : (i.factorial : ℝ) ≠ 0 := by positivity
    have f4 : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
    push_cast
    field_simp
    rw [ni]
    ring
  · rcases (Nat.succ_le_of_lt h).eq_or_lt with rfl | h2
    · rw [show k.succ + 1 = k + 2 by omega, Nat.choose_self,
        Nat.choose_eq_zero_of_lt (show k < k + 2 by omega),
        Nat.choose_eq_zero_of_lt (show k + 1 < k + 2 by omega), show k.succ = k + 1 by omega, Nat.choose_self]
      have c := Nat.succ_mul_centralBinom_succ (k + 1)
      simp only [Nat.centralBinom_eq_two_mul_choose] at c
      rw [show 2 * (k + 1 + 1) = k + 2 + (k + 2) by omega, show k + 1 + 1 = k + 2 by omega,
        show 2 * (k + 1) = k + 1 + (k + 1) by omega] at c
      have c' : ((k : ℝ) + 2) * (k + 2 + (k + 2)).choose (k + 2)
          = 2 * (2 * (k : ℝ) + 3) * (k + 1 + (k + 1)).choose (k + 1) := by
        have := congrArg (fun z : ℕ => (z : ℝ)) c
        push_cast at this
        linear_combination this
      push_cast
      linear_combination c'
    · rw [Nat.choose_eq_zero_of_lt (show k + 2 < i + 1 by omega), Nat.choose_eq_zero_of_lt (show k < i + 1 by omega),
        Nat.choose_eq_zero_of_lt (show k + 1 < i + 1 by omega), Nat.choose_eq_zero_of_lt (show k + 1 < i by omega)]
      simp

private lemma legendre_rec_poly (k : ℕ) :
    C ((k : ℤ) + 2) * shiftedLegendre (k + 2)
      = C (2 * (k : ℤ) + 3) * (1 - 2 * X) * shiftedLegendre (k + 1) - C ((k : ℤ) + 1) * shiftedLegendre k := by
  rw [show C (2 * (k : ℤ) + 3) * (1 - 2 * X) * shiftedLegendre (k + 1)
      = C (2 * (k : ℤ) + 3) * shiftedLegendre (k + 1) - C (2 * (2 * (k : ℤ) + 3)) * (X * shiftedLegendre (k + 1)) by
    rw [C_mul (a := (2 : ℤ)), show (C (2 : ℤ) : ℤ[X]) = 2 from map_ofNat C 2]; ring]
  ext j
  simp only [coeff_sub, coeff_C_mul]
  rcases j with _ | i
  · rw [coeff_X_mul_zero]
    simp only [coeff_shiftedLegendre, pow_zero, Nat.choose_zero_right, Nat.add_zero, Nat.choose_self, Nat.cast_one,
      mul_one, mul_zero, sub_zero]
    ring
  · rw [coeff_X_mul]
    simp only [coeff_shiftedLegendre]
    have h := choose_rec k i
    have h' : ((k : ℤ) + 2) * (k + 2).choose (i + 1) * (k + 2 + (i + 1)).choose (k + 2)
        + ((k : ℤ) + 1) * k.choose (i + 1) * (k + (i + 1)).choose k
        = (2 * (k : ℤ) + 3) * ((k + 1).choose (i + 1) * (k + 1 + (i + 1)).choose (k + 1)
          + 2 * ((k + 1).choose i * (k + 1 + i).choose (k + 1))) := by exact_mod_cast h
    rw [pow_succ]
    linear_combination (-(-1 : ℤ) ^ i) * h'

/-- The recurrence of the Legendre polynomials. -/
theorem legendre_rec (k : ℕ) (x : ℝ) :
    ((k : ℝ) + 2) * Cells.legendre (k + 2) x
      = (2 * (k : ℝ) + 3) * x * Cells.legendre (k + 1) x - ((k : ℝ) + 1) * Cells.legendre k x := by
  have h := congrArg (aeval ((1 - x) / 2)) (legendre_rec_poly k)
  simp only [map_mul, map_sub, map_one, aeval_X, aeval_C, map_ofNat] at h
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at h
  unfold Cells.legendre
  rw [h]; ring

@[simp] theorem legendre_zero (x : ℝ) : Cells.legendre 0 x = 1 := by
  simp [Cells.legendre, shiftedLegendre]

/-! #### Sizes: `T_k(cosh t) = cosh (k t)` -/

/-- `arcosh (max |x| 1)`. -/
noncomputable def angle (x : ℝ) : ℝ := Real.arcosh (max |x| 1)

lemma angle_nonneg (x : ℝ) : 0 ≤ angle x := Real.arcosh_nonneg (le_max_right _ _)

lemma cosh_angle (x : ℝ) : Real.cosh (angle x) = max |x| 1 := Real.cosh_arcosh (le_max_right _ _)

lemma abs_le_cosh_angle (x : ℝ) : |x| ≤ Real.cosh (angle x) := by rw [cosh_angle]; exact le_max_left _ _

/-- `T_k(A)` with `A = max |x| 1`, as on the page. -/
noncomputable def TA (x : ℝ) (k : ℕ) : ℝ := Real.cosh (k * angle x)

theorem TA_eq (x : ℝ) (k : ℕ) : TA x k = (Chebyshev.T ℝ (k : ℤ)).eval (max |x| 1) := by
  rw [TA, ← cosh_angle x, Chebyshev.T_real_cosh, Int.cast_natCast]

lemma one_le_TA (x : ℝ) (k : ℕ) : 1 ≤ TA x k := Real.one_le_cosh _

/-- `T_k(A) ≤ a^k` with `a = A + sqrt (A^2 - 1)`. -/
theorem TA_le_pow (x : ℝ) (k : ℕ) :
    TA x k ≤ (max |x| 1 + Real.sqrt (max |x| 1 ^ 2 - 1)) ^ k := by
  rw [TA, ← Real.exp_arcosh (le_max_right |x| 1), ← Real.exp_nat_mul]
  change Real.cosh (k * angle x) ≤ Real.exp (k * angle x)
  rw [Real.cosh_eq]
  have h : 0 ≤ (k : ℝ) * angle x := mul_nonneg (Nat.cast_nonneg _) (angle_nonneg x)
  have : Real.exp (-(k * angle x)) ≤ Real.exp (k * angle x) := Real.exp_le_exp.2 (by linarith)
  linarith

lemma cosh_mul_cosh_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.cosh a * Real.cosh b ≤ Real.cosh (a + b) := by
  rw [Real.cosh_add]
  have := mul_nonneg (Real.sinh_nonneg_iff.2 ha) (Real.sinh_nonneg_iff.2 hb)
  linarith

lemma TA_mul_le (x : ℝ) (i j : ℕ) : TA x i * TA x j ≤ TA x (i + j) := by
  have h := angle_nonneg x
  refine (cosh_mul_cosh_le (mul_nonneg (Nat.cast_nonneg _) h) (mul_nonneg (Nat.cast_nonneg _) h)).trans_eq ?_
  rw [TA]; push_cast; ring_nf

/-- `T_m(x)`. -/
noncomputable def cT (x : ℝ) (m : ℕ) : ℝ := (Chebyshev.T ℝ (m : ℤ)).eval x
/-- `U_(m-1)(x)`. -/
noncomputable def cU (x : ℝ) (m : ℕ) : ℝ := (Chebyshev.U ℝ ((m : ℤ) - 1)).eval x

lemma cT_zero (x : ℝ) : cT x 0 = 1 := by simp [cT]
lemma cU_zero (x : ℝ) : cU x 0 = 0 := by simp [cU]

lemma cT_succ (x : ℝ) (m : ℕ) : cT x (m + 1) = x * cT x m + (x ^ 2 - 1) * cU x m := by
  have h := congrArg (eval x) (Chebyshev.T_eq_X_mul_T_sub_pol_U ℝ ((m : ℤ) - 1))
  rw [show (m : ℤ) - 1 + 2 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    show (m : ℤ) - 1 + 1 = (m : ℤ) by ring] at h
  simp only [eval_sub, eval_mul, eval_X, eval_one, eval_pow] at h
  unfold cT cU
  rw [h]; ring

lemma cU_succ (x : ℝ) (m : ℕ) : cU x (m + 1) = x * cU x m + cT x m := by
  have h := congrArg (eval x) (Chebyshev.U_eq_X_mul_U_add_T ℝ ((m : ℤ) - 1))
  rw [show (m : ℤ) - 1 + 1 = (m : ℤ) by ring] at h
  simp only [eval_add, eval_mul, eval_X] at h
  unfold cT cU
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
  exact h

lemma abs_cT_le (x : ℝ) (m : ℕ) : |cT x m| ≤ TA x m := by
  by_cases h : |x| ≤ 1
  · exact (Chebyshev.abs_eval_T_real_le_one _ h).trans (one_le_TA x m)
  have h1 : 1 ≤ |x| := (not_le.1 h).le
  have e : max |x| 1 = |x| := max_eq_left h1
  rw [TA_eq, e]
  have pos : 0 ≤ (Chebyshev.T ℝ (m : ℤ)).eval |x| :=
    zero_le_one.trans (Chebyshev.one_le_eval_T_real _ h1)
  rcases le_total 0 x with hx | hx
  · rw [cT, abs_of_nonneg hx] at *
    rw [abs_of_nonneg pos]
  · have : x = -|x| := by rw [abs_of_nonpos hx, neg_neg]
    rw [cT]
    conv_lhs => rw [this]
    rw [Chebyshev.T_eval_neg, abs_mul, abs_of_nonneg pos]
    rcases Int.units_eq_one_or (m : ℤ).negOnePow with s | s <;> simp [s]

lemma abs_cU_le (x : ℝ) : ∀ m : ℕ, |cU x (m + 1)| ≤ (m + 1) * TA x m
  | 0 => by
    rw [cU_succ, cU_zero, mul_zero, zero_add, Nat.cast_zero, zero_add, one_mul]
    exact abs_cT_le x 0
  | m + 1 => by
    rw [cU_succ]
    have ih := abs_cU_le x m
    have hx : |x| ≤ TA x 1 := by rw [TA, Nat.cast_one, one_mul]; exact abs_le_cosh_angle x
    have h1 : |x * cU x (m + 1)| ≤ (m + 1) * TA x (m + 1) := by
      rw [abs_mul]
      refine (mul_le_mul hx ih (abs_nonneg _) (zero_le_one.trans (one_le_TA _ _))).trans ?_
      rw [mul_left_comm, add_comm m 1]
      exact mul_le_mul_of_nonneg_left (TA_mul_le x 1 m) (by positivity)
    refine (abs_add_le _ _).trans ?_
    have h2 := abs_cT_le x (m + 1)
    push_cast
    linarith

/-! #### How a disturbance of the recurrence grows -/

/-- `T_m y_k + U_(m-1) (x y_k - y_(k-1))`, the first component of the page's `R^m (y_k, d_(k+1))`. -/
noncomputable def carried (x : ℝ) (y : ℕ → ℝ) (m k : ℕ) : ℝ :=
  cT x m * y k + cU x m * (x * y k - y (k - 1))

lemma carried_zero (x : ℝ) (y : ℕ → ℝ) (k : ℕ) : carried x y 0 k = y k := by
  rw [carried, cT_zero, cU_zero]; ring

/-- One step of `y_(k+1) = x y_k + r (x y_k - y_(k-1)) + d` with `r = k / (k+1)`. -/
lemma carried_step (x d r : ℝ) (y : ℕ → ℝ) (m k : ℕ)
    (step : y (k + 1) = x * y k + r * (x * y k - y (k - 1)) + d) :
    carried x y m (k + 1) = r * carried x y (m + 1) k + (1 - r) * (cT x (m + 1) * y k) + d * cU x (m + 1) := by
  unfold carried
  rw [Nat.add_sub_cancel, step, cT_succ, cU_succ]
  ring

private lemma ratio_range (k : ℕ) : 0 ≤ (k : ℝ) / (k + 1) ∧ (k : ℝ) / (k + 1) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

/-- `|P_k(x)| ≤ T_k(A)` (conclusion 2 of the page). -/
theorem abs_legendre_le (x : ℝ) (k : ℕ) : |Cells.legendre k x| ≤ TA x k := by
  set y : ℕ → ℝ := fun k => Cells.legendre k x with hy
  have y1 : y 1 = x := Cells.legendre_one x
  have y0 : y 0 = 1 := legendre_zero x
  have key : ∀ k, 1 ≤ k → |y k| ≤ TA x k ∧ ∀ m, |carried x y m k| ≤ TA x (m + k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have c : ∀ m, carried x y m 1 = cT x (m + 1) := fun m => by
        rw [carried, y1, Nat.sub_self, y0, cT_succ]; ring
      refine ⟨?_, fun m => by rw [c]; exact abs_cT_le x (m + 1)⟩
      rw [y1, TA, Nat.cast_one, one_mul]; exact abs_le_cosh_angle x
    | succ k hk ih =>
      have step : y (k + 1) = x * y k + (k : ℝ) / (k + 1) * (x * y k - y (k - 1)) + 0 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have r := legendre_rec j x
        change y (j + 1 + 1) = _
        rw [show j + 1 - 1 = j by omega, add_zero]
        have : ((j : ℝ) + 2) ≠ 0 := by positivity
        simp only [hy]
        rw [show j + 1 + 1 = j + 2 by omega]
        push_cast
        rw [show (j : ℝ) + 1 + 1 = j + 2 by ring]
        field_simp
        linear_combination r
      have all : ∀ m, |carried x y m (k + 1)| ≤ TA x (m + (k + 1)) := by
        intro m
        rw [carried_step x 0 _ y m k step, zero_mul, add_zero]
        obtain ⟨r0, r1⟩ := ratio_range k
        have a := ih.2 (m + 1)
        rw [show m + 1 + k = m + (k + 1) by omega] at a
        have b : |cT x (m + 1) * y k| ≤ TA x (m + (k + 1)) := by
          rw [abs_mul]
          refine (mul_le_mul (abs_cT_le x _) ih.1 (abs_nonneg _) (zero_le_one.trans (one_le_TA _ _))).trans ?_
          rw [show m + (k + 1) = m + 1 + k by omega]
          exact TA_mul_le x _ _
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg r0, abs_of_nonneg (sub_nonneg.2 r1)]
        refine (add_le_add (mul_le_mul_of_nonneg_left a r0)
          (mul_le_mul_of_nonneg_left b (sub_nonneg.2 r1))).trans_eq ?_
        ring
      refine ⟨?_, all⟩
      have := all 0
      rwa [carried_zero, zero_add] at this
  rcases Nat.eq_zero_or_pos k with rfl | h
  · change |y 0| ≤ _
    rw [y0, abs_one]; exact one_le_TA _ _
  · exact (key k h).1

/-- A solution from 0 of the disturbed recurrence, with `|d_i| ≤ g T_i(A)`: it is at most `g k (k-1)/2 T_k(A)`. -/
theorem disturbed_le (x g : ℝ) (hg : 0 ≤ g) (y d : ℕ → ℝ) (y0 : y 0 = 0) (y1 : y 1 = 0) (K : ℕ)
    (step : ∀ k, 1 ≤ k → k < K → y (k + 1) = x * y k + (k : ℝ) / (k + 1) * (x * y k - y (k - 1)) + d (k + 1))
    (small : ∀ i, 2 ≤ i → i ≤ K → |d i| ≤ g * TA x i) :
    ∀ k, 1 ≤ k → k ≤ K → |y k| ≤ g * (k * (k - 1) / 2) * TA x k := by
  -- `S m k` is the page's sum of the weights
  set S : ℕ → ℕ → ℝ := fun m k => (k - 1) * m + k * (k - 1) / 2 with hS
  have S0 : ∀ m k : ℕ, 1 ≤ k → 0 ≤ S m k := fun m k hk => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (0 : ℝ) ≤ k - 1 := by linarith
    simp only [hS]
    exact add_nonneg (mul_nonneg h1 (Nat.cast_nonneg _)) (div_nonneg (mul_nonneg (by linarith) h1) zero_le_two)
  have key : ∀ k, 1 ≤ k → k ≤ K → |y k| ≤ g * S 0 k * TA x k ∧
      ∀ m, |carried x y m k| ≤ g * S m k * TA x (m + k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      have c : ∀ m, carried x y m 1 = 0 := fun m => by rw [carried, y1, Nat.sub_self, y0]; ring
      refine ⟨by rw [y1, abs_zero]; simp [hS], fun m => ?_⟩
      rw [c, abs_zero]
      exact mul_nonneg (mul_nonneg hg (S0 m 1 le_rfl)) (zero_le_one.trans (one_le_TA _ _))
    | succ k hk ih =>
      intro hK
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have all : ∀ m, |carried x y m (k + 1)| ≤ g * S m (k + 1) * TA x (m + (k + 1)) := by
        intro m
        rw [carried_step x _ _ y m k (step k hk (by omega))]
        obtain ⟨r0, r1⟩ := ratio_range k
        set T := TA x (m + (k + 1)) with hT
        have T0 : 0 ≤ T := zero_le_one.trans (one_le_TA _ _)
        have a : |carried x y (m + 1) k| ≤ g * S (m + 1) k * T := by
          have := ih2 (m + 1)
          rwa [show m + 1 + k = m + (k + 1) by omega] at this
        have le : S 0 k ≤ S (m + 1) k := by
          have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          have : (0 : ℝ) ≤ (k - 1) * (m + 1) := mul_nonneg (by linarith) (by positivity)
          simp only [hS, Nat.cast_zero, mul_zero, zero_add, Nat.cast_add, Nat.cast_one]
          linarith
        have b : |cT x (m + 1) * y k| ≤ g * S (m + 1) k * T := by
          rw [abs_mul]
          refine (mul_le_mul (abs_cT_le x _) ih1 (abs_nonneg _) (zero_le_one.trans (one_le_TA _ _))).trans ?_
          have p := TA_mul_le x (m + 1) k
          rw [show m + 1 + k = m + (k + 1) by omega] at p
          have gS : 0 ≤ g * S 0 k := mul_nonneg hg (S0 0 k hk)
          calc TA x (m + 1) * (g * S 0 k * TA x k) = g * S 0 k * (TA x (m + 1) * TA x k) := by ring
            _ ≤ g * S 0 k * T := mul_le_mul_of_nonneg_left p gS
            _ ≤ g * S (m + 1) k * T :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le hg) T0
        have c : |d (k + 1) * cU x (m + 1)| ≤ g * (m + 1) * T := by
          rw [abs_mul]
          refine (mul_le_mul (small (k + 1) (by omega) hK) (abs_cU_le x m) (abs_nonneg _)
            (mul_nonneg hg (zero_le_one.trans (one_le_TA _ _)))).trans ?_
          have p := TA_mul_le x (k + 1) m
          rw [show k + 1 + m = m + (k + 1) by omega] at p
          calc g * TA x (k + 1) * ((m + 1) * TA x m) = g * (m + 1) * (TA x (k + 1) * TA x m) := by ring
            _ ≤ g * (m + 1) * T := mul_le_mul_of_nonneg_left p (mul_nonneg hg (by positivity))
        have sum : g * S (m + 1) k + g * (m + 1) = g * S m (k + 1) := by
          simp only [hS]; push_cast; ring
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_mul, abs_mul (1 - _), abs_of_nonneg r0, abs_of_nonneg (sub_nonneg.2 r1)]
        refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a r0)
          (mul_le_mul_of_nonneg_left b (sub_nonneg.2 r1))) c).trans_eq ?_
        rw [← sum]; ring
      refine ⟨?_, all⟩
      have := all 0
      rwa [carried_zero, zero_add] at this
  intro k hk hK
  have := (key k hk hK).1
  have e : S 0 k = k * (k - 1) / 2 := by simp [hS]
  rwa [e] at this

/-! #### One step with rounding -/

lemma lit_nat (M : ArithModel) {k : ℕ} (hk : k ≤ 2000) : (lit M (k : ℝ)).IsFin ∧ (lit M (k : ℝ)).val = k := by
  have e : lit M (k : ℝ) = lit M (((k : ℤ) : ℝ)) := by rw [Int.cast_natCast]
  have f : IsFloat64 (k : ℝ) := isFloat64_natCast (le_trans hk (by norm_num))
  have h : lit M (k : ℝ) = .finite (k : ℝ) f := roundRNVal_eq_self M f
  rw [h]; exact ⟨trivial, rfl⟩

/-- The sum of the errors of one step, with `u` as a variable `U`. -/
private lemma step_final {U η k T t : ℝ} (hu : 0 ≤ U) (hu1 : U ≤ 1 / 10 ^ 15) (T0 : 0 ≤ T) (kr : 2 ≤ k)
    (kr' : k ≤ 1000) (t0 : 0 ≤ t) (keta : 2 * k * η ≤ U * T / 10 ^ 30) (tsmall : t ≤ U * T / 10 ^ 30) :
    (2 * U + U ^ 2) * (k * (1 + 2 / 10 ^ 9) * T + (U * (k * (1 + 2 / 10 ^ 9) * T
          + ((2 * U + U ^ 2) * ((2 * k - 1) * ((1 + 1 / 10 ^ 9) * T)) + U * ((k - 1) * ((1 + 1 / 10 ^ 9) * T)) + 4 * t))
        + ((2 * U + U ^ 2) * ((2 * k - 1) * ((1 + 1 / 10 ^ 9) * T)) + U * ((k - 1) * ((1 + 1 / 10 ^ 9) * T)) + 4 * t)))
      + 2 * k * η
      + (U * (k * (1 + 2 / 10 ^ 9) * T
          + ((2 * U + U ^ 2) * ((2 * k - 1) * ((1 + 1 / 10 ^ 9) * T)) + U * ((k - 1) * ((1 + 1 / 10 ^ 9) * T)) + 4 * t))
        + ((2 * U + U ^ 2) * ((2 * k - 1) * ((1 + 1 / 10 ^ 9) * T)) + U * ((k - 1) * ((1 + 1 / 10 ^ 9) * T)) + 4 * t))
    ≤ U * (8 * k - 3) * (1 + 3 / 10 ^ 9) * T := by
  set Zb := k * (1 + 2 / 10 ^ 9) * T with hZb
  set E := (2 * U + U ^ 2) * ((2 * k - 1) * ((1 + 1 / 10 ^ 9) * T)) + U * ((k - 1) * ((1 + 1 / 10 ^ 9) * T)) + 4 * t
    with hE
  set w := U * T with hw
  have w0 : 0 ≤ w := mul_nonneg hu T0
  set c3 := (2 + 1 / 10 ^ 15) * (2 * k - 1) * (1 + 1 / 10 ^ 9) + (k - 1) * (1 + 1 / 10 ^ 9) + 4 / 10 ^ 30 with hc3
  have c30 : 0 ≤ c3 := by
    have h1 : (0 : ℝ) ≤ (2 + 1 / 10 ^ 15) * (2 * k - 1) * (1 + 1 / 10 ^ 9) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by norm_num)
    have h2 : (0 : ℝ) ≤ (k - 1) * (1 + 1 / 10 ^ 9) := mul_nonneg (by linarith) (by norm_num)
    have h3 : (0 : ℝ) ≤ 4 / 10 ^ 30 := by norm_num
    linarith
  have Ew : E ≤ w * c3 := by
    have e : E = w * ((2 + U) * (2 * k - 1) * (1 + 1 / 10 ^ 9) + (k - 1) * (1 + 1 / 10 ^ 9)) + 4 * t := by
      rw [hE, hw]; ring
    have m : (2 + U) * (2 * k - 1) * (1 + 1 / 10 ^ 9) ≤ (2 + 1 / 10 ^ 15) * (2 * k - 1) * (1 + 1 / 10 ^ 9) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by norm_num)
    have m' := mul_le_mul_of_nonneg_left m w0
    rw [e, hc3]
    have d : w * ((2 + 1 / 10 ^ 15) * (2 * k - 1) * (1 + 1 / 10 ^ 9) + (k - 1) * (1 + 1 / 10 ^ 9) + 4 / 10 ^ 30)
        = w * ((2 + 1 / 10 ^ 15) * (2 * k - 1) * (1 + 1 / 10 ^ 9)) + w * ((k - 1) * (1 + 1 / 10 ^ 9))
          + 4 * (w / 10 ^ 30) := by ring
    rw [d, mul_add]
    linarith
  have uu : U * U ≤ 1 / 10 ^ 15 * U := mul_le_mul_of_nonneg_right hu1 hu
  have c1 : (2 + U) * (1 + U) + 1 ≤ 3 + 1 / 10 ^ 14 := by
    have e : (2 + U) * (1 + U) + 1 = 3 + 3 * U + U * U := by ring
    rw [e]; linarith
  have c2 : (2 * U + U ^ 2) * (1 + U) + U + 1 ≤ 1 + 1 / 10 ^ 14 := by
    have h1 : 2 * U + U ^ 2 ≤ 3 / 10 ^ 15 := by rw [sq]; linarith
    have h2 := mul_le_mul h1 (by linarith : (1 : ℝ) + U ≤ 2) (by linarith) (by norm_num)
    linarith
  have c20 : 0 ≤ (2 * U + U ^ 2) * (1 + U) + U + 1 := by positivity
  have lhs : (2 * U + U ^ 2) * (Zb + (U * (Zb + E) + E)) + 2 * k * η + (U * (Zb + E) + E)
      = (U * Zb) * ((2 + U) * (1 + U) + 1) + E * ((2 * U + U ^ 2) * (1 + U) + U + 1) + 2 * k * η := by ring
  have uZ : U * Zb = w * (k * (1 + 2 / 10 ^ 9)) := by rw [hZb, hw]; ring
  have rhs : U * (8 * k - 3) * (1 + 3 / 10 ^ 9) * T = w * ((8 * k - 3) * (1 + 3 / 10 ^ 9)) := by rw [hw]; ring
  rw [lhs, rhs, uZ]
  have p1 := mul_le_mul_of_nonneg_left c1 (mul_nonneg w0 (by positivity : (0 : ℝ) ≤ k * (1 + 2 / 10 ^ 9)))
  have p2 := mul_le_mul Ew c2 c20 (mul_nonneg w0 c30)
  have key : k * (1 + 2 / 10 ^ 9) * (3 + 1 / 10 ^ 14) + c3 * (1 + 1 / 10 ^ 14) + 1 / 10 ^ 30
      ≤ (8 * k - 3) * (1 + 3 / 10 ^ 9) := by
    rw [hc3]; nlinarith only [kr, kr']
  have p3 := mul_le_mul_of_nonneg_left key w0
  have d : w * (k * (1 + 2 / 10 ^ 9) * (3 + 1 / 10 ^ 14) + c3 * (1 + 1 / 10 ^ 14) + 1 / 10 ^ 30)
      = w * (k * (1 + 2 / 10 ^ 9)) * (3 + 1 / 10 ^ 14) + w * c3 * (1 + 1 / 10 ^ 14) + w / 10 ^ 30 := by ring
  rw [d] at p3
  linarith

/-- Line 93 with finite result: the computed number misses `k p = (2k-1) x p1 - (k-1) p2` by less than
`(8k-3) u (1 + 3 10^-9) T`, if `p1`, `p2` and `x p1` are bounded as the exact values are. -/
lemma legendre_step_err (M : ArithModel) {x p1 p2 p : Float64Val} {k : ℕ} (k2 : 2 ≤ k) (k1000 : k ≤ 1000)
    (h : p ∈ legendre_step M x k p2 p1) (fin : p.IsFin) {T : ℝ} (T1 : 1 ≤ T) (p1T : |p1.val| ≤ 2 * T)
    (X : |x.val * p1.val| ≤ (1 + 1 / 10 ^ 9) * T) (Y : |p2.val| ≤ (1 + 1 / 10 ^ 9) * T)
    (Z : |(2 * (k : ℝ) - 1) * (x.val * p1.val) - ((k : ℝ) - 1) * p2.val| ≤ k * (1 + 2 / 10 ^ 9) * T) :
    |k * p.val - ((2 * (k : ℝ) - 1) * (x.val * p1.val) - ((k : ℝ) - 1) * p2.val)|
      ≤ u * (8 * k - 3) * (1 + 3 / 10 ^ 9) * T := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have heta := etaMin_pos
  have kr : (2 : ℝ) ≤ k := by exact_mod_cast k2
  have kr' : (k : ℝ) ≤ 1000 := by exact_mod_cast k1000
  obtain ⟨fk, vk⟩ := lit_nat M (k := k) (by omega)
  obtain ⟨fa, va⟩ := lit_nat M (k := 2 * k - 1) (by omega)
  obtain ⟨fb, vb⟩ := lit_nat M (k := k - 1) (by omega)
  have ca : ((2 * k - 1 : ℕ) : ℝ) = 2 * k - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have cb : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  -- every operand is finite, because the result is
  unfold legendre_step at h
  set a := M.mul_rn (lit M ((2 * k - 1 : ℕ) : ℝ)) x with ha
  set b := M.mul_rn a p1 with hb
  set c := M.mul_rn (lit M ((k - 1 : ℕ) : ℝ)) p2 with hc
  set d := M.sub_rn b c with hd
  have dfin : d.IsFin := by
    rcases h with rfl | rfl
    · exact (mul_rn_isFin_args M fin).1
    · exact div_rn_isFin_left M fin
  have bcfin := sub_rn_isFin_args M (hd ▸ dfin)
  have ap1 := mul_rn_isFin_args M (hb ▸ bcfin.1)
  have xfin : x.IsFin := (mul_rn_isFin_args M (ha ▸ ap1.1)).2
  have p2fin : p2.IsFin := (mul_rn_isFin_args M (hc ▸ bcfin.2)).2
  have dv : d.val = M.rn (b.val - c.val) := sub_rn_val M dfin
  have av : a.val = M.rn ((2 * (k : ℝ) - 1) * x.val) := by rw [ha, mul_rn_val M ap1.1, va, ca]
  have bv : b.val = M.rn (a.val * p1.val) := mul_rn_val M bcfin.1
  have cv : c.val = M.rn (((k : ℝ) - 1) * p2.val) := by rw [hc, mul_rn_val M bcfin.2, vb, cb]
  have de : |d.val - (b.val - c.val)| ≤ u * |b.val - c.val| := by
    rw [dv, sub_eq_add_neg]
    exact rn_add_err M (isFloat64Unbounded_val bcfin.1) (isFloat64Unbounded_neg (isFloat64Unbounded_val bcfin.2))
  have rsplit : ∀ z : ℝ, |M.rn z - z| ≤ u * |z| + etaMin := fun z =>
    (abs_rn_sub_le M z).trans (by linarith)
  -- the exact values
  set X' := (2 * (k : ℝ) - 1) * (x.val * p1.val) with hX'
  set Y' := ((k : ℝ) - 1) * p2.val with hY'
  have X'b : |X'| ≤ (2 * (k : ℝ) - 1) * ((1 + 1 / 10 ^ 9) * T) := by
    rw [hX', abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * k - 1)]
    exact mul_le_mul_of_nonneg_left X (by linarith)
  have Y'b : |Y'| ≤ ((k : ℝ) - 1) * ((1 + 1 / 10 ^ 9) * T) := by
    rw [hY', abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ k - 1)]
    exact mul_le_mul_of_nonneg_left Y (by linarith)
  set t := etaMin * (4 * T) with ht
  have t0 : 0 ≤ t := by rw [ht]; exact mul_nonneg heta.le (by linarith)
  have eta_t : etaMin ≤ t := by rw [ht]; exact le_mul_of_one_le_right heta.le (by linarith)
  -- `b`
  have ap : |a.val * p1.val - X'| ≤ u * |X'| + t := by
    have e : a.val * p1.val - X' = (a.val - (2 * (k : ℝ) - 1) * x.val) * p1.val := by rw [hX']; ring
    rw [e, abs_mul]
    refine (mul_le_mul_of_nonneg_right (av ▸ rsplit _) (abs_nonneg _)).trans ?_
    have e2 : u * |(2 * (k : ℝ) - 1) * x.val| * |p1.val| = u * |X'| := by
      rw [mul_assoc, ← abs_mul, hX', mul_assoc]
    have e3 : etaMin * |p1.val| ≤ t := by
      rw [ht]; exact mul_le_mul_of_nonneg_left (by linarith) heta.le
    rw [add_mul, e2]; linarith
  have apsize : |a.val * p1.val| ≤ (1 + u) * |X'| + t := by
    have := abs_sub_abs_le_abs_sub (a.val * p1.val) X'
    linarith
  have be : |b.val - X'| ≤ (2 * u + u ^ 2) * |X'| + 3 * t := by
    have h1 : |b.val - a.val * p1.val| ≤ u * |a.val * p1.val| + etaMin := bv ▸ rsplit _
    have h2 := mul_le_mul_of_nonneg_left apsize hu
    have h3 : u * t ≤ t := mul_le_of_le_one_left t0 u_lt_one.le
    have tri := abs_sub_le b.val (a.val * p1.val) X'
    have h4 : u * ((1 + u) * |X'| + t) = (u + u ^ 2) * |X'| + u * t := by ring
    linarith
  have ce : |c.val - Y'| ≤ u * |Y'| + t := by
    have h1 : |c.val - Y'| ≤ u * |Y'| + etaMin := cv ▸ rsplit _
    linarith
  -- `d`, and the quotient
  set Z' := X' - Y' with hZ'
  set E := (2 * u + u ^ 2) * ((2 * (k : ℝ) - 1) * ((1 + 1 / 10 ^ 9) * T))
    + u * (((k : ℝ) - 1) * ((1 + 1 / 10 ^ 9) * T)) + 4 * t with hE
  have uu : 0 ≤ 2 * u + u ^ 2 := by positivity
  have bc : |(b.val - c.val) - Z'| ≤ E := by
    have e : (b.val - c.val) - Z' = (b.val - X') - (c.val - Y') := by rw [hZ']; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left X'b uu
    have h2 := mul_le_mul_of_nonneg_left Y'b hu
    rw [hE]; linarith
  have E0 : 0 ≤ E := le_trans (abs_nonneg _) bc
  set Zb := (k : ℝ) * (1 + 2 / 10 ^ 9) * T with hZb
  have Z'b : |Z'| ≤ Zb := Z
  have Zb0 : 0 ≤ Zb := le_trans (abs_nonneg _) Z'b
  have bcsize : |b.val - c.val| ≤ Zb + E := by
    have := abs_sub_abs_le_abs_sub (b.val - c.val) Z'
    linarith
  have dZ : |d.val - Z'| ≤ u * (Zb + E) + E := by
    have h1 := mul_le_mul_of_nonneg_left bcsize hu
    have tri := abs_sub_le d.val (b.val - c.val) Z'
    linarith
  have dsize : |d.val| ≤ Zb + (u * (Zb + E) + E) := by
    have := abs_sub_abs_le_abs_sub d.val Z'
    linarith
  have Tsmall : Zb ≤ 1001 * T ∧ E ≤ T + 4 * t ∧ t ≤ T := by
    have tT : t ≤ T := by
      rw [ht]
      have h4 : etaMin * 4 ≤ 1 := by
        have h1 : u / 10 ^ 40 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
          have h2 : (4 : ℝ) ≤ 10 ^ 40 := by norm_num
          have h3 := mul_le_mul_of_nonneg_right u_lt_one.le (by norm_num : (0 : ℝ) ≤ 4)
          linarith
        have := eta_le_u
        linarith
      have := mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ T)
      linarith
    refine ⟨?_, ?_, tT⟩
    · rw [hZb]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have c1 : (2 * u + u ^ 2) * ((2 * (k : ℝ) - 1) * (1 + 1 / 10 ^ 9)) + u * (((k : ℝ) - 1) * (1 + 1 / 10 ^ 9))
          ≤ 1 := by
        have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
        have h1 : 2 * u + u ^ 2 ≤ 3 / 10 ^ 15 := by rw [sq]; linarith
        have h2 : (2 * (k : ℝ) - 1) * (1 + 1 / 10 ^ 9) ≤ 3000 :=
          (mul_le_mul_of_nonneg_right (by linarith : 2 * (k : ℝ) - 1 ≤ 1999) (by norm_num)).trans (by norm_num)
        have h3 : ((k : ℝ) - 1) * (1 + 1 / 10 ^ 9) ≤ 3000 :=
          (mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) - 1 ≤ 999) (by norm_num)).trans (by norm_num)
        have h4 := mul_le_mul h1 h2 (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (k : ℝ) - 1) (by norm_num)) (by norm_num)
        have h5 := mul_le_mul hu1 h3 (mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1) (by norm_num)) (by norm_num)
        refine (add_le_add h4 h5).trans (by norm_num)
      have := mul_le_mul_of_nonneg_right c1 (by linarith : (0 : ℝ) ≤ T)
      rw [hE]; linarith
  -- the quotient: the two forms, without a bound on the size of `d`
  have quot : |(k : ℝ) * p.val - d.val| ≤ (2 * u + u ^ 2) * |d.val| + 2 * k * etaMin := by
    have kpos : (0 : ℝ) < k := by linarith
    have scale : |(k : ℝ) * p.val - d.val| = k * |p.val - d.val / k| := by
      rw [← abs_of_pos kpos, ← abs_mul, abs_of_pos kpos]
      congr 1; field_simp
    have per : |p.val - d.val / k| ≤ (2 * u + u ^ 2) * |d.val / k| + 2 * etaMin := by
      rcases h with rfl | rfl
      · have inv_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |1 / (k : ℝ)| := by
          rw [abs_of_pos (by positivity)]
          have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-10 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
          refine h1.trans ?_
          rw [le_div_iff₀ kpos]
          have : (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 := by norm_num
          rw [this]; linarith
        have qfin : (M.div_rn float64One (lit M (k : ℝ))).IsFin := (mul_rn_isFin_args M fin).2
        have qv : (M.div_rn float64One (lit M (k : ℝ))).val = M.rn (1 / k) := by
          rw [div_rn_val M isFin_float64One fk qfin, val_float64One, vk]
        have qe : |(M.div_rn float64One (lit M (k : ℝ))).val - 1 / k| ≤ u * |1 / (k : ℝ)| := by
          rw [qv]; exact rn_rel_err_of_ge M inv_lo
        set q := (M.div_rn float64One (lit M (k : ℝ))).val with hq
        have pv : (M.mul_rn d (M.div_rn float64One (lit M (k : ℝ)))).val = M.rn (d.val * q) := by
          rw [mul_rn_val M fin]
        have dq : |d.val * q - d.val / k| ≤ u * |d.val / k| := by
          have e : d.val * q - d.val / k = d.val * (q - 1 / k) := by ring
          rw [e, abs_mul]
          refine (mul_le_mul_of_nonneg_left qe (abs_nonneg _)).trans_eq ?_
          rw [abs_div, abs_div, abs_one]; ring
        have dqsize : |d.val * q| ≤ (1 + u) * |d.val / k| := by
          have := abs_sub_abs_le_abs_sub (d.val * q) (d.val / k)
          linarith
        rw [pv]
        have h1 := rsplit (d.val * q)
        have h2 := mul_le_mul_of_nonneg_left dqsize hu
        have tri := abs_sub_le (M.rn (d.val * q)) (d.val * q) (d.val / k)
        linarith
      · have pv : (M.div_rn d (lit M (k : ℝ))).val = M.rn (d.val / k) := by
          rw [div_rn_val M dfin fk fin, vk]
        rw [pv]
        refine (rsplit _).trans ?_
        have : u * |d.val / k| ≤ (2 * u + u ^ 2) * |d.val / k| :=
          mul_le_mul_of_nonneg_right (by rw [sq]; linarith [mul_nonneg hu hu]) (abs_nonneg _)
        linarith
    rw [scale]
    refine (mul_le_mul_of_nonneg_left per kpos.le).trans_eq ?_
    rw [abs_div, abs_of_pos kpos]; field_simp
  -- sum
  have total : |(k : ℝ) * p.val - Z'| ≤
      (2 * u + u ^ 2) * (Zb + (u * (Zb + E) + E)) + 2 * k * etaMin + (u * (Zb + E) + E) := by
    have h1 := mul_le_mul_of_nonneg_left dsize uu
    have tri := abs_sub_le ((k : ℝ) * p.val) d.val Z'
    linarith
  refine total.trans ?_
  have tsmall : t ≤ u * T / 10 ^ 30 := by
    have h1 : etaMin * 4 ≤ u / 10 ^ 30 := by
      have := eta_le_u
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ T)
    rw [ht]; linarith
  have keta : 2 * (k : ℝ) * etaMin ≤ u * T / 10 ^ 30 := by
    have h1 : 2 * (k : ℝ) * etaMin ≤ 2000 * etaMin := mul_le_mul_of_nonneg_right (by linarith) heta.le
    have h2 : (2000 : ℝ) * etaMin ≤ u / 10 ^ 30 := by
      have := eta_le_u
      linarith
    have h3 : u / 10 ^ 30 ≤ u * T / 10 ^ 30 :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right hu T1) (by norm_num)
    linarith
  exact step_final (U := u) (η := etaMin) u_nonneg u_le (by linarith) kr kr' (by linarith) keta tsmall

/-! #### The whole run -/

/-- The bound of the page for one run, at every `k` up to which all entries are finite. -/
lemma legendre_run_bound (M : ArithModel) {x : Float64Val} {m : ℕ} {p : ℕ → Float64Val}
    (run : p ∈ legendre_list M x m) (m999 : m ≤ 999) :
    ∀ K, K ≤ m → (∀ j ≤ K, (p j).IsFin) → ∀ k ≤ K,
      |(p k).val - Cells.legendre k x.val| ≤ 4 * (1 + 3 / 10 ^ 9) * u * (k * (k - 1)) * TA x.val k := by
  obtain ⟨p0, p1, steps⟩ := legendre_list_spec M x m p run
  have hu := u_nonneg
  set g : ℝ := 8 * (1 + 3 / 10 ^ 9) * u with hg
  have g0 : 0 ≤ g := by rw [hg]; positivity
  intro K
  induction K with
  | zero =>
    intro _ _ k hk
    obtain rfl : k = 0 := by omega
    rw [p0, val_float64One, legendre_zero]; simp
  | succ K ih =>
    intro hKm fin k hk
    have ih' := ih (by omega) fun j hj => fin j (by omega)
    rcases hk.eq_or_lt with rfl | hk
    swap
    · exact ih' k (by omega)
    have xv : (p 1).val = x.val := by rw [p1 (by omega)]
    rcases Nat.eq_zero_or_pos K with rfl | K1
    · rw [zero_add, xv, Cells.legendre_one]; simp
    set e : ℕ → ℝ := fun j => (p j).val - Cells.legendre j x.val with he
    have e0 : e 0 = 0 := by simp only [he, p0, val_float64One, legendre_zero, sub_self]
    have e1 : e 1 = 0 := by simp only [he, xv, Cells.legendre_one, sub_self]
    set d : ℕ → ℝ := fun i => e i - (x.val * e (i - 1) + ((i - 1 : ℕ) : ℝ) / i * (x.val * e (i - 1) - e (i - 2)))
      with hd
    have main := disturbed_le x.val g g0 e d e0 e1 (K + 1)
      (fun j j1 _ => by
        simp only [hd]
        rw [show j + 1 - 1 = j by omega, show j + 1 - 2 = j - 1 by omega]
        push_cast
        ring)
      (fun i i2 iK => by
        set T := TA x.val i with hT
        have T1 : 1 ≤ T := one_le_TA _ _
        have i1000 : i ≤ 1000 := by omega
        have ir : (2 : ℝ) ≤ i := by exact_mod_cast i2
        have ir' : (i : ℝ) ≤ 1000 := by exact_mod_cast i1000
        -- the two entries before are close to the exact values
        have near : ∀ j, j ≤ K → |e j| ≤ 5 / 10 ^ 10 * TA x.val j := by
          intro j hj
          refine (ih' j hj).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_TA _ _)))
          have jr : (j : ℝ) ≤ 999 := by exact_mod_cast (show j ≤ 999 by omega)
          have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          have jj : (j : ℝ) * (j - 1) ≤ 999 * 999 := by nlinarith
          have c : (4 : ℝ) * (1 + 3 / 10 ^ 9) * u * (999 * 999) ≤ 5 / 10 ^ 10 := by unfold u; norm_num
          exact (mul_le_mul_of_nonneg_left jj (by positivity)).trans c
        have mono : ∀ j, j ≤ i → TA x.val j ≤ T := by
          intro j hj
          have h := TA_mul_le x.val j (i - j)
          rw [Nat.add_sub_cancel' hj] at h
          exact (le_mul_of_one_le_right (zero_le_one.trans (one_le_TA _ _)) (one_le_TA _ _)).trans h
        have ea := near (i - 1) (by omega)
        have eb := near (i - 2) (by omega)
        have Pa := abs_legendre_le x.val (i - 1)
        have Pb := abs_legendre_le x.val (i - 2)
        have size : ∀ j, j ≤ i → |e j| ≤ 5 / 10 ^ 10 * TA x.val j → |Cells.legendre j x.val| ≤ TA x.val j →
            |(p j).val| ≤ (1 + 5 / 10 ^ 10) * TA x.val j := by
          intro j _ h1 h2
          have : (p j).val = e j + Cells.legendre j x.val := by simp [he]
          rw [this]
          exact (abs_add_le _ _).trans (by linarith)
        have s1 := size (i - 1) (by omega) ea Pa
        have s2 := size (i - 2) (by omega) eb Pb
        have xT : |x.val| ≤ TA x.val 1 := by rw [TA, Nat.cast_one, one_mul]; exact abs_le_cosh_angle _
        have xi : TA x.val 1 * TA x.val (i - 1) ≤ T := by
          have h := TA_mul_le x.val 1 (i - 1)
          rwa [show 1 + (i - 1) = i by omega] at h
        have X : |x.val * (p (i - 1)).val| ≤ (1 + 5 / 10 ^ 10) * T := by
          rw [abs_mul]
          refine (mul_le_mul xT s1 (abs_nonneg _) (zero_le_one.trans (one_le_TA _ _))).trans ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left xi (by norm_num)
        have Y : |(p (i - 2)).val| ≤ (1 + 5 / 10 ^ 10) * T :=
          s2.trans (mul_le_mul_of_nonneg_left (mono _ (by omega)) (by norm_num))
        have X' : |x.val * (p (i - 1)).val| ≤ (1 + 1 / 10 ^ 9) * T :=
          X.trans (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans T1))
        have Y' : |(p (i - 2)).val| ≤ (1 + 1 / 10 ^ 9) * T :=
          Y.trans (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans T1))
        have p1T : |(p (i - 1)).val| ≤ 2 * T :=
          s1.trans (mul_le_mul (by norm_num) (mono _ (by omega)) (zero_le_one.trans (one_le_TA _ _)) zero_le_two)
        -- Bonnet
        have bonnet : (i : ℝ) * Cells.legendre i x.val
            = (2 * (i : ℝ) - 1) * x.val * Cells.legendre (i - 1) x.val
              - ((i : ℝ) - 1) * Cells.legendre (i - 2) x.val := by
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
          rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
          have r := legendre_rec j x.val
          push_cast
          linear_combination r
        set X0 := (2 * (i : ℝ) - 1) * (x.val * (p (i - 1)).val) - ((i : ℝ) - 1) * (p (i - 2)).val with hX0
        have dsplit : X0 = i * Cells.legendre i x.val + ((2 * (i : ℝ) - 1) * (x.val * e (i - 1))
            - ((i : ℝ) - 1) * e (i - 2)) := by
          rw [hX0, bonnet]; simp only [he]; ring
        have xe : |x.val * e (i - 1)| ≤ 5 / 10 ^ 10 * T := by
          rw [abs_mul]
          refine (mul_le_mul xT ea (abs_nonneg _) (zero_le_one.trans (one_le_TA _ _))).trans ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left xi (by norm_num)
        have eb' : |e (i - 2)| ≤ 5 / 10 ^ 10 * T :=
          eb.trans (mul_le_mul_of_nonneg_left (mono _ (by omega)) (by norm_num))
        have Z : |X0| ≤ i * (1 + 2 / 10 ^ 9) * T := by
          rw [dsplit]
          have a1 : |(i : ℝ) * Cells.legendre i x.val| ≤ i * T := by
            rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ i)]
            exact mul_le_mul_of_nonneg_left (abs_legendre_le x.val i) (by linarith)
          have a2 : |(2 * (i : ℝ) - 1) * (x.val * e (i - 1))| ≤ (2 * (i : ℝ) - 1) * (5 / 10 ^ 10 * T) := by
            rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * i - 1)]
            exact mul_le_mul_of_nonneg_left xe (by linarith)
          have a3 : |((i : ℝ) - 1) * e (i - 2)| ≤ ((i : ℝ) - 1) * (5 / 10 ^ 10 * T) := by
            rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ i - 1)]
            exact mul_le_mul_of_nonneg_left eb' (by linarith)
          have a4 := abs_sub ((2 * (i : ℝ) - 1) * (x.val * e (i - 1))) (((i : ℝ) - 1) * e (i - 2))
          refine (abs_add_le _ _).trans ?_
          have T0 : 0 ≤ T := zero_le_one.trans T1
          have iT : 0 ≤ (i : ℝ) * T := mul_nonneg (by linarith) T0
          nlinarith
        have st := steps i i2 (by omega)
        have err := legendre_step_err M i2 i1000 st (fin i iK) T1 p1T X' Y' Z
        -- the disturbance
        have de : (i : ℝ) * d i = i * (p i).val - X0 := by
          have i0 : (i : ℝ) ≠ 0 := by positivity
          have c1 : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub (by omega)]; simp
          have ei : (i : ℝ) * e i = i * (p i).val - i * Cells.legendre i x.val := by simp only [he]; ring
          rw [dsplit]
          simp only [hd, c1]
          have : (i : ℝ) * (e i - (x.val * e (i - 1) + ((i : ℝ) - 1) / i * (x.val * e (i - 1) - e (i - 2))))
              = i * e i - ((2 * (i : ℝ) - 1) * (x.val * e (i - 1)) - ((i : ℝ) - 1) * e (i - 2)) := by
            field_simp; ring
          rw [this, ei]; ring
        have ipos : (0 : ℝ) < i := by linarith
        have hid : (i : ℝ) * |d i| ≤ i * (g * T) := by
          have a : (i : ℝ) * |d i| = |(i : ℝ) * d i| := by rw [abs_mul, abs_of_pos ipos]
          rw [a, de]
          refine err.trans ?_
          have c : (8 * (i : ℝ) - 3) ≤ 8 * i := by linarith
          have : u * (8 * i - 3) * (1 + 3 / 10 ^ 9) * T ≤ u * (8 * i) * (1 + 3 / 10 ^ 9) * T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c hu) (by norm_num))
              (zero_le_one.trans T1)
          refine this.trans_eq ?_
          rw [hg]; ring
        exact le_of_mul_le_mul_left hid ipos)
    refine (main (K + 1) (by omega) le_rfl).trans_eq ?_
    rw [hg]; ring

/-- `T_k(A) ≤ 1.21`, `1.0024`, `2`: the sizes that the callers use. -/
lemma angle_le {x e : ℝ} (h : |x| ≤ 1 + e) (e0 : 0 ≤ e) : angle x ^ 2 ≤ 2 * e := by
  have a := angle_nonneg x
  have c : Real.cosh (angle x) ≤ 1 + e := by rw [cosh_angle]; exact max_le h (by linarith)
  have q : 1 + angle x ^ 2 / 2 ≤ Real.cosh (angle x) := by
    rw [Real.cosh_eq]
    have h1 := Real.quadratic_le_exp_of_nonneg a
    have h2 : Real.exp (-angle x) = (Real.exp (angle x))⁻¹ := Real.exp_neg _
    have h3 : Real.exp (angle x) + Real.exp (-angle x) - 2 - angle x ^ 2 =
        (Real.exp (angle x / 2) - Real.exp (-(angle x / 2))) ^ 2 - angle x ^ 2 := by
      have e1 : Real.exp (angle x / 2) ^ 2 = Real.exp (angle x) := by
        rw [sq, ← Real.exp_add]; ring_nf
      have e2 : Real.exp (-(angle x / 2)) ^ 2 = Real.exp (-angle x) := by
        rw [sq, ← Real.exp_add]; ring_nf
      have e3 : Real.exp (angle x / 2) * Real.exp (-(angle x / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [sub_sq, e1, e2, mul_assoc, e3]; ring
    have s : angle x ≤ Real.exp (angle x / 2) - Real.exp (-(angle x / 2)) := by
      have := Real.self_le_sinh_iff.2 (show 0 ≤ angle x / 2 by linarith)
      rw [Real.sinh_eq] at this
      linarith
    have := pow_le_pow_left₀ a s 2
    linarith
  linarith

lemma cosh_le_of_le_one {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : Real.cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 600 := by
  have at1 : |t| ≤ 1 := by rwa [abs_of_nonneg t0]
  have h1 := Real.exp_bound at1 (n := 6) (by norm_num)
  have h2 := Real.exp_bound (x := -t) (by rwa [abs_neg]) (n := 6) (by norm_num)
  have p : |t| ^ 6 = t ^ 6 := by rw [abs_of_nonneg t0]
  rw [abs_neg, p] at h2
  rw [p] at h1
  rw [abs_le] at h1 h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  norm_num at h1 h2
  rw [Real.cosh_eq]
  have t6 : 0 ≤ t ^ 6 := by positivity
  nlinarith

lemma TA_le_of {x e : ℝ} {k K : ℕ} (e0 : 0 ≤ e) (h : |x| ≤ 1 + e) (hk : k ≤ K) {b : ℝ} (b0 : 0 ≤ b)
    (hb : 2 * e * (K : ℝ) ^ 2 ≤ b ^ 2) (b1 : b ≤ 1) : TA x k ≤ 1 + b ^ 2 / 2 + b ^ 4 / 24 + b ^ 6 / 600 := by
  have a := angle_nonneg x
  have a2 := angle_le h e0
  have t0 : 0 ≤ (k : ℝ) * angle x := mul_nonneg (Nat.cast_nonneg _) a
  have tb : (k : ℝ) * angle x ≤ b := by
    refine le_of_pow_le_pow_left₀ two_ne_zero b0 ?_
    have kK : (k : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hk) 2
    calc ((k : ℝ) * angle x) ^ 2 = (k : ℝ) ^ 2 * angle x ^ 2 := by ring
      _ ≤ (K : ℝ) ^ 2 * (2 * e) := mul_le_mul kK a2 (sq_nonneg _) (sq_nonneg _)
      _ = 2 * e * (K : ℝ) ^ 2 := by ring
      _ ≤ b ^ 2 := hb
  refine (cosh_le_of_le_one t0 (tb.trans b1)).trans ?_
  gcongr

/-- `_legendre_values`, lines 87-95. The assumptions of the page: `n ≤ 1000`, and two roundings for a quotient (in
`torch_quotient`). For every `k` up to which the entries are finite:
1. the error bound, 2. the size of `P_k`, 3. what the number test of line 94 gives, if it has counted no event.
4. The sizes that the callers use: `T_k (A) ≤ 1.0024` for `|x| ≤ 1 + 10^-6` and `k ≤ 48`; `T_k (A) ≤ 1.21` for
`|x| ≤ 1 + 2·10^-5` and `k ≤ 100`, and then the error is at most `5 u k (k - 1)`.

The number test is not needed for 1 and 2: the proof carries the absolute losses. -/
theorem _legendre_values.contract (M : ArithModel) {ι : Type} (x : ι → Float64Val) {n : ℕ} (n_le : n ≤ 1000)
    {p : ι → Fin n → Float64Val} (call : p ∈ _legendre_values M x n) (i : ι) (k : Fin n)
    (fin : ∀ j : Fin n, j ≤ k → (p i j).IsFin) :
    |(p i k).val - Cells.legendre k.val (x i).val| ≤ 41 / 10 * (k.val * (k.val - 1)) * u * TA (x i).val k.val ∧
      |Cells.legendre k.val (x i).val| ≤ TA (x i).val k.val ∧
      -- the number test, line 94: range monitor, `models/stage.py:201`, `holds/merge.py:155`, `final.py:241`
      ((∀ j : Fin n, (p i j).IsFin → (p i j).val = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |(p i j).val|) →
        (p i k).val = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |(p i k).val|) ∧
      -- the sizes that the callers use
      (|(x i).val| ≤ 1 + 1 / 10 ^ 6 → k.val ≤ 48 → TA (x i).val k.val ≤ 10024 / 10000) ∧
      (|(x i).val| ≤ 1 + 2 / 10 ^ 5 → k.val ≤ 100 → TA (x i).val k.val ≤ 121 / 100 ∧
        |(p i k).val - Cells.legendre k.val (x i).val| ≤ 5 * u * (k.val * (k.val - 1))) := by
  have size48 : |(x i).val| ≤ 1 + 1 / 10 ^ 6 → k.val ≤ 48 → TA (x i).val k.val ≤ 10024 / 10000 := fun hx hk =>
    (TA_le_of (e := 1 / 10 ^ 6) (b := 68 / 1000) (by norm_num) hx hk (by norm_num) (by norm_num)
      (by norm_num)).trans (by norm_num)
  have size100 : |(x i).val| ≤ 1 + 2 / 10 ^ 5 → k.val ≤ 100 → TA (x i).val k.val ≤ 121 / 100 := fun hx hk =>
    (TA_le_of (e := 2 / 10 ^ 5) (b := 633 / 1000) (by norm_num) hx hk (by norm_num) (by norm_num)
      (by norm_num)).trans (by norm_num)
  have kk : 0 ≤ (k.val : ℝ) * (k.val - 1) := by
    rcases Nat.eq_zero_or_pos k.val with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k.val := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have error : |(p i k).val - Cells.legendre k.val (x i).val| ≤
      41 / 10 * (k.val * (k.val - 1)) * u * TA (x i).val k.val := by
    rw [_legendre_values_def] at call
    obtain ⟨q, hq, e⟩ := Prog.mem_bind.1 (Prog.mem_each.1 call i)
    rw [Prog.mem_pure] at e
    have kn := k.isLt
    have val : ∀ j : Fin n, p i j = q j.val := fun j => congrFun e j
    have finq : ∀ j ≤ k.val, (q j).IsFin := fun j hj => by
      have h := fin ⟨j, by omega⟩ hj
      rwa [val] at h
    have b := legendre_run_bound M hq (by omega) k.val (by omega) finq k.val le_rfl
    rw [val]
    refine b.trans ?_
    have T0 : 0 ≤ TA (x i).val k.val := zero_le_one.trans (one_le_TA _ _)
    have z := mul_nonneg (mul_nonneg u_nonneg kk) T0
    nlinarith
  refine ⟨error, abs_legendre_le _ _, fun test => test k (fin k le_rfl), size48, fun hx hk => ⟨size100 hx hk, ?_⟩⟩
  refine error.trans ?_
  have c := mul_nonneg kk u_nonneg
  calc 41 / 10 * ((k.val : ℝ) * (k.val - 1)) * u * TA (x i).val k.val
      ≤ 41 / 10 * ((k.val : ℝ) * (k.val - 1)) * u * (121 / 100) :=
        mul_le_mul_of_nonneg_left (size100 hx hk) (mul_nonneg (mul_nonneg (by norm_num) kk) u_nonneg)
    _ ≤ 5 * u * ((k.val : ℝ) * (k.val - 1)) := by nlinarith

/-- For `|x|` a little above 1 and `n ≤ 101` all entries are finite, and at most 2 in modulus. -/
theorem _legendre_values.finite (M : ArithModel) {ι : Type} (x : ι → Float64Val) {n : ℕ} (n_le : n ≤ 101)
    {p : ι → Fin n → Float64Val} (call : p ∈ _legendre_values M x n) (i : ι) (xfin : (x i).IsFin)
    (xsize : |(x i).val| ≤ 1 + 3 / 10 ^ 5) (k : Fin n) : (p i k).IsFin ∧ |(p i k).val| ≤ 2 := by
  rw [_legendre_values_def] at call
  obtain ⟨q, hq, e⟩ := Prog.mem_bind.1 (Prog.mem_each.1 call i)
  rw [Prog.mem_pure] at e
  obtain ⟨p0, p1, steps⟩ := legendre_list_spec M (x i) (n - 1) q hq
  have kn := k.isLt
  have Tb : ∀ j, j ≤ 100 → TA (x i).val j ≤ 15 / 10 := by
    intro j hj
    refine (TA_le_of (e := 3 / 10 ^ 5) (b := 8 / 10) (by norm_num) xsize hj (by norm_num) (by norm_num)
      (by norm_num)).trans (by norm_num)
  have size : ∀ j, j ≤ n - 1 → (∀ l ≤ j, (q l).IsFin) → |(q j).val| ≤ 16 / 10 := by
    intro j hj fin
    have b := legendre_run_bound M hq (by omega) j hj fin j le_rfl
    have P := (abs_legendre_le (x i).val j).trans (Tb j (by omega))
    have jr : (j : ℝ) ≤ 100 := by exact_mod_cast (show j ≤ 100 by omega)
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have small : 4 * (1 + 3 / 10 ^ 9) * u * (j * (j - 1)) * TA (x i).val j ≤ 1 / 10 := by
      have jj : (j : ℝ) * (j - 1) ≤ 100 * 100 := by nlinarith
      have h1 : 4 * (1 + 3 / 10 ^ 9) * u * (j * (j - 1)) ≤ 4 * (1 + 3 / 10 ^ 9) * u * (100 * 100) :=
        mul_le_mul_of_nonneg_left jj (mul_nonneg (by norm_num) u_nonneg)
      have h2 : 4 * (1 + 3 / 10 ^ 9) * u * (100 * 100) * (15 / 10) ≤ 1 / 10 := by unfold u; norm_num
      exact (mul_le_mul h1 (Tb j (by omega)) (zero_le_one.trans (one_le_TA _ _))
        (mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (by norm_num))).trans h2
    have tri := abs_sub_abs_le_abs_sub (q j).val (Cells.legendre j (x i).val)
    linarith
  have all : ∀ j, j ≤ n - 1 → (q j).IsFin := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.lt_or_ge j 2 with h | h
      · interval_cases j
        · rw [p0]; exact isFin_float64One
        · rw [p1 (by omega)]; exact xfin
      have f1 := ih (j - 1) (by omega) (by omega)
      have f2 := ih (j - 2) (by omega) (by omega)
      have s1 := size (j - 1) (by omega) fun l hl => ih l (by omega) (by omega)
      have s2 := size (j - 2) (by omega) fun l hl => ih l (by omega) (by omega)
      have st := steps j h hj
      unfold legendre_step at st
      obtain ⟨fa, va⟩ := lit_nat M (k := 2 * j - 1) (by omega)
      obtain ⟨fb, vb⟩ := lit_nat M (k := j - 1) (by omega)
      obtain ⟨fk, vk⟩ := lit_nat M (k := j) (by omega)
      have c1 : ((2 * j - 1 : ℕ) : ℝ) ≤ 200 := by exact_mod_cast (show 2 * j - 1 ≤ 200 by omega)
      have c2 : ((j - 1 : ℕ) : ℝ) ≤ 100 := by exact_mod_cast (show j - 1 ≤ 100 by omega)
      have big : ∀ z : ℝ, |z| ≤ 10 ^ 6 → |z| ≤ 2 ^ (1000 : ℤ) := fun z hz =>
        hz.trans (le_trans (show (10 : ℝ) ^ 6 ≤ 2 ^ (20 : ℤ) by norm_num)
          (zpow_le_zpow_right₀ one_le_two (by norm_num)))
      have rsize : ∀ (z w : ℝ), |w - z| ≤ u * |z| + etaMin → |z| ≤ 10 ^ 5 → |w| ≤ 2 * 10 ^ 5 := by
        intro z w h1 h2
        have h3 := abs_sub_abs_le_abs_sub w z
        have h4 : u * |z| ≤ 1 / 10 ^ 15 * 10 ^ 5 := mul_le_mul u_le h2 (abs_nonneg _) (by norm_num)
        have h5 : etaMin ≤ 1 := eta_le_one
        have h6 : |w| ≤ |z| + (u * |z| + etaMin) := by linarith
        linarith
      have xs : |(x i).val| ≤ 2 := xsize.trans (by norm_num)
      have ax : |(lit M ((2 * j - 1 : ℕ) : ℝ)).val * (x i).val| ≤ 400 := by
        rw [va, abs_mul, Nat.abs_cast]
        exact (mul_le_mul c1 xs (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have a := mul_ok M fa xfin (big _ (ax.trans (by norm_num)))
      set a' := M.mul_rn (lit M ((2 * j - 1 : ℕ) : ℝ)) (x i)
      have as : |a'.val| ≤ 500 := by
        have h3 := abs_sub_abs_le_abs_sub a'.val ((lit M ((2 * j - 1 : ℕ) : ℝ)).val * (x i).val)
        have h4 : u * |(lit M ((2 * j - 1 : ℕ) : ℝ)).val * (x i).val| ≤ 1 / 10 ^ 15 * 400 :=
          mul_le_mul u_le ax (abs_nonneg _) (by norm_num)
        have h5 : etaMin ≤ 1 := eta_le_one
        have h6 := a.2
        linarith
      have bx : |a'.val * (q (j - 1)).val| ≤ 1000 :=
        (abs_mul _ _).trans_le ((mul_le_mul as s1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
      have b := mul_ok M a.1 f1 (big _ (bx.trans (by norm_num)))
      have bs := rsize _ _ b.2 (bx.trans (by norm_num))
      have cx : |(lit M ((j - 1 : ℕ) : ℝ)).val * (q (j - 2)).val| ≤ 1000 := by
        rw [vb, abs_mul, Nat.abs_cast]
        exact (mul_le_mul c2 s2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have c := mul_ok M fb f2 (big _ (cx.trans (by norm_num)))
      have cs := rsize _ _ c.2 (cx.trans (by norm_num))
      set b' := M.mul_rn a' (q (j - 1))
      set c' := M.mul_rn (lit M ((j - 1 : ℕ) : ℝ)) (q (j - 2))
      have dx : |b'.val - c'.val| ≤ 4 * 10 ^ 5 := (abs_sub _ _).trans (by linarith)
      have d := sub_ok M b.1 c.1 (big _ (dx.trans (by norm_num)))
      set d' := M.sub_rn b' c'
      have ds : |d'.val| ≤ 8 * 10 ^ 5 := by
        have h3 := abs_sub_abs_le_abs_sub d'.val (b'.val - c'.val)
        have h4 : u * |b'.val - c'.val| ≤ 1 * (4 * 10 ^ 5) :=
          mul_le_mul u_lt_one.le dx (abs_nonneg _) zero_le_one
        have h6 := d.2
        linarith
      have kj : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
      have kj' : (j : ℝ) ≤ 100 := by exact_mod_cast (show j ≤ 100 by omega)
      refine (quot_ok M d.1 fk ?_ ?_ ?_ st).1
      · rw [vk, Nat.abs_cast]
        exact le_trans ((zpow_le_zpow_right₀ one_le_two (by norm_num : (-900 : ℤ) ≤ 0)).trans (zpow_zero _).le) kj
      · rw [vk, Nat.abs_cast]
        exact kj'.trans (le_trans (show (100 : ℝ) ≤ 2 ^ (7 : ℤ) by norm_num)
          (zpow_le_zpow_right₀ one_le_two (by norm_num)))
      · rw [vk, abs_div, Nat.abs_cast]
        refine (div_le_self (abs_nonneg _) kj).trans (ds.trans ?_)
        exact le_trans (show (8 * 10 ^ 5 : ℝ) ≤ 2 ^ (20 : ℤ) by norm_num)
          (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have v : p i k = q k.val := congrFun e k
  have fk := all k.val (by omega)
  rw [v]
  exact ⟨fk, (size k.val (by omega) fun l hl => all l (by omega)).trans (by norm_num)⟩

/-- The assumptions of the two contracts on `_legendre_values` can all hold: two degrees at the point 0. -/
example (M : ArithModel) : ∃ (p : Unit → Fin 2 → Float64Val),
    p ∈ _legendre_values M (fun _ : Unit => float64Zero) 2 ∧ ∀ k, (p () k).IsFin := by
  obtain ⟨p, hp⟩ := _legendre_values.exists_result M (fun _ : Unit => float64Zero) 2
  refine ⟨p, hp, fun k => (_legendre_values.finite M _ (by norm_num) hp () isFin_float64Zero ?_ k).1⟩
  rw [show float64Zero.val = 0 from rfl, abs_zero]
  positivity

/-! ### The range of the exact table: its entries that are not 0 are neither tiny nor huge -/

/-- The coefficient of `P_i` in `x^(i + 2 k)`. -/
noncomputable def mono_coeff (i k : ℕ) : ℝ :=
  ((2 * i + 1) * (i + 2 * k).factorial : ℝ) / (2 ^ k * k.factorial * (2 * i + 2 * k + 1).doubleFactorial)

/-- The coefficient of `P_i` in `x^m`. -/
noncomputable def mono (m i : ℕ) : ℝ := if i ≤ m ∧ (m - i) % 2 = 0 then mono_coeff i ((m - i) / 2) else 0

lemma mono_nonneg (m i : ℕ) : 0 ≤ mono m i := by
  unfold mono mono_coeff; split_ifs <;> positivity

lemma mono_at (i k : ℕ) : mono (i + 2 * k) i = mono_coeff i k := by
  unfold mono
  rw [if_pos ⟨by omega, by omega⟩, show (i + 2 * k - i) / 2 = k by omega]

lemma mono_out {m i : ℕ} (h : ¬(i ≤ m ∧ (m - i) % 2 = 0)) : mono m i = 0 := if_neg h

lemma double_succ (n : ℕ) : ((n + 2).doubleFactorial : ℝ) = (n + 2) * n.doubleFactorial := by
  rw [Nat.doubleFactorial_add_two]; push_cast; ring

/-- The first coefficient, `k = 0`: only the term from below. -/
private lemma mono_top (j : ℕ) : mono_coeff (j + 1) 0 = (j + 1) / (2 * j + 1) * mono_coeff j 0 := by
  unfold mono_coeff
  rw [show 2 * (j + 1) + 2 * 0 + 1 = (2 * j + 1) + 2 by omega, show 2 * j + 2 * 0 + 1 = 2 * j + 1 by omega,
    show j + 1 + 2 * 0 = j + 1 by omega, show j + 2 * 0 = j by omega, double_succ, Nat.factorial_succ]
  have h1 : ((2 * j + 1).doubleFactorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have h2 : (j.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `i = 0`: only the term from above. -/
private lemma mono_bottom (l : ℕ) : mono_coeff 0 (l + 1) = 1 / 3 * mono_coeff 1 l := by
  unfold mono_coeff
  rw [show 2 * 0 + 2 * (l + 1) + 1 = 2 * l + 3 by omega, show 2 * 1 + 2 * l + 1 = 2 * l + 3 by omega,
    show 0 + 2 * (l + 1) = (2 * l + 1) + 1 by omega, show 1 + 2 * l = 2 * l + 1 by omega,
    Nat.factorial_succ (2 * l + 1), Nat.factorial_succ l]
  have h1 : ((2 * l + 3).doubleFactorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have h2 : (l.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private lemma mono_middle (j l : ℕ) : mono_coeff (j + 1) (l + 1)
    = (j + 1) / (2 * j + 1) * mono_coeff j (l + 1) + (j + 2) / (2 * j + 5) * mono_coeff (j + 2) l := by
  unfold mono_coeff
  rw [show 2 * (j + 1) + 2 * (l + 1) + 1 = (2 * j + 2 * l + 3) + 2 by omega,
    show 2 * j + 2 * (l + 1) + 1 = 2 * j + 2 * l + 3 by omega,
    show 2 * (j + 2) + 2 * l + 1 = (2 * j + 2 * l + 3) + 2 by omega,
    show j + 1 + 2 * (l + 1) = (j + 2 * l + 2) + 1 by omega, show j + 2 * (l + 1) = j + 2 * l + 2 by omega,
    show j + 2 + 2 * l = j + 2 * l + 2 by omega, double_succ, Nat.factorial_succ (j + 2 * l + 2),
    Nat.factorial_succ l]
  have h1 : ((2 * j + 2 * l + 3).doubleFactorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have h2 : (l.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((j + 2 * l + 2).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma mono_succ_zero (m : ℕ) : mono (m + 1) 0 = 1 / 3 * mono m 1 := by
  by_cases h : (m + 1) % 2 = 0
  · obtain ⟨l, rfl⟩ : ∃ l, m = 2 * l + 1 := ⟨m / 2, by omega⟩
    rw [show 2 * l + 1 + 1 = 0 + 2 * (l + 1) by omega, mono_at,
      show mono (2 * l + 1) 1 = mono_coeff 1 l by
        rw [show 2 * l + 1 = 1 + 2 * l by omega, mono_at]]
    exact mono_bottom l
  · rw [mono_out (by omega), mono_out (by omega), mul_zero]

lemma mono_succ_succ (m j : ℕ) :
    mono (m + 1) (j + 1) = (j + 1) / (2 * j + 1) * mono m j + (j + 2) / (2 * j + 5) * mono m (j + 2) := by
  by_cases h : j ≤ m ∧ (m - j) % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = j + 2 * k := ⟨(m - j) / 2, by omega⟩
    rw [show j + 2 * k + 1 = (j + 1) + 2 * k by omega, mono_at, mono_at]
    cases k with
    | zero =>
      rw [mono_out (m := j + 2 * 0) (i := j + 2) (by omega), mul_zero, add_zero]
      exact mono_top j
    | succ l =>
      rw [show mono (j + 2 * (l + 1)) (j + 2) = mono_coeff (j + 2) l by
        rw [show j + 2 * (l + 1) = (j + 2) + 2 * l by omega, mono_at]]
      exact mono_middle j l
  · rw [mono_out (m := m + 1) (by omega), mono_out h, mono_out (m := m) (i := j + 2) (by omega)]
    ring

lemma X_mul_legP_zero : X * legP 0 = legP 1 := by
  refine Polynomial.funext fun x => ?_
  rw [eval_mul, eval_X, legP_eval, legP_eval, legendre_zero, Cells.legendre_one, mul_one]

lemma X_mul_legP_succ (j : ℕ) : X * legP (j + 1)
    = C (((j : ℝ) + 2) / (2 * j + 3)) * legP (j + 2) + C (((j : ℝ) + 1) / (2 * j + 3)) * legP j := by
  refine Polynomial.funext fun x => ?_
  rw [eval_mul, eval_X, eval_add, eval_mul, eval_mul, eval_C, eval_C, legP_eval, legP_eval, legP_eval]
  have r := legendre_rec j x
  have h : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
  field_simp
  linear_combination -r

/-- The powers of `x` in the Legendre polynomials. -/
lemma X_pow_legP : ∀ m : ℕ, (X : ℝ[X]) ^ m = ∑ i ∈ Finset.range (m + 1), C (mono m i) * legP i
  | 0 => by
    have e : mono 0 0 = 1 := by
      have := mono_at 0 0
      simp only [Nat.mul_zero, Nat.add_zero] at this
      rw [this]; unfold mono_coeff; simp
    have l : legP 0 = 1 := by simp [legP, shiftedLegendre]
    rw [pow_zero, Finset.sum_range_one, e, l, C_1, mul_one]
  | m + 1 => by
    set up : ℕ → ℝ[X] := fun j => C (mono m j * ((j + 1) / (2 * j + 1))) * legP (j + 1) with hup
    set down : ℕ → ℝ[X] := fun i => C (mono m (i + 1) * ((i + 1) / (2 * i + 3))) * legP i with hdown
    have lhs : (X : ℝ[X]) ^ (m + 1) = ∑ j ∈ Finset.range (m + 1), up j + ∑ i ∈ Finset.range m, down i := by
      have one : ∀ j, X * (C (mono m j) * legP j) = up j + (if j = 0 then 0 else down (j - 1)) := by
        intro j
        cases j with
        | zero =>
          rw [if_pos rfl, add_zero, mul_left_comm, X_mul_legP_zero]
          simp [hup]
        | succ j =>
          rw [if_neg (Nat.succ_ne_zero j), mul_left_comm, X_mul_legP_succ, mul_add, ← mul_assoc, ← mul_assoc,
            ← C_mul, ← C_mul]
          simp only [hup, hdown, Nat.add_sub_cancel]
          congr 3
          · congr 1; push_cast; ring
      rw [pow_succ', X_pow_legP m, Finset.mul_sum]
      simp only [one]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_range_succ']
      simp
    have rhs : ∑ i ∈ Finset.range (m + 1 + 1), C (mono (m + 1) i) * legP i
        = ∑ j ∈ Finset.range (m + 1), up j + ∑ i ∈ Finset.range (m + 2), down i := by
      rw [Finset.sum_range_succ' (fun i => C (mono (m + 1) i) * legP i) (m + 1),
        Finset.sum_range_succ' down (m + 1), ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [mono_succ_succ, C_add, add_mul]
        simp only [hup, hdown]
        congr 1
        · rw [mul_comm (mono m j)]
        · rw [mul_comm (mono m (j + 1 + 1))]
          congr 3
          push_cast; ring
      · rw [mono_succ_zero]
        simp only [hdown, Nat.cast_zero, mul_zero, zero_add]
        rw [mul_comm (mono m 1)]
    have tail : ∑ i ∈ Finset.range (m + 2), down i = ∑ i ∈ Finset.range m, down i := by
      have z : ∀ i, m ≤ i → down i = 0 := fun i hi => by
        simp only [hdown, mono_out (m := m) (i := i + 1) (by omega), zero_mul, C_0]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, z m le_rfl, z (m + 1) (by omega), add_zero, add_zero]
    rw [lhs, rhs, tail]

lemma mono_le_one (m i : ℕ) : mono m i ≤ 1 := by
  have h := congrArg (eval 1) (X_pow_legP m)
  have p1 : ∀ n, (legP n).eval 1 = 1 := by
    intro n
    rw [legP_eval]
    unfold Cells.legendre
    rw [sub_self, zero_div, aeval_def, eval₂_at_zero, coeff_shiftedLegendre]
    simp
  simp only [eval_pow, eval_X, one_pow, eval_finsetSum, eval_mul, eval_C, p1, mul_one] at h
  by_cases c : i ≤ m
  · rw [h]
    exact Finset.single_le_sum (fun j _ => mono_nonneg m j) (Finset.mem_range.2 (by omega))
  · rw [mono_out (by omega)]; exact zero_le_one

/-- The expansion in Legendre polynomials is unique. -/
lemma legP_indep : ∀ (N : ℕ) (d : ℕ → ℝ), ∑ i ∈ Finset.range N, C (d i) * legP i = 0 → ∀ i < N, d i = 0
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | N + 1, d, h, i, hi => by
    have top : d N = 0 := by
      have c := congrArg (fun p : ℝ[X] => p.coeff N) h
      simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at c
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at c
      · exact (mul_eq_zero.1 c).resolve_right (legP_coeff_ne N)
      · intro j hj
        rw [coeff_eq_zero_of_natDegree_lt (p := legP j) (n := N)
          (by rw [legP_natDegree]; exact Finset.mem_range.1 hj), mul_zero]
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | lt
    · exact top
    refine legP_indep N d ?_ i lt
    rwa [Finset.sum_range_succ, top, C_0, zero_mul, add_zero] at h

/-- The coefficients of any expansion of `f` come from the coefficients of its powers. -/
lemma legP_coeffs {N : ℕ} {f : ℝ[X]} (deg : f.natDegree < N) {t : ℕ → ℝ}
    (h : f = ∑ i ∈ Finset.range N, C (t i) * legP i) :
    ∀ i < N, t i = ∑ m ∈ Finset.range N, f.coeff m * mono m i := by
  have other : f = ∑ i ∈ Finset.range N, C (∑ m ∈ Finset.range N, f.coeff m * mono m i) * legP i := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' deg]
    have ext : ∀ m ∈ Finset.range N, C (f.coeff m) * X ^ m
        = ∑ i ∈ Finset.range N, C (f.coeff m * mono m i) * legP i := by
      intro m hm
      have mN := Finset.mem_range.1 hm
      rw [X_pow_legP, Finset.mul_sum]
      rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt mN))]
      · exact Finset.sum_congr rfl fun i _ => by rw [C_mul, mul_assoc]
      · intro i _ hi
        rw [mono_out (by simp at hi; omega), C_0, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl ext, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [map_sum, Finset.sum_mul]
  intro i hi
  have z : ∑ i ∈ Finset.range N, C (t i - ∑ m ∈ Finset.range N, f.coeff m * mono m i) * legP i = 0 := by
    simp only [C_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← h, ← other, sub_self]
  exact sub_eq_zero.1 (legP_indep N _ z i hi)

/-! #### A common denominator -/

/-- `2^24 24! 99!!`. -/
def mono_den : ℕ := 2 ^ 24 * Nat.factorial 24 * Nat.doubleFactorial 99

lemma mono_den_le : mono_den ≤ 2 ^ 500 := by
  unfold mono_den; decide

lemma mono_den_pos : 0 < mono_den := by
  unfold mono_den; decide

lemma double_dvd (a : ℕ) : ∀ t, a.doubleFactorial ∣ (a + 2 * t).doubleFactorial
  | 0 => dvd_rfl
  | t + 1 => by
    rw [show a + 2 * (t + 1) = (a + 2 * t) + 2 by omega, Nat.doubleFactorial_add_two]
    exact (double_dvd a t).mul_left _

lemma mono_int {m i : ℕ} (hm : m ≤ 48) : ∃ z : ℤ, (mono_den : ℝ) * mono m i = z := by
  by_cases h : i ≤ m ∧ (m - i) % 2 = 0
  swap
  · exact ⟨0, by rw [mono_out h, mul_zero, Int.cast_zero]⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = i + 2 * k := ⟨(m - i) / 2, by omega⟩
  rw [mono_at]
  have kb : k ≤ 24 := by omega
  have dd : (2 * i + 2 * k + 1).doubleFactorial ∣ Nat.doubleFactorial 99 := by
    have d := double_dvd (2 * i + 2 * k + 1) (49 - i - k)
    rwa [show 2 * i + 2 * k + 1 + 2 * (49 - i - k) = 99 by omega] at d
  obtain ⟨q, hq⟩ : 2 ^ k * k.factorial * (2 * i + 2 * k + 1).doubleFactorial ∣ mono_den :=
    mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 2 kb) (Nat.factorial_dvd_factorial kb)) dd
  refine ⟨((q * ((2 * i + 1) * (i + 2 * k).factorial) : ℕ) : ℤ), ?_⟩
  have h1 : ((2 * i + 2 * k + 1).doubleFactorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [hq]
  unfold mono_coeff
  push_cast
  field_simp

/-- A sum of powers with whole coefficients, times the denominator, is a whole number. -/
lemma sum_int {N i : ℕ} (hN : N ≤ 49) (g : ℕ → ℤ) :
    ∃ z : ℤ, (mono_den : ℝ) * ∑ m ∈ Finset.range N, (g m : ℝ) * mono m i = z := by
  have one : ∀ m, ∃ z : ℤ, m < N → (mono_den : ℝ) * mono m i = z := by
    intro m
    by_cases h : m < N
    · obtain ⟨z, hz⟩ := mono_int (m := m) (i := i) (by omega)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun c => absurd c h⟩
  choose z hz using one
  refine ⟨∑ m ∈ Finset.range N, g m * z m, ?_⟩
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hz m (Finset.mem_range.1 hm)]
  ring

/-- A number that a whole number `≤ 2^600` turns into a whole number is 0 or at least `2^-600`. -/
lemma not_tiny_of_int {d : ℕ} {s : ℝ} (d0 : 0 < d) (db : d ≤ 2 ^ 600) (h : ∃ z : ℤ, (d : ℝ) * s = z) (ne : s ≠ 0) :
    (2 : ℝ) ^ (-600 : ℤ) ≤ |s| := by
  obtain ⟨z, hz⟩ := h
  have dr : (0 : ℝ) < d := by exact_mod_cast d0
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero] at hz
    exact ne ((mul_eq_zero.1 hz).resolve_left dr.ne')
  have z1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs z0
  rw [← hz, abs_mul, abs_of_pos dr] at z1
  have dbr : (d : ℝ) ≤ 2 ^ 600 := by exact_mod_cast db
  have h1 : 1 ≤ (2 : ℝ) ^ 600 * |s| := z1.trans (mul_le_mul_of_nonneg_right dbr (abs_nonneg _))
  rw [zpow_neg, zpow_ofNat, inv_eq_one_div, div_le_iff₀ (by positivity), mul_comm]
  exact h1

/-! #### The coefficients of the basis functions in the powers of `x` -/

/-- `q` has coefficients at least the moduli of those of `p`. -/
def Dom (p q : ℤ[X]) : Prop := ∀ n, |p.coeff n| ≤ q.coeff n

lemma Dom.mul {p q p' q' : ℤ[X]} (h : Dom p q) (h' : Dom p' q') : Dom (p * p') (q * q') := by
  intro n
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

lemma Dom.one : Dom 1 1 := by
  intro n; rw [coeff_one]; split_ifs <;> simp

lemma Dom.pow {p q : ℤ[X]} (h : Dom p q) : ∀ n : ℕ, Dom (p ^ n) (q ^ n)
  | 0 => by rw [pow_zero, pow_zero]; exact Dom.one
  | n + 1 => by rw [pow_succ, pow_succ]; exact (Dom.pow h n).mul h

lemma Dom.C_nat (a : ℕ) : Dom (C (a : ℤ)) (C (a : ℤ)) := by
  intro n; rw [coeff_C]; split_ifs <;> simp

lemma Dom.sum {ι : Type} (s : Finset ι) {p q : ι → ℤ[X]} (h : ∀ i ∈ s, Dom (p i) (q i)) :
    Dom (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  intro n
  rw [finsetSum_coeff, finsetSum_coeff]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h i hi n)

lemma Dom.le_eval {p q : ℤ[X]} (h : Dom p q) (n : ℕ) : |p.coeff n| ≤ q.eval 1 := by
  refine (h n).trans ?_
  have nn : ∀ m, 0 ≤ q.coeff m := fun m => (abs_nonneg _).trans (h m)
  rw [eval_eq_sum_range' (n := q.natDegree + n + 1) (by omega)]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (fun m _ => nn m) (Finset.mem_range.2 (by omega))

/-- `2^k Q_k (1 - x^2)^nl`, with whole coefficients. -/
noncomputable def bubble_int (nl k : ℕ) : ℤ[X] :=
  (∑ i ∈ Finset.range (k + 1),
    C (((k + 2 * nl).choose i * (k + 2 * nl).choose (k - i) : ℕ) : ℤ) * (X + 1) ^ i * (X - 1) ^ (k - i))
    * (1 - X ^ 2) ^ nl

lemma bubble_eq (nl k : ℕ) (c : ℝ) :
    bubble nl k c = C (c / 2 ^ k) * (bubble_int nl k).map (Int.castRingHom ℝ) := by
  unfold bubble jacobi bubble_int
  simp only [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_one, map_natCast, Polynomial.map_natCast, Nat.cast_mul, map_mul]
  have e : C (c / 2 ^ k) = C (1 / 2 ^ k : ℝ) * C c := by rw [← C_mul]; congr 1; ring
  rw [e]
  ring

lemma bubble_int_le {nl k : ℕ} (hnl : nl ≤ 3) (hk : k ≤ 44) (n : ℕ) : |(bubble_int nl k).coeff n| ≤ 2 ^ 200 := by
  have x1 : Dom (X + 1) (X + 1) := by
    intro m; rw [coeff_add, coeff_X, coeff_one]; split_ifs <;> simp
  have x2 : Dom (X - 1) (X + 1) := by
    intro m; rw [coeff_sub, coeff_add, coeff_X, coeff_one]; split_ifs <;> simp <;> omega
  have x3 : Dom (1 - X ^ 2) (1 + X ^ 2) := by
    intro m; rw [coeff_sub, coeff_add, coeff_X_pow, coeff_one]; split_ifs <;> simp <;> omega
  have d : Dom (bubble_int nl k) ((∑ i ∈ Finset.range (k + 1),
      C (((k + 2 * nl).choose i * (k + 2 * nl).choose (k - i) : ℕ) : ℤ) * (X + 1) ^ i * (X + 1) ^ (k - i))
      * (1 + X ^ 2) ^ nl) :=
    (Dom.sum _ fun i _ => ((Dom.C_nat _).mul (x1.pow i)).mul (x2.pow (k - i))).mul (x3.pow nl)
  refine (d.le_eval n).trans ?_
  simp only [eval_mul, eval_finsetSum, eval_C, eval_pow, eval_add, eval_X, eval_one]
  have term : ∀ i ∈ Finset.range (k + 1),
      (((k + 2 * nl).choose i * (k + 2 * nl).choose (k - i) : ℕ) : ℤ) * (1 + 1) ^ i * (1 + 1) ^ (k - i)
        ≤ 2 ^ 144 := by
    intro i hi
    have ik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have c : ∀ j, (k + 2 * nl).choose j ≤ 2 ^ 50 := fun j =>
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have cc : (((k + 2 * nl).choose i * (k + 2 * nl).choose (k - i) : ℕ) : ℤ) ≤ 2 ^ 100 := by
      have h := Nat.mul_le_mul (c i) (c (k - i))
      rw [← pow_add] at h
      exact_mod_cast h
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' ik, show (1 : ℤ) + 1 = 2 by norm_num]
    have p : (2 : ℤ) ^ k ≤ 2 ^ 44 := pow_le_pow_right₀ (by norm_num) hk
    have := mul_le_mul cc p (by positivity) (by positivity)
    rwa [← pow_add] at this
  have s := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, nsmul_eq_mul] at s
  have s' : (∑ i ∈ Finset.range (k + 1),
      (((k + 2 * nl).choose i * (k + 2 * nl).choose (k - i) : ℕ) : ℤ) * (1 + 1) ^ i * (1 + 1) ^ (k - i))
        ≤ 2 ^ 6 * 2 ^ 144 :=
    s.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k + 1 ≤ 2 ^ 6 by omega)) (by positivity))
  have t : ((1 : ℤ) + 1 ^ 2) ^ nl ≤ 2 ^ 3 := by
    rw [show (1 : ℤ) + 1 ^ 2 = 2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hnl
  refine (mul_le_mul s' t (by positivity) (by positivity)).trans ?_
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-! #### The double of line 52 -/

private lemma fact_bounds : ∀ a ∈ [4, 6], ∀ k < 45,
    (k + a).factorial * (k + a).factorial ≤ k.factorial * (k + 2 * a).factorial ∧
      k.factorial * (k + 2 * a).factorial ≤ 2 ^ 36 * ((k + a).factorial * (k + a).factorial) := by
  decide

lemma bubble_norm_range {nl k : ℕ} (hnl : nl = 2 ∨ nl = 3) (hk : k ≤ 44) :
    1 / 2 ^ 34 ≤ bubble_norm nl k ∧ bubble_norm nl k ≤ 2 ^ 14 := by
  have a : 2 * nl ∈ [4, 6] := by rcases hnl with rfl | rfl <;> simp
  obtain ⟨f1, f2⟩ := fact_bounds (2 * nl) a k (by omega)
  have g1 : ((k + 2 * nl).factorial : ℝ) * (k + 2 * nl).factorial
      ≤ k.factorial * (k + 2 * (2 * nl)).factorial := by exact_mod_cast f1
  have g2 : (k.factorial : ℝ) * (k + 2 * (2 * nl)).factorial
      ≤ 2 ^ 36 * ((k + 2 * nl).factorial * (k + 2 * nl).factorial) := by exact_mod_cast f2
  set A := ((k + 2 * nl).factorial : ℝ) * (k + 2 * nl).factorial with hA
  set B := (k.factorial : ℝ) * (k + 2 * (2 * nl)).factorial with hB
  have A0 : 0 < A := by positivity
  have B0 : 0 < B := by positivity
  set w := (2 * (k : ℝ) + 2 * (2 * nl) + 1) with hw
  have w1 : 1 ≤ w := by
    rw [hw]; have := Nat.cast_nonneg (α := ℝ) k; have := Nat.cast_nonneg (α := ℝ) nl; linarith
  have w2 : w ≤ 2 ^ 7 := by
    have kr : (k : ℝ) ≤ 44 := by exact_mod_cast hk
    have nr : (nl : ℝ) ≤ 3 := by exact_mod_cast (show nl ≤ 3 by omega)
    rw [hw]; norm_num; linarith
  have e : bubble_norm nl k = 2 ^ (2 * (2 * nl) + 1) * A / (w * B) := by
    unfold bubble_norm
    rw [hA, hB, hw]; ring
  have p1 : (2 : ℝ) ^ 9 ≤ 2 ^ (2 * (2 * nl) + 1) := pow_le_pow_right₀ one_le_two (by omega)
  have p2 : (2 : ℝ) ^ (2 * (2 * nl) + 1) ≤ 2 ^ 13 := pow_le_pow_right₀ one_le_two (by omega)
  have den : 0 < w * B := mul_pos (by linarith) B0
  rw [e]
  constructor
  · rw [div_le_div_iff₀ (by positivity) den, one_mul]
    have h1 : w * B ≤ 2 ^ 7 * (2 ^ 36 * A) := mul_le_mul w2 g2 B0.le (by positivity)
    have h2 : 2 ^ 9 * A ≤ 2 ^ (2 * (2 * nl) + 1) * A := mul_le_mul_of_nonneg_right p1 A0.le
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 ^ 34 by positivity)
    refine h1.trans (le_trans (le_of_eq ?_) h3)
    ring
  · rw [div_le_iff₀ den]
    have h1 : 2 ^ (2 * (2 * nl) + 1) * A ≤ 2 ^ 13 * B := mul_le_mul p2 g1 A0.le (by positivity)
    have h2 : B ≤ w * B := le_mul_of_one_le_left B0.le w1
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ 14 by positivity)
    refine h1.trans (le_trans (mul_le_mul_of_nonneg_right ?_ B0.le) h3)
    norm_num

lemma bubble_double (M : ArithModel) {nl k : ℕ} (hnl : nl = 2 ∨ nl = 3) (hk : k ≤ 44) {f : Float64Val}
    (hf : f ∈ float_mid M (1 / Real.sqrt (bubble_norm nl k))) : 1 / 2 ^ 8 ≤ f.val ∧ f.val ≤ 2 ^ 18 := by
  obtain ⟨lo, hi⟩ := bubble_norm_range hnl hk
  have h0 : 0 < bubble_norm nl k := lt_of_lt_of_le (by positivity) lo
  have s0 : 0 < Real.sqrt (bubble_norm nl k) := Real.sqrt_pos.2 h0
  have s1 : Real.sqrt (bubble_norm nl k) ≤ 2 ^ 7 := by
    rw [Real.sqrt_le_left (by positivity), ← pow_mul]; exact hi
  have s2 : 1 / 2 ^ 17 ≤ Real.sqrt (bubble_norm nl k) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, one_pow, ← pow_mul]; exact lo
  set y := 1 / Real.sqrt (bubble_norm nl k) with hy
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : 1 / 2 ^ 7 ≤ y := one_div_le_one_div_of_le s0 s1
  have y2 : y ≤ 2 ^ 17 := by
    have := one_div_le_one_div_of_le (by positivity) s2
    rwa [one_div_one_div] at this
  have t1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |y| := by
    rw [abs_of_pos y0]
    refine le_trans ?_ y1
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -7)) ?_
    norm_num
  have t2 : |y| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    rw [abs_of_pos y0]
    refine y2.trans (le_trans ?_ (zpow_le_zpow_right₀ one_le_two (by norm_num : (17 : ℤ) ≤ 1000)))
    norm_num
  obtain ⟨_, e⟩ := (float_mid_rel M hf).2 t1 t2
  rw [abs_of_pos y0] at e
  have e2 : 101 / 100 * u * y ≤ 1 / 2 * y := by
    refine mul_le_mul_of_nonneg_right ?_ y0.le
    have : u ≤ 1 / 10 ^ 15 := u_le
    linarith
  have a := abs_le.1 (e.trans e2)
  constructor
  · have : (1 : ℝ) / 2 ^ 8 = 1 / 2 * (1 / 2 ^ 7) := by norm_num
    rw [this]; linarith [a.1]
  · have : (2 : ℝ) ^ 18 = 2 * 2 ^ 17 := by norm_num
    rw [this]; linarith [a.2]

/-! #### The vertex functions -/

/-- `vertex_rows` in whole numbers. -/
def vertex_rows_int (nl : ℕ) : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℤ := fun r j =>
  (Nat.descFactorial j.val (r.val % nl) : ℤ) * (if r.val < nl then -1 else 1) ^ (j.val - r.val % nl)

lemma vertex_rows_cast (nl : ℕ) : vertex_rows nl = (vertex_rows_int nl).map (Int.castRingHom ℝ) := by
  ext r j
  simp only [vertex_rows, vertex_rows_int, Matrix.map_apply, map_mul, map_natCast, map_pow]
  split_ifs <;> simp

/-- For the two numbers of the program the inverse of line 39 has entries in sixteenths, at most 1. -/
lemma vertex_inverse_range {nl : ℕ} (hnl : nl = 2 ∨ nl = 3) {W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ}
    (hW : vertex_rows nl * W = 1) (r col : Fin (2 * nl)) : (∃ z : ℤ, 16 * W r col = z) ∧ |W r col| ≤ 1 := by
  obtain ⟨Z, inv, le⟩ : ∃ Z : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℤ,
      vertex_rows_int nl * Z = (16 : ℤ) • 1 ∧ ∀ r col, -16 ≤ Z r col ∧ Z r col ≤ 16 := by
    rcases hnl with rfl | rfl
    · exact ⟨!![8, 4, 8, -4; -12, -4, 12, -4; 0, -4, 0, 4; 4, 4, -4, 4], by decide,
        fun r col => by fin_cases r <;> fin_cases col <;> exact ⟨by decide, by decide⟩⟩
    · exact ⟨!![8, 5, 1, 8, -5, 1; -15, -7, -1, 15, -7, 1; 0, -6, -2, 0, 6, -2; 10, 10, 2, -10, 10, -2;
        0, 1, 1, 0, -1, 1; -3, -3, -1, 3, -3, 1], by decide,
        fun r col => by fin_cases r <;> fin_cases col <;> exact ⟨by decide, by decide⟩⟩
  set W0 : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ := (1 / 16 : ℝ) • Z.map (Int.castRingHom ℝ) with hW0
  have h0 : vertex_rows nl * W0 = 1 := by
    rw [hW0, Matrix.mul_smul, vertex_rows_cast, ← Matrix.map_mul, inv]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  have e : W = W0 := by
    have l : W0 * vertex_rows nl = 1 := mul_eq_one_comm.1 h0
    calc W = W0 * vertex_rows nl * W := by rw [l, Matrix.one_mul]
      _ = W0 := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have v : W r col = (Z r col : ℝ) / 16 := by
    rw [e, hW0, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    simp only [eq_intCast]
    ring
  refine ⟨⟨Z r col, by rw [v]; ring⟩, ?_⟩
  have a : (-16 : ℝ) ≤ Z r col := by exact_mod_cast (le r col).1
  have b : (Z r col : ℝ) ≤ 16 := by exact_mod_cast (le r col).2
  rw [v, abs_le]
  constructor <;> linarith

lemma vertex_coeff_range {nl : ℕ} (hnl : nl = 2 ∨ nl = 3) {W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ}
    (hW : vertex_rows nl * W = 1) (col : Fin (2 * nl)) (m : ℕ) :
    (∃ z : ℤ, 16 * (vertex W col).coeff m = z) ∧ |(vertex W col).coeff m| ≤ 1 := by
  have c : (vertex W col).coeff m = if h : m < 2 * nl then W ⟨m, h⟩ col else 0 := by
    unfold vertex
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨m, h⟩]
      · rw [if_pos rfl]
      · intro j _ hj
        exact if_neg fun e => hj (Fin.ext e.symm)
      · exact fun h => absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun j _ => if_neg fun e => h ?_
      rw [e]; exact j.isLt
  rw [c]
  split_ifs with h
  · exact vertex_inverse_range hnl hW _ _
  · exact ⟨⟨0, by rw [mul_zero, Int.cast_zero]⟩, by rw [abs_zero]; exact zero_le_one⟩

/-! #### The range -/

/-- An exact coefficient that is not 0 lies between `2^-1000` and `2^1000`. -/
lemma table_range (M : ArithModel) {nl p : ℕ} (hnl : nl = 2 ∨ nl = 3) (order : nl + 1 ≤ p) (p_le : p + 1 ≤ 48)
    {W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ} (hW : vertex_rows nl * W = 1) {c : ℕ → Float64Val}
    (hc : ∀ k, c k ∈ float_mid M (1 / Real.sqrt (bubble_norm nl k))) {j : ℕ} (hj : j < p + nl - 1)
    {t : ℕ → ℝ} (ht : basis nl p W (fun k => (c k).val) j = ∑ i ∈ Finset.range (p + nl - 1), C (t i) * legP i)
    {i : ℕ} (hi : i < p + nl - 1) (ne : t i ≠ 0) :
    (2 : ℝ) ^ (-1000 : ℤ) ≤ |t i| ∧ |t i| ≤ 2 ^ (1000 : ℤ) := by
  set N := p + nl - 1 with hN
  have nl3 : nl ≤ 3 := by omega
  have nl1 : 1 ≤ nl := by omega
  have N49 : N ≤ 49 := by omega
  set f := basis nl p W (fun k => (c k).val) j with hf
  have deg : f.natDegree < N := basis_natDegree order _ _ hj nl1
  have coeff := legP_coeffs deg ht i hi
  have big : ∀ x : ℝ, |x| ≤ 2 ^ 500 → |x| ≤ 2 ^ (1000 : ℤ) := fun x h =>
    h.trans (le_trans (pow_le_pow_right₀ one_le_two (by norm_num : 500 ≤ 1000)) (le_of_eq (zpow_natCast _ _).symm))
  have small : ∀ x : ℝ, (2 : ℝ) ^ (-1000 : ℤ) * 1 ≤ x → (2 : ℝ) ^ (-1000 : ℤ) ≤ x := fun x h => by
    rwa [mul_one] at h
  have sumle : ∀ B : ℝ, 0 ≤ B → (∀ m, |f.coeff m| ≤ B) → |t i| ≤ 49 * B := by
    intro B B0 h
    rw [coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have one : ∀ m ∈ Finset.range N, |f.coeff m * mono m i| ≤ B := fun m _ => by
      rw [abs_mul, abs_of_nonneg (mono_nonneg m i)]
      exact (mul_le_mul (h m) (mono_le_one m i) (mono_nonneg m i) B0).trans_eq (mul_one B)
    refine (Finset.sum_le_card_nsmul _ _ _ one).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast N49) B0
  -- the vertex functions
  have vert : ∀ col : Fin (2 * nl), f = vertex W col →
      (2 : ℝ) ^ (-1000 : ℤ) ≤ |t i| ∧ |t i| ≤ 2 ^ (1000 : ℤ) := by
    intro col e
    have r := vertex_coeff_range hnl hW col
    rw [← e] at r
    refine ⟨?_, big _ ((sumle 1 zero_le_one fun m => (r m).2).trans (by
      rw [mul_one]
      exact le_trans (show (49 : ℝ) ≤ 2 ^ 6 by norm_num) (pow_le_pow_right₀ one_le_two (by norm_num))))⟩
    choose g hg using fun m => (r m).1
    have e16 : 16 * t i = ∑ m ∈ Finset.range N, (g m : ℝ) * mono m i := by
      rw [coeff, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [← hg m]; ring
    have z := sum_int (i := i) N49 g
    rw [← e16] at z
    have low := not_tiny_of_int (s := 16 * t i) mono_den_pos
      (mono_den_le.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))) z (mul_ne_zero (by norm_num) ne)
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 16 by norm_num)] at low
    have h1 : (2 : ℝ) ^ (-1000 : ℤ) * 16 ≤ 2 ^ (-600 : ℤ) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h2 := h1.trans low
    linarith
  -- the bubbles
  have bub : ∀ k, k ≤ 44 → f = bubble nl k (c k).val →
      (2 : ℝ) ^ (-1000 : ℤ) ≤ |t i| ∧ |t i| ≤ 2 ^ (1000 : ℤ) := by
    intro k hk e
    obtain ⟨c1, c2⟩ := bubble_double M hnl hk (hc k)
    set d := (c k).val with hd
    have d0 : 0 < d := lt_of_lt_of_le (by positivity) c1
    have q0 : 0 < d / 2 ^ k := div_pos d0 (by positivity)
    have fc : ∀ m, f.coeff m = d / 2 ^ k * ((bubble_int nl k).coeff m : ℝ) := by
      intro m
      rw [e, bubble_eq, coeff_C_mul, coeff_map]
      rfl
    have B : ∀ m, |f.coeff m| ≤ 2 ^ 18 * 2 ^ 200 := by
      intro m
      rw [fc, abs_mul, abs_of_pos q0]
      refine mul_le_mul ((div_le_self d0.le (one_le_pow₀ one_le_two)).trans c2) ?_ (abs_nonneg _) (by positivity)
      exact_mod_cast bubble_int_le nl3 hk m
    refine ⟨?_, big _ ((sumle _ (by positivity) B).trans (le_trans
      (mul_le_mul_of_nonneg_right (show (49 : ℝ) ≤ 2 ^ 6 by norm_num) (by positivity)) (by
        rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by norm_num))))⟩
    set S := ∑ m ∈ Finset.range N, ((bubble_int nl k).coeff m : ℝ) * mono m i with hS
    have tS : t i = d / 2 ^ k * S := by
      rw [coeff, hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [fc]; ring
    have S0 : S ≠ 0 := fun h => ne (by rw [tS, h, mul_zero])
    have low := not_tiny_of_int (s := S) mono_den_pos
      (mono_den_le.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))) (sum_int (i := i) N49 _) S0
    rw [tS, abs_mul, abs_of_pos q0]
    have q1 : (2 : ℝ) ^ (-52 : ℤ) ≤ d / 2 ^ k := by
      have h1 : (1 : ℝ) / 2 ^ 8 / 2 ^ 44 ≤ d / 2 ^ k :=
        div_le_div₀ d0.le c1 (by positivity) (pow_le_pow_right₀ one_le_two hk)
      refine le_trans (le_of_eq ?_) h1
      rw [zpow_neg, zpow_ofNat, div_div, ← pow_add, inv_eq_one_div]
    have h2 := mul_le_mul q1 low (zpow_nonneg zero_le_two _) q0.le
    rw [← zpow_add₀ two_ne_zero] at h2
    exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) h2
  -- which function
  have e := hf
  unfold basis at e
  split_ifs at e with h1 h2 h3
  · exact vert _ e
  · exact bub (j - nl) (by omega) e
  · exact vert _ e
  · rw [e, natDegree_zero] at deg
    have z := coeff
    rw [e] at z
    simp only [coeff_zero, zero_mul, Finset.sum_const_zero] at z
    exact absurd z ne

/-- `hermite_legendre_table`, lines 58-76: the statement of the page, with its assumptions (`nl` is 2 or 3,
`nl + 1 ≤ p`, `p + 1 ≤ 48`). The functions `β_j` are: for `j < nl` and for `j ≥ p - 1` the vertex functions, whose
derivatives at `-1` and `1` are given by the columns of the unit matrix; between them the bubbles
`c_κ (1 - x^2)^nl Q_κ` with the double `c_κ` near `h_κ^(-1/2)`. `t i j` are their exact Legendre coefficients. -/
theorem hermite_legendre_table.contract (M : ArithModel) {nl p : ℕ} (nl_two_or_three : nl = 2 ∨ nl = 3)
    (order : nl + 1 ≤ p) (p_le : p + 1 ≤ 48)
    {T : Fin (p + nl - 1) → Fin (p + nl - 1) → Float64Val} (call : T ∈ hermite_legendre_table M nl p) :
    ∃ (W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ) (c : ℕ → Float64Val),
      (∀ col r : Fin (2 * nl), ((derivative^[r.val % nl]) (vertex W col)).eval (if r.val < nl then -1 else 1) =
        (1 : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ) r col) ∧
      (∀ k, c k ∈ float_mid M (1 / Real.sqrt (bubble_norm nl k))) ∧ (∀ k < p - nl - 1, (c k).IsFin) ∧
      ∃ t : Fin (p + nl - 1) → Fin (p + nl - 1) → ℝ,
        (∀ j, basis nl p W (fun k => (c k).val) j.val = ∑ i, C (t i j) * legP i.val) ∧
        ∀ i j, (t i j = 0 → T i j = float64Zero) ∧
          (T i j).IsFin ∧ |(T i j).val - t i j| ≤ 101 / 100 * u * |t i j| := by
  have nl1 : 1 ≤ nl := by omega
  obtain ⟨W, c, hv, hc, cfin, t, hb, ht⟩ := hermite_legendre_table.contract_of_range M order nl1 call
  have hW : vertex_rows nl * W = 1 := by
    ext r col
    rw [← hv col r]
    unfold vertex
    rw [Matrix.mul_apply, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C, eval_mul,
      eval_natCast, eval_pow, eval_X, vertex_rows]
    ring
  refine ⟨W, c, hv, hc, cfin, t, hb, fun i j => ⟨(ht i j).1, ?_⟩⟩
  by_cases z : t i j = 0
  · have e := (ht i j).1 z
    rw [e, z]
    refine ⟨isFin_float64Zero, ?_⟩
    rw [show float64Zero.val = 0 from rfl, sub_zero, abs_zero, mul_zero]
  set t' : ℕ → ℝ := fun n => if h : n < p + nl - 1 then t ⟨n, h⟩ j else 0 with ht'
  have at' : ∀ n : Fin (p + nl - 1), t' n.val = t n j := fun n => by
    simp only [ht', dif_pos n.isLt, Fin.eta]
  have exp : basis nl p W (fun k => (c k).val) j.val = ∑ n ∈ Finset.range (p + nl - 1), C (t' n) * legP n := by
    rw [hb j, ← Fin.sum_univ_eq_sum_range fun n => C (t' n) * legP n]
    exact Finset.sum_congr rfl fun n _ => by rw [at']
  have r := table_range M nl_two_or_three order p_le hW hc j.isLt exp (i := i.val) i.isLt (by rw [at']; exact z)
  rw [at'] at r
  exact (ht i j).2 r.1 r.2

end holds.fields

#print axioms holds.fields.hermite_legendre_table.contract
#print axioms holds.fields.hermite_legendre_table.contract_of_range
#print axioms holds.fields.hermite_legendre_table.exists_result
#print axioms holds.fields._legendre_values.contract
#print axioms holds.fields._legendre_values.finite
