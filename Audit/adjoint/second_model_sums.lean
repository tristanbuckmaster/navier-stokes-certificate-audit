import Audit.arith.fma_products
import Audit.Common.Float

/-!
# Products and sums of numbers `≥ 0`, for `second_model_distance`

The product `@` on the card is the bound (P) of the page `arith/fma_products.md`, in Lean
`arith.fma_products.BoundP`, which is proved there for the program's own product.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.second_model

/-- One entry of a matrix product `@` of real arrays on the card: the row `x` times the column `y`. -/
def cardDot {K : ℕ} (x y : Fin K → Float64Val) : Prog Float64Val :=
  Prog.any (arith.fma_products.BoundP false 0 (fun q => (x q, float64Zero)) (fun q => (y q, float64Zero)))

/-- A product of zeros is zero. -/
lemma cardDot_zero {K : ℕ} : float64Zero ∈ cardDot (K := K) (fun _ => float64Zero) fun _ => float64Zero := by
  have z : ∀ n : ℕ, (n : ℝ) * u < 1 → 0 ≤ arith.fma_products.gamma n := fun n h => by
    unfold arith.fma_products.gamma
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) u_nonneg) (by linarith)
  have e : arith.fma_products.exact_sum false 0 (K := K) (fun _ => (float64Zero, float64Zero))
      (fun _ => (float64Zero, float64Zero)) = 0 := by
    rw [arith.fma_products.exact_sum_real]; simp [val_float64Zero]
  have s : arith.fma_products.size_sum false 0 (K := K) (fun _ => (float64Zero, float64Zero))
      (fun _ => (float64Zero, float64Zero)) = 0 := by
    simp [arith.fma_products.size_sum, arith.kernels.fma_product.width, arith.kernels.fma_product.term,
      arith.kernels.fma_product.factors, arith.kernels.fma_product.width, val_float64Zero]
  refine ⟨fun _ _ => ⟨⟨isFin_float64Zero, isFin_float64Zero⟩, isFin_float64Zero, isFin_float64Zero⟩, fun _ => ?_,
    fun _ _ => ?_, fun _ => nonNegOrInf_zero, fun _ => rfl⟩
  · rw [val_float64Zero, e, s, sub_zero, abs_zero, mul_zero, zero_add]
    exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) etaMin_nonneg
  · rw [val_float64Zero, e, s, sub_zero, abs_zero, mul_zero, zero_add]
    exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) etaMin_nonneg

private lemma productNonNeg {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b) :
    FmaLemmas.ProductNonNeg a b := by
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy => exact mul_nonneg (ha.2 trivial) (hb.2 trivial)
    | posInf =>
      have x0 : 0 ≤ x := ha.2 trivial
      show NonNegOrInf (if x = 0 then .nan else if 0 < x then .posInf else .negInf)
      split_ifs with h1 h2
      · exact ⟨by simp, fun h => h.elim⟩
      · exact ⟨by simp, fun h => h.elim⟩
      · exact absurd (lt_of_le_of_ne x0 (Ne.symm h1)) h2
    | negInf => exact absurd rfl hb.1
    | nan => exact (show NonNegOrInf Float64Val.nan from ⟨by simp, fun h => h.elim⟩)
  | posInf =>
    cases b with
    | finite y hy =>
      have y0 : 0 ≤ y := hb.2 trivial
      show NonNegOrInf (if y = 0 then .nan else if 0 < y then .posInf else .negInf)
      split_ifs with h1 h2
      · exact ⟨by simp, fun h => h.elim⟩
      · exact ⟨by simp, fun h => h.elim⟩
      · exact absurd (lt_of_le_of_ne y0 (Ne.symm h1)) h2
    | posInf => exact (show NonNegOrInf Float64Val.posInf from ⟨by simp, fun h => h.elim⟩)
    | negInf => exact absurd rfl hb.1
    | nan => exact (show NonNegOrInf Float64Val.nan from ⟨by simp, fun h => h.elim⟩)
  | negInf => exact absurd rfl ha.1
  | nan =>
    cases b <;> exact (show NonNegOrInf Float64Val.nan from ⟨by simp, fun h => h.elim⟩)

/-- The bound (P) for factors `≥ 0` and at most 2000 terms: the result is `≥ 0`; a finite result comes from finite
factors and loses at most the factor `1 - 3e-13` and `4000 η`. -/
lemma cardDot_low {K : ℕ} (hK : K ≤ 2000) {x y : Fin K → Float64Val} {w : Float64Val} (h : w ∈ cardDot x y)
    (hx : ∀ i, NonNegOrInf (x i)) (hy : ∀ i, NonNegOrInf (y i)) :
    NonNegOrInf w ∧ (w.IsFin → (∀ i, (x i).IsFin ∧ (y i).IsFin) ∧ 0 ≤ w.val ∧
      (1 - 3 / 10 ^ 13) * ∑ i, (x i).val * (y i).val ≤ w.val + 4000 * etaMin) := by
  have nn : NonNegOrInf w := h.sign fun q _ _ => productNonNeg (hx q) (hy q)
  refine ⟨nn, fun f => ?_⟩
  have fin := h.finite f
  have fx : ∀ i, (x i).IsFin ∧ (y i).IsFin := fun i => ⟨(fin i).1.1, (fin i).2.1⟩
  have w0 : 0 ≤ w.val := nn.2 f
  have p0 : ∀ i, 0 ≤ (x i).val * (y i).val := fun i => mul_nonneg ((hx i).2 (fx i).1) ((hy i).2 (fx i).2)
  refine ⟨fx, w0, ?_⟩
  have err := h.error f
  have e : arith.fma_products.exact_sum false 0 (fun q => (x q, float64Zero)) (fun q => (y q, float64Zero)) =
      ∑ i, (x i).val * (y i).val := by rw [arith.fma_products.exact_sum_real]
  have s : arith.fma_products.size_sum false 0 (fun q => (x q, float64Zero)) (fun q => (y q, float64Zero)) =
      ∑ i, (x i).val * (y i).val := by
    have t : ∀ i, |(x i).val * (y i).val| = (x i).val * (y i).val := fun i => abs_of_nonneg (p0 i)
    simp only [arith.fma_products.size_sum, arith.kernels.fma_product.width, arith.kernels.fma_product.term,
      arith.kernels.fma_product.factors, arith.kernels.fma_product.width, Bool.false_eq_true, if_false,
      Finset.sum_range_one, t]
  have wid : arith.kernels.fma_product.width false = 1 := rfl
  rw [e, s, wid, one_mul] at err
  have P0 : 0 ≤ ∑ i, (x i).val * (y i).val := Finset.sum_nonneg fun i _ => p0 i
  have g : arith.fma_products.gamma K ≤ 3 / 10 ^ 13 := by
    unfold arith.fma_products.gamma
    have a : (K : ℝ) * u ≤ 2000 * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hK) u_nonneg
    have b : 2000 * u ≤ 23 / 10 ^ 14 := by rw [u_eq]; norm_num
    rw [div_le_iff₀ (by linarith)]
    have c : (3 / 10 ^ 13 : ℝ) * (1 - 23 / 10 ^ 14) ≤ 3 / 10 ^ 13 * (1 - (K : ℝ) * u) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    have d : (23 : ℝ) / 10 ^ 14 ≤ 3 / 10 ^ 13 * (1 - 23 / 10 ^ 14) := by norm_num
    linarith
  have k : 2 * (K : ℝ) * etaMin ≤ 4000 * etaMin :=
    mul_le_mul_of_nonneg_right (by
      have : (K : ℝ) ≤ 2000 := by exact_mod_cast hK
      linarith) etaMin_nonneg
  have gP := mul_le_mul_of_nonneg_right g P0
  have := (abs_le.1 err).1
  linarith

/-- The sum over the cells and the double `s (1 + 1e-8) + 1e-290`: if `A c ≤ (1 + 8e-10) v c + 10^4 η` for at most
`2.4e6` cells, `s` is a sum of the `v c` and `t = s (1 + 1e-8) + 1e-290`, then `Σ A c ≤ t` and `t` is at least
`1e-290 / 2`. -/
lemma allowance (M : ArithModel) {N : ℕ} (hN : N ≤ 2400000) {v : Fin N → Float64Val} {s f e : Float64Val}
    (hs : s ∈ Assume.torch.sum M v) (hv : ∀ c, NonNegOrInf (v c))
    (fin : (M.add_rn (M.mul_rn s f) e).IsFin) {T : ℝ} (T0 : 0 < T) (tiny : etaMin ≤ T / 10 ^ 20)
    (hf : 1 + 9 / 10 ^ 9 ≤ f.val) (he : T * (9 / 10) ≤ e.val)
    (A : Fin N → ℝ) (hA : ∀ c, (v c).IsFin → A c ≤ (1 + 8 / 10 ^ 10) * (v c).val + 10000 * etaMin) :
    (∀ c, (v c).IsFin) ∧ ∑ c, A c ≤ (M.add_rn (M.mul_rn s f) e).val ∧ T / 2 ≤ (M.add_rn (M.mul_rn s f) e).val := by
  have u0 := u_nonneg
  have u1 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have e0 := etaMin_nonneg
  obtain ⟨fm, fe⟩ := add_rn_isFin_args M fin
  obtain ⟨fs, ff⟩ := mul_rn_isFin_args M fm
  obtain ⟨sn, low⟩ := Assume.torch.sum_lower M hs hv
  obtain ⟨fv, low⟩ := low fs
  have s0 : 0 ≤ s.val := sn.2 fs
  have f0 : 0 ≤ f.val := le_trans (by positivity) hf
  have e00 : 0 ≤ e.val := le_trans (by positivity) he
  have p0 : 0 ≤ s.val * f.val := mul_nonneg s0 f0
  have m := mul_rn_val M fm
  have mn : 0 ≤ (M.mul_rn s f).val := by rw [m]; exact rn_nonneg M p0
  have ml : (1 - u) * (s.val * f.val) - etaMin / 2 ≤ (M.mul_rn s f).val := by rw [m]; exact rn_ge M p0
  have al := one_sub_mul_le_add_rn M fin (add_nonneg mn e00)
  set t := M.add_rn (M.mul_rn s f) e with ht
  -- `t` against `s` and `T`
  have key : s.val * (1 + 7 / 10 ^ 9) + T * (8 / 10) ≤ t.val := by
    have a : (1 - u) * (s.val * (1 + 9 / 10 ^ 9)) - etaMin / 2 ≤ (M.mul_rn s f).val :=
      le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf s0) u1) _) ml
    have b := mul_le_mul_of_nonneg_left (add_le_add a he) u1
    have k1 : 1 + 7 / 10 ^ 9 ≤ (1 - u) * ((1 - u) * (1 + 9 / 10 ^ 9)) := by rw [u_eq]; norm_num
    have k2 : (85 / 100 : ℝ) ≤ (1 - u) * (9 / 10) := by rw [u_eq]; norm_num
    have c1 := mul_le_mul_of_nonneg_left k1 s0
    have c2 := mul_le_mul_of_nonneg_left k2 T0.le
    have d : (1 - u) * (etaMin / 2) ≤ etaMin := by
      have := mul_le_of_le_one_left (show 0 ≤ etaMin / 2 by linarith) (one_sub_u_le_one)
      linarith
    have ex : (1 - u) * ((1 - u) * (s.val * (1 + 9 / 10 ^ 9)) - etaMin / 2 + T * (9 / 10)) =
        s.val * ((1 - u) * ((1 - u) * (1 + 9 / 10 ^ 9))) - (1 - u) * (etaMin / 2) + T * ((1 - u) * (9 / 10)) := by
      ring
    linarith
  have s7 : 0 ≤ s.val * (7 / 10 ^ 9) := mul_nonneg s0 (by norm_num)
  have sp : s.val ≤ s.val * (1 + 7 / 10 ^ 9) := le_mul_of_one_le_right s0 (by norm_num)
  refine ⟨fv, ?_, by linarith⟩
  have V0 : 0 ≤ ∑ c, (v c).val := Finset.sum_nonneg fun c _ => (hv c).2 (fv c)
  have shrink : (1 - 3 / 10 ^ 10 : ℝ) ≤ (1 - u) ^ (N - 1) := by
    refine le_trans ?_ (bernoulli_one_sub_u _)
    have h : ((N - 1 : ℕ) : ℝ) ≤ 2400000 := by exact_mod_cast (le_trans (Nat.sub_le _ _) hN)
    have := mul_le_mul_of_nonneg_right h u0
    have : 2400000 * u ≤ 3 / 10 ^ 10 := by rw [u_eq]; norm_num
    linarith
  have V : (1 - 3 / 10 ^ 10) * ∑ c, (v c).val ≤ s.val := (mul_le_mul_of_nonneg_right shrink V0).trans low
  have a := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hA c (fv c)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at a
  have b : (1 + 8 / 10 ^ 10) * ∑ c, (v c).val ≤ s.val * (1 + 7 / 10 ^ 9) := by
    have k : (1 : ℝ) + 8 / 10 ^ 10 ≤ (1 + 7 / 10 ^ 9) * (1 - 3 / 10 ^ 10) := by norm_num
    have c1 := mul_le_mul_of_nonneg_right k V0
    have c2 := mul_le_mul_of_nonneg_left V (show (0 : ℝ) ≤ 1 + 7 / 10 ^ 9 by norm_num)
    have ex : (1 + 7 / 10 ^ 9) * (1 - 3 / 10 ^ 10) * ∑ c, (v c).val =
        (1 + 7 / 10 ^ 9) * ((1 - 3 / 10 ^ 10) * ∑ c, (v c).val) := by ring
    linarith
  have c : (N : ℝ) * (10000 * etaMin) ≤ T * (8 / 10) := by
    have h : (N : ℝ) ≤ 2400000 := by exact_mod_cast hN
    have a1 := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 10000 * etaMin by linarith)
    have a2 := mul_le_mul_of_nonneg_left tiny (show (0 : ℝ) ≤ 2400000 * 10000 by norm_num)
    have a3 : (2400000 * 10000 : ℝ) * (T / 10 ^ 20) ≤ T * (8 / 10) := by
      have k : (2400000 * 10000 / 10 ^ 20 : ℝ) ≤ 8 / 10 := by norm_num
      have := mul_le_mul_of_nonneg_left k T0.le
      have ex : (2400000 * 10000 : ℝ) * (T / 10 ^ 20) = T * (2400000 * 10000 / 10 ^ 20) := by ring
      linarith
    linarith
  linarith

end adjoint.second_model
