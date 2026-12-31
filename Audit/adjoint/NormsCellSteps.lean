import Audit.adjoint.NormsCell

/-!
# `l3_bound` of `adjoint/norms.py`: the rounded steps before the sum over the components

Helpers for `l3_bound.contract` (`NormsCellBound.lean`): the matrix product of complex numbers, the real one of `lift`,
and the charged number `rad + (4 W + 20) * 1.1 * U * |mid|`.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root)
open adjoint.norms_stage (UP)
open arith.fma_products
open FmaLemmas (ProductNonNeg)
open arith.kernels.fma_product (factors term)
open adjoint.norms.NC

namespace adjoint.norms

namespace NC

lemma root_add (N : ℕ) (a b : ℤ) : root N (a + b) = root N a * root N b := by
  unfold root
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- A complex product `Σ x_j y_j`, part by part with the bound (P), for factors `|x_j| ≤ 1 + 2u`. -/
lemma complex_error {W : ℕ} (hW : W ≤ 201) {x y : Fin W → ComplexF} {w : ComplexF}
    (h : ∀ part < 2, BoundP true part x y (part_of w part)) (hx : ∀ j, ‖(x j).val‖ ≤ 1 + 2 * u)
    (f1 : w.1.IsFin) (f2 : w.2.IsFin) :
    ‖w.val - ∑ j, (x j).val * (y j).val‖ ≤ (4 * W + 1) * u * (∑ j, ‖(y j).val‖) + 2000 * etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  set Y := ∑ j, ‖(y j).val‖ with hY
  have Y0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have WR : (W : ℝ) ≤ 201 := by exact_mod_cast hW
  have pair : ∀ a b c d : ℝ, |a * c| + |b * d| ≤ ‖(⟨a, b⟩ : ℂ)‖ * ‖(⟨c, d⟩ : ℂ)‖ := by
    intro a b c d
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq,
      ← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine Real.le_sqrt_of_sq_le ?_
    rw [abs_mul, abs_mul, ← sq_abs a, ← sq_abs b, ← sq_abs c, ← sq_abs d]
    nlinarith [sq_nonneg (|a| * |d| - |b| * |c|)]
  have size : ∀ part < 2, size_sum true part x y ≤ (1 + 2 * u) * Y := by
    intro part hp
    have one : ∀ j, (∑ s ∈ Finset.range (arith.kernels.fma_product.width true), |term true part s (x j) (y j)|)
        ≤ (1 + 2 * u) * ‖(y j).val‖ := by
      intro j
      have w2 : arith.kernels.fma_product.width true = 2 := rfl
      rw [w2, Finset.sum_range_succ, Finset.sum_range_one]
      have b : ‖(x j).val‖ * ‖(y j).val‖ ≤ (1 + 2 * u) * ‖(y j).val‖ :=
        mul_le_mul_of_nonneg_right (hx j) (norm_nonneg _)
      refine le_trans ?_ b
      interval_cases part
      · have a := pair (x j).1.val (x j).2.val (y j).1.val (y j).2.val
        simpa [term, factors, val_neg, ComplexF.val, neg_mul, abs_neg] using a
      · have a := pair (x j).1.val (x j).2.val (y j).2.val (y j).1.val
        have e : ‖(⟨(y j).2.val, (y j).1.val⟩ : ℂ)‖ = ‖(y j).val‖ := by
          simp only [ComplexF.val, Complex.norm_eq_sqrt_sq_add_sq, add_comm]
        rw [e] at a
        simpa [term, factors, ComplexF.val] using a
    refine (Finset.sum_le_sum fun j _ => one j).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
  set G := gamma (2 * W) with hG
  have W2 : ((2 * W : ℕ) : ℝ) * u ≤ 402 * u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * W ≤ 402 by omega)) u0
  have den : (1 : ℝ) - 1 / 10 ^ 13 ≤ 1 - ((2 * W : ℕ) : ℝ) * u := by
    have : (402 : ℝ) * u ≤ 1 / 10 ^ 13 := by rw [hu]; bnum
    linarith
  have den0 : 0 < 1 - ((2 * W : ℕ) : ℝ) * u := lt_of_lt_of_le (by bnum) den
  have G0 : 0 ≤ G := div_nonneg (mul_nonneg (Nat.cast_nonneg _) u0) den0.le
  have G1 : G ≤ 2 * W * u * (1 + 1 / 10 ^ 12) := by
    rw [hG]
    unfold gamma
    rw [div_le_iff₀ den0]
    have a : (1 : ℝ) ≤ (1 + 1 / 10 ^ 12) * (1 - 1 / 10 ^ 13) := by bnum
    have b := mul_le_mul_of_nonneg_left den (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 12 by bnum)
    have c : (0 : ℝ) ≤ 2 * W * u := by positivity
    have d := mul_le_mul_of_nonneg_left (a.trans b) c
    push_cast at d ⊢
    linarith
  have part : ∀ p < 2, |(part_of w p).val - exact_sum true p x y| ≤ G * ((1 + 2 * u) * Y) + 804 * etaMin := by
    intro p hp
    have fin : (part_of w p).IsFin := by
      interval_cases p
      exacts [f1, f2]
    have a := (h p hp).error fin
    have w2 : arith.kernels.fma_product.width true = 2 := rfl
    rw [w2] at a
    refine a.trans (add_le_add (mul_le_mul_of_nonneg_left (size p hp) G0) ?_)
    refine mul_le_mul_of_nonneg_right ?_ e0
    exact_mod_cast (show 2 * (2 * W) ≤ 804 by omega)
  have re : (∑ j, (x j).val * (y j).val).re = exact_sum true 0 x y := by
    rw [exact_sum_re, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [ComplexF.val, Complex.mul_re]
  have im : (∑ j, (x j).val * (y j).val).im = exact_sum true 1 x y := by
    rw [exact_sum_im, Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [ComplexF.val, Complex.mul_im]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, re, im]
  have a := part 0 (by bnum)
  have b := part 1 (by bnum)
  have e1 : (part_of w 0).val = w.val.re := rfl
  have e2 : (part_of w 1).val = w.val.im := rfl
  rw [e1] at a
  rw [e2] at b
  have c : 2 * (G * ((1 + 2 * u) * Y)) ≤ (4 * W + 1) * u * Y := by
    have d : 2 * (G * (1 + 2 * u)) ≤ (4 * W + 1) * u := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right G1 (show 0 ≤ 1 + 2 * u by linarith))
        zero_le_two).trans ?_
      have k : (1 + 1 / 10 ^ 12) * (1 + 2 * u) ≤ 1 + 2 / 10 ^ 12 := by rw [hu]; bnum
      have l := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ 4 * W * u by positivity)
      have m : (4 * W : ℝ) * (2 / 10 ^ 12) ≤ 1 := by linarith
      have o := mul_le_mul_of_nonneg_right m u0
      linarith
    have := mul_le_mul_of_nonneg_right d Y0
    linarith
  linarith

lemma product_nonneg {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b) : ProductNonNeg a b := by
  rcases a with ⟨x, hx⟩ | _ | _ | _ <;> rcases b with ⟨y, hy⟩ | _ | _ | _ <;>
    first
    | exact absurd rfl ha.1
    | exact absurd rfl hb.1
    | exact mul_nonneg (ha.2 trivial) (hb.2 trivial)
    | (change NonNegOrInf (ieeeMul _ _ _)
       simp only [ieeeMul]
       split_ifs with h0 h1
       · simp [NonNegOrInf, Float64Val.IsFin]
       · simp [NonNegOrInf, Float64Val.IsFin]
       · first
         | exact absurd (lt_of_le_of_ne (ha.2 trivial) (Ne.symm h0)) h1
         | exact absurd (lt_of_le_of_ne (hb.2 trivial) (Ne.symm h0)) h1)
    | (change NonNegOrInf (ieeeMul _ _ _); simp [NonNegOrInf, ieeeMul, Float64Val.IsFin])

/-- A real product of numbers that are not negative, from below. -/
lemma real_low {K : ℕ} (hK : K ≤ 2000) {a m : Fin K → Float64Val} {w : Float64Val}
    (h : BoundP false 0 (fun q => (a q, float64Zero)) (fun q => (m q, float64Zero)) w)
    (ha : ∀ q, NonNegOrInf (a q)) (hm : ∀ q, NonNegOrInf (m q)) :
    NonNegOrInf w ∧ (w.IsFin → (∀ q, (a q).IsFin ∧ (m q).IsFin) ∧
      (1 - 1 / 10 ^ 12) * (∑ q, (a q).val * (m q).val) - 4000 * etaMin ≤ w.val) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have nn : NonNegOrInf w := by
    refine h.sign fun q s hs => ?_
    have one : arith.kernels.fma_product.width false = 1 := rfl
    rw [one] at hs
    interval_cases s
    exact product_nonneg (ha q) (hm q)
  refine ⟨nn, fun f => ?_⟩
  have fin : ∀ q, (a q).IsFin ∧ (m q).IsFin := fun q => ⟨(h.finite f q).1.1, (h.finite f q).2.1⟩
  refine ⟨fin, ?_⟩
  have t0 : ∀ q, 0 ≤ (a q).val * (m q).val := fun q => mul_nonneg ((ha q).2 (fin q).1) ((hm q).2 (fin q).2)
  have S0 : 0 ≤ ∑ q, (a q).val * (m q).val := Finset.sum_nonneg fun q _ => t0 q
  have ex : exact_sum false 0 (fun q => (a q, float64Zero)) (fun q => (m q, float64Zero)) =
      ∑ q, (a q).val * (m q).val := exact_sum_real _ _
  have sz : size_sum false 0 (fun q => (a q, float64Zero)) (fun q => (m q, float64Zero)) =
      ∑ q, (a q).val * (m q).val := by
    refine Finset.sum_congr rfl fun q _ => ?_
    have one : arith.kernels.fma_product.width false = 1 := rfl
    rw [one, Finset.sum_range_one]
    exact abs_of_nonneg (t0 q)
  have one : arith.kernels.fma_product.width false * K = K := Nat.one_mul K
  have b := h.error f
  rw [ex, sz, one] at b
  have KR : (K : ℝ) ≤ 2000 := by exact_mod_cast hK
  have Ku : (K : ℝ) * u ≤ 2000 * u := mul_le_mul_of_nonneg_right KR u0
  have den : (1 : ℝ) / 2 ≤ 1 - K * u := by
    have : (2000 : ℝ) * u ≤ 1 / 2 := by rw [hu]; bnum
    linarith
  have G1 : gamma K ≤ 1 / 10 ^ 12 := by
    unfold gamma
    rw [div_le_iff₀ (lt_of_lt_of_le (by bnum) den)]
    have a : (2000 : ℝ) * u ≤ 1 / 10 ^ 12 * (1 / 2) := by rw [hu]; bnum
    have c := mul_le_mul_of_nonneg_left den (show (0 : ℝ) ≤ 1 / 10 ^ 12 by bnum)
    linarith
  have c := mul_le_mul_of_nonneg_right G1 S0
  have d : 2 * (K : ℝ) * etaMin ≤ 4000 * etaMin := mul_le_mul_of_nonneg_right (by linarith) e0
  have l := (abs_le.1 b).1
  linarith

/-- The charged number of one key: `rad + c |m|` with the computed modulus `μ` of `mid`. -/
lemma charged (M : ArithModel) {W : ℕ} (hW : W ≤ 201) {z : ComplexF} {r μ : Float64Val}
    (hμ : μ ∈ torch_modulus z) (hr : NonNegOrInf r) :
    NonNegOrInf (M.add_rn r (M.mul_rn (charge M W) μ)) ∧
    ((M.add_rn r (M.mul_rn (charge M W) μ)).IsFin → r.IsFin ∧ z.IsFin ∧
      (1 - u) * (r.val + (4 * W + 4) * u * ‖z.val‖) - 5 * etaMin ≤ (M.add_rn r (M.mul_rn (charge M W) μ)).val) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have big : ∀ c : ℝ, 0 ≤ c → c ≤ 1000 → c ≤ (2 : ℝ) ^ (400 : ℤ) := fun c _ c1 => by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by bnum) (show (10 : ℤ) ≤ 400 by bnum)
    exact c1.trans (le_trans (by bnum) this)
  have WR : (W : ℝ) ≤ 201 := by exact_mod_cast hW
  have W0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have e1 := lit_nat M (n := 4 * W + 20) (by omega)
  obtain ⟨f11, v11⟩ := lit_small M (x := 11 / 10) (by bnum) (big _ (by bnum) (by bnum))
  have small1 : u ≤ 1 := by rw [hu]; bnum
  obtain ⟨fu, vu⟩ := lit_small M u0 (big _ u0 (small1.trans (by bnum)))
  have vu' : M.rn u = u := by
    rw [u_eq]; exact rn_of_unbounded M (isFloat64Unbounded_zpow (by bnum))
  rw [vu'] at vu
  have l11 : (1 - u) * (11 / 10) ≤ M.rn (11 / 10) := by
    refine rn_ge_of_normal M (le_trans ?_ (show (1 : ℝ) ≤ 11 / 10 by bnum))
    exact zpow_le_one_of_nonpos₀ one_le_two (by bnum)
  have u1 := one_sub_u_nonneg
  have h11 : M.rn (11 / 10) ≤ 2 := by
    have a := rn_le M (x := 11 / 10) (by bnum)
    have : u * (11 / 10) + etaMin / 2 ≤ 1 / 2 := by
      have b := eta_small
      have c : (1 : ℝ) / 10 ^ 323 ≤ 1 / 10 := by bnum
      have d : u * (11 / 10) ≤ 1 / 4 := by rw [hu]; bnum
      linarith
    linarith
  have n11 : 0 ≤ M.rn (11 / 10) := rn_nonneg M (by bnum)
  have nn1 : NonNegOrInf (lit M ((4 * W + 20 : ℕ) : ℝ)) :=
    nonNegOrInf_of_fin e1.1 (by rw [e1.2]; exact Nat.cast_nonneg _)
  have nn2 : NonNegOrInf (lit M (11 / 10)) := nonNegOrInf_of_fin f11 (by rw [v11]; exact n11)
  have nn3 : NonNegOrInf (lit M u) := nonNegOrInf_of_fin fu (by rw [vu]; exact u0)
  have nc : NonNegOrInf (charge M W) := nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M nn1 nn2) nn3
  have nm : NonNegOrInf (M.mul_rn (charge M W) μ) := nonNegOrInf_mul_rn M nc hμ.1
  refine ⟨nonNegOrInf_add_rn M hr nm, fun f => ?_⟩
  obtain ⟨fr, fm, r0, m0, low⟩ := add_low M f hr nm
  obtain ⟨fc, fμ⟩ := mul_rn_isFin_args M fm
  obtain ⟨fc1, -⟩ := mul_rn_isFin_args M fc
  obtain ⟨zf, -, mbig, msmall⟩ := hμ.2 fμ
  refine ⟨fr, zf, ?_⟩
  set L := ‖z.val‖ with hL
  have L0 : 0 ≤ L := norm_nonneg _
  have μ0 : 0 ≤ μ.val := hμ.1.2 fμ
  have μlow : (1 - 5 * u) * L - 3 * etaMin ≤ μ.val := by
    rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) L with a | a
    · have := (abs_le.1 (mbig a)).1
      linarith
    · have b := (abs_le.1 (msmall a)).1
      have : 0 ≤ 5 * u * L := by positivity
      linarith
  -- the constant
  have c1low : (1 - u) * (((4 * W + 20 : ℕ) : ℝ) * ((1 - u) * (11 / 10))) - etaMin / 2 ≤
      (M.mul_rn (lit M ((4 * W + 20 : ℕ) : ℝ)) (lit M (11 / 10))).val :=
    mul_low M fc1 (Nat.cast_nonneg _) (mul_nonneg u1 (by bnum)) e1.2.ge (v11 ▸ l11)
  have c1half : (4 * W + 20 : ℝ) * (109 / 100) ≤
      (M.mul_rn (lit M ((4 * W + 20 : ℕ) : ℝ)) (lit M (11 / 10))).val := by
    refine le_trans ?_ c1low
    push_cast
    have k : (109 / 100 : ℝ) + 1 / 1000 ≤ (1 - u) * ((1 - u) * (11 / 10)) := by rw [hu]; bnum
    have l := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ 4 * W + 20 by linarith)
    have s : etaMin / 2 ≤ (4 * W + 20 : ℝ) * (1 / 1000) := by
      have a := eta_small
      have b : (1 : ℝ) / 10 ^ 323 ≤ 1 / 100 := by bnum
      linarith
    linarith
  have clow : (4 * W + 20 : ℝ) * (108 / 100) * u ≤ (charge M W).val := by
    have a := mul_low M fc (x := (4 * W + 20 : ℝ) * (109 / 100)) (y := u) (by positivity) u0 c1half vu.ge
    refine le_trans ?_ a
    have k : (108 / 100 : ℝ) + 1 / 1000 ≤ (1 - u) * (109 / 100) := by rw [hu]; bnum
    have l := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ (4 * W + 20) * u by positivity)
    have s : etaMin / 2 ≤ (4 * W + 20 : ℝ) * u * (1 / 1000) := by
      have a := eta_small
      have b : (1 : ℝ) / 10 ^ 323 ≤ 20 * u * (1 / 1000) := by rw [hu]; bnum
      have c : 20 * u * (1 / 1000) ≤ (4 * W + 20 : ℝ) * u * (1 / 1000) := by
        have : 20 * u ≤ (4 * W + 20 : ℝ) * u := mul_le_mul_of_nonneg_right (by linarith) u0
        linarith
      linarith
    linarith
  have c1 : (charge M W).val ≤ 1 := by
    have v : (charge M W).val = M.rn ((M.mul_rn (lit M ((4 * W + 20 : ℕ) : ℝ)) (lit M (11 / 10))).val * u) := by
      unfold charge
      rw [mul_rn_val M fc, vu]
    have v1 : (M.mul_rn (lit M ((4 * W + 20 : ℕ) : ℝ)) (lit M (11 / 10))).val ≤ 2000 := by
      rw [mul_rn_val M fc1, e1.2, v11]
      have h2000 : IsFloat64Unbounded (2000 : ℝ) := by
        refine ⟨125, 4, by bnum, by bnum, by bnum⟩
      have le : ((4 * W + 20 : ℕ) : ℝ) * M.rn (11 / 10) ≤ 2000 := by
        have a : ((4 * W + 20 : ℕ) : ℝ) ≤ 824 := by exact_mod_cast (show 4 * W + 20 ≤ 824 by omega)
        exact (mul_le_mul a h11 n11 (by bnum)).trans (by bnum)
      have := rn_mono M le
      rwa [rn_of_unbounded M h2000] at this
    have one : IsFloat64Unbounded (1 : ℝ) := isFloat64Unbounded_one
    have le : (M.mul_rn (lit M ((4 * W + 20 : ℕ) : ℝ)) (lit M (11 / 10))).val * u ≤ 1 :=
      (mul_le_mul_of_nonneg_right v1 u0).trans (by rw [hu]; bnum)
    have := rn_mono M le
    rw [rn_one] at this
    rw [v]
    exact this
  -- the product with the modulus
  have c0 : 0 ≤ (charge M W).val := le_trans (by positivity) clow
  have plow : (1 - u) * ((charge M W).val * μ.val) - etaMin / 2 ≤ (M.mul_rn (charge M W) μ).val :=
    mul_low M fm c0 μ0 le_rfl le_rfl
  have p2 : (4 * W + 4) * u * L - 4 * etaMin ≤ (1 - u) * ((charge M W).val * μ.val) := by
    have a : (charge M W).val * ((1 - 5 * u) * L - 3 * etaMin) ≤ (charge M W).val * μ.val :=
      mul_le_mul_of_nonneg_left μlow c0
    have b : (4 * W + 20 : ℝ) * (108 / 100) * u * ((1 - 5 * u) * L) ≤
        (charge M W).val * ((1 - 5 * u) * L) :=
      mul_le_mul_of_nonneg_right clow (mul_nonneg (by rw [hu]; bnum) L0)
    have d : (charge M W).val * (3 * etaMin) ≤ 1 * (3 * etaMin) :=
      mul_le_mul_of_nonneg_right c1 (by linarith)
    have k : (4 * W + 4 : ℝ) ≤ (1 - u) * ((4 * W + 20) * (108 / 100) * (1 - 5 * u)) := by
      have k1 : (101 / 100 : ℝ)⁻¹ ≤ (1 - u) * (1 - 5 * u) := by rw [hu]; bnum
      have l := mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ (4 * W + 20) * (108 / 100) by positivity)
      have m : (4 * W + 4 : ℝ) ≤ (4 * W + 20) * (108 / 100) * (101 / 100 : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by bnum)]
        linarith
      linarith
    have l := mul_le_mul_of_nonneg_right k (mul_nonneg u0 L0)
    have g := mul_le_mul_of_nonneg_left a u1
    have i := mul_le_mul_of_nonneg_left b u1
    have j := mul_le_mul_of_nonneg_left d u1
    have o : (1 - u) * (1 * (3 * etaMin)) ≤ 3 * etaMin := by
      rw [one_mul]
      exact mul_le_of_le_one_left (by linarith) one_sub_u_le_one
    linarith
  have m2 : (4 * W + 4) * u * L - 5 * etaMin ≤ (M.mul_rn (charge M W) μ).val := by linarith
  have t := mul_le_mul_of_nonneg_left (add_le_add (le_refl r.val) m2) u1
  have o : (1 - u) * (5 * etaMin) ≤ 5 * etaMin := mul_le_of_le_one_left (by linarith) one_sub_u_le_one
  linarith

end NC

end adjoint.norms
