import NSOrbit.Statements.OutsideFactsV3

open scoped BigOperators Classical

namespace NSOrbit

namespace OutsideFactsV4

open NSOrbit.OutsideFactsV2
  (isFloat64_one oneFloat64 addRD SumTree leafPairs RelErrBound ComplexRelErrBound)
open NSOrbit.OutsideFactsV3
  (csqrtExact IsSumTreeResult IsMeanCardResult IsMeanHostResult
   IsMatmulRealResult IsMatmulComplexResult IsEinsum3Result
   leftSumTree rightSumTree leftDotTree rightDotTree
   leftSumTree_leafVals rightSumTree_leafVals leftDotTree_leafPairs rightDotTree_leafPairs)

lemma isFloat64_zero : IsFloat64 (0 : ℝ) := by
  refine ⟨⟨0, -1074, by norm_num, le_rfl, by norm_num⟩, ?_⟩
  rw [abs_zero]
  unfold omegaMax
  exact sub_nonneg.mpr
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1024))

noncomputable def zeroFloat64 : Float64Val := .finite 0 isFloat64_zero

def IsVectorNormResult (M : ArithModel) {N : ℕ} (xs : Fin N → Float64Val) (r : Float64Val) :
    Prop :=
  if _hN : 0 < N then
    ∃ s : Float64Val,
      IsSumTreeResult M (fun i => M.mul_rn (xs i) (xs i)) s ∧
      r = M.sqrt_rn s
  else
    r = zeroFloat64

end OutsideFactsV4

structure ArithLibsV4 where

  sqrt_ru : Float64Val → Float64Val
  add_rd : Float64Val → Float64Val → Float64Val

  floatOfRat : ℚ → ℝ
  intDivFloat : ℤ → ℤ → ℝ
  hostAdd : Float64Val → Float64Val → Float64Val
  hostSub : Float64Val → Float64Val → Float64Val
  hostMul : Float64Val → Float64Val → Float64Val
  hostDiv : Float64Val → Float64Val → Float64Val
  hostSqrt : Float64Val → Float64Val

  divCardScalar : Float64Val → Float64Val → Float64Val
  divScalarCard : Float64Val → Float64Val → Float64Val
  cdivReal : Float64Val × Float64Val → Float64Val → Float64Val × Float64Val
  reduceSumCard : ℕ → ∀ {N : ℕ}, 0 < N → (Fin N → Float64Val) → Float64Val
  reduceSumHost : ℕ → ∀ {N : ℕ}, 0 < N → (Fin N → Float64Val) → Float64Val
  meanCard : ℕ → ∀ {N : ℕ}, 0 < N → (Fin N → Float64Val) → Float64Val
  meanHost : ℕ → ∀ {N : ℕ}, 0 < N → (Fin N → Float64Val) → Float64Val
  vectorNorm : ℕ → ∀ {N : ℕ}, (Fin N → Float64Val) → Float64Val

  arbUpper : ℝ × ℝ → ℝ
  arbFloat : ℝ → ℝ
  arfGetD : ℝ → ℝ

  matmulRealEntry : ℕ → ∀ {N : ℕ}, 0 < N →
    (Fin N → Float64Val) → (Fin N → Float64Val) → Float64Val
  matmulComplexEntry : ℕ → ∀ {N : ℕ}, 0 < N →
    (Fin N → Float64Val × Float64Val) → (Fin N → Float64Val × Float64Val) →
    Float64Val × Float64Val

  uLD : ℝ
  rnLD : ℝ → ℝ
  ldAdd : ℝ → ℝ → ℝ
  ldSub : ℝ → ℝ → ℝ
  ldMul : ℝ → ℝ → ℝ
  ldDiv : ℝ → ℝ → ℝ
  ldOfFloat64 : ℝ → ℝ
  ldToFloat64 : ℝ → ℝ

  mathCos : ℕ → ℝ → ℝ
  sin : ℕ → ℝ → ℝ
  cos : ℕ → ℝ → ℝ
  tan : ℕ → ℝ → ℝ
  exp : ℕ → ℝ → ℝ
  cosh : ℕ → ℝ → ℝ
  log : ℕ → ℝ → ℝ
  log1p : ℕ → ℝ → ℝ
  acos : ℕ → ℝ → ℝ
  asin : ℕ → ℝ → ℝ
  atan2 : ℕ → ℝ → ℝ → ℝ
  hypot : ℕ → ℝ → ℝ → ℝ
  pow : ℕ → ℝ → ℝ → ℝ
  hypotHost : ℕ → ℝ → ℝ → ℝ
  powHost : ℕ → ℝ → ℝ → ℝ
  powIntHost : ℕ → ℝ → ℤ → ℝ
  sinCard : ℕ → ℝ → ℝ
  cosCard : ℕ → ℝ → ℝ
  expCard : ℕ → ℝ → ℝ
  log1pCard : ℕ → ℝ → ℝ
  powCard : ℕ → ℝ → ℝ → ℝ
  powIntCard : ℕ → ℝ → ℤ → ℝ
  cexp : ℕ → ℂ → ℂ
  csin : ℕ → ℂ → ℂ
  ccos : ℕ → ℂ → ℂ
  csqrt : ℕ → ℂ → ℂ
  cmul : ℕ → ℂ → ℂ → ℂ
  cdiv : ℕ → ℂ → ℂ → ℂ
  cangle : ℕ → ℂ → ℝ

  npSquare : Float64Val → Float64Val
  npNegOnePow : ℕ → ℝ
  flintIntToFloat : ℤ → ℝ
  fmt17e : ℝ → ℝ
  log2Card : ℕ → ℝ → ℝ

  einsum3Entry : ℕ → ∀ {R S : ℕ}, 0 < R → 0 < S →
    (Fin R → Float64Val) → (Fin R → Fin S → Float64Val) → (Fin S → Float64Val) → Float64Val

structure OutsideFactsV4 (M : ArithModel) (L : ArithLibsV4) : Prop where

  out1_card :
    (∀ a, L.sqrt_ru a = match a with
      | .finite x _ => if 0 ≤ x then roundRUVal M.ru M.ru_mem (Real.sqrt x) else .nan
      | .posInf => .posInf
      | .negInf => .nan
      | .nan => .nan) ∧
    (∀ a b, L.add_rd a b = OutsideFactsV2.addRD M a b) ∧
    (∀ n : ℤ, |n| ≤ (2 : ℤ) ^ 53 - 1 → IsFloat64 (n : ℝ))

  out5_processor :
    (∀ q : ℚ, L.floatOfRat q = M.rn (q : ℝ)) ∧
    (∀ a b : ℤ, b ≠ 0 → L.intDivFloat a b = M.rn ((a : ℝ) / (b : ℝ))) ∧
    (∀ a b, L.hostAdd a b = M.add_rn a b) ∧
    (∀ a b, L.hostSub a b = M.sub_rn a b) ∧
    (∀ a b, L.hostMul a b = M.mul_rn a b) ∧
    (∀ a b, L.hostDiv a b = M.div_rn a b) ∧
    (∀ a, L.hostSqrt a = M.sqrt_rn a)

  out6_torch_numpy :
    (∀ a b, L.divCardScalar a b = M.mul_rn a (M.div_rn OutsideFactsV2.oneFloat64 b)) ∧
    (∀ b a, L.divScalarCard b a = M.mul_rn b (M.div_rn OutsideFactsV2.oneFloat64 a)) ∧
    (∀ p b, L.cdivReal p b = (L.divCardScalar p.1 b, L.divCardScalar p.2 b)) ∧
    (∀ (site N : ℕ) (hN : 0 < N) (xs : Fin N → Float64Val),
      OutsideFactsV3.IsSumTreeResult M xs (L.reduceSumCard site hN xs)) ∧
    (∀ (site N : ℕ) (hN : 0 < N) (xs : Fin N → Float64Val),
      OutsideFactsV3.IsSumTreeResult M xs (L.reduceSumHost site hN xs)) ∧
    (∀ (site N : ℕ) (hN : 0 < N) (xs : Fin N → Float64Val) (hNF : IsFloat64 (N : ℝ)),
      OutsideFactsV3.IsMeanCardResult M L.divCardScalar xs hNF (L.meanCard site hN xs)) ∧
    (∀ (site N : ℕ) (hN : 0 < N) (xs : Fin N → Float64Val) (hNF : IsFloat64 (N : ℝ)),
      OutsideFactsV3.IsMeanHostResult M xs hNF (L.meanHost site hN xs)) ∧
    (∀ (site N : ℕ) (xs : Fin N → Float64Val),
      OutsideFactsV4.IsVectorNormResult M xs (L.vectorNorm site xs))

  out7_arb_flint :
    (∀ mid rad : ℝ, 0 ≤ rad → ∀ x : ℝ, |x - mid| ≤ rad → x ≤ L.arbUpper (mid, rad)) ∧
    (∀ y : ℝ,
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |y| → |L.arbFloat y - y| ≤ 2 * u * |y|) ∧
      (|y| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat y - y| ≤ etaMin)) ∧
    (∀ m : ℝ, L.arfGetD m = M.rn m)

  out8_nvidia_matmul :
    (∀ (site N : ℕ) (hN : 0 < N) (a b : Fin N → Float64Val),
      OutsideFactsV3.IsMatmulRealResult M a b (L.matmulRealEntry site hN a b)) ∧
    (∀ (site N : ℕ) (hN : 0 < N) (a b : Fin N → Float64Val × Float64Val),
      OutsideFactsV3.IsMatmulComplexResult M a b (L.matmulComplexEntry site hN a b))

  out9_longdouble :
    0 < L.uLD ∧ L.uLD ≤ u ∧
    (∀ x : ℝ, (x = 0 ∨ ((2 : ℝ) ^ (-16382 : ℤ) ≤ |x| ∧ |x| ≤ (2 : ℝ) ^ (16384 : ℤ))) →
      |L.rnLD x - x| ≤ L.uLD * |x|) ∧
    (∀ a b : ℝ, L.ldAdd a b = L.rnLD (a + b)) ∧
    (∀ a b : ℝ, L.ldSub a b = L.rnLD (a - b)) ∧
    (∀ a b : ℝ, L.ldMul a b = L.rnLD (a * b)) ∧
    (∀ a b : ℝ, b ≠ 0 → L.ldDiv a b = L.rnLD (a / b)) ∧
    (∀ x : ℝ, IsFloat64 x → L.ldOfFloat64 x = x) ∧
    (∀ x : ℝ, L.ldToFloat64 x = M.rn x)

  out10_lib_funcs :
    (∀ site : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      |L.mathCos site x - Real.cos x| ≤ (1 : ℝ) / 10 ^ 13) ∧
    (∀ (site : ℕ) (x : ℝ), OutsideFactsV2.RelErrBound 4 (Real.sin x) (L.sin site x)) ∧
    (∀ (site : ℕ) (x : ℝ), OutsideFactsV2.RelErrBound 4 (Real.cos x) (L.cos site x)) ∧
    (∀ (site : ℕ) (x : ℝ), OutsideFactsV2.RelErrBound 4 (Real.exp x) (L.exp site x)) ∧
    (∀ (site : ℕ) (x : ℝ), OutsideFactsV2.RelErrBound 4 (Real.cosh x) (L.cosh site x)) ∧
    (∀ (site : ℕ) (x : ℝ), Real.cos x ≠ 0 →
      OutsideFactsV2.RelErrBound 4 (Real.tan x) (L.tan site x)) ∧
    (∀ (site : ℕ) (x : ℝ), 0 < x →
      OutsideFactsV2.RelErrBound 4 (Real.log x) (L.log site x)) ∧
    (∀ (site : ℕ) (x : ℝ), -1 < x →
      OutsideFactsV2.RelErrBound 4 (Real.log (1 + x)) (L.log1p site x)) ∧
    (∀ (site : ℕ) (x : ℝ), |x| ≤ 1 →
      OutsideFactsV2.RelErrBound 4 (Real.arccos x) (L.acos site x)) ∧
    (∀ (site : ℕ) (x : ℝ), |x| ≤ 1 →
      OutsideFactsV2.RelErrBound 4 (Real.arcsin x) (L.asin site x)) ∧
    (∀ (site : ℕ) (y x : ℝ),
      OutsideFactsV2.RelErrBound 4 (Complex.arg ⟨x, y⟩) (L.atan2 site y x)) ∧
    (∀ (site : ℕ) (x y : ℝ),
      OutsideFactsV2.RelErrBound 4 (Real.sqrt (x ^ 2 + y ^ 2)) (L.hypot site x y)) ∧
    (∀ (site : ℕ) (x y : ℝ), 0 < x →
      OutsideFactsV2.RelErrBound 4 (x ^ y) (L.pow site x y)) ∧
    (∀ (site : ℕ) (x y : ℝ),
      OutsideFactsV2.RelErrBound 8 (Real.sqrt (x ^ 2 + y ^ 2)) (L.hypotHost site x y)) ∧
    (∀ (site : ℕ) (x y : ℝ), 0 < x →
      OutsideFactsV2.RelErrBound 8 (x ^ y) (L.powHost site x y)) ∧
    (∀ (site : ℕ) (x : ℝ) (k : ℤ), (x ≠ 0 ∨ 0 ≤ k) →
      OutsideFactsV2.RelErrBound 8 (x ^ k) (L.powIntHost site x k)) ∧
    (∀ (site : ℕ) (x : ℝ), OutsideFactsV2.RelErrBound 8 (Real.sin x) (L.sinCard site x)) ∧
    (∀ (site : ℕ) (x : ℝ), OutsideFactsV2.RelErrBound 8 (Real.cos x) (L.cosCard site x)) ∧
    (∀ (site : ℕ) (x : ℝ), OutsideFactsV2.RelErrBound 8 (Real.exp x) (L.expCard site x)) ∧
    (∀ (site : ℕ) (x : ℝ), -1 < x →
      OutsideFactsV2.RelErrBound 8 (Real.log (1 + x)) (L.log1pCard site x)) ∧
    (∀ (site : ℕ) (x y : ℝ), 0 < x →
      OutsideFactsV2.RelErrBound 8 (x ^ y) (L.powCard site x y)) ∧
    (∀ (site : ℕ) (x : ℝ) (k : ℤ), (x ≠ 0 ∨ 0 ≤ k) →
      OutsideFactsV2.RelErrBound 8 (x ^ k) (L.powIntCard site x k)) ∧
    (∀ (site : ℕ) (z : ℂ), z.re = 0 →
      OutsideFactsV2.ComplexRelErrBound 6 (Complex.exp z) (L.cexp site z)) ∧
    (∀ (site : ℕ) (z : ℂ),
      OutsideFactsV2.ComplexRelErrBound 16 (Complex.exp z) (L.cexp site z)) ∧
    (∀ (site : ℕ) (z : ℂ),
      (z.im = 0 →
        OutsideFactsV2.RelErrBound 4 (Real.sin z.re) (L.csin site z).re ∧
        (L.csin site z).im = 0) ∧
      (z.im ≠ 0 → ‖Complex.sin z‖ ≤ omegaMax →
        ‖L.csin site z - Complex.sin z‖ ≤ 4 * u * Real.cosh z.im)) ∧
    (∀ (site : ℕ) (z : ℂ),
      (z.im = 0 →
        OutsideFactsV2.RelErrBound 4 (Real.cos z.re) (L.ccos site z).re ∧
        (L.ccos site z).im = 0) ∧
      (z.im ≠ 0 → ‖Complex.cos z‖ ≤ omegaMax →
        ‖L.ccos site z - Complex.cos z‖ ≤ 4 * u * Real.cosh z.im)) ∧
    (∀ (site : ℕ) (z : ℂ),
      OutsideFactsV2.ComplexRelErrBound 4 (OutsideFactsV3.csqrtExact z) (L.csqrt site z)) ∧
    (∀ (site : ℕ) (z w : ℂ),
      OutsideFactsV2.ComplexRelErrBound 4 (z * w) (L.cmul site z w)) ∧
    (∀ (site : ℕ) (z w : ℂ), w ≠ 0 →
      OutsideFactsV2.ComplexRelErrBound 8 (z / w) (L.cdiv site z w)) ∧
    (∀ (site : ℕ) (z : ℂ),
      (z = 0 → L.cangle site z = 0) ∧
      (z ≠ 0 → |L.cangle site z - Complex.arg z| ≤ 4 * u))

  out14_python_numpy_flint :
    (∀ a, L.npSquare a = M.mul_rn a a) ∧
    (∀ k : ℕ, L.npNegOnePow k = (-1 : ℝ) ^ k) ∧
    (∀ n : ℤ, ∃ ρ : ℝ,
      (1 - u) ^ 3 ≤ ρ ∧ ρ ≤ (1 - u) ^ (-3 : ℤ) ∧ L.flintIntToFloat n = (n : ℝ) * ρ) ∧
    (∀ v : ℝ, |L.fmt17e v - v| ≤ (5 : ℝ) / 10 ^ 18 * |v|) ∧
    (∀ (site : ℕ) (x : ℝ), (2 : ℝ) ^ (-1074 : ℤ) ≤ x → x ≤ (2 : ℝ) ^ (1024 : ℤ) →
      |L.log2Card site x - Real.logb 2 x| ≤ 1)

  out15_einsum3 :
    ∀ (site R S : ℕ) (hR : 0 < R) (hS : 0 < S)
      (atRow : Fin R → Float64Val) (V : Fin R → Fin S → Float64Val) (axRow : Fin S → Float64Val),
      OutsideFactsV3.IsEinsum3Result M atRow V axRow (L.einsum3Entry site hR hS atRow V axRow)

namespace OutsideFactsV4

open NSOrbit.OutsideFactsV2 (isFloat64_one oneFloat64 addRD RelErrBound ComplexRelErrBound)
open NSOrbit.OutsideFactsV3
  (csqrtExact IsSumTreeResult IsMeanCardResult IsMeanHostResult
   IsMatmulRealResult IsMatmulComplexResult IsEinsum3Result
   leftSumTree rightSumTree leftDotTree rightDotTree
   leftSumTree_leafVals rightSumTree_leafVals leftDotTree_leafPairs rightDotTree_leafPairs)

private lemma u_pos : 0 < u := zpow_pos (by norm_num : (0 : ℝ) < 2) (-53 : ℤ)

private lemma omegaMax_pos : 0 < omegaMax := by
  unfold omegaMax
  exact sub_pos.mpr
    (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (971 : ℤ) < 1024))

private lemma le_omegaMax_of_le_two_pow_1023 {x : ℝ} (hx : x ≤ (2 : ℝ) ^ (1023 : ℤ)) :
    x ≤ omegaMax := by
  unfold omegaMax
  have h971 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1023)
  have hsum : (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
    calc (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1023 : ℤ) := by rw [zpow_one]; ring
      _ = (2 : ℝ) ^ (1024 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  exact le_sub_iff_add_le.mpr (by rw [← hsum]; exact add_le_add hx h971)

private lemma isFloat64_pow2 {e : ℤ} (he_lo : -1074 ≤ e) (he_hi : e ≤ 1023) :
    IsFloat64 ((2 : ℝ) ^ e) := by
  refine ⟨⟨1, e, by norm_num, he_lo, by simp⟩, ?_⟩
  rw [abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  exact le_omegaMax_of_le_two_pow_1023
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he_hi)

private lemma isFloat64_int {n : ℤ} (hn : |n| ≤ (2 : ℤ) ^ 53 - 1) : IsFloat64 (n : ℝ) := by
  refine ⟨⟨n, 0, hn, by norm_num, by simp⟩, ?_⟩
  have hnr : |(n : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := by
    have h1 : |(n : ℝ)| ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast hn
    norm_num at h1 ⊢; linarith
  exact le_omegaMax_of_le_two_pow_1023
    (le_trans hnr (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (53 : ℤ) ≤ 1023)))

private lemma isFloat64_u : IsFloat64 u := isFloat64_pow2 (by norm_num) (by norm_num)

private lemma isFloat64_two_u : IsFloat64 (2 * u) := by
  rw [show 2 * u = (2 : ℝ) ^ (-52 : ℤ) by norm_num [u]]
  exact isFloat64_pow2 (by norm_num) (by norm_num)

private lemma isFloat64_half_u : IsFloat64 (u / 2) := by
  rw [show u / 2 = (2 : ℝ) ^ (-54 : ℤ) by norm_num [u]]
  exact isFloat64_pow2 (by norm_num) (by norm_num)

private lemma isFloat64_mul_half_u (k : ℕ) (hk : k ≤ 8) : IsFloat64 ((k : ℝ) * (u / 2)) := by
  refine ⟨⟨k, -54, by rw [abs_of_nonneg (Nat.cast_nonneg k)]; omega, by norm_num, by norm_num [u]⟩, ?_⟩
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith [u_pos]))]
  have hle : (k : ℝ) * (u / 2) ≤ 1 := by
    have hk' : (k : ℝ) ≤ 8 := by exact_mod_cast hk
    have hu' : u ≤ (1 : ℝ) / 4 := by norm_num [u]
    nlinarith [u_pos]
  exact le_omegaMax_of_le_two_pow_1023 (le_trans hle (by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by simp
      _ ≤ (2 : ℝ) ^ (1023 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023)))

private lemma isFloat64_one_add_k_u (k : ℕ) (hk : k ≤ 4) : IsFloat64 (1 + (k : ℝ) * (2 * u)) := by
  refine ⟨⟨(2 : ℤ) ^ 52 + k, -52, by rw [abs_of_nonneg (by omega)]; omega, by norm_num, ?_⟩, ?_⟩
  · push_cast; norm_num [u]; ring
  · have hpos : 0 < 1 + (k : ℝ) * (2 * u) := by
      have : (0 : ℝ) ≤ (k : ℝ) * (2 * u) := mul_nonneg (Nat.cast_nonneg k) (by linarith [u_pos])
      linarith
    rw [abs_of_pos hpos]
    have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    have hu' : 2 * u ≤ (1 : ℝ) / 4 := by norm_num [u]
    exact le_omegaMax_of_le_two_pow_1023 (le_trans (by nlinarith [u_pos] : 1 + (k : ℝ) * (2 * u) ≤ 2) (by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by simp
        _ ≤ (2 : ℝ) ^ (1023 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 1023)))

private lemma isFloat64_one_add_two_u : IsFloat64 (1 + 2 * u) := by
  simpa using isFloat64_one_add_k_u 1 (by decide)

private lemma isFloat64_one_add_four_u : IsFloat64 (1 + 4 * u) := by
  simpa [show (2 : ℝ) * (2 * u) = 4 * u by ring] using isFloat64_one_add_k_u 2 (by decide)

private lemma isFloat64_five_add_eight_u : IsFloat64 (5 + 8 * u) := by
  refine ⟨⟨5 * (2 : ℤ) ^ 50 + 1, -50, by norm_num, by norm_num, ?_⟩, ?_⟩
  · norm_num [u]
  · rw [abs_of_pos (by linarith [u_pos])]
    have hle : 5 + 8 * u ≤ 6 := by norm_num [u]
    exact le_omegaMax_of_le_two_pow_1023 (le_trans hle (by
      calc (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℤ) := by norm_num
        _ ≤ (2 : ℝ) ^ (1023 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 : ℤ) ≤ 1023)))

private lemma isFloat64_pow2_neg27 : IsFloat64 ((2 : ℝ) ^ (-27 : ℤ)) :=
  isFloat64_pow2 (by norm_num) (by norm_num)

private lemma isFloat64_pow2_neg600 : IsFloat64 ((2 : ℝ) ^ (-600 : ℤ)) :=
  isFloat64_pow2 (by norm_num) (by norm_num)

private lemma rn_eq_self_of_mem (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) :
    M.rn x = x := by
  have h := M.rn_nearest x x hx
  simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

private lemma roundRNVal_eq_of_isFloat64 (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  unfold roundRNVal
  have hrn : M.rn x = x := rn_eq_self_of_mem M hx.1
  simp [hrn, hx.2]

private lemma rn_eq_zero_of_abs_lt_half_etaMin (M : ArithModel) {x : ℝ}
    (hx : |x| < etaMin / 2) : M.rn x = 0 := by
  have hnear := M.rn_nearest x 0 isFloat64_zero.1
  simp only [zero_sub, abs_neg] at hnear
  have hlt : |M.rn x| < etaMin := by
    calc |M.rn x| = |(M.rn x - x) + x| := by ring_nf
      _ ≤ |M.rn x - x| + |x| := abs_add_le _ _
      _ ≤ |x| + |x| := add_le_add hnear le_rfl
      _ < etaMin := by linarith
  rcases M.rn_mem x with ⟨m, e, _, he, hy⟩
  by_cases hm : m = 0
  · simp [hy, hm]
  · exfalso
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
      exact_mod_cast this
    have he1 : etaMin ≤ (2 : ℝ) ^ e :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
    have hge : etaMin ≤ |M.rn x| := by
      rw [hy, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      calc etaMin = 1 * etaMin := (one_mul _).symm
        _ ≤ |(m : ℝ)| * (2 : ℝ) ^ e := mul_le_mul hm1 he1 (by unfold etaMin; positivity) (by positivity)
    linarith

private lemma rn_rel_err_of_ge (M : ArithModel) {x : ℝ}
    (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|) : |M.rn x - x| ≤ u * |x| := by
  set a : ℝ := |x|
  have ha_pos : 0 < a := lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hx
  set k : ℤ := ⌊Real.logb 2 a⌋
  have hk_lo : (k : ℝ) ≤ Real.logb 2 a := Int.floor_le _
  have hk_hi : Real.logb 2 a < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2_lo : (2 : ℝ) ^ k ≤ a := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_intCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 a) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hk_lo
      _ = a := Real.rpow_logb (by norm_num) (by norm_num) ha_pos
  have h2_hi : a < (2 : ℝ) ^ (k + 1) := by
    calc a = (2 : ℝ) ^ (Real.logb 2 a) := (Real.rpow_logb (by norm_num) (by norm_num) ha_pos).symm
      _ < (2 : ℝ) ^ ((k : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hk_hi
      _ = (2 : ℝ) ^ (k + 1) := by
          rw [← Real.rpow_intCast 2 (k + 1)]; push_cast; rfl
  have hk_ge : (-1022 : ℤ) ≤ k := by
    have hlt : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (k + 1) := lt_of_le_of_lt hx h2_hi
    have : (-1022 : ℤ) < k + 1 :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
    omega
  set e : ℤ := k - 52
  have he_ge : (-1074 : ℤ) ≤ e := by omega
  have hpe_pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) _
  set t : ℝ := a / (2 : ℝ) ^ e
  have ht_lo : (2 : ℝ) ^ (52 : ℤ) ≤ t := by
    rw [le_div_iff₀ hpe_pos, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simpa [e] using h2_lo
  have ht_hi : t < (2 : ℝ) ^ (53 : ℤ) := by
    rw [div_lt_iff₀ hpe_pos, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have heq : (53 : ℤ) + e = k + 1 := by omega
    rwa [heq]
  have hf_exists : ∃ f : ℝ, IsFloat64Unbounded f ∧ |f - a| ≤ u * a := by
    set m : ℤ := ⌊t + 1 / 2⌋
    have hm_le : (m : ℝ) ≤ t + 1 / 2 := Int.floor_le _
    have hm_gt : t - 1 / 2 < (m : ℝ) := by linarith [Int.lt_floor_add_one (t + 1 / 2)]
    have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ e ≤ u * a := by
      have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ e = u * (2 : ℝ) ^ k := by
        unfold u
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2_lo (le_of_lt u_pos)
    by_cases htop : m ≤ (2 : ℤ) ^ 53 - 1
    · have hm_nn : 0 ≤ m := by
        have : (0 : ℝ) < (m : ℝ) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (52 : ℤ) := by norm_num
          linarith
        exact_mod_cast le_of_lt this
      have hm_abs : |m| ≤ (2 : ℤ) ^ 53 - 1 := by rwa [abs_of_nonneg hm_nn]
      refine ⟨(m : ℝ) * (2 : ℝ) ^ e, ⟨m, e, hm_abs, he_ge, rfl⟩, ?_⟩
      have hsub : (m : ℝ) * (2 : ℝ) ^ e - a = ((m : ℝ) - t) * (2 : ℝ) ^ e := by
        simp only [t]; field_simp [ne_of_gt hpe_pos]
      rw [hsub, abs_mul, abs_of_pos hpe_pos]
      exact le_trans (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (le_of_lt hpe_pos)) hhalf
    · have hm_eq : m = (2 : ℤ) ^ 53 := by
        have : (m : ℝ) < (2 : ℝ) ^ (53 : ℤ) + 1 := by linarith
        have : m < (2 : ℤ) ^ 53 + 1 := by exact_mod_cast this
        omega
      refine ⟨(2 : ℝ) ^ (k + 1), ⟨1, k + 1, by norm_num, by omega, by simp⟩, ?_⟩
      rw [abs_of_pos (sub_pos.mpr h2_hi)]
      have hdiff : (2 : ℝ) ^ (k + 1) - a = ((2 : ℝ) ^ (53 : ℤ) - t) * (2 : ℝ) ^ e := by
        have h1 : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e = (2 : ℝ) ^ (k + 1) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
        rw [sub_mul, h1]; simp only [t]; field_simp [ne_of_gt hpe_pos]
      rw [hdiff]
      have hle : (2 : ℝ) ^ (53 : ℤ) - t ≤ 1 / 2 := by
        have hm_r : (m : ℝ) = (2 : ℝ) ^ (53 : ℤ) := by rw [hm_eq]; norm_num
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hle (le_of_lt hpe_pos)) hhalf
  rcases hf_exists with ⟨f, hf_mem, hf_err⟩
  by_cases hxn : 0 ≤ x
  · have ha_eq : a = x := abs_of_nonneg hxn
    calc |M.rn x - x| ≤ |f - x| := M.rn_nearest x f hf_mem
      _ = |f - a| := by rw [ha_eq]
      _ ≤ u * a := hf_err
  · have ha_eq : a = -x := abs_of_neg (lt_of_not_ge hxn)
    have hnf_mem : IsFloat64Unbounded (-f) := by
      rcases hf_mem with ⟨m, e', hm, he', rfl⟩
      exact ⟨-m, e', by simpa [abs_neg] using hm, he', by push_cast; ring⟩
    have hnf_err : |-f - x| ≤ u * |x| := by
      rw [show -f - x = -(f - a) by linarith, abs_neg]
      exact hf_err
    exact le_trans (M.rn_nearest x (-f) hnf_mem) hnf_err

private lemma rn_eq_grid_strict (M : ArithModel) {e q : ℤ} {x : ℝ}
    (he : -1074 ≤ e) (hlo : (2 : ℤ) ^ 52 ≤ q) (hhi : q ≤ (2 : ℤ) ^ 53 - 1)
    (hx_lo : q = (2 : ℤ) ^ 52 ∧ (q : ℝ) * (2 : ℝ) ^ e ≤ x ∧ x < ((q : ℝ) + 1 / 2) * (2 : ℝ) ^ e ∨
             (2 : ℤ) ^ 52 + 1 ≤ q ∧ ((q : ℝ) - 1 / 2) * (2 : ℝ) ^ e < x ∧
               x < ((q : ℝ) + 1 / 2) * (2 : ℝ) ^ e) :
    M.rn x = (q : ℝ) * (2 : ℝ) ^ e := by
  set c : ℝ := (q : ℝ) * (2 : ℝ) ^ e
  have hpe : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) _
  have hc_mem : IsFloat64Unbounded c := ⟨q, e, by rw [abs_of_nonneg (by omega)]; exact hhi, he, rfl⟩
  by_contra hne
  have hnear := M.rn_nearest x c hc_mem
  have hmem := M.rn_mem x
  set y := M.rn x
  have hstrict : |c - x| < |y - x| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hx_lo with ⟨_, hxc, hxu⟩ | ⟨hq1, hxl, hxu⟩
      · have hcx : |c - x| = x - c := by rw [abs_of_nonpos (by linarith)]; ring
        have hyx : |y - x| = x - y := by rw [abs_of_neg (by linarith)]; ring
        linarith
      · have hy_le : y ≤ ((q - 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := by
          rcases hmem with ⟨m, e', hm, _, hy_eq⟩
          by_cases hee : e ≤ e'
          · set z : ℤ := m * (2 : ℤ) ^ (e' - e).toNat
            have hz_eq : y = (z : ℝ) * (2 : ℝ) ^ e := by
              rw [hy_eq]; simp only [z]; push_cast
              rw [mul_assoc, ← zpow_natCast (2 : ℝ) (e' - e).toNat,
                Int.toNat_of_nonneg (by omega : 0 ≤ e' - e),
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 2; omega
            have hzq : z < q := by
              have : (z : ℝ) * (2 : ℝ) ^ e < (q : ℝ) * (2 : ℝ) ^ e := by rwa [← hz_eq]
              exact_mod_cast lt_of_mul_lt_mul_right this (le_of_lt hpe)
            rw [hz_eq]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : z ≤ q - 1)) (le_of_lt hpe)
          · have he'_le : e' ≤ e - 1 := by omega
            have hm_r : (m : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by
              have : m ≤ (2 : ℤ) ^ 53 - 1 := le_trans (le_abs_self m) hm
              have : (m : ℝ) ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast this
              norm_num at this ⊢; exact this
            have hmul : (m : ℝ) * (2 : ℝ) ^ e' ≤ ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (e - 1) :=
              mul_le_mul hm_r (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he'_le)
                (zpow_nonneg (by norm_num) _) (by norm_num)
            have hlt_q : ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (e - 1) ≤ ((q - 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := by
              have h1 : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 1) = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ e := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                congr 1; omega
              have h2 : (2 : ℝ) ^ (52 : ℤ) ≤ ((q - 1 : ℤ) : ℝ) := by
                have : (2 : ℤ) ^ 52 ≤ q - 1 := by omega
                have : (((2 : ℤ) ^ 52 : ℤ) : ℝ) ≤ ((q - 1 : ℤ) : ℝ) := by exact_mod_cast this
                norm_num at this ⊢; exact this
              calc ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (e - 1)
                  ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 1) :=
                    mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg (by norm_num) _)
                _ = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ e := h1
                _ ≤ ((q - 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right h2 (le_of_lt hpe)
            linarith [hy_eq]
        have h1 : (q : ℝ) - 1 = ((q - 1 : ℤ) : ℝ) := by push_cast; rfl
        have hy_le' : y ≤ (q : ℝ) * (2 : ℝ) ^ e - (2 : ℝ) ^ e := by
          calc y ≤ ((q - 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := hy_le
            _ = ((q : ℝ) - 1) * (2 : ℝ) ^ e := by rw [h1]
            _ = (q : ℝ) * (2 : ℝ) ^ e - (2 : ℝ) ^ e := by ring
        have hcx : |c - x| < (1 / 2) * (2 : ℝ) ^ e := by
          rw [abs_lt]; constructor <;> simp only [c] <;> linarith
        have hyx : (1 / 2) * (2 : ℝ) ^ e < |y - x| := by
          have hyx_neg : y - x < 0 := by linarith
          rw [abs_of_neg hyx_neg]
          linarith
        linarith
    · have hy_ge : ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e ≤ y := by
        rcases hmem with ⟨m, e', hm, _, hy_eq⟩
        by_cases hee : e ≤ e'
        · set z : ℤ := m * (2 : ℤ) ^ (e' - e).toNat
          have hz_eq : y = (z : ℝ) * (2 : ℝ) ^ e := by
            rw [hy_eq]; simp only [z]; push_cast
            rw [mul_assoc, ← zpow_natCast (2 : ℝ) (e' - e).toNat,
              Int.toNat_of_nonneg (by omega : 0 ≤ e' - e),
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 2; omega
          have hzq : q < z := by
            have : (q : ℝ) * (2 : ℝ) ^ e < (z : ℝ) * (2 : ℝ) ^ e := by rwa [← hz_eq]
            exact_mod_cast lt_of_mul_lt_mul_right this (le_of_lt hpe)
          rw [hz_eq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : q + 1 ≤ z)) (le_of_lt hpe)
        · exfalso
          have he'_le : e' ≤ e - 1 := by omega
          have hm_r : (m : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by
            have : m ≤ (2 : ℤ) ^ 53 - 1 := le_trans (le_abs_self m) hm
            have : (m : ℝ) ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast this
            norm_num at this ⊢; exact this
          have hmul : (m : ℝ) * (2 : ℝ) ^ e' ≤ ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (e - 1) :=
            mul_le_mul hm_r (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he'_le)
              (zpow_nonneg (by norm_num) _) (by norm_num)
          have hlt_c : ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (e - 1) < c := by
            have h1 : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 1) = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ e := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; omega
            have h2 : (2 : ℝ) ^ (52 : ℤ) ≤ (q : ℝ) := by
              have : (((2 : ℤ) ^ 52 : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hlo
              norm_num at this ⊢; exact this
            calc ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (e - 1)
                < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 1) :=
                  mul_lt_mul_of_pos_right (by linarith) (zpow_pos (by norm_num) _)
              _ = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ e := h1
              _ ≤ (q : ℝ) * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right h2 (le_of_lt hpe)
          linarith [hy_eq]
      have h1 : (q : ℝ) + 1 = ((q + 1 : ℤ) : ℝ) := by push_cast; rfl
      have hy_ge' : (q : ℝ) * (2 : ℝ) ^ e + (2 : ℝ) ^ e ≤ y := by
        calc (q : ℝ) * (2 : ℝ) ^ e + (2 : ℝ) ^ e
            = ((q : ℝ) + 1) * (2 : ℝ) ^ e := by ring
          _ = ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := by rw [h1]
          _ ≤ y := hy_ge
      rcases hx_lo with ⟨_, hxc, hxu⟩ | ⟨_, hxl, hxu⟩
      · have hcx : |c - x| = x - c := by rw [abs_of_nonpos (by linarith)]; ring
        have hyx : |y - x| = y - x := abs_of_pos (by linarith)
        simp only [c] at *; linarith
      · have hcx : |c - x| < (1 / 2) * (2 : ℝ) ^ e := by
          rw [abs_lt]; constructor <;> simp only [c] <;> linarith
        have hyx : (1 / 2) * (2 : ℝ) ^ e < |y - x| := by
          have hyx_pos : 0 < y - x := by linarith
          rw [abs_of_pos hyx_pos]
          linarith
        linarith
  linarith

private lemma rn_one_add_u (M : ArithModel) : M.rn (1 + u) = 1 := by
  have hnear := M.rn_nearest (1 + u) 1 isFloat64_one.1
  have habs : |M.rn (1 + u) - (1 + u)| ≤ u := by
    have : |1 - (1 + u)| = u := by
      rw [show (1 : ℝ) - (1 + u) = -u by ring, abs_neg, abs_of_pos u_pos]
    linarith [hnear]
  have hlo : 1 ≤ M.rn (1 + u) := by linarith [(abs_le.mp habs).1]
  have hhi : M.rn (1 + u) ≤ 1 + 2 * u := by linarith [(abs_le.mp habs).2]
  have hmem := M.rn_mem (1 + u)
  rcases hmem with ⟨m, e, hm, _, hy⟩
  have he52 : (-52 : ℤ) ≤ e := by
    by_contra hlt; push Not at hlt
    have he' : e ≤ -53 := by omega
    have hm_r : (m : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by
      have : m ≤ (2 : ℤ) ^ 53 - 1 := le_trans (le_abs_self m) hm
      have : (m : ℝ) ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast this
      norm_num at this ⊢; exact this
    have hmul : (m : ℝ) * (2 : ℝ) ^ e ≤ ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (-53 : ℤ) :=
      mul_le_mul hm_r (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he')
        (zpow_nonneg (by norm_num) _) (by norm_num)
    have hlt1 : ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (-53 : ℤ) < 1 := by norm_num
    linarith
  have hd : ∃ q : ℤ, M.rn (1 + u) = (q : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
    refine ⟨m * (2 : ℤ) ^ (e + 52).toNat, ?_⟩
    rw [hy]; push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) (e + 52).toNat,
      Int.toNat_of_nonneg (by omega : 0 ≤ e + 52),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; omega
  rcases hd with ⟨q, hq⟩
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-52 : ℤ) := zpow_pos (by norm_num) _
  have hq_lo : (2 : ℤ) ^ 52 ≤ q := by
    have : (((2 : ℤ) ^ 52 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) ≤ (q : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
      have h1 : (((2 : ℤ) ^ 52 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) = 1 := by norm_num
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hp
  have hq_hi : q ≤ (2 : ℤ) ^ 52 + 1 := by
    have : (q : ℝ) * (2 : ℝ) ^ (-52 : ℤ) ≤ (((2 : ℤ) ^ 52 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
      have h1 : (((2 : ℤ) ^ 52 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) = 1 + 2 * u := by norm_num [u]
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hp
  have hcases : q = (2 : ℤ) ^ 52 ∨ q = (2 : ℤ) ^ 52 + 1 := by omega
  rcases hcases with rfl | rfl
  · rw [hq]; norm_num
  · exfalso
    have hy_eq : M.rn (1 + u) = 1 + 2 * u := by rw [hq]; norm_num [u]
    have htie : |1 - (1 + u)| = |M.rn (1 + u) - (1 + u)| := by
      rw [hy_eq, show (1 : ℝ) - (1 + u) = -u by ring,
        show (1 + 2 * u) - (1 + u) = u by ring, abs_neg]
    have hne : (1 : ℝ) ≠ M.rn (1 + u) := by linarith [u_pos]
    have heven := M.rn_tie_even (1 + u) 1 isFloat64_one.1 htie hne
    rw [hy_eq] at heven
    rcases heven with hzero | ⟨m', e', hmEven, hmBound, _, hnorm, hmEq⟩
    · linarith [u_pos]
    · have hmPos : 0 < m' := by
        by_contra hnp; push Not at hnp
        have : (m' : ℝ) * (2 : ℝ) ^ e' ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hnp) (zpow_nonneg (by norm_num) _)
        linarith [u_pos]
      have he_ne : e' ≠ -1074 := by
        intro heq; subst heq
        have hm' : (m' : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by
          have : m' ≤ (2 : ℤ) ^ 53 - 1 := le_trans (le_abs_self m') hmBound
          have : (m' : ℝ) ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast this
          norm_num at this ⊢; linarith
        have hlt1 : (m' : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) < 1 := by
          calc (m' : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
              ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) :=
                mul_le_mul_of_nonneg_right hm' (zpow_nonneg (by norm_num) _)
            _ = (2 : ℝ) ^ (-1021 : ℤ) := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            _ < (2 : ℝ) ^ (0 : ℤ) :=
                zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (-1021 : ℤ) < 0)
            _ = 1 := by simp
        linarith [u_pos]
      have hmLo : (2 : ℤ) ^ 52 ≤ m' := by
        have := hnorm.resolve_right he_ne
        rwa [abs_of_pos hmPos] at this
      have hmHi : m' < (2 : ℤ) ^ 53 := by
        have := le_trans (le_abs_self m') hmBound; omega
      have he_eq : e' = -52 := by
        by_contra hne_e
        rcases lt_or_gt_of_ne hne_e with hlt | hgt
        · have he' : e' ≤ -53 := by omega
          have hm'_r : (m' : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by
            have : (m' : ℝ) ≤ (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by exact_mod_cast le_of_lt hmHi
            norm_num at this ⊢; exact this
          have hmul : (m' : ℝ) * (2 : ℝ) ^ e' ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) :=
            mul_le_mul hm'_r (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he')
              (zpow_nonneg (by norm_num) _) (by norm_num)
          have h1 : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) = 1 := by norm_num
          linarith [u_pos]
        · have he' : -51 ≤ e' := by omega
          have hm'_r : (2 : ℝ) ^ (52 : ℤ) ≤ (m' : ℝ) := by
            have : (((2 : ℤ) ^ 52 : ℤ) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hmLo
            norm_num at this ⊢; exact this
          have hmul : (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-51 : ℤ) ≤ (m' : ℝ) * (2 : ℝ) ^ e' :=
            mul_le_mul hm'_r (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he')
              (zpow_nonneg (by norm_num) _) (by exact_mod_cast le_of_lt hmPos)
          have h2 : (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-51 : ℤ) = 2 := by norm_num
          have h2u_lt : 2 * u < 1 := by norm_num [u]
          linarith
      subst he_eq
      have hm_eq : m' = (2 : ℤ) ^ 52 + 1 := by
        have h1 : (((2 : ℤ) ^ 52 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) =
            (m' : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
          rw [← hmEq]; norm_num [u]
        exact_mod_cast (mul_right_cancel₀ (ne_of_gt hp) h1).symm
      subst hm_eq
      rcases hmEven with ⟨k, hk⟩; omega

private lemma rn_one_add_half_u (M : ArithModel) : M.rn (1 + u / 2) = 1 := by
  have h := rn_eq_grid_strict M (e := -52) (q := (2 : ℤ) ^ 52) (x := 1 + u / 2)
    (by norm_num) le_rfl (by norm_num)
    (Or.inl ⟨rfl, by norm_num [u], by norm_num [u]⟩)
  rw [h]; norm_num

private lemma rn_one_add_seven_half_u (M : ArithModel) : M.rn (1 + 7 * (u / 2)) = 1 + 4 * u := by
  have h := rn_eq_grid_strict M (e := -52) (q := (2 : ℤ) ^ 52 + 2) (x := 1 + 7 * (u / 2))
    (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num [u], by norm_num [u]⟩)
  rw [h]; norm_num [u]

private lemma rn_five_add_ten_u (M : ArithModel) : M.rn (5 * (1 + 2 * u)) = 5 + 8 * u := by
  have h := rn_eq_grid_strict M (e := -50) (q := 5 * (2 : ℤ) ^ 50 + 1) (x := 5 * (1 + 2 * u))
    (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num [u], by norm_num [u]⟩)
  rw [h]; norm_num [u]

private lemma relErrBound_self (k x : ℝ) (hk : 0 ≤ k) : RelErrBound k x x :=
  ⟨fun hx => hx, fun _ _ => by
      simp only [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hk (le_of_lt u_pos)) (abs_nonneg x),
    fun _ hlt => lt_trans hlt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num))⟩

private lemma relErrBound_site_rn_perturb (M : ArithModel) (k : ℝ) (hk : 4 ≤ k)
    (site : ℕ) (e : ℝ) (he_nn : 0 ≤ e) :
    RelErrBound k e (if site = 0 then M.rn e
      else if (2 : ℝ) ^ (-1022 : ℤ) ≤ e then M.rn (e * (1 + 2 * u)) else M.rn e) := by
  by_cases hs : site = 0
  · rw [if_pos hs]
    refine ⟨fun h0 => by rw [h0]; exact rn_eq_self_of_mem M isFloat64_zero.1,
      fun hlo _ => ?_, fun _ hlt => ?_⟩
    · have hge := rn_rel_err_of_ge M hlo
      rw [abs_of_nonneg he_nn] at hge ⊢
      have hk1 : (1 : ℝ) ≤ k := by linarith
      exact le_trans hge (by
        calc u * e = 1 * u * e := by ring
          _ ≤ k * u * e :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hk1 (le_of_lt u_pos)) he_nn)
    · rw [abs_of_nonneg he_nn] at hlt
      have hnear := M.rn_nearest e 0 isFloat64_zero.1
      rw [zero_sub, abs_neg, abs_of_nonneg he_nn] at hnear
      have h2e : |M.rn e| ≤ 2 * e := by
        calc |M.rn e| = |(M.rn e - e) + e| := by ring_nf
          _ ≤ |M.rn e - e| + |e| := abs_add_le _ _
          _ ≤ e + e := by rw [abs_of_nonneg he_nn]; exact add_le_add hnear le_rfl
          _ = 2 * e := by ring
      have hlim : 2 * (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (-1000 : ℤ) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (-1021 : ℤ) by
          rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
        exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)
      linarith
  · rw [if_neg hs]
    by_cases hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ e
    · rw [if_pos hn]
      refine ⟨fun h0 => by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-1022 : ℤ)],
        fun _ _ => ?_, fun _ hlt => by rw [abs_of_nonneg he_nn] at hlt; linarith⟩
      have he1_nn : 0 ≤ e * (1 + 2 * u) := mul_nonneg he_nn (by linarith [u_pos])
      have he1_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ |e * (1 + 2 * u)| := by
        rw [abs_of_nonneg he1_nn]; nlinarith [u_pos]
      have h1 := rn_rel_err_of_ge M he1_ge
      rw [abs_of_nonneg he1_nn] at h1
      rw [abs_of_nonneg he_nn]
      have hu1 : 2 * u ≤ 1 := by norm_num [u]
      have htri : |M.rn (e * (1 + 2 * u)) - e| ≤
          |M.rn (e * (1 + 2 * u)) - e * (1 + 2 * u)| + |e * (1 + 2 * u) - e| := by
        calc |M.rn (e * (1 + 2 * u)) - e|
            = |(M.rn (e * (1 + 2 * u)) - e * (1 + 2 * u)) + (e * (1 + 2 * u) - e)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have h2 : |e * (1 + 2 * u) - e| = 2 * u * e := by
        rw [show e * (1 + 2 * u) - e = 2 * u * e by ring,
          abs_of_nonneg (mul_nonneg (by linarith [u_pos]) he_nn)]
      calc |M.rn (e * (1 + 2 * u)) - e|
          ≤ u * (e * (1 + 2 * u)) + 2 * u * e := by linarith [htri, h1, h2]
        _ = (3 + 2 * u) * (u * e) := by ring
        _ ≤ 4 * (u * e) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (le_of_lt u_pos) he_nn)
        _ ≤ k * (u * e) :=
            mul_le_mul_of_nonneg_right hk (mul_nonneg (le_of_lt u_pos) he_nn)
        _ = k * u * e := by ring
    · rw [if_neg hn]
      refine ⟨fun h0 => by rw [h0]; exact rn_eq_self_of_mem M isFloat64_zero.1,
        fun hlo _ => by rw [abs_of_nonneg he_nn] at hlo; exact absurd hlo hn,
        fun _ hlt => ?_⟩
      rw [abs_of_nonneg he_nn] at hlt
      have hnear := M.rn_nearest e 0 isFloat64_zero.1
      rw [zero_sub, abs_neg, abs_of_nonneg he_nn] at hnear
      have h2e : |M.rn e| ≤ 2 * e := by
        calc |M.rn e| = |(M.rn e - e) + e| := by ring_nf
          _ ≤ |M.rn e - e| + |e| := abs_add_le _ _
          _ ≤ e + e := by rw [abs_of_nonneg he_nn]; exact add_le_add hnear le_rfl
          _ = 2 * e := by ring
      have hlim : 2 * (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (-1000 : ℤ) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (-1021 : ℤ) by
          rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
        exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)
      linarith

private lemma complexRelErrBound_self (k : ℝ) (z : ℂ) (hk : 0 ≤ k) :
    ComplexRelErrBound k z z :=
  ⟨fun hz => hz, fun _ _ => by
      simp only [sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hk (le_of_lt u_pos)) (norm_nonneg z),
    fun _ hlt => lt_trans hlt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num))⟩

private lemma csqrtExact_neg_one : csqrtExact (-1) = Complex.I := by
  unfold csqrtExact
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0)]
  rw [Complex.log, norm_neg, norm_one, Real.log_one, Complex.arg_neg_one]
  simp only [Complex.ofReal_zero, zero_add]
  rw [show (Real.pi : ℂ) * Complex.I * (1 / 2) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

noncomputable def witnessLibs (M : ArithModel) : ArithLibsV4 where
  sqrt_ru := fun a => match a with
    | .finite x _ => if 0 ≤ x then roundRUVal M.ru M.ru_mem (Real.sqrt x) else .nan
    | .posInf => .posInf
    | .negInf => .nan
    | .nan => .nan
  add_rd := addRD M
  floatOfRat := fun q => M.rn (q : ℝ)
  intDivFloat := fun a b => M.rn ((a : ℝ) / (b : ℝ))
  hostAdd := M.add_rn
  hostSub := M.sub_rn
  hostMul := M.mul_rn
  hostDiv := M.div_rn
  hostSqrt := M.sqrt_rn
  divCardScalar := fun a b => M.mul_rn a (M.div_rn oneFloat64 b)
  divScalarCard := fun b a => M.mul_rn b (M.div_rn oneFloat64 a)
  cdivReal := fun p b => (M.mul_rn p.1 (M.div_rn oneFloat64 b), M.mul_rn p.2 (M.div_rn oneFloat64 b))
  reduceSumCard := fun site _ hN xs =>
    if site = 0 then (leftSumTree hN xs).evalRN M else (rightSumTree hN xs).evalRN M
  reduceSumHost := fun site _ hN xs =>
    if site = 0 then (leftSumTree hN xs).evalRN M else (rightSumTree hN xs).evalRN M
  meanCard := fun site N hN xs =>
    let s := if site = 0 then (leftSumTree hN xs).evalRN M else (rightSumTree hN xs).evalRN M
    if hNF : IsFloat64 (N : ℝ) then M.mul_rn s (M.div_rn oneFloat64 (.finite (N : ℝ) hNF)) else .nan
  meanHost := fun site N hN xs =>
    let s := if site = 0 then (leftSumTree hN xs).evalRN M else (rightSumTree hN xs).evalRN M
    if hNF : IsFloat64 (N : ℝ) then M.div_rn s (.finite (N : ℝ) hNF) else .nan
  vectorNorm := fun site N xs =>
    if hN : 0 < N then
      let sqs := fun i => M.mul_rn (xs i) (xs i)
      let s := if site = 0 then (leftSumTree hN sqs).evalRN M else (rightSumTree hN sqs).evalRN M
      M.sqrt_rn s
    else zeroFloat64
  arbUpper := fun p => p.1 + p.2
  arbFloat := id
  arfGetD := M.rn
  matmulRealEntry := fun site _ hN a b =>
    if site = 0 then (leftDotTree hN a b).evalRN M else (rightDotTree hN a b).evalRN M
  matmulComplexEntry := fun site N hN a b =>
    let h2N : 0 < N + N := by omega
    let aRe : Fin (N + N) → Float64Val := Fin.append (fun i => (a i).1) (fun i => (a i).2.neg)
    let bRe : Fin (N + N) → Float64Val := Fin.append (fun i => (b i).1) (fun i => (b i).2)
    let aIm : Fin (N + N) → Float64Val := Fin.append (fun i => (a i).1) (fun i => (a i).2)
    let bIm : Fin (N + N) → Float64Val := Fin.append (fun i => (b i).2) (fun i => (b i).1)
    if site = 0 then
      ((leftDotTree h2N aRe bRe).evalRN M, (leftDotTree h2N aIm bIm).evalRN M)
    else
      ((rightDotTree h2N aRe bRe).evalRN M, (rightDotTree h2N aIm bIm).evalRN M)
  uLD := u
  rnLD := id
  ldAdd := (· + ·)
  ldSub := (· - ·)
  ldMul := (· * ·)
  ldDiv := (· / ·)
  ldOfFloat64 := id
  ldToFloat64 := M.rn
  mathCos := fun _ => Real.cos
  sin := fun _ => Real.sin
  cos := fun _ => Real.cos
  tan := fun _ => Real.tan
  exp := fun _ => Real.exp
  cosh := fun _ => Real.cosh
  log := fun _ => Real.log
  log1p := fun _ x => Real.log (1 + x)
  acos := fun _ => Real.arccos
  asin := fun _ => Real.arcsin
  atan2 := fun _ y x => Complex.arg ⟨x, y⟩
  hypot := fun site x y =>
    let e := Real.sqrt (x ^ 2 + y ^ 2)
    if site = 0 then M.rn e
    else if (2 : ℝ) ^ (-1022 : ℤ) ≤ e then M.rn (e * (1 + 2 * u)) else M.rn e
  pow := fun _ x y => x ^ y
  hypotHost := fun site x y =>
    let e := Real.sqrt (x ^ 2 + y ^ 2)
    if site = 0 then M.rn e
    else if (2 : ℝ) ^ (-1022 : ℤ) ≤ e then M.rn (e * (1 + 2 * u)) else M.rn e
  powHost := fun _ x y => x ^ y
  powIntHost := fun _ x k => x ^ k
  sinCard := fun _ => Real.sin
  cosCard := fun _ => Real.cos
  expCard := fun _ => Real.exp
  log1pCard := fun _ x => Real.log (1 + x)
  powCard := fun _ x y => x ^ y
  powIntCard := fun _ x k => x ^ k
  cexp := fun _ => Complex.exp
  csin := fun _ => Complex.sin
  ccos := fun _ => Complex.cos
  csqrt := fun _ => csqrtExact
  cmul := fun _ => (· * ·)
  cdiv := fun _ => (· / ·)
  cangle := fun _ z => if z = 0 then 0 else Complex.arg z
  npSquare := fun a => M.mul_rn a a
  npNegOnePow := fun k => (-1 : ℝ) ^ k
  flintIntToFloat := fun n => (n : ℝ)
  fmt17e := id
  log2Card := fun _ => Real.logb 2
  einsum3Entry := fun site _ _ hR hS atRow V axRow =>
    let mid : Fin _ → Float64Val := fun i =>
      if site = 0 then (leftDotTree hS (V i) axRow).evalRN M
      else (rightDotTree hS (V i) axRow).evalRN M
    if site = 0 then (leftDotTree hR atRow mid).evalRN M
    else (rightDotTree hR atRow mid).evalRN M

example (M : ArithModel) :
    let L := witnessLibs M
    let xs : Fin 3 → Float64Val := ![oneFloat64, .finite u isFloat64_u, .finite u isFloat64_u]
    let ones : Fin 3 → Float64Val := ![oneFloat64, oneFloat64, oneFloat64]
    let c27 : Float64Val := .finite ((2 : ℝ) ^ (-27 : ℤ)) isFloat64_pow2_neg27
    let vNorm : Fin 8 → Float64Val := ![oneFloat64, c27, c27, c27, c27, c27, c27, c27]
    let vSmall : Fin 1 → Float64Val := ![.finite ((2 : ℝ) ^ (-600 : ℤ)) isFloat64_pow2_neg600]
    let v34 : Fin 2 → Float64Val :=
      ![.finite 3 (isFloat64_int (by norm_num)), .finite 4 (isFloat64_int (by norm_num))]
    OutsideFactsV4 M L ∧
    L.reduceSumCard 0 (by decide) xs ≠ L.reduceSumCard 1 (by decide) xs ∧
    L.reduceSumHost 0 (by decide) xs ≠ L.reduceSumHost 1 (by decide) xs ∧
    L.matmulRealEntry 0 (by decide) xs ones ≠ L.matmulRealEntry 1 (by decide) xs ones ∧
    L.einsum3Entry 0 (by decide) (by decide) ![oneFloat64] (fun _ => xs) ones ≠
      L.einsum3Entry 1 (by decide) (by decide) ![oneFloat64] (fun _ => xs) ones ∧
    L.vectorNorm 0 vNorm ≠ L.vectorNorm 1 vNorm ∧
    L.hypot 0 3 4 = 5 ∧ L.hypot 1 3 4 = 5 + 8 * u ∧ L.hypot 0 3 4 ≠ L.hypot 1 3 4 ∧
    L.hypotHost 0 3 4 = 5 ∧ L.hypotHost 1 3 4 = 5 + 8 * u ∧
    L.hypotHost 0 3 4 ≠ L.hypotHost 1 3 4 ∧
    M.rn ((2 : ℝ) ^ (-600 : ℤ) * (2 : ℝ) ^ (-600 : ℤ)) = 0 ∧
    L.vectorNorm 0 vSmall = zeroFloat64 ∧
    IsVectorNormResult M vSmall (L.vectorNorm 0 vSmall) ∧
    L.cosh 0 1 = Real.cosh 1 ∧ L.cosh 0 1 ≠ 0 ∧
    L.csqrt 0 (-1) = Complex.I ∧ L.csqrt 0 (-1) ≠ 0 ∧
    L.vectorNorm 0 v34 = .finite 5 (isFloat64_int (by norm_num)) ∧
    L.vectorNorm 0 v34 ≠ zeroFloat64 := by
  intro L xs ones c27 vNorm vSmall v34
  have hOut : OutsideFactsV4 M L := by
    refine
      { out1_card := ⟨fun _ => rfl, fun _ _ => rfl, fun _ hn => isFloat64_int hn⟩
        out5_processor := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
          fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
        out6_torch_numpy := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
          ?_, ?_, ?_, ?_, ?_⟩
        out7_arb_flint := ⟨?_, ?_, fun _ => rfl⟩
        out8_nvidia_matmul := ⟨?_, ?_⟩
        out9_longdouble := ⟨u_pos, le_rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
          fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
        out10_lib_funcs := ?_
        out14_python_numpy_flint := ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
        out15_einsum3 := ?_ }
    · intro site N hN ys
      dsimp only [L, witnessLibs]
      split_ifs
      · exact ⟨leftSumTree hN ys, by rw [leftSumTree_leafVals], rfl⟩
      · exact ⟨rightSumTree hN ys, by rw [rightSumTree_leafVals], rfl⟩
    · intro site N hN ys
      dsimp only [L, witnessLibs]
      split_ifs
      · exact ⟨leftSumTree hN ys, by rw [leftSumTree_leafVals], rfl⟩
      · exact ⟨rightSumTree hN ys, by rw [rightSumTree_leafVals], rfl⟩
    · intro site N hN ys hNF
      dsimp only [L, witnessLibs]
      refine ⟨if site = 0 then (leftSumTree hN ys).evalRN M else (rightSumTree hN ys).evalRN M, ?_,
        by simp [hNF]⟩
      split_ifs
      · exact ⟨leftSumTree hN ys, by rw [leftSumTree_leafVals], rfl⟩
      · exact ⟨rightSumTree hN ys, by rw [rightSumTree_leafVals], rfl⟩
    · intro site N hN ys hNF
      dsimp only [L, witnessLibs]
      refine ⟨if site = 0 then (leftSumTree hN ys).evalRN M else (rightSumTree hN ys).evalRN M, ?_,
        by simp [hNF]⟩
      split_ifs
      · exact ⟨leftSumTree hN ys, by rw [leftSumTree_leafVals], rfl⟩
      · exact ⟨rightSumTree hN ys, by rw [rightSumTree_leafVals], rfl⟩
    · intro site N ys
      dsimp only [L, witnessLibs, IsVectorNormResult]
      by_cases hN : 0 < N
      · rw [dif_pos hN, dif_pos hN]
        refine ⟨if site = 0 then (leftSumTree hN (fun i => M.mul_rn (ys i) (ys i))).evalRN M
            else (rightSumTree hN (fun i => M.mul_rn (ys i) (ys i))).evalRN M, ?_, rfl⟩
        split_ifs
        · exact ⟨leftSumTree hN _, by rw [leftSumTree_leafVals], rfl⟩
        · exact ⟨rightSumTree hN _, by rw [rightSumTree_leafVals], rfl⟩
      · rw [dif_neg hN, dif_neg hN]
    · intro mid rad _ x hx
      dsimp only [L, witnessLibs]; linarith [(abs_le.mp hx).2]
    · intro y
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · dsimp only [L, witnessLibs]; simp only [id_eq, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt u_pos)) (abs_nonneg y)
      · dsimp only [L, witnessLibs]; simp only [id_eq, sub_self, abs_zero]
        exact zpow_nonneg (by norm_num) _
    · intro site N hN a b
      dsimp only [L, witnessLibs]
      split_ifs
      · exact ⟨leftDotTree hN a b, by rw [leftDotTree_leafPairs], rfl⟩
      · exact ⟨rightDotTree hN a b, by rw [rightDotTree_leafPairs], rfl⟩
    · intro site N hN a b
      have h2N : 0 < N + N := by omega
      have hZip : ∀ (f g : Fin N → Float64Val) (f' g' : Fin N → Float64Val),
          List.ofFn (fun i : Fin (N + N) => (Fin.append f f' i, Fin.append g g' i)) =
            (List.ofFn fun i => (f i, g i)) ++ (List.ofFn fun i => (f' i, g' i)) := by
        intro f g f' g'
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, List.getElem_append]
          split_ifs with h <;> (rw [List.length_ofFn] at h; simp [Fin.append, Fin.addCases, h])
      dsimp only [L, witnessLibs, IsMatmulComplexResult]
      split_ifs
      · exact ⟨⟨leftDotTree h2N _ _, by rw [leftDotTree_leafPairs, hZip], rfl⟩,
               ⟨leftDotTree h2N _ _, by rw [leftDotTree_leafPairs, hZip], rfl⟩⟩
      · exact ⟨⟨rightDotTree h2N _ _, by rw [rightDotTree_leafPairs, hZip], rfl⟩,
               ⟨rightDotTree h2N _ _, by rw [rightDotTree_leafPairs, hZip], rfl⟩⟩
    · intro x _
      dsimp only [L, witnessLibs]; simp only [id_eq, sub_self, abs_zero]
      exact mul_nonneg (le_of_lt u_pos) (abs_nonneg x)
    · refine ⟨fun _ x _ => by simp [L, witnessLibs],
        fun _ x => relErrBound_self 4 _ (by norm_num),
        fun _ x => relErrBound_self 4 _ (by norm_num),
        fun _ x => relErrBound_self 4 _ (by norm_num),
        fun _ x => relErrBound_self 4 _ (by norm_num),
        fun _ x _ => relErrBound_self 4 _ (by norm_num),
        fun _ x _ => relErrBound_self 4 _ (by norm_num),
        fun _ x _ => relErrBound_self 4 _ (by norm_num),
        fun _ x _ => relErrBound_self 4 _ (by norm_num),
        fun _ x _ => relErrBound_self 4 _ (by norm_num),
        fun _ y x => relErrBound_self 4 _ (by norm_num),
        fun site x y => relErrBound_site_rn_perturb M 4 le_rfl site _ (Real.sqrt_nonneg _),
        fun _ x y _ => relErrBound_self 4 _ (by norm_num),
        fun site x y => relErrBound_site_rn_perturb M 8 (by norm_num) site _ (Real.sqrt_nonneg _),
        fun _ x y _ => relErrBound_self 8 _ (by norm_num),
        fun _ x k _ => relErrBound_self 8 _ (by norm_num),
        fun _ x => relErrBound_self 8 _ (by norm_num),
        fun _ x => relErrBound_self 8 _ (by norm_num),
        fun _ x => relErrBound_self 8 _ (by norm_num),
        fun _ x _ => relErrBound_self 8 _ (by norm_num),
        fun _ x y _ => relErrBound_self 8 _ (by norm_num),
        fun _ x k _ => relErrBound_self 8 _ (by norm_num),
        fun _ z _ => complexRelErrBound_self 6 _ (by norm_num),
        fun _ z => complexRelErrBound_self 16 _ (by norm_num),
        ?_, ?_,
        fun _ z => complexRelErrBound_self 4 _ (by norm_num),
        fun _ z w => complexRelErrBound_self 4 _ (by norm_num),
        fun _ z w _ => complexRelErrBound_self 8 _ (by norm_num),
        fun _ z => ⟨fun hz => by simp [L, witnessLibs, hz],
          fun hne => by simp only [L, witnessLibs, hne, ↓reduceIte, sub_self, abs_zero]; linarith [u_pos]⟩⟩
      · intro _ z
        refine ⟨fun hz => ?_, fun _ _ => ?_⟩
        · have hzeq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
          rw [hzeq]; dsimp only [L, witnessLibs]
          rw [← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨relErrBound_self 4 _ (by norm_num), rfl⟩
        · dsimp only [L, witnessLibs]; simp only [sub_self, norm_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt u_pos)) (le_of_lt (Real.cosh_pos _))
      · intro _ z
        refine ⟨fun hz => ?_, fun _ _ => ?_⟩
        · have hzeq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
          rw [hzeq]; dsimp only [L, witnessLibs]
          rw [← Complex.ofReal_cos, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨relErrBound_self 4 _ (by norm_num), rfl⟩
        · dsimp only [L, witnessLibs]; simp only [sub_self, norm_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt u_pos)) (le_of_lt (Real.cosh_pos _))
    · intro n
      refine ⟨1, ?_, ?_, by simp [L, witnessLibs]⟩
      · have h1 : u < 1 := by norm_num [u]
        exact pow_le_one₀ (by linarith) (by linarith [u_pos])
      · have hpos : 0 < 1 - u := by
          have : u < 1 := by norm_num [u]
          linarith
        have hle1 : (1 - u) ^ (3 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hpos) (by linarith [u_pos])
        rw [zpow_neg, show ((3 : ℤ) : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
        exact (one_le_inv₀ (pow_pos hpos 3)).mpr hle1
    · intro v; simp only [L, witnessLibs, id_eq, sub_self, abs_zero]; positivity
    · intro _ x _ _; simp [L, witnessLibs]
    · intro site R S hR hS atRow V axRow
      dsimp only [L, witnessLibs, IsEinsum3Result]
      left
      refine ⟨fun i => if site = 0 then (leftDotTree hS (V i) axRow).evalRN M
          else (rightDotTree hS (V i) axRow).evalRN M, ?_, ?_⟩
      · intro i; split_ifs
        · exact ⟨leftDotTree hS (V i) axRow, by rw [leftDotTree_leafPairs], rfl⟩
        · exact ⟨rightDotTree hS (V i) axRow, by rw [rightDotTree_leafPairs], rfl⟩
      · split_ifs
        · exact ⟨leftDotTree hR atRow _, by rw [leftDotTree_leafPairs], rfl⟩
        · exact ⟨rightDotTree hR atRow _, by rw [rightDotTree_leafPairs], rfl⟩

  have h1_add_u : M.add_rn oneFloat64 (.finite u isFloat64_u) = oneFloat64 := by
    rw [M.add_rn_eq]; dsimp only [ieeeAdd, oneFloat64]; unfold roundRNVal
    rw [dif_pos (by rw [rn_one_add_u M]; exact isFloat64_one.2)]
    congr 1; exact rn_one_add_u M
  have hu_add_u : M.add_rn (.finite u isFloat64_u) (.finite u isFloat64_u) =
      .finite (2 * u) isFloat64_two_u := by
    rw [M.add_rn_eq]; dsimp only [ieeeAdd]
    rw [show u + u = 2 * u by ring]; exact roundRNVal_eq_of_isFloat64 M isFloat64_two_u
  have h1_add_2u : M.add_rn oneFloat64 (.finite (2 * u) isFloat64_two_u) =
      .finite (1 + 2 * u) isFloat64_one_add_two_u := by
    rw [M.add_rn_eq]; dsimp only [ieeeAdd, oneFloat64]
    exact roundRNVal_eq_of_isFloat64 M isFloat64_one_add_two_u
  have hmul_one : ∀ x hx, M.mul_rn (.finite x hx) oneFloat64 = .finite x hx := by
    intro x hx; rw [M.mul_rn_eq]; dsimp only [ieeeMul, oneFloat64]
    rw [mul_one]; exact roundRNVal_eq_of_isFloat64 M hx
  have hmul_one_l : ∀ x hx, M.mul_rn oneFloat64 (.finite x hx) = .finite x hx := by
    intro x hx; rw [M.mul_rn_eq]; dsimp only [ieeeMul, oneFloat64]
    rw [one_mul]; exact roundRNVal_eq_of_isFloat64 M hx
  have hleftSum : (leftSumTree (by decide : 0 < 3) xs).evalRN M = oneFloat64 := by
    change M.add_rn (M.add_rn oneFloat64 (.finite u isFloat64_u)) (.finite u isFloat64_u) = oneFloat64
    rw [h1_add_u, h1_add_u]
  have hrightSum : (rightSumTree (by decide : 0 < 3) xs).evalRN M =
      .finite (1 + 2 * u) isFloat64_one_add_two_u := by
    change M.add_rn oneFloat64 (M.add_rn (.finite u isFloat64_u) (.finite u isFloat64_u)) =
      .finite (1 + 2 * u) isFloat64_one_add_two_u
    rw [hu_add_u, h1_add_2u]
  have hleftDot : (leftDotTree (by decide : 0 < 3) xs ones).evalRN M = oneFloat64 := by
    change M.add_rn (M.add_rn (M.mul_rn oneFloat64 oneFloat64)
        (M.mul_rn (.finite u isFloat64_u) oneFloat64))
      (M.mul_rn (.finite u isFloat64_u) oneFloat64) = oneFloat64
    rw [show M.mul_rn oneFloat64 oneFloat64 = oneFloat64 from hmul_one 1 isFloat64_one,
      hmul_one, h1_add_u, h1_add_u]
  have hrightDot : (rightDotTree (by decide : 0 < 3) xs ones).evalRN M =
      .finite (1 + 2 * u) isFloat64_one_add_two_u := by
    change M.add_rn (M.mul_rn oneFloat64 oneFloat64)
      (M.add_rn (M.mul_rn (.finite u isFloat64_u) oneFloat64)
        (M.mul_rn (.finite u isFloat64_u) oneFloat64)) =
      .finite (1 + 2 * u) isFloat64_one_add_two_u
    rw [show M.mul_rn oneFloat64 oneFloat64 = oneFloat64 from hmul_one 1 isFloat64_one,
      hmul_one, hu_add_u, h1_add_2u]
  have hne_fin : oneFloat64 ≠ .finite (1 + 2 * u) isFloat64_one_add_two_u := by
    intro h; injection h with heq; linarith [u_pos]

  have hc27_sq : M.mul_rn c27 c27 = .finite (u / 2) isFloat64_half_u := by
    rw [M.mul_rn_eq]; dsimp only [ieeeMul, c27]
    have heq : (2 : ℝ) ^ (-27 : ℤ) * (2 : ℝ) ^ (-27 : ℤ) = u / 2 := by norm_num [u]
    rw [heq]; exact roundRNVal_eq_of_isFloat64 M isFloat64_half_u
  have h1_add_hu : M.add_rn oneFloat64 (.finite (u / 2) isFloat64_half_u) = oneFloat64 := by
    rw [M.add_rn_eq]; dsimp only [ieeeAdd, oneFloat64]; unfold roundRNVal
    rw [dif_pos (by rw [rn_one_add_half_u M]; exact isFloat64_one.2)]
    congr 1; exact rn_one_add_half_u M
  have hadd_hu : ∀ (k : ℕ) (hk : k ≤ 7),
      M.add_rn (.finite (u / 2) isFloat64_half_u)
        (.finite ((k : ℝ) * (u / 2)) (isFloat64_mul_half_u k (by omega))) =
      .finite (((k + 1 : ℕ) : ℝ) * (u / 2)) (isFloat64_mul_half_u (k + 1) (by omega)) := by
    intro k hk
    rw [M.add_rn_eq]; dsimp only [ieeeAdd]
    have heq : u / 2 + (k : ℝ) * (u / 2) = ((k + 1 : ℕ) : ℝ) * (u / 2) := by push_cast; ring
    rw [heq]; exact roundRNVal_eq_of_isFloat64 M (isFloat64_mul_half_u (k + 1) (by omega))
  have h1_add_7hu :
      M.add_rn oneFloat64 (.finite (((7 : ℕ) : ℝ) * (u / 2)) (isFloat64_mul_half_u 7 (by decide))) =
      .finite (1 + 4 * u) isFloat64_one_add_four_u := by
    rw [M.add_rn_eq]; dsimp only [ieeeAdd, oneFloat64]; unfold roundRNVal
    rw [show ((7 : ℕ) : ℝ) = (7 : ℝ) by norm_num]
    rw [dif_pos (by rw [rn_one_add_seven_half_u M]; exact isFloat64_one_add_four_u.2)]
    congr 1; exact rn_one_add_seven_half_u M
  have hvNorm_0 : L.vectorNorm 0 vNorm = oneFloat64 := by
    dsimp only [L, witnessLibs]
    rw [dif_pos (by decide : 0 < 8), if_pos rfl]
    change M.sqrt_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn
      (M.mul_rn oneFloat64 oneFloat64) (M.mul_rn c27 c27)) (M.mul_rn c27 c27))
      (M.mul_rn c27 c27)) (M.mul_rn c27 c27)) (M.mul_rn c27 c27))
      (M.mul_rn c27 c27)) (M.mul_rn c27 c27)) = oneFloat64
    rw [show M.mul_rn oneFloat64 oneFloat64 = oneFloat64 from hmul_one 1 isFloat64_one, hc27_sq]
    iterate 7 rw [h1_add_hu]
    rw [M.sqrt_rn_eq]; dsimp only [oneFloat64]; rw [if_pos (by norm_num), Real.sqrt_one]
    exact roundRNVal_eq_of_isFloat64 M isFloat64_one
  have hvNorm_1 : L.vectorNorm 1 vNorm =
      roundRNVal M.rn M.rn_mem (Real.sqrt (1 + 4 * u)) := by
    dsimp only [L, witnessLibs]
    rw [dif_pos (by decide : 0 < 8), if_neg one_ne_zero]
    change M.sqrt_rn (M.add_rn (M.mul_rn oneFloat64 oneFloat64)
      (M.add_rn (M.mul_rn c27 c27) (M.add_rn (M.mul_rn c27 c27)
      (M.add_rn (M.mul_rn c27 c27) (M.add_rn (M.mul_rn c27 c27)
      (M.add_rn (M.mul_rn c27 c27) (M.add_rn (M.mul_rn c27 c27)
        (M.mul_rn c27 c27)))))))) = _
    rw [show M.mul_rn oneFloat64 oneFloat64 = oneFloat64 from hmul_one 1 isFloat64_one, hc27_sq]
    have h2 : M.add_rn (.finite (u / 2) isFloat64_half_u) (.finite (u / 2) isFloat64_half_u) =
        .finite (((2 : ℕ) : ℝ) * (u / 2)) (isFloat64_mul_half_u 2 (by decide)) := by
      have h1 := hadd_hu 1 (by decide)
      simpa [Nat.cast_one, one_mul] using h1
    rw [h2, hadd_hu 2 (by decide), hadd_hu 3 (by decide), hadd_hu 4 (by decide),
      hadd_hu 5 (by decide), hadd_hu 6 (by decide), h1_add_7hu, M.sqrt_rn_eq]
    dsimp only
    rw [if_pos (by linarith [u_pos])]
  have hvNorm_ne : L.vectorNorm 0 vNorm ≠ L.vectorNorm 1 vNorm := by
    rw [hvNorm_0, hvNorm_1]
    set s := Real.sqrt (1 + 4 * u)
    have hs_gt : 1 + u < s := by
      have hu1 : u < 1 := by norm_num [u]
      have : (1 + u) ^ 2 < 1 + 4 * u := by nlinarith [u_pos]
      exact (Real.lt_sqrt (by linarith [u_pos])).mpr this
    have hs_lt : s < 1 + 2 * u := by
      have : 1 + 4 * u < (1 + 2 * u) ^ 2 := by nlinarith [u_pos]
      exact (Real.sqrt_lt' (by linarith [u_pos])).mpr this
    have hrn_ne : M.rn s ≠ 1 := by
      intro heq
      have hnear := M.rn_nearest s (1 + 2 * u) isFloat64_one_add_two_u.1
      rw [heq] at hnear
      rw [abs_of_neg (by linarith [u_pos] : 1 - s < 0),
          abs_of_pos (by linarith [hs_lt] : 1 + 2 * u - s > 0)] at hnear
      linarith
    intro h
    unfold roundRNVal at h
    split_ifs at h
    · injection h with heq; exact hrn_ne heq.symm
    · cases h
    · cases h

  have hsqrt34 : Real.sqrt ((3 : ℝ) ^ 2 + (4 : ℝ) ^ 2) = 5 := by norm_num
  have h5_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ 5 := by
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)
      _ = 1 := by simp
      _ ≤ 5 := by norm_num
  have hhyp0 : L.hypot 0 3 4 = 5 := by
    dsimp only [L, witnessLibs]; rw [hsqrt34, if_pos rfl]
    exact rn_eq_self_of_mem M (isFloat64_int (n := 5) (by norm_num)).1
  have hhyp1 : L.hypot 1 3 4 = 5 + 8 * u := by
    dsimp only [L, witnessLibs]; rw [hsqrt34, if_neg one_ne_zero, if_pos h5_ge]
    exact rn_five_add_ten_u M
  have hhypH0 : L.hypotHost 0 3 4 = 5 := hhyp0
  have hhypH1 : L.hypotHost 1 3 4 = 5 + 8 * u := hhyp1

  have hunder : M.rn ((2 : ℝ) ^ (-600 : ℤ) * (2 : ℝ) ^ (-600 : ℤ)) = 0 := by
    apply rn_eq_zero_of_abs_lt_half_etaMin M
    rw [abs_of_pos (mul_pos (zpow_pos (by norm_num) _) (zpow_pos (by norm_num) _))]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have heta : etaMin / 2 = (2 : ℝ) ^ (-1075 : ℤ) := by
      unfold etaMin
      rw [show (2 : ℝ) ^ (-1074 : ℤ) / 2 = (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) by
            rw [zpow_neg_one]; ring,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [heta]
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (-600 + -600 : ℤ) < -1075)
  have hvSmall_0 : L.vectorNorm 0 vSmall = zeroFloat64 := by
    dsimp only [L, witnessLibs]
    rw [dif_pos (by decide : 0 < 1), if_pos rfl]
    change M.sqrt_rn (M.mul_rn (.finite ((2 : ℝ) ^ (-600 : ℤ)) isFloat64_pow2_neg600)
      (.finite ((2 : ℝ) ^ (-600 : ℤ)) isFloat64_pow2_neg600)) = zeroFloat64
    rw [M.mul_rn_eq]; dsimp only [ieeeMul]
    have hz : roundRNVal M.rn M.rn_mem ((2 : ℝ) ^ (-600 : ℤ) * (2 : ℝ) ^ (-600 : ℤ)) = zeroFloat64 := by
      unfold roundRNVal; rw [dif_pos (by rw [hunder, abs_zero]; exact le_of_lt omegaMax_pos)]
      simp only [zeroFloat64, hunder]
    rw [hz, M.sqrt_rn_eq]; dsimp only [zeroFloat64]
    rw [if_pos le_rfl, Real.sqrt_zero]; exact roundRNVal_eq_of_isFloat64 M isFloat64_zero

  have hv34_0 : L.vectorNorm 0 v34 = .finite 5 (isFloat64_int (by norm_num)) := by
    dsimp only [L, witnessLibs]
    rw [dif_pos (by decide : 0 < 2), if_pos rfl]
    change M.sqrt_rn (M.add_rn
      (M.mul_rn (.finite 3 (isFloat64_int (by norm_num))) (.finite 3 (isFloat64_int (by norm_num))))
      (M.mul_rn (.finite 4 (isFloat64_int (by norm_num))) (.finite 4 (isFloat64_int (by norm_num))))) = _
    have h9 : M.mul_rn (.finite 3 (isFloat64_int (by norm_num)))
        (.finite 3 (isFloat64_int (by norm_num))) = .finite 9 (isFloat64_int (by norm_num)) := by
      rw [M.mul_rn_eq]; dsimp only [ieeeMul]
      rw [show (3 : ℝ) * 3 = 9 by norm_num]
      exact roundRNVal_eq_of_isFloat64 M (isFloat64_int (n := 9) (by norm_num))
    have h16 : M.mul_rn (.finite 4 (isFloat64_int (by norm_num)))
        (.finite 4 (isFloat64_int (by norm_num))) = .finite 16 (isFloat64_int (by norm_num)) := by
      rw [M.mul_rn_eq]; dsimp only [ieeeMul]
      rw [show (4 : ℝ) * 4 = 16 by norm_num]
      exact roundRNVal_eq_of_isFloat64 M (isFloat64_int (n := 16) (by norm_num))
    have h25 : M.add_rn (.finite 9 (isFloat64_int (by norm_num)))
        (.finite 16 (isFloat64_int (by norm_num))) = .finite 25 (isFloat64_int (by norm_num)) := by
      rw [M.add_rn_eq]; dsimp only [ieeeAdd]
      rw [show (9 : ℝ) + 16 = 25 by norm_num]
      exact roundRNVal_eq_of_isFloat64 M (isFloat64_int (n := 25) (by norm_num))
    rw [h9, h16, h25, M.sqrt_rn_eq]
    dsimp only
    rw [if_pos (by norm_num), show Real.sqrt 25 = 5 by norm_num]
    exact roundRNVal_eq_of_isFloat64 M (isFloat64_int (n := 5) (by norm_num))
  refine ⟨hOut, ?_, ?_, ?_, ?_, hvNorm_ne,
    hhyp0, hhyp1, by rw [hhyp0, hhyp1]; linarith [u_pos],
    hhypH0, hhypH1, by rw [hhypH0, hhypH1]; linarith [u_pos],
    hunder, hvSmall_0, hOut.out6_torch_numpy.2.2.2.2.2.2.2 0 1 vSmall,
    rfl, ne_of_gt (Real.cosh_pos 1),
    csqrtExact_neg_one, by dsimp only [L, witnessLibs]; rw [csqrtExact_neg_one]; exact Complex.I_ne_zero,
    hv34_0, by rw [hv34_0]; intro h; injection h with heq; norm_num at heq⟩
  · dsimp only [L, witnessLibs]; rw [if_pos rfl, if_neg one_ne_zero, hleftSum, hrightSum]; exact hne_fin
  · dsimp only [L, witnessLibs]; rw [if_pos rfl, if_neg one_ne_zero, hleftSum, hrightSum]; exact hne_fin
  · dsimp only [L, witnessLibs]; rw [if_pos rfl, if_neg one_ne_zero, hleftDot, hrightDot]; exact hne_fin
  · dsimp only [L, witnessLibs]
    rw [if_pos rfl, if_neg one_ne_zero]
    change M.mul_rn oneFloat64 ((leftDotTree (by decide : 0 < 3) xs ones).evalRN M) ≠
      M.mul_rn oneFloat64 ((rightDotTree (by decide : 0 < 3) xs ones).evalRN M)
    rw [hleftDot, hrightDot,
      show M.mul_rn oneFloat64 oneFloat64 = oneFloat64 from hmul_one 1 isFloat64_one, hmul_one_l]
    exact hne_fin

end OutsideFactsV4

def OUTSIDE_V4_TO_V3_EXCEPT_NORM : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV4) (s : ℕ),
    OutsideFactsV4 M L →
    ∃ L3 : ArithLibsV3,
      L3.sqrt_ru = L.sqrt_ru ∧
      L3.add_rd = L.add_rd ∧
      L3.floatOfRat = L.floatOfRat ∧
      L3.intDivFloat = L.intDivFloat ∧
      L3.hostAdd = L.hostAdd ∧
      L3.hostSub = L.hostSub ∧
      L3.hostMul = L.hostMul ∧
      L3.hostDiv = L.hostDiv ∧
      L3.hostSqrt = L.hostSqrt ∧
      L3.divCardScalar = L.divCardScalar ∧
      L3.divScalarCard = L.divScalarCard ∧
      L3.cdivReal = L.cdivReal ∧
      (∀ (site N : ℕ) (hN : 0 < N) (xs : Fin N → Float64Val),
        L3.reduceSumCard site hN xs = L.reduceSumCard site hN xs) ∧
      (∀ (site N : ℕ) (hN : 0 < N) (xs : Fin N → Float64Val),
        L3.reduceSumHost site hN xs = L.reduceSumHost site hN xs) ∧
      (∀ (site N : ℕ) (hN : 0 < N) (xs : Fin N → Float64Val),
        L3.meanCard site hN xs = L.meanCard site hN xs) ∧
      (∀ (site N : ℕ) (hN : 0 < N) (xs : Fin N → Float64Val),
        L3.meanHost site hN xs = L.meanHost site hN xs) ∧
      L3.arbUpper = L.arbUpper ∧
      L3.arbFloat = L.arbFloat ∧
      L3.arfGetD = L.arfGetD ∧
      (∀ (site N : ℕ) (hN : 0 < N) (a b : Fin N → Float64Val),
        L3.matmulRealEntry site hN a b = L.matmulRealEntry site hN a b) ∧
      (∀ (site N : ℕ) (hN : 0 < N) (a b : Fin N → Float64Val × Float64Val),
        L3.matmulComplexEntry site hN a b = L.matmulComplexEntry site hN a b) ∧
      L3.uLD = L.uLD ∧
      L3.rnLD = L.rnLD ∧
      L3.ldAdd = L.ldAdd ∧
      L3.ldSub = L.ldSub ∧
      L3.ldMul = L.ldMul ∧
      L3.ldDiv = L.ldDiv ∧
      L3.ldOfFloat64 = L.ldOfFloat64 ∧
      L3.ldToFloat64 = L.ldToFloat64 ∧
      L3.mathCos = L.mathCos s ∧
      L3.sin = L.sin s ∧
      L3.cos = L.cos s ∧
      L3.tan = L.tan s ∧
      L3.exp = L.exp s ∧
      L3.cosh = L.cosh s ∧
      L3.log = L.log s ∧
      L3.log1p = L.log1p s ∧
      L3.acos = L.acos s ∧
      L3.asin = L.asin s ∧
      L3.atan2 = L.atan2 s ∧
      L3.hypot = L.hypot s ∧
      L3.pow = L.pow s ∧
      L3.hypotHost = L.hypotHost s ∧
      L3.powHost = L.powHost s ∧
      L3.powIntHost = L.powIntHost s ∧
      L3.sinCard = L.sinCard s ∧
      L3.cosCard = L.cosCard s ∧
      L3.expCard = L.expCard s ∧
      L3.log1pCard = L.log1pCard s ∧
      L3.powCard = L.powCard s ∧
      L3.powIntCard = L.powIntCard s ∧
      L3.cexp = L.cexp s ∧
      L3.csin = L.csin s ∧
      L3.ccos = L.ccos s ∧
      L3.csqrt = L.csqrt s ∧
      L3.cmul = L.cmul s ∧
      L3.cdiv = L.cdiv s ∧
      L3.cangle = L.cangle s ∧
      L3.npSquare = L.npSquare ∧
      L3.npNegOnePow = L.npNegOnePow ∧
      L3.flintIntToFloat = L.flintIntToFloat ∧
      L3.fmt17e = L.fmt17e ∧
      L3.log2Card = L.log2Card s ∧
      (∀ (site R S : ℕ) (hR : 0 < R) (hS : 0 < S)
        (atRow : Fin R → Float64Val) (V : Fin R → Fin S → Float64Val) (axRow : Fin S → Float64Val),
        L3.einsum3Entry site hR hS atRow V axRow = L.einsum3Entry site hR hS atRow V axRow) ∧
      OutsideFactsV3 M L3

def OUTSIDE_V4_TO_OLD : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV4), OutsideFactsV4 M L → OutsideFacts M

def OUTSIDE_V4_WITNESS : Prop :=
  ∃ (M : ArithModel) (L : ArithLibsV4), OutsideFactsV4 M L

end NSOrbit
