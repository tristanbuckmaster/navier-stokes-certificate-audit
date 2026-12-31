import NSOrbit.Statements.OutsideFactsV4

open scoped BigOperators Classical

namespace NSOrbit

namespace OutsideFactsV5

open NSOrbit.OutsideFactsV2
  (isFloat64_one oneFloat64 addRD SumTree leafPairs RelErrBound ComplexRelErrBound)
open NSOrbit.OutsideFactsV3
  (csqrtExact IsSumTreeResult IsMeanCardResult IsMeanHostResult
   IsMatmulRealResult IsMatmulComplexResult IsEinsum3Result
   leftSumTree rightSumTree leftDotTree rightDotTree
   leftSumTree_leafVals rightSumTree_leafVals leftDotTree_leafPairs rightDotTree_leafPairs)
open NSOrbit.OutsideFactsV4 (isFloat64_zero zeroFloat64)

def IsVectorNormResult (M : ArithModel) {N : ℕ} (xs : Fin N → Float64Val) (r : Float64Val) :
    Prop :=
  if _hN : 0 < N then
    ∃ s : Float64Val,
      IsMatmulRealResult M xs xs s ∧
      r = M.sqrt_rn s
  else
    r = zeroFloat64

def fusedDotTreeAux : ∀ {n : ℕ}, (Fin (n + 1) → Float64Val) → (Fin (n + 1) → Float64Val) → DotTree
  | 0, a, b => .prod (a 0) (b 0)
  | n + 1, a, b => .fma (a 0) (b 0)
      (fusedDotTreeAux (fun i : Fin (n + 1) => a i.succ) (fun i : Fin (n + 1) => b i.succ))

def fusedDotTree {N : ℕ} (hN : 0 < N) (a b : Fin N → Float64Val) : DotTree :=
  fusedDotTreeAux
    (fun i : Fin ((N - 1) + 1) => a (i.cast (Nat.sub_add_cancel hN)))
    (fun i : Fin ((N - 1) + 1) => b (i.cast (Nat.sub_add_cancel hN)))

lemma fusedDotTreeAux_leafPairs :
    ∀ {n : ℕ} (a b : Fin (n + 1) → Float64Val),
      leafPairs (fusedDotTreeAux a b) = List.ofFn (fun i => (a i, b i))
  | 0, a, b => by simp [fusedDotTreeAux, leafPairs, List.ofFn_succ]
  | n + 1, a, b => by
      simp only [fusedDotTreeAux, leafPairs, fusedDotTreeAux_leafPairs, List.ofFn_succ]

lemma fusedDotTree_leafPairs {N : ℕ} (hN : 0 < N) (a b : Fin N → Float64Val) :
    leafPairs (fusedDotTree hN a b) = List.ofFn (fun i => (a i, b i)) := by
  unfold fusedDotTree
  rw [fusedDotTreeAux_leafPairs]
  apply List.ext_getElem
  · simp [Nat.sub_add_cancel hN]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, Fin.cast]

end OutsideFactsV5

structure ArithLibsV5 where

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

structure OutsideFactsV5 (M : ArithModel) (L : ArithLibsV5) : Prop where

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
      OutsideFactsV5.IsVectorNormResult M xs (L.vectorNorm site xs))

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
      (y = 0 ∧ x < 0 →
        OutsideFactsV2.RelErrBound 4 Real.pi (L.atan2 site y x) ∨
        OutsideFactsV2.RelErrBound 4 (-Real.pi) (L.atan2 site y x)) ∧
      (¬(y = 0 ∧ x < 0) →
        OutsideFactsV2.RelErrBound 4 (Complex.arg ⟨x, y⟩) (L.atan2 site y x))) ∧
    (∀ (site : ℕ) (x y : ℝ),
      OutsideFactsV2.RelErrBound 4 (Real.sqrt (x ^ 2 + y ^ 2)) (L.hypot site x y)) ∧
    (∀ (site : ℕ) (x y : ℝ), 0 < x →
      OutsideFactsV2.RelErrBound 4 (x ^ y) (L.pow site x y)) ∧
    (∀ (site : ℕ) (y : ℝ), 0 < y → L.pow site 0 y = 0) ∧
    (∀ (site : ℕ) (x y : ℝ),
      OutsideFactsV2.RelErrBound 8 (Real.sqrt (x ^ 2 + y ^ 2)) (L.hypotHost site x y)) ∧
    (∀ (site : ℕ) (x y : ℝ), 0 < x →
      OutsideFactsV2.RelErrBound 8 (x ^ y) (L.powHost site x y)) ∧
    (∀ (site : ℕ) (y : ℝ), 0 < y → L.powHost site 0 y = 0) ∧
    (∀ (site : ℕ) (x : ℝ) (k : ℤ), (x ≠ 0 ∨ 0 ≤ k) → |k| ≤ (2 : ℤ) ^ 53 →
      OutsideFactsV2.RelErrBound 8 (x ^ k) (L.powIntHost site x k)) ∧
    (∀ (site : ℕ) (x : ℝ), OutsideFactsV2.RelErrBound 8 (Real.sin x) (L.sinCard site x)) ∧
    (∀ (site : ℕ) (x : ℝ), OutsideFactsV2.RelErrBound 8 (Real.cos x) (L.cosCard site x)) ∧
    (∀ (site : ℕ) (x : ℝ), OutsideFactsV2.RelErrBound 8 (Real.exp x) (L.expCard site x)) ∧
    (∀ (site : ℕ) (x : ℝ), -1 < x →
      OutsideFactsV2.RelErrBound 8 (Real.log (1 + x)) (L.log1pCard site x)) ∧
    (∀ (site : ℕ) (x y : ℝ), 0 < x →
      OutsideFactsV2.RelErrBound 8 (x ^ y) (L.powCard site x y)) ∧
    (∀ (site : ℕ) (y : ℝ), 0 < y → L.powCard site 0 y = 0) ∧
    (∀ (site : ℕ) (x : ℝ) (k : ℤ), (x ≠ 0 ∨ 0 ≤ k) → |k| ≤ (2 : ℤ) ^ 53 →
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
      (z.im = 0 ∧ z.re < 0 →
        OutsideFactsV2.ComplexRelErrBound 4 (OutsideFactsV3.csqrtExact z) (L.csqrt site z) ∨
        OutsideFactsV2.ComplexRelErrBound 4 (-OutsideFactsV3.csqrtExact z) (L.csqrt site z)) ∧
      (¬(z.im = 0 ∧ z.re < 0) →
        OutsideFactsV2.ComplexRelErrBound 4 (OutsideFactsV3.csqrtExact z) (L.csqrt site z))) ∧
    (∀ (site : ℕ) (z w : ℂ),
      OutsideFactsV2.ComplexRelErrBound 4 (z * w) (L.cmul site z w)) ∧
    (∀ (site : ℕ) (z w : ℂ),
      (z = 0 ∨ ((2 : ℝ) ^ (-500 : ℤ) ≤ ‖z‖ ∧ ‖z‖ ≤ (2 : ℝ) ^ (500 : ℤ))) →
      (2 : ℝ) ^ (-500 : ℤ) ≤ ‖w‖ → ‖w‖ ≤ (2 : ℝ) ^ (500 : ℤ) →
      OutsideFactsV2.ComplexRelErrBound 8 (z / w) (L.cdiv site z w)) ∧
    (∀ (site : ℕ) (z : ℂ),
      (z = 0 → L.cangle site z = 0) ∧
      (z.im = 0 ∧ z.re < 0 →
        OutsideFactsV2.RelErrBound 4 Real.pi (L.cangle site z) ∨
        OutsideFactsV2.RelErrBound 4 (-Real.pi) (L.cangle site z)) ∧
      (¬(z.im = 0 ∧ z.re < 0) →
        OutsideFactsV2.RelErrBound 4 (Complex.arg z) (L.cangle site z)))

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

namespace OutsideFactsV5

open NSOrbit.OutsideFactsV2 (isFloat64_one oneFloat64 addRD SumTree leafPairs RelErrBound ComplexRelErrBound)
open NSOrbit.OutsideFactsV3
  (csqrtExact IsSumTreeResult IsMeanCardResult IsMeanHostResult
   IsMatmulRealResult IsMatmulComplexResult IsEinsum3Result
   leftSumTree rightSumTree leftDotTree rightDotTree
   leftSumTree_leafVals rightSumTree_leafVals leftDotTree_leafPairs rightDotTree_leafPairs)
open NSOrbit.OutsideFactsV4 (isFloat64_zero zeroFloat64)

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

private lemma isFloat64_one_add_two_u : IsFloat64 (1 + 2 * u) := by
  refine ⟨⟨(2 : ℤ) ^ 52 + 1, -52, by norm_num, by norm_num, by norm_num [u]⟩, ?_⟩
  rw [abs_of_pos (by linarith [u_pos])]
  exact le_omegaMax_of_le_two_pow_1023 (le_trans (by norm_num [u] : 1 + 2 * u ≤ 2) (by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by simp
      _ ≤ (2 : ℝ) ^ (1023 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 1023)))

private lemma isFloat64_pow2_neg600 : IsFloat64 ((2 : ℝ) ^ (-600 : ℤ)) :=
  isFloat64_pow2 (by norm_num) (by norm_num)

private lemma isFloat64_dyadic (m e : ℤ) (hm : |m| ≤ (2 : ℤ) ^ 53 - 1) (he : -1074 ≤ e)
    (hbd : |(m : ℝ) * (2 : ℝ) ^ e| ≤ 2) :
    IsFloat64 ((m : ℝ) * (2 : ℝ) ^ e) :=
  ⟨⟨m, e, hm, he, rfl⟩, le_omegaMax_of_le_two_pow_1023 (le_trans hbd (by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by simp
      _ ≤ (2 : ℝ) ^ (1023 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 1023)))⟩

private noncomputable def fA : ℝ := (((2 : ℤ) ^ 52 + 3 * (2 : ℤ) ^ 24 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ)
private noncomputable def fB : ℝ := (3 : ℝ) * (2 : ℝ) ^ (-28 : ℤ)
private noncomputable def fB2 : ℝ := (9 : ℝ) * (2 : ℝ) ^ (-56 : ℤ)
private noncomputable def fS1 : ℝ := (((2 : ℤ) ^ 52 + 3 * (2 : ℤ) ^ 25 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ)
private noncomputable def fS2 : ℝ := (((2 : ℤ) ^ 52 + 3 * (2 : ℤ) ^ 25 + 2 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ)
private noncomputable def fR1 : ℝ := (((2 : ℤ) ^ 52 + 3 * (2 : ℤ) ^ 24 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ)

private lemma isFloat64_fA : IsFloat64 fA :=
  isFloat64_dyadic _ _ (by norm_num) (by norm_num) (by norm_num [fA])

private lemma isFloat64_fB : IsFloat64 fB :=
  isFloat64_dyadic 3 (-28) (by norm_num) (by norm_num) (by norm_num)

private lemma isFloat64_fB2 : IsFloat64 fB2 :=
  isFloat64_dyadic 9 (-56) (by norm_num) (by norm_num) (by norm_num)

private lemma isFloat64_fS1 : IsFloat64 fS1 :=
  isFloat64_dyadic _ _ (by norm_num) (by norm_num) (by norm_num [fS1])

private lemma isFloat64_fS2 : IsFloat64 fS2 :=
  isFloat64_dyadic _ _ (by norm_num) (by norm_num) (by norm_num [fS2])

private lemma isFloat64_fR1 : IsFloat64 fR1 :=
  isFloat64_dyadic _ _ (by norm_num) (by norm_num) (by norm_num [fR1])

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
        _ ≤ |(m : ℝ)| * (2 : ℝ) ^ e :=
            mul_le_mul hm1 he1 (by unfold etaMin; positivity) (by positivity)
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
      exact le_trans
        (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (le_of_lt hpe_pos))
        hhalf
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
    (he : -1074 ≤ e) (hlo : (2 : ℤ) ^ 52 + 1 ≤ q) (hhi : q ≤ (2 : ℤ) ^ 53 - 1)
    (hxl : ((q : ℝ) - 1 / 2) * (2 : ℝ) ^ e < x)
    (hxu : x < ((q : ℝ) + 1 / 2) * (2 : ℝ) ^ e) :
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
          have hlt_q : ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (e - 1) ≤
              ((q - 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := by
            have h1 : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 1) = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ e := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; omega
            have h2 : (2 : ℝ) ^ (52 : ℤ) ≤ ((q - 1 : ℤ) : ℝ) := by
              have : (((2 : ℤ) ^ 52 : ℤ) : ℝ) ≤ ((q - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ^ 52 ≤ q - 1)
              norm_num at this ⊢; exact this
            calc ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (e - 1)
                ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 1) :=
                  mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg (by norm_num) _)
              _ = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ e := h1
              _ ≤ ((q - 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right h2 (le_of_lt hpe)
          linarith [hy_eq]
      have hy_le' : y ≤ (q : ℝ) * (2 : ℝ) ^ e - (2 : ℝ) ^ e := by
        have h1 : (q : ℝ) - 1 = ((q - 1 : ℤ) : ℝ) := by push_cast; rfl
        calc y ≤ ((q - 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := hy_le
          _ = ((q : ℝ) - 1) * (2 : ℝ) ^ e := by rw [h1]
          _ = (q : ℝ) * (2 : ℝ) ^ e - (2 : ℝ) ^ e := by ring
      have hcx : |c - x| < (1 / 2) * (2 : ℝ) ^ e := by
        rw [abs_lt]; constructor <;> simp only [c] <;> linarith
      have hyx : (1 / 2) * (2 : ℝ) ^ e < |y - x| := by
        rw [abs_of_neg (by linarith : y - x < 0)]; linarith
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
              have : (((2 : ℤ) ^ 52 : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ^ 52 ≤ q)
              norm_num at this ⊢; exact this
            calc ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (e - 1)
                < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 1) :=
                  mul_lt_mul_of_pos_right (by linarith) (zpow_pos (by norm_num) _)
              _ = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ e := h1
              _ ≤ (q : ℝ) * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right h2 (le_of_lt hpe)
          linarith [hy_eq]
      have hy_ge' : (q : ℝ) * (2 : ℝ) ^ e + (2 : ℝ) ^ e ≤ y := by
        have h1 : (q : ℝ) + 1 = ((q + 1 : ℤ) : ℝ) := by push_cast; rfl
        calc (q : ℝ) * (2 : ℝ) ^ e + (2 : ℝ) ^ e
            = ((q : ℝ) + 1) * (2 : ℝ) ^ e := by ring
          _ = ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := by rw [h1]
          _ ≤ y := hy_ge
      have hcx : |c - x| < (1 / 2) * (2 : ℝ) ^ e := by
        rw [abs_lt]; constructor <;> simp only [c] <;> linarith
      have hyx : (1 / 2) * (2 : ℝ) ^ e < |y - x| := by
        rw [abs_of_pos (by linarith : 0 < y - x)]; linarith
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

private lemma rn_five_add_ten_u (M : ArithModel) : M.rn (5 * (1 + 2 * u)) = 5 + 8 * u := by
  have h := rn_eq_grid_strict M (e := -50) (q := 5 * (2 : ℤ) ^ 50 + 1) (x := 5 * (1 + 2 * u))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [u]) (by norm_num [u])
  rw [h]; norm_num [u]

private lemma rn_fA_sq (M : ArithModel) : M.rn (fA * fA) = fS1 :=
  rn_eq_grid_strict M (e := -52) (q := (2 : ℤ) ^ 52 + 3 * (2 : ℤ) ^ 25 + 1) (x := fA * fA)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [fA]) (by norm_num [fA])

private lemma rn_fS1_add_fB2 (M : ArithModel) : M.rn (fS1 + fB2) = fS2 :=
  rn_eq_grid_strict M (e := -52) (q := (2 : ℤ) ^ 52 + 3 * (2 : ℤ) ^ 25 + 2) (x := fS1 + fB2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [fS1, fB2]) (by norm_num [fS1, fB2])

private lemma rn_fA_sq_add_fB2 (M : ArithModel) : M.rn (fA * fA + fB2) = fS1 :=
  rn_eq_grid_strict M (e := -52) (q := (2 : ℤ) ^ 52 + 3 * (2 : ℤ) ^ 25 + 1) (x := fA * fA + fB2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [fA, fB2]) (by norm_num [fA, fB2])

private lemma rn_sqrt_fS1 (M : ArithModel) : M.rn (Real.sqrt fS1) = fA := by
  refine rn_eq_grid_strict M (e := -52) (q := (2 : ℤ) ^ 52 + 3 * (2 : ℤ) ^ 24)
    (x := Real.sqrt fS1) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · rw [Real.lt_sqrt (by norm_num)]; norm_num [fS1]
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num [fS1]

private lemma rn_sqrt_fS2 (M : ArithModel) : M.rn (Real.sqrt fS2) = fR1 := by
  refine rn_eq_grid_strict M (e := -52) (q := (2 : ℤ) ^ 52 + 3 * (2 : ℤ) ^ 24 + 1)
    (x := Real.sqrt fS2) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · rw [Real.lt_sqrt (by norm_num)]; norm_num [fS2]
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num [fS2]

private lemma sumTree_perm_pair {t : SumTree} {x y : Float64Val}
    (hp : t.leafVals.Perm [x, y]) :
    t = .add (.leaf x) (.leaf y) ∨ t = .add (.leaf y) (.leaf x) := by
  cases t with
  | leaf z =>
      have hlen := hp.length_eq
      simp [SumTree.leafVals] at hlen
  | add t₁ t₂ =>
      have hlen_pos : ∀ s : SumTree, 1 ≤ s.leafVals.length := by
        intro s; induction s with
        | leaf _ => simp [SumTree.leafVals]
        | add a b iha ihb => simp [SumTree.leafVals]; omega
      have hsum : t₁.leafVals.length + t₂.leafVals.length = 2 := by
        have := hp.length_eq; simpa [SumTree.leafVals] using this
      have h1 : t₁.leafVals.length = 1 := by have := hlen_pos t₁; have := hlen_pos t₂; omega
      have h2 : t₂.leafVals.length = 1 := by omega
      cases t₁ with
      | add a b => have := hlen_pos a; have := hlen_pos b; simp [SumTree.leafVals] at h1; omega
      | leaf u₁ =>
          cases t₂ with
          | add a b => have := hlen_pos a; have := hlen_pos b; simp [SumTree.leafVals] at h2; omega
          | leaf u₂ =>
              simp only [SumTree.leafVals, List.singleton_append] at hp
              have hmem₁ : u₁ ∈ ([x, y] : List Float64Val) := hp.subset (by simp)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem₁
              rcases hmem₁ with h₁ | h₁
              · rw [h₁] at hp ⊢
                have hp' : [u₂].Perm [y] := (List.perm_cons x).mp hp
                rw [List.singleton_inj.mp (List.perm_singleton.mp hp')]; left; rfl
              · rw [h₁] at hp ⊢
                have hp' : [u₂].Perm [x] :=
                  (List.perm_cons y).mp (hp.trans (List.Perm.swap x y []).symm)
                rw [List.singleton_inj.mp (List.perm_singleton.mp hp')]; right; rfl

private lemma relErrBound_self (k x : ℝ) (hk : 0 ≤ k) : RelErrBound k x x :=
  ⟨fun hx => hx, fun _ _ => by
      simp only [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hk (le_of_lt u_pos)) (abs_nonneg x),
    fun _ hlt => lt_trans hlt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num))⟩

private lemma relErrBound_mul_one_add_two_u (k x : ℝ) (hk : 2 ≤ k) :
    RelErrBound k x (x * (1 + 2 * u)) :=
  ⟨fun hx => by simp [hx],
    fun _ _ => by
      rw [show x * (1 + 2 * u) - x = 2 * u * x by ring, abs_mul,
        abs_of_pos (by linarith [u_pos] : 0 < 2 * u)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk (le_of_lt u_pos)) (abs_nonneg x),
    fun _ hlt => by
      rw [abs_mul, abs_of_pos (by linarith [u_pos] : 0 < 1 + 2 * u)]
      have h1 : 1 + 2 * u ≤ 2 := by norm_num [u]
      have hlim : (2 : ℝ) ^ (-1022 : ℤ) * 2 < (2 : ℝ) ^ (-1000 : ℤ) := by
        rw [show (2 : ℝ) ^ (-1022 : ℤ) * 2 = (2 : ℝ) ^ (-1021 : ℤ) by
          rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
        exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)
      calc |x| * (1 + 2 * u) ≤ |x| * 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
        _ < (2 : ℝ) ^ (-1022 : ℤ) * 2 := by linarith
        _ < (2 : ℝ) ^ (-1000 : ℤ) := hlim⟩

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

private lemma complexRelErrBound_mul_one_add_two_u (k : ℝ) (z : ℂ) (hk : 2 ≤ k) :
    ComplexRelErrBound k z (z * ((1 + 2 * u : ℝ) : ℂ)) :=
  ⟨fun hz => by simp [hz],
    fun _ _ => by
      rw [show z * ((1 + 2 * u : ℝ) : ℂ) - z = z * ((2 * u : ℝ) : ℂ) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [u_pos] : 0 < 2 * u)]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk (le_of_lt u_pos)) (norm_nonneg z),
    fun _ hlt => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [u_pos] : 0 < 1 + 2 * u)]
      have h1 : 1 + 2 * u ≤ 2 := by norm_num [u]
      have hlim : (2 : ℝ) ^ (-1022 : ℤ) * 2 < (2 : ℝ) ^ (-1000 : ℤ) := by
        rw [show (2 : ℝ) ^ (-1022 : ℤ) * 2 = (2 : ℝ) ^ (-1021 : ℤ) by
          rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
        exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)
      calc ‖z‖ * (1 + 2 * u) ≤ ‖z‖ * 2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg z)
        _ < (2 : ℝ) ^ (-1022 : ℤ) * 2 := by linarith
        _ < (2 : ℝ) ^ (-1000 : ℤ) := hlim⟩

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

noncomputable def witnessLibsV5 (M : ArithModel) : ArithLibsV5 where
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
  cdivReal := fun p b =>
    (M.mul_rn p.1 (M.div_rn oneFloat64 b), M.mul_rn p.2 (M.div_rn oneFloat64 b))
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
      let s :=
        if site = 0 then (leftSumTree hN (fun i => M.mul_rn (xs i) (xs i))).evalRN M
        else (fusedDotTree hN xs xs).evalRN M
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
  atan2 := fun site y x =>
    if site ≠ 0 ∧ y = 0 ∧ x < 0 then -Real.pi else Complex.arg ⟨x, y⟩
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
  csqrt := fun site z =>
    if site ≠ 0 ∧ z.im = 0 ∧ z.re < 0 then -csqrtExact z else csqrtExact z
  cmul := fun _ => (· * ·)
  cdiv := fun site z w =>
    if site = 0 then z / w
    else if (z = 0 ∨ ((2 : ℝ) ^ (-500 : ℤ) ≤ ‖z‖ ∧ ‖z‖ ≤ (2 : ℝ) ^ (500 : ℤ))) ∧
            ((2 : ℝ) ^ (-500 : ℤ) ≤ ‖w‖ ∧ ‖w‖ ≤ (2 : ℝ) ^ (500 : ℤ))
      then (z / w) * ((1 + 2 * u : ℝ) : ℂ)
      else 0
  cangle := fun site z =>
    if z = 0 then 0
    else if site = 0 then Complex.arg z
    else if z.im = 0 ∧ z.re < 0 then -Real.pi
    else Complex.arg z * (1 + 2 * u)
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
    let L := witnessLibsV5 M
    let xs : Fin 3 → Float64Val := ![oneFloat64, .finite u isFloat64_u, .finite u isFloat64_u]
    let ones : Fin 3 → Float64Val := ![oneFloat64, oneFloat64, oneFloat64]
    let vFused : Fin 2 → Float64Val := ![.finite fA isFloat64_fA, .finite fB isFloat64_fB]
    let vSmall : Fin 1 → Float64Val := ![.finite ((2 : ℝ) ^ (-600 : ℤ)) isFloat64_pow2_neg600]
    let v34 : Fin 2 → Float64Val :=
      ![.finite 3 (isFloat64_int (by norm_num)), .finite 4 (isFloat64_int (by norm_num))]
    OutsideFactsV5 M L ∧
    L.vectorNorm 0 vFused = .finite fR1 isFloat64_fR1 ∧
    L.vectorNorm 1 vFused = .finite fA isFloat64_fA ∧
    L.vectorNorm 0 vFused ≠ L.vectorNorm 1 vFused ∧
    IsVectorNormResult M vFused (L.vectorNorm 1 vFused) ∧
    ¬ OutsideFactsV4.IsVectorNormResult M vFused (L.vectorNorm 1 vFused) ∧
    L.reduceSumCard 0 (by decide) xs ≠ L.reduceSumCard 1 (by decide) xs ∧
    L.reduceSumHost 0 (by decide) xs ≠ L.reduceSumHost 1 (by decide) xs ∧
    L.matmulRealEntry 0 (by decide) xs ones ≠ L.matmulRealEntry 1 (by decide) xs ones ∧
    L.einsum3Entry 0 (by decide) (by decide) ![oneFloat64] (fun _ => xs) ones ≠
      L.einsum3Entry 1 (by decide) (by decide) ![oneFloat64] (fun _ => xs) ones ∧
    L.hypot 0 3 4 = 5 ∧ L.hypot 1 3 4 = 5 + 8 * u ∧ L.hypot 0 3 4 ≠ L.hypot 1 3 4 ∧
    L.hypotHost 0 3 4 = 5 ∧ L.hypotHost 1 3 4 = 5 + 8 * u ∧
    L.hypotHost 0 3 4 ≠ L.hypotHost 1 3 4 ∧
    L.pow 0 0 (1 / 2) = 0 ∧ L.powHost 0 0 (1 / 2) = 0 ∧ L.powCard 0 0 (1 / 2) = 0 ∧
    L.atan2 0 0 (-1) = Real.pi ∧ L.atan2 1 0 (-1) = -Real.pi ∧
    L.cangle 0 (-1) = Real.pi ∧ L.cangle 1 (-1) = -Real.pi ∧
    L.cangle 0 Complex.I = Real.pi / 2 ∧
    L.cangle 1 Complex.I = (Real.pi / 2) * (1 + 2 * u) ∧
    L.cangle 0 Complex.I ≠ L.cangle 1 Complex.I ∧
    L.csqrt 0 (-1) = Complex.I ∧ L.csqrt 1 (-1) = -Complex.I ∧
    L.cdiv 0 1 1 = 1 ∧ L.cdiv 1 1 1 = ((1 + 2 * u : ℝ) : ℂ) ∧
    L.cdiv 1 1024 ((((17 / 10 : ℝ) * (10 : ℝ) ^ (308 : ℕ) : ℝ) : ℂ) * (1 + Complex.I)) = 0 ∧
    M.rn ((2 : ℝ) ^ (-600 : ℤ) * (2 : ℝ) ^ (-600 : ℤ)) = 0 ∧
    L.vectorNorm 0 vSmall = zeroFloat64 ∧
    L.vectorNorm 1 vSmall = zeroFloat64 ∧
    IsVectorNormResult M vSmall (L.vectorNorm 1 vSmall) ∧
    L.cosh 0 1 = Real.cosh 1 ∧ L.cosh 0 1 ≠ 0 ∧
    L.vectorNorm 0 v34 = .finite 5 (isFloat64_int (by norm_num)) ∧
    L.vectorNorm 1 v34 = .finite 5 (isFloat64_int (by norm_num)) ∧
    L.vectorNorm 0 v34 ≠ zeroFloat64 := by
  intro L xs ones vFused vSmall v34
  have hSumTreeToDot : ∀ (t : SumTree) {N : ℕ} (ys : Fin N → Float64Val),
      t.leafVals.Perm (List.ofFn (fun i => M.mul_rn (ys i) (ys i))) →
      IsMatmulRealResult M ys ys (t.evalRN M) := by
    intro t N ys hperm
    have hbuild : ∀ (s : SumTree) (l : List Float64Val),
        s.leafVals.Perm l →
        ∀ (pairs : List (Float64Val × Float64Val)),
          l = pairs.map (fun p => M.mul_rn p.1 p.2) →
          ∃ d : DotTree, (leafPairs d).Perm pairs ∧ d.evalRN M = s.evalRN M := by
      intro s
      induction s with
      | leaf a =>
          intro l hp pairs hl
          have hlen : pairs.length = 1 := by
            have := hp.length_eq; rw [hl] at this; simpa [SumTree.leafVals] using this.symm
          rcases List.length_eq_one_iff.mp hlen with ⟨p, rfl⟩
          simp only [List.map_cons, List.map_nil] at hl
          rw [hl] at hp
          have ha : a = M.mul_rn p.1 p.2 := List.singleton_inj.mp (List.perm_singleton.mp hp)
          exact ⟨.prod p.1 p.2, by simp [leafPairs], by simp [DotTree.evalRN, SumTree.evalRN, ha]⟩
      | add t₁ t₂ ih₁ ih₂ =>
          intro l hp pairs hl
          rw [hl] at hp
          have hsub : ∃ p₁ p₂ : List (Float64Val × Float64Val),
              pairs.Perm (p₁ ++ p₂) ∧
              t₁.leafVals.Perm (p₁.map fun p => M.mul_rn p.1 p.2) ∧
              t₂.leafVals.Perm (p₂.map fun p => M.mul_rn p.1 p.2) := by
            have hgen : ∀ (l₁ l₂ : List Float64Val) (ps : List (Float64Val × Float64Val)),
                (l₁ ++ l₂).Perm (ps.map fun p => M.mul_rn p.1 p.2) →
                ∃ p₁ p₂, ps.Perm (p₁ ++ p₂) ∧
                  l₁.Perm (p₁.map fun p => M.mul_rn p.1 p.2) ∧
                  l₂.Perm (p₂.map fun p => M.mul_rn p.1 p.2) := by
              intro l₁
              induction l₁ with
              | nil =>
                  intro l₂ ps hps
                  exact ⟨[], ps, by simp, List.Perm.refl _, by simpa using hps⟩
              | cons a l₁ ih =>
                  intro l₂ ps hps
                  have hmem : a ∈ ps.map (fun p => M.mul_rn p.1 p.2) := hps.subset (by simp)
                  rcases List.mem_map.mp hmem with ⟨p, hp_mem, hp_eq⟩
                  have hps_perm : ps.Perm (p :: ps.erase p) := List.perm_cons_erase hp_mem
                  have htail : (l₁ ++ l₂).Perm ((ps.erase p).map fun q => M.mul_rn q.1 q.2) := by
                    have h1 := hps.trans (hps_perm.map _)
                    simp only [List.map_cons, hp_eq, List.cons_append] at h1
                    exact (List.perm_cons a).mp h1
                  rcases ih l₂ (ps.erase p) htail with ⟨p₁, p₂, hp12, hl1, hl2⟩
                  refine ⟨p :: p₁, p₂, hps_perm.trans (hp12.cons p), ?_, hl2⟩
                  simp only [List.map_cons, hp_eq]; exact hl1.cons a
            exact hgen t₁.leafVals t₂.leafVals pairs hp
          rcases hsub with ⟨p₁, p₂, hp12, h₁, h₂⟩
          rcases ih₁ _ h₁ p₁ rfl with ⟨d₁, hd₁, he₁⟩
          rcases ih₂ _ h₂ p₂ rfl with ⟨d₂, hd₂, he₂⟩
          exact ⟨.add d₁ d₂, (hd₁.append hd₂).trans hp12.symm,
            by simp [DotTree.evalRN, SumTree.evalRN, he₁, he₂]⟩
    have hmap : List.ofFn (fun i => M.mul_rn (ys i) (ys i)) =
        (List.ofFn (fun i => (ys i, ys i))).map (fun p => M.mul_rn p.1 p.2) := by
      rw [List.map_ofFn]; rfl
    rcases hbuild t _ hperm _ hmap with ⟨d, hd, he⟩
    exact ⟨d, hd, he.symm⟩
  have hOut : OutsideFactsV5 M L := by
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
      dsimp only [L, witnessLibsV5]
      split_ifs
      · exact ⟨leftSumTree hN ys, by rw [leftSumTree_leafVals], rfl⟩
      · exact ⟨rightSumTree hN ys, by rw [rightSumTree_leafVals], rfl⟩
    · intro site N hN ys
      dsimp only [L, witnessLibsV5]
      split_ifs
      · exact ⟨leftSumTree hN ys, by rw [leftSumTree_leafVals], rfl⟩
      · exact ⟨rightSumTree hN ys, by rw [rightSumTree_leafVals], rfl⟩
    · intro site N hN ys hNF
      dsimp only [L, witnessLibsV5]
      refine ⟨if site = 0 then (leftSumTree hN ys).evalRN M else (rightSumTree hN ys).evalRN M, ?_,
        by simp [hNF]⟩
      split_ifs
      · exact ⟨leftSumTree hN ys, by rw [leftSumTree_leafVals], rfl⟩
      · exact ⟨rightSumTree hN ys, by rw [rightSumTree_leafVals], rfl⟩
    · intro site N hN ys hNF
      dsimp only [L, witnessLibsV5]
      refine ⟨if site = 0 then (leftSumTree hN ys).evalRN M else (rightSumTree hN ys).evalRN M, ?_,
        by simp [hNF]⟩
      split_ifs
      · exact ⟨leftSumTree hN ys, by rw [leftSumTree_leafVals], rfl⟩
      · exact ⟨rightSumTree hN ys, by rw [rightSumTree_leafVals], rfl⟩
    · intro site N ys
      dsimp only [L, witnessLibsV5, IsVectorNormResult]
      by_cases hN : 0 < N
      · rw [dif_pos hN, dif_pos hN]
        by_cases hs : site = 0
        · rw [if_pos hs]
          exact ⟨(leftSumTree hN (fun i => M.mul_rn (ys i) (ys i))).evalRN M,
            hSumTreeToDot (leftSumTree hN _) ys (by rw [leftSumTree_leafVals]), rfl⟩
        · rw [if_neg hs]
          exact ⟨(fusedDotTree hN ys ys).evalRN M,
            ⟨fusedDotTree hN ys ys, by rw [fusedDotTree_leafPairs], rfl⟩, rfl⟩
      · rw [dif_neg hN, dif_neg hN]
    · intro mid rad _ x hx
      dsimp only [L, witnessLibsV5]; linarith [(abs_le.mp hx).2]
    · intro y
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · dsimp only [L, witnessLibsV5]; simp only [id_eq, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt u_pos)) (abs_nonneg y)
      · dsimp only [L, witnessLibsV5]; simp only [id_eq, sub_self, abs_zero]
        exact zpow_nonneg (by norm_num) _
    · intro site N hN a b
      dsimp only [L, witnessLibsV5]
      split_ifs
      · exact ⟨leftDotTree hN a b, by rw [leftDotTree_leafPairs], rfl⟩
      · exact ⟨rightDotTree hN a b, by rw [rightDotTree_leafPairs], rfl⟩
    · intro site N hN a b
      have h2N : 0 < N + N := by omega
      have hZip : ∀ (f g f' g' : Fin N → Float64Val),
          List.ofFn (fun i : Fin (N + N) => (Fin.append f f' i, Fin.append g g' i)) =
            (List.ofFn fun i => (f i, g i)) ++ (List.ofFn fun i => (f' i, g' i)) := by
        intro f g f' g'
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, List.getElem_append]
          split_ifs with h <;> (rw [List.length_ofFn] at h; simp [Fin.append, Fin.addCases, h])
      dsimp only [L, witnessLibsV5, IsMatmulComplexResult]
      split_ifs
      · exact ⟨⟨leftDotTree h2N _ _, by rw [leftDotTree_leafPairs, hZip], rfl⟩,
               ⟨leftDotTree h2N _ _, by rw [leftDotTree_leafPairs, hZip], rfl⟩⟩
      · exact ⟨⟨rightDotTree h2N _ _, by rw [rightDotTree_leafPairs, hZip], rfl⟩,
               ⟨rightDotTree h2N _ _, by rw [rightDotTree_leafPairs, hZip], rfl⟩⟩
    · intro x _
      dsimp only [L, witnessLibsV5]; simp only [id_eq, sub_self, abs_zero]
      exact mul_nonneg (le_of_lt u_pos) (abs_nonneg x)
    · refine ⟨fun _ x _ => by simp [L, witnessLibsV5],
        fun _ x => relErrBound_self 4 _ (by norm_num),
        fun _ x => relErrBound_self 4 _ (by norm_num),
        fun _ x => relErrBound_self 4 _ (by norm_num),
        fun _ x => relErrBound_self 4 _ (by norm_num),
        fun _ x _ => relErrBound_self 4 _ (by norm_num),
        fun _ x _ => relErrBound_self 4 _ (by norm_num),
        fun _ x _ => relErrBound_self 4 _ (by norm_num),
        fun _ x _ => relErrBound_self 4 _ (by norm_num),
        fun _ x _ => relErrBound_self 4 _ (by norm_num),
        ?_,
        fun site x y => relErrBound_site_rn_perturb M 4 le_rfl site _ (Real.sqrt_nonneg _),
        fun _ x y _ => relErrBound_self 4 _ (by norm_num),
        fun _ y hy => Real.zero_rpow (ne_of_gt hy),
        fun site x y => relErrBound_site_rn_perturb M 8 (by norm_num) site _ (Real.sqrt_nonneg _),
        fun _ x y _ => relErrBound_self 8 _ (by norm_num),
        fun _ y hy => Real.zero_rpow (ne_of_gt hy),
        fun _ x k _ _ => relErrBound_self 8 _ (by norm_num),
        fun _ x => relErrBound_self 8 _ (by norm_num),
        fun _ x => relErrBound_self 8 _ (by norm_num),
        fun _ x => relErrBound_self 8 _ (by norm_num),
        fun _ x _ => relErrBound_self 8 _ (by norm_num),
        fun _ x y _ => relErrBound_self 8 _ (by norm_num),
        fun _ y hy => Real.zero_rpow (ne_of_gt hy),
        fun _ x k _ _ => relErrBound_self 8 _ (by norm_num),
        fun _ z _ => complexRelErrBound_self 6 _ (by norm_num),
        fun _ z => complexRelErrBound_self 16 _ (by norm_num),
        ?_, ?_, ?_,
        fun _ z w => complexRelErrBound_self 4 _ (by norm_num),
        ?_, ?_⟩
      · intro site y x
        refine ⟨fun ⟨hy, hx⟩ => ?_, fun hnot => ?_⟩
        · dsimp only [L, witnessLibsV5]
          by_cases hs : site = 0
          · simp only [hs, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            left
            have harg : Complex.arg ⟨x, y⟩ = Real.pi := by
              rw [hy]; exact Complex.arg_ofReal_of_neg hx
            rw [harg]; exact relErrBound_self 4 _ (by norm_num)
          · rw [if_pos ⟨hs, hy, hx⟩]; right; exact relErrBound_self 4 _ (by norm_num)
        · dsimp only [L, witnessLibsV5]
          rw [if_neg (fun h => hnot ⟨h.2.1, h.2.2⟩)]
          exact relErrBound_self 4 _ (by norm_num)
      · intro _ z
        refine ⟨fun hz => ?_, fun _ _ => ?_⟩
        · have hzeq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
          rw [hzeq]; dsimp only [L, witnessLibsV5]
          rw [← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨relErrBound_self 4 _ (by norm_num), rfl⟩
        · dsimp only [L, witnessLibsV5]; simp only [sub_self, norm_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt u_pos)) (le_of_lt (Real.cosh_pos _))
      · intro _ z
        refine ⟨fun hz => ?_, fun _ _ => ?_⟩
        · have hzeq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
          rw [hzeq]; dsimp only [L, witnessLibsV5]
          rw [← Complex.ofReal_cos, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨relErrBound_self 4 _ (by norm_num), rfl⟩
        · dsimp only [L, witnessLibsV5]; simp only [sub_self, norm_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt u_pos)) (le_of_lt (Real.cosh_pos _))
      · intro site z
        refine ⟨fun ⟨hi, hr⟩ => ?_, fun hnot => ?_⟩
        · dsimp only [L, witnessLibsV5]
          by_cases hs : site = 0
          · simp only [hs, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            left; exact complexRelErrBound_self 4 _ (by norm_num)
          · rw [if_pos ⟨hs, hi, hr⟩]
            right; exact complexRelErrBound_self 4 _ (by norm_num)
        · dsimp only [L, witnessLibsV5]
          rw [if_neg (fun h => hnot ⟨h.2.1, h.2.2⟩)]
          exact complexRelErrBound_self 4 _ (by norm_num)
      · intro site z w hz hw1 hw2
        dsimp only [L, witnessLibsV5]
        by_cases hs : site = 0
        · rw [if_pos hs]; exact complexRelErrBound_self 8 _ (by norm_num)
        · rw [if_neg hs, if_pos ⟨hz, hw1, hw2⟩]
          exact complexRelErrBound_mul_one_add_two_u 8 (z / w) (by norm_num)
      · intro site z
        refine ⟨fun hz => by simp [L, witnessLibsV5, hz], fun ⟨hi, hr⟩ => ?_, fun hnot => ?_⟩
        · have hne : z ≠ 0 := fun hz => by subst hz; norm_num at hr
          dsimp only [L, witnessLibsV5]
          rw [if_neg hne]
          by_cases hs : site = 0
          · rw [if_pos hs]; left
            have hzeq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
            rw [hzeq, Complex.arg_ofReal_of_neg hr]
            exact relErrBound_self 4 _ (by norm_num)
          · rw [if_neg hs, if_pos ⟨hi, hr⟩]; right; exact relErrBound_self 4 _ (by norm_num)
        · dsimp only [L, witnessLibsV5]
          by_cases hz : z = 0
          · rw [if_pos hz, hz, Complex.arg_zero]; exact relErrBound_self 4 _ (by norm_num)
          · rw [if_neg hz]
            by_cases hs : site = 0
            · rw [if_pos hs]; exact relErrBound_self 4 _ (by norm_num)
            · rw [if_neg hs, if_neg hnot]
              exact relErrBound_mul_one_add_two_u 4 (Complex.arg z) (by norm_num)
    · intro n
      refine ⟨1, ?_, ?_, by simp [L, witnessLibsV5]⟩
      · have h1 : u < 1 := by norm_num [u]
        exact pow_le_one₀ (by linarith) (by linarith [u_pos])
      · have h1 : u < 1 := by norm_num [u]
        have hpos : 0 < 1 - u := by linarith
        have hle1 : (1 - u) ^ (3 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hpos) (by linarith [u_pos])
        rw [zpow_neg, show ((3 : ℤ) : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
        exact (one_le_inv₀ (pow_pos hpos 3)).mpr hle1
    · intro v; simp only [L, witnessLibsV5, id_eq, sub_self, abs_zero]; positivity
    · intro _ x _ _; simp [L, witnessLibsV5]
    · intro site R S hR hS atRow V axRow
      dsimp only [L, witnessLibsV5, IsEinsum3Result]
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

  have hA2 : M.mul_rn (.finite fA isFloat64_fA) (.finite fA isFloat64_fA) =
      .finite fS1 isFloat64_fS1 := by
    rw [M.mul_rn_eq]; dsimp only [ieeeMul]; unfold roundRNVal
    rw [dif_pos (by rw [rn_fA_sq M]; exact isFloat64_fS1.2)]
    congr 1; exact rn_fA_sq M
  have hB2 : M.mul_rn (.finite fB isFloat64_fB) (.finite fB isFloat64_fB) =
      .finite fB2 isFloat64_fB2 := by
    rw [M.mul_rn_eq]; dsimp only [ieeeMul]
    rw [show fB * fB = fB2 by norm_num [fB, fB2]]
    exact roundRNVal_eq_of_isFloat64 M isFloat64_fB2
  have hS1_B2 : M.add_rn (.finite fS1 isFloat64_fS1) (.finite fB2 isFloat64_fB2) =
      .finite fS2 isFloat64_fS2 := by
    rw [M.add_rn_eq]; dsimp only [ieeeAdd]; unfold roundRNVal
    rw [dif_pos (by rw [rn_fS1_add_fB2 M]; exact isFloat64_fS2.2)]
    congr 1; exact rn_fS1_add_fB2 M
  have hB2_S1 : M.add_rn (.finite fB2 isFloat64_fB2) (.finite fS1 isFloat64_fS1) =
      .finite fS2 isFloat64_fS2 := by
    rw [M.add_rn_eq]; dsimp only [ieeeAdd]; rw [add_comm]; unfold roundRNVal
    rw [dif_pos (by rw [rn_fS1_add_fB2 M]; exact isFloat64_fS2.2)]
    congr 1; exact rn_fS1_add_fB2 M
  have hFma : M.fma_rn (.finite fA isFloat64_fA) (.finite fA isFloat64_fA)
      (.finite fB2 isFloat64_fB2) = .finite fS1 isFloat64_fS1 := by
    rw [M.fma_rn_eq]; dsimp only [ieeeFma]; unfold roundRNVal
    rw [dif_pos (by rw [rn_fA_sq_add_fB2 M]; exact isFloat64_fS1.2)]
    congr 1; exact rn_fA_sq_add_fB2 M
  have hSqrtS1 : M.sqrt_rn (.finite fS1 isFloat64_fS1) = .finite fA isFloat64_fA := by
    rw [M.sqrt_rn_eq]; dsimp only; rw [if_pos (by norm_num [fS1])]; unfold roundRNVal
    rw [dif_pos (by rw [rn_sqrt_fS1 M]; exact isFloat64_fA.2)]
    congr 1; exact rn_sqrt_fS1 M
  have hSqrtS2 : M.sqrt_rn (.finite fS2 isFloat64_fS2) = .finite fR1 isFloat64_fR1 := by
    rw [M.sqrt_rn_eq]; dsimp only; rw [if_pos (by norm_num [fS2])]; unfold roundRNVal
    rw [dif_pos (by rw [rn_sqrt_fS2 M]; exact isFloat64_fR1.2)]
    congr 1; exact rn_sqrt_fS2 M
  have hvFused_0 : L.vectorNorm 0 vFused = .finite fR1 isFloat64_fR1 := by
    dsimp only [L, witnessLibsV5]
    rw [dif_pos (by decide : 0 < 2), if_pos rfl]
    change M.sqrt_rn (M.add_rn
      (M.mul_rn (.finite fA isFloat64_fA) (.finite fA isFloat64_fA))
      (M.mul_rn (.finite fB isFloat64_fB) (.finite fB isFloat64_fB))) = _
    rw [hA2, hB2, hS1_B2, hSqrtS2]
  have hvFused_1 : L.vectorNorm 1 vFused = .finite fA isFloat64_fA := by
    dsimp only [L, witnessLibsV5]
    rw [dif_pos (by decide : 0 < 2), if_neg one_ne_zero]
    change M.sqrt_rn (M.fma_rn (.finite fA isFloat64_fA) (.finite fA isFloat64_fA)
      (M.mul_rn (.finite fB isFloat64_fB) (.finite fB isFloat64_fB))) = _
    rw [hB2, hFma, hSqrtS1]
  have hvFused_ne : L.vectorNorm 0 vFused ≠ L.vectorNorm 1 vFused := by
    rw [hvFused_0, hvFused_1]; intro h; injection h with heq; norm_num [fR1, fA] at heq
  have hvFused_not_v4 : ¬ OutsideFactsV4.IsVectorNormResult M vFused (L.vectorNorm 1 vFused) := by
    rw [hvFused_1]
    intro h
    dsimp only [OutsideFactsV4.IsVectorNormResult] at h
    rw [dif_pos (by decide : 0 < 2)] at h
    rcases h with ⟨s, ⟨t, hperm, rfl⟩, hr⟩
    have hlist : List.ofFn (fun i : Fin 2 => M.mul_rn (vFused i) (vFused i)) =
        [.finite fS1 isFloat64_fS1, .finite fB2 isFloat64_fB2] := by
      simp [List.ofFn_succ, vFused, hA2, hB2]
    rw [hlist] at hperm
    rcases sumTree_perm_pair hperm with rfl | rfl
    · simp only [SumTree.evalRN, hS1_B2, hSqrtS2] at hr
      injection hr with heq; norm_num [fA, fR1] at heq
    · simp only [SumTree.evalRN, hB2_S1, hSqrtS2] at hr
      injection hr with heq; norm_num [fA, fR1] at heq

  have hsqrt34 : Real.sqrt ((3 : ℝ) ^ 2 + (4 : ℝ) ^ 2) = 5 := by norm_num
  have h5_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ 5 := by
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)
      _ = 1 := by simp
      _ ≤ 5 := by norm_num
  have hhyp0 : L.hypot 0 3 4 = 5 := by
    dsimp only [L, witnessLibsV5]; rw [hsqrt34, if_pos rfl]
    exact rn_eq_self_of_mem M (isFloat64_int (n := 5) (by norm_num)).1
  have hhyp1 : L.hypot 1 3 4 = 5 + 8 * u := by
    dsimp only [L, witnessLibsV5]; rw [hsqrt34, if_neg one_ne_zero, if_pos h5_ge]
    exact rn_five_add_ten_u M

  have hcdiv_out :
      L.cdiv 1 1024 ((((17 / 10 : ℝ) * (10 : ℝ) ^ (308 : ℕ) : ℝ) : ℂ) * (1 + Complex.I)) = 0 := by
    dsimp only [L, witnessLibsV5]
    rw [if_neg one_ne_zero, if_neg]
    intro ⟨_, _, hle⟩
    have hbig_pos : (0 : ℝ) < (17 / 10 : ℝ) * (10 : ℝ) ^ (308 : ℕ) := by positivity
    have hn : (17 / 10 : ℝ) * (10 : ℝ) ^ (308 : ℕ) ≤
        ‖((((17 / 10 : ℝ) * (10 : ℝ) ^ (308 : ℕ) : ℝ) : ℂ) * (1 + Complex.I))‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbig_pos]
      have h1i : (1 : ℝ) ≤ ‖(1 : ℂ) + Complex.I‖ := by
        have := Complex.abs_re_le_norm (1 + Complex.I)
        simp at this; exact this
      exact le_mul_of_one_le_right (le_of_lt hbig_pos) h1i
    have h2500 : (2 : ℝ) ^ (500 : ℤ) < (17 / 10 : ℝ) * (10 : ℝ) ^ (308 : ℕ) := by
      have h1 : (2 : ℝ) ^ (500 : ℤ) ≤ (10 : ℝ) ^ (200 : ℕ) := by
        calc (2 : ℝ) ^ (500 : ℤ) = (2 : ℝ) ^ (500 : ℕ) := by
              rw [show (500 : ℤ) = (500 : ℕ) by rfl, zpow_natCast]
          _ = ((2 : ℝ) ^ (10 : ℕ)) ^ (50 : ℕ) := by
              rw [show (500 : ℕ) = 10 * 50 by rfl, pow_mul]
          _ ≤ ((10 : ℝ) ^ (4 : ℕ)) ^ (50 : ℕ) :=
              pow_le_pow_left₀ (by positivity) (by norm_num) 50
          _ = (10 : ℝ) ^ (200 : ℕ) := by rw [← pow_mul]
      have h2 : (10 : ℝ) ^ (200 : ℕ) < (10 : ℝ) ^ (308 : ℕ) :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 10) (by decide : 200 < 308)
      have h3 : (10 : ℝ) ^ (308 : ℕ) < (17 / 10 : ℝ) * (10 : ℝ) ^ (308 : ℕ) := by
        have h3' : (1 : ℝ) * (10 : ℝ) ^ (308 : ℕ) < (17 / 10 : ℝ) * (10 : ℝ) ^ (308 : ℕ) :=
          mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        rwa [one_mul] at h3'
      exact lt_of_le_of_lt h1 (lt_trans h2 h3)
    exact not_le_of_gt (lt_of_lt_of_le h2500 hn) hle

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
  have hsq600 : M.mul_rn (.finite ((2 : ℝ) ^ (-600 : ℤ)) isFloat64_pow2_neg600)
      (.finite ((2 : ℝ) ^ (-600 : ℤ)) isFloat64_pow2_neg600) = zeroFloat64 := by
    rw [M.mul_rn_eq]; dsimp only [ieeeMul]; unfold roundRNVal
    rw [dif_pos (by rw [hunder, abs_zero]; exact le_of_lt omegaMax_pos)]
    simp only [zeroFloat64, hunder]
  have hvSmall_0 : L.vectorNorm 0 vSmall = zeroFloat64 := by
    dsimp only [L, witnessLibsV5]
    rw [dif_pos (by decide : 0 < 1), if_pos rfl]
    change M.sqrt_rn (M.mul_rn (.finite ((2 : ℝ) ^ (-600 : ℤ)) isFloat64_pow2_neg600)
      (.finite ((2 : ℝ) ^ (-600 : ℤ)) isFloat64_pow2_neg600)) = zeroFloat64
    rw [hsq600, M.sqrt_rn_eq]; dsimp only [zeroFloat64]
    rw [if_pos le_rfl, Real.sqrt_zero]; exact roundRNVal_eq_of_isFloat64 M isFloat64_zero

  have h9 : M.mul_rn (.finite 3 (isFloat64_int (by norm_num)))
      (.finite 3 (isFloat64_int (by norm_num))) = .finite 9 (isFloat64_int (by norm_num)) := by
    rw [M.mul_rn_eq]; dsimp only [ieeeMul]; rw [show (3 : ℝ) * 3 = 9 by norm_num]
    exact roundRNVal_eq_of_isFloat64 M (isFloat64_int (n := 9) (by norm_num))
  have h16 : M.mul_rn (.finite 4 (isFloat64_int (by norm_num)))
      (.finite 4 (isFloat64_int (by norm_num))) = .finite 16 (isFloat64_int (by norm_num)) := by
    rw [M.mul_rn_eq]; dsimp only [ieeeMul]; rw [show (4 : ℝ) * 4 = 16 by norm_num]
    exact roundRNVal_eq_of_isFloat64 M (isFloat64_int (n := 16) (by norm_num))
  have h25 : M.add_rn (.finite 9 (isFloat64_int (by norm_num)))
      (.finite 16 (isFloat64_int (by norm_num))) = .finite 25 (isFloat64_int (by norm_num)) := by
    rw [M.add_rn_eq]; dsimp only [ieeeAdd]; rw [show (9 : ℝ) + 16 = 25 by norm_num]
    exact roundRNVal_eq_of_isFloat64 M (isFloat64_int (n := 25) (by norm_num))
  have h25_fma : M.fma_rn (.finite 3 (isFloat64_int (by norm_num)))
      (.finite 3 (isFloat64_int (by norm_num))) (.finite 16 (isFloat64_int (by norm_num))) =
      .finite 25 (isFloat64_int (by norm_num)) := by
    rw [M.fma_rn_eq]; dsimp only [ieeeFma]; rw [show (3 : ℝ) * 3 + 16 = 25 by norm_num]
    exact roundRNVal_eq_of_isFloat64 M (isFloat64_int (n := 25) (by norm_num))
  have hsqrt25 : M.sqrt_rn (.finite 25 (isFloat64_int (by norm_num))) =
      .finite 5 (isFloat64_int (by norm_num)) := by
    rw [M.sqrt_rn_eq]; dsimp only; rw [if_pos (by norm_num), show Real.sqrt 25 = 5 by norm_num]
    exact roundRNVal_eq_of_isFloat64 M (isFloat64_int (n := 5) (by norm_num))
  have hv34_0 : L.vectorNorm 0 v34 = .finite 5 (isFloat64_int (by norm_num)) := by
    dsimp only [L, witnessLibsV5]; rw [dif_pos (by decide : 0 < 2), if_pos rfl]
    change M.sqrt_rn (M.add_rn
      (M.mul_rn (.finite 3 (isFloat64_int (by norm_num))) (.finite 3 (isFloat64_int (by norm_num))))
      (M.mul_rn (.finite 4 (isFloat64_int (by norm_num))) (.finite 4 (isFloat64_int (by norm_num))))) = _
    rw [h9, h16, h25, hsqrt25]
  have hv34_1 : L.vectorNorm 1 v34 = .finite 5 (isFloat64_int (by norm_num)) := by
    dsimp only [L, witnessLibsV5]; rw [dif_pos (by decide : 0 < 2), if_neg one_ne_zero]
    change M.sqrt_rn (M.fma_rn
      (.finite 3 (isFloat64_int (by norm_num))) (.finite 3 (isFloat64_int (by norm_num)))
      (M.mul_rn (.finite 4 (isFloat64_int (by norm_num))) (.finite 4 (isFloat64_int (by norm_num))))) = _
    rw [h16, h25_fma, hsqrt25]
  refine ⟨hOut, hvFused_0, hvFused_1, hvFused_ne,
    hOut.out6_torch_numpy.2.2.2.2.2.2.2 1 2 vFused, hvFused_not_v4,
    ?_, ?_, ?_, ?_,
    hhyp0, hhyp1, by rw [hhyp0, hhyp1]; linarith [u_pos],
    hhyp0, hhyp1, by change L.hypot 0 3 4 ≠ L.hypot 1 3 4; rw [hhyp0, hhyp1]; linarith [u_pos],
    Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
    by simp [L, witnessLibsV5, show (⟨-1, 0⟩ : ℂ) = (-1 : ℂ) by apply Complex.ext <;> simp,
         Complex.arg_neg_one],
    by simp [L, witnessLibsV5],
    by simp [L, witnessLibsV5, Complex.arg_neg_one],
    by simp [L, witnessLibsV5],
    by simp [L, witnessLibsV5, Complex.I_ne_zero, Complex.arg_I],
    by simp [L, witnessLibsV5, Complex.I_ne_zero, Complex.arg_I],
    by dsimp only [L, witnessLibsV5]
       rw [if_neg Complex.I_ne_zero, if_pos rfl, if_neg Complex.I_ne_zero, if_neg one_ne_zero,
         if_neg (by simp), Complex.arg_I]
       nlinarith [Real.pi_pos, u_pos],
    by dsimp only [L, witnessLibsV5]; rw [if_neg (by simp)]; exact csqrtExact_neg_one,
    by dsimp only [L, witnessLibsV5]; rw [if_pos ⟨one_ne_zero, by simp, by norm_num⟩, csqrtExact_neg_one],
    by simp [L, witnessLibsV5],
    by have hlo : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 :=
         zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-500 : ℤ) ≤ 0)
       have hhi : (1 : ℝ) ≤ (2 : ℝ) ^ (500 : ℤ) :=
         one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 500)
       dsimp only [L, witnessLibsV5]
       rw [if_neg one_ne_zero, if_pos ⟨Or.inr ⟨by simpa using hlo, by simpa using hhi⟩,
         by simpa using hlo, by simpa using hhi⟩]
       simp,
    hcdiv_out,
    hunder, hvSmall_0, hvSmall_0,
    hOut.out6_torch_numpy.2.2.2.2.2.2.2 1 1 vSmall,
    rfl, ne_of_gt (Real.cosh_pos 1),
    hv34_0, hv34_1, by rw [hv34_0]; intro h; injection h with heq; norm_num at heq⟩
  · dsimp only [L, witnessLibsV5]; rw [if_pos rfl, if_neg one_ne_zero, hleftSum, hrightSum]; exact hne_fin
  · dsimp only [L, witnessLibsV5]; rw [if_pos rfl, if_neg one_ne_zero, hleftSum, hrightSum]; exact hne_fin
  · dsimp only [L, witnessLibsV5]; rw [if_pos rfl, if_neg one_ne_zero, hleftDot, hrightDot]; exact hne_fin
  · dsimp only [L, witnessLibsV5]; rw [if_pos rfl, if_neg one_ne_zero]
    change M.mul_rn oneFloat64 ((leftDotTree (by decide : 0 < 3) xs ones).evalRN M) ≠
      M.mul_rn oneFloat64 ((rightDotTree (by decide : 0 < 3) xs ones).evalRN M)
    rw [hleftDot, hrightDot,
      show M.mul_rn oneFloat64 oneFloat64 = oneFloat64 from hmul_one 1 isFloat64_one, hmul_one_l]
    exact hne_fin

end OutsideFactsV5

def OUTSIDE_V5_VECTOR_NORM_BOUND : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (site N : ℕ) (xs : Fin N → Float64Val),
    OutsideFactsV5 M L →
    N < 2 * 10 ^ 8 →
    (∀ i, (xs i).IsFin) →
    (∀ i, (xs i).val = 0 ∨
      ((2 : ℝ) ^ (-511 : ℤ) ≤ |(xs i).val| ∧ |(xs i).val| ≤ (2 : ℝ) ^ (480 : ℤ))) →
    ∃ (r : ℝ) (hr : IsFloat64 r),
      L.vectorNorm site xs = .finite r hr ∧
      OutsideFactsV2.RelErrBound ((N : ℝ) / 2 + 2)
        (Real.sqrt (∑ i : Fin N, (xs i).val ^ 2)) r

def OUTSIDE_V5_TO_OLD : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L → OutsideFacts M

def OUTSIDE_V5_WITNESS : Prop :=
  ∃ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L

end NSOrbit
