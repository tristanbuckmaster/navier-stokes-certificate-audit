import NSOrbit.Statements.ArithModel

open scoped BigOperators Classical

namespace NSOrbit

namespace OutsideFactsV2

lemma isFloat64_one : IsFloat64 (1 : ℝ) := by
  refine ⟨⟨1, 0, by norm_num, by norm_num, by simp⟩, ?_⟩
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  unfold omegaMax
  have h1 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1023)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by simp
      _ ≤ (2 : ℝ) ^ (1023 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023)
  have h3 : (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
    calc (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1023 : ℤ) := by rw [zpow_one]; ring
      _ = (2 : ℝ) ^ (1024 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  exact le_sub_iff_add_le.mpr (by rw [← h3]; exact add_le_add h2 h1)

noncomputable def oneFloat64 : Float64Val := .finite 1 isFloat64_one

def addRD (M : ArithModel) (a b : Float64Val) : Float64Val :=
  (M.add_ru a.neg b.neg).neg

inductive SumTree where
  | leaf (a : Float64Val)
  | add (t₁ t₂ : SumTree)

def SumTree.leafVals : SumTree → List Float64Val
  | .leaf a => [a]
  | .add t₁ t₂ => t₁.leafVals ++ t₂.leafVals

def SumTree.evalRN (M : ArithModel) : SumTree → Float64Val
  | .leaf a => a
  | .add t₁ t₂ => M.add_rn (t₁.evalRN M) (t₂.evalRN M)

def leafPairs : DotTree → List (Float64Val × Float64Val)
  | .prod a b => [(a, b)]
  | .add t₁ t₂ => leafPairs t₁ ++ leafPairs t₂
  | .fma a b t => (a, b) :: leafPairs t

def RelErrBound (k exact approx : ℝ) : Prop :=
  (exact = 0 → approx = 0) ∧
  ((2 : ℝ) ^ (-1022 : ℤ) ≤ |exact| → |exact| ≤ omegaMax →
    |approx - exact| ≤ k * u * |exact|) ∧
  (0 < |exact| → |exact| < (2 : ℝ) ^ (-1022 : ℤ) →
    |approx| < (2 : ℝ) ^ (-1000 : ℤ))

def ComplexRelErrBound (k : ℝ) (exact approx : ℂ) : Prop :=
  (exact = 0 → approx = 0) ∧
  ((2 : ℝ) ^ (-1022 : ℤ) ≤ ‖exact‖ → ‖exact‖ ≤ omegaMax →
    ‖approx - exact‖ ≤ k * u * ‖exact‖) ∧
  (0 < ‖exact‖ → ‖exact‖ < (2 : ℝ) ^ (-1022 : ℤ) →
    ‖approx‖ < (2 : ℝ) ^ (-1000 : ℤ))

end OutsideFactsV2

structure ArithLibs where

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
  reduceSumCard : ∀ {N : ℕ}, 0 < N → (Fin N → Float64Val) → Float64Val
  reduceSumHost : ∀ {N : ℕ}, 0 < N → (Fin N → Float64Val) → Float64Val
  meanCard : ∀ {N : ℕ}, 0 < N → (Fin N → Float64Val) → Float64Val
  meanHost : ∀ {N : ℕ}, 0 < N → (Fin N → Float64Val) → Float64Val

  arbUpper : ℝ × ℝ → ℝ
  arbFloat : ℝ → ℝ
  arfGetD : ℝ → ℝ

  matmulRealEntry : ∀ {N : ℕ}, 0 < N → (Fin N → Float64Val) → (Fin N → Float64Val) → Float64Val
  matmulComplexEntry : ∀ {N : ℕ}, 0 < N →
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

  mathCos : ℝ → ℝ
  sin : ℝ → ℝ
  cos : ℝ → ℝ
  tan : ℝ → ℝ
  exp : ℝ → ℝ
  log : ℝ → ℝ
  log1p : ℝ → ℝ
  acos : ℝ → ℝ
  asin : ℝ → ℝ
  atan2 : ℝ → ℝ → ℝ
  hypot : ℝ → ℝ → ℝ
  pow : ℝ → ℝ → ℝ
  hypotHost : ℝ → ℝ → ℝ
  powHost : ℝ → ℝ → ℝ
  powIntHost : ℝ → ℤ → ℝ
  sinCard : ℝ → ℝ
  cosCard : ℝ → ℝ
  expCard : ℝ → ℝ
  log1pCard : ℝ → ℝ
  powCard : ℝ → ℝ → ℝ
  powIntCard : ℝ → ℤ → ℝ
  cexp : ℂ → ℂ
  csin : ℂ → ℂ
  ccos : ℂ → ℂ
  cmul : ℂ → ℂ → ℂ
  cdiv : ℂ → ℂ → ℂ
  cangle : ℂ → ℝ

  npSquare : Float64Val → Float64Val
  npNegOnePow : ℕ → ℝ
  flintIntToFloat : ℤ → ℝ
  fmt17e : ℝ → ℝ
  log2Card : ℝ → ℝ

  einsum3Entry : ∀ {R S : ℕ}, 0 < R → 0 < S →
    (Fin R → Float64Val) → (Fin R → Fin S → Float64Val) → (Fin S → Float64Val) → Float64Val

structure OutsideFactsV2 (M : ArithModel) (L : ArithLibs) : Prop where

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
    (∀ (N : ℕ) (hN : 0 < N) (xs : Fin N → Float64Val),
      ∃ t : OutsideFactsV2.SumTree,
        t.leafVals.Perm (List.ofFn xs) ∧ L.reduceSumCard hN xs = t.evalRN M) ∧
    (∀ (N : ℕ) (hN : 0 < N) (xs : Fin N → Float64Val),
      ∃ t : OutsideFactsV2.SumTree,
        t.leafVals.Perm (List.ofFn xs) ∧ L.reduceSumHost hN xs = t.evalRN M) ∧
    (∀ (N : ℕ) (hN : 0 < N) (xs : Fin N → Float64Val) (hNF : IsFloat64 (N : ℝ)),
      L.meanCard hN xs = L.divCardScalar (L.reduceSumCard hN xs) (.finite (N : ℝ) hNF)) ∧
    (∀ (N : ℕ) (hN : 0 < N) (xs : Fin N → Float64Val) (hNF : IsFloat64 (N : ℝ)),
      L.meanHost hN xs = M.div_rn (L.reduceSumHost hN xs) (.finite (N : ℝ) hNF))

  out7_arb_flint :
    (∀ mid rad : ℝ, 0 ≤ rad → ∀ x : ℝ, |x - mid| ≤ rad → x ≤ L.arbUpper (mid, rad)) ∧
    (∀ y : ℝ,
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |y| → |L.arbFloat y - y| ≤ 2 * u * |y|) ∧
      (|y| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat y - y| ≤ etaMin)) ∧
    (∀ m : ℝ, L.arfGetD m = M.rn m)

  out8_nvidia_matmul :
    (∀ (N : ℕ) (hN : 0 < N) (a b : Fin N → Float64Val),
      ∃ t : DotTree,
        (OutsideFactsV2.leafPairs t).Perm (List.ofFn fun i => (a i, b i)) ∧
        L.matmulRealEntry hN a b = t.evalRN M) ∧
    (∀ (N : ℕ) (hN : 0 < N) (a b : Fin N → Float64Val × Float64Val),
      (∃ tRe : DotTree,
        (OutsideFactsV2.leafPairs tRe).Perm
          ((List.ofFn fun i => ((a i).1, (b i).1)) ++
            (List.ofFn fun i => ((a i).2.neg, (b i).2))) ∧
        (L.matmulComplexEntry hN a b).1 = tRe.evalRN M) ∧
      (∃ tIm : DotTree,
        (OutsideFactsV2.leafPairs tIm).Perm
          ((List.ofFn fun i => ((a i).1, (b i).2)) ++
            (List.ofFn fun i => ((a i).2, (b i).1))) ∧
        (L.matmulComplexEntry hN a b).2 = tIm.evalRN M))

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
    (∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 4), |L.mathCos x - Real.cos x| ≤ (1 : ℝ) / 10 ^ 13) ∧
    (∀ x : ℝ, OutsideFactsV2.RelErrBound 4 (Real.sin x) (L.sin x)) ∧
    (∀ x : ℝ, OutsideFactsV2.RelErrBound 4 (Real.cos x) (L.cos x)) ∧
    (∀ x : ℝ, OutsideFactsV2.RelErrBound 4 (Real.exp x) (L.exp x)) ∧
    (∀ x : ℝ, Real.cos x ≠ 0 → OutsideFactsV2.RelErrBound 4 (Real.tan x) (L.tan x)) ∧
    (∀ x : ℝ, 0 < x → OutsideFactsV2.RelErrBound 4 (Real.log x) (L.log x)) ∧
    (∀ x : ℝ, -1 < x → OutsideFactsV2.RelErrBound 4 (Real.log (1 + x)) (L.log1p x)) ∧
    (∀ x : ℝ, |x| ≤ 1 → OutsideFactsV2.RelErrBound 4 (Real.arccos x) (L.acos x)) ∧
    (∀ x : ℝ, |x| ≤ 1 → OutsideFactsV2.RelErrBound 4 (Real.arcsin x) (L.asin x)) ∧
    (∀ y x : ℝ, OutsideFactsV2.RelErrBound 4 (Complex.arg ⟨x, y⟩) (L.atan2 y x)) ∧
    (∀ x y : ℝ, OutsideFactsV2.RelErrBound 4 (Real.sqrt (x ^ 2 + y ^ 2)) (L.hypot x y)) ∧
    (∀ x y : ℝ, 0 < x → OutsideFactsV2.RelErrBound 4 (x ^ y) (L.pow x y)) ∧
    (∀ x y : ℝ, OutsideFactsV2.RelErrBound 8 (Real.sqrt (x ^ 2 + y ^ 2)) (L.hypotHost x y)) ∧
    (∀ x y : ℝ, 0 < x → OutsideFactsV2.RelErrBound 8 (x ^ y) (L.powHost x y)) ∧
    (∀ (x : ℝ) (k : ℤ), (x ≠ 0 ∨ 0 ≤ k) →
      OutsideFactsV2.RelErrBound 8 (x ^ k) (L.powIntHost x k)) ∧
    (∀ x : ℝ, OutsideFactsV2.RelErrBound 8 (Real.sin x) (L.sinCard x)) ∧
    (∀ x : ℝ, OutsideFactsV2.RelErrBound 8 (Real.cos x) (L.cosCard x)) ∧
    (∀ x : ℝ, OutsideFactsV2.RelErrBound 8 (Real.exp x) (L.expCard x)) ∧
    (∀ x : ℝ, -1 < x → OutsideFactsV2.RelErrBound 8 (Real.log (1 + x)) (L.log1pCard x)) ∧
    (∀ x y : ℝ, 0 < x → OutsideFactsV2.RelErrBound 8 (x ^ y) (L.powCard x y)) ∧
    (∀ (x : ℝ) (k : ℤ), (x ≠ 0 ∨ 0 ≤ k) →
      OutsideFactsV2.RelErrBound 8 (x ^ k) (L.powIntCard x k)) ∧
    (∀ z : ℂ, OutsideFactsV2.ComplexRelErrBound 16 (Complex.exp z) (L.cexp z)) ∧
    (∀ z : ℂ,
      (z.im = 0 → OutsideFactsV2.RelErrBound 4 (Real.sin z.re) (L.csin z).re ∧ (L.csin z).im = 0) ∧
      (z.im ≠ 0 → ‖Complex.sin z‖ ≤ omegaMax →
        ‖L.csin z - Complex.sin z‖ ≤ 16 * u * Real.cosh z.im)) ∧
    (∀ z : ℂ,
      (z.im = 0 → OutsideFactsV2.RelErrBound 4 (Real.cos z.re) (L.ccos z).re ∧ (L.ccos z).im = 0) ∧
      (z.im ≠ 0 → ‖Complex.cos z‖ ≤ omegaMax →
        ‖L.ccos z - Complex.cos z‖ ≤ 16 * u * Real.cosh z.im)) ∧
    (∀ z w : ℂ, OutsideFactsV2.ComplexRelErrBound 4 (z * w) (L.cmul z w)) ∧
    (∀ z w : ℂ, w ≠ 0 →
      OutsideFactsV2.ComplexRelErrBound (if w.im = 0 then 8 else 16) (z / w) (L.cdiv z w)) ∧
    (∀ z : ℂ, (z = 0 → L.cangle z = 0) ∧ (z ≠ 0 → |L.cangle z - Complex.arg z| ≤ 16 * u))

  out14_python_numpy_flint :
    (∀ a, L.npSquare a = M.mul_rn a a) ∧
    (∀ k : ℕ, L.npNegOnePow k = (-1 : ℝ) ^ k) ∧
    (∀ n : ℤ, ∃ ρ : ℝ,
      (1 - u) ^ 3 ≤ ρ ∧ ρ ≤ (1 - u) ^ (-3 : ℤ) ∧ L.flintIntToFloat n = (n : ℝ) * ρ) ∧
    (∀ v : ℝ, |L.fmt17e v - v| ≤ (5 : ℝ) / 10 ^ 18 * |v|) ∧
    (∀ x : ℝ, (2 : ℝ) ^ (-1074 : ℤ) ≤ x → x ≤ (2 : ℝ) ^ (1024 : ℤ) →
      |L.log2Card x - Real.logb 2 x| ≤ 1)

  out15_einsum3 :
    ∀ (R S : ℕ) (hR : 0 < R) (hS : 0 < S)
      (atRow : Fin R → Float64Val) (V : Fin R → Fin S → Float64Val) (axRow : Fin S → Float64Val),
      (∃ mid : Fin R → Float64Val,
        (∀ r, ∃ t : DotTree,
          (OutsideFactsV2.leafPairs t).Perm (List.ofFn fun s => (V r s, axRow s)) ∧
          mid r = t.evalRN M) ∧
        ∃ tOuter : DotTree,
          (OutsideFactsV2.leafPairs tOuter).Perm (List.ofFn fun r => (atRow r, mid r)) ∧
          L.einsum3Entry hR hS atRow V axRow = tOuter.evalRN M) ∨
      (∃ mid : Fin S → Float64Val,
        (∀ s, ∃ t : DotTree,
          (OutsideFactsV2.leafPairs t).Perm (List.ofFn fun r => (atRow r, V r s)) ∧
          mid s = t.evalRN M) ∧
        ∃ tOuter : DotTree,
          (OutsideFactsV2.leafPairs tOuter).Perm (List.ofFn fun s => (mid s, axRow s)) ∧
          L.einsum3Entry hR hS atRow V axRow = tOuter.evalRN M)

def OUTSIDE_V2_TO_OLD : Prop :=
  ∀ (M : ArithModel) (L : ArithLibs), OutsideFactsV2 M L → OutsideFacts M

def OUTSIDE_V2_WITNESS : Prop :=
  ∃ (M : ArithModel) (L : ArithLibs), OutsideFactsV2 M L

end NSOrbit
