import NSOrbit.Statements.ArithModel
import NSOrbit.Statements.OutsideFactsV2

open scoped BigOperators Classical

namespace NSOrbit

namespace OutsideFactsV3

open NSOrbit.OutsideFactsV2
  (isFloat64_one oneFloat64 addRD SumTree leafPairs RelErrBound ComplexRelErrBound)

noncomputable def csqrtExact (z : ℂ) : ℂ := z ^ ((1 : ℂ) / 2)

def IsSumTreeResult (M : ArithModel) {N : ℕ} (xs : Fin N → Float64Val) (r : Float64Val) : Prop :=
  ∃ t : SumTree, t.leafVals.Perm (List.ofFn xs) ∧ r = t.evalRN M

def IsMeanCardResult (M : ArithModel) (divCardScalar : Float64Val → Float64Val → Float64Val)
    {N : ℕ} (xs : Fin N → Float64Val) (hNF : IsFloat64 (N : ℝ)) (r : Float64Val) : Prop :=
  ∃ s : Float64Val, IsSumTreeResult M xs s ∧ r = divCardScalar s (.finite (N : ℝ) hNF)

def IsMeanHostResult (M : ArithModel) {N : ℕ} (xs : Fin N → Float64Val)
    (hNF : IsFloat64 (N : ℝ)) (r : Float64Val) : Prop :=
  ∃ s : Float64Val, IsSumTreeResult M xs s ∧ r = M.div_rn s (.finite (N : ℝ) hNF)

def IsMatmulRealResult (M : ArithModel) {N : ℕ} (a b : Fin N → Float64Val) (r : Float64Val) :
    Prop :=
  ∃ t : DotTree,
    (leafPairs t).Perm (List.ofFn fun i => (a i, b i)) ∧ r = t.evalRN M

def IsMatmulComplexResult (M : ArithModel) {N : ℕ}
    (a b : Fin N → Float64Val × Float64Val) (r : Float64Val × Float64Val) : Prop :=
  (∃ tRe : DotTree,
    (leafPairs tRe).Perm
      ((List.ofFn fun i => ((a i).1, (b i).1)) ++
        (List.ofFn fun i => ((a i).2.neg, (b i).2))) ∧
    r.1 = tRe.evalRN M) ∧
  (∃ tIm : DotTree,
    (leafPairs tIm).Perm
      ((List.ofFn fun i => ((a i).1, (b i).2)) ++
        (List.ofFn fun i => ((a i).2, (b i).1))) ∧
    r.2 = tIm.evalRN M)

def IsEinsum3Result (M : ArithModel) {R S : ℕ}
    (atRow : Fin R → Float64Val) (V : Fin R → Fin S → Float64Val) (axRow : Fin S → Float64Val)
    (r : Float64Val) : Prop :=
  (∃ mid : Fin R → Float64Val,
    (∀ i, IsMatmulRealResult M (V i) axRow (mid i)) ∧
    IsMatmulRealResult M atRow mid r) ∨
  (∃ mid : Fin S → Float64Val,
    (∀ j, IsMatmulRealResult M atRow (fun i => V i j) (mid j)) ∧
    IsMatmulRealResult M mid axRow r)

def IsVectorNormResult {N : ℕ} (xs : Fin N → ℝ) (r : ℝ) : Prop :=
  RelErrBound ((N : ℝ) / 2 + 2) (Real.sqrt (∑ i : Fin N, (xs i) ^ 2)) r

def leftSumTreeAux : ∀ {n : ℕ}, (Fin (n + 1) → Float64Val) → SumTree
  | 0, xs => .leaf (xs 0)
  | n + 1, xs => .add (leftSumTreeAux (fun i : Fin (n + 1) => xs i.castSucc)) (.leaf (xs (Fin.last (n + 1))))

def rightSumTreeAux : ∀ {n : ℕ}, (Fin (n + 1) → Float64Val) → SumTree
  | 0, xs => .leaf (xs 0)
  | n + 1, xs => .add (.leaf (xs 0)) (rightSumTreeAux (fun i : Fin (n + 1) => xs i.succ))

def leftSumTree {N : ℕ} (hN : 0 < N) (xs : Fin N → Float64Val) : SumTree :=
  leftSumTreeAux (fun i : Fin ((N - 1) + 1) => xs (i.cast (Nat.sub_add_cancel hN)))

def rightSumTree {N : ℕ} (hN : 0 < N) (xs : Fin N → Float64Val) : SumTree :=
  rightSumTreeAux (fun i : Fin ((N - 1) + 1) => xs (i.cast (Nat.sub_add_cancel hN)))

def leftDotTreeAux : ∀ {n : ℕ}, (Fin (n + 1) → Float64Val) → (Fin (n + 1) → Float64Val) → DotTree
  | 0, a, b => .prod (a 0) (b 0)
  | n + 1, a, b =>
      .add (leftDotTreeAux (fun i : Fin (n + 1) => a i.castSucc) (fun i : Fin (n + 1) => b i.castSucc))
        (.prod (a (Fin.last (n + 1))) (b (Fin.last (n + 1))))

def rightDotTreeAux : ∀ {n : ℕ}, (Fin (n + 1) → Float64Val) → (Fin (n + 1) → Float64Val) → DotTree
  | 0, a, b => .prod (a 0) (b 0)
  | n + 1, a, b =>
      .add (.prod (a 0) (b 0))
        (rightDotTreeAux (fun i : Fin (n + 1) => a i.succ) (fun i : Fin (n + 1) => b i.succ))

def leftDotTree {N : ℕ} (hN : 0 < N) (a b : Fin N → Float64Val) : DotTree :=
  leftDotTreeAux
    (fun i : Fin ((N - 1) + 1) => a (i.cast (Nat.sub_add_cancel hN)))
    (fun i : Fin ((N - 1) + 1) => b (i.cast (Nat.sub_add_cancel hN)))

def rightDotTree {N : ℕ} (hN : 0 < N) (a b : Fin N → Float64Val) : DotTree :=
  rightDotTreeAux
    (fun i : Fin ((N - 1) + 1) => a (i.cast (Nat.sub_add_cancel hN)))
    (fun i : Fin ((N - 1) + 1) => b (i.cast (Nat.sub_add_cancel hN)))

lemma leftSumTreeAux_leafVals : ∀ {n : ℕ} (xs : Fin (n + 1) → Float64Val),
    (leftSumTreeAux xs).leafVals = List.ofFn xs
  | 0, xs => by simp [leftSumTreeAux, SumTree.leafVals, List.ofFn_succ]
  | n + 1, xs => by
      simp only [leftSumTreeAux, SumTree.leafVals, leftSumTreeAux_leafVals,
        List.ofFn_succ', List.concat_eq_append]

lemma rightSumTreeAux_leafVals : ∀ {n : ℕ} (xs : Fin (n + 1) → Float64Val),
    (rightSumTreeAux xs).leafVals = List.ofFn xs
  | 0, xs => by simp [rightSumTreeAux, SumTree.leafVals, List.ofFn_succ]
  | n + 1, xs => by
      simp only [rightSumTreeAux, SumTree.leafVals, rightSumTreeAux_leafVals, List.ofFn_succ,
        List.singleton_append]

lemma leftSumTree_leafVals {N : ℕ} (hN : 0 < N) (xs : Fin N → Float64Val) :
    (leftSumTree hN xs).leafVals = List.ofFn xs := by
  unfold leftSumTree
  rw [leftSumTreeAux_leafVals]
  apply List.ext_getElem
  · simp [Nat.sub_add_cancel hN]
  · intro i hi1 hi2
    rw [List.getElem_ofFn, List.getElem_ofFn]
    congr 1

lemma rightSumTree_leafVals {N : ℕ} (hN : 0 < N) (xs : Fin N → Float64Val) :
    (rightSumTree hN xs).leafVals = List.ofFn xs := by
  unfold rightSumTree
  rw [rightSumTreeAux_leafVals]
  apply List.ext_getElem
  · simp [Nat.sub_add_cancel hN]
  · intro i hi1 hi2
    rw [List.getElem_ofFn, List.getElem_ofFn]
    congr 1

lemma leftDotTreeAux_leafPairs : ∀ {n : ℕ} (a b : Fin (n + 1) → Float64Val),
    leafPairs (leftDotTreeAux a b) = List.ofFn (fun i => (a i, b i))
  | 0, a, b => by simp [leftDotTreeAux, leafPairs, List.ofFn_succ]
  | n + 1, a, b => by
      simp only [leftDotTreeAux, leafPairs, leftDotTreeAux_leafPairs,
        List.ofFn_succ', List.concat_eq_append]

lemma rightDotTreeAux_leafPairs : ∀ {n : ℕ} (a b : Fin (n + 1) → Float64Val),
    leafPairs (rightDotTreeAux a b) = List.ofFn (fun i => (a i, b i))
  | 0, a, b => by simp [rightDotTreeAux, leafPairs, List.ofFn_succ]
  | n + 1, a, b => by
      simp only [rightDotTreeAux, leafPairs, rightDotTreeAux_leafPairs, List.ofFn_succ,
        List.singleton_append]

lemma leftDotTree_leafPairs {N : ℕ} (hN : 0 < N) (a b : Fin N → Float64Val) :
    leafPairs (leftDotTree hN a b) = List.ofFn (fun i => (a i, b i)) := by
  unfold leftDotTree
  rw [leftDotTreeAux_leafPairs]
  apply List.ext_getElem
  · simp [Nat.sub_add_cancel hN]
  · intro i hi1 hi2
    rw [List.getElem_ofFn, List.getElem_ofFn]
    congr 1

lemma rightDotTree_leafPairs {N : ℕ} (hN : 0 < N) (a b : Fin N → Float64Val) :
    leafPairs (rightDotTree hN a b) = List.ofFn (fun i => (a i, b i)) := by
  unfold rightDotTree
  rw [rightDotTreeAux_leafPairs]
  apply List.ext_getElem
  · simp [Nat.sub_add_cancel hN]
  · intro i hi1 hi2
    rw [List.getElem_ofFn, List.getElem_ofFn]
    congr 1

end OutsideFactsV3

structure ArithLibsV3 where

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
  vectorNorm : ℕ → ∀ {N : ℕ}, (Fin N → ℝ) → ℝ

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

  mathCos : ℝ → ℝ
  sin : ℝ → ℝ
  cos : ℝ → ℝ
  tan : ℝ → ℝ
  exp : ℝ → ℝ
  cosh : ℝ → ℝ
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
  csqrt : ℂ → ℂ
  cmul : ℂ → ℂ → ℂ
  cdiv : ℂ → ℂ → ℂ
  cangle : ℂ → ℝ

  npSquare : Float64Val → Float64Val
  npNegOnePow : ℕ → ℝ
  flintIntToFloat : ℤ → ℝ
  fmt17e : ℝ → ℝ
  log2Card : ℝ → ℝ

  einsum3Entry : ℕ → ∀ {R S : ℕ}, 0 < R → 0 < S →
    (Fin R → Float64Val) → (Fin R → Fin S → Float64Val) → (Fin S → Float64Val) → Float64Val

structure OutsideFactsV3 (M : ArithModel) (L : ArithLibsV3) : Prop where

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
    (∀ (site N : ℕ) (xs : Fin N → ℝ),
      OutsideFactsV3.IsVectorNormResult xs (L.vectorNorm site xs))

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
    (∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 4), |L.mathCos x - Real.cos x| ≤ (1 : ℝ) / 10 ^ 13) ∧
    (∀ x : ℝ, OutsideFactsV2.RelErrBound 4 (Real.sin x) (L.sin x)) ∧
    (∀ x : ℝ, OutsideFactsV2.RelErrBound 4 (Real.cos x) (L.cos x)) ∧
    (∀ x : ℝ, OutsideFactsV2.RelErrBound 4 (Real.exp x) (L.exp x)) ∧
    (∀ x : ℝ, OutsideFactsV2.RelErrBound 4 (Real.cosh x) (L.cosh x)) ∧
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
    (∀ z : ℂ, z.re = 0 → OutsideFactsV2.ComplexRelErrBound 6 (Complex.exp z) (L.cexp z)) ∧
    (∀ z : ℂ, OutsideFactsV2.ComplexRelErrBound 16 (Complex.exp z) (L.cexp z)) ∧
    (∀ z : ℂ,
      (z.im = 0 → OutsideFactsV2.RelErrBound 4 (Real.sin z.re) (L.csin z).re ∧ (L.csin z).im = 0) ∧
      (z.im ≠ 0 → ‖Complex.sin z‖ ≤ omegaMax →
        ‖L.csin z - Complex.sin z‖ ≤ 4 * u * Real.cosh z.im)) ∧
    (∀ z : ℂ,
      (z.im = 0 → OutsideFactsV2.RelErrBound 4 (Real.cos z.re) (L.ccos z).re ∧ (L.ccos z).im = 0) ∧
      (z.im ≠ 0 → ‖Complex.cos z‖ ≤ omegaMax →
        ‖L.ccos z - Complex.cos z‖ ≤ 4 * u * Real.cosh z.im)) ∧
    (∀ z : ℂ, OutsideFactsV2.ComplexRelErrBound 4 (OutsideFactsV3.csqrtExact z) (L.csqrt z)) ∧
    (∀ z w : ℂ, OutsideFactsV2.ComplexRelErrBound 4 (z * w) (L.cmul z w)) ∧
    (∀ z w : ℂ, w ≠ 0 → OutsideFactsV2.ComplexRelErrBound 8 (z / w) (L.cdiv z w)) ∧
    (∀ z : ℂ, (z = 0 → L.cangle z = 0) ∧ (z ≠ 0 → |L.cangle z - Complex.arg z| ≤ 4 * u))

  out14_python_numpy_flint :
    (∀ a, L.npSquare a = M.mul_rn a a) ∧
    (∀ k : ℕ, L.npNegOnePow k = (-1 : ℝ) ^ k) ∧
    (∀ n : ℤ, ∃ ρ : ℝ,
      (1 - u) ^ 3 ≤ ρ ∧ ρ ≤ (1 - u) ^ (-3 : ℤ) ∧ L.flintIntToFloat n = (n : ℝ) * ρ) ∧
    (∀ v : ℝ, |L.fmt17e v - v| ≤ (5 : ℝ) / 10 ^ 18 * |v|) ∧
    (∀ x : ℝ, (2 : ℝ) ^ (-1074 : ℤ) ≤ x → x ≤ (2 : ℝ) ^ (1024 : ℤ) →
      |L.log2Card x - Real.logb 2 x| ≤ 1)

  out15_einsum3 :
    ∀ (site R S : ℕ) (hR : 0 < R) (hS : 0 < S)
      (atRow : Fin R → Float64Val) (V : Fin R → Fin S → Float64Val) (axRow : Fin S → Float64Val),
      OutsideFactsV3.IsEinsum3Result M atRow V axRow (L.einsum3Entry site hR hS atRow V axRow)

namespace OutsideFactsV3

open NSOrbit.OutsideFactsV2 (isFloat64_one oneFloat64 addRD RelErrBound ComplexRelErrBound)

private lemma u_pos : 0 < u := zpow_pos (by norm_num : (0 : ℝ) < 2) (-53 : ℤ)

private lemma isFloat64_u : IsFloat64 u := by
  refine ⟨⟨1, -53, by norm_num, by norm_num, by unfold u; simp⟩, ?_⟩
  rw [abs_of_pos u_pos]
  unfold u omegaMax
  have h1 : (2 : ℝ) ^ (-53 : ℤ) ≤ (2 : ℝ) ^ (971 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-53 : ℤ) ≤ 971)
  have h2 : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    calc (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (971 : ℤ) := by rw [zpow_one]; ring
      _ = (2 : ℝ) ^ (972 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      _ ≤ (2 : ℝ) ^ (1024 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (972 : ℤ) ≤ 1024)
  exact le_sub_iff_add_le.mpr (le_trans (add_le_add h1 le_rfl) h2)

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

private lemma isFloat64_two_u : IsFloat64 (2 * u) := by
  have heq : 2 * u = (2 : ℝ) ^ (-52 : ℤ) := by norm_num [u]
  refine ⟨⟨1, -52, by norm_num, by norm_num, by simp [heq]⟩, ?_⟩
  rw [heq, abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  exact le_omegaMax_of_le_two_pow_1023
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-52 : ℤ) ≤ 1023))

private lemma isFloat64_one_add_two_u : IsFloat64 (1 + 2 * u) := by
  have hsum : 1 + 2 * u = (((2 : ℤ) ^ 52 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
    norm_num [u]
  refine ⟨⟨(2 : ℤ) ^ 52 + 1, -52, by norm_num, by norm_num, hsum⟩, ?_⟩
  rw [abs_of_pos (by linarith [u_pos])]
  have h2u : 2 * u ≤ 1 := by norm_num [u]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by simp
      _ ≤ (2 : ℝ) ^ (1023 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 1023)
  exact le_omegaMax_of_le_two_pow_1023 (le_trans (by linarith : 1 + 2 * u ≤ 2) h2)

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

private lemma rn_one_add_u (M : ArithModel) : M.rn (1 + u) = 1 := by
  have hnear := M.rn_nearest (1 + u) 1 isFloat64_one.1
  have habs : |M.rn (1 + u) - (1 + u)| ≤ u := by
    have : |1 - (1 + u)| = u := by
      rw [show (1 : ℝ) - (1 + u) = -u by ring, abs_neg, abs_of_pos u_pos]
    linarith [hnear]
  have hlo : 1 ≤ M.rn (1 + u) := by linarith [(abs_le.mp habs).1]
  have hhi : M.rn (1 + u) ≤ 1 + 2 * u := by linarith [(abs_le.mp habs).2]
  have hmem := M.rn_mem (1 + u)
  rcases hmem with ⟨m, e, hm, he, hy⟩
  have he52 : (-52 : ℤ) ≤ e := by
    by_contra hlt
    push Not at hlt
    have he' : e ≤ -53 := by omega
    have hpow : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-53 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he'
    have hm_r : (m : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by
      have : m ≤ (2 : ℤ) ^ 53 - 1 := le_trans (le_abs_self m) hm
      have : (m : ℝ) ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast this
      norm_num at this ⊢; exact this
    have hmul : (m : ℝ) * (2 : ℝ) ^ e ≤ ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (-53 : ℤ) :=
      mul_le_mul hm_r hpow (zpow_nonneg (by norm_num) _) (by norm_num)
    have hlt1 : ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (-53 : ℤ) < 1 := by norm_num
    linarith
  have hd : ∃ q : ℤ, M.rn (1 + u) = (q : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
    refine ⟨m * (2 : ℤ) ^ (e + 52).toNat, ?_⟩
    rw [hy]
    push_cast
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
    rcases heven with hzero | ⟨m', e', hmEven, hmBound, heBound, hnorm, hmEq⟩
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
        have := le_trans (le_abs_self m') hmBound
        omega
      have he_eq : e' = -52 := by
        by_contra hne_e
        rcases lt_or_gt_of_ne hne_e with hlt | hgt
        · have he' : e' ≤ -53 := by omega
          have hm'_r : (m' : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by
            have : (m' : ℝ) ≤ (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by exact_mod_cast le_of_lt hmHi
            norm_num at this ⊢; exact this
          have hmul : (m' : ℝ) * (2 : ℝ) ^ e' ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) :=
            mul_le_mul hm'_r
              (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he')
              (zpow_nonneg (by norm_num) _) (by norm_num)
          have h1 : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) = 1 := by norm_num
          linarith [u_pos]
        · have he' : -51 ≤ e' := by omega
          have hm'_r : (2 : ℝ) ^ (52 : ℤ) ≤ (m' : ℝ) := by
            have : (((2 : ℤ) ^ 52 : ℤ) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hmLo
            norm_num at this ⊢; exact this
          have hmul : (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-51 : ℤ) ≤ (m' : ℝ) * (2 : ℝ) ^ e' :=
            mul_le_mul hm'_r
              (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he')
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
      rcases hmEven with ⟨k, hk⟩
      omega

private lemma relErrBound_self (k x : ℝ) (hk : 0 ≤ k) : RelErrBound k x x :=
  ⟨fun hx => hx, fun _ _ => by
      simp only [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hk (le_of_lt u_pos)) (abs_nonneg x),
    fun _ hlt => lt_trans hlt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num))⟩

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

noncomputable def witnessLibs (M : ArithModel) : ArithLibsV3 where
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
  vectorNorm := fun site _ xs =>
    let e := Real.sqrt (∑ i, (xs i) ^ 2)
    if site = 0 then e
    else if (2 : ℝ) ^ (-1022 : ℤ) ≤ e ∧ e ≤ omegaMax then e * (1 + u) else e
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
  mathCos := Real.cos
  sin := Real.sin
  cos := Real.cos
  tan := Real.tan
  exp := Real.exp
  cosh := Real.cosh
  log := Real.log
  log1p := fun x => Real.log (1 + x)
  acos := Real.arccos
  asin := Real.arcsin
  atan2 := fun y x => Complex.arg ⟨x, y⟩
  hypot := fun x y => Real.sqrt (x ^ 2 + y ^ 2)
  pow := fun x y => x ^ y
  hypotHost := fun x y => Real.sqrt (x ^ 2 + y ^ 2)
  powHost := fun x y => x ^ y
  powIntHost := fun x k => x ^ k
  sinCard := Real.sin
  cosCard := Real.cos
  expCard := Real.exp
  log1pCard := fun x => Real.log (1 + x)
  powCard := fun x y => x ^ y
  powIntCard := fun x k => x ^ k
  cexp := Complex.exp
  csin := Complex.sin
  ccos := Complex.cos
  csqrt := csqrtExact
  cmul := (· * ·)
  cdiv := (· / ·)
  cangle := fun z => if z = 0 then 0 else Complex.arg z
  npSquare := fun a => M.mul_rn a a
  npNegOnePow := fun k => (-1 : ℝ) ^ k
  flintIntToFloat := fun n => (n : ℝ)
  fmt17e := id
  log2Card := Real.logb 2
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
    let v2 : Fin 2 → ℝ := ![3, 4]
    OutsideFactsV3 M L ∧
    L.reduceSumCard 0 (by decide) xs ≠ L.reduceSumCard 1 (by decide) xs ∧
    L.reduceSumHost 0 (by decide) xs ≠ L.reduceSumHost 1 (by decide) xs ∧
    L.matmulRealEntry 0 (by decide) xs ones ≠ L.matmulRealEntry 1 (by decide) xs ones ∧
    L.einsum3Entry 0 (by decide) (by decide) ![oneFloat64] (fun _ => xs) ones ≠
      L.einsum3Entry 1 (by decide) (by decide) ![oneFloat64] (fun _ => xs) ones ∧
    L.vectorNorm 0 v2 ≠ L.vectorNorm 1 v2 ∧
    L.cosh 1 = Real.cosh 1 ∧ L.cosh 1 ≠ 0 ∧
    L.csqrt (-1) = Complex.I ∧ L.csqrt (-1) ≠ 0 ∧
    L.vectorNorm 0 v2 = 5 ∧ L.vectorNorm 0 v2 ≠ 0 := by
  intro L xs ones v2
  have hOut : OutsideFactsV3 M L := by
    refine
      { out1_card := ⟨fun _ => rfl, fun _ _ => rfl, ?_⟩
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
    · intro n hn
      have h53 : |n| ≤ (2 : ℤ) ^ 53 - 1 := hn
      refine ⟨⟨n, 0, h53, by norm_num, by simp⟩, ?_⟩
      have hnr : |(n : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := by
        have h1 : |(n : ℝ)| ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast h53
        norm_num at h1 ⊢; linarith
      exact le_omegaMax_of_le_two_pow_1023
        (le_trans hnr (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (53 : ℤ) ≤ 1023)))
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
      set e := Real.sqrt (∑ i : Fin N, (ys i) ^ 2)
      have he_nn : 0 ≤ e := Real.sqrt_nonneg _
      have hk : (0 : ℝ) ≤ (N : ℝ) / 2 + 2 := by positivity
      by_cases hs : site = 0
      · rw [if_pos hs]; exact relErrBound_self ((N : ℝ) / 2 + 2) e hk
      · rw [if_neg hs]
        by_cases hnorm : (2 : ℝ) ^ (-1022 : ℤ) ≤ e ∧ e ≤ omegaMax
        · rw [if_pos hnorm]
          refine ⟨fun h0 => by simp [h0], fun _ _ => ?_, fun _ hlt => ?_⟩
          · rw [abs_of_nonneg he_nn]
            have hsub : e * (1 + u) - e = u * e := by ring
            rw [hsub, abs_of_nonneg (mul_nonneg (le_of_lt u_pos) he_nn)]
            have h1 : (1 : ℝ) ≤ (N : ℝ) / 2 + 2 := by
              linarith [show (0 : ℝ) ≤ (N : ℝ) / 2 by positivity]
            exact mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_left (le_of_lt u_pos) h1) he_nn
          · rw [abs_of_nonneg he_nn] at hlt
            linarith [hnorm.1]
        · rw [if_neg hnorm]; exact relErrBound_self ((N : ℝ) / 2 + 2) e hk
    · intro mid rad _ x hx
      dsimp only [L, witnessLibs]
      linarith [(abs_le.mp hx).2]
    · intro y
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · dsimp only [L, witnessLibs]
        simp only [id_eq, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt u_pos)) (abs_nonneg y)
      · dsimp only [L, witnessLibs]
        simp only [id_eq, sub_self, abs_zero]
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
          split_ifs with h
          · rw [List.length_ofFn] at h
            simp [Fin.append, Fin.addCases, h]
          · rw [List.length_ofFn] at h
            simp [Fin.append, Fin.addCases, h]
      dsimp only [L, witnessLibs, IsMatmulComplexResult]
      split_ifs
      · exact ⟨⟨leftDotTree h2N _ _, by rw [leftDotTree_leafPairs, hZip], rfl⟩,
               ⟨leftDotTree h2N _ _, by rw [leftDotTree_leafPairs, hZip], rfl⟩⟩
      · exact ⟨⟨rightDotTree h2N _ _, by rw [rightDotTree_leafPairs, hZip], rfl⟩,
               ⟨rightDotTree h2N _ _, by rw [rightDotTree_leafPairs, hZip], rfl⟩⟩
    · intro x _
      dsimp only [L, witnessLibs]
      simp only [id_eq, sub_self, abs_zero]
      exact mul_nonneg (le_of_lt u_pos) (abs_nonneg x)
    · refine ⟨fun x _ => by simp [L, witnessLibs],
        fun x => relErrBound_self 4 _ (by norm_num),
        fun x => relErrBound_self 4 _ (by norm_num),
        fun x => relErrBound_self 4 _ (by norm_num),
        fun x => relErrBound_self 4 _ (by norm_num),
        fun x _ => relErrBound_self 4 _ (by norm_num),
        fun x _ => relErrBound_self 4 _ (by norm_num),
        fun x _ => relErrBound_self 4 _ (by norm_num),
        fun x _ => relErrBound_self 4 _ (by norm_num),
        fun x _ => relErrBound_self 4 _ (by norm_num),
        fun y x => relErrBound_self 4 _ (by norm_num),
        fun x y => relErrBound_self 4 _ (by norm_num),
        fun x y _ => relErrBound_self 4 _ (by norm_num),
        fun x y => relErrBound_self 8 _ (by norm_num),
        fun x y _ => relErrBound_self 8 _ (by norm_num),
        fun x k _ => relErrBound_self 8 _ (by norm_num),
        fun x => relErrBound_self 8 _ (by norm_num),
        fun x => relErrBound_self 8 _ (by norm_num),
        fun x => relErrBound_self 8 _ (by norm_num),
        fun x _ => relErrBound_self 8 _ (by norm_num),
        fun x y _ => relErrBound_self 8 _ (by norm_num),
        fun x k _ => relErrBound_self 8 _ (by norm_num),
        fun z _ => complexRelErrBound_self 6 _ (by norm_num),
        fun z => complexRelErrBound_self 16 _ (by norm_num),
        ?_, ?_,
        fun z => complexRelErrBound_self 4 _ (by norm_num),
        fun z w => complexRelErrBound_self 4 _ (by norm_num),
        fun z w _ => complexRelErrBound_self 8 _ (by norm_num),
        fun z => ⟨fun hz => by simp [L, witnessLibs, hz],
          fun hne => by simp only [L, witnessLibs, hne, ↓reduceIte, sub_self, abs_zero]; linarith [u_pos]⟩⟩
      · intro z
        refine ⟨fun hz => ?_, fun _ _ => ?_⟩
        · have hzeq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
          rw [hzeq]; dsimp only [L, witnessLibs]
          rw [← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨relErrBound_self 4 _ (by norm_num), rfl⟩
        · dsimp only [L, witnessLibs]
          simp only [sub_self, norm_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt u_pos)) (le_of_lt (Real.cosh_pos _))
      · intro z
        refine ⟨fun hz => ?_, fun _ _ => ?_⟩
        · have hzeq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
          rw [hzeq]; dsimp only [L, witnessLibs]
          rw [← Complex.ofReal_cos, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨relErrBound_self 4 _ (by norm_num), rfl⟩
        · dsimp only [L, witnessLibs]
          simp only [sub_self, norm_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt u_pos)) (le_of_lt (Real.cosh_pos _))
    · intro n
      refine ⟨1, ?_, ?_, by simp [L, witnessLibs]⟩
      · have h1 : 0 ≤ 1 - u := by
          have : u < 1 := by
            unfold u
            calc (2 : ℝ) ^ (-53 : ℤ) < (2 : ℝ) ^ (0 : ℤ) :=
                  zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (-53 : ℤ) < 0)
              _ = 1 := by simp
          linarith
        have h2 : 1 - u ≤ 1 := by linarith [u_pos]
        nlinarith [sq_nonneg (1 - u)]
      · have hpos : 0 < 1 - u := by
          have : u < 1 := by
            unfold u
            calc (2 : ℝ) ^ (-53 : ℤ) < (2 : ℝ) ^ (0 : ℤ) :=
                  zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (-53 : ℤ) < 0)
              _ = 1 := by simp
          linarith
        have hle1 : (1 - u) ^ (3 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hpos) (by linarith [u_pos])
        rw [zpow_neg, show ((3 : ℤ) : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
        exact (one_le_inv₀ (pow_pos hpos 3)).mpr hle1
    · intro v; simp only [L, witnessLibs, id_eq, sub_self, abs_zero]; positivity
    · intro x _ _; simp [L, witnessLibs]
    · intro site R S hR hS atRow V axRow
      dsimp only [L, witnessLibs, IsEinsum3Result]
      left
      refine ⟨fun i => if site = 0 then (leftDotTree hS (V i) axRow).evalRN M
          else (rightDotTree hS (V i) axRow).evalRN M, ?_, ?_⟩
      · intro i
        split_ifs
        · exact ⟨leftDotTree hS (V i) axRow, by rw [leftDotTree_leafPairs], rfl⟩
        · exact ⟨rightDotTree hS (V i) axRow, by rw [rightDotTree_leafPairs], rfl⟩
      · split_ifs
        · exact ⟨leftDotTree hR atRow _, by rw [leftDotTree_leafPairs], rfl⟩
        · exact ⟨rightDotTree hR atRow _, by rw [rightDotTree_leafPairs], rfl⟩
  have h1_add_u : M.add_rn oneFloat64 (.finite u isFloat64_u) = oneFloat64 := by
    rw [M.add_rn_eq]; dsimp only [ieeeAdd, oneFloat64]
    unfold roundRNVal
    have hle : |M.rn (1 + u)| ≤ omegaMax := by
      rw [rn_one_add_u M, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      exact le_omegaMax_of_le_two_pow_1023 (by
        calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by simp
          _ ≤ (2 : ℝ) ^ (1023 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023))
    rw [dif_pos hle]
    congr 1
    exact rn_one_add_u M
  have hu_add_u : M.add_rn (.finite u isFloat64_u) (.finite u isFloat64_u) =
      .finite (2 * u) isFloat64_two_u := by
    rw [M.add_rn_eq]; dsimp only [ieeeAdd]
    rw [show u + u = 2 * u by ring]
    exact roundRNVal_eq_of_isFloat64 M isFloat64_two_u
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
  have hv2_norm : Real.sqrt (∑ i : Fin 2, (v2 i) ^ 2) = 5 := by
    rw [Fin.sum_univ_two]; norm_num [v2]
  have h5_normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ 5 ∧ (5 : ℝ) ≤ omegaMax := by
    constructor
    · calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)
        _ = 1 := by simp
        _ ≤ 5 := by norm_num
    · exact le_omegaMax_of_le_two_pow_1023 (by
        calc (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℤ) := by norm_num
          _ ≤ (2 : ℝ) ^ (1023 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 : ℤ) ≤ 1023))
  refine ⟨hOut, ?_, ?_, ?_, ?_, ?_, rfl, ne_of_gt (Real.cosh_pos 1),
    csqrtExact_neg_one, by dsimp only [L, witnessLibs]; rw [csqrtExact_neg_one]; exact Complex.I_ne_zero,
    ?_, ?_⟩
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
  · dsimp only [L, witnessLibs]
    rw [hv2_norm, if_pos rfl, if_neg one_ne_zero, if_pos h5_normal]
    linarith [u_pos]
  · dsimp only [L, witnessLibs]; rw [if_pos rfl, hv2_norm]
  · dsimp only [L, witnessLibs]; rw [if_pos rfl, hv2_norm]; norm_num

end OutsideFactsV3

def OUTSIDE_V3_TO_OLD : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV3), OutsideFactsV3 M L → OutsideFacts M

def OUTSIDE_V3_WITNESS : Prop :=
  ∃ (M : ArithModel) (L : ArithLibsV3), OutsideFactsV3 M L

end NSOrbit
