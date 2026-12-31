import NSOrbit.Statements.Rnd3aDefsA

open scoped BigOperators Classical
open NSOrbit.Rnd3a

namespace NSOrbit

def RND_200 : Prop :=
  (∀ (M : ArithModel) (j : ℕ) (y y' : ℝ),
    0 ≤ y → HasCount j y y' →
    (y' = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |y'|) → |y'| ≤ omegaMax →
    HasCount (j + 1) y (M.rn y')) ∧
  (∀ (j k : ℕ) (y z y' z' : ℝ),
    0 ≤ y → 0 ≤ z → HasCount j y y' → HasCount k z z' →
    HasCount (j + k) (y * z) (y' * z') ∧
      (0 < z → HasCount (j + k) (y / z) (y' / z'))) ∧
  (∀ (j k : ℕ) (y z y' z' : ℝ),
    0 ≤ y → 0 ≤ z → HasCount j y y' → HasCount k z z' →
    HasCount (max j k) (y + z) (y' + z')) ∧
  (∀ (M : ArithModel) (N : ℕ) (_hN : 0 < N) (k : Fin N → ℕ) (y : Fin N → ℝ)
    (y' : Fin N → Float64Val) (s' : Float64Val),
    (∀ i, 0 ≤ y i) → (∀ i, (y' i).IsFin) → (∀ i, HasCount (k i) (y i) (y' i).val) →
    OutsideFactsV3.IsSumTreeResult M y' s' → s'.IsFin →
    HasCount ((Finset.univ.sup k) + (N - 1)) (∑ i, y i) s'.val) ∧
  (∀ (k : ℕ) (ρ : ℝ),
    2 * (k : ℝ) * u ≤ 1 →
    (1 - u) ^ k ≤ ρ → ρ ≤ ((1 - u) ^ k)⁻¹ →
    1 - (k : ℝ) * u ≤ ρ ∧ ρ ≤ 1 + (k : ℝ) * u + 2 * (k : ℝ) ^ 2 * u ^ 2) ∧
  (∀ (M : ArithModel) (j : ℕ) (y : ℝ) (y' c : Float64Val) (kap : ℝ),
    0 ≤ y → y'.IsFin → c.IsFin → HasCount j y y'.val →
    c.val = 1 + kap → 0 ≤ kap →
    ((j : ℝ) + 1) * u * (1 + kap) ≤ kap →
    (y'.val * c.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ y'.val * c.val) →
    y'.val * c.val ≤ omegaMax →
    y ≤ (M.mul_rn y' c).val)

def RND_201 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5),
    let eqVal (e : FloatExpr) (r : ℝ) : Prop := (e.eval M L).IsFin ∧ e.num M L = r
    eqVal (1 + 1e-15) (1 + 10 * u) ∧
    eqVal (1 + 1e-14) (1 + 90 * u) ∧
    eqVal (1 + 1e-13) (1 + 900 * u) ∧
    eqVal (1 - 1e-13) (1 - 901 * u) ∧
    eqVal UP (1 + 9008 * u) ∧
    eqVal DOWN (1 - 9008 * u) ∧
    eqVal (1 + 1e-11) (1 + 90072 * u) ∧
    eqVal (1 + 1e-10) (1 + 900720 * u) ∧
    eqVal (1 + 1e-9) (1 + 9007200 * u) ∧
    eqVal (1 + FloatExpr.lit ((2 : ℝ) ^ (-51 : ℤ))) (1 + 4 * u) ∧
    eqVal (FloatExpr.lit ((2 : ℝ) ^ (-50 : ℤ))) (8 * u) ∧
    eqVal (FloatExpr.lit ((2 : ℝ) ^ (-40 : ℤ))) (8192 * u) ∧
    eqVal (FloatExpr.lit ((2 : ℝ) ^ (-30 : ℤ))) ((2 : ℝ) ^ (23 : ℕ) * u) ∧
    (∀ k ∈ ({9, 10, 11, 12, 13, 14, 15} : Finset ℕ),
      |M.rn (1 / (10 : ℝ) ^ k) - 1 / (10 : ℝ) ^ k| ≤ u * (1 / (10 : ℝ) ^ k) ∧
        (1 : ℝ) / (10 : ℝ) ^ k = ((2 : ℝ) ^ (53 : ℕ) / (10 : ℝ) ^ k) * u)

def RND_202 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (k : ℕ) (v : ℝ) (v' : Float64Val),
    0 ≤ v → v'.IsFin → k ≤ 5000 → HasCount k v v'.val →
    (upward (.held v')).InRange M L →
    (1 + 4000 * u) * v ≤ (upward (.held v')).num M L

def RND_203 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (k : ℕ) (a' b' : Float64Val) (b : ℝ),
    a'.IsFin → 0 ≤ b → b'.IsFin → 0 ≤ b'.val → k ≤ 5000 → HasCount k b b'.val →
    (below (.held a') (.held b')).InRange M L →
    (below (.held a') (.held b')).num M L ≤ a'.val - b - 800 * u * (|a'.val| + b)

def RND_204 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (v : Float64Val),
    v.IsFin → ((raiseUp (.held v)).eval M L).IsFin →
    v.val + 8990 * u * |v.val| + (toFloat M (1 / 10 ^ 300)).val / 2 ≤
      (raiseUp (.held v)).num M L

def RND_205 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (a b : Float64Val),
    a.IsFin → b.IsFin → (lowerDifference (.held a) (.held b)).InRange M L →
    (lowerDifference (.held a) (.held b)).num M L ≤
      a.val - b.val - 90000 * u * (|a.val| + |b.val|)

def RND_206 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (x : ℝ),
    (x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) * (10 : ℝ) ^ (16 : ℕ) ≤ |x|) →
    |x| ≤ (10 : ℝ) ^ (300 : ℕ) →
    let sd := (shadeDown x).eval M L
    sd.IsFin ∧
      sd.val ≤ x - 6 * u * |x| ∧
      (0 < x → x * (1 - 13 * u) ≤ sd.val ∧ 0 < sd.val) ∧
      (x = 0 → sd.val = 0)

def RND_207 : Prop :=
  (∀ (K : Float64Val) (q : ℝ),
    0 ≤ q → 0 < K.val → RootConstantTest K q → Real.sqrt q ≤ K.val) ∧
  (∀ K : Float64Val, 0 < K.val → RootConstantTest K (7 / 2) → Real.sqrt (7 / 2) ≤ K.val) ∧
  (∀ K : Float64Val, 0 < K.val → RootConstantTest K (9 / 2) → 3 / Real.sqrt 2 ≤ K.val) ∧
  (∀ K : Float64Val, 0 < K.val → RootConstantTest K (9 / 8) → 3 / Real.sqrt 8 ≤ K.val)

def RND_208 : Prop :=
  piBelow < piDouble ∧ piDouble < Real.pi ∧ Real.pi < piDouble * (1 + u / 2)

def RND_210 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (rNear rFar : Float64Val) (C : FieldConstants)
    (ell aOmega aS aV : Float64Val),
    rNear.IsFin → rFar.IsFin → C.kappa.IsFin → C.lam.IsFin → C.g0.IsFin → C.gPrime.IsFin →
    ell.IsFin → aOmega.IsFin → aS.IsFin → aV.IsFin →
    0 ≤ rNear.val → 0 ≤ rFar.val → rNear.val ≤ rFar.val →
    0 ≤ C.kappa.val → 0 ≤ C.g0.val → 0 ≤ C.gPrime.val → 0 < ell.val →
    (tailAomega rNear rFar C (.held aOmega) (.held aS) (.held aV)).InRange M L →
    (tailAs rNear rFar C ell (.held aOmega) (.held aS) (.held aV)).InRange M L →
    (tailAv rNear rFar C ell (.held aOmega) (.held aS) (.held aV)).InRange M L →
    cellAomega rNear.val rFar.val C.lam.val aOmega.val ≤
        (tailAomega rNear rFar C (.held aOmega) (.held aS) (.held aV)).num M L ∧
      cellAs rNear.val rFar.val C.kappa.val (C.g0.val + C.gPrime.val) ell.val aS.val ≤
        (tailAs rNear rFar C ell (.held aOmega) (.held aS) (.held aV)).num M L ∧
      cellAv rNear.val rFar.val C.kappa.val (C.g0.val + C.gPrime.val) ell.val aV.val ≤
        (tailAv rNear rFar C ell (.held aOmega) (.held aS) (.held aV)).num M L

def RND_211 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (box : CellBox) (k : ℤ) (Q : ℕ)
    (e eOmega extraS extraV : Float64Val) (C : FieldConstants) (ell aOmega aS aV : Float64Val)
    (b : TailBudgets),
    let rf := radialFactors box
    let rNear := rf.1
    let rFar := rf.2
    M2Exact box k Q e eOmega extraS extraV b →
    C.kappa.IsFin → C.lam.IsFin → C.g0.IsFin → C.gPrime.IsFin →
    ell.IsFin → aOmega.IsFin → aS.IsFin → aV.IsFin →
    0 ≤ box.r1.val → box.r1.val ≤ box.r2.val →
    0 ≤ C.kappa.val → 0 ≤ C.g0.val → 0 ≤ C.gPrime.val → 0 < ell.val →
    b.Aomega = (tailAomega rNear rFar C (.held aOmega) (.held aS) (.held aV)).eval M L →
    b.As = (tailAs rNear rFar C ell (.held aOmega) (.held aS) (.held aV)).eval M L →
    b.Av = (tailAv rNear rFar C ell (.held aOmega) (.held aS) (.held aV)).eval M L →
    (tailAomega rNear rFar C (.held aOmega) (.held aS) (.held aV)).InRange M L →
    (tailAs rNear rFar C ell (.held aOmega) (.held aS) (.held aV)).InRange M L →
    (tailAv rNear rFar C ell (.held aOmega) (.held aS) (.held aV)).InRange M L →
    cellAs rNear.val rFar.val C.kappa.val (C.g0.val + C.gPrime.val) ell.val aS.val
        + 2 * max 0
          (cellAomega rNear.val rFar.val C.lam.val aOmega.val
            - eOmega.val * tailLambdaOmega k Q box)
        + b.betaS.val + b.lambdaS.val + b.gammaS.val + b.avK.val / tailLambdaV Q box
      ≤ e.val * tailLambda k Q box ∧
    max 0
        (cellAv rNear.val rFar.val C.kappa.val (C.g0.val + C.gPrime.val) ell.val aV.val
          + b.betaV.val + b.lambdaV.val + b.gammaV.val)
      ≤ b.avK.val ∧
    0 < b.betaS.val ∧ 0 < b.lambdaS.val ∧ 0 < b.betaV.val ∧ 0 < b.lambdaV.val ∧
    0 ≤ b.gammaS.val ∧ b.gammaV.val = 0

def RND_212 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (r2 : Float64Val) (k : ℕ) (C : FieldConstants)
    (ell e eOmega aOmega aS aV add0 add1 add2 : Float64Val),
    r2.IsFin → C.kappa.IsFin → C.lam.IsFin → C.g0.IsFin → C.gPrime.IsFin → ell.IsFin →
    e.IsFin → eOmega.IsFin → aOmega.IsFin → aS.IsFin → aV.IsFin →
    add0.IsFin → add1.IsFin → add2.IsFin →
    2 ≤ k → 0 < r2.val → 0 ≤ e.val → 0 ≤ eOmega.val →
    0 ≤ C.kappa.val → 0 ≤ C.g0.val → 0 ≤ C.gPrime.val → 0 < ell.val →
    0 ≤ add0.val → 0 ≤ add1.val → 0 ≤ add2.val →
    (bandLambdaS r2 k C ell (.held e) (.held eOmega) (.held aOmega) (.held aS) (.held aV)
      (.held add0) (.held add1) (.held add2)).InRange M L →
    |L.powIntHost pySite r2.val 2 - r2.val ^ (2 : ℕ)| ≤ 8 * u * r2.val ^ (2 : ℕ) →
    (bandLambdaS r2 k C ell (.held e) (.held eOmega) (.held aOmega) (.held aS) (.held aV)
      (.held add0) (.held add1) (.held add2)).num M L ≤
      cellBandLambdaS k r2.val e.val eOmega.val
        (aOmega.val - add0.val) (aS.val - add1.val) (aV.val - add2.val)
        C.kappa.val C.lam.val C.g0.val C.gPrime.val ell.val

def RND_213 : Prop :=
  ∀ (aw as av lam g0 g1 kc aw' as' av' lam' g0' g1' kc' rLow rUp ell e ew r2 : ℝ) (k : ℕ),
    0 ≤ rLow → 0 ≤ rUp → 0 < ell → 0 ≤ e → 0 ≤ ew → 2 ≤ k → 0 < r2 →
    aw' ≤ aw → as' ≤ as → av' ≤ av →
    lam ≤ lam' → 0 ≤ g0 → g0 ≤ g0' → 0 ≤ g1 → g1 ≤ g1' → 0 ≤ kc → kc ≤ kc' →
    (cellAomega rLow rUp lam aw ≤ cellAomega rLow rUp lam' aw' ∧
      cellAs rLow rUp kc (g0 + g1) ell as ≤ cellAs rLow rUp kc' (g0' + g1') ell as' ∧
      cellAv rLow rUp kc (g0 + g1) ell av ≤ cellAv rLow rUp kc' (g0' + g1') ell av') ∧
    cellBandLambdaS k r2 e ew aw' as' av' kc' lam' g0' g1' ell ≤
      cellBandLambdaS k r2 e ew aw as av kc lam g0 g1 ell

end NSOrbit
