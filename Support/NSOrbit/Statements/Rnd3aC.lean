import NSOrbit.Statements.Rnd3aDefsA
import NSOrbit.Statements.Rnd3aDefsB

open scoped BigOperators Classical
open NSOrbit.Rnd3a

namespace NSOrbit

namespace Rnd3aC

def InnerChainFin (M : ArithModel) : CF → List (CF × CF) → Prop
  | acc, [] => acc.IsFin
  | acc, t :: ts =>
      let r1 := M.fma_rn t.1.1 t.2.1 acc.1
      let r2 := M.fma_rn t.1.2.neg t.2.2 r1
      let i1 := M.fma_rn t.1.2 t.2.1 acc.2
      let i2 := M.fma_rn t.1.1 t.2.2 i1
      r1.IsFin ∧ r2.IsFin ∧ i1.IsFin ∧ i2.IsFin ∧ InnerChainFin M (r2, i2) ts

def OuterChainFin (M : ArithModel) : Float64Val → List (CF × CF) → Prop
  | acc, [] => acc.IsFin
  | acc, t :: ts =>
      let r1 := M.fma_rn t.1.1 t.2.1 acc
      let r2 := M.fma_rn t.1.2.neg t.2.2 r1
      r1.IsFin ∧ r2.IsFin ∧ OuterChainFin M r2 ts

def SampleAllFin (M : ArithModel) {nP nh G N1 N2 : ℕ} {κ : Type}
    (F : SampledField nP nh G N1 N2 κ) (complexField : Bool) (hG : 0 < G)
    (x : Fin nP) (a : Fin N1) (b : Fin N2) (c : κ) : Prop :=
  let grpTs (j : Fin G) :=
    ((List.finRange nh).filter fun h => decide (F.grp h = j)).map fun h =>
      (F.hd x h c, phaseEntry F.roots1 (F.n h) a)
  if complexField then InnerChainFin M (float64Zero, float64Zero) (grpTs ⟨0, hG⟩)
  else (∀ j : Fin G, InnerChainFin M (float64Zero, float64Zero) (grpTs j)) ∧
    OuterChainFin M float64Zero
      ((List.finRange G).map fun j => (F.group M x a j c, phaseEntry F.roots2 (F.l j) b))

def RootsOk {N : ℕ} (w : Fin N → CF) : Prop :=
  ∀ m : Fin N, (w m).IsFin ∧
    ‖(w m).val - unitRoot N (m : ℤ)‖ ≤ u * (1 + (2 : ℝ) ^ (-40 : ℤ)) ∧
    ‖(w m).val‖ ≤ 1 + 2 * u

noncomputable def hermitianQuad (d1 d2 d3 : ℝ) (e12 e13 e23 : ℂ) (x : Fin 3 → ℂ) : ℝ :=
  d1 * ‖x 0‖ ^ 2 + d2 * ‖x 1‖ ^ 2 + d3 * ‖x 2‖ ^ 2
    + 2 * (starRingEnd ℂ (x 0) * e12 * x 1 + starRingEnd ℂ (x 0) * e13 * x 2
      + starRingEnd ℂ (x 1) * e23 * x 2).re

end Rnd3aC

def RND_230 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (N : ℕ) (w : Fin N → CF),
    0 < N →
    (∀ mid rad : ℝ, 0 ≤ rad → ∀ t : ℝ, |t - mid| ≤ rad → t ≤ L.arbUpper (mid, rad)) →
    (∀ y : ℝ,
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |y| → |L.arbFloat y - y| ≤ 2 * u * |y|) ∧
      (|y| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat y - y| ≤ etaMin)) →
    IsRootsOfUnity M L N w →
    ∀ m : Fin N,
      ‖(w m).val - unitRoot N (m : ℤ)‖ ≤ u * (1 + (2 : ℝ) ^ (-40 : ℤ)) ∧
        ‖(w m).val‖ ≤ 1 + 2 * u

def RND_231 : Prop :=
  ∀ (M : ArithModel) {nP nh G N1 N2 : ℕ} {κ : Type}
    (F : SampledField nP nh G N1 N2 κ) (V : Fin nP → Fin nh → κ → ℂ)
    (complexField : Bool) (hG : 0 < G) (x : Fin nP) (a : Fin N1) (b : Fin N2) (c : κ),
    F.Layout complexField →
    Rnd3aC.RootsOk F.roots1 → Rnd3aC.RootsOk F.roots2 →
    (∀ h : Fin nh, ∃ tl : CF, HBall (V x h c) (F.hd x h c) tl (F.rad x h c)) →
    Rnd3aC.SampleAllFin M F complexField hG x a b c →
    let g := F.sample M complexField hG x a b c
    if complexField then
      ‖g.val - exactComplexSample F V x a c‖ ≤
        (1 + (2 : ℝ) ^ (-29 : ℤ)) * sampleErrorSize F x c + 1 / 10 ^ 300
    else
      |g.1.val - exactRealSample F V x a b c| ≤
        (1 + (2 : ℝ) ^ (-29 : ℤ)) * sampleErrorSize F x c + 1 / 10 ^ 300

def RND_232 : Prop :=
  (∀ (M : ArithModel) (L : ArithLibsV5) {nP nh G N1 N2 : ℕ} {κ : Type} [Fintype κ]
    (F : SampledField nP nh G N1 N2 κ) (V : Fin nP → Fin nh → κ → ℂ)
    (complexField : Bool) (hG : 0 < G) (err : Float64Val),
    Fintype.card κ ≤ 9 →
    F.Layout complexField →
    Rnd3aC.RootsOk F.roots1 → Rnd3aC.RootsOk F.roots2 →
    (∀ x h c, ∃ tl : CF, HBall (V x h c) (F.hd x h c) tl (F.rad x h c)) →
    (∀ x a b c, Rnd3aC.SampleAllFin M F complexField hG x a b c) →
    (∀ z : ℝ, 0 < z → OutsideFactsV2.RelErrBound 8 (z ^ (1 / 2 : ℝ)) (L.powHost pySite z (1 / 2))) →
    L.powHost pySite 0 (1 / 2) = 0 →
    IsSampleError M L F err → err.IsFin →
    ∀ (x : Fin nP) (a : Fin N1) (b : Fin N2),
      2 * Real.sqrt (∑ c : κ,
          if complexField then
            ‖(F.sample M complexField hG x a b c).val - exactComplexSample F V x a c‖ ^ 2
          else ((F.sample M complexField hG x a b c).1.val - exactRealSample F V x a b c) ^ 2)
        - 1 / 10 ^ 150 ≤ err.val) ∧
  (∀ (M : ArithModel) (L : ArithLibsV5) {nP nh G N1 N2 : ℕ}
    (F : SampledField nP nh G N1 N2 (Fin 3 × Fin 3)) (V : Fin nP → Fin nh → Fin 3 × Fin 3 → ℂ)
    (hG : 0 < G) (err : Float64Val),
    F.Layout false →
    Rnd3aC.RootsOk F.roots1 → Rnd3aC.RootsOk F.roots2 →
    (∀ x h c, ∃ tl : CF, HBall (V x h c) (F.hd x h c) tl (F.rad x h c)) →
    (∀ x h r s, V x h (r, s) = V x h (s, r)) →
    (∀ x a b c, Rnd3aC.SampleAllFin M F false hG x a b c) →
    (∀ z : ℝ, 0 < z → OutsideFactsV2.RelErrBound 8 (z ^ (1 / 2 : ℝ)) (L.powHost pySite z (1 / 2))) →
    L.powHost pySite 0 (1 / 2) = 0 →
    IsSampleError M L F err → err.IsFin →
    ∀ (x : Fin nP) (a : Fin N1) (b : Fin N2),
      let gHat (r s : Fin 3) : ℝ :=
        if r ≤ s then (F.sample M false hG x a b (r, s)).1.val
        else (F.sample M false hG x a b (s, r)).1.val
      Real.sqrt (∑ r : Fin 3, ∑ s : Fin 3, (gHat r s - exactRealSample F V x a b (r, s)) ^ 2) ≤
        err.val / Real.sqrt 2 + 1 / 10 ^ 150)

def RND_233 : Prop :=
  ∀ (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF),
    d1.IsFin → d2.IsFin → d3.IsFin → e12.IsFin → e13.IsFin → e23.IsFin →
    HermitianPositive M d1 d2 d3 e12 e13 e23 →
    ∀ x : Fin 3 → ℂ,
      -minorsSize d1 d2 d3 e12 e13 e23 * (∑ i : Fin 3, ‖x i‖ ^ 2) / (10 : ℝ) ^ (32 : ℕ) ≤
        Rnd3aC.hermitianQuad d1.val d2.val d3.val e12.val e13.val e23.val x

def RND_234 : Prop :=
  ∀ (M : ArithModel) (u1 : Float64Val),
    u1.IsFin → (1 : ℝ) / 10 ^ (91 : ℕ) ≤ u1.val →
    (∀ g : Fin 3 → CF, (∀ c, (g c).IsFin) → VectorHolds M u1 g →
      Real.sqrt (∑ c : Fin 3, ‖(g c).val‖ ^ 2) ≤ u1.val * (1 + 20 * u) + 1 / 10 ^ 150) ∧
    (∀ (complexField : Bool) (g : Fin 3 × Fin 3 → CF),
      (∀ p, (g p).IsFin) → (complexField = false → ∀ p, (g p).2 = float64Zero) →
      MatrixHolds M complexField u1 g →
      ∀ x : Fin 3 → ℂ,
        Real.sqrt (∑ r : Fin 3, ‖∑ s : Fin 3, (g (r, s)).val * x s‖ ^ 2) ≤
          (u1.val * (1 + 20 * u) + 1 / 10 ^ 150) * Real.sqrt (∑ s : Fin 3, ‖x s‖ ^ 2))

def RND_235 : Prop :=
  (∀ (M : ArithModel) (L : ArithLibsV5) {nP nh G N1 N2 : ℕ}
    (F : SampledField nP nh G N1 N2 (Fin 3)) (V : Fin nP → Fin nh → Fin 3 → ℂ)
    (complexField : Bool) (hG : 0 < G) (err U Lo : Float64Val),
    F.Layout complexField →
    Rnd3aC.RootsOk F.roots1 → Rnd3aC.RootsOk F.roots2 →
    (∀ x h c, ∃ tl : CF, HBall (V x h c) (F.hd x h c) tl (F.rad x h c)) →
    (∀ x a b c, Rnd3aC.SampleAllFin M F complexField hG x a b c) →
    (∀ z : ℝ, 0 < z → OutsideFactsV2.RelErrBound 8 (z ^ (1 / 2 : ℝ)) (L.powHost pySite z (1 / 2))) →
    L.powHost pySite 0 (1 / 2) = 0 →
    IsSampleError M L F err →
    SampledBoundReturned M L false
      (fun u _ => ∀ x a b, VectorHolds M u fun c => F.sample M complexField hG x a b c)
      err U Lo →
    U.IsFin →
    ∀ (x : Fin nP) (a : Fin N1) (b : Fin N2),
      Real.sqrt (∑ c : Fin 3,
        if complexField then ‖exactComplexSample F V x a c‖ ^ 2
        else exactRealSample F V x a b c ^ 2) ≤ U.val) ∧
  (∀ (M : ArithModel) (L : ArithLibsV5) {nP nh G N1 N2 : ℕ}
    (F : SampledField nP nh G N1 N2 (Fin 3 × Fin 3)) (V : Fin nP → Fin nh → Fin 3 × Fin 3 → ℂ)
    (complexField : Bool) (hG : 0 < G) (err U Lo : Float64Val),
    F.Layout complexField →
    Rnd3aC.RootsOk F.roots1 → Rnd3aC.RootsOk F.roots2 →
    (∀ x h c, ∃ tl : CF, HBall (V x h c) (F.hd x h c) tl (F.rad x h c)) →
    (∀ x a b c, Rnd3aC.SampleAllFin M F complexField hG x a b c) →
    (∀ z : ℝ, 0 < z → OutsideFactsV2.RelErrBound 8 (z ^ (1 / 2 : ℝ)) (L.powHost pySite z (1 / 2))) →
    L.powHost pySite 0 (1 / 2) = 0 →
    IsSampleError M L F err →
    SampledBoundReturned M L false
      (fun u _ => ∀ x a b, MatrixHolds M complexField u fun p => F.sample M complexField hG x a b p)
      err U Lo →
    U.IsFin →
    ∀ (x : Fin nP) (a : Fin N1) (b : Fin N2) (v : Fin 3 → ℂ),
      Real.sqrt (∑ r : Fin 3,
          ‖∑ s : Fin 3,
            (if complexField then exactComplexSample F V x a (r, s)
              else (exactRealSample F V x a b (r, s) : ℂ)) * v s‖ ^ 2) ≤
        U.val * Real.sqrt (∑ s : Fin 3, ‖v s‖ ^ 2))

def RND_236 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) {nP nh G N1 N2 : ℕ}
    (F : SampledField nP nh G N1 N2 (Fin 3 × Fin 3)) (V : Fin nP → Fin nh → Fin 3 × Fin 3 → ℂ)
    (hG : 0 < G) (err U Lo : Float64Val),
    F.Layout false →
    Rnd3aC.RootsOk F.roots1 → Rnd3aC.RootsOk F.roots2 →
    (∀ x h c, ∃ tl : CF, HBall (V x h c) (F.hd x h c) tl (F.rad x h c)) →
    (∀ x h r s, V x h (r, s) = V x h (s, r)) →
    (∀ x a b c, Rnd3aC.SampleAllFin M F false hG x a b c) →
    (∀ z : ℝ, 0 < z → OutsideFactsV2.RelErrBound 8 (z ^ (1 / 2 : ℝ)) (L.powHost pySite z (1 / 2))) →
    L.powHost pySite 0 (1 / 2) = 0 →
    IsSampleError M L F err →
    SampledBoundReturned M L true
      (fun u l => ∀ x a b, SymmetricHolds M u l fun p => (F.sample M false hG x a b p).1)
      err U Lo →
    U.IsFin → Lo.IsFin →
    ∀ (x : Fin nP) (a : Fin N1) (b : Fin N2) (v : Fin 3 → ℝ),
      ∑ i : Fin 3, v i ^ 2 = 1 →
      let q := ∑ r : Fin 3, ∑ s : Fin 3, v r * exactRealSample F V x a b (r, s) * v s
      Lo.val ≤ q ∧ q ≤ U.val

def RND_237 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (mathCos : ℝ → ℝ) (os d n1 n2 : ℕ),
    2 ≤ os → CosClose mathCos →
    d + 2 < 2 ^ 53 → 2 * os * (d + 2) < 2 ^ 53 →
    n1 < 2 ^ 53 → anglesOf os n1 < 2 ^ 53 →
    n2 < 2 ^ 53 → anglesOf os n2 < 2 ^ 53 →
    let F' := (samplingFactor mathCos os d n1 n2).eval M L
    let Fac := samplingFac os d n1 n2
    F'.IsFin ∧ Fac * (1 + 4000 * u) ≤ F'.val ∧ Fac ≤ 4 * (1 + 1 / 10 ^ 10) ∧ F'.val ≤ 5

def RND_238 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (mathCos : ℝ → ℝ) (os d n1 n2 : ℕ) (U : Float64Val),
    2 ≤ os → CosClose mathCos →
    d + 2 < 2 ^ 53 → 2 * os * (d + 2) < 2 ^ 53 →
    n1 < 2 ^ 53 → anglesOf os n1 < 2 ^ 53 →
    n2 < 2 ^ 53 → anglesOf os n2 < 2 ^ 53 →
    U.IsFin → (U.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ U.val) →
    let F' := (samplingFactor mathCos os d n1 n2).eval M L
    let val' := (supNorm U F').eval M L
    val'.IsFin → U.val * samplingFac os d n1 n2 ≤ val'.val

def RND_239 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (mathCos : ℝ → ℝ) (os d n1 n2 : ℕ) (U Lo : Float64Val),
    2 ≤ os → CosClose mathCos →
    d + 2 < 2 ^ 53 → 2 * os * (d + 2) < 2 ^ 53 →
    n1 < 2 ^ 53 → anglesOf os n1 < 2 ^ 53 →
    n2 < 2 ^ 53 → anglesOf os n2 < 2 ^ 53 →
    U.IsFin → Lo.IsFin → Lo.val ≤ U.val →
    (|U.val| + |Lo.val| = 0 ∨ (1 : ℝ) / 10 ^ (91 : ℕ) ≤ |U.val| + |Lo.val|) →
    let F' := (samplingFactor mathCos os d n1 n2).eval M L
    let val' := (supMax U Lo F').eval M L
    val'.IsFin →
    (U.val + Lo.val) / 2 + samplingFac os d n1 n2 * ((U.val - Lo.val) / 2) ≤ val'.val

def RND_240 : Prop :=
  ∀ (M : ArithModel) {ι : Type} (g11 g22 g33 : ι → Float64Val),
    (∀ i, (g11 i).IsFin ∧ (g22 i).IsFin ∧ (g33 i).IsFin) →
    TraceFree M g11 g22 g33 →
    ∀ i, (g11 i).val + (g22 i).val + (g33 i).val = 0

def RND_241 : Prop :=
  (∀ (M : ArithModel) (r1 r2 z1 z2 hr hz : Float64Val),
    r1.val < r2.val → z1.val < z2.val →
    ExactLength M r1 r2 hr → ExactLength M z1 z2 hz →
    hr.val = r2.val - r1.val ∧ hz.val = z2.val - z1.val) ∧
  (∀ (a b : CF), a.IsFin → b.IsFin → EqConj a b → b.val = starRingEnd ℂ a.val) ∧
  (∀ (a b : CF), a.IsFin → b.IsFin → EqEntry a b → b.val = a.val)

def RND_242 : Prop :=
  ∀ (M : ArithModel) {nR nO : ℕ} (source : Fin nR → Fin nO → Prop)
    (eps : Float64Val) (W : Fin nR → Fin nO → Float64Val),
    IsClosingTable M source W →
    CloseSourcesTest M eps W →
    (∀ i j, source i j → 0 < (W i j).val) ∧
    (∀ i,
      (∑ j : Fin nO, if source i j then 1 / (W i j).val else 0) ≤ 1 ∧
      ∀ z : Fin nO → ℂ, (∀ j, ¬ source i j → z j = 0) →
        ‖∑ j : Fin nO, z j‖ ^ 2 ≤ ∑ j : Fin nO, (W i j).val * ‖z j‖ ^ 2) ∧
    (0 ≤ eps.val ∧ eps.val < 1 / 10 ^ 6 ∧ closingFactor eps = 1 / (1 - eps.val))

def RND_243 : Prop :=
  (∀ (axis : Bool) (j : ℕ),
    (basisPoly axis j).natDegree = j ∧
    (axis = true →
      Polynomial.X + Polynomial.C (1 : ℝ) ∣
        legendreP j + legendreP (j + 1))) ∧
  (∀ (axis : Bool) (a b : ℝ), a < b →
    let w (r : ℝ) : ℝ := if axis then r - a else 1
    let f (j : ℕ) (r : ℝ) : ℝ :=
      basisScale axis j * intervalUnit axis (b - a) *
        (basisPoly axis j).eval ((2 * r - (a + b)) / (b - a))
    let p (i : ℕ) (r : ℝ) : ℝ :=
      legendreScale i * Real.sqrt (2 / (b - a)) *
        (legendreP i).eval ((2 * r - (a + b)) / (b - a))
    (∀ i j, intervalR axis a b i j = ∫ r in a..b, r * f j r * f i r * w r) ∧
    (∀ i j, intervalD axis a b i j = ∫ r in a..b, deriv (f j) r * f i r * w r) ∧
    (∀ j, intervalEnd axis a b (-1) j = f j a ∧ intervalEnd axis a b 1 j = f j b) ∧
    (∀ i j, intervalC axis a b i j = ∫ r in a..b, f j r * p i r)) ∧
  (∀ (axis : Bool) (i j : ℕ),
    (1 < ((i : ℤ) - (j : ℤ)).natAbs →
      polyIntegral (Polynomial.X * basisPoly axis j * basisPoly axis i * basisWeight axis) *
        basisScale axis i * basisScale axis j = 0) ∧
    (j ≤ i →
      polyIntegral (Polynomial.derivative (basisPoly axis j) * basisPoly axis i *
        basisWeight axis) * basisScale axis i * basisScale axis j = 0) ∧
    (j < i →
      polyIntegral (basisPoly axis j * legendreP i) *
        basisScale axis j * legendreScale i = 0)) ∧
  (∀ (M : ArithModel) (L : ArithLibsV5) (x : ℝ) (hi lo rad : Float64Val),
    (∀ mid rad' : ℝ, 0 ≤ rad' → ∀ t : ℝ, |t - mid| ≤ rad' → t ≤ L.arbUpper (mid, rad')) →
    (∀ y : ℝ,
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |y| → |L.arbFloat y - y| ≤ 2 * u * |y|) ∧
      (|y| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat y - y| ≤ etaMin)) →
    IsTableEntry M L x hi lo rad →
    |x - hi.val - lo.val| ≤ rad.val)

def RND_244 : Prop :=
  ∀ (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF),
    d1.IsFin → d2.IsFin → d3.IsFin → e12.IsFin → e13.IsFin → e23.IsFin →
    HermitianPositive M d1 d2 d3 e12 e13 e23 →
    ∀ v ∈ (hermitianValues M d1 d2 d3 e12 e13 e23).all, v.IsFin

def RND_245 : Prop :=
  (∀ (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF),
    d1.IsFin → d2.IsFin → d3.IsFin → e12.IsFin → e13.IsFin → e23.IsFin →
    let v := hermitianValues M d1 d2 d3 e12 e13 e23
    flt float64Zero d1 → v.two →
    v.d12.IsFin ∧ v.m12.IsFin ∧ v.t2.IsFin ∧
      (49 / 10 : ℝ) * u * (|v.d12.val| + v.m12.val) + (99 / 100 : ℝ) / 10 ^ 290 ≤
        v.d12.val - v.m12.val ∧
      (98 / 100 : ℝ) / 10 ^ 290 ≤ d1.val * d2.val - ‖e12.val‖ ^ 2 ∧
      0 < d1.val * d2.val - ‖e12.val‖ ^ 2 ∧
      0 < d2.val) ∧
  (∀ (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF),
    d1.IsFin → d2.IsFin → d3.IsFin → e12.IsFin → e13.IsFin → e23.IsFin →
    let v := hermitianValues M d1 d2 d3 e12 e13 e23
    flt float64Zero d1 → v.two → v.three →
    v.scale.IsFin ∧ v.d123.IsFin ∧ v.w1.IsFin ∧ v.w2.IsFin ∧ v.w3.IsFin ∧
      v.m13.IsFin ∧ v.m23.IsFin ∧ v.prod3.IsFin ∧
      minorsScale d1 d2 d3 e12 e13 e23 * (1 - 9 * u)
        - 12 * (etaMin / 2) * (minorsSize d1 d2 d3 e12 e13 e23 + 1) ≤ v.scale.val ∧
      (16 * u * v.scale.val + (toFloat M (1 / 10 ^ 290)).val) * (1 - 2 * u) - etaMin / 2 ≤
        v.t3.val) ∧
  (∀ (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF),
    HermitianPositive M d1 d2 d3 e12 e13 e23 →
    d1.IsFin ∧ d2.IsFin ∧ d3.IsFin ∧ e12.IsFin ∧ e13.IsFin ∧ e23.IsFin)

end NSOrbit
