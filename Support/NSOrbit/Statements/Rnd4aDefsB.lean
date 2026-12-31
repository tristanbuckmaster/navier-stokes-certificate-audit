import NSOrbit.Statements.Rnd4aDefsA

open scoped BigOperators Classical

namespace NSOrbit

namespace Rnd4a

variable (M : ArithModel) (Lb : ArithLibsV5)

noncomputable def factorDown (f : ℝ) : FExpr := 1 - .lit f

noncomputable def rowSquare (site : ℕ) {n : ℕ} (rows : Fin n → FExpr) : FExpr :=
  sumOf Lb site fun i => FExpr.square (rows i)

noncomputable def listMaxF (xs : List FExpr) : FExpr := xs.foldl FExpr.max (.leaf .negInf)

def IsArbLower (x xl : ℝ) : Prop := ∃ v : ℝ × ℝ, ArbHas v x ∧ xl ≤ v.1 - v.2

def IsRadialWeightErr (err omLeast : ℝ) (wt1 : Float64Val) : Prop :=
  ∃ v : ℝ × ℝ, 0 ≤ err ∧ 0 < omLeast ∧ ArbHas v (err / omLeast) ∧ wt1 = (upDouble Lb v).eval M

def IsAngularWeightErr (rel : ℝ) (wx1 : Float64Val) : Prop :=
  ∃ v : ℝ × ℝ, 0 ≤ rel ∧ ArbHas v rel ∧ wx1 = (upDouble Lb v).eval M

def WeightErrorTest (wt1 wx1 : Float64Val) : Prop :=
  wt1.IsFin ∧ wx1.IsFin ∧ 0 ≤ wt1.val ∧ 0 ≤ wx1.val

noncomputable def weightError (wt1 wx1 : Float64Val) : FExpr :=
  ((.leaf wt1 + .leaf wx1) + .leaf wt1 * .leaf wx1) * ROUND_UP

noncomputable def passWeightError (es : List Float64Val) : Float64Val := listMax es

noncomputable def addSumsMid (site : ℕ) {count : ℕ} (parts : Fin count → RealBall) : FExpr :=
  sumOf Lb site fun p : Fin count × Fin 2 => if p.2 = 0 then (parts p.1).hi else (parts p.1).lo

noncomputable def addSumsModuli (site : ℕ) {count : ℕ} (parts : Fin count → RealBall) : FExpr :=
  sumOf Lb site fun p : Fin count × Fin 2 =>
    FExpr.abs (if p.2 = 0 then (parts p.1).hi else (parts p.1).lo)

noncomputable def addSumsRad (siteR siteM : ℕ) {count : ℕ} (parts : Fin count → RealBall) : FExpr :=
  ((sumOf Lb siteR fun i => (parts i).rad)
      + addSumsModuli Lb siteM parts * ((2 * FExpr.cst (count : ℝ) + 2) * pow2m53))
    * (1 + (2 * FExpr.cst (count : ℝ) + 8) * pow2m52)
    + .lit (1 / 10 ^ 300)

def AddSumsTest {count : ℕ} (parts : Fin count → RealBall) (a c : Float64Val) : Prop :=
  count < 10 ^ 6 ∧
  (∀ i, (parts i).hi.IsFin ∧ (parts i).lo.IsFin ∧ (parts i).rad.IsFin) ∧
  a.IsFin ∧ c.IsFin ∧
  |((∑ i, ((parts i).hi.val + (parts i).lo.val))) - a.val| + (∑ i, (parts i).rad.val) ≤ c.val

noncomputable def addSumsEntry (a c : Float64Val) (div : ℕ) : ℝ × ℝ :=
  (a.val / (div : ℝ), c.val / (div : ℝ))

noncomputable def zoneSquare (entries : List (ℝ × ℝ)) : ℝ :=
  (entries.map fun v => v.1 + v.2).sum

def IsNormFromSquare (v : ℝ) (Y : ℝ × ℝ) : Prop :=
  ArbHas Y (Real.sqrt (4 * Real.pi * Max.max v 0))

def PassDWeightErrTest (E : ℝ) : Prop := 0 ≤ E ∧ E < 1 / 2

noncomputable def curlSquare (entries : List (ℝ × ℝ)) (sign : ℝ) : ℝ :=
  (entries.map fun v => v.1 + sign * v.2).sum

noncomputable def gradWLowerExact (s0 : ℝ) (rs sPos : List ℝ) (E : ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi * Max.max s0 0) / Real.sqrt (1 + E)
    - (List.zipWith (fun r s => r * Real.sqrt (4 * Real.pi * Max.max s 0) / Real.sqrt (1 - E)) rs sPos).sum

noncomputable def gradWLowerNum (xl : ℝ) : FExpr :=
  .leaf (arbF Lb xl) * factorDown (1 / 10 ^ 14)

noncomputable def gradWLower (xl : ℝ) : ℝ :=
  Lb.fmt17e ((gradWLowerNum Lb xl).eval M).val

def TestFieldDistinctTest (keys : List (ℤ × ℤ)) (torusN jmax : ℕ × ℕ) : Prop :=
  keys.Nodup ∧ 2 * jmax.1 < torusN.1 ∧ 2 * jmax.2 < torusN.2

def dftExactTest (siteCabs : ℕ) {nSamp nCols : ℕ} (dft : Fin nSamp → Fin nCols → ComplexBall) : Prop :=
  ∀ s j, ltF ((restComplex Lb siteCabs (dft s j)).eval M) (pow2m52.eval M)

noncomputable def analyseAmp (siteDot : ℕ) {nSamp nCols : ℕ}
    (y : Fin nSamp → RealBall) (d : Fin nSamp → Fin nCols → Float64Val) (j : Fin nCols) : FExpr :=
  .divTwo (dotOf Lb siteDot (fun s => (y s).hi) fun s => d s j) (FExpr.cst (nSamp : ℝ))

noncomputable def analyseRmsR (siteR : ℕ) {nSamp : ℕ} (y : Fin nSamp → RealBall) : FExpr :=
  FExpr.sqrt (.divTwo (rowSquare Lb siteR fun s => restReal (y s)) (FExpr.cst (nSamp : ℝ)))

noncomputable def analyseRmsH (siteH : ℕ) {nSamp : ℕ} (y : Fin nSamp → RealBall) : FExpr :=
  FExpr.sqrt (.divTwo (rowSquare Lb siteH fun s => (y s).hi) (FExpr.cst (nSamp : ℝ)))

noncomputable def analyseAllowance (sitePow nSamp nCols : ℕ) : FExpr :=
  (powHostE Lb sitePow (FExpr.cst (nCols : ℝ)) (.lit (1 / 2))
      * (.lit (101 / 100) * FExpr.cst (nSamp : ℝ) + 4))
    * pow2m53

noncomputable def analyseErr2 (siteR siteH sitePow : ℕ) {nSamp : ℕ}
    (nCols : ℕ) (y : Fin nSamp → RealBall) : FExpr :=
  FExpr.square (analyseRmsR Lb siteR y + analyseRmsH Lb siteH y * analyseAllowance Lb sitePow nSamp nCols)

def PairingLenTest (n : ℕ) : Prop := n < 2 * 10 ^ 8

noncomputable def pairingMid (siteDot : ℕ) {n : ℕ} (a c : Fin n → Float64Val) : FExpr :=
  dotOf Lb siteDot (fun i => a i) fun i => c i

noncomputable def pairingRad (siteA siteC : ℕ) {n : ℕ}
    (a c : Fin n → Float64Val) (errA errC : Float64Val) : FExpr :=
  let lenA := normOf Lb siteA fun i => a i
  let lenC := normOf Lb siteC fun i => c i
  let partA := .leaf errA * (lenC + .leaf errC)
  let partC := lenA * (.leaf errC + ((.lit (101 / 100) * FExpr.cst (n : ℝ)) * pow2m53) * lenC)
  (partA + partC) * factorUp (1 / 10 ^ 6) + .lit (1 / 10 ^ 290)

noncomputable def accPairingMid (accMid : Float64Val) (mid : FExpr) : FExpr :=
  .leaf accMid + mid

noncomputable def accPairingRad (accMid accRad : Float64Val) (mid rad : FExpr) : FExpr :=
  ((.leaf accRad + rad) + pow2m52 * FExpr.abs (accPairingMid accMid mid)) * ROUND_UP

noncomputable def pairErrFromSq (siteSum : ℕ) {n : ℕ} (err2 : Fin n → FExpr) : FExpr :=
  FExpr.sqrt (sumOf Lb siteSum err2)

noncomputable def asRowsErr (siteCabs siteSum : ℕ) {n : ℕ} (bs : Fin n → ComplexBall) : FExpr :=
  FExpr.sqrt (rowSquare Lb siteSum fun i => restComplex Lb siteCabs (bs i))

noncomputable def secondOrderErr (siteCabs siteRow siteSum : ℕ) {m ns : ℕ}
    (bs : Fin 3 → Fin m → Fin ns → ComplexBall) : FExpr :=
  FExpr.sqrt (FExpr.foldSum ((List.finRange 3).map fun c =>
    sumOf Lb siteSum fun a : Fin m =>
      rowSquare Lb siteRow fun s : Fin ns => restComplex Lb siteCabs (bs c a s)))

noncomputable def joinPairings (entries : List (Float64Val × Float64Val)) : ℝ × ℝ :=
  ((entries.map fun e => e.1.val).sum, (entries.map fun e => e.2.val).sum)

noncomputable def rootW (nSamp : ℕ) (v : RealBall) : FExpr :=
  FExpr.sqrt (.divTwo (upperEnd v) (FExpr.cst (nSamp : ℝ))) * ROUND_UP

def gramRow (y : RealBall) (sC : Float64Val) : FExpr := .leaf y.hi * .leaf sC

noncomputable def gramErr2Term (siteRow siteSum : ℕ) {m ns : ℕ}
    (y : Fin m → Fin ns → RealBall) (sC : Fin m → Float64Val) : FExpr :=
  sumOf Lb siteSum fun a : Fin m =>
    rowSquare Lb siteRow fun s : Fin ns =>
      ((FExpr.abs (y a s).lo + (y a s).rad) + FExpr.abs (y a s).hi * pow2m52) * .leaf (sC a)

noncomputable def gramMatrixEntry (entries : List (ℝ × ℝ)) : ℝ :=
  |(entries.map Prod.fst).sum| + (entries.map Prod.snd).sum

def SupNDeltaTest (nd0 nd1 : ℝ) : Prop := nd0 < 3 / 2 ∧ nd1 < 3 / 2

def IsSupCache (x : ℝ) (c : Float64Val) : Prop :=
  ∃ v : ℝ × ℝ, 0 ≤ x ∧ ArbHas v x ∧ c = (upDouble Lb v).eval M

def IsSupRiesz (nd0 nd1 : ℝ) (r : Float64Val) : Prop :=
  ∃ v : ℝ × ℝ, ArbHas v (1 / (Real.cos nd0 * Real.cos nd1)) ∧ r = (upDouble Lb v).eval M

def IsSupQMax (x0 : ℝ) (q : Float64Val) : Prop :=
  ∃ v : ℝ × ℝ, ArbHas v (1 - x0 ^ 2) ∧ q = (upDouble Lb v).eval M

noncomputable def supNodeKeySq (siteCabs : ℕ) (terms : List (ComplexBall × Float64Val)) : FExpr :=
  FExpr.foldSum (terms.map fun t => FExpr.square (modulusBound Lb siteCabs t.1) * .leaf t.2)

noncomputable def supMult (k0 k1 : ℤ) (n : ℕ) : FExpr :=
  .lit ((if k0 = 0 ∧ k1 = 0 then (1 : ℝ) else 2) * ((|k0 - k1| : ℤ) : ℝ) ^ n)

noncomputable def supNodeValue (siteDot : ℕ) {nKeys : ℕ}
    (sq m : Fin nKeys → FExpr) (cache : Float64Val) : FExpr :=
  (dotOf Lb siteDot (fun k => FExpr.sqrt (sq k)) m) * .leaf cache

noncomputable def supCellValue (siteDot : ℕ) {nt nx nKeys : ℕ}
    (sq : Fin nt → Fin nx → Fin nKeys → FExpr) (m : Fin nKeys → FExpr)
    (cache : Fin nt → Float64Val) (riesz : Float64Val) : FExpr :=
  listMaxF ((List.finRange nt).flatMap fun a =>
      (List.finRange nx).map fun b => supNodeValue Lb siteDot (sq a b) m (cache a))
    * (.leaf riesz * UP)
    + .lit (1 / 10 ^ 140)

noncomputable def supAccum (old : Float64Val) (v : FExpr) : FExpr :=
  FExpr.max (.leaf old) v + 0 * v

def lpFamily (j1 j2 : ℤ) : ℤ := if j2 = 0 then 0 else if j1 = 0 then -1 else |j2|

def lpTorusNPhi (l : ℤ) (kmax0 kmax1 : ℕ) : ℕ :=
  if l < 0 then 4 * kmax1 + 1 else 4 * kmax0 + 1

noncomputable def lpChunkAdd (siteSum : ℕ) {m nPhi : ℕ}
    (nPhiTotal : ℕ) (r : Fin m → Fin nPhi → RealBall) : FExpr :=
  .divTwo (sumOf Lb siteSum fun p : Fin m × Fin nPhi => upperEnd (r p.1 p.2))
    (FExpr.cst (nPhiTotal : ℝ))

noncomputable def lpRootSum (sitePow : ℕ) (p : ℕ) (vs : List Float64Val) : FExpr :=
  FExpr.foldSum (vs.map fun v =>
    FExpr.fn2 (fun x y => x ^ y) (Lb.powCard sitePow) (.leaf v) (.lit (1 / (p : ℝ))))

noncomputable def l3CellBound (sitePow2 sitePow4 : ℕ) (v2s v4s : List Float64Val) : FExpr :=
  let a2 := lpRootSum Lb sitePow2 2 v2s
  let a4 := lpRootSum Lb sitePow4 4 v4s
  ((a2 * a4) * a4) * factorUp (1 / 10 ^ 8)

noncomputable def l3PartsSum (parts : List Float64Val) : FExpr :=
  FExpr.foldSum (parts.map FExpr.leaf)

noncomputable def l3TotalSum (siteSum : ℕ) {nCells : ℕ} (o : Fin nCells → FExpr) : FExpr :=
  sumOfHost Lb siteSum o

noncomputable def l3Scaled (siteSum : ℕ) {nCells : ℕ} (o : Fin nCells → FExpr) : FExpr :=
  l3TotalSum Lb siteSum o * factorUp (1 / 10 ^ 8)

def IsGradUL3 (v D : ℝ) : Prop :=
  ∃ b : ℝ × ℝ, ArbHas b ((4 * Real.pi * v) ^ ((1 : ℝ) / 3)) ∧
    UpperDecimalTest b ∧ D = upperDecimal M Lb b

example :
    WeightErrorTest float64One float64Two ∧
    AddSumsTest (fun _ : Fin 2 => ⟨float64One, float64Zero, float64Zero⟩) float64Two float64Zero ∧
    PassDWeightErrTest (1 / 4) ∧
    TestFieldDistinctTest [(0, 0), (1, 0)] (5, 5) (1, 1) ∧
    PairingLenTest 1024 ∧
    SupNDeltaTest 1 1 := by
  refine ⟨⟨trivial, trivial, by norm_num [float64One, Float64Val.val], by norm_num [float64Two, Float64Val.val]⟩,
    ⟨by norm_num, fun _ => ⟨trivial, trivial, trivial⟩, trivial, trivial, by norm_num [float64One, float64Two, float64Zero, Float64Val.val]⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by decide, by norm_num, by norm_num⟩,
    by norm_num [PairingLenTest],
    ⟨by norm_num, by norm_num⟩⟩

example (hO : OutsideFactsV5 M Lb) :
    dftExactTest M Lb 0 (fun _ _ : Fin 1 => ⟨float64One, float64Zero, float64Zero, float64Zero, float64Zero⟩) := by
  intro _ _
  have h1 := RoundingBallsAux.isFloat64_zero
  have h2 : IsFloat64 ((2 : ℝ) ^ (-52 : ℤ)) := RoundingBallsAux.isFloat64_zpow (-52) (by norm_num) (by norm_num)
  have h0 : M.rn 0 = 0 := by
    have h := M.rn_nearest 0 0 h1.1; simpa using h
  have hhyp : Lb.hypot 0 0 0 = 0 :=
    (hO.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.1 0 0 0).1 (by norm_num)
  have hcabs : (cabs Lb 0 ⟨float64Zero, float64Zero⟩).eval M = float64Zero := by
    simp only [cabs, FExpr.fn2, FExpr.eval, Float64Val.IsFin, forall_const, Float64Val.val,
      float64Zero, ite_self, hhyp, heldReal, dif_pos h1, ite_true]
  have hadd : M.add_rn float64Zero float64Zero = float64Zero := by
    rw [M.add_rn_eq]; dsimp only [ieeeAdd, float64Zero]; unfold roundRNVal
    rw [show (0 : ℝ) + 0 = 0 by norm_num, dif_pos (by simpa [h0] using h1.2)]
    congr 1
  change ltF (M.add_rn ((cabs Lb 0 ⟨float64Zero, float64Zero⟩).eval M) float64Zero) (heldReal ((2 : ℝ) ^ (-52 : ℤ)))
  rw [hcabs, hadd]; unfold heldReal; rw [dif_pos h2]
  exact ⟨by show (0 : ℝ) ≤ (2 : ℝ) ^ (-52 : ℤ); positivity,
    by show ¬ ((2 : ℝ) ^ (-52 : ℤ) ≤ 0); exact not_le_of_gt (by positivity)⟩

end Rnd4a

end NSOrbit
