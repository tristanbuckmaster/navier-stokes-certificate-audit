import NSOrbit.Statements.Rnd2bDefsA
import NSOrbit.Statements.Rnd2aDefsB

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs (f64 lit fLt fLe fEq pow2i extendAdd sumFactor
  Row ToIntegersNoReport ModuliPlan moduliPlan chooseModuli toIntegers rowNorm Words nParts
  absSumsRow absSumsCol absSumsSame absPartRow absPartCol absSkip absEntry absStored
  weightOr1 warpSumRU warpStep ceilDiv isFloat64_dyadic)

namespace NSOrbit
namespace Rnd2bDefs
noncomputable section

def pow2Neg20 : Float64Val := f64 ((2 : ℝ) ^ (-20 : ℤ))
def pow2Neg36 : Float64Val := f64 ((2 : ℝ) ^ (-36 : ℤ))
def pow2Neg40 : Float64Val := f64 ((2 : ℝ) ^ (-40 : ℤ))
def pow2Neg50 : Float64Val := f64 ((2 : ℝ) ^ (-50 : ℤ))
def pow2Neg600 : Float64Val := f64 ((2 : ℝ) ^ (-600 : ℤ))

def crBlock0 : Float64Val := f64 ((4112 : ℝ) / (2 : ℝ) ^ (101 : ℕ))

def matMulVal (_n m : ℕ) (A : ℕ → ℕ → ℂ) (B : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  ∑ k ∈ Finset.range m, A i k * B k j
def BallMat.toPairMat (B : BallMat) : PairMat := ⟨B.hi, B.lo⟩

def BallMat.ContainsRect (cx : Bool) (m n : ℕ) (B : BallMat) (X : ℕ → ℕ → ℂ) : Prop :=
  ∀ i < m, ∀ j < n, (B.hi i j 0).IsFin ∧ (B.lo i j 0).IsFin ∧
    (cx = true → (B.hi i j 1).IsFin ∧ (B.lo i j 1).IsFin) ∧ (B.rad i j 0).IsFin ∧
    0 ≤ (B.rad i j 0).val ∧ ‖X i j - entryValue cx (fun c => (B.hi i j c, B.lo i j c))‖ ≤ (B.rad i j 0).val
def matAdjVal (A : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := (starRingEnd ℂ) (A j i)
def matConjVal (A : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := (starRingEnd ℂ) (A i j)
def matTransVal (A : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := A j i
def matSubVal (A B : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := A i j - B i j
def matAddVal (A B : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := A i j + B i j
def matIdVal (i j : ℕ) : ℂ := if i = j then 1 else 0
def isHermitianMat (n : ℕ) (A : ℕ → ℕ → ℂ) : Prop :=
  ∀ i < n, ∀ j < n, A j i = (starRingEnd ℂ) (A i j)
def isPosDefMat (n : ℕ) (A : ℕ → ℕ → ℂ) : Prop :=
  isHermitianMat n A ∧ ∀ x : ℕ → ℂ, (∃ i < n, x i ≠ 0) → 0 < formVal n A x

def exactPairBall (cx : Bool) (hi lo : Words) : BallMat :=
  ⟨zeroDiagImag cx hi, zeroDiagImag cx lo, fun _ _ _ => float64Zero⟩

def pairSum (M : ArithModel) (ah al bh bl : Float64Val) : Float64Val × Float64Val :=
  let se := sumExact M ah bh
  let e := M.add_rn se.2 (M.add_rn al bl)
  sumExact M se.1 e

def pairProd (M : ArithModel) (ah al bh bl : Float64Val) : Float64Val × Float64Val :=
  let top := M.mul_rn ah bh
  let err := M.fma_rn ah bh top.neg
  let cross := M.fma_rn al bh err
  (top, M.fma_rn ah bl cross)

structure ElimYMode (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (N : ℕ) where
  (siteR siteC m : ℕ)
  (cols : List ℕ)
  (H G : BallMat)
  (HEx GEx : ℕ → ℕ → ℂ)
  (L : ℕ → ℕ → ℂ)
  (E LG : BallMat)
  (failed : Bool)
  (hm_le : m ≤ 2 ^ 21)
  (hcols : ∀ c ∈ cols, c < N)
  (hcols_nodup : cols.Nodup)
  (hH : H.Contains cx m HEx)
  (hH_herm : isHermitianMat m HEx)
  (hG : G.ContainsRect cx m cols.length GEx)
  (hE : E.Contains cx m (matSubVal (matMulVal m m L (matMulVal m m HEx (matAdjVal L))) matIdVal) ∧
    E.LowOK cx m)
  (hLG : ∀ i < m, ∀ j < cols.length,
    (LG.hi i j 0).IsFin ∧ (LG.lo i j 0).IsFin ∧
    (cx = true → (LG.hi i j 1).IsFin ∧ (LG.lo i j 1).IsFin) ∧
    (LG.rad i j 0).IsFin ∧ 0 ≤ (LG.rad i j 0).val ∧
    ‖(⟨(LG.hi i j 0).val + (LG.lo i j 0).val,
        if cx then (LG.hi i j 1).val + (LG.lo i j 1).val else 0⟩ : ℂ) -
      matMulVal m m L GEx i j‖ ≤ (LG.rad i j 0).val)
  (hfailed : failed = false)
  (heps_nn : 0 ≤ (factorEps M Lb siteR siteC cx m E).val)
  (heps_lt : fLt (factorEps M Lb siteR siteC cx m E) pow2Neg20)

structure ElimYMult (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (N nX nCols : ℕ)
    (hi lo : Words) (hiOut loOut : Words) where
  (siteR siteC : ℕ)
  (L : ℕ → ℕ → ℂ)
  (E LB : BallMat)
  (W : BallMat)
  (lowered : ℕ → Float64Val)
  (hnX : nX < N)
  (hN_sub : N - nX ≤ 2 ^ 21)
  (hE : let nU := N - nX
    let DEx : ℕ → ℕ → ℂ := fun i j => -((exactPairBall cx hi lo).toPairMat.herm cx (nX + i) (nX + j))
    E.Contains cx nU (matSubVal (matMulVal nU nU L (matMulVal nU nU DEx (matAdjVal L))) matIdVal) ∧
    E.LowOK cx nU)
  (heps_lt : fLt (factorEps M Lb siteR siteC cx (N - nX) E) (lit M (1 / 10 ^ 6)))
  (hW : let nU := N - nX
    let eps := (factorEps M Lb siteR siteC cx nU E).val
    let F2 : ℕ → ℕ → ℂ := (exactPairBall cx hi lo).toPairMat.herm cx
    let LBEx : ℕ → ℕ → ℂ := fun i j => matMulVal nU nU L (fun r c => F2 (nX + r) c) i j
    W.Contains cx nX (fun i j => F2 i j + (((1 - eps : ℝ) : ℂ) * matMulVal nX nU (matAdjVal LBEx) LBEx i j)))
  (hlowered : ∀ i < nX,
    let ew := fun j => pow2Exponent (columnWeights M (fun k => (zeroDiagImag cx W.hi) k k 0) (nX - nCols) nX j)
    let w := exactPow2 (ew i); let iw := fun j => exactPow2 (-ew j)
    let s0 := absSumsSame M false W.rad none nX (some iw) (some 0) zeroVec i
    let s1 := absSumsSame M cx (zeroDiagImag cx W.hi) (some (zeroDiagImag cx W.lo)) nX (some iw) (some 0) zeroVec i
    lowered i = fClampMin pow2Neg600
      (M.mul_rn (M.mul_rn (M.mul_rn w (M.add_rn s0 (M.mul_rn s1 float64Pow2Neg102))) sumFactor) sumFactor) ∧
    (lowered i).IsFin)
  (hout : ∀ i < nX, ∀ j < nX, ∀ c < nParts cx,
    let p := diagAddMat M Lb (fun k => k < nX) lowered minusOne
      ⟨zeroDiagImag cx W.hi, zeroDiagImag cx W.lo⟩
    hiOut i j c = p.hi i j c ∧ loOut i j c = p.lo i j c)

structure ElimYRun (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (N nX nCols : ℕ) where
  (F0 F1 : BallMat)
  (F0Ex : ℕ → ℕ → ℂ)
  (batches : List (List (ElimYMode M Lb cx N)))
  (hi2 lo2 hiOut loOut : Words)
  (mult : Option (ElimYMult M Lb cx N nX nCols hi2 lo2 hiOut loOut))
  (hnX_le : nX ≤ N)
  (hnCols_le : nCols ≤ nX)
  (hF0 : F0.Contains cx N F0Ex)
  (hF1 : ∀ (i j : ℕ), i < N → j < N →
    let f1Ex : ℂ := F0Ex i j - (batches.map fun batch =>
      let excess := batch.foldl (fun acc md => max acc (factorEps M Lb md.siteR md.siteC cx md.m md.E).val) (0 : ℝ)
      let f : ℝ := 1 / (1 - excess)
      (batch.map fun md =>
        match md.cols.idxOf? i, md.cols.idxOf? j with
        | some a, some b => (f : ℂ) * matMulVal md.cols.length md.m (matAdjVal (fun r c => matMulVal md.m md.m md.L md.GEx r c))
            (fun r c => matMulVal md.m md.m md.L md.GEx r c) a b
        | _, _ => 0).sum).sum
    (F1.hi i j 0).IsFin ∧ (F1.lo i j 0).IsFin ∧
    (cx = true → (F1.hi i j 1).IsFin ∧ (F1.lo i j 1).IsFin) ∧
    (F1.rad i j 0).IsFin ∧ 0 ≤ (F1.rad i j 0).val ∧
    ‖entryValue cx (F1.toPairMat.entry i j) - f1Ex‖ ≤ (F1.rad i j 0).val)
  (hF2 : let weights := some (nX - nCols, fun i => columnWeights M (fun j => F1.hi j j 0) (nX - nCols) nX i)
    let res := formBelowBall M Lb cx N 1 F1 weights
    FormBelowBallNoReport M Lb cx N 1 F1 weights ∧ hi2 = res.1.hi ∧ lo2 = res.1.lo)
  (hdone : nX = N → mult.isNone ∧ hiOut = hi2 ∧ loOut = lo2)
  (hsome : nX < N → mult.isSome)

structure FreqBlockRun (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (nU nZ : ℕ) where
  (sites : Fin 4 → ℕ)
  (siteR siteC : ℕ)
  (modeOf : ℕ → ℕ)
  (om : ℕ → ℝ)
  (omBall : ℕ → ℝ × ℝ)
  (C2Ex D0Ex CuEx BxEx Bx0Ex UtEx CxtEx : ℕ → ℕ → ℂ)
  (wl : ℕ → Float64Val)
  (L : ℕ → ℕ → ℂ)
  (Nn : BallMat)
  (BxPair : PairMat)
  (prodRow errRow Yrow : ℕ → Row)
  (eRad : ℕ → Float64Val)
  (hiOut loOut : Words)
  (hnU_lt : nU < 8192)
  (hnZ_lt : nZ < 2 ^ 22)
  (hC2_diag : ∀ a < nU, ∀ b < nU, modeOf a ≠ modeOf b → C2Ex a b = 0)
  (hom_mode : ∀ a < nU, ∀ b < nU, modeOf a = modeOf b → om a = om b)
  (hC2_herm : isHermitianMat nU C2Ex)
  (hD0_herm : isHermitianMat nU D0Ex)
  (hom : ∀ a < nU, 0 ≤ (omBall a).2 ∧ |om a - (omBall a).1| ≤ (omBall a).2)
  (hwl : ∀ a < nU, ∃ e : ℤ, -1022 ≤ e ∧ e ≤ 1023 ∧ wl a = f64 ((2 : ℝ) ^ e))
  (hBx_pair : ∀ i < nZ, ∀ j < nZ, BxPair.herm cx i j = BxEx i j)
  (hBx_le : ∀ z : ℕ → ℂ, formVal nZ BxEx z ≤ formVal nZ Bx0Ex z)
  (hNn : let DEx : ℕ → ℕ → ℂ := fun a b =>
      (om a * om a : ℝ) * C2Ex a b - D0Ex a b - (om a : ℂ) * CuEx a b - (om b : ℂ) * (starRingEnd ℂ) (CuEx b a)
    let Ds : ℕ → ℕ → ℂ := fun a b => ((wl a).val * (wl b).val : ℝ) * DEx a b
    Nn.Contains cx nU (matMulVal nU nU L (matMulVal nU nU Ds (matAdjVal L))) ∧
    Nn.LowOK cx nU)
  (heps_lt : let normProd := M.mul_rn (lineSumsBound M Lb siteR siteC cx nU Nn) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ)))
    let eps := max (normProd.val - 1) 0
    normProd.IsFin ∧ eps < 1 / 10 ^ 6)
  (hY : let normProd := M.mul_rn (lineSumsBound M Lb siteR siteC cx nU Nn) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ)))
    let eps := max (normProd.val - 1) 0
    let c := 1 - eps - (2 : ℝ) ^ (-36 : ℤ)
    let BEx : ℕ → ℕ → ℂ := fun a j => UtEx j a + (om a : ℂ) * CxtEx j a
    let Bs : ℕ → ℕ → ℂ := fun a j => ((wl a).val : ℂ) * BEx a j
    let target := fun a j => (c : ℂ) * matMulVal nU nU L Bs a j
    ∀ j < nZ,
      (prodRow j).cx = cx ∧ (prodRow j).inner = nU ∧ (prodRow j).innerExp = none ∧ (prodRow j).lo.isSome ∧
      (errRow j).cx = false ∧ (errRow j).inner = nU ∧ (errRow j).innerExp = none ∧ (errRow j).lo = none ∧
      (∀ a < nU,
        let rS := if cx then 2 * a else a; let iS := 2 * a + 1
        let pl := (prodRow j).lo.getD zeroVec
        ((prodRow j).hi rS).IsFin ∧ (pl rS).IsFin ∧
        (cx = true → ((prodRow j).hi iS).IsFin ∧ (pl iS).IsFin) ∧
        ((errRow j).hi a).IsFin ∧ 0 ≤ ((errRow j).hi a).val ∧
        ‖(⟨((prodRow j).hi rS).val + (pl rS).val,
            if cx then ((prodRow j).hi iS).val + (pl iS).val else 0⟩ : ℂ) - target a j‖ ≤ ((errRow j).hi a).val) ∧
      let qq := toIntegers M Lb (prodRow j) 71 none true false
      ToIntegersNoReport M Lb (prodRow j) 71 none ∧
      Yrow j = ⟨cx, nU, qq.outHi, some qq.outLo, none, 1⟩ ∧
      eRad j = M.mul_rn (M.add_rn (rowNorm M Lb (errRow j)) qq.restBefore) roundUp ∧
      (eRad j).IsFin)
  (hgram : ∃ plan : ModuliPlan, moduliPlan 144 cx = some plan ∧
    GramLowerBoundNoReport M Lb sites cx nZ nU 72 2 plan Yrow (some BxPair) ∧
    let glb := (gramLowerBound M Lb sites cx nZ 72 2 plan Yrow (some BxPair)).1
    let fac := M.mul_rn (M.mul_rn (M.div_rn (lit M (201 / 100)) pow2Neg36) (f64 (nZ : ℝ)))
      (M.add_rn float64One pow2Neg40)
    let loss := fun i => fClampMin pow2Neg600 (M.mul_rn (M.mul_rn (eRad i) (eRad i)) fac)
    let out := diagAddMat M Lb (fun i => i < nZ) loss minusOne glb
    hiOut = out.hi ∧ loOut = out.lo)

structure FreqBlockCell55 (nZ nY nU : ℕ) where
  (H Hinv A B W0 E0 E1 C0 C1 : ℕ → ℕ → ℂ)
  (D0 C2 Cu : ℕ → ℕ → ℂ)
  (N : ℕ → ℕ → ℂ)
  (Om : ℕ → ℝ)
  (Bx0 Fux C1x : ℕ → ℕ → ℂ)
  (hH_pd : isPosDefMat nY H)
  (hHinv : ∀ i < nY, ∀ j < nY, matMulVal nY nY H Hinv i j = matIdVal i j)
  (hN_herm : isHermitianMat nY N)
  (hN_ge : ∀ y : ℕ → ℂ, formVal nY (matSubVal N Hinv) y ≥ 0)
  (hW0_herm : isHermitianMat nU W0)
  (hA_herm : isHermitianMat nZ A)
  (hBx0 : ∀ i < nZ, ∀ j < nZ,
    Bx0 i j = A i j - matMulVal nZ nY (matAdjVal B) (matMulVal nY nY N B) i j)
  (hC2 : ∀ a < nU, ∀ b < nU,
    C2 a b = matMulVal nU nY E1 (matMulVal nY nY N (matAdjVal E1)) a b)
  (hD0 : ∀ a < nU, ∀ b < nU,
    D0 a b = -(W0 a b + matMulVal nU nY E0 (matMulVal nY nY N (matAdjVal E0)) a b))
  (hCu : ∀ a < nU, ∀ b < nU,
    Cu a b = -matMulVal nU nY E1 (matMulVal nY nY N (matAdjVal E0)) a b)
  (hFux : ∀ a < nU, ∀ j < nZ,
    Fux a j = C0 a j - matMulVal nU nY E0 (matMulVal nY nY N B) a j)
  (hC1x : ∀ a < nU, ∀ j < nZ,
    C1x a j = C1 a j - matMulVal nU nY E1 (matMulVal nY nY N B) a j)

structure FreqUncoupledRun (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool)
    (nX nU kx nCols : ℕ) where
  (siteR siteC : ℕ)
  (BxEx BuEx DEx : ℕ → ℕ → ℂ)
  (D E S1 S E2 : BallMat)
  (L L2 : ℕ → ℕ → ℂ)
  (eps2 : Float64Val)
  (hiOut loOut : Words)
  (hkx_le : kx ≤ nX)
  (hD : D.Contains cx nU DEx)
  (hE : E.Contains cx nU (matSubVal (matMulVal nU nU L (matMulVal nU nU DEx (matAdjVal L))) matIdVal) ∧
    E.LowOK cx nU)
  (hD_pass : FactorEpsPass M Lb siteR siteC cx nU E (lit M (1 / 10 ^ 6)))
  (hS1 : let eps := (factorEps M Lb siteR siteC cx nU E).val
    let ZEx := matMulVal nU nU L BuEx
    S1.Contains cx nX (fun i j => BxEx i j + ((1 - eps : ℝ) : ℂ) * matMulVal nX nU (matAdjVal ZEx) ZEx i j))
  (hE2 : let eps := (factorEps M Lb siteR siteC cx nU E).val
    let ZEx := matMulVal nU nU L BuEx
    let S1True := fun i j => BxEx i j + ((1 - eps : ℝ) : ℂ) * matMulVal nX nU (matAdjVal ZEx) ZEx i j
    let S1xx := fun i j => if i < kx ∧ j < kx then S1True i j else 0
    E2.Contains cx kx (matSubVal (matMulVal kx kx L2 (matMulVal kx kx S1xx (matAdjVal L2))) matIdVal) ∧
    E2.LowOK cx kx)
  (heps2 : eps2 = factorEps M Lb siteR siteC cx kx E2)
  (hbranch1 : fLt eps2 (lit M (1 / 10 ^ 17)) →
    let eps := (factorEps M Lb siteR siteC cx nU E).val
    let ZEx := matMulVal nU nU L BuEx
    let S1True := fun i j => BxEx i j + ((1 - eps : ℝ) : ℂ) * matMulVal nX nU (matAdjVal ZEx) ZEx i j
    let Z2 := fun r c => matMulVal kx kx L2 (fun a b => S1True a (kx + b)) r c
    S.Contains cx (nX - kx) (fun i j =>
      S1True (kx + i) (kx + j) - (((1 + 2 * eps2.val : ℝ) : ℂ) * matMulVal (nX - kx) kx (matAdjVal Z2) Z2 i j)) ∧
    hiOut = S.hi ∧ loOut = S.lo)
  (hbranch2 : ¬ fLt eps2 (lit M (1 / 10 ^ 17)) →
    let weights := some (nX - nCols, fun i => columnWeights M (fun j => S1.hi j j 0) (nX - nCols) nX i)
    let fb := formBelowBall M Lb cx nX 2 S1 weights
    FormBelowBallNoReport M Lb cx nX 2 S1 weights ∧
    ∃ inp : Rnd2aDefs.FrontInput,
      inp.cx = cx ∧ inp.n = nX ∧ inp.k = kx ∧ inp.A = ⟨fb.1.hi, fb.1.lo⟩ ∧
      inp.bits = 90 ∧ inp.delta = lit M (1 / 10 ^ 21) ∧ inp.block = 512 ∧ inp.mem = 4 * 10 ^ 9 ∧
      inp.nAdd = 0 ∧ inp.margin = 3 ∧ inp.margin1 = 1 ∧
      inp.weights2 = (if nCols = 0 then none else
        some (fun i => columnWeights M (fun j => fb.1.hi (kx + j) (kx + j) 0) (nX - kx - nCols) (nX - kx) i)) ∧
      inp.Require ∧ inp.NoReport M Lb ∧ inp.Accepted M Lb ∧
      ∀ i < nX - kx, ∀ j < nX - kx, ∀ c < nParts cx,
        hiOut i j c = (inp.result M Lb).hi (kx + i) (kx + j) c ∧
        loOut i j c = (inp.result M Lb).lo (kx + i) (kx + j) c)

def rePart (p p2 : ℕ) (s s2 : ℤ) : ℕ × ℤ :=
  if p = p2 then if p = 0 then (0, 1) else (0, s * s2)
  else if p = 0 then (1, -s2) else (1, s)

structure RealLeafPiece where
  (nR : ℕ)
  (S : PairMat)
  (sign : ℕ → ℤ)
  (pa : Fin 2 → ℕ → ℤ)
  (w : ℕ → Float64Val)
  (hsign : ∀ r < nR, sign r = 1 ∨ sign r = -1)
  (hlow : ∀ r < nR, ∀ c < nR, ∀ p < 2,
    |(S.lo r c p).val| ≤ 2 * u * |(S.hi r c p).val|)
  (hherm_hi : ∀ r < nR, ∀ c < nR,
    S.hi c r 0 = S.hi r c 0 ∧ S.hi c r 1 = (S.hi r c 1).neg)
  (hherm_lo : ∀ r < nR, ∀ c < nR,
    S.lo c r 0 = S.lo r c 0 ∧ S.lo c r 1 = (S.lo r c 1).neg)
  (hdiag_im : ∀ r < nR, S.hi r r 1 = float64Zero ∧ S.lo r r 1 = float64Zero)
  (hw_pow2 : ∀ r < nR, ∃ e : ℤ, -1022 ≤ e ∧ e ≤ 1023 ∧ w r = exactPow2 e)
  (hw_bound : ∀ r < nR, 1 < (w r).val → (w r).val ≤ 2 * Real.sqrt |(S.hi r r 0).val|)

def schurLossPiece (M : ArithModel) (p : RealLeafPiece) (r : ℕ) : Float64Val :=
  let iw := fun i => M.div_rn float64One (p.w i)
  let sR := absSumsRow M true p.S.hi (some p.S.lo) p.nR (some iw) none float64Zero r
  let sC := absSumsCol M true p.S.hi (some p.S.lo) p.nR p.nR (some iw) none float64Zero r
  let a := M.mul_rn (M.mul_rn (p.w r) (M.mul_rn sR crBlock0)) sumFactor
  let b := M.mul_rn (M.mul_rn (p.w r) (M.mul_rn sC crBlock0)) sumFactor
  M.mul_rn (M.add_rn a b) sumFactor

structure RealLeafRun (M : ArithModel) (Lb : ArithLibsV5) (n : ℕ) where
  (pieces : List RealLeafPiece)
  (H0 H1 : Words)
  (H0Pre H1Pre : Words)
  (lossPerIdx : ℕ → Float64Val)
  (addendsOf : ℕ → ℕ → List (Float64Val × Float64Val))
  (hpieces_len : pieces.length ≤ 2)
  (haddends_le : ∀ i < n, ∀ j < n, (addendsOf i j).length ≤ 8)
  (hDistinctTargets : ∀ pc ∈ pieces, ∀ p1 : Fin 2, ∀ s1 ∈ ([1, -1] : List ℤ),
    (((List.range pc.nR).filter fun r =>
      decide (0 ≤ pc.pa p1 r ∧ pc.pa p1 r < n ∧ pc.sign r = s1)).map
      (fun r => pc.pa p1 r)).Nodup)
  (hacc : ∀ i < n, ∀ j < n,
    let raw := (addendsOf i j).foldl (fun acc x => pairSum M acc.1 acc.2 x.1 x.2) (float64Zero, float64Zero)
    H0Pre i j 0 = raw.1 ∧ H1Pre i j 0 = raw.2)
  (haddends_src : ∀ i < n, ∀ j < n,
    (addendsOf i j).Perm (pieces.flatMap fun pc =>
      ((List.range pc.nR).flatMap fun r => (List.range pc.nR).flatMap fun r2 =>
        (List.finRange 2).flatMap fun p => (List.finRange 2).filterMap fun p2 =>
          if pc.pa p r = (i : ℤ) ∧ pc.pa p2 r2 = (j : ℤ) then
            let ws := rePart p.val p2.val (pc.sign r) (pc.sign r2)
            let sh := pc.S.hi r r2 ws.1
            if fEq sh float64Zero then none
            else some (pairProd M (f64 (ws.2 : ℝ)) float64Zero sh (pc.S.lo r r2 ws.1))
          else none)))
  (hloss_fin : ∀ pc ∈ pieces, ∀ r < pc.nR, (schurLossPiece M pc r).IsFin ∧
    0 ≤ (schurLossPiece M pc r).val)
  (hsub_loss : ∀ i < n,
    let terms := pieces.flatMap fun pc =>
      (List.finRange 2).flatMap fun p =>
        (List.range pc.nR).filterMap fun r =>
          if pc.pa p r = (i : ℤ) then some (schurLossPiece M pc r) else none
    terms.length ≤ 4 ∧
    ∃ permTerms : List Float64Val, permTerms.Perm terms ∧
    let v := permTerms.foldl (fun acc t => M.add_rn acc t) float64Zero
    lossPerIdx i = fClampMin pow2Neg600 (M.mul_rn v sumFactor) ∧ (lossPerIdx i).IsFin)
  (hout : let p := diagAddMat M Lb (fun i => i < n) lossPerIdx minusOne ⟨H0Pre, H1Pre⟩
    H0 = p.hi ∧ H1 = p.lo)

def IsSelection (m k : ℕ) (T : ℕ → ℕ → ℝ) : Prop :=
  (∀ i < m, ∀ j < k, T i j = 0 ∨ T i j = 1) ∧
  (∀ j < k, ∑ i ∈ Finset.range m, T i j = 1)

structure CongBlock where
  (rows cols : ℕ)
  (T : ℕ → ℕ → ℝ)
  (ball : Option BallMat)
  (hsel_or_ball : match ball with
    | none => IsSelection rows cols T
    | some B => B.ContainsRect false rows cols (fun i j => (T i j : ℂ)))

def blockMapAt : List CongBlock → ℕ → ℕ → ℝ
  | [], _, _ => 0
  | b :: bs, r, c =>
      if r < b.rows then if c < b.cols then b.T r c else 0
      else if c < b.cols then 0 else blockMapAt bs (r - b.rows) (c - b.cols)

structure CongruencePairRun (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (nCols : ℕ) where
  (S : PairMat)
  (S_rows : ℕ)
  (blocks : List CongBlock)
  (Y Z : BallMat)
  (hOut lOut : Words)
  (hn_eq : (blocks.map (·.rows)).sum = S_rows)
  (hnCols_le : nCols ≤ (blocks.map (·.cols)).sum)
  (hherm : isHermitianMat S_rows (S.herm cx))
  (hY : let totR := (blocks.map (·.cols)).sum
    ∀ i < totR, ∀ j < S_rows,
      (Y.hi i j 0).IsFin ∧ (Y.lo i j 0).IsFin ∧
      (cx = true → (Y.hi i j 1).IsFin ∧ (Y.lo i j 1).IsFin) ∧
      (Y.rad i j 0).IsFin ∧ 0 ≤ (Y.rad i j 0).val ∧
      ‖entryValue cx (Y.toPairMat.entry i j) -
        ∑ r ∈ Finset.range S_rows, (blockMapAt blocks r i : ℂ) * S.herm cx r j‖ ≤ (Y.rad i j 0).val)
  (hZ_lower : let totR := (blocks.map (·.cols)).sum
    ∀ i < totR, ∀ j ≤ i,
      (Z.hi i j 0).IsFin ∧ (Z.lo i j 0).IsFin ∧
      (cx = true → (Z.hi i j 1).IsFin ∧ (Z.lo i j 1).IsFin) ∧
      (Z.rad i j 0).IsFin ∧ 0 ≤ (Z.rad i j 0).val ∧
      ‖entryValue cx (Z.toPairMat.entry i j) -
        ∑ r ∈ Finset.range S_rows, entryValue cx (Y.toPairMat.entry i r) * (blockMapAt blocks r j : ℂ)‖ ≤
        (Z.rad i j 0).val)
  (hout : let totR := (blocks.map (·.cols)).sum
    if blocks.all (fun b => b.ball.isNone) then
      ∀ i < totR, ∀ j < totR, ∀ ri < S_rows, ∀ rj < S_rows,
        blockMapAt blocks ri i = 1 → blockMapAt blocks rj j = 1 →
        ∀ c < nParts cx,
          hOut i j c = (if rj ≤ ri then (zeroDiagImag cx S.hi) ri rj c
                        else if c = 1 then ((zeroDiagImag cx S.hi) rj ri c).neg
                        else (zeroDiagImag cx S.hi) rj ri c) ∧
          lOut i j c = (if rj ≤ ri then (zeroDiagImag cx S.lo) ri rj c
                        else if c = 1 then ((zeroDiagImag cx S.lo) rj ri c).neg
                        else (zeroDiagImag cx S.lo) rj ri c)
    else
      let weights := some (totR - nCols, fun i => columnWeights M (fun j => Z.hi j j 0) (totR - nCols) totR i)
      let fb := formBelowBall M Lb cx totR 0 Z weights
      FormBelowBallNoReport M Lb cx totR 0 Z weights ∧ hOut = fb.1.hi ∧ lOut = fb.1.lo)

def fmaBlocksWanted : ℕ := 528
def fmaMinPiece : ℕ := 256
def fmaPieceUnit : ℕ := 16

def splitOfInner (batch rows cols inner : ℕ) (isComplex : Bool) : ℕ × ℕ × ℕ :=
  let sub := if !isComplex && 64 < rows && 64 < cols then 8 else 4
  let side := fmaPieceUnit * sub
  let tiles := ceilDiv rows side * ceilDiv cols side
  let pieces := max 1 (min (ceilDiv fmaBlocksWanted (tiles * batch)) (inner / fmaMinPiece))
  if pieces = 1 then (sub, 1, inner)
  else
    let pieceLen := ceilDiv inner (fmaPieceUnit * pieces) * fmaPieceUnit
    (sub, ceilDiv inner pieceLen, pieceLen)

def fmaRealPiece (M : ArithModel) (a b : ℕ → Float64Val) (k0 k1 : ℕ) : Float64Val :=
  (List.range (k1 - k0)).foldl (fun z t => M.fma_rn (a (k0 + t)) (b (k0 + t)) z) float64Zero

def fmaRealEntry (M : ArithModel) (a b : ℕ → Float64Val) (K pieces pieceLen : ℕ) : Float64Val :=
  if pieces = 0 then float64Zero
  else (List.range (pieces - 1)).foldl
    (fun s p => M.add_rn s (fmaRealPiece M a b ((p + 1) * pieceLen) (min (((p + 1) * pieceLen) + pieceLen) K)))
    (fmaRealPiece M a b 0 (min pieceLen K))

def fmaComplexPiece (M : ArithModel) (a b : ℕ → Float64Val × Float64Val) (k0 k1 : ℕ) :
    Float64Val × Float64Val :=
  (List.range (k1 - k0)).foldl (fun z t =>
    let x := a (k0 + t); let y := b (k0 + t)
    let zx := M.fma_rn x.2.neg y.2 (M.fma_rn x.1 y.1 z.1)
    let zy := M.fma_rn x.2 y.1 (M.fma_rn x.1 y.2 z.2)
    (zx, zy)) (float64Zero, float64Zero)

def fmaComplexEntry (M : ArithModel) (a b : ℕ → Float64Val × Float64Val) (K pieces pieceLen : ℕ) :
    Float64Val × Float64Val :=
  if pieces = 0 then (float64Zero, float64Zero)
  else (List.range (pieces - 1)).foldl (fun s p =>
    let q := fmaComplexPiece M a b ((p + 1) * pieceLen) (min (((p + 1) * pieceLen) + pieceLen) K)
    (M.add_rn s.1 q.1, M.add_rn s.2 q.2)) (fmaComplexPiece M a b 0 (min pieceLen K))

structure FrontCountRec where
  (idx n k nNeg : ℕ)
  (sur shift : Float64Val)
  (marginPivot : ℤ)
  (negList : List ℕ)
  (hneg_nodup : negList.Nodup)
  (hneg_len : negList.length = nNeg)
  (hneg_lt : ∀ c ∈ negList, c < k)
  (hsur_fin : sur.IsFin)
  (hshift_fin : shift.IsFin)
  (hsur_lt : 0 < k → fLt sur shift)

def TreeCountOK (fronts : List FrontCountRec) (nNegTotal : ℕ) : Prop :=
  fronts.length < 2 ^ 40 ∧
  fronts.map (·.idx) = List.range fronts.length ∧
  (fronts.map (·.nNeg)).sum = nNegTotal
def FinalCountOK (realRoots blockRoots : List (ℕ × ℕ)) (tC freeC tR freeR negTotal bTotal : ℕ) : Prop :=
  negTotal = (realRoots.map (·.1)).sum + 2 * (blockRoots.map (·.1)).sum + 2 * tC + tR ∧
  bTotal = (realRoots.map (·.2)).sum + 2 * (blockRoots.map (·.2)).sum + 2 * freeC + freeR

inductive ElimStream | cur | s1 | s2 | s3 deriving DecidableEq
inductive FaultWord | shared | torch deriving DecidableEq
inductive WordWriteOp | atomicOr (bit : ℕ) | rmwRP390 (innerClamped : Bool) | resetZero deriving DecidableEq
structure FaultEvent where
  (stream : ElimStream) (word : FaultWord) (op : WordWriteOp) (passIdx : ℕ)

def RepairedRP390 (ev : FaultEvent) : Prop :=
  match ev.op with | .rmwRP390 _ => ev.word = .torch | _ => True

def unpackExp (dI dJ : ℤ) : ℤ := dI + dJ - (gridBits : ℤ)
def IsBadEntry (dI dJ : ℤ) : Prop := unpackExp dI dJ < -700

def provisionalTop (M : ArithModel) (expo : ℤ) (rowmax : Float64Val) : ℤ :=
  expo + (pow2Exponent (M.mul_rn rowmax (f64 (1 + (2 : ℝ) ^ (-9 : ℤ)))) + 1) / 2

structure LargeFrontHyp where
  (cx : Bool) (n k T marginPivot passRowsPivot : ℕ)
  (expo : ℕ → ℕ → ℤ) (rowmax sur : ℕ → ℕ → Float64Val)
  (hasForm : ℕ → ℕ → Prop)
  (hT_le : T ≤ 2 ^ 20)
  (hsur_le : ∀ t < T, ∀ j < k, hasForm t j → (sur t j).IsFin ∧ 0 ≤ (sur t j).val ∧ (sur t j).val ≤ (2 : ℝ) ^ (-36 : ℤ))
  (hrowmax_le : ∀ t < T, ∀ j < k, hasForm t j → (rowmax t j).IsFin ∧ 0 ≤ (rowmax t j).val ∧ (rowmax t j).val ≤ 81 / 10)
  (hmargin : 1 ≤ marginPivot ∧ marginPivot ≤ 21)
  (hpass_ge : (if cx then 4096 else 8192) ≤ passRowsPivot)
  (hscale_spread : ∀ j, (if cx then 4096 else 8192) ≤ j → j < k →
    ∀ t1 < T, ∀ t2 < T, hasForm t1 j → hasForm t2 j →
      0 < (rowmax t2 j).val → expo t1 j - expo t2 j ≤ 243)

inductive StoredFormKind
  | base (expo : ℕ → ℤ)
  | relabel (src : StoredFormKind)
  | realOf (src : StoredFormKind)
  | ties (parts : List StoredFormKind)
  | largeFrontOut (parts : List StoredFormKind)
def StoredFormKind.depth : StoredFormKind → ℕ
  | .base _ => 0
  | .relabel s | .realOf s => s.depth
  | .ties ps => (ps.map StoredFormKind.depth).foldl max 0
  | .largeFrontOut ps => 1 + (ps.map StoredFormKind.depth).foldl max 0

def ExtendAddHyp (g : ℤ) (h l x y : Float64Val) : Prop :=
  let eta := (2 : ℝ) ^ g;
  -1074 ≤ g ∧ h.IsFin ∧ l.IsFin ∧ x.IsFin ∧ y.IsFin ∧
  (∃ mh ml mx my : ℤ, h.val = (mh : ℝ) * eta ∧ l.val = (ml : ℝ) * eta ∧
    x.val = (mx : ℝ) * eta ∧ y.val = (my : ℝ) * eta) ∧
  |l.val| ≤ u * |h.val| ∧ |y.val| ≤ u * |x.val| + eta

abbrev extendAddFCU (M : ArithModel) (h l x y : Float64Val) : Float64Val × Float64Val :=
  extendAdd M h l x y

example : IsSelection 2 2 (fun i j => if i = j then 1 else 0) :=
  ⟨fun i _ j _ => by dsimp only; split_ifs <;> simp, fun j hj => by
    rw [Finset.sum_eq_single j] <;> simp_all⟩
example : splitOfInner 1 128 128 1024 false = (8, 4, 256) := by
  decide
example : TreeCountOK [⟨0, 2, 1, 1, float64Zero, float64One, 3, [0], by decide, rfl,
    fun _ hm => by simp at hm; omega, trivial, trivial,
    fun _ => by simp [fLt, float64Zero, float64One]⟩] 1 :=
  ⟨by norm_num, rfl, by simp⟩
example : FinalCountOK [(1, 2)] [(3, 4)] 5 6 7 8 24 30 := by
  simp [FinalCountOK]
example : (StoredFormKind.largeFrontOut [.base (fun _ => 0)]).depth = 1 := by
  simp [StoredFormKind.depth]
example : RepairedRP390 ⟨.cur, .torch, .rmwRP390 true, 0⟩ := rfl
example : ExtendAddHyp 0 float64One float64Zero float64One float64Zero := by
  refine ⟨by norm_num, trivial, trivial, trivial, trivial, ⟨1, 0, 1, 0, by norm_num [float64One, Float64Val.val],
    by norm_num [float64Zero, Float64Val.val], by norm_num [float64One, Float64Val.val],
    by norm_num [float64Zero, Float64Val.val]⟩, ?_, ?_⟩ <;>
    (simp [float64Zero, float64One, Float64Val.val]; norm_num [u])
example : LargeFrontHyp :=
  ⟨false, 2, 1, 1, 1, 8192, fun _ _ => 0, fun _ _ => float64One, fun _ _ => float64Zero,
    fun _ _ => True, by norm_num,
    fun _ _ _ _ _ => ⟨trivial, by norm_num [float64Zero, Float64Val.val], by norm_num [float64Zero, Float64Val.val]⟩,
    fun _ _ _ _ _ => ⟨trivial, by norm_num [float64One, Float64Val.val], by norm_num [float64One, Float64Val.val]⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, fun _ h1 h2 => by omega⟩
example : rePart 0 0 1 (-1) = (0, 1) ∧ rePart 0 1 1 (-1) = (1, 1) := by decide
example : IsBadEntry (-305) (-304) ∧ ¬ IsBadEntry (-304) (-304) := by
  simp [IsBadEntry, unpackExp, gridBits]

private lemma rn_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.rn x = x :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [sub_self, abs_zero] using M.rn_nearest x x hx.1))
private lemma ru_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.ru x = x :=
  le_antisymm (M.ru_least x x hx.1 le_rfl) (M.ru_ge x)
private lemma roundRN_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have h := rn_exact M hx; unfold roundRNVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma roundRU_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRUVal M.ru M.ru_mem x = .finite x hx := by
  have h := ru_exact M hx; unfold roundRUVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma f64_eq {x : ℝ} (hx : IsFloat64 x) : f64 x = .finite x hx := dif_pos hx
private lemma rn_bd (M : ArithModel) {x lo hi : ℝ} (hlo : IsFloat64 lo) (hhi : IsFloat64 hi)
    (h1 : lo ≤ x) (h2 : x ≤ hi) :
    ∃ v hv, roundRNVal M.rn M.rn_mem x = .finite v hv ∧ lo ≤ v ∧ v ≤ hi := by
  have hge : lo ≤ M.rn x := by
    by_contra hc; push Not at hc; have hh := M.rn_nearest x lo hlo.1
    rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at hh; linarith
  have hle : M.rn x ≤ hi := by
    by_contra hc; push Not at hc; have hh := M.rn_nearest x hi hhi.1
    rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at hh; linarith
  have hmax : |M.rn x| ≤ omegaMax := abs_le.mpr ⟨(neg_le_of_abs_le hlo.2).trans hge, hle.trans (le_of_abs_le hhi.2)⟩
  exact ⟨M.rn x, ⟨M.rn_mem x, hmax⟩, by unfold roundRNVal; rw [dif_pos hmax], hge, hle⟩
private lemma lit_pos (M : ArithModel) {x : ℝ} (hb : IsFloat64 (1 : ℝ)) (hx1 : x ≤ 1)
    (hlo : IsFloat64 ((2 : ℝ) ^ (-100 : ℤ))) (hge : (2 : ℝ) ^ (-100 : ℤ) ≤ x) :
    fLt float64Zero (lit M x) ∧ (lit M x).IsFin := by
  obtain ⟨v, _, heq, hvl, _⟩ := rn_bd M hlo hb hge hx1
  exact ⟨by simp only [lit, heq, fLt, float64Zero]; exact lt_of_lt_of_le (by positivity) hvl,
    by simp only [lit, heq, Float64Val.IsFin]⟩
private lemma isFloat64_sf : IsFloat64 (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
  convert isFloat64_dyadic (2 ^ 30 + 1) (-30) (by norm_num) (by norm_num) (by norm_num) using 1; push_cast; norm_num
private lemma isFloat64_ru : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
  convert isFloat64_dyadic (2 ^ 50 + 1) (-50) (by norm_num) (by norm_num) (by norm_num) using 1; push_cast; norm_num
private lemma isFloat64_40 : IsFloat64 (1 + (2 : ℝ) ^ (-40 : ℤ)) := by
  convert isFloat64_dyadic (2 ^ 40 + 1) (-40) (by norm_num) (by norm_num) (by norm_num) using 1; push_cast; norm_num
private lemma mul_zero_l (M : ArithModel) (x : Float64Val) (hx : x.IsFin) : M.mul_rn float64Zero x = float64Zero := by
  cases x with
  | finite _ _ => rw [M.mul_rn_eq]; simpa [ieeeMul, float64Zero] using roundRN_exact M RoundingBallsAux.isFloat64_zero
  | _ => exact False.elim hx
private lemma mul_one_l (M : ArithModel) (x : Float64Val) (hx : x.IsFin) : M.mul_rn float64One x = x := by
  cases x with
  | finite _ hv => rw [M.mul_rn_eq]; simpa [ieeeMul, float64One] using roundRN_exact M hv
  | _ => exact False.elim hx
private lemma add_zero_l (M : ArithModel) (x : Float64Val) (hx : x.IsFin) : M.add_rn float64Zero x = x := by
  cases x with
  | finite _ hv => rw [M.add_rn_eq]; simpa [ieeeAdd, float64Zero] using roundRN_exact M hv
  | _ => exact False.elim hx
private lemma add_ru_zero (M : ArithModel) (x : Float64Val) (hx : x.IsFin) :
    M.add_ru float64Zero x = x ∧ M.add_ru x float64Zero = x := by
  cases x with
  | finite _ hv => constructor <;> rw [M.add_ru_eq] <;> simpa [ieeeAdd, float64Zero] using roundRU_exact M hv
  | _ => exact False.elim hx
private lemma add_ru_00 (M : ArithModel) : M.add_ru float64Zero float64Zero = float64Zero :=
  (add_ru_zero M float64Zero trivial).1
private lemma add_ru_01 (M : ArithModel) : M.add_ru float64Zero float64One = float64One :=
  (add_ru_zero M float64One trivial).1
private lemma add_ru_10 (M : ArithModel) : M.add_ru float64One float64Zero = float64One :=
  (add_ru_zero M float64One trivial).2
private lemma cardSum_one_eq (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (s : ℕ) (f : ℕ → Float64Val) : cardSum Lb s 1 f = f 0 := by
  unfold cardSum; rw [dif_pos Nat.zero_lt_one]
  obtain ⟨T, hl, he⟩ := hO.out6_torch_numpy.2.2.2.1 s 1 Nat.zero_lt_one (fun i : Fin 1 => f i)
  cases T with
  | leaf v => simpa [show v = f 0 by simpa [OutsideFactsV2.SumTree.leafVals] using hl, OutsideFactsV2.SumTree.evalRN] using he
  | add l r =>
      have hne : ∀ t : OutsideFactsV2.SumTree, 1 ≤ t.leafVals.length := fun t => by
        induction t with | leaf _ => simp [OutsideFactsV2.SumTree.leafVals] | add _ _ ia ib => simp [OutsideFactsV2.SumTree.leafVals]; omega
      have hlen := hl.length_eq; have := hne l; have := hne r; simp [OutsideFactsV2.SumTree.leafVals] at hlen; omega
private def zeroBall : BallMat := ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero, fun _ _ _ => float64Zero⟩
private def idBall : BallMat :=
  ⟨fun i j c => if i = j ∧ c = 0 then float64One else float64Zero, fun _ _ _ => float64Zero, fun _ _ _ => float64Zero⟩
private def idPair : PairMat := ⟨idBall.hi, idBall.lo⟩
private lemma zeroBall_contains (cx : Bool) (n : ℕ) : zeroBall.Contains cx n (fun _ _ => 0) :=
  fun _ _ _ _ => ⟨trivial, trivial, fun _ => ⟨trivial, trivial⟩, trivial, le_rfl,
    by simp [zeroBall, entryValue, float64Zero, Float64Val.val, Complex.ext_iff]⟩
private lemma zeroBall_lowOK (cx : Bool) (n : ℕ) : zeroBall.LowOK cx n :=
  fun _ _ _ _ _ _ => by simp [zeroBall, float64Zero, Float64Val.val]
private lemma idBall_contains (n : ℕ) : idBall.Contains false n matIdVal :=
  fun i _ j _ => ⟨by dsimp [idBall]; split_ifs <;> trivial, trivial, fun h => by simp at h, trivial, le_rfl,
    by by_cases hij : i = j <;> simp [idBall, matIdVal, entryValue, float64One, float64Zero, Float64Val.val, hij, Complex.ext_iff]⟩
private lemma abs_zero_f64 : float64Zero.abs = float64Zero := by simp [Float64Val.abs, float64Zero]
private lemma abs_one_f64 : float64One.abs = float64One := by simp [Float64Val.abs, float64One]
private lemma lineSumsBound_zero (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (cx : Bool) :
    lineSumsBound M Lb 0 0 cx 1 zeroBall = float64Zero := by
  have hru : roundUp.IsFin := by unfold roundUp; rw [f64_eq isFloat64_ru]; trivial
  have heb : ∀ i j, entryBound M cx zeroBall i j = float64Zero := fun _ _ => by
    simp only [entryBound, zeroBall, abs_zero_f64, ite_self, add_zero_l M float64Zero trivial, mul_zero_l M roundUp hru]
  simp only [lineSumsBound, heb, maxVec, List.range_one, List.foldl_cons, List.foldl_nil, cardSum_one_eq M Lb hO]
  simp [fMax, float64Zero]
private lemma factorEps_zero (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (cx : Bool) :
    factorEps M Lb 0 0 cx 1 zeroBall = float64Zero := by
  simp only [factorEps, lineSumsBound_zero M Lb hO cx]
  exact mul_zero_l M sumFactor (by unfold sumFactor; rw [f64_eq isFloat64_sf]; trivial)
private lemma lit_1e6_pos (M : ArithModel) : fLt float64Zero (lit M (1 / 10 ^ 6)) ∧ (lit M (1 / 10 ^ 6)).IsFin :=
  lit_pos M RoundingBallsAux.isFloat64_one (by norm_num)
    (RoundingBallsAux.isFloat64_zpow (-100) (by norm_num) (by norm_num)) (by norm_num)
private lemma lit_1e17_pos (M : ArithModel) : fLt float64Zero (lit M (1 / 10 ^ 17)) ∧ (lit M (1 / 10 ^ 17)).IsFin :=
  lit_pos M RoundingBallsAux.isFloat64_one (by norm_num)
    (RoundingBallsAux.isFloat64_zpow (-100) (by norm_num) (by norm_num)) (by norm_num)
private lemma mul_rn_le (M : ArithModel) {a b : Float64Val} {x y : ℝ}
    (ha : ∃ u hu, a = .finite u hu ∧ 0 ≤ u ∧ u ≤ x) (hb : ∃ v hv, b = .finite v hv ∧ 0 ≤ v ∧ v ≤ y)
    (hxy : IsFloat64 (x * y)) : ∃ w hw, M.mul_rn a b = .finite w hw ∧ 0 ≤ w ∧ w ≤ x * y := by
  rcases ha with ⟨u, hu, rfl, hu0, hux⟩; rcases hb with ⟨v, hv, rfl, hv0, hvy⟩
  rw [M.mul_rn_eq]; exact rn_bd M RoundingBallsAux.isFloat64_zero hxy (mul_nonneg hu0 hv0) (mul_le_mul hux hvy hv0 (hu0.trans hux))
private def split18 : List ℕ :=
  [241, 233, 229, 221, 205, 197, 193, 181, 173, 157, 149, 137, 113, 109, 101, 97, 89, 73]
private def inert3 : List ℕ := [256, 253, 251]
private lemma plan144_eq : moduliPlan 144 true =
    some ⟨144, true, (split18.map fun p => (p, 1)) ++ (inert3.map fun p => (p, 2))⟩ := by
  have h : (chooseModuli 144 true == some ((split18.map fun p => (p, 1)) ++ (inert3.map fun p => (p, 2)))) = true := by
    decide +kernel
  simp [moduliPlan, beq_iff_eq.mp h]
private lemma warpSumRU_zero (M : ArithModel) (s : ℕ → Float64Val) (hs : ∀ k, s k = float64Zero) :
    ∀ k, warpSumRU M s k = float64Zero := by
  have hstep : ∀ d f, (∀ k, f k = float64Zero) → ∀ k, warpStep M d f k = float64Zero :=
    fun _ _ hf _ => by simp [warpStep, hf, add_ru_00 M]
  exact hstep _ _ (hstep _ _ (hstep _ _ (hstep _ _ (hstep _ _ hs))))
private lemma absSumsSame_one_zero (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words)
    (w : Option (ℕ → Float64Val)) (hw : (weightOr1 w 0).IsFin) (hhi : ∀ c, hi 0 0 c = float64Zero)
    (hlo : match lo with | none => True | some L => ∀ c, L 0 0 c = float64Zero) :
    absSumsSame M cx hi lo 1 w (some 0) zeroVec 0 = float64Zero := by
  have hz_mu : ∀ x : Float64Val, x.IsFin → M.mul_ru float64Zero x = float64Zero := fun x hx => by
    cases x with | finite _ _ => rw [M.mul_ru_eq]; simpa [ieeeMul, float64Zero] using roundRU_exact M RoundingBallsAux.isFloat64_zero | _ => exact False.elim hx
  have hpr : absPartRow M cx hi lo 1 w (some 0) 0 0 = float64Zero := by
    unfold absPartRow; simp only [zero_mul, zero_add, if_neg (show ¬ absSkip (some 0) 0 (0 / 64) by simp [absSkip, Rnd2aDefs.u32])]
    simp only [show ∀ r, warpSumRU M (fun lane => M.mul_ru (absEntry M cx hi lo (some 0) 1 0 (32 * r + lane))
      (if 32 * r + lane < 1 then weightOr1 w (32 * r + lane) else float64Zero)) 0 = float64Zero from fun r => warpSumRU_zero M _ (fun lane => by
        by_cases h0 : 32 * r + lane = 0
        · obtain ⟨rfl, rfl⟩ : r = 0 ∧ lane = 0 := by omega
          cases lo <;> cases cx <;> simp [absEntry, absStored, hhi, hlo, abs_zero_f64, add_ru_00 M, hz_mu _ hw]
        · simp [absEntry, absStored, show ¬ (32 * r + lane < 1) by omega, hz_mu float64Zero trivial]) 0]
    exact by induction List.range 8 with | nil => rfl | cons _ _ ih => simp [ih, add_ru_00 M]
  simp [absSumsSame, absSumsCol, absSumsRow, absPartCol, absSkip, ceilDiv, hpr, zeroVec, add_ru_00 M]

example (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) :
    Nonempty (ElimYMode M Lb false 1) ∧ Nonempty (ElimYRun M Lb false 1 1 0) := by
  let hm : ElimYMode M Lb false 1 := ⟨0, 0, 1, [0], idBall, zeroBall, matIdVal, fun _ _ => 0, matIdVal,
    zeroBall, zeroBall, false, by norm_num, by simp, by simp, idBall_contains 1,
    fun i _ j _ => by by_cases hij : i = j <;> simp [matIdVal, hij, Ne.symm],
    fun _ _ _ _ => ⟨trivial, trivial, fun h => by simp at h, trivial, le_rfl,
      by simp [zeroBall, entryValue, float64Zero, Float64Val.val, Complex.ext_iff]⟩,
    (⟨fun i hi j hj => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact ⟨trivial, trivial, fun h => by simp at h, trivial, le_rfl,
        by simp [zeroBall, entryValue, matSubVal, matMulVal, matAdjVal, matIdVal, float64Zero, Float64Val.val, Complex.ext_iff]⟩,
      zeroBall_lowOK false 1⟩),
    fun _ _ _ _ => ⟨trivial, trivial, fun h => by simp at h, trivial, le_rfl,
      by simp [zeroBall, matMulVal, float64Zero, Float64Val.val, Complex.ext_iff]⟩,
    rfl, by rw [factorEps_zero M Lb hO false]; simp [float64Zero, Float64Val.val],
    by rw [factorEps_zero M Lb hO false, pow2Neg20, f64_eq (RoundingBallsAux.isFloat64_zpow (-20) (by norm_num) (by norm_num))]; simp only [fLt, float64Zero]; norm_num⟩
  have h1 := RoundingBallsAux.isFloat64_one; have hm600 := RoundingBallsAux.isFloat64_zpow (-600) (by norm_num) (by norm_num)
  have hm103 := RoundingBallsAux.isFloat64_zpow (-103) (by norm_num) (by norm_num)
  have hsf_b : ∃ v hv, sumFactor = .finite v hv ∧ 0 ≤ v ∧ v ≤ 2 := ⟨_, isFloat64_sf, dif_pos isFloat64_sf, by positivity, by norm_num⟩
  have hfb : FormBelowBallNoReport M Lb false 1 1 idBall (some (1, fun i => columnWeights M (fun j => idBall.hi j j 0) 1 1 i)) := fun i hi => by
    obtain rfl : i = 0 := by omega
    have hsq1 : M.sqrt_rn float64One = float64One := by rw [M.sqrt_rn_eq]; simpa [float64One] using roundRN_exact M h1
    have h2 := RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)
    have h4 := RoundingBallsAux.isFloat64_zpow 2 (by norm_num) (by norm_num)
    have h8 := RoundingBallsAux.isFloat64_zpow 3 (by norm_num) (by norm_num)
    have hm1 := RoundingBallsAux.isFloat64_zpow (-1) (by norm_num) (by norm_num)
    have h1e : exactPow2 1 = .finite ((2 : ℝ) ^ (1 : ℤ)) h2 := by
      unfold exactPow2; rw [if_neg (by norm_num), if_pos (by norm_num), f64_eq h2]
    have hm1e : exactPow2 (-1) = .finite ((2 : ℝ) ^ (-1 : ℤ)) hm1 := by
      unfold exactPow2; rw [if_neg (by norm_num), if_pos (by norm_num), f64_eq hm1]
    have hlow : ∀ x : Float64Val, (∃ v hv, x = .finite v hv ∧ 0 ≤ v ∧ v ≤ 1) →
        (M.mul_rn (M.mul_rn (M.mul_rn (exactPow2 1) (M.add_rn float64Zero (M.mul_rn x (M.mul_rn float64Pow2Neg103 float64One)))) sumFactor) sumFactor).IsFin := fun x hx => by
      have hc := mul_rn_le M (a := float64Pow2Neg103) (b := float64One) ⟨_, hm103, rfl, by positivity, le_rfl⟩ ⟨1, h1, rfl, zero_le_one, le_rfl⟩ (by simpa using hm103)
      obtain ⟨vp, hvp, hpe, hvp0, hvp1⟩ := mul_rn_le M hx hc (by simpa using hm103)
      have ha : ∃ v hv, M.add_rn float64Zero (M.mul_rn x (M.mul_rn float64Pow2Neg103 float64One)) = .finite v hv ∧ 0 ≤ v ∧ v ≤ 1 :=
        ⟨vp, hvp, by rw [hpe, add_zero_l M (.finite vp hvp) trivial], hvp0, by norm_num at hvp1; linarith⟩
      have h1a := mul_rn_le M (a := exactPow2 1) ⟨_, h2, h1e, by positivity, le_rfl⟩ ha (by simpa using h2)
      have hs1 := mul_rn_le M h1a hsf_b (by rw [show (2 : ℝ) ^ (1 : ℤ) * 1 * 2 = (2 : ℝ) ^ (2 : ℤ) by norm_num]; exact h4)
      obtain ⟨_, _, hs2, _, _⟩ := mul_rn_le M hs1 hsf_b (by rw [show (2 : ℝ) ^ (1 : ℤ) * 1 * 2 * 2 = (2 : ℝ) ^ (3 : ℤ) by norm_num]; exact h8)
      rw [hs2]; trivial
    have hew0 : pow2Exponent (M.sqrt_rn (zeroDiagImag false idBall.hi 0 0 0).abs) = 1 := by
      simp only [zeroDiagImag, idBall, Bool.false_eq_true, false_and, ite_false, ite_true, and_self]
      rw [abs_one_f64, hsq1]; simp only [pow2Exponent, float64One]
      rw [if_pos (by norm_num : (2 : ℝ) ^ (-150 : ℤ) < 1)]; simp
    let wfn : ℕ → Float64Val := fun i => exactPow2 (-pow2Exponent (if i < 1 then M.sqrt_rn (zeroDiagImag false idBall.hi i i 0).abs else columnWeights M (fun j => zeroDiagImag false idBall.hi j j 0) 1 1 i))
    have hwfn0 : wfn 0 = .finite ((2 : ℝ) ^ (-1 : ℤ)) hm1 := by simp [wfn, hew0, hm1e]
    have hs0' : absSumsSame M false idBall.rad none 1 (some wfn) (some 0) zeroVec 0 = float64Zero :=
      absSumsSame_one_zero M false idBall.rad none (some wfn) (by simp [weightOr1, hwfn0, Float64Val.IsFin]) (fun _ => rfl) trivial
    have hs1_b : ∃ v hv, absSumsSame M false (zeroDiagImag false idBall.hi) (some (zeroDiagImag false idBall.lo)) 1 (some wfn) (some 0) zeroVec 0 = .finite v hv ∧ 0 ≤ v ∧ v ≤ 1 := by
      let hf : Float64Val := .finite ((2 : ℝ) ^ (-1 : ℤ)) hm1
      have hz_m : M.mul_ru float64One hf = hf := by rw [M.mul_ru_eq]; simpa [hf, ieeeMul, float64One] using roundRU_exact M hm1
      have hz_m0 : M.mul_ru float64Zero float64Zero = float64Zero := by rw [M.mul_ru_eq]; simpa [ieeeMul, float64Zero] using roundRU_exact M RoundingBallsAux.isFloat64_zero
      have hadd_m1 : M.add_ru float64Zero hf = hf := (add_ru_zero M hf trivial).1
      have hadd_m1r : M.add_ru hf float64Zero = hf := (add_ru_zero M hf trivial).2
      have hpr : absPartRow M false (zeroDiagImag false idBall.hi) (some (zeroDiagImag false idBall.lo)) 1 (some wfn) (some 0) 0 0 = hf := by
        unfold absPartRow; simp only [zero_mul, zero_add, if_neg (show ¬ absSkip (some 0) 0 (0 / 64) by simp [absSkip, Rnd2aDefs.u32])]
        have hws : ∀ r lane, M.mul_ru (absEntry M false (zeroDiagImag false idBall.hi) (some (zeroDiagImag false idBall.lo)) (some 0) 1 0 (32 * r + lane))
            (if 32 * r + lane < 1 then weightOr1 (some wfn) (32 * r + lane) else float64Zero) = if r = 0 ∧ lane = 0 then hf else float64Zero := fun r lane => by
          by_cases hl : 32 * r + lane = 0
          · obtain ⟨rfl, rfl⟩ : r = 0 ∧ lane = 0 := by omega
            simp only [absEntry, absStored, zeroDiagImag, idBall, Nat.mul_zero, Nat.add_zero, show (0 : ℕ) < 1 ∧ ((0 : ℕ) : ℤ) ≤ 0 + 0 by norm_num, and_self, ite_true, ite_false, Bool.false_eq_true, false_and,
              abs_one_f64, abs_zero_f64, add_ru_10 M, weightOr1, hwfn0]
            exact hz_m
          · simp [absEntry, absStored, show ¬ (32 * r + lane < 1) by omega, show ¬ (r = 0 ∧ lane = 0) by omega, hz_m0]
        have hstep1 : warpSumRU M (fun lane => if lane = 0 then hf else float64Zero) 0 = hf := by
          simp only [warpSumRU, warpStep, Nat.zero_xor, Nat.reduceXor, Nat.reduceEqDiff, ite_true, ite_false, add_ru_00 M, hadd_m1r]
        have hw : ∀ r, warpSumRU M (fun lane => if r = 0 ∧ lane = 0 then hf else float64Zero) 0 = if r = 0 then hf else float64Zero := fun r => by
          by_cases hr : r = 0
          · subst hr; simp only [true_and, ite_true]; exact hstep1
          · simp only [hr, false_and, ite_false]; exact warpSumRU_zero M _ (fun _ => rfl) 0
        simp only [hws, hw]; simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, Nat.reduceEqDiff, ite_true, ite_false, hadd_m1, hadd_m1r]
      refine ⟨(2 : ℝ) ^ (-1 : ℤ), hm1, ?_, by positivity, by norm_num⟩
      change absSumsSame M false (zeroDiagImag false idBall.hi) (some (zeroDiagImag false idBall.lo)) 1 (some wfn) (some 0) zeroVec 0 = hf
      simp only [absSumsSame, absSumsCol, absSumsRow, absPartCol, absSkip, ceilDiv, show (1 + 256 - 1) / 256 = 1 by decide, List.range_one, List.foldl_cons, List.foldl_nil,
        Nat.zero_div, hpr, zeroVec, hadd_m1]
      rw [if_neg (by simp [Rnd2aDefs.u32])]
      simp only [show min 64 (1 - 0 * 64) = 1 by decide, List.range_one, List.foldl_cons, List.foldl_nil, Nat.cast_zero, add_zero]
      exact hadd_m1r
    have hfin := hlow _ hs1_b
    simp only [formBelowBall, if_pos (Nat.zero_lt_one), Nat.cast_one, f64_eq h1, show ¬ (1 = 0) by norm_num, if_false]
    change (fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ))) (M.mul_rn (M.mul_rn (M.mul_rn (exactPow2 (pow2Exponent (M.sqrt_rn (zeroDiagImag false idBall.hi 0 0 0).abs)))
      (M.add_rn (absSumsSame M false idBall.rad none 1 (some wfn) (some 0) zeroVec 0)
        (M.mul_rn (absSumsSame M false (zeroDiagImag false idBall.hi) (some (zeroDiagImag false idBall.lo)) 1 (some wfn) (some 0) zeroVec 0)
          (M.mul_rn float64Pow2Neg103 float64One)))) sumFactor) sumFactor)).IsFin
    rw [hew0, hs0', f64_eq hm600]
    generalize M.mul_rn _ sumFactor = z at hfin ⊢
    cases z with | finite _ _ => simp [fClampMin, fMax]; split_ifs <;> trivial | _ => exact False.elim hfin
  let fb := formBelowBall M Lb false 1 1 idBall (some (1, fun i => columnWeights M (fun j => idBall.hi j j 0) 1 1 i))
  exact ⟨⟨hm⟩, ⟨⟨idBall, idBall, matIdVal, [[hm]], fb.1.hi, fb.1.lo, fb.1.hi, fb.1.lo, none, le_rfl, Nat.zero_le _, idBall_contains 1,
    (fun i j hi hj => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact ⟨trivial, trivial, fun h => by simp at h, trivial, le_rfl,
        by simp [hm, idBall, BallMat.toPairMat, PairMat.entry, entryValue, matIdVal, matMulVal, matAdjVal, float64One, float64Zero, Float64Val.val, Complex.ext_iff]⟩),
    ⟨hfb, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun h => by omega⟩⟩⟩

example (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) :
    let hi : Words := fun i j c => if i = 1 ∧ j = 1 ∧ c = 0 then minusOne else float64Zero
    let lo : Words := fun _ _ _ => float64Zero
    let p := diagAddMat M Lb (fun k => k < 1) (fun _ => pow2Neg600) minusOne zeroBall.toPairMat
    Nonempty (ElimYMult M Lb false 2 1 0 hi lo p.hi p.lo) := by
  intro hi lo p; have hm600 := RoundingBallsAux.isFloat64_zpow (-600) (by norm_num) (by norm_num)
  have h1e6 := lit_1e6_pos M
  refine ⟨⟨0, 0, matIdVal, zeroBall, zeroBall, zeroBall, fun _ => pow2Neg600, by norm_num, by norm_num,
    (⟨fun i hi' j hj' => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact ⟨trivial, trivial, fun h => by simp at h, trivial, le_rfl,
        by simp [zeroBall, entryValue, matSubVal, matMulVal, matAdjVal, matIdVal, exactPairBall, BallMat.toPairMat, PairMat.herm, PairMat.entry, zeroDiagImag, hi, lo, minusOne, Float64Val.neg, float64One, float64Zero, Float64Val.val, Complex.ext_iff]⟩,
      zeroBall_lowOK false (2 - 1)⟩),
    by rw [factorEps_zero M Lb hO false]; exact h1e6.1,
    (fun i hi' j hj' => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact ⟨trivial, trivial, fun h => by simp at h, trivial, le_rfl,
        by simp [zeroBall, exactPairBall, BallMat.toPairMat, PairMat.herm, PairMat.entry, zeroDiagImag, entryValue, matMulVal, matAdjVal, hi, lo, float64Zero, Float64Val.val, show (⟨0, 0⟩ : ℂ) = 0 from rfl]⟩),
    (fun i hi' => by
      obtain rfl : i = 0 := by omega
      have h0e : exactPow2 0 = float64One := by simp [exactPow2, f64_eq RoundingBallsAux.isFloat64_one, float64One]
      have hz_sf := mul_zero_l M sumFactor (by unfold sumFactor; rw [f64_eq isFloat64_sf]; trivial)
      have hz_102 := mul_zero_l M float64Pow2Neg102 trivial
      have hsq0 : M.sqrt_rn float64Zero = float64Zero := by rw [M.sqrt_rn_eq]; simpa [float64Zero] using roundRN_exact M RoundingBallsAux.isFloat64_zero
      have hcw0 : ∀ j, columnWeights M (fun _ => float64Zero) (1 - 0) 1 j = float64Zero := fun j => by
        simp [columnWeights, abs_zero_f64, hsq0]; intro h1 h2; omega
      have hpe0 : pow2Exponent float64Zero = 0 := by simp [pow2Exponent, float64Zero]
      have hzdi0 : zeroDiagImag false (fun _ _ _ => float64Zero) = fun _ _ _ => float64Zero := by funext _ _ _; simp [zeroDiagImag]
      have hs0 := absSumsSame_one_zero M false (fun _ _ _ => float64Zero) none (some fun _ => float64One) (by simp [weightOr1, float64One, Float64Val.IsFin]) (fun _ => rfl) trivial
      have hs1 := absSumsSame_one_zero M false (fun _ _ _ => float64Zero) (some fun _ _ _ => float64Zero) (some fun _ => float64One) (by simp [weightOr1, float64One, Float64Val.IsFin]) (fun _ => rfl) (fun _ => rfl)
      simp only [zeroBall, hzdi0, hcw0, hpe0, neg_zero, h0e,
        hs0, hs1, hz_102, add_zero_l M float64Zero trivial, mul_one_l M float64Zero trivial, hz_sf]
      simp only [fClampMin, pow2Neg600, f64_eq hm600, fMax, float64Zero]
      rw [if_neg (not_le.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-600 : ℤ)))]
      exact ⟨rfl, trivial⟩),
    fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩

example (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) :
    Nonempty (FreqBlockRun M Lb true 1 0) ∧ Nonempty (FreqBlockCell55 1 1 1) ∧
    Nonempty (FreqUncoupledRun M Lb false 1 1 1 0) := by
  have h1e6 := lit_1e6_pos M; have h1e17 := lit_1e17_pos M
  let P144 : ModuliPlan := ⟨144, true, (split18.map fun p => (p, 1)) ++ (inert3.map fun p => (p, 2))⟩
  let yrow0 : ℕ → Row := fun _ => ⟨true, 1, fun _ => float64Zero, some (fun _ => float64Zero), none, 1⟩
  let glb0 := (gramLowerBound M Lb (fun _ => 0) true 0 72 2 P144 yrow0 (some zeroBall.toPairMat)).1
  have hfb : FreqBlockRun M Lb true 1 0 :=
    ⟨fun _ => 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => (0, 0),
     fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
     fun _ => float64One, fun _ _ => 0, zeroBall, zeroBall.toPairMat,
     fun _ => ⟨false, 1, fun _ => float64Zero, none, none, 1⟩,
     fun _ => ⟨false, 1, fun _ => float64Zero, none, none, 1⟩,
     yrow0, fun _ => float64Zero, glb0.hi, glb0.lo,
     by norm_num, by norm_num, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
     fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,
     fun _ _ => ⟨le_rfl, by simp⟩,
     fun _ _ => ⟨0, by norm_num, by norm_num, by simp [float64One, f64_eq RoundingBallsAux.isFloat64_one]⟩,
     fun _ h => by omega, fun _ => le_rfl,
     ⟨fun _ _ _ _ => ⟨trivial, trivial, fun _ => ⟨trivial, trivial⟩, trivial, le_rfl, by simp [zeroBall, entryValue, matMulVal, float64Zero, Float64Val.val, Complex.ext_iff]⟩,
      zeroBall_lowOK true 1⟩,
     by dsimp only; rw [lineSumsBound_zero M Lb hO true, mul_zero_l M _ (by rw [f64_eq isFloat64_40]; trivial)]; exact ⟨trivial, by simp [float64Zero, Float64Val.val]⟩,
     fun _ h => by omega,
     ⟨P144, plan144_eq, ⟨by norm_num, by norm_num, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩,
      by funext i j c; simp [diagAddMat, glb0], by funext i j c; simp [diagAddMat, glb0]⟩⟩
  have hIdHerm : isHermitianMat 1 matIdVal := fun i _ j _ => by by_cases h : i = j <;> simp [matIdVal, h, Ne.symm]
  have hc55 : FreqBlockCell55 1 1 1 :=
    ⟨matIdVal, matIdVal, matIdVal, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
     fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, matIdVal, fun _ => 0,
     matIdVal, fun _ _ => 0, fun _ _ => 0,
     ⟨hIdHerm,
      (fun x ⟨i, hi, hx⟩ => by
        obtain rfl : i = 0 := by omega
        simp only [formVal, matIdVal, Finset.range_one, Finset.sum_singleton, ite_true, mul_one,
          Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
        have : (x 0).re ≠ 0 ∨ (x 0).im ≠ 0 := by
          by_contra hc; push Not at hc; exact hx (Complex.ext hc.1 hc.2)
        rcases this with hr | hm
        · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hr) (mul_self_nonneg _)
        · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hm))⟩,
     (fun i hi j hj => by
       obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
       simp [matMulVal, matIdVal]),
     hIdHerm, fun _ => by simp [formVal, matSubVal],
     fun _ _ _ _ => by simp, hIdHerm,
     fun _ _ _ _ => by simp [matMulVal, matAdjVal],
     fun _ _ _ _ => by simp [matMulVal],
     fun _ _ _ _ => by simp [matMulVal],
     fun _ _ _ _ => by simp [matMulVal],
     fun _ _ _ _ => by simp [matMulVal],
     fun _ _ _ _ => by simp [matMulVal]⟩
  have hfu : FreqUncoupledRun M Lb false 1 1 1 0 :=
    ⟨0, 0, matIdVal, fun _ _ => 0, matIdVal, idBall, zeroBall, idBall, zeroBall, zeroBall, matIdVal, matIdVal,
     float64Zero, fun _ _ _ => float64Zero, fun _ _ _ => float64Zero, le_rfl, idBall_contains 1,
    (⟨fun i hi j hj => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact ⟨trivial, trivial, fun h => by simp at h, trivial, le_rfl,
        by simp [zeroBall, entryValue, matSubVal, matMulVal, matAdjVal, matIdVal, float64Zero, Float64Val.val, Complex.ext_iff]⟩,
      zeroBall_lowOK false 1⟩),
     ⟨by norm_num, by
       obtain ⟨_, _, heq, _, hle⟩ := rn_bd M (RoundingBallsAux.isFloat64_zpow (-100) (by norm_num) (by norm_num)) RoundingBallsAux.isFloat64_one (by norm_num) (by norm_num : (1 / 10 ^ 6 : ℝ) ≤ 1)
       simp only [lit, heq, fLe, float64One]; exact hle,
      by rw [factorEps_zero M Lb hO false]; exact h1e6.1⟩,
     by simpa [matMulVal, matAdjVal] using idBall_contains 1,
    (⟨fun i hi j hj => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact ⟨trivial, trivial, fun h => by simp at h, trivial, le_rfl,
        by simp [zeroBall, matSubVal, matMulVal, matAdjVal, matIdVal, entryValue, float64Zero, Float64Val.val, Complex.ext_iff]⟩,
      zeroBall_lowOK false 1⟩),
     (factorEps_zero M Lb hO false).symm,
     fun _ => ⟨fun _ h => by omega, rfl, rfl⟩,
     fun hn => absurd h1e17.1 hn⟩
  exact ⟨⟨hfb⟩, ⟨hc55⟩, ⟨hfu⟩⟩

example (M : ArithModel) (Lb : ArithLibsV5) :
    let pc : RealLeafPiece := ⟨1, idPair, fun _ => 1, fun p _ => if p = 0 then 0 else -1, fun _ => float64One,
      fun _ _ => Or.inl rfl,
      (fun _ _ _ _ _ _ => by dsimp only [idPair, idBall]; split_ifs <;> norm_num [float64Zero, float64One, Float64Val.val, u]),
      (fun r hr c hc => by
        obtain ⟨rfl, rfl⟩ : r = 0 ∧ c = 0 := by omega
        exact ⟨rfl, by simp [idPair, idBall, Float64Val.neg, float64Zero]⟩),
      (fun _ _ _ _ => ⟨rfl, by simp [idPair, idBall, Float64Val.neg, float64Zero]⟩),
      (fun _ _ => ⟨by simp [idPair, idBall], rfl⟩),
      fun _ _ => ⟨0, by norm_num, by norm_num, by simp [exactPow2, f64_eq RoundingBallsAux.isFloat64_one, float64One]⟩,
      (fun _ _ h => by simp [float64One, Float64Val.val] at h)⟩
    let cb : CongBlock := ⟨1, 1, fun _ _ => 1, none, ⟨fun _ _ _ _ => Or.inr rfl, fun _ _ => by simp⟩⟩
    Nonempty (RealLeafRun M Lb 1) ∧ Nonempty (CongruencePairRun M Lb false 0) := by
  intro pc cb
  have h1 := RoundingBallsAux.isFloat64_one; have h0 := RoundingBallsAux.isFloat64_zero
  have hm600 := RoundingBallsAux.isFloat64_zpow (-600) (by norm_num) (by norm_num)
  have hcr : IsFloat64 ((4112 : ℝ) / (2 : ℝ) ^ (101 : ℕ)) := by
    convert isFloat64_dyadic 4112 (-101) (by norm_num) (by norm_num) (by norm_num) using 1; push_cast; norm_num
  have hdiv1 : M.div_rn float64One float64One = float64One := by
    rw [show float64One = .finite 1 h1 from rfl, M.div_rn_fin 1 h1 1 h1 one_ne_zero]; simpa using roundRN_exact M h1
  have hloss_b : ∃ v hv, schurLossPiece M pc 0 = .finite v hv ∧ 0 ≤ v ∧ v ≤ (2 : ℝ) ^ (-80 : ℤ) := by
    have hz_mu : M.mul_ru float64Zero float64Zero = float64Zero := by rw [M.mul_ru_eq]; simpa [ieeeMul, float64Zero] using roundRU_exact M h0
    have hm_ru : M.mul_ru float64One float64One = float64One := by rw [M.mul_ru_eq]; simpa [ieeeMul, float64One] using roundRU_exact M h1
    have hsr : absSumsRow M true pc.S.hi (some pc.S.lo) 1 (some fun _ => M.div_rn float64One (pc.w 0)) none float64Zero 0 = float64One := by
      simp only [pc, hdiv1, absSumsRow, ceilDiv, show (1 + 256 - 1) / 256 = 1 by decide, List.range_one, List.foldl_cons, List.foldl_nil]
      have hpr : absPartRow M true idPair.hi (some idPair.lo) 1 (some fun _ => float64One) none 0 0 = float64One := by
        unfold absPartRow; simp only [zero_mul, zero_add, absSkip, if_false]
        have hws : ∀ r lane, M.mul_ru (absEntry M true idPair.hi (some idPair.lo) none 1 0 (32 * r + lane))
            (if 32 * r + lane < 1 then weightOr1 (some fun _ => float64One) (32 * r + lane) else float64Zero) = if r = 0 ∧ lane = 0 then float64One else float64Zero := fun r lane => by
          by_cases hl : 32 * r + lane = 0
          · obtain ⟨rfl, rfl⟩ : r = 0 ∧ lane = 0 := by omega
            simp only [absEntry, absStored, idPair, idBall, show (0 : ℕ) < 1 by norm_num, and_self, ite_true, ite_false,
              one_ne_zero, and_false, abs_one_f64, abs_zero_f64, add_ru_10 M, weightOr1, hm_ru]
          · simp [absEntry, absStored, show ¬ (32 * r + lane < 1) by omega, show ¬ (r = 0 ∧ lane = 0) by omega, hz_mu]
        have hstep1 : warpSumRU M (fun lane => if lane = 0 then float64One else float64Zero) 0 = float64One := by
          simp [warpSumRU, warpStep, add_ru_00 M, add_ru_10 M]
        have hw : ∀ r, warpSumRU M (fun lane => if r = 0 ∧ lane = 0 then float64One else float64Zero) 0 = if r = 0 then float64One else float64Zero := fun r => by
          by_cases hr : r = 0 <;> simp [hr, hstep1, warpSumRU_zero M _ (fun _ => rfl)]
        simp only [hws, hw]; simp [List.range_succ, add_ru_01 M, add_ru_10 M]
      rw [hpr, add_ru_01 M]
    have hsc : absSumsCol M true pc.S.hi (some pc.S.lo) 1 1 (some fun _ => M.div_rn float64One (pc.w 0)) none float64Zero 0 = float64One := by
      have hpc : absPartCol M true idPair.hi (some idPair.lo) 1 1 (some fun _ => float64One) none 0 0 = float64One := by
        have hfu : M.fma_ru float64One float64One float64Zero = float64One := by rw [M.fma_ru_eq]; simpa [ieeeFma, float64One, float64Zero] using roundRU_exact M h1
        simp only [absPartCol, absSkip, if_false, show min 64 (1 - 0 * 64) = 1 by decide, List.range_one, List.foldl_cons, List.foldl_nil,
          Nat.add_zero, absEntry, absStored, show (0 : ℕ) < 1 by norm_num, and_self, ite_true, one_ne_zero, and_false, idPair, idBall,
          abs_one_f64, abs_zero_f64, add_ru_10 M, weightOr1, hfu]
      simp [pc, hdiv1, absSumsCol, ceilDiv, hpc, add_ru_01 M]
    have hsf_b : ∃ v hv, sumFactor = .finite v hv ∧ 0 ≤ v ∧ v ≤ 2 := ⟨_, isFloat64_sf, dif_pos isFloat64_sf, by positivity, by norm_num⟩
    have hcr_b : ∃ v hv, crBlock0 = .finite v hv ∧ 0 ≤ v ∧ v ≤ (2 : ℝ) ^ (-88 : ℤ) := ⟨_, hcr, dif_pos hcr, by positivity, by norm_num⟩
    have h1_b : ∃ v hv, float64One = .finite v hv ∧ 0 ≤ v ∧ v ≤ 1 := ⟨1, h1, rfl, zero_le_one, le_rfl⟩
    have h1cr := mul_rn_le M h1_b hcr_b (by simpa using RoundingBallsAux.isFloat64_zpow (-88) (by norm_num) (by norm_num))
    have h11cr := mul_rn_le M h1_b h1cr (by simpa using RoundingBallsAux.isFloat64_zpow (-88) (by norm_num) (by norm_num))
    obtain ⟨va, hva, hae, hva0, hval⟩ := mul_rn_le M h11cr hsf_b (by rw [show (1 : ℝ) * (1 * (2 : ℝ) ^ (-88 : ℤ)) * 2 = (2 : ℝ) ^ (-87 : ℤ) by norm_num]; exact RoundingBallsAux.isFloat64_zpow (-87) (by norm_num) (by norm_num))
    have haa : ∃ v hv, M.add_rn (.finite va hva) (.finite va hva) = .finite v hv ∧ 0 ≤ v ∧ v ≤ (2 : ℝ) ^ (-86 : ℤ) := by
      rw [M.add_rn_eq]; exact rn_bd M h0 (RoundingBallsAux.isFloat64_zpow (-86) (by norm_num) (by norm_num)) (by positivity) (by norm_num at hval ⊢; linarith)
    obtain ⟨v, hv, hve, hv0, hvl⟩ := mul_rn_le M haa hsf_b (by rw [show (2 : ℝ) ^ (-86 : ℤ) * 2 = (2 : ℝ) ^ (-85 : ℤ) by norm_num]; exact RoundingBallsAux.isFloat64_zpow (-85) (by norm_num) (by norm_num))
    exact ⟨v, hv, by unfold schurLossPiece; dsimp only; rw [hsr, hsc, show pc.w 0 = float64One from rfl, hae, hve], hv0, by norm_num at hvl ⊢; linarith⟩
  obtain ⟨vl, hvl, hle_q, hvl0, hvl_le⟩ := hloss_b
  have hsf_b : ∃ v hv, sumFactor = .finite v hv ∧ 0 ≤ v ∧ v ≤ 2 := ⟨_, isFloat64_sf, dif_pos isFloat64_sf, by positivity, by norm_num⟩
  obtain ⟨vf, hvf, hfe, _, _⟩ := mul_rn_le M (a := .finite vl hvl) (b := sumFactor) ⟨vl, hvl, rfl, hvl0, hvl_le⟩
    hsf_b (by rw [show (2 : ℝ) ^ (-80 : ℤ) * 2 = (2 : ℝ) ^ (-79 : ℤ) by norm_num]; exact RoundingBallsAux.isFloat64_zpow (-79) (by norm_num) (by norm_num))
  let lp := fClampMin pow2Neg600 (.finite vf hvf)
  let out := diagAddMat M Lb (fun i => i < 1) (fun _ => lp) minusOne ⟨fun _ _ _ => float64One, fun _ _ _ => float64Zero⟩
  have hrl : RealLeafRun M Lb 1 :=
    ⟨[pc], out.hi, out.lo, fun _ _ _ => float64One, fun _ _ _ => float64Zero, fun _ => lp,
     fun _ _ => [(float64One, float64Zero)], by decide, fun _ _ _ _ => by decide,
     (fun q hq p1 s1 _ => by simp at hq; subst hq; simp only [pc, List.range_one]; split_ifs <;> simp [List.Nodup]; exact le_trans (List.length_filter_le _ _) le_rfl),
     (fun _ _ _ _ => by
       have hs10 : M.sub_rn float64One float64Zero = float64One := by rw [M.sub_rn_eq]; simpa [ieeeAdd, Float64Val.neg, float64One, float64Zero] using roundRN_exact M h1
       have hs11 : M.sub_rn float64One float64One = float64Zero := by rw [M.sub_rn_eq]; simpa [ieeeAdd, Float64Val.neg, float64One, float64Zero] using roundRN_exact M h0
       have hs00 : M.sub_rn float64Zero float64Zero = float64Zero := by rw [M.sub_rn_eq]; simpa [ieeeAdd, Float64Val.neg, float64Zero] using roundRN_exact M h0
       have ha10 : M.add_rn float64One float64Zero = float64One := by rw [M.add_rn_eq]; simpa [ieeeAdd, float64One, float64Zero] using roundRN_exact M h1
       simp [pairSum, sumExact, add_zero_l M float64One trivial, add_zero_l M float64Zero trivial, ha10, hs10, hs11, hs00]),
     (fun i hi j hj => by
       obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
       have hm11 : M.mul_rn float64One float64One = float64One := mul_one_l M float64One trivial
       have hf0 : M.fma_rn float64One float64One float64One.neg = float64Zero := by rw [M.fma_rn_eq]; simpa [ieeeFma, float64One, Float64Val.neg, float64Zero] using roundRN_exact M h0
       have hf1 : M.fma_rn float64Zero float64One float64Zero = float64Zero := by rw [M.fma_rn_eq]; simpa [ieeeFma, float64Zero, float64One] using roundRN_exact M h0
       have hf2 : M.fma_rn float64One float64Zero float64Zero = float64Zero := by rw [M.fma_rn_eq]; simpa [ieeeFma, float64Zero, float64One] using roundRN_exact M h0
       have hpp : pairProd M (f64 (1 : ℝ)) (.finite 0 h0) (.finite 1 h1) (.finite 0 h0) = (.finite 1 h1, .finite 0 h0) := by
         change pairProd M (f64 (1 : ℝ)) float64Zero float64One float64Zero = (float64One, float64Zero)
         simp [pairProd, f64_eq h1, ← show float64One = .finite 1 h1 from rfl, hm11, hf0, hf1, hf2]
       have hl : (List.finRange 2).flatMap (fun p => (List.finRange 2).filterMap fun p2 =>
           if pc.pa p 0 = (0 : ℤ) ∧ pc.pa p2 0 = (0 : ℤ) then
             let ws := rePart p.val p2.val (pc.sign 0) (pc.sign 0)
             let sh := pc.S.hi 0 0 ws.1
             if fEq sh float64Zero then none else some (pairProd M (f64 (ws.2 : ℝ)) float64Zero sh (pc.S.lo 0 0 ws.1))
           else none) = [(float64One, float64Zero)] := by
         rw [show List.finRange 2 = [0, 1] by decide]
         simp [pc, rePart, idPair, idBall, fEq, float64One, float64Zero, hpp]
       simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, show pc.nR = 1 from rfl, List.range_one, Nat.cast_zero]
       rw [hl]),
     (fun q hq r hr => by
       have hqp : q = pc := by simpa using hq
       subst hqp
       have hr0 : r = 0 := Nat.lt_one_iff.mp hr
       subst hr0
       rw [hle_q]
       exact ⟨trivial, hvl0⟩),
     (fun i hi => by
       obtain rfl : i = 0 := by omega
       have htm : (List.finRange 2).flatMap (fun p => (List.range pc.nR).filterMap fun r =>
           if pc.pa p r = (0 : ℤ) then some (schurLossPiece M pc r) else none) = [schurLossPiece M pc 0] := by
         rw [show List.finRange 2 = [0, 1] by decide]; simp [pc]
       refine ⟨by rw [List.flatMap_singleton, Nat.cast_zero, htm]; simp,
         [schurLossPiece M pc 0], by rw [List.flatMap_singleton, Nat.cast_zero, htm],
         by simp only [List.foldl_cons, List.foldl_nil, lp, hle_q, add_zero_l M (.finite vl hvl) trivial, hfe], ?_⟩
       change (fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ))) (.finite vf hvf)).IsFin
       rw [f64_eq hm600]; simp [fClampMin, fMax]; split_ifs <;> trivial),
     ⟨rfl, rfl⟩⟩
  have hcp : CongruencePairRun M Lb false 0 :=
    ⟨idPair, 1, [cb], idBall, idBall, idPair.hi, idPair.lo, by simp [cb], Nat.zero_le _,
     (fun i hi j hj => by
       obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨Nat.lt_one_iff.mp hi, Nat.lt_one_iff.mp hj⟩
       simp [PairMat.herm, PairMat.entry, idPair, idBall, entryValue, float64One, float64Zero, Float64Val.val, Complex.ext_iff]),
     (fun i hi j hj => by
       have hi1 : i < 1 := hi
       obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨Nat.lt_one_iff.mp hi1, Nat.lt_one_iff.mp hj⟩
       exact ⟨trivial, trivial, fun h => by simp at h, trivial, le_rfl,
         by simp [cb, blockMapAt, BallMat.toPairMat, PairMat.herm, PairMat.entry, idPair, idBall, entryValue, float64One, float64Zero, Float64Val.val]⟩),
     (fun i hi j hj => by
       have hi1 : i < 1 := hi
       obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨Nat.lt_one_iff.mp hi1, by omega⟩
       exact ⟨trivial, trivial, fun h => by simp at h, trivial, le_rfl,
         by simp [cb, blockMapAt, BallMat.toPairMat, idBall, entryValue, float64One, float64Zero, Float64Val.val]⟩),
     by simp only [cb, List.all_cons, List.all_nil, Option.isNone_none, Bool.and_self, ↓reduceIte]
        intro i hi j hj ri hri rj hrj _ _ c hc
        have hi1 : i < 1 := hi; have hj1 : j < 1 := hj
        obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ ri = 0 ∧ rj = 0 := by omega
        simp [zeroDiagImag, idPair, idBall]⟩
  exact ⟨⟨hrl⟩, ⟨hcp⟩⟩

end
end Rnd2bDefs
end NSOrbit
