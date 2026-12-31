import NSOrbit.Statements.Rnd2bDefsB
import NSOrbit.Statements.Rnd2bA

open scoped BigOperators Classical
open NSOrbit.Rnd2bDefs
open NSOrbit.Rnd2aDefs (f64 lit fLt fLe fEq pow2i extendAdd sumFactor
  Row ToIntegersNoReport ModuliPlan moduliPlan toIntegers rowNorm Words nParts
  ProductRequire)

namespace NSOrbit

namespace Rnd2bB

noncomputable def elimYBatchForm (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (N : ℕ)
    (v : ℕ → ℂ) : List (ElimYMode M Lb cx N) → (ℕ → ℕ → ℂ) → ℝ
  | [], _ => 0
  | md :: mds, y =>
      formVal md.m md.HEx (y 0) +
        2 * (∑ a ∈ Finset.range md.m, ∑ b ∈ Finset.range md.cols.length,
          starRingEnd ℂ (y 0 a) * md.GEx a b * v (md.cols.getD b 0)).re +
        elimYBatchForm M Lb cx N v mds (fun k => y (k + 1))

noncomputable def elimYBatchesForm (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (N : ℕ)
    (v : ℕ → ℂ) : List (List (ElimYMode M Lb cx N)) → (ℕ → ℕ → ℕ → ℂ) → ℝ
  | [], _ => 0
  | bs :: bss, y =>
      elimYBatchForm M Lb cx N v bs (y 0) +
        elimYBatchesForm M Lb cx N v bss (fun k => y (k + 1))

noncomputable def realLeafVec (n : ℕ) (pc : RealLeafPiece) (u : ℕ → ℝ) (r : ℕ) : ℂ :=
  let getU (p : Fin 2) : ℝ :=
    let k := pc.pa p r
    if 0 ≤ k ∧ k < n then u k.toNat else 0
  ⟨getU 0, (pc.sign r : ℝ) * getU 1⟩

def fmaRealNoOverflow (M : ArithModel) (a b : ℕ → Float64Val) (K pieces pieceLen : ℕ) : Prop :=
  (∀ k < K, (a k).IsFin ∧ (b k).IsFin) ∧
  (∀ p < pieces, ∀ len ≤ min pieceLen (K - p * pieceLen),
    (fmaRealPiece M a b (p * pieceLen) (p * pieceLen + len)).IsFin) ∧
  (∀ q < pieces, (fmaRealEntry M a b K (q + 1) pieceLen).IsFin)

def fmaComplexNoOverflow (M : ArithModel) (a b : ℕ → Float64Val × Float64Val)
    (K pieces pieceLen : ℕ) : Prop :=
  (∀ k < K, (a k).1.IsFin ∧ (a k).2.IsFin ∧ (b k).1.IsFin ∧ (b k).2.IsFin) ∧
  (∀ p < pieces, ∀ len ≤ min pieceLen (K - p * pieceLen),
    let q := fmaComplexPiece M a b (p * pieceLen) (p * pieceLen + len)
    let x := a (p * pieceLen + len)
    let y := b (p * pieceLen + len)
    q.1.IsFin ∧ q.2.IsFin ∧
      (len < min pieceLen (K - p * pieceLen) →
        (M.fma_rn x.1 y.1 q.1).IsFin ∧ (M.fma_rn x.1 y.2 q.2).IsFin)) ∧
  (∀ q < pieces,
    let e := fmaComplexEntry M a b K (q + 1) pieceLen
    e.1.IsFin ∧ e.2.IsFin)

def applyWordOp (w : ℕ) : WordWriteOp → ℕ
  | .atomicOr bit => w ||| 2 ^ bit
  | .rmwRP390 true => w
  | .rmwRP390 false => w ||| 16
  | .resetZero => 0

def runWord (target : FaultWord) (w0 : ℕ) (evs : List FaultEvent) : ℕ :=
  evs.foldl (fun w ev => if ev.word = target then applyWordOp w ev.op else w) w0

def ElimWriteDiscipline (ev : FaultEvent) : Prop :=
  (match ev.op with | .rmwRP390 clamped => ev.word = .shared ∧ ev.stream = .cur ∧ clamped = true | _ => True) ∧
  (ev.word = .torch → ev.stream = .cur)

noncomputable def largeFrontTop (M : ArithModel) (H : LargeFrontHyp) (j : ℕ) : ℤ :=
  let cands := (List.range H.T).filterMap fun t =>
    if H.hasForm t j ∧ 0 < (H.rowmax t j).val then
      some (provisionalTop M (H.expo t j) (H.rowmax t j))
    else none
  match cands with
  | [] => 0
  | x :: xs => xs.foldl max x

noncomputable def largeFrontDiagTerms (M : ArithModel) (H : LargeFrontHyp)
    (diag : ℕ → ℕ → Float64Val) (topJ : ℤ) (j : ℕ) : List Float64Val :=
  (List.range H.T).filterMap fun t =>
    if H.hasForm t j then
      some (M.mul_rn (M.sub_rn (diag t j) (H.sur t j)) (exactPow2 (2 * (H.expo t j - topJ))))
    else none

end Rnd2bB

def RND_144 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (N nX nCols : ℕ)
    (run : ElimYRun M Lb cx N nX nCols),
    OutsideFactsV5 M Lb →
    N + 256 < 2 ^ 32 →
    isHermitianMat N run.F0Ex →
    (∀ i < N, (run.hi2 i i 0).IsFin ∧ (run.lo2 i i 0).IsFin) →
    (∀ i < nX, (run.hiOut i i 0).IsFin ∧ (run.loOut i i 0).IsFin) →
    (∀ batch ∈ run.batches, ∀ md ∈ batch, isPosDefMat md.m md.HEx) ∧
    (∀ z : ℕ → ℂ, ∃ u : ℕ → ℂ, ∀ y : ℕ → ℕ → ℕ → ℂ,
      let v : ℕ → ℂ := fun i => if i < nX then z i else u (i - nX)
      formVal nX (PairMat.herm cx ⟨run.hiOut, run.loOut⟩) z ≤
        formVal N run.F0Ex v + Rnd2bB.elimYBatchesForm M Lb cx N v run.batches y)

def RND_145 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (nU nZ : ℕ)
    (run : FreqBlockRun M Lb cx nU nZ),
    OutsideFactsV5 M Lb →
    (cx = true → DiagImagZero run.BxPair nZ) →
    (∀ plan : ModuliPlan, moduliPlan 144 cx = some plan →
      let left := fun i => toIntegers M Lb (run.Yrow i) 72 none false cx
      let right := fun i => if cx then toIntegers M Lb (run.Yrow i) 72 none false false else left i
      let glb := (gramLowerBound M Lb run.sites cx nZ 72 2 plan run.Yrow (some run.BxPair)).1
      plan.Tests ∧ plan.KindsOK ∧ plan.cplx = cx ∧
      (∀ i < nZ, ∀ j ≤ i,
        ProductRequire plan (left i) (right j) float64One ∧
        ∀ c < nParts cx,
          let Nc := Rnd2bA.dotIntPart nU (Rnd2bA.rowIntEntry cx cx (left i).n)
                      (Rnd2bA.rowIntEntry cx false (right j).n) (decide (c = 1))
          |(Nc : ℝ)| * (2 : ℝ) ^ (-(left i).rowExp) ≤ (2 : ℝ) ^ (900 : ℤ) ∧
            |(Nc : ℝ)| * (2 : ℝ) ^ (-((left i).rowExp + (right j).rowExp)) ≤ (2 : ℝ) ^ (900 : ℤ) ∧
            (run.BxPair.entry i j c).1.IsFin ∧ (run.BxPair.entry i j c).2.IsFin ∧
            |(run.BxPair.entry i j c).1.val| ≤ (2 : ℝ) ^ (1000 : ℤ) ∧
            |(run.BxPair.entry i j c).2.val| ≤ (2 : ℝ) ^ (1000 : ℤ) ∧
            |(run.BxPair.entry i j c).2.val| ≤ |(run.BxPair.entry i j c).1.val|) ∧
      (∀ i < nZ, (glb.hi i i 0).IsFin ∧ (glb.lo i i 0).IsFin)) →
    (∀ i < nZ, (run.hiOut i i 0).IsFin ∧ (run.loOut i i 0).IsFin) →
    let DEx : ℕ → ℕ → ℂ := fun a b =>
      (run.om a * run.om a : ℝ) * run.C2Ex a b - run.D0Ex a b -
        (run.om a : ℂ) * run.CuEx a b - (run.om b : ℂ) * starRingEnd ℂ (run.CuEx b a)
    let BEx : ℕ → ℕ → ℂ := fun a j => run.UtEx j a + (run.om a : ℂ) * run.CxtEx j a
    ∀ z : ℕ → ℂ, ∃ u : ℕ → ℂ,
      formVal nZ (PairMat.herm cx ⟨run.hiOut, run.loOut⟩) z ≤
        formVal nZ run.Bx0Ex z +
          2 * (∑ a ∈ Finset.range nU, ∑ j ∈ Finset.range nZ,
            starRingEnd ℂ (u a) * BEx a j * z j).re -
          formVal nU DEx u

def RND_146 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (nX nU kx nCols : ℕ)
    (run : FreqUncoupledRun M Lb cx nX nU kx nCols),
    OutsideFactsV5 M Lb →
    isHermitianMat nU run.DEx →
    isHermitianMat nX run.BxEx →
    kx ≤ 2 ^ 21 →
    nX + 256 < 2 ^ 32 →
    (¬ fLt run.eps2 (lit M (1 / 10 ^ 17)) →
      let weights := some (nX - nCols,
        fun i => columnWeights M (fun j => run.S1.hi j j 0) (nX - nCols) nX i)
      let fb := formBelowBall M Lb cx nX 2 run.S1 weights
      ∀ i < nX, (fb.1.hi i i 0).IsFin ∧ (fb.1.lo i i 0).IsFin) →
    let eps := (factorEps M Lb run.siteR run.siteC cx nU run.E).val
    let ZEx := matMulVal nU nU run.L run.BuEx
    let S1True : ℕ → ℕ → ℂ := fun i j =>
      run.BxEx i j + ((1 - eps : ℝ) : ℂ) * matMulVal nX nU (matAdjVal ZEx) ZEx i j
    let S1xx : ℕ → ℕ → ℂ := fun i j => if i < kx ∧ j < kx then S1True i j else 0
    isPosDefMat kx S1xx ∧
    ∃ G : ℕ → ℕ → ℂ,
      isHermitianMat (nX - kx) G ∧
      (fLt run.eps2 (lit M (1 / 10 ^ 17)) → run.S.Contains cx (nX - kx) G) ∧
      (¬ fLt run.eps2 (lit M (1 / 10 ^ 17)) →
        ∀ i < nX - kx, ∀ j < nX - kx, G i j = PairMat.herm cx ⟨run.hiOut, run.loOut⟩ i j) ∧
      (∀ z : ℕ → ℂ, ∃ u : ℕ → ℂ,
        formVal (nX - kx) G (fun i => z (kx + i)) ≤
          formVal nX run.BxEx z +
            2 * (∑ a ∈ Finset.range nU, ∑ j ∈ Finset.range nX,
              starRingEnd ℂ (u a) * run.BuEx a j * z j).re -
            formVal nU run.DEx u)

def RND_147 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (n : ℕ) (run : RealLeafRun M Lb n),
    OutsideFactsV5 M Lb →
    (∀ pc ∈ run.pieces, pc.nR + 256 < 2 ^ 32 ∧
      ∀ r < pc.nR, ∀ c < pc.nR, ∀ p < 2, (pc.S.hi r c p).IsFin ∧ (pc.S.lo r c p).IsFin) →
    (∀ i < n, ∀ j < n,
      (run.H0Pre i j 0).IsFin ∧ (run.H1Pre i j 0).IsFin ∧
        (run.H0 i j 0).IsFin ∧ (run.H1 i j 0).IsFin) →
    ∀ u : ℕ → ℝ,
      formVal n (PairMat.herm false ⟨run.H0, run.H1⟩) (fun i => (u i : ℂ)) ≤
        (run.pieces.map fun pc =>
          formVal pc.nR (pc.S.herm true) (Rnd2bB.realLeafVec n pc u)).sum

def RND_148 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (nCols : ℕ)
    (run : CongruencePairRun M Lb cx nCols),
    OutsideFactsV5 M Lb →
    let totR := (run.blocks.map (·.cols)).sum
    totR + 256 < 2 ^ 32 →
    (¬ run.blocks.all (fun b => b.ball.isNone) →
      (∀ i < totR, (run.hOut i i 0).IsFin ∧ (run.lOut i i 0).IsFin) ∧
      (∀ i < totR, ∀ j ≤ i,
        ‖entryValue cx (run.Z.toPairMat.entry i j) -
          (∑ r1 ∈ Finset.range run.S_rows, ∑ r2 ∈ Finset.range run.S_rows,
            (blockMapAt run.blocks r1 i : ℂ) * run.S.herm cx r1 r2 *
              (blockMapAt run.blocks r2 j : ℂ))‖ ≤ (run.Z.rad i j 0).val)) →
    ∀ y : ℕ → ℂ,
      formVal totR (PairMat.herm cx ⟨run.hOut, run.lOut⟩) y ≤
        formVal run.S_rows (run.S.herm cx)
          (fun r => ∑ c ∈ Finset.range totR, (blockMapAt run.blocks r c : ℂ) * y c)

def RND_150 : Prop :=
  (∀ (M : ArithModel) (batch rows cols K : ℕ) (a b : ℕ → Float64Val),
    0 < batch → 0 < rows → 0 < cols → (K : ℝ) * u < 1 / 4 →
    let sp := splitOfInner batch rows cols K false
    Rnd2bB.fmaRealNoOverflow M a b K sp.2.1 sp.2.2 →
    |(fmaRealEntry M a b K sp.2.1 sp.2.2).val -
        (∑ k ∈ Finset.range K, (a k).val * (b k).val)| ≤
      ((K : ℝ) * u / (1 - (K : ℝ) * u)) *
          (∑ k ∈ Finset.range K, |(a k).val * (b k).val|) +
        2 * (K : ℝ) * etaMin) ∧
  (∀ (M : ArithModel) (batch rows cols K : ℕ) (a b : ℕ → Float64Val × Float64Val),
    0 < batch → 0 < rows → 0 < cols → 2 * (K : ℝ) * u < 1 / 4 →
    let sp := splitOfInner batch rows cols K true
    Rnd2bB.fmaComplexNoOverflow M a b K sp.2.1 sp.2.2 →
    let z := fmaComplexEntry M a b K sp.2.1 sp.2.2
    let errC := 2 * (K : ℝ) * u / (1 - 2 * (K : ℝ) * u)
    |z.1.val -
        (∑ k ∈ Finset.range K, ((a k).1.val * (b k).1.val - (a k).2.val * (b k).2.val))| ≤
      errC * (∑ k ∈ Finset.range K, (|(a k).1.val| * |(b k).1.val| + |(a k).2.val| * |(b k).2.val|)) +
        4 * (K : ℝ) * etaMin ∧
    |z.2.val -
        (∑ k ∈ Finset.range K, ((a k).1.val * (b k).2.val + (a k).2.val * (b k).1.val))| ≤
      errC * (∑ k ∈ Finset.range K, (|(a k).1.val| * |(b k).2.val| + |(a k).2.val| * |(b k).1.val|)) +
        4 * (K : ℝ) * etaMin)

def RND_151 : Prop :=
  (∀ r : FrontCountRec,
    let s : ℕ → ℝ := fun c => if c ∈ r.negList then -1 else 1
    ((Finset.range r.k).filter fun c => s c = -1).card = r.nNeg ∧ r.nNeg ≤ r.k) ∧
  (∀ (fronts : List FrontCountRec) (nNegTotal : ℕ),
    TreeCountOK fronts nNegTotal →
    fronts.length < 2 ^ 40 ∧
    (fronts.map (·.idx)).Nodup ∧
    (fronts.map fun r => ((Finset.range r.k).filter fun c => c ∈ r.negList).card).sum = nNegTotal ∧
    (∀ r ∈ fronts, 0 < r.k → r.sur.IsFin ∧ r.shift.IsFin ∧ r.sur.val < r.shift.val)) ∧
  (∀ (realRoots blockRoots : List (ℕ × ℕ)) (tC freeC tR freeR negTotal bTotal : ℕ),
    FinalCountOK realRoots blockRoots tC freeC tR freeR negTotal bTotal →
    (negTotal = bTotal ↔
      (realRoots.map (·.1)).sum + 2 * (blockRoots.map (·.1)).sum + 2 * tC + tR =
        (realRoots.map (·.2)).sum + 2 * (blockRoots.map (·.2)).sum + 2 * freeC + freeR))

def RND_160 : Prop :=
  ∀ (evs : List FaultEvent),
    (∀ ev ∈ evs, Rnd2bB.ElimWriteDiscipline ev) →
    (∀ ev ∈ evs, (match ev.op with | .rmwRP390 _ => ev.word = .shared ∧ ev.stream = .cur | _ => True)) ∧
    (∀ ev ∈ evs, ev.word = .shared → ev.op ≠ .resetZero →
      (match ev.op with | .rmwRP390 _ => True | .atomicOr _ => True | .resetZero => False)) ∧
    (∀ ev ∈ evs, ev.word = .torch → ev.stream = .cur) ∧
    (∀ w : ℕ, Rnd2bB.applyWordOp w (.rmwRP390 true) = w) ∧
    (∀ (target : FaultWord) (w0 : ℕ) (b : ℕ),
      (∀ ev ∈ evs, ev.word = target → ev.op ≠ .resetZero) →
      w0.testBit b = true → (Rnd2bB.runWord target w0 evs).testBit b = true) ∧
    (∀ (w0 : ℕ) (tmpEvs : List FaultEvent),
      (∀ ev ∈ tmpEvs, ev.word ≠ .shared) →
      Rnd2bB.runWord .shared w0 tmpEvs = w0)

def RND_163 : Prop :=
  ∀ (M : ArithModel) (k marginPivot : ℤ) (i j : ℕ)
    (expoI expoJ topI topJ eI eJ : ℤ) (rowmaxI rowmaxJ vI vJ : Float64Val)
    (colI colJ : Bool) (e2I e2J : ℤ),
    1 ≤ marginPivot →
    rowmaxI.IsFin → (2 : ℝ) ^ (-92 : ℤ) ≤ rowmaxI.val →
    (M.mul_rn rowmaxI (f64 (1 + (2 : ℝ) ^ (-9 : ℤ)))).IsFin →
    rowmaxJ.IsFin → (2 : ℝ) ^ (-92 : ℤ) ≤ rowmaxJ.val →
    (M.mul_rn rowmaxJ (f64 (1 + (2 : ℝ) ^ (-9 : ℤ)))).IsFin →
    provisionalTop M expoI rowmaxI ≤ topI →
    provisionalTop M expoJ rowmaxJ ≤ topJ →
    0 ≤ e2I → 0 ≤ e2J →
    eI = (if (i : ℤ) < k then
            topI + (if colI then max (pow2Exponent vI) 0 else pow2Exponent vI) + marginPivot
          else topI + e2I) →
    eJ = (if (j : ℤ) < k then
            topJ + (if colJ then max (pow2Exponent vJ) 0 else pow2Exponent vJ) + marginPivot
          else topJ + e2J) →
    let dI := expoI - eI
    let dJ := expoJ - eJ
    dI ≤ 193 ∧ dJ ≤ 193 ∧ unpackExp dI dJ ≤ 294 ∧ unpackExp dI dJ < 600

def RND_164 : Prop :=
  ∀ (dI dJ : ℤ), IsBadEntry dI dJ → IsBadEntry dI dI ∨ IsBadEntry dJ dJ

def RND_165 : Prop :=
  (∀ (expoForm eFirst e2 : ℤ),
    0 ≤ e2 →
    let dFirst := expoForm - eFirst
    let dFinal := expoForm - (eFirst + e2)
    (dFirst < -304 ∨ dFinal < -304) →
    dFinal < -304 ∧
    IsBadEntry dFinal dFinal ∧
    ¬ UnpackScaleOK (unpackExp dFinal dFinal) ∧
    (∀ (evs : List FaultEvent),
      (∀ ev ∈ evs, ev.word = .shared → match ev.op with | .atomicOr _ => True | _ => False) →
      (Rnd2bB.runWord .shared (Rnd2bB.applyWordOp 0 (.atomicOr 2)) evs).testBit 2 = true)) ∧
  (∀ (k i j : ℕ) (dI dJ : ℤ),
    IsBadEntry dI dJ →
    (k ≤ i → -304 ≤ dI) →
    (k ≤ j → -304 ≤ dJ) →
    (i < k ∧ dI < -304) ∨ (j < k ∧ dJ < -304))

def RND_166 : Prop :=
  ∀ (M : ArithModel) (H : LargeFrontHyp) (diag : ℕ → ℕ → Float64Val)
    (diagSum : ℕ → Float64Val) (col : ℕ → Bool) (e : ℕ → ℤ),
    (∀ t < H.T, ∀ j < H.k, H.hasForm t j →
      (diag t j).IsFin ∧ |(diag t j).val| ≤ (H.rowmax t j).val) →
    (∀ t < H.T, ∀ j < H.k, H.hasForm t j →
      0 < (H.rowmax t j).val → (2 : ℝ) ^ (-92 : ℤ) ≤ (H.rowmax t j).val) →
    (∀ j < H.k,
      let terms := Rnd2bB.largeFrontDiagTerms M H diag (Rnd2bB.largeFrontTop M H j) j
      (terms = [] ∧ diagSum j = float64Zero) ∨
      (∃ tr : OutsideFactsV2.SumTree, tr.leafVals.Perm terms ∧ diagSum j = tr.evalRN M)) →
    (∀ j < H.k,
      let x := pow2Exponent (M.mul_rn (M.sqrt_rn (diagSum j).abs) (f64 (1 + (2 : ℝ) ^ (-9 : ℤ))))
      e j = Rnd2bB.largeFrontTop M H j + (if col j then max x 0 else x) + (H.marginPivot : ℤ)) →
    let w := if H.cx then 4096 else 8192
    (∀ j, w ≤ j → j < H.k → ∀ t < H.T, H.hasForm t j → 0 < (H.rowmax t j).val →
      -304 ≤ H.expo t j - e j) ∧
    (H.k ≤ H.n →
      (∀ j < min H.k w, ∀ t < H.T, H.hasForm t j → 0 < (H.rowmax t j).val →
        -304 ≤ H.expo t j - e j) →
      (∀ j, H.k ≤ j → j < H.n → ∀ t < H.T, H.hasForm t j → 0 < (H.rowmax t j).val →
        -304 ≤ H.expo t j - e j) →
      ∀ t < H.T, ∀ i < H.n, ∀ j < H.n,
        H.hasForm t i → H.hasForm t j →
        0 < (H.rowmax t i).val → 0 < (H.rowmax t j).val →
        ¬ IsBadEntry (H.expo t i - e i) (H.expo t j - e j))

def RND_168 : Prop :=
  ∀ (evs : List FaultEvent),
    (∀ ev ∈ evs, RepairedRP390 ev) →
    (∀ ev ∈ evs, ev.op ≠ .resetZero) →
    (∀ ev ∈ evs, ev.word = .torch → ev.stream = .cur) →
    (∀ (target : FaultWord) (w0 : ℕ) (pre post : List FaultEvent) (ev : FaultEvent) (bit : ℕ),
      evs = pre ++ ev :: post → ev.word = target → ev.op = .atomicOr bit →
      (Rnd2bB.runWord target w0 evs).testBit bit = true) ∧
    (Rnd2bB.runWord .shared 0 evs = 0 → Rnd2bB.runWord .torch 0 evs = 0 →
      ∀ ev ∈ evs, ∀ bit : ℕ, ev.op ≠ .atomicOr bit) ∧
    (∀ (dI dJ : ℤ),
      Rnd2bB.runWord .shared 0 evs = 0 →
      (IsBadEntry dI dJ → ∃ ev ∈ evs, ev.word = .shared ∧ ev.op = .atomicOr 2) →
      dI + dJ - (gridBits : ℤ) ≤ 600 →
      UnpackScaleOK (unpackExp dI dJ))

example : Rnd2bB.runWord .shared 0 [⟨.s3, .shared, .atomicOr 2, 0⟩, ⟨.cur, .torch, .rmwRP390 true, 0⟩] = 4 := by
  decide

example (M : ArithModel) : Rnd2bB.largeFrontTop M
    ⟨false, 2, 1, 0, 1, 8192, fun _ _ => 0, fun _ _ => float64Zero, fun _ _ => float64Zero,
     fun _ _ => False, by norm_num, fun _ h => by omega, fun _ h => by omega,
     ⟨by norm_num, by norm_num⟩, by norm_num, fun _ _ _ _ h => by omega⟩ 0 = 0 := by
  rfl

end NSOrbit
