import NSOrbit.Statements.Rnd2aDefsA

open scoped BigOperators Classical
namespace NSOrbit.Rnd2aDefs

structure PairMat where
  hi : Words
  lo : Words

def PairMat.entry (A : PairMat) (i j : ℕ) : PairEntry := fun c => (A.hi i j c, A.lo i j c)

noncomputable def entryValue (cx : Bool) (p : PairEntry) : ℂ :=
  ⟨(p 0).1.val + (p 0).2.val, if cx then (p 1).1.val + (p 1).2.val else 0⟩

noncomputable def PairMat.herm (cx : Bool) (A : PairMat) (i j : ℕ) : ℂ :=
  if j ≤ i then entryValue cx (A.entry i j) else (starRingEnd ℂ) (entryValue cx (A.entry j i))

noncomputable def PairMat.absWords (cx : Bool) (A : PairMat) (i j : ℕ) : ℝ :=
  |(A.hi i j 0).val| + |(A.lo i j 0).val| + (if cx then |(A.hi i j 1).val| + |(A.lo i j 1).val| else 0)

noncomputable def pow2Exponent : Float64Val → ℤ
  | .finite v _ => if (2 : ℝ) ^ (-150 : ℤ) < v then Int.log 2 v + 1 else 0
  | _ => 0

noncomputable def exactPow2 (e : ℤ) : Float64Val :=
  if 1023 < e then .posInf else if -1074 ≤ e then f64 ((2 : ℝ) ^ e) else float64Zero

noncomputable def cardSum (Lb : ArithLibsV5) (site n : ℕ) (x : ℕ → Float64Val) : Float64Val :=
  if h : 0 < n then Lb.reduceSumCard site h (fun i : Fin n => x i) else float64Zero

noncomputable def scaleMat (M : ArithModel) (stored : ℕ → ℕ → Prop) (E : ℕ → ℕ → ℤ) (A : PairMat) : PairMat :=
  ⟨fun i j c => if stored i j then scalePow2 M (E i j) (A.hi i j c) else A.hi i j c,
   fun i j c => if stored i j then scalePow2 M (E i j) (A.lo i j c) else A.lo i j c⟩

def ScaleMatNoReport (M : ArithModel) (cx : Bool) (stored : ℕ → ℕ → Prop) (E : ℕ → ℕ → ℤ) (A : PairMat) : Prop :=
  ∀ i j, stored i j → ∀ c < nParts cx, ScaleNoReport M false true (E i j) (A.hi i j c) ∧ ScaleNoReport M false false (E i j) (A.lo i j c)

noncomputable def diagAddMat (M : ArithModel) (Lb : ArithLibsV5) (on : ℕ → Prop) (v : ℕ → Float64Val) (sgn : Float64Val) (A : PairMat) : PairMat :=
  ⟨fun i j c => if i = j ∧ c = 0 ∧ on i then (diagAdd M Lb (A.hi i j c, A.lo i j c) (v i) sgn).1 else A.hi i j c,
   fun i j c => if i = j ∧ c = 0 ∧ on i then (diagAdd M Lb (A.hi i j c, A.lo i j c) (v i) sgn).2 else A.lo i j c⟩

noncomputable def minusOne : Float64Val := float64One.neg

def middleOf (block c0 c1 : ℕ) : ℕ := c0 + (ceilDiv (c1 - c0) block + 1) / 2 * block

def cutRange (a b w : ℕ) : List (ℕ × ℕ) :=
  (List.range (ceilDiv (b - a) w)).map fun t => (a + t * w, min b (a + t * w + w))

noncomputable def intQuot (M : ArithModel) (mem x : ℕ) : ℕ := ⌊M.rn ((mem : ℝ) / (x : ℝ))⌋₊

abbrev Cut := ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)

noncomputable def cutFR (M : ArithModel) (nChan block mem : ℕ) : Cut := fun c0 c1 a0 a1 =>
  cutRange a0 a1 (max block (min (a1 - a0) (intQuot M mem (nChan * (c1 - c0)) / 128 * 128)))

def cutFC : Cut := fun _ _ a0 a1 => [(a0, a1)]

def piecesOf (cut : Cut) (block : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, c0, c1, _ => [(c0, c1)]
  | fuel + 1, c0, c1, c =>
      if c1 - c0 ≤ block then [(c0, c1)]
      else let mid := middleOf block c0 c1
        if c < mid then piecesOf cut block fuel c0 mid c
        else cut mid c1 c0 mid ++ piecesOf cut block fuel mid c1 c

def roundsOf (cut : Cut) (block : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, c0, c1 =>
      if c1 - c0 ≤ block then 1
      else let mid := middleOf block c0 c1
        max (roundsOf cut block fuel c0 mid) ((cut mid c1 c0 mid).length + roundsOf cut block fuel mid c1)

def blocksOf (block : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, c0, c1 => [(c0, c1)]
  | fuel + 1, c0, c1 =>
      if c1 - c0 ≤ block then [(c0, c1)]
      else blocksOf block fuel c0 (middleOf block c0 c1) ++ blocksOf block fuel (middleOf block c0 c1) c1

structure Elim where
  cx : Bool
  bits : ℕ
  plan : ModuliPlan
  block : ℕ
  cut : Cut
  neg : List ℕ
  cand : PairMat
  leftAgain : Bool

def pieceRow (cx : Bool) (A : PairMat) (i p q : ℕ) : Row where
  cx := cx
  inner := q - p
  hi := fun a => A.hi i (p + a / nParts cx) (a % nParts cx)
  lo := some fun a => A.lo i (p + a / nParts cx) (a % nParts cx)
  innerExp := none
  innerSign := 1

namespace Elim
variable (M : ArithModel) (Lb : ArithLibsV5) (E : Elim)

noncomputable def candInts (i c0 c1 : ℕ) : RowInts :=
  toIntegers M Lb (pieceRow E.cx E.cand i c0 c1) E.bits (some E.bits) true false

def blockOf (lo hi j : ℕ) : ℕ × ℕ := (piecesOf E.cut E.block (hi - lo) lo hi j).getLast?.getD (lo, hi)

noncomputable def factorWords (lo hi : ℕ) : PairMat :=
  ⟨fun i j c => let b := E.blockOf lo hi j
      if i < b.1 then float64Zero else (E.candInts M Lb i b.1 b.2).outHi ((j - b.1) * nParts E.cx + c),
   fun i j c => let b := E.blockOf lo hi j
      if i < b.1 then float64Zero else (E.candInts M Lb i b.1 b.2).outLo ((j - b.1) * nParts E.cx + c)⟩

noncomputable def readInts (F : PairMat) (i p q : ℕ) (conj : Bool) : RowInts :=
  toIntegers M Lb (pieceRow E.cx F i p q) E.bits (some E.bits) false conj

noncomputable def rightResidues (B : RowInts) (p : ℕ) : ResidueRow :=
  negateColumns E.neg p B.inner (B.residues E.plan)

noncomputable def subtractPiece (F : PairMat) (i j : ℕ) (V : PairEntry) (pq : ℕ × ℕ) : PairEntry := fun c =>
  let A := E.readInts M Lb F i pq.1 pq.2 false
  let B := E.readInts M Lb F j pq.1 pq.2 E.cx
  let o := productOfIntegers M Lb E.plan A B (A.residues E.plan) (E.rightResidues B pq.1) minusOne V c
  (o.outHi, o.outLo)

def SubtractNoReport (F : PairMat) (i j : ℕ) (V : PairEntry) (pq : ℕ × ℕ) : Prop :=
  let A := E.readInts M Lb F i pq.1 pq.2 false
  let B := E.readInts M Lb F j pq.1 pq.2 E.cx
  ToIntegersNoReport M Lb (pieceRow E.cx F i pq.1 pq.2) E.bits (some E.bits) ∧ fEq A.rest float64Zero ∧
  ToIntegersNoReport M Lb (pieceRow E.cx F j pq.1 pq.2) E.bits (some E.bits) ∧ fEq B.rest float64Zero ∧
  ∀ c < nParts E.cx,
    ¬ (productOfIntegers M Lb E.plan A B (A.residues E.plan) (E.rightResidues B pq.1) minusOne V c).fail

noncomputable def history (F : PairMat) (i j : ℕ) (V : PairEntry) : List (ℕ × ℕ) → List PairEntry
  | [] => [V]
  | pq :: rest => V :: history F i j (E.subtractPiece M Lb F i j V pq) rest

noncomputable def afterPieces (F : PairMat) (i j : ℕ) (V : PairEntry) (l : List (ℕ × ℕ)) : PairEntry :=
  l.foldl (fun V pq => E.subtractPiece M Lb F i j V pq) V

def PiecesNoReport (F : PairMat) (i j : ℕ) : PairEntry → List (ℕ × ℕ) → Prop
  | _, [] => True
  | V, pq :: rest => E.SubtractNoReport M Lb F i j V pq ∧ PiecesNoReport F i j (E.subtractPiece M Lb F i j V pq) rest

noncomputable def beforeEntry (V0 : PairMat) (lo hi i j : ℕ) : PairEntry :=
  E.afterPieces M Lb (E.factorWords M Lb lo hi) i j (V0.entry i j)
    (piecesOf E.cut E.block (hi - lo) lo hi j).dropLast

noncomputable def residualEntry (V : ℕ → ℕ → PairEntry) (lo hi i j c : ℕ) : CrtOut :=
  let F := E.factorWords M Lb lo hi; let b := E.blockOf lo hi j
  let A := E.candInts M Lb i b.1 b.2
  let B := if E.leftAgain ∧ E.cx = false then E.candInts M Lb j b.1 b.2 else E.readInts M Lb F j b.1 b.2 E.cx
  productOfIntegers M Lb E.plan A B (A.residues E.plan) (E.rightResidues B b.1) minusOne (V i j) c

noncomputable def residualWord (V : ℕ → ℕ → PairEntry) (lo hi : ℕ) : Words :=
  fun i j c => (E.residualEntry M Lb V lo hi i j c).outHi

def EntryNoReportAt (V0 : PairMat) (V : ℕ → ℕ → PairEntry) (lo hi i j : ℕ) : Prop :=
  let F := E.factorWords M Lb lo hi; let b := E.blockOf lo hi j
  E.PiecesNoReport M Lb F i j (V0.entry i j) (piecesOf E.cut E.block (hi - lo) lo hi j).dropLast ∧
  ToIntegersNoReport M Lb (pieceRow E.cx E.cand i b.1 b.2) E.bits (some E.bits) ∧
  ToIntegersNoReport M Lb (pieceRow E.cx F j b.1 b.2) E.bits (some E.bits) ∧
  fEq (E.readInts M Lb F j b.1 b.2 E.cx).rest float64Zero ∧
  ∀ c < nParts E.cx, ¬ (E.residualEntry M Lb V lo hi i j c).fail

def EntryNoReport (V0 : PairMat) (lo hi i j : ℕ) : Prop :=
  E.EntryNoReportAt M Lb V0 (E.beforeEntry M Lb V0 lo hi) lo hi i j
end Elim

def placeOf (rows : List ℕ) (x : ℕ) : Option ℕ := (List.range rows.length).find? fun t => rows.getD t 0 = x

noncomputable def addRowSums (M : ArithModel) (cx : Bool) (W : Words) (rows : List ℕ) (c0 c1 : ℕ)
    (lower : Option ℤ) (r : ℕ → Float64Val) : ℕ → Float64Val := fun x =>
  match placeOf rows x with
  | none => r x
  | some t => absSumsRow M cx (fun i j c => W (rows.getD i 0) (c0 + j) c) none (c1 - c0) none lower (r x) t

noncomputable def addColSums (M : ArithModel) (cx : Bool) (W : Words) (rows : List ℕ) (c0 c1 : ℕ)
    (lower : Option ℤ) (s : ℕ → Float64Val) : ℕ → Float64Val := fun x =>
  if c0 ≤ x ∧ x < c1 then
    absSumsCol M cx (fun i j c => W (rows.getD i 0) (c0 + j) c) none rows.length (c1 - c0) none lower (s x) (x - c0)
  else s x

def rowRange (a b : ℕ) : List ℕ := (List.range (b - a)).map fun t => a + t

noncomputable def addSquare (M : ArithModel) (cx : Bool) (W : Words) (c0 c1 : ℕ) (r : ℕ → Float64Val) :
    ℕ → Float64Val :=
  addColSums M cx W (rowRange c0 c1) c0 c1 (some 0) (addRowSums M cx W (rowRange c0 c1) c0 c1 (some 0) r)

noncomputable def addPanel (M : ArithModel) (cx : Bool) (W : Words) (step : ℕ) (rows : List ℕ) (c0 c1 : ℕ)
    (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) : (ℕ → Float64Val) × (ℕ → Float64Val) :=
  (rows.toChunks step).foldl
    (fun rs part => (addRowSums M cx W part c0 c1 none rs.1, addColSums M cx W part c0 c1 none rs.2)) rs

noncomputable def addPanelSame (M : ArithModel) (cx : Bool) (W : Words) (step : ℕ) (rows : List ℕ) (c0 c1 : ℕ)
    (r : ℕ → Float64Val) : ℕ → Float64Val :=
  (rows.toChunks step).foldl
    (fun r part => addColSums M cx W part c0 c1 none (addRowSums M cx W part c0 c1 none r)) r

noncomputable def sumsFirst (M : ArithModel) (cx : Bool) (W : Words) (block step lo hi : ℕ)
    (r : ℕ → Float64Val) : ℕ → Float64Val :=
  (blocksOf block (hi - lo) lo hi).foldl
    (fun r b => addPanelSame M cx W step (rowRange b.2 hi) b.1 b.2 (addSquare M cx W b.1 b.2 r)) r

noncomputable def sumsRows (M : ArithModel) (cx : Bool) (W : Words) (block step lo hi : ℕ) (rows : List ℕ)
    (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) : (ℕ → Float64Val) × (ℕ → Float64Val) :=
  (blocksOf block (hi - lo) lo hi).foldl (fun rs b => addPanel M cx W step rows b.1 b.2 rs) rs

noncomputable def zeroVec : ℕ → Float64Val := fun _ => float64Zero

structure FrontInput where
  cx : Bool
  n : ℕ
  k : ℕ
  A : PairMat
  bits : ℕ
  delta : Float64Val
  block : ℕ
  mem : ℕ
  nAdd : ℕ
  margin : ℤ
  margin1 : ℤ
  weights2 : Option (ℕ → Float64Val)
  plan : ModuliPlan
  planPanel : ModuliPlan
  cand : PairMat
  est : ℕ → Float64Val

namespace FrontInput
variable (M : ArithModel) (Lb : ArithLibsV5) (I : FrontInput)

def Require : Prop :=
  1 ≤ I.k ∧ I.k ≤ I.n ∧ I.block % 256 = 0 ∧ 0 < I.block ∧
  moduliPlan (2 * I.bits) I.cx = some I.plan ∧ I.plan.Tests ∧ moduliPlan (I.bits + 4 + 110) I.cx = some I.planPanel ∧
  (I.cx = true → ∀ i < I.n, fEq (I.A.hi i i 1) float64Zero ∧ fEq (I.A.lo i i 1) float64Zero)

noncomputable def e1 (i : ℕ) : ℤ :=
  match I.weights2 with
  | some w =>
      if i < I.k then pow2Exponent (M.mul_rn (M.sqrt_rn (I.A.hi i i 0).abs) (f64 (1 + (2 : ℝ) ^ (-9 : ℤ)))) + I.margin1
      else pow2Exponent (w (i - I.k))
  | none => pow2Exponent (M.mul_rn (M.sqrt_rn (I.A.hi i i 0).abs) (f64 (1 + (2 : ℝ) ^ (-9 : ℤ)))) + I.margin1

noncomputable def scaled1 : PairMat :=
  scaleMat M (fun i j => j ≤ i ∧ i < I.n) (fun i j => -I.e1 M i + -I.e1 M j) I.A

noncomputable def shifted : PairMat :=
  diagAddMat M Lb (fun i => i < I.k) (fun _ => I.delta) minusOne (I.scaled1 M)

noncomputable def magnitudeP : ℕ → Float64Val := fun i =>
  if i < I.k then absSumsSame M I.cx (I.shifted M Lb).hi (some (I.shifted M Lb).lo) I.k none (some 0) zeroVec i
  else float64Zero

noncomputable def e2 (i : ℕ) : ℤ :=
  if i < I.k then 0
  else let x := pow2Exponent (I.est i) + I.margin
    if fLt ((I.shifted M Lb).hi i i 0).abs (f64 ((2 : ℝ) ^ (-300 : ℤ))) ∧
        fLt (f64 ((2 : ℝ) ^ (-150 : ℤ))) (I.est i) ∧ I.weights2 = none
    then x else max x 0

noncomputable def e (i : ℕ) : ℤ := I.e1 M i + I.e2 M Lb i

noncomputable def raisedZero (A : PairMat) : PairMat :=
  diagAddMat M Lb (fun i => i < I.k) zeroVec float64One A

noncomputable def V0 : PairMat :=
  scaleMat M (fun i j => j ≤ i ∧ I.k ≤ i ∧ i < I.n)
    (fun i j => if j < I.k then -I.e2 M Lb i else -I.e2 M Lb i + -I.e2 M Lb j) (I.shifted M Lb)

noncomputable def elim : Elim :=
  ⟨I.cx, I.bits, I.plan, I.block, cutFR M I.plan.nChan I.block I.mem, [], I.cand, true⟩

noncomputable def F : PairMat := (I.elim M).factorWords M Lb 0 I.k

noncomputable def before (i j : ℕ) : PairEntry :=
  if i = j then
    (I.raisedZero M Lb ⟨fun i j c => ((I.elim M).beforeEntry M Lb (I.V0 M Lb) 0 I.k i j c).1,
      fun i j c => ((I.elim M).beforeEntry M Lb (I.V0 M Lb) 0 I.k i j c).2⟩).entry i j
  else (I.elim M).beforeEntry M Lb (I.V0 M Lb) 0 I.k i j

noncomputable def residual : Words := fun i j c =>
  if i < I.k then ((I.elim M).residualEntry M Lb (I.before M Lb) 0 I.k i j c).outHi
  else (Elim.residualEntry M Lb { I.elim M with leftAgain := false } (I.before M Lb) 0 I.k i j c).outHi

noncomputable def panelStep : ℕ :=
  min (max 256 (intQuot M I.mem (I.planPanel.nChan * max I.block I.block) / 256 * 256)) 16384

noncomputable def resid : ℕ → Float64Val :=
  let r1 := sumsFirst M I.cx (I.residual M Lb) I.block (I.panelStep M) 0 I.k zeroVec
  (blocksOf I.block I.k 0 I.k).foldl
    (fun r b => addPanelSame M I.cx (I.residual M Lb) (I.panelStep M) (rowRange I.k I.n) b.1 b.2 r) r1

noncomputable def magnitude : ℕ → Float64Val :=
  let V := I.V0 M Lb; let m1 := I.magnitudeP M Lb
  if I.n = I.k then m1
  else
    let W : Words := fun i j c => V.hi (I.k + i) j c; let L : Words := fun i j c => V.lo (I.k + i) j c
    let m2 : ℕ → Float64Val := fun x =>
      if x < I.k then absSumsCol M I.cx W (some L) (I.n - I.k) I.k none none (m1 x) x
      else absSumsRow M I.cx W (some L) I.k none none (m1 x) (x - I.k)
    fun x => if x < I.k then m2 x
      else absSumsSame M I.cx (fun i j c => V.hi (I.k + i) (I.k + j) c)
        (some fun i j c => V.lo (I.k + i) (I.k + j) c) (I.n - I.k) none (some 0) (fun i => m2 (I.k + i)) (x - I.k)

noncomputable def piecesRR : List (ℕ × ℕ) := (I.elim M).cut I.k I.n 0 I.k

noncomputable def rounds : ℕ :=
  let r1 := roundsOf (I.elim M).cut I.block I.k 0 I.k
  if I.n = I.k then r1 else max (max r1 r1) (I.piecesRR M).length

noncomputable def S0 : PairMat :=
  ⟨fun i j c => ((I.elim M).afterPieces M Lb (I.F M Lb) i j ((I.V0 M Lb).entry i j) (I.piecesRR M) c).1,
   fun i j c => ((I.elim M).afterPieces M Lb (I.F M Lb) i j ((I.V0 M Lb).entry i j) (I.piecesRR M) c).2⟩

noncomputable def eta : Float64Val :=
  M.mul_rn (f64 ((2 : ℝ) ^ (-104 : ℤ))) (lit M ((I.rounds M + 2 * I.nAdd : ℕ) : ℝ))

noncomputable def rowBound (i : ℕ) : Float64Val :=
  M.mul_rn (M.add_rn (M.mul_rn (I.resid M Lb i) (f64 (1 + (2 : ℝ) ^ (-51 : ℤ))))
    (M.mul_rn (I.eta M) (M.add_rn (I.magnitude M Lb i) (lit M (((I.rounds M + 1) * I.n : ℕ) : ℝ))))) sumFactor

noncomputable def S1 : PairMat :=
  diagAddMat M Lb (fun i => I.k ≤ i ∧ i < I.n) (I.rowBound M Lb) minusOne (I.S0 M Lb)

noncomputable def result : PairMat :=
  scaleMat M (fun i j => I.k ≤ j ∧ j ≤ i ∧ i < I.n) (fun i j => I.e M Lb i + I.e M Lb j) (I.S1 M Lb)

def NoReport : Prop :=
  ScaleMatNoReport M I.cx (fun i j => j ≤ i ∧ i < I.n) (fun i j => -I.e1 M i + -I.e1 M j) I.A ∧
  ScaleMatNoReport M I.cx (fun i j => j ≤ i ∧ I.k ≤ i ∧ i < I.n)
    (fun i j => if j < I.k then -I.e2 M Lb i else -I.e2 M Lb i + -I.e2 M Lb j) (I.shifted M Lb) ∧
  (∀ i j, j < I.k → j ≤ i → i < I.n →
    (if i < I.k then I.elim M else { I.elim M with leftAgain := false }).EntryNoReportAt M Lb (I.V0 M Lb) (I.before M Lb) 0 I.k i j) ∧
  (∀ i j, I.k ≤ j → j ≤ i → i < I.n →
    (I.elim M).PiecesNoReport M Lb (I.F M Lb) i j ((I.V0 M Lb).entry i j) (I.piecesRR M)) ∧
  I.n < 2 ^ 22 ∧ I.nAdd < 2 ^ 20 ∧ I.rounds M < 2 ^ 24

def Accepted : Prop :=
  (∀ i < I.k, fLe (I.rowBound M Lb i) I.delta) ∧ (∀ i < I.n, (I.rowBound M Lb i).IsFin) ∧
  ScaleMatNoReport M I.cx (fun i j => I.k ≤ j ∧ j ≤ i ∧ i < I.n) (fun i j => I.e M Lb i + I.e M Lb j) (I.S1 M Lb)
end FrontInput

private lemma rn_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.rn x = x :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [sub_self, abs_zero] using M.rn_nearest x x hx.1))
private lemma ru_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.ru x = x :=
  le_antisymm (M.ru_least x x hx.1 le_rfl) (M.ru_ge x)
private lemma roundRN_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have h := rn_exact M hx; unfold roundRNVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma roundRU_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : roundRUVal M.ru M.ru_mem x = .finite x hx := by
  have h := ru_exact M hx; unfold roundRUVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma lit_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : lit M x = .finite x hx := roundRN_exact M hx
private lemma lit_gt_one (M : ArithModel) {x : ℝ} (hlo : 2 ≤ x) (hhi : x ≤ (2 : ℝ) ^ (1000 : ℕ)) : fLt float64One (lit M x) := by
  have h2 : IsFloat64Unbounded (2 : ℝ) := by simpa using (RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)).1
  have hbig : IsFloat64 ((2 : ℝ) ^ (1000 : ℕ)) := by simpa [zpow_natCast] using RoundingBallsAux.isFloat64_zpow 1000 (by norm_num) (by norm_num)
  have hgt : 1 < M.rn x := by by_contra h; push Not at h; have h1 := M.rn_nearest x 2 h2; rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at h1; linarith
  have hle : M.rn x ≤ (2 : ℝ) ^ (1000 : ℕ) := by by_contra h; push Not at h; have h1 := M.rn_nearest x ((2 : ℝ) ^ (1000 : ℕ)) hbig.1; rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hhi h)), abs_of_nonneg (sub_nonneg.mpr hhi)] at h1; linarith
  have hmax : |M.rn x| ≤ omegaMax := by
    rw [abs_of_pos (by linarith)]; exact hle.trans (by simpa [abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 1000)] using hbig.2)
  change fLt float64One (if h : |M.rn x| ≤ omegaMax then .finite (M.rn x) ⟨M.rn_mem x, h⟩ else _); rw [dif_pos hmax]; exact hgt
private lemma pow10_le_pow2_1000 {m : ℕ} (hm : m ≤ 300) : (10 : ℝ) ^ m ≤ (2 : ℝ) ^ (1000 : ℕ) :=
  calc (10 : ℝ) ^ m ≤ (10 : ℝ) ^ (300 : ℕ) := pow_le_pow_right₀ (by norm_num) hm
    _ = ((10 : ℝ) ^ (3 : ℕ)) ^ (100 : ℕ) := by rw [← pow_mul]
    _ ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
    _ = (2 : ℝ) ^ (1000 : ℕ) := by rw [← pow_mul]
private lemma isFloat64_neg {x : ℝ} (hx : IsFloat64 x) : IsFloat64 (-x) :=
  ⟨let ⟨m, e, hm, he, eq⟩ := hx.1; ⟨-m, e, by simpa using hm, he, by simp [eq]⟩, by simpa using hx.2⟩
private lemma isFloat64_one_add_zpow (k : ℤ) (hk1 : -52 ≤ k) (hk2 : k ≤ -1) : IsFloat64 (1 + (2 : ℝ) ^ k) := by
  refine ⟨⟨(2 : ℤ) ^ (-k).toNat + 1, k, ?_, by omega, ?_⟩, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; have : (2 : ℤ) ^ (-k).toNat ≤ (2 : ℤ) ^ (52 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega); omega
  · push_cast; rw [add_mul, one_mul, show ((2 : ℝ) ^ (-k).toNat) = (2 : ℝ) ^ (-k) by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)], ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
  · rw [abs_of_pos (by positivity)]
    have h2 : (2 : ℝ) ≤ omegaMax := by have := (RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)).2; rwa [zpow_one, abs_of_pos (by norm_num)] at this
    linarith [zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k ≤ 0)]
private lemma mul_rn_z (M : ArithModel) (x : Float64Val) (hx : x.IsFin) :
    M.mul_rn float64Zero x = float64Zero ∧ M.mul_rn x float64Zero = float64Zero := by
  cases x with
  | finite _ _ => constructor <;> rw [M.mul_rn_eq] <;> simpa [ieeeMul, float64Zero] using roundRN_exact M RoundingBallsAux.isFloat64_zero
  | posInf | negInf | nan => exact False.elim hx
private lemma add_rn_z (M : ArithModel) (x : Float64Val) (hx : x.IsFin) :
    M.add_rn float64Zero x = x ∧ M.add_rn x float64Zero = x := by
  cases x with
  | finite _ hv => constructor <;> rw [M.add_rn_eq] <;> simpa [ieeeAdd, float64Zero] using roundRN_exact M hv
  | posInf | negInf | nan => exact False.elim hx
private lemma mul_rn_one (M : ArithModel) (x : Float64Val) (hx : x.IsFin) :
    M.mul_rn x float64One = x ∧ M.mul_rn float64One x = x := by
  cases x with
  | finite _ hv => constructor <;> rw [M.mul_rn_eq] <;> simpa [ieeeMul, float64One] using roundRN_exact M hv
  | posInf | negInf | nan => exact False.elim hx
private lemma scaleMatNoReport_e0 (M : ArithModel) (st : ℕ → ℕ → Prop) (E : ℕ → ℕ → ℤ) (A : PairMat)
    (hE : ∀ i j, st i j → E i j = 0) (hhi : ∀ i j, st i j → fLt (A.hi i j 0).abs (lit M ((10 : ℝ) ^ (300 : ℕ))))
    (hlo : ∀ i j, st i j → (A.lo i j 0).IsFin) : ScaleMatNoReport M false st E A := by
  intro i j hij c hc; dsimp only [nParts] at hc; simp at hc; subst c
  have h0 : pow2i 0 = float64One := by rw [pow2i_eq 0 (by norm_num) (by norm_num)]; simp [float64One]
  have hfin : ∀ x : Float64Val, x.IsFin → ¬ ScaleLost M false 0 x := fun x hx ⟨hne, _⟩ => by
    rw [h0, show (-0 : ℤ) = 0 by norm_num, h0, (mul_rn_one M x hx).1, (mul_rn_one M x hx).1] at hne
    exact hne (by cases x with | finite _ _ => rfl | posInf | negInf | nan => exact False.elim hx)
  have hhi_fin : (A.hi i j 0).IsFin := by
    have hlt := hhi i j hij; cases hx : A.hi i j 0 <;> simp [hx, Float64Val.abs, fLt, Float64Val.IsFin] at hlt ⊢
  rw [hE i j hij]
  exact ⟨⟨by norm_num, by norm_num, hfin _ hhi_fin, fun _ => by rw [h0, (mul_rn_one M _ hhi_fin).1]; exact hhi i j hij⟩,
    ⟨by norm_num, by norm_num, hfin _ (hlo i j hij), fun h => by simp at h⟩⟩
private def mod8 : List ℕ := [256, 255, 253, 251, 247, 241, 239, 233]
private def mod19 : List ℕ := [256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 217, 211, 199, 197, 193, 191, 181, 179]
private lemma plan48_eq : moduliPlan 48 false = some ⟨48, false, mod8.map fun p => (p, 0)⟩ := by simp [moduliPlan, beq_iff_eq.mp (by decide +kernel : (chooseModuli 48 false == some (mod8.map fun p => (p, 0))) = true)]
private lemma plan138_eq : moduliPlan 138 false = some ⟨138, false, mod19.map fun p => (p, 0)⟩ := by simp [moduliPlan, beq_iff_eq.mp (by decide +kernel : (chooseModuli 138 false == some (mod19.map fun p => (p, 0))) = true)]
private lemma mod8_tests : (⟨48, false, mod8.map fun p => (p, 0)⟩ : ModuliPlan).Tests := by
  have hcop : mod8.Pairwise Nat.Coprime :=
    (by decide +kernel : mod8.Pairwise (fun a b => Nat.gcd a b == 1)).imp fun hab => by simpa [Nat.Coprime] using hab
  have hfst : (mod8.map fun p => (p, 0)).map Prod.fst = mod8 := by simp [List.map_map, Function.comp_def]
  have hprod : (⟨48, false, mod8.map fun p => (p, 0)⟩ : ModuliPlan).product = mod8.prod := by simp [ModuliPlan.product, hfst]
  refine ⟨by simpa [hfst] using hcop, ?_, by simp [ModuliPlan.nMod, mod8], by rw [hprod]; norm_num [mod8], by norm_num [mod8], ?_⟩
  · intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact of_decide_eq_true ((List.all_eq_true.mp (by rfl : (mod8.all fun p => decide (p ≤ 256)) = true)) p hp)
  · have hs : Nat.size mod8.prod ≤ 64 := Nat.size_le.mpr (by norm_num [mod8]); simp only [ModuliPlan.nDigits, hprod, ceilDiv]; omega

example :
    let P8 : ModuliPlan := ⟨48, false, mod8.map fun p => (p, 0)⟩
    let P19 : ModuliPlan := ⟨138, false, mod19.map fun p => (p, 0)⟩
    let Z : PairMat := ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero⟩
    (⟨false, 1, 1, Z, 24, float64One, 256, 4 * 10 ^ 9, 0, 0, -1, none, P8, P19, Z, fun _ => float64Zero⟩ :
      FrontInput).Require :=
  ⟨le_rfl, le_rfl, rfl, by norm_num, plan48_eq, mod8_tests, plan138_eq, fun h => by simp at h⟩

example (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) :
    let P : ModuliPlan := ⟨48, false, []⟩
    let A1 : PairMat := ⟨fun i j c => if i = 0 ∧ j = 0 ∧ c = 0 then float64One else float64Zero, fun _ _ _ => float64Zero⟩
    let Z : PairMat := ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero⟩
    let FI : FrontInput := ⟨false, 1, 1, A1, 24, float64One, 256, 4 * 10 ^ 9, 0, 0, -1, none, P, P, Z, fun _ => float64Zero⟩
    FI.NoReport M Lb ∧ FI.Accepted M Lb := by
  intro P A1 Z FI
  have h0 := RoundingBallsAux.isFloat64_zero; have h1 := RoundingBallsAux.isFloat64_one
  have hz_a : M.add_rn float64Zero float64Zero = float64Zero := (add_rn_z M float64Zero trivial).1
  have hz_au : M.add_ru float64Zero float64Zero = float64Zero := by
    rw [M.add_ru_eq]; simpa [ieeeAdd, float64Zero] using roundRU_exact M h0
  have hz_s : M.sub_rn float64Zero float64Zero = float64Zero := by
    rw [M.sub_rn_eq]; simpa [ieeeAdd, Float64Val.neg, float64Zero] using roundRN_exact M h0
  have hz_f : M.fma_rn float64Zero float64Zero float64Zero = float64Zero := by
    rw [M.fma_rn_eq]; simpa [ieeeFma, float64Zero] using roundRN_exact M h0
  have hz_fu : M.fma_ru float64Zero float64Zero float64Zero = float64Zero := by
    rw [M.fma_ru_eq]; simpa [ieeeFma, float64Zero] using roundRU_exact M h0
  have hz_mu : ∀ x, x.IsFin → M.mul_ru float64Zero x = float64Zero := fun x hx => by
    cases x with | finite v hv => rw [M.mul_ru_eq]; simpa [ieeeMul, float64Zero] using roundRU_exact M h0 | _ => exact False.elim hx
  have hz_squ : Lb.sqrt_ru float64Zero = float64Zero := by
    rw [hO.out1_card.1]; simpa [float64Zero] using roundRU_exact M h0
  have habs0 : float64Zero.abs = float64Zero := by simp [Float64Val.abs, float64Zero]
  have habs1 : float64One.abs = float64One := by simp [Float64Val.abs, float64One]
  have hneg0 : float64Zero.neg = float64Zero := by simp [Float64Val.neg, float64Zero]
  have hpow0 : pow2i 0 = float64One := by rw [pow2i_eq 0 (by norm_num) (by norm_num)]; simp [float64One]
  have h24 : IsFloat64 ((2 : ℝ) ^ (24 : ℕ)) := by simpa [zpow_natCast] using RoundingBallsAux.isFloat64_zpow 24 (by norm_num) (by norm_num)
  have hpow24 : pow2i 24 = f64 ((2 : ℝ) ^ (24 : ℕ)) := by rw [pow2i_eq 24 (by norm_num) (by norm_num)]; simp [f64, h24]
  have hpow24_fin : (pow2i 24).IsFin := by rw [hpow24]; simp [f64, h24, Float64Val.IsFin]
  have hm24 := RoundingBallsAux.isFloat64_zpow (-24) (by norm_num) (by norm_num)
  have hpowm24_fin : (pow2i (-24)).IsFin := by rw [pow2i_eq (-24) (by norm_num) (by norm_num)]; simp [f64, hm24, Float64Val.IsFin]
  have hfold_fu : ∀ xs : List ℕ, xs.foldl (fun sq _ => M.fma_ru float64Zero float64Zero sq) float64Zero = float64Zero := fun xs => by
    induction xs with | nil => rfl | cons _ t ih => simpa [hz_fu] using ih
  have hfold_au : ∀ xs : List ℕ, xs.foldl (fun acc _ => M.add_ru acc float64Zero) float64Zero = float64Zero := fun xs => by
    induction xs with | nil => rfl | cons _ t ih => simpa [hz_au] using ih
  have hstep0 : ∀ k s, (∀ l, s l = float64Zero) → ∀ l, warpStep M k s l = float64Zero := fun k s hs l => by
    simp only [warpStep, hs, hz_au]
  have hwarp0 : ∀ s, (∀ l, s l = float64Zero) → ∀ l, warpSumRU M s l = float64Zero := fun s hs l => by
    unfold warpSumRU; exact hstep0 _ _ (hstep0 _ _ (hstep0 _ _ (hstep0 _ _ (hstep0 _ _ hs)))) l
  have ha_rd0 : Lb.add_rd float64Zero float64Zero = float64Zero := by
    rw [hO.out1_card.2.1, OutsideFactsV2.addRD, hneg0, hz_au, hneg0]
  have hrnorm : rowNorm M Lb (pieceRow false Z 0 0 1) = float64Zero := by
    have hrss : ∀ l, rowSquareSum M (pieceRow false Z 0 0 1) l 32 = float64Zero := fun l => by
      rw [rowSquareSum, show (pieceRow false Z 0 0 1).nVals = 1 from rfl, List.range_one]
      by_cases hl : l = 0
      · subst hl; simp [rowSize, pieceRow, Z, Row.shift, hpow0, habs0, hz_mu float64Zero trivial, hz_au, hz_fu]
      · simp [hl, show ¬ (0 % 32 = l) by omega]
    rw [rowNorm, if_pos (by decide)]; simp only [hwarp0 _ hrss, hz_squ]
  have hz_f_fin : ∀ x : Float64Val, x.IsFin → M.fma_rn float64Zero x float64Zero = float64Zero := fun x hx => by
    cases x with | finite _ _ => rw [M.fma_rn_eq]; simpa [ieeeFma, float64Zero] using roundRN_exact M h0 | posInf | negInf | nan => exact False.elim hx
  have hnear24 : nearestInt128 M float64Zero (pow2i 24) = nearestNone := by
    have h63 := RoundingBallsAux.isFloat64_zpow 63 (by norm_num) (by norm_num); have hm63 := RoundingBallsAux.isFloat64_zpow (-63) (by norm_num) (by norm_num)
    have hrf : rintF float64Zero = float64Zero := by simp [rintF, rintZ, float64Zero, f64, h0]
    have h63f : (f64 ((2 : ℝ) ^ (63 : ℤ))).IsFin := by rw [f64, dif_pos h63]; trivial
    have hm63f : (f64 ((2 : ℝ) ^ (-63 : ℤ))).IsFin := by rw [f64, dif_pos hm63]; trivial
    rw [nearestInt128, (mul_rn_z M _ hpow24_fin).1, hrf, hz_s, if_neg (fun ⟨_, h⟩ => h (by simp [fEq, float64Zero]))]
    have h0m : M.mul_rn float64Zero (f64 ((2 : ℝ) ^ (-63 : ℤ))) = float64Zero := (mul_rn_z M _ hm63f).1
    have h0f : M.fma_rn float64Zero (f64 ((2 : ℝ) ^ (63 : ℤ))) float64Zero = float64Zero := hz_f_fin _ h63f
    have hd0 : double2ll float64Zero = 0 := by simp [double2ll, float64Zero, rintZ]
    have hr0 : rintZ (0 : ℝ) = 0 := by simp [rintZ, Int.fract]
    exact congrArg₂ (fun a b => NearestInt.mk a b float64Zero float64Zero)
      (by show u128 (double2ll (rintF (M.mul_rn float64Zero _)) * _ + double2ll (M.fma_rn (rintF (M.mul_rn float64Zero _)).neg _ float64Zero)) = 0
          rw [h0m, hrf, hneg0, h0f, hd0]; simp [u128])
      (by show rintZ (0 : ℝ) = 0; exact hr0)
  have hrrho : rowRho M Lb (pieceRow false Z 0 0 1) 24 float64Zero = float64Zero := by
    have hre : ∀ a, rowRestEntry M (pieceRow false Z 0 0 1) 24 a = float64Zero := fun a => by
      simp only [rowRestEntry, rowNearHi, rowNearLo, pieceRow, Z, Row.ex, Row.shift, add_zero, one_mul, hnear24, nearestNone, habs0, hz_au]
    have hpart : ∀ k, rowPartial M (pieceRow false Z 0 0 1) 24 k = float64Zero := fun k => by
      unfold rowPartial; apply hwarp0; intro lane; simp only [hre]; exact hfold_fu _
    have hS : (List.range (ceilDiv (padded128 (pieceRow false Z 0 0 1).inner) 512)).foldl
        (fun acc k => M.add_ru acc (rowPartial M (pieceRow false Z 0 0 1) 24 k)) float64Zero = float64Zero := by
      simp only [hpart]; exact hfold_au _
    rw [rowRho, hS]; simp [fLt, float64Zero, hz_squ, hz_au]
  have hto : ToIntegersNoReport M Lb (pieceRow false Z 0 0 1) 24 (some 24) := by
    have h105 := lit_gt_one M (show (2 : ℝ) ≤ (10 : ℝ) ^ (105 : ℕ) by norm_num) (pow10_le_pow2_1000 (by norm_num))
    have h105z : fLt float64Zero (lit M ((10 : ℝ) ^ (105 : ℕ))) := by
      cases hl : lit M ((10 : ℝ) ^ (105 : ℕ)) <;> simp only [hl, fLt, float64One, float64Zero] at h105 ⊢ <;> linarith
    refine ⟨by norm_num, by norm_num, trivial, by simpa [NormModerate, hrnorm] using h105z,
      by change (24 : ℤ) ≤ 480; norm_num, by change (-480 : ℤ) ≤ 24; norm_num, ?_⟩
    change fLe (M.add_ru (M.mul_ru (rowNorm M Lb (pieceRow false Z 0 0 1)) (pow2i 24))
      (rowRho M Lb (pieceRow false Z 0 0 1) 24 (rowNorm M Lb (pieceRow false Z 0 0 1)))) (pow2i 24)
    rw [hrnorm, hrrho, hz_mu _ hpow24_fin, hz_au, hpow24]; simp [fLe, float64Zero, f64, h24]
  have hcrt0 : ∀ (A B : RowInts), A.intNorm = float64Zero → B.intNorm = float64Zero →
      A.rowExp = 24 → B.rowExp = 24 →
      let o := productOfIntegers M Lb P A B (A.residues P) (negateColumns [] 0 B.inner (B.residues P)) minusOne (Z.entry 0 0) 0
      ¬ o.fail ∧ o.outHi = float64Zero := by
    intro A B hA hB hAe hBe
    have hS : ∀ l, accumulateDigits M P (modularTile P (padded128 A.inner) (A.residues P) (negateColumns [] 0 B.inner (B.residues P))) false l = float64Zero :=
      fun _ => by simp [accumulateDigits, P, ModuliPlan.nMod]
    have hpd0 : P.prodDigit 0 = float64One := by simp [ModuliPlan.prodDigit, P, ModuliPlan.product, digit38, f64, h1, float64One]
    have hfa : M.fma_rn float64Zero float64One float64Zero = float64Zero := by
      rw [M.fma_rn_eq]; simpa [ieeeFma, float64Zero, float64One] using roundRN_exact M h0
    have ha0 : ∀ l, M.fma_rn float64Zero (P.prodDigit l) float64Zero = float64Zero := fun l => by
      by_cases hl : l = 0
      · subst hl; rw [hpd0, hfa]
      · simp only [ModuliPlan.prodDigit, P, ModuliPlan.product, List.map_nil, List.prod_nil, digit38,
          Nat.div_eq_of_lt (Nat.one_lt_pow (by omega : 38 * l ≠ 0) (by norm_num : 1 < 2)), Nat.zero_mod, Nat.cast_zero, f64, dif_pos h0]
        exact hz_f
    have hnd : P.nDigits = 2 := by simp [ModuliPlan.nDigits, P, ModuliPlan.product, ceilDiv]
    have h38f := RoundingBallsAux.isFloat64_zpow 38 (by norm_num) (by norm_num)
    have hq0' : rintF (M.fma_rn float64Zero (P.quot Lb 0) (M.fma_rn float64Zero (P.quot Lb 1) float64Zero)) = float64Zero := by
      have hqt0 : P.quot Lb 0 = f64 ((2 : ℝ) ^ (38 : ℤ)) := by
        simp only [ModuliPlan.quot, hnd, show (0 : ℕ) + 1 ≤ 2 by norm_num, if_true, P, ModuliPlan.product, List.map_nil, List.prod_nil, show 38 * (2 - 1 - 0) = 38 by norm_num]
        rw [hO.out5_processor.2.1 _ _ (by norm_num)]; simp only [Int.cast_pow, Int.cast_ofNat, Nat.cast_one, Int.cast_one, div_one]; rw [show ((2 : ℝ) ^ (38 : ℕ)) = (2 : ℝ) ^ (38 : ℤ) by norm_cast, rn_exact M h38f]
      have hqt1 : P.quot Lb 1 = float64One := by
        simp only [ModuliPlan.quot, hnd, show (1 : ℕ) + 1 ≤ 2 by norm_num, if_true, P, ModuliPlan.product, List.map_nil, List.prod_nil, show 38 * (2 - 1 - 1) = 0 by norm_num, pow_zero]
        rw [hO.out5_processor.2.1 _ _ (by norm_num)]; simp only [Nat.cast_one, Int.cast_one, div_one, rn_exact M h1, f64, dif_pos h1, float64One]
      rw [hqt0, hqt1, hz_f_fin float64One trivial, hz_f_fin _ (by simp only [f64, dif_pos h38f, Float64Val.IsFin])]; simp [rintF, rintZ, float64Zero, f64, h0]
    have hm38f := RoundingBallsAux.isFloat64_zpow (-38) (by norm_num) (by norm_num)
    have hcr : M.mul_rn float64Zero (f64 ((2 : ℝ) ^ (-38 : ℤ))) = float64Zero :=
      (mul_rn_z M _ (by simp only [f64, dif_pos hm38f, Float64Val.IsFin])).1
    have h38 : M.fma_rn float64Zero (f64 ((2 : ℝ) ^ (38 : ℤ))) float64Zero = float64Zero := hz_f_fin _ (by simp only [f64, dif_pos h38f, Float64Val.IsFin])
    have hp38 : M.mul_rn float64Zero (pow2i 38) = float64Zero :=
      (mul_rn_z M _ (by rw [pow2i_eq 38 (by norm_num) (by norm_num)]; simp only [f64, dif_pos h38f, Float64Val.IsFin])).1
    have hpush0 : JoinSec5B.pushTriple M float64Zero float64Zero float64Zero float64Zero = (float64Zero, float64Zero, float64Zero) := by
      simp [JoinSec5B.pushTriple, sumExact, hz_a, hz_s]
    have hbound : M.mul_ru (M.mul_ru float64Zero float64Zero) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))) = float64Zero := by
      rw [hz_mu float64Zero trivial, hz_mu _ (by simp only [f64, dif_pos (isFloat64_one_add_zpow (-40) (by norm_num) (by norm_num)), Float64Val.IsFin])]
    have hsc1 : (M.mul_rn minusOne (pow2i (-24))).IsFin := by
      rw [pow2i_eq (-24) (by norm_num) (by norm_num), minusOne, M.mul_rn_eq]
      simp only [Float64Val.neg, float64One, f64, dif_pos hm24, ieeeMul, neg_one_mul]
      rw [roundRN_exact M (isFloat64_neg hm24)]; trivial
    have h32768 : IsFloat64 (32768 : ℝ) := by rw [show (32768 : ℝ) = (2 : ℝ) ^ (15 : ℤ) by norm_num]; exact RoundingBallsAux.isFloat64_zpow 15 (by norm_num) (by norm_num)
    have hf32 : fLt float64Zero (f64 32768) := by simp only [fLt, float64Zero, f64, dif_pos h32768]; norm_num
    have hm01 : M.mul_rn float64Zero float64One = float64Zero := (mul_rn_z M float64One trivial).1
    simp only [productOfIntegers, crtFinish, show decide ((0 : ℕ) = 1) = false from rfl, hS, hnd,
      show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, lt_self_iff_false, if_false, hq0', hneg0, ha0,
      List.range_one, List.foldl_cons, List.foldl_nil, List.reverse_singleton, hcr,
      show rintF float64Zero = float64Zero by simp [rintF, rintZ, float64Zero, f64, h0],
      h38, Function.update_of_ne (by decide : (0 : ℕ) ≠ 0 + 1), Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) + 1 ≠ 0), Nat.cast_zero, Nat.cast_one,
      mul_zero, mul_one, hz_a, hA, hB, hAe, hBe, hbound, not_or, not_not, Z, PairMat.entry]
    rw [hpow0, hm01, hp38, hpush0, (mul_rn_z M _ hsc1).1, (mul_rn_z M _ hpowm24_fin).1, hpush0, habs0]
    exact ⟨⟨hf32, by simp [fLe, float64Zero]⟩, by simp [hpush0, sumExact, hz_a, hz_s]⟩
  have hFI_e1 : FI.e1 M 0 = 0 := by
    have hsq1 : M.sqrt_rn float64One = float64One := by rw [M.sqrt_rn_eq]; simpa [float64One] using roundRN_exact M h1
    have h9 : IsFloat64 (1 + (2 : ℝ) ^ (-9 : ℤ)) := isFloat64_one_add_zpow (-9) (by norm_num) (by norm_num)
    have hge1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-9 : ℤ) := by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-9 : ℤ)]
    have hfl : ⌊1 + (2 : ℝ) ^ (-9 : ℤ)⌋₊ = 1 := (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num, by norm_num⟩
    have hlog : Int.log 2 (1 + (2 : ℝ) ^ (-9 : ℤ)) = 0 := by rw [Int.log_of_one_le_right 2 hge1, hfl]; simp
    have hgt : (2 : ℝ) ^ (-150 : ℤ) < 1 + (2 : ℝ) ^ (-9 : ℤ) := lt_of_lt_of_le (zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)) hge1
    simp only [FrontInput.e1, FI, A1, and_self, if_true, habs1, hsq1, f64, dif_pos h9, (mul_rn_one M (.finite _ h9) trivial).2, pow2Exponent, if_pos hgt, hlog]; norm_num
  have hFI_sh : FI.shifted M Lb = Z := by
    have hda : diagAdd M Lb (float64One, float64Zero) float64One minusOne = (float64Zero, float64Zero) := by
      have hmo : M.mul_rn minusOne float64One = minusOne := (mul_rn_one M minusOne (by simp [minusOne, Float64Val.neg, float64One, Float64Val.IsFin])).1
      have hs1 : M.add_rn float64One minusOne = float64Zero := by rw [M.add_rn_eq]; simpa [ieeeAdd, minusOne, Float64Val.neg, float64One, float64Zero] using roundRN_exact M h0
      have hs2 : M.sub_rn float64Zero minusOne = float64One := by rw [M.sub_rn_eq]; simpa [ieeeAdd, minusOne, Float64Val.neg, float64One, float64Zero] using roundRN_exact M h1
      have hs2' : M.sub_rn float64Zero float64One = minusOne := by rw [M.sub_rn_eq]; simpa [ieeeAdd, minusOne, Float64Val.neg, float64One, float64Zero] using roundRN_exact M (isFloat64_neg h1)
      have hs3 : M.sub_rn float64One float64One = float64Zero := by rw [M.sub_rn_eq]; simpa [ieeeAdd, Float64Val.neg, float64One, float64Zero] using roundRN_exact M h0
      have hs4 : M.sub_rn minusOne minusOne = float64Zero := by rw [M.sub_rn_eq]; simpa [ieeeAdd, minusOne, Float64Val.neg, float64One, float64Zero] using roundRN_exact M h0
      simp [diagAdd, hmo, sumExact, hs1, hs2, hs2', hs3, hs4, hz_s, ha_rd0, hz_a]
    have hsc : FI.scaled1 M = A1 := by
      have hs0 : ∀ c, scalePow2 M 0 (A1.hi 0 0 c) = A1.hi 0 0 c ∧ scalePow2 M 0 (A1.lo 0 0 c) = A1.lo 0 0 c := fun c => by
        simp only [scalePow2, show ¬ ((0 : ℤ) > 900 ∨ (0 : ℤ) < -900) by norm_num, if_false, hpow0, A1]
        exact ⟨by split_ifs <;> simp [(mul_rn_one M float64One trivial).1, (mul_rn_z M float64One trivial).1], (mul_rn_z M float64One trivial).1⟩
      refine congrArg₂ PairMat.mk ?_ ?_ <;> funext i j c <;> by_cases h : j ≤ i ∧ i < 1
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
        exact by dsimp only [FrontInput.scaled1, scaleMat]; rw [if_pos (show (0 : ℕ) ≤ 0 ∧ 0 < FI.n by norm_num), hFI_e1]; exact (hs0 c).1
      · exact by dsimp only [FrontInput.scaled1, scaleMat]; exact if_neg (show ¬ (j ≤ i ∧ i < FI.n) from h)
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
        exact by dsimp only [FrontInput.scaled1, scaleMat]; rw [if_pos (show (0 : ℕ) ≤ 0 ∧ 0 < FI.n by norm_num), hFI_e1]; exact (hs0 c).2
      · exact by dsimp only [FrontInput.scaled1, scaleMat]; exact if_neg (show ¬ (j ≤ i ∧ i < FI.n) from h)
    refine congrArg₂ PairMat.mk ?_ ?_ <;> funext i j c <;> by_cases h : i = j ∧ c = 0 ∧ i < 1
    · obtain ⟨rfl, rfl, hi⟩ := h; have hiz : i = 0 := by omega
      exact by dsimp only [FrontInput.shifted, diagAddMat]; rw [hiz, hsc]; simp only [FI, A1, Z, and_self, if_true, Nat.zero_lt_one, hda]
    · exact by dsimp only [FrontInput.shifted, diagAddMat]; rw [hsc, if_neg (show ¬ (i = j ∧ c = 0 ∧ i < FI.k) from h)]; change (if i = 0 ∧ j = 0 ∧ c = 0 then float64One else float64Zero) = float64Zero; split_ifs with h0' <;> [exact absurd ⟨by omega, h0'.2.2, by omega⟩ h; rfl]
    · obtain ⟨rfl, rfl, hi⟩ := h; have hiz : i = 0 := by omega
      exact by dsimp only [FrontInput.shifted, diagAddMat]; rw [hiz, hsc]; simp only [FI, A1, Z, and_self, if_true, Nat.zero_lt_one, hda]
    · exact by dsimp only [FrontInput.shifted, diagAddMat]; rw [hsc, if_neg (show ¬ (i = j ∧ c = 0 ∧ i < FI.k) from h)]
  have hFI_V0 : FI.V0 M Lb = Z := by
    rw [FrontInput.V0, hFI_sh]; refine congrArg₂ PairMat.mk ?_ ?_ <;> funext i j c <;> simp [scaleMat, show ¬ (j ≤ i ∧ FI.k ≤ i ∧ i < FI.n) by dsimp [FI]; omega, Z]
  have hF0 : (FI.elim M).factorWords M Lb 0 1 = Z := by
    refine congrArg₂ PairMat.mk ?_ ?_ <;> funext i j c <;> (simp only [Elim.factorWords, Elim.blockOf, piecesOf, Elim.candInts, FrontInput.elim, FI, toIntegers, rowExpOf, Nat.cast_ofNat, rowNearHi, rowNearLo, pieceRow, Z, Row.ex, Row.shift, add_zero, one_mul, hnear24, nearestNone, (mul_rn_z M _ hpowm24_fin).1, Nat.sub_zero, show (1 : ℕ) ≤ 256 by norm_num, if_true, List.getLast?_singleton, Option.getD_some]; split_ifs <;> rfl)
  have hQ0 : ∀ q : Bool, (toIntegers M Lb (pieceRow false Z 0 0 1) 24 (some 24) q false).intNorm = float64Zero := fun q => by
    simp [toIntegers, rowExpOf, hrnorm, hrrho, hz_mu _ hpow24_fin, hz_au]
  have hbef0 : FI.before M Lb 0 0 = Z.entry 0 0 := by
    have hda0 : diagAdd M Lb (float64Zero, float64Zero) float64Zero float64One = (float64Zero, float64Zero) := by
      simp [diagAdd, (mul_rn_z M float64One trivial).2, sumExact, hz_a, hz_s, ha_rd0]
    simp only [FrontInput.before, FrontInput.raisedZero, diagAddMat, Elim.beforeEntry, hFI_V0]
    simp [FrontInput.elim, piecesOf, Elim.afterPieces, FI, Z, PairMat.entry, zeroVec, hda0]
  have hFI_rb : ∀ i, i < 1 → fLe (FI.rowBound M Lb i) float64One ∧ (FI.rowBound M Lb i).IsFin := by
    intro i hi; obtain rfl : i = 0 := by omega
    have hres0 : FI.residual M Lb 0 0 0 = float64Zero := by
      rw [FrontInput.residual, if_pos (by decide : 0 < FI.k), Elim.residualEntry, hF0, hbef0]
      simpa [Elim.blockOf, piecesOf, Elim.candInts, Elim.rightResidues, FrontInput.elim, FI, Z] using (hcrt0 _ _ (hQ0 true) (hQ0 true) rfl rfl).2
    have h104 := RoundingBallsAux.isFloat64_zpow (-104) (by norm_num) (by norm_num); have h103 := RoundingBallsAux.isFloat64_zpow (-103) (by norm_num) (by norm_num)
    have h30 := isFloat64_one_add_zpow (-30) (by norm_num) (by norm_num); have h51 := isFloat64_one_add_zpow (-51) (by norm_num) (by norm_num)
    have h2 : IsFloat64 (2 : ℝ) := by simpa using RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)
    have hrounds : FI.rounds M = 1 := by simp [FrontInput.rounds, roundsOf, FI]
    have heta : FI.eta M = .finite ((2 : ℝ) ^ (-104 : ℤ)) h104 := by
      simp only [FrontInput.eta, hrounds, show FI.nAdd = 0 from rfl, Nat.mul_zero, add_zero, Nat.cast_one, lit_exact M h1, f64, dif_pos h104]
      exact (mul_rn_one M (.finite _ h104) trivial).1
    have hrb : FI.rowBound M Lb 0 = M.mul_rn (.finite ((2 : ℝ) ^ (-103 : ℤ)) h103) sumFactor := by
      have hm2 : M.mul_rn (.finite ((2 : ℝ) ^ (-104 : ℤ)) h104) (.finite 2 h2) = .finite ((2 : ℝ) ^ (-103 : ℤ)) h103 := by
        rw [M.mul_rn_eq]; dsimp only [ieeeMul]; rw [show (2 : ℝ) ^ (-104 : ℤ) * 2 = (2 : ℝ) ^ (-103 : ℤ) by norm_num]; exact roundRN_exact M h103
      have hpr0 : ∀ (hi : Words) (lo : Option Words), hi 0 0 0 = float64Zero →
          (match lo with | none => True | some L => L 0 0 0 = float64Zero) →
          ∀ bx, absPartRow M false hi lo 1 none (some 0) bx 0 = float64Zero := fun hi lo hhi hlo bx => by
        unfold absPartRow; split_ifs
        · rfl
        · have hw : ∀ w, warpSumRU M (fun lane => M.mul_ru (absEntry M false hi lo (some 0) 1 0 (bx * 256 + 32 * w + lane))
              (if bx * 256 + 32 * w + lane < 1 then weightOr1 none (bx * 256 + 32 * w + lane) else float64Zero)) 0 = float64Zero :=
            fun w => hwarp0 _ (fun lane => by
              by_cases hj : bx * 256 + 32 * w + lane = 0
              · obtain ⟨rfl, rfl, rfl⟩ : bx = 0 ∧ w = 0 ∧ lane = 0 := by omega
                cases lo with
                | none => simp [absEntry, absStored, weightOr1, hhi, habs0, hz_mu float64One trivial]
                | some L => simp [absEntry, absStored, weightOr1, hhi, hlo, habs0, hz_au, hz_mu float64One trivial]
              · simp [absEntry, absStored, show ¬ (bx * 256 + 32 * w + lane < 1) by omega, hz_mu float64Zero trivial]) 0
          simp only [hw]; exact hfold_au _
      have hpc0 : ∀ (hi : Words) (lo : Option Words) b, absPartCol M false hi lo 1 1 none (some 0) b 0 = float64Zero := fun hi lo b => by
        unfold absPartCol; split_ifs <;> [rfl; cases b with | zero => simp [List.range_one] | succ b' => simp [show min 64 (1 - (b' + 1) * 64) = 0 by omega]]
      have hres_eq : FI.resid M Lb 0 = float64Zero := by
        have htc : List.toChunks (FI.panelStep M) ([] : List ℕ) = [] := by rcases Nat.exists_eq_succ_of_ne_zero (show FI.panelStep M ≠ 0 by unfold FrontInput.panelStep; omega) with ⟨m, hm⟩; rw [hm]; simp [List.toChunks]
        unfold FrontInput.resid; simp only [sumsFirst, blocksOf, show FI.cx = false from rfl, show FI.n = 1 from rfl, show FI.k = 1 from rfl, show FI.block = 256 from rfl, show (1 : ℕ) - 0 = 1 by rfl, show (1 : ℕ) ≤ 256 by norm_num, if_true, List.foldl_cons, List.foldl_nil, addPanelSame, show rowRange 0 1 = [0] from rfl, show rowRange 1 1 = [] from rfl, htc, addSquare, addColSums, addRowSums, show placeOf [0] 0 = some 0 from rfl, List.length_singleton, Nat.sub_zero, show (0 : ℕ) ≤ 0 ∧ (0 : ℕ) < 1 by norm_num, and_self, if_true, absSumsCol, absSumsRow, show ceilDiv 1 64 = 1 by decide, show ceilDiv 1 256 = 1 by decide, List.range_one, hpc0, zeroVec, hz_au]; rw [hpr0 (fun i j c => FI.residual M Lb ([0].getD i 0) (0 + j) c) none hres0 trivial, hz_au, hz_au]
      have hmag_eq : FI.magnitude M Lb 0 = float64Zero := by
        rw [FrontInput.magnitude]; dsimp only; rw [if_pos (rfl : FI.n = FI.k), FrontInput.magnitudeP, if_pos (by decide : 0 < FI.k), hFI_sh]; simp only [show FI.cx = false from rfl, show FI.k = 1 from rfl, absSumsSame, absSumsCol, absSumsRow, show ceilDiv 1 64 = 1 by decide, show ceilDiv 1 256 = 1 by decide, List.range_one, List.foldl_cons, List.foldl_nil, hpc0, hpr0 Z.hi (some Z.lo) rfl rfl, zeroVec, hz_au]
      simp only [FrontInput.rowBound, hres_eq, hmag_eq, heta, hrounds, show FI.n = 1 from rfl, show ((1 + 1) * 1 : ℕ) = 2 from rfl, Nat.cast_ofNat, (mul_rn_z M (f64 (1 + (2 : ℝ) ^ (-51 : ℤ))) (by rw [f64, dif_pos h51]; trivial)).1, lit_exact M h2, (add_rn_z M (.finite 2 h2) trivial).1, hm2, (add_rn_z M (.finite _ h103) trivial).1]
    rw [hrb]
    have hlt1 : M.rn ((2 : ℝ) ^ (-103 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ))) ≤ 1 := by
      have hx : (2 : ℝ) ^ (-103 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ)) < 1 / 2 := by norm_num
      have h := (abs_le.mp (M.rn_nearest ((2 : ℝ) ^ (-103 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ))) (1 / 2) (by simpa using (RoundingBallsAux.isFloat64_zpow (-1) (by norm_num) (by norm_num)).1))).2; rw [abs_of_pos (sub_pos.mpr hx)] at h; exact ((sub_le_iff_le_add.mp h).trans_eq (sub_add_cancel _ _)).trans (by norm_num)
    have hnn : 0 ≤ M.rn ((2 : ℝ) ^ (-103 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
      have hx : (0 : ℝ) < (2 : ℝ) ^ (-103 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ)) := by norm_num
      have h := (abs_le.mp (M.rn_nearest ((2 : ℝ) ^ (-103 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ))) 0 h0.1)).1; rw [zero_sub, abs_neg, abs_of_pos hx] at h; linarith
    have hmax : |M.rn ((2 : ℝ) ^ (-103 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ)))| ≤ omegaMax := by
      rw [abs_of_nonneg hnn]; exact hlt1.trans (by simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] using h1.2)
    have hval : M.mul_rn (.finite ((2 : ℝ) ^ (-103 : ℤ)) h103) sumFactor = .finite (M.rn ((2 : ℝ) ^ (-103 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ)))) ⟨M.rn_mem _, hmax⟩ := by
      rw [M.mul_rn_eq]; simp only [sumFactor, f64, dif_pos h30, ieeeMul, roundRNVal, dif_pos hmax]
    rw [hval]; exact ⟨hlt1, trivial⟩
  refine ⟨⟨scaleMatNoReport_e0 M _ _ A1 (fun i j ⟨hji, hi⟩ => by dsimp only [FI] at hi; rcases (show i = 0 ∧ j = 0 by omega) with ⟨rfl, rfl⟩; simp [hFI_e1]) (fun i j ⟨hji, hi⟩ => by
      dsimp only [FI] at hi; rcases (show i = 0 ∧ j = 0 by omega) with ⟨rfl, rfl⟩
      simpa [A1, habs1] using lit_gt_one M ((show (2 : ℝ) ≤ 10 by norm_num).trans (le_self_pow₀ (by norm_num) (by norm_num))) (pow10_le_pow2_1000 le_rfl))
      (fun _ _ _ => trivial),
    by rw [hFI_sh]; exact scaleMatNoReport_e0 M _ _ Z (fun _ _ h => by dsimp only [FI] at h; omega) (fun _ _ h => by dsimp only [FI] at h; omega) (fun _ _ _ => trivial), ?_,
    fun _ _ h1 h2 h3 => by dsimp only [FI] at h1 h3; omega, by norm_num [FI], by norm_num [FI], by rw [show FI.rounds M = 1 by simp [FrontInput.rounds, roundsOf, FI]]; norm_num⟩,
    ⟨fun i hi => (hFI_rb i hi).1, fun i hi => (hFI_rb i hi).2, fun _ _ h => by dsimp only [FI] at h; omega⟩⟩
  intro i j hj hji hi; dsimp only [FI] at hj hi; rcases (show i = 0 ∧ j = 0 by omega) with ⟨rfl, rfl⟩
  rw [if_pos (by decide : 0 < FI.k)]
  refine ⟨by simp [Elim.PiecesNoReport, piecesOf, FrontInput.elim, FI],
    by simpa [FrontInput.elim, Elim.blockOf, piecesOf, FI, Z] using hto,
    by rw [hF0]; simpa [FrontInput.elim, Elim.blockOf, piecesOf, FI, Z] using hto,
    by rw [Elim.readInts, hF0]; simp only [toIntegers, rowExpOf, FrontInput.elim, Elim.blockOf, piecesOf, show FI.cx = false from rfl, show FI.bits = 24 from rfl, show FI.block = 256 from rfl, show FI.k = 1 from rfl, Nat.sub_zero, show (1 : ℕ) ≤ 256 by norm_num, if_true, List.getLast?_singleton, Option.getD_some, Nat.cast_ofNat, hrnorm, hrrho, hz_mu _ hpowm24_fin]; simp [fEq, float64Zero],
    fun c hc => by
      rcases (show c = 0 by simp [nParts, FrontInput.elim, FI] at hc; omega) with rfl; rw [Elim.residualEntry, hF0, hbef0]
      simpa [FrontInput.elim, Elim.blockOf, piecesOf, Elim.candInts, Elim.rightResidues, FI, Z] using
        (hcrt0 _ _ (hQ0 true) (hQ0 true) rfl rfl).1⟩
end NSOrbit.Rnd2aDefs
