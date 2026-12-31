import NSOrbit.Statements.Rnd2aDefsB

open scoped BigOperators Classical
namespace NSOrbit.Rnd2aDefs

structure LeafBlock where
  m : ℕ
  place : ℕ → ℕ
  hi : Words
  lo : Option Words

structure StoredForm where
  m : ℕ
  place : ℕ → ℕ
  N : ℕ → ℕ → ℕ → ℤ
  expo : ℕ → ℤ
  sur : ℕ → Float64Val
  diag : ℕ → Float64Val
  rowmax : ℕ → Float64Val

noncomputable def wordsToPair (M : ArithModel) (N : ℤ) : Float64Val × Float64Val :=
  let q : ℤ := N / (2 : ℤ) ^ 32
  let H : ℤ := q / (2 : ℤ) ^ 11
  let R : ℤ := (q % (2 : ℤ) ^ 11) * (2 : ℤ) ^ 32 + N % (2 : ℤ) ^ 32
  sumExact M (M.mul_rn (f64 (H : ℝ)) (pow2i 43)) (f64 (R : ℝ))

def StoredForm.exponent (S : StoredForm) (e : ℕ → ℤ) (r s : ℕ) : ℤ := (S.expo r - e (S.place r)) - 92 + (S.expo s - e (S.place s))

noncomputable def StoredForm.pair (M : ArithModel) (S : StoredForm) (e : ℕ → ℤ) (r s c : ℕ) : Float64Val × Float64Val :=
  let E := S.exponent e r s; let f := pow2i (if E < -700 ∨ E > 600 then 0 else E); let xy := wordsToPair M (S.N r s c)
  (M.mul_rn xy.1 f, M.mul_rn xy.2 f)

def LeafBlock.exponent (B : LeafBlock) (pe : ℕ → ℤ) (r s : ℕ) : ℤ := -pe (B.place r) + -pe (B.place s)

noncomputable def LeafBlock.pair (M : ArithModel) (B : LeafBlock) (pe : ℕ → ℤ) (r s c : ℕ) : Float64Val × Float64Val :=
  let E := B.exponent pe r s; let f := pow2i (if E < -600 ∨ E > 600 then 0 else E)
  let g := if c = 1 ∧ B.place r < B.place s then f.neg else f
  (M.mul_rn (B.hi r s c) g, M.mul_rn (match B.lo with | none => float64Zero | some l => l r s c) g)

inductive FrontPart where | leaf (B : LeafBlock) | form (S : StoredForm)

noncomputable def FrontPart.terms (M : ArithModel) (p : FrontPart) (e : ℕ → ℤ) (i j : ℕ) : List PairEntry :=
  match p with
  | .leaf B => (((List.range B.m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)).filter
      fun rs => max (B.place rs.1) (B.place rs.2) = i ∧ min (B.place rs.1) (B.place rs.2) = j).map
        fun rs c => B.pair M e rs.1 rs.2 c
  | .form S => (((List.range S.m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)).filter
      fun rs => S.place rs.1 = i ∧ S.place rs.2 = j).map fun rs c => S.pair M e rs.1 rs.2 c

noncomputable def addTerm (M : ArithModel) (cx : Bool) (V t : PairEntry) : PairEntry × Float64Val :=
  (fun c => extendAdd M (V c).1 (V c).2 (t c).1 (t c).2,
   (List.range (nParts cx)).foldl (fun s c => M.add_ru s (M.add_ru (V c).1.abs (t c).1.abs)) float64Zero)

noncomputable def assembleEntry (M : ArithModel) (cx : Bool) (parts : List FrontPart) (e : ℕ → ℤ) (i j : ℕ) :
    PairEntry × List Float64Val :=
  (parts.flatMap fun p => p.terms M e i j).foldl
    (fun st t => ((addTerm M cx st.1 t).1, st.2 ++ [(addTerm M cx st.1 t).2])) (zeroEntry, [])

noncomputable def raiseMax (m v : Float64Val) : Float64Val := if fLt m v then v else m

noncomputable def assembleMax (M : ArithModel) (cx : Bool) (parts : List FrontPart) (e : ℕ → ℤ)
    (c0 c1 i : ℕ) (old : Float64Val) : Float64Val :=
  (((List.range (i + 1)).filter fun j => c0 ≤ j ∧ j < c1).flatMap fun j => (assembleEntry M cx parts e i j).2).foldl
    raiseMax old

noncomputable def pendingSurplus (M : ArithModel) (forms : List StoredForm) (e : ℕ → ℤ) (i : ℕ) : Float64Val :=
  let p := forms.foldl (fun p S => match (List.range S.m).find? fun r => S.place r = i with
    | none => p
    | some r => M.add_rn p (M.mul_rn (S.sur r) (exactPow2 (2 * (S.expo r - e i))))) float64Zero
  M.add_rn (M.mul_rn p sumFactor) (f64 ((2 : ℝ) ^ (-900 : ℤ)))

noncomputable def assembled (M : ArithModel) (cx : Bool) (parts : List FrontPart) (e : ℕ → ℤ) : PairMat :=
  ⟨fun i j c => ((assembleEntry M cx parts e i j).1 c).1, fun i j c => ((assembleEntry M cx parts e i j).1 c).2⟩

def PartsOK (cx : Bool) (n : ℕ) (parts : List FrontPart) : Prop :=
  ∀ p ∈ parts, match p with
    | .leaf B => (∀ r < B.m, B.place r < n) ∧ (∀ r < B.m, ∀ s < B.m, B.place r = B.place s → r = s)
    | .form S => (∀ r < S.m, S.place r < n) ∧ (∀ r < S.m, ∀ s < r, S.place s < S.place r) ∧
        (∀ r < S.m, ∀ s ≤ r, ∀ c < nParts cx, |S.N r s c| ≤ (2 : ℤ) ^ 95) ∧
        (∀ r < S.m, S.N r r 1 = 0) ∧ (∀ r < S.m, ∃ x hx, S.sur r = .finite x hx ∧ 0 ≤ x)

noncomputable def packV (M : ArithModel) (s : ℤ) (p : Float64Val × Float64Val) : ℤ :=
  u128 ((nearestInt128 M p.1 (pow2i s)).v + (nearestInt128 M p.2 (pow2i s)).v)

noncomputable def packN (M : ArithModel) (s : ℤ) (p : Float64Val × Float64Val) : ℤ :=
  (nearestInt128 M p.1 (pow2i s)).n + (nearestInt128 M p.2 (pow2i s)).n

def PackNoReport (M : ArithModel) (s bits : ℤ) (needExact : Bool) (p : Float64Val × Float64Val) : Prop :=
  let a := nearestInt128 M p.1 (pow2i s); let b := nearestInt128 M p.2 (pow2i s)
  fLe a.y.abs (pow2i bits) ∧ fLe b.y.abs (M.mul_rn (pow2i bits) (f64 (1 / 2))) ∧
  (needExact = true → fEq a.rest float64Zero ∧ fEq b.rest float64Zero)

def negateWords (u : ℕ) : ℕ := (2 ^ 96 - u) % 2 ^ 96

noncomputable def packedResidues (M : ArithModel) (P : ModuliPlan) (bits : ℕ) (F : PairMat)
    (i p K : ℕ) (conj : Bool) : ResidueRow := fun m k =>
  let word : ℕ → ℕ → ℕ := fun c t =>
    if k < K then
      let u := ∑ t' ∈ Finset.range 3, offsetWord 3 (packV M bits (F.entry i (p + k) c)) t' * 2 ^ (32 * t')
      (if P.cplx ∧ c = 1 ∧ conj then negateWords u else u) / 2 ^ (32 * t) % 2 ^ 32
    else offsetWord 3 0 t
  emitResidues P 3 m (word 0) (word 1)

noncomputable def reconstructEntry (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (b : ℕ)
    (res : ℕ → ℕ → ℕ) (C : PairEntry) (c : ℕ) : CrtOut :=
  crtFinish M Lb P (accumulateDigits M P res (decide (c = 1)))
    (M.mul_ru (pow2i (2 * (b : ℤ))) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
    (M.mul_rn minusOne (pow2i (-(b : ℤ)))) (pow2i (-(b : ℤ))) (C c).1 (C c).2

structure PackedInput where
  cx : Bool
  n : ℕ
  k : ℕ
  forms : List StoredForm
  ids : ℕ → ℕ
  cards : ℕ
  bits : ℕ
  delta : Float64Val
  block : ℕ
  w : ℕ
  rowsPivot : ℕ
  rowsX : ℕ
  marginPivot : ℤ
  marginRows : ℤ
  col : ℕ → Prop
  plan : ModuliPlan
  cand : PairMat
  negOf : ℕ → ℕ
  est : ℕ → Float64Val

namespace PackedInput
variable (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput)

def Require : Prop :=
  0 < I.block ∧ 0 < I.w ∧ I.w % I.block = 0 ∧ I.w ≤ 131056 ∧ I.w ≤ I.rowsPivot ∧ 0 < I.rowsX ∧ 0 < I.cards ∧
  1 ≤ I.k ∧ I.k ≤ I.n ∧ I.bits ≤ 92 ∧
  moduliPlan (2 * I.bits) I.cx = some I.plan ∧ I.plan.Tests ∧ 4 ≤ I.plan.nDigits ∧ I.plan.nDigits ≤ 6 ∧
  PartsOK I.cx I.n (I.forms.map FrontPart.form)

def owner (i : ℕ) : ℕ := I.ids i / 32 % I.cards

def nChunks : ℕ := ceilDiv I.k I.w
def lo (J : ℕ) : ℕ := J * I.w
def hi (J : ℕ) : ℕ := min I.k (J * I.w + I.w)

def pivotPasses (g J : ℕ) : List (List ℕ) := ((rowRange (I.lo J) I.k).filter fun i => I.owner i = g).toChunks I.rowsPivot
def restPasses (g : ℕ) : List (List ℕ) := ((rowRange I.k I.n).filter fun i => I.owner i = g).toChunks I.rowsX

noncomputable def top (i : ℕ) : ℤ :=
  let t := I.forms.foldl (fun t S => match (List.range S.m).find? fun r => S.place r = i with
    | none => t
    | some r => max t (if fLt float64Zero (S.rowmax r) then
        S.expo r + (pow2Exponent (M.mul_rn (S.rowmax r) (f64 (1 + (2 : ℝ) ^ (-9 : ℤ)))) + 1) / 2
      else -10 ^ 6)) (-10 ^ 6 : ℤ)
  if -10 ^ 6 < t then t else 0

noncomputable def diagSum (i : ℕ) : Float64Val :=
  I.forms.foldl (fun d S => match (List.range S.m).find? fun r => S.place r = i with
    | none => d
    | some r => M.add_rn d (M.mul_rn (M.sub_rn (S.diag r) (S.sur r)) (exactPow2 (2 * (S.expo r - I.top M i)))))
    float64Zero

noncomputable def e1 (i : ℕ) : ℤ :=
  if i < I.k then
    let x := pow2Exponent (M.mul_rn (M.sqrt_rn (I.diagSum M i).abs) (f64 (1 + (2 : ℝ) ^ (-9 : ℤ))))
    I.top M i + ((if I.col i then max x 0 else x) + I.marginPivot)
  else I.top M i
noncomputable def e2 (i : ℕ) : ℤ := if i < I.k then 0 else max (pow2Exponent (I.est i) + I.marginRows) 0
noncomputable def e (i : ℕ) : ℤ := I.e1 M i + I.e2 i

noncomputable def pending1 (i : ℕ) : Float64Val := pendingSurplus M I.forms (I.e1 M) i
noncomputable def pending (i : ℕ) : Float64Val := pendingSurplus M I.forms (I.e M) i

noncomputable def shift (i : ℕ) : Float64Val := M.add_rn (I.pending1 M i) I.delta

noncomputable def V0 : PairMat :=
  let parts := I.forms.map FrontPart.form
  let P := diagAddMat M Lb (fun i => i < I.k) (I.shift M) minusOne (assembled M I.cx parts (I.e1 M))
  let X := scaleMat M (fun i j => I.k ≤ i ∧ i < I.n ∧ j < I.k) (fun i _ => -I.e2 i) P
  let Q := diagAddMat M Lb (fun i => I.k ≤ i ∧ i < I.n) (I.pending M) minusOne (assembled M I.cx parts (I.e M))
  ⟨fun i j c => if j < I.k then X.hi i j c else Q.hi i j c,
   fun i j c => if j < I.k then X.lo i j c else Q.lo i j c⟩

def neg : List ℕ :=
  (List.range I.nChunks).flatMap fun J =>
    (blocksOf I.block (I.hi J - I.lo J) (I.lo J) (I.hi J)).flatMap fun b => rowRange (b.2 - I.negOf b.1) b.2

noncomputable def sign (c : ℕ) : ℝ := if c ∈ I.neg then -1 else 1

def elim : Elim := ⟨I.cx, I.bits, I.plan, I.block, cutFC, I.neg, I.cand, false⟩

noncomputable def F : PairMat :=
  ⟨fun i j c => (I.elim.factorWords M Lb (I.lo (j / I.w)) (I.hi (j / I.w))).hi i j c,
   fun i j c => (I.elim.factorWords M Lb (I.lo (j / I.w)) (I.hi (j / I.w))).lo i j c⟩

noncomputable def leftResidues (i J cq : ℕ) : ResidueRow :=
  if I.k ≤ i ∧ J < I.nChunks then (I.elim.readInts M Lb (I.F M Lb) i (I.lo cq) (I.hi cq) false).residues I.plan
  else packedResidues M I.plan I.bits (I.F M Lb) i (I.lo cq) (I.hi cq - I.lo cq) false

noncomputable def accumulated (i j J m c : ℕ) : ℕ :=
  residueSum (I.plan.modulus m) ((List.range J).map fun cq =>
    let K := I.hi cq - I.lo cq
    let y := negateColumns I.neg (I.lo cq) K (packedResidues M I.plan I.bits (I.F M Lb) j (I.lo cq) K I.cx)
    (List.range (padded128 K)).map fun k => ((I.leftResidues M Lb i J cq m k).getD c 0, (y m k).getD c 0))

noncomputable def reconstructed (i j J c : ℕ) : CrtOut :=
  reconstructEntry M Lb I.plan I.bits (I.accumulated M Lb i j J) ((I.V0 M Lb).entry i j) c

noncomputable def chunkStart (J : ℕ) : PairMat :=
  if J = 0 then I.V0 M Lb
  else ⟨fun i j c => (I.reconstructed M Lb i j J c).outHi, fun i j c => (I.reconstructed M Lb i j J c).outLo⟩

noncomputable def residual (J : ℕ) : Words :=
  I.elim.residualWord M Lb (fun i j => I.elim.beforeEntry M Lb (I.chunkStart M Lb J) (I.lo J) (I.hi J) i j)
    (I.lo J) (I.hi J)

noncomputable def C : PairMat :=
  ⟨fun i j c => (I.reconstructed M Lb i j I.nChunks c).outHi,
   fun i j c => (I.reconstructed M Lb i j I.nChunks c).outLo⟩

noncomputable def addPass (rows : List ℕ) (J : ℕ) (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) :
    (ℕ → Float64Val) × (ℕ → Float64Val) :=
  sumsRows M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J) rows rs

noncomputable def addAtRows (rows : List ℕ) (r rl : ℕ → Float64Val) : ℕ → Float64Val := fun x => if x ∈ rows then M.add_rn (r x) (rl x) else r x

noncomputable def rPivot (g : ℕ) : ℕ → Float64Val :=
  (List.range I.nChunks).foldl (fun r J =>
    let r := if g = 0 then sumsFirst M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J) r else r
    (I.pivotPasses g J).foldl (fun r pass =>
      let rows := pass.filter fun i => I.hi J ≤ i
      if rows = [] then r
      else let rs := I.addPass M Lb rows J (zeroVec, r); addAtRows M rows rs.2 rs.1) r) zeroVec

noncomputable def rCard (g : ℕ) : ℕ → Float64Val :=
  (I.restPasses g).foldl (fun r rows =>
    let rs := (List.range I.nChunks).foldl (fun rs J => I.addPass M Lb rows J rs) (zeroVec, r)
    addAtRows M rows rs.2 rs.1) (I.rPivot M Lb g)

noncomputable def rAll (site i : ℕ) : Float64Val :=
  if I.cards = 1 then I.rCard M Lb 0 i else cardSum Lb site I.cards fun g => I.rCard M Lb g i

noncomputable def normSq (i : ℕ) (b : ℕ × ℕ) : Float64Val :=
  let x := (I.elim.candInts M Lb i b.1 b.2).intNorm
  M.mul_rn x x

noncomputable def q (i : ℕ) : Float64Val :=
  (List.range I.nChunks).foldl (fun q J =>
    let bs := blocksOf I.block (I.hi J - I.lo J) (I.lo J) (I.hi J)
    if i < I.lo J then q
    else if i < I.hi J then
      M.add_rn q ((bs.filter fun b => b.1 ≤ i).foldl (fun qd b => M.add_rn qd (I.normSq M Lb i b)) float64Zero)
    else bs.foldl (fun q b => M.add_rn q (I.normSq M Lb i b)) q) float64Zero

noncomputable def amax (i : ℕ) : Float64Val :=
  let parts := I.forms.map FrontPart.form
  let a := assembleMax M I.cx parts (I.e1 M) 0 I.k i float64Zero
  if i < I.k then a
  else raiseMax (M.mul_rn a (exactPow2 (-I.e2 i))) (assembleMax M I.cx parts (I.e M) I.k I.n i float64Zero)

def rounds : ℕ := (List.range I.nChunks).foldl (fun m J => max m (1 + roundsOf cutFC I.block (I.hi J - I.lo J) (I.lo J) (I.hi J))) 1

noncomputable def apriori : Float64Val :=
  M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (f64 ((2 : ℝ) ^ (-104 : ℤ)))
    (lit M ((I.rounds + I.forms.length + 1 : ℕ) : ℝ))) (f64 10)) (f64 (nParts I.cx : ℝ))) (lit M (I.n : ℝ))

noncomputable def sur (site i : ℕ) : Float64Val :=
  M.mul_rn (M.add_rn (M.mul_rn (I.rAll M Lb site i) (f64 (1 + (2 : ℝ) ^ (-51 : ℤ)))) (I.apriori M)) sumFactor

def NoReport : Prop :=
  ScaleMatNoReport M I.cx (fun i j => I.k ≤ i ∧ i < I.n ∧ j < I.k) (fun i _ => -I.e2 i)
    (assembled M I.cx (I.forms.map FrontPart.form) (I.e1 M)) ∧
  (∀ i j, j < I.k → (I.elim.blockOf (I.lo (j / I.w)) (I.hi (j / I.w)) j).1 ≤ i → i < I.n →
    (j ≤ i → (∀ c < nParts I.cx, 0 < j / I.w → ¬ (I.reconstructed M Lb i j (j / I.w) c).fail) ∧
      I.elim.EntryNoReport M Lb (I.chunkStart M Lb (j / I.w)) (I.lo (j / I.w)) (I.hi (j / I.w)) i j) ∧
    ∀ c < nParts I.cx, PackNoReport M I.bits I.bits true ((I.F M Lb).entry i j c)) ∧
  (∀ i J, I.k ≤ i → i < I.n → J + 1 < I.nChunks →
    ToIntegersNoReport M Lb (pieceRow I.cx (I.F M Lb) i (I.lo J) (I.hi J)) I.bits (some I.bits) ∧
    fEq (I.elim.readInts M Lb (I.F M Lb) i (I.lo J) (I.hi J) false).rest float64Zero) ∧
  (∀ i j, I.k ≤ j → j ≤ i → i < I.n → ∀ c < nParts I.cx,
    ¬ (I.reconstructed M Lb i j I.nChunks c).fail ∧ PackNoReport M 92 94 false ((I.C M Lb).entry i j c)) ∧
  (∀ i < I.n, fLe (M.mul_rn (I.q M Lb i) sumFactor) (f64 ((4 : ℝ) ^ I.bits)) ∧
    fLe (I.amax M i) (f64 (8 * (nParts I.cx : ℝ))))

def ExponentsRight : Prop :=
  ∀ S ∈ I.forms, ∀ r s, s ≤ r → r < S.m → (∃ c < nParts I.cx, S.N r s c ≠ 0) →
    let E := if S.place s < I.k then S.exponent (I.e1 M) r s else S.exponent (I.e M) r s;
    -700 ≤ E ∧ E ≤ 600

def Accepted (site : ℕ) : Prop :=
  (∀ i < I.k, fLt (I.sur M Lb site i) I.delta) ∧ ∀ i < I.n, (I.sur M Lb site i).IsFin

noncomputable def rowmax (x : ℕ) : Float64Val :=
  ((rowRange I.k I.n).flatMap fun t => (List.range (nParts I.cx)).map fun c =>
    if t ≤ x then ((I.C M Lb).hi x t c).abs else ((I.C M Lb).hi t x c).abs).foldl raiseMax float64Zero

noncomputable def complement (site : ℕ) : StoredForm where
  m := I.n - I.k
  place := fun a => I.k + a
  N := fun a b c => packN M 92 ((I.C M Lb).entry (I.k + a) (I.k + b) c)
  expo := fun a => I.e M (I.k + a)
  sur := fun a => M.mul_rn (M.add_rn (I.sur M Lb site (I.k + a))
    (M.mul_rn (lit M (((I.n - I.k) * nParts I.cx : ℕ) : ℝ)) (f64 ((2 : ℝ) ^ (-92 : ℤ))))) sumFactor
  diag := fun a => (I.C M Lb).hi (I.k + a) (I.k + a) 0
  rowmax := fun a => M.add_rn (M.mul_rn (M.mul_rn (I.rowmax M Lb (I.k + a)) (f64 (nParts I.cx : ℝ)))
    (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
    (if fLt float64Zero (I.rowmax M Lb (I.k + a)) then f64 ((2 : ℝ) ^ (-92 : ℤ)) else float64Zero)

def nNeg : ℕ := I.neg.length
end PackedInput

inductive FaultKind where | surplus | faultWord | other deriving DecidableEq
structure Attempt where
  shift : Float64Val
  margin : ℤ

noncomputable def nextAttempt (M : ArithModel) (delta : Float64Val) (a : Attempt) (kind : FaultKind) : Option Attempt :=
  if kind = .surplus ∧ fLt a.shift (M.mul_rn (lit M 1000) delta) then some ⟨M.mul_rn a.shift (f64 100), a.margin - 3 + 3⟩
  else if 19 ≤ a.margin ∨ kind ≠ .faultWord then none
  else some ⟨a.shift, a.margin + 3⟩

structure FrontState (Parts : Type) where
  parts : Parts
  words : ℕ × ℕ

noncomputable def attempts {Parts Result : Type} (M : ArithModel) (delta : Float64Val)
    (body : FrontState Parts → Attempt → Except FaultKind Result × (ℕ × ℕ)) :
    ℕ → FrontState Parts → Attempt → Option (FrontState Parts × Attempt × Result)
  | 0, _, _ => none
  | fuel + 1, st, a =>
      match body st a with
      | (.ok res, _) => some (st, a, res)
      | (.error kind, _) => match nextAttempt M delta a kind with
          | none => none
          | some a' => attempts M delta body fuel ⟨st.parts, (0, 0)⟩ a'

private lemma rn_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.rn x = x :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [sub_self, abs_zero] using M.rn_nearest x x hx.1))
private lemma roundRN_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have h := rn_exact M hx; unfold roundRNVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma roundRU_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : roundRUVal M.ru M.ru_mem x = .finite x hx := by
  have h := le_antisymm (M.ru_least x x hx.1 le_rfl) (M.ru_ge x); unfold roundRUVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma isFloat64_nat {k : ℕ} (hk : k ≤ 2 ^ 53 - 1) : IsFloat64 (k : ℝ) := by
  have hle : |(k : ℤ)| ≤ (2 : ℤ) ^ 53 - 1 := by
    rw [abs_of_nonneg (Int.natCast_nonneg k), show (2 : ℤ) ^ 53 - 1 = ((2 ^ 53 - 1 : ℕ) : ℤ) by norm_num]; exact_mod_cast hk
  simpa using isFloat64_dyadic (k : ℤ) 0 hle (by norm_num) (by norm_num)
private lemma isFloat64_one_add_zpow (k : ℤ) (hk1 : -52 ≤ k) (hk2 : k ≤ -1) : IsFloat64 (1 + (2 : ℝ) ^ k) := by
  have h := isFloat64_dyadic ((2 : ℤ) ^ (-k).toNat + 1) k
    (by rw [abs_of_nonneg (by positivity)]; have : (2 : ℤ) ^ (-k).toNat ≤ 2 ^ 52 := pow_le_pow_right₀ (by norm_num) (by omega); omega) (by omega) (by omega)
  rwa [show (((2 : ℤ) ^ (-k).toNat + 1 : ℤ) : ℝ) * (2 : ℝ) ^ k = 1 + (2 : ℝ) ^ k by
    push_cast; rw [add_mul, one_mul, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp] at h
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
private lemma sub_rn_eq_f (M : ArithModel) {a b : ℝ} (ha : IsFloat64 a) (hb : IsFloat64 b) (hc : IsFloat64 (a - b)) :
    M.sub_rn (.finite a ha) (.finite b hb) = .finite (a - b) hc := by
  rw [M.sub_rn_eq]; simpa [ieeeAdd, Float64Val.neg, sub_eq_add_neg] using roundRN_exact M hc
private lemma rn_one_add_tiny (M : ArithModel) : M.rn (1 + (2 : ℝ) ^ (-900 : ℤ)) = 1 := by
  have h1 := RoundingBallsAux.isFloat64_one; have hp900 : (0 : ℝ) < (2 : ℝ) ^ (-900 : ℤ) := by positivity
  have hlt54 : (2 : ℝ) ^ (-900 : ℤ) < (2 : ℝ) ^ (-54 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  refine le_antisymm ?_ ?_
  · by_contra h; push Not at h; rcases M.rn_mem (1 + (2 : ℝ) ^ (-900 : ℤ)) with ⟨m, e, hm, _, heq⟩
    have hn := M.rn_nearest (1 + (2 : ℝ) ^ (-900 : ℤ)) 1 h1.1
    have hge : 1 + (2 : ℝ) ^ (-52 : ℤ) ≤ (m : ℝ) * (2 : ℝ) ^ e := by
      by_cases he : e ≤ -53
      · exfalso; linarith [heq ▸ h, mul_le_mul (by exact_mod_cast le_trans (le_abs_self m) hm : (m : ℝ) ≤ 2 ^ 53 - 1) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he) (by positivity) (by norm_num), show ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-53 : ℤ) < 1 by norm_num]
      · set k : ℤ := m * 2 ^ (e + 52).toNat
        have hk : (m : ℝ) * (2 : ℝ) ^ e = (k : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by simp only [k]; push_cast; rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; omega
        have hgt : (2 : ℤ) ^ 52 < k := by
          by_contra hk'; push Not at hk'
          linarith [mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 2 ^ 52 by exact_mod_cast hk') (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-52 : ℤ)),
            hk, heq ▸ h, show (2 : ℝ) ^ 52 * (2 : ℝ) ^ (-52 : ℤ) = 1 by norm_num]
        have : (2 ^ 52 + 1 : ℝ) ≤ k := by exact_mod_cast (by omega : (2 : ℤ) ^ 52 + 1 ≤ k)
        rw [hk]; linarith [show (2 ^ 52 + 1 : ℝ) * (2 : ℝ) ^ (-52 : ℤ) = 1 + (2 : ℝ) ^ (-52 : ℤ) by norm_num, mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-52 : ℤ))]
    rw [heq, abs_of_pos (by linarith [hlt54, show (2 : ℝ) ^ (-54 : ℤ) < (2 : ℝ) ^ (-52 : ℤ) by norm_num]), abs_of_neg (by linarith [hp900])] at hn
    linarith [hlt54, show 2 * (2 : ℝ) ^ (-54 : ℤ) < (2 : ℝ) ^ (-52 : ℤ) by norm_num]
  · by_contra h; push Not at h; rcases M.rn_mem (1 + (2 : ℝ) ^ (-900 : ℤ)) with ⟨m, e, hm, _, heq⟩
    have hn := M.rn_nearest (1 + (2 : ℝ) ^ (-900 : ℤ)) 1 h1.1
    rw [heq, abs_of_neg (by linarith [heq, hp900]), abs_of_neg (by linarith [hp900])] at hn
    by_cases he : e ≤ -54
    · linarith [mul_le_mul (by exact_mod_cast le_trans (le_abs_self m) hm : (m : ℝ) ≤ 2 ^ 53 - 1) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he) (by positivity) (by norm_num), show ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-54 : ℤ) < 1 by norm_num]
    · set k : ℤ := m * 2 ^ (e + 53).toNat
      have hk : (m : ℝ) * (2 : ℝ) ^ e = (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by simp only [k]; push_cast; rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; omega
      have hlt : k < (2 : ℤ) ^ 53 := by exact_mod_cast (show (k : ℝ) < ((2 : ℤ) ^ 53 : ℝ) by push_cast; linarith [hk ▸ heq ▸ h, show (1 : ℝ) = 2 ^ 53 * (2 : ℝ) ^ (-53 : ℤ) by norm_num])
      have : (k : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast (by omega : k ≤ (2 : ℤ) ^ 53 - 1)
      linarith [hk, show (2 ^ 53 - 1 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) < 1 by norm_num, mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-53 : ℤ))]
private def realMod25 : List ℕ :=
  [256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 217, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149]
private lemma realPlan180_eq : moduliPlan 180 false = some ⟨180, false, realMod25.map fun p => (p, 0)⟩ := by
  simp [moduliPlan, beq_iff_eq.mp (by decide +kernel : (chooseModuli 180 false == some (realMod25.map fun p => (p, 0))) = true)]
private lemma realMod25_tests :
    let P : ModuliPlan := ⟨180, false, realMod25.map fun p => (p, 0)⟩; P.Tests ∧ 4 ≤ P.nDigits ∧ P.nDigits ≤ 6 := by
  let L := realMod25.map fun p => (p, 0)
  have hfst : L.map Prod.fst = realMod25 := by simp [L, List.map_map, Function.comp_def]
  have hprod : (⟨180, false, L⟩ : ModuliPlan).product = realMod25.prod := by simp [ModuliPlan.product, hfst]
  have hpb : 2 ^ 189 + 2 ^ 169 ≤ realMod25.prod ∧ 2 ^ 114 ≤ realMod25.prod ∧ realMod25.prod < 2 ^ 228 := by
    rw [show realMod25.prod = 256 * 255 * 253 * 251 * 247 * 241 * 239 * 233 * 229 * 227 * 223 * 217 * 211 *
      199 * 197 * 193 * 191 * 181 * 179 * 173 * 167 * 163 * 157 * 151 * 149 by simp [realMod25]]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hcop : realMod25.Pairwise Nat.Coprime := by
    have hd : ∀ (a : ℕ) (l : List ℕ), (l.all fun b => Nat.gcd a b == 1) = true → ∀ b ∈ l, Nat.Coprime a b :=
      fun _ _ h b hb => by simpa [Nat.Coprime] using (List.all_eq_true.mp h) b hb
    unfold realMod25
    iterate 25 (apply List.Pairwise.cons; · apply hd; decide +kernel)
    exact List.Pairwise.nil
  have hdig : 4 ≤ (⟨180, false, L⟩ : ModuliPlan).nDigits ∧ (⟨180, false, L⟩ : ModuliPlan).nDigits ≤ 6 := by
    have hlo : 114 < Nat.size realMod25.prod := by by_contra h; push Not at h; exact absurd (Nat.size_le.mp h) (not_lt.mpr hpb.2.1)
    have hhi : Nat.size realMod25.prod ≤ 228 := Nat.size_le.mpr hpb.2.2
    simp only [ModuliPlan.nDigits, hprod, ceilDiv]; omega
  refine ⟨⟨by simpa [L, List.map_map, Function.comp_def] using hcop, fun x hx => ?_, by simp [ModuliPlan.nMod, realMod25], by rw [hprod]; exact hpb.1,
    by simpa [L, List.map_map, Function.comp_def] using (by norm_num [realMod25] : realMod25.sum < 2 ^ 15), le_trans hdig.2 (by norm_num)⟩, hdig.1, hdig.2⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact of_decide_eq_true (List.all_eq_true.mp (by rfl : (realMod25.all fun p => decide (p ≤ 256)) = true) p hp)

example : negateWords (2 ^ 95) = 2 ^ 95 ∧ negateWords 1 = 2 ^ 96 - 1 := by decide

example (M : ArithModel) :
    let P : ModuliPlan := ⟨180, false, realMod25.map fun p => (p, 0)⟩
    let Z : PairMat := ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero⟩
    let S : StoredForm := ⟨2, id, fun r s c => if r = 0 ∧ s = 0 ∧ c = 0 then (2 : ℤ) ^ 92 else 0,
      fun _ => 0, fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero⟩
    let PI : PackedInput := ⟨false, 2, 1, [S], id, 1, 90, float64One, 256, 256, 256, 256, 0, 0,
      fun _ => False, P, Z, fun _ => 0, fun _ => float64Zero⟩
    PI.Require ∧ PI.ExponentsRight M := by
  intro P Z S PI; have ht := realMod25_tests; have h0 := RoundingBallsAux.isFloat64_zero; have h1 := RoundingBallsAux.isFloat64_one
  have hpe0 : pow2Exponent float64Zero = 0 := by simp [pow2Exponent, float64Zero]
  have hf_eq : ∀ i, (List.range 2).find? (fun r => decide (r = i)) = if i < 2 then some i else none := fun i => by
    by_cases hi : i < 2; · interval_cases i <;> rfl
    · rw [if_neg hi, List.find?_eq_none]; intro r hr; simp only [List.mem_range] at hr; simp; omega
  have htop : ∀ i, PI.top M i = 0 := fun i => by
    have hlt0 : ¬ fLt float64Zero float64Zero := by simp [fLt, float64Zero]
    by_cases hi : i < 2 <;> simp [PackedInput.top, PI, S, hf_eq, hi, hlt0]
  have hds : ∀ i, PI.diagSum M i = float64Zero := fun i => by
    have hz_s : M.sub_rn float64Zero float64Zero = float64Zero := by simpa [float64Zero] using sub_rn_eq_f M h0 h0 (by simpa using h0)
    have h0f : (exactPow2 0).IsFin := by simp [exactPow2, f64, h1, Float64Val.IsFin]
    simp only [PackedInput.diagSum, PI, S, List.foldl_cons, List.foldl_nil, id_eq, hf_eq, htop i, sub_self, mul_zero]
    split_ifs <;> simp [hz_s, (mul_rn_z M _ h0f).1, (add_rn_z M float64Zero trivial).1]
  have he1 : ∀ i, PI.e1 M i = 0 := fun i => by
    have hsq : M.sqrt_rn float64Zero = float64Zero := by rw [M.sqrt_rn_eq]; simpa [float64Zero] using roundRN_exact M h0
    have h1p := isFloat64_one_add_zpow (-9) (by norm_num) (by norm_num)
    have h1pf : (f64 (1 + (2 : ℝ) ^ (-9 : ℤ))).IsFin := by rw [f64, dif_pos h1p]; trivial
    by_cases hi : i < 1
    · simp only [PackedInput.e1, PI, htop i, hds i, show float64Zero.abs = float64Zero by simp [Float64Val.abs, float64Zero], hsq, (mul_rn_z M _ h1pf).1, hpe0, hi, ↓reduceIte]; simp
    · simp [PackedInput.e1, PI, htop i, hi]
  have he : ∀ i, PI.e M i = 0 := fun i => by simp [PackedInput.e, he1 i, PackedInput.e2, PI, hpe0]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, realPlan180_eq, ht.1, ht.2.1, ht.2.2, fun p hp => ?_⟩, fun T hT r s _ _ _ => ?_⟩
  · rw [show p = FrontPart.form S by simpa [PI] using hp]
    exact ⟨fun r hr => hr, fun r _ s hs => hs, fun r _ s _ c _ => by dsimp [S]; split_ifs <;> norm_num, fun r _ => by simp [S], fun r _ => ⟨0, h0, rfl, le_rfl⟩⟩
  · rw [show T = S by simpa [PI] using hT]; simp only [StoredForm.exponent, S, he1, he]; split_ifs <;> norm_num

example (M : ArithModel) :
    PackNoReport M 92 94 false (float64One, float64Zero) ∧ PackNoReport M 92 94 true (float64Zero, float64Zero) := by
  have h0 := RoundingBallsAux.isFloat64_zero; have h92 := RoundingBallsAux.isFloat64_zpow 92 (by norm_num) (by norm_num); have h93 := RoundingBallsAux.isFloat64_zpow 93 (by norm_num) (by norm_num); have h94 := RoundingBallsAux.isFloat64_zpow 94 (by norm_num) (by norm_num)
  have hhalf : IsFloat64 (1 / 2 : ℝ) := by simpa using RoundingBallsAux.isFloat64_zpow (-1) (by norm_num) (by norm_num)
  have hp92 := pow2i_eq 92 (by norm_num) (by norm_num); have hp94 := pow2i_eq 94 (by norm_num) (by norm_num)
  have hbl : M.mul_rn (pow2i 94) (f64 (1 / 2)) = f64 ((2 : ℝ) ^ (93 : ℤ)) := by
    rw [hp94, f64, dif_pos hhalf, M.mul_rn_eq, ieeeMul, show (2 : ℝ) ^ (94 : ℤ) * (1 / 2 : ℝ) = (2 : ℝ) ^ (93 : ℤ) by norm_num, roundRN_exact M h93, f64, dif_pos h93]
  have hy1 : (nearestInt128 M float64One (pow2i 92)).y = f64 ((2 : ℝ) ^ (92 : ℤ)) := by
    have hq1 : M.mul_rn float64One (pow2i 92) = f64 ((2 : ℝ) ^ (92 : ℤ)) := by
      rw [hp92, M.mul_rn_eq]; simp only [float64One, ieeeMul, one_mul, roundRN_exact M h92]; rw [f64, dif_pos h92]
    have hrf1 : rintF (f64 ((2 : ℝ) ^ (92 : ℤ))) = f64 ((2 : ℝ) ^ (92 : ℤ)) := by
      rw [f64, dif_pos h92]; change f64 (rintZ ((2 : ℝ) ^ (92 : ℤ)) : ℝ) = .finite _ h92
      have : rintZ ((2 : ℝ) ^ (92 : ℤ)) = (2 : ℤ) ^ 92 := by
        rw [show (2 : ℝ) ^ (92 : ℤ) = (((2 : ℤ) ^ 92 : ℤ) : ℝ) by norm_num]; simp [rintZ, show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num]
      rw [this, show (((2 : ℤ) ^ 92 : ℤ) : ℝ) = (2 : ℝ) ^ (92 : ℤ) by norm_num, f64, dif_pos h92]
    have hnot : ¬ (fLt (f64 ((2 : ℝ) ^ (92 : ℤ))).abs (f64 ((2 : ℝ) ^ (-400 : ℤ))) ∧ ¬ fEq float64One float64Zero) := by
      rintro ⟨hlt, _⟩; rw [f64, dif_pos h92, f64, dif_pos (RoundingBallsAux.isFloat64_zpow (-400) (by norm_num) (by norm_num))] at hlt
      simp only [Float64Val.abs, fLt] at hlt; linarith [zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-400 : ℤ) ≤ 0), show (1 : ℝ) < |(2 : ℝ) ^ (92 : ℤ)| by norm_num]
    simp only [nearestInt128, hq1, hrf1, if_neg hnot]
  have hn0 : (nearestInt128 M float64Zero (pow2i 92)).y = float64Zero ∧ (nearestInt128 M float64Zero (pow2i 92)).rest = float64Zero := by
    have hz_s : M.sub_rn float64Zero float64Zero = float64Zero := by simpa [float64Zero] using sub_rn_eq_f M h0 h0 (by simpa using h0)
    have hnot0 : ¬ (fLt float64Zero.abs (f64 ((2 : ℝ) ^ (-400 : ℤ))) ∧ ¬ fEq float64Zero float64Zero) := by rintro ⟨_, hne⟩; exact hne (by simp [fEq, float64Zero])
    simp only [nearestInt128, (mul_rn_z M (pow2i 92) (by rw [hp92]; trivial)).1,
      show rintF float64Zero = float64Zero by simp [rintF, rintZ, float64Zero, f64, h0], hz_s, if_neg hnot0, and_self]
  exact ⟨⟨by rw [hy1, hp94, f64, dif_pos h92]; simp [Float64Val.abs, fLe]; norm_num,
      by rw [hn0.1, hbl, f64, dif_pos h93]; simp [Float64Val.abs, float64Zero, fLe], fun h => by simp at h⟩,
    ⟨by rw [hn0.1, hp94]; simp [Float64Val.abs, float64Zero, fLe],
      by rw [hn0.1, hbl, f64, dif_pos h93]; simp [Float64Val.abs, float64Zero, fLe],
      fun _ => ⟨by rw [hn0.2]; simp [fEq, float64Zero], by rw [hn0.2]; simp [fEq, float64Zero]⟩⟩⟩

example (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) :
    let P : ModuliPlan := ⟨180, false, []⟩; let Z : PairMat := ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero⟩
    let S : StoredForm := ⟨1, fun _ => 0, fun _ _ _ => (2 : ℤ) ^ 92, fun _ => 0, fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero⟩
    let PI : PackedInput := ⟨false, 1, 1, [S], id, 1, 90, float64One, 256, 256, 256, 256, 0, 0, fun _ => False, P, Z, fun _ => 0, fun _ => float64Zero⟩
    PI.Accepted M Lb 0 ∧
    (let body : FrontState Unit → Attempt → Except FaultKind ℕ × (ℕ × ℕ) :=
      fun _ a => if fLt float64One a.shift then (.ok 7, (0, 0)) else (.error .surplus, (0, 1))
     attempts M float64One body 2 ⟨(), (0, 0)⟩ ⟨float64One, 1⟩ = some (⟨(), (0, 0)⟩, ⟨M.mul_rn float64One (f64 100), 1⟩, 7)) := by
  intro P Z S PI; have h0 := RoundingBallsAux.isFloat64_zero; have h1 := RoundingBallsAux.isFloat64_one
  have hm1 : IsFloat64 (-1 : ℝ) := by simpa using isFloat64_dyadic (-1) 0 (by norm_num) (by norm_num) (by norm_num)
  have h100 : IsFloat64 (100 : ℝ) := by simpa using isFloat64_nat (k := 100) (by norm_num)
  have h1000 : IsFloat64 (1000 : ℝ) := by simpa using isFloat64_nat (k := 1000) (by norm_num)
  have hz_a : M.add_rn float64Zero float64Zero = float64Zero := (add_rn_z M float64Zero trivial).1
  have hz_s : M.sub_rn float64Zero float64Zero = float64Zero := by simpa [float64Zero] using sub_rn_eq_f M h0 h0 (by simpa using h0)
  have hz_f : M.fma_rn float64Zero float64Zero float64Zero = float64Zero := by rw [M.fma_rn_eq]; simpa [ieeeFma, float64Zero] using roundRN_exact M h0
  have hz_ff : ∀ x : Float64Val, x.IsFin → M.fma_rn float64Zero x float64Zero = float64Zero := fun x hx => by
    cases x with | finite _ _ => rw [M.fma_rn_eq]; simpa [ieeeFma, float64Zero] using roundRN_exact M h0 | _ => exact False.elim hx
  have hz_au : M.add_ru float64Zero float64Zero = float64Zero := by rw [M.add_ru_eq]; simpa [ieeeAdd, float64Zero] using roundRU_exact M h0
  have hz_fu : M.fma_ru float64Zero float64Zero float64Zero = float64Zero := by rw [M.fma_ru_eq]; simpa [ieeeFma, float64Zero] using roundRU_exact M h0
  have hmul_b : ∀ {a b : Float64Val} {x y : ℝ},
      (∃ u hu, a = .finite u hu ∧ 0 ≤ u ∧ u ≤ x) → (∃ v hv, b = .finite v hv ∧ 0 ≤ v ∧ v ≤ y) →
      IsFloat64 (x * y) → ∃ w hw, M.mul_rn a b = .finite w hw ∧ 0 ≤ w ∧ w ≤ x * y := by
    rintro a b x y ⟨u, hu, rfl, hu0, hux⟩ ⟨v, hv, rfl, hv0, hvy⟩ hxy
    have huv : 0 ≤ u * v ∧ u * v ≤ x * y := ⟨mul_nonneg hu0 hv0, mul_le_mul hux hvy hv0 (hu0.trans hux)⟩
    have hlo : 0 ≤ M.rn (u * v) := by by_contra h; push Not at h; have hn := M.rn_nearest (u * v) 0 h0.1; rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at hn; linarith
    have hhi : M.rn (u * v) ≤ x * y := by by_contra h; push Not at h; have hn := M.rn_nearest (u * v) (x * y) hxy.1; rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at hn; linarith
    have hmax : |M.rn (u * v)| ≤ omegaMax := by rw [abs_of_nonneg hlo]; exact hhi.trans (by simpa [abs_of_nonneg (huv.1.trans huv.2)] using hxy.2)
    rw [M.mul_rn_eq]; exact ⟨M.rn (u * v), ⟨M.rn_mem _, hmax⟩, by simp [ieeeMul, roundRNVal, hmax], hlo, hhi⟩
  constructor
  · have htop0 : PI.top M 0 = 0 := by simp [PackedInput.top, PI, S, fLt, float64Zero]
    have h0f : (exactPow2 0).IsFin := by simp [exactPow2, f64, h1, Float64Val.IsFin]
    have hds0 : PI.diagSum M 0 = float64Zero := by
      simp only [PackedInput.diagSum, PI, S, List.foldl_cons, List.foldl_nil, List.range_one]
      change M.add_rn float64Zero (M.mul_rn (M.sub_rn float64Zero float64Zero) (exactPow2 (2 * (0 - PI.top M 0)))) = float64Zero
      rw [htop0]; simp only [sub_self, mul_zero, hz_s, (mul_rn_z M _ h0f).1, hz_a]
    have he1_0 : PI.e1 M 0 = 0 := by
      have hsq : M.sqrt_rn float64Zero = float64Zero := by rw [M.sqrt_rn_eq]; simpa [float64Zero] using roundRN_exact M h0
      have h1p := isFloat64_one_add_zpow (-9) (by norm_num) (by norm_num)
      have h1pf : (f64 (1 + (2 : ℝ) ^ (-9 : ℤ))).IsFin := by rw [f64, dif_pos h1p]; trivial
      have hpe0 : pow2Exponent float64Zero = 0 := by simp [pow2Exponent, float64Zero]
      simp only [PackedInput.e1, PI, htop0, hds0, show float64Zero.abs = float64Zero by simp [Float64Val.abs, float64Zero], hsq, (mul_rn_z M _ h1pf).1, hpe0]; simp
    have hsf := isFloat64_one_add_zpow (-30) (by norm_num) (by norm_num)
    have hshift0 : PI.shift M 0 = float64One := by
      have hm900 := RoundingBallsAux.isFloat64_zpow (-900) (by norm_num) (by norm_num)
      have hsff : sumFactor.IsFin := by unfold sumFactor; rw [f64, dif_pos hsf]; trivial
      have hm900f : (f64 ((2 : ℝ) ^ (-900 : ℤ))).IsFin := by rw [f64, dif_pos hm900]; trivial
      have hpend : PI.pending1 M 0 = f64 ((2 : ℝ) ^ (-900 : ℤ)) := by
        simp only [PackedInput.pending1, pendingSurplus, PI, S, List.foldl_cons, List.foldl_nil, List.range_one]
        change M.add_rn (M.mul_rn (M.add_rn float64Zero (M.mul_rn float64Zero (exactPow2 (2 * (0 - PI.e1 M 0))))) sumFactor) (f64 ((2 : ℝ) ^ (-900 : ℤ))) = _
        rw [he1_0]; simp only [sub_self, mul_zero, (mul_rn_z M _ h0f).1, hz_a, (mul_rn_z M _ hsff).1, (add_rn_z M _ hm900f).1]
      rw [PackedInput.shift, hpend, f64, dif_pos hm900, M.add_rn_eq]; change roundRNVal M.rn M.rn_mem ((2 : ℝ) ^ (-900 : ℤ) + 1) = .finite 1 h1
      rw [add_comm, roundRNVal, dif_pos (by rw [rn_one_add_tiny M]; exact h1.2)]; congr 1; exact rn_one_add_tiny M
    have hV0_00 : (PI.V0 M Lb).entry 0 0 0 = (float64Zero, float64Zero) := by
      have h92 := RoundingBallsAux.isFloat64_zpow 92 (by norm_num) (by norm_num); have h49 := RoundingBallsAux.isFloat64_zpow 49 (by norm_num) (by norm_num)
      have h92f : (f64 ((2 : ℝ) ^ (92 : ℤ))).IsFin := by rw [f64, dif_pos h92]; trivial
      have hwp : wordsToPair M ((2 : ℤ) ^ 92) = (f64 ((2 : ℝ) ^ (92 : ℤ)), float64Zero) := by
        have hm : M.mul_rn (f64 (562949953421312 : ℝ)) (pow2i 43) = f64 ((2 : ℝ) ^ (92 : ℤ)) := by
          rw [pow2i_eq 43 (by norm_num) (by norm_num), show (562949953421312 : ℝ) = (2 : ℝ) ^ (49 : ℤ) by norm_num, f64, dif_pos h49, M.mul_rn_eq, ieeeMul, show (2 : ℝ) ^ (49 : ℤ) * (2 : ℝ) ^ (43 : ℤ) = (2 : ℝ) ^ (92 : ℤ) by norm_num, roundRN_exact M h92, f64, dif_pos h92]
        have hs0 : M.add_rn (f64 ((2 : ℝ) ^ (92 : ℤ))) float64Zero = f64 ((2 : ℝ) ^ (92 : ℤ)) := (add_rn_z M (f64 ((2 : ℝ) ^ (92 : ℤ))) h92f).2
        have hs1 : M.sub_rn (f64 ((2 : ℝ) ^ (92 : ℤ))) (f64 ((2 : ℝ) ^ (92 : ℤ))) = float64Zero := by rw [f64, dif_pos h92]; simpa [float64Zero] using sub_rn_eq_f M h92 h92 (by simpa using h0)
        have hs2 : M.sub_rn (f64 ((2 : ℝ) ^ (92 : ℤ))) float64Zero = f64 ((2 : ℝ) ^ (92 : ℤ)) := by rw [f64, dif_pos h92]; simpa [float64Zero] using sub_rn_eq_f M h92 h0 (by simpa using h92)
        unfold wordsToPair; dsimp only
        rw [show (2 : ℤ) ^ 92 / (2 : ℤ) ^ 32 = (2 : ℤ) ^ 60 by norm_num, show (2 : ℤ) ^ 60 / (2 : ℤ) ^ 11 = (2 : ℤ) ^ 49 by norm_num, show (((2 : ℤ) ^ 49 : ℤ) : ℝ) = 562949953421312 by norm_num, hm, show ((2 : ℤ) ^ 60 % (2 : ℤ) ^ 11) * (2 : ℤ) ^ 32 + (2 : ℤ) ^ 92 % (2 : ℤ) ^ 32 = 0 by norm_num]
        simp only [Int.cast_zero, show f64 0 = float64Zero by simp [f64, h0, float64Zero], sumExact, hs0, hs1, hs2, hz_s, hz_a]
      have hsp : S.pair M (PI.e1 M) 0 0 0 = (float64One, float64Zero) := by
        have hm' : M.mul_rn (f64 ((2 : ℝ) ^ (92 : ℤ))) (pow2i (-92)) = float64One := by
          rw [pow2i_eq (-92) (by norm_num) (by norm_num), f64, dif_pos h92, M.mul_rn_eq]; simp only [ieeeMul, show (2 : ℝ) ^ (92 : ℤ) * (2 : ℝ) ^ (-92 : ℤ) = 1 by norm_num, roundRN_exact M h1, float64One]
        unfold StoredForm.pair; dsimp only; rw [show S.exponent (PI.e1 M) 0 0 = -92 by simp [StoredForm.exponent, S, he1_0], show S.N 0 0 0 = (2 : ℤ) ^ 92 from rfl, hwp]
        simp only [show ¬ ((-92 : ℤ) < -700 ∨ (-92 : ℤ) > 600) by norm_num, ↓reduceIte, hm', (mul_rn_z M (pow2i (-92)) (by rw [pow2i_eq (-92) (by norm_num) (by norm_num)]; trivial)).1]
      have hs10 : M.sub_rn float64One float64Zero = float64One := by simpa [float64One, float64Zero] using sub_rn_eq_f M h1 h0 (by simpa using h1)
      have hs11 : M.sub_rn float64One float64One = float64Zero := by simpa [float64One, float64Zero] using sub_rn_eq_f M h1 h1 (by simpa using h0)
      have hasm : (assembled M false [FrontPart.form S] (PI.e1 M)).entry 0 0 0 = (float64One, float64Zero) := by
        have ht0 : FrontPart.terms M (FrontPart.form S) (PI.e1 M) 0 0 = [fun c => S.pair M (PI.e1 M) 0 0 c] := by
          simp [FrontPart.terms, S]
        simp only [assembled, assembleEntry, PairMat.entry, List.flatMap_cons, List.flatMap_nil, List.append_nil, ht0, List.foldl_cons, List.foldl_nil,
          addTerm, extendAdd, zeroEntry, hsp, sumExact, (add_rn_z M float64One trivial).1, (add_rn_z M float64One trivial).2, hs10, hs11, hz_a, hz_s]
      have hdm : M.mul_rn minusOne float64One = minusOne := by rw [M.mul_rn_eq]; simp [minusOne, Float64Val.neg, float64One, ieeeMul, roundRN_exact M hm1]
      have hsm_o : sumExact M float64One minusOne = (float64Zero, float64Zero) := by
        simp [sumExact, show M.add_rn float64One minusOne = float64Zero by rw [M.add_rn_eq]; simp [ieeeAdd, float64One, minusOne, Float64Val.neg, roundRN_exact M h0, float64Zero],
          show M.sub_rn float64Zero float64One = minusOne by simpa [float64Zero, float64One, minusOne, Float64Val.neg] using sub_rn_eq_f M h0 h1 (by simpa using hm1),
          show M.sub_rn float64Zero minusOne = float64One by simpa [float64Zero, float64One, minusOne, Float64Val.neg] using sub_rn_eq_f M h0 hm1 (by simpa using h1),
          show M.sub_rn minusOne minusOne = float64Zero by simpa [float64Zero, float64One, minusOne, Float64Val.neg] using sub_rn_eq_f M hm1 hm1 (by simpa using h0), hs11, hz_a]
      have hrd0 : Lb.add_rd float64Zero float64Zero = float64Zero := by
        rw [hO.out1_card.2.1, OutsideFactsV2.addRD, show float64Zero.neg = float64Zero by simp [Float64Val.neg, float64Zero], M.add_ru_eq]
        simpa [ieeeAdd, float64Zero, Float64Val.neg] using congrArg Float64Val.neg (roundRU_exact M h0)
      have hV0_eq : (PI.V0 M Lb).entry 0 0 0 = diagAdd M Lb ((assembled M false [FrontPart.form S] (PI.e1 M)).entry 0 0 0) (PI.shift M 0) minusOne := by
        simp [PackedInput.V0, PairMat.entry, diagAddMat, scaleMat, show PI.k = 1 from rfl, show PI.cx = false from rfl, show PI.forms = [S] from rfl]
      rw [hV0_eq, hasm, hshift0]; unfold diagAdd; dsimp only; rw [hdm, hsm_o, hrd0]; simp only [sumExact, hz_a, hz_s]
    have hr0 : PI.rAll M Lb 0 0 = float64Zero := by
      have hnch : PI.nChunks = 1 := by simp [PackedInput.nChunks, PI, ceilDiv]
      have hnd : P.nDigits = 2 := by simp [ModuliPlan.nDigits, P, ModuliPlan.product, ceilDiv]
      have h38f := RoundingBallsAux.isFloat64_zpow 38 (by norm_num) (by norm_num); have hm38f := RoundingBallsAux.isFloat64_zpow (-38) (by norm_num) (by norm_num); have hm90f := RoundingBallsAux.isFloat64_zpow (-90) (by norm_num) (by norm_num)
      have h38ff : (f64 ((2 : ℝ) ^ (38 : ℤ))).IsFin := by rw [f64, dif_pos h38f]; trivial
      have hm38ff : (f64 ((2 : ℝ) ^ (-38 : ℤ))).IsFin := by rw [f64, dif_pos hm38f]; trivial
      have hqt0 : P.quot Lb 0 = f64 ((2 : ℝ) ^ (38 : ℤ)) := by
        simp only [ModuliPlan.quot, hnd, show (0 : ℕ) + 1 ≤ 2 by norm_num, if_true, P, ModuliPlan.product, List.map_nil, List.prod_nil, show 38 * (2 - 1 - 0) = 38 by norm_num]
        rw [hO.out5_processor.2.1 _ _ (by norm_num)]; simp only [Int.cast_pow, Int.cast_ofNat, Nat.cast_one, Int.cast_one, div_one]; rw [show ((2 : ℝ) ^ (38 : ℕ)) = (2 : ℝ) ^ (38 : ℤ) by norm_cast, rn_exact M h38f]
      have hqt1 : P.quot Lb 1 = float64One := by
        simp only [ModuliPlan.quot, hnd, show (1 : ℕ) + 1 ≤ 2 by norm_num, if_true, P, ModuliPlan.product, List.map_nil, List.prod_nil, show 38 * (2 - 1 - 1) = 0 by norm_num, pow_zero]
        rw [hO.out5_processor.2.1 _ _ (by norm_num)]; simp only [Nat.cast_one, Int.cast_one, div_one, rn_exact M h1, f64, dif_pos h1, float64One]
      have ha0 : ∀ l, M.fma_rn float64Zero (P.prodDigit l) float64Zero = float64Zero := fun l => by
        by_cases hl : l = 0
        · subst hl; rw [show P.prodDigit 0 = float64One by simp [ModuliPlan.prodDigit, P, ModuliPlan.product, digit38, f64, h1, float64One]]; exact hz_ff float64One trivial
        · simp only [ModuliPlan.prodDigit, P, ModuliPlan.product, List.map_nil, List.prod_nil, digit38, Nat.div_eq_of_lt (Nat.one_lt_pow (by omega : 38 * l ≠ 0) (by norm_num : 1 < 2)), Nat.zero_mod, Nat.cast_zero, f64, dif_pos h0]; exact hz_f
      have hsc1 : (M.mul_rn minusOne (pow2i (-90))).IsFin := by
        have hm90n : IsFloat64 (-(2 : ℝ) ^ (-90 : ℤ)) := by simpa using isFloat64_dyadic (-1) (-90) (by norm_num) (by norm_num) (by norm_num)
        rw [pow2i_eq (-90) (by norm_num) (by norm_num), M.mul_rn_eq]; simp only [minusOne, Float64Val.neg, float64One, ieeeMul, neg_mul, one_mul, roundRN_exact M hm90n, Float64Val.IsFin]
      have hres0 : PI.residual M Lb 0 0 0 0 = float64Zero := by
        change (productOfIntegers M Lb P _ _ _ _ minusOne (PI.elim.beforeEntry M Lb (PI.V0 M Lb) 0 1 0 0) 0).outHi = float64Zero
        rw [show PI.elim.beforeEntry M Lb (PI.V0 M Lb) 0 1 0 0 = (PI.V0 M Lb).entry 0 0 by simp [Elim.beforeEntry, Elim.afterPieces, PI, PackedInput.elim, piecesOf]]
        unfold productOfIntegers; rw [hV0_00]
        have hacc0 : ∀ res l, accumulateDigits M P res false l = float64Zero := fun _ _ => by simp [accumulateDigits, P, ModuliPlan.nMod]
        have hup : ∀ n, Function.update (fun _ : ℕ => float64Zero) n float64Zero = fun _ => float64Zero := fun n => by ext i; by_cases hi : i = n <;> simp [hi]
        simp only [crtFinish, hnd, show ¬ (2 : ℕ) < 2 by decide, ↓reduceIte, show decide ((0 : ℕ) = 1) = false by decide,
          show PI.elim.leftAgain = false from rfl, Bool.false_eq_true, false_and,
          show ∀ i a b, (Elim.candInts M Lb PI.elim i a b).rowExp = 90 from fun _ _ _ => rfl,
          show ∀ F i a b c, (Elim.readInts M Lb PI.elim F i a b c).rowExp = 90 from fun _ _ _ _ _ => rfl,
          hacc0, hqt0, hqt1, hz_ff float64One trivial, hz_ff (f64 ((2 : ℝ) ^ (38 : ℤ))) h38ff, show rintF float64Zero = float64Zero by simp [rintF, rintZ, float64Zero, f64, h0],
          show float64Zero.neg = float64Zero by simp [Float64Val.neg, float64Zero], show (2 : ℕ) - 1 = 1 from rfl, List.range_one, List.foldl_cons, List.foldl_nil, List.reverse_singleton,
          ha0, (mul_rn_z M (f64 ((2 : ℝ) ^ (-38 : ℤ))) hm38ff).1, hz_a, hup, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
          show pow2i 0 = float64One by rw [pow2i_eq 0 (by norm_num) (by norm_num)]; simp [float64One], (mul_rn_z M float64One trivial).1,
          (mul_rn_z M (pow2i 38) (by rw [pow2i_eq 38 (by norm_num) (by norm_num)]; trivial)).1,
          show JoinSec5B.pushTriple M float64Zero float64Zero float64Zero float64Zero = (float64Zero, float64Zero, float64Zero) by simp [JoinSec5B.pushTriple, sumExact, hz_a, hz_s],
          (mul_rn_z M (M.mul_rn minusOne (pow2i (-90))) hsc1).1, (mul_rn_z M (pow2i (-90)) (by rw [pow2i_eq (-90) (by norm_num) (by norm_num)]; trivial)).1, sumExact, hz_s]
      have hst0 : ∀ k s, (∀ l, s l = float64Zero) → ∀ l, warpStep M k s l = float64Zero := fun _ _ hs _ => by simp [warpStep, hs, hz_au]
      have hpr : ∀ W : Words, W 0 0 0 = float64Zero → absPartRow M false W none 1 none (some 0) 0 0 = float64Zero := fun W hW => by
        have hzl : ∀ w lane, M.mul_ru (absEntry M false W none (some 0) 1 0 (32 * w + lane))
            (if w = 0 ∧ lane = 0 then weightOr1 none (32 * w + lane) else float64Zero) = float64Zero := fun w lane => by
          by_cases h : w = 0 ∧ lane = 0
          · simp [h, absEntry, absStored, weightOr1, hW, Float64Val.abs, M.mul_ru_eq, ieeeMul, roundRU_exact M h0, float64Zero, float64One]
          · simp [h, absEntry, absStored, M.mul_ru_eq, ieeeMul, roundRU_exact M h0, float64Zero]
        have hz_w : ∀ w, warpSumRU M (fun lane => M.mul_ru (absEntry M false W none (some 0) 1 0 (32 * w + lane))
            (if w = 0 ∧ lane = 0 then weightOr1 none (32 * w + lane) else float64Zero)) 0 = float64Zero := fun w => by
          unfold warpSumRU; exact hst0 _ _ (hst0 _ _ (hst0 _ _ (hst0 _ _ (hst0 _ _ (hzl w))))) 0
        unfold absPartRow; split_ifs; · rfl
        simp only [zero_mul, zero_add, Nat.lt_one_iff, Nat.add_eq_zero_iff, Nat.mul_eq_zero, OfNat.ofNat_ne_zero, false_or, hz_w, hz_au, List.foldl_cons, List.foldl_nil, List.range_succ, List.range_zero, List.nil_append, List.cons_append]
      have hsq : addSquare M false (PI.residual M Lb 0) 0 1 zeroVec 0 = float64Zero := by
        simp [addSquare, addColSums, addRowSums, placeOf, rowRange, absSumsCol, absSumsRow, absPartCol, absSkip, hpr (fun _ j c => PI.residual M Lb 0 0 j c) hres0, zeroVec, hz_au, ceilDiv]
      have hpp : PI.pivotPasses 0 0 = [[0]] := by simp [PackedInput.pivotPasses, PackedInput.lo, PackedInput.owner, PI, rowRange, List.toChunks]; rfl
      simp [PackedInput.rAll, PI, PackedInput.rCard, PackedInput.restPasses, PackedInput.rPivot, hnch, hpp, PackedInput.lo, PackedInput.hi, rowRange, List.toChunks, blocksOf, addPanelSame, sumsFirst, hsq]
    have hrounds : PI.rounds = 2 := by simp [PackedInput.rounds, show PI.nChunks = 1 by simp [PackedInput.nChunks, PI, ceilDiv], PackedInput.lo, PackedInput.hi, PI, roundsOf]
    have h2m104 := RoundingBallsAux.isFloat64_zpow (-104) (by norm_num) (by norm_num); have h151 := isFloat64_one_add_zpow (-51) (by norm_num) (by norm_num)
    have h10 : IsFloat64 (10 : ℝ) := by simpa using isFloat64_nat (k := 10) (by norm_num)
    have h4 : IsFloat64 (4 : ℝ) := by simpa using isFloat64_nat (k := 4) (by norm_num)
    have f4 : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ) * 4) := by have h := isFloat64_dyadic 4 (-104) (by norm_num) (by norm_num) (by norm_num); rwa [show ((4 : ℤ) : ℝ) * (2 : ℝ) ^ (-104 : ℤ) = (2 : ℝ) ^ (-104 : ℤ) * 4 by norm_num] at h
    have f40 : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ) * 4 * 10) := by have h := isFloat64_dyadic 40 (-104) (by norm_num) (by norm_num) (by norm_num); rwa [show ((40 : ℤ) : ℝ) * (2 : ℝ) ^ (-104 : ℤ) = (2 : ℝ) ^ (-104 : ℤ) * 4 * 10 by norm_num] at h
    have hap : ∃ w hw, PI.apriori M = .finite w hw ∧ 0 ≤ w ∧ w ≤ 40 * (2 : ℝ) ^ (-104 : ℤ) := by
      have hm104 : ∃ u hu, f64 ((2 : ℝ) ^ (-104 : ℤ)) = .finite u hu ∧ 0 ≤ u ∧ u ≤ (2 : ℝ) ^ (-104 : ℤ) := ⟨_, h2m104, by rw [f64, dif_pos h2m104], by positivity, le_rfl⟩
      have h4e : ∃ u hu, lit M 4 = .finite u hu ∧ 0 ≤ u ∧ u ≤ 4 := ⟨4, h4, by rw [lit, roundRN_exact M h4], by norm_num, le_rfl⟩
      have h10e : ∃ u hu, f64 10 = .finite u hu ∧ 0 ≤ u ∧ u ≤ 10 := ⟨10, h10, by rw [f64, dif_pos h10], by norm_num, le_rfl⟩
      have h1e : ∃ u hu, f64 1 = .finite u hu ∧ 0 ≤ u ∧ u ≤ 1 := ⟨1, h1, by rw [f64, dif_pos h1], by norm_num, le_rfl⟩; have h1l : ∃ u hu, lit M 1 = .finite u hu ∧ 0 ≤ u ∧ u ≤ 1 := ⟨1, h1, by rw [lit, roundRN_exact M h1], by norm_num, le_rfl⟩
      obtain ⟨w, hw, hweq, hw0, hwle⟩ := hmul_b (hmul_b (hmul_b (hmul_b hm104 h4e f4) h10e f40) h1e (by simpa using f40)) h1l (by simpa using f40)
      exact ⟨w, hw, by simpa [PackedInput.apriori, hrounds, PI, nParts] using hweq, hw0, by linarith⟩
    obtain ⟨w, hw, hweq, hw0, hwle⟩ := hap
    have hpf : IsFloat64 (40 * (2 : ℝ) ^ (-104 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
      have h := isFloat64_dyadic (40 * (2 ^ 30 + 1)) (-134) (by norm_num) (by norm_num) (by norm_num)
      rwa [show ((40 * (2 ^ 30 + 1) : ℤ) : ℝ) * (2 : ℝ) ^ (-134 : ℤ) = 40 * (2 : ℝ) ^ (-104 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ)) by norm_num] at h
    obtain ⟨v, hv, hveq, _, hvle⟩ := hmul_b ⟨w, hw, hweq, hw0, hwle⟩ (⟨_, hsf, by unfold sumFactor; rw [f64, dif_pos hsf], by positivity, le_rfl⟩ : ∃ u hu, sumFactor = .finite u hu ∧ 0 ≤ u ∧ u ≤ 1 + (2 : ℝ) ^ (-30 : ℤ)) hpf
    have hsur_eq : PI.sur M Lb 0 0 = .finite v hv := by
      have h151f : (f64 (1 + (2 : ℝ) ^ (-51 : ℤ))).IsFin := by rw [f64, dif_pos h151]; trivial
      simp only [PackedInput.sur, hr0, (mul_rn_z M (f64 (1 + (2 : ℝ) ^ (-51 : ℤ))) h151f).1, (add_rn_z M (PI.apriori M) (by rw [hweq]; trivial)).1, hveq]
    exact ⟨fun i hi => by rw [Nat.lt_one_iff.mp hi, hsur_eq]; change v < 1; exact lt_of_le_of_lt (hvle.trans (mul_le_mul (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-104 : ℤ) ≤ -7)) (by norm_num)) (by linarith [zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-30 : ℤ) ≤ 0)] : 1 + (2 : ℝ) ^ (-30 : ℤ) ≤ (2 : ℝ)) (by positivity) (by positivity))) (by norm_num),
           fun i hi => by rw [Nat.lt_one_iff.mp hi, hsur_eq]; trivial⟩
  · have h100m : M.mul_rn float64One (f64 100) = f64 100 := by rw [f64, dif_pos h100, M.mul_rn_eq]; simp only [float64One, ieeeMul, one_mul, roundRN_exact M h100]
    have h1000m : M.mul_rn (lit M 1000) float64One = f64 1000 := by
      rw [show lit M 1000 = f64 1000 by rw [lit, roundRN_exact M h1000, f64, dif_pos h1000], f64, dif_pos h1000, M.mul_rn_eq]; simp only [float64One, ieeeMul, mul_one, roundRN_exact M h1000]
    dsimp only; simp only [attempts, show ¬ fLt float64One float64One by simp [fLt, float64One], ↓reduceIte, nextAttempt, true_and, h1000m,
      show fLt float64One (f64 1000) by rw [f64, dif_pos h1000]; simp [fLt, float64One], h100m,
      show fLt float64One (f64 100) by rw [f64, dif_pos h100]; simp [fLt, float64One], show (1 : ℤ) - 3 + 3 = 1 by norm_num]

end NSOrbit.Rnd2aDefs
