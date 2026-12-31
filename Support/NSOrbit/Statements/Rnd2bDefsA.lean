import NSOrbit.Statements.Rnd2aDefsA

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs
namespace NSOrbit
namespace Rnd2bDefs

def gridBits : ℕ := 92
def rangeBits : ℕ := 94
def factorBits : ℕ := 90

noncomputable def underflowFloor : Float64Val := f64 ((2 : ℝ) ^ (-900 : ℤ))
noncomputable def roundUp : Float64Val := f64 (1 + (2 : ℝ) ^ (-50 : ℤ))
noncomputable def minusOne : Float64Val := float64One.neg
noncomputable def zeroVec : ℕ → Float64Val := fun _ => float64Zero

noncomputable def exactPow2 (e : ℤ) : Float64Val :=
  if 1023 < e then .posInf else if -1074 ≤ e then f64 ((2 : ℝ) ^ e) else float64Zero

def Pow2NormalOK (e : ℤ) : Prop := -1022 ≤ e ∧ e ≤ 1023
noncomputable def pow2Normal (e : ℤ) : Float64Val :=
  if -1022 ≤ e ∧ e ≤ 1023 then f64 ((2 : ℝ) ^ e) else .nan

noncomputable def pow2Exponent : Float64Val → ℤ
  | .finite v _ => if (2 : ℝ) ^ (-150 : ℤ) < v then Int.log 2 v + 1 else 0 | _ => 0

noncomputable def fMax : Float64Val → Float64Val → Float64Val
  | .nan, _ | _, .nan => .nan | .posInf, _ | _, .posInf => .posInf
  | .negInf, b => b | a, .negInf => a
  | .finite x hx, .finite y hy => if x ≤ y then .finite y hy else .finite x hx
noncomputable def fClampMin (lo x : Float64Val) : Float64Val := fMax lo x
noncomputable def maxVec (n : ℕ) (x : ℕ → Float64Val) : Float64Val :=
  (List.range n).foldl (fun acc i => fMax acc (x i)) float64Zero

noncomputable def cardSum (Lb : ArithLibsV5) (site n : ℕ) (x : ℕ → Float64Val) : Float64Val :=
  if h : 0 < n then Lb.reduceSumCard site h (fun i : Fin n => x i) else float64Zero

structure PairMat where
  hi : Words
  lo : Words
def PairMat.entry (A : PairMat) (i j : ℕ) : PairEntry := fun c => (A.hi i j c, A.lo i j c)
noncomputable def entryValue (cx : Bool) (p : PairEntry) : ℂ :=
  ⟨(p 0).1.val + (p 0).2.val, if cx then (p 1).1.val + (p 1).2.val else 0⟩
noncomputable def PairMat.herm (cx : Bool) (A : PairMat) (i j : ℕ) : ℂ :=
  if j ≤ i then entryValue cx (A.entry i j) else (starRingEnd ℂ) (entryValue cx (A.entry j i))

noncomputable def formVal (n : ℕ) (A : ℕ → ℕ → ℂ) (x : ℕ → ℂ) : ℝ :=
  (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (starRingEnd ℂ) (x i) * A i j * x j).re

noncomputable def scaleMat (M : ArithModel) (stored : ℕ → ℕ → Prop) (E : ℕ → ℕ → ℤ) (A : PairMat) : PairMat :=
  ⟨fun i j c => if stored i j then scalePow2 M (E i j) (A.hi i j c) else A.hi i j c,
   fun i j c => if stored i j then scalePow2 M (E i j) (A.lo i j c) else A.lo i j c⟩
def ScaleMatNoReport (M : ArithModel) (cx strict : Bool) (stored : ℕ → ℕ → Prop)
    (E : ℕ → ℕ → ℤ) (A : PairMat) : Prop :=
  ∀ i j, stored i j → ∀ c < nParts cx,
    ScaleNoReport M strict true (E i j) (A.hi i j c) ∧ ScaleNoReport M strict false (E i j) (A.lo i j c)

noncomputable def diagAddMat (M : ArithModel) (Lb : ArithLibsV5) (on : ℕ → Prop)
    (v : ℕ → Float64Val) (sgn : Float64Val) (A : PairMat) : PairMat :=
  ⟨fun i j c => if i = j ∧ c = 0 ∧ on i then (diagAdd M Lb (A.hi i j c, A.lo i j c) (v i) sgn).1 else A.hi i j c,
   fun i j c => if i = j ∧ c = 0 ∧ on i then (diagAdd M Lb (A.hi i j c, A.lo i j c) (v i) sgn).2 else A.lo i j c⟩

structure Word3 where
  u0 : ℕ
  u1 : ℕ
  u2 : ℕ
deriving DecidableEq, Repr
def wordsToInt (u : Word3) : ℤ :=
  ((u.u0 % 2 ^ 32 : ℕ) : ℤ) + ((u.u1 % 2 ^ 32 : ℕ) : ℤ) * (2 : ℤ) ^ 32 +
    ((u.u2 % 2 ^ 32 : ℕ) : ℤ) * (2 : ℤ) ^ 64 - (2 : ℤ) ^ 95

structure StoredFormData where
  cx : Bool
  ids : List ℕ
  edges : List ℕ
  expo : ℕ → ℤ
  sur : ℕ → Float64Val
  diag : ℕ → Float64Val
  rowmax : ℕ → Float64Val
  word : ℕ → ℕ → ℕ → Word3
def StoredFormData.n (S : StoredFormData) : ℕ := S.ids.length
def StoredFormData.intEntry (S : StoredFormData) (i j : ℕ) : ℂ :=
  if j ≤ i then ⟨(wordsToInt (S.word i j 0) : ℝ), if S.cx then (wordsToInt (S.word i j 1) : ℝ) else 0⟩
  else ⟨(wordsToInt (S.word j i 0) : ℝ), if S.cx then -(wordsToInt (S.word j i 1) : ℝ) else 0⟩

noncomputable def storedFormMatrix (S : StoredFormData) (i j : ℕ) : ℂ :=
  (((2 : ℝ) ^ (S.expo i + S.expo j)) : ℂ) *
    ((((2 : ℝ) ^ (-92 : ℤ)) * S.intEntry i j) - (if i = j then ((S.sur i).val : ℂ) else 0))

noncomputable def pendingTerm (M : ArithModel) (sur : Float64Val) (eForm eFront : ℤ) : Float64Val :=
  M.mul_rn sur (exactPow2 (2 * (eForm - eFront)))

noncomputable def pendingSurplus (M : ArithModel) (terms : List (Float64Val × ℤ)) (eFront : ℤ) : Float64Val :=
  let sigma := terms.foldl (fun acc t => M.add_rn acc (pendingTerm M t.1 t.2 eFront)) float64Zero
  M.add_rn (M.mul_rn sigma sumFactor) underflowFloor

noncomputable def exactPending (terms : List (Float64Val × ℤ)) (eFront : ℤ) : ℝ :=
  (terms.map fun t => t.1.val * (4 : ℝ) ^ (t.2 - eFront)).sum

structure PendingHyp (M : ArithModel) (terms : List (Float64Val × ℤ)) (eFront : ℤ) : Prop where
  count_le : terms.length ≤ 2 ^ 20
  sur_nonneg : ∀ t ∈ terms, t.1.IsFin ∧ 0 ≤ t.1.val
  exp_or_small : ∀ t ∈ terms, -304 ≤ t.2 - eFront ∨ t.1.val ≤ (2 : ℝ) ^ (100 : ℕ)
  pending_fin : (pendingSurplus M terms eFront).IsFin

def toWords (a : ℤ) : Word3 :=
  let v := u128 (a + (2 : ℤ) ^ 95)
  ⟨Rnd2aDefs.u32 v, Rnd2aDefs.u32 (v / (2 : ℤ) ^ 32), Rnd2aDefs.u32 (v / (2 : ℤ) ^ 64)⟩
def zeroWords : Word3 := ⟨0, 0, 2 ^ 31⟩
def isZeroWords (u : Word3) : Bool := u == zeroWords

def negateWords (u : Word3) : Word3 :=
  let low : ℕ := u.u1 % 2 ^ 32 * 2 ^ 32 + u.u0 % 2 ^ 32
  let minusLow : ℕ := (2 ^ 64 - low) % 2 ^ 64
  let u2' : ℕ := (2 ^ 32 - 1 - u.u2 % 2 ^ 32 + (if low = 0 then 1 else 0)) % 2 ^ 32
  ⟨minusLow % 2 ^ 32, minusLow / 2 ^ 32 % 2 ^ 32, u2'⟩
noncomputable def packPairV (M : ArithModel) (g h l : Float64Val) : ℤ :=
  u128 ((nearestInt128 M h g).v + (nearestInt128 M l g).v)
noncomputable def packPairN (M : ArithModel) (g h l : Float64Val) : ℤ :=
  (nearestInt128 M h g).n + (nearestInt128 M l g).n

def PackPairNoReport (M : ArithModel) (g : Float64Val) (bits : ℤ) (needExact : Bool)
    (h l : Float64Val) : Prop :=
  let ah := nearestInt128 M h g; let al := nearestInt128 M l g
  let bound := pow2i bits; let boundLo := M.mul_rn bound (f64 (1 / 2))
  fLe ah.y.abs bound ∧ fLe al.y.abs boundLo ∧
  (needExact = true → fEq ah.rest float64Zero ∧ fEq al.rest float64Zero)
def i64OfU64 (v : ℕ) : ℤ := let w : ℕ := v % 2 ^ 64; if w < 2 ^ 63 then (w : ℤ) else (w : ℤ) - (2 : ℤ) ^ 64

noncomputable def wordsToPair (M : ArithModel) (u : Word3) : Float64Val × Float64Val :=
  let qU : ℕ := ((u.u2 % 2 ^ 32) ^^^ (2 ^ 31)) * 2 ^ 32 + u.u1 % 2 ^ 32
  let q : ℤ := i64OfU64 qU
  let H : ℤ := q / (2 : ℤ) ^ 11
  let R : ℤ := (((q % (2 : ℤ) ^ 11).toNat * 2 ^ 32 + u.u0 % 2 ^ 32 : ℕ) : ℤ)
  sumExact M (M.mul_rn (f64 (H : ℝ)) (pow2i 43)) (f64 (R : ℝ))

def UnpackScaleOK (e : ℤ) : Prop := -700 ≤ e ∧ e ≤ 600
noncomputable def unpackReadPair (M : ArithModel) (e : ℤ) (u : Word3) : Float64Val × Float64Val :=
  let f := pow2i (if -700 ≤ e ∧ e ≤ 600 then e else 0)
  let p := wordsToPair M u
  (M.mul_rn p.1 f, M.mul_rn p.2 f)
noncomputable def unpackAddPair (M : ArithModel) (e : ℤ) (u : Word3) (h l : Float64Val) : Float64Val × Float64Val :=
  let p := unpackReadPair M e u; extendAdd M h l p.1 p.2
noncomputable def packRowsWord (M : ArithModel) (s : ℤ) (A : PairMat) (i j c : ℕ) : Word3 :=
  if j ≤ i then toWords (packPairV M (pow2i s) (A.hi i j c) (A.lo i j c)) else zeroWords
def PackRowsNoReport (M : ArithModel) (cx : Bool) (n : ℕ) (s rb : ℤ) (needExact : Bool) (A : PairMat) : Prop :=
  ∀ i < n, ∀ j ≤ i, ∀ c < nParts cx, PackPairNoReport M (pow2i s) rb needExact (A.hi i j c) (A.lo i j c)

def relabelWord (pi : ℕ → ℕ) (sg : ℕ → ℤ) (cj : Bool)
    (word : ℕ → ℕ → ℕ → Word3) (r col c : ℕ) : Word3 :=
  if col ≤ r then
    let a := pi r; let b := pi col; let u := word (max a b) (min a b) c
    let flip := decide (sg r * sg col < 0); let mirror := decide (c = 1) && (decide (a < b) != cj)
    if flip != mirror then negateWords u else u
  else zeroWords
def relabelForm (S : StoredFormData) (newIds newEdges : List ℕ)
    (pi : ℕ → ℕ) (sg : ℕ → ℤ) (cj : Bool) : StoredFormData :=
  { cx := S.cx, ids := newIds, edges := newEdges, expo := fun i => S.expo (pi i),
    sur := fun i => S.sur (pi i), diag := fun i => S.diag (pi i),
    rowmax := fun i => S.rowmax (pi i), word := relabelWord pi sg cj S.word }

structure RelabelValid (S : StoredFormData) (newIds : List ℕ) (pi : ℕ → ℕ) (sg : ℕ → ℤ) : Prop where
  len_eq : newIds.length = S.n
  new_sorted : newIds.Pairwise (· < ·)
  pi_lt : ∀ i < S.n, pi i < S.n
  pi_inj : ∀ i < S.n, ∀ j < S.n, pi i = pi j → i = j
  signs_pm1 : ∀ i < S.n, sg i = 1 ∨ sg i = -1
  words_agree : True

noncomputable def raisedExponents (e : ℕ → ℤ) (rowmax : ℕ → Float64Val)
    (col : Option (ℕ → Bool)) (n : ℕ) : ℕ → ℤ := fun i =>
  match col with
  | some mask =>
      if (List.range n).any (fun j => mask j && decide (fLt float64Two (rowmax j))) then
        e i + (if mask i then max (pow2Exponent (rowmax i) - 1) 0 else 0)
      else e i + max ((pow2Exponent (rowmax i) + 1) / 2) 0
  | none => e i + max ((pow2Exponent (rowmax i) + 1) / 2) 0
noncomputable def entryAbs (M : ArithModel) (Lb : ArithLibsV5) (site : ℕ)
    (cx : Bool) (H : Words) (i j : ℕ) : Float64Val :=
  if cx then match H i j 0, H i j 1 with
    | .finite x _, .finite y _ => lit M (Lb.hypot site x y) | _, _ => .nan
  else (H i j 0).abs

noncomputable def candidateMax (M : ArithModel) (Lb : ArithLibsV5) (site : ℕ) (cx : Bool)
    (n : ℕ) (H : Words) (e : ℕ → ℤ) : ℕ → Float64Val := fun i =>
  let u := fun j => exactPow2 (-e j)
  let val := fun r c => M.mul_rn (M.mul_rn (entryAbs M Lb site cx H r c) (u r)) (u c)
  fMax (maxVec (i + 1) fun j => val i j)
       ((List.range (n - i)).foldl (fun acc t => fMax acc (val (i + t) i)) float64Zero)
noncomputable def candidateUnits (M : ArithModel) (Lb : ArithLibsV5) (site : ℕ) (cx : Bool)
    (n : ℕ) (H : Words) (col : Option (ℕ → Bool)) : ℕ → (ℕ → ℤ) → (ℕ → ℤ) × (ℕ → Float64Val)
  | 0, e => (e, candidateMax M Lb site cx n H e)
  | r + 1, e =>
      let m := candidateMax M Lb site cx n H e
      if fLe (maxVec n m) float64Two then (e, m)
      else candidateUnits M Lb site cx n H col r (raisedExponents e m col n)

noncomputable def packFormCleanM (M : ArithModel) (cx : Bool) (n : ℕ) (H : Words) : ℕ → Float64Val := fun i =>
  let rowM := maxVec n fun j => if cx then fMax (H i j 0).abs (H i j 1).abs else (H i j 0).abs
  let colM := maxVec n fun j => if cx then fMax (H j i 0).abs (H j i 1).abs else (H j i 0).abs
  let mx := fMax rowM colM
  if cx then M.mul_rn mx (lit M 1.4143) else mx
noncomputable def gridTerm (M : ArithModel) (cx : Bool) (n : ℕ) : Float64Val :=
  M.mul_rn (f64 ((n * nParts cx : ℕ) : ℝ)) (f64 ((2 : ℝ) ^ (-92 : ℤ)))

noncomputable def packForm (M : ArithModel) (Lb : ArithLibsV5) (site : ℕ) (cx : Bool)
    (ids edges : List ℕ) (A : PairMat) (eIn : Option (ℕ → ℤ)) (surIn : Option (ℕ → Float64Val))
    (clean : Bool) (col : Option (ℕ → Bool)) (colMin : ℤ) : StoredFormData × (ℕ → ℤ) :=
  let n := ids.length
  let useClean := clean && eIn.isSome && decide (¬ fLt (f64 3) (maxVec n (packFormCleanM M cx n A.hi)))
  let e0 : ℕ → ℤ := match eIn with
    | some _ => fun _ => 0
    | none => fun i =>
        let r := pow2Exponent (M.mul_rn (M.sqrt_rn (A.hi i i 0).abs) (f64 (1 + (2 : ℝ) ^ (-9 : ℤ))))
        match col with | some mask => if mask i then max r colMin else r | none => r
  let eRescale := if useClean then fun _ => 0 else (candidateUnits M Lb site cx n A.hi col 8 e0).1
  let doScale := !useClean && (eIn.isNone || decide (∃ i < n, eRescale i ≠ 0))
  let H1 := if doScale then scaleMat M (fun i j => j ≤ i ∧ i < n) (fun i j => -eRescale i + -eRescale j) A else A
  let sur1 := fun i =>
    let s0 := match surIn with | none => float64Zero | some s => s i
    if doScale && surIn.isSome then M.add_rn (M.mul_rn (M.mul_rn s0 (exactPow2 (-2 * eRescale i))) sumFactor) underflowFloor else s0
  let eOut := match eIn with | some ei => fun i => eRescale i + ei i | none => eRescale
  let grid := gridTerm M cx n
  let surOut := fun i => M.mul_rn (M.add_rn (sur1 i) grid) sumFactor
  let m := if useClean then packFormCleanM M cx n H1.hi else
    fun i => fMax (maxVec (i + 1) fun j => entryAbs M Lb site cx H1.hi i j)
                  ((List.range (n - i)).foldl (fun acc t => fMax acc (entryAbs M Lb site cx H1.hi (i + t) i)) float64Zero)
  let rowmax := fun i => M.add_rn (M.mul_rn (m i) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
    (if fLt float64Zero (m i) then M.mul_rn (f64 ((2 : ℝ) ^ (-92 : ℤ))) float64Two else float64Zero)
  (⟨cx, ids, edges, eOut, surOut, fun i => H1.hi i i 0, rowmax, packRowsWord M gridBits H1⟩, eRescale)

def PackFormNoReport (M : ArithModel) (Lb : ArithLibsV5) (site : ℕ) (cx : Bool)
    (ids edges : List ℕ) (A : PairMat) (eIn : Option (ℕ → ℤ)) (surIn : Option (ℕ → Float64Val))
    (clean : Bool) (col : Option (ℕ → Bool)) (colMin : ℤ) : Prop :=
  let n := ids.length; let res := packForm M Lb site cx ids edges A eIn surIn clean col colMin
  let eRescale := res.2
  let useClean := clean && eIn.isSome && decide (¬ fLt (f64 3) (maxVec n (packFormCleanM M cx n A.hi)))
  let doScale := !useClean && (eIn.isNone || decide (∃ i < n, eRescale i ≠ 0))
  let H1 := if doScale then scaleMat M (fun i j => j ≤ i ∧ i < n) (fun i j => -eRescale i + -eRescale j) A else A
  ids.Pairwise (· < ·) ∧
  (doScale = true → ScaleMatNoReport M cx false (fun i j => j ≤ i ∧ i < n) (fun i j => -eRescale i + -eRescale j) A) ∧
  PackRowsNoReport M cx n gridBits rangeBits false H1 ∧ (∀ i < n, (res.1.sur i).IsFin) ∧
  (match surIn with | none => True | some s => ∀ i < n, (s i).IsFin ∧ 0 ≤ (s i).val)

structure Piece where
  top : ℕ
  bottom : ℕ
  left : ℕ
  right : ℕ
  owner : ℕ
  hi : Words
  lo : Option Words
  lossTop : Option (ℕ → Float64Val)
  lossLeft : Option (ℕ → Float64Val)
def Piece.InLowerTri (n : ℕ) (p : Piece) : Prop :=
  p.top < p.bottom ∧ p.bottom ≤ n ∧ p.left < p.right ∧ ((p.top = p.left ∧ p.bottom = p.right) ∨ p.right ≤ p.top)
def PiecesDisjoint (ps : List Piece) : Prop :=
  ps.Pairwise fun p q => ∀ i j, j ≤ i →
    ¬ ((p.top ≤ i ∧ i < p.bottom ∧ p.left ≤ j ∧ j < p.right) ∧ (q.top ≤ i ∧ i < q.bottom ∧ q.left ≤ j ∧ j < q.right))

noncomputable def formFromPiecesLoss (M : ArithModel) (Lb : ArithLibsV5) (site G : ℕ)
    (ps : List Piece) (i : ℕ) : Float64Val :=
  let perRank := fun g => ps.foldl (fun acc p =>
    if p.owner % G = g then
      let a1 := match p.lossTop with | some v => if p.top ≤ i ∧ i < p.bottom then M.add_rn acc (v (i - p.top)) else acc | none => acc
      match p.lossLeft with | some v => if p.left ≤ i ∧ i < p.right then M.add_rn a1 (v (i - p.left)) else a1 | none => a1
    else acc) float64Zero
  let fac := M.add_rn float64One (M.mul_rn (f64 ((ps.length + G + 2 : ℕ) : ℝ)) (f64 ((2 : ℝ) ^ (-51 : ℤ))))
  M.mul_rn (cardSum Lb site G perRank) fac

noncomputable def packPieceWord (M : ArithModel) (ea eb : ℤ) (a b c : ℕ) (h l : Float64Val) : Word3 :=
  let t := (gridBits : ℤ) - ea - eb; let f := pow2i (if -900 ≤ t ∧ t ≤ 900 then t else 0)
  toWords (packPairV M (if c = 1 ∧ a < b then f.neg else f) h l)
def PackPieceNoReport (M : ArithModel) (ea eb : ℤ) (a b c : ℕ) (h l : Float64Val) : Prop :=
  let t := (gridBits : ℤ) - ea - eb; let g := if c = 1 ∧ a < b then (pow2i t).neg else pow2i t
  (-900 : ℤ) ≤ t ∧ t ≤ 900 ∧ PackPairNoReport M g rangeBits false h l ∧ ¬ (c = 1 ∧ a = b ∧ packPairV M g h l ≠ 0)

noncomputable def formFromPiecesSur (M : ArithModel) (Lb : ArithLibsV5) (site : ℕ)
    (cx : Bool) (n G : ℕ) (ps : List Piece) (e : ℕ → ℤ) (order : ℕ → ℕ) (i : ℕ) : Float64Val :=
  M.mul_rn (M.add_rn (M.add_rn (gridTerm M cx n)
    (M.mul_rn (formFromPiecesLoss M Lb site G ps (order i)) (exactPow2 (-2 * e (order i))))) underflowFloor) sumFactor
structure FormFromPiecesNoReport (M : ArithModel) (Lb : ArithLibsV5) (site : ℕ)
    (cx : Bool) (n G : ℕ) (ps : List Piece) (e : ℕ → ℤ) (pos order : ℕ → ℕ) : Prop where
  in_lower : ∀ p ∈ ps, p.InLowerTri n
  disjoint : PiecesDisjoint ps
  card_pos : 0 < G
  count_le : ps.length + G ≤ 2 ^ 20
  losses_nn : ∀ p ∈ ps,
    (match p.lossTop with | some v => ∀ t < p.bottom - p.top, (v t).IsFin ∧ 0 ≤ (v t).val | none => True) ∧
    (match p.lossLeft with | some v => ∀ t < p.right - p.left, (v t).IsFin ∧ 0 ≤ (v t).val | none => True)
  entries_ok : ∀ p ∈ ps, ∀ i < p.bottom - p.top, ∀ j < p.right - p.left,
    (p.top = p.left → j ≤ i) → ∀ c < nParts cx,
      let l := match p.lo with | none => float64Zero | some lo => lo i j c
      PackPieceNoReport M (e (p.top + i)) (e (p.left + j)) (pos (p.top + i)) (pos (p.left + j)) c (p.hi i j c) l
  sur_fin : ∀ i < n, (formFromPiecesSur M Lb site cx n G ps e order i).IsFin

noncomputable def realFormLoss (M : ArithModel) (S : StoredFormData) (fac r : ℕ) : Float64Val :=
  let i := r / nParts S.cx
  M.mul_rn (M.add_rn (M.mul_rn (M.mul_rn (M.mul_rn (S.sur i) (pow2Normal (2 * S.expo i)))
    (f64 (fac : ℝ))) sumFactor) underflowFloor) sumFactor
noncomputable def realFormZ (cx : Bool) (rows : ℕ → Option (ℕ × ℤ)) (u : ℕ → ℝ) (i : ℕ) : ℂ :=
  let val := fun r => match rows r with | none => (0 : ℝ) | some (_, s) => (s : ℝ) * u r
  if cx then ⟨val (2 * i), val (2 * i + 1)⟩ else ⟨val i, 0⟩

noncomputable def realFormEntry (M : ArithModel) (S : StoredFormData) (fac : ℕ)
    (rows : ℕ → Option (ℕ × ℤ)) (r c : ℕ) : Float64Val × Float64Val :=
  let k := nParts S.cx; let br := r / k; let bc := c / k
  let e := S.expo br + S.expo bc - (gridBits : ℤ)
  let sr : ℝ := match rows r with | none => 0 | some (_, s) => (s : ℝ)
  let sc : ℝ := match rows c with | none => 0 | some (_, s) => (s : ℝ)
  let pick := fun part =>
    let q := unpackReadPair M e (S.word br bc (if S.cx then (if r % 2 = c % 2 then 0 else 1) else 0))
    let v := if part = 0 then q.1 else q.2
    if S.cx ∧ r % 2 = 0 ∧ c % 2 = 1 then v.neg else v
  let scale := fun v => M.mul_rn (M.mul_rn v (M.mul_rn (f64 sr) (f64 (fac : ℝ)))) (f64 sc)
  (scale (pick 0), scale (pick 1))
structure RealFormNoReport (M : ArithModel) (S : StoredFormData) (fac : ℕ)
    (rows : ℕ → Option (ℕ × ℤ)) : Prop where
  fac_ok : fac = 1 ∨ fac = 2 ∨ fac = 4
  signs_pm1 : ∀ r < S.n * nParts S.cx, match rows r with | none => True | some (_, s) => s = 1 ∨ s = -1
  pow2_ok : ∀ i < S.n, Pow2NormalOK (2 * S.expo i)
  scale_ok : ∀ i < S.n, ∀ j ≤ i, UnpackScaleOK (S.expo i + S.expo j - (gridBits : ℤ))
  diag_real : S.cx = true → ∀ i < S.n, S.word i i 1 = zeroWords
  loss_fin : ∀ r < S.n * nParts S.cx, (realFormLoss M S fac r).IsFin
  entry_fin : ∀ r < S.n * nParts S.cx, ∀ c ≤ r,
    (realFormEntry M S fac rows r c).1.IsFin ∧ (realFormEntry M S fac rows r c).2.IsFin
  checksum_ok : True

def DiagImagZero (A : PairMat) (n : ℕ) : Prop :=
  ∀ i < n, fEq (A.hi i i 1) float64Zero ∧ fEq (A.lo i i 1) float64Zero
def StoredDiagImagZero (S : StoredFormData) : Prop := ∀ i < S.n, S.word i i 1 = zeroWords

noncomputable def frontMatrix (cx : Bool) (n : ℕ) (leaves : List (PairMat × (ℕ → ℕ) × ℕ))
    (forms : List (StoredFormData × (ℕ → ℕ))) (i j : ℕ) : ℂ :=
  let leafSum := (leaves.map fun L =>
    match (List.range L.2.2).find? (fun a => L.2.1 a = i), (List.range L.2.2).find? (fun b => L.2.1 b = j) with
    | some a, some b => L.1.herm cx a b | _, _ => 0).sum
  let formSum := (forms.map fun F =>
    match (List.range F.1.n).find? (fun a => F.2 a = i), (List.range F.1.n).find? (fun b => F.2 b = j) with
    | some a, some b => storedFormMatrix F.1 a b | _, _ => 0).sum
  if i < n ∧ j < n then leafSum + formSum else 0

noncomputable def denseSurplus (M : ArithModel) (Lb : ArithLibsV5) (site1 site2 n rounds nAdd : ℕ)
    (r r0 : ℕ → Float64Val) (asm : Option ((ℕ → Float64Val) × (ℕ → ℤ) × ℕ)) (i : ℕ) : Float64Val :=
  let eta := M.mul_rn float64Pow2Neg104 (f64 ((rounds + 2 * nAdd : ℕ) : ℝ))
  let s0 := M.add_rn (M.mul_rn (r i) (f64 (1 + (2 : ℝ) ^ (-51 : ℤ))))
    (M.mul_rn eta (M.add_rn (r0 i) (f64 (((rounds + 1) * n : ℕ) : ℝ))))
  let s1 := match asm with
    | none => s0
    | some (aRow, e, nAddends) =>
        let u := fun j => exactPow2 (-e j)
        let uSum := cardSum Lb site1 n u
        let auSum := cardSum Lb site2 n fun j => M.mul_rn (aRow j) (u j)
        M.add_rn s0 (M.add_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn float64Pow2Neg104
          (f64 (nAddends : ℝ))) (u i)) (M.add_rn (M.mul_rn (aRow i) uSum) auSum)) sumFactor) underflowFloor)
  M.mul_rn s1 sumFactor

noncomputable def kZeroSurplus (M : ArithModel) (Lb : ArithLibsV5) (site n N : ℕ)
    (amax : ℕ → Float64Val) (i : ℕ) : Float64Val :=
  M.mul_rn (M.mul_rn (M.mul_rn float64Pow2Neg104 (f64 (N : ℝ)))
    (M.add_rn (M.mul_rn (amax i) (f64 (n : ℝ))) (cardSum Lb site n amax))) sumFactor

noncomputable def packedSurplus (M : ArithModel) (cx : Bool) (n rounds nForms : ℕ)
    (rAll : ℕ → Float64Val) (i : ℕ) : Float64Val :=
  let apriori := M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn float64Pow2Neg104
    (f64 ((rounds + nForms + 1 : ℕ) : ℝ))) (f64 10)) (f64 (nParts cx : ℝ))) (f64 (n : ℝ))
  M.mul_rn (M.add_rn (M.mul_rn (rAll i) (f64 (1 + (2 : ℝ) ^ (-51 : ℤ)))) apriori) sumFactor
noncomputable def packedComplementSurplus (M : ArithModel) (cx : Bool) (n k : ℕ)
    (sur : ℕ → Float64Val) (i : ℕ) : Float64Val :=
  M.mul_rn (M.add_rn (sur (k + i)) (M.mul_rn (f64 (((n - k) * nParts cx : ℕ) : ℝ)) (f64 ((2 : ℝ) ^ (-92 : ℤ))))) sumFactor

def SurplusAccept (n k : ℕ) (delta : Float64Val) (sur : ℕ → Float64Val) : Prop :=
  (∀ i < k, fLt (sur i) delta) ∧ (∀ i < n, (sur i).IsFin)

def searchSortedPos (ids sub : List ℕ) : Option (List ℕ) :=
  let pos := sub.map fun v => (List.range ids.length).find? (fun p => decide (v ≤ ids.getD p 0))
  if pos.all Option.isSome then
    let ps := pos.map (fun op => op.getD 0)
    if (List.range sub.length).all (fun i => decide (ids.getD (ps.getD i 0) 0 = sub.getD i 0)) then some ps else none
  else none

structure BallMat where
  hi : Words
  lo : Words
  rad : Words
def BallMat.Contains (cx : Bool) (n : ℕ) (B : BallMat) (X : ℕ → ℕ → ℂ) : Prop :=
  ∀ i < n, ∀ j < n, (B.hi i j 0).IsFin ∧ (B.lo i j 0).IsFin ∧
    (cx = true → (B.hi i j 1).IsFin ∧ (B.lo i j 1).IsFin) ∧ (B.rad i j 0).IsFin ∧
    0 ≤ (B.rad i j 0).val ∧ ‖X i j - entryValue cx (fun c => (B.hi i j c, B.lo i j c))‖ ≤ (B.rad i j 0).val
def BallMat.LowOK (cx : Bool) (n : ℕ) (B : BallMat) : Prop :=
  ∀ i < n, ∀ j < n, ∀ c < nParts cx, |(B.lo i j c).val| ≤ 2 * u * |(B.hi i j c).val|
def zeroDiagImag (cx : Bool) (W : Words) : Words :=
  fun i j c => if cx = true ∧ i = j ∧ c = 1 then float64Zero else W i j c

noncomputable def formBelowBall (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (n nAdd : ℕ)
    (B : BallMat) (weights : Option (ℕ × (ℕ → Float64Val))) : PairMat × (ℕ → Float64Val) :=
  let h0 := zeroDiagImag cx B.hi; let l0 := zeroDiagImag cx B.lo
  let scales := fun i => match weights with
    | some (k, v) => if i < k then M.sqrt_rn (h0 i i 0).abs else v i | none => M.sqrt_rn (h0 i i 0).abs
  let ew := fun i => pow2Exponent (scales i)
  let w := fun i => exactPow2 (ew i); let iw := fun i => exactPow2 (-ew i)
  let S0 := absSumsSame M false B.rad none n (some iw) (some 0) zeroVec
  let S1 := if nAdd = 0 then zeroVec else absSumsSame M cx h0 (some l0) n (some iw) (some 0) zeroVec
  let cAdd := M.mul_rn float64Pow2Neg103 (f64 (nAdd : ℝ))
  let rb := fun i => fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ)))
    (M.mul_rn (M.mul_rn (M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd))) sumFactor) sumFactor)
  (diagAddMat M Lb (fun i => i < n) rb minusOne ⟨h0, l0⟩, rb)
def FormBelowBallNoReport (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (n nAdd : ℕ)
    (B : BallMat) (weights : Option (ℕ × (ℕ → Float64Val))) : Prop :=
  ∀ i < n, ((formBelowBall M Lb cx n nAdd B weights).2 i).IsFin

noncomputable def gramLowerBound (M : ArithModel) (Lb : ArithLibsV5) (sites : Fin 4 → ℕ)
    (cx : Bool) (n bits nAdd : ℕ) (plan : ModuliPlan) (rowA : ℕ → Row)
    (E : Option PairMat) : PairMat × (ℕ → Float64Val) :=
  let left := fun i => toIntegers M Lb (rowA i) bits none false cx
  let right := fun i => if cx then toIntegers M Lb (rowA i) bits none false false else left i
  let C := match E with | none => fun _ _ => zeroEntry | some em => em.entry
  let out := fun i j c => productOfIntegers M Lb plan (left i) (right j)
    ((left i).residues plan) ((right j).residues plan) float64One (C i j) c
  let Mh := fun i j c => (out i j c).outHi; let Ml := fun i j c => (out i j c).outLo
  let B := fun i => errorBound M (left i) (right i) float64One
  let ew := fun i => pow2Exponent (fMax (left i).norm (M.sqrt_rn (Mh i i 0).abs))
  let w := fun i => exactPow2 (ew i); let iw := fun i => exactPow2 (-ew i)
  let S0 := absSumsSame M cx Mh (some Ml) n (some iw) (some 0) zeroVec
  let S1 := match E with | none => zeroVec | some em => absSumsSame M cx em.hi (some em.lo) n (some iw) (some 0) zeroVec
  let wt := fun s v => cardSum Lb s n fun j => M.mul_rn (v j) (iw j)
  let c0 := M.mul_rn float64Pow2Neg104 (f64 ((1 + 2 * nAdd : ℕ) : ℝ))
  let shift := fun i =>
    let bi := B i
    let t1 := M.add_rn (M.mul_rn bi.1 (wt (sites 0) fun j => (B j).2.1)) (M.mul_rn bi.2.1 (wt (sites 1) fun j => (B j).1))
    let t2 := M.add_rn t1 (M.mul_rn bi.2.2.1 (wt (sites 2) fun j => (B j).2.2.2))
    let t3 := M.add_rn t2 (M.mul_rn bi.2.2.2 (wt (sites 3) fun j => (B j).2.2.1))
    let t4 := M.add_rn t3 (M.mul_rn (S0 i) c0)
    let t5 := M.add_rn t4 (M.mul_rn (S1 i) JoinSec5B.float64Pow2Neg145)
    fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ))) (M.mul_rn (M.mul_rn (M.mul_rn (w i) t5) sumFactor) sumFactor)
  (diagAddMat M Lb (fun i => i < n) shift minusOne ⟨Mh, Ml⟩, shift)
def GramLowerBoundNoReport (M : ArithModel) (Lb : ArithLibsV5) (sites : Fin 4 → ℕ)
    (cx : Bool) (n m bits nAdd : ℕ) (plan : ModuliPlan) (rowA : ℕ → Row) (E : Option PairMat) : Prop :=
  let left := fun i => toIntegers M Lb (rowA i) bits none false cx
  let right := fun i => if cx then toIntegers M Lb (rowA i) bits none false false else left i
  let C := match E with | none => fun _ _ => zeroEntry | some em => em.entry
  n < 2 ^ 22 ∧ m ≤ 2 ^ 50 ∧
  (∀ i < n, (rowA i).cx = cx ∧ (rowA i).inner = m ∧ (rowA i).innerExp = none ∧
    ToIntegersNoReport M Lb (rowA i) bits none ∧
    ∀ j ≤ i, ∀ c < nParts cx,
      ¬ (productOfIntegers M Lb plan (left i) (right j) ((left i).residues plan) ((right j).residues plan)
           float64One (C i j) c).fail) ∧
  (∀ i < n, ∀ a < (rowA i).nVals,
    match (rowA i).lo with | none => True | some l => |(l a).val| ≤ |((rowA i).hi a).val| / 8) ∧
  (∀ i < n, ((gramLowerBound M Lb sites cx n bits nAdd plan rowA E).2 i).IsFin)

noncomputable def columnWeights (M : ArithModel) (diag : ℕ → Float64Val) (first stop i : ℕ) : Float64Val :=
  let w := M.sqrt_rn (diag i).abs
  if first ≤ i ∧ i < stop then fClampMin (f64 ((2 : ℝ) ^ (-8 : ℤ))) w else w
noncomputable def batchFromBall (M : ArithModel) (Lb : ArithLibsV5) (siteR siteC : ℕ)
    (cx : Bool) (n nCols : ℕ) (B : BallMat) : PairMat × (ℕ → Float64Val) × (ℕ → Float64Val) × (ℕ → RealBall) :=
  let h0 := zeroDiagImag cx B.hi; let l0 := zeroDiagImag cx B.lo
  let w := fun i => exactPow2 (pow2Exponent (columnWeights M (fun j => h0 j j 0) (n - nCols) n i))
  let q := fun i j => if j ≤ i then M.div_rn (M.div_rn (B.rad i j 0) (w i)) (w j) else float64Zero
  let lowered := fun i => fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ)))
    (M.mul_rn (M.mul_rn (M.mul_rn (w i) (w i))
      (M.add_rn (cardSum Lb siteR n fun j => q i j) (cardSum Lb siteC n fun j => q j i)))
      (f64 (1 + (2 : ℝ) ^ (-29 : ℤ))))
  let rounding := fun i => M.mul_rn (M.add_rn (h0 i i 0).abs (lowered i)) float64Pow2Neg102
  let y := fun i =>
    let t := M.mul_rn (M.add_rn (lowered i) (rounding i)) roundUp
    ballAddRR M ⟨h0 i i 0, l0 i i 0, float64Zero⟩ (ballNegReal ⟨t, float64Zero, float64Zero⟩)
  (⟨fun i j c => if i = j ∧ c = 0 then (y i).hi else h0 i j c,
    fun i j c => if i = j ∧ c = 0 then (y i).lo else l0 i j c⟩, lowered, rounding, y)
def BatchFromBallNoReport (M : ArithModel) (Lb : ArithLibsV5) (siteR siteC : ℕ)
    (cx : Bool) (n nCols : ℕ) (B : BallMat) : Prop :=
  let res := batchFromBall M Lb siteR siteC cx n nCols B
  n < 2 ^ 22 ∧ ∀ i < n, fLe (res.2.2.2 i).rad (res.2.2.1 i) ∧ (res.2.1 i).IsFin

noncomputable def entryBound (M : ArithModel) (cx : Bool) (E : BallMat) (i j : ℕ) : Float64Val :=
  M.mul_rn (M.add_rn (M.mul_rn (M.add_rn (E.hi i j 0).abs (if cx then (E.hi i j 1).abs else float64Zero)) roundUp) (E.rad i j 0)) roundUp
noncomputable def lineSumsBound (M : ArithModel) (Lb : ArithLibsV5) (siteR siteC : ℕ)
    (cx : Bool) (m : ℕ) (E : BallMat) : Float64Val :=
  let b := entryBound M cx E
  fMax (maxVec m fun j => cardSum Lb siteC m fun i => b i j) (maxVec m fun i => cardSum Lb siteR m fun j => b i j)
noncomputable def factorEps (M : ArithModel) (Lb : ArithLibsV5) (siteR siteC : ℕ)
    (cx : Bool) (m : ℕ) (E : BallMat) : Float64Val :=
  M.mul_rn (lineSumsBound M Lb siteR siteC cx m E) sumFactor
def FactorEpsPass (M : ArithModel) (Lb : ArithLibsV5) (siteR siteC : ℕ)
    (cx : Bool) (m : ℕ) (E : BallMat) (bound : Float64Val) : Prop :=
  m ≤ 2 ^ 21 ∧ fLe bound float64One ∧ fLt (factorEps M Lb siteR siteC cx m E) bound

private lemma rn_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.rn x = x := by
  have h := M.rn_nearest x x hx.1; simp only [sub_self, abs_zero] at h; exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
private lemma ru_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.ru x = x := le_antisymm (M.ru_least x x hx.1 le_rfl) (M.ru_ge x)
private lemma roundRN_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have h := rn_exact M hx; unfold roundRNVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma roundRU_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : roundRUVal M.ru M.ru_mem x = .finite x hx := by
  have h := ru_exact M hx; unfold roundRUVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma mul_zero_left (M : ArithModel) {x : Float64Val} (hx : x.IsFin) : M.mul_rn float64Zero x = float64Zero := by
  cases x with | finite _ _ => rw [M.mul_rn_eq]; simpa [ieeeMul, float64Zero] using roundRN_exact M RoundingBallsAux.isFloat64_zero | _ => simp [Float64Val.IsFin] at hx
private lemma isFloat64_sf : IsFloat64 (1 + (2 : ℝ) ^ (-30 : ℤ)) := by convert isFloat64_dyadic (2 ^ 30 + 1) (-30) (by norm_num) (by norm_num) (by norm_num) using 1; push_cast; norm_num
private lemma isFloat64_ru : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := by convert isFloat64_dyadic (2 ^ 50 + 1) (-50) (by norm_num) (by norm_num) (by norm_num) using 1; push_cast; norm_num
private lemma cardSum_one_zero (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (s : ℕ) :
    cardSum Lb s 1 (fun _ => float64Zero) = float64Zero := by
  unfold cardSum; rw [dif_pos Nat.zero_lt_one]
  obtain ⟨T, hl, he⟩ := hO.out6_torch_numpy.2.2.2.1 s 1 Nat.zero_lt_one (fun _ => float64Zero)
  cases T with
  | leaf v => simpa [show v = float64Zero by simpa [OutsideFactsV2.SumTree.leafVals] using hl, OutsideFactsV2.SumTree.evalRN] using he
  | add l r =>
      have hne : ∀ t : OutsideFactsV2.SumTree, 1 ≤ t.leafVals.length := fun t => by
        induction t with | leaf _ => simp [OutsideFactsV2.SumTree.leafVals] | add _ _ ia ib => simp [OutsideFactsV2.SumTree.leafVals]; omega
      have hlen := hl.length_eq; have := hne l; have := hne r; simp [OutsideFactsV2.SumTree.leafVals] at hlen; omega
example : wordsToInt (toWords 5) = 5 ∧ wordsToInt (toWords (-5)) = -5 ∧
    negateWords (toWords 5) = toWords (-5) ∧ negateWords zeroWords = zeroWords := by
  decide +kernel
example : searchSortedPos [2, 5, 9] [2, 9] = some [0, 2] ∧ searchSortedPos [2, 5, 9] [4] = none := by decide
private lemma rn_bd (M : ArithModel) {x lo hi : ℝ} (hlo : IsFloat64 lo) (hhi : IsFloat64 hi) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    ∃ v hv, roundRNVal M.rn M.rn_mem x = .finite v hv ∧ lo ≤ v ∧ v ≤ hi := by
  have hge : lo ≤ M.rn x := by
    by_contra hc; push Not at hc; have hh := M.rn_nearest x lo hlo.1; rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at hh; linarith
  have hle : M.rn x ≤ hi := by
    by_contra hc; push Not at hc; have hh := M.rn_nearest x hi hhi.1; rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at hh; linarith
  have hmax : |M.rn x| ≤ omegaMax := abs_le.mpr ⟨(neg_le_of_abs_le hlo.2).trans hge, hle.trans (le_of_abs_le hhi.2)⟩
  exact ⟨M.rn x, ⟨M.rn_mem x, hmax⟩, by unfold roundRNVal; rw [dif_pos hmax], hge, hle⟩
example (M : ArithModel) : PendingHyp M [(float64One, 0)] 0 := by
  have h1 := RoundingBallsAux.isFloat64_one; have hfl := RoundingBallsAux.isFloat64_zpow (-900) (by norm_num) (by norm_num)
  have h2 := RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)
  have hsf_eq : sumFactor = .finite (1 + (2 : ℝ) ^ (-30 : ℤ)) isFloat64_sf := dif_pos isFloat64_sf
  have ha : M.add_rn float64Zero float64One = float64One := by rw [M.add_rn_eq]; simpa [ieeeAdd, float64Zero, float64One] using roundRN_exact M h1
  have hm1 : M.mul_rn float64One float64One = float64One := by rw [M.mul_rn_eq]; simpa [ieeeMul, float64One] using roundRN_exact M h1
  have hms : M.mul_rn float64One sumFactor = .finite (1 + (2 : ℝ) ^ (-30 : ℤ)) isFloat64_sf := by rw [hsf_eq, M.mul_rn_eq]; simpa [ieeeMul, float64One] using roundRN_exact M isFloat64_sf
  have hp : pendingSurplus M [(float64One, 0)] 0 = M.add_rn (.finite (1 + (2 : ℝ) ^ (-30 : ℤ)) isFloat64_sf) (.finite ((2 : ℝ) ^ (-900 : ℤ)) hfl) := by
    rw [pendingSurplus]; simp only [List.foldl_cons, List.foldl_nil, pendingTerm, show (2 : ℤ) * (0 - 0) = 0 by norm_num,
      exactPow2, show ¬(1023 < (0 : ℤ)) by norm_num, show (-1074 : ℤ) ≤ 0 by norm_num, ite_false, ite_true, zpow_zero,
      show f64 1 = float64One from dif_pos h1, hm1, ha, hms, show underflowFloor = .finite ((2 : ℝ) ^ (-900 : ℤ)) hfl from dif_pos hfl]
  have hfl_le : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 := by simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-900 : ℤ) ≤ -1)
  have h30_le : (2 : ℝ) ^ (-30 : ℤ) ≤ 1 / 2 := by simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-30 : ℤ) ≤ -1)
  obtain ⟨_, _, hveq, _, _⟩ := rn_bd M RoundingBallsAux.isFloat64_zero h2 (by positivity : (0 : ℝ) ≤ (1 + (2 : ℝ) ^ (-30 : ℤ)) + (2 : ℝ) ^ (-900 : ℤ))
    (calc (1 + (2 : ℝ) ^ (-30 : ℤ)) + (2 : ℝ) ^ (-900 : ℤ) ≤ 1 + 1 / 2 + 1 / 2 := by linarith
      _ = (2 : ℝ) ^ (1 : ℤ) := by norm_num)
  exact ⟨by norm_num, fun t ht => by simp at ht; subst ht; exact ⟨trivial, zero_le_one⟩, fun t ht => by simp at ht; subst ht; exact Or.inl (by norm_num),
    by rw [hp, M.add_rn_eq]; change (roundRNVal M.rn M.rn_mem _).IsFin; rw [hveq]; trivial⟩
example (M : ArithModel) : PackPairNoReport M float64One 94 true float64One float64Zero := by
  have h1 := RoundingBallsAux.isFloat64_one; have h0 := RoundingBallsAux.isFloat64_zero; have h93 := RoundingBallsAux.isFloat64_zpow 93 (by norm_num) (by norm_num)
  have hhalf := RoundingBallsAux.isFloat64_zpow (-1) (by norm_num) (by norm_num)
  have hm1 : M.mul_rn float64One float64One = float64One := by rw [M.mul_rn_eq]; simpa [ieeeMul, float64One] using roundRN_exact M h1
  have hs1 : M.sub_rn float64One float64One = float64Zero := by rw [M.sub_rn_eq]; simpa [ieeeAdd, Float64Val.neg, float64One, float64Zero] using roundRN_exact M h0
  have hs0 : M.sub_rn float64Zero float64Zero = float64Zero := by rw [M.sub_rn_eq]; simpa [ieeeAdd, Float64Val.neg, float64Zero] using roundRN_exact M h0
  have hr1 : rintF float64One = float64One := by simp [rintF, float64One, show rintZ 1 = 1 by simp [rintZ, Int.fract], f64, h1]
  have hr0 : rintF float64Zero = float64Zero := by simp [rintF, float64Zero, show rintZ 0 = 0 by simp [rintZ, Int.fract], f64, h0]
  have hm01 : M.mul_rn float64Zero float64One = float64Zero := mul_zero_left M (x := float64One) trivial
  have hbd : M.mul_rn (pow2i 94) (f64 (1 / 2)) = .finite ((2 : ℝ) ^ (93 : ℤ)) h93 := by
    rw [pow2i_eq 94 (by norm_num) (by norm_num),
      show f64 (1 / 2) = .finite ((2 : ℝ) ^ (-1 : ℤ)) hhalf by unfold f64; rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, dif_pos hhalf], M.mul_rn_eq]
    have hmul : (2 : ℝ) ^ (94 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ) ^ (93 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    change roundRNVal M.rn M.rn_mem ((2 : ℝ) ^ (94 : ℤ) * (2 : ℝ) ^ (-1 : ℤ)) = _; rw [hmul]; exact roundRN_exact M h93
  have hnot : ¬ fLt float64One.abs (f64 ((2 : ℝ) ^ (-400 : ℤ))) := by
    have h400 := RoundingBallsAux.isFloat64_zpow (-400) (by norm_num) (by norm_num)
    rw [show f64 ((2 : ℝ) ^ (-400 : ℤ)) = .finite ((2 : ℝ) ^ (-400 : ℤ)) h400 from dif_pos h400]
    simp only [Float64Val.abs, abs_one, fLt, float64One, not_lt]; exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩
  · change fLe (rintF (M.mul_rn float64One float64One)).abs (pow2i 94)
    rw [hm1, hr1, pow2i_eq 94 (by norm_num) (by norm_num)]; simp only [Float64Val.abs, abs_one, fLe, float64One]
    simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 94)
  · rw [hbd]; change fLe (rintF (M.mul_rn float64Zero float64One)).abs (.finite ((2 : ℝ) ^ (93 : ℤ)) h93)
    rw [hm01, hr0]; simp [Float64Val.abs, float64Zero, fLe]
  · unfold nearestInt128; dsimp only; rw [hm1, hr1, hs1, if_neg (by tauto)]; simp [fEq, float64Zero]
  · unfold nearestInt128; dsimp only; rw [hm01, hr0, hs0, if_neg (by simp [fEq, float64Zero])]; simp [fEq, float64Zero]
example : RelabelValid ⟨false, [10, 20], [0, 2], fun _ => 0, fun _ => float64Zero,
    fun _ => float64Zero, fun _ => float64Zero, fun _ _ _ => zeroWords⟩
    [10, 20] (fun i => 1 - i) (fun i => if i = 0 then 1 else -1) :=
  ⟨rfl, by simp, fun i hi => by simp [StoredFormData.n] at hi ⊢,
    fun i hi j hj h => by simp [StoredFormData.n] at hi hj; omega, fun _ _ => by split <;> simp, trivial⟩
example : let p1 : Piece := ⟨0, 1, 0, 1, 0, fun _ _ _ => float64One, none, some (fun _ => float64Zero), none⟩
          let p2 : Piece := ⟨1, 2, 0, 1, 0, fun _ _ _ => float64Zero, none, none, none⟩
          p1.InLowerTri 2 ∧ p2.InLowerTri 2 ∧ PiecesDisjoint [p1, p2] :=
  ⟨⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨rfl, rfl⟩⟩,
   ⟨by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩, by simp [PiecesDisjoint]; omega⟩
example (M : ArithModel) : RealFormNoReport M
    ⟨false, [0], [0, 1], fun _ => 0, fun _ => float64Zero, fun _ => float64One,
      fun _ => float64One, fun _ _ _ => zeroWords⟩ 1 (fun _ => some (0, 1)) := by
  have h0 := RoundingBallsAux.isFloat64_zero; have h1 := RoundingBallsAux.isFloat64_one
  have hfl := RoundingBallsAux.isFloat64_zpow (-900) (by norm_num) (by norm_num)
  have hfs : IsFloat64 ((2 : ℝ) ^ (-900 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by convert isFloat64_dyadic (2 ^ 30 + 1) (-930) (by norm_num) (by norm_num) (by norm_num) using 1; push_cast; rw [show (-930 : ℤ) = -900 + -30 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hadd0 : M.add_rn float64Zero (.finite ((2 : ℝ) ^ (-900 : ℤ)) hfl) = .finite ((2 : ℝ) ^ (-900 : ℤ)) hfl := by rw [M.add_rn_eq]; simpa [ieeeAdd, float64Zero] using roundRN_exact M hfl
  have hprod : M.mul_rn (.finite ((2 : ℝ) ^ (-900 : ℤ)) hfl) (.finite (1 + (2 : ℝ) ^ (-30 : ℤ)) isFloat64_sf) = .finite ((2 : ℝ) ^ (-900 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ))) hfs := by rw [M.mul_rn_eq]; simpa [ieeeMul] using roundRN_exact M hfs
  refine ⟨Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => ⟨by norm_num, by norm_num⟩,
    fun _ _ _ _ => ⟨by norm_num [gridBits], by norm_num [gridBits]⟩, fun h => by simp at h, ?_, ?_, trivial⟩
  · intro r _; simp only [realFormLoss, mul_zero, pow2Normal,
      show (-1022 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1023 by norm_num, and_self, ite_true,
      show f64 ((2 : ℝ) ^ (0 : ℤ)) = float64One by simp [f64, float64One, h1],
      show f64 ((1 : ℕ) : ℝ) = float64One by simp [f64, float64One, h1],
      show sumFactor = .finite (1 + (2 : ℝ) ^ (-30 : ℤ)) isFloat64_sf from dif_pos isFloat64_sf,
      show underflowFloor = .finite ((2 : ℝ) ^ (-900 : ℤ)) hfl from dif_pos hfl,
      mul_zero_left M (x := float64One) trivial, mul_zero_left M (x := .finite (1 + (2 : ℝ) ^ (-30 : ℤ)) isFloat64_sf) trivial, hadd0, hprod, Float64Val.IsFin]
  · intro r hr c hc
    obtain rfl : r = 0 := by simp [StoredFormData.n, nParts] at hr; omega
    obtain rfl : c = 0 := by omega
    have hq : wordsToPair M zeroWords = (float64Zero, float64Zero) := by
      have ha0 : M.add_rn float64Zero float64Zero = float64Zero := by rw [M.add_rn_eq]; simpa [ieeeAdd, float64Zero] using roundRN_exact M h0
      have hs0 : M.sub_rn float64Zero float64Zero = float64Zero := by rw [M.sub_rn_eq]; simpa [ieeeAdd, Float64Val.neg, float64Zero] using roundRN_exact M h0
      unfold wordsToPair; dsimp only [zeroWords, i64OfU64]; norm_num
      rw [show f64 (0 : ℝ) = float64Zero by simp [f64, float64Zero, h0], pow2i_eq 43 (by norm_num) (by norm_num),
          mul_zero_left M (x := .finite ((2 : ℝ) ^ (43 : ℤ)) (RoundingBallsAux.isFloat64_zpow 43 (by norm_num) (by norm_num))) trivial]
      simp [sumExact, ha0, hs0]
    have hrm : unpackReadPair M (-92) zeroWords = (float64Zero, float64Zero) := by
      unfold unpackReadPair; rw [if_pos (by norm_num), hq, pow2i_eq (-92) (by norm_num) (by norm_num)]
      exact Prod.ext (mul_zero_left M (x := .finite ((2 : ℝ) ^ (-92 : ℤ)) (RoundingBallsAux.isFloat64_zpow (-92) (by norm_num) (by norm_num))) trivial) (mul_zero_left M (x := .finite ((2 : ℝ) ^ (-92 : ℤ)) (RoundingBallsAux.isFloat64_zpow (-92) (by norm_num) (by norm_num))) trivial)
    have hf1 : f64 (1 : ℝ) = float64One := by simp [f64, float64One, h1]
    have hm11 : M.mul_rn float64One float64One = float64One := by rw [M.mul_rn_eq]; simpa [ieeeMul, float64One] using roundRN_exact M h1
    simp only [realFormEntry, Nat.zero_mod, zero_add, zero_sub, gridBits, Nat.cast_ofNat, Int.cast_one, Nat.cast_one, hrm,
      Bool.false_eq_true, false_and, ite_false, ite_true, Nat.one_ne_zero, hf1, hm11,
      mul_zero_left M (x := float64One) trivial]; exact ⟨trivial, trivial⟩
example (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) :
    let Z : BallMat := ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero, fun _ _ _ => float64Zero⟩
    FactorEpsPass M Lb 0 0 false 1 Z float64One ∧
    FormBelowBallNoReport M Lb false 1 0 Z none ∧
    BatchFromBallNoReport M Lb 0 0 false 1 0 Z := by
  have h0 := RoundingBallsAux.isFloat64_zero; have h600 := RoundingBallsAux.isFloat64_zpow (-600) (by norm_num) (by norm_num)
  have ha0 : M.add_rn float64Zero float64Zero = float64Zero := by rw [M.add_rn_eq]; simpa [ieeeAdd, float64Zero] using roundRN_exact M h0
  have hsq0 : M.sqrt_rn float64Zero = float64Zero := by rw [M.sqrt_rn_eq]; simpa [float64Zero] using roundRN_exact M h0
  have hd0 : M.div_rn float64Zero float64One = float64Zero := by rw [show float64Zero = .finite 0 h0 from rfl, show float64One = .finite 1 RoundingBallsAux.isFloat64_one from rfl, M.div_rn_fin _ _ _ _ one_ne_zero]; simpa [float64Zero] using roundRN_exact M h0
  have hru0 : M.add_ru float64Zero float64Zero = float64Zero := by rw [M.add_ru_eq]; simpa [ieeeAdd, float64Zero] using roundRU_exact M h0
  have hmu0 : ∀ x : Float64Val, x.IsFin → M.mul_ru float64Zero x = float64Zero := fun x hx => by cases x with | finite _ _ => rw [M.mul_ru_eq]; simpa [ieeeMul, float64Zero] using roundRU_exact M h0 | _ => simp [Float64Val.IsFin] at hx
  have hm0r : M.mul_rn float64Pow2Neg103 float64Zero = float64Zero := by rw [M.mul_rn_eq]; simpa [ieeeMul, float64Pow2Neg103, float64Zero] using roundRN_exact M h0
  have hm0_all : ∀ x : Float64Val, x.IsFin → M.mul_rn float64Zero x = float64Zero := fun x hx => mul_zero_left M hx
  have hcs0 : ∀ s, Lb.reduceSumCard s Nat.zero_lt_one (fun _ : Fin 1 => float64Zero) = float64Zero := fun s => by simpa [cardSum, dif_pos Nat.zero_lt_one] using cardSum_one_zero M Lb hO s
  have h29 : IsFloat64 (1 + (2 : ℝ) ^ (-29 : ℤ)) := by convert isFloat64_dyadic (2 ^ 29 + 1) (-29) (by norm_num) (by norm_num) (by norm_num) using 1; push_cast; norm_num
  have h599 := RoundingBallsAux.isFloat64_zpow (-599) (by norm_num) (by norm_num); have h702 := RoundingBallsAux.isFloat64_zpow (-702) (by norm_num) (by norm_num); have h598 := RoundingBallsAux.isFloat64_zpow (-598) (by norm_num) (by norm_num)
  have hfl102 : M.mul_rn (.finite ((2 : ℝ) ^ (-600 : ℤ)) h600) float64Pow2Neg102 = .finite ((2 : ℝ) ^ (-702 : ℤ)) h702 := by
    rw [M.mul_rn_eq]; change roundRNVal M.rn M.rn_mem ((2 : ℝ) ^ (-600 : ℤ) * (2 : ℝ) ^ (-102 : ℤ)) = _
    rw [show (2 : ℝ) ^ (-600 : ℤ) * (2 : ℝ) ^ (-102 : ℤ) = (2 : ℝ) ^ (-702 : ℤ) by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]; exact roundRN_exact M h702
  have hru_eq : roundUp = .finite (1 + (2 : ℝ) ^ (-50 : ℤ)) isFloat64_ru := dif_pos isFloat64_ru; have hsf_eq : sumFactor = .finite (1 + (2 : ℝ) ^ (-30 : ℤ)) isFloat64_sf := dif_pos isFloat64_sf
  have habs0 : float64Zero.abs = float64Zero := by simp [Float64Val.abs, float64Zero]
  have hfmax0 : fMax float64Zero float64Zero = float64Zero := by simp [fMax, float64Zero]
  have hf1 : f64 (1 : ℝ) = float64One := by simp [f64, float64One, RoundingBallsAux.isFloat64_one]
  have hfl600 : f64 ((2 : ℝ) ^ (-600 : ℤ)) = .finite ((2 : ℝ) ^ (-600 : ℤ)) h600 := dif_pos h600
  have hpow0 : pow2Exponent float64Zero = 0 := by simp [pow2Exponent, float64Zero]
  have hm10 : M.mul_rn float64One float64Zero = float64Zero := by rw [M.mul_rn_eq]; simpa [ieeeMul, float64One, float64Zero] using roundRN_exact M h0
  have hm11 : M.mul_rn float64One float64One = float64One := by rw [M.mul_rn_eq]; simpa [ieeeMul, float64One] using roundRN_exact M RoundingBallsAux.isFloat64_one
  have hexp0 : exactPow2 0 = float64One := by simp [exactPow2, hf1]
  have hclamp0 : fClampMin (.finite ((2 : ℝ) ^ (-600 : ℤ)) h600) float64Zero = .finite ((2 : ℝ) ^ (-600 : ℤ)) h600 := by simp [fClampMin, fMax, float64Zero]
  refine ⟨⟨by norm_num, by simp [fLe, float64One], ?_⟩, ?_, ⟨by norm_num, ?_⟩⟩
  · have hbe : entryBound M false ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero, fun _ _ _ => float64Zero⟩ 0 0 = float64Zero := by
      simp only [entryBound, habs0, Bool.false_eq_true, ite_false, ha0, hru_eq, hm0_all _ (show Float64Val.IsFin (.finite _ isFloat64_ru) from trivial)]
    simp only [factorEps, lineSumsBound, maxVec, List.range_one, List.foldl_cons, List.foldl_nil, cardSum, dif_pos Nat.zero_lt_one,
      show (fun i : Fin 1 => entryBound M false ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero, fun _ _ _ => float64Zero⟩ ↑i 0) = fun _ => float64Zero from funext fun i => by fin_cases i; exact hbe,
      show (fun j : Fin 1 => entryBound M false ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero, fun _ _ _ => float64Zero⟩ 0 ↑j) = fun _ => float64Zero from funext fun j => by fin_cases j; exact hbe,
      hcs0, hfmax0, hsf_eq, hm0_all _ (show Float64Val.IsFin (.finite _ isFloat64_sf) from trivial)]; simp [fLt, float64Zero, float64One]
  · intro i hi; obtain rfl : i = 0 := by omega
    have hS0 : absSumsSame M false (fun _ _ _ => float64Zero) none 1 (some fun _ => float64One) (some 0) zeroVec 0 = float64Zero := by
      have hm_if : ∀ c : Prop, [Decidable c] → M.mul_ru float64Zero (if c then float64One else float64Zero) = float64Zero := fun c _ => by
        by_cases h : c <;> simp [h, hmu0 float64One trivial, hmu0 float64Zero trivial]
      simp [absSumsSame, absSumsCol, absSumsRow, absPartCol, absPartRow, absEntry, absStored, absSkip, Rnd2aDefs.u32,
        warpSumRU, warpStep, weightOr1, ceilDiv, habs0, hru0, hm_if, zeroVec, hmu0 float64Zero trivial, List.range_succ, List.range_zero]
    simp only [formBelowBall, zeroDiagImag, Bool.false_eq_true, false_and, ite_false, ite_true, habs0, hsq0, hpow0, neg_zero, hexp0, hS0,
      show f64 ((0 : ℕ) : ℝ) = float64Zero by simp [f64, float64Zero, h0], hfl600, zeroVec, hm0r, hm10,
      hm0_all float64Zero trivial, hm0_all _ (show Float64Val.IsFin (.finite _ isFloat64_sf) from trivial),
      ha0, hsf_eq, hclamp0, Float64Val.IsFin]
  · intro i hi; obtain rfl : i = 0 := by omega
    simp only [batchFromBall, zeroDiagImag, Bool.false_eq_true, false_and, ite_false, Nat.sub_zero, columnWeights,
      show ∀ k : ℕ, ¬(1 ≤ k ∧ k < 1) from fun _ => by omega, habs0, hsq0, hpow0, hexp0, hfl600, hm11, hm10,
      show f64 (1 + (2 : ℝ) ^ (-29 : ℤ)) = .finite (1 + (2 : ℝ) ^ (-29 : ℤ)) h29 from dif_pos h29, cardSum, dif_pos Nat.zero_lt_one,
      show (fun j : Fin 1 => if (j : ℕ) ≤ 0 then M.div_rn (M.div_rn float64Zero float64One) float64One else float64Zero) = fun _ => float64Zero from funext fun j => by fin_cases j; simp [hd0],
      show (fun j : Fin 1 => if 0 ≤ (j : ℕ) then M.div_rn (M.div_rn float64Zero float64One) float64One else float64Zero) = fun _ => float64Zero from funext fun j => by fin_cases j; simp [hd0],
      hcs0, ha0, hm0_all _ (show Float64Val.IsFin (.finite _ h29) from trivial), hclamp0,
      show M.add_rn float64Zero (.finite ((2 : ℝ) ^ (-600 : ℤ)) h600) = .finite ((2 : ℝ) ^ (-600 : ℤ)) h600 by rw [M.add_rn_eq]; simpa [ieeeAdd, float64Zero] using roundRN_exact M h600,
      hfl102, ballAddRR, ballNegReal, magReal, hru_eq, Float64Val.IsFin, and_true]
    obtain ⟨s, hsF, hseq, _, hsle⟩ := rn_bd M h0 h599 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-600 : ℤ) + (2 : ℝ) ^ (-702 : ℤ)) (by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-702 : ℤ) ≤ -600)
      have : (2 : ℝ) ^ (-600 : ℤ) + (2 : ℝ) ^ (-600 : ℤ) = (2 : ℝ) ^ (-599 : ℤ) := by rw [← two_mul, show (-599 : ℤ) = 1 + -600 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      linarith)
    have ht_hi : s * (1 + (2 : ℝ) ^ (-50 : ℤ)) ≤ (2 : ℝ) ^ (-598 : ℤ) := by
      have h1 : 1 + (2 : ℝ) ^ (-50 : ℤ) ≤ 2 := by linarith [zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-50 : ℤ) ≤ 0)]
      calc s * (1 + (2 : ℝ) ^ (-50 : ℤ)) ≤ (2 : ℝ) ^ (-599 : ℤ) * 2 := mul_le_mul hsle h1 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (-598 : ℤ) := by rw [mul_comm, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    obtain ⟨t, htF, hteq, ht0', htle⟩ := rn_bd M h0 h598 (by positivity) ht_hi
    rw [show M.add_rn (.finite ((2 : ℝ) ^ (-600 : ℤ)) h600) (.finite ((2 : ℝ) ^ (-702 : ℤ)) h702) = .finite s hsF by rw [M.add_rn_eq]; exact hseq,
        show M.mul_rn (.finite s hsF) (.finite (1 + (2 : ℝ) ^ (-50 : ℤ)) isFloat64_ru) = .finite t htF by rw [M.mul_rn_eq]; exact hteq]
    have hadd_ru : M.add_ru float64Zero (.finite t htF) = .finite t htF := by rw [M.add_ru_eq]; simpa [ieeeAdd, float64Zero] using roundRU_exact M htF
    rw [show (Float64Val.finite t htF).neg.abs = .finite t htF by simp [Float64Val.neg, Float64Val.abs, abs_of_nonneg ht0'], hadd_ru, hru0, show M.fma_ru (.finite t htF) float64Pow2Neg104 float64Zero = roundRUVal M.ru M.ru_mem (t * (2 : ℝ) ^ (-104 : ℤ)) by rw [M.fma_ru_eq]; simp [ieeeFma, float64Pow2Neg104, float64Zero]]
    have hp : t * (2 : ℝ) ^ (-104 : ℤ) ≤ (2 : ℝ) ^ (-702 : ℤ) := calc t * (2 : ℝ) ^ (-104 : ℤ) ≤ (2 : ℝ) ^ (-598 : ℤ) * (2 : ℝ) ^ (-104 : ℤ) := mul_le_mul_of_nonneg_right htle (by positivity)
      _ = (2 : ℝ) ^ (-702 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have hru_le := M.ru_least _ _ h702.1 hp
    have hru_max : |M.ru (t * (2 : ℝ) ^ (-104 : ℤ))| ≤ omegaMax := by rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ t * (2 : ℝ) ^ (-104 : ℤ)).trans (M.ru_ge _))]; exact hru_le.trans (by simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-702 : ℤ))] using h702.2)
    unfold roundRUVal; rw [dif_pos hru_max]; exact hru_le
end Rnd2bDefs
end NSOrbit
