import NSOrbit.Statements.Rnd3aDefsA

open scoped BigOperators Classical
open NSOrbit.Rnd3a

namespace NSOrbit

namespace Rnd5a

noncomputable section

def eps50 : Float64Val :=
  .finite ((2 : ℝ) ^ (-50 : ℤ)) (RoundingBallsAux.isFloat64_zpow (-50) (by norm_num) (by norm_num))

def eps4 : Float64Val :=
  .finite ((2 : ℝ) ^ (-48 : ℤ)) (RoundingBallsAux.isFloat64_zpow (-48) (by norm_num) (by norm_num))

def ulp52 : Float64Val :=
  .finite ((2 : ℝ) ^ (-52 : ℤ)) (RoundingBallsAux.isFloat64_zpow (-52) (by norm_num) (by norm_num))

def pow2Neg51 : Float64Val :=
  .finite ((2 : ℝ) ^ (-51 : ℤ)) (RoundingBallsAux.isFloat64_zpow (-51) (by norm_num) (by norm_num))

def pow2Neg61 : Float64Val :=
  .finite ((2 : ℝ) ^ (-61 : ℤ)) (RoundingBallsAux.isFloat64_zpow (-61) (by norm_num) (by norm_num))

def halfF : Float64Val :=
  .finite ((2 : ℝ) ^ (-1 : ℤ)) (RoundingBallsAux.isFloat64_zpow (-1) (by norm_num) (by norm_num))

def tiny1000 : ℝ := (2 : ℝ) ^ (-1000 : ℤ)

def c15 (M : ArithModel) : Float64Val := toFloat M (1 / 10 ^ 15)
def c14 (M : ArithModel) : Float64Val := toFloat M (1 / 10 ^ 14)
def c13 (M : ArithModel) : Float64Val := toFloat M (1 / 10 ^ 13)
def c12 (M : ArithModel) : Float64Val := toFloat M (1 / 10 ^ 12)
def c11 (M : ArithModel) : Float64Val := toFloat M (1 / 10 ^ 11)
def c300 (M : ArithModel) : Float64Val := toFloat M (1 / 10 ^ 300)

def oneAdd1e15 (M : ArithModel) : Float64Val := M.add_rn float64One (c15 M)
def oneAdd1e14 (M : ArithModel) : Float64Val := M.add_rn float64One (c14 M)
def oneAdd1e12 (M : ArithModel) : Float64Val := M.add_rn float64One (c12 M)
def oneSub1e12 (M : ArithModel) : Float64Val := M.sub_rn float64One (c12 M)
def margin (M : ArithModel) : Float64Val := M.add_rn float64One (c11 M)
def oneAdd1e10 (M : ArithModel) : Float64Val := M.add_rn float64One (toFloat M (1 / 10 ^ 10))

def pySite : ℕ := 0

structure HLib (M : ArithModel) (L : ArithLibsV5) : Prop where
  npSquare_eq : ∀ a : Float64Val, L.npSquare a = M.mul_rn a a
  powInt_count : ∀ (site : ℕ) (x : ℝ) (p : ℕ), 0 ≤ x → (p = 2 ∨ p = 3) →
    HasCount 8 (x ^ p) (L.powIntHost site x (p : ℤ))
  powHalf_count : ∀ (site : ℕ) (x : ℝ), 0 ≤ x →
    HasCount 8 (Real.sqrt x) (L.powHost site x (1 / 2))
  hypot_count : ∀ (site : ℕ) (x y : ℝ),
    HasCount 8 (Real.sqrt (x ^ 2 + y ^ 2)) (L.hypotHost site x y)
  arbMid_eq : ∀ m : ℝ, L.arfGetD m = M.rn m
  flintInt_count : ∀ n : ℤ, HasCount 3 (|(n : ℝ)|) (|L.flintIntToFloat n|) ∧
    (0 ≤ n → 0 ≤ L.flintIntToFloat n) ∧ (n < 0 → L.flintIntToFloat n ≤ 0)

def cabsHypot (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (re im : Float64Val) : Float64Val :=
  match re, im with
  | .finite x _, .finite y _ => toFloat M (L.hypotHost site x y)
  | .nan, _ | _, .nan => .nan
  | _, _ => .posInf

inductive MonitorOp where
  | mul
  | div
  | pow

def ExamineNoEvent (a b res : Float64Val) (op : MonitorOp) : Prop :=
  ¬ (res.IsFin ∧ |res.val| < tiny1000 ∧ a.val ≠ 0 ∧
      match op with
      | .mul => b.val ≠ 0
      | .div => b.IsFin
      | .pow => True)

def smallestNonzero (xs : List Float64Val) : Float64Val :=
  xs.foldl (fun acc x =>
    if x.IsFin ∧ 0 < |x.val| then
      if acc.IsFin then (if |x.val| < acc.val then x.abs else acc) else x.abs
    else acc) .posInf

def SumOfProductsNoEvent (M : ArithModel) (operands : List (List Float64Val)) : Prop :=
  (∀ o ∈ operands, ∀ x ∈ o, x.IsFin) ∧
  let p := operands.foldl (fun acc o =>
    let s := smallestNonzero o
    let factor := if s.IsFin ∧ s.val < 1 then s else float64One
    M.mul_rn acc factor) float64One
  p.IsFin ∧ tiny1000 ≤ p.val

def lowered (M : ArithModel) (ts : List Float64Val) : Float64Val :=
  let s := ts.foldl (fun acc t => M.add_rn acc t) float64Zero
  let a := ts.foldl (fun acc t => M.add_rn acc t.abs) float64Zero
  M.sub_rn s (M.mul_rn (c11 M) a)

def ReprRoundTrip (M : ArithModel) (dec : Float64Val → ℝ) : Prop :=
  ∀ x : Float64Val, x.IsFin → M.rn (dec x) = x.val

structure MidRad where
  mid : Float64Val
  rad : Float64Val

structure CMidRad where
  re : Float64Val
  im : Float64Val
  rad : Float64Val

namespace MidRad

def plain (x : Float64Val) : MidRad := ⟨x, float64Zero⟩

def Contains (b : MidRad) (x : ℝ) : Prop :=
  b.mid.IsFin ∧ b.rad.IsFin ∧ 0 ≤ b.rad.val ∧ |x - b.mid.val| ≤ b.rad.val

def neg (a : MidRad) : MidRad := ⟨a.mid.neg, a.rad⟩

def add (M : ArithModel) (a b : MidRad) : MidRad :=
  let total := M.add_rn a.mid b.mid
  let oneAddEps := M.add_rn float64One eps50
  ⟨total, M.mul_rn (M.add_rn (M.add_rn a.rad b.rad) (M.mul_rn eps50 total.abs)) oneAddEps⟩

def sub (M : ArithModel) (a b : MidRad) : MidRad := a.add M b.neg

def mul (M : ArithModel) (a b : MidRad) : MidRad :=
  let product := M.mul_rn a.mid b.mid
  let oneAddEps4 := M.add_rn float64One eps4
  let spread := M.add_rn (M.add_rn (M.mul_rn a.mid.abs b.rad) (M.mul_rn b.mid.abs a.rad))
    (M.mul_rn a.rad b.rad)
  ⟨product, M.mul_rn (M.add_rn (M.add_rn spread (M.mul_rn eps4 product.abs)) (c300 M)) oneAddEps4⟩

def upper (M : ArithModel) (a : MidRad) : Float64Val :=
  M.mul_rn (M.add_rn a.mid.abs a.rad) (M.add_rn float64One eps4)

def lower (M : ArithModel) (a : MidRad) : Float64Val :=
  pyMax (M.sub_rn (M.mul_rn a.mid.abs (M.sub_rn float64One eps4)) a.rad) float64Zero

end MidRad

namespace CMidRad

def realPart (a : CMidRad) : MidRad := ⟨a.re, a.rad⟩

def upper (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (a : CMidRad) : Float64Val :=
  M.mul_rn (M.add_rn (cabsHypot M L site a.re a.im) a.rad) (M.add_rn float64One eps4)

end CMidRad

def fromBall (M : ArithModel) (L : ArithLibsV5) (midR radR : ℝ) : MidRad :=
  let mid := toFloat M (L.arfGetD midR)
  let rad := toFloat M (L.arfGetD radR)
  ⟨mid, M.add_rn (M.add_rn (M.mul_rn rad (oneAdd1e10 M)) (M.mul_rn mid.abs ulp52)) (c300 M)⟩

def meshQ (M : ArithModel) (q : MidRad) : MidRad :=
  let qLo := pyMax (M.sub_rn q.mid q.rad) float64Zero
  let qHi := M.add_rn q.mid q.rad
  let h := M.sqrt_rn qHi
  let l := M.sqrt_rn qLo
  ⟨M.mul_rn (M.add_rn h l) halfF,
    M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn h l) halfF) (oneAdd1e12 M)) (c15 M)⟩

def differencedCoeff (M : ArithModel) (L : ArithLibsV5) (deg : ℕ)
    (a0 a1 : ℝ) (e0 e1 k0 k1 : Float64Val) : ℝ × Float64Val :=
  let gap := M.sub_rn k1 k0
  let factor := M.div_rn (toFloat M (deg : ℝ)) gap
  let diff := L.ldMul (L.ldSub a1 a0) (L.ldOfFloat64 factor.val)
  let size := toFloat M (L.ldToFloat64 (L.ldAdd |a1| |a0|))
  let diffAbs := toFloat M (L.ldToFloat64 |diff|)
  let bound := M.mul_rn
    (M.add_rn
      (M.add_rn (M.mul_rn (M.add_rn e1 e0) factor)
        (M.mul_rn (M.mul_rn pow2Neg61 size) factor))
      (M.mul_rn pow2Neg51 diffAbs))
    (oneAdd1e12 M)
  (diff, bound)

def bezierWeight (M : ArithModel) (L : ArithLibsV5) (p q : ℤ) : Float64Val :=
  M.div_rn (toFloat M (L.flintIntToFloat p)) (toFloat M (L.flintIntToFloat q))

def hullErrEntry (M : ArithModel) (L : ArithLibsV5) (a : ℝ) (err : Float64Val) : Float64Val :=
  M.add_rn err (M.mul_rn ulp52 (toFloat M (L.ldToFloat64 |a|)))

def onCellsReal (L : ArithLibsV5) (siteT siteX : ℕ) {dt dx : ℕ}
    (Wt : Fin (dt + 1) → Fin (dt + 1) → Float64Val)
    (Wx : Fin (dx + 1) → Fin (dx + 1) → Float64Val)
    (f : Fin (dt + 1) → Fin (dx + 1) → Float64Val) :
    Fin (dt + 1) → Fin (dx + 1) → Float64Val :=
  let inT : Fin (dt + 1) → Fin (dx + 1) → Float64Val :=
    fun j l => L.matmulRealEntry siteT (Nat.succ_pos dt) (Wt j) (fun a => f a l)
  fun j n => L.matmulRealEntry siteX (Nat.succ_pos dx) (inT j) (Wx n)

def onCellsComplex (L : ArithLibsV5) (siteT siteX : ℕ) {dt dx : ℕ}
    (Wt : Fin (dt + 1) → Fin (dt + 1) → Float64Val)
    (Wx : Fin (dx + 1) → Fin (dx + 1) → Float64Val)
    (f : Fin (dt + 1) → Fin (dx + 1) → Float64Val × Float64Val) :
    Fin (dt + 1) → Fin (dx + 1) → Float64Val × Float64Val :=
  let inT : Fin (dt + 1) → Fin (dx + 1) → Float64Val × Float64Val :=
    fun j l => L.matmulComplexEntry siteT (Nat.succ_pos dt)
      (fun a => (Wt j a, float64Zero)) (fun a => f a l)
  fun j n => L.matmulComplexEntry siteX (Nat.succ_pos dx)
    (inT j) (fun b => (Wx n b, float64Zero))

def bernsteinHull (M : ArithModel) (L : ArithLibsV5)
    (siteTc siteXc siteTs siteXs siteTe siteXe siteH : ℕ) {dt dx : ℕ}
    (Wt : Fin (dt + 1) → Fin (dt + 1) → Float64Val)
    (Wx : Fin (dx + 1) → Fin (dx + 1) → Float64Val)
    (coefR : Fin (dt + 1) → Fin (dx + 1) → Float64Val)
    (errF : Fin (dt + 1) → Fin (dx + 1) → Float64Val) : CMidRad :=
  let bern := onCellsComplex L siteTc siteXc Wt Wx (fun a l => (coefR a l, float64Zero))
  let sizeTab := onCellsReal L siteTs siteXs Wt Wx (fun a l => M.add_rn (coefR a l).abs (errF a l))
  let errTab := onCellsReal L siteTe siteXe Wt Wx errF
  let idx : List (Fin (dt + 1) × Fin (dx + 1)) :=
    (List.finRange (dt + 1)).flatMap fun j => (List.finRange (dx + 1)).map fun n => (j, n)
  let maxOf (g : Fin (dt + 1) × Fin (dx + 1) → Float64Val) : Float64Val :=
    idx.foldl (fun acc p => pyMax acc (g p)) (g (0, 0))
  let minOf (g : Fin (dt + 1) × Fin (dx + 1) → Float64Val) : Float64Val :=
    idx.foldl (fun acc p => pyMin acc (g p)) (g (0, 0))
  let rMax := maxOf (fun p => (bern p.1 p.2).1)
  let rMin := minOf (fun p => (bern p.1 p.2).1)
  let iMax := maxOf (fun p => (bern p.1 p.2).2)
  let iMin := minOf (fun p => (bern p.1 p.2).2)
  let size := maxOf (fun p => sizeTab p.1 p.2)
  let coefErr := maxOf (fun p => errTab p.1 p.2)
  let midR := M.mul_rn (M.add_rn rMax rMin) halfF
  let midI := M.mul_rn (M.add_rn iMax iMin) halfF
  let radR := M.mul_rn (M.sub_rn rMax rMin) halfF
  let radI := M.mul_rn (M.sub_rn iMax iMin) halfF
  let rad0 := match radR, radI with
    | .finite x _, .finite y _ => toFloat M (L.hypotHost siteH x y)
    | .nan, _ | _, .nan => .nan
    | _, _ => .posInf
  ⟨midR, midI,
    M.add_rn (M.add_rn (M.mul_rn rad0 (oneAdd1e12 M)) (M.mul_rn coefErr (oneAdd1e12 M)))
      (M.mul_rn (c13 M) size)⟩

def realUpper (M : ArithModel) (v : CMidRad) : Float64Val :=
  M.add_rn (M.mul_rn (M.add_rn (M.add_rn v.re v.rad) v.im.abs) (oneAdd1e15 M)) (c300 M)

def realLower (M : ArithModel) (v : CMidRad) : Float64Val :=
  M.sub_rn (M.sub_rn (M.sub_rn v.re v.rad) v.im.abs) (M.mul_rn (c15 M) v.re.abs)

def inverseT (M : ArithModel) (tLo : Float64Val) : Float64Val :=
  if truthy tLo then M.mul_rn (M.div_rn float64One tLo) (oneAdd1e15 M) else float64Zero

def decayingGradBound (M : ArithModel) (L : ArithLibsV5) (siteH : ℕ) (e1 : ℕ)
    (D00 D01 D10 s Q : MidRad) (tLo mixedBd : Float64Val) : Float64Val :=
  let gX := if truthy tLo then M.mul_rn (D01.upper M) (inverseT M tLo) else mixedBd
  let radial := (MidRad.sub M (MidRad.mul M s D10)
    (MidRad.mul M (MidRad.plain (toFloat M (e1 : ℝ))) D00)).upper M
  let qgx := M.mul_rn (Q.upper M) gX
  let h := match radial, qgx with
    | .finite x _, .finite y _ => toFloat M (L.hypotHost siteH x y)
    | .nan, _ | _, .nan => .nan
    | _, _ => .posInf
  M.mul_rn h (oneAdd1e14 M)

def angularD2Bound (M : ArithModel) (L : ArithLibsV5)
    (D01 D02 D10 D11 D20 t s x q Q : MidRad) (tLo tUp tStar : Float64Val) : Float64Val :=
  let inv := inverseT M tLo
  let radialFirst := MidRad.mul M (MidRad.mul M t s) D10
  let two := MidRad.plain (toFloat M 2)
  let oneMinus2t := MidRad.sub M (MidRad.plain float64One) (MidRad.mul M two t)
  let hRR := MidRad.sub M
    (MidRad.mul M (MidRad.mul M t s)
      (MidRad.add M (MidRad.mul M oneMinus2t D10)
        (MidRad.mul M (MidRad.mul M t s) D20)))
    radialFirst
  let hRTheta := MidRad.mul M Q (MidRad.sub M (MidRad.mul M (MidRad.mul M t s) D11) D01)
  let hThetaTheta := MidRad.add M (MidRad.sub M (MidRad.mul M q D02) (MidRad.mul M x D01))
    radialFirst
  let hPhiPhi := MidRad.sub M radialFirst (MidRad.mul M x D01)
  let mean := MidRad.mul M (MidRad.add M hRR hThetaTheta) (MidRad.plain halfF)
  let diffHalf := MidRad.mul M (MidRad.sub M hRR hThetaTheta) (MidRad.plain halfF)
  let spread := M.mul_rn
    (M.sqrt_rn (M.add_rn (L.npSquare (diffHalf.upper M)) (L.npSquare (hRTheta.upper M))))
    (oneAdd1e14 M)
  let top := pyMax (M.add_rn (mean.upper M) spread) (hPhiPhi.upper M)
  if fle tUp tStar then float64Zero
  else M.mul_rn (M.mul_rn top (L.npSquare inv)) (oneAdd1e14 M)

def gradedSum (M : ArithModel) (L : ArithLibsV5) (site : ℕ) {N : ℕ} (hN : 0 < N)
    (counts vals : Fin N → Float64Val) : Float64Val :=
  M.mul_rn (L.matmulRealEntry site hN counts vals) (margin M)

def frameBound (M : ArithModel) (vPot aLo aPot aHi L0 : Float64Val) : Float64Val :=
  let shift := M.mul_rn (M.mul_rn (pyMax (M.sub_rn aHi aPot) (M.sub_rn aPot aLo)) L0) (margin M)
  M.add_rn vPot shift

def omega1Bound (M : ArithModel) (m : ℕ) (aLo : Float64Val) : Float64Val :=
  M.div_rn (M.mul_rn (toFloat M (m : ℝ)) aLo) (margin M)

def aUpBound (M : ArithModel) (aHi : Float64Val) : Float64Val :=
  M.mul_rn aHi (margin M)

def tailFactors (M : ArithModel) (L : ArithLibsV5) (tLo tUp L0 : Float64Val) :
    Float64Val × Float64Val × Float64Val × Float64Val :=
  let sUp := M.sub_rn float64One tLo
  let sLo := M.sub_rn float64One tUp
  let invT := if truthy tLo then M.div_rn float64One tLo else float64Zero
  let L0sq := match L0 with
    | .finite x _ => toFloat M (L.powIntHost pySite x 2)
    | _ => .nan
  (sUp, sLo, invT, L0sq)

def exactHLibOps (M : ArithModel) : ArithLibsV5 :=
  { OutsideFactsV5.witnessLibsV5 M with
    hypotHost := fun _ x y => Real.sqrt (x ^ 2 + y ^ 2) }

example (M : ArithModel) : HLib M (exactHLibOps M) := by
  have h1 : ∀ k : ℕ, (1 - u) ^ k ≤ 1 ∧ 1 ≤ ((1 - u) ^ k)⁻¹ := by
    intro k
    have h0 : 0 < 1 - u := by unfold u; norm_num
    have hle : (1 - u) ^ k ≤ 1 := pow_le_one₀ h0.le (by unfold u; norm_num)
    exact ⟨hle, one_le_inv₀ (pow_pos h0 k) |>.mpr hle⟩
  refine ⟨fun _ => rfl, fun _ x p _ _ => ?_, fun _ x _ => ?_, fun _ x y => ?_, fun _ => rfl,
    fun n => ?_⟩
  · exact ⟨1, (h1 8).1, (h1 8).2, by simp [exactHLibOps, OutsideFactsV5.witnessLibsV5]⟩
  · exact ⟨1, (h1 8).1, (h1 8).2, by
      simp [exactHLibOps, OutsideFactsV5.witnessLibsV5, Real.sqrt_eq_rpow]⟩
  · exact ⟨1, (h1 8).1, (h1 8).2, by simp [exactHLibOps]⟩
  · exact ⟨⟨1, (h1 3).1, (h1 3).2, by simp [exactHLibOps, OutsideFactsV5.witnessLibsV5]⟩,
      fun hn => by
        simpa [exactHLibOps, OutsideFactsV5.witnessLibsV5] using Int.cast_nonneg (R := ℝ) hn,
      fun hn => by
        simpa [exactHLibOps, OutsideFactsV5.witnessLibsV5] using
          (Int.cast_lt_zero (R := ℝ).mpr hn).le⟩

example : ExamineNoEvent float64One float64One float64One .mul := by
  rintro ⟨_, hlt, _, _⟩
  have h : tiny1000 ≤ 1 := by
    unfold tiny1000; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  exact not_lt_of_ge h (by simpa [float64One, Float64Val.val] using hlt)

example (M : ArithModel) : SumOfProductsNoEvent M [[float64One]] := by
  have hmul : M.mul_rn float64One float64One = float64One := by
    rw [M.mul_rn_eq]
    have h := M.rn_nearest 1 1 RoundingBallsAux.isFloat64_one.1
    have heq : M.rn 1 = 1 := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using h))
    show ieeeMul (roundRNVal M.rn M.rn_mem) float64One float64One = float64One
    simp only [ieeeMul, float64One, roundRNVal, mul_one, heq,
      dif_pos RoundingBallsAux.isFloat64_one.2]
  refine ⟨by simp [Float64Val.IsFin, float64One], ?_⟩
  have hs : smallestNonzero [float64One] = float64One := by
    simp [smallestNonzero, float64One, Float64Val.IsFin, Float64Val.val, Float64Val.abs]
  have hnot : ¬ (float64One.IsFin ∧ float64One.val < 1) := by
    simp [float64One, Float64Val.IsFin, Float64Val.val]
  dsimp only
  simp only [List.foldl_cons, List.foldl_nil, hs, hnot, if_false, hmul]
  exact ⟨trivial, by unfold tiny1000; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)⟩

example : (⟨float64One, halfF⟩ : MidRad).Contains (5 / 4) := by
  refine ⟨trivial, trivial, ?_, ?_⟩
  · simp [halfF, Float64Val.val]
  · simp [float64One, halfF, Float64Val.val]; norm_num

end

end Rnd5a

end NSOrbit
