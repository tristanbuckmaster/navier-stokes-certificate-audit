import NSOrbit.Statements.Rnd2aDefsA

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs

namespace NSOrbit

namespace Rnd2aA

def intEntry (cx : Bool) (n : ℕ → ℤ) (k : ℕ) : ℤ × ℤ :=
  if cx then (n (2 * k), n (2 * k + 1)) else (n k, 0)

def intEntryConj (cx conj : Bool) (n : ℕ → ℤ) (k : ℕ) : ℤ × ℤ :=
  if cx then (n (2 * k), if conj then -n (2 * k + 1) else n (2 * k + 1)) else (n k, 0)

noncomputable def exactEntry (R : Row) (conj : Bool) (k : ℕ) : ℂ :=
  if R.cx then ⟨R.exact (2 * k), if conj then -R.exact (2 * k + 1) else R.exact (2 * k + 1)⟩
  else ((R.exact k : ℝ) : ℂ)

def dotIntPart (K : ℕ) (N N' : ℕ → ℤ × ℤ) (im : Bool) : ℤ :=
  if im then ∑ k ∈ Finset.range K, ((N k).1 * (N' k).2 + (N k).2 * (N' k).1)
  else ∑ k ∈ Finset.range K, ((N k).1 * (N' k).1 - (N k).2 * (N' k).2)

noncomputable def entryWordSum (cx : Bool) (hi : Words) (lo : Option Words) (i j : ℕ) : ℝ :=
  |(hi i j 0).val| + (if cx then |(hi i j 1).val| else 0) +
    (match lo with
      | none => 0
      | some l => |(l i j 0).val| + (if cx then |(l i j 1).val| else 0))

end Rnd2aA

def RND_100 : Prop :=
  ∀ (M : ArithModel) (x : Float64Val) (t : ℤ),
    x.IsFin → (-1022 : ℤ) ≤ t → t ≤ 1023 →
    |x.val * (2 : ℝ) ^ t| ≤ (2 : ℝ) ^ (124 : ℤ) →
    let out := nearestInt128 M x (pow2i t)
    out.y.IsFin ∧ out.y.val = (out.n : ℝ) ∧ out.rest.IsFin ∧
      out.v = u128 out.n ∧
      |x.val * (2 : ℝ) ^ t - (out.n : ℝ)| ≤ |out.rest.val| ∧
      |out.rest.val| ≤ (1 / 2 : ℝ) ∧
      (out.rest.val = 0 → x.val * (2 : ℝ) ^ t = (out.n : ℝ))

def RND_101 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (R : Row),
    OutsideFactsV5 M Lb →
    (R.innerSign = 1 ∨ R.innerSign = -1) →
    (∀ p, R.innerExp = some p → ∀ k < R.inner, |p k| ≤ 1022) →
    let norm := rowNorm M Lb R
    NormModerate M norm →
    norm.IsFin ∧ 0 ≤ norm.val ∧
      (∀ a < R.nVals, (R.hi a).IsFin ∧ (∀ l, R.lo = some l → (l a).IsFin)) ∧
      (∑ a ∈ Finset.range R.nVals,
        (|(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 *
          (4 : ℝ) ^ (R.shift a)) ≤ norm.val ^ 2

def RND_102 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (R : Row) (bits : ℕ) (given : Option ℤ)
    (quantise conj : Bool),
    OutsideFactsV5 M Lb →
    (R.innerSign = 1 ∨ R.innerSign = -1) →
    ToIntegersNoReport M Lb R bits given →
    let norm := rowNorm M Lb R
    let s := rowExpOf M bits norm given
    let rho := rowRho M Lb R s norm
    let A := toIntegers M Lb R bits given quantise conj
    let W := nWords bits
    rho.IsFin ∧ 0 ≤ rho.val ∧ A.restBefore.IsFin ∧ 0 ≤ A.restBefore.val ∧
      A.intNorm.IsFin ∧ 0 ≤ A.intNorm.val ∧ A.intNorm.val ≤ (2 : ℝ) ^ bits ∧
      (∑ a ∈ Finset.range R.nVals, (R.exact a * (2 : ℝ) ^ (R.ex s a) - (A.n a : ℝ)) ^ 2) ≤
        rho.val ^ 2 ∧
      rho.val * (2 : ℝ) ^ (-s) ≤ A.restBefore.val ∧
      (∑ a ∈ Finset.range R.nVals, ((A.n a : ℝ)) ^ 2) ≤ A.intNorm.val ^ 2 ∧
      A.intNorm.val ^ 2 ≤ (4 : ℝ) ^ bits ∧
      (A.restBefore.val = 0 → ∀ a < R.nVals, (A.n a : ℝ) = R.exact a * (2 : ℝ) ^ (R.ex s a)) ∧
      W = (if bits ≤ 62 then 2 else ceilDiv (bits + 2) 32) ∧ W ≤ 4 ∧
      (∀ a t, t < W →
        let z : ℤ := if a < R.nVals then (if R.cx ∧ a % 2 = 1 ∧ conj then -A.n a else A.n a) else 0
        0 < z + (2 : ℤ) ^ (32 * W - 1) ∧
          z + (2 : ℤ) ^ (32 * W - 1) < (2 : ℤ) ^ (32 * W) ∧
          (A.word a t : ℤ) = (z + (2 : ℤ) ^ (32 * W - 1)) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32)

def RND_103 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (R : Row) (bits : ℕ) (given : Option ℤ) (conj : Bool),
    OutsideFactsV5 M Lb →
    (R.innerSign = 1 ∨ R.innerSign = -1) →
    ToIntegersNoReport M Lb R bits given →
    let A := toIntegers M Lb R bits given true conj
    let R' : Row := { R with hi := A.outHi, lo := match R.lo with | none => none | some _ => some A.outLo }
    let A' := toIntegers M Lb R' bits (some A.rowExp) false conj
    (∀ a < R.nVals,
      (A.outHi a).IsFin ∧ (R.lo.isSome → (A.outLo a).IsFin) ∧
        (A.outHi a).val + (A.outLo a).val = (A.n a : ℝ) * (2 : ℝ) ^ (-(R.ex A.rowExp a))) ∧
    (∀ a < R.nVals, A'.n a = A.n a) ∧
    A'.rest = float64Zero ∧
    A.norm.IsFin ∧ 0 ≤ A.norm.val ∧
    (∑ a ∈ Finset.range R.nVals, ((A.outHi a).val + (A.outLo a).val) ^ 2 * (4 : ℝ) ^ (R.shift a)) ≤
      A.norm.val ^ 2

def RND_104 : Prop :=
  ∀ (P : ModuliPlan) (W m : ℕ) (N N' : ℤ) (re im : ℕ → ℕ),
    P.KindsOK →
    (∀ x ∈ P.moduli, x.1 ≤ 256) →
    m < P.nMod →
    (W = 2 ∨ W = 3 ∨ W = 4) →
    |N| < (2 : ℤ) ^ (32 * W - 1) →
    (P.cplx = true → |N'| < (2 : ℤ) ^ (32 * W - 1)) →
    (∀ t < W, (re t : ℤ) = (N + (2 : ℤ) ^ (32 * W - 1)) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32) →
    (P.cplx = true →
      ∀ t < W, (im t : ℤ) = (N' + (2 : ℤ) ^ (32 * W - 1)) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32) →
    let p := P.modulus m
    let j : ℤ := P.rootJ m
    let out := emitResidues P W m re im
    (∀ r ∈ out, -((p / 2 : ℕ) : ℤ) ≤ r ∧ r ≤ (p : ℤ) - 1 - ((p / 2 : ℕ) : ℤ) ∧
      (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
    (if P.cplx = false then
      ∃ r, out = [r] ∧ r ≡ N [ZMOD (p : ℤ)]
     else if P.kind m = 1 then
      ∃ r0 r1, out = [r0, r1] ∧ r0 ≡ N + j * N' [ZMOD (p : ℤ)] ∧ r1 ≡ N - j * N' [ZMOD (p : ℤ)]
     else
      ∃ r0 r1 r2, out = [r0, r1, r2] ∧
        r0 ≡ N [ZMOD (p : ℤ)] ∧ r1 ≡ N' [ZMOD (p : ℤ)] ∧ r2 ≡ N + N' [ZMOD (p : ℤ)])

def RND_105 : Prop :=
  (∀ (p : ℕ) (r : ℤ), 2 ≤ p → p ≤ 256 →
    -((p / 2 : ℕ) : ℤ) ≤ r → r ≤ (p : ℤ) - 1 - ((p / 2 : ℕ) : ℤ) →
    negInt8 r ≡ -r [ZMOD (p : ℤ)] ∧ |negInt8 r| ≤ 128) ∧
  (∀ (pm : ℕ → ℕ) (neg : List ℕ) (c0 inner : ℕ) (x : ResidueRow),
    (∀ m, 2 ≤ pm m ∧ pm m ≤ 256) →
    (∀ m k, k < inner → ∀ r ∈ x m k,
      -((pm m / 2 : ℕ) : ℤ) ≤ r ∧ r ≤ (pm m : ℤ) - 1 - ((pm m / 2 : ℕ) : ℤ)) →
    let y := negateColumns neg c0 inner x
    ∀ m k,
      if k < inner ∧ c0 + k ∈ neg then
        ∃ hlen : (y m k).length = (x m k).length,
          ∀ i (hi : i < (x m k).length),
            (y m k)[i]'(hlen.symm ▸ hi) ≡ -(x m k)[i] [ZMOD (pm m : ℤ)] ∧
              |(y m k)[i]'(hlen.symm ▸ hi)| ≤ 128
      else y m k = x m k)

def RND_106 : Prop :=
  (∀ (p : ℕ) (launches : List (List (ℤ × ℤ))),
    2 ≤ p → p ≤ 256 →
    (∀ l ∈ launches, l.length ≤ 130944 ∧ ∀ t ∈ l, |t.1| ≤ 128 ∧ |t.2| ≤ 128) →
    let res := residueSum p launches
    res < p ∧ (res : ℤ) ≡ ((launches.flatMap id).map fun t => t.1 * t.2).sum [ZMOD (p : ℤ)]) ∧
  (∀ (p K : ℕ) (x y : ℕ → ℤ),
    2 ≤ p → p ≤ 256 →
    (∀ k < K, |x k| ≤ 128 ∧ |y k| ≤ 128) →
    let res := residueSum p (modularLaunches K x y)
    res < p ∧ (res : ℤ) ≡ (∑ k ∈ Finset.range K, x k * y k) [ZMOD (p : ℤ)])

def RND_107 : Prop :=
  ∀ (M : ArithModel) (P : ModuliPlan) (K : ℕ) (N N' : ℕ → ℤ × ℤ) (res : ℕ → ℕ → ℕ),
    P.Tests → P.KindsOK →
    (P.cplx = false → ∀ k < K, (N k).2 = 0 ∧ (N' k).2 = 0) →
    (∀ m < P.nMod,
      let p := P.modulus m
      let j : ℤ := P.rootJ m
      let reN := Rnd2aA.dotIntPart K N N' false
      let imN := Rnd2aA.dotIntPart K N N' true
      if P.cplx = false then
        res m 0 < p ∧ (res m 0 : ℤ) ≡ reN [ZMOD (p : ℤ)]
      else if P.kind m = 1 then
        res m 0 < p ∧ res m 1 < p ∧
          (res m 0 : ℤ) ≡ reN + j * imN [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ reN - j * imN [ZMOD (p : ℤ)]
      else
        res m 0 < p ∧ res m 1 < p ∧ res m 2 < p ∧
          (res m 0 : ℤ) ≡ (∑ k ∈ Finset.range K, (N k).1 * (N' k).1) [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ (∑ k ∈ Finset.range K, (N k).2 * (N' k).2) [ZMOD (p : ℤ)] ∧
          (res m 2 : ℤ) ≡
            (∑ k ∈ Finset.range K, ((N k).1 + (N k).2) * ((N' k).1 + (N' k).2)) [ZMOD (p : ℤ)]) →
    let S := accumulateDigits M P res
    ((∀ l < P.nDigits,
        (S false l).IsFin ∧ (S false l).val = (⌊(S false l).val⌋ : ℝ) ∧
          0 ≤ ⌊(S false l).val⌋ ∧
          ⌊(S false l).val⌋ ≤ ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1)) ∧
      (∑ l ∈ Finset.range P.nDigits, ⌊(S false l).val⌋ * (2 : ℤ) ^ (38 * l)) ≡
        Rnd2aA.dotIntPart K N N' false [ZMOD (P.product : ℤ)]) ∧
    (P.cplx = true →
      (∀ l < P.nDigits,
        (S true l).IsFin ∧ (S true l).val = (⌊(S true l).val⌋ : ℝ) ∧
          0 ≤ ⌊(S true l).val⌋ ∧
          ⌊(S true l).val⌋ ≤ ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1)) ∧
      (∑ l ∈ Finset.range P.nDigits, ⌊(S true l).val⌋ * (2 : ℤ) ^ (38 * l)) ≡
        Rnd2aA.dotIntPart K N N' true [ZMOD (P.product : ℤ)])

def RND_108 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (S : ℕ → Float64Val)
    (Sz : ℕ → ℤ) (N : ℤ) (bound sc1 sc2 cHi cLo : Float64Val),
    OutsideFactsV5 M Lb → P.Tests → 48 ≤ P.bits →
    |N| ≤ (2 : ℤ) ^ P.bits →
    (∀ l < P.nDigits,
      (S l).IsFin ∧ (S l).val = (Sz l : ℝ) ∧ 0 ≤ Sz l ∧
        Sz l ≤ ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1)) →
    (∑ l ∈ Finset.range P.nDigits, Sz l * (2 : ℤ) ^ (38 * l)) ≡ N [ZMOD (P.product : ℤ)] →
    bound.IsFin → bound.val ≤ (2 : ℝ) ^ P.bits * (1 + (2 : ℝ) ^ (-40 : ℤ)) →
    let out := crtFinish M Lb P S bound sc1 sc2 cHi cLo
    ¬ out.fail →
    (∀ l < P.nDigits, (out.a l).IsFin ∧ (out.a l).val = (⌊(out.a l).val⌋ : ℝ)) ∧
    (∀ l < P.nDigits - 1, |⌊(out.a l).val⌋| ≤ (2 : ℤ) ^ 37) ∧
    (∑ l ∈ Finset.range P.nDigits, ⌊(out.a l).val⌋ * (2 : ℤ) ^ (38 * l)) = N

def RND_109 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (S : ℕ → Float64Val)
    (Sz : ℕ → ℤ) (N : ℤ) (bound c1 c2 : Float64Val) (sg : ℝ) (g s t : ℤ),
    OutsideFactsV5 M Lb → P.Tests → 48 ≤ P.bits →
    |N| ≤ (2 : ℤ) ^ P.bits →
    (∀ l < P.nDigits,
      (S l).IsFin ∧ (S l).val = (Sz l : ℝ) ∧ 0 ≤ Sz l ∧
        Sz l ≤ ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1)) →
    (∑ l ∈ Finset.range P.nDigits, Sz l * (2 : ℤ) ^ (38 * l)) ≡ N [ZMOD (P.product : ℤ)] →
    bound.IsFin → bound.val ≤ (2 : ℝ) ^ P.bits * (1 + (2 : ℝ) ^ (-40 : ℤ)) →
    (sg = 1 ∨ sg = -1) → (-21 : ℤ) ≤ g → g ≤ 19 →
    (-480 : ℤ) ≤ s → s ≤ 480 → (-480 : ℤ) ≤ t → t ≤ 480 →
    |(N : ℝ)| * (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (900 : ℤ) →
    |(N : ℝ)| * (2 : ℝ) ^ (-(s + t)) ≤ (2 : ℝ) ^ (900 : ℤ) →
    c1.IsFin → c2.IsFin → |c1.val| ≤ (2 : ℝ) ^ (1000 : ℤ) → |c2.val| ≤ (2 : ℝ) ^ (1000 : ℤ) →
    let sc1 := M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s))
    let sc2 := pow2i (-t)
    let out := crtFinish M Lb P S bound sc1 sc2 c1 c2
    ¬ out.fail →
    let Z : ℝ := sg * (2 : ℝ) ^ g * (N : ℝ) * (2 : ℝ) ^ (-(s + t))
    let A : ℝ := (201 / 100 : ℝ) * |Z| + |c1.val| + |c2.val|
    out.outHi.IsFin ∧ out.outLo.IsFin ∧ out.out3.IsFin ∧
      |out.outHi.val + out.outLo.val + out.out3.val - (Z + c1.val + c2.val)| ≤
        121 * u ^ 3 * A ∧
      |out.outHi.val + out.outLo.val - (Z + c1.val + c2.val)| ≤
        (6 / 5 : ℝ) * u ^ 2 * |out.outHi.val| + (2 : ℝ) ^ (-151 : ℤ) * A ∧
      |out.outLo.val| ≤ u * |out.outHi.val|

def RND_110 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan)
    (Ra Rb : Row) (ba bb : ℕ) (ga gb : Option ℤ) (conjB cx : Bool)
    (alpha : Float64Val) (sg : ℝ) (g : ℤ) (C : PairEntry),
    OutsideFactsV5 M Lb → P.Tests → P.KindsOK → P.cplx = cx →
    Ra.cx = cx → Rb.cx = cx → Ra.inner = Rb.inner →
    Ra.innerSign = 1 → Rb.innerSign = -1 → Rb.innerExp = Ra.innerExp →
    ToIntegersNoReport M Lb Ra ba ga → ToIntegersNoReport M Lb Rb bb gb →
    (sg = 1 ∨ sg = -1) → (-21 : ℤ) ≤ g → g ≤ 19 → alpha = f64 (sg * (2 : ℝ) ^ g) →
    let A := toIntegers M Lb Ra ba ga false false
    let B := toIntegers M Lb Rb bb gb false conjB
    let xa := A.residues P
    let xb := B.residues P
    ProductRequire P A B alpha →
    let Na := Rnd2aA.intEntry cx A.n
    let Nb := Rnd2aA.intEntryConj cx conjB B.n
    (∀ c, c < nParts cx →
      let Nc := Rnd2aA.dotIntPart Ra.inner Na Nb (decide (c = 1))
      let out := productOfIntegers M Lb P A B xa xb alpha C c
      |(Nc : ℝ)| * (2 : ℝ) ^ (-A.rowExp) ≤ (2 : ℝ) ^ (900 : ℤ) ∧
        |(Nc : ℝ)| * (2 : ℝ) ^ (-(A.rowExp + B.rowExp)) ≤ (2 : ℝ) ^ (900 : ℤ) ∧
        (C c).1.IsFin ∧ (C c).2.IsFin ∧
        |(C c).1.val| ≤ (2 : ℝ) ^ (1000 : ℤ) ∧ |(C c).2.val| ≤ (2 : ℝ) ^ (1000 : ℤ) ∧
        |(C c).2.val| ≤ |(C c).1.val| ∧ ¬ out.fail) →
    let (row1, col1, row2, col2) := errorBound M A B alpha
    let out0 := productOfIntegers M Lb P A B xa xb alpha C 0
    let out1 := productOfIntegers M Lb P A B xa xb alpha C 1
    let outC : ℂ :=
      if cx then ⟨out0.outHi.val + out0.outLo.val, out1.outHi.val + out1.outLo.val⟩
      else ((out0.outHi.val + out0.outLo.val : ℝ) : ℂ)
    let outHiC : ℂ :=
      if cx then ⟨out0.outHi.val, out1.outHi.val⟩ else (out0.outHi.val : ℂ)
    let cVal : ℂ :=
      if cx then ⟨(C 0).1.val + (C 0).2.val, (C 1).1.val + (C 1).2.val⟩
      else (((C 0).1.val + (C 0).2.val : ℝ) : ℂ)
    let c1Val : ℂ :=
      if cx then ⟨(C 0).1.val, (C 1).1.val⟩ else ((C 0).1.val : ℂ)
    let exactSum : ℂ :=
      ∑ k ∈ Finset.range Ra.inner,
        Rnd2aA.exactEntry Ra false k * Rnd2aA.exactEntry Rb conjB k
    row1.IsFin ∧ col1.IsFin ∧ row2.IsFin ∧ col2.IsFin ∧
      out0.outHi.IsFin ∧ out0.outLo.IsFin ∧
      (cx = true → out1.outHi.IsFin ∧ out1.outLo.IsFin) ∧
      ‖outC - (cVal + (alpha.val : ℂ) * exactSum)‖ ≤
        row1.val * col1.val + row2.val * col2.val +
          (2 : ℝ) ^ (-105 : ℤ) * ‖outHiC‖ + (2 : ℝ) ^ (-149 : ℤ) * ‖c1Val‖

def RND_111 : Prop :=
  (∀ (M : ArithModel) (cx : Bool) (nrow ncol : ℕ) (hi : Words) (lo : Option Words)
    (v w : Option (ℕ → Float64Val)) (R C : ℕ → Float64Val),
    nrow + 64 < 2 ^ 32 → ncol + 256 < 2 ^ 32 →
    (∀ vf, v = some vf → ∀ i < nrow, (vf i).IsFin ∧ 0 ≤ (vf i).val) →
    (∀ wf, w = some wf → ∀ j < ncol, (wf j).IsFin ∧ 0 ≤ (wf j).val) →
    (∀ i < nrow, (R i).IsFin ∧ 0 ≤ (R i).val) →
    (∀ j < ncol, (C j).IsFin ∧ 0 ≤ (C j).val) →
    (∀ i < nrow,
      let r' := absSumsRow M cx hi lo ncol w none (R i) i
      r'.IsFin →
      (R i).val +
          (∑ j ∈ Finset.range ncol, Rnd2aA.entryWordSum cx hi lo i j * (weightOr1 w j).val) ≤
        r'.val) ∧
    (∀ j < ncol,
      let c' := absSumsCol M cx hi lo nrow ncol v none (C j) j
      c'.IsFin →
      (C j).val +
          (∑ i ∈ Finset.range nrow, Rnd2aA.entryWordSum cx hi lo i j * (weightOr1 v i).val) ≤
        c'.val)) ∧
  (∀ (M : ArithModel) (cx : Bool) (n : ℕ) (hi : Words) (lo : Option Words)
    (w : Option (ℕ → Float64Val)) (r : ℕ → Float64Val),
    n + 256 < 2 ^ 32 →
    (∀ wf, w = some wf → ∀ i < n, (wf i).IsFin ∧ 0 ≤ (wf i).val) →
    (∀ i < n, (r i).IsFin ∧ 0 ≤ (r i).val) →
    ∀ i < n,
      let r' := absSumsSame M cx hi lo n w (some 0) r i
      r'.IsFin →
      (r i).val +
          (∑ j ∈ (Finset.range n).filter (· ≤ i),
            Rnd2aA.entryWordSum cx hi lo i j * (weightOr1 w j).val) +
          (∑ j ∈ (Finset.range n).filter (i < ·),
            Rnd2aA.entryWordSum cx hi lo j i * (weightOr1 w j).val) ≤
        r'.val)

def RND_112 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (p : Float64Val × Float64Val) (v : Float64Val),
    OutsideFactsV5 M Lb →
    p.1.IsFin → p.2.IsFin → v.IsFin → 0 ≤ v.val →
    let out := diagAdd M Lb p v float64One.neg
    out.1.IsFin → out.2.IsFin →
    out.1.val + out.2.val ≤ p.1.val + p.2.val - v.val

end NSOrbit
