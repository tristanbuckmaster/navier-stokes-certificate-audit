import NSOrbit.Statements.Rnd3aDefsA
import NSOrbit.Statements.ChebyshevSeries

open scoped BigOperators Classical

namespace NSOrbit

namespace Rnd3a

open FloatExpr (held lit sq)

abbrev CF : Type := Float64Val × Float64Val

noncomputable def CF.val (z : CF) : ℂ := ⟨z.1.val, z.2.val⟩

def CF.IsFin (z : CF) : Prop := z.1.IsFin ∧ z.2.IsFin

noncomputable def tableRadius (M : ArithModel) (L : ArithLibsV5) (U : ℝ) : FloatExpr :=
  held (toFloat M (L.arbFloat U)) * (1 + lit ((2 : ℝ) ^ (-50 : ℤ))) + 1e-320

def IsTableTriple (M : ArithModel) (L : ArithLibsV5) (x : ℝ) (hd tl rd : Float64Val) : Prop :=
  ∃ v v' w : ℝ × ℝ,
    |x - v.1| ≤ v.2 ∧ hd = toFloat M (L.arbFloat v.1) ∧ hd.IsFin ∧
    |x - hd.val - v'.1| ≤ v'.2 ∧ tl = toFloat M (L.arbFloat v'.1) ∧ tl.IsFin ∧
    |(|x - hd.val - tl.val|) - w.1| ≤ w.2 ∧ rd = (tableRadius M L (L.arbUpper w)).eval M L

def IsTableEntry (M : ArithModel) (L : ArithLibsV5) (x : ℝ) (hi lo rad : Float64Val) : Prop :=
  ((x = 0 ∧ hi = float64Zero ∧ lo = float64Zero ∧ rad = float64Zero) ∨ IsTableTriple M L x hi lo rad) ∧
  hi.IsFin ∧ lo.IsFin ∧ rad.IsFin ∧ fle lo.abs (M.mul_rn (toFloat M u) hi.abs) ∧ fle float64Zero rad

noncomputable def unitRoot (N : ℕ) (j : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))

def IsRootsOfUnity (M : ArithModel) (L : ArithLibsV5) (N : ℕ) (w : Fin N → CF) : Prop :=
  ∀ m : Fin N, ∃ lre rre lim rim : Float64Val,
    IsTableEntry M L (unitRoot N (m : ℤ)).re (w m).1 lre rre ∧ IsTableEntry M L (unitRoot N (m : ℤ)).im (w m).2 lim rim ∧
    rre.val ≤ (2 : ℝ) ^ (-99 : ℤ) ∧ rim.val ≤ (2 : ℝ) ^ (-99 : ℤ)

def phaseEntry {N : ℕ} (w : Fin N → CF) (k : ℤ) (s : Fin N) : CF :=
  w ⟨((k * (s : ℤ)) % (N : ℤ)).toNat, by
    have hN : 0 < N := s.pos
    have h1 := Int.emod_lt_of_pos (k * (s : ℤ)) (by exact_mod_cast hN : (0 : ℤ) < (N : ℤ))
    have h2 := Int.emod_nonneg (k * (s : ℤ)) (by exact_mod_cast hN.ne' : (N : ℤ) ≠ 0)
    omega⟩

open Polynomial in

noncomputable def basisWeight (axis : Bool) : ℝ[X] := if axis then 1 + X else 1

open Polynomial in

noncomputable def basisPoly (axis : Bool) (j : ℕ) : ℝ[X] :=
  if axis then (legendreP j + legendreP (j + 1)) /ₘ (X + C 1) else legendreP j

noncomputable def polyIntegral (f : Polynomial ℝ) : ℝ := ∫ x in (-1 : ℝ)..1, f.eval x

noncomputable def basisScale (axis : Bool) (j : ℕ) : ℝ :=
  1 / Real.sqrt (polyIntegral (basisPoly axis j * basisPoly axis j * basisWeight axis))

noncomputable def legendreScale (j : ℕ) : ℝ := Real.sqrt ((2 * (j : ℝ) + 1) / 2)

open Polynomial in

noncomputable def tableX (axis : Bool) (i j : ℕ) : ℝ :=
  if ((i : ℤ) - (j : ℤ)).natAbs ≤ 1 then
    polyIntegral (X * basisPoly axis j * basisPoly axis i * basisWeight axis) * basisScale axis i * basisScale axis j
  else 0

noncomputable def tableD (axis : Bool) (i j : ℕ) : ℝ :=
  if i < j then
    polyIntegral (Polynomial.derivative (basisPoly axis j) * basisPoly axis i * basisWeight axis) * basisScale axis i * basisScale axis j
  else 0

noncomputable def tableEnd (axis : Bool) (x : ℝ) (j : ℕ) : ℝ := (basisPoly axis j).eval x * basisScale axis j

noncomputable def tableC (axis : Bool) (i j : ℕ) : ℝ :=
  if i ≤ j then polyIntegral (basisPoly axis j * legendreP i) * basisScale axis j * legendreScale i else 0

noncomputable def intervalUnit (axis : Bool) (h : ℝ) : ℝ := if axis then 2 / h else Real.sqrt (2 / h)

noncomputable def intervalD (axis : Bool) (a b : ℝ) (i j : ℕ) : ℝ := tableD axis i j * (2 / (b - a))

noncomputable def intervalR (axis : Bool) (a b : ℝ) (i j : ℕ) : ℝ :=
  (if i = j then 1 else 0) * ((a + b) / 2) + tableX axis i j * ((b - a) / 2)

noncomputable def intervalEnd (axis : Bool) (a b x : ℝ) (j : ℕ) : ℝ := tableEnd axis x j * intervalUnit axis (b - a)

noncomputable def intervalC (axis : Bool) (a b : ℝ) (i j : ℕ) : ℝ :=
  tableC axis i j * (intervalUnit axis (b - a) / Real.sqrt (2 / (b - a)))

noncomputable def intervalLam (axis : Bool) (a b : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * ((j : ℝ) + 1 + (if axis then 1 else 0)) * (2 / (b - a)) ^ 2

open Polynomial in

noncomputable def halfSideEntry (upper : Bool) (l k : ℕ) : ℝ :=
  (if upper then ∫ x in (0 : ℝ)..1, (legendreP l).eval x * (legendreP k).eval (2 * x - 1)
    else ∫ x in (-1 : ℝ)..0, (legendreP l).eval x * (legendreP k).eval (2 * x + 1))
  * Real.sqrt ((2 * (l : ℝ) + 1) * (2 * (k : ℝ) + 1) / 2)

noncomputable def pyInt (r : ℝ) : ℤ := if 0 ≤ r then ⌊r⌋ else ⌈r⌉

noncomputable def yySplitWeight (norm total : Float64Val) : FloatExpr :=
  (held norm + 1e-300) / .maxPy (held total) 1e-300 * (1 - lit ((2 : ℝ) ^ (-20 : ℤ)))

noncomputable def yyShare (M : ArithModel) (x : Float64Val) : ℝ :=
  (pyInt (M.mul_rn x (toFloat M (2 ^ 30))).val : ℝ) / 2 ^ 30 + 1 / 2 ^ 40

def wAlphaWeight (norm total : Float64Val) : FloatExpr := held norm / .maxPy (held total) 1e-300 * 0.9

noncomputable def wAlphaShare (M : ArithModel) (v : Float64Val) : ℝ :=
  ((pyInt (M.mul_rn v (toFloat M (2 ^ 30))).val : ℝ) + 1) / 2 ^ 30

def SourceSharesTest {ι : Type} [Fintype ι] (v : ι → ℚ) (own : ℚ) : Prop :=
  ((∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1) ∨ (∑ i, v i = 0 ∧ own = 0)

noncomputable def roundedUp (c : ℝ) : FloatExpr := lit c * (1 + lit ((2 : ℝ) ^ (-51 : ℤ)))

noncomputable def rintEven (r : ℝ) : ℤ :=
  if r - ⌊r⌋ < 1 / 2 then ⌊r⌋ else if 1 / 2 < r - ⌊r⌋ then ⌊r⌋ + 1 else if Even ⌊r⌋ then ⌊r⌋ else ⌊r⌋ + 1

noncomputable def frexpExponent (v : ℝ) : ℤ := if v = 0 then 0 else Int.log 2 |v| + 1

noncomputable def cornerUnit (M : ArithModel) (E : ℤ) : Float64Val := toFloat M ((2 : ℝ) ^ (E - 45))

noncomputable def cornerGrid (M : ArithModel) (L : ArithLibsV5) (unit k : Float64Val) : Float64Val :=
  M.mul_rn (toFloat M (rintEven (L.divCardScalar k unit).val : ℝ)) unit

def IsCornerRow (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (k out : Fin 4 → CF) : Prop :=
  ∃ big : Fin 4, (∀ j, L.hypot site (k j).1.val (k j).2.val ≤ L.hypot site (k big).1.val (k big).2.val) ∧
    let top := M.add_rn (toFloat M (L.hypot site (k big).1.val (k big).2.val)) (toFloat M (1 / 10 ^ 200))
    let unit := cornerUnit M (frexpExponent top.val)
    (∀ j : Fin 3, out j.castSucc = (cornerGrid M L unit (k j.castSucc).1, cornerGrid M L unit (k j.castSucc).2)) ∧
    ∃ sre sim : Float64Val,
      OutsideFactsV3.IsSumTreeResult M (fun j : Fin 3 => (out j.castSucc).1) sre ∧
      OutsideFactsV3.IsSumTreeResult M (fun j : Fin 3 => (out j.castSucc).2) sim ∧
      out 3 = (sre.neg, sim.neg)

noncomputable def clampMin (x c : Float64Val) : Float64Val := if x = .nan then .nan else if flt x c then c else x

noncomputable def closingWeight (M : ArithModel) (norm total : Float64Val) : Float64Val :=
  M.div_rn float64One
    (M.add_rn (M.mul_rn (M.div_rn norm (clampMin total (toFloat M (1 / 10 ^ 300)))) (toFloat M (1 - (2 : ℝ) ^ (-20 : ℤ))))
      (toFloat M ((2 : ℝ) ^ (-40 : ℤ))))

noncomputable def reciprocalIfPos (M : ArithModel) (w : Float64Val) : Float64Val :=
  if flt float64Zero w then M.div_rn float64One w else float64Zero

def IsClosingTable (M : ArithModel) {nR nO : ℕ} (source : Fin nR → Fin nO → Prop) (W : Fin nR → Fin nO → Float64Val) : Prop :=
  ∀ i, ∃ (sqs norm : Fin nO → Float64Val) (total : Float64Val), (∀ j, norm j = M.sqrt_rn (sqs j)) ∧
    OutsideFactsV3.IsSumTreeResult M norm total ∧
    ∀ j, W i j = if source i j then closingWeight M (norm j) total else float64Zero

structure CloseSourcesTest (M : ArithModel) {nR nO : ℕ} (eps : Float64Val) (W : Fin nR → Fin nO → Float64Val) : Prop where
  eps_range : fle float64Zero eps ∧ flt eps (toFloat M (1 / 10 ^ 6))
  modes : nO < 1024
  sums : ∀ i, ∃ s, OutsideFactsV3.IsSumTreeResult M (fun j => reciprocalIfPos M (W i j)) s ∧
    fle s (toFloat M (1 - (2 : ℝ) ^ (-30 : ℤ)))
  finite : ∀ i j, (W i j).IsFin

noncomputable def closingFactor (eps : Float64Val) : ℝ := 1 / (1 - eps.val)

def modulusSq (M : ArithModel) (z : CF) : Float64Val := M.add_rn (M.mul_rn z.1 z.1) (M.mul_rn z.2 z.2)

noncomputable def modulusL1 (M : ArithModel) (z : CF) : Float64Val := M.add_rn z.1.abs z.2.abs

def asComplex (r : Float64Val) : CF := (r, float64Zero)

structure HermitianValues where
  sq12x : Float64Val
  sq12y : Float64Val
  m12 : Float64Val
  sq13x : Float64Val
  sq13y : Float64Val
  m13 : Float64Val
  sq23x : Float64Val
  sq23y : Float64Val
  m23 : Float64Val
  d12 : Float64Val
  minor2 : Float64Val

  p1 : Float64Val
  p2 : Float64Val
  bracket1 : Float64Val
  term1 : Float64Val

  p3 : Float64Val
  p4 : Float64Val
  bracket2 : Float64Val
  term2 : Float64Val
  triple : Float64Val
  d123 : Float64Val
  w1 : Float64Val
  w2 : Float64Val
  w3 : Float64Val

  twice : Float64Val
  a0 : Float64Val
  a1 : Float64Val
  a2 : Float64Val
  minor3 : Float64Val

  n12 : Float64Val
  n13 : Float64Val
  n23 : Float64Val
  dbl12 : Float64Val
  prod2 : Float64Val
  prod3 : Float64Val
  s1 : Float64Val
  s2 : Float64Val
  s3 : Float64Val
  scale : Float64Val

  size2 : Float64Val
  t2 : Float64Val
  t3 : Float64Val

noncomputable def hermitianValues (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF) : HermitianValues :=
  let sq12x := M.mul_rn e12.1 e12.1
  let sq12y := M.mul_rn e12.2 e12.2
  let m12 := M.add_rn sq12x sq12y
  let sq13x := M.mul_rn e13.1 e13.1
  let sq13y := M.mul_rn e13.2 e13.2
  let m13 := M.add_rn sq13x sq13y
  let sq23x := M.mul_rn e23.1 e23.1
  let sq23y := M.mul_rn e23.2 e23.2
  let m23 := M.add_rn sq23x sq23y
  let d12 := M.mul_rn d1 d2
  let minor2 := M.sub_rn d12 m12
  let p1 := M.mul_rn e12.1 e23.1
  let p2 := M.mul_rn e12.2 e23.2
  let bracket1 := M.sub_rn p1 p2
  let term1 := M.mul_rn bracket1 e13.1
  let p3 := M.mul_rn e12.1 e23.2
  let p4 := M.mul_rn e12.2 e23.1
  let bracket2 := M.add_rn p3 p4
  let term2 := M.mul_rn bracket2 e13.2
  let triple := M.add_rn term1 term2
  let d123 := M.mul_rn d12 d3
  let w1 := M.mul_rn d1 m23
  let w2 := M.mul_rn d2 m13
  let w3 := M.mul_rn d3 m12
  let twice := M.add_rn triple triple
  let a0 := M.add_rn d123 twice
  let a1 := M.sub_rn a0 w1
  let a2 := M.sub_rn a1 w2
  let minor3 := M.sub_rn a2 w3
  let n12 := modulusL1 M e12
  let n13 := modulusL1 M e13
  let n23 := modulusL1 M e23
  let dbl12 := M.mul_rn float64Two n12
  let prod2 := M.mul_rn dbl12 n13
  let prod3 := M.mul_rn prod2 n23
  let s1 := M.add_rn d123.abs prod3
  let s2 := M.add_rn s1 w1.abs
  let s3 := M.add_rn s2 w2.abs
  let scale := M.add_rn s3 w3.abs
  let size2 := M.add_rn d12.abs m12
  let t2 := M.fma_rn size2 (toFloat M (5 * u)) (toFloat M (1 / 10 ^ 290))
  let t3 := M.fma_rn scale (toFloat M (16 * u)) (toFloat M (1 / 10 ^ 290))
  { sq12x, sq12y, m12, sq13x, sq13y, m13, sq23x, sq23y, m23, d12, minor2, p1, p2, bracket1, term1, p3, p4, bracket2, term2, triple,
    d123, w1, w2, w3, twice, a0, a1, a2, minor3, n12, n13, n23, dbl12, prod2, prod3, s1, s2, s3, scale, size2, t2, t3 }

def HermitianValues.all (v : HermitianValues) : List Float64Val :=
  [v.sq12x, v.sq12y, v.m12, v.sq13x, v.sq13y, v.m13, v.sq23x, v.sq23y, v.m23, v.d12, v.minor2, v.p1, v.p2, v.bracket1, v.term1,
   v.p3, v.p4, v.bracket2, v.term2, v.triple, v.d123, v.w1, v.w2, v.w3, v.twice, v.a0, v.a1, v.a2, v.minor3, v.n12, v.n13, v.n23,
   v.dbl12, v.prod2, v.prod3, v.s1, v.s2, v.s3, v.scale, v.size2, v.t2, v.t3]

def HermitianValues.two (v : HermitianValues) : Prop := flt v.t2 v.minor2
def HermitianValues.three (v : HermitianValues) : Prop := flt v.t3 v.minor3

def HermitianPositive (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF) : Prop :=
  flt float64Zero d1 ∧ (hermitianValues M d1 d2 d3 e12 e13 e23).two ∧ (hermitianValues M d1 d2 d3 e12 e13 e23).three

noncomputable def CF.norm1 (z : CF) : ℝ := |z.1.val| + |z.2.val|

noncomputable def minorsScale (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF) : ℝ :=
  |d1.val * d2.val * d3.val| + 2 * e12.norm1 * e13.norm1 * e23.norm1 + |d1.val| * ‖e23.val‖ ^ 2 + |d2.val| * ‖e13.val‖ ^ 2
    + |d3.val| * ‖e12.val‖ ^ 2

noncomputable def minorsSize (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF) : ℝ :=
  max (max (max |d1.val| |d2.val|) |d3.val|) (max (max e12.norm1 e13.norm1) e23.norm1)

def innerStep (M : ArithModel) (acc : CF) (t : CF × CF) : CF :=
  (M.fma_rn t.1.2.neg t.2.2 (M.fma_rn t.1.1 t.2.1 acc.1), M.fma_rn t.1.1 t.2.2 (M.fma_rn t.1.2 t.2.1 acc.2))

def innerChain (M : ArithModel) (ts : List (CF × CF)) : CF := ts.foldl (innerStep M) (float64Zero, float64Zero)

def outerChain (M : ArithModel) (ts : List (CF × CF)) : Float64Val :=
  ts.foldl (fun g t => M.fma_rn t.1.2.neg t.2.2 (M.fma_rn t.1.1 t.2.1 g)) float64Zero

structure SampledField (nP nh G N1 N2 : ℕ) (κ : Type) where
  hd : Fin nP → Fin nh → κ → CF
  rad : Fin nP → Fin nh → κ → Float64Val
  n : Fin nh → ℤ
  grp : Fin nh → Fin G
  l : Fin G → ℤ
  roots1 : Fin N1 → CF
  roots2 : Fin N2 → CF

section Kernel

variable {nP nh G N1 N2 : ℕ} {κ : Type}

structure SampledField.Layout (F : SampledField nP nh G N1 N2 κ) (complexField : Bool) : Prop where
  groups : G ≤ 16
  harmonics : nh < 2 ^ 20
  sorted : Monotone F.grp
  used : Function.Surjective F.grp
  increasing : StrictMono F.l
  nonneg : ∀ j, 0 ≤ F.l j
  one_group : complexField = true → G = 1 ∧ N2 = 1

def SampledField.group (M : ArithModel) (F : SampledField nP nh G N1 N2 κ) (x : Fin nP) (a : Fin N1) (j : Fin G) (c : κ) : CF :=
  innerChain M (((List.finRange nh).filter fun h => decide (F.grp h = j)).map fun h => (F.hd x h c, phaseEntry F.roots1 (F.n h) a))

def SampledField.realSample (M : ArithModel) (F : SampledField nP nh G N1 N2 κ) (x : Fin nP) (a : Fin N1) (b : Fin N2) (c : κ) :
    Float64Val :=
  outerChain M ((List.finRange G).map fun j => (F.group M x a j c, phaseEntry F.roots2 (F.l j) b))

def SampledField.complexSample (M : ArithModel) (F : SampledField nP nh G N1 N2 κ) (hG : 0 < G) (x : Fin nP) (a : Fin N1) (c : κ) : CF :=
  F.group M x a ⟨0, hG⟩ c

def SampledField.sample (M : ArithModel) (F : SampledField nP nh G N1 N2 κ) (complexField : Bool) (hG : 0 < G) (x : Fin nP) (a : Fin N1)
    (b : Fin N2) (c : κ) : CF :=
  if complexField then F.complexSample M hG x a c else (F.realSample M x a b c, float64Zero)

noncomputable def exactRealSample (F : SampledField nP nh G N1 N2 κ) (V : Fin nP → Fin nh → κ → ℂ) (x : Fin nP) (a : Fin N1) (b : Fin N2)
    (c : κ) : ℝ :=
  (∑ h, V x h c * unitRoot N1 (F.n h * (a : ℤ)) * unitRoot N2 (F.l (F.grp h) * (b : ℤ))).re

noncomputable def exactComplexSample (F : SampledField nP nh G N1 N2 κ) (V : Fin nP → Fin nh → κ → ℂ) (x : Fin nP) (a : Fin N1) (c : κ) : ℂ :=
  ∑ h, V x h c * unitRoot N1 (F.n h * (a : ℤ))

def HBall (V : ℂ) (hd tl : CF) (rad : Float64Val) : Prop :=
  hd.IsFin ∧ tl.IsFin ∧ rad.IsFin ∧ |V.re - hd.1.val - tl.1.val| ≤ rad.val ∧ |V.im - hd.2.val - tl.2.val| ≤ rad.val ∧
    |tl.1.val| ≤ u * |hd.1.val| ∧ |tl.2.val| ≤ u * |hd.2.val|

noncomputable def sampleErrorSize (F : SampledField nP nh G N1 N2 κ) (x : Fin nP) (c : κ) : ℝ :=
  ∑ h, ((4 * (nh : ℝ) + 3 * (G : ℝ) + 16) * u * (F.hd x h c).norm1 + 2 * (F.rad x h c).val)

end Kernel

def vectorSquare (M : ArithModel) (g : Fin 3 → CF) : Float64Val :=
  (List.finRange 3).foldl (fun hi c => M.add_rn hi (M.add_rn (M.mul_rn (g c).1 (g c).1) (M.mul_rn (g c).2 (g c).2))) float64Zero

def VectorHolds (M : ArithModel) (upper : Float64Val) (g : Fin 3 → CF) : Prop := flt (vectorSquare M g) (M.mul_rn upper upper)

def SymmetricHolds (M : ArithModel) (upper lower : Float64Val) (g : Fin 3 × Fin 3 → Float64Val) : Prop :=
  HermitianPositive M (M.sub_rn (g (0, 0)) lower) (M.sub_rn (g (1, 1)) lower) (M.sub_rn (g (2, 2)) lower)
      (asComplex (g (0, 1))) (asComplex (g (0, 2))) (asComplex (g (1, 2))) ∧
  HermitianPositive M (M.sub_rn upper (g (0, 0))) (M.sub_rn upper (g (1, 1))) (M.sub_rn upper (g (2, 2)))
      (asComplex (g (0, 1)).neg) (asComplex (g (0, 2)).neg) (asComplex (g (1, 2)).neg)

def gramEntry (M : ArithModel) (complexField : Bool) (g : Fin 3 × Fin 3 → CF) (r s : Fin 3) : CF :=
  (List.finRange 3).foldl (fun acc row =>
    let re := M.add_rn acc.1 (M.mul_rn (g (row, r)).1 (g (row, s)).1)
    if complexField then
      (M.add_rn re (M.mul_rn (g (row, r)).2 (g (row, s)).2),
       M.add_rn acc.2 (M.sub_rn (M.mul_rn (g (row, r)).1 (g (row, s)).2) (M.mul_rn (g (row, r)).2 (g (row, s)).1)))
    else (re, acc.2)) (float64Zero, float64Zero)

def gramNegated (M : ArithModel) (complexField : Bool) (g : Fin 3 × Fin 3 → CF) (r s : Fin 3) : CF :=
  ((gramEntry M complexField g r s).1.neg, (gramEntry M complexField g r s).2.neg)

def MatrixHolds (M : ArithModel) (complexField : Bool) (upper : Float64Val) (g : Fin 3 × Fin 3 → CF) : Prop :=
  let uu := M.mul_rn upper upper
  let G := gramNegated M complexField g
  HermitianPositive M (M.add_rn uu (G 0 0).1) (M.add_rn uu (G 1 1).1) (M.add_rn uu (G 2 2).1) (G 0 1) (G 0 2) (G 1 2)

def IsArrayMax {ι : Type} (xs : ι → Float64Val) (m : Float64Val) : Prop :=
  ((∃ i, xs i = .nan) ∧ m = .nan) ∨ ((∀ i, xs i ≠ .nan) ∧ ∃ i, m = xs i ∧ ∀ j, fle (xs j) (xs i))

noncomputable def chainFactor (M : ArithModel) (nh G : ℕ) : Float64Val :=
  M.mul_rn (toFloat M ((4 * nh + 3 * G + 16 : ℕ) : ℝ)) (toFloat M u)

noncomputable def perPointTerm (M : ArithModel) (nh G : ℕ) (z : CF) (rad : Float64Val) : Float64Val :=
  M.mul_rn (toFloat M (101 / 100))
    (M.add_rn (M.mul_rn (chainFactor M nh G) (M.add_rn z.1.abs z.2.abs)) (M.mul_rn float64Two rad))

noncomputable def errorOfSquare (frob : Float64Val) : FloatExpr :=
  .pow (held frob) (1 / 2) * 2 * (1 + lit ((2 : ℝ) ^ (-30 : ℤ))) + 1e-300

def IsSampleError (M : ArithModel) (L : ArithLibsV5) {nP nh G N1 N2 : ℕ} {κ : Type} [Fintype κ] (F : SampledField nP nh G N1 N2 κ)
    (err : Float64Val) : Prop :=
  ∃ (perPoint : Fin nP → κ → Float64Val) (square : Fin nP → Float64Val) (frob : Float64Val) (order : Fin (Fintype.card κ) ≃ κ),
    (∀ x c, OutsideFactsV3.IsSumTreeResult M (fun h => perPointTerm M nh G (F.hd x h c) (F.rad x h c)) (perPoint x c)) ∧
    (∀ x, OutsideFactsV3.IsSumTreeResult M (fun i => M.mul_rn (perPoint x (order i)) (perPoint x (order i))) (square x)) ∧
    IsArrayMax square frob ∧ err = (errorOfSquare frob).eval M L

noncomputable def widening (upper lower : Float64Val) (attempt : ℕ) : FloatExpr :=
  1e-6 * lit ((10 : ℝ) ^ attempt) * (.absv (held upper) + .absv (held lower)) + 1e-90

def sampleMargin (upper lower wd err : Float64Val) : FloatExpr :=
  held wd + held err + 2e-13 * (.absv (held upper) + .absv (held lower) + held wd + held err)

def SampledBoundReturned (M : ArithModel) (L : ArithLibsV5) (symmetric : Bool) (holds : Float64Val → Float64Val → Prop) (err U Lo : Float64Val) :
    Prop :=
  ∃ (largest minusSmallest upper lower : Float64Val) (attempt : ℕ),
    largest.IsFin ∧ minusSmallest.IsFin ∧ err.IsFin ∧ flt (pyMax largest minusSmallest) (toFloat M (10 ^ 299)) ∧
    (upper = if symmetric then largest else (FloatExpr.pow (.maxPy (held largest) 0) (1 / 2)).eval M L) ∧
    (lower = if symmetric then minusSmallest.neg else float64Zero) ∧
    attempt < 5 ∧
    let wd := (widening upper lower attempt).eval M L
    holds (M.add_rn upper wd) (M.sub_rn lower wd) ∧
    U = M.add_rn upper ((sampleMargin upper lower wd err).eval M L) ∧
    Lo = M.sub_rn lower ((sampleMargin upper lower wd err).eval M L)

def anglesOf (os n1 : ℕ) : ℕ := max 1 (2 * os * n1)

noncomputable def heldCos (mathCos : ℝ → ℝ) (j K : ℕ) : FloatExpr := .fn mathCos (mathPi * lit (j : ℝ) / lit (K : ℝ))

noncomputable def samplingFactor (mathCos : ℝ → ℝ) (os d n1 n2 : ℕ) : FloatExpr :=
  UP / (heldCos mathCos (d + 2) (2 * (os * (d + 2))) * heldCos mathCos d (2 * (os * (d + 2)))
    * heldCos mathCos n1 (anglesOf os n1) * heldCos mathCos n2 (anglesOf os n2))

noncomputable def samplingFac (os d n1 n2 : ℕ) : ℝ :=
  1 / (Real.cos (Real.pi * ((d : ℝ) + 2) / (2 * ((os : ℝ) * ((d : ℝ) + 2)))) * Real.cos (Real.pi * (d : ℝ) / (2 * ((os : ℝ) * ((d : ℝ) + 2))))
    * Real.cos (Real.pi * (n1 : ℝ) / (anglesOf os n1 : ℝ)) * Real.cos (Real.pi * (n2 : ℝ) / (anglesOf os n2 : ℝ)))

def CosClose (mathCos : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, IsFloat64 x → 0 ≤ x → x ≤ 4 / 5 → |mathCos x - Real.cos x| ≤ Real.cos x / 10 ^ 13

def supNorm (U F : Float64Val) : FloatExpr := held U * held F * UP

def supMax (U Lo F : Float64Val) : FloatExpr :=
  (held U + held Lo) / 2 + held F * (held U - held Lo) / 2 * UP + 1e-13 * (.absv (held U) + .absv (held Lo))

def tracePairSum (M : ArithModel) (g11 g22 : Float64Val) : Float64Val := M.add_rn g11 g22

def traceTwoSumError (M : ArithModel) (g11 g22 : Float64Val) : Float64Val :=
  let pairSum := tracePairSum M g11 g22
  let recovered := M.sub_rn pairSum g11
  M.add_rn (M.sub_rn g11 (M.sub_rn pairSum recovered)) (M.sub_rn g22 recovered)

def TraceFree {ι : Type} (M : ArithModel) (g11 g22 g33 : ι → Float64Val) : Prop :=
  ¬ (∃ i, truthy (M.add_rn (tracePairSum M (g11 i) (g22 i)) (g33 i))) ∧ ¬ (∃ i, truthy (traceTwoSumError M (g11 i) (g22 i)))

def ExactLength (M : ArithModel) (lo hi h : Float64Val) : Prop :=
  h = M.sub_rn hi lo ∧ lo.IsFin ∧ hi.IsFin ∧ h.IsFin ∧ h.val = hi.val - lo.val

def floatEq (a b : Float64Val) : Prop := a = b ∧ a ≠ .nan

def EqConj (a b : CF) : Prop := floatEq a.1 b.1 ∧ floatEq a.2 b.2.neg

def EqEntry (a b : CF) : Prop := floatEq a.1 b.1 ∧ floatEq a.2 b.2

lemma isSumTreeResult_one (M : ArithModel) (x : Fin 1 → Float64Val) : OutsideFactsV3.IsSumTreeResult M x (x 0) :=
  ⟨.leaf (x 0), by simp [OutsideFactsV2.SumTree.leafVals], rfl⟩

lemma rn_of_mem (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) : M.rn x = x := by
  have h := M.rn_nearest x x hx
  simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

lemma toFloat_of_mem (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : toFloat M x = .finite x hx := by
  unfold toFloat roundRNVal
  have h := rn_of_mem M hx.1
  simp [h, hx.2]

lemma le_rn_of_mem (M : ArithModel) {x f : ℝ} (hf : IsFloat64Unbounded f) (hfx : f ≤ x) : f ≤ M.rn x := by
  have h := M.rn_nearest x f hf
  rw [abs_of_nonpos (sub_nonpos.mpr hfx)] at h
  linarith [(abs_le.mp h).1]

lemma isFloat64_half : IsFloat64 (1 / 2 : ℝ) := by
  have h := RoundingBallsAux.isFloat64_zpow (-1) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

lemma flt_toFloat_of_pow (M : ArithModel) {a x : ℝ} (ha : IsFloat64 a) (e : ℤ) (he : (-1074 : ℤ) ≤ e) (hae : a < (2 : ℝ) ^ e)
    (hex : (2 : ℝ) ^ e ≤ x) (h1 : x ≤ 1) : flt (.finite a ha) (toFloat M x) := by
  have hpow : IsFloat64Unbounded ((2 : ℝ) ^ e) := ⟨1, e, by norm_num, he, by simp⟩
  have hlow : (2 : ℝ) ^ e ≤ M.rn x := le_rn_of_mem M hpow hex
  have hpos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
  have hup : M.rn x ≤ 1 := by
    have h := M.rn_nearest x 1 RoundingBallsAux.isFloat64_one.1
    rw [abs_of_nonneg (sub_nonneg.mpr h1)] at h
    linarith [(abs_le.mp h).2]
  have hom : (1 : ℝ) ≤ omegaMax := by
    have h := RoundingBallsAux.isFloat64_one.2
    simpa using h
  have hfin : |M.rn x| ≤ omegaMax := by
    rw [abs_of_nonneg (le_trans hpos.le hlow)]
    exact hup.trans hom
  unfold toFloat roundRNVal
  rw [dif_pos hfin]
  exact lt_of_lt_of_le hae hlow

example (M : ArithModel) : CloseSourcesTest M (nR := 1) (nO := 1) float64Zero (fun _ _ => float64Two) := by
  have hdiv : reciprocalIfPos M float64Two = .finite (1 / 2) isFloat64_half := by
    have h0 : flt float64Zero float64Two := by simp [flt, float64Zero, float64Two]
    unfold reciprocalIfPos
    rw [if_pos h0]
    unfold float64One float64Two
    rw [M.div_rn_fin _ _ _ _ (by norm_num)]
    exact toFloat_of_mem M isFloat64_half
  refine ⟨⟨Or.inr ⟨rfl, by simp [float64Zero]⟩, ?_⟩, by norm_num, fun _ => ⟨_, isSumTreeResult_one M _, ?_⟩, fun _ _ => trivial⟩
  · exact flt_toFloat_of_pow M _ (-20) (by norm_num) (by positivity) (by norm_num) (by norm_num)
  · rw [hdiv]
    refine Or.inl ?_
    have hmem : IsFloat64Unbounded (3 / 4 : ℝ) := ⟨3, -2, by norm_num, by norm_num, by norm_num⟩
    have hlow : (3 / 4 : ℝ) ≤ M.rn (1 - (2 : ℝ) ^ (-30 : ℤ)) := le_rn_of_mem M hmem (by norm_num)
    have hup : M.rn (1 - (2 : ℝ) ^ (-30 : ℤ)) ≤ 1 := by
      have h := M.rn_nearest (1 - (2 : ℝ) ^ (-30 : ℤ)) 1 RoundingBallsAux.isFloat64_one.1
      have h2 := (abs_le.mp h).2
      rw [abs_of_nonneg (by norm_num)] at h2
      linarith
    have hom : (1 : ℝ) ≤ omegaMax := by
      have h := RoundingBallsAux.isFloat64_one.2
      simpa using h
    have hfin : |M.rn (1 - (2 : ℝ) ^ (-30 : ℤ))| ≤ omegaMax := by
      have hnn : 0 ≤ M.rn (1 - (2 : ℝ) ^ (-30 : ℤ)) := le_trans (by norm_num) hlow
      rw [abs_of_nonneg hnn]
      exact hup.trans hom
    unfold toFloat roundRNVal
    rw [dif_pos hfin]
    show (1 / 2 : ℝ) < M.rn (1 - (2 : ℝ) ^ (-30 : ℤ))
    exact lt_of_lt_of_le (by norm_num) hlow

example : (⟨fun _ _ _ => (float64One, float64Zero), fun _ _ _ => float64Zero, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => (float64One, float64Zero),
    fun _ => (float64One, float64Zero)⟩ : SampledField 1 1 1 1 1 (Fin 3)).Layout true where
  groups := by norm_num
  harmonics := by norm_num
  sorted := fun _ _ _ => le_rfl
  used := fun j => ⟨0, Subsingleton.elim _ _⟩
  increasing := fun a b h => absurd (Subsingleton.elim a b) (ne_of_lt h)
  nonneg := fun _ => le_rfl
  one_group := fun _ => ⟨rfl, rfl⟩

example : (⟨fun _ _ _ => (float64One, float64Zero), fun _ _ _ => float64Zero, ![-1, 1], ![0, 1], ![0, 1],
    fun _ => (float64One, float64Zero), fun _ => (float64One, float64Zero)⟩ :
    SampledField 1 2 2 2 2 (Fin 3)).Layout false where
  groups := by norm_num
  harmonics := by norm_num
  sorted := fun a b h => by fin_cases a <;> fin_cases b <;> simp_all
  used := fun j => by fin_cases j <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  increasing := fun a b h => by fin_cases a <;> fin_cases b <;> simp_all
  nonneg := fun j => by fin_cases j <;> simp
  one_group := fun h => by cases h

end Rnd3a

end NSOrbit
