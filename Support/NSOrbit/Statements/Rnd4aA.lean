import NSOrbit.Statements.Rnd4aDefsA
import NSOrbit.Statements.Rnd4aDefsB

open scoped BigOperators Classical

namespace NSOrbit

open NSOrbit.Rnd4a

namespace Rnd4aA

structure QuadChunkData where
  chunk : QuadChunk
  a : Fin chunk.m → Fin chunk.ns → ℝ
  b : Fin chunk.m → Fin chunk.ns → ℝ
  w : Fin chunk.m → ℝ
  hNsPos : 0 < chunk.ns
  ha : ∀ i s, 0 ≤ a i s ∧ HoldsReal (chunk.curl i s) (a i s)
  hb : ∀ i s, 0 ≤ b i s ∧ HoldsReal (chunk.vel i s) (b i s)
  hw : ∀ i, 0 ≤ w i ∧ HoldsReal (chunk.w i) (w i)
  hStep : ∃ step : ℕ, chunk.SizeTest step

example : Nonempty QuadChunkData :=
  ⟨⟨QuadChunk.mk 128 100 (fun _ _ => ⟨float64One, float64Zero, float64Zero⟩)
      (fun _ _ => ⟨float64One, float64Zero, float64Zero⟩)
      (fun _ => ⟨float64One, float64Zero, float64Zero⟩) 0,
    fun _ _ => 1, fun _ _ => 1, fun _ => 1,
    by norm_num,
    fun _ _ => ⟨by norm_num, trivial, trivial, trivial, by norm_num [float64Zero, Float64Val.val],
      by norm_num [float64One, float64Zero, Float64Val.val]⟩,
    fun _ _ => ⟨by norm_num, trivial, trivial, trivial, by norm_num [float64Zero, Float64Val.val],
      by norm_num [float64One, float64Zero, Float64Val.val]⟩,
    fun _ => ⟨by norm_num, trivial, trivial, trivial, by norm_num [float64Zero, Float64Val.val],
      by norm_num [float64One, float64Zero, Float64Val.val]⟩,
    ⟨128, by norm_num [QuadChunk.SizeTest]⟩⟩⟩

end Rnd4aA

def RND_300 : Prop :=
  ∀ (M : ArithModel) (b : RealBall) (x : ℝ),
    HoldsReal b x →
    (upperEnd b).Good M →
    (1 + 4 * u) * Max.max x 0 ≤ ((upperEnd b).eval M).val

def RND_301 : Prop :=
  ∀ (M : ArithModel) (e : FExpr),
    e.InRankClass M →
    e.Good M →
    (1 - u) ^ e.rank * e.exact ≤ (e.eval M).val ∧ (e.eval M).val ≤ (1 + u) ^ e.rank * e.exact

def RND_302 : Prop :=
  ∀ (M : ArithModel) (f S r : ℝ) (s : Float64Val),
    0 ≤ S → s.IsFin → 0 ≤ s.val → 0 ≤ r →
    (1 - u) ^ r * S ≤ s.val →
    0 < f → f ≤ 1 / 100 → (r + 3) * u * (1 + f) ≤ f →
    ((.leaf s * factorUp f : FExpr)).Good M →
    S ≤ (((.leaf s * factorUp f : FExpr)).eval M).val

def RND_303 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
  ∀ (site : ℕ) (breaks : List Float64Val) (ratio : Float64Val),
    3 ≤ breaks.length → breaks.length ≤ 200001 →
    (∀ b ∈ breaks, b.IsFin) →
    breaks.head? = some float64Zero →
    breaks.getLast? = some float64One →
    (breaks.map Float64Val.val).Pairwise (· < ·) →
    ratio.IsFin → 6 / 5 ≤ ratio.val →
    1 / 1000 ≤ (breaks.getD 1 float64Zero).val →
    1 / 10 ^ 5 ≤ 1 - (breaks.getD (breaks.length - 2) float64One).val →
    (∀ c ∈ refinedCells breaks,
      ((logE Lb site ((1 - .leaf c.1) / (1 - .leaf c.2)) / logE Lb site (.leaf ratio) : FExpr)).AllFin M ∧
      (c.1.val ≠ 0 →
        ((logE Lb site (.leaf c.2 / .leaf c.1) / logE Lb site (.leaf ratio) : FExpr)).AllFin M)) →
    (addedBreaks M Lb site breaks ratio : ℝ) ≤
      (Real.log (10 ^ 5) + Real.log (10 ^ 3)) / Real.log ratio.val + 1 / 10 ^ 3

def RND_306 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
  ∀ (rings : List (List (List (List Rnd4aA.QuadChunkData)))),
    let rawRings := rings.map (List.map (List.map (List.map Rnd4aA.QuadChunkData.chunk)))
    ((quadraticMatrixEntry Lb rawRings).Good M) →
    rings.length ≤ 100346 →
    (∀ parts ∈ rings, parts.length ≤ 8 ∧
      ∀ slabs ∈ parts, slabs.length ≤ 33660 ∧
        ∀ chunks ∈ slabs, chunks.length ≤ 352) →
    (rings.map fun parts =>
      (parts.map fun slabs =>
        (slabs.map fun chunks =>
          (chunks.map fun cd =>
            (∑ p : Fin cd.chunk.m × Fin cd.chunk.ns,
              cd.w p.1 * cd.a p.1 p.2 * cd.b p.1 p.2) / (cd.chunk.ns : ℝ)).sum).sum).sum).sum ≤
      ((quadraticMatrixEntry Lb rawRings).eval M).val

def RND_307 : Prop :=
  ∀ (M : ArithModel) (Kex : ℚ) (Kh : Float64Val),
    0 ≤ Kex →
    (roundRNVal M.rn M.rn_mem (Kex : ℝ)).IsFin →
    Kh.IsFin →
    IsKDouble M Kex Kh →
    (Kex : ℝ) ≤ Kh.val ∧
    (((kappaBoundUp Kex).Good M) → (Kex : ℝ) ≤ ((kappaBoundUp Kex).eval M).val)

def RND_308 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
  ∀ (v : ℝ × ℝ) (b : RealBall) (x : ℝ),
    ArbHas v x →
    IsArbToBall M Lb v b →
    b.hi.IsFin → b.lo.IsFin → b.rad.IsFin →
    0 ≤ b.rad.val ∧ |x - b.hi.val - b.lo.val| ≤ b.rad.val

def RND_309 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
    Lb.arbFloat 0 = 0 →
  ∀ (v : ℝ × ℝ) (x : ℝ),
    ArbHas v x → 0 ≤ x →
    (Lb.arbUpper v = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ Lb.arbUpper v) →
    (upDouble Lb v).AllFin M →
    x ≤ ((upDouble Lb v).eval M).val

def RND_310 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
    Lb.arbFloat 0 = 0 →
  ∀ (errT omLeast relX Et Ex : ℝ) (wt1 wx1 : Float64Val) (es : List Float64Val),
    0 ≤ Et → 0 ≤ Ex → 0 ≤ errT → 0 < omLeast → 0 ≤ relX →
    Et ≤ errT / omLeast → Ex ≤ relX →
    (∃ vt : ℝ × ℝ, ArbHas vt (errT / omLeast) ∧
      (Lb.arbUpper vt = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ Lb.arbUpper vt) ∧
      (upDouble Lb vt).AllFin M ∧ wt1 = (upDouble Lb vt).eval M) →
    (∃ vx : ℝ × ℝ, ArbHas vx relX ∧
      (Lb.arbUpper vx = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ Lb.arbUpper vx) ∧
      (upDouble Lb vx).AllFin M ∧ wx1 = (upDouble Lb vx).eval M) →
    WeightErrorTest wt1 wx1 →
    (weightError wt1 wx1).Good M →
    ((weightError wt1 wx1).eval M) ∈ es →
    (∀ e ∈ es, e.IsFin) →
    Et + Ex + Et * Ex ≤ ((weightError wt1 wx1).eval M).val ∧
      ((weightError wt1 wx1).eval M).val ≤ (passWeightError es).val

def RND_311 : Prop :=
  ∀ {count : ℕ} (parts : Fin count → RealBall) (xs : Fin count → ℝ)
    (a c : Float64Val) (div : ℕ),
    0 < div →
    (∀ i, HoldsReal (parts i) (xs i)) →
    AddSumsTest parts a c →
    |(∑ i, xs i) / (div : ℝ) - (addSumsEntry a c div).1| ≤ (addSumsEntry a c div).2

def RND_312 : Prop :=
  ∀ (entries : List (ℝ × ℝ)) (S : List ℝ) (Y : ℝ × ℝ),
    (hlen : S.length = entries.length) →
    (∀ i (hi : i < S.length),
      0 ≤ S[i] ∧ |S[i] - (entries[i]'(by omega)).1| ≤ (entries[i]'(by omega)).2) →
    IsNormFromSquare (zoneSquare entries) Y →
    ∃ y : ℝ, ArbHas Y y ∧ Real.sqrt (4 * Real.pi * S.sum) ≤ y

end NSOrbit
