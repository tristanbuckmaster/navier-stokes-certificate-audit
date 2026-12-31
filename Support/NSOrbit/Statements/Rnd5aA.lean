import NSOrbit.Statements.Rnd5aDefsA

open scoped BigOperators Classical
open NSOrbit.Rnd3a NSOrbit.Rnd5a

namespace NSOrbit

namespace Rnd5aA

def NoUF1 (x : ℝ) : Prop := x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|

def InNormRange (x : ℝ) : Prop := NoUF1 x ∧ |x| ≤ omegaMax

def LdInRange (x : ℝ) : Prop :=
  x = 0 ∨ ((2 : ℝ) ^ (-16382 : ℤ) ≤ |x| ∧ |x| ≤ (2 : ℝ) ^ (16384 : ℤ))

def DotAllFin (M : ArithModel) : DotTree → Prop
  | .prod a b => a.IsFin ∧ b.IsFin ∧ (M.mul_rn a b).IsFin
  | .add t₁ t₂ => DotAllFin M t₁ ∧ DotAllFin M t₂ ∧ (M.add_rn (t₁.evalRN M) (t₂.evalRN M)).IsFin
  | .fma a b t => a.IsFin ∧ b.IsFin ∧ DotAllFin M t ∧ (M.fma_rn a b (t.evalRN M)).IsFin

def DotNoUF : DotTree → Prop
  | .prod a b => NoUF1 (a.val * b.val)
  | .add t₁ t₂ => DotNoUF t₁ ∧ DotNoUF t₂
  | .fma a b t => NoUF1 (a.val * b.val) ∧ DotNoUF t

inductive SignedTree where
  | leaf (sgn x : ℝ) (x' : Float64Val) (k : ℕ)
  | add (t₁ t₂ : SignedTree)
  | sub (t₁ t₂ : SignedTree)

namespace SignedTree

noncomputable def eval (M : ArithModel) : SignedTree → Float64Val
  | .leaf s _ x' _ => if s = 1 then x' else x'.neg
  | .add t₁ t₂ => M.add_rn (t₁.eval M) (t₂.eval M)
  | .sub t₁ t₂ => M.sub_rn (t₁.eval M) (t₂.eval M)

def AllFin (M : ArithModel) : SignedTree → Prop
  | .leaf _ _ x' _ => x'.IsFin
  | .add t₁ t₂ => t₁.AllFin M ∧ t₂.AllFin M ∧ (M.add_rn (t₁.eval M) (t₂.eval M)).IsFin
  | .sub t₁ t₂ => t₁.AllFin M ∧ t₂.AllFin M ∧ (M.sub_rn (t₁.eval M) (t₂.eval M)).IsFin

def LeavesValid : SignedTree → Prop
  | .leaf s x x' k => (s = 1 ∨ s = -1) ∧ 0 ≤ x ∧ x'.IsFin ∧ HasCount k x x'.val
  | .add t₁ t₂ => t₁.LeavesValid ∧ t₂.LeavesValid
  | .sub t₁ t₂ => t₁.LeavesValid ∧ t₂.LeavesValid

noncomputable def exactSum : SignedTree → ℝ
  | .leaf s x _ _ => s * x
  | .add t₁ t₂ => t₁.exactSum + t₂.exactSum
  | .sub t₁ t₂ => t₁.exactSum - t₂.exactSum

noncomputable def absSum : SignedTree → ℝ
  | .leaf _ x _ _ => x
  | .add t₁ t₂ => t₁.absSum + t₂.absSum
  | .sub t₁ t₂ => t₁.absSum + t₂.absSum

def maxDepthCount : SignedTree → ℕ
  | .leaf _ _ _ k => k
  | .add t₁ t₂ => max t₁.maxDepthCount t₂.maxDepthCount + 1
  | .sub t₁ t₂ => max t₁.maxDepthCount t₂.maxDepthCount + 1

end SignedTree

def LoweredAllFin (M : ArithModel) (ts : List Float64Val) : Prop :=
  let s := ts.foldl (fun acc t => M.add_rn acc t) float64Zero
  let a := ts.foldl (fun acc t => M.add_rn acc t.abs) float64Zero
  (∀ t ∈ ts, t.IsFin) ∧
  (∀ p ∈ ts.scanl (fun acc t => M.add_rn acc t) float64Zero, p.IsFin) ∧
  (∀ p ∈ ts.scanl (fun acc t => M.add_rn acc t.abs) float64Zero, p.IsFin) ∧
  (M.mul_rn (c11 M) a).IsFin ∧ (M.sub_rn s (M.mul_rn (c11 M) a)).IsFin

def MidAddOk (M : ArithModel) (a b : MidRad) : Prop :=
  (a.add M b).mid.IsFin ∧ (a.add M b).rad.IsFin ∧ NoUF1 ((M.add_rn a.mid b.mid).val * eps50.val)

def MidSubOk (M : ArithModel) (a b : MidRad) : Prop := MidAddOk M a b.neg

def MidMulOk (M : ArithModel) (a b : MidRad) : Prop :=
  (a.mul M b).mid.IsFin ∧ (a.mul M b).rad.IsFin ∧
  NoUF1 (a.mid.val * b.mid.val) ∧ NoUF1 (a.mid.val * b.rad.val) ∧
  NoUF1 (b.mid.val * a.rad.val) ∧ NoUF1 (a.rad.val * b.rad.val) ∧
  NoUF1 ((a.mul M b).mid.val * eps4.val)

def MidUpperOk (M : ArithModel) (a : MidRad) : Prop :=
  (a.upper M).IsFin ∧ NoUF1 ((M.add_rn a.mid.abs a.rad).val * (M.add_rn float64One eps4).val)

def OnCellsRealOk (M : ArithModel) (L : ArithLibsV5) (siteT siteX : ℕ) {dt dx : ℕ}
    (Wt : Fin (dt + 1) → Fin (dt + 1) → Float64Val)
    (Wx : Fin (dx + 1) → Fin (dx + 1) → Float64Val)
    (f : Fin (dt + 1) → Fin (dx + 1) → Float64Val) : Prop :=
  let inT j l := L.matmulRealEntry siteT (Nat.succ_pos dt) (Wt j) (fun a => f a l)
  (∀ j l, ∃ t : DotTree, (OutsideFactsV2.leafPairs t).Perm
    (List.ofFn fun a => (Wt j a, f a l)) ∧ inT j l = t.evalRN M ∧ DotAllFin M t ∧ DotNoUF t) ∧
  (∀ j n, ∃ t : DotTree, (OutsideFactsV2.leafPairs t).Perm
    (List.ofFn fun l => (inT j l, Wx n l)) ∧
    L.matmulRealEntry siteX (Nat.succ_pos dx) (inT j) (Wx n) = t.evalRN M ∧
    DotAllFin M t ∧ DotNoUF t)

def OnCellsComplexRealOk (M : ArithModel) (L : ArithLibsV5) (siteT siteX : ℕ) {dt dx : ℕ}
    (Wt : Fin (dt + 1) → Fin (dt + 1) → Float64Val)
    (Wx : Fin (dx + 1) → Fin (dx + 1) → Float64Val)
    (coefR : Fin (dt + 1) → Fin (dx + 1) → Float64Val) : Prop :=
  let inT j l := L.matmulComplexEntry siteT (Nat.succ_pos dt)
    (fun a => (Wt j a, float64Zero)) (fun a => (coefR a l, float64Zero))
  (∀ j l, (inT j l).2 = float64Zero ∧ ∃ t : DotTree, (OutsideFactsV2.leafPairs t).Perm
    (List.ofFn fun a => (Wt j a, coefR a l)) ∧ (inT j l).1 = t.evalRN M ∧ DotAllFin M t ∧ DotNoUF t) ∧
  (∀ j n, (onCellsComplex L siteT siteX Wt Wx (fun a l => (coefR a l, float64Zero)) j n).2 = float64Zero ∧
    ∃ t : DotTree, (OutsideFactsV2.leafPairs t).Perm
      (List.ofFn fun l => ((inT j l).1, Wx n l)) ∧
      (onCellsComplex L siteT siteX Wt Wx (fun a l => (coefR a l, float64Zero)) j n).1 = t.evalRN M ∧
      DotAllFin M t ∧ DotNoUF t)

def DecayingOk (M : ArithModel) (L : ArithLibsV5) (siteH e1 : ℕ)
    (D00 D01 D10 s Q : MidRad) (tLo mixedBd : Float64Val) : Prop :=
  let gX := if truthy tLo then M.mul_rn (D01.upper M) (inverseT M tLo) else mixedBd
  let pe := MidRad.plain (toFloat M (e1 : ℝ))
  let radialB := MidRad.sub M (MidRad.mul M s D10) (MidRad.mul M pe D00)
  MidMulOk M s D10 ∧ MidMulOk M pe D00 ∧ MidSubOk M (MidRad.mul M s D10) (MidRad.mul M pe D00) ∧
  MidUpperOk M radialB ∧ MidUpperOk M Q ∧
  (tLo.val = 0 → mixedBd.IsFin) ∧
  (0 < tLo.val → (inverseT M tLo).IsFin ∧ NoUF1 ((D01.upper M).val * (inverseT M tLo).val) ∧
    MidUpperOk M D01) ∧
  NoUF1 ((Q.upper M).val * gX.val) ∧
  (decayingGradBound M L siteH e1 D00 D01 D10 s Q tLo mixedBd).IsFin

def AngularOk (M : ArithModel) (L : ArithLibsV5)
    (D01 D02 D10 D11 D20 t s x q Q : MidRad) (tLo tUp tStar : Float64Val) : Prop :=
  let inv := inverseT M tLo
  let ts := MidRad.mul M t s
  let rf := MidRad.mul M ts D10
  let two := MidRad.plain (toFloat M 2)
  let om2t := MidRad.sub M (MidRad.plain float64One) (MidRad.mul M two t)
  let tsD20 := MidRad.mul M ts D20
  let om2tD10 := MidRad.mul M om2t D10
  let hRR1 := MidRad.mul M ts (MidRad.add M om2tD10 tsD20)
  let hRR := MidRad.sub M hRR1 rf
  let tsD11 := MidRad.mul M ts D11
  let hRT := MidRad.mul M Q (MidRad.sub M tsD11 D01)
  let qD02 := MidRad.mul M q D02
  let xD01 := MidRad.mul M x D01
  let hTT := MidRad.add M (MidRad.sub M qD02 xD01) rf
  let hPP := MidRad.sub M rf xD01
  let half := MidRad.plain halfF
  let mean := MidRad.mul M (MidRad.add M hRR hTT) half
  let dh := MidRad.mul M (MidRad.sub M hRR hTT) half
  let spread0 := M.sqrt_rn (M.add_rn (L.npSquare (dh.upper M)) (L.npSquare (hRT.upper M)))
  let top := pyMax (M.add_rn (mean.upper M) (M.mul_rn spread0 (oneAdd1e14 M))) (hPP.upper M)
  MidMulOk M t s ∧ MidMulOk M ts D10 ∧ MidMulOk M two t ∧ MidSubOk M (MidRad.plain float64One) (MidRad.mul M two t) ∧
  MidMulOk M om2t D10 ∧ MidMulOk M ts D20 ∧ MidAddOk M om2tD10 tsD20 ∧
  MidMulOk M ts (MidRad.add M om2tD10 tsD20) ∧ MidSubOk M hRR1 rf ∧
  MidMulOk M ts D11 ∧ MidSubOk M tsD11 D01 ∧ MidMulOk M Q (MidRad.sub M tsD11 D01) ∧
  MidMulOk M q D02 ∧ MidMulOk M x D01 ∧ MidSubOk M qD02 xD01 ∧ MidAddOk M (MidRad.sub M qD02 xD01) rf ∧
  MidSubOk M rf xD01 ∧ MidAddOk M hRR hTT ∧ MidSubOk M hRR hTT ∧
  MidMulOk M (MidRad.add M hRR hTT) half ∧ MidMulOk M (MidRad.sub M hRR hTT) half ∧
  MidUpperOk M dh ∧ MidUpperOk M hRT ∧ MidUpperOk M mean ∧ MidUpperOk M hPP ∧
  NoUF1 ((dh.upper M).val ^ 2) ∧ NoUF1 ((hRT.upper M).val ^ 2) ∧
  NoUF1 (spread0.val * (oneAdd1e14 M).val) ∧
  NoUF1 (inv.val ^ 2) ∧ NoUF1 (top.val * (L.npSquare inv).val) ∧
  NoUF1 ((M.mul_rn top (L.npSquare inv)).val * (oneAdd1e14 M).val) ∧
  (angularD2Bound M L D01 D02 D10 D11 D20 t s x q Q tLo tUp tStar).IsFin

example (M : ArithModel) (h : (M.add_rn float64One float64One.neg).IsFin) :
    let t : SignedTree := .add (.leaf 1 1 float64One 0) (.leaf (-1) 1 float64One 0)
    t.LeavesValid ∧ t.AllFin M ∧ t.maxDepthCount = 1 ∧ t.exactSum = 0 ∧ t.absSum = 2 := by
  refine ⟨⟨⟨Or.inl rfl, by norm_num, trivial, ⟨1, by norm_num, by norm_num, by norm_num [float64One, Float64Val.val]⟩⟩,
           ⟨Or.inr rfl, by norm_num, trivial, ⟨1, by norm_num, by norm_num, by norm_num [float64One, Float64Val.val]⟩⟩⟩,
    ⟨trivial, trivial, ?_⟩, rfl, by simp [SignedTree.exactSum], by norm_num [SignedTree.absSum]⟩
  simpa [SignedTree.eval, show (-1 : ℝ) ≠ 1 by norm_num] using h

end Rnd5aA

open Rnd5aA

def RND_400 : Prop :=
  (∀ (M : ArithModel) (j k : ℕ) (X Y : ℝ) (X' Y' : Float64Val),
    0 ≤ X → 0 ≤ Y → X'.IsFin → Y'.IsFin → HasCount j X X'.val → HasCount k Y Y'.val →
    (InNormRange (X'.val * Y'.val) → HasCount (j + k + 1) (X * Y) (M.mul_rn X' Y').val) ∧
    (0 < Y → InNormRange (X'.val / Y'.val) →
      HasCount (j + k + 1) (X / Y) (M.div_rn X' Y').val)) ∧
  (∀ (M : ArithModel) (j k : ℕ) (X Y : ℝ) (X' Y' : Float64Val),
    0 ≤ X → 0 ≤ Y → X'.IsFin → Y'.IsFin → HasCount j X X'.val → HasCount k Y Y'.val →
    |X'.val + Y'.val| ≤ omegaMax →
    HasCount (max j k + 1) (X + Y) (M.add_rn X' Y').val) ∧
  (∀ (M : ArithModel) (n : ℕ) (_hn : 0 < n) (ks : Fin n → ℕ) (Xs : Fin n → ℝ)
    (Xs' : Fin n → Float64Val) (s' : Float64Val),
    (∀ i, 0 ≤ Xs i) → (∀ i, (Xs' i).IsFin) → (∀ i, HasCount (ks i) (Xs i) (Xs' i).val) →
    OutsideFactsV3.IsSumTreeResult M Xs' s' → s'.IsFin →
    HasCount (Finset.univ.sup ks + (n - 1)) (∑ i, Xs i) s'.val) ∧
  (∀ (M : ArithModel) (k : ℕ) (X : ℝ) (X' : Float64Val),
    0 ≤ X → X'.IsFin → HasCount k X X'.val →
    (InNormRange (Real.sqrt X'.val) →
      HasCount ((k + 1) / 2 + 1) (Real.sqrt X) (M.sqrt_rn X').val) ∧
    (InNormRange (X'.val * X'.val) →
      HasCount (2 * k + 1) (X * X) (M.mul_rn X' X').val)) ∧
  (∀ (M : ArithModel) (L : ArithLibsV5) (site j k : ℕ) (X Y : ℝ) (X' Y' : Float64Val),
    HLib M L → 0 ≤ X → 0 ≤ Y → X'.IsFin → Y'.IsFin →
    HasCount j X X'.val → HasCount k Y Y'.val →
    (∀ p : ℕ, (p = 2 ∨ p = 3) →
      HasCount (p * k + 8) (X ^ p) (L.powIntHost site X'.val (p : ℤ))) ∧
    HasCount ((k + 1) / 2 + 8) (Real.sqrt X) (L.powHost site X'.val (1 / 2)) ∧
    HasCount (max j k + 8) (Real.sqrt (X ^ 2 + Y ^ 2)) (L.hypotHost site X'.val Y'.val)) ∧
  (∀ (n : ℕ), (n : ℝ) * u ≤ 1 / 10 ^ 3 →
    1 - (n : ℝ) * u ≤ (1 - u) ^ n ∧
    ((1 - u) ^ n)⁻¹ ≤ 1 + (n : ℝ) * u + 2 * (n : ℝ) ^ 2 * u ^ 2)

def RND_401 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (site k : ℕ) (X : ℝ) (X' : Float64Val),
    0 ≤ X → X'.IsFin → k ≤ 50000 → HasCount k X X'.val →
    (InNormRange (X'.val * (margin M).val) →
      (1 + (90070 - (k : ℝ)) * u) * X ≤ (M.mul_rn X' (margin M)).val ∧
      X ≤ (M.mul_rn X' (margin M)).val) ∧
    (InNormRange (X'.val / (margin M).val) →
      (M.div_rn X' (margin M)).val ≤ (1 - (90060 - (k : ℝ)) * u) * X ∧
      (M.div_rn X' (margin M)).val ≤ X) ∧
    (HLib M L → 1 + 180000 * u ≤ L.powIntHost site (margin M).val 2)

def RND_402 : Prop :=
  ∀ (M : ArithModel) (K : ℕ) (t : SignedTree),
    t.LeavesValid → t.AllFin M → t.maxDepthCount ≤ K → (K : ℝ) * u ≤ 1 / 10 ^ 3 →
    |(t.eval M).val - t.exactSum| ≤ (K : ℝ) * (1 + 3 * (K : ℝ) * u) * u * t.absSum

def RND_403 : Prop :=
  ∀ (M : ArithModel) (ts : List Float64Val) (taus : List ℝ),
    2 ≤ ts.length → ts.length ≤ 7 → LoweredAllFin M ts →
    NoUF1 ((c11 M).val * (ts.foldl (fun acc t => M.add_rn acc t.abs) float64Zero).val) →
    (lowered M ts).val ≤ (ts.map Float64Val.val).sum -
        90050 * u * (ts.map (fun t => |t.val|)).sum ∧
    (List.Forall₂ (fun t τ => t.val ≤ τ + 90000 * u * |t.val|) ts taus →
      (lowered M ts).val ≤ taus.sum)

def RND_404 : Prop :=
  (∀ (M : ArithModel) (L : ArithLibsV5) (site : ℕ), OutsideFactsV5 M L →
    (∀ a b : Float64Val, a.IsFin → b.IsFin →
      let res := M.mul_rn a b
      res.IsFin → ExamineNoEvent a b res .mul →
      (res.val = 0 ∧ (a.val = 0 ∨ b.val = 0)) ∨ tiny1000 ≤ |res.val|) ∧
    (∀ a b : Float64Val, a.IsFin →
      let res := M.div_rn a b
      res.IsFin → ExamineNoEvent a b res .div →
      (res.val = 0 ∧ a.val = 0) ∨ tiny1000 ≤ |res.val| ∨ ¬ b.IsFin) ∧
    (∀ a b : Float64Val, a.IsFin → b.IsFin → 0 ≤ a.val → (0 < a.val ∨ 0 < b.val) →
      let res := toFloat M (L.powHost site a.val b.val)
      res.IsFin → ExamineNoEvent a b res .pow →
      (res.val = 0 ∧ a.val = 0) ∨ tiny1000 ≤ |res.val|) ∧
    (∀ (a : Float64Val) (k : ℤ) (hk : IsFloat64 (k : ℝ)),
      a.IsFin → (a.val ≠ 0 ∨ 0 ≤ k) → |k| ≤ (2 : ℤ) ^ 53 →
      let res := toFloat M (L.powIntHost site a.val k)
      res.IsFin → ExamineNoEvent a (.finite (k : ℝ) hk) res .pow →
      (res.val = 0 ∧ a.val = 0) ∨ tiny1000 ≤ |res.val|) ∧
    (∀ a b : Float64Val, a.IsFin → b.IsFin →
      let res := toFloat M (L.hypotHost site a.val b.val)
      res.IsFin → ¬ (|res.val| < tiny1000 ∧ (a.val ≠ 0 ∨ b.val ≠ 0)) →
      (res.val = 0 ∧ a.val = 0 ∧ b.val = 0) ∨ tiny1000 ≤ |res.val|)) ∧
  (∀ (M : ArithModel) (operands : List (List Float64Val))
    (pick : Fin operands.length → Float64Val),
    (operands.length = 2 ∨ operands.length = 3) → SumOfProductsNoEvent M operands →
    (∀ i : Fin operands.length, pick i ∈ operands.get i) →
    (∀ i : Fin operands.length, (pick i).val ≠ 0) →
    (∀ S : Finset (Fin operands.length),
      tiny1000 * (1 - u) ^ 3 ≤ |∏ i ∈ S, (pick i).val|)) ∧
  (∀ (M : ArithModel) (x : ℝ),
    (x = 0 ∨ tiny1000 * (1 - 4 * u) ≤ |x|) → |x| ≤ omegaMax → |M.rn x - x| ≤ u * |x|) ∧
  (∀ (x : ℝ), (2 : ℝ) ^ (-1074 : ℤ) ≤ x → (2 : ℝ) ^ (-537 : ℤ) ≤ Real.sqrt x) ∧
  (∀ (M : ArithModel) (a b : Float64Val),
    a.IsFin → b.IsFin →
    (a.val ≠ 0 → b.val ≠ 0 → (M.mul_rn a b).IsFin →
      ExamineNoEvent a b (M.mul_rn a b) .mul →
      |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val|) ∧
    (a.val ≠ 0 → (M.div_rn a b).IsFin →
      ExamineNoEvent a b (M.div_rn a b) .div →
      |(M.div_rn a b).val - a.val / b.val| ≤ u * |a.val / b.val|))

def RND_405 : Prop :=
  (∀ (M : ArithModel) (x y : Float64Val),
    x.IsFin → y.IsFin → (M.sub_rn x y).IsFin →
    (0 ≤ (M.sub_rn x y).val ↔ y.val ≤ x.val) ∧
    (0 < (M.sub_rn x y).val ↔ y.val < x.val) ∧
    ((M.sub_rn x y).val = 0 ↔ x.val = y.val)) ∧
  (∀ (M : ArithModel) (dec : Float64Val → ℝ) (x : Float64Val),
    ReprRoundTrip M dec → x.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ |x.val| →
    |dec x - x.val| ≤ u * |x.val|)

def RND_406 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (d : ℕ) (c0 c1 a0 a1 : ℝ) (e0 e1 k0 k1 : Float64Val),
    OutsideFactsV5 M L → HLib M L → 1 ≤ d → IsFloat64 (d : ℝ) →
    e0.IsFin → e1.IsFin → 0 ≤ e0.val → 0 ≤ e1.val →
    k0.IsFin → k1.IsFin → k0.val < k1.val →
    |a0 - c0| ≤ e0.val → |a1 - c1| ≤ e1.val →
    let gap := M.sub_rn k1 k0
    let factor := M.div_rn (toFloat M (d : ℝ)) gap
    let diff := L.ldMul (L.ldSub a1 a0) (L.ldOfFloat64 factor.val)
    let res := differencedCoeff M L d a0 a1 e0 e1 k0 k1
    gap.IsFin → factor.IsFin → InNormRange ((d : ℝ) / gap.val) →
    LdInRange (a1 - a0) → LdInRange (L.ldSub a1 a0 * factor.val) →
    LdInRange (|a1| + |a0|) → NoUF1 |diff| →
    InNormRange (L.ldToFloat64 (L.ldAdd |a1| |a0|)) →
    InNormRange (L.ldToFloat64 |diff|) →
    InNormRange ((M.add_rn e1 e0).val * factor.val) →
    NoUF1 (pow2Neg51.val * (toFloat M (L.ldToFloat64 |diff|)).val) →
    NoUF1 ((M.add_rn (M.add_rn (M.mul_rn (M.add_rn e1 e0) factor)
      (M.mul_rn (M.mul_rn pow2Neg61 (toFloat M (L.ldToFloat64 (L.ldAdd |a1| |a0|)))) factor))
      (M.mul_rn pow2Neg51 (toFloat M (L.ldToFloat64 |diff|)))).val * (oneAdd1e12 M).val) →
    res.2.IsFin →
    |res.1 - (d : ℝ) / (k1.val - k0.val) * (c1 - c0)| ≤ res.2.val

def RND_407 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5)
    (siteTc siteXc siteTs siteXs siteTe siteXe siteH : ℕ) (dt dx : ℕ)
    (pT qT : Fin (dt + 1) → Fin (dt + 1) → ℤ)
    (pX qX : Fin (dx + 1) → Fin (dx + 1) → ℤ)
    (c a : Fin (dt + 1) → Fin (dx + 1) → ℝ)
    (err : Fin (dt + 1) → Fin (dx + 1) → Float64Val),
    OutsideFactsV5 M L → HLib M L → dt ≤ 12 → dx ≤ 12 →
    (∀ j i, 0 ≤ pT j i ∧ pT j i < (2 : ℤ) ^ 1023 ∧ 0 < qT j i ∧ qT j i < (2 : ℤ) ^ 1023) →
    (∀ n k, 0 ≤ pX n k ∧ pX n k < (2 : ℤ) ^ 1023 ∧ 0 < qX n k ∧ qX n k < (2 : ℤ) ^ 1023) →
    (∀ j, (∑ i, (pT j i : ℝ) / (qT j i : ℝ)) = 1) →
    (∀ n, (∑ k, (pX n k : ℝ) / (qX n k : ℝ)) = 1) →
    (∀ i k, (err i k).IsFin ∧ 0 ≤ (err i k).val ∧ |a i k - c i k| ≤ (err i k).val) →
    let wT j i := (pT j i : ℝ) / (qT j i : ℝ)
    let wX n k := (pX n k : ℝ) / (qX n k : ℝ)
    let Wt j i := bezierWeight M L (pT j i) (qT j i)
    let Wx n k := bezierWeight M L (pX n k) (qX n k)
    let coefR i k := toFloat M (L.ldToFloat64 (a i k))
    let errF i k := hullErrEntry M L (a i k) (err i k)
    let bern := onCellsComplex L siteTc siteXc Wt Wx (fun i k => (coefR i k, float64Zero))
    let sizeTab := onCellsReal L siteTs siteXs Wt Wx (fun i k => M.add_rn (coefR i k).abs (errF i k))
    let errTab := onCellsReal L siteTe siteXe Wt Wx errF
    let idx : List (Fin (dt + 1) × Fin (dx + 1)) :=
      (List.finRange (dt + 1)).flatMap fun j => (List.finRange (dx + 1)).map fun n => (j, n)
    let maxOf (g : Fin (dt + 1) × Fin (dx + 1) → Float64Val) : Float64Val :=
      idx.foldl (fun acc p => pyMax acc (g p)) (g (0, 0))
    let minOf (g : Fin (dt + 1) × Fin (dx + 1) → Float64Val) : Float64Val :=
      idx.foldl (fun acc p => pyMin acc (g p)) (g (0, 0))
    let rMax := maxOf (fun p => (bern p.1 p.2).1)
    let rMin := minOf (fun p => (bern p.1 p.2).1)
    let radR := M.mul_rn (M.sub_rn rMax rMin) halfF
    let iMax := maxOf (fun p => (bern p.1 p.2).2)
    let iMin := minOf (fun p => (bern p.1 p.2).2)
    let radI := M.mul_rn (M.sub_rn iMax iMin) halfF
    let rad0 := match radR, radI with
      | .finite x _, .finite y _ => toFloat M (L.hypotHost siteH x y)
      | .nan, _ | _, .nan => .nan
      | _, _ => .posInf
    let size := maxOf (fun p => sizeTab p.1 p.2)
    let coefErr := maxOf (fun p => errTab p.1 p.2)
    let h := bernsteinHull M L siteTc siteXc siteTs siteXs siteTe siteXe siteH Wt Wx coefR errF
    let S := (Finset.univ.image fun p : Fin (dt + 1) × Fin (dx + 1) =>
      ∑ i, ∑ k, wT p.1 i * wX p.2 k * (|(coefR i k).val| + (errF i k).val)).max'
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (0, 0))⟩
    let isRangeVal (y : ℝ) : Prop :=
      ∃ lam : Fin (dt + 1) × Fin (dx + 1) → ℝ, (∀ p, 0 ≤ lam p) ∧ (∑ p, lam p) = 1 ∧
        y = ∑ p, lam p * ∑ i, ∑ k, wT p.1 i * wX p.2 k * c i k
    (∀ j i, (Wt j i).IsFin ∧ NoUF1 (L.flintIntToFloat (pT j i) / L.flintIntToFloat (qT j i))) →
    (∀ n k, (Wx n k).IsFin ∧ NoUF1 (L.flintIntToFloat (pX n k) / L.flintIntToFloat (qX n k))) →
    (∀ i k, (coefR i k).IsFin ∧ (errF i k).IsFin ∧ NoUF1 (a i k) ∧
      NoUF1 (ulp52.val * (toFloat M (L.ldToFloat64 |a i k|)).val)) →
    OnCellsComplexRealOk M L siteTc siteXc Wt Wx coefR →
    OnCellsRealOk M L siteTs siteXs Wt Wx (fun i k => M.add_rn (coefR i k).abs (errF i k)) →
    OnCellsRealOk M L siteTe siteXe Wt Wx errF →
    NoUF1 (rad0.val * (oneAdd1e12 M).val) →
    NoUF1 (coefErr.val * (oneAdd1e12 M).val) →
    NoUF1 ((c13 M).val * size.val) →
    h.re.IsFin → h.im.IsFin → h.rad.IsFin →
    h.im.val = 0 ∧
    (∀ y, isRangeVal y → |y - h.re.val| + 850 * u * S ≤ h.rad.val) ∧
    (∀ y, isRangeVal y → |y| ≤ (1 + 3 * u) * S) ∧
    |h.re.val| ≤ (1 + 50 * u) * S ∧ h.rad.val ≤ (2 + 1 / 10 ^ 10) * S

def RND_408 : Prop :=
  ∀ (M : ArithModel) (v : CMidRad) (S fVal : ℝ),
    0 ≤ S → v.re.IsFin → v.im.IsFin → v.rad.IsFin → 0 ≤ v.rad.val → v.im.val = 0 →
    |fVal - v.re.val| + 850 * u * S ≤ v.rad.val →
    |v.re.val| ≤ (1 + 50 * u) * S → v.rad.val ≤ (2 + 1 / 10 ^ 10) * S →
    (M.add_rn v.re v.rad).IsFin → (M.sub_rn v.re v.rad).IsFin →
    (realUpper M v).IsFin → (realLower M v).IsFin →
    NoUF1 ((M.add_rn v.re v.rad).val * (oneAdd1e15 M).val) →
    fVal + 800 * u * S ≤ (realUpper M v).val ∧
    (realLower M v).val ≤ fVal - 800 * u * S ∧
    |(realUpper M v).val| ≤ (31 / 10) * S + 2 / 10 ^ 300 ∧
    |(realLower M v).val| ≤ (31 / 10) * S + 2 / 10 ^ 300

def RND_409 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (a b : MidRad) (c : CMidRad) (x y : ℝ) (z : ℂ),
    HLib M L → a.Contains x → b.Contains y →
    c.re.IsFin → c.im.IsFin → c.rad.IsFin → 0 ≤ c.rad.val →
    ‖z - (⟨c.re.val, c.im.val⟩ : ℂ)‖ ≤ c.rad.val →
    (MidAddOk M a b → (a.add M b).Contains (x + y)) ∧
    (MidSubOk M a b → (a.sub M b).Contains (x - y)) ∧
    (MidMulOk M a b → (a.mul M b).Contains (x * y)) ∧
    (MidUpperOk M a →
      (1 + 28 * u) * (|a.mid.val| + a.rad.val) ≤ (a.upper M).val ∧
      (1 + 28 * u) * |x| ≤ (a.upper M).val) ∧
    ((c.upper M L site).IsFin →
      NoUF1 ((M.add_rn (cabsHypot M L site c.re c.im) c.rad).val * (M.add_rn float64One eps4).val) →
      (1 + 21 * u) * (‖(⟨c.re.val, c.im.val⟩ : ℂ)‖ + c.rad.val) ≤ (c.upper M L site).val) ∧
    (MidRad.plain a.mid).Contains a.mid.val

def RND_410 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (tLo tUp xLo xUp : Float64Val)
    (mT rT mS rS mX rX mQ rQ : ℝ),
    HLib M L →
    tLo.IsFin → tUp.IsFin → xLo.IsFin → xUp.IsFin →
    0 ≤ tLo.val → tLo.val < tUp.val → tUp.val ≤ 1 →
    0 ≤ xLo.val → xLo.val < xUp.val → xUp.val ≤ 1 →
    0 ≤ rT → 0 ≤ rS → 0 ≤ rX → 0 ≤ rQ →
    (∀ t ∈ Set.Icc tLo.val tUp.val, |t - mT| ≤ rT ∧ |(1 - t) - mS| ≤ rS) →
    (∀ x ∈ Set.Icc xLo.val xUp.val, |x - mX| ≤ rX ∧ |(1 - x ^ 2) - mQ| ≤ rQ) →
    let bT := fromBall M L mT rT
    let bS := fromBall M L mS rS
    let bX := fromBall M L mX rX
    let bQ := fromBall M L mQ rQ
    let bQr := meshQ M bQ
    bT.mid.IsFin → bT.rad.IsFin → bS.mid.IsFin → bS.rad.IsFin →
    bX.mid.IsFin → bX.rad.IsFin → bQ.mid.IsFin → bQ.rad.IsFin →
    bQr.mid.IsFin → bQr.rad.IsFin →
    (∀ t ∈ Set.Icc tLo.val tUp.val, bT.Contains t ∧ bS.Contains (1 - t)) ∧
    (∀ x ∈ Set.Icc xLo.val xUp.val, bX.Contains x ∧ bQ.Contains (1 - x ^ 2) ∧
      bQr.Contains (Real.sqrt (1 - x ^ 2))) ∧
    (0 < tLo.val → (inverseT M tLo).IsFin → NoUF1 (1 / tLo.val) →
      (1 + 7 * u) / tLo.val ≤ (inverseT M tLo).val ∧
      (∀ t ∈ Set.Icc tLo.val tUp.val, (1 + 7 * u) / t ≤ (inverseT M tLo).val)) ∧
    (tLo.val = 0 → inverseT M tLo = float64Zero)

def RND_411 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (siteH e1 : ℕ)
    (D00 D01 D02 D10 D11 D20 t s x q Q : MidRad)
    (tLo tUp tStar mixedBd : Float64Val)
    (E Ex Et Exx Etx Ett tv xv : ℝ),
    HLib M L → (e1 = 1 ∨ e1 = 2) →
    tLo.IsFin → tUp.IsFin → tStar.IsFin →
    0 ≤ tLo.val → tLo.val ≤ tv → tv ≤ tUp.val → tUp.val ≤ 1 → 0 < tv →
    D00.Contains E → D01.Contains Ex → D02.Contains Exx →
    D10.Contains Et → D11.Contains Etx → D20.Contains Ett →
    t.Contains tv → s.Contains (1 - tv) → x.Contains xv →
    q.Contains (1 - xv ^ 2) → Q.Contains (Real.sqrt (1 - xv ^ 2)) →
    ((tLo.val = 0 → (1 + 21 * u) * |Ex / tv| ≤ mixedBd.val) →
      (0 < tLo.val → (1 + 7 * u) / tLo.val ≤ (inverseT M tLo).val) →
      DecayingOk M L siteH e1 D00 D01 D10 s Q tLo mixedBd →
      Real.sqrt (((1 - tv) * Et - (e1 : ℝ) * E) ^ 2 + (1 - xv ^ 2) * (Ex / tv) ^ 2) ≤
        (decayingGradBound M L siteH e1 D00 D01 D10 s Q tLo mixedBd).val) ∧
    (tLo.val < tUp.val → 0 < tStar.val → (tUp.val ≤ tStar.val ∨ tStar.val ≤ tLo.val) →
      (0 < tLo.val → (inverseT M tLo).IsFin ∧ (1 + 7 * u) / tLo.val ≤ (inverseT M tLo).val) →
      AngularOk M L D01 D02 D10 D11 D20 t s x q Q tLo tUp tStar →
      let rf := tv * (1 - tv) * Et
      let hRR := tv * (1 - tv) * ((1 - 2 * tv) * Et + tv * (1 - tv) * Ett) - rf
      let hRT := Real.sqrt (1 - xv ^ 2) * (tv * (1 - tv) * Etx - Ex)
      let hTT := (1 - xv ^ 2) * Exx - xv * Ex + rf
      let hPP := rf - xv * Ex
      let mean := (hRR + hTT) / 2
      let spread := Real.sqrt (((hRR - hTT) / 2) ^ 2 + hRT ^ 2)
      let d2 := max (|mean| + spread) |hPP| / tLo.val ^ 2
      (tUp.val ≤ tStar.val →
        angularD2Bound M L D01 D02 D10 D11 D20 t s x q Q tLo tUp tStar = float64Zero) ∧
      (tStar.val ≤ tLo.val →
        (1 + 100 * u) * d2 ≤
          (angularD2Bound M L D01 D02 D10 D11 D20 t s x q Q tLo tUp tStar).val))

def RND_412 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (site N m : ℕ) (hN : 0 < N)
    (counts vals : Fin N → Float64Val)
    (vPot aLo aPot aHi L0 tLo tUp : Float64Val),
    OutsideFactsV5 M L → HLib M L → N ≤ 1200 →
    (∀ i, (counts i).IsFin ∧ 0 ≤ (counts i).val ∧ (vals i).IsFin ∧ 0 ≤ (vals i).val) →
    vPot.IsFin → 0 ≤ vPot.val → aLo.IsFin → aPot.IsFin → aHi.IsFin →
    0 < aLo.val → aLo.val ≤ aPot.val → aPot.val ≤ aHi.val →
    L0.IsFin → 0 ≤ L0.val → tLo.IsFin → tUp.IsFin →
    0 ≤ tLo.val → tLo.val ≤ tUp.val → tUp.val ≤ 1 →
    IsFloat64 (m : ℝ) →
    ((gradedSum M L site hN counts vals).IsFin →
      (∃ t : DotTree, (OutsideFactsV2.leafPairs t).Perm (List.ofFn fun i => (counts i, vals i)) ∧
        L.matmulRealEntry site hN counts vals = t.evalRN M ∧ DotAllFin M t ∧ DotNoUF t) →
      NoUF1 ((L.matmulRealEntry site hN counts vals).val * (margin M).val) →
      (1 + 88000 * u) * (∑ i, (counts i).val * (vals i).val) ≤
        (gradedSum M L site hN counts vals).val) ∧
    ((frameBound M vPot aLo aPot aHi L0).IsFin →
      let d := pyMax (M.sub_rn aHi aPot) (M.sub_rn aPot aLo)
      (M.sub_rn aHi aPot).IsFin → (M.sub_rn aPot aLo).IsFin →
      NoUF1 (d.val * L0.val) → NoUF1 ((M.mul_rn d L0).val * (margin M).val) →
      (1 - u) * (vPot.val + max (aHi.val - aPot.val) (aPot.val - aLo.val) * L0.val) ≤
        (frameBound M vPot aLo aPot aHi L0).val) ∧
    ((omega1Bound M m aLo).IsFin →
      NoUF1 ((m : ℝ) * aLo.val) → NoUF1 ((M.mul_rn (toFloat M (m : ℝ)) aLo).val / (margin M).val) →
      (omega1Bound M m aLo).val ≤ (1 - 90000 * u) * ((m : ℝ) * aLo.val)) ∧
    ((aUpBound M aHi).IsFin → NoUF1 (aHi.val * (margin M).val) →
      (1 + 90000 * u) * aHi.val ≤ (aUpBound M aHi).val) ∧
    (let f := tailFactors M L tLo tUp L0
     f.1.IsFin ∧ f.2.1.IsFin ∧ f.2.2.1.IsFin ∧ f.2.2.2.IsFin →
     IsFloat64 (L.powIntHost Rnd5a.pySite L0.val 2) →
     HasCount 1 (1 - tLo.val) f.1.val ∧
     HasCount 1 (1 - tUp.val) f.2.1.val ∧
     (0 < tLo.val → NoUF1 (1 / tLo.val) → HasCount 1 (1 / tLo.val) f.2.2.1.val) ∧
     (tLo.val = 0 → f.2.2.1 = float64Zero) ∧
     HasCount 8 (L0.val ^ 2) f.2.2.2.val)

end NSOrbit
