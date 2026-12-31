import NSOrbit.Statements.Rnd2aDefsA
import NSOrbit.Statements.Rnd2aDefsB
import NSOrbit.Statements.Rnd2aDefsB2
import NSOrbit.Statements.Rnd2aDefsC

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs

namespace NSOrbit

namespace Rnd2aB

noncomputable def hermForm (M : ℕ → ℕ → ℂ) (x : ℕ → ℂ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, starRingEnd ℂ (x i) * M i j * x j).re

noncomputable def factorEntry (cx : Bool) (F : PairMat) (k i j : ℕ) : ℂ :=
  if j < k then entryValue cx (F.entry i j) else 0

noncomputable def posFrontE (M : ArithModel) (Lb : ArithLibsV5) (I : FrontInput) (i j : ℕ) : ℂ :=
  (I.V0 M Lb).herm I.cx i j -
    (∑ c ∈ Finset.range I.k,
      factorEntry I.cx (I.F M Lb) I.k i c * starRingEnd ℂ (factorEntry I.cx (I.F M Lb) I.k j c)) -
    (if I.k ≤ i ∧ I.k ≤ j then (I.S0 M Lb).herm I.cx i j else 0)

noncomputable def denseFrontE (M : ArithModel) (Lb : ArithLibsV5) (I : DenseInput)
    (De : ℕ → ℝ) (i j : ℕ) : ℂ :=
  let d (t : ℕ) : ℂ := ((2 : ℝ) ^ (-(I.expo M Lb t)) : ℂ)
  d i * (assembledExact I.cx I.parts (I.pe M) i j -
      if i = j then (pendingExact I.parts (I.pe M) i : ℂ) else 0) * d j -
    (if i = j then (De i : ℂ) else 0) -
    (if i = j ∧ i < I.k then (I.delta.val : ℂ) else 0) -
    (∑ c ∈ Finset.range I.k,
      (I.sign c : ℂ) * factorEntry I.cx (I.F M Lb) I.k i c *
        starRingEnd ℂ (factorEntry I.cx (I.F M Lb) I.k j c)) -
    (if I.k ≤ i ∧ I.k ≤ j then (I.C M Lb).herm I.cx i j else 0)

noncomputable def packedFrontE (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput)
    (De : ℕ → ℝ) (i j : ℕ) : ℂ :=
  let parts := I.forms.map FrontPart.form
  let pl (t : ℕ) : ℝ := pendingExact parts (I.e M) t
  let deltaEff (t : ℕ) : ℝ := (I.shift M t).val - pl t
  assembledExact I.cx parts (I.e M) i j -
    (if i = j then (pl i : ℂ) else 0) -
    (if i = j then (De i : ℂ) else 0) -
    (if i = j ∧ i < I.k then (deltaEff i : ℂ) else 0) -
    (∑ c ∈ Finset.range I.k,
      (I.sign c : ℂ) * factorEntry I.cx (I.F M Lb) I.k i c *
        starRingEnd ℂ (factorEntry I.cx (I.F M Lb) I.k j c)) -
    (if I.k ≤ i ∧ I.k ≤ j then (I.C M Lb).herm I.cx i j else 0)

end Rnd2aB

def RND_113 : Prop :=
  ∀ (M : ArithModel) (strict high : Bool) (E : ℤ) (x : Float64Val),
    x.IsFin → ScaleNoReport M strict high E x →
    let y := scalePow2 M E x
    |E| ≤ 900 ∧ y.IsFin ∧
      (y.val = x.val * (2 : ℝ) ^ E ∨
        (strict = false ∧ (-400 : ℤ) ≤ E ∧
          |y.val| ≤ 1 / (10 : ℝ) ^ (290 : ℕ) ∧
          |y.val - x.val * (2 : ℝ) ^ E| ≤ (2 : ℝ) ^ (-1075 : ℤ)))

def RND_114 : Prop :=
  ∀ (M : ArithModel) (h l x y : Float64Val),
    h.IsFin → l.IsFin → x.IsFin → y.IsFin →
    |l.val| ≤ u * |h.val| → |y.val| ≤ u * |x.val| →
    let out := extendAdd M h l x y
    out.1.IsFin → out.2.IsFin →
    |out.1.val + out.2.val - (h.val + l.val + x.val + y.val)| ≤
        3 * u ^ 2 * (1 + 2 * u) * (|h.val| + |x.val|) ∧
      |out.2.val| ≤ u * |out.1.val|

def RND_115 : Prop :=
  ∀ (M : ArithModel) (e : PosExpr),
    e.ops ≤ 2 ^ 21 → e.Regular M →
    ((e.eval M).val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ (e.eval M).val) →
    let out := M.mul_rn (e.eval M) sumFactor
    out.IsFin →
    (1 + (2 : ℝ) ^ (-31 : ℤ)) * e.exact ≤ out.val

def RND_116 : Prop :=
  ∀ (R : ℕ) (h l : Fin (R + 1) → Fin 2 → ℝ) (Z : Fin R → ℂ),
    1 ≤ R → R ≤ 2 ^ 24 →
    let V (k : Fin (R + 1)) : ℂ := ⟨h k 0 + l k 0, h k 1 + l k 1⟩
    let b0 : ℝ := |h 0 0| + |l 0 0| + |h 0 1| + |l 0 1|
    (∀ r : Fin R, ‖Z r‖ ≤ 1) →
    (∀ (r : Fin R) (c : Fin 2),
      let z : ℝ := if c = 0 then (Z r).re else (Z r).im
      let A : ℝ := (201 / 100 : ℝ) * |z| + |h r.castSucc c| + |l r.castSucc c|
      |(h r.succ c + l r.succ c) - ((h r.castSucc c + l r.castSucc c) - z)| ≤
          (6 / 5 : ℝ) * u ^ 2 * |h r.succ c| + (2 : ℝ) ^ (-151 : ℤ) * A ∧
        |l r.succ c| ≤ u * |h r.succ c|) →
    (∑ r : Fin R, ‖V r.succ - (V r.castSucc - Z r)‖) ≤
      (5 / 4 : ℝ) * u ^ 2 * ((R : ℝ) * b0 + (R : ℝ) * ((R : ℝ) + 1) / 2)

def RND_117 : Prop :=
  (∀ (cut : Cut) (block fuel c0 c1 c : ℕ),
    0 < block → c0 ≤ c → c < c1 → c1 - c0 ≤ fuel →
    1 ≤ (piecesOf cut block fuel c0 c1 c).length ∧
      (piecesOf cut block fuel c0 c1 c).length ≤ roundsOf cut block fuel c0 c1) ∧
  (∀ (M : ArithModel) (I : FrontInput),
    1 ≤ I.k → I.k ≤ I.n → 0 < I.block →
    (∀ j < I.k,
      1 ≤ (piecesOf (I.elim M).cut I.block I.k 0 I.k j).length ∧
        (piecesOf (I.elim M).cut I.block I.k 0 I.k j).length ≤ I.rounds M) ∧
    (I.k < I.n → 1 ≤ (I.piecesRR M).length ∧ (I.piecesRR M).length ≤ I.rounds M)) ∧
  (∀ (M : ArithModel) (I : DenseInput),
    1 ≤ I.k → I.k ≤ I.n → 0 < I.block →
    (∀ j < I.k,
      1 ≤ (piecesOf cutFC I.block I.k 0 I.k j).length ∧
        (piecesOf cutFC I.block I.k 0 I.k j).length ≤ I.rounds M) ∧
    (I.k < I.n → 1 ≤ (I.piecesRR M).length ∧ (I.piecesRR M).length ≤ I.rounds M))

def RND_118 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (I : FrontInput),
    OutsideFactsV5 M Lb → I.Require → I.NoReport M Lb →
    I.bits = 90 → I.nAdd = 0 →
    (∀ i < I.n, (I.rowBound M Lb i).IsFin) →
    ∀ i < I.n,
      (∑ j ∈ Finset.range I.n, ‖Rnd2aB.posFrontE M Lb I i j‖) + 4 * (I.n : ℝ) * u ^ 2 ≤
        (I.rowBound M Lb i).val

def RND_119 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (I : FrontInput),
    OutsideFactsV5 M Lb → I.Require → I.NoReport M Lb → I.Accepted M Lb →
    I.bits = 90 → I.nAdd = 0 →
    let S' (a b : ℕ) : ℂ := (I.result M Lb).herm I.cx (I.k + a) (I.k + b)
    (∀ x : ℕ → ℂ,
      2 * (I.n : ℝ) * u ^ 2 *
          (∑ i ∈ Finset.range I.k, (4 : ℝ) ^ (I.e M Lb i) * ‖x i‖ ^ 2) +
        Rnd2aB.hermForm S' (fun a => x (I.k + a)) (I.n - I.k) ≤
      Rnd2aB.hermForm (I.A.herm I.cx) x I.n) ∧
    (∀ x : ℕ → ℂ, (∀ i, I.k ≤ i → x i = 0) → (∃ i < I.k, x i ≠ 0) →
      0 < Rnd2aB.hermForm (I.A.herm I.cx) x I.n)

def RND_120 : Prop :=
  ∀ (M : ArithModel) (cx : Bool) (n : ℕ) (parts : List FrontPart) (pe : ℕ → ℤ),
    PartsNoReport M cx parts pe → PartsOK cx n parts →
    (∀ i < n, (-149 : ℤ) ≤ pe i) →
    (∀ i < n,
      (assembleMax M cx parts pe 0 n i float64Zero).IsFin ∧
        (assembleMax M cx parts pe 0 n i float64Zero).val ≤ omegaMax / 2) →
    ∀ i j, j ≤ i → i < n →
      ‖(assembled M cx parts pe).herm cx i j - assembledExact cx parts pe i j‖ ≤
        3 * u ^ 2 * (1 + 4 * u) * (parts.length : ℝ) *
          (assembleMax M cx parts pe 0 n i float64Zero).val

def RND_121 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (I : DenseInput) (denseLimit site : ℕ),
    OutsideFactsV5 M Lb → I.Require denseLimit → I.NoReport M Lb → I.Accepted M Lb site →
    I.bits = 90 → I.nParts' ≤ 2 ^ 20 →
    (∀ i < I.n, (-149 : ℤ) ≤ I.pe M i) →
    (∀ i < I.n, (I.amax M i).IsFin ∧ (I.amax M i).val ≤ omegaMax / 2) →
    (formsOf I.parts ≠ [] → ∀ i < I.n,
      (pendingSurplus M (formsOf I.parts) (I.pe M) i).IsFin ∧
        pendingExact I.parts (I.pe M) i ≤ (pendingSurplus M (formsOf I.parts) (I.pe M) i).val) →
    ∃ De : ℕ → ℝ,
      (∀ i < I.n, 0 ≤ De i) ∧
      ∀ i < I.n,
        ∑ j ∈ Finset.range I.n, ‖Rnd2aB.denseFrontE M Lb I De i j‖ ≤ (I.sur M Lb site i).val

def RND_122 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (I : DenseInput) (site : ℕ),
    OutsideFactsV5 M Lb → I.k = 0 → I.n ≤ 2 ^ 21 → I.nParts' ≤ 2 ^ 20 →
    PartsOK I.cx I.n I.parts → PartsNoReport M I.cx I.parts (I.pe M) →
    (∀ i < I.n, (-149 : ℤ) ≤ I.pe M i) →
    (∀ i < I.n, (I.amax M i).IsFin ∧ (I.amax M i).val ≤ omegaMax / 2) →
    (∀ i j, j ≤ i → i < I.n → ∀ c < nParts I.cx,
      ((I.start M Lb).hi i j c).IsFin ∧ ((I.start M Lb).lo i j c).IsFin) →
    (∀ i < I.n, (I.surKept M Lb site i).IsFin) →
    (formsOf I.parts ≠ [] → ∀ i < I.n,
      (pendingSurplus M (formsOf I.parts) (I.pe M) i).IsFin ∧
        pendingExact I.parts (I.pe M) i ≤ (pendingSurplus M (formsOf I.parts) (I.pe M) i).val) →
    ∃ De : ℕ → ℝ,
      (∀ i < I.n, 0 ≤ De i) ∧
      ∀ i < I.n,
        ∑ j ∈ Finset.range I.n,
          ‖(assembledExact I.cx I.parts (I.pe M) i j -
              if i = j then (pendingExact I.parts (I.pe M) i : ℂ) else 0) -
            (if i = j then (De i : ℂ) else 0) - (I.start M Lb).herm I.cx i j‖ ≤
          (I.surKept M Lb site i).val + (2 : ℝ) ^ (-1073 : ℤ)

def RND_123 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site : ℕ),
    OutsideFactsV5 M Lb → I.Require → I.NoReport M Lb → I.ExponentsRight M →
    I.Accepted M Lb site → I.bits = 90 →
    I.forms.length ≤ 2 ^ 20 → I.n ≤ 2 ^ 21 →
    I.delta.IsFin → 0 ≤ I.delta.val → I.delta.val ≤ 1 →
    (∀ i < I.n,
      let pl := pendingExact (I.forms.map FrontPart.form) (I.e M) i
      if i < I.k then (I.pending1 M i).IsFin ∧ pl ≤ (I.pending1 M i).val
      else (I.pending M i).IsFin ∧ pl ≤ (I.pending M i).val) →
    ∃ De : ℕ → ℝ,
      (∀ i < I.n, 0 ≤ De i) ∧
      ∀ i < I.n,
        (∑ j ∈ Finset.range I.n, ‖Rnd2aB.packedFrontE M Lb I De i j‖) +
            40 * (I.n : ℝ) * u ^ 2 ≤
          (I.sur M Lb site i).val

def RND_124 : Prop :=
  ∀ {Parts Result : Type} (M : ArithModel) (delta : Float64Val)
    (body : FrontState Parts → Attempt → Except FaultKind Result × (ℕ × ℕ))
    (fuel : ℕ) (st0 stf : FrontState Parts) (m0 : ℤ) (af : Attempt) (res : Result),
    delta.IsFin → 0 ≤ delta.val → delta.val ≤ (10 : ℝ) ^ (290 : ℕ) →
    attempts M delta body fuel st0 ⟨delta, m0⟩ = some (stf, af, res) →
    stf.parts = st0.parts ∧
      (stf = st0 ∨ stf.words = (0, 0)) ∧
      (∃ w, body stf af = (.ok res, w)) ∧
      (af.shift = delta ∨
        af.shift = M.mul_rn delta (f64 100) ∨
        af.shift = M.mul_rn (M.mul_rn delta (f64 100)) (f64 100))

example : Rnd2aB.hermForm (fun i j => if i = j then (1 : ℂ) else 0) (fun _ => (1 : ℂ)) 2 = 2 := by
  unfold Rnd2aB.hermForm
  rw [Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

example (M : ArithModel) :
    attempts M float64One (fun _ a => if a.shift = float64One then (.error .surplus, (1, 1)) else (.ok (42 : ℕ), (0, 0)))
      2 ⟨(), (3, 4)⟩ ⟨float64One, 1⟩ =
    some (⟨(), (0, 0)⟩, ⟨M.mul_rn float64One (f64 100), 1⟩, 42) := by
  have h1000 : IsFloat64 (1000 : ℝ) :=
    ⟨⟨1000, 0, by norm_num, by norm_num, by norm_num⟩,
      (by norm_num : |(1000 : ℝ)| ≤ |(2 : ℝ) ^ (10 : ℤ)|).trans
        (RoundingBallsAux.isFloat64_zpow 10 (by norm_num) (by norm_num)).2⟩
  have h100 : IsFloat64 (100 : ℝ) :=
    ⟨⟨100, 0, by norm_num, by norm_num, by norm_num⟩,
      (by norm_num : |(100 : ℝ)| ≤ |(2 : ℝ) ^ (7 : ℤ)|).trans
        (RoundingBallsAux.isFloat64_zpow 7 (by norm_num) (by norm_num)).2⟩
  have hlit : lit M 1000 = .finite 1000 h1000 := by
    have hr := M.rn_nearest 1000 1000 h1000.1; simp only [sub_self, abs_zero] at hr
    have heq : M.rn 1000 = 1000 := sub_eq_zero.mp (abs_nonpos_iff.mp hr)
    unfold lit roundRNVal; rw [dif_pos (heq.symm ▸ h1000.2)]; congr 1
  have hf100 : f64 100 = .finite 100 h100 := by unfold f64; rw [dif_pos h100]
  have hm1000 : M.mul_rn (.finite 1000 h1000) float64One = .finite 1000 h1000 := by
    rw [M.mul_rn_eq]; dsimp only [ieeeMul, float64One]; rw [mul_one]
    have hr := M.rn_nearest 1000 1000 h1000.1; simp only [sub_self, abs_zero] at hr
    have heq : M.rn 1000 = 1000 := sub_eq_zero.mp (abs_nonpos_iff.mp hr)
    unfold roundRNVal; rw [dif_pos (heq.symm ▸ h1000.2)]; congr 1
  have hm100 : M.mul_rn float64One (.finite 100 h100) = .finite 100 h100 := by
    rw [M.mul_rn_eq]; dsimp only [ieeeMul, float64One]; rw [one_mul]
    have hr := M.rn_nearest 100 100 h100.1; simp only [sub_self, abs_zero] at hr
    have heq : M.rn 100 = 100 := sub_eq_zero.mp (abs_nonpos_iff.mp hr)
    unfold roundRNVal; rw [dif_pos (heq.symm ▸ h100.2)]; congr 1
  simp only [attempts, if_true, nextAttempt, hlit, hm1000, hf100, hm100,
    show fLt float64One (.finite 1000 h1000) by simp [fLt, float64One],
    and_self, show (1 : ℤ) - 3 + 3 = 1 by norm_num]
  rw [if_neg (by intro h; have := congrArg Float64Val.val h; norm_num [float64One, Float64Val.val] at this)]

end NSOrbit
