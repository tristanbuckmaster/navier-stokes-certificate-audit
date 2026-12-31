import NSOrbit.Statements.Rnd2bDefsA
import NSOrbit.Statements.Rnd2bDefsB

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2bDefs

namespace NSOrbit

namespace Rnd2bC

def SumExactNoOv (M : ArithModel) (a b : Float64Val) : Prop :=
  let s := M.add_rn a b
  let bv := M.sub_rn s a
  let av := M.sub_rn s bv
  s.IsFin ∧ bv.IsFin ∧ av.IsFin ∧ (M.sub_rn a av).IsFin ∧ (M.sub_rn b bv).IsFin ∧
    (M.add_rn (M.sub_rn a av) (M.sub_rn b bv)).IsFin

def ExtendAddNoOv (M : ArithModel) (h l x y : Float64Val) : Prop :=
  let se := sumExact M h x
  let tr := sumExact M l y
  let e1 := M.add_rn se.2 tr.1
  let se' := sumExact M se.1 e1
  let e3 := M.add_rn se'.2 tr.2
  SumExactNoOv M h x ∧ SumExactNoOv M l y ∧ e1.IsFin ∧
    SumExactNoOv M se.1 e1 ∧ e3.IsFin ∧ SumExactNoOv M se'.1 e3

def IsStoredFormExpo (M : ArithModel) : StoredFormKind → (ℕ → ℤ) → Prop
  | .base expo0, expo => expo = expo0 ∧ ∀ i, -149 ≤ expo0 i
  | .relabel src, expo =>
      ∃ srcExpo, IsStoredFormExpo M src srcExpo ∧ ∀ i, ∃ j, srcExpo j ≤ expo i
  | .realOf src, expo =>
      ∃ srcExpo, IsStoredFormExpo M src srcExpo ∧ ∀ i, ∃ j, srcExpo j + 1 ≤ expo i
  | .ties parts, expo =>
      ∀ i, 0 ≤ expo i ∨
        ∃ p : {q // q ∈ parts},
          ∃ pExpo, IsStoredFormExpo M p.val pExpo ∧ ∃ j, pExpo j ≤ expo i
  | .largeFrontOut parts, expo =>
      ∀ i, 0 ≤ expo i ∨
        ∃ p : {q // q ∈ parts},
          ∃ (pExpo : ℕ → ℤ) (rowmax : Float64Val) (top e2 : ℤ),
            IsStoredFormExpo M p.val pExpo ∧
            ∃ j, rowmax.IsFin ∧ (2 : ℝ) ^ (-92 : ℤ) ≤ rowmax.val ∧
              (M.mul_rn rowmax (f64 (1 + (2 : ℝ) ^ (-9 : ℤ)))).IsFin ∧
              provisionalTop M (pExpo j) rowmax ≤ top ∧ 0 ≤ e2 ∧ top + e2 ≤ expo i
termination_by S _ => sizeOf S
decreasing_by
  · simp_wf
  · simp_wf
  · simp_wf; have hlt := List.sizeOf_lt_of_mem p.property; simp +arith at hlt ⊢; omega
  · simp_wf; have hlt := List.sizeOf_lt_of_mem p.property; simp +arith at hlt ⊢; omega

noncomputable def cell55f {nZ nY nU : ℕ} (c : FreqBlockCell55 nZ nY nU) (z y u : ℕ → ℂ) : ℝ :=
  let E (a l : ℕ) : ℂ := c.E0 a l + (c.Om a : ℂ) * c.E1 a l
  let C (a j : ℕ) : ℂ := c.C0 a j + (c.Om a : ℂ) * c.C1 a j
  formVal nZ c.A z + formVal nY c.H y +
    2 * (∑ l ∈ Finset.range nY, (starRingEnd ℂ) (y l) *
      ((∑ j ∈ Finset.range nZ, c.B l j * z j) +
       (∑ a ∈ Finset.range nU, (starRingEnd ℂ) (E a l) * u a))).re +
    2 * (∑ a ∈ Finset.range nU, (starRingEnd ℂ) (u a) *
      (∑ j ∈ Finset.range nZ, C a j * z j)).re -
    formVal nU c.W0 u

def applyWordOp (w : ℕ) : WordWriteOp → ℕ
  | .atomicOr bit => w ||| 2 ^ bit
  | .rmwRP390 true => w
  | .rmwRP390 false => w ||| 16
  | .resetZero => 0

noncomputable def runWord (target : FaultWord) (w0 : ℕ) (evs : List FaultEvent) : ℕ :=
  evs.foldl (fun w ev => if ev.word = target then applyWordOp w ev.op else w) w0

noncomputable def cardRank {k G : ℕ} (owner : Fin k → Fin G) (j : Fin k) : ℕ :=
  ((List.finRange k).filter (fun i => decide (i.val < j.val ∧ owner i = owner j))).length

def rowIntEntry (cx conj : Bool) (n : ℕ → ℤ) (a : ℕ) (c : Bool) : ℤ :=
  if cx then
    if c then (if conj then -n (2 * a + 1) else n (2 * a + 1)) else n (2 * a)
  else if c then 0 else n a

def dotIntPart (nU : ℕ) (f g : ℕ → Bool → ℤ) (wantIm : Bool) : ℤ :=
  ∑ a ∈ Finset.range nU,
    if wantIm then f a false * g a true + f a true * g a false
    else f a false * g a false - f a true * g a true

end Rnd2bC

open Rnd2bC

def RND_170 : Prop :=
  ∀ (M : ArithModel) (g : ℤ) (h l x y : Float64Val),
    ExtendAddHyp g h l x y → ExtendAddNoOv M h l x y →
    let (h', l') := extendAddFCU M h l x y
    let T := |h.val| + |x.val|
    |h'.val + l'.val - (h.val + l.val + x.val + y.val)| ≤ 3 * u ^ 2 * (1 + 4 * u) * T ∧
    |l'.val| ≤ u * |h'.val|

def RND_171 : Prop :=
  ∀ (M : ArithModel) (S : StoredFormKind) (expo : ℕ → ℤ),
    IsStoredFormExpo M S expo → ∀ i : ℕ, -149 - 45 * (S.depth : ℤ) ≤ expo i

def RND_172 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (nU nZ nY : ℕ)
    (run : FreqBlockRun M Lb cx nU nZ) (c55 : FreqBlockCell55 nZ nY nU),
    OutsideFactsV5 M Lb →
    (∀ a < nU, run.om a = c55.Om a) →
    (∀ a < nU, ∀ b < nU, run.C2Ex a b = c55.C2 a b ∧ run.D0Ex a b = c55.D0 a b ∧
      run.CuEx a b = c55.Cu a b) →
    (∀ i < nZ, ∀ j < nZ, run.Bx0Ex i j = c55.Bx0 i j) →
    (∀ a < nU, ∀ j < nZ, run.UtEx j a = c55.Fux a j ∧ run.CxtEx j a = c55.C1x a j) →
    (cx = true → DiagImagZero run.BxPair nZ) →
    (∀ plan : ModuliPlan, moduliPlan 144 cx = some plan →
      let left := fun i => toIntegers M Lb (run.Yrow i) 72 none false cx
      let right := fun i => if cx then toIntegers M Lb (run.Yrow i) 72 none false false else left i
      let glb := (gramLowerBound M Lb run.sites cx nZ 72 2 plan run.Yrow (some run.BxPair)).1
      plan.Tests ∧ plan.KindsOK ∧ plan.cplx = cx ∧
      (∀ i < nZ, ∀ j ≤ i,
        ProductRequire plan (left i) (right j) float64One ∧
        ∀ c < nParts cx,
          let Nc := dotIntPart nU (rowIntEntry cx cx (left i).n)
                      (rowIntEntry cx false (right j).n) (decide (c = 1))
          |(Nc : ℝ)| * (2 : ℝ) ^ (-(left i).rowExp) ≤ (2 : ℝ) ^ (900 : ℤ) ∧
            |(Nc : ℝ)| * (2 : ℝ) ^ (-((left i).rowExp + (right j).rowExp)) ≤ (2 : ℝ) ^ (900 : ℤ) ∧
            (run.BxPair.entry i j c).1.IsFin ∧ (run.BxPair.entry i j c).2.IsFin ∧
            |(run.BxPair.entry i j c).1.val| ≤ (2 : ℝ) ^ (1000 : ℤ) ∧
            |(run.BxPair.entry i j c).2.val| ≤ (2 : ℝ) ^ (1000 : ℤ) ∧
            |(run.BxPair.entry i j c).2.val| ≤ |(run.BxPair.entry i j c).1.val|) ∧
      (∀ i < nZ, (glb.hi i i 0).IsFin ∧ (glb.lo i i 0).IsFin)) →
    (∀ i < nZ, (run.hiOut i i 0).IsFin ∧ (run.loOut i i 0).IsFin) →
    ∀ z y : ℕ → ℂ,
      ((formVal nZ (Rnd2bDefs.PairMat.herm cx ⟨run.hiOut, run.loOut⟩) z : ℝ) : EReal) ≤
        ⨆ u : ℕ → ℂ, ((cell55f c55 z y u : ℝ) : EReal)

def RND_173 : Prop :=
  ∀ (M : ArithModel) (parts : List StoredFormKind)
    (partExpos : Fin parts.length → (ℕ → ℤ)) (j : ℕ) (eMax eMin : ℤ),
    (∀ r : Fin parts.length, IsStoredFormExpo M (parts[r]) (partExpos r)) →
    (∃ r : Fin parts.length, eMin = partExpos r j) →
    let d' := (parts.map StoredFormKind.depth).foldl max 0
    eMax ≤ 94 - 45 * (d' : ℤ) →
    eMax - eMin ≤ 243

def RND_174 : Prop :=
  ∀ (H : LargeFrontHyp) (G : ℕ) (_hG : 0 < G) (owner : Fin H.k → Fin G)
    (dForm : ℕ → ℕ → ℤ) (initFlag flagAfter : Fin G → ℕ) (evs : Fin G → List FaultEvent),
    let w : ℕ := if H.cx then 4096 else 8192
    (∀ g : Fin G, flagAfter g = 0) →
    (∀ g : Fin G, flagAfter g = runWord .shared (initFlag g) (evs g)) →
    (∀ g : Fin G, ∀ ev ∈ evs g, ev.word = .shared →
      match ev.op with | .atomicOr _ => True | _ => False) →
    (∀ (j : Fin H.k), cardRank owner j < H.passRowsPivot → j.val < min H.k w →
      ∀ t < H.T, H.hasForm t j.val → IsBadEntry (dForm t j.val) (dForm t j.val) →
        (initFlag (owner j)).testBit 2 = true) →
    (∀ j < min H.k w, ∀ t < H.T, H.hasForm t j → -304 ≤ dForm t j) ∧
    (H.k ≤ w → ∀ t < H.T,
      (∀ i < H.n, H.hasForm t i → H.k ≤ i → -304 ≤ dForm t i) →
      ∀ i < H.n, ∀ j < H.n, H.hasForm t i → H.hasForm t j →
        ¬ IsBadEntry (dForm t i) (dForm t j))

example (M : ArithModel) :
    ExtendAddHyp 0 float64Zero float64Zero float64Zero float64Zero ∧
    ExtendAddNoOv M float64Zero float64Zero float64Zero float64Zero := by
  have hz : M.add_rn float64Zero float64Zero = float64Zero := by
    rw [M.add_rn_eq]; dsimp only [ieeeAdd]
    rw [show float64Zero = .finite 0 RoundingBallsAux.isFloat64_zero from rfl]
    change roundRNVal M.rn M.rn_mem (0 + 0) = _
    rw [add_zero]; unfold roundRNVal
    have h0 := M.rn_nearest 0 0 RoundingBallsAux.isFloat64_zero.1
    simp only [sub_self, abs_zero] at h0
    have hr := sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    have hle : |M.rn 0| ≤ omegaMax := by rw [hr]; simpa using RoundingBallsAux.isFloat64_zero.2
    rw [dif_pos hle]
    have hval : ∀ (r : ℝ) (hr1 : IsFloat64 r) (heq : r = 0),
        Float64Val.finite r hr1 = Float64Val.finite 0 RoundingBallsAux.isFloat64_zero := by
      rintro _ _ rfl; rfl
    exact hval _ _ hr
  have hs : M.sub_rn float64Zero float64Zero = float64Zero := by
    rw [M.sub_rn_eq]
    have hn : float64Zero.neg = float64Zero := by
      change Float64Val.finite (-0) _ = Float64Val.finite 0 _
      simp
    rw [hn, ← M.add_rn_eq, hz]
  have hfin0 : float64Zero.IsFin := trivial
  have hse : SumExactNoOv M float64Zero float64Zero := by
    simp only [SumExactNoOv, hz, hs]; exact ⟨hfin0, hfin0, hfin0, hfin0, hfin0, hfin0⟩
  have hsum : sumExact M float64Zero float64Zero = (float64Zero, float64Zero) := by
    simp only [sumExact, hz, hs]
  have hv0 : float64Zero.val = 0 := rfl
  refine ⟨⟨by norm_num, hfin0, hfin0, hfin0, hfin0, ⟨0, 0, 0, 0, by simp [hv0]⟩,
    by simp [hv0], by norm_num [hv0]⟩, ?_⟩
  simp only [ExtendAddNoOv, hsum, hz]; exact ⟨hse, hse, hfin0, hse, hfin0, hse⟩

example (M : ArithModel) :
    IsStoredFormExpo M (.relabel (.base (fun _ => -149))) (fun _ => -149) := by
  simp only [IsStoredFormExpo]
  exact ⟨fun _ => -149, ⟨rfl, fun _ => le_rfl⟩, fun _ => ⟨0, le_rfl⟩⟩

example : cardRank (fun _ : Fin 3 => (0 : Fin 1)) ⟨2, by norm_num⟩ = 2 := by
  simp [cardRank, List.finRange_succ]

end NSOrbit
