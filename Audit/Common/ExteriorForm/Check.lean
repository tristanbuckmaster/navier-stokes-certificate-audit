import Audit.Common.CellForm.CheckLemmas
import Audit.Common.ExteriorForm.Statements
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The hypotheses of `outside_nonneg_statement` can hold together

`hypotheses_hold_together`: all hypotheses of the theorem of section 2 of `ExteriorForm.md` hold on one example in
which the field, the profile, the bounds on `Ω` and the weights are not 0.

**The example.** `H₀ = 2`, the two cells `[0,1] × [0,2]` (an axis cell) and `[1,2] × [0,2]`, `m = 19`, `lmax = 1`,
`J = 0`. With `E = exp(−r² − z²)` the field is `U = z E e_z`. It has only the label `(0,0)`, it is not zero at any
point of the quarter plane, and `s`, `∂_r s`, `∂_z s` are given by the
formulas of its derivatives (Lean checks the first derivatives in `r` and `z`; no hypothesis asks for the second). The profile does not depend on the angles:
`S = G = c diag(1,−1,0)`, `W = O = c e_r`, with `c = 1/(10(1 + r² + z²))`, and `λ° = g₀° = g₁° = c`, `ℓ = 1`.
The weights are `h° = e° = a_ω° = a_s° = 1`, `a_v° = 1/(1 + r² + z²)`. There is one hold, with `b = e_z`
everywhere, and `g = Ξ ≠ 0` on the square and 0 outside it.

**What it shows.** The hypotheses (E1) to (E8), with the facts asked of the field, are not contradictory, also for a
field that reaches infinity and has a nonzero gradient.

**What it does not show.** The field has one label only, with `n = 0`: for every other label `o_ι^Ω = 0`, and the
tests of (E6) hold there but act on nothing. The field is not divergence-free and the profile does not come from a
velocity (neither is asked). The profile does not depend on the angles, so `G − G_(0,0) = 0` and `g₁°` bounds 0.
Nothing here is a statement about the field, the profile or the numbers of the program. The example is no evidence
for the theorem itself.
-/

namespace Common.ExteriorForm.Check

open MeasureTheory Set Matrix UnitAddTorus
open Common.CellForm Common.CellForm.Check
open scoped ComplexConjugate InnerProductSpace Classical

noncomputable section

/-! ## The functions of the field -/

def gE (x : Pos) : ℝ := Real.exp (-(x.1 ^ 2 + x.2 ^ 2))

def f0 (x : Pos) : ℝ := x.2 * gE x
def fr (x : Pos) : ℝ := -2 * x.1 * x.2 * gE x
def fz (x : Pos) : ℝ := (1 - 2 * x.2 ^ 2) * gE x
def frr (x : Pos) : ℝ := (4 * x.1 ^ 2 - 2) * x.2 * gE x
def frz (x : Pos) : ℝ := -2 * x.1 * (1 - 2 * x.2 ^ 2) * gE x
def fzz (x : Pos) : ℝ := (4 * x.2 ^ 3 - 6 * x.2) * gE x

/-- The family with the single entry `(2, j)`: the component `z`, the direction `j`. -/
def unit2 (j : Fin 3) : Fam := WithLp.toLp 2 fun p => if p = (2, j) then 1 else 0

def vF (x : Pos) : Vec := f0 x • ez
def sF (x : Pos) : Fam := fr x • unit2 0 + fz x • unit2 2
def srF (x : Pos) : Fam := frr x • unit2 0 + frz x • unit2 2
def stF (x : Pos) : Fam := (-2 * f0 x) • unit2 1
def szF (x : Pos) : Fam := frz x • unit2 0 + fzz x • unit2 2

def U1 : Fld := ⟨fun p => vF p.1, fun p => sF p.1, fun p => srF p.1, fun p => stF p.1, fun p => szF p.1⟩

/-! ## Measures -/

lemma quadrant_meas : MeasurableSet quadrant :=
  (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)

lemma outside_meas (H : ℝ) : MeasurableSet (outside H) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_const measurable_fst).union
        (measurableSet_lt measurable_const measurable_snd)))

lemma ae_muA {A : Set Pos} (hA : MeasurableSet A) : ∀ᵐ x ∂muA A, x ∈ A :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hA)

lemma ae_muT {A : Set Pos} (hA : MeasurableSet A) : ∀ᵐ p ∂muT A, p.1 ∈ A :=
  Measure.quasiMeasurePreserving_fst.ae (ae_muA hA)

/-! ## The square-integrability -/

lemma int_pow_gauss (n : ℕ) : Integrable fun x : ℝ => x ^ n * Real.exp (-2 * x ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 2) two_pos (s := n)
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))
  simpa only [Real.rpow_natCast] using h

lemma memLp_mono (a b : ℕ) : MemLp (fun x : Pos => x.1 ^ a * x.2 ^ b * gE x) 2 (muA quadrant) := by
  have hc : Continuous fun x : Pos => x.1 ^ a * x.2 ^ b * gE x := by
    unfold gE
    fun_prop
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  unfold muA
  rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h : Integrable (fun x : Pos => (x.1 ^ (2 * a + 1) * Real.exp (-2 * x.1 ^ 2))
      * (x.2 ^ (2 * b) * Real.exp (-2 * x.2 ^ 2))) volume := by
    rw [Measure.volume_eq_prod]
    exact (int_pow_gauss _).mul_prod (int_pow_gauss _)
  refine h.restrict.congr ?_
  filter_upwards [ae_restrict_mem quadrant_meas] with x hx
  rw [ENNReal.toReal_ofReal hx.1.le]
  have e : gE x ^ 2 = Real.exp (-2 * x.1 ^ 2) * Real.exp (-2 * x.2 ^ 2) := by
    unfold gE
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, e]
  ring

lemma memLp_f0 : MemLp f0 2 (muA quadrant) :=
  (memLp_mono 0 1).ae_eq (ae_of_all _ fun x => by unfold f0; ring)

lemma memLp_fr : MemLp fr 2 (muA quadrant) :=
  ((memLp_mono 1 1).const_mul (-2)).ae_eq (ae_of_all _ fun x => by unfold fr; ring)

lemma memLp_fz : MemLp fz 2 (muA quadrant) :=
  ((memLp_mono 0 0).sub ((memLp_mono 0 2).const_mul 2)).ae_eq (ae_of_all _ fun x => by
    simp only [Pi.sub_apply]
    unfold fz
    ring)

lemma memLp_frr : MemLp frr 2 (muA quadrant) :=
  (((memLp_mono 2 1).const_mul 4).sub ((memLp_mono 0 1).const_mul 2)).ae_eq (ae_of_all _ fun x => by
    simp only [Pi.sub_apply]
    unfold frr
    ring)

lemma memLp_frz : MemLp frz 2 (muA quadrant) :=
  (((memLp_mono 1 2).const_mul 4).sub ((memLp_mono 1 0).const_mul 2)).ae_eq (ae_of_all _ fun x => by
    simp only [Pi.sub_apply]
    unfold frz
    ring)

lemma memLp_fzz : MemLp fzz 2 (muA quadrant) :=
  (((memLp_mono 0 3).const_mul 4).sub ((memLp_mono 0 1).const_mul 6)).ae_eq (ae_of_all _ fun x => by
    simp only [Pi.sub_apply]
    unfold fzz
    ring)

lemma memLp_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Pos → ℝ} (hg : MemLp g 2 (muA quadrant))
    (c : E) : MemLp (fun p : Pos × Ang => g p.1 • c) 2 (muT quadrant) :=
  (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp_memLp' hg).comp_measurePreserving
    (measurePreserving_fst (μ := muA quadrant) (ν := angVol)))

/-! ## The field: the facts asked of it -/

lemma famMat_apply (s : Fam) (i j : Fin 3) : famMat s i j = s (i, j) := rfl

lemma hat_v (ι : Label) (x : Pos) : hat U1.v ι x = if ι = 0 then vF x else 0 := hat_const vF ι x
lemma hat_s (ι : Label) (x : Pos) : hat U1.s ι x = if ι = 0 then sF x else 0 := hat_const sF ι x
lemma hat_st (ι : Label) (x : Pos) : hat U1.st ι x = if ι = 0 then stF x else 0 := hat_const stF ι x

lemma field1 (m : ℕ) : Fld.Good m quadrant U1 where
  v2 := memLp_lift memLp_f0 ez
  s2 := (memLp_lift memLp_fr (unit2 0)).add (memLp_lift memLp_fz (unit2 2))
  sr2 := (memLp_lift memLp_frr (unit2 0)).add (memLp_lift memLp_frz (unit2 2))
  st2 := memLp_lift (memLp_f0.const_mul (-2)) (unit2 1)
  sz2 := (memLp_lift memLp_frz (unit2 0)).add (memLp_lift memLp_fzz (unit2 2))
  dtheta_v := by
    intro ι
    refine ae_of_all _ fun x => ?_
    rw [hat_s, hat_v]
    split_ifs with h
    · subst h
      have h0 : kOf m (0 : Label) = 0 := by simp [kOf]
      rw [h0, Nvec_apply]
      ext i
      fin_cases i <;> simp [column, sF, vF, unit2, ez, toVec]
    · have hc : column (0 : Fam) 1 = 0 := by
        ext i
        simp [column]
      rw [hc, smul_zero, map_zero]
  dtheta_s := by
    intro ι
    refine ae_of_all _ fun x => ?_
    rw [hat_s, hat_st]
    split_ifs with h
    · subst h
      have h0 : kOf m (0 : Label) = 0 := by simp [kOf]
      rw [h0, Nfam_apply]
      ext ⟨i, j⟩
      rw [famMat_symm_apply']
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [famMat_apply, transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [Jmat, sF, stF, unit2]
      all_goals
        unfold f0 fr
        push_cast
        ring
    · rw [smul_zero, map_zero]

lemma im_smul (c : ℝ) {z : ℂ} (hz : z.im = 0) : (c • z).im = 0 := by simp [hz]

lemma im_unit (j : Fin 3) (p : Fin 3 × Fin 3) : (unit2 j p).im = 0 := by
  show (if p = (2, j) then (1 : ℂ) else 0).im = 0
  split_ifs <;> simp

lemma im_two (a b : ℝ) (i j : Fin 3) : isRealFam (a • unit2 i + b • unit2 j) := by
  intro p
  show (a • unit2 i p + b • unit2 j p).im = 0
  rw [Complex.add_im, im_smul a (im_unit i p), im_smul b (im_unit j p), add_zero]

lemma real1 : IsRealField quadrant U1 := by
  refine ae_of_all _ fun p => ⟨fun i => ?_, im_two _ _ _ _, im_two _ _ _ _, fun q => ?_, im_two _ _ _ _⟩
  · refine im_smul (f0 p.1) (z := ez i) ?_
    simp [ez, toVec]
  · exact im_smul _ (im_unit 1 q)

lemma deriv_r (c : ℂ) (r z : ℝ) : HasDerivAt (fun s => c * (f0 (s, z) : ℂ)) (c * (fr (r, z) : ℂ)) r := by
  have h : HasDerivAt (fun s => f0 (s, z)) (fr (r, z)) r := by
    have h := (((hasDerivAt_pow 2 r).add_const (z ^ 2)).neg.exp).const_mul z
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, fr, gE]
    push_cast
    ring
  exact h.ofReal_comp.const_mul c

lemma deriv_z (c : ℂ) (r z : ℝ) : HasDerivAt (fun s => c * (f0 (r, s) : ℂ)) (c * (fz (r, z) : ℂ)) z := by
  have h : HasDerivAt (fun s => f0 (r, s)) (fz (r, z)) z := by
    have h := (hasDerivAt_id z).mul (((hasDerivAt_pow 2 z).const_add (r ^ 2)).neg.exp)
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, fz, gE]
    push_cast
    ring
  exact h.ofReal_comp.const_mul c

lemma lines1 (H₀ : ℝ) : Lines H₀ U1 := by
  intro l j
  set c : ℂ := if ((0, l) : Label) = 0 ∧ j = 2 then 1 else 0 with hcdef
  have hv : ∀ x : Pos, hat U1.v (0, l) x j = c * (f0 x : ℂ) := by
    intro x
    rw [hat_v, hcdef]
    by_cases h : ((0, l) : Label) = 0
    · rw [if_pos h]
      fin_cases j <;> simp [vF, ez, toVec, h]
    · simp [h]
  have hs0 : ∀ x : Pos, hat U1.s (0, l) x (j, 0) = c * (fr x : ℂ) := by
    intro x
    rw [hat_s, hcdef]
    by_cases h : ((0, l) : Label) = 0
    · rw [if_pos h]
      fin_cases j <;> simp [sF, unit2, h]
    · simp [h]
  have hs2 : ∀ x : Pos, hat U1.s (0, l) x (j, 2) = c * (fz x : ℂ) := by
    intro x
    rw [hat_s, hcdef]
    by_cases h : ((0, l) : Label) = 0
    · rw [if_pos h]
      fin_cases j <;> simp [sF, unit2, h]
    · simp [h]
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => c * (f0 (p.1, p.2) : ℂ)) := by
    refine contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_)
    exact contDiff_snd.mul (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).neg.exp)
  obtain ⟨h1, h2⟩ := LineRegular.of_contDiff H₀ (f := fun r z => c * (f0 (r, z) : ℂ)) hf
  have er : (fun r z => deriv (fun s => c * (f0 (s, z) : ℂ)) r) = fun r z => hat U1.s (0, l) (r, z) (j, 0) := by
    funext r z
    rw [hs0, (deriv_r c r z).deriv]
  have ez' : (fun r z => deriv (fun s => c * (f0 (r, s) : ℂ)) z) = fun r z => hat U1.s (0, l) (r, z) (j, 2) := by
    funext r z
    rw [hs2, (deriv_z c r z).deriv]
  rw [er, ez'] at h1
  rw [ez'] at h2
  exact ⟨fun r z => c * (f0 (r, z) : ℂ), ae_of_all _ fun x => (hv x).symm, h1,
    fun _ => h2 fun r => by simp [f0]⟩

/-! ## The data -/

def sq : Set Pos := Icc 0 2 ×ˢ Icc 0 2

lemma sq_meas : MeasurableSet sq := measurableSet_Icc.prod measurableSet_Icc

lemma not_sq {x : Pos} (hx : x ∈ outside 2) : x ∉ sq := by
  intro h
  rcases hx.2.2 with h1 | h1
  · exact absurd h.1.2 (not_le.mpr h1)
  · exact absurd h.2.2 (not_le.mpr h1)

def dec (x : Pos) : ℝ := 1 / (1 + x.1 ^ 2 + x.2 ^ 2)

def cc (x : Pos) : ℝ := 1 / 10 * dec x

lemma den_pos (x : Pos) : 0 < 1 + x.1 ^ 2 + x.2 ^ 2 := by positivity

lemma dec_pos (x : Pos) : 0 < dec x := one_div_pos.mpr (den_pos x)

lemma dec_le (x : Pos) : dec x ≤ 1 := by
  unfold dec
  rw [div_le_one (den_pos x)]
  nlinarith

lemma cont_dec : Continuous dec := by
  unfold dec
  exact continuous_const.div (by fun_prop) fun x => (den_pos x).ne'

lemma cont_cc : Continuous cc := continuous_const.mul cont_dec

lemma cc_pos (x : Pos) : 0 < cc x := mul_pos (by norm_num) (dec_pos x)

lemma cc_le (x : Pos) : cc x ≤ 1 / 10 := by
  unfold cc
  linarith [dec_le x]

def G1 : Globals where
  m := 19
  lmax := 1
  w := ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ x => dec x⟩
  Om := 1
  nh := 1
  κ := fun _ => 1
  ζ := fun _ => 1
  b := fun _ _ => ez
  g := fun _ p => if p.1 ∈ sq then Eg else 0
  Ξ := fun _ ι x => if ι = 0 ∧ x ∈ sq then Eg else 0

def cellOf (K : Rect) : CellSpec where
  K := K
  J := 0
  nt := fun _ => 1
  ψ := fun _ _ _ => ez
  τ := fun _ => 1
  gradp := fun _ _ => 0

def cells : Fin 2 → CellSpec := ![cellOf ⟨0, 1, 0, 2⟩, cellOf ⟨1, 2, 0, 2⟩]

def P1 : Profile where
  S := fun p => cc p.1 • Dm
  G := fun p => cc p.1 • Dm
  W := fun p => cc p.1 • er
  O := fun p => cc p.1 • er

def D1 : Outer := ⟨cc, cc, cc, fun _ => 1⟩

/-! ## The hypotheses -/

lemma e1 : E1 2 cells where
  H₀_pos := two_pos
  box := by
    intro i
    fin_cases i <;> norm_num [cells, cellOf]
  cover := by
    have h : (⋃ i, (cells i).K.set) = (cells 0).K.set ∪ (cells 1).K.set := by
      ext x
      simp [Fin.exists_fin_two]
    rw [h]
    show Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2 ∪ Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2 = _
    rw [← union_prod, Icc_union_Icc_eq_Icc zero_le_one one_le_two]
  disjoint := by
    have h : volume ((cells 0).K.set ∩ (cells 1).K.set) = 0 := by
      show volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2 ∩ Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) = 0
      rw [prod_inter_prod, Icc_inter_Icc, Measure.volume_eq_prod, Measure.prod_prod]
      simp
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h
    · rw [inter_comm]
      exact h
    · exact absurd rfl hij

lemma e2 : E2gradp G1 cells := by
  intro i ι _
  fin_cases i <;> exact memLp_const 0

lemma e3 : E3 G1 2 cells where
  meas := fun _ => ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, aestronglyMeasurable_const,
    aestronglyMeasurable_const, cont_dec.aestronglyMeasurable⟩
  outer := by
    refine ⟨1, fun ι => ae_of_all _ fun x => ?_⟩
    refine ⟨by norm_num [G1], by norm_num [G1], by norm_num [G1], by norm_num [G1], ?_⟩
    show bigR x ^ 2 * |dec x| ≤ 1
    unfold bigR dec
    rw [abs_of_pos (one_div_pos.mpr (den_pos x)), Real.sq_sqrt (by positivity), mul_one_div,
      div_le_one (den_pos x)]
    linarith
  inner := by
    intro i
    refine ⟨1, fun ι => ⟨⟨aestronglyMeasurable_const, aestronglyMeasurable_const, aestronglyMeasurable_const,
      aestronglyMeasurable_const, cont_dec.aestronglyMeasurable⟩, ae_of_all _ fun x => ?_⟩⟩
    refine ⟨by norm_num [G1], by norm_num [G1], by norm_num [G1], by norm_num [G1], ?_⟩
    show |dec x| ≤ 1
    rw [abs_of_pos (dec_pos x)]
    exact dec_le x
  neg := fun _ => ae_of_all _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma zero_res (i : Fin 2) : (0 : Label) ∈ res G1 (cells i) := by
  fin_cases i <;> simp [res, G1, cells, cellOf]

lemma e4 : E4 G1 2 cells where
  g_out := by
    intro c
    filter_upwards [ae_muT (outside_meas 2)] with p hp
    exact if_neg (not_sq hp)
  Ξ_out := by
    intro c ι
    filter_upwards [ae_muA (outside_meas 2)] with x hx
    exact if_neg fun h => not_sq hx h.2
  Ξ_cell := by
    intro i c ι
    refine ⟨?_, fun h => ae_of_all _ fun x => ?_⟩
    swap
    · show (if ι = 0 ∧ x ∈ sq then Eg else 0) = 0
      refine if_neg fun h' => h ?_
      rw [h'.1]
      exact zero_res i
    refine MemLp.of_bound ?_ ‖Eg‖ (ae_of_all _ fun x => ?_)
    · have hs : MeasurableSet {x : Pos | ι = 0 ∧ x ∈ sq} := (MeasurableSet.const _).inter sq_meas
      exact (stronglyMeasurable_const.ite hs stronglyMeasurable_const).aestronglyMeasurable
    · show ‖if ι = 0 ∧ x ∈ sq then Eg else 0‖ ≤ ‖Eg‖
      split_ifs <;> simp

lemma G00_eq (x : Pos) : P1.G00 x = cc x • Dm := by
  ext i j
  show ∫ _, (cc x • Dm) i j ∂angVol = _
  rw [integral_const]
  simp

lemma opNorm_cc (x : Pos) : opNorm (ofRealMat (cc x • Dm)) ≤ cc x := by
  rw [ofReal_smul_mat, opNorm_smul', Complex.norm_real, Real.norm_of_nonneg (cc_pos x).le]
  exact (mul_le_mul_of_nonneg_left opNorm_Dm (cc_pos x).le).trans_eq (mul_one _)

lemma quad_cc (x : Pos) (a : Fin 3 → ℝ) : a ⬝ᵥ ((cc x • Dm) *ᵥ a) ≤ cc x * (a ⬝ᵥ a) := by
  have h : a ⬝ᵥ ((cc x • Dm) *ᵥ a) = cc x * (a 0 * a 0 - a 1 * a 1) := by
    simp [Dm, smul_mulVec, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
    ring
  have h' : a ⬝ᵥ a = a 0 * a 0 + a 1 * a 1 + a 2 * a 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [h, h']
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_nonneg (a 1), mul_self_nonneg (a 2)]) (cc_pos x).le

lemma bigR_le (x : Pos) : 2 * bigR x ≤ 1 + x.1 ^ 2 + x.2 ^ 2 := by
  have h : bigR x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith [sq_nonneg (bigR x - 1)]

lemma bigR_cc (x : Pos) : bigR x * cc x ≤ 1 / 20 := by
  have e : bigR x * cc x = bigR x / (10 * (1 + x.1 ^ 2 + x.2 ^ 2)) := by
    unfold cc dec
    field_simp
  have h := den_pos x
  rw [e, div_le_iff₀ (by positivity)]
  linarith [bigR_le x]

lemma sq_cc (x : Pos) : bigR x ^ 2 * cc x ≤ 1 := by
  have e : bigR x ^ 2 * cc x = (x.1 ^ 2 + x.2 ^ 2) / (10 * (1 + x.1 ^ 2 + x.2 ^ 2)) := by
    have h : bigR x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt (by positivity)
    rw [h]
    unfold cc dec
    field_simp
  have h := den_pos x
  rw [e, div_le_one (by positivity)]
  nlinarith

lemma e5 : E5 2 cells P1 D1 where
  meas := by
    have h : AEStronglyMeasurable (fun p : Pos × Ang => cc p.1) (muT quadrant) :=
      (cont_cc.comp continuous_fst).aestronglyMeasurable
    have hm : Continuous fun r : ℝ => r • Dm := continuous_id.smul continuous_const
    have hv : Continuous fun r : ℝ => r • er := continuous_id.smul continuous_const
    exact ⟨hm.comp_aestronglyMeasurable h, hm.comp_aestronglyMeasurable h, hv.comp_aestronglyMeasurable h,
      hv.comp_aestronglyMeasurable h⟩
  symm := by
    refine ae_of_all _ fun p => ⟨(isSymm_diagonal _).smul _, ?_⟩
    show (cc p.1 • Dm).trace = 0
    rw [trace_smul]
    simp [Dm, trace_diagonal, Fin.sum_univ_three]
  inner := by
    intro i
    refine ⟨1, ae_of_all _ fun p => ?_⟩
    have hc : |cc p.1| ≤ 1 := by
      rw [abs_of_pos (cc_pos _)]
      exact (cc_le _).trans (by norm_num)
    have hD : ∀ i j, |Dm i j| ≤ 1 := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [Dm]
    have hr : ∀ i, |er i| ≤ 1 := fun i => by
      fin_cases i <;> simp [er]
    have h1 : ∀ i j, |(cc p.1 • Dm) i j| ≤ 1 := fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
      exact (mul_le_mul hc (hD i j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h2 : ∀ i, |(cc p.1 • er) i| ≤ 1 := fun i => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact (mul_le_mul hc (hr i) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact ⟨fun i j => ⟨h1 i j, h1 i j⟩, fun i => ⟨h2 i, h2 i⟩⟩
  D_meas := ⟨cont_cc.aestronglyMeasurable, cont_cc.aestronglyMeasurable, cont_cc.aestronglyMeasurable,
    aestronglyMeasurable_const⟩
  D_sign := ae_of_all _ fun x => ⟨(cc_pos x).le, (cc_pos x).le, one_pos⟩
  pointwise := by
    refine ae_of_all _ fun p => ⟨quad_cc p.1, ?_⟩
    have h : P1.G p - P1.G00 p.1 = 0 := by
      rw [G00_eq]
      exact sub_self _
    rw [h, ofRealMat_zero, opNorm_zero']
    exact (cc_pos _).le
  mean := by
    refine ae_of_all _ fun x => ?_
    rw [G00_eq]
    exact opNorm_cc x
  bounded := by
    refine ⟨1, ae_of_all _ fun p => ?_, ae_of_all _ fun x => ?_⟩
    · exact (opNorm_cc p.1).trans ((cc_le _).trans (by norm_num))
    · have h1 : cc x ≤ 1 := (cc_le x).trans (by norm_num)
      have h2 : bigR x * cc x ≤ 1 := (bigR_cc x).trans (by norm_num)
      refine ⟨?_, h2, h2, ?_, ?_⟩
      · show |cc x| ≤ 1
        rwa [abs_of_pos (cc_pos x)]
      · show cc x * 1 ≤ 1
        rwa [mul_one]
      · show bigR x ^ 2 * cc x / 1 ≤ 1
        rw [div_one]
        exact sq_cc x

lemma holdSq : HoldSq G1 cells := by
  intro i c
  refine ⟨memLp_const ez, MemLp.of_bound ?_ ‖Eg‖ (ae_of_all _ fun p => ?_)⟩
  · have hs : MeasurableSet {p : Pos × Ang | p.1 ∈ sq} := measurable_fst sq_meas
    exact (stronglyMeasurable_const.ite hs stronglyMeasurable_const).aestronglyMeasurable
  · show ‖if p.1 ∈ sq then Eg else 0‖ ≤ ‖Eg‖
    split_ifs <;> simp

lemma kappa_bounds : 0 ≤ κo ∧ κo ≤ 2 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold κo
  rw [Real.sqrt_le_iff]
  norm_num

/-- `κ° c ≤ d/5` with `d = 1/(1 + r² + z²)`, which is `a_v°`. -/
lemma kappa_cc (x : Pos) : 0 ≤ κo * cc x ∧ κo * cc x ≤ dec x / 5 := by
  refine ⟨mul_nonneg kappa_bounds.1 (cc_pos x).le, ?_⟩
  have h := mul_le_mul_of_nonneg_right kappa_bounds.2 (cc_pos x).le
  unfold cc at h ⊢
  linarith

lemma e6 (ι : Label) : E6 G1 2 D1 ι := by
  refine ae_of_all _ fun x => ⟨zero_le_one, zero_le_one, 0, le_rfl, ?_⟩
  have hd := dec_pos x
  have hd1 := dec_le x
  obtain ⟨k0, k1⟩ := kappa_cc x
  have hmin : min (1 - cc x + 1 * p1 G1 ι x ^ 2) 0 = 0 :=
    min_eq_right (by nlinarith [cc_le x, sq_nonneg (p1 G1 ι x)])
  have hA : 9 / 10 ≤ calA G1 D1 ι x := by
    show 9 / 10 ≤ 1 - κo * cc x * 1 / 2 + 2 * min (1 - cc x + 1 * p1 G1 ι x ^ 2) 0 + 1 * p2 G1 ι x ^ 2
    rw [hmin]
    nlinarith [sq_nonneg (p2 G1 ι x)]
  have hV : 9 / 10 * dec x ≤ calV G1 D1 ι x := by
    show 9 / 10 * dec x ≤ dec x - κo * cc x / 1 / 2
    rw [div_one]
    linarith
  rw [zero_mul, add_zero, sub_zero]
  refine ⟨by linarith, by linarith, ?_⟩
  have h1 : (κo * cc x) ^ 2 ≤ (dec x / 5) ^ 2 := pow_le_pow_left₀ k0 k1 2
  have h2 : 9 / 10 * (9 / 10 * dec x) ≤ calA G1 D1 ι x * calV G1 D1 ι x :=
    mul_le_mul hA hV (by positivity) (by linarith)
  have h3 : dec x ^ 2 ≤ dec x := by nlinarith
  show (κo * cc x) ^ 2 ≤ 4 * calA G1 D1 ι x * calV G1 D1 ι x
  nlinarith

lemma e7 (ι : Label) : E7 G1 2 D1 ι := by
  have hs : 1 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨1 / 2, 0, 1 / 10, by norm_num, le_rfl, by norm_num, ?_, ae_of_all _ fun x => ?_⟩
  · have h : (1 / 10 : ℝ) / √2 ≤ 1 / 10 := div_le_self (by norm_num) hs
    linarith
  have hd := dec_pos x
  have hd1 := dec_le x
  obtain ⟨k0, k1⟩ := kappa_cc x
  refine ⟨zero_le_one, zero_le_one, ?_, ?_, ?_⟩
  · show 1 / 2 ≤ 1 - κo * cc x * 1 / 2 + 2 * min (1 - cc x) 0
    rw [min_eq_right (by linarith [cc_le x])]
    linarith
  · have hV : 0 ≤ calV G1 D1 ι x := by
      show 0 ≤ dec x - κo * cc x / 1 / 2
      rw [div_one]
      linarith
    rw [neg_zero]
    exact mul_nonneg (sq_nonneg _) hV
  · show bigR x * κo * cc x ≤ 1 / 10
    have hR : 0 ≤ bigR x := Real.sqrt_nonneg _
    have h := mul_le_mul_of_nonneg_right kappa_bounds.2 (mul_nonneg hR (cc_pos x).le)
    have e : bigR x * κo * cc x = κo * (bigR x * cc x) := by ring
    rw [e]
    linarith [bigR_cc x]

lemma e8 : E8 G1 2 D1 where
  six := fun ι _ => Or.inl (e6 ι)
  seven := fun l _ => Or.inl (e7 (0, l))

/-! ## The theorem -/

lemma ne_of_apply {ι : Type*} {a : EuclideanSpace ℂ ι} (i : ι) (h : a i ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h rfl

lemma Eg_ne : Eg ≠ 0 := ne_of_apply (2, 0) (by simp [Eg])

lemma Dm_ne (c : ℝ) (hc : c ≠ 0) : c • Dm ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Dm, hc] at this

/-- **The hypotheses of the theorem of section 2 hold together**, on an example with a nonzero field, profile, hold,
bounds on `Ω` and weights. The example and its limits are described at the head of this file. -/
theorem hypotheses_hold_together :
    ∃ (G : Globals) (H₀ : ℝ) (nc : ℕ) (cell : Fin nc → CellSpec) (U : Fld) (P : Profile) (D : Outer),
      (E1 H₀ cell ∧ Fld.Good G.m quadrant U ∧ IsRealField quadrant U ∧ Lines H₀ U ∧ E2gradp G cell ∧
        E3 G H₀ cell ∧ E4 G H₀ cell ∧ E5 H₀ cell P D ∧ HoldSq G cell ∧ E8 G H₀ D) ∧
      nc = 2 ∧ 0 < G.nh ∧
      (∀ p : Pos × Ang, p.1 ∈ quadrant → U.v p ≠ 0 ∧ U.s p ≠ 0) ∧
      (∀ p, P.S p ≠ 0 ∧ P.G p ≠ 0) ∧
      (∀ x, 0 < D.lamP x ∧ 0 < D.g0P x ∧ 0 < D.g1P x) ∧
      (∀ ι x, 0 < G.w.h0 ι x ∧ 0 < G.w.e0 ι x ∧ 0 < G.w.aω0 ι x ∧ 0 < G.w.as0 ι x ∧ 0 < G.w.av0 ι x) ∧
      (∀ c p, G.b c p ≠ 0) ∧ (∀ c p, p.1 ∈ Icc 0 H₀ ×ˢ Icc 0 H₀ → G.g c p ≠ 0) := by
  refine ⟨G1, 2, 2, cells, U1, P1, D1,
    ⟨e1, field1 _, real1, lines1 _, e2, e3, e4, e5, holdSq, e8⟩, rfl, Nat.one_pos, ?_, ?_,
    fun x => ⟨cc_pos x, cc_pos x, cc_pos x⟩,
    fun _ x => ⟨one_pos, one_pos, one_pos, one_pos, dec_pos x⟩, fun _ _ => ez_ne, ?_⟩
  · intro p hp
    have hE : (0 : ℝ) < gE p.1 := Real.exp_pos _
    have hf : f0 p.1 ≠ 0 := (mul_pos hp.2 hE).ne'
    have hr : fr p.1 ≠ 0 := by
      unfold fr
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp.1.ne') hp.2.ne') hE.ne'
    refine ⟨smul_ne_zero hf ez_ne, ne_of_apply (2, 0) ?_⟩
    show (sF p.1) (2, 0) ≠ 0
    simpa [sF, unit2] using hr
  · exact fun p => ⟨Dm_ne _ (cc_pos _).ne', Dm_ne _ (cc_pos _).ne'⟩
  · intro c p hp
    have h : G1.g c p = Eg := if_pos hp
    rw [h]
    exact Eg_ne

end

end Common.ExteriorForm.Check

#print axioms Common.ExteriorForm.Check.hypotheses_hold_together
