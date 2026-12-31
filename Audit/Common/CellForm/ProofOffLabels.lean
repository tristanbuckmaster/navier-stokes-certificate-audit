import Audit.Common.CellForm.ProofOffLabelsPoint

/-!
# `Common/CellForm.md`, step 10: the off labels

`Common.CellForm.off_labels`. A resolved label plus a harmonic `a` gives an off label only if `|l| > lmax`, and then
`d = |a₂| > 0`. For each shift `d` the matrix part and the rows are paired with the finitely many off labels that the
harmonics with `|a₂| = d` reach. The bounds of the real field made of these harmonics hold at each angle.
-/

namespace Common.CellForm.OffP

open MeasureTheory Set Matrix Finset UnitAddTorus Common.CellForm.BandCont
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

/-! ## The labels that one shift reaches -/

variable {G : Globals} {C : CellSpec} {N : Num G C} {U : Fld} {P : Profile} {Mo : Model}

/-- The harmonics with `|a₂| = d`. -/
def Hd (Mo : Model) (d : ℕ) : Finset Label := Mo.harm.filter fun a => a.2.natAbs = d

/-- The resolved labels of the blocks with `d ∈ D`. -/
def Jd (G : Globals) (C : CellSpec) (Mo : Model) (d : ℕ) : Finset Label := (res G C).filter fun j => d ∈ Dl G Mo j.2

/-- The off labels that the harmonics with `|a₂| = d` reach. -/
def Rd (G : Globals) (C : CellSpec) (Mo : Model) (d : ℕ) : Finset Label :=
  ((res G C ×ˢ Hd Mo d).image fun p => p.1 + p.2).filter fun ι => ι ∉ res G C ∧ ι ∉ band G C Mo

lemma off_far {j a : Label} (hj : j ∈ res G C) (ha : a ∈ Mo.harm) (h1 : j + a ∉ res G C)
    (h2 : j + a ∉ band G C Mo) : (G.lmax : ℤ) < |(j + a).2| := by
  by_contra hc
  refine h2 (mem_filter.2 ⟨mem_image.2 ⟨(j, a), mem_product.2 ⟨hj, ha⟩, rfl⟩, h1, not_lt.1 hc⟩)

lemma res_le {j : Label} (hj : j ∈ res G C) : |j.2| ≤ (G.lmax : ℤ) :=
  abs_le.2 (mem_Icc.1 (mem_product.1 hj).2)

/-- An off label of `Rd` has `|l| > lmax` and `|l| − d ≤ lmax`. -/
lemma Rd_spec {d : ℕ} {ι : Label} (h : ι ∈ Rd G C Mo d) :
    ι ∉ res G C ∧ ι ∉ band G C Mo ∧ (G.lmax : ℤ) < |ι.2| ∧ |ι.2| - (d : ℤ) ≤ (G.lmax : ℤ) := by
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
  obtain ⟨p, hp, rfl⟩ := mem_image.1 h1
  obtain ⟨hj, ha⟩ := mem_product.1 hp
  obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
  refine ⟨h2, h3, off_far hj ha1 h2 h3, ?_⟩
  have t : |(p.1 + p.2).2| ≤ |p.1.2| + |p.2.2| := abs_add_le p.1.2 p.2.2
  have e : |p.2.2| = (d : ℤ) := by rw [← ha2, Int.natCast_natAbs]
  have := res_le hj
  omega

/-- The pairs with an off target, shift by shift. `σ` is `a ↦ a` or `a ↦ −a`. -/
lemma by_shift {M : Type*} [AddCommMonoid M] (σ : Label → Label)
    (hσ : ∀ a ∈ Mo.harm, σ a ∈ Mo.harm ∧ (σ a).2.natAbs = a.2.natAbs) (F : Label → Label → M) :
    (∑ j ∈ res G C, ∑ a ∈ Mo.harm, if j + σ a ∉ res G C ∧ j + σ a ∉ band G C Mo then F j a else 0)
      = ∑ d ∈ Shifts Mo, ∑ j ∈ Jd G C Mo d, ∑ a ∈ Hd Mo d, if j + σ a ∈ Rd G C Mo d then F j a else 0 := by
  have key : ∀ j ∈ res G C, ∀ a ∈ Mo.harm, j + σ a ∉ res G C → j + σ a ∉ band G C Mo →
      a.2.natAbs ∈ Shifts Mo ∧ a.2.natAbs ∈ Dl G Mo j.2 ∧ j + σ a ∈ Rd G C Mo a.2.natAbs := by
    intro j hj a ha h1 h2
    obtain ⟨s1, s2⟩ := hσ a ha
    have hfar := off_far hj s1 h1 h2
    have t : |(j + σ a).2| ≤ |j.2| + |(σ a).2| := abs_add_le j.2 (σ a).2
    have e : |(σ a).2| = (a.2.natAbs : ℤ) := by rw [← s2, Int.natCast_natAbs]
    have hj2 := res_le hj
    have hne : a.2.natAbs ≠ 0 := by omega
    have hS : a.2.natAbs ∈ Shifts Mo := mem_erase.2 ⟨hne, mem_image.2 ⟨a, ha, rfl⟩⟩
    refine ⟨hS, mem_filter.2 ⟨hS, by omega⟩, mem_filter.2 ⟨mem_image.2 ⟨(j, σ a), ?_, rfl⟩, h1, h2⟩⟩
    exact mem_product.2 ⟨hj, mem_filter.2 ⟨s1, s2⟩⟩
  have inner : ∀ d ∈ Shifts Mo, (∑ j ∈ Jd G C Mo d, ∑ a ∈ Hd Mo d, if j + σ a ∈ Rd G C Mo d then F j a else 0)
      = ∑ j ∈ res G C, ∑ a ∈ Mo.harm,
        if a.2.natAbs = d then (if j + σ a ∉ res G C ∧ j + σ a ∉ band G C Mo then F j a else 0) else 0 := by
    intro d _
    unfold Jd Hd
    rw [sum_filter]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_filter]
    split_ifs with hD
    · refine sum_congr rfl fun a ha => ?_
      by_cases had : a.2.natAbs = d
      · rw [if_pos had, if_pos had]
        refine if_congr ⟨fun h => ⟨(Rd_spec h).1, (Rd_spec h).2.1⟩, fun h => ?_⟩ rfl rfl
        exact had ▸ (key j hj a ha h.1 h.2).2.2
      · rw [if_neg had, if_neg had]
    · symm
      refine sum_eq_zero fun a ha => ?_
      split_ifs with had hoff
      · exact absurd (had ▸ (key j hj a ha hoff.1 hoff.2).2.1) hD
      · rfl
      · rfl
  rw [sum_congr rfl inner]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_ite_eq]
  by_cases h : j + σ a ∉ res G C ∧ j + σ a ∉ band G C Mo
  · rw [if_pos h, if_pos (key j hj a ha h.1 h.2).1]
  · rw [if_neg h, ite_self]

/-! ## Integrals over the cell -/

lemma integrable_dens (K : Rect) (c : ℝ × ℝ × ℝ) {F : Pair Pos} (hs : MemLp F.s 2 K.mu) (hv : MemLp F.v 2 K.mu) :
    Integrable (fun x => dens c (F.s x) (F.v x)) K.mu ∧ ∫ x, dens c (F.s x) (F.v x) ∂K.mu = Qc K c F := by
  have mcurl : MemLp (fun x => curl (F.s x)) 2 K.mu := Pars.memLp_lin curl hs
  have i1 : Integrable (fun x => ‖curl (F.s x)‖ ^ 2) K.mu := (memLp_two_iff_integrable_sq_norm mcurl.1).1 mcurl
  have i2 : Integrable (fun x => ‖F.s x‖ ^ 2) K.mu := (memLp_two_iff_integrable_sq_norm hs.1).1 hs
  have i3 : Integrable (fun x => ‖F.v x‖ ^ 2) K.mu := (memLp_two_iff_integrable_sq_norm hv.1).1 hv
  have j1 : Integrable (fun x => c.1 * ‖curl (F.s x)‖ ^ 2 + c.2.1 * ‖F.s x‖ ^ 2) K.mu :=
    (i1.const_mul _).add (i2.const_mul _)
  refine ⟨j1.add (i3.const_mul _), ?_⟩
  rw [Pars.Qc_eq K c hs hv]
  unfold dens
  rw [integral_add j1 (i3.const_mul _), integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul]

lemma Qc_sum (K : Rect) {ι : Type*} (s : Finset ι) (c : ι → ℝ × ℝ × ℝ) {F : Pair Pos} (hs : MemLp F.s 2 K.mu)
    (hv : MemLp F.v 2 K.mu) : Qc K (∑ d ∈ s, c d) F = ∑ d ∈ s, Qc K (c d) F := by
  rw [Pars.Qc_eq K _ hs hv]
  simp only [Pars.Qc_eq K _ hs hv, Prod.fst_sum, Prod.snd_sum, sum_add_distrib, sum_mul]

lemma Qc_nonneg (K : Rect) {c : ℝ × ℝ × ℝ} (h1 : 0 ≤ c.1) (h2 : 0 ≤ c.2.1) (h3 : 0 ≤ c.2.2) {F : Pair Pos}
    (hs : MemLp F.s 2 K.mu) (hv : MemLp F.v 2 K.mu) : 0 ≤ Qc K c F := by
  rw [Pars.Qc_eq K _ hs hv]
  exact add_nonneg (add_nonneg (mul_nonneg h1 (integral_nonneg fun _ => sq_nonneg _))
    (mul_nonneg h2 (integral_nonneg fun _ => sq_nonneg _))) (mul_nonneg h3 (integral_nonneg fun _ => sq_nonneg _))

/-- From a bound at each point, with the weight `r̂`, to a bound of the integral for `(r/r̂) dr dz`. -/
lemma int_bound {K : Rect} (h0 : 0 ≤ K.r₁) {q : Pos → ℝ} (hq : Integrable q K.mu) {F : Pos → ℂ}
    (hF : Integrable F K.nu) (h : ∀ᵐ x ∂K.mu, -(K.rhat x.1 * q x) ≤ 2 * (F x).re) :
    -(∫ x, q x ∂K.mu) ≤ 2 * (∫ x, F x ∂K.nu).re := by
  have hac : K.nu ≪ K.mu := Measure.absolutelyContinuous_of_le_smul (Proj.nu_le_smul_mu h0)
  have hq' : Integrable q K.nu := by
    have := hq.smul_measure (c := ENNReal.ofReal K.rlow⁻¹) ENNReal.ofReal_ne_top
    exact this.mono_measure (Proj.nu_le_smul_mu h0)
  have i1 : Integrable (fun x => -(K.rhat x.1 * q x)) K.nu := (Proj.integrable_rhat_mul h0 hq').neg
  have i2 : Integrable (fun x => 2 * (F x).re) K.nu := hF.re.const_mul 2
  have m := integral_mono_ae i1 i2 (hac.ae_le h)
  have e : ∫ x, q x ∂K.mu = ∫ x, K.rhat x.1 * q x ∂K.nu := Proj.integral_mu h0 q
  have r : ∫ x, (F x).re ∂K.nu = (∫ x, F x ∂K.nu).re := integral_re hF
  rw [integral_neg, integral_const_mul, r, ← e] at m
  exact m

lemma integral_sum_ite {α : Type*} [MeasurableSpace α] {μ : Measure α} (J H : Finset Label)
    (p : Label → Label → Prop) [∀ j a, Decidable (p j a)] (f : Label → Label → α → ℂ)
    (hf : ∀ j ∈ J, ∀ a ∈ H, p j a → Integrable (f j a) μ) :
    Integrable (fun x => ∑ j ∈ J, ∑ a ∈ H, if p j a then f j a x else 0) μ ∧
      ∫ x, (∑ j ∈ J, ∑ a ∈ H, if p j a then f j a x else 0) ∂μ
        = ∑ j ∈ J, ∑ a ∈ H, if p j a then ∫ x, f j a x ∂μ else 0 := by
  have h : ∀ j ∈ J, ∀ a ∈ H, Integrable (fun x => if p j a then f j a x else 0) μ := by
    intro j hj a ha
    by_cases c : p j a
    · simp only [if_pos c]; exact hf j hj a ha c
    · simp only [if_neg c]; exact integrable_zero _ _ _
  have h' : ∀ j ∈ J, Integrable (fun x => ∑ a ∈ H, if p j a then f j a x else 0) μ := fun j hj =>
    integrable_finsetSum H (h j hj)
  refine ⟨integrable_finsetSum J h', ?_⟩
  rw [integral_finsetSum J h']
  refine sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum H (h j hj)]
  refine sum_congr rfl fun a _ => ?_
  split_ifs
  · rfl
  · exact integral_zero _ _

/-! ## One shift, on the cell -/

/-- The matrix part of one shift. -/
lemma shift_pot (hs : Standing N U P Mo) (h3 : H3shift N Mo) (hβ : 0 < N.β0) (hℓ : 0 < N.ℓ) (w : WVec N)
    {d : ℕ} (hd : d ∈ Shifts Mo) :
    -((∑ j ∈ Jd G C Mo d, Qc C.K (N.β0 * N.Sd d, N.β0 * N.κd d * N.Gd d * N.ℓ / 2,
          N.β0 * N.κd d * N.Gd d / (2 * N.ℓ)) (Xp N w j))
        + ∑ ι ∈ Rd G C Mo d, Qc C.K (N.Sd d / N.β0, N.κd d * N.Gd d * N.ℓ / (2 * N.β0),
          N.κd d * N.Gd d / (2 * N.β0 * N.ℓ)) (lab U.pair ι))
      ≤ 2 * (∑ j ∈ Jd G C Mo d, ∑ a ∈ Hd Mo d, if j + a ∈ Rd G C Mo d then
          pterm C Mo (lab U.pair (j + a)) a (Xp N w j) else 0).re := by
  have h0 := hs.box.r_nonneg
  obtain ⟨⟨_, _, hSd, hGd, _, _, hκ⟩, hb, hk⟩ := h3 d hd
  have hUs : ∀ ι, MemLp (hat U.s ι) 2 C.K.mu := fun ι => Pars.memLp_hat hs.field.s2 ι
  have hUv : ∀ ι, MemLp (hat U.v ι) 2 C.K.mu := fun ι => Pars.memLp_hat hs.field.v2 ι
  have hXs : ∀ j, MemLp (Xp N w j).s 2 C.K.mu := fun j =>
    Proj.memLp_mu_of_continuousOn (Proj.continuous_sT _ _).continuousOn 2
  have hXv : ∀ j, MemLp (Xp N w j).v 2 C.K.mu := fun j =>
    Proj.memLp_mu_of_continuousOn (Proj.continuous_vT _ _).continuousOn 2
  set cX : ℝ × ℝ × ℝ := (N.β0 * N.Sd d, N.β0 * N.κd d * N.Gd d * N.ℓ / 2,
    N.β0 * N.κd d * N.Gd d / (2 * N.ℓ)) with hcX
  set cP : ℝ × ℝ × ℝ := (N.Sd d / N.β0, N.κd d * N.Gd d * N.ℓ / (2 * N.β0),
    N.κd d * N.Gd d / (2 * N.β0 * N.ℓ)) with hcP
  set f : Label → Label → Pos → ℂ := fun j a x =>
    ⟪hat U.s (j + a) x, Aa C Mo a (Xp N w j) x⟫_ℂ
      + (1 / 2 : ℂ) * ⟪hat U.v (j + a) x, Da C Mo a (Xp N w j) x⟫_ℂ with hf
  have iA : ∀ j a : Label, Integrable (fun x => ⟪hat U.s (j + a) x, Aa C Mo a (Xp N w j) x⟫_ℂ) C.K.nu :=
    fun j a => Proj.integrable_inner (Proj.memLp_nu_of_mu h0 (hUs _)) (Proj.memLp_nu_of_continuousOn
      (cont_Aa hs.model _ (Proj.continuous_sT _ _) (Proj.continuous_vT _ _)) 2)
  have iD : ∀ j a : Label, Integrable (fun x => ⟪hat U.v (j + a) x, Da C Mo a (Xp N w j) x⟫_ℂ) C.K.nu :=
    fun j a => Proj.integrable_inner (Proj.memLp_nu_of_mu h0 (hUv _)) (Proj.memLp_nu_of_continuousOn
      (cont_Da hs.model _ (Proj.continuous_sT _ _)) 2)
  have iff' : ∀ j a : Label, Integrable (f j a) C.K.nu := fun j a => (iA j a).add ((iD j a).const_mul _)
  have ep : ∀ j a : Label, pterm C Mo (lab U.pair (j + a)) a (Xp N w j) = ∫ x, f j a x ∂C.K.nu := by
    intro j a
    rw [hf]
    show _ = ∫ x, (⟪hat U.s (j + a) x, Aa C Mo a (Xp N w j) x⟫_ℂ
      + (1 / 2 : ℂ) * ⟪hat U.v (j + a) x, Da C Mo a (Xp N w j) x⟫_ℂ) ∂C.K.nu
    rw [integral_add (iA j a) ((iD j a).const_mul _), integral_const_mul]
    rfl
  obtain ⟨iF, eF⟩ := integral_sum_ite (μ := C.K.nu) (Jd G C Mo d) (Hd Mo d)
    (fun j a => j + a ∈ Rd G C Mo d) f (fun j _ a _ _ => iff' j a)
  simp only [ep]
  rw [← eF]
  set q : Pos → ℝ := fun x => (∑ j ∈ Jd G C Mo d, dens cX ((Xp N w j).s x) ((Xp N w j).v x))
    + ∑ ι ∈ Rd G C Mo d, dens cP (hat U.s ι x) (hat U.v ι x) with hq
  have q1 : ∀ j, _ := fun j => integrable_dens C.K cX (hXs j) (hXv j)
  have q2 : ∀ ι, _ := fun ι => integrable_dens C.K cP (F := lab U.pair ι) (hUs ι) (hUv ι)
  have i1 : Integrable (fun x => ∑ j ∈ Jd G C Mo d, dens cX ((Xp N w j).s x) ((Xp N w j).v x)) C.K.mu :=
    integrable_finsetSum _ fun j _ => (q1 j).1
  have i2 : Integrable (fun x => ∑ ι ∈ Rd G C Mo d, dens cP (hat U.s ι x) (hat U.v ι x)) C.K.mu :=
    integrable_finsetSum _ fun ι _ => (q2 ι).1
  have iq : Integrable q C.K.mu := i1.add i2
  have eq1 : ∫ x, q x ∂C.K.mu
      = (∑ j ∈ Jd G C Mo d, Qc C.K cX (Xp N w j)) + ∑ ι ∈ Rd G C Mo d, Qc C.K cP (lab U.pair ι) := by
    rw [hq]
    rw [integral_add i1 i2, integral_finsetSum _ fun j _ => (q1 j).1,
      integral_finsetSum (Rd G C Mo d) fun ι _ => (show Integrable
        (fun x => dens cP (hat U.s ι x) (hat U.v ι x)) C.K.mu from (q2 ι).1)]
    congr 1
    · exact sum_congr rfl fun j _ => (q1 j).2
    · exact sum_congr rfl fun ι _ => (q2 ι).2
  rw [← eq1]
  have htr : ∀ᵐ x ∂C.K.mu, 9 / 2 ≤ N.κd d ^ 2 ∨ (7 / 2 ≤ N.κd d ^ 2 ∧ ∀ θ : Ang,
      (∑ a ∈ Hd Mo d, wave a θ • Mo.G a x).trace = 0) := by
    rcases hk with h | ⟨h, ht⟩
    · exact Filter.Eventually.of_forall fun _ => Or.inl h
    · exact ht.mono fun y hy => Or.inr ⟨h, hy⟩
  refine int_bound h0 iq iF ?_
  filter_upwards [hb, htr, Proj.ae_mu_mem C.K] with x hx hkx hmem
  have hr : 0 ≤ C.K.rhat x.1 := (Proj.rlow_pos h0).le.trans (Proj.rhat_bounds hmem).1
  have p := point_pot (Hd Mo d) (Jd G C Mo d) (Rd G C Mo d) (fun a => Mo.S a x) (fun a => Mo.G a x)
    (fun ι => hat U.s ι x) (fun ι => hat U.v ι x) (fun j => (Xp N w j).s x) (fun j => (Xp N w j).v x)
    hSd hGd hκ hβ hℓ (fun θ => (hx θ).2.2.1) (fun θ => (hx θ).2.2.2.1) hkx
  have e : (∑ j ∈ Jd G C Mo d, ∑ a ∈ Hd Mo d, if j + a ∈ Rd G C Mo d then f j a x else 0)
      = (C.K.rhat x.1 : ℂ) * ∑ j ∈ Jd G C Mo d, ∑ a ∈ Hd Mo d, if j + a ∈ Rd G C Mo d then
          ⟪hat U.s (j + a) x, -(LinearMap.adjoint curl (Matrix.toEuclideanLin (Mo.S a x)
              (curl ((Xp N w j).s x)))) + (1 / 2 : ℂ) • Lpot (Mo.G a x) ((Xp N w j).v x)⟫_ℂ
            + (1 / 2 : ℂ) * ⟪hat U.v (j + a) x, LpotT (Mo.G a x) ((Xp N w j).s x)⟫_ℂ else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    split_ifs
    · simp only [hf, Aa, Da]
      rw [Proj.inner_rsmul_right, Proj.inner_rsmul_right]
      ring
    · rw [mul_zero]
  rw [e, Complex.re_ofReal_mul]
  have p' := mul_le_mul_of_nonneg_left p hr
  refine le_trans ?_ (p'.trans_eq (by ring))
  simp only [hq, hcX, hcP, mul_neg, le_refl]

/-- The rows of one shift. -/
lemma shift_row (hs : Standing N U P Mo) (hT : Tests G C) (h3 : H3shift N Mo) (hΥ : 0 < N.Υ) (u : UVec C)
    {d : ℕ} (hd : d ∈ Shifts Mo) :
    -((∑ i ∈ Jd G C Mo d, phiSq C i u / N.Υ)
        + ∑ ι ∈ Rd G C Mo d, Qc C.K (2 * N.Υ * N.Wd d ^ 2, 0, 2 * N.Υ * N.Od d ^ 2) (lab U.pair ι))
      ≤ 2 * (∑ i ∈ Jd G C Mo d, ∑ a ∈ Hd Mo d, if i - a ∈ Rd G C Mo d then
          ipK C.K (Wu C Mo i (i - a) u) (fun x => curl (hat U.s (i - a) x))
            + ipK C.K (Ou C Mo i (i - a) u) (hat U.v (i - a)) else 0).re := by
  have h0 := hs.box.r_nonneg
  obtain ⟨_, hb, _⟩ := h3 d hd
  have hUs : ∀ ι, MemLp (hat U.s ι) 2 C.K.mu := fun ι => Pars.memLp_hat hs.field.s2 ι
  have hUv : ∀ ι, MemLp (hat U.v ι) 2 C.K.mu := fun ι => Pars.memLp_hat hs.field.v2 ι
  have hres : ∀ i ∈ Jd G C Mo d, i ∈ res G C := fun i hi => (mem_filter.1 hi).1
  set cW : ℝ × ℝ × ℝ := (2 * N.Υ * N.Wd d ^ 2, 0, 2 * N.Υ * N.Od d ^ 2) with hcW
  set g : Label → Label → Pos → ℂ := fun i a x =>
    ⟪Wu C Mo i (i - a) u x, curl (hat U.s (i - a) x)⟫_ℂ + ⟪Ou C Mo i (i - a) u x, hat U.v (i - a) x⟫_ℂ with hg
  have iW : ∀ i ∈ Jd G C Mo d, ∀ a : Label,
      Integrable (fun x => ⟪Wu C Mo i (i - a) u x, curl (hat U.s (i - a) x)⟫_ℂ) C.K.nu := fun i hi a =>
    Proj.integrable_inner (Proj.memLp_nu_of_continuousOn (cont_Wu hs.model (hT.cont i (hres i hi)) _ u) 2)
      (Proj.memLp_nu_of_mu h0 (Pars.memLp_lin curl (hUs _)))
  have iO : ∀ i ∈ Jd G C Mo d, ∀ a : Label,
      Integrable (fun x => ⟪Ou C Mo i (i - a) u x, hat U.v (i - a) x⟫_ℂ) C.K.nu := fun i hi a =>
    Proj.integrable_inner (Proj.memLp_nu_of_continuousOn (cont_Ou hs.model (hT.cont i (hres i hi)) _ u) 2)
      (Proj.memLp_nu_of_mu h0 (hUv _))
  have eg : ∀ i ∈ Jd G C Mo d, ∀ a : Label,
      ipK C.K (Wu C Mo i (i - a) u) (fun x => curl (hat U.s (i - a) x))
        + ipK C.K (Ou C Mo i (i - a) u) (hat U.v (i - a)) = ∫ x, g i a x ∂C.K.nu := by
    intro i hi a
    rw [hg]
    show _ = ∫ x, (⟪Wu C Mo i (i - a) u x, curl (hat U.s (i - a) x)⟫_ℂ
      + ⟪Ou C Mo i (i - a) u x, hat U.v (i - a) x⟫_ℂ) ∂C.K.nu
    rw [integral_add (iW i hi a) (iO i hi a)]
    rfl
  obtain ⟨iF, eF⟩ := integral_sum_ite (μ := C.K.nu) (Jd G C Mo d) (Hd Mo d)
    (fun i a => i - a ∈ Rd G C Mo d) g (fun i hi a _ _ => (iW i hi a).add (iO i hi a))
  have esum : (∑ i ∈ Jd G C Mo d, ∑ a ∈ Hd Mo d, if i - a ∈ Rd G C Mo d then
        ipK C.K (Wu C Mo i (i - a) u) (fun x => curl (hat U.s (i - a) x))
          + ipK C.K (Ou C Mo i (i - a) u) (hat U.v (i - a)) else 0)
      = ∑ i ∈ Jd G C Mo d, ∑ a ∈ Hd Mo d, if i - a ∈ Rd G C Mo d then ∫ x, g i a x ∂C.K.nu else 0 := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun a _ => ?_
    split_ifs
    · exact eg i hi a
    · rfl
  rw [esum, ← eF]
  have mphi : ∀ i ∈ Jd G C Mo d, MemLp (phi C i u) 2 C.K.mu := fun i hi =>
    Proj.memLp_mu_of_continuousOn (cont_phi (hT.cont i (hres i hi)) u) 2
  have iphi : ∀ i ∈ Jd G C Mo d, Integrable (fun x => ‖phi C i u x‖ ^ 2 / N.Υ) C.K.mu := fun i hi =>
    ((memLp_two_iff_integrable_sq_norm (mphi i hi).1).1 (mphi i hi)).div_const _
  have q2 : ∀ ι, _ := fun ι => integrable_dens C.K cW (F := lab U.pair ι) (hUs ι) (hUv ι)
  set q : Pos → ℝ := fun x => (∑ i ∈ Jd G C Mo d, ‖phi C i u x‖ ^ 2 / N.Υ)
    + ∑ ι ∈ Rd G C Mo d, dens cW (hat U.s ι x) (hat U.v ι x) with hq
  have i1 : Integrable (fun x => ∑ i ∈ Jd G C Mo d, ‖phi C i u x‖ ^ 2 / N.Υ) C.K.mu :=
    integrable_finsetSum _ iphi
  have i2 : Integrable (fun x => ∑ ι ∈ Rd G C Mo d, dens cW (hat U.s ι x) (hat U.v ι x)) C.K.mu :=
    integrable_finsetSum _ fun ι _ => (q2 ι).1
  have iq : Integrable q C.K.mu := i1.add i2
  have eq1 : ∫ x, q x ∂C.K.mu
      = (∑ i ∈ Jd G C Mo d, phiSq C i u / N.Υ) + ∑ ι ∈ Rd G C Mo d, Qc C.K cW (lab U.pair ι) := by
    rw [hq]
    rw [integral_add i1 i2, integral_finsetSum _ iphi,
      integral_finsetSum (Rd G C Mo d) fun ι _ => (show Integrable
        (fun x => dens cW (hat U.s ι x) (hat U.v ι x)) C.K.mu from (q2 ι).1)]
    congr 1
    · exact sum_congr rfl fun i _ => integral_div _ _
    · exact sum_congr rfl fun ι _ => (q2 ι).2
  rw [← eq1]
  refine int_bound h0 iq iF ?_
  filter_upwards [hb, Proj.ae_mu_mem C.K] with x hx hmem
  have hr : 0 ≤ C.K.rhat x.1 := (Proj.rlow_pos h0).le.trans (Proj.rhat_bounds hmem).1
  have p := point_row (Hd Mo d) (Jd G C Mo d) (Rd G C Mo d) (fun a => Mo.W a x) (fun a => Mo.O a x)
    (fun i => phi C i u x) (fun ι => hat U.s ι x) (fun ι => hat U.v ι x) hΥ
    (fun θ => (hx θ).2.2.2.2.1) (fun θ => (hx θ).2.2.2.2.2)
  have e : (∑ i ∈ Jd G C Mo d, ∑ a ∈ Hd Mo d, if i - a ∈ Rd G C Mo d then g i a x else 0)
      = (C.K.rhat x.1 : ℂ) * ∑ i ∈ Jd G C Mo d, ∑ a ∈ Hd Mo d, if i - a ∈ Rd G C Mo d then
          ⟪phi C i u x, vcross (curl (hat U.s (i - a) x)) (Mo.W a x)
            + vcross (Mo.O a x) (hat U.v (i - a) x)⟫_ℂ else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    split_ifs
    · simp only [hg, Wu, Ou, sub_sub_cancel]
      rw [Proj.inner_rsmul_left, Proj.inner_rsmul_left, inner_vcross_W, inner_vcross_O, inner_add_right]
      ring
    · rw [mul_zero]
  rw [e, Complex.re_ofReal_mul]
  have p' := mul_le_mul_of_nonneg_left p hr
  refine le_trans ?_ (p'.trans_eq (by ring))
  simp only [hq, hcW, mul_neg, le_refl]

end

end Common.CellForm.OffP

namespace Common.CellForm

open MeasureTheory Set Matrix Finset Common.CellForm.BandCont Common.CellForm.OffP
open scoped ComplexConjugate InnerProductSpace ENNReal

/-- **Step 10.** All other labels, infinitely many. -/
theorem off_labels : off_labels_statement := by
  intro G C N U P Mo hs hT h3 hβ hΥ hℓ w u
  have hUs : ∀ ι, MemLp (hat U.s ι) 2 C.K.mu := fun ι => Pars.memLp_hat hs.field.s2 ι
  have hUv : ∀ ι, MemLp (hat U.v ι) 2 C.K.mu := fun ι => Pars.memLp_hat hs.field.v2 ι
  have hXs : ∀ j, MemLp (Xp N w j).s 2 C.K.mu := fun j =>
    Proj.memLp_mu_of_continuousOn (Proj.continuous_sT _ _).continuousOn 2
  have hXv : ∀ j, MemLp (Xp N w j).v 2 C.K.mu := fun j =>
    Proj.memLp_mu_of_continuousOn (Proj.continuous_vT _ _).continuousOn 2
  set cX : ℕ → ℝ × ℝ × ℝ := fun d => (N.β0 * N.Sd d, N.β0 * N.κd d * N.Gd d * N.ℓ / 2,
    N.β0 * N.κd d * N.Gd d / (2 * N.ℓ)) with hcX
  set cP : ℕ → ℝ × ℝ × ℝ := fun d => (N.Sd d / N.β0, N.κd d * N.Gd d * N.ℓ / (2 * N.β0),
    N.κd d * N.Gd d / (2 * N.β0 * N.ℓ)) with hcP
  set cW : ℕ → ℝ × ℝ × ℝ := fun d => (2 * N.Υ * N.Wd d ^ 2, 0, 2 * N.Υ * N.Od d ^ 2) with hcW
  have hnn : ∀ d ∈ Shifts Mo, 0 ≤ (cP d + cW d).1 ∧ 0 ≤ (cP d + cW d).2.1 ∧ 0 ≤ (cP d + cW d).2.2 := by
    intro d hd
    obtain ⟨⟨_, _, hSd, hGd, _, _, hκ⟩, -, -⟩ := h3 d hd
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ N.Sd d / N.β0 + 2 * N.Υ * N.Wd d ^ 2
      positivity
    · show 0 ≤ N.κd d * N.Gd d * N.ℓ / (2 * N.β0) + 0
      rw [add_zero]; positivity
    · show 0 ≤ N.κd d * N.Gd d / (2 * N.β0 * N.ℓ) + 2 * N.Υ * N.Od d ^ 2
      positivity
  have chO_eq : ∀ ι : Label, chO N Mo ι = if (G.lmax : ℤ) < |ι.2| then
      ∑ d ∈ (Shifts Mo).filter (fun d : ℕ => |ι.2| - (d : ℤ) ≤ (G.lmax : ℤ)), (cP d + cW d) else 0 := by
    intro ι
    unfold chO
    simp only [hcP, hcW, Prod.mk_add_mk, add_zero]
  have chO_bd : ∃ B : ℝ, ∀ ι, |(chO N Mo ι).1| ≤ B ∧ |(chO N Mo ι).2.1| ≤ B ∧ |(chO N Mo ι).2.2| ≤ B := by
    have key : ∀ (π : ℝ × ℝ × ℝ →+ ℝ), (∀ d ∈ Shifts Mo, 0 ≤ π (cP d + cW d)) →
        ∀ ι, |π (chO N Mo ι)| ≤ ∑ d ∈ Shifts Mo, π (cP d + cW d) := by
      intro π h ι
      rw [chO_eq]
      split_ifs
      · rw [map_sum, abs_of_nonneg (sum_nonneg fun d hd => h d (mem_filter.1 hd).1)]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d hd _ => h d hd
      · rw [map_zero, abs_zero]
        exact sum_nonneg h
    let p1 : ℝ × ℝ × ℝ →+ ℝ := AddMonoidHom.fst ℝ (ℝ × ℝ)
    let p2 : ℝ × ℝ × ℝ →+ ℝ := (AddMonoidHom.fst ℝ ℝ).comp (AddMonoidHom.snd ℝ (ℝ × ℝ))
    let p3 : ℝ × ℝ × ℝ →+ ℝ := (AddMonoidHom.snd ℝ ℝ).comp (AddMonoidHom.snd ℝ (ℝ × ℝ))
    have k1 := key p1 fun d hd => (hnn d hd).1
    have k2 := key p2 fun d hd => (hnn d hd).2.1
    have k3 := key p3 fun d hd => (hnn d hd).2.2
    refine ⟨max (∑ d ∈ Shifts Mo, p1 (cP d + cW d))
        (max (∑ d ∈ Shifts Mo, p2 (cP d + cW d)) (∑ d ∈ Shifts Mo, p3 (cP d + cW d))), fun ι => ⟨?_, ?_, ?_⟩⟩
    · exact (k1 ι).trans (le_max_left _ _)
    · exact (k2 ι).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (k3 ι).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsum : Summable fun ι : Label => Qc C.K (chO N Mo ι) (lab U.pair ι) :=
    Pars.summable_Qc C.K chO_bd (F := U.pair) ⟨hs.field.s2, hs.field.v2⟩
  refine ⟨hsum.subtype _, ?_⟩
  -- the pairs, shift by shift
  have hPO : PO N Mo U w = 2 * (∑ d ∈ Shifts Mo, ∑ j ∈ Jd G C Mo d, ∑ a ∈ Hd Mo d,
      if j + a ∈ Rd G C Mo d then pterm C Mo (lab U.pair (j + a)) a (Xp N w j) else 0).re := by
    have h := by_shift (G := G) (C := C) (Mo := Mo) (fun a => a) (fun a ha => ⟨ha, rfl⟩)
      (fun j a => pterm C Mo (lab U.pair (j + a)) a (Xp N w j))
    rw [← h]
    rfl
  have hFR : FRoff G C Mo U u = 2 * (∑ d ∈ Shifts Mo, ∑ i ∈ Jd G C Mo d, ∑ a ∈ Hd Mo d,
      if i - a ∈ Rd G C Mo d then
        ipK C.K (Wu C Mo i (i - a) u) (fun x => curl (hat U.s (i - a) x))
          + ipK C.K (Ou C Mo i (i - a) u) (hat U.v (i - a)) else 0).re := by
    have h := by_shift (G := G) (C := C) (Mo := Mo) (fun a => -a)
      (fun a ha => ⟨hs.model.neg_mem a ha, by simp⟩)
      (fun i a => ipK C.K (Wu C Mo i (i - a) u) (fun x => curl (hat U.s (i - a) x))
        + ipK C.K (Ou C Mo i (i - a) u) (hat U.v (i - a)))
    simp only [← sub_eq_add_neg] at h
    rw [← h]
    unfold FRoff FR
    rfl
  have hX : (∑ j ∈ res G C, Qc C.K (chX2 N Mo j) (Xp N w j))
      = ∑ d ∈ Shifts Mo, ∑ j ∈ Jd G C Mo d, Qc C.K (cX d) (Xp N w j) := by
    have e : ∀ j, Qc C.K (chX2 N Mo j) (Xp N w j) = ∑ d ∈ Dl G Mo j.2, Qc C.K (cX d) (Xp N w j) := fun j =>
      Qc_sum C.K (Dl G Mo j.2) cX (hXs j) (hXv j)
    simp only [e]
    refine sum_comm' fun j d => ?_
    simp only [Jd, Dl, mem_filter]
    tauto
  have hφ : (∑ i ∈ res G C, (Dl G Mo i.2).card / N.Υ * phiSq C i u)
      = ∑ d ∈ Shifts Mo, ∑ i ∈ Jd G C Mo d, phiSq C i u / N.Υ := by
    have e : ∀ i : Label, ((Dl G Mo i.2).card : ℝ) / N.Υ * phiSq C i u
        = ∑ _d ∈ Dl G Mo i.2, phiSq C i u / N.Υ := fun i => by
      rw [sum_const, nsmul_eq_mul]; ring
    simp only [e]
    refine sum_comm' fun i d => ?_
    simp only [Jd, Dl, mem_filter]
    tauto
  have hR : (∑ d ∈ Shifts Mo, ∑ ι ∈ Rd G C Mo d,
        (Qc C.K (cP d) (lab U.pair ι) + Qc C.K (cW d) (lab U.pair ι)))
      ≤ ∑' ι : offSet G C Mo, Qc C.K (chO N Mo ι) (lab U.pair ι) := by
    have eadd : ∀ d ι, Qc C.K (cP d) (lab U.pair ι) + Qc C.K (cW d) (lab U.pair ι)
        = Qc C.K (cP d + cW d) (lab U.pair ι) := by
      intro d ι
      have a1 : MemLp (lab U.pair ι).s 2 C.K.mu := hUs ι
      have a2 : MemLp (lab U.pair ι).v 2 C.K.mu := hUv ι
      rw [Pars.Qc_eq C.K _ a1 a2, Pars.Qc_eq C.K _ a1 a2, Pars.Qc_eq C.K _ a1 a2]
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    simp only [eadd]
    have hnonneg : ∀ d ∈ Shifts Mo, ∀ ι, 0 ≤ Qc C.K (cP d + cW d) (lab U.pair ι) := fun d hd ι =>
      Qc_nonneg C.K (hnn d hd).1 (hnn d hd).2.1 (hnn d hd).2.2 (hUs ι) (hUv ι)
    set R := (Shifts Mo).biUnion fun d => Rd G C Mo d with hRdef
    have swap : (∑ d ∈ Shifts Mo, ∑ ι ∈ Rd G C Mo d, Qc C.K (cP d + cW d) (lab U.pair ι))
        = ∑ ι ∈ R, ∑ d ∈ (Shifts Mo).filter (fun d => ι ∈ Rd G C Mo d), Qc C.K (cP d + cW d) (lab U.pair ι) := by
      refine sum_comm' fun d ι => ?_
      simp only [hRdef, mem_filter, Finset.mem_biUnion]
      exact ⟨fun h => ⟨h, d, h⟩, fun h => h.1⟩
    have hspec : ∀ ι ∈ R, ι ∉ res G C ∧ ι ∉ band G C Mo ∧ (G.lmax : ℤ) < |ι.2| := by
      intro ι hι
      obtain ⟨d, -, h⟩ := Finset.mem_biUnion.1 hι
      exact ⟨(Rd_spec h).1, (Rd_spec h).2.1, (Rd_spec h).2.2.1⟩
    have le1 : ∀ ι ∈ R, (∑ d ∈ (Shifts Mo).filter (fun d => ι ∈ Rd G C Mo d), Qc C.K (cP d + cW d) (lab U.pair ι))
        ≤ Qc C.K (chO N Mo ι) (lab U.pair ι) := by
      intro ι hι
      rw [chO_eq, if_pos (hspec ι hι).2.2,
        Qc_sum C.K _ _ (show MemLp (lab U.pair ι).s 2 C.K.mu from hUs ι)
          (show MemLp (lab U.pair ι).v 2 C.K.mu from hUv ι)]
      refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d hd _ => hnonneg d (mem_filter.1 hd).1 ι
      rw [mem_filter] at hd ⊢
      exact ⟨hd.1, (Rd_spec hd.2).2.2.2⟩
    have hmem : ∀ ι ∈ R, ι ∈ offSet G C Mo := by
      intro ι hι h
      rcases mem_union.1 h with h | h
      · exact (hspec ι hι).1 h
      · exact (hspec ι hι).2.1 h
    have pos : ∀ ι : Label, 0 ≤ Qc C.K (chO N Mo ι) (lab U.pair ι) := by
      intro ι
      rw [chO_eq]
      split_ifs
      · rw [Qc_sum C.K _ _ (show MemLp (lab U.pair ι).s 2 C.K.mu from hUs ι)
          (show MemLp (lab U.pair ι).v 2 C.K.mu from hUv ι)]
        exact sum_nonneg fun d hd => hnonneg d (mem_filter.1 hd).1 ι
      · exact Qc_nonneg C.K le_rfl le_rfl le_rfl (hUs ι) (hUv ι)
    rw [swap]
    refine (sum_le_sum le1).trans ?_
    classical
    rw [← sum_subtype_of_mem (fun ι => Qc C.K (chO N Mo ι) (lab U.pair ι)) hmem]
    exact (hsum.subtype (offSet G C Mo)).sum_le_tsum _ fun ι _ => pos ι
  have hp := sum_le_sum fun d (hd : d ∈ Shifts Mo) => shift_pot (C := C) (U := U) (P := P) hs h3 hβ hℓ w hd
  have hr := sum_le_sum fun d (hd : d ∈ Shifts Mo) => shift_row (U := U) (P := P) hs hT h3 hΥ u hd
  rw [hPO, hFR, hX, hφ, Complex.re_sum, Complex.re_sum, mul_sum, mul_sum]
  simp only [sum_neg_distrib, sum_add_distrib] at hp hr hR
  try simp only [hcX]
  try simp only [hcP, hcW] at hR
  linarith

end Common.CellForm

#print axioms Common.CellForm.off_labels
