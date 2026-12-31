import Audit.Common.CellForm.CheckLemmas

/-!
# Tests of the definitions, part 2 of 3: the data of the example and the field, the profile and the model

The example is described in `Check.lean`.
-/

namespace Common.CellForm.Check

open MeasureTheory Set Matrix Polynomial UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ComplexOrder

noncomputable section

/-! ### The data -/

def G0 : Globals where
  m := 19
  lmax := 1
  w := ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 10, fun _ _ => 10, fun _ _ => 10⟩
  Om := 201 / 100
  nh := 1
  κ := fun _ => 1
  ζ := fun _ => 1
  b := fun _ _ => ez
  g := fun _ _ => Eg
  Ξ := fun _ ι _ => if ι = 0 then Eg else 0

def C0 : CellSpec where
  K := ⟨1, 2, 0, 1⟩
  J := 0
  nt := fun _ => 1
  ψ := fun _ _ _ => ez
  τ := fun _ => 1
  gradp := fun _ _ => 0

def U0 : Fld := ⟨fun _ => ez, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

def P0 : Profile where
  S := fun p => (phiR p.2 / 100) • Dm
  G := fun p => (phiR p.2 / 100) • Dm
  W := fun p => (phiR p.2 / 100) • er
  O := fun p => (phiR p.2 / 100) • er

def M0 : Model where
  harm := harm
  S := fun a _ => if a ∈ harm then ((1 / 100 : ℝ) : ℂ) • ofRealMat Dm else 0
  G := fun a _ => if a ∈ harm then ((1 / 100 : ℝ) : ℂ) • ofRealMat Dm else 0
  W := fun a _ => if a ∈ harm then ((1 / 100 : ℝ) : ℂ) • toVec er else 0
  O := fun a _ => if a ∈ harm then ((1 / 100 : ℝ) : ℂ) • toVec er else 0

def B0 : Bas := ⟨legendre 1 2, legendre 0 1⟩

def N0 : Num G0 C0 where
  q := 2
  Q := 4
  bas := B0
  e := fun _ => 1
  eω := fun _ => 1
  Tω := fun _ => 10
  Ts := fun _ => 10
  Tv := fun _ => 10
  aω := fun _ => 9
  aS := fun _ => 9
  aV := fun _ => 9
  Aω := fun _ => 0
  As := fun _ => 0
  Av := fun _ => 0
  avK := fun _ => 2
  βs := fun _ => 1
  βv := fun _ => 1
  lamS := fun _ => 1
  lamV := fun _ => 1
  γ := fun _ => 1
  xω := fun _ => 1
  xs := fun _ => 1
  xv := fun _ => 1
  ups := fun _ => 5
  y0 := fun _ => 1
  y1 := fun _ => 1
  y2 := fun _ => 1
  yn0 := fun _ => 1
  yn1 := fun _ => 1
  yn2 := fun _ => 1
  δf := fun _ => 1 / 50
  υf := fun _ => 1
  Λb := fun _ => 1
  α := fun _ _ => 1 / 3
  wS := fun _ _ => 1 / 5
  wV := fun _ _ => 1 / 5
  near := fun _ _ => true
  ℓ := 1
  L := 1
  υ := 1
  υb := 1
  γo := 1
  γD := 1
  β0 := 1
  Υ := 1
  β' := 0
  υL := 0
  υH := 0
  θB := 1 / 2
  N := 0
  lb := 0
  Jh := 0
  lam := 1
  g0 := 1
  g1 := 1
  κ7 := 2
  lamP := fun _ => 1
  g0P := fun _ => 1
  g1P := fun _ => 1
  σd := fun _ => 1 / 10
  γd := fun _ => 1 / 10
  Sd := fun _ => 1 / 10
  Gd := fun _ => 1 / 10
  Wd := fun _ => 1 / 10
  Od := fun _ => 1 / 10
  κd := fun _ => 3
  eS := 1 / 100
  eG := 1 / 100
  eW := 1 / 100
  eO := 1 / 100
  eS' := 0
  eG' := 0
  eW' := 0
  eO' := 0
  eb := 0
  eX := 0
  xD := 0
  a0 := 2 / 19
  εa := 1 / 100
  bst := fun _ ι _ => if ι = 0 then ez else 0
  Xst := fun _ ι _ => if ι = 0 then Eg else 0
  ny := fun _ => 1
  nz := fun _ => 1
  St := fun _ => 0
  Vt := fun _ =>
    { toFun := fun T p => T (Sum.inr 0) • co C0.K B0 (fun _ => ez) p.1 p.2
      map_add' := fun a b => by
        funext p
        exact add_smul (a (Sum.inr 0)) (b (Sum.inr 0)) _
      map_smul' := fun c a => by
        funext p
        exact mul_smul c (a (Sum.inr 0)) _ }
  Em := fun _ => 0
  Eωm := fun _ => 0
  Tm := fun _ => 0
  gy0 := fun _ => Matrix.of fun _ => Sum.elim (fun _ => 0) fun _ => ∫ x, ⟪ez, (1 / 2 : ℂ) • ez⟫_ℂ ∂C0.K.mu
  gyV := fun _ => 0
  gyZ := fun _ => 0
  K0 := fun _ => 0
  ne := 1
  wp := fun _ => Matrix.of fun _ _ => 1
  ρ := fun _ => Matrix.of fun _ _ => 1
  M := fun _ _ => 1

def t0 (j : Label) : Unk N0 j := Sum.elim (fun _ => 0) fun _ => if j = 0 then 1 else 0

/-! ### The facts about the data -/

lemma mem_res (ι : Label) : ι ∈ res G0 C0 ↔ ι.1 = 0 ∧ -1 ≤ ι.2 ∧ ι.2 ≤ 1 := by
  simp only [res, G0, C0, Finset.mem_product, Finset.mem_Icc, Nat.cast_zero, neg_zero, Nat.cast_one]
  omega

lemma zero_mem_res : (0 : Label) ∈ res G0 C0 := by
  rw [mem_res]
  decide

lemma shifts : Shifts M0 = {1} := by
  show (harm.image fun a => a.2.natAbs).erase 0 = {1}
  decide

lemma card_Dl (l : ℤ) : ((Dl G0 M0 l).card : ℝ) ≤ 1 := by
  have h : (Dl G0 M0 l).card ≤ 1 := by
    unfold Dl
    rw [shifts]
    exact (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast h

lemma kappa9_le : κ9 ≤ 3 / 2 := by
  unfold κ9
  have h : (2 : ℝ) ≤ √8 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma kappa9_nonneg : 0 ≤ κ9 := by
  unfold κ9
  positivity

lemma cS_eq (p : Pos × Ang) : P0.cS p = M0.Sm p := by
  show ofRealMat ((phiR p.2 / 100) • Dm) = ∑ a ∈ harm, wave a p.2 • M0.S a p.1
  simp only [M0]
  rw [part_sum harm subset_rfl, sum_harm, ofReal_smul_mat, smul_smul]
  congr 1
  push_cast
  ring

lemma cG_eq (p : Pos × Ang) : P0.cG p = M0.Gm p := cS_eq p

lemma cW_eq (p : Pos × Ang) : P0.cW p = M0.Wm p := by
  show toVec ((phiR p.2 / 100) • er) = ∑ a ∈ harm, wave a p.2 • M0.W a p.1
  simp only [M0]
  rw [part_sum harm subset_rfl, sum_harm, toVec_smul, smul_smul]
  congr 1
  push_cast
  ring

lemma cO_eq (p : Pos × Ang) : P0.cO p = M0.Om p := cW_eq p

lemma mu_univ_ne_zero : C0.K.mu univ ≠ 0 := by
  have h1 : volume C0.K.set ≤ C0.K.mu univ := by
    show volume C0.K.set ≤ muA C0.K.set univ
    rw [muA, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← setLIntegral_one]
    refine setLIntegral_mono (by fun_prop) fun x hx => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hx.1.1
  have h2 : volume C0.K.set = 1 := by
    show volume (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) = 1
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  rw [h2] at h1
  exact (lt_of_lt_of_le one_pos h1).ne'

lemma tests0 : Tests G0 C0 where
  cont := fun _ _ _ => continuousOn_const
  posDef := by
    intro ι _
    have hpos : 0 < C0.K.mu.real univ := ENNReal.toReal_pos mu_univ_ne_zero (measure_ne_top _ _)
    have h : gram C0 ι = Matrix.diagonal fun _ => ((C0.K.mu.real univ : ℝ) : ℂ) := by
      ext c c'
      have hc : c = c' := @Subsingleton.elim (Fin 1) _ c c'
      subst hc
      have h1 : ⟪ez, ez⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, norm_ez]
        norm_num
      rw [diagonal_apply_eq]
      show ∫ _, ⟪ez, ez⟫_ℂ ∂C0.K.mu = _
      rw [integral_const, h1, Complex.real_smul, mul_one]
    rw [h]
    exact PosDef.diagonal fun _ => Complex.zero_lt_real.mpr hpos

lemma field0 : Fld.Good G0.m C0.K.set U0 where
  v2 := memLp_const ez
  s2 := memLp_const 0
  sr2 := memLp_const 0
  st2 := memLp_const 0
  sz2 := memLp_const 0
  dtheta_v := by
    intro ι
    refine ae_of_all _ fun x => ?_
    have hs : hat U0.s ι x = 0 := hat_zero' ι x
    have hv : hat U0.v ι x = if ι = 0 then ez else 0 := hat_const (fun _ => ez) ι x
    have hc : column (0 : Fam) 1 = 0 := by
      ext i
      simp [column]
    rw [hs, hv, hc, smul_zero]
    split_ifs with h
    · subst h
      have h0 : kOf G0.m (0 : Label) = 0 := by simp [kOf]
      rw [h0, Nvec_apply]
      ext i
      fin_cases i <;> simp [ez, toVec]
    · rw [map_zero]
  dtheta_s := by
    intro ι
    refine ae_of_all _ fun x => ?_
    have hs : hat U0.s ι x = 0 := hat_zero' ι x
    have ht : hat U0.st ι x = 0 := hat_zero' ι x
    rw [hs, ht, smul_zero, map_zero]

lemma abs_Dm (i j : Fin 3) : |Dm i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [Dm]

lemma abs_er (i : Fin 3) : |er i| ≤ 1 := by
  fin_cases i <;> simp [er]

lemma abs_c (θ : Ang) : |phiR θ / 100| ≤ 1 / 25 := by
  have h := abs_phiR θ
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
  linarith

lemma meas0 : P0.Meas C0.K.set := by
  have h : AEStronglyMeasurable (fun p : Pos × Ang => phiR p.2 / 100) (muT C0.K.set) :=
    ((continuous_phiR.comp continuous_snd).div_const 100).aestronglyMeasurable
  have hm : Continuous fun r : ℝ => r • Dm := continuous_id.smul continuous_const
  have hv : Continuous fun r : ℝ => r • er := continuous_id.smul continuous_const
  exact ⟨hm.comp_aestronglyMeasurable h, hm.comp_aestronglyMeasurable h, hv.comp_aestronglyMeasurable h,
    hv.comp_aestronglyMeasurable h⟩

lemma bdd0 : P0.Bounded C0.K.set := by
  refine ⟨1, ae_of_all _ fun p => ?_⟩
  have hc : |phiR p.2 / 100| ≤ 1 := (abs_c p.2).trans (by norm_num)
  have h1 : ∀ i j, |((phiR p.2 / 100) • Dm) i j| ≤ 1 := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_le_mul hc (abs_Dm i j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h2 : ∀ i, |((phiR p.2 / 100) • er) i| ≤ 1 := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_le_mul hc (abs_er i) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact ⟨fun i j => ⟨h1 i j, h1 i j⟩, fun i => ⟨h2 i, h2 i⟩⟩

lemma model0 : M0.Good C0.K.set where
  neg_mem := harm_neg
  cont := fun _ => ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const⟩
  symm := by
    intro a x _
    have h : (ofRealMat Dm).IsSymm := (isSymm_diagonal _).map _
    show (if a ∈ harm then ((1 / 100 : ℝ) : ℂ) • ofRealMat Dm else 0).IsSymm
    split_ifs
    · exact h.smul _
    · exact isSymm_zero
  conj_neg := by
    intro a x _
    have hm : (((1 / 100 : ℝ) : ℂ) • ofRealMat Dm).map (starRingEnd ℂ) = ((1 / 100 : ℝ) : ℂ) • ofRealMat Dm := by
      ext i j
      simp [ofRealMat, Complex.conj_ofReal, map_ofNat]
    have hv : vconj (((1 / 100 : ℝ) : ℂ) • toVec er) = ((1 / 100 : ℝ) : ℂ) • toVec er := by
      ext i
      simp [vconj, toVec, Complex.conj_ofReal, map_ofNat]
    have hm0 : (0 : Mat).map (starRingEnd ℂ) = 0 := by
      ext i j
      simp
    have hv0 : vconj (0 : Vec) = 0 := by
      ext i
      simp [vconj]
    simp only [M0, harm_neg_iff]
    split_ifs
    · exact ⟨hm.symm, hm.symm, hv.symm, hv.symm⟩
    · exact ⟨hm0.symm, hm0.symm, hv0.symm, hv0.symm⟩
  zero := by
    intro a ha x
    have h : a ∉ harm := ha
    simp [M0, h]

lemma weights0 : G0.w.Bounded C0.K.set := by
  refine ⟨10, fun ι => ⟨⟨aestronglyMeasurable_const, aestronglyMeasurable_const, aestronglyMeasurable_const,
    aestronglyMeasurable_const, aestronglyMeasurable_const⟩, ae_of_all _ fun x => ?_⟩⟩
  norm_num [G0]

lemma box0 : H1box N0 where
  r_nonneg := by norm_num [C0]
  r_lt := by norm_num [C0]
  z_lt := by norm_num [C0]
  two_le_q := le_rfl
  q_add_two := le_rfl
  axis := fun h => absurd h (by norm_num [C0])
  rbasis := ⟨fun _ => isOrthonormalSystem_legendre (by norm_num [C0]), fun h => absurd h (by norm_num [C0])⟩
  zbasis := isOrthonormalSystem_legendre (by norm_num [C0])

lemma int_basis (r₁ r₂ : ℝ) (h : r₁ < r₂) (hl : r₂ - r₁ = 1) (b : ℕ → ℝ[X]) (hb : IsOrthonormalSystem r₁ r₂ b)
    (i : ℕ) : (∫ x in Icc r₁ r₂, (b i).eval x) ^ 2 = if i = 0 then 1 else 0 := by
  obtain ⟨c, hc⟩ : ∃ c, b 0 = Polynomial.C c := ⟨_, eq_C_of_natDegree_eq_zero (hb.1 0)⟩
  have hcc : c * c = 1 := by
    have := hb.2 0 0
    simpa [ip, hc, intervalIntegral.integral_const, hl] using this
  have hI : ∫ x in Icc r₁ r₂, (b i).eval x = ∫ x in r₁..r₂, (b i).eval x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.le]
  have h0 : ip r₁ r₂ (b i) (b 0) = c * ∫ x in r₁..r₂, (b i).eval x := by
    unfold ip
    rw [hc, ← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    rw [eval_C, mul_comm]
  have h1 : ∫ x in Icc r₁ r₂, (b i).eval x = c * if i = 0 then 1 else 0 := by
    rw [hI, ← hb.2 i 0, h0, ← mul_assoc, hcc, one_mul]
  rw [h1, mul_pow, sq c, hcc, one_mul]
  split_ifs <;> norm_num

lemma nu0 : C0.K.nu = volume.restrict C0.K.set := by
  unfold Rect.nu
  rw [if_neg]
  norm_num [C0]

lemma vol0 : volume.real C0.K.set = 1 := by
  show volume.real (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) = 1
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  norm_num

lemma co_ez (i k : ℕ) : ‖co C0.K B0 (fun _ => ez) i k‖ ^ 2 = if i = 0 then (if k = 0 then 1 else 0) else 0 := by
  have h : co C0.K B0 (fun _ => ez) i k
      = ((∫ x in Icc (1 : ℝ) 2, (B0.r i).eval x) * ∫ z in Icc (0 : ℝ) 1, (B0.z k).eval z) • ez := by
    unfold co
    rw [nu0, integral_smul_const]
    congr 1
    show ∫ x in Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1, (B0.r i).eval x.1 * (B0.z k).eval x.2 = _
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod_mul (fun r => (B0.r i).eval r) (fun z => (B0.z k).eval z) _ _
  have h1 := int_basis 1 2 (by norm_num) (by norm_num) _ (isOrthonormalSystem_legendre (by norm_num)) i
  have h2 := int_basis 0 1 (by norm_num) (by norm_num) _ (isOrthonormalSystem_legendre (by norm_num)) k
  rw [h, norm_smul, norm_ez, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
  show _ ^ 2 * _ ^ 2 = _
  unfold B0
  rw [h1, h2]
  split_ifs <;> norm_num

lemma qsq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Rect) (B : Bas) (d : ℕ) :
    qsq K B d (fun _ => (0 : E)) = 0 := by
  simp [qsq, nsq, psq, co]

lemma qsq_ez : qsq C0.K B0 3 (fun _ => ez) = 0 := by
  have h1 : nsq C0.K (fun _ => ez) = 1 := by
    unfold nsq
    rw [nu0, integral_const, norm_ez, measureReal_restrict_apply_univ, vol0]
    norm_num
  have h2 : psq C0.K B0 3 (fun _ => ez) = 1 := by
    unfold psq
    simp_rw [co_ez]
    simp
  rw [qsq, h1, h2, sub_self]

lemma rep0 : Rep N0 U0 t0 where
  coeff := by
    refine ⟨fun ι _ p => ?_, fun ι _ p => ?_⟩
    · have h : hat U0.s ι = fun _ => 0 := funext fun x => hat_zero' ι x
      rw [h]
      show co C0.K B0 (fun _ => (0 : Fam)) p.1 p.2 = 0
      simp [co]
    · have h : hat U0.v ι = fun _ => if ι = 0 then ez else 0 := funext fun x => hat_const (fun _ => ez) ι x
      show co C0.K B0 (hat U0.v ι) p.1 p.2 = (if ι = 0 then (1 : ℂ) else 0) • co C0.K B0 (fun _ => ez) p.1 p.2
      rw [h]
      split_ifs
      · rw [one_smul]
      · simp [co]
  energy := by
    have hs : ∀ ι, hat U0.s ι = fun _ => 0 := fun ι => funext fun x => hat_zero' ι x
    have hg : ∀ ι x, gradSq U0 ι x = 0 := by
      intro ι x
      have h1 : hat U0.sr ι x = 0 := hat_zero' ι x
      have h2 : hat U0.st ι x = 0 := hat_zero' ι x
      have h3 : hat U0.sz ι x = 0 := hat_zero' ι x
      simp [gradSq, h1, h2, h3]
    have hgc : ∀ ι x, gradCurlSq U0 ι x = 0 := by
      intro ι x
      have h1 : hat U0.sr ι x = 0 := hat_zero' ι x
      have h2 : hat U0.st ι x = 0 := hat_zero' ι x
      have h3 : hat U0.sz ι x = 0 := hat_zero' ι x
      simp [gradCurlSq, h1, h2, h3]
    have hq : ∀ v : Fin 1 ⊕ Fin 1 → ℂ, qf (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) v = 0 := by
      intro v
      simp [qf]
    refine ⟨fun ι _ => ?_, fun ι _ => ?_, fun ι _ => ?_⟩
    · have e : qf (N0.Em ι) (t0 ι) = 0 := hq _
      rw [e, hs, qsq_zero]
      simp [hg]
    · have e : qf (N0.Eωm ι) (t0 ι) = 0 := hq _
      have hc : (fun x => curl (hat U0.s ι x)) = fun _ => 0 := by
        funext x
        rw [hs, map_zero]
      rw [e, hc, qsq_zero]
      simp [hgc]
    · have e : qf (N0.Tm ι) (t0 ι) = 0 := hq _
      have hv : hat U0.v ι = fun _ => if ι = 0 then ez else 0 := funext fun x => hat_const (fun _ => ez) ι x
      have h0 : qsq C0.K B0 3 (hat U0.v ι) = 0 := by
        rw [hv]
        split_ifs
        · exact qsq_ez
        · exact qsq_zero _ _ _
      show qsq C0.K B0 3 (hat U0.v ι) ≤ qf (N0.Tm ι) (t0 ι) + qsq C0.K B0 4 (hat U0.s ι) / LamV N0
      rw [h0, e, hs, qsq_zero]
      simp
  row := by
    intro ι _ c
    have h1 : hat U0.sr ι = fun _ => 0 := funext fun x => hat_zero' ι x
    have h2 : hat U0.st ι = fun _ => 0 := funext fun x => hat_zero' ι x
    have h3 : hat U0.sz ι = fun _ => 0 := funext fun x => hat_zero' ι x
    have h4 : hat U0.s ι = fun _ => 0 := funext fun x => hat_zero' ι x
    have h5 : hat U0.v ι = fun _ => if ι = 0 then ez else 0 := funext fun x => hat_const (fun _ => ez) ι x
    have hf : ι = 0 → modelFreq N0 ι = 0 := by
      rintro rfl
      simp [modelFreq]
    have hL : ∀ x, linPart U0 (C0.gradp ι) (modelFreq N0 ι) ι x = if ι = 0 then (1 / 2 : ℂ) • ez else 0 := by
      intro x
      have hc : ∀ j, column (0 : Fam) j = 0 := by
        intro j
        ext i
        simp [column]
      have hp : C0.gradp ι x = 0 := rfl
      unfold linPart
      rw [h1, h2, h3, h4, h5, hp]
      simp only [hc]
      split_ifs with h
      · rw [hf h]
        simp
      · simp
    have hM : rowMat N0 ι = N0.gy0 ι := by
      have a : N0.gyZ ι = 0 := rfl
      have b : N0.gyV ι = 0 := rfl
      unfold rowMat
      rw [a, b, smul_zero, smul_zero, add_zero, add_zero]
    have hR : (rowMat N0 ι *ᵥ t0 ι) c
        = (∫ x, ⟪ez, (1 / 2 : ℂ) • ez⟫_ℂ ∂C0.K.mu) * (if ι = 0 then 1 else 0) := by
      rw [hM]
      show ∑ k : Fin 1 ⊕ Fin 1, N0.gy0 ι c k * t0 ι k = _
      rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      show 0 * 0 + _ = _
      rw [zero_mul, zero_add]
      rfl
    rw [hR]
    simp only [hL]
    show ∫ x, ⟪ez, if ι = 0 then (1 / 2 : ℂ) • ez else 0⟫_ℂ ∂C0.K.mu = _
    split_ifs
    · rw [mul_one]
    · simp

lemma G00_zero (x : Pos) : P0.G00 x = 0 := by
  ext i j
  show ∫ θ, ((phiR θ / 100) • Dm) i j ∂angVol = 0
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [integral_mul_const, integral_div, integral_phiR]
  simp

lemma quad_le (c : ℝ) (hc : |c| ≤ 1) (a : Fin 3 → ℝ) : a ⬝ᵥ ((c • Dm) *ᵥ a) ≤ 1 * (a ⬝ᵥ a) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  have e : a ⬝ᵥ ((c • Dm) *ᵥ a) = c * (a 0 * a 0) - c * (a 1 * a 1) := by
    simp [Dm, smul_mulVec, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
    ring
  have e' : a ⬝ᵥ a = a 0 * a 0 + a 1 * a 1 + a 2 * a 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [e, e', one_mul]
  have p : c * (a 0 * a 0) ≤ 1 * (a 0 * a 0) := mul_le_mul_of_nonneg_right h2 (mul_self_nonneg _)
  have q : -1 * (a 1 * a 1) ≤ c * (a 1 * a 1) := mul_le_mul_of_nonneg_right h1 (mul_self_nonneg _)
  linarith [mul_self_nonneg (a 2)]

lemma pointwise0 (p : Pos × Ang) :
    (P0.S p).IsSymm ∧ (∀ a : Fin 3 → ℝ, a ⬝ᵥ (P0.S p *ᵥ a) ≤ 1 * (a ⬝ᵥ a)) ∧ (P0.G p).trace = 0 ∧
      opNorm (ofRealMat (P0.G p - P0.G00 p.1)) ≤ 1 := by
  have hc : |phiR p.2 / 100| ≤ 1 := (abs_c p.2).trans (by norm_num)
  refine ⟨(isSymm_diagonal _).smul _, quad_le _ hc, ?_, ?_⟩
  · show ((phiR p.2 / 100) • Dm).trace = 0
    rw [trace_smul]
    simp [Dm, trace_diagonal, Fin.sum_univ_three]
  · rw [G00_zero, sub_zero]
    show opNorm (ofRealMat ((phiR p.2 / 100) • Dm)) ≤ 1
    rw [ofReal_smul_mat]
    refine opNorm_smul_Dm _ ?_
    rwa [Complex.norm_real, Real.norm_eq_abs]

lemma mean0 (x : Pos) : opNorm (ofRealMat (P0.G00 x)) ≤ 1 := by
  rw [G00_zero, ofRealMat_zero, opNorm_zero']
  exact zero_le_one

lemma h3t0 : H3true N0 P0 where
  g0_nonneg := zero_le_one
  g1_nonneg := zero_le_one
  kappa := by
    show √(7 / 2) ≤ 2
    rw [Real.sqrt_le_iff]
    norm_num
  pointwise := ae_of_all _ pointwise0
  mean := ae_of_all _ mean0

lemma h3p0 : H3point N0 P0 where
  meas := ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, aestronglyMeasurable_const⟩
  bounded := ⟨1, ae_of_all _ fun x => by simp [N0]⟩
  nonneg := ae_of_all _ fun x => ⟨zero_le_one, zero_le_one⟩
  pointwise := ae_of_all _ fun p => ⟨(pointwise0 p).2.1, (pointwise0 p).2.2.2⟩
  mean := ae_of_all _ mean0

end

end Common.CellForm.Check
