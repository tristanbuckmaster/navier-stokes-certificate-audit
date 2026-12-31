import Audit.bounds.SubCellAngle

/-!
# `_sub_cell_suprema`: the hypotheses that the outputs share, sums over labels, the exact field

Page: `second_model_suprema.md`, steps 6 and 7. `Run` is what the outputs assume of the run of the program.
`label_cut` is what the two degrees miss for one label, `weighted_low` the weighted sum over labels, `peak_low` the
largest norm over the samples.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-- The hypotheses that all outputs share. `L h` is what the program computes for label `h`. -/
structure Run (P : Proposals nh) (T : Tables) (C : Coefs nh nct ncx) (zt zx : Float64Val)
    (czT : Fin (nodeCount P.nt) → Float64Val) (czX : Fin (nodeCount P.nx) → Float64Val)
    (hn : Fin (nodeCount P.nx) → Float64Val) (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx))
    (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) : Prop where
  ok : SubCellOk M D
  nt0 : 4 ≤ P.nt
  nt1 : P.nt ≤ 64
  nx0 : 4 ≤ P.nx
  nx1 : P.nx ≤ 64
  hzt : zt ∈ ezT M D P.nt P.nx
  hzx : zx ∈ ezX M P.nx
  testT : zt.IsFin ∧ 1 ≤ zt.val
  testX : zx.IsFin ∧ 1 ≤ zx.val
  testK : (kappa M D P.nt P.nx).val ≤ 1000001 / 10 ^ 12
  hct : czT ∈ chebyshev_zeros M (nodeCount P.nt)
  hcx : czX ∈ chebyshev_zeros M (nodeCount P.nx)
  hhn : hn ∈ hNodes M D czX
  hL : ∀ h, L h ∈ label M D P T C zt zx (tNodes M D czT) hn h
  step1t : ∀ h, Step1 M (a h) (fun c => ((L h).maj c).t) (fun c => ((L h).maj c).fqSeg)
  step1x : ∀ h, Step1 M (fun c η ξ => a h c ξ η) (fun c => ((L h).maj c).x) (fun c => ((L h).maj c).ftSeg)
  step4 : ∀ h, Step4 (a h) (L h) (yT M D czT) (yH D hn)
  noloss : ∀ h, NoLoss M zt zx (L h)

lemma unbounded_neg {x : ℝ} (hx : IsFloat64Unbounded x) : IsFloat64Unbounded (-x) := by
  rcases hx with ⟨m, e, hm, he, rfl⟩
  exact ⟨-m, e, by simpa [abs_neg] using hm, he, by push_cast; ring⟩

/-! ## Numbers that are never below 0 -/

lemma nn_sqrt {s : Float64Val} (h : NonNegOrInf s) : NonNegOrInf (M.sqrt_rn s) := by
  refine ⟨fun hneg => ?_, fun f => by rw [sqrt_rn_val M f]; exact rn_nonneg M (Real.sqrt_nonneg _)⟩
  rw [M.sqrt_rn_eq] at hneg
  rcases s with ⟨y, hy⟩ | _ | _ | _
  · simp only at hneg
    split_ifs at hneg with h0
    unfold roundRNVal at hneg
    split_ifs at hneg with h1 h2
    have z : Real.sqrt y = 0 := le_antisymm (not_lt.1 h2) (Real.sqrt_nonneg _)
    rw [z, rn_zero, abs_zero] at h1
    exact h1 omegaMax_nonneg
  all_goals simp at hneg

lemma nn_rss {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : r ∈ rss M x) : NonNegOrInf r := by
  unfold rss at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact nn_sqrt M (Assume.torch.sum_lower M hs fun i => nn_square M (x i)).1

variable {P : Proposals nh} {T : Tables} {C : Coefs nh nct ncx} {zt zx : Float64Val}
  {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
  {hn : Fin (nodeCount P.nx) → Float64Val} {L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)}
  {a : Fin nh → Fin 24 → ℝ → ℝ → ℂ}

lemma nn_label (H : Run M D P T C zt zx czT czX hn L a) (h : Fin nh) (p : Fin 4) :
    NonNegOrInf ((L h).fTq p) ∧ NonNegOrInf ((L h).fXq p) ∧ NonNegOrInf ((L h).boundH p) := by
  have hL := H.hL h
  unfold label at hL
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at hL
  obtain ⟨maj, -, ee, -, amp, -, gT, -, gX, -, mT, -, mX, -, mftv, -, mfqv, -, md, -, nodeR, hnR,
    nodeH, hnH, rndH, hrH, fTq, hfT, fXq, hfX, e⟩ := hL
  rw [e]
  dsimp only
  have n1 := nn_rss M (hfT p)
  have n2 := nn_rss M (hfX p)
  refine ⟨n1, n2, ?_⟩
  have nH : NonNegOrInf (nodeH p) := by
    obtain ⟨⟨k, hk⟩, -⟩ := hnH p
    rw [hk]; exact nn_rss M (hnR p k)
  have nr := nn_rss M (hrH p)
  have z1 : NonNegOrInf zt := nonNegOrInf_of_fin H.testT.1 (le_trans zero_le_one H.testT.2)
  have z2 : NonNegOrInf zx := nonNegOrInf_of_fin H.testX.1 (le_trans zero_le_one H.testX.2)
  have ru0 : (0 : ℝ) ≤ 1 + 9000 * u := by have := u_pos; linarith
  have ru : NonNegOrInf (ru1 M) := nonNegOrInf_of_fin (roundUp_ge M).1 (le_trans ru0 (roundUp_ge M).2.1)
  unfold ez
  exact nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M z1 (nonNegOrInf_add_rn M
    (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M z2 (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M nH nr) n2)) n2)
    n1)) n1) ru

/-! ## What the degrees miss, for one label -/

/-- The cut series of the part `p` of one label, in `ξ` and in `η`, are within `fTq`, `fXq`. -/
lemma label_cut (H : Run M D P T C zt zx czT czX hn L a) (h : Fin nh) (p : Fin 4)
    (ft : ((L h).fTq p).IsFin) (fx : ((L h).fXq p).IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
      Real.sqrt (∑ i, ‖a h (comp p i) ξ η - ChebyshevCut.chebCut P.nt (fun t => a h (comp p i) t η) ξ‖ ^ 2)
          ≤ (1 + 11 * u) * ((L h).fTq p).val ∧
      Real.sqrt (∑ i, ‖a h (comp p i) ξ η - ChebyshevCut.chebCut P.nx (fun t => a h (comp p i) ξ t) η‖ ^ 2)
          ≤ (1 + 11 * u) * ((L h).fXq p).val := by
  intro ξ hξ η hη
  have hL := H.hL h
  unfold label at hL
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at hL
  obtain ⟨maj, -, ee, -, amp, -, gT, hgT, gX, hgX, mT, hmT, mX, hmX, mftv, -, mfqv, -, md, -, nodeR, -,
    nodeH, -, rndH, -, fTq, hfT, fXq, hfX, e⟩ := hL
  have s1 := H.step1t h
  have s2 := H.step1x h
  have nl := H.noloss h
  rw [e] at ft fx s1 s2 nl ⊢
  dsimp only at ft fx s1 s2 ⊢
  have ten : partSize p + 1 ≤ 10 := by fin_cases p <;> simp [partSize]
  obtain ⟨rtf, -, e1l⟩ := rss_lower M (hfT p) ft (fun i => nl.sqT (comp p i))
  obtain ⟨rxf, -, e2l⟩ := rss_lower M (hfX p) fx (fun i => nl.sqX (comp p i))
  have rt : ∀ i, ‖a h (comp p i) ξ η - ChebyshevCut.chebCut P.nt (fun t => a h (comp p i) t η) ξ‖ ≤
      |(M.mul_rn (M.mul_rn (mT (comp p i)) (ru1 M)) (maj (comp p i)).fqSeg).val| := fun i =>
    rest_cut M H.nt0 H.nt1 hgT (hmT (comp p i)) rfl (rtf i) (s1 (comp p i)) (nl.twoT _) (nl.geoT _)
      (nl.upT _) (nl.segT _) hη hξ
  have rx : ∀ i, ‖a h (comp p i) ξ η - ChebyshevCut.chebCut P.nx (fun t => a h (comp p i) ξ t) η‖ ≤
      |(M.mul_rn (M.mul_rn (mX (comp p i)) (ru1 M)) (maj (comp p i)).ftSeg).val| := fun i =>
    rest_cut M H.nx0 H.nx1 hgX (hmX (comp p i)) rfl (rxf i) (f := fun η ξ => a h (comp p i) ξ η)
      (s2 (comp p i)) (nl.twoX _) (nl.geoX _) (nl.upX _) (nl.segX _) hξ hη
  constructor
  · refine le_trans (sqrt_sum_le (fun i => norm_nonneg _) rt) ?_
    simp only [sq_abs]
    exact pow_small _ ten (Real.sqrt_nonneg _) e1l
  · refine le_trans (sqrt_sum_le (fun i => norm_nonneg _) rx) ?_
    simp only [sq_abs]
    exact pow_small _ ten (Real.sqrt_nonneg _) e2l

/-! ## Sums over labels -/

lemma weight_cases (h : Fin nh) : (weight D h).IsFin ∧ ((weight D h).val = 1 ∨ (weight D h).val = 2) := by
  unfold weight
  split_ifs
  · exact ⟨trivial, Or.inl val_float64One⟩
  · exact ⟨trivial, Or.inr rfl⟩

lemma weight_nonneg (h : Fin nh) : 0 ≤ (weight D h).val := by
  rcases (weight_cases D h).2 with e | e <;> rw [e] <;> norm_num

/-- A finite `weighted` sum of numbers `≥ 0`. -/
lemma weighted_low (many : nh ≤ 1200) (S : Finset (Fin nh)) {v : Fin nh → Float64Val}
    (nn : ∀ h ∈ S, NonNegOrInf (v h)) {r : Float64Val} (hr : r ∈ weighted M D S v) (rf : r.IsFin) :
    (∀ h ∈ S, (v h).IsFin) ∧ 0 ≤ r.val ∧ (1 - 1201 * u) * ∑ h ∈ S, (weight D h).val * (v h).val ≤ r.val := by
  have u0 := u_pos
  have u1 := u_small
  have nnw : ∀ h, NonNegOrInf (weight D h) := fun h =>
    nonNegOrInf_of_fin (weight_cases D h).1 (weight_nonneg D h)
  have nt : ∀ k : Fin S.card, NonNegOrInf (M.mul_rn (v (S.equivFin.symm k).1) (weight D (S.equivFin.symm k).1)) :=
    fun k => nonNegOrInf_mul_rn M (nn _ (S.equivFin.symm k).2) (nnw _)
  obtain ⟨rn0, low⟩ := Assume.torch.sum_lower M hr nt
  obtain ⟨terms, bound⟩ := low rf
  have fin : ∀ h ∈ S, (v h).IsFin := by
    intro h hh
    have := (mul_rn_isFin_args M (terms (S.equivFin ⟨h, hh⟩))).1
    simpa using this
  refine ⟨fin, rn0.2 rf, le_trans ?_ bound⟩
  have each : ∀ h ∈ S, ∀ (t : (M.mul_rn (v h) (weight D h)).IsFin),
      (1 - u) * ((weight D h).val * (v h).val) ≤ (M.mul_rn (v h) (weight D h)).val := by
    intro h hh t
    have vf := fin h hh
    have v0 : 0 ≤ (v h).val := (nn h hh).2 vf
    rw [mul_rn_val M t]
    rcases (weight_cases D h).2 with e | e
    · rw [e, mul_one, one_mul, rn_of_unbounded M (isFloat64Unbounded_val vf)]
      exact mul_le_of_le_one_left v0 one_sub_u_le_one
    · rw [e]
      have := rn_add_ge M (isFloat64Unbounded_val vf) (isFloat64Unbounded_val vf) (add_nonneg v0 v0)
      rw [← two_mul] at this
      rw [mul_comm (v h).val]
      exact this
  have eS : ∑ k : Fin S.card, (M.mul_rn (v (S.equivFin.symm k).1) (weight D (S.equivFin.symm k).1)).val
      = ∑ h ∈ S, (M.mul_rn (v h) (weight D h)).val := by
    rw [← Finset.sum_coe_sort S fun h => (M.mul_rn (v h) (weight D h)).val]
    exact Equiv.sum_comp S.equivFin.symm fun x : S => (M.mul_rn (v x.1) (weight D x.1)).val
  have sum1 : (1 - u) * ∑ h ∈ S, (weight D h).val * (v h).val
      ≤ ∑ k : Fin S.card, (M.mul_rn (v (S.equivFin.symm k).1) (weight D (S.equivFin.symm k).1)).val := by
    rw [eS, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => each h hh ?_
    have := terms (S.equivFin ⟨h, hh⟩)
    simpa using this
  have card : S.card ≤ 1200 := le_trans (le_trans (Finset.card_le_univ S) (by simp)) many
  have X0 : 0 ≤ ∑ h ∈ S, (weight D h).val * (v h).val :=
    Finset.sum_nonneg fun h hh => mul_nonneg (weight_nonneg D h) ((nn h hh).2 (fin h hh))
  have p1 : 1 - 1200 * u ≤ (1 - u) ^ (S.card - 1) := by
    refine le_trans ?_ (bernoulli_one_sub_u _)
    have le1 : ((S.card - 1 : ℕ) : ℝ) ≤ 1200 := by exact_mod_cast (show S.card - 1 ≤ 1200 by omega)
    have := mul_le_mul_of_nonneg_right le1 u0.le
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sum1 (one_sub_u_pow_nonneg _))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ X0
  have c : 0 ≤ 1 - u := one_sub_u_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p1 c)
  have uu : 0 ≤ u * u := mul_nonneg u0.le u0.le
  have e : (1 - 1200 * u) * (1 - u) = 1 - 1201 * u + 1200 * (u * u) := by ring
  rw [e]; linarith

/-! ## Peaks over the samples -/

lemma peak_low {α : Type} [Fintype α] {k : ℕ} (hk : k + 1 ≤ 10) {V : α → Fin k → Float64Val} {r : Float64Val}
    (hr : r ∈ peakRss M V) (rf : r.IsFin) (kept : ∀ s i, Kept ((V s i).val * (V s i).val)) :
    ∀ s, 0 ≤ r.val ∧ Real.sqrt (∑ i, (V s i).val ^ 2) ≤ (1 + 11 * u) * r.val := by
  intro s
  unfold peakRss at hr
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at hr
  obtain ⟨q, hq, mx, hmx, rfl⟩ := hr
  obtain ⟨mxf, mx0⟩ := sqrt_rn_isFin_args M rf
  obtain ⟨-, hall⟩ := hmx
  set k0 := Fintype.equivFin α s with hk0
  have le : (q k0).le mx := by
    rcases hall with e | e
    · rw [e] at mxf; exact mxf.elim
    · exact e k0
  have qk := hq k0
  rw [hk0, Equiv.symm_apply_apply] at qk
  rw [← hk0] at qk
  have nnq : NonNegOrInf (q k0) := (Assume.torch.sum_lower M qk fun i => nn_square M (V s i)).1
  obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin mxf
  have qf : (q k0).IsFin := by
    rcases hq' : q k0 with ⟨y, hy⟩ | _ | _ | _
    · trivial
    · rw [hq', eb] at le; exact le.elim
    · exact absurd hq' nnq.1
    · rw [hq', eb] at le; exact le.elim
  have val : (q k0).val ≤ mx.val := by
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin qf
    rw [ey, eb] at le ⊢; exact le
  have q0 : 0 ≤ (q k0).val := nnq.2 qf
  have tv : |M.rn (Real.sqrt (q k0).val)| ≤ omegaMax := by
    have le1 : M.rn (Real.sqrt (q k0).val) ≤ M.rn (Real.sqrt mx.val) := rn_mono M (Real.sqrt_le_sqrt val)
    rw [abs_of_nonneg (rn_nonneg M (Real.sqrt_nonneg _))]
    have f := rf
    rw [sqrt_rn_finite M mxf mx0, roundRNVal_isFin_iff] at f
    exact le1.trans ((le_abs_self _).trans f)
  have tf : (M.sqrt_rn (q k0)).IsFin := by
    rw [sqrt_rn_finite M qf q0, roundRNVal_isFin_iff]; exact tv
  have t : M.sqrt_rn (q k0) ∈ rss M (V s) := by
    unfold rss
    simp only [Prog.mem_bind, Prog.mem_pure]
    exact ⟨q k0, qk, rfl⟩
  obtain ⟨-, t0, low⟩ := rss_lower M t tf (kept s)
  have tr : (M.sqrt_rn (q k0)).val ≤ (M.sqrt_rn mx).val := by
    rw [sqrt_rn_val M tf, sqrt_rn_val M rf]
    exact rn_mono M (Real.sqrt_le_sqrt val)
  exact ⟨le_trans t0 tr, pow_small _ hk (Real.sqrt_nonneg _) (low.trans tr)⟩

/-! ## The exact field -/

/-- `exp (i (j1 a1 + l a2))` of label `h`, with `j1 = n - l`. -/
noncomputable def wave (h : Fin nh) (α1 α2 : ℝ) : ℂ :=
  Complex.exp ((((((D.beta h).1 - (D.beta h).2 : ℤ) : ℝ) * α1 + ((D.beta h).2 : ℝ) * α2 : ℝ) : ℂ) * Complex.I)

/-- The part `p` of the field of the labels in `S` with the amplitudes `A`. -/
noncomputable def field (S : Finset (Fin nh)) (p : Fin 4) (A : Fin nh → Fin 24 → ℂ) (α1 α2 : ℝ) :
    EuclideanSpace ℝ (Fin (partSize p)) :=
  WithLp.toLp 2 fun i => ∑ h ∈ S, (weight D h).val * (A h (comp p i) * wave D h α1 α2).re

lemma norm_wave (h : Fin nh) (α1 α2 : ℝ) : ‖wave D h α1 α2‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma field_sub (S : Finset (Fin nh)) (p : Fin 4) (A B : Fin nh → Fin 24 → ℂ) (α1 α2 : ℝ) :
    field D S p A α1 α2 - field D S p B α1 α2 = field D S p (fun h c => A h c - B h c) α1 α2 := by
  ext i
  simp only [field, PiLp.sub_apply, WithLp.ofLp_toLp]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [sub_mul, Complex.sub_re, mul_sub]

lemma field_norm (S : Finset (Fin nh)) (p : Fin 4) (A : Fin nh → Fin 24 → ℂ) (α1 α2 : ℝ) :
    ‖field D S p A α1 α2‖ ≤ ∑ h ∈ S, (weight D h).val * Real.sqrt (∑ i, ‖A h (comp p i)‖ ^ 2) := by
  set w : Fin nh → EuclideanSpace ℝ (Fin (partSize p)) := fun h =>
    WithLp.toLp 2 fun i => (A h (comp p i) * wave D h α1 α2).re with hw
  have e : field D S p A α1 α2 = ∑ h ∈ S, (weight D h).val • w h := by
    ext i
    simp [field, hw, Finset.sum_apply]
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (weight_nonneg D h)]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg D h)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, norm_wave, mul_one]

lemma field_trig1 (S : Finset (Fin nh)) (p : Fin 4) (A : Fin nh → Fin 24 → ℂ) {J : ℕ}
    (hJ : ∀ h ∈ S, ((D.beta h).1 - (D.beta h).2).natAbs ≤ J)
    (g : EuclideanSpace ℝ (Fin (partSize p)) →L[ℝ] ℝ) (α2 : ℝ) :
    IsTrig J fun α1 => g (field D S p A α1 α2) := by
  have e : (fun α1 => g (field D S p A α1 α2)) = fun α1 => ∑ i, ∑ h ∈ S,
      (g (EuclideanSpace.single i 1) * (weight D h).val) * (A h (comp p i) * wave D h α1 α2).re := by
    funext α1
    conv_lhs => rw [show field D S p A α1 α2 = ∑ i, (field D S p A α1 α2 i) • EuclideanSpace.single i (1 : ℝ) by
      have := (EuclideanSpace.basisFun (Fin (partSize p)) ℝ).sum_repr (field D S p A α1 α2)
      simpa using this.symm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    simp only [field, WithLp.ofLp_toLp]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  rw [e]
  refine IsTrig.sum _ fun i _ => IsTrig.sum _ fun h hh => IsTrig.const_mul ?_ _
  exact isTrig_re (A h (comp p i)) _ (hJ h hh) (((D.beta h).2 : ℝ) * α2)

lemma field_trig2 (S : Finset (Fin nh)) (p : Fin 4) (A : Fin nh → Fin 24 → ℂ) {J : ℕ}
    (hJ : ∀ h ∈ S, (D.beta h).2.natAbs ≤ J)
    (g : EuclideanSpace ℝ (Fin (partSize p)) →L[ℝ] ℝ) (α1 : ℝ) :
    IsTrig J fun α2 => g (field D S p A α1 α2) := by
  have e : (fun α2 => g (field D S p A α1 α2)) = fun α2 => ∑ i, ∑ h ∈ S,
      (g (EuclideanSpace.single i 1) * (weight D h).val) * (A h (comp p i) * wave D h α1 α2).re := by
    funext α2
    conv_lhs => rw [show field D S p A α1 α2 = ∑ i, (field D S p A α1 α2 i) • EuclideanSpace.single i (1 : ℝ) by
      have := (EuclideanSpace.basisFun (Fin (partSize p)) ℝ).sum_repr (field D S p A α1 α2)
      simpa using this.symm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    simp only [field, WithLp.ofLp_toLp]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  rw [e]
  refine IsTrig.sum _ fun i _ => IsTrig.sum _ fun h hh => IsTrig.const_mul ?_ _
  have e2 : (fun α2 => (A h (comp p i) * wave D h α1 α2).re) = fun α2 => (A h (comp p i) *
      Complex.exp (((((D.beta h).2 : ℝ) * α2 + (((D.beta h).1 - (D.beta h).2 : ℤ) : ℝ) * α1 : ℝ) : ℂ)
        * Complex.I)).re := by
    funext α2
    unfold wave
    rw [add_comm]
  rw [e2]
  exact isTrig_re (A h (comp p i)) _ (hJ h hh) _

/-- The field of polynomials is a polynomial. -/
lemma field_poly (S : Finset (Fin nh)) (p : Fin 4) {n : ℕ} (Q : Fin nh → Fin 24 → ℝ → ℂ)
    (hQ : ∀ h c, IsPoly n (Q h c)) (α1 α2 : ℝ) :
    IsPoly n fun x => field D S p (fun h c => Q h c x) α1 α2 := by
  choose co hco using hQ
  refine ⟨fun m => field D S p (fun h c => co h c m) α1 α2, fun x => ?_⟩
  ext i
  simp only [field, WithLp.ofLp_toLp, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have e : ∀ h, (weight D h).val * (Q h (comp p i) x * wave D h α1 α2).re = ∑ m ∈ Finset.range (n + 1),
      x ^ m * ((weight D h).val * (co h (comp p i) m * wave D h α1 α2).re) := by
    intro h
    rw [hco h (comp p i) x, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_mul_assoc, Complex.smul_re, smul_eq_mul]
    ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]

end bounds.second_model_suprema.SubCell
