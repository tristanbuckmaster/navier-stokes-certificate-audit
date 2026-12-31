import Audit.bounds.SubCellSup

/-!
# `_sub_cell_suprema`, output (I): the two bounds of a field (steps 7 and 8)

`first_part` is `sampled_bound` of `field_bound`, `centred_part` is `centred_bound`, each for the sampled labels alone.
`fine_sup`, `add_two`, `out_two` are the steps that the eigenvalue, the norm of the strain and the speeds share.
The number `ctr` is `err_ctr`; the constants `Ā` are the stored means of the amplitudes, any numbers.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

lemma IsTrig.sub {n : ℕ} {S T : ℝ → ℝ} (hS : IsTrig n S) (hT : IsTrig n T) : IsTrig n fun a => S a - T a := by
  have h := hS.add (hT.const_mul (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-! ## Steps that all outputs share -/

/-- The first summand of a second bound: a function of the first angle alone, `fac_fine * arg`. A part `τ` of `arg`
that is not needed is left over. -/
theorem fine_sup_rest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J N : ℕ} {F : ℝ → E} (hN : 2 * J < N)
    {fine arg : Float64Val} {v τ : ℝ} (τ0 : 0 ≤ τ) (f1 : angleFactor J N ≤ fine.val)
    (fin : (M.mul_rn fine arg).IsFin) (arg0 : 0 ≤ arg.val) (kept : Kept (fine.val * arg.val))
    (tr : ∀ g : E →L[ℝ] ℝ, IsTrig J fun α => g (F α))
    (sv : ∀ s : Fin N, ‖F (angle s)‖ ≤ v) (arg_ok : v + τ ≤ (1 - 8000 * u) * arg.val) (α : ℝ) :
    (1 + 7000 * u) * ‖F α‖ + τ ≤ (M.mul_rn fine arg).val := by
  have u0 := u_pos
  have u1 := u_le16
  have one := one_le_angleFactor hN
  have f0 : 0 ≤ fine.val := by linarith
  have v0 : 0 ≤ v := (norm_nonneg _).trans (sv ⟨0, by omega⟩)
  have low := (Low.leaf f0).mul (M := M) (Low.leaf arg0) fin kept
  have X0 := low.1
  have h1 : ‖F α‖ + τ ≤ (1 - 8000 * u) * (fine.val * arg.val) := by
    have h3 := mul_le_mul f1 arg_ok (add_nonneg v0 τ0) f0
    have h4 := le_mul_of_one_le_left τ0 one
    have h5 := angle_one hN tr sv α
    linarith
  have h2 := low.2
  rw [zero_add, zero_add, pow_one] at h2
  refine le_trans ?_ h2
  have h6 : (1 + 7000 * u) * ‖F α‖ + τ ≤ (1 + 7000 * u) * (‖F α‖ + τ) := by
    have := mul_nonneg u0.le τ0
    linarith
  refine (h6.trans (mul_le_mul_of_nonneg_left h1 (by linarith))).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ X0
  nlinarith

theorem fine_sup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J N : ℕ} {F : ℝ → E} (hN : 2 * J < N)
    {fine arg : Float64Val} {v : ℝ} (f1 : angleFactor J N ≤ fine.val) (fin : (M.mul_rn fine arg).IsFin)
    (arg0 : 0 ≤ arg.val) (kept : Kept (fine.val * arg.val)) (tr : ∀ g : E →L[ℝ] ℝ, IsTrig J fun α => g (F α))
    (sv : ∀ s : Fin N, ‖F (angle s)‖ ≤ v) (arg_ok : v ≤ (1 - 8000 * u) * arg.val) (α : ℝ) :
    (1 + 7000 * u) * ‖F α‖ ≤ (M.mul_rn fine arg).val := by
  have h := fine_sup_rest M hN le_rfl f1 fin arg0 kept tr sv (by rwa [add_zero]) α
  rwa [add_zero] at h

variable {M} in
/-- A sum of two bounds bounds the sum. -/
lemma add_two {x y z k : ℝ} {b1 b2 : Float64Val} (k0 : 0 ≤ k) (k1 : k ≤ 8000) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (h1 : (1 + k * u) * x ≤ b1.val) (h2 : (1 + k * u) * y ≤ b2.val) (tri : z ≤ x + y)
    (fin : (M.add_rn b1 b2).IsFin) : (1 + (k - 2) * u) * z ≤ (M.add_rn b1 b2).val := by
  have u0 := u_pos
  have u1 := u_le16
  have c : 0 ≤ 1 + k * u := by positivity
  obtain ⟨f1, f2⟩ := add_rn_isFin_args M fin
  have low := (Low.leaf ((mul_nonneg c x0).trans h1)).add (Low.leaf ((mul_nonneg c y0).trans h2)) fin
  have h3 := low.2
  rw [max_self, zero_add, pow_one] at h3
  refine le_trans ?_ h3
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) one_sub_u_nonneg
  refine le_trans ?_ h4
  have s0 : 0 ≤ x + y := add_nonneg x0 y0
  have ku : k * u ≤ 1 := by
    have := mul_le_mul k1 u1 u0.le (by norm_num)
    exact this.trans (by norm_num)
  have c2 : 0 ≤ 1 + (k - 2) * u := by nlinarith
  refine (mul_le_mul_of_nonneg_left tri c2).trans ?_
  have e : (1 - u) * ((1 + k * u) * x + (1 + k * u) * y) = ((1 - u) * (1 + k * u)) * (x + y) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ s0
  have := mul_le_mul_of_nonneg_left ku u0.le
  linarith

/-! ## Fields -/

variable {P : Proposals nh} {T : Tables} {C : Coefs nh nct ncx} {zt zx : Float64Val}
  {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
  {hn : Fin (nodeCount P.nx) → Float64Val} {L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)}
  {a : Fin nh → Fin 24 → ℝ → ℝ → ℂ}

/-- The argument `(at_node + err_a2) * (1 + 1e-11) + e0` of line 638. -/
noncomputable def firstArg (fac2 an a2 e0 : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn (M.add_rn an (errA2 M fac2 a2 e0)) (onePlus M (1 / 10 ^ 11))) e0

/-- The argument `at_dev * (1 + 1e-11) + e0 + err_ctr` of line 640. -/
noncomputable def devArg (atD e0 ctr : Float64Val) : Float64Val :=
  M.add_rn (M.add_rn (M.mul_rn atD (onePlus M (1 / 10 ^ 11))) e0) ctr

/-- `at_centre * (1 + 1e-11) + err_ctr`, line 639. -/
noncomputable def ctrArg (atC ctr : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn atC (onePlus M (1 / 10 ^ 11))) ctr

lemma ctrArg_low {atC ctr : Float64Val} (f : (ctrArg M atC ctr).IsFin) (c0 : 0 ≤ atC.val) (t0 : 0 ≤ ctr.val)
    (k : Kept (atC.val * (onePlus M (1 / 10 ^ 11)).val)) :
    0 ≤ (ctrArg M atC ctr).val ∧ (1 + 11 * u) * atC.val + 8 / 100 * ctr.val ≤ (1 - 8000 * u) * (ctrArg M atC ctr).val := by
  have u0 := u_pos
  have u1 := u_le16
  obtain ⟨mf, -⟩ := add_rn_isFin_args M f
  have h1 : Low 1 _ _ := Low.up M c0 (x := 1 / 10 ^ 11) (by norm_num) (by norm_num) mf k
  have h := h1.add (Low.leaf t0) f
  refine ⟨h.nonneg, ?_⟩
  have h2 := h.le (by norm_num)
  have k1 : (1 + 60 * u) * (1 + 11 * u) ≤ (1 - 8000 * u) * (1 + 1 / 10 ^ 11 / 2) := by
    norm_num at u1 ⊢; nlinarith
  have k2 : (1 + 60 * u) * (8 / 100) ≤ 1 - 8000 * u := by norm_num at u1 ⊢; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - 8000 * u by norm_num at u1 ⊢; linarith)
  have h4 := mul_le_mul_of_nonneg_right k1 c0
  have h5 := mul_le_mul_of_nonneg_right k2 t0
  have v0 := h.nonneg
  change 0 ≤ (ctrArg M atC ctr).val at v0
  change _ ≤ (1 - 8000 * u) * ((1 + 50 * u) * (ctrArg M atC ctr).val) at h3
  have h6 : (1 + 60 * u) * ((1 + 11 * u) * atC.val + 8 / 100 * ctr.val)
      ≤ (1 + 60 * u) * ((1 - 8000 * u) * (ctrArg M atC ctr).val) := by
    have h7 : (1 - 8000 * u) * ((1 + 50 * u) * (ctrArg M atC ctr).val)
        ≤ (1 + 60 * u) * ((1 - 8000 * u) * (ctrArg M atC ctr).val) := by
      have : 0 ≤ (1 - 8000 * u) * (ctrArg M atC ctr).val :=
        mul_nonneg (by norm_num at u1 ⊢; linarith) v0
      nlinarith
    refine le_trans ?_ (h3.trans h7)
    linarith
  exact le_of_mul_le_mul_left h6 (by linarith)

lemma devArg_low {atD e0 ctr : Float64Val} (f : (devArg M atD e0 ctr).IsFin) (d0 : 0 ≤ atD.val) (e00 : 0 ≤ e0.val)
    (t0 : 0 ≤ ctr.val) (k : Kept (atD.val * (onePlus M (1 / 10 ^ 11)).val)) :
    0 ≤ (devArg M atD e0 ctr).val ∧
      (1 + 11 * u) * atD.val + 96 / 100 * e0.val + 8 / 100 * ctr.val ≤ (1 + 50 * u) * (devArg M atD e0 ctr).val := by
  have u1 := u_le16
  obtain ⟨sf, -⟩ := add_rn_isFin_args M f
  obtain ⟨mf, -⟩ := add_rn_isFin_args M sf
  have h1 : Low 1 _ _ := Low.up M d0 (x := 1 / 10 ^ 11) (by norm_num) (by norm_num) mf k
  have h := (h1.add (Low.leaf e00) sf).add (Low.leaf t0) f
  refine ⟨h.nonneg, le_trans ?_ (h.le (by norm_num))⟩
  have : (1 + 11 * u) * atD.val ≤ atD.val * (1 + 1 / 10 ^ 11 / 2) := by
    rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ d0
    norm_num at u1 ⊢; linarith
  linarith

lemma firstArg_low {fac2 an a2 e0 : Float64Val} (f : (firstArg M fac2 an a2 e0).IsFin) (one2 : 1 ≤ fac2.val)
    (an0 : 0 ≤ an.val) (a20 : 0 ≤ a2.val) (e00 : 0 ≤ e0.val) (ke : ErrKept M fac2 a2 e0)
    (k : Kept ((M.add_rn an (errA2 M fac2 a2 e0)).val * (onePlus M (1 / 10 ^ 11)).val)) :
    0 ≤ (firstArg M fac2 an a2 e0).val ∧
      ((1 + 11 * u) * an.val + 96 / 100 * e0.val) + (fac2.val - 1) * ((1 + 11 * u) * a2.val + 96 / 100 * e0.val)
        ≤ (1 + 1000 * u) * (firstArg M fac2 an a2 e0).val := by
  have u0 := u_pos
  have u1 := u_le16
  obtain ⟨mf, -⟩ := add_rn_isFin_args M f
  obtain ⟨sf, -⟩ := mul_rn_isFin_args M mf
  obtain ⟨-, ef⟩ := add_rn_isFin_args M sf
  obtain ⟨r0, r⟩ := errA2_ge M ef one2 a20 e00 ke
  have h1 := (Low.leaf an0).add (Low.leaf r0) sf
  have h2 : Low 1 _ _ := Low.up M h1.nonneg (x := 1 / 10 ^ 11) (by norm_num) (by norm_num) mf k
  have h := h2.add (Low.leaf e00) f
  refine ⟨h.nonneg, ?_⟩
  have v0 : 0 ≤ (firstArg M fac2 an a2 e0).val := h.nonneg
  have h3 := h1.le (by norm_num)
  have h4 : _ ≤ (1 + 50 * u) * (firstArg M fac2 an a2 e0).val := h.le (by norm_num)
  set A := (M.add_rn an (errA2 M fac2 a2 e0)).val with hA
  set R := (errA2 M fac2 a2 e0).val with hR
  have A0 : 0 ≤ A := h1.nonneg
  have h5 : (1 + 50 * u) * (an.val + R) ≤ A * (1 + 1 / 10 ^ 11 / 2) := by
    refine (mul_le_mul_of_nonneg_left h3 (by linarith)).trans ?_
    rw [← mul_assoc, mul_comm A]
    refine mul_le_mul_of_nonneg_right ?_ A0
    norm_num at u1 ⊢; nlinarith
  have h6 : (1 + 50 * u) * (firstArg M fac2 an a2 e0).val ≤ (1 + 1000 * u) * (firstArg M fac2 an a2 e0).val :=
    mul_le_mul_of_nonneg_right (by linarith) v0
  have h7 : (1 + 11 * u) * an.val ≤ (1 + 50 * u) * an.val := mul_le_mul_of_nonneg_right (by linarith) an0
  linarith

/-- What the first bound must not lose, apart from `ehlich_zeller`. -/
structure FirstKept (zt zx fac1 fac2 an a2 e0 e1 e2 : Float64Val) : Prop where
  err : ErrKept M fac2 a2 e0
  arg : Kept ((M.add_rn an (errA2 M fac2 a2 e0)).val * (onePlus M (1 / 10 ^ 11)).val)
  ez : EzFKept M zt zx fac1 (firstArg M fac2 an a2 e0) e1 e2

/-- **Step 7**: the first bound of a field, for the sampled labels. -/
theorem first_part (H : Run M D P T C zt zx czT czX hn L a) (many : nh ≤ 1200) (p : Fin 4)
    {S S' : Finset (Fin nh)} (hS : S' ⊆ S) {J Lm N1 N2 : ℕ}
    (hJ : ∀ h ∈ S', ((D.beta h).1 - (D.beta h).2).natAbs ≤ J) (hLm : ∀ h ∈ S', (D.beta h).2.natAbs ≤ Lm)
    (hN1 : 2 * J < N1) (hN2 : 2 * Lm < N2) {fac1 fac2 : Float64Val}
    (f1 : angleFactor J N1 ≤ fac1.val) (f2 : angleFactor Lm N2 ≤ fac2.val)
    {V dv : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize p) → Float64Val}
    {an a2 e0 e1 e2 : Float64Val} (han : an ∈ peakRss M V) (ha2 : a2 ∈ peakRss M dv)
    (keptV : ∀ s i, Kept ((V s i).val * (V s i).val)) (keptD : ∀ s i, Kept ((dv s i).val * (dv s i).val))
    (h1 : e1 ∈ weighted M D S (fun h => (L h).fTq p)) (h2 : e2 ∈ weighted M D S (fun h => (L h).fXq p))
    (good : e0.IsFin → ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
      ‖(WithLp.toLp 2 fun i => (V s i).val : EuclideanSpace ℝ (Fin (partSize p)))
        - field D S' p (fun h c => a h c (yT M D czT s.2.2.1) (yH D hn s.2.2.2)) (angle s.1) (angle s.2.1)‖
        ≤ 96 / 100 * e0.val)
    (goodD : ∃ F0 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin (partSize p)), e0.IsFin →
      ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
      ‖(WithLp.toLp 2 fun i => (dv s i).val : EuclideanSpace ℝ (Fin (partSize p)))
        - (field D S' p (fun h c => a h c (yT M D czT s.2.2.1) (yH D hn s.2.2.2)) (angle s.1) (angle s.2.1)
          - F0 (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1))‖ ≤ 96 / 100 * e0.val)
    (nl : FirstKept M zt zx fac1 fac2 an a2 e0 e1 e2)
    (fin : (ezF M zt zx fac1 (firstArg M fac2 an a2 e0) e1 e2).IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 7000 * u) * ‖field D S' p (fun h c => a h c ξ η) α1 α2‖
        ≤ (ezF M zt zx fac1 (firstArg M fac2 an a2 e0) e1 e2).val := by
  obtain ⟨-, -, argf, e1f, e2f⟩ := ezF_args M fin
  have argf' := argf
  unfold firstArg at argf'
  obtain ⟨mf, e0f⟩ := add_rn_isFin_args M argf'
  obtain ⟨sf, -⟩ := mul_rn_isFin_args M mf
  obtain ⟨anf, ef⟩ := add_rn_isFin_args M sf
  have ef' := ef
  unfold errA2 at ef'
  obtain ⟨-, qf⟩ := mul_rn_isFin_args M ef'
  obtain ⟨a2kf, -⟩ := add_rn_isFin_args M qf
  obtain ⟨a2f, -⟩ := mul_rn_isFin_args M a2kf
  have ten : partSize p + 1 ≤ 10 := by fin_cases p <;> simp [partSize]
  have peakV := peak_low M ten han anf keptV
  have peakD := peak_low M ten ha2 a2f keptD
  have s0 : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) :=
    (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by unfold nodeCount; omega⟩, ⟨0, by unfold nodeCount; omega⟩)
  have e00 : 0 ≤ e0.val := by
    have := le_trans (norm_nonneg _) (good e0f s0)
    linarith
  obtain ⟨arg0, arg_ok⟩ := firstArg_low M argf ((one_le_angleFactor hN2).trans f2) (peakV s0).1 (peakD s0).1 e00
    nl.err nl.arg
  obtain ⟨F0, gD⟩ := goodD
  have cut := fun α1 α2 => field_cutBy M D H many hS p h1 h2 e1f e2f α1 α2
  refine sample_sup M D H (G := fun ξ η α1 α2 => field D S' p (fun h c => a h c ξ η) α1 α2) (G0 := F0) hN1 hN2 f1 f2
    fin arg0 (cut 0 0).1 (cut 0 0).2.1 nl.ez (fun α1 α2 => (cut α1 α2).2.2)
    (fun g ξ η α2 => field_trig1 D S' p _ hJ g α2) (fun g ξ η α1 => field_trig2 D S' p _ hLm g α1)
    (fun s => ?_) (fun s => ?_) arg_ok
  · refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add ?_ (good e0f s))
    rw [norm_stored]; exact (peakV s).2
  · refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add ?_ (gD e0f s))
    rw [norm_stored]; exact (peakD s).2

/-- What the second bound must not lose, apart from `ehlich_zeller`. -/
structure CentredKept (zt zx fac1 fine atC atD e0 ctr e1 e2 : Float64Val) : Prop where
  c : Kept (atC.val * (onePlus M (1 / 10 ^ 11)).val)
  d : Kept (atD.val * (onePlus M (1 / 10 ^ 11)).val)
  fine : Kept (fine.val * (ctrArg M atC ctr).val)
  ez : EzFKept M zt zx fac1 (devArg M atD e0 ctr) e1 e2

/-- **Step 8**: the second bound of a field, for the sampled labels, all with `l = 0`. `Ā` are the stored means. -/
theorem centred_part (H : Run M D P T C zt zx czT czX hn L a) (many : nh ≤ 1200) (p : Fin 4)
    {S S' : Finset (Fin nh)} (hS : S' ⊆ S) {J N1 N2 Nf : ℕ}
    (hJ : ∀ h ∈ S', ((D.beta h).1 - (D.beta h).2).natAbs ≤ J) (hLm : ∀ h ∈ S', (D.beta h).2.natAbs ≤ 0)
    (hN1 : 2 * J < N1) (hN2 : 0 < N2) (hNf : 2 * J < Nf) {fac1 fine : Float64Val}
    (f1 : angleFactor J N1 ≤ fac1.val) (ff : angleFactor J Nf ≤ fine.val)
    {Vc : Fin Nf → Fin (partSize p) → Float64Val}
    {Vd : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize p) → Float64Val}
    {atC atD e0 ctr e1 e2 : Float64Val} (hC : atC ∈ peakRss M Vc) (hD : atD ∈ peakRss M Vd)
    (keptC : ∀ s i, Kept ((Vc s i).val * (Vc s i).val)) (keptD : ∀ s i, Kept ((Vd s i).val * (Vd s i).val))
    (h1 : e1 ∈ weighted M D S (fun h => (L h).fTq p)) (h2 : e2 ∈ weighted M D S (fun h => (L h).fXq p))
    (e00 : e0.IsFin → 0 ≤ e0.val) (Ā : Fin nh → Fin 24 → ℂ)
    (goodC : ctr.IsFin → ∀ s : Fin Nf, ‖(WithLp.toLp 2 fun i => (Vc s i).val : EuclideanSpace ℝ (Fin (partSize p)))
        - field D S' p Ā (angle s) 0‖ ≤ 8 / 100 * ctr.val)
    (goodV : e0.IsFin → ctr.IsFin → ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
      ‖(WithLp.toLp 2 fun i => (Vd s i).val : EuclideanSpace ℝ (Fin (partSize p)))
        - (field D S' p (fun h c => a h c (yT M D czT s.2.2.1) (yH D hn s.2.2.2)) (angle s.1) (angle s.2.1)
          - field D S' p Ā (angle s.1) 0)‖ ≤ 96 / 100 * e0.val + 8 / 100 * ctr.val)
    (nl : CentredKept M zt zx fac1 fine atC atD e0 ctr e1 e2)
    (fin : (centredBound M zt zx fac1 fine atC atD e0 ctr e1 e2).IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 6998 * u) * ‖field D S' p (fun h c => a h c ξ η) α1 α2‖
        ≤ (centredBound M zt zx fac1 fine atC atD e0 ctr e1 e2).val := by
  intro ξ hξ η hη α1 α2
  have fin' : (M.add_rn (M.mul_rn fine (ctrArg M atC ctr)) (ezF M zt zx fac1 (devArg M atD e0 ctr) e1 e2)).IsFin := fin
  obtain ⟨xf, yf⟩ := add_rn_isFin_args M fin'
  obtain ⟨-, caf⟩ := mul_rn_isFin_args M xf
  obtain ⟨-, -, daf, e1f, e2f⟩ := ezF_args M yf
  obtain ⟨cmf, ctrf⟩ := add_rn_isFin_args M (show (M.add_rn _ _).IsFin from caf)
  obtain ⟨atCf, -⟩ := mul_rn_isFin_args M cmf
  obtain ⟨dsf, -⟩ := add_rn_isFin_args M (show (M.add_rn _ _).IsFin from daf)
  obtain ⟨dmf, e0f⟩ := add_rn_isFin_args M dsf
  obtain ⟨atDf, -⟩ := mul_rn_isFin_args M dmf
  have ten : partSize p + 1 ≤ 10 := by fin_cases p <;> simp [partSize]
  have peakC := peak_low M ten hC atCf keptC
  have peakD := peak_low M ten hD atDf keptD
  have s0 : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) :=
    (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by unfold nodeCount; omega⟩, ⟨0, by unfold nodeCount; omega⟩)
  have t0 : 0 ≤ ctr.val := by
    have := le_trans (norm_nonneg _) (goodC ctrf ⟨0, by omega⟩)
    linarith
  obtain ⟨ca0, ca⟩ := ctrArg_low M caf (peakC ⟨0, by omega⟩).1 t0 nl.c
  obtain ⟨da0, da⟩ := devArg_low M daf (peakD s0).1 (e00 e0f) t0 nl.d
  have u0 := u_pos
  -- the constants
  have B1 := fine_sup M (F := fun α => field D S' p Ā α 0) hNf ff xf ca0 nl.fine
    (fun g => field_trig1 D S' p Ā hJ g 0) (fun s => (norm_le_norm_add_norm_sub _ _).trans
      (add_le_add (by rw [norm_stored]; exact (peakC s).2) (goodC ctrf s))) ca α1
  -- the difference
  have cut := fun α1 α2 => field_cutBy M D H many hS p h1 h2 e1f e2f α1 α2
  have B2 := sample_sup M D H (G := fun ξ η α1 α2 => field D S' p (fun h c => a h c ξ η) α1 α2 - field D S' p Ā α1 0)
    (G0 := fun _ _ _ => 0) (J := J) (Lm := 0) (fac2 := 1) hN1 (by omega) f1 (by simp [angleFactor])
    yf da0 (cut 0 0).1 (cut 0 0).2.1 nl.ez (fun α1 α2 => (cut α1 α2).2.2.sub_const _)
    (fun g ξ η α2 => by
      simp only [map_sub]
      exact (field_trig1 D S' p _ hJ g α2).sub (field_trig1 D S' p Ā hJ g 0))
    (fun g ξ η α1 => by
      simp only [map_sub]
      exact (field_trig2 D S' p _ hLm g α1).sub (isTrig_const 0 _))
    (fun s => (norm_le_norm_add_norm_sub _ _).trans
      (add_le_add (by rw [norm_stored]; exact (peakD s).2) (goodV e0f ctrf s)))
    (fun s => (norm_le_norm_add_norm_sub (WithLp.toLp 2 fun i => (Vd s i).val) _).trans
      (add_le_add (by rw [norm_stored]; exact (peakD s).2) (by rw [sub_zero]; exact goodV e0f ctrf s)))
    (by
      rw [sub_self, zero_mul, add_zero, ← add_assoc]
      exact da.trans (mul_le_mul_of_nonneg_right (by linarith) da0)) ξ hξ η hη α1 α2
  have h := add_two (k := 7000) (by norm_num) (by norm_num) (norm_nonneg _) (norm_nonneg _) B1 B2
    (norm_le_norm_add_norm_sub' (field D S' p (fun h c => a h c ξ η) α1 α2) (field D S' p Ā α1 0)) fin'
  norm_num at h ⊢
  exact h

end bounds.second_model_suprema.SubCell

#print axioms bounds.second_model_suprema.SubCell.first_part
#print axioms bounds.second_model_suprema.SubCell.centred_part
