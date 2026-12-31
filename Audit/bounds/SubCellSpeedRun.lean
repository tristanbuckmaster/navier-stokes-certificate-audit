import Audit.bounds.SubCellSpeed

/-!
# `_sub_cell_suprema`, output (I): the two bounds of the speeds (step 10)

`speed_first` is `bound_v` of lines 693-694, `speed_second` is `centred` of lines 696-698, both for the sampled labels;
`speed_run` is line 701 with the labels that are not sampled. By hand: `GoodV`, `GoodVC`, `GoodVD`, the errors of the
stored velocities at the samples.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-! ## Roundings -/

/-- `A * (1 + 1e-11) + B + 1e-12 * L0`, the form of the three arguments. -/
noncomputable def payArg (A B : Float64Val) : Float64Val :=
  M.add_rn (M.add_rn (M.mul_rn A (onePlus M (1 / 10 ^ 11))) B) (M.mul_rn (lit M (1 / 10 ^ 12)) D.L0)

lemma payArg_low {A B : Float64Val} (f : (payArg M D A B).IsFin) (A0 : 0 ≤ A.val) (B0 : 0 ≤ B.val)
    (L1 : 10 ≤ D.L0.val) (k : Kept (A.val * (onePlus M (1 / 10 ^ 11)).val)) :
    0 ≤ (payArg M D A B).val ∧
      (1 + 100 * u) * A.val + 99 / 100 * B.val + 1000 * u * D.L0.val ≤ (1 - 8000 * u) * (payArg M D A B).val := by
  have u0 := u_pos
  have u1 := u_le16
  have f' := f
  unfold payArg at f'
  obtain ⟨sf, pf⟩ := add_rn_isFin_args M f'
  obtain ⟨mf, -⟩ := add_rn_isFin_args M sf
  obtain ⟨-, lv⟩ := lit_small M (x := 1 / 10 ^ 12) (by rw [abs_of_nonneg (by positivity)]; norm_num)
  have lr := (rn_two M (x := 1 / 10 ^ 12) (tiny (by norm_num))).1
  rw [← lv] at lr
  have l1 : 99 / 100 * (1 / 10 ^ 12) ≤ (lit M (1 / 10 ^ 12)).val := by
    refine le_trans ?_ lr
    exact mul_le_mul_of_nonneg_right (by norm_num at u1 ⊢; linarith) (by positivity)
  have l0 : 0 ≤ (lit M (1 / 10 ^ 12)).val := le_trans (by positivity) l1
  have L0 : 0 ≤ D.L0.val := by linarith
  have big : 1 / 10 ^ 12 ≤ (lit M (1 / 10 ^ 12)).val * D.L0.val := by
    refine le_trans ?_ (mul_le_mul l1 L1 (by norm_num) l0)
    norm_num
  have h1 : Low 1 _ _ := Low.up M A0 (x := 1 / 10 ^ 11) (by norm_num) (by norm_num) mf k
  have h := (h1.add (Low.leaf B0) sf).add
    ((Low.leaf l0).mul (Low.leaf L0) pf (kept_big (small300 (by norm_num) big))) f'
  refine ⟨h.nonneg, ?_⟩
  have h2 := h.le (by norm_num)
  have v0 : 0 ≤ (payArg M D A B).val := h.nonneg
  change _ ≤ (1 + 50 * u) * (payArg M D A B).val at h2
  have h3 : 99 / 100 * (1 / 10 ^ 12) * D.L0.val ≤ (lit M (1 / 10 ^ 12)).val * D.L0.val :=
    mul_le_mul_of_nonneg_right l1 L0
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - 8050 * u by norm_num at u1 ⊢; linarith)
  have h5 : (1 - 8050 * u) * ((1 + 50 * u) * (payArg M D A B).val) ≤ (1 - 8000 * u) * (payArg M D A B).val := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ v0
    nlinarith
  refine le_trans ?_ (h4.trans h5)
  have a1 := mul_le_mul_of_nonneg_right (show 1 + 100 * u ≤ (1 - 8050 * u) * (1 + 1 / 10 ^ 11 / 2) by
    norm_num at u1 ⊢; nlinarith) A0
  have a2 := mul_le_mul_of_nonneg_right (show 99 / 100 ≤ 1 - 8050 * u by norm_num at u1 ⊢; linarith) B0
  have a3 := mul_le_mul_of_nonneg_right (show 1000 * u ≤ (1 - 8050 * u) * (99 / 100 * (1 / 10 ^ 12)) by
    norm_num at u1 ⊢; linarith) L0
  have a4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - 8050 * u by norm_num at u1 ⊢; linarith)
  linarith

lemma mul_low {x y : Float64Val} (f : (M.mul_rn x y).IsFin) (x0 : 0 ≤ x.val) (y0 : 0 ≤ y.val)
    (k : Kept (x.val * y.val)) : 0 ≤ (M.mul_rn x y).val ∧ (1 - u) * (x.val * y.val) ≤ (M.mul_rn x y).val :=
  ⟨mul_fin_nonneg M f x0 y0, by rw [mul_rn_val M f]; exact rn_ge_kept M k (mul_nonneg x0 y0)⟩

/-! ## The samples -/

variable {P : Proposals nh} {T : Tables} {C : Coefs nh nct ncx} {zt zx : Float64Val}
  {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
  {hn : Fin (nodeCount P.nx) → Float64Val} {L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)}
  {a : Fin nh → Fin 24 → ℝ → ℝ → ℂ} {S : Finset (Fin nh)} {J Lm N1 N2 : ℕ} {fac1 fac2 : Float64Val}

/-- A stored vector. -/
noncomputable def sto {p : Fin 4} (x : Fin (partSize p) → Float64Val) : EuclideanSpace ℝ (Fin (partSize p)) :=
  WithLp.toLp 2 fun i => (x i).val

/-- By hand (step 10): the stored velocities at the samples, `|Y' - Y| ≤ 0.96 e0 w2 + 300 u L0 + 8 u |Y'|`. -/
def GoodV (P : Proposals nh) (czT : Fin (nodeCount P.nt) → Float64Val) (hn : Fin (nodeCount P.nx) → Float64Val)
    (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (S : Finset (Fin nh)) (σ : ℝ) (e0 w : Float64Val)
    (V : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize 0) → Float64Val) : Prop :=
  e0.IsFin → w.IsFin → ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
    ‖sto (V s) - motion D S a σ D.a.val (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1) (angle s.2.1)‖
      ≤ 96 / 100 * (e0.val * w.val) + 300 * u * D.L0.val + 8 * u * ‖sto (V s)‖

/-- By hand (steps 8 and 10): the velocities of the constants `Ā` and `yb` at the fine angles. -/
def GoodVC (S : Finset (Fin nh)) (ctr w : Float64Val) (Ā : Fin nh → Fin 24 → ℂ)
    (yb : EuclideanSpace ℝ (Fin (partSize 0))) {Nf : ℕ} (Vc : Fin Nf → Fin (partSize 0) → Float64Val) : Prop :=
  ctr.IsFin → w.IsFin → ∀ s : Fin Nf, ‖sto (Vc s) - (field D S 0 Ā (angle s) 0 + yb)‖
    ≤ 8 / 100 * (ctr.val * w.val) + 300 * u * D.L0.val + 8 * u * ‖sto (Vc s)‖

/-- By hand (steps 8 and 10): the velocities minus those of the constants. -/
def GoodVD (P : Proposals nh) (czT : Fin (nodeCount P.nt) → Float64Val) (hn : Fin (nodeCount P.nx) → Float64Val)
    (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (S : Finset (Fin nh)) (σ : ℝ) (e0 ctr w : Float64Val)
    (Ā : Fin nh → Fin 24 → ℂ) (yb : EuclideanSpace ℝ (Fin (partSize 0)))
    (Vd : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize 0) → Float64Val) : Prop :=
  e0.IsFin → ctr.IsFin → w.IsFin → ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
    ‖sto (Vd s) - (motion D S a σ D.a.val (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1) (angle s.2.1)
        - (field D S 0 Ā (angle s.1) 0 + yb))‖
      ≤ (96 / 100 * e0.val + 8 / 100 * ctr.val) * w.val + 300 * u * D.L0.val + 8 * u * ‖sto (Vd s)‖

/-- What all speeds share. -/
structure SpeedArgs (w : Float64Val) (σ : ℝ) : Prop where
  hw : w ∈ w2 M D.ta D.tb
  L1 : 10 ≤ D.L0.val
  a0 : 0 ≤ D.a.val
  a7 : D.a.val ≤ 7
  hσ : σ ^ 2 = 1

/-- The reserve in `a` at one point. -/
lemma motion_move (ok : SubCellOk M D) {w : Float64Val} {σ a' : ℝ} (A : SpeedArgs M D w σ)
    (ha : |a' - D.a.val| ≤ 100 * u * D.a.val) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) (η α1 α2 : ℝ) :
    ‖motion D S a σ a' ξ η α1 α2 - motion D S a σ D.a.val ξ η α1 α2‖ ≤ 700 * u * D.L0.val := by
  unfold motion
  have L0 : 0 ≤ D.L0.val := by linarith [A.L1]
  obtain ⟨t0, t1⟩ := tOf_unit M D ok hξ
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (mul_nonneg L0 t0)]
  have u0 := u_pos
  refine (mul_le_mul (mul_le_of_le_one_right L0 t1) (frameC_move A.hσ A.a0 A.a7 ha) (norm_nonneg _) L0).trans
    (le_of_eq (by ring))

lemma motion_trig1 (hJ : ∀ h ∈ S, ((D.beta h).1 - (D.beta h).2).natAbs ≤ J)
    (g : EuclideanSpace ℝ (Fin (partSize 0)) →L[ℝ] ℝ) (σ a' ξ η α2 : ℝ) :
    IsTrig J fun α1 => g (motion D S a σ a' ξ η α1 α2) := by
  unfold motion
  simp only [map_add, map_smul, smul_eq_mul]
  exact ((field_trig1 D S 0 _ hJ g α2).const_mul _).add (isTrig_const _ _)

lemma motion_trig2 (hLm : ∀ h ∈ S, (D.beta h).2.natAbs ≤ Lm)
    (g : EuclideanSpace ℝ (Fin (partSize 0)) →L[ℝ] ℝ) (σ a' ξ η α1 : ℝ) :
    IsTrig Lm fun α2 => g (motion D S a σ a' ξ η α1 α2) := by
  unfold motion
  simp only [map_add, map_smul, smul_eq_mul]
  exact ((field_trig2 D S 0 _ hLm g α1).const_mul _).add (isTrig_const _ _)

/-- The nodes lie in the sub-cell. -/
lemma nodes_in (H : Run M D P T C zt zx czT czX hn L a) (i : Fin (nodeCount P.nt)) (j : Fin (nodeCount P.nx)) :
    yT M D czT i ∈ Set.Icc (-1 : ℝ) 1 ∧ yH D hn j ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨c1, c2, S1, S2, bt, bx, -⟩ :=
    sampling M D H.ok H.nt0 H.nt1 H.nx0 H.nx1 H.hzt H.hzx H.testT H.testX H.testK H.hct H.hcx H.hhn
  exact ⟨abs_le.1 (bt i), abs_le.1 (bx j)⟩

lemma gOf_le (ok : SubCellOk M D) {w : Float64Val} (hw : w ∈ w2 M D.ta D.tb) (wf : w.IsFin) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) : (1 + 8000 * u) * gOf D ξ ≤ w.val :=
  (w2_low M D ok hw wf).2 _ (tOf_mem M D ok hξ)

/-- `(1 + 8u)` of a stored norm, by its peak. -/
private lemma peak_eight {x y : ℝ} (y0 : 0 ≤ y) (h : x ≤ (1 + 11 * u) * y) : x + 8 * u * x ≤ (1 + 20 * u) * y := by
  have u0 := u_pos
  have u1 := u_le16
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + 8 * u by linarith)
  have h2 := mul_le_mul_of_nonneg_right (show (1 + 8 * u) * (1 + 11 * u) ≤ 1 + 20 * u by
    norm_num at u1; nlinarith) y0
  linarith

/-! ## The first bound -/

/-- The numbers of the first bound. `V` are the stored velocities, `dv` the values of `W` minus the part `l = 0`. -/
structure SpeedFirst (zt zx fac1 fac2 : Float64Val) (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx))
    (S : Finset (Fin nh)) (V dv : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize 0) → Float64Val)
    (an a2 e0 w r1 r2 : Float64Val) : Prop where
  han : an ∈ peakRss M V
  ha2 : a2 ∈ peakRss M dv
  h0 : e0 ∈ weighted M D S (fun h => (L h).rndH 0)
  keptV : ∀ s i, Kept ((V s i).val * (V s i).val)
  keptD : ∀ s i, Kept ((dv s i).val * (dv s i).val)
  err : ErrKept M fac2 a2 e0
  k1 : Kept ((errA2 M fac2 a2 e0).val * w.val)
  k2 : Kept (e0.val * w.val)
  k3 : Kept ((M.add_rn an (M.mul_rn (errA2 M fac2 a2 e0) w)).val * (onePlus M (1 / 10 ^ 11)).val)
  ez : EzFKept M zt zx fac1 (payArg M D (M.add_rn an (M.mul_rn (errA2 M fac2 a2 e0) w)) (M.mul_rn e0 w)) r1 r2

variable {V dv : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize 0) → Float64Val}
  {an a2 e0 w r1 r2 : Float64Val}

/-- **The first bound of a speed**, for the sampled labels. -/
theorem speed_first (K : Ctx M D P T C zt zx czT czX hn L a S J Lm N1 N2 fac1 fac2) {σ a' : ℝ}
    (A : SpeedArgs M D w σ) (sc : SpeedCut M D P T L S w r1 r2)
    (n : SpeedFirst M D zt zx fac1 fac2 L S V dv an a2 e0 w r1 r2) (good : GoodV M D P czT hn a S σ e0 w V)
    (goodD : GoodDev M D P czT hn a S 0 e0 dv) (ha : |a' - D.a.val| ≤ 100 * u * D.a.val)
    (fin : (vBound M D zt zx fac1 an (errA2 M fac2 a2 e0) e0 w r1 r2).IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 7000 * u) * ‖motion D S a σ a' ξ η α1 α2‖
        ≤ (vBound M D zt zx fac1 an (errA2 M fac2 a2 e0) e0 w r1 r2).val := by
  have u0 := u_pos
  have u1 := u_le16
  have H := K.run
  have one2 := (one_le_angleFactor K.hN2).trans K.f2
  change (ezF M zt zx fac1 (payArg M D (M.add_rn an (M.mul_rn (errA2 M fac2 a2 e0) w)) (M.mul_rn e0 w)) r1 r2).IsFin at fin
  obtain ⟨-, -, argf, r1f, r2f⟩ := ezF_args M fin
  obtain ⟨sf, -⟩ := add_rn_isFin_args M (show (M.add_rn _ _).IsFin from argf)
  obtain ⟨mf, Bf⟩ := add_rn_isFin_args M sf
  obtain ⟨Af, -⟩ := mul_rn_isFin_args M mf
  obtain ⟨anf, ewf⟩ := add_rn_isFin_args M Af
  obtain ⟨ef, wf⟩ := mul_rn_isFin_args M ewf
  obtain ⟨e0f, -⟩ := mul_rn_isFin_args M Bf
  have a2f : a2.IsFin := (mul_rn_isFin_args M (add_rn_isFin_args M (mul_rn_isFin_args M
    (show (M.mul_rn _ _).IsFin from ef)).2).1).1
  have ne0 := (nn_weighted M D S (fun h => nn_rnd M D H h 0) n.h0).2 e0f
  have na2 := (nn_peakRss M n.ha2).2 a2f
  have nan := (nn_peakRss M n.han).2 anf
  obtain ⟨w0, -⟩ := w2_low M D H.ok A.hw wf
  obtain ⟨R0, R⟩ := errA2_ge M ef one2 na2 ne0 n.err
  obtain ⟨ew0, ew⟩ := mul_low M ewf R0 w0 n.k1
  obtain ⟨B0, B⟩ := mul_low M Bf ne0 w0 n.k2
  have h1 := rn_add_ge M (isFloat64Unbounded_val anf) (isFloat64Unbounded_val ewf) (add_nonneg nan ew0)
  rw [← add_rn_val M Af] at h1
  have A0 := (mul_nonneg one_sub_u_nonneg (add_nonneg nan ew0)).trans h1
  obtain ⟨arg0, arg⟩ := payArg_low M D argf A0 B0 A.L1 n.k3
  have peakV := peak_low M (by simp [partSize]) n.han anf n.keptV
  have peakD := peak_low M (by simp [partSize]) n.ha2 a2f n.keptD
  obtain ⟨F0, gD⟩ := goodD
  have cut := fun α1 α2 => motion_cut M D H K.many A.hw wf A.L1 A.a0 sc r1f r2f A.hσ ha α1 α2
  -- the argument is large enough
  have need : ((1 + 20 * u) * an.val + 96 / 100 * (e0.val * w.val) + 1000 * u * D.L0.val)
      + (fac2.val - 1) * (w.val * ((1 + 11 * u) * a2.val + 96 / 100 * e0.val))
      ≤ (1 + 1000 * u) * (payArg M D (M.add_rn an (M.mul_rn (errA2 M fac2 a2 e0) w)) (M.mul_rn e0 w)).val := by
    refine le_trans ?_ (arg.trans (mul_le_mul_of_nonneg_right (by linarith) arg0))
    set R' := (errA2 M fac2 a2 e0).val
    set E := (M.mul_rn (errA2 M fac2 a2 e0) w).val
    set A' := (M.add_rn an (M.mul_rn (errA2 M fac2 a2 e0) w)).val
    have r1' := mul_le_mul_of_nonneg_right R w0
    have Rw := mul_nonneg R0 w0
    have ew2 : (1 + 50 * u) * (R' * w.val) ≤ (1 + 60 * u) * E := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ew (show 0 ≤ 1 + 60 * u by linarith))
      rw [← mul_assoc (1 + 60 * u)]
      refine mul_le_mul_of_nonneg_right ?_ Rw
      norm_num at u1; nlinarith
    have A2 : (1 + 60 * u) * (an.val + E) ≤ (1 + 100 * u) * A' := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 100 * u by linarith))
      rw [← mul_assoc (1 + 100 * u)]
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg nan ew0)
      norm_num at u1; nlinarith
    have an2 := mul_le_mul_of_nonneg_right (show 1 + 20 * u ≤ 1 + 60 * u by linarith) nan
    have B2 : 96 / 100 * (e0.val * w.val) ≤ 99 / 100 * (M.mul_rn e0 w).val := by
      have := mul_le_mul_of_nonneg_right (show (97 : ℝ) / 100 ≤ 1 - u by norm_num at u1 ⊢; linarith)
        (mul_nonneg ne0 w0)
      linarith
    linarith
  refine sample_sup M D H (G := fun ξ η α1 α2 => motion D S a σ a' ξ η α1 α2)
    (G0 := fun ξ η α1 => gOf D ξ • F0 ξ η α1 + (D.L0.val * tOf D ξ) • frameC σ a' (hOf D η)) K.hN1 K.hN2 K.f1 K.f2 fin
    arg0 (cut 0 0).1 (cut 0 0).2.1 n.ez (fun α1 α2 => (cut α1 α2).2.2)
    (fun g ξ η α2 => motion_trig1 D K.hJ g σ a' ξ η α2) (fun g ξ η α1 => motion_trig2 D K.hLm g σ a' ξ η α1)
    (fun s => ?_) (fun s => ?_) need
  · have hξ := (nodes_in M D H s.2.2.1 s.2.2.2).1
    have m := motion_move M D (S := S) (a := a) H.ok A ha hξ (yH D hn s.2.2.2) (angle s.1) (angle s.2.1)
    have g := good e0f wf s
    have pk : ‖sto (V s)‖ ≤ (1 + 11 * u) * an.val := by
      unfold sto; rw [norm_stored]; exact (peakV s).2
    have p8 := peak_eight nan pk
    have t1 := norm_le_norm_add_norm_sub (sto (V s))
      (motion D S a σ D.a.val (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1) (angle s.2.1))
    have t2 := norm_le_norm_add_norm_sub' (motion D S a σ a' (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1) (angle s.2.1))
      (motion D S a σ D.a.val (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1) (angle s.2.1))
    linarith
  · have hξ := (nodes_in M D H s.2.2.1 s.2.2.2).1
    unfold motion
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (gOf_nonneg M D H.ok hξ)]
    have gw := gOf_le M D H.ok A.hw wf hξ
    have g0 := gOf_nonneg M D H.ok hξ
    refine mul_le_mul ((le_mul_of_one_le_left g0 (by linarith)).trans gw) ?_ (norm_nonneg _) w0
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add ?_ (gD e0f s))
    rw [norm_stored]; exact (peakD s).2

/-! ## The second bound -/

/-- The numbers of the second bound, only where every sampled label has `l = 0`. -/
structure SpeedSecond {Nf : ℕ} (zt zx fac1 : Float64Val) (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx))
    (S : Finset (Fin nh)) (J : ℕ) (Vc : Fin Nf → Fin (partSize 0) → Float64Val)
    (Vd : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize 0) → Float64Val)
    (fine atC atD e0 ctr w r1 r2 : Float64Val) : Prop where
  hNf : 2 * J < Nf
  ff : angleFactor J Nf ≤ fine.val
  hC : atC ∈ peakRss M Vc
  hD : atD ∈ peakRss M Vd
  h0 : e0 ∈ weighted M D S (fun h => (L h).rndH 0)
  nctr : NonNegOrInf ctr
  keptC : ∀ s i, Kept ((Vc s i).val * (Vc s i).val)
  keptD : ∀ s i, Kept ((Vd s i).val * (Vd s i).val)
  k1 : Kept (ctr.val * w.val)
  k2 : Kept ((M.add_rn e0 ctr).val * w.val)
  k3 : Kept (atC.val * (onePlus M (1 / 10 ^ 11)).val)
  k4 : Kept (atD.val * (onePlus M (1 / 10 ^ 11)).val)
  k5 : Kept (fine.val * (payArg M D atC (M.mul_rn ctr w)).val)
  ez : EzFKept M zt zx fac1 (payArg M D atD (M.mul_rn (M.add_rn e0 ctr) w)) r1 r2

variable {Nf : ℕ} {Vc : Fin Nf → Fin (partSize 0) → Float64Val}
  {Vd : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize 0) → Float64Val}
  {fine atC atD ctr : Float64Val} {Ā : Fin nh → Fin 24 → ℂ} {yb : EuclideanSpace ℝ (Fin (partSize 0))}

/-- **The second bound of a speed**, for the sampled labels, all with `l = 0`. -/
theorem speed_second (K : Ctx M D P T C zt zx czT czX hn L a S J 0 N1 N2 fac1 fac2) {σ a' : ℝ}
    (A : SpeedArgs M D w σ) (sc : SpeedCut M D P T L S w r1 r2)
    (n : SpeedSecond M D zt zx fac1 L S J Vc Vd fine atC atD e0 ctr w r1 r2) (goodC : GoodVC D S ctr w Ā yb Vc)
    (goodD : GoodVD M D P czT hn a S σ e0 ctr w Ā yb Vd) (ha : |a' - D.a.val| ≤ 100 * u * D.a.val)
    (fin : (vCentred M D zt zx fac1 fine atC atD e0 ctr w r1 r2).IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 6998 * u) * ‖motion D S a σ a' ξ η α1 α2‖
        ≤ (vCentred M D zt zx fac1 fine atC atD e0 ctr w r1 r2).val := by
  intro ξ hξ η hη α1 α2
  have u0 := u_pos
  have u1 := u_le16
  have H := K.run
  have fin' : (M.add_rn (M.mul_rn fine (payArg M D atC (M.mul_rn ctr w)))
    (ezF M zt zx fac1 (payArg M D atD (M.mul_rn (M.add_rn e0 ctr) w)) r1 r2)).IsFin := fin
  obtain ⟨xf, yf⟩ := add_rn_isFin_args M fin'
  obtain ⟨-, caf⟩ := mul_rn_isFin_args M xf
  obtain ⟨-, -, daf, r1f, r2f⟩ := ezF_args M yf
  obtain ⟨c1f, -⟩ := add_rn_isFin_args M (show (M.add_rn _ _).IsFin from caf)
  obtain ⟨c2f, cwf⟩ := add_rn_isFin_args M c1f
  obtain ⟨atCf, -⟩ := mul_rn_isFin_args M c2f
  obtain ⟨ctrf, wf⟩ := mul_rn_isFin_args M cwf
  obtain ⟨d1f, -⟩ := add_rn_isFin_args M (show (M.add_rn _ _).IsFin from daf)
  obtain ⟨d2f, ewf⟩ := add_rn_isFin_args M d1f
  obtain ⟨atDf, -⟩ := mul_rn_isFin_args M d2f
  obtain ⟨esf, -⟩ := mul_rn_isFin_args M ewf
  obtain ⟨e0f, -⟩ := add_rn_isFin_args M esf
  have ne0 := (nn_weighted M D S (fun h => nn_rnd M D H h 0) n.h0).2 e0f
  have c0 := n.nctr.2 ctrf
  have nC := (nn_peakRss M n.hC).2 atCf
  have nD := (nn_peakRss M n.hD).2 atDf
  obtain ⟨w0, -⟩ := w2_low M D H.ok A.hw wf
  obtain ⟨cw0, cw⟩ := mul_low M cwf c0 w0 n.k1
  have h1 := rn_add_ge M (isFloat64Unbounded_val e0f) (isFloat64Unbounded_val ctrf) (add_nonneg ne0 c0)
  rw [← add_rn_val M esf] at h1
  have es0 := (mul_nonneg one_sub_u_nonneg (add_nonneg ne0 c0)).trans h1
  obtain ⟨ew0, ew⟩ := mul_low M ewf es0 w0 n.k2
  obtain ⟨ca0, ca⟩ := payArg_low M D caf nC cw0 A.L1 n.k3
  obtain ⟨da0, da⟩ := payArg_low M D daf nD ew0 A.L1 n.k4
  have peakC := peak_low M (by simp [partSize]) n.hC atCf n.keptC
  have peakD := peak_low M (by simp [partSize]) n.hD atDf n.keptD
  have L0 : 0 ≤ u * D.L0.val := mul_nonneg u0.le (by linarith [A.L1])
  -- the constants
  have B1 := fine_sup M (F := fun α => field D S 0 Ā α 0 + yb) n.hNf n.ff xf ca0 n.k5
    (v := (1 + 20 * u) * atC.val + 8 / 100 * (ctr.val * w.val) + 300 * u * D.L0.val)
    (fun g => by
      simp only [map_add]
      exact (field_trig1 D S 0 Ā K.hJ g 0).add (isTrig_const _ _))
    (fun s => by
      have g := goodC ctrf wf s
      have pk : ‖sto (Vc s)‖ ≤ (1 + 11 * u) * atC.val := by unfold sto; rw [norm_stored]; exact (peakC s).2
      have p8 := peak_eight nC pk
      have t1 := norm_le_norm_add_norm_sub (sto (Vc s)) (field D S 0 Ā (angle s) 0 + yb)
      linarith)
    (by
      refine le_trans ?_ ca
      have a1 := mul_le_mul_of_nonneg_right (show 1 + 20 * u ≤ 1 + 100 * u by linarith) nC
      have a2 := mul_le_mul_of_nonneg_right (show (97 : ℝ) / 100 ≤ 1 - u by norm_num at u1 ⊢; linarith)
        (mul_nonneg c0 w0)
      have a3 := mul_nonneg c0 w0
      linarith) α1
  -- the difference
  have cut := fun α1 α2 => motion_cut M D H K.many A.hw wf A.L1 A.a0 sc r1f r2f A.hσ ha α1 α2
  have sv : ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
      ‖motion D S a σ a' (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1) (angle s.2.1)
        - (field D S 0 Ā (angle s.1) 0 + yb)‖
      ≤ (1 + 20 * u) * atD.val + (96 / 100 * e0.val + 8 / 100 * ctr.val) * w.val + 1000 * u * D.L0.val := by
    intro s
    have hξ := (nodes_in M D H s.2.2.1 s.2.2.2).1
    have m := motion_move M D (S := S) (a := a) H.ok A ha hξ (yH D hn s.2.2.2) (angle s.1) (angle s.2.1)
    have g := goodD e0f ctrf wf s
    have pk : ‖sto (Vd s)‖ ≤ (1 + 11 * u) * atD.val := by unfold sto; rw [norm_stored]; exact (peakD s).2
    have p8 := peak_eight nD pk
    set Y := motion D S a σ D.a.val (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1) (angle s.2.1)
    set Y' := motion D S a σ a' (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1) (angle s.2.1)
    set c := field D S 0 Ā (angle s.1) 0 + yb
    have t1 := norm_le_norm_add_norm_sub (sto (Vd s)) (Y - c)
    have t2 : ‖Y' - c‖ ≤ ‖Y - c‖ + ‖Y' - Y‖ := by
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1; abel
    linarith
  have B2 := sample_sup M D H (G := fun ξ η α1 α2 => motion D S a σ a' ξ η α1 α2 - (field D S 0 Ā α1 0 + yb))
    (G0 := fun _ _ _ => 0) (fac2 := 1) K.hN1 K.hN2 K.f1 (by simp [angleFactor]) yf da0 (cut 0 0).1 (cut 0 0).2.1 n.ez
    (fun α1 α2 => (cut α1 α2).2.2.sub_const _)
    (fun g ξ η α2 => by
      simp only [map_sub, map_add]
      exact (motion_trig1 D K.hJ g σ a' ξ η α2).sub ((field_trig1 D S 0 Ā K.hJ g 0).add (isTrig_const _ _)))
    (fun g ξ η α1 => by
      simp only [map_sub]
      exact (motion_trig2 D K.hLm g σ a' ξ η α1).sub (isTrig_const 0 _))
    sv (fun s => by rw [sub_zero]; exact sv s) (by
      rw [sub_self, zero_mul, add_zero]
      refine le_trans ?_ (da.trans (mul_le_mul_of_nonneg_right (by linarith) da0))
      have a1 := mul_le_mul_of_nonneg_right (show 1 + 20 * u ≤ 1 + 100 * u by linarith) nD
      have ec := add_nonneg ne0 c0
      have a2 := mul_le_mul_of_nonneg_right (show (98 : ℝ) / 100 ≤ 1 - u by norm_num at u1 ⊢; linarith) ec
      have a3 := mul_le_mul_of_nonneg_right (a2.trans h1) w0
      have a4 := mul_le_mul_of_nonneg_right (show (99 : ℝ) / 100 ≤ 1 - u by norm_num at u1 ⊢; linarith)
        (mul_nonneg es0 w0)
      have a5 := mul_nonneg ne0 w0
      have a6 := mul_nonneg c0 w0
      nlinarith) ξ hξ η hη α1 α2
  have h := add_two (k := 7000) (by norm_num) (by norm_num) (norm_nonneg _) (norm_nonneg _) B1 B2
    (norm_le_norm_add_norm_sub' (motion D S a σ a' ξ η α1 α2) (field D S 0 Ā α1 0 + yb)) fin'
  norm_num at h ⊢
  exact h

/-! ## The two ways -/

/-- **`V_plus` and `V_minus`, line 701.** `bv` is `bound_v`, `wsup` is `W_sup`. -/
theorem speed_run (H : Run M D P T C zt zx czT czX hn L a) (many : nh ≤ 1200) {σ a' : ℝ} (A : SpeedArgs M D w σ)
    (L2 : D.L0.val ≤ 100) (Lf : D.L0.IsFin) (af : D.a.IsFin) (ha : |a' - D.a.val| ≤ 100 * u * D.a.val)
    {bv out wsup v : Float64Val} (hout : out ∈ weighted M D Sᶜ (fun h => (L h).boundH 0))
    (k1 : Kept (out.val * w.val)) (k2 : Kept ((M.sub_rn float64One D.ta).val * wsup.val))
    (hbv : bv.IsFin → ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 6998 * u) * ‖motion D S a σ a' ξ η α1 α2‖ ≤ bv.val)
    (hws : wsup.IsFin → ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 3000 * u) * (tOf D ξ * (1 - tOf D ξ) * ‖field D Finset.univ 0 (fun h c => a h c ξ η) α1 α2‖) ≤ wsup.val)
    (hv : v ∈ vSpeed M D bv out w wsup) (vf : v.IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      ‖motion D Finset.univ a σ a' ξ η α1 α2‖ ≤ v.val := by
  intro ξ hξ η hη α1 α2
  have u0 := u_pos
  have u1 := u_le16
  have ok := H.ok
  have g0 := gOf_nonneg M D ok hξ
  obtain ⟨t0, t1⟩ := tOf_unit M D ok hξ
  have drop : ∀ {k x : ℝ}, 0 ≤ k → 0 ≤ x → (1 + k * u) * x ≤ v.val → x ≤ v.val := fun k0 x0 h =>
    (le_mul_of_one_le_left x0 (by nlinarith)).trans h
  rcases tmin_two hv with e | e
  · rw [e] at vf
    obtain ⟨bf, owf⟩ := add_rn_isFin_args M vf
    obtain ⟨outf, wf⟩ := mul_rn_isFin_args M owf
    obtain ⟨out0, ol⟩ := out_low M D H many (Finset.Subset.refl _) 0 hout outf hξ hη α1 α2
    obtain ⟨w0, -⟩ := w2_low M D ok A.hw wf
    obtain ⟨-, m⟩ := mul_low M owf out0 w0 k1
    have gw := gOf_le M D ok A.hw wf hξ
    set N := ‖field D Sᶜ 0 (fun h c => a h c ξ η) α1 α2‖ with hN
    have N0 : 0 ≤ N := norm_nonneg _
    have p := mul_le_mul ol gw (mul_nonneg (by linarith) g0) out0
    have h2 : (1 + 6000 * u) * ‖gOf D ξ • field D Sᶜ 0 (fun h c => a h c ξ η) α1 α2‖ ≤ (M.mul_rn out w).val := by
      rw [norm_smul, Real.norm_of_nonneg g0, ← hN]
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left p one_sub_u_nonneg).trans m)
      have e2 : (1 - u) * ((1 + 6000 * u) * N * ((1 + 8000 * u) * gOf D ξ))
          = ((1 - u) * (1 + 6000 * u) * (1 + 8000 * u)) * (gOf D ξ * N) := by ring
      rw [e2]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg g0 N0)
      have : 1 ≤ (1 - u) * (1 + 8000 * u) := by norm_num at u1; nlinarith
      have h3 := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 + 6000 * u by linarith)
      linarith
    have h1 := (mul_le_mul_of_nonneg_right (show 1 + 6000 * u ≤ 1 + 6998 * u by linarith) (norm_nonneg _)).trans
      (hbv bf ξ hξ η hη α1 α2)
    have split : motion D Finset.univ a σ a' ξ η α1 α2
        = motion D S a σ a' ξ η α1 α2 + gOf D ξ • field D Sᶜ 0 (fun h c => a h c ξ η) α1 α2 := by
      unfold motion
      rw [field_all D S, smul_add]; abel
    have h := add_two (by norm_num) (by norm_num) (norm_nonneg _) (norm_nonneg _) h1 h2 (norm_add_le _ _) vf
    rw [← split, ← e] at h
    exact drop (by norm_num) (norm_nonneg _) h
  · rw [e] at vf
    obtain ⟨wwf, ff⟩ := add_rn_isFin_args M vf
    obtain ⟨sf, wsf⟩ := mul_rn_isFin_args M wwf
    have hW := hws wsf ξ hξ η hη α1 α2
    set N := ‖field D Finset.univ 0 (fun h c => a h c ξ η) α1 α2‖ with hN
    have N0 : 0 ≤ N := norm_nonneg _
    have X0 : 0 ≤ tOf D ξ * (1 - tOf D ξ) * N := mul_nonneg (mul_nonneg t0 (by linarith)) N0
    have ws0 : 0 ≤ wsup.val := (mul_nonneg (by linarith) X0).trans hW
    have tat := (tOf_mem M D ok hξ).1
    have s1 := rn_add_ge M (a := 1) (b := -D.ta.val) isFloat64Unbounded_one
      (unbounded_neg (isFloat64Unbounded_val (sub_rn_isFin_args M sf).2)) (by linarith)
    rw [← sub_eq_add_neg, ← val_float64One, ← sub_rn_val M sf, val_float64One] at s1
    have s0 := (mul_nonneg one_sub_u_nonneg (show 0 ≤ 1 - D.ta.val by linarith)).trans s1
    obtain ⟨-, m⟩ := mul_low M wwf s0 ws0 k2
    have s2 : (1 - u) * (1 - tOf D ξ) ≤ (M.sub_rn float64One D.ta).val :=
      (mul_le_mul_of_nonneg_left (by linarith) one_sub_u_nonneg).trans s1
    have p := mul_le_mul s2 hW (mul_nonneg (by linarith) X0) s0
    have h1 : (1 + 2900 * u) * ‖gOf D ξ • field D Finset.univ 0 (fun h c => a h c ξ η) α1 α2‖
        ≤ (M.mul_rn (M.sub_rn float64One D.ta) wsup).val := by
      rw [norm_smul, Real.norm_of_nonneg g0, ← hN]
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left p one_sub_u_nonneg).trans m)
      have e2 : (1 - u) * ((1 - u) * (1 - tOf D ξ) * ((1 + 3000 * u) * (tOf D ξ * (1 - tOf D ξ) * N)))
          = ((1 - u) * (1 - u) * (1 + 3000 * u)) * (gOf D ξ * N) := by unfold gOf; ring
      rw [e2]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg g0 N0)
      norm_num at u1
      nlinarith [mul_nonneg u0.le u0.le, mul_nonneg u0.le (mul_nonneg u0.le u0.le)]
    have h2 : (1 + 2900 * u) * ‖(D.L0.val * tOf D ξ) • frameC σ a' (hOf D η)‖ ≤ (frameSpeed M D).val := by
      have L0 : 0 ≤ D.L0.val := by linarith [A.L1]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg L0 t0), frameC_norm A.hσ]
      have h := frame_speed_low M D ok Lf A.L1 L2 af A.a0 A.a7 ff _ (tOf_mem M D ok hξ) (hOf D η) a' ha
      refine le_trans (mul_le_mul_of_nonneg_right (by linarith) ?_) h
      exact mul_nonneg (mul_nonneg L0 t0) (Real.sqrt_nonneg _)
    have h := add_two (z := ‖motion D Finset.univ a σ a' ξ η α1 α2‖) (by norm_num) (by norm_num) (norm_nonneg _)
      (norm_nonneg _) h1 h2 (norm_add_le _ _) vf
    rw [← e] at h
    exact drop (by norm_num) (norm_nonneg _) h

end bounds.second_model_suprema.SubCell

#print axioms bounds.second_model_suprema.SubCell.speed_first
#print axioms bounds.second_model_suprema.SubCell.speed_second
#print axioms bounds.second_model_suprema.SubCell.speed_run
