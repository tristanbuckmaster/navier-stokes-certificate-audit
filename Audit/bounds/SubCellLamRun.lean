import Audit.bounds.SubCellLam

/-!
# `_sub_cell_suprema`, output (I): `lam` and `strain_opnorm`

`Ctx` holds what all outputs share: the run of the labels, the set `S` of sampled labels, the numbers of angles and
the factors. `lam_first`, `strain_first` are step 9 with the samples, `lam_second`, `strain_second` with the constants.
`lam_run`, `lam_run_single` join them as lines 658-669 do, with the labels that are not sampled.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-- What all outputs share. `S` are the sampled labels, `J` and `Lm` bounds of `|j1|` and `|l|` there. -/
structure Ctx (P : Proposals nh) (T : Tables) (C : Coefs nh nct ncx) (zt zx : Float64Val)
    (czT : Fin (nodeCount P.nt) → Float64Val) (czX : Fin (nodeCount P.nx) → Float64Val)
    (hn : Fin (nodeCount P.nx) → Float64Val) (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx))
    (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (S : Finset (Fin nh)) (J Lm N1 N2 : ℕ) (fac1 fac2 : Float64Val) : Prop where
  run : Run M D P T C zt zx czT czX hn L a
  many : nh ≤ 1200
  hJ : ∀ h ∈ S, ((D.beta h).1 - (D.beta h).2).natAbs ≤ J
  hLm : ∀ h ∈ S, (D.beta h).2.natAbs ≤ Lm
  hN1 : 2 * J < N1
  hN2 : 2 * Lm < N2
  f1 : angleFactor J N1 ≤ fac1.val
  f2 : angleFactor Lm N2 ≤ fac2.val
  fin1 : fac1.IsFin
  fin2 : fac2.IsFin

variable {P : Proposals nh} {T : Tables} {C : Coefs nh nct ncx} {zt zx : Float64Val}
  {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
  {hn : Fin (nodeCount P.nx) → Float64Val} {L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)}
  {a : Fin nh → Fin 24 → ℝ → ℝ → ℂ} {S : Finset (Fin nh)} {J Lm N1 N2 : ℕ} {fac1 fac2 : Float64Val}

/-- `V` are the stored values of the part `p` at the samples (6.2). -/
def Good (P : Proposals nh) (czT : Fin (nodeCount P.nt) → Float64Val) (hn : Fin (nodeCount P.nx) → Float64Val)
    (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (S : Finset (Fin nh)) (p : Fin 4) (e0 : Float64Val)
    (V : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize p) → Float64Val) : Prop :=
  e0.IsFin → ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
    ‖(WithLp.toLp 2 fun i => (V s i).val : EuclideanSpace ℝ (Fin (partSize p)))
      - field D S p (fun h c => a h c (yT M D czT s.2.2.1) (yH D hn s.2.2.2)) (angle s.1) (angle s.2.1)‖
      ≤ 96 / 100 * e0.val

/-- The same for the values minus the part with `l = 0`. -/
def GoodDev (P : Proposals nh) (czT : Fin (nodeCount P.nt) → Float64Val) (hn : Fin (nodeCount P.nx) → Float64Val)
    (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (S : Finset (Fin nh)) (p : Fin 4) (e0 : Float64Val)
    (dv : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize p) → Float64Val) : Prop :=
  ∃ F0 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin (partSize p)), e0.IsFin →
    ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
    ‖(WithLp.toLp 2 fun i => (dv s i).val : EuclideanSpace ℝ (Fin (partSize p)))
      - (field D S p (fun h c => a h c (yT M D czT s.2.2.1) (yH D hn s.2.2.2)) (angle s.1) (angle s.2.1)
        - F0 (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1))‖ ≤ 96 / 100 * e0.val

/-- The stored values of the field of the constants `Ā` at the fine angles (step 8). -/
def GoodCtr (S : Finset (Fin nh)) (p : Fin 4) (ctr : Float64Val) (Ā : Fin nh → Fin 24 → ℂ) {Nf : ℕ}
    (Vc : Fin Nf → Fin (partSize p) → Float64Val) : Prop :=
  ctr.IsFin → ∀ s : Fin Nf, ‖(WithLp.toLp 2 fun i => (Vc s i).val : EuclideanSpace ℝ (Fin (partSize p)))
    - field D S p Ā (angle s) 0‖ ≤ 8 / 100 * ctr.val

/-- The stored values minus the field of the constants (step 8). -/
def GoodDif (P : Proposals nh) (czT : Fin (nodeCount P.nt) → Float64Val) (hn : Fin (nodeCount P.nx) → Float64Val)
    (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (S : Finset (Fin nh)) (p : Fin 4) (e0 ctr : Float64Val)
    (Ā : Fin nh → Fin 24 → ℂ)
    (Vd : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize p) → Float64Val) : Prop :=
  e0.IsFin → ctr.IsFin → ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
    ‖(WithLp.toLp 2 fun i => (Vd s i).val : EuclideanSpace ℝ (Fin (partSize p)))
      - (field D S p (fun h c => a h c (yT M D czT s.2.2.1) (yH D hn s.2.2.2)) (angle s.1) (angle s.2.1)
        - field D S p Ā (angle s.1) 0)‖ ≤ 96 / 100 * e0.val + 8 / 100 * ctr.val

/-! ## Signs -/

lemma nn_weighted (S : Finset (Fin nh)) {v : Fin nh → Float64Val} (h0 : ∀ h, NonNegOrInf (v h)) {r : Float64Val}
    (hr : r ∈ weighted M D S v) : NonNegOrInf r :=
  (Assume.torch.sum_lower M hr fun _ => nonNegOrInf_mul_rn M (h0 _)
    (nonNegOrInf_of_fin (weight_cases D _).1 (weight_nonneg D _))).1

lemma nn_rnd (H : Run M D P T C zt zx czT czX hn L a) (h : Fin nh) (p : Fin 4) : NonNegOrInf ((L h).rndH p) := by
  have hL := H.hL h
  unfold label at hL
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at hL
  obtain ⟨maj, -, ee, -, amp, -, gT, -, gX, -, mT, -, mX, -, mftv, -, mfqv, -, md, -, nodeR, -,
    nodeH, -, rndH, hrH, fTq, -, fXq, -, e⟩ := hL
  rw [e]
  exact nn_rss M (hrH p)

lemma nn_peakRss {α : Type} [Fintype α] {k : ℕ} {V : α → Fin k → Float64Val} {r : Float64Val}
    (hr : r ∈ peakRss M V) : NonNegOrInf r := by
  unfold peakRss at hr
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at hr
  obtain ⟨q, hq, mx, hmx, rfl⟩ := hr
  obtain ⟨⟨k, hk⟩, -⟩ := hmx
  exact nn_sqrt M (by rw [hk]; exact (Assume.torch.sum_lower M (hq k) fun i => nn_square M _).1)

lemma nn_errA2 {fac2 a2 e0 : Float64Val} (f : fac2.IsFin) (one : 1 ≤ fac2.val) (n1 : NonNegOrInf a2)
    (n2 : NonNegOrInf e0) : NonNegOrInf (errA2 M fac2 a2 e0) := by
  refine nonNegOrInf_mul_rn M ?_ (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M n1
    (nn_onePlus M (x := 1 / 10 ^ 9) (by norm_num) (by norm_num))) n2)
  rw [sub_rn_finite M f (show float64One.IsFin from trivial), val_float64One]
  unfold roundRNVal
  split_ifs with h1 h2
  · exact nonNegOrInf_of_fin trivial (rn_nonneg M (by linarith))
  · simp [NonNegOrInf, Float64Val.IsFin]
  · have h0 : fac2.val - 1 = 0 := le_antisymm (not_lt.1 h2) (by linarith)
    rw [h0, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

/-! ## First forms -/

/-- The quadratic form minus a constant, from the samples to the sub-cell (steps 5 to 7). -/
lemma quad_sample (K : Ctx M D P T C zt zx czT czX hn L a S J Lm N1 N2 fac1 fac2)
    {V dv : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize 2) → Float64Val}
    {arg a2 e0 e1 e2 : Float64Val} (ha2 : a2 ∈ peakRss M dv) (a2f : a2.IsFin)
    (keptD : ∀ s i, Kept ((dv s i).val * (dv s i).val))
    (h1 : e1 ∈ weighted M D S (fun h => (L h).fTq 2)) (h2 : e2 ∈ weighted M D S (fun h => (L h).fXq 2))
    (e0f : e0.IsFin) (good : Good M D P czT hn a S 2 e0 V) (goodD : GoodDev M D P czT hn a S 2 e0 dv)
    (kept : EzFKept M zt zx fac1 arg e1 e2) (fin : (ezF M zt zx fac1 arg e1 e2).IsFin) (arg0 : 0 ≤ arg.val)
    {x : Fin 3 → ℝ} (hx : ∑ i, x i ^ 2 = 1) {w v : ℝ}
    (sv : ∀ s, |quad (WithLp.toLp 2 fun i => (V s i).val) x - w| ≤ v)
    (arg_ok : (v + 96 / 100 * e0.val) + (fac2.val - 1) * ((1 + 11 * u) * a2.val + 96 / 100 * e0.val)
      ≤ (1 + 1000 * u) * arg.val) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 7000 * u) * |quad (field D S 2 (fun h c => a h c ξ η) α1 α2) x - w|
        ≤ (ezF M zt zx fac1 arg e1 e2).val := by
  obtain ⟨-, -, -, e1f, e2f⟩ := ezF_args M fin
  obtain ⟨F0, gD⟩ := goodD
  have peakD := peak_low M (by simp [partSize]) ha2 a2f keptD
  have cut := fun α1 α2 => field_cutBy M D K.run K.many (Finset.Subset.refl S) 2 h1 h2 e1f e2f α1 α2
  have ql : ∀ w : EuclideanSpace ℝ (Fin (partSize 2)), ‖quadL x w‖ ≤ ‖w‖ := fun w => quad_le hx w
  have main := sample_sup M D K.run
    (G := fun ξ η α1 α2 => quadL x (field D S 2 (fun h c => a h c ξ η) α1 α2) - w)
    (G0 := fun ξ η α1 => quadL x (F0 ξ η α1) - w) K.hN1 K.hN2 K.f1 K.f2 fin arg0 (cut 0 0).1 (cut 0 0).2.1 kept
    (fun α1 α2 => ((cut α1 α2).2.2.map (quadL x) ql).sub_const w)
    (fun g ξ η α2 => by
      simp only [map_sub]
      exact (field_trig1 D S 2 _ K.hJ (g.comp (quadL x)) α2).sub (isTrig_const _ _))
    (fun g ξ η α1 => by
      simp only [map_sub]
      exact (field_trig2 D S 2 _ K.hLm (g.comp (quadL x)) α1).sub (isTrig_const _ _))
    (fun s => ?_) (fun s => ?_) arg_ok
  · intro ξ hξ η hη α1 α2
    exact main ξ hξ η hη α1 α2
  · have g := (ql _).trans (good e0f s)
    rw [map_sub, Real.norm_eq_abs, abs_sub_comm] at g
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (add_le_add (sv s) g)
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1
    rw [quadL_apply x (WithLp.toLp 2 fun i => (V s i).val)]; ring
  · rw [sub_sub_sub_cancel_right, ← map_sub]
    refine (ql _).trans ((norm_le_norm_add_norm_sub _ _).trans (add_le_add ?_ (gD e0f s)))
    rw [norm_stored]; exact (peakD s).2

/-- The numbers of `lam` and `strain_opnorm` before the single case, without `out_sum`. -/
structure FirstNum (V dv : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize 2) → Float64Val)
    (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)) (S : Finset (Fin nh)) (zt zx fac1 fac2 : Float64Val)
    (la mu a2 e0 e1 e2 : Float64Val) : Prop where
  eig : (la, mu) ∈ eigPeak M V
  /-- test `:845` -/
  big : 1 / 10 ^ 100 ≤ max la.val mu.val
  ha2 : a2 ∈ peakRss M dv
  h0 : e0 ∈ weighted M D S (fun h => (L h).rndH 2)
  h1 : e1 ∈ weighted M D S (fun h => (L h).fTq 2)
  h2 : e2 ∈ weighted M D S (fun h => (L h).fXq 2)
  keptD : ∀ s i, Kept ((dv s i).val * (dv s i).val)
  err : ErrKept M fac2 a2 e0
  ezL : ∀ c ∈ Assume.torch.maximum (M.add_rn la mu) float64Zero,
    EzFKept M zt zx fac1 (lamArg M la mu c (M.add_rn e0 (errA2 M fac2 a2 e0))) e1 e2
  ezN : ∀ top ∈ Assume.torch.maximum la mu, EzFKept M zt zx fac1 (normArg M top (errA2 M fac2 a2 e0) e0) e1 e2

variable {V dv : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize 2) → Float64Val}
  {la mu a2 e0 e1 e2 : Float64Val}

lemma unit_exists : ∃ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = 1 := ⟨![1, 0, 0], by simp [Fin.sum_univ_three]⟩

/-- `λ_max + (-λ_min)` is not far below 0. -/
lemma peaks_sum {α : Type} [Fintype α] [Nonempty α] {V : α → Fin (partSize 2) → Float64Val} {la mu : Float64Val}
    (h : (la, mu) ∈ eigPeak M V) (lf : la.IsFin) (mf : mu.IsFin) :
    0 ≤ la.val + mu.val + 2 * (54 / 10 ^ 9 * max la.val mu.val + 1 / 10 ^ 138) := by
  obtain ⟨s⟩ := ‹Nonempty α›
  obtain ⟨x, hx⟩ := unit_exists
  have r := (eigPeak_low M h).2.2 lf mf s x hx
  linarith [r.1, r.2]

lemma sample_nonempty (K : Ctx M D P T C zt zx czT czX hn L a S J Lm N1 N2 fac1 fac2) :
    Nonempty (Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx)) := by
  have := K.hN1
  have := K.hN2
  exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by unfold nodeCount; omega⟩, ⟨0, by unfold nodeCount; omega⟩)⟩

/-- **The eigenvalue, first form** (line 658). -/
theorem lam_first (K : Ctx M D P T C zt zx czT czX hn L a S J Lm N1 N2 fac1 fac2)
    (n : FirstNum M D V dv L S zt zx fac1 fac2 la mu a2 e0 e1 e2) (good : Good M D P czT hn a S 2 e0 V)
    (goodD : GoodDev M D P czT hn a S 2 e0 dv) {lb : Float64Val}
    (hlb : lb ∈ lamBound M la mu (fun v => ezF M zt zx fac1 v e1 e2) (M.add_rn e0 (errA2 M fac2 a2 e0))) :
    lb ≠ .negInf ∧ (lb.IsFin → ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ, ∀ x : Fin 3 → ℝ,
      ∑ i, x i ^ 2 = 1 → quad (field D S 2 (fun h c => a h c ξ η) α1 α2) x
        + 3000 * u * |quad (field D S 2 (fun h c => a h c ξ η) α1 α2) x| ≤ lb.val) := by
  have H := K.run
  have := sample_nonempty M D K
  obtain ⟨c, hc, rfl⟩ := lamBound_mem M hlb
  have one1 := (one_le_angleFactor K.hN1).trans K.f1
  have one2 := (one_le_angleFactor K.hN2).trans K.f2
  have ne0 := nn_weighted M D S (fun h => nn_rnd M D H h 2) n.h0
  have ne1 := nn_weighted M D S (fun h => (nn_label M D H h 2).1) n.h1
  have ne2 := nn_weighted M D S (fun h => (nn_label M D H h 2).2.1) n.h2
  have na2 := nn_peakRss M n.ha2
  have nR := nn_errA2 M K.fin2 one2 na2 ne0
  refine ⟨lamOuter_notLow M (nn_ezF M (nonNegOrInf_of_fin H.testT.1 (zero_le_one.trans H.testT.2))
    (nonNegOrInf_of_fin H.testX.1 (zero_le_one.trans H.testX.2))
    (nonNegOrInf_of_fin K.fin1 (zero_le_one.trans one1)) (nn_lamArg M hc (nonNegOrInf_add_rn M ne0 nR)) ne1 ne2),
    fun f ξ hξ η hη α1 α2 x hx => ?_⟩
  obtain ⟨s1f, ezf⟩ := add_rn_isFin_args M (show (M.add_rn _ _).IsFin from f)
  obtain ⟨lf, mf, -⟩ := spread_val M (add_rn_isFin_args M s1f).2
  have argf := (ezF_args M ezf).2.2.1
  obtain ⟨e0f, Rf⟩ := add_rn_isFin_args M (add_rn_isFin_args M (show (M.add_rn _ _).IsFin from argf)).2
  have a2f : a2.IsFin := (mul_rn_isFin_args M (add_rn_isFin_args M (mul_rn_isFin_args M
    (show (M.mul_rn _ _).IsFin from Rf)).2).1).1
  obtain ⟨R0, R⟩ := errA2_ge M Rf one2 (na2.2 a2f) (ne0.2 e0f) n.err
  have pm := peaks_sum M n.eig lf mf
  obtain ⟨arg0, arg⟩ := lamFirst_ok M hc argf n.big (ne0.2 e0f) R0 pm
  have q := quad_sample M D K n.ha2 a2f n.keptD n.h1 n.h2 e0f good goodD (n.ezL c hc) ezf arg0 hx
    (w := (la.val - mu.val) / 2) (v := (la.val + mu.val) / 2 + 54 / 10 ^ 9 * max la.val mu.val + 1 / 10 ^ 138)
    (fun s => by
      have r := (eigPeak_low M n.eig).2.2 lf mf s x hx
      rw [abs_le]; constructor <;> linarith [r.1, r.2])
    (le_trans (add_le_add le_rfl R) arg) ξ hξ η hη α1 α2
  refine lamOuter_low M f (τ := 0) ?_ le_rfl (by rw [add_zero]; exact q)
  have BA : max la.val mu.val ≤ |la.val| + |mu.val| :=
    max_le ((le_abs_self _).trans (by linarith [abs_nonneg mu.val]))
      ((le_abs_self _).trans (by linarith [abs_nonneg la.val]))
  have h3 : (1 : ℝ) / 10 ^ 150 ≤ 1 / 10 ^ 7 * (1 / 10 ^ 100) := by
    rw [one_div_mul_one_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [zero_add]
  exact h3.trans (mul_le_mul_of_nonneg_left (n.big.trans BA) (by positivity))

/-- **The norm, first form** (lines 661-662). -/
theorem strain_first (K : Ctx M D P T C zt zx czT czX hn L a S J Lm N1 N2 fac1 fac2)
    (n : FirstNum M D V dv L S zt zx fac1 fac2 la mu a2 e0 e1 e2) (good : Good M D P czT hn a S 2 e0 V)
    (goodD : GoodDev M D P czT hn a S 2 e0 dv) {top : Float64Val} (ht : top ∈ Assume.torch.maximum la mu)
    (f : (ezF M zt zx fac1 (normArg M top (errA2 M fac2 a2 e0) e0) e1 e2).IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ, ∀ x : Fin 3 → ℝ,
      ∑ i, x i ^ 2 = 1 → (1 + 7000 * u) * |quad (field D S 2 (fun h c => a h c ξ η) α1 α2) x|
        ≤ (ezF M zt zx fac1 (normArg M top (errA2 M fac2 a2 e0) e0) e1 e2).val := by
  intro ξ hξ η hη α1 α2 x hx
  have H := K.run
  have one2 := (one_le_angleFactor K.hN2).trans K.f2
  have ne0 := nn_weighted M D S (fun h => nn_rnd M D H h 2) n.h0
  have na2 := nn_peakRss M n.ha2
  have argf := (ezF_args M f).2.2.1
  obtain ⟨tf, e0f⟩ := add_rn_isFin_args M (show (M.add_rn _ _).IsFin from argf)
  obtain ⟨topf, Rf⟩ := add_rn_isFin_args M (mul_rn_isFin_args M tf).1
  have a2f : a2.IsFin := (mul_rn_isFin_args M (add_rn_isFin_args M (mul_rn_isFin_args M
    (show (M.mul_rn _ _).IsFin from Rf)).2).1).1
  obtain ⟨R0, R⟩ := errA2_ge M Rf one2 (na2.2 a2f) (ne0.2 e0f) n.err
  obtain ⟨l1, l2, low⟩ := eigPeak_low M n.eig
  obtain ⟨lf, mf, b1, b2, be⟩ := maximum_spec ht topf l1 l2
  have tv : max la.val mu.val = top.val := by
    refine le_antisymm (max_le b1 b2) ?_
    rcases be with e | e
    · rw [e]; exact le_max_left _ _
    · rw [e]; exact le_max_right _ _
  obtain ⟨arg0, arg⟩ := normArg_ok M (B := top) rfl argf (by rw [← tv]; exact n.big) (ne0.2 e0f) R0
  have q := quad_sample M D K n.ha2 a2f n.keptD n.h1 n.h2 e0f good goodD (n.ezN top ht) f arg0 hx
    (w := 0) (v := (1 + 54 / 10 ^ 9) * top.val + 1 / 10 ^ 138)
    (fun s => by
      have r := low lf mf s x hx
      rw [tv] at r
      rw [sub_zero, abs_le]; constructor <;> linarith [r.1, r.2])
    (le_trans (add_le_add le_rfl R) arg) ξ hξ η hη α1 α2
  rwa [sub_zero] at q

/-! ## Second forms, only where every sampled label has `l = 0` -/

/-- The numbers of the single case, without `out_sum`. `Ā` are the stored means. -/
structure SecondNum {Nf : ℕ} (Vc : Fin Nf → Fin (partSize 2) → Float64Val)
    (Vd : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize 2) → Float64Val)
    (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)) (S : Finset (Fin nh)) (J : ℕ) (zt zx fac1 : Float64Val)
    (lac muc dev e0 e1 e2 fine ctr : Float64Val) : Prop where
  hNf : 2 * J < Nf
  ff : angleFactor J Nf ≤ fine.val
  finF : fine.IsFin
  eig : (lac, muc) ∈ eigPeak M Vc
  hdev : dev ∈ strPeak M Vd
  h0 : e0 ∈ weighted M D S (fun h => (L h).rndH 2)
  h1 : e1 ∈ weighted M D S (fun h => (L h).fTq 2)
  h2 : e2 ∈ weighted M D S (fun h => (L h).fXq 2)
  nctr : NonNegOrInf ctr
  /-- page, step 9, "Second bounds" -/
  ctrBig : ctr.IsFin → 1 / 10 ^ 112 ≤ ctr.val
  ezD : EzFKept M zt zx fac1 (strArg M dev e0 ctr) e1 e2
  keptL : ∀ c ∈ Assume.torch.maximum (M.add_rn lac muc) float64Zero, Kept (fine.val * (lamArg M lac muc c ctr).val)
  keptN : ∀ top ∈ Assume.torch.maximum lac muc, Kept (fine.val * (normCtr M top ctr).val)

variable {Nf : ℕ} {Vc : Fin Nf → Fin (partSize 2) → Float64Val}
  {Vd : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize 2) → Float64Val}
  {lac muc dev fine ctr : Float64Val} {Ā : Fin nh → Fin 24 → ℂ}

/-- `dev_s` of line 665 is never `-∞` and bounds the difference from the constants. -/
theorem dev_part (K : Ctx M D P T C zt zx czT czX hn L a S J 0 N1 N2 fac1 fac2)
    (n : SecondNum M D Vc Vd L S J zt zx fac1 lac muc dev e0 e1 e2 fine ctr)
    (goodV : GoodDif M D P czT hn a S 2 e0 ctr Ā Vd) :
    NonNegOrInf (ezF M zt zx fac1 (strArg M dev e0 ctr) e1 e2) ∧
    ((ezF M zt zx fac1 (strArg M dev e0 ctr) e1 e2).IsFin →
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ, ∀ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = 1 →
      (1 + 7000 * u) * |quad (field D S 2 (fun h c => a h c ξ η) α1 α2) x - quad (field D S 2 Ā α1 0) x|
        ≤ (ezF M zt zx fac1 (strArg M dev e0 ctr) e1 e2).val) := by
  have H := K.run
  have one1 := (one_le_angleFactor K.hN1).trans K.f1
  have ne0 := nn_weighted M D S (fun h => nn_rnd M D H h 2) n.h0
  have ne1 := nn_weighted M D S (fun h => (nn_label M D H h 2).1) n.h1
  have ne2 := nn_weighted M D S (fun h => (nn_label M D H h 2).2.1) n.h2
  obtain ⟨dl, dlow⟩ := strPeak_low M n.hdev
  have parts : (strArg M dev e0 ctr).IsFin → dev.IsFin ∧ e0.IsFin ∧ ctr.IsFin := by
    intro f
    obtain ⟨sf, cf⟩ := add_rn_isFin_args M (show (M.add_rn _ _).IsFin from f)
    obtain ⟨tf, e0f⟩ := add_rn_isFin_args M sf
    exact ⟨(mul_rn_isFin_args M tf).1, e0f, cf⟩
  have narg : NonNegOrInf (strArg M dev e0 ctr) := by
    obtain ⟨kf, kl, k2⟩ := onePlus_ok M (x := 4 / 10 ^ 7) (by norm_num) (by norm_num)
    refine ⟨add_notLow M (add_notLow M (mul_notLow M dl (fun df => ?_) kf (by linarith) k2) ne0) n.nctr, fun f => ?_⟩
    · refine le_trans ?_ (dlow df).1
      exact neg_le_neg ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num)))
    · obtain ⟨df, e0f, cf⟩ := parts f
      exact (strArg_ok M f (dlow df).1 (ne0.2 e0f) (n.ctrBig cf)).1
  refine ⟨nn_ezF M (nonNegOrInf_of_fin H.testT.1 (zero_le_one.trans H.testT.2))
    (nonNegOrInf_of_fin H.testX.1 (zero_le_one.trans H.testX.2))
    (nonNegOrInf_of_fin K.fin1 (zero_le_one.trans one1)) narg ne1 ne2, fun f ξ hξ η hη α1 α2 x hx => ?_⟩
  obtain ⟨-, -, argf, e1f, e2f⟩ := ezF_args M f
  obtain ⟨df, e0f, cf⟩ := parts argf
  obtain ⟨arg0, arg⟩ := strArg_ok M argf (dlow df).1 (ne0.2 e0f) (n.ctrBig cf)
  have cut := fun α1 α2 => field_cutBy M D H K.many (Finset.Subset.refl S) 2 n.h1 n.h2 e1f e2f α1 α2
  have ql : ∀ w : EuclideanSpace ℝ (Fin (partSize 2)), ‖quadL x w‖ ≤ ‖w‖ := fun w => quad_le hx w
  have sv : ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
      ‖quadL x (field D S 2 (fun h c => a h c (yT M D czT s.2.2.1) (yH D hn s.2.2.2)) (angle s.1) (angle s.2.1))
        - quadL x (field D S 2 Ā (angle s.1) 0)‖
      ≤ (1 + 54 / 10 ^ 9) * dev.val + 1 / 10 ^ 138 + (96 / 100 * e0.val + 8 / 100 * ctr.val) := by
    intro s
    have g := (ql _).trans (goodV e0f cf s)
    rw [map_sub, map_sub] at g
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add ?_ g)
    exact (dlow df).2 s x hx
  exact sample_sup M D H
    (G := fun ξ η α1 α2 => quadL x (field D S 2 (fun h c => a h c ξ η) α1 α2) - quadL x (field D S 2 Ā α1 0))
    (G0 := fun _ _ _ => 0) (fac2 := 1) K.hN1 K.hN2 K.f1 (by simp [angleFactor]) f arg0 (cut 0 0).1 (cut 0 0).2.1
    n.ezD (fun α1 α2 => ((cut α1 α2).2.2.map (quadL x) ql).sub_const _)
    (fun g ξ η α2 => by
      simp only [map_sub]
      exact (field_trig1 D S 2 _ K.hJ (g.comp (quadL x)) α2).sub (field_trig1 D S 2 Ā K.hJ (g.comp (quadL x)) 0))
    (fun g ξ η α1 => by
      simp only [map_sub]
      exact (field_trig2 D S 2 _ K.hLm (g.comp (quadL x)) α1).sub (isTrig_const 0 _))
    sv (fun s => by rw [sub_zero]; exact sv s) (by rw [sub_self, zero_mul, add_zero]; exact arg) ξ hξ η hη α1 α2

/-- `lam_c` of line 666 bounds the quadratic form of the constants. -/
theorem lam_ctr (hJ : ∀ h ∈ S, ((D.beta h).1 - (D.beta h).2).natAbs ≤ J)
    (n : SecondNum M D Vc Vd L S J zt zx fac1 lac muc dev e0 e1 e2 fine ctr) (goodC : GoodCtr D S 2 ctr Ā Vc)
    {lb : Float64Val} (hlb : lb ∈ lamBound M lac muc (fun v => M.mul_rn fine v) ctr) :
    lb ≠ .negInf ∧ (lb.IsFin → ∀ α : ℝ, ∀ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = 1 →
      quad (field D S 2 Ā α 0) x + 3000 * u * |quad (field D S 2 Ā α 0) x| ≤ lb.val) := by
  obtain ⟨c, hc, rfl⟩ := lamBound_mem M hlb
  have onef := (one_le_angleFactor n.hNf).trans n.ff
  refine ⟨lamOuter_notLow M (nonNegOrInf_mul_rn M (nonNegOrInf_of_fin n.finF (zero_le_one.trans onef))
    (nn_lamArg M hc n.nctr)), fun f α x hx => ?_⟩
  obtain ⟨s1f, mf'⟩ := add_rn_isFin_args M (show (M.add_rn _ _).IsFin from f)
  obtain ⟨lf, mf, -⟩ := spread_val M (add_rn_isFin_args M s1f).2
  have argf := (mul_rn_isFin_args M mf').2
  have cf := (add_rn_isFin_args M (show (M.add_rn _ _).IsFin from argf)).2
  have : Nonempty (Fin Nf) := ⟨⟨0, by have := n.hNf; omega⟩⟩
  have pm := peaks_sum M n.eig lf mf
  obtain ⟨arg0, arg⟩ := lamCtr_ok M hc argf (n.ctrBig cf) pm
  have c0 : 0 ≤ ctr.val := n.nctr.2 cf
  have ql : ∀ w : EuclideanSpace ℝ (Fin (partSize 2)), ‖quadL x w‖ ≤ ‖w‖ := fun w => quad_le hx w
  have B := fine_sup_rest M (F := fun α => quadL x (field D S 2 Ā α 0) - (lac.val - muc.val) / 2) n.hNf
    (τ := ctr.val / 2) (by linarith) n.ff mf' arg0 (n.keptL c hc)
    (fun g => by
      simp only [map_sub]
      exact (field_trig1 D S 2 Ā hJ (g.comp (quadL x)) 0).sub (isTrig_const _ _))
    (fun s => by
      have g := (ql _).trans (goodC cf s)
      rw [map_sub, Real.norm_eq_abs, abs_sub_comm] at g
      have r := (eigPeak_low M n.eig).2.2 lf mf s x hx
      have sv : |quadL x (WithLp.toLp 2 fun i => (Vc s i).val) - (lac.val - muc.val) / 2|
          ≤ (lac.val + muc.val) / 2 + 54 / 10 ^ 9 * max lac.val muc.val + 1 / 10 ^ 138 := by
        rw [quadL_apply, abs_le]; constructor <;> linarith [r.1, r.2]
      rw [Real.norm_eq_abs]
      refine le_trans (le_trans (le_of_eq ?_) (abs_add_le _ _)) (add_le_add sv g)
      congr 1; ring) arg α
  refine lamOuter_low M f (τ := ctr.val / 2) ?_ (by linarith) B
  have h3 : (1 : ℝ) / 10 ^ 150 ≤ 1 / 10 ^ 112 / 2 := by
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (10 : ℝ) ^ 112 * 2 ≤ 10 ^ 112 * 10 ^ 38 := by gcongr; norm_num
      _ = 10 ^ 150 := by rw [← pow_add]
  have h4 := n.ctrBig cf
  have h5 : 0 ≤ (1 : ℝ) / 10 ^ 7 * (|lac.val| + |muc.val|) := by positivity
  linarith only [h3, h4, h5]

/-- `fac_fine * opnorm_c` of line 668 bounds the norm of the constants. -/
theorem strain_ctr (hJ : ∀ h ∈ S, ((D.beta h).1 - (D.beta h).2).natAbs ≤ J)
    (n : SecondNum M D Vc Vd L S J zt zx fac1 lac muc dev e0 e1 e2 fine ctr) (goodC : GoodCtr D S 2 ctr Ā Vc)
    {top : Float64Val} (ht : top ∈ Assume.torch.maximum lac muc) (f : (M.mul_rn fine (normCtr M top ctr)).IsFin) :
    ∀ α : ℝ, ∀ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = 1 →
      (1 + 7000 * u) * |quad (field D S 2 Ā α 0) x| ≤ (M.mul_rn fine (normCtr M top ctr)).val := by
  intro α x hx
  have argf := (mul_rn_isFin_args M f).2
  obtain ⟨tf, cf⟩ := add_rn_isFin_args M (show (M.add_rn _ _).IsFin from argf)
  have topf := (mul_rn_isFin_args M tf).1
  obtain ⟨l1, l2, low⟩ := eigPeak_low M n.eig
  obtain ⟨lf, mf, b1, b2, be⟩ := maximum_spec ht topf l1 l2
  have tv : max lac.val muc.val = top.val := by
    refine le_antisymm (max_le b1 b2) ?_
    rcases be with e | e
    · rw [e]; exact le_max_left _ _
    · rw [e]; exact le_max_right _ _
  have : Nonempty (Fin Nf) := ⟨⟨0, by have := n.hNf; omega⟩⟩
  have pm := peaks_sum M n.eig lf mf
  rw [tv] at pm
  have t0 : -(1 / 10 ^ 137) ≤ top.val := by
    have e : (1 : ℝ) / 10 ^ 137 = 10 * (1 / 10 ^ 138) := by
      rw [show (10 : ℝ) ^ 138 = 10 * 10 ^ 137 by ring]; field_simp
    have p : (0 : ℝ) < 1 / 10 ^ 138 := by positivity
    rw [e]
    generalize (1 : ℝ) / 10 ^ 138 = τ at pm p ⊢
    norm_num at pm ⊢
    linarith only [pm, p, b1, b2]
  obtain ⟨arg0, arg⟩ := normCtr_ok M argf t0 (n.ctrBig cf)
  have ql : ∀ w : EuclideanSpace ℝ (Fin (partSize 2)), ‖quadL x w‖ ≤ ‖w‖ := fun w => quad_le hx w
  exact fine_sup M (F := fun α => quadL x (field D S 2 Ā α 0)) n.hNf n.ff f arg0 (n.keptN top ht)
    (fun g => field_trig1 D S 2 Ā hJ (g.comp (quadL x)) 0)
    (fun s => by
      have g := (ql _).trans (goodC cf s)
      rw [map_sub] at g
      refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add ?_ g)
      have r := low lf mf s x hx
      rw [tv] at r
      rw [quadL_apply, Real.norm_eq_abs, abs_le]; constructor <;> linarith [r.1, r.2]) arg α

/-! ## The two outputs, with the labels that are not sampled -/

/-- What `lam` and `strain_opnorm` claim. -/
structure LamHolds (D : Data nh nct ncx) (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (lam op : Float64Val) : Prop where
  lam : lam.IsFin → 0 ≤ lam.val ∧ ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ, ∀ x : Fin 3 → ℝ,
    ∑ i, x i ^ 2 = 1 → quad (field D Finset.univ 2 (fun h c => a h c ξ η) α1 α2) x ≤ lam.val
  op : op.IsFin → ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ, ∀ x : Fin 3 → ℝ,
    ∑ i, x i ^ 2 = 1 → |quad (field D Finset.univ 2 (fun h c => a h c ξ η) α1 α2) x| ≤ op.val

lemma field_all (S : Finset (Fin nh)) (p : Fin 4) (A : Fin nh → Fin 24 → ℂ) (α1 α2 : ℝ) :
    field D Finset.univ p A α1 α2 = field D S p A α1 α2 + field D Sᶜ p A α1 α2 := by
  rw [← field_union D disjoint_compl_right, Finset.union_compl]

lemma quad_add (x : Fin 3 → ℝ) (v w : EuclideanSpace ℝ (Fin (partSize 2))) : quad (v + w) x = quad v x + quad w x :=
  map_add (quadL x) v w

/-- The value of the labels that are not sampled. -/
private lemma out_quad (K : Ctx M D P T C zt zx czT czX hn L a S J Lm N1 N2 fac1 fac2) {out : Float64Val}
    (hout : out ∈ weighted M D Sᶜ (fun h => (L h).boundH 2)) (outf : out.IsFin) {ξ η : ℝ}
    (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) (hη : η ∈ Set.Icc (-1 : ℝ) 1) (α1 α2 : ℝ) {x : Fin 3 → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) :
    (1 + 6000 * u) * |quad (field D Sᶜ 2 (fun h c => a h c ξ η) α1 α2) x| ≤ out.val := by
  have u0 := u_pos
  exact (mul_le_mul_of_nonneg_left (quad_le hx _) (by linarith)).trans
    (out_low M D K.run K.many (Finset.Subset.refl _) 2 hout outf hξ hη α1 α2).2

private lemma margin {x b k : ℝ} (k0 : 0 ≤ k) (h : (1 + k * u) * |x| ≤ b) : x + k * u * |x| ≤ b := by
  have := le_abs_self x
  linarith

private lemma drop {x b k : ℝ} (k0 : 0 ≤ k) (h : x + k * u * |x| ≤ b) : x ≤ b := by
  have := mul_nonneg (mul_nonneg k0 u_pos.le) (abs_nonneg x)
  linarith

private lemma drop' {x b k : ℝ} (k0 : 0 ≤ k) (h : (1 + k * u) * |x| ≤ b) : |x| ≤ b := by
  have := mul_nonneg (mul_nonneg k0 u_pos.le) (abs_nonneg x)
  linarith

/-- **`lam` and `strain_opnorm`, lines 658-663.** -/
theorem lam_run (K : Ctx M D P T C zt zx czT czX hn L a S J Lm N1 N2 fac1 fac2)
    (n : FirstNum M D V dv L S zt zx fac1 fac2 la mu a2 e0 e1 e2) (good : Good M D P czT hn a S 2 e0 V)
    (goodD : GoodDev M D P czT hn a S 2 e0 dv) {out : Float64Val}
    (hout : out ∈ weighted M D Sᶜ (fun h => (L h).boundH 2)) {r : Float64Val × Float64Val}
    (hr : r ∈ lamStrain M ⟨zt, zx, fac1, la, mu, e0, e1, e2, errA2 M fac2 a2 e0, out⟩) :
    LamHolds D a r.1 r.2 := by
  have u0 := u_pos
  have nout := nn_weighted M D Sᶜ (fun h => (nn_label M D K.run h 2).2.2) hout
  unfold lamStrain at hr
  simp only [Prog.mem_bind, Prog.mem_pure] at hr
  obtain ⟨lb, hlb, lam, hlam, top, ht, lam', hl', rfl⟩ := hr
  dsimp only
  obtain ⟨nlb, lbh⟩ := lam_first M D K n good goodD hlb
  have opH : (M.add_rn (ezF M zt zx fac1 (normArg M top (errA2 M fac2 a2 e0) e0) e1 e2) out).IsFin →
      ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ, ∀ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = 1 →
      |quad (field D Finset.univ 2 (fun h c => a h c ξ η) α1 α2) x|
        ≤ (M.add_rn (ezF M zt zx fac1 (normArg M top (errA2 M fac2 a2 e0) e0) e1 e2) out).val := by
    intro f ξ hξ η hη α1 α2 x hx
    obtain ⟨f1, f2⟩ := add_rn_isFin_args M f
    have h1 := strain_first M D K n good goodD ht f1 ξ hξ η hη α1 α2 x hx
    have h2 := out_quad M D K hout f2 hξ hη α1 α2 hx
    have h1' := (mul_le_mul_of_nonneg_right (show 1 + 6000 * u ≤ 1 + 7000 * u by linarith) (abs_nonneg _)).trans h1
    have h := add_two (by norm_num) (by norm_num) (abs_nonneg _) (abs_nonneg _) h1' h2 (abs_add_le _ _) f
    rw [← quad_add, ← field_all] at h
    exact drop' (by norm_num) h
  refine ⟨fun f => ?_, opH⟩
  rcases tmin_two hl' with e | e
  · rw [e] at f ⊢
    obtain ⟨c0, sf, le⟩ := clamp_low M hlam f nlb nout
    refine ⟨c0, fun ξ hξ η hη α1 α2 x hx => le_trans ?_ le⟩
    obtain ⟨f1, f2⟩ := add_rn_isFin_args M sf
    have h1 := lbh f1 ξ hξ η hη α1 α2 x hx
    have h2 := out_quad M D K hout f2 hξ hη α1 α2 hx
    have h2' := margin (by norm_num)
      ((mul_le_mul_of_nonneg_right (show 1 + 3000 * u ≤ 1 + 6000 * u by linarith) (abs_nonneg _)).trans h2)
    have h := add_margin (by norm_num) (by norm_num) h1 h2' sf
    rw [← quad_add, ← field_all] at h
    exact drop (by norm_num) h
  · rw [e] at f ⊢
    have h := opH f
    refine ⟨?_, fun ξ hξ η hη α1 α2 x hx => (le_abs_self _).trans (h ξ hξ η hη α1 α2 x hx)⟩
    obtain ⟨x, hx⟩ := unit_exists
    exact (abs_nonneg _).trans (h 0 (by norm_num) 0 (by norm_num) 0 0 x hx)

/-- **`lam` and `strain_opnorm`, lines 664-669**, the single case. -/
theorem lam_run_single (K : Ctx M D P T C zt zx czT czX hn L a S J 0 N1 N2 fac1 fac2)
    (n : SecondNum M D Vc Vd L S J zt zx fac1 lac muc dev e0 e1 e2 fine ctr) (goodC : GoodCtr D S 2 ctr Ā Vc)
    (goodV : GoodDif M D P czT hn a S 2 e0 ctr Ā Vd) {out R : Float64Val}
    (hout : out ∈ weighted M D Sᶜ (fun h => (L h).boundH 2)) {first r : Float64Val × Float64Val}
    (hf : LamHolds D a first.1 first.2)
    (hr : r ∈ lamStrainSingle M ⟨zt, zx, fac1, la, mu, e0, e1, e2, R, out⟩ fine lac muc dev ctr first) :
    LamHolds D a r.1 r.2 := by
  have u0 := u_pos
  have nout := nn_weighted M D Sᶜ (fun h => (nn_label M D K.run h 2).2.2) hout
  unfold lamStrainSingle at hr
  simp only [Prog.mem_bind, Prog.mem_pure] at hr
  obtain ⟨lb, hlb, second, hsec, lam, hlam, top, ht, op, hop, rfl⟩ := hr
  dsimp only
  obtain ⟨nlb, lbh⟩ := lam_ctr M D K.hJ n goodC hlb
  obtain ⟨ndev, devh⟩ := dev_part M D K n goodV
  constructor
  · intro f
    rcases tmin_two hlam with e | e
    · rw [e] at f ⊢; exact hf.lam f
    · rw [e] at f ⊢
      obtain ⟨c0, sf, le⟩ := clamp_low M hsec f (add_notLow M nlb ndev) nout
      refine ⟨c0, fun ξ hξ η hη α1 α2 x hx => le_trans ?_ le⟩
      obtain ⟨f12, f3⟩ := add_rn_isFin_args M sf
      obtain ⟨f1, f2⟩ := add_rn_isFin_args M f12
      have h1 := lbh f1 α1 x hx
      have h2 := devh f2 ξ hξ η hη α1 α2 x hx
      have h2' := margin (by norm_num)
        ((mul_le_mul_of_nonneg_right (show 1 + 3000 * u ≤ 1 + 7000 * u by linarith) (abs_nonneg _)).trans h2)
      have h12 := add_margin (by norm_num) (by norm_num) h1 h2' f12
      rw [add_sub_cancel] at h12
      have h3 := out_quad M D K hout f3 hξ hη α1 α2 hx
      have h3' := margin (by norm_num) ((mul_le_mul_of_nonneg_right
        (show 1 + (3000 - 2) * u ≤ 1 + 6000 * u by linarith) (abs_nonneg _)).trans h3)
      have h := add_margin (by norm_num) (by norm_num) h12 h3' sf
      rw [← quad_add, ← field_all] at h
      exact drop (by norm_num) h
  · intro f
    rcases tmin_two hop with e | e
    · rw [e] at f ⊢; exact hf.op f
    · rw [e] at f ⊢
      intro ξ hξ η hη α1 α2 x hx
      obtain ⟨f12, f3⟩ := add_rn_isFin_args M f
      obtain ⟨f1, f2⟩ := add_rn_isFin_args M f12
      have h1 := strain_ctr M D K.hJ n goodC ht f1 α1 x hx
      have h2 := devh f2 ξ hξ η hη α1 α2 x hx
      have h12 := add_two (by norm_num) (by norm_num) (abs_nonneg _) (abs_nonneg _) h1 h2
        (z := |quad (field D S 2 (fun h c => a h c ξ η) α1 α2) x|)
        (by have := abs_add_le (quad (field D S 2 Ā α1 0) x)
              (quad (field D S 2 (fun h c => a h c ξ η) α1 α2) x - quad (field D S 2 Ā α1 0) x)
            rwa [add_sub_cancel] at this) f12
      have h12' := (mul_le_mul_of_nonneg_right (show 1 + 6000 * u ≤ 1 + (7000 - 2) * u by linarith)
        (abs_nonneg _)).trans h12
      have h3 := out_quad M D K hout f3 hξ hη α1 α2 hx
      have h := add_two (by norm_num) (by norm_num) (abs_nonneg _) (abs_nonneg _) h12' h3 (abs_add_le _ _) f
      rw [← quad_add, ← field_all] at h
      exact drop' (by norm_num) h

end bounds.second_model_suprema.SubCell

#print axioms bounds.second_model_suprema.SubCell.lam_run
#print axioms bounds.second_model_suprema.SubCell.lam_run_single
