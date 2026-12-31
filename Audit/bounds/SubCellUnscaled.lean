import Audit.bounds.SubCellSpeedRun

/-!
# `_sub_cell_suprema`, output (I): `gradomega_unscaled` (step 11)

`unscaled_label` bounds the amplitudes `b` of `∇ω` of one label, times `s³ / (L₀² t)`; `unscaled_sum` is the sum over
the labels. By hand: `Step1` for the majorants without powers, and `Step4U`, (4.1) for the values times the factor.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-- One tail, `rss(amin * seg) * ROUND_UP` (lines 706-709), loses nothing by being small. -/
structure TailU (maj : Fin 9 → Fin 7 → Float64Val) (seg : Fin 9 → Float64Val) (g : Fin 7 → Float64Val) : Prop where
  two : ∀ i j, Kept (2 * (maj i j).val)
  geo : ∀ i j, Kept ((M.mul_rn (lit M 2) (maj i j)).val * (g j).val)
  sg : ∀ i, ∀ m ∈ minTail M (maj i) g, Kept (m.val * (seg i).val) ∧
    Kept ((M.mul_rn m (seg i)).val * (M.mul_rn m (seg i)).val)
  up : ∀ mt : Fin 9 → Float64Val, (∀ i, mt i ∈ minTail M (maj i) g) → ∀ r ∈ rss M fun i => M.mul_rn (mt i) (seg i),
    Kept (r.val * (ru1 M).val)

/-- The tail bounds what the degree misses of nine functions. -/
private lemma tailU_cut {n : ℕ} (n0 : 4 ≤ n) (n1 : n ≤ 64) {maj : Fin 9 → Fin 7 → Float64Val}
    {seg : Fin 9 → Float64Val} {g : Fin 7 → Float64Val} (hg : ∀ j, g j ∈ geo M n j) (k : TailU M maj seg g)
    {mt : Fin 9 → Float64Val} (hmt : ∀ i, mt i ∈ minTail M (maj i) g) {r : Float64Val}
    (hr : r ∈ rss M fun i => M.mul_rn (mt i) (seg i)) (f : (M.mul_rn r (ru1 M)).IsFin) {F : Fin 9 → ℝ → ℂ}
    (ext : ∀ i j, (maj i j).IsFin → (seg i).IsFin →
      Extends (F i) (lit M (ellipses j)).val |(maj i j).val * (seg i).val|) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (M.mul_rn r (ru1 M)).val ∧
      Real.sqrt (∑ i, ‖F i x - ChebyshevCut.chebCut n (F i) x‖ ^ 2) ≤ (M.mul_rn r (ru1 M)).val := by
  have u0 := u_pos
  have u1 := u_le16
  obtain ⟨rf, -⟩ := mul_rn_isFin_args M f
  obtain ⟨xf, r0, low⟩ := rss_lower M hr rf (fun i => (k.sg i (mt i) (hmt i)).2)
  have one : ∀ i, ‖F i x - ChebyshevCut.chebCut n (F i) x‖
      ≤ (1 + 40 * u) * |(M.mul_rn (mt i) (seg i)).val| := by
    intro i
    obtain ⟨mf, sf⟩ := mul_rn_isFin_args M (xf i)
    have c := minTail_cut M n0 n1 hg (hmt i) mf (f := F i) (κ := |(seg i).val|) (abs_nonneg _)
      (fun j jf => by have := ext i j jf sf; rwa [abs_mul, mul_comm] at this) (k.two i) (k.geo i) hx
    refine c.trans ?_
    have l : (1 - u) * (|(mt i).val| * |(seg i).val|) ≤ |(M.mul_rn (mt i) (seg i)).val| := by
      rw [mul_rn_val M (xf i)]
      have := abs_rn_ge M (k.sg i (mt i) (hmt i)).1
      rwa [abs_mul] at this
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l (show 0 ≤ 1 + 40 * u by linarith))
    rw [mul_comm |(seg i).val|, ← mul_assoc (1 + 40 * u)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    norm_num at u1; nlinarith
  obtain ⟨-, rlo, -⟩ := roundUp_ge M
  have kr : Kept (r.val * (ru1 M).val) := k.up mt hmt r hr
  obtain ⟨p0, p⟩ := mul_low M f r0 (by linarith) kr
  refine ⟨p0, (sqrt_sum_le (fun i => norm_nonneg _) one).trans ?_⟩
  have k0 : (0 : ℝ) ≤ 1 + 40 * u := by linarith
  have e : (∑ i : Fin 9, ((1 + 40 * u) * |(M.mul_rn (mt i) (seg i)).val|) ^ 2)
      = (1 + 40 * u) ^ 2 * ∑ i : Fin 9, (M.mul_rn (mt i) (seg i)).val ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq_abs]
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k0]
  have h3 := pow_small _ (by norm_num) (Real.sqrt_nonneg _) low
  have h4 := mul_le_mul_of_nonneg_left rlo r0
  refine (mul_le_mul_of_nonneg_left h3 k0).trans (le_trans ?_ ((mul_le_mul_of_nonneg_left h4 one_sub_u_nonneg).trans p))
  have e2 : (1 - u) * (r.val * (1 + 9000 * u)) = ((1 - u) * (1 + 9000 * u)) * r.val := by ring
  rw [e2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ r0
  norm_num at u1; nlinarith

/-- (4.1) for the values times the stored `s³ / (L₀² t)` (step 11, by hand). `z i p r` are the stored products,
`rnd` is `rnd_u`. -/
def Step4U {m n : ℕ} (b : Fin 24 → ℝ → ℝ → ℂ) (z : Fin 9 → Fin m → Fin n → ComplexF) (rnd : Float64Val)
    (ξ : Fin m → ℝ) (η : Fin n → ℝ) : Prop :=
  rnd.IsFin → ∀ p r, Real.sqrt (∑ i, ‖(z i p r).val - b (comp 3 i) (ξ p) (η r)‖ ^ 2)
    + 9000 * u * Real.sqrt (∑ i, ‖(z i p r).val‖ ^ 2) ≤ 95 / 100 * rnd.val

/-- What the proof takes of one run of `unscaledLabel`: the two hypotheses by hand, and the range monitor. Each
number is the one that the run forms. -/
structure UnscRun (zt zx : Float64Val) {m n : ℕ} (nt nx : ℕ) (tn : Fin m → Float64Val) (L : Label m n)
    (A : Fin 9 → Amp m n) (un : Fin 24 → Maj) (b : Fin 24 → ℝ → ℝ → ℂ) (ξ : Fin m → ℝ) (η : Fin n → ℝ) : Prop where
  geoT : ∀ j, L.gT j ∈ geo M nt j
  geoX : ∀ j, L.gX j ∈ geo M nx j
  step1t : Step1 M b (fun c => (un c).t) (fun c => (un c).fqSeg)
  step1x : Step1 M (fun c η ξ => b c ξ η) (fun c => (un c).x) (fun c => (un c).ftSeg)
  step4 : ∀ (unsc : Fin m → Float64Val) (ftu fqm : Fin 9 → Float64Val) (rnd : Float64Val),
    (∀ p, unsc p ∈ unscFactor M D (tn p)) →
    (∀ i, ftu i ∈ Assume.torch.max fun p => M.mul_rn ((A i).ft p) (unsc p)) →
    (∀ i, fqm i ∈ Assume.torch.max (A i).fq) →
    rnd ∈ rss M (fun i => M.mul_rn (M.mul_rn (L.evalErr (comp 3 i)) (ftu i)) (fqm i)) →
    Step4U b (fun i p r => cscale M ((A i).amp p r) (unsc p)) rnd ξ η
  tailT : TailU M (fun i => (un (comp 3 i)).t) (fun i => (un (comp 3 i)).fqSeg) L.gT
  tailX : TailU M (fun i => (un (comp 3 i)).x) (fun i => (un (comp 3 i)).ftSeg) L.gX
  modulus : ∀ i p r, ∀ w ∈ unscFactor M D (tn p), ‖(cscale M ((A i).amp p r) w).val‖ = 0 ∨
    (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖(cscale M ((A i).amp p r) w).val‖
  sq : ∀ i p r, ∀ w ∈ unscFactor M D (tn p), ∀ v ∈ cmod (cscale M ((A i).amp p r) w), Kept (v.val * v.val)
  ez : ∀ x ∈ unscaledParts M D tn L A un, EzKept M zt zx x.1 x.2.1 x.2.2.1 x.2.2.2

variable {P : Proposals nh} {T : Tables} {C : Coefs nh nct ncx} {zt zx : Float64Val}
  {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
  {hn : Fin (nodeCount P.nx) → Float64Val} {L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)}
  {a : Fin nh → Fin 24 → ℝ → ℝ → ℂ}

/-- **One label.** -/
theorem unscaled_label (H : Run M D P T C zt zx czT czX hn L a) {h : Fin nh}
    {A : Fin 9 → Amp (nodeCount P.nt) (nodeCount P.nx)} {un : Fin 24 → Maj} {b : Fin 24 → ℝ → ℝ → ℂ}
    (R : UnscRun M D zt zx P.nt P.nx (tNodes M D czT) (L h) A un b (yT M D czT) (yH D hn)) {v : Float64Val}
    (hv : v ∈ unscaledLabel M D zt zx (tNodes M D czT) (L h) A un) :
    NonNegOrInf v ∧ (v.IsFin → ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
      (1 + 7000 * u) * Real.sqrt (∑ i, ‖b (comp 3 i) ξ η‖ ^ 2) ≤ v.val) := by
  have u0 := u_pos
  have u1 := u_le16
  unfold unscaledLabel at hv
  simp only [Prog.mem_bind, Prog.mem_pure] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  have ezk := R.ez x hx
  unfold unscaledParts at hx
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at hx
  obtain ⟨mt, hmt, rt, hrt, gt, egt, mx, hmx, rx, hrx, gx, egx, unsc, hunsc, md, hmd, nodeR, hnR, nodeU, hnU,
    ftu, hftu, fqm, hfqm, rndU, hrndU, rfl⟩ := hx
  dsimp only at ezk ⊢
  have ru : NonNegOrInf (ru1 M) :=
    nonNegOrInf_of_fin (roundUp_ge M).1 (le_trans (by positivity) (roundUp_ge M).2.1)
  have ngt : NonNegOrInf gt := by rw [egt]; exact nonNegOrInf_mul_rn M (nn_rss M hrt) ru
  have ngx : NonNegOrInf gx := by rw [egx]; exact nonNegOrInf_mul_rn M (nn_rss M hrx) ru
  have nU : NonNegOrInf nodeU := by
    obtain ⟨⟨k, hk⟩, -⟩ := hnU
    rw [hk]; exact nn_rss M (hnR k)
  have nrnd := nn_rss M hrndU
  have z1 : NonNegOrInf zt := nonNegOrInf_of_fin H.testT.1 (zero_le_one.trans H.testT.2)
  have z2 : NonNegOrInf zx := nonNegOrInf_of_fin H.testX.1 (zero_le_one.trans H.testX.2)
  refine ⟨?_, fun fin ξ hξ η hη => ?_⟩
  · unfold ez
    exact nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M z1 (nonNegOrInf_add_rn M
      (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M z2 (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M nU nrnd) ngx)) ngx)
      ngt)) ngt) ru
  obtain ⟨vf, rndf, gtf, gxf⟩ := ez_args M fin
  have v0 := nU.2 vf
  have rnd0 := nrnd.2 rndf
  have s4 := R.step4 unsc ftu fqm rndU hunsc hftu hfqm hrndU rndf
  -- the nodes
  have node : ∀ p r, Real.sqrt (∑ i, ‖(cscale M ((A i).amp p r) (unsc p)).val‖ ^ 2) ≤ (1 + 920 * u) * nodeU.val := by
    intro p r
    set k := finProdFinEquiv (p, r) with hk
    have ek : finProdFinEquiv.symm k = (p, r) := by rw [hk, Equiv.symm_apply_apply]
    obtain ⟨kf, kv⟩ := max_spec hnU vf (fun k => (nn_rss M (hnR k)).1) k
    have mdk : ∀ i, md i k ∈ cmod (cscale M ((A i).amp p r) (unsc p)) := by
      intro i
      have := hmd i k
      rwa [ek] at this
    obtain ⟨mf, -, low⟩ := rss_lower M (hnR k) kf (fun i => R.sq i p r (unsc p) (hunsc p) _ (mdk i))
    have s := pow_small _ (by norm_num) (Real.sqrt_nonneg _) low
    have each : ∀ i, ‖(cscale M ((A i).amp p r) (unsc p)).val‖ ≤ (1 + 905 * u) * (md i k).val := by
      intro i
      have h := (abs_le.1 ((mdk i (mf i)).2.2 (R.modulus i p r _ (hunsc p)))).1
      have h1 : (1 - 900 * u) * ‖(cscale M ((A i).amp p r) (unsc p)).val‖ ≤ (md i k).val := by linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 905 * u by linarith))
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      norm_num at u1; nlinarith
    refine (sqrt_sum_le (fun i => norm_nonneg _) each).trans ?_
    have k0 : (0 : ℝ) ≤ 1 + 905 * u := by linarith
    have e : (∑ i : Fin 9, ((1 + 905 * u) * (md i k).val) ^ 2) = (1 + 905 * u) ^ 2 * ∑ i : Fin 9, (md i k).val ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k0]
    refine (mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_left kv (by linarith))) k0).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ v0
    norm_num at u1; nlinarith
  rw [egt] at gtf
  rw [egx] at gxf
  have cutT := fun x (hx : x ∈ Set.Icc (-1 : ℝ) 1) y (hy : y ∈ Set.Icc (-1 : ℝ) 1) =>
    tailU_cut M H.nt0 H.nt1 R.geoT R.tailT hmt hrt gtf (F := fun i t => b (comp 3 i) t y)
      (fun i j f s => R.step1t (comp 3 i) j f s y hy) hx
  have cutX := fun x (hx : x ∈ Set.Icc (-1 : ℝ) 1) y (hy : y ∈ Set.Icc (-1 : ℝ) 1) =>
    tailU_cut M H.nx0 H.nx1 R.geoX R.tailX hmx hrx gxf (F := fun i t => b (comp 3 i) x t)
      (fun i j f s => R.step1x (comp 3 i) j f s x hx) hy
  rw [← egt] at cutT
  rw [← egx] at cutX
  have g10 := (cutT 0 (by norm_num) 0 (by norm_num)).1
  have g20 := (cutX 0 (by norm_num) 0 (by norm_num)).1
  have K0 : (1 : ℝ) ≤ 1 + 1300 * u := by linarith
  have main := ez_sup M D H (G := fun x y => vec 3 (fun c => b c x y)) fin v0 rnd0 g10 g20 ezk
    ⟨⟨fun x y => WithLp.toLp 2 fun i => ChebyshevCut.chebCut P.nt (fun t => b (comp 3 i) t y) x,
        fun y _ => isPoly_vec _ fun i => chebCut_poly _ _, fun x hx y hy => ?_⟩,
      ⟨fun x y => WithLp.toLp 2 fun i => ChebyshevCut.chebCut P.nx (fun t => b (comp 3 i) x t) y,
        fun x _ => isPoly_vec _ fun i => chebCut_poly _ _, fun x hx y hy => ?_⟩⟩
    (fun p r => ?_) ξ hξ η hη
  · rwa [norm_vec] at main
  · rw [EuclideanSpace.norm_eq]
    exact (cutT x hx y hy).2.trans (le_mul_of_one_le_left g10 K0)
  · rw [EuclideanSpace.norm_eq]
    exact (cutX x hx y hy).2.trans (le_mul_of_one_le_left g20 K0)
  · have h1 := s4 p r
    have h2 := node p r
    set Z := Real.sqrt (∑ i, ‖(cscale M ((A i).amp p r) (unsc p)).val‖ ^ 2) with hZ
    have tri : ‖vec 3 (fun c => b c (yT M D czT p) (yH D hn r))‖ ≤ Z
        + Real.sqrt (∑ i, ‖(cscale M ((A i).amp p r) (unsc p)).val - b (comp 3 i) (yT M D czT p) (yH D hn r)‖ ^ 2) := by
      set z : EuclideanSpace ℂ (Fin (partSize 3)) := WithLp.toLp 2 fun i : Fin 9 => (cscale M ((A i).amp p r) (unsc p)).val
      have t := norm_le_norm_add_norm_sub z (vec 3 (fun c => b c (yT M D czT p) (yH D hn r)))
      rw [EuclideanSpace.norm_eq z, EuclideanSpace.norm_eq (z - _)] at t
      exact t
    have Z0 : 0 ≤ Z := Real.sqrt_nonneg _
    have uZ : 0 ≤ u * Z := mul_nonneg u0.le Z0
    have w1 := mul_le_mul_of_nonneg_right (show 1 + 920 * u ≤ 1 + 1300 * u by linarith) v0
    have w2 := mul_le_mul_of_nonneg_right K0 rnd0
    linarith

/-- **`gradomega_unscaled`**: for `t0 = 0` the sum over the labels. -/
theorem unscaled_sum (H : Run M D P T C zt zx czT czX hn L a) (many : nh ≤ 1200) (t0f : D.t0.IsFin)
    {A : Fin nh → Fin 9 → Amp (nodeCount P.nt) (nodeCount P.nx)} {un : Fin nh → Fin 24 → Maj}
    {b : Fin nh → Fin 24 → ℝ → ℝ → ℂ} {per : Fin nh → Float64Val} {g : Float64Val}
    (R : D.t0.val = 0 → ∀ h, UnscRun M D zt zx P.nt P.nx (tNodes M D czT) (L h) (A h) (un h) (b h) (yT M D czT) (yH D hn))
    (hper : ∀ h, per h ∈ unscaledLabel M D zt zx (tNodes M D czT) (L h) (A h) (un h)) (hg : g ∈ unscaled M D per)
    (gf : g.IsFin) : UnscaledClaim D b g := by
  intro t00 ξ hξ η hη
  have u0 := u_pos
  have u1 := u_le16
  unfold unscaled at hg
  rw [if_pos ⟨t0f, t00⟩] at hg
  have each := fun h => unscaled_label M D H (R t00 h) (hper h)
  obtain ⟨pf, -, low⟩ := weighted_low M D many Finset.univ (fun h _ => (each h).1) hg gf
  refine le_trans ?_ low
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  have e := (each h).2 (pf h (Finset.mem_univ h)) ξ hξ η hη
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg D h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (show 0 ≤ 1 - 1201 * u by norm_num at u1 ⊢; linarith))
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (Real.sqrt_nonneg _) ?_
  norm_num at u1; nlinarith

end bounds.second_model_suprema.SubCell

#print axioms bounds.second_model_suprema.SubCell.unscaled_sum
