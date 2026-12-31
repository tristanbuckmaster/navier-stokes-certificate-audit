import Audit.bounds.SubCellSpeedRound

/-!
# `_sub_cell_suprema`, output (I): `V_plus` and `V_minus` (step 10)

`motion` is `t (1-t)² F_W + L₀ t (½ sin θ, σ a' sin θ, ½ cos θ)` as one field. `motion_cut` gives what the degrees miss
of it, `speed_first` and `speed_second` are the two bounds for the sampled labels, and `speed_run` joins them with the
labels that are not sampled and with the other way (line 701). `a'` may differ from the stored `a` by `100 u a`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-! ## The motion -/

/-- A vector of three numbers, as the part `W`. -/
noncomputable def v3 (x y z : ℝ) : EuclideanSpace ℝ (Fin (partSize 0)) := WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ)

/-- `(½ sin θ, σ a' sin θ, ½ cos θ)`. -/
noncomputable def frameC (σ a' θ : ℝ) : EuclideanSpace ℝ (Fin (partSize 0)) :=
  v3 (Real.sin θ / 2) (σ * a' * Real.sin θ) (Real.cos θ / 2)

noncomputable def motion (S : Finset (Fin nh)) (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (σ a' ξ η α1 α2 : ℝ) :
    EuclideanSpace ℝ (Fin (partSize 0)) :=
  gOf D ξ • field D S 0 (fun h c => a h c ξ η) α1 α2 + (D.L0.val * tOf D ξ) • frameC σ a' (hOf D η)

lemma v3_sub (x y z x' y' z' : ℝ) : v3 x y z - v3 x' y' z' = v3 (x - x') (y - y') (z - z') := by
  ext i
  change Fin 3 at i
  fin_cases i <;> rfl

lemma sqrt_three (x y z : ℝ) : ‖v3 x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  unfold v3
  rw [EuclideanSpace.norm_eq]
  congr 1
  change ∑ i : Fin 3, ‖(![x, y, z] : Fin 3 → ℝ) i‖ ^ 2 = _
  simp [Fin.sum_univ_three]

lemma frameC_norm {σ a' θ : ℝ} (hσ : σ ^ 2 = 1) : ‖frameC σ a' θ‖
    = Real.sqrt ((Real.sin θ / 2) ^ 2 + (a' * Real.sin θ) ^ 2 + (Real.cos θ / 2) ^ 2) := by
  unfold frameC
  rw [sqrt_three]
  congr 3
  rw [mul_assoc, mul_pow, hσ, one_mul]

/-- What the reserve moves. -/
lemma frameC_move {σ a a' θ : ℝ} (hσ : σ ^ 2 = 1) (a0 : 0 ≤ a) (a7 : a ≤ 7) (ha : |a' - a| ≤ 100 * u * a) :
    ‖frameC σ a' θ - frameC σ a θ‖ ≤ 700 * u := by
  have e : frameC σ a' θ - frameC σ a θ
      = v3 0 (σ * (a' - a) * Real.sin θ) 0 := by
    unfold frameC
    rw [v3_sub, sub_self, sub_self]
    congr 1; ring
  rw [e, sqrt_three]
  have u0 := u_pos
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : (σ * (a' - a) * Real.sin θ) ^ 2 = |a' - a| ^ 2 * Real.sin θ ^ 2 := by
    rw [mul_pow, mul_pow, hσ, one_mul, sq_abs]
  have h2 : |a' - a| ≤ 700 * u := ha.trans (by nlinarith)
  have h3 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h2 2) (Real.sin_sq_le_one θ) (sq_nonneg _) (sq_nonneg _)
  rw [h1]; linarith

lemma gOf_nonneg (ok : SubCellOk M D) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ gOf D ξ :=
  mul_nonneg (tOf_unit M D ok hξ).1 (sq_nonneg _)

lemma field_scale (S : Finset (Fin nh)) (p : Fin 4) (c : ℝ) (A : Fin nh → Fin 24 → ℂ) (α1 α2 : ℝ) :
    field D S p (fun h k => (c : ℂ) * A h k) α1 α2 = c • field D S p A α1 α2 := by
  ext i
  simp only [field, PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_assoc, Complex.re_ofReal_mul]; ring

/-! ## What the degrees miss of the frame -/

section Poly

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma isPoly_lin {n : ℕ} (n1 : 1 ≤ n) (c d : E) : IsPoly n fun x : ℝ => c + x • d := by
  refine ⟨fun k => if k = 0 then c else if k = 1 then d else 0, fun x => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp [add_comm]

end Poly

lemma isPoly_three {n : ℕ} {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, IsPoly n (f i)) :
    IsPoly n fun x => (WithLp.toLp 2 (fun i : Fin 3 => f i x) : EuclideanSpace ℝ (Fin (partSize 0))) := by
  choose c hc using hf
  refine ⟨fun k => WithLp.toLp 2 (fun i : Fin 3 => c i k), fun x => ?_⟩
  ext i
  change Fin 3 at i
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
  exact (hc i x).trans (Finset.sum_apply i (Finset.range (n + 1)) fun k => x ^ k • fun j : Fin 3 => c j k).symm

variable {T : Tables}

/-- **In `θ`**: `tail_y2` bounds what the degree misses of the frame. -/
lemma frame_cut (H : TabOk M D T) (ok : SubCellOk M D) (L1 : 10 ≤ D.L0.val) (a0 : 0 ≤ D.a.val) {n : ℕ}
    (n0 : 4 ≤ n) (n1 : n ≤ 64) {g : Fin 7 → Float64Val} (hg : ∀ j, g j ∈ geo M n j) {r : Float64Val}
    (hr : r ∈ tailY2 M D T g) (rf : r.IsFin) {σ a' : ℝ} (hσ : σ ^ 2 = 1) (ha : |a' - D.a.val| ≤ 100 * u * D.a.val) :
    0 ≤ r.val ∧ ∃ P2 : ℝ → ℝ → EuclideanSpace ℝ (Fin (partSize 0)), (∀ ξ ∈ Set.Icc (-1 : ℝ) 1, IsPoly n fun η => P2 ξ η) ∧
      ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
        ‖(D.L0.val * tOf D ξ) • frameC σ a' (hOf D η) - P2 ξ η‖ ≤ r.val := by
  have u0 := u_pos
  have u1 := u_le16
  obtain ⟨j, q, q0, hq, low⟩ := tailY2_low M D H ok L1 a0 n0 n1 hg hr rf
  set C := cutG (lit M (ellipses j)).val n with hC
  have C0 : 0 ≤ C := by
    have h1 := rho_one M j
    rw [hC]; unfold cutG
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
  have tb0 : 0 ≤ D.tb.val := by
    have h1 := ok.wideT
    have h2 := ok.ta0
    norm_num at h1; linarith
  have L0 : 0 ≤ D.L0.val := by linarith
  set B := D.L0.val * D.tb.val with hB
  have B0 : 0 ≤ B := mul_nonneg L0 tb0
  set R := Real.sqrt (1 / 2 + D.a.val ^ 2) with hR
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have X0 : 0 ≤ 2 * (B * R * q) * C := by positivity
  refine ⟨le_trans (by positivity) low, ?_⟩
  set mid : ℝ := (D.ha.val + D.hb.val) / 2
  set hf : ℝ := (D.hb.val - D.ha.val) / 2
  set F : Fin 3 → ℝ → ℝ → ℂ := ![fun κ x => ((κ * (1 / 2) : ℝ) : ℂ) * Complex.sin ((mid : ℂ) + (hf : ℂ) * x),
    fun κ x => ((κ * (σ * a') : ℝ) : ℂ) * Complex.sin ((mid : ℂ) + (hf : ℂ) * x),
    fun κ x => ((κ * (1 / 2) : ℝ) : ℂ) * Complex.cos ((mid : ℂ) + (hf : ℂ) * x)] with hF
  set cc : Fin 3 → ℝ := ![1 / 2, (1 + 100 * u) * D.a.val, 1 / 2] with hcc
  have sa : |σ * a'| ≤ (1 + 100 * u) * D.a.val := by
    have s1 : |σ| = 1 := 
      (sq_eq_sq₀ (abs_nonneg σ) zero_le_one).1 (by rw [sq_abs, hσ, one_pow])
    rw [abs_mul, s1, one_mul]
    have h := abs_sub_abs_le_abs_sub a' D.a.val
    rw [abs_of_nonneg a0] at h
    linarith
  -- each component
  have comp : ∀ i : Fin 3, ∀ κ : ℝ, |κ| ≤ B → ∀ η ∈ Set.Icc (-1 : ℝ) 1,
      ‖F i κ η - ChebyshevCut.chebCut n (F i κ) η‖ ≤ 2 * (B * cc i * q) * C := by
    intro i κ hκ η hη
    have ext : Extends (F i κ) (lit M (ellipses j)).val (B * cc i * q) := by
      fin_cases i
      · refine Extends.of_entire (m := fun z => ((κ * (1 / 2) : ℝ) : ℂ) * Complex.sin ((mid : ℂ) + (hf : ℂ) * z))
          (by fun_prop) fun z hz => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hκ (by norm_num)) (hq z hz).1 (norm_nonneg _)
          (mul_nonneg B0 (by simp [hcc]))
      · refine Extends.of_entire (m := fun z => ((κ * (σ * a') : ℝ) : ℂ) * Complex.sin ((mid : ℂ) + (hf : ℂ) * z))
          (by fun_prop) fun z hz => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul hκ sa (abs_nonneg _) B0) (hq z hz).1 (norm_nonneg _)
          (mul_nonneg B0 ((abs_nonneg _).trans sa))
      · refine Extends.of_entire (m := fun z => ((κ * (1 / 2) : ℝ) : ℂ) * Complex.cos ((mid : ℂ) + (hf : ℂ) * z))
          (by fun_prop) fun z hz => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hκ (by norm_num)) (hq z hz).2 (norm_nonneg _)
          (mul_nonneg B0 (by simp [hcc]))
    exact ext.cut (rho_one M j) n hη
  refine ⟨fun ξ η => WithLp.toLp 2 fun i : Fin 3 =>
      (ChebyshevCut.chebCut n (F i (D.L0.val * tOf D ξ)) η).re, fun ξ _ => ?_, fun ξ hξ η hη => ?_⟩
  · exact isPoly_three (f := fun i η => (ChebyshevCut.chebCut n (F i (D.L0.val * tOf D ξ)) η).re)
      fun i => (chebCut_poly n _).map Complex.reCLM
  · set κ := D.L0.val * tOf D ξ with hκ
    have κB : |κ| ≤ B := by
      obtain ⟨t0, -⟩ := tOf_unit M D ok hξ
      rw [hκ, abs_of_nonneg (mul_nonneg L0 t0)]
      exact mul_le_mul_of_nonneg_left (tOf_mem M D ok hξ).2 L0
    have re : ∀ i : Fin 3, κ * (![Real.sin (hOf D η) / 2, σ * a' * Real.sin (hOf D η), Real.cos (hOf D η) / 2] : Fin 3 → ℝ) i
        = (F i κ η).re := by
      have ang : (mid : ℂ) + (hf : ℂ) * (η : ℂ) = ((hOf D η : ℝ) : ℂ) := by
        unfold hOf; rw [Complex.ofReal_add, Complex.ofReal_mul]
      intro i
      fin_cases i
      · change κ * (Real.sin (hOf D η) / 2) = (((κ * (1 / 2) : ℝ) : ℂ) * Complex.sin ((mid : ℂ) + (hf : ℂ) * η)).re
        rw [ang, ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
      · change κ * (σ * a' * Real.sin (hOf D η)) = (((κ * (σ * a') : ℝ) : ℂ) * Complex.sin ((mid : ℂ) + (hf : ℂ) * η)).re
        rw [ang, ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
      · change κ * (Real.cos (hOf D η) / 2) = (((κ * (1 / 2) : ℝ) : ℂ) * Complex.cos ((mid : ℂ) + (hf : ℂ) * η)).re
        rw [ang, ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i : Fin 3, ‖κ * (![Real.sin (hOf D η) / 2, σ * a' * Real.sin (hOf D η),
      Real.cos (hOf D η) / 2] : Fin 3 → ℝ) i - (ChebyshevCut.chebCut n (F i κ) η).re‖ ^ 2) ≤ _
    refine le_trans (sqrt_sum_le (y := fun i => 2 * (B * cc i * q) * C) (fun i => norm_nonneg _) fun i => ?_) ?_
    · rw [re i, ← Complex.sub_re, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (comp i κ κB η hη)
    · refine le_trans ?_ low
      have K0 : 0 ≤ 2 * (B * q) * C := by positivity
      have e : ∑ i : Fin 3, (2 * (B * cc i * q) * C) ^ 2
          = (2 * (B * q) * C) ^ 2 * (1 / 2 + ((1 + 100 * u) * D.a.val) ^ 2) := by
        rw [Fin.sum_univ_three]
        simp only [hcc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        ring
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq K0]
      have k0 : (0 : ℝ) ≤ 1 + 100 * u := by linarith
      have s : Real.sqrt (1 / 2 + ((1 + 100 * u) * D.a.val) ^ 2) ≤ (1 + 100 * u) * R := by
        rw [hR, ← Real.sqrt_sq k0, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k0]
        refine Real.sqrt_le_sqrt ?_
        have : (1 : ℝ) ≤ (1 + 100 * u) ^ 2 := one_le_pow₀ (by linarith)
        rw [mul_pow, mul_add]; linarith
      refine (mul_le_mul_of_nonneg_left s K0).trans ?_
      have h1 := mul_le_mul_of_nonneg_right (show 1 + 100 * u ≤ 11 / 10 by norm_num at u1 ⊢; linarith) X0
      exact le_trans (le_of_eq (by ring)) h1

/-! ## What the degrees miss of the motion -/

variable {P : Proposals nh} {C : Coefs nh nct ncx} {zt zx : Float64Val}
  {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
  {hn : Fin (nodeCount P.nx) → Float64Val} {L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)}
  {a : Fin nh → Fin 24 → ℝ → ℝ → ℂ} {S : Finset (Fin nh)}

/-- The two cut errors `r1`, `r2` of the speeds (lines 684-692). -/
structure SpeedCut (P : Proposals nh) (T : Tables) (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx))
    (S : Finset (Fin nh)) (w r1 r2 : Float64Val) : Prop where
  tab : TabOk M D T
  ex : ∃ (tw : Fin nh → Float64Val) (s1 s2 y1 y2 : Float64Val) (g1 g2 : Fin 7 → Float64Val),
    (∀ h, tw h ∈ tailW1 M T (L h).maj (L h).gT) ∧ (∀ h, TailKept M T (L h).maj (L h).gT) ∧
    s1 ∈ weighted M D S tw ∧ s2 ∈ weighted M D S (fun h => M.mul_rn ((L h).fXq 0) w) ∧
    (∀ h, Kept (((L h).fXq 0).val * w.val)) ∧
    (∀ j, g1 j ∈ geo M P.nt j) ∧ (∀ j, g2 j ∈ geo M P.nx j) ∧ y1 ∈ tailY1 M D T g1 ∧ y2 ∈ tailY2 M D T g2 ∧
    r1 = M.add_rn s1 y1 ∧ r2 = M.add_rn s2 y2

/-- A sum over the labels is below the `weighted` sum, up to `1300 u`, also after one more number is added. -/
private lemma sum_up (many : nh ≤ 1200) {v : Fin nh → Float64Val} (nn : ∀ h, NonNegOrInf (v h)) {s y : Float64Val}
    (hs : s ∈ weighted M D S v) (f : (M.add_rn s y).IsFin) (y0 : 0 ≤ y.val) {x : Fin nh → ℝ}
    (hx : ∀ h ∈ S, (v h).IsFin → x h ≤ (1 + 60 * u) * (v h).val) :
    0 ≤ (M.add_rn s y).val ∧
      ∑ h ∈ S, (weight D h).val * x h + y.val ≤ (1 + 1300 * u) * (M.add_rn s y).val := by
  have u0 := u_pos
  have u1 := u_le16
  obtain ⟨sf, yf⟩ := add_rn_isFin_args M f
  obtain ⟨vf, s0, low⟩ := weighted_low M D many S (fun h _ => nn h) hs sf
  have r := rn_add_ge M (isFloat64Unbounded_val sf) (isFloat64Unbounded_val yf) (add_nonneg s0 y0)
  rw [← add_rn_val M f] at r
  have r0 := (mul_nonneg one_sub_u_nonneg (add_nonneg s0 y0)).trans r
  refine ⟨r0, ?_⟩
  set Z := ∑ h ∈ S, (weight D h).val * (v h).val
  have S0 : 0 ≤ Z := Finset.sum_nonneg fun h hh => mul_nonneg (weight_nonneg D h) ((nn h).2 (vf h hh))
  have h1 : ∑ h ∈ S, (weight D h).val * x h ≤ (1 + 60 * u) * Z := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    exact (mul_le_mul_of_nonneg_left (hx h hh (vf h hh)) (weight_nonneg D h)).trans (le_of_eq (by ring))
  have k : (1 + 60 * u) ≤ (1 + 1270 * u) * (1 - 1201 * u) := by norm_num at u1; nlinarith
  have h2 : (1 + 60 * u) * Z ≤ (1 + 1270 * u) * s.val := by
    refine (mul_le_mul_of_nonneg_right k S0).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left low (by linarith)
  have h3 : ∑ h ∈ S, (weight D h).val * x h + y.val ≤ (1 + 1270 * u) * (s.val + y.val) := by
    have : y.val ≤ (1 + 1270 * u) * y.val := le_mul_of_one_le_left y0 (by linarith)
    linarith
  refine h3.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r (show 0 ≤ 1 + 1300 * u by linarith))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg s0 y0)
  norm_num at u1; nlinarith

/-- `label_cut` in `θ` alone. -/
private lemma part_cutX (H : Run M D P T C zt zx czT czX hn L a) (h : Fin nh) (fx : ((L h).fXq 0).IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
      Real.sqrt (∑ i, ‖a h (comp 0 i) ξ η - ChebyshevCut.chebCut P.nx (fun t => a h (comp 0 i) ξ t) η‖ ^ 2)
          ≤ (1 + 11 * u) * ((L h).fXq 0).val := by
  intro ξ hξ η hη
  have hL := H.hL h
  unfold label at hL
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at hL
  obtain ⟨maj, -, ee, -, amp, -, gT, hgT, gX, hgX, mT, hmT, mX, hmX, mftv, -, mfqv, -, md, -, nodeR, -,
    nodeH, -, rndH, -, fTq, hfT, fXq, hfX, e⟩ := hL
  have s2 := H.step1x h
  have nl := H.noloss h
  rw [e] at fx s2 nl ⊢
  dsimp only at fx s2 ⊢
  obtain ⟨rxf, -, e2l⟩ := rss_lower M (hfX 0) fx (fun i => nl.sqX (comp 0 i))
  have rx : ∀ i, ‖a h (comp 0 i) ξ η - ChebyshevCut.chebCut P.nx (fun t => a h (comp 0 i) ξ t) η‖ ≤
      |(M.mul_rn (M.mul_rn (mX (comp 0 i)) (ru1 M)) (maj (comp 0 i)).ftSeg).val| := fun i =>
    rest_cut M H.nx0 H.nx1 hgX (hmX (comp 0 i)) rfl (rxf i) (f := fun η ξ => a h (comp 0 i) ξ η)
      (s2 (comp 0 i)) (nl.twoX _) (nl.geoX _) (nl.upX _) (nl.segX _) hξ hη
  refine le_trans (sqrt_sum_le (fun i => norm_nonneg _) rx) ?_
  simp only [sq_abs]
  exact pow_small _ (by simp [partSize]) (Real.sqrt_nonneg _) e2l

/-- **What the degrees miss of the motion.** -/
lemma motion_cut (H : Run M D P T C zt zx czT czX hn L a) (many : nh ≤ 1200) {w r1 r2 : Float64Val}
    (hw : w ∈ w2 M D.ta D.tb) (wf : w.IsFin) (L1 : 10 ≤ D.L0.val) (a0 : 0 ≤ D.a.val)
    (sc : SpeedCut M D P T L S w r1 r2) (f1 : r1.IsFin) (f2 : r2.IsFin) {σ a' : ℝ} (hσ : σ ^ 2 = 1)
    (ha : |a' - D.a.val| ≤ 100 * u * D.a.val) (α1 α2 : ℝ) :
    0 ≤ r1.val ∧ 0 ≤ r2.val ∧ CutBy P.nt P.nx (fun ξ η => motion D S a σ a' ξ η α1 α2)
      ((1 + 1300 * u) * r1.val) ((1 + 1300 * u) * r2.val) := by
  have u0 := u_pos
  have u1 := u_le16
  have ok := H.ok
  obtain ⟨w0, wl⟩ := w2_low M D ok hw wf
  obtain ⟨tw, s1, s2, y1, y2, g1, g2, htw, tk, hs1, hs2, kx, hg1, hg2, hy1, hy2, rfl, rfl⟩ := sc.ex
  have y1f := (add_rn_isFin_args M f1).2
  have y2f := (add_rn_isFin_args M f2).2
  have L0 : 0 ≤ D.L0.val := by linarith
  have y10 := tailY1_nonneg M D sc.tab L0 a0 H.nt0 H.nt1 hg1 hy1 y1f
  obtain ⟨y20, P2, p2, e2⟩ := frame_cut M D sc.tab ok L1 a0 H.nx0 H.nx1 hg2 hy2 y2f hσ ha
  have ntw : ∀ h, NonNegOrInf (tw h) := by
    intro h
    have := htw h
    unfold tailW1 at this
    simp only [Prog.mem_bind] at this
    obtain ⟨m, -, hr⟩ := this
    exact nn_rss M hr
  have hgT : ∀ h j, (L h).gT j ∈ geo M P.nt j := by
    intro h
    have hL := H.hL h
    unfold label at hL
    simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at hL
    obtain ⟨maj, -, ee, -, amp, -, gT, hgT, gX, hgX, mT, hmT, mX, hmX, mftv, -, mfqv, -, md, -, nodeR, -,
      nodeH, -, rndH, -, fTq, hfT, fXq, hfX, e⟩ := hL
    rw [e]; exact hgT
  obtain ⟨r10, sum1⟩ := sum_up M D (x := fun h => (1 + 60 * u) * (tw h).val) many ntw hs1 f1 y10
    fun h _ _ => le_rfl
  have nfx : ∀ h, NonNegOrInf ((L h).fXq 0) := fun h => (nn_label M D H h 0).2.1
  have fxf : ∀ h, (M.mul_rn ((L h).fXq 0) w).IsFin → ((L h).fXq 0).IsFin := fun h f => (mul_rn_isFin_args M f).1
  obtain ⟨r20, sum2⟩ := sum_up M D (x := fun h => (1 + 11 * u) * (((L h).fXq 0).val * w.val)) many
    (fun h => nonNegOrInf_mul_rn M (nfx h) (nonNegOrInf_of_fin wf w0)) hs2 f2 y20 (fun h _ f => by
      have X0 := mul_nonneg ((nfx h).2 (fxf h f)) w0
      have r := rn_ge_kept M (kx h) X0
      rw [← mul_rn_val M f] at r
      refine le_trans ?_ (mul_le_mul_of_nonneg_left r (show 0 ≤ 1 + 60 * u by linarith))
      rw [← mul_assoc (1 + 60 * u)]
      refine mul_le_mul_of_nonneg_right ?_ X0
      norm_num at u1; nlinarith)
  have twf : ∀ h ∈ S, (tw h).IsFin :=
    (weighted_low M D many S (fun h _ => ntw h) hs1 (add_rn_isFin_args M f1).1).1
  have fxqf : ∀ h ∈ S, ((L h).fXq 0).IsFin := fun h hh => fxf h
    ((weighted_low M D many S (fun h _ => nonNegOrInf_mul_rn M (nfx h) (nonNegOrInf_of_fin wf w0)) hs2
      (add_rn_isFin_args M f2).1).1 h hh)
  refine ⟨r10, r20, ⟨fun ξ η => field D S 0 (fun h c => ChebyshevCut.chebCut P.nt (fun t => (gOf D t : ℂ) * a h c t η) ξ)
      α1 α2 + (D.L0.val * tOf D ξ) • frameC σ a' (hOf D η), fun η _ => ?_, fun ξ hξ η hη => ?_⟩,
    ⟨fun ξ η => field D S 0 (fun h c => (gOf D ξ : ℂ) * ChebyshevCut.chebCut P.nx (fun t => a h c ξ t) η) α1 α2 + P2 ξ η,
      fun ξ hξ => ?_, fun ξ hξ η hη => ?_⟩⟩
  · refine (field_poly D S 0 (fun h c x => ChebyshevCut.chebCut P.nt (fun t => (gOf D t : ℂ) * a h c t η) x)
      (fun _ _ => chebCut_poly _ _) α1 α2).add ?_
    have h := isPoly_lin (n := P.nt) (by have := H.nt0; omega)
      ((D.L0.val * ((D.ta.val + D.tb.val) / 2)) • frameC σ a' (hOf D η))
      ((D.L0.val * ((D.tb.val - D.ta.val) / 2)) • frameC σ a' (hOf D η))
    refine (congrArg (IsPoly P.nt) (funext fun x => ?_)).mp h
    rw [smul_smul, ← add_smul]
    congr 1
    unfold tOf; ring
  · unfold motion
    rw [add_sub_add_right_eq_sub, ← field_scale, field_sub]
    refine (field_norm D S 0 _ α1 α2).trans (le_trans ?_ sum1)
    refine le_trans (Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left ?_ (weight_nonneg D h))
      (le_add_of_nonneg_right y10)
    exact tailW1_cut M D sc.tab H.nt0 H.nt1 (hgT h) (H.step1t h) (tk h) (htw h) (twf h hh) hξ hη
  · refine (field_poly D S 0 (fun h c x => (gOf D ξ : ℂ) * ChebyshevCut.chebCut P.nx (fun t => a h c ξ t) x)
      (fun h c => ?_) α1 α2).add (p2 ξ hξ)
    have := (chebCut_poly P.nx (fun t => a h c ξ t)).map
      ((ContinuousLinearMap.mul ℝ ℂ) (gOf D ξ : ℂ))
    exact this
  · unfold motion
    rw [add_sub_add_comm, ← field_scale, field_sub]
    refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ (e2 ξ hξ η hη)) sum2)
    refine (field_norm D S 0 _ α1 α2).trans (Finset.sum_le_sum fun h hh =>
      mul_le_mul_of_nonneg_left ?_ (weight_nonneg D h))
    have g0 := gOf_nonneg M D ok hξ
    have gw : gOf D ξ ≤ w.val := by
      have := wl _ (tOf_mem M D ok hξ)
      change (1 + 8000 * u) * gOf D ξ ≤ w.val at this
      exact (le_mul_of_one_le_left g0 (by linarith)).trans this
    -- both cut errors are finite here, only that in `θ` is needed
    have c := part_cutX M D H h (fxqf h hh) ξ hξ η hη
    have e : ∑ i, ‖(gOf D ξ : ℂ) * a h (comp 0 i) ξ η
        - (gOf D ξ : ℂ) * ChebyshevCut.chebCut P.nx (fun t => a h (comp 0 i) ξ t) η‖ ^ 2
        = gOf D ξ ^ 2 * ∑ i, ‖a h (comp 0 i) ξ η - ChebyshevCut.chebCut P.nx (fun t => a h (comp 0 i) ξ t) η‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg g0]
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq g0]
    refine (mul_le_mul gw c (Real.sqrt_nonneg _) w0).trans (le_of_eq (by ring))

end bounds.second_model_suprema.SubCell

#print axioms bounds.second_model_suprema.SubCell.motion_cut
