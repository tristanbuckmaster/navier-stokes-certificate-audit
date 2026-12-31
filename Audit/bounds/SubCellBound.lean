import Audit.bounds.SubCellEz

/-!
# `_sub_cell_suprema`, output (II): the bound of each single label

Page: `second_model_suprema.md`, section `_sub_cell_suprema`, conclusion (II), steps 2, 3, 5.

**Proved here from the definition** (`label_bound`): where `bound_h[p]` of a label is finite, it is not below the
root of the sum of the squares of the exact amplitudes of the part `p` on the whole sub-cell. This includes step 2
(what a degree misses, from the majorants), step 3 (nodes), the rounding of `abs`, `rss`, `max`, `geo`, `cheb_tail`,
`ez_t`, `ez_x`, `ehlich_zeller`, and (5.1), (5.2).

The hypotheses `Step1`, `Step4`, `NoLoss` are named in `SubCellCut`. The tests `zt.val ≥ 1`, `zx.val ≥ 1` are the
program's `require` at `:456`, `kappa < 1e-6` the one at `:415`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-! ## The sampling of one sub-cell (steps 3 and 5) -/

/-- The nodes sample polynomials of the proposed degrees with constants that `ez_t`, `ez_x` cover. -/
lemma sampling (ok : SubCellOk M D) {nt nx : ℕ} (t0 : 4 ≤ nt) (t1 : nt ≤ 64) (x0 : 4 ≤ nx) (x1 : nx ≤ 64)
    {zt zx : Float64Val} (hzt : zt ∈ ezT M D nt nx) (hzx : zx ∈ ezX M nx)
    (testT : zt.IsFin ∧ 1 ≤ zt.val) (testX : zx.IsFin ∧ 1 ≤ zx.val)
    (testK : (kappa M D nt nx).val ≤ 1000001 / 10 ^ 12)
    {czT : Fin (nodeCount nt) → Float64Val} {czX : Fin (nodeCount nx) → Float64Val}
    (hct : czT ∈ chebyshev_zeros M (nodeCount nt)) (hcx : czX ∈ chebyshev_zeros M (nodeCount nx))
    {hn : Fin (nodeCount nx) → Float64Val} (hhn : hn ∈ hNodes M D czX) :
    ∃ c1 c2 : ℝ, Samples nt (yT M D czT) c1 ∧ Samples nx (yH D hn) c2 ∧ (∀ i, |yT M D czT i| ≤ 1) ∧
      (∀ j, |yH D hn j| ≤ 1) ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ c1 ≤ zt.val ∧ c1 * c2 ≤ zt.val * zx.val := by
  have u0 := u_pos
  have u1 := u_small
  have kpos : (kappa M D nt nx).IsFin → 1 / 10 ^ 300 ≤ (kappa M D nt nx).val := by
    intro kf
    have low := kappa_low M D ok t1 x1 kf t0
    refine le_trans ?_ low
    have a1 : (16 : ℝ) ≤ (nt : ℝ) ^ 2 * max 1 (1 / ((D.tb.val - D.ta.val) / 2)) := by
      have : (4 : ℝ) ≤ nt := by exact_mod_cast t0
      have s := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) this 2
      have := mul_le_mul s (le_max_left 1 (1 / ((D.tb.val - D.ta.val) / 2))) zero_le_one (sq_nonneg _)
      norm_num at this ⊢; linarith
    have a2 : 0 ≤ (nx : ℝ) ^ 2 * max 1 (2 / ((D.hb.val - D.ha.val) / 2)) :=
      mul_nonneg (sq_nonneg _) (le_trans zero_le_one (le_max_left _ _))
    have um : (1 : ℝ) / 10 ^ 16 ≤ u := by rw [u_eq]; norm_num
    have := mul_le_mul (show 72 * (1 / 10 ^ 16) ≤ 72 * u by linarith) (show (16 : ℝ) ≤
      (nt : ℝ) ^ 2 * max 1 (1 / ((D.tb.val - D.ta.val) / 2)) + (nx : ℝ) ^ 2 *
        max 1 (2 / ((D.hb.val - D.ha.val) / 2)) by linarith) (by norm_num) (by positivity)
    refine le_trans ?_ this
    refine le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 15 ≤ 300))) ?_
    norm_num
  obtain ⟨kf, ztl⟩ := ezT_low M D t1 hzt testT.1 testT.2 kpos testK
  obtain ⟨zxl, cosx⟩ := ezX_low M x1 hzx testX.1 testX.2
  have disp := displacement M D ok t0 t1 x0 x1 kf testK
  set dT := 115 * u * max 1 (1 / ((D.tb.val - D.ta.val) / 2)) with hdT
  set dX := 115 * u * max 1 (2 / ((D.hb.val - D.ha.val) / 2)) with hdX
  have mT1 : nodeCount nt ≤ 513 := by unfold nodeCount; omega
  have mX1 : nodeCount nx ≤ 513 := by unfold nodeCount; omega
  have nt_ := fun i => node_t M D ok mT1 hct i
  have nx_ := fun j => node_h M D ok mX1 hcx hhn j
  have bt : ∀ i, |yT M D czT i| ≤ 1 := fun i => (nt_ i).2 disp.t1
  have bx : ∀ j, |yH D hn j| ≤ 1 := fun j => (nx_ j).2 disp.x1
  have S1 : Samples nt (yT M D czT) (nodeFactor nt dT) := fun q hq v hv =>
    node_sampler (m := nodeCount nt) rfl t0 t1 disp.t0 disp.t1 _ bt (fun i => (nt_ i).1) q hq v hv
  have S2 : Samples nx (yH D hn) (nodeFactor nx dX) := fun q hq v hv =>
    node_sampler (m := nodeCount nx) rfl x0 x1 disp.x0 disp.x1 _ bx (fun j => (nx_ j).1) q hq v hv
  -- the factors
  obtain ⟨-, cost⟩ : True ∧ 0 < Real.cos (Real.pi * (nt : ℝ) / (2 * ((8 * nt + 1 : ℕ) : ℝ))) := by
    refine ⟨trivial, Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩⟩
    · have : 0 ≤ Real.pi * (nt : ℝ) / (2 * ((8 * nt + 1 : ℕ) : ℝ)) := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_iff₀ (by positivity)]
      push_cast
      have : (0 : ℝ) ≤ nt := Nat.cast_nonneg _
      nlinarith [Real.pi_pos]
  have cX : nodeFactor nx dX = cosFactor nx * (1 / (1 - 2 * dX * (nx : ℝ) ^ 2)) := by
    unfold nodeFactor cosFactor nodeCount; rw [one_div_mul_one_div]
  have cT : nodeFactor nt dT = cosFactor nt * (1 / (1 - 2 * dT * (nt : ℝ) ^ 2)) := by
    unfold nodeFactor cosFactor nodeCount; rw [one_div_mul_one_div]
  set κ := (kappa M D nt nx).val with hκ
  have κ0 : 0 ≤ κ := le_trans (by positivity) (kpos kf)
  have cft : 0 < cosFactor nt := by
    unfold cosFactor nodeCount; exact one_div_pos.2 cost
  have cfx : 0 < cosFactor nx := by
    unfold cosFactor; exact one_div_pos.2 cosx
  set qt := 1 / (1 - 2 * dT * (nt : ℝ) ^ 2) with hqt
  set qx := 1 / (1 - 2 * dX * (nx : ℝ) ^ 2) with hqx
  have qt1 : 1 ≤ qt := by
    rw [hqt, le_div_iff₀ disp.posT]
    have := mul_nonneg disp.t0 (sq_nonneg (nt : ℝ))
    linarith
  have qx1 : 1 ≤ qx := by
    rw [hqx, le_div_iff₀ disp.posX]
    have := mul_nonneg disp.x0 (sq_nonneg (nx : ℝ))
    linarith
  have qq : qt * qx ≤ 1 + 4 * κ := by
    rw [hqt, hqx, one_div_mul_one_div]; exact disp.product
  have c1zt : nodeFactor nt dT ≤ zt.val := by
    rw [cT]
    refine le_trans ?_ ztl
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ cft.le
    exact (le_mul_of_one_le_right (le_trans zero_le_one qt1) qx1).trans qq
  have c12 : nodeFactor nt dT * nodeFactor nx dX ≤ zt.val * zx.val := by
    have e : nodeFactor nt dT * nodeFactor nx dX = ((qt * qx) * cosFactor nt) * cosFactor nx := by
      rw [cT, cX]; ring
    rw [e]
    have h1 : (qt * qx) * cosFactor nt ≤ zt.val := (mul_le_mul_of_nonneg_right qq cft.le).trans ztl
    exact mul_le_mul h1 zxl cfx.le (le_trans zero_le_one testT.2)
  have c10 : 0 ≤ nodeFactor nt dT := by
    rw [cT]; exact mul_nonneg cft.le (le_trans zero_le_one qt1)
  have c20 : 0 ≤ nodeFactor nx dX := by
    rw [cX]; exact mul_nonneg cfx.le (le_trans zero_le_one qx1)
  exact ⟨nodeFactor nt dT, nodeFactor nx dX, S1, S2, bt, bx, c10, c20, c1zt, c12⟩

/-- The sum of (5.1) against the expression of `ehlich_zeller`. -/
lemma two_var_le {V E1 E2 K f1 f2 c1 c2 zt zx : ℝ} (V0 : 0 ≤ V) (E10 : 0 ≤ E1) (E20 : 0 ≤ E2)
    (E1l : E1 ≤ K * f1) (E2l : E2 ≤ K * f2) (K1 : 1 ≤ K) (c10 : 0 ≤ c1) (c20 : 0 ≤ c2) (c1zt : c1 ≤ zt)
    (c12 : c1 * c2 ≤ zt * zx) (zt0 : 0 ≤ zt) (zx0 : 0 ≤ zx) (f10 : 0 ≤ f1) (f20 : 0 ≤ f2) :
    (((V + E2) * c2 + E2) + E1) * c1 + E1 ≤ K * (zt * (zx * (V + f2) + f2 + f1) + f1) := by
  have expand : (((V + E2) * c2 + E2) + E1) * c1 + E1
      = V * (c1 * c2) + E2 * (c1 * c2) + E2 * c1 + E1 * c1 + E1 := by ring
  rw [expand]
  have h1 : V * (c1 * c2) ≤ K * (V * (zt * zx)) :=
    (mul_le_mul_of_nonneg_left c12 V0).trans (le_mul_of_one_le_left (mul_nonneg V0 (mul_nonneg zt0 zx0)) K1)
  have Kf2 : 0 ≤ K * f2 := le_trans E20 E2l
  have Kf1 : 0 ≤ K * f1 := le_trans E10 E1l
  have h2 : E2 * (c1 * c2) ≤ K * f2 * (zt * zx) := mul_le_mul E2l c12 (mul_nonneg c10 c20) Kf2
  have h3 : E2 * c1 ≤ K * f2 * zt := mul_le_mul E2l c1zt c10 Kf2
  have h4 : E1 * c1 ≤ K * f1 * zt := mul_le_mul E1l c1zt c10 Kf1
  refine (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) E1l).trans (le_of_eq ?_)
  ring

/-! ## The bound of one label -/

lemma sqrt_sum_le {n : ℕ} {x y : Fin n → ℝ} (x0 : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    Real.sqrt (∑ i, x i ^ 2) ≤ Real.sqrt (∑ i, y i ^ 2) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (x0 i) (h i) 2)

/-- The vector of one part. -/
noncomputable def vec (p : Fin 4) (w : Fin 24 → ℂ) : EuclideanSpace ℂ (Fin (partSize p)) :=
  WithLp.toLp 2 fun i => w (comp p i)

lemma norm_vec (p : Fin 4) (w : Fin 24 → ℂ) : ‖vec p w‖ = Real.sqrt (∑ i, ‖w (comp p i)‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]; rfl

lemma isPoly_vec {n k : ℕ} (f : Fin k → ℝ → ℂ) (h : ∀ i, IsPoly n (f i)) :
    IsPoly n (fun x => (WithLp.toLp 2 fun i => f i x : EuclideanSpace ℂ (Fin k))) := by
  choose c hc using h
  refine ⟨fun m => WithLp.toLp 2 fun i => c i m, fun x => ?_⟩
  ext i
  simp [hc i x]

lemma pow_small (k : ℕ) (k1 : k ≤ 10) {x y : ℝ} (x0 : 0 ≤ x) (h : (1 - u) ^ k * x ≤ y) :
    x ≤ (1 + 11 * u) * y := by
  have u0 := u_pos
  have u1 := u_small
  have p : 1 - 10 * u ≤ (1 - u) ^ k := by
    refine le_trans ?_ (one_sub_u_pow_anti k1)
    have := bernoulli_one_sub_u 10
    push_cast at this; linarith
  have h1 := (mul_le_mul_of_nonneg_right p x0).trans h
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 11 * u by positivity)
  refine le_trans ?_ h2
  have uu : u * u ≤ u / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 6 by norm_num at u1 ⊢; linarith) u0.le
    linarith
  have one : 1 ≤ (1 + 11 * u) * (1 - 10 * u) := by nlinarith
  rw [← mul_assoc]
  exact le_mul_of_one_le_left x0 one

/-- **Output (II).** A finite `bound_h[p]` of a label is not below the size of the part `p` of its exact amplitudes
anywhere on the sub-cell (`ξ`, `η` are the local variables), with a margin of `8000 u` that pays later sums. -/
theorem label_bound (ok : SubCellOk M D) {P : Proposals nh} {T : Tables} {C : Coefs nh nct ncx}
    {zt zx : Float64Val} {h : Fin nh}
    (t0 : 4 ≤ P.nt) (t1 : P.nt ≤ 64) (x0 : 4 ≤ P.nx) (x1 : P.nx ≤ 64)
    (hzt : zt ∈ ezT M D P.nt P.nx) (hzx : zx ∈ ezX M P.nx)
    (testT : zt.IsFin ∧ 1 ≤ zt.val) (testX : zx.IsFin ∧ 1 ≤ zx.val)
    (testK : (kappa M D P.nt P.nx).val ≤ 1000001 / 10 ^ 12)
    {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
    (hct : czT ∈ chebyshev_zeros M (nodeCount P.nt)) (hcx : czX ∈ chebyshev_zeros M (nodeCount P.nx))
    {hn : Fin (nodeCount P.nx) → Float64Val} (hhn : hn ∈ hNodes M D czX)
    {L : Label (nodeCount P.nt) (nodeCount P.nx)}
    (hL : L ∈ label M D P T C zt zx (tNodes M D czT) hn h)
    (a : Fin 24 → ℝ → ℝ → ℂ)
    (step1t : Step1 M a (fun c => (L.maj c).t) (fun c => (L.maj c).fqSeg))
    (step1x : Step1 M (fun c η ξ => a c ξ η) (fun c => (L.maj c).x) (fun c => (L.maj c).ftSeg))
    (step4 : Step4 a L (yT M D czT) (yH D hn))
    (noloss : NoLoss M zt zx L)
    (p : Fin 4) (fin : (L.boundH p).IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
      (1 + 8000 * u) * Real.sqrt (∑ i, ‖a (comp p i) ξ η‖ ^ 2) ≤ (L.boundH p).val := by
  intro ξ hξ η hη
  have u0 := u_pos
  have u1 := u_small
  unfold label at hL
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at hL
  obtain ⟨maj, -, ee, -, amp, -, gT, hgT, gX, hgX, mT, hmT, mX, hmX, mftv, -, mfqv, -, md, hmd, nodeR, hnR,
    nodeH, hnH, rndH, hrH, fTq, hfT, fXq, hfX, rfl⟩ := hL
  dsimp only at step1t step1x step4 fin ⊢
  have nl := noloss
  -- finiteness
  have fin' := fin
  unfold ez at fin'
  obtain ⟨g6, -⟩ := mul_rn_isFin_args M fin'
  obtain ⟨g5, fe1⟩ := add_rn_isFin_args M g6
  obtain ⟨-, g4⟩ := mul_rn_isFin_args M g5
  obtain ⟨g3, -⟩ := add_rn_isFin_args M g4
  obtain ⟨g2, fe2⟩ := add_rn_isFin_args M g3
  obtain ⟨-, g1⟩ := mul_rn_isFin_args M g2
  obtain ⟨g0, -⟩ := add_rn_isFin_args M g1
  obtain ⟨fv, frnd⟩ := add_rn_isFin_args M g0
  have ten : partSize p + 1 ≤ 10 := by fin_cases p <;> simp [partSize]
  -- the three rss
  obtain ⟨rtf, e10, e1l⟩ := rss_lower M (hfT p) fe1 (fun i => nl.sqT (comp p i))
  obtain ⟨rxf, e20, e2l⟩ := rss_lower M (hfX p) fe2 (fun i => nl.sqX (comp p i))
  have s40 := step4 p frnd
  have rnd0 : 0 ≤ (rndH p).val := by
    have h := s40 ⟨0, by unfold nodeCount; omega⟩ ⟨0, by unfold nodeCount; omega⟩
    have : 0 ≤ 9000 * u * Real.sqrt (∑ i, ‖((amp (comp p i)).amp ⟨0, by unfold nodeCount; omega⟩
        ⟨0, by unfold nodeCount; omega⟩).val‖ ^ 2) := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    linarith [Real.sqrt_nonneg (∑ i, ‖((amp (comp p i)).amp ⟨0, by unfold nodeCount; omega⟩
      ⟨0, by unfold nodeCount; omega⟩).val - a (comp p i) (yT M D czT ⟨0, by unfold nodeCount; omega⟩)
        (yH D hn ⟨0, by unfold nodeCount; omega⟩)‖ ^ 2)]
  obtain ⟨c1, c2, S1, S2, bt, bx, c10, c20, c1zt, c12⟩ :=
    sampling M D ok t0 t1 x0 x1 hzt hzx testT testX testK hct hcx hhn
  -- the nodes
  have nodeH_ok : ∀ k : Fin (nodeCount P.nt * nodeCount P.nx),
      (1 - u) ^ 10 * ((1 - 900 * u) * Real.sqrt (∑ i, ‖((amp (comp p i)).amp (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm k).2).val‖ ^ 2)) ≤ (nodeH p).val := by
    intro k
    obtain ⟨-, hall⟩ := hnH p
    have le : (nodeR p k).le (nodeH p) := by
      rcases hall with e | e
      · rw [e] at fv; exact fv.elim
      · exact e k
    have nk := hnR p k
    have nf : (nodeR p k).IsFin := by
      have ne : nodeR p k ≠ .negInf := by
        have nk' := nk
        unfold rss at nk'
        simp only [Prog.mem_bind, Prog.mem_pure] at nk'
        obtain ⟨s, -, e⟩ := nk'
        rw [e, M.sqrt_rn_eq]
        rcases s with ⟨y, hy⟩ | _ | _ | _ <;> simp only
        · split_ifs with h0
          · unfold roundRNVal
            split_ifs with h1 h2
            · simp
            · simp
            · have z : Real.sqrt y = 0 := le_antisymm (not_lt.1 h2) (Real.sqrt_nonneg _)
              rw [z, rn_zero, abs_zero] at h1
              exact absurd omegaMax_nonneg h1
          · simp
        all_goals simp
      obtain ⟨q, hq, e⟩ := exists_finite_of_isFin fv
      rcases hk : nodeR p k with ⟨y, hy⟩ | _ | _ | _
      · trivial
      · rw [hk, e] at le; exact le.elim
      · exact absurd hk ne
      · rw [hk, e] at le; exact le.elim
    have val : (nodeR p k).val ≤ (nodeH p).val := by
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin nf
      obtain ⟨q, hq, eq⟩ := exists_finite_of_isFin fv
      rw [ey, eq] at le ⊢; exact le
    obtain ⟨mf, -, low⟩ := rss_lower M nk nf (fun i => nl.sqMod (comp p i) k)
    refine le_trans ?_ val
    refine le_trans ?_ low
    have md_low : ∀ i, (1 - 900 * u) * ‖((amp (comp p i)).amp (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm k).2).val‖ ≤ (md (comp p i) k).val := by
      intro i
      have h := (hmd (comp p i) k (mf i)).2.2 (nl.modulus _ _ _)
      have := (abs_le.1 h).1
      linarith
    have c9 : 0 ≤ 1 - 900 * u := by norm_num at u1 ⊢; linarith
    have vec_low : (1 - 900 * u) * Real.sqrt (∑ i, ‖((amp (comp p i)).amp (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm k).2).val‖ ^ 2) ≤ Real.sqrt (∑ i, (md (comp p i) k).val ^ 2) := by
      have e : (1 - 900 * u) * Real.sqrt (∑ i, ‖((amp (comp p i)).amp (finProdFinEquiv.symm k).1
          (finProdFinEquiv.symm k).2).val‖ ^ 2) = Real.sqrt (∑ i, ((1 - 900 * u) *
          ‖((amp (comp p i)).amp (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).val‖) ^ 2) := by
        simp only [mul_pow]
        rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c9]
      rw [e]
      exact sqrt_sum_le (fun i => mul_nonneg c9 (norm_nonneg _)) md_low
    exact mul_le_mul (one_sub_u_pow_anti ten) vec_low (mul_nonneg c9 (Real.sqrt_nonneg _))
      (one_sub_u_pow_nonneg _)
  have v0 : 0 ≤ (nodeH p).val := by
    have h := nodeH_ok (finProdFinEquiv (⟨0, by unfold nodeCount; omega⟩, ⟨0, by unfold nodeCount; omega⟩))
    refine le_trans (mul_nonneg (one_sub_u_pow_nonneg _) (mul_nonneg ?_ (Real.sqrt_nonneg _))) h
    norm_num at u1 ⊢; linarith
  have at_nodes : ∀ r s, ‖vec p (fun c => a c (yT M D czT r) (yH D hn s))‖ ≤ (nodeH p).val + (rndH p).val := by
    intro r s
    have h1 := s40 r s
    have h2 := nodeH_ok (finProdFinEquiv (r, s))
    simp only [Equiv.symm_apply_apply] at h2
    set A := Real.sqrt (∑ i, ‖((amp (comp p i)).amp r s).val‖ ^ 2) with hA
    set E := Real.sqrt (∑ i, ‖((amp (comp p i)).amp r s).val - a (comp p i) (yT M D czT r) (yH D hn s)‖ ^ 2)
      with hE
    have A0 : 0 ≤ A := Real.sqrt_nonneg _
    have tri : ‖vec p (fun c => a c (yT M D czT r) (yH D hn s))‖ ≤ A + E := by
      have eA : A = ‖vec p (fun c => ((amp c).amp r s).val)‖ := by rw [norm_vec, hA]
      have eE : E = ‖vec p (fun c => ((amp c).amp r s).val - a c (yT M D czT r) (yH D hn s))‖ := by
        rw [norm_vec, hE]
      rw [eA, eE]
      have d : vec p (fun c => a c (yT M D czT r) (yH D hn s)) = vec p (fun c => ((amp c).amp r s).val)
          - vec p (fun c => ((amp c).amp r s).val - a c (yT M D czT r) (yH D hn s)) := by
        ext i; simp [vec]
      rw [d]; exact norm_sub_le _ _
    have A1 : A ≤ (1 + 912 * u) * (nodeH p).val := by
      have c9 : 0 ≤ 1 - 900 * u := by norm_num at u1 ⊢; linarith
      have p10 : 1 - 10 * u ≤ (1 - u) ^ 10 := by
        have := bernoulli_one_sub_u 10
        push_cast at this; linarith
      have h3 : (1 - 910 * u) * A ≤ (nodeH p).val := by
        refine le_trans ?_ h2
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ A0
        have := mul_le_mul_of_nonneg_right p10 c9
        refine le_trans ?_ this
        have : 0 ≤ u * u := mul_nonneg u0.le u0.le
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + 912 * u by positivity)
      refine le_trans ?_ h4
      have uu : u * u ≤ u / 10 ^ 7 := by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 7 by norm_num at u1 ⊢; linarith) u0.le
        linarith
      have one : 1 ≤ (1 + 912 * u) * (1 - 910 * u) := by nlinarith
      rw [← mul_assoc]
      exact le_mul_of_one_le_left A0 one
    refine tri.trans ?_
    have c9 : 0 ≤ 1 - 9000 * u := by norm_num at u1 ⊢; linarith
    have h5 : E ≤ 95 / 100 * (rndH p).val - 9000 * u * A := by linarith [h1]
    have h6 := mul_le_mul_of_nonneg_left A1 c9
    have h7 : (1 - 9000 * u) * ((1 + 912 * u) * (nodeH p).val) ≤ (nodeH p).val := by
      rw [← mul_assoc]
      refine mul_le_of_le_one_left v0 ?_
      have : 0 ≤ u * u := mul_nonneg u0.le u0.le
      nlinarith
    linarith [h6.trans h7]
  -- step 2
  set P1 : ℝ → ℝ → EuclideanSpace ℂ (Fin (partSize p)) := fun x y =>
    WithLp.toLp 2 fun i => ChebyshevCut.chebCut P.nt (fun t => a (comp p i) t y) x with hP1
  set P2 : ℝ → ℝ → EuclideanSpace ℂ (Fin (partSize p)) := fun x y =>
    WithLp.toLp 2 fun i => ChebyshevCut.chebCut P.nx (fun t => a (comp p i) x t) y with hP2
  have rt : ∀ i, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖a (comp p i) x y - ChebyshevCut.chebCut P.nt (fun t => a (comp p i) t y) x‖ ≤
        |(M.mul_rn (M.mul_rn (mT (comp p i)) (ru1 M)) (maj (comp p i)).fqSeg).val| := by
    intro i y hy x hx
    exact rest_cut M t0 t1 hgT (hmT (comp p i)) rfl (rtf i) (step1t (comp p i)) (nl.twoT _) (nl.geoT _)
      (nl.upT _) (nl.segT _) hy hx
  have rx : ∀ i, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ‖a (comp p i) x y - ChebyshevCut.chebCut P.nx (fun t => a (comp p i) x t) y‖ ≤
        |(M.mul_rn (M.mul_rn (mX (comp p i)) (ru1 M)) (maj (comp p i)).ftSeg).val| := by
    intro i x hx y hy
    exact rest_cut M x0 x1 hgX (hmX (comp p i)) rfl (rxf i) (f := fun η ξ => a (comp p i) ξ η)
      (step1x (comp p i)) (nl.twoX _) (nl.geoX _) (nl.upX _) (nl.segX _) hx hy
  have vecle : ∀ (w : Fin 24 → ℂ) (b : Fin (partSize p) → ℝ), (∀ i, ‖w (comp p i)‖ ≤ |b i|) →
      ‖vec p w‖ ≤ Real.sqrt (∑ i, b i ^ 2) := by
    intro w b hb
    rw [norm_vec]
    have := sqrt_sum_le (fun i => norm_nonneg (w (comp p i))) hb
    simpa only [sq_abs] using this
  set E1 := Real.sqrt (∑ i, (M.mul_rn (M.mul_rn (mT (comp p i)) (ru1 M)) (maj (comp p i)).fqSeg).val ^ 2) with hE1
  set E2 := Real.sqrt (∑ i, (M.mul_rn (M.mul_rn (mX (comp p i)) (ru1 M)) (maj (comp p i)).ftSeg).val ^ 2) with hE2
  have err1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ‖vec p (fun c => a c x y) - P1 x y‖ ≤ E1 := by
    intro x hx y hy
    have d : vec p (fun c => a c x y) - P1 x y = WithLp.toLp 2 fun i =>
        a (comp p i) x y - ChebyshevCut.chebCut P.nt (fun t => a (comp p i) t y) x := by
      ext i; simp [vec, hP1]
    rw [d, EuclideanSpace.norm_eq]
    refine le_trans (sqrt_sum_le (fun i => norm_nonneg _) (fun i => rt i y hy x hx)) (le_of_eq ?_)
    simp only [sq_abs, hE1]
  have err2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ‖vec p (fun c => a c x y) - P2 x y‖ ≤ E2 := by
    intro x hx y hy
    have d : vec p (fun c => a c x y) - P2 x y = WithLp.toLp 2 fun i =>
        a (comp p i) x y - ChebyshevCut.chebCut P.nx (fun t => a (comp p i) x t) y := by
      ext i; simp [vec, hP2]
    rw [d, EuclideanSpace.norm_eq]
    refine le_trans (sqrt_sum_le (fun i => norm_nonneg _) (fun i => rx i x hx y hy)) (le_of_eq ?_)
    simp only [sq_abs, hE2]
  have main := two_var (E := EuclideanSpace ℂ (Fin (partSize p))) (n1 := P.nt) (n2 := P.nx) (y1 := yT M D czT)
    (y2 := yH D hn) (c1 := c1) (c2 := c2) (v := (nodeH p).val + (rndH p).val)
    (E1 := E1) (E2 := E2) S1 S2 (fun i => abs_le.1 (bt i)) (fun j => abs_le.1 (bx j))
    (fun x y => vec p (fun c => a c x y)) P1 P2
    (fun y _ => isPoly_vec _ fun i => chebCut_poly _ _) (fun x _ => isPoly_vec _ fun i => chebCut_poly _ _)
    err1 err2 at_nodes hξ hη
  rw [norm_vec] at main
  refine (mul_le_mul_of_nonneg_left main (show 0 ≤ 1 + 8000 * u by positivity)).trans ?_
  -- rounding of ehlich_zeller
  have low := ez_low M (zt := zt) (zx := zx) (v := nodeH p) (rnd := rndH p) (e1 := fTq p) (e2 := fXq p) fin
    testT.2 testX.2 v0 rnd0 e10 e20 (nl.ez1 p) (nl.ez2 p) (nl.ez3 p)
  refine le_trans ?_ low
  have E10 : 0 ≤ E1 := Real.sqrt_nonneg _
  have E20 : 0 ≤ E2 := Real.sqrt_nonneg _
  have E1l : E1 ≤ (1 + 11 * u) * (fTq p).val := pow_small _ ten E10 e1l
  have E2l : E2 ≤ (1 + 11 * u) * (fXq p).val := pow_small _ ten E20 e2l
  have zt0 : 0 ≤ zt.val := le_trans zero_le_one testT.2
  have zx0 : 0 ≤ zx.val := le_trans zero_le_one testX.2
  have f10 : 0 ≤ (fTq p).val := e10
  have f20 : 0 ≤ (fXq p).val := e20
  have V0 : 0 ≤ (nodeH p).val + (rndH p).val := add_nonneg v0 rnd0
  have K1 : (1 : ℝ) ≤ 1 + 11 * u := by linarith
  have all := two_var_le (V := (nodeH p).val + (rndH p).val) V0 E10 E20 E1l E2l K1 c10 c20 c1zt c12 zt0 zx0 f10 f20
  set X := zt.val * (zx.val * ((nodeH p).val + (rndH p).val + (fXq p).val) + (fXq p).val + (fTq p).val)
    + (fTq p).val with hX
  have X0 : 0 ≤ X := by
    rw [hX]
    exact add_nonneg (mul_nonneg zt0 (add_nonneg (add_nonneg (mul_nonneg zx0 (add_nonneg V0 f20)) f20) f10)) f10
  refine (mul_le_mul_of_nonneg_left all (show 0 ≤ 1 + 8000 * u by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ X0
  have uu : u * u ≤ u / 10 ^ 7 := by
    have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 7 by norm_num at u1 ⊢; linarith) u0.le
    linarith
  nlinarith

#print axioms label_bound

end bounds.second_model_suprema.SubCell
