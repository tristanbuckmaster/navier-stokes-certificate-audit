import Audit.bounds.SubCellExampleData

/-!
# `_sub_cell_suprema`: the example, part 2. A result of `label`

The example is described in `SubCellExampleRun.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open NSOrbit.OutsideFactsV2 (leafPairs)

namespace bounds.second_model_suprema.SubCell.Ex

open bounds.second_model_suprema bounds.second_model_suprema.SubCell

variable (M : ArithModel)

/-! ## One label -/

lemma cancel {k : ℤ} (hk : |k| ≤ 3) : M.add_rn (lit M (-(k : ℝ))) (lit M (k : ℝ)) = float64Zero := by
  have b : |(k : ℝ)| ≤ 3 := by exact_mod_cast hk
  have k5 : |k| ≤ 100000 := hk.trans (by norm_num)
  obtain ⟨f, v⟩ := lit_ex M k 0 (r := (k : ℝ)) (by simp) k5 (by norm_num) (b.trans (by norm_num))
  obtain ⟨g, w⟩ := lit_ex M (-k) 0 (r := -(k : ℝ)) (by simp) (by rwa [abs_neg]) (by norm_num)
    (by rw [abs_neg]; exact b.trans (by norm_num))
  obtain ⟨s, sv⟩ := add_ok M g f (by rw [w, v, neg_add_cancel, abs_zero]; positivity)
  refine eq_of_val s trivial ?_
  rw [sv, w, v, neg_add_cancel, rn_zero, zero_val]

lemma scaling_small (c : Fin 24) (k : Fin 3) : |scaling c k| ≤ 3 := by
  have : ∀ (p : Fin 4) (k : Fin 3),
      |(![![-1, -1, 0], ![0, -2, 1], ![0, -2, 1], ![1, -3, 2]] p k : ℤ)| ≤ 3 := by decide
  exact this _ _

lemma sub_self_zero {x : Float64Val} (hx : x.IsFin) : M.sub_rn x x = float64Zero := by
  obtain ⟨f, v⟩ := sub_ok M hx hx (by rw [sub_self, abs_zero]; positivity)
  refine eq_of_val f trivial ?_
  rw [v, sub_self, rn_zero, zero_val]

lemma mul_zero_right {y : Float64Val} (hy : y.IsFin) : M.mul_rn y float64Zero = float64Zero := by
  obtain ⟨f, v⟩ := mul_ok M (a := y) (b := float64Zero) hy trivial (by rw [zero_val, mul_zero, abs_zero]; positivity)
  refine eq_of_val f trivial ?_
  rw [v, zero_val, mul_zero, rn_zero]

lemma widen_P (l : Float64Val) : P (widenMaj M (dat M l)) 0 1 := by
  have half : P (M.div_rn (M.sub_rn float64One float64Zero) (lit M 2)) (-1) (-1) := by
    obtain ⟨f, v⟩ := sub_ex M (x := float64One) (y := float64Zero) trivial trivial 1 0
      (by rw [val_float64One, zero_val]; norm_num) (by norm_num) (by norm_num)
      (by rw [val_float64One, zero_val]; norm_num)
    have p : P (M.sub_rn float64One float64Zero) 0 0 := by
      refine ⟨f, ?_, ?_⟩ <;> rw [v, val_float64One, zero_val] <;> norm_num
    have two := P_lit M (r := 2) (a := 1) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    exact P_div M p two (by decide) (by decide) (by decide)
  have c8 := P_lit M (r := 8 * ((max 1 1 : ℕ) : ℝ) ^ 2) (a := 3) (b := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have c3 := P_lit M (r := 3 / 10 ^ 13) (a := -42) (b := -41) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have c5 := P_lit M (r := 1 / 10 ^ 5) (a := -17) (b := -16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  unfold widenMaj
  dsimp only [dat]
  rw [ite_self]
  have q := P_div M (P_mul M c8 c3 (by decide) (by decide) (by decide)) half (by decide) (by decide)
    (by decide)
  have other := P_mono (P_add M one_P q (by decide) (by decide) (by decide) (by decide))
    (a' := 0) (b' := 1) (by decide) (by decide)
  have first := P_mono (P_add M one_P c5 (by decide) (by decide) (by decide) (by decide))
    (a' := 0) (b' := 1) (by decide) (by decide)
  split_ifs
  · exact other
  · exact first

/-- The majorants of the example: the two bounds are the factor `widen`. -/
noncomputable def maj0 : Maj :=
  { t := fun _ => widenMaj M (dat M float64One), fqSeg := float64One,
    x := fun _ => widenMaj M (dat M float64One), ftSeg := float64One }

lemma matmul_one (M : ArithModel) : float64One ∈ (Prog.any fun z =>
    CheckedSigned (fun _ : Fin 1 => float64One) (fun _ => float64One) z : Prog Float64Val) :=
  CheckedSigned.of_matmul M (by norm_num) ⟨DotTree.prod float64One float64One, by simp [leafPairs, List.ofFn_succ],
    (mul_one_left M (y := float64One) trivial).symm⟩

lemma ft_one (reg : RadialRow) (c : Fin 24) :
    float64One ∈ ftBound M reg float64One ((co M float64One).expo 0 c) c false := by
  have p0 : M.add_rn ((co M float64One).expo 0 c 0) (lit M ((scaling c 0 : ℤ) : ℝ)) = float64Zero :=
    cancel M (scaling_small c 0)
  have p1 : M.add_rn ((co M float64One).expo 0 c 1) (lit M ((scaling c 1 : ℤ) : ℝ)) = float64Zero :=
    cancel M (scaling_small c 1)
  have p2 : (co M float64One).expo 0 c 2 = float64Zero := rfl
  unfold ftBound
  simp only [Bool.false_eq_true, if_false, Prog.mem_bind, Prog.mem_pure]
  rw [p0, p1, p2]
  refine ⟨float64One, power_zero (e := float64Zero) trivial rfl, float64One,
    power_zero (e := float64Zero) trivial rfl, float64One, powc_zero rfl, float64One, powc_one, ?_⟩
  simp only [mul_one_left M (y := float64One) trivial]

lemma fq_one (ang : AngularRow) (c : Fin 24) : float64One ∈ fqBound M ang ((co M float64One).expo 0 c) := by
  have p3 : (co M float64One).expo 0 c 3 = float64Zero := rfl
  unfold fqBound
  rw [p3, mul_zero_right M (two_lit M).1]
  exact power_zero (e := float64Zero) trivial rfl

lemma maj_mem (T : Tables) (c : Fin 24) :
    maj0 M ∈ majorants M (dat M float64One) T (co M float64One) 0 c false := by
  have w : (widenMaj M (dat M float64One)).IsFin := (widen_P M _).1
  have z0 : (lit M ((0 : ℕ) : ℝ)).val = 0 := by
    rw [(lit_nat M (k := 0) (by norm_num)).2, Nat.cast_zero]
  have pw : ∀ (x : Float64Val) (a : Fin 1), float64One ∈ powc x (lit M ((a.val : ℕ) : ℝ)) := by
    intro x a
    have : a.val = 0 := by omega
    rw [this]; exact powc_zero z0
  have row : (fun a : Fin 1 => if a.val + 1 = 1 then M.add_rn float64Zero ((co M float64One).eTop 0 c)
      else float64Zero) = fun _ => float64One := by
    funext a
    have : a.val + 1 = 1 := by omega
    rw [if_pos this]
    exact add_zero_left M (y := float64One) trivial
  unfold majorants
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each]
  refine ⟨fun _ => float64Zero, fun _ => zero_sum M 1, fun _ => float64Zero, fun _ => zero_sum M 1,
    fun _ => float64One, fun _ => ft_one M _ c, float64One, ft_one M _ c, float64One, fq_one M _ c,
    fun _ => float64One, fun _ => fq_one M _ c, fun _ _ => float64One, fun _ a => pw _ a,
    fun _ _ => float64One, fun _ b => pw _ b, fun _ => float64One, fun _ => ?_, fun _ => float64One,
    fun _ => ?_, ?_⟩
  · rw [row]; exact matmul_one M
  · rw [row]; exact matmul_one M
  · simp only [maj0, mul_one_left M (y := float64One) trivial, mul_one_left M w]

/-- The amplitudes of the example. -/
noncomputable def amp0 : Amp (nodeCount 4) (nodeCount 4) :=
  { amp := fun _ _ => (float64Zero, float64Zero), ft := fun _ => float64One, fq := fun _ => float64One }

lemma cheb1 (y : Float64Val) : chebyshev_values M y 1 = fun _ => float64One := by
  funext k
  have : k = 0 := Subsingleton.elim _ _
  subst this
  simp [chebyshev_values, chebyshev_values.entry]

lemma centry_zero {n : ℕ} {x : Fin n → Float64Val} (hx : ∀ k, (x k).IsFin) :
    CEntry x (fun _ => (float64Zero, float64Zero)) (float64Zero, float64Zero) := by
  have nz : float64Zero.neg.IsFin := trivial
  refine ⟨(CheckedSigned.of_zero fun k => ?_).checked, (CheckedSigned.of_zero fun k => ?_).checked⟩
  all_goals
    refine k.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [reLeft, reRight, imLeft, imRight, Fin.append_left, Fin.append_right] <;>
      simp [hx i, nz, isFin_float64Zero, val_float64Zero]

lemma P_small {x : Float64Val} (h : P x (-4) 1) : 1 / 1000 ≤ x.val ∧ x.val ≤ 1000 :=
  ⟨le_trans (by norm_num) h.2.1, h.2.2.trans (by norm_num)⟩

lemma amp_mem (c : Fin 24) {tn hn : Fin (nodeCount 4) → Float64Val} (ht : ∀ p, P (tn p) (-2) 0)
    (ht1 : ∀ p, P (M.sub_rn float64One (tn p)) (-2) 0)
    (hh : ∀ r, (hn r).IsFin ∧ 1 / 2 ≤ (hn r).val ∧ (hn r).val ≤ 3 / 2) :
    amp0 ∈ amplitudes M (dat M float64One) (co M float64One) 0 c tn hn := by
  have p0 : M.add_rn ((co M float64One).expo 0 c 0) (lit M ((scaling c 0 : ℤ) : ℝ)) = float64Zero :=
    cancel M (scaling_small c 0)
  have p1 : M.add_rn ((co M float64One).expo 0 c 1) (lit M ((scaling c 1 : ℤ) : ℝ)) = float64Zero :=
    cancel M (scaling_small c 1)
  have p2 : (co M float64One).expo 0 c 2 = float64Zero := rfl
  have p3 : (co M float64One).expo 0 c 3 = float64Zero := rfl
  have l0 : (dat M float64One).L0 = float64One := rfl
  have rc : (dat M float64One).rc = float64One := rfl
  have cf : (dat M float64One).coef 0 c = fun _ _ => (float64Zero, float64Zero) := rfl
  have one1 : M.mul_rn float64One float64One = float64One := mul_one_left M (y := float64One) trivial
  unfold amplitudes
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each]
  refine ⟨fun r => lit M (Real.cos (hn r).val), fun r => libf_lit M (hh r).1 (by linarith [u_pos])
    ((Real.abs_cos_le_one _).trans (by norm_num)), fun _ _ => (float64Zero, float64Zero), ?_, float64One,
    powc_one, fun _ => float64One, fun p => ?_, fun _ => float64One, fun r => ?_, ?_⟩
  · rw [cf]
    simp only [cheb1]
    exact Or.inl ⟨fun _ _ => (float64Zero, float64Zero), fun _ _ => centry_zero (fun _ => trivial),
      fun _ _ => centry_zero (fun _ => trivial)⟩
  · have t4 := P_mono (ht p) (a' := -4) (b' := 1) (by decide) (by decide)
    have s4 := P_mono (ht1 p) (a' := -4) (b' := 1) (by decide) (by decide)
    have tt := P_mul M (ht p) (ht p) (by decide) (by decide) (by decide)
    have ss := P_mul M (ht1 p) (ht1 p) (by decide) (by decide) (by decide)
    have d := P_add M tt ss (by decide) (by decide) (by decide) (by decide)
    have d4 := P_mono d (a' := -4) (b' := 1) (by decide) (by decide)
    rw [l0, rc, one1, mul_one_left M (ht p).1, mul_one_left M (ht1 p).1]
    obtain ⟨lt, hlt, ltf⟩ := ex_log M t4.1 (P_small t4).1 (P_small t4).2
    obtain ⟨ls, hls, lsf⟩ := ex_log M s4.1 (P_small s4).1 (P_small s4).2
    obtain ⟨ld, hld, ldf⟩ := ex_log M d4.1 (P_small d4).1 (P_small d4).2
    refine ⟨lt, hlt, ls, hls, ld, hld, float64One, ?_, one1.symm⟩
    rw [p0, p1, p2, mul_zero_left M ltf, mul_zero_left M lsf, mul_zero_left M ldf,
      add_zero_left M (y := float64Zero) trivial, sub_self_zero M (x := float64Zero) trivial]
    exact exp_one trivial rfl
  · obtain ⟨hf, lo, hi⟩ := hh r
    have pi3 := Real.pi_gt_three
    have pi4 := Real.pi_lt_d4
    have s1 := Real.sin_le_one (hn r).val
    have s0 : 1 / 4 ≤ Real.sin (hn r).val := by
      have j := Real.mul_le_sin (x := (hn r).val) (by linarith) (by linarith)
      refine le_trans ?_ j
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) Real.pi_pos]
      linarith
    have sp := P_lit M (r := Real.sin (hn r).val) (a := -2) (b := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
    have s4 := P_mono sp (a' := -4) (b' := 1) (by decide) (by decide)
    obtain ⟨l, hl, lf⟩ := ex_log M s4.1 (P_small s4).1 (P_small s4).2
    refine ⟨lit M (Real.sin (hn r).val), libf_lit M hf (by linarith [u_pos])
      ((Real.abs_sin_le_one _).trans (by norm_num)), l, hl, ?_⟩
    rw [p3, mul_zero_right M (two_lit M).1, mul_zero_left M lf]
    exact exp_one trivial rfl
  · have z : M.mul_rn float64Zero float64One = float64Zero := mul_zero_left M (y := float64One) trivial
    simp only [amp0, cscale, z]

lemma eval_mem (c : Fin 24) : float64One ∈ evalErr M (dat M float64One) (co M float64One) 0 c := by
  have g : ∀ a b : ℕ, a = 0 → b = 0 → (grow M (dat M float64One) a b).IsFin := by
    intro a b a0 b0
    subst a0 b0
    have half : P (M.div_rn (M.sub_rn float64One float64Zero) (lit M 2)) (-1) (-1) := by
      obtain ⟨f, v⟩ := sub_ex M (x := float64One) (y := float64Zero) trivial trivial 1 0
        (by rw [val_float64One, zero_val]; norm_num) (by norm_num) (by norm_num)
        (by rw [val_float64One, zero_val]; norm_num)
      have p : P (M.sub_rn float64One float64Zero) 0 0 := by
        refine ⟨f, ?_, ?_⟩ <;> rw [v, val_float64One, zero_val] <;> norm_num
      have two := P_lit M (r := 2) (a := 1) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      exact P_div M p two (by decide) (by decide) (by decide)
    have c16 := P_lit M (r := 4 / 10 ^ 16) (a := -52) (b := -51) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have c15 := P_lit M (r := 1 / 10 ^ 15) (a := -50) (b := -49) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have c12 := P_lit M (r := 1 / 10 ^ 12) (a := -40) (b := -39) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have y1 := P_add M (P_div M (P_mul M c16 one_P (by decide) (by decide) (by decide)) half (by decide)
      (by decide) (by decide)) c15 (by decide) (by decide) (by decide) (by decide)
    have y2 := P_add M (P_div M c16 half (by decide) (by decide) (by decide)) c15 (by decide)
      (by decide) (by decide) (by decide)
    have z : lit M (((0 : ℕ) ^ 2 : ℕ) : ℝ) = float64Zero := by
      obtain ⟨f, v⟩ := lit_nat M (k := 0 ^ 2) (by norm_num)
      refine eq_of_val f trivial ?_
      rw [v, zero_val]; norm_num
    unfold grow
    dsimp only [dat]
    rw [z, mul_zero_right M y1.1, mul_zero_right M y2.1, add_zero_right M c12.1, add_zero_right M c12.1]
    exact c12.1
  have four := P_lit M (r := 4) (a := 2) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have c12 := P_lit M (r := 1 / 10 ^ 12) (a := -40) (b := -39) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  unfold evalErr
  simp only [Prog.mem_bind, Prog.mem_pure]
  refine ⟨float64Zero, ?_, float64Zero, zero_sum M _, ?_⟩
  · have e : (fun k : Fin (1 * 1) => M.mul_rn ((co M float64One).absC 0 c (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm k).2) (grow M (dat M float64One) (finProdFinEquiv.symm k).1.val
        (finProdFinEquiv.symm k).2.val)) = fun _ => float64Zero := by
      funext k
      have a := (finProdFinEquiv.symm k).1.isLt
      have b := (finProdFinEquiv.symm k).2.isLt
      exact mul_zero_left M (g _ _ (by omega) (by omega))
    rw [e]
    exact zero_sum M _
  · have e : (co M float64One).eTop 0 c = float64One := rfl
    rw [e, mul_zero_left M four.1, mul_zero_left M c12.1, add_zero_left M (y := float64Zero) trivial,
      add_zero_left M (y := float64One) trivial]

/-! ## What a degree misses, and the numbers of the label -/

/-- A result of `geo(4)` for ellipse `j`. -/
noncomputable def g0 (j : Fin 7) : Float64Val :=
  M.div_rn (lit M ((lit M (ellipses j)).val ^ (lit M (-((4 : ℕ) : ℝ))).val))
    (M.sub_rn (lit M (ellipses j)) float64One)

lemma geo_mem (j : Fin 7) : g0 M j ∈ geo M 4 j ∧ P (g0 M j) (-20) 1 := by
  obtain ⟨r0, r1, rf⟩ := rho_range M j
  obtain ⟨nf, nv⟩ := lit_ex M (-4) 0 (r := -((4 : ℕ) : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  set ρ := (lit M (ellipses j)).val with hρ
  have ρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) r0
  have e : ρ ^ (lit M (-((4 : ℕ) : ℝ))).val = (ρ ^ 4)⁻¹ := by
    rw [nv, Real.rpow_neg ρ0.le, Real.rpow_natCast]
  have hi4 : ρ ^ 4 ≤ 65536 := (pow_le_pow_left₀ ρ0.le r1 4).trans (by norm_num)
  have lo4 : 2 ≤ ρ ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) r0 4)
  have y1 : (2 : ℝ) ^ (-16 : ℤ) ≤ (ρ ^ 4)⁻¹ := by
    have := inv_anti₀ (pow_pos ρ0 4) hi4
    exact le_trans (by norm_num) this
  have y2 : (ρ ^ 4)⁻¹ ≤ (2 : ℝ) ^ (-1 : ℤ) := by
    have := inv_anti₀ two_pos lo4
    exact this.trans (by norm_num)
  have py := P_lit M (r := ρ ^ (lit M (-((4 : ℕ) : ℝ))).val) (a := -16) (b := -1) (by norm_num) (by norm_num)
    (by norm_num) (by rw [e]; exact y1) (by rw [e]; exact y2)
  have sub : P (M.sub_rn (lit M (ellipses j)) float64One) (-2) 4 := by
    obtain ⟨f, v⟩ := sub_ok M (a := lit M (ellipses j)) (b := float64One) rf trivial (by
      rw [val_float64One, ← hρ, abs_of_nonneg (by linarith)]; exact le_trans (by linarith : ρ - 1 ≤ 14) (by norm_num))
    refine ⟨f, ?_⟩
    rw [v, val_float64One, ← hρ]
    exact rn_between M (by norm_num) (by norm_num) (le_trans (by norm_num) (show (34 : ℝ) / 100 ≤ ρ - 1 by linarith))
      ((show ρ - 1 ≤ 14 by linarith).trans (by norm_num))
  refine ⟨?_, P_mono (P_div M py sub (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
  have pos : (2 : ℝ) ^ (-1022 : ℤ) ≤ |ρ ^ (lit M (-((4 : ℕ) : ℝ))).val| := by
    rw [e]
    exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) (y1.trans (le_abs_self _))
  have small : |ρ ^ (lit M (-((4 : ℕ) : ℝ))).val| ≤ 10 ^ 30 := by
    rw [e, abs_of_nonneg (inv_nonneg.2 (pow_nonneg ρ0.le 4))]
    exact y2.trans (two_le (by decide))
  unfold geo
  rw [Prog.mem_bind]
  refine ⟨lit M (ρ ^ (lit M (-((4 : ℕ) : ℝ))).val), ?_, rfl⟩
  refine ⟨fun _ h => ?_, fun _ _ _ => ⟨fun h => ?_, fun _ => ?_⟩⟩
  · rw [nv] at h; norm_num at h
  · rw [nv] at h; norm_num at h
  · rw [← hρ, (lit_small M small).2]
    exact (rn_rel_err M (Or.inr pos)).trans (mul_le_mul_of_nonneg_right (by linarith [u_pos]) (abs_nonneg _))

/-- The chain of `ehlich_zeller` for the sizes of the example. -/
lemma chain {zt zx rn rr : Float64Val} (hzt : P zt 0 3) (hzx : P zx 0 2) (hn : P rn 0 5) (hr : P rr (-19) 9) :
    Kept (zx.val * (M.add_rn rn rr).val) ∧
    Kept (zt.val * (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn rn rr)) rr) rr).val) ∧
    Kept ((M.add_rn (M.mul_rn zt (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn rn rr)) rr) rr)) rr).val * (ru1 M).val) ∧
    P (M.mul_rn (M.add_rn (M.mul_rn zt (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn rn rr)) rr) rr)) rr) (ru1 M))
      0 19 := by
  have b1 := P_mono (P_add M hn hr (by decide) (by decide) (by decide) (by decide))
    (a' := 0) (b' := 10) (by decide) (by decide)
  have b2 := P_mono (P_mul M hzx b1 (by decide) (by decide) (by decide))
    (a' := 0) (b' := 12) (by decide) (by decide)
  have b3 := P_mono (P_add M b2 hr (by decide) (by decide) (by decide) (by decide))
    (a' := 0) (b' := 13) (by decide) (by decide)
  have b4 := P_mono (P_add M b3 hr (by decide) (by decide) (by decide) (by decide))
    (a' := 0) (b' := 14) (by decide) (by decide)
  have b5 := P_mono (P_mul M hzt b4 (by decide) (by decide) (by decide))
    (a' := 0) (b' := 17) (by decide) (by decide)
  have b6 := P_mono (P_add M b5 hr (by decide) (by decide) (by decide) (by decide))
    (a' := 0) (b' := 18) (by decide) (by decide)
  have b7 := P_mono (P_mul M b6 (ru1_P M) (by decide) (by decide) (by decide))
    (a' := 0) (b' := 19) (by decide) (by decide)
  exact ⟨kept hzx b1 (by norm_num), kept hzt b4 (by norm_num), kept b6 (ru1_P M) (by norm_num), b7⟩

/-- A result of `label` with all the sizes that the other hypotheses need. -/
structure LabelData (zt zx : Float64Val) (L : Label (nodeCount 4) (nodeCount 4)) (rn rr : Fin 4 → Float64Val) :
    Prop where
  rnd : ∀ p, L.rndH p = rn p ∧ P (rn p) 0 5
  rst : ∀ p, L.fTq p = rr p ∧ L.fXq p = rr p ∧ P (rr p) (-19) 9
  boundH : ∀ p, L.boundH p = ez M zt zx float64Zero (rn p) (rr p) (rr p)
  amp : ∀ c, L.amp c = amp0
  noloss : NoLoss M zt zx L

lemma label_mem {zt zx : Float64Val} (hzt : P zt 0 3) (hzx : P zx 0 2) (T : Tables)
    {tn hn : Fin (nodeCount 4) → Float64Val} (ht : ∀ p, P (tn p) (-2) 0)
    (ht1 : ∀ p, P (M.sub_rn float64One (tn p)) (-2) 0)
    (hh : ∀ r, (hn r).IsFin ∧ 1 / 2 ≤ (hn r).val ∧ (hn r).val ≤ 3 / 2) :
    ∃ (L : Label (nodeCount 4) (nodeCount 4)) (rn rr : Fin 4 → Float64Val),
      L ∈ label M (dat M float64One) ⟨4, 4, Finset.univ⟩ T (co M float64One) zt zx tn hn 0 ∧
        LabelData M zt zx L rn rr := by
  have one1 : M.mul_rn float64One float64One = float64One := mul_one_left M (y := float64One) trivial
  have w := widen_P M float64One
  have two := P_lit M (r := 2) (a := 1) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have m2 := P_mul M two w (by decide) (by decide) (by decide)
  have g := fun j => (geo_mem M j).2
  obtain ⟨mm, hmm, pm⟩ := ex_tmin (n := 7) (by norm_num) (a := -19) (b := 3)
    (x := fun j => M.mul_rn (M.mul_rn (lit M 2) (widenMaj M (dat M float64One))) (g0 M j))
    (fun j => P_mono (P_mul M m2 (g j) (by decide) (by decide) (by decide)) (by decide) (by decide))
  have up := P_mul M pm (ru1_P M) (by decide) (by decide) (by decide)
  have rest := P_mono (P_mul M up one_P (by decide) (by decide) (by decide))
    (a' := -19) (b' := 4) (by decide) (by decide)
  have size : ∀ p : Fin 4, 0 < partSize p ∧ partSize p ≤ 9 := by
    intro p; fin_cases p <;> simp [partSize]
  choose rn hrn using fun p : Fin 4 => ex_rss M (fun _ : Fin (partSize p) => float64One)
  choose rr hrr using fun p : Fin 4 => ex_rss M
    (fun _ : Fin (partSize p) => M.mul_rn (M.mul_rn mm (ru1 M)) float64One)
  have prn : ∀ p, P (rn p) 0 5 := fun p =>
    P_mono (rss_P M (size p).1 (size p).2 (a := 0) (b := 0) (by norm_num) le_rfl (by norm_num)
      (fun _ => one_P) (hrn p)) le_rfl (by decide)
  have prr : ∀ p, P (rr p) (-19) 9 := fun p =>
    P_mono (rss_P M (size p).1 (size p).2 (a := -19) (b := 4) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => rest) (hrr p)) le_rfl (by decide)
  have nodes : 0 < nodeCount 4 * nodeCount 4 := by decide
  let L : Label (nodeCount 4) (nodeCount 4) :=
    { maj := fun _ => maj0 M, evalErr := fun _ => float64One, amp := fun _ => amp0, gT := g0 M, gX := g0 M,
      mT := fun _ => mm, mX := fun _ => mm, restT := fun _ => M.mul_rn (M.mul_rn mm (ru1 M)) float64One,
      restX := fun _ => M.mul_rn (M.mul_rn mm (ru1 M)) float64One, md := fun _ _ => float64Zero,
      nodeH := fun _ => float64Zero, rndH := rn, fTq := rr, fXq := rr,
      boundH := fun p => ez M zt zx float64Zero (rn p) (rr p) (rr p) }
  refine ⟨L, rn, rr, ?_, ⟨fun p => ⟨rfl, prn p⟩, fun p => ⟨rfl, rfl, prr p⟩, fun _ => rfl, fun _ => rfl, ?_⟩⟩
  · unfold label
    simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each]
    refine ⟨fun _ => maj0 M, fun c => maj_mem M T c, fun _ => float64One, fun c => eval_mem M c,
      fun _ => amp0, fun c => amp_mem M c ht ht1 hh, g0 M, fun j => (geo_mem M j).1, g0 M,
      fun j => (geo_mem M j).1, fun _ => mm, fun _ => hmm, fun _ => mm, fun _ => hmm,
      fun _ => float64One, fun _ => const_max (by decide) trivial, fun _ => float64One,
      fun _ => const_max (by decide) trivial, fun _ _ => float64Zero, fun _ _ => cmod_zero,
      fun _ _ => float64Zero, fun p _ => zero_rss M _, fun _ => float64Zero,
      fun _ => const_max nodes trivial, rn, fun p => ?_, rr, fun p => hrr p, rr, fun p => hrr p, rfl⟩
    simp only [one1]
    exact hrn p
  · have kz : ∀ x : ℝ, Kept (0 * x) := fun x => Or.inl (zero_mul x)
    have az : ∀ p, M.add_rn float64Zero (rn p) = rn p := fun p => add_zero_left M (prn p).1
    have kpos : ∀ {x : ℝ}, 1 ≤ x → Kept x := fun h =>
      Or.inr (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ 0))
        (by rw [zpow_zero]; exact h.trans (le_abs_self _)))
    have w1 : 1 ≤ (widenMaj M (dat M float64One)).val := by simpa using w.2.1
    have two_w : Kept (2 * (widenMaj M (dat M float64One)).val) := kpos (by linarith)
    refine ⟨fun _ _ => two_w, fun _ _ => two_w, fun _ j => kept m2 (g j) (by norm_num),
      fun _ j => kept m2 (g j) (by norm_num), fun _ => kept pm (ru1_P M) (by norm_num),
      fun _ => kept pm (ru1_P M) (by norm_num), fun _ => kept up one_P (by norm_num),
      fun _ => kept up one_P (by norm_num), fun _ => kept rest rest (by norm_num),
      fun _ => kept rest rest (by norm_num), fun _ _ _ => Or.inl ?_, fun _ _ => kz _, fun p => ?_,
      fun p => ?_, fun p => ?_⟩
    · change ‖ComplexF.val (float64Zero, float64Zero)‖ = 0
      rw [val_zero_pair, norm_zero]
    · change Kept (zx.val * (M.add_rn (M.add_rn float64Zero (rn p)) (rr p)).val)
      rw [az]
      exact (chain M hzt hzx (prn p) (prr p)).1
    · change Kept (zt.val * (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn (M.add_rn float64Zero (rn p)) (rr p)))
        (rr p)) (rr p)).val)
      rw [az]
      exact (chain M hzt hzx (prn p) (prr p)).2.1
    · change Kept ((M.add_rn (M.mul_rn zt (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn (M.add_rn float64Zero (rn p))
        (rr p))) (rr p)) (rr p))) (rr p)).val * (ru1 M).val)
      rw [az]
      exact (chain M hzt hzx (prn p) (prr p)).2.2.1

end bounds.second_model_suprema.SubCell.Ex
