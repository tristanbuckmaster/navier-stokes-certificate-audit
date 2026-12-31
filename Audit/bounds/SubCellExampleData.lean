import Audit.bounds.SubCellExample

/-!
# `_sub_cell_suprema`: the example, part 1. Data, `coefs`, nodes, factors

The example is described in `SubCellExampleRun.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open NSOrbit.OutsideFactsV2 (leafPairs)

namespace bounds.second_model_suprema.SubCell.Ex

open bounds.second_model_suprema bounds.second_model_suprema.SubCell

variable (M : ArithModel)

/-! ## The data -/

/-- One label, one coefficient. `l` is `L0`. -/
noncomputable def dat (l : Float64Val) : Data 1 1 1 :=
  { t0 := float64Zero, t1 := float64One, x0 := float64Zero, x1 := float64One, L0 := l, rc := float64One,
    ta := lit M (1 / 4), tb := lit M (3 / 4), ha := lit M (1 / 2), hb := lit M (3 / 2), a := float64One,
    leastT := lit M (1 / 4), leastX := lit M (1 / 2), beta := fun _ => (0, 0),
    coef := fun _ _ _ _ => (float64Zero, float64Zero),
    ex := fun _ c => ![lit M (-((scaling c 0 : ℤ) : ℝ)), lit M (-((scaling c 1 : ℤ) : ℝ)), float64Zero, float64Zero],
    e := fun _ _ => float64One }

/-- What `coefs` returns for it. -/
noncomputable def co (l : Float64Val) : Coefs 1 1 1 :=
  { absC := fun _ _ _ _ => float64Zero, eTop := fun _ _ => float64One, expo := (dat M l).ex }

lemma ex_ta : (lit M (1 / 4)).IsFin ∧ (lit M (1 / 4)).val = 1 / 4 :=
  lit_ex M 1 (-2) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_pos] <;> norm_num)
lemma ex_tb : (lit M (3 / 4)).IsFin ∧ (lit M (3 / 4)).val = 3 / 4 :=
  lit_ex M 3 (-2) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_pos] <;> norm_num)
lemma ex_ha : (lit M (1 / 2)).IsFin ∧ (lit M (1 / 2)).val = 1 / 2 :=
  lit_ex M 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_pos] <;> norm_num)
lemma ex_hb : (lit M (3 / 2)).IsFin ∧ (lit M (3 / 2)).val = 3 / 2 :=
  lit_ex M 3 (-1) (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_pos] <;> norm_num)

/-- The centre and half width of the sub-cell are stored exactly. -/
lemma centres : ((M.div_rn (M.add_rn (lit M (1 / 4)) (lit M (3 / 4))) (lit M 2)).IsFin ∧
      (M.div_rn (M.add_rn (lit M (1 / 4)) (lit M (3 / 4))) (lit M 2)).val = 1 / 2) ∧
    ((M.div_rn (M.sub_rn (lit M (3 / 4)) (lit M (1 / 4))) (lit M 2)).IsFin ∧
      (M.div_rn (M.sub_rn (lit M (3 / 4)) (lit M (1 / 4))) (lit M 2)).val = 1 / 4) ∧
    ((M.div_rn (M.add_rn (lit M (1 / 2)) (lit M (3 / 2))) (lit M 2)).IsFin ∧
      (M.div_rn (M.add_rn (lit M (1 / 2)) (lit M (3 / 2))) (lit M 2)).val = 1) ∧
    ((M.div_rn (M.sub_rn (lit M (3 / 2)) (lit M (1 / 2))) (lit M 2)).IsFin ∧
      (M.div_rn (M.sub_rn (lit M (3 / 2)) (lit M (1 / 2))) (lit M 2)).val = 1 / 2) := by
  obtain ⟨f1, v1⟩ := ex_ta M
  obtain ⟨f3, v3⟩ := ex_tb M
  obtain ⟨g1, w1⟩ := ex_ha M
  obtain ⟨g3, w3⟩ := ex_hb M
  obtain ⟨f2, v2⟩ := two_lit M
  have n2 : (lit M 2).val ≠ 0 := by rw [v2]; norm_num
  have half : ∀ {x : Float64Val} (c : ℝ), x.IsFin → x.val = c → (∃ m e : ℤ, |m| ≤ 100000 ∧ -1074 ≤ e ∧
      c / 2 = (m : ℝ) * 2 ^ e) → |c / 2| ≤ 10 ^ 30 →
      (M.div_rn x (lit M 2)).IsFin ∧ (M.div_rn x (lit M 2)).val = c / 2 := by
    intro x c xf xv ⟨m, e, hm, he, h⟩ s
    have h' : x.val / (lit M 2).val = c / 2 := by rw [xv, v2]
    obtain ⟨f, v⟩ := div_ex M xf f2 n2 m e (h'.trans h) hm he (by rw [h']; exact s)
    exact ⟨f, v.trans h'⟩
  obtain ⟨a1, b1⟩ := add_ex M f1 f3 1 0 (by rw [v1, v3]; norm_num) (by norm_num) (by norm_num)
    (by rw [v1, v3, abs_of_pos] <;> norm_num)
  obtain ⟨a2, b2⟩ := sub_ex M f3 f1 1 (-1) (by rw [v1, v3]; norm_num) (by norm_num) (by norm_num)
    (by rw [v1, v3, abs_of_pos] <;> norm_num)
  obtain ⟨a3, b3⟩ := add_ex M g1 g3 1 1 (by rw [w1, w3]; norm_num) (by norm_num) (by norm_num)
    (by rw [w1, w3, abs_of_pos] <;> norm_num)
  obtain ⟨a4, b4⟩ := sub_ex M g3 g1 1 0 (by rw [w1, w3]; norm_num) (by norm_num) (by norm_num)
    (by rw [w1, w3, abs_of_pos] <;> norm_num)
  have c1 := half 1 a1 (by rw [b1, v1, v3]; norm_num) ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
    (by rw [abs_of_pos] <;> norm_num)
  have c2 := half (1 / 2) a2 (by rw [b2, v1, v3]; norm_num) ⟨1, -2, by norm_num, by norm_num, by norm_num⟩
    (by rw [abs_of_pos] <;> norm_num)
  have c3 := half 2 a3 (by rw [b3, w1, w3]; norm_num) ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    (by rw [abs_of_pos] <;> norm_num)
  have c4 := half 1 a4 (by rw [b4, w1, w3]; norm_num) ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
    (by rw [abs_of_pos] <;> norm_num)
  refine ⟨⟨c1.1, ?_⟩, ⟨c2.1, ?_⟩, ⟨c3.1, ?_⟩, ⟨c4.1, ?_⟩⟩
  · rw [c1.2]
  · rw [c2.2]; norm_num
  · rw [c3.2]; norm_num
  · rw [c4.2]

lemma cell_ok (l : Float64Val) : SubCellOk M (dat M l) := by
  obtain ⟨f1, v1⟩ := ex_ta M
  obtain ⟨f3, v3⟩ := ex_tb M
  obtain ⟨g1, w1⟩ := ex_ha M
  obtain ⟨g3, w3⟩ := ex_hb M
  obtain ⟨-, c2, -, c4⟩ := centres M
  refine ⟨⟨f1, f3, g1, g3, f1, g1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [dat]
  · rw [v1]; norm_num
  · rw [v3]; norm_num
  · rw [v1, v3]; norm_num
  · rw [w1]; norm_num
  · rw [w3]; norm_num
  · rw [w1, w3]; norm_num
  · rw [v1]; norm_num
  · rw [v1, c2.2]
  · rw [w1]; norm_num
  · rw [w1, c4.2]

/-! ## `coefs` -/

lemma val_zero_pair : ComplexF.val (float64Zero, float64Zero) = 0 := by apply Complex.ext <;> rfl

lemma cmod_zero : float64Zero ∈ cmod (float64Zero, float64Zero) := by
  intro _
  refine ⟨⟨trivial, trivial⟩, le_of_eq zero_val.symm, fun _ => ?_⟩
  rw [val_zero_pair, zero_val]; simp

lemma co_mem (l : Float64Val) : co M l ∈ coefs M (dat M l) := by
  unfold coefs
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each]
  refine ⟨fun _ _ _ _ => float64Zero, fun _ _ _ _ => cmod_zero, fun _ _ => float64Zero,
    fun _ _ => zero_sum M _, ?_⟩
  have f : (M.add_rn float64One (lit M (1 / 10 ^ 13))).IsFin :=
    (P_add M one_P (P_lit M (r := 1 / 10 ^ 13) (a := -44) (b := -43) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (by decide) (by decide) (by decide) (by decide)).1
  have z : ¬ IsZero float64One := fun h => by
    have := h.2; rw [val_float64One] at this; exact one_ne_zero this
  unfold co
  congr 1
  · funext _ _ _ _
    exact (mul_zero_left M f).symm
  · funext _ _
    exact (add_zero_right M (y := float64One) trivial).symm
  · funext h c k
    have e : M.add_rn ((dat M l).e h c) float64Zero = float64One := add_zero_right M (y := float64One) trivial
    refine (if_neg fun x => z ?_).symm
    have y := x.2
    rwa [e] at y

/-! ## Nodes and factors -/

/-- A node `c + h s` with `|s| ≤ 1` stays in `[c - h, c + h]` if `c`, `h` and the two ends are stored exactly. -/
lemma node_in {c h s : Float64Val} (cf : c.IsFin) (hf : h.IsFin) (sf : s.IsFin) (s1 : |s.val| ≤ 1)
    (h0 : 0 ≤ h.val) (lo : IsFloat64Unbounded (c.val - h.val)) (hi : IsFloat64Unbounded (c.val + h.val))
    (mh : IsFloat64Unbounded (-h.val)) (sz : |c.val| + h.val ≤ 10 ^ 30) :
    (M.add_rn c (M.mul_rn h s)).IsFin ∧ c.val - h.val ≤ (M.add_rn c (M.mul_rn h s)).val ∧
      (M.add_rn c (M.mul_rn h s)).val ≤ c.val + h.val := by
  have prod : |h.val * s.val| ≤ h.val := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_right h0 s1
  obtain ⟨mf, mv⟩ := mul_ok M hf sf (prod.trans (by linarith [abs_nonneg c.val]))
  have p := abs_le.1 prod
  have m1 := rn_mono M p.1
  have m2 := rn_mono M p.2
  rw [rn_of_unbounded M mh, ← mv] at m1
  rw [rn_of_unbounded M (isFloat64Unbounded_val hf), ← mv] at m2
  have mb : |(M.mul_rn h s).val| ≤ h.val := abs_le.2 ⟨m1, m2⟩
  obtain ⟨f, v⟩ := add_ok M cf mf ((abs_add_le _ _).trans (by linarith))
  refine ⟨f, ?_⟩
  have a1 := rn_mono M (show c.val - h.val ≤ c.val + (M.mul_rn h s).val by linarith)
  have a2 := rn_mono M (show c.val + (M.mul_rn h s).val ≤ c.val + h.val by linarith)
  rw [rn_of_unbounded M lo, ← v] at a1
  rw [rn_of_unbounded M hi, ← v] at a2
  exact ⟨a1, a2⟩

lemma t_node (l : Float64Val) {m : ℕ} {cz : Fin m → Float64Val} (h : ∀ i, (cz i).IsFin ∧ |(cz i).val| ≤ 1)
    (p : Fin m) : P (tNodes M (dat M l) cz p) (-2) 0 := by
  obtain ⟨⟨cf, cv⟩, ⟨hf, hv⟩, -, -⟩ := centres M
  unfold tNodes
  dsimp only [dat]
  obtain ⟨f, a, b⟩ := node_in M cf hf (h p).1 (h p).2 (by rw [hv]; norm_num)
    (by rw [cv, hv]; have := dyad1 (-2) (by norm_num); norm_num at this ⊢; exact this)
    (by
      rw [cv, hv]
      have := dyad 3 (-2) (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this)
    (by rw [hv]; have := dyad (-1) (-2) (by norm_num) (by norm_num); norm_num at this ⊢; exact this)
    (by rw [cv, hv, abs_of_pos] <;> norm_num)
  rw [cv, hv] at a b
  refine ⟨f, le_trans (by norm_num) a, le_trans b (by norm_num)⟩

/-- The nodes in `θ`: finite and in `[1/2, 3/2]`. -/
lemma h_node (l : Float64Val) {m : ℕ} {cz : Fin m → Float64Val} (h : ∀ i, (cz i).IsFin ∧ |(cz i).val| ≤ 1) :
    ∃ hn, hn ∈ hNodes M (dat M l) cz ∧ ∀ r, (hn r).IsFin ∧ 1 / 2 ≤ (hn r).val ∧ (hn r).val ≤ 3 / 2 := by
  obtain ⟨-, -, ⟨cf, cv⟩, ⟨hf, hv⟩⟩ := centres M
  set c := M.div_rn (M.add_rn (lit M (1 / 2)) (lit M (3 / 2))) (lit M 2) with hc
  set w := M.div_rn (M.sub_rn (lit M (3 / 2)) (lit M (1 / 2))) (lit M 2) with hw
  have nodes : ∀ r, (M.add_rn c (M.mul_rn w (cz r))).IsFin ∧ 1 / 2 ≤ (M.add_rn c (M.mul_rn w (cz r))).val ∧
      (M.add_rn c (M.mul_rn w (cz r))).val ≤ 3 / 2 := by
    intro r
    obtain ⟨f, a, b⟩ := node_in M cf hf (h r).1 (h r).2 (by rw [hv]; norm_num)
      (by rw [cv, hv]; have := dyad1 (-1) (by norm_num); norm_num at this ⊢; exact this)
      (by
        rw [cv, hv]
        have := dyad 3 (-1) (by norm_num) (by norm_num)
        norm_num at this ⊢; exact this)
      (by rw [hv]; have := dyad (-1) (-1) (by norm_num) (by norm_num); norm_num at this ⊢; exact this)
      (by rw [cv, hv, abs_of_pos] <;> norm_num)
    rw [cv, hv] at a b
    exact ⟨f, le_trans (by norm_num) a, le_trans b (by norm_num)⟩
  refine ⟨fun r => M.add_rn c (M.mul_rn w (cz r)), ?_, nodes⟩
  unfold hNodes
  rw [Prog.mem_each]
  intro r
  dsimp only [dat]
  rw [← hc, ← hw]
  obtain ⟨sf, sv⟩ := lit_small M (x := 1 / 10 ^ 300) (by
    rw [abs_of_pos (by positivity)]
    exact ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))).trans (by norm_num))
  have small : (lit M (1 / 10 ^ 300)).val ≤ 1 / 2 := by
    rw [sv]
    have h1 : (1 : ℝ) / 10 ^ 300 ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (300 : ℕ) ≠ 0)))
    have h2 := rn_mono M h1
    have d := dyad1 (-1) (by norm_num)
    have d' : IsFloat64Unbounded (1 / 2) := by norm_num at d ⊢; exact d
    rwa [rn_of_unbounded M d'] at h2
  refine ⟨⟨0, rfl⟩, Or.inr fun i => ?_⟩
  obtain ⟨p, hp, ep⟩ := exists_finite_of_isFin (nodes r).1
  obtain ⟨q, hq, eq⟩ := exists_finite_of_isFin sf
  have le : q ≤ p := by
    have a := (nodes r).2.1
    have b := small
    rw [ep] at a
    rw [eq] at b
    change (1 : ℝ) / 2 ≤ p at a
    change q ≤ (1 : ℝ) / 2 at b
    linarith
  fin_cases i
  · change Float64Val.le (M.add_rn c (M.mul_rn w (cz r))) (M.add_rn c (M.mul_rn w (cz r)))
    rw [ep]; exact le_refl p
  · change Float64Val.le (lit M (1 / 10 ^ 300)) (M.add_rn c (M.mul_rn w (cz r)))
    rw [ep, eq]; exact le

lemma libf_lit {ok : Prop} {e y : ℝ} (hok : ok) (he : u ≤ e) (hs : |y| ≤ 10 ^ 30) : lit M y ∈ libf ok e y := by
  obtain ⟨f, v⟩ := lit_small M hs
  intro _
  refine ⟨hok, fun h => ?_⟩
  rw [v]
  exact (rn_rel_err M h).trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))

lemma P_max1 {v : Float64Val} {a b : ℤ} (h : P v a b) (a0 : 0 ≤ a) (b0 : 0 ≤ b) : P (max1 v) 0 b := by
  unfold max1
  split_ifs
  · exact P_mono h a0 le_rfl
  · exact P_mono one_P le_rfl b0

lemma ru1_P : P (ru1 M) 0 1 := by
  obtain ⟨f, a, b⟩ := roundUp_ge M
  have u0 := u_pos
  have u1 := u_small
  refine ⟨f, ?_, ?_⟩
  · rw [zpow_zero]; linarith
  · rw [zpow_one]; norm_num at u1 ⊢; linarith

lemma cos_P (m : ℕ) (m2 : m = 33) : ∃ cv, cv ∈ mathCos M 4 m ∧ P cv (-1) 0 := by
  have pi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have pi4 : Real.pi ≤ 4 := Real.pi_le_four
  have a := P_lit M (r := Real.pi) (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith)
  have b := P_lit M (r := ((4 : ℕ) : ℝ)) (a := 2) (b := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have c := P_lit M (r := ((2 * m : ℕ) : ℝ)) (a := 6) (b := 7) (by norm_num) (by norm_num) (by norm_num)
    (by rw [m2]; norm_num) (by rw [m2]; norm_num)
  have th := P_div M (P_mul M a b (by decide) (by decide) (by decide)) c (by decide) (by decide)
    (by decide)
  unfold mathCos
  set t := M.div_rn (M.mul_rn (lit M Real.pi) (lit M ((4 : ℕ) : ℝ))) (lit M ((2 * m : ℕ) : ℝ)) with ht
  have t0 := val_nonneg th
  have t1 : t.val ≤ 1 / 4 := th.2.2.trans (by norm_num)
  have lo : 1 / 2 ≤ Real.cos t.val := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t.val)
    have h2 := pow_le_pow_left₀ t0 t1 2
    norm_num at h2 ⊢; linarith
  have hi := Real.cos_le_one t.val
  have s : |Real.cos t.val| ≤ 10 ^ 30 := (Real.abs_cos_le_one _).trans (by norm_num)
  refine ⟨lit M (Real.cos t.val), libf_lit M th.1 (by linarith [u_pos]) s,
    P_lit M (by norm_num) (by norm_num) (by norm_num) ?_ ?_⟩
  · norm_num at lo ⊢; exact lo
  · simpa using hi

lemma factors : ∃ zt zx, zt ∈ ezT M (dat M float64One) 4 4 ∧ zx ∈ ezX M 4 ∧ P zt 0 3 ∧ P zx 0 2 ∧
    (kappa M (dat M float64One) 4 4).val ≤ 1000001 / 10 ^ 12 := by
  obtain ⟨cv, hcv, c⟩ := cos_P M (nodeCount 4) rfl
  have l4 := P_lit M (r := 1 / 4) (a := -2) (b := -2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have l2 := P_lit M (r := 1 / 2) (a := -1) (b := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have two := P_lit M (r := 2) (a := 1) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have k64 := P_lit M (r := (((2 * 4) ^ 2 : ℕ) : ℝ)) (a := 6) (b := 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have small := P_lit M (r := 2 / 10 ^ 15) (a := -49) (b := -48) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have mt := P_max1 (P_div M one_P l4 (by decide) (by decide) (by decide)) (by norm_num) (by norm_num)
  have mx := P_max1 (P_div M two l2 (by decide) (by decide) (by decide)) (by norm_num) (by norm_num)
  have s1 := P_mul M k64 mt (by decide) (by decide) (by decide)
  have s2 := P_mul M k64 mx (by decide) (by decide) (by decide)
  have s := P_add M s1 s2 (by decide) (by decide) (by decide) (by decide)
  have kap : P (kappa M (dat M float64One) 4 4) (-43) (-39) := by
    have h := P_mul M small s (by decide) (by decide) (by decide)
    exact P_mono h (by decide) (by decide)
  have four := P_lit M (r := 4) (a := 2) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have i := P_add M one_P (P_mul M four kap (by decide) (by decide) (by decide)) (by decide)
    (by decide) (by decide) (by decide)
  have n := P_mul M (ru1_P M) i (by decide) (by decide) (by decide)
  have zt := P_div M n c (by decide) (by decide) (by decide)
  have zx := P_div M (ru1_P M) c (by decide) (by decide) (by decide)
  refine ⟨_, _, ?_, ?_, P_mono zt (by decide) (by decide), P_mono zx (by decide) (by decide),
    kap.2.2.trans (by norm_num)⟩
  · unfold ezT
    rw [Prog.mem_bind]
    exact ⟨cv, hcv, rfl⟩
  · unfold ezX
    rw [Prog.mem_bind]
    exact ⟨cv, hcv, rfl⟩

end bounds.second_model_suprema.SubCell.Ex
