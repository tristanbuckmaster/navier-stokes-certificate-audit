import Audit.bounds.SubCellSum

/-!
# `_sub_cell_suprema`, output (I): `g0` and `W_sup`

Page: `second_model_suprema.md`, steps 7 and 10. `g0` is `g0_low`. `W_sup` is the bound of the field times the
maximum of `t (1-t)` (`w_sup`).
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

variable {P : Proposals nh} {T : Tables} {C : Coefs nh nct ncx} {zt zx : Float64Val}
  {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
  {hn : Fin (nodeCount P.nx) → Float64Val} {L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)}
  {a : Fin nh → Fin 24 → ℝ → ℝ → ℂ}

/-! ## `g0` -/

/-- **`g0`**: the `weighted` sum of `bound_h['gradomega']` over the sampled labels equal to `(0,0)`. The label
`(0,0)` is always sampled when it is listed (lines 439-448), and no label is listed twice. -/
theorem g0_low (H : Run M D P T C zt zx czT czX hn L a) (many : nh ≤ 1200) {h0 : Fin nh} (b0 : D.beta h0 = (0, 0))
    {g0 : Float64Val} (hg : g0 ∈ weighted M D {h0} (fun h => (L h).boundH 3)) (fin : g0.IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
      Real.sqrt (∑ i, ‖a h0 (comp 3 i) ξ η‖ ^ 2) ≤ g0.val := by
  intro ξ hξ η hη
  have u0 := u_pos
  have u1 := u_small
  obtain ⟨fb, g00, low⟩ := weighted_low M D many {h0} (fun h _ => (nn_label M D H h 3).2.2) hg fin
  rw [Finset.sum_singleton] at low
  have w : (weight D h0).val = 1 := by unfold weight; rw [if_pos b0, val_float64One]
  rw [w, one_mul] at low
  have lb := label_bound M D H.ok (h := h0) H.nt0 H.nt1 H.nx0 H.nx1 H.hzt H.hzx H.testT H.testX H.testK H.hct
    H.hcx H.hhn (H.hL h0) (a h0) (H.step1t h0) (H.step1x h0) (H.step4 h0) (H.noloss h0) 3
    (fb h0 (Finset.mem_singleton_self _)) ξ hξ η hη
  set N := Real.sqrt (∑ i, ‖a h0 (comp 3 i) ξ η‖ ^ 2)
  have N0 : 0 ≤ N := Real.sqrt_nonneg _
  refine le_trans ?_ low
  have h1 := mul_le_mul_of_nonneg_left lb (show 0 ≤ 1 - 1201 * u by norm_num at u1 ⊢; linarith)
  refine le_trans ?_ h1
  rw [← mul_assoc]
  refine le_mul_of_one_le_left N0 ?_
  have us : u ≤ 2 / 10 ^ 16 := by rw [u_eq]; norm_num
  nlinarith

#print axioms g0_low

/-! ## `W_sup` -/

/-- `max(u, v)` of Python. -/
noncomputable def pyMax (x y : Float64Val) : Float64Val :=
  open Classical in if Float64Val.lt x y then y else x

/-- `sub_max(lambda t: t * (1 - t), .5)`, lines 671-678, for one sub-cell. -/
noncomputable def w1 (ta tb : Float64Val) : Float64Val :=
  open Classical in
  let g := fun t : Float64Val => M.mul_rn t (M.sub_rn float64One t)
  let c := if ta.val < 1 / 2 ∧ 1 / 2 < tb.val then g (lit M (1 / 2)) else float64Zero
  M.mul_rn (pyMax (pyMax (g ta) (g tb)) c) (ru1 M)

/-- `w1` is not below `t (1 - t)` on the sub-cell. -/
lemma w1_low (ok : SubCellOk M D) : (w1 M D.ta D.tb).IsFin ∧
    ∀ t ∈ Set.Icc D.ta.val D.tb.val, t * (1 - t) ≤ (w1 M D.ta D.tb).val := by
  have u0 := u_pos
  have u1 := u_small
  have c0 := one_sub_u_nonneg
  obtain ⟨taf, tbf, -, -, -, -⟩ := ok.fin
  have ta0 := ok.ta0
  have tb1 := ok.tb1
  have wide := ok.wideT
  set g := fun t : Float64Val => M.mul_rn t (M.sub_rn float64One t) with hg
  -- one value of g
  have gv : ∀ t : Float64Val, t.IsFin → 0 ≤ t.val → t.val ≤ 1 →
      (g t).IsFin ∧ 0 ≤ (g t).val ∧ (g t).val ≤ 2 ∧
        (1 / 10 ^ 8 ≤ t.val * (1 - t.val) → (1 - 3 * u) * (t.val * (1 - t.val)) ≤ (g t).val) := by
    intro t tf t0 t1
    obtain ⟨sf, sv⟩ := sub_ok M (a := float64One) (b := t) trivial tf (by
      rw [val_float64One, abs_of_nonneg (by linarith)]
      exact le_trans (by linarith : 1 - t.val ≤ 2) (by norm_num))
    rw [val_float64One] at sv
    have s0 : 0 ≤ (M.sub_rn float64One t).val := by rw [sv]; exact rn_nonneg M (by linarith)
    have s1 : (M.sub_rn float64One t).val ≤ 1 := by
      rw [sv]
      exact rn_le_of_le M isFloat64Unbounded_one (by linarith)
    have prod0 : 0 ≤ t.val * (M.sub_rn float64One t).val := mul_nonneg t0 s0
    have prod1 : t.val * (M.sub_rn float64One t).val ≤ 1 := mul_le_one₀ t1 s0 s1
    obtain ⟨pf, pv⟩ := mul_ok M tf sf (by
      rw [abs_of_nonneg prod0]; exact prod1.trans (by norm_num))
    refine ⟨pf, by rw [hg]; dsimp only; rw [pv]; exact rn_nonneg M prod0, ?_, fun big => ?_⟩
    · rw [hg]; dsimp only; rw [pv]
      exact (rn_le_of_le M isFloat64Unbounded_one prod1).trans one_le_two
    · rw [hg]; dsimp only; rw [pv]
      have sl : (1 - u) * (1 - t.val) ≤ (M.sub_rn float64One t).val := by
        have h := rn_add_ge M (a := 1) (b := -t.val) isFloat64Unbounded_one (unbounded_neg (isFloat64Unbounded_val tf))
          (by linarith)
        rw [sv, sub_eq_add_neg]; exact h
      have prod2 : (1 - u) * (t.val * (1 - t.val)) ≤ t.val * (M.sub_rn float64One t).val := by
        have := mul_le_mul_of_nonneg_left sl t0
        exact le_trans (le_of_eq (by ring)) this
      have big2 : 1 / 10 ^ 300 ≤ t.val * (M.sub_rn float64One t).val := by
        refine le_trans ?_ prod2
        have h := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - u by norm_num at u1 ⊢; linarith) big (by positivity) c0
        refine le_trans ?_ h
        have : (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 9 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        exact this.trans (by norm_num)
      have r := (rn_two M big2).1
      refine le_trans ?_ r
      have h := mul_le_mul_of_nonneg_left prod2 c0
      refine le_trans ?_ h
      rw [← mul_assoc (1 - u) (1 - u)]
      refine mul_le_mul_of_nonneg_right ?_ (le_trans (by positivity) big)
      have : 0 ≤ u * u := mul_nonneg u0.le u0.le
      nlinarith
  have half : (lit M (1 / 2)).IsFin ∧ (lit M (1 / 2)).val = 1 / 2 := by
    obtain ⟨f, v⟩ := lit_small M (x := 1 / 2) (by rw [abs_of_nonneg (by positivity)]; norm_num)
    refine ⟨f, by rw [v, rn_of_unbounded M]; exact ⟨1, -1, by norm_num, by norm_num, by norm_num⟩⟩
  have tab : D.ta.val ≤ D.tb.val := by
    have : (0 : ℝ) ≤ 125 / 10 ^ 9 := by norm_num
    linarith
  have va := gv D.ta taf ta0 (tab.trans tb1)
  have vb := gv D.tb tbf (ta0.trans tab) tb1
  have vh := gv (lit M (1 / 2)) half.1 (by rw [half.2]; norm_num) (by rw [half.2]; norm_num)
  classical
  set c := if D.ta.val < 1 / 2 ∧ 1 / 2 < D.tb.val then g (lit M (1 / 2)) else float64Zero with hc
  have cv : c.IsFin ∧ 0 ≤ c.val ∧ c.val ≤ 2 := by
    rw [hc]; split_ifs
    · exact ⟨vh.1, vh.2.1, vh.2.2.1⟩
    · exact ⟨trivial, le_rfl, by change (0 : ℝ) ≤ 2; norm_num⟩
  have pm : ∀ x y : Float64Val, x.IsFin → y.IsFin → (pyMax x y).IsFin ∧ x.val ≤ (pyMax x y).val ∧
      y.val ≤ (pyMax x y).val ∧ (pyMax x y = x ∨ pyMax x y = y) := by
    intro x y xf yf
    obtain ⟨p, hp, ex⟩ := exists_finite_of_isFin xf
    obtain ⟨q, hq, ey⟩ := exists_finite_of_isFin yf
    unfold pyMax
    split_ifs with h
    · refine ⟨yf, ?_, le_rfl, Or.inr rfl⟩
      rw [ex, ey] at h ⊢
      exact le_of_lt h
    · refine ⟨xf, le_rfl, ?_, Or.inl rfl⟩
      rw [ex, ey] at h ⊢
      exact not_lt.1 h
  obtain ⟨m1f, m1a, m1b, m1e⟩ := pm (g D.ta) (g D.tb) va.1 vb.1
  obtain ⟨m2f, m2a, m2b, m2e⟩ := pm _ c m1f cv.1
  set m := pyMax (pyMax (g D.ta) (g D.tb)) c with hm
  have m12 : (pyMax (g D.ta) (g D.tb)).val ≤ 2 := by
    rcases m1e with e | e <;> rw [e]
    · exact va.2.2.1
    · exact vb.2.2.1
  have mle : m.val ≤ 2 := by
    rcases m2e with e | e <;> rw [e]
    · exact m12
    · exact cv.2.2
  have m0 : 0 ≤ m.val := le_trans va.2.1 (le_trans m1a m2a)
  obtain ⟨ruf, rlo, rhi⟩ := roundUp_ge M
  have ru0 : 0 ≤ (ru1 M).val := le_trans (by positivity) rlo
  obtain ⟨wf, wv⟩ := mul_ok M (a := m) (b := ru1 M) m2f ruf (by
    rw [abs_of_nonneg (mul_nonneg m0 ru0)]
    have h3 : (ru1 M).val ≤ 2 := by
      refine rhi.trans ?_
      norm_num at u1 ⊢; linarith
    exact (mul_le_mul mle h3 ru0 (by norm_num)).trans (by norm_num))
  have ew : w1 M D.ta D.tb = M.mul_rn m (ru1 M) := rfl
  rw [ew]
  refine ⟨wf, fun t ht => ?_⟩
  obtain ⟨t1, t2⟩ := ht
  -- a candidate that is not below t (1-t) and not tiny
  have cand : ∃ s : Float64Val, (s = D.ta ∨ s = D.tb ∨ (s = lit M (1 / 2) ∧ D.ta.val < 1 / 2 ∧ 1 / 2 < D.tb.val)) ∧
      t * (1 - t) ≤ s.val * (1 - s.val) ∧ 1 / 10 ^ 8 ≤ s.val * (1 - s.val) := by
    set r := (D.tb.val - D.ta.val) / 2 with hr
    set md := (D.ta.val + D.tb.val) / 2 with hmd
    have midbig : 1 / 10 ^ 8 ≤ md * (1 - md) := by
      have h1 : 125 / 10 ^ 9 ≤ md := by rw [hmd]; linarith
      have h2 : 125 / 10 ^ 9 ≤ 1 - md := by rw [hmd]; linarith
      rcases le_total md (1 / 2) with h | h
      · have := mul_le_mul h1 (show 1 / 2 ≤ 1 - md by linarith) (by norm_num) (le_trans (by norm_num) h1)
        exact le_trans (by norm_num) this
      · have := mul_le_mul h h2 (by norm_num) (le_trans (by norm_num) h)
        exact le_trans (by norm_num) this
    have mono : ∀ x y : ℝ, x ≤ y → x + y ≤ 1 → x * (1 - x) ≤ y * (1 - y) := by
      intro x y h1 h2
      have := mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ 1 - x - y by linarith)
      nlinarith
    have mono2 : ∀ x y : ℝ, x ≤ y → 1 ≤ x + y → y * (1 - y) ≤ x * (1 - x) := by
      intro x y h1 h2
      have := mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ x + y - 1 by linarith)
      nlinarith
    have m1' : D.ta.val ≤ md := by rw [hmd]; linarith
    have m2' : md ≤ D.tb.val := by rw [hmd]; linarith
    by_cases hb : D.tb.val ≤ 1 / 2
    · refine ⟨D.tb, Or.inr (Or.inl rfl), mono t _ t2 (by linarith), le_trans midbig (mono md _ m2' ?_)⟩
      linarith
    by_cases ha : 1 / 2 ≤ D.ta.val
    · refine ⟨D.ta, Or.inl rfl, mono2 _ t t1 (by linarith), le_trans midbig (mono2 _ md m1' ?_)⟩
      linarith
    refine ⟨lit M (1 / 2), Or.inr (Or.inr ⟨rfl, not_le.1 ha, not_le.1 hb⟩), ?_, ?_⟩
    · rw [half.2]
      nlinarith [sq_nonneg (t - 1 / 2)]
    · rw [half.2]; norm_num
  obtain ⟨s, hs, ts, sbig⟩ := cand
  have sm : (1 - 3 * u) * (s.val * (1 - s.val)) ≤ m.val := by
    rcases hs with rfl | rfl | ⟨rfl, ha, hb⟩
    · exact (va.2.2.2 sbig).trans (le_trans m1a m2a)
    · exact (vb.2.2.2 sbig).trans (le_trans m1b m2a)
    · have ec : c = g (lit M (1 / 2)) := by rw [hc, if_pos ⟨ha, hb⟩]
      refine (vh.2.2.2 sbig).trans (le_trans (le_of_eq ?_) m2b)
      rw [ec]
  set X := s.val * (1 - s.val) with hX
  have X0 : 0 ≤ X := le_trans (by positivity) sbig
  have prodlow : (1 - 3 * u) * (1 + 9000 * u) * X ≤ m.val * (ru1 M).val := by
    have h := mul_le_mul sm rlo (by positivity) m0
    exact le_trans (le_of_eq (by ring)) h
  have big : 1 / 10 ^ 300 ≤ m.val * (ru1 M).val := by
    refine le_trans ?_ prodlow
    have c : (1 : ℝ) / 2 ≤ (1 - 3 * u) * (1 + 9000 * u) := by
      have us : u ≤ 2 / 10 ^ 16 := by rw [u_eq]; norm_num
      nlinarith
    have h := mul_le_mul c sbig (by positivity) (le_trans (by norm_num) c)
    refine le_trans ?_ h
    have : (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 9 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact this.trans (by norm_num)
  have r := (rn_two M big).1
  rw [← wv] at r
  refine ts.trans (le_trans ?_ r)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left prodlow c0)
  rw [← mul_assoc]
  refine le_mul_of_one_le_left X0 ?_
  have us : u ≤ 2 / 10 ^ 16 := by rw [u_eq]; norm_num
  have h1 : 1 + 8000 * u ≤ (1 - 3 * u) * (1 + 9000 * u) := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 c0)
  nlinarith

/-- **`W_sup`** is the bound of the field times `w1`, with `3000 u` left. -/
theorem w_sup_low (ok : SubCellOk M D) {fb : Float64Val} {N : ℝ → ℝ} (N0 : ∀ t, 0 ≤ N t)
    (field_ok : fb.IsFin → ∀ t ∈ Set.Icc D.ta.val D.tb.val, (1 + 4000 * u) * N t ≤ fb.val)
    (kept : Kept (fb.val * (w1 M D.ta D.tb).val)) (fin : (M.mul_rn fb (w1 M D.ta D.tb)).IsFin) :
    ∀ t ∈ Set.Icc D.ta.val D.tb.val,
      (1 + 3000 * u) * (t * (1 - t) * N t) ≤ (M.mul_rn fb (w1 M D.ta D.tb)).val := by
  intro t ht
  have u0 := u_pos
  have u1 := u_small
  obtain ⟨fbf, -⟩ := mul_rn_isFin_args M fin
  have h := field_ok fbf t ht
  obtain ⟨wf, wl⟩ := w1_low M D ok
  have tt := wl t ht
  have t0 : 0 ≤ t := le_trans ok.ta0 ht.1
  have t1 : t ≤ 1 := le_trans ht.2 ok.tb1
  have ts0 : 0 ≤ t * (1 - t) := mul_nonneg t0 (by linarith)
  have w0 : 0 ≤ (w1 M D.ta D.tb).val := le_trans ts0 tt
  have fb0 : 0 ≤ fb.val := le_trans (mul_nonneg (by positivity) (N0 t)) h
  rw [mul_rn_val M fin]
  refine le_trans ?_ (rn_ge_kept M kept (mul_nonneg fb0 w0))
  have p := mul_le_mul h tt ts0 fb0
  have q := mul_le_mul_of_nonneg_left p one_sub_u_nonneg
  refine le_trans ?_ q
  have us : u ≤ 2 / 10 ^ 16 := by rw [u_eq]; norm_num
  have one : 1 + 3000 * u ≤ (1 - u) * (1 + 4000 * u) := by nlinarith
  have X0 : 0 ≤ t * (1 - t) * N t := mul_nonneg ts0 (N0 t)
  exact (mul_le_mul_of_nonneg_right one X0).trans (le_of_eq (by ring))

/-- **`W_sup`** is the bound of the field times `w1`. -/
theorem w_sup (ok : SubCellOk M D) {fb : Float64Val} {N : ℝ → ℝ} (N0 : ∀ t, 0 ≤ N t)
    (field_ok : fb.IsFin → ∀ t ∈ Set.Icc D.ta.val D.tb.val, (1 + 4000 * u) * N t ≤ fb.val)
    (kept : Kept (fb.val * (w1 M D.ta D.tb).val)) (fin : (M.mul_rn fb (w1 M D.ta D.tb)).IsFin) :
    ∀ t ∈ Set.Icc D.ta.val D.tb.val, t * (1 - t) * N t ≤ (M.mul_rn fb (w1 M D.ta D.tb)).val := by
  intro t ht
  refine le_trans (le_mul_of_one_le_left ?_ ?_) (w_sup_low M D ok N0 field_ok kept fin t ht)
  · exact mul_nonneg (mul_nonneg (ok.ta0.trans ht.1) (by linarith [ht.2, ok.tb1])) (N0 t)
  · have := u_pos; linarith

#print axioms w_sup

end bounds.second_model_suprema.SubCell
