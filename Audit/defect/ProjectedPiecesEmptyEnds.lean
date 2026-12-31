import Audit.defect.ProjectedPiecesCandidate

/-!
# `defect/projected.py`, `ring_pieces`: the two ends of an interval that is empty at its middle

Lemmas for `empty_area` (`ProjectedPiecesEmpty.lean`); page `projected.md`, `ring_pieces`, *Why*, step 5.
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory

namespace defect.projected.Pieces

/-- A side at a mark: `+∞` in the two exceptional cases, else within `7u` of the exact value. -/
lemma side_at (M : ArithModel) {H} (hH : HostOk H) (s : Side) (ss : RadOk s.v) (t : Float64Val) (mt : MarkOk t) :
    (edge M H s t.val = .posInf ∧ ((s.kind = .rho ∧ t.val = 0) ∨ (s.kind = .zed ∧ Real.cos t.val ≤ 2 / 10 ^ 15))) ∨
    ((edge M H s t.val).IsFin ∧ (1 - 7 * u) * sv s (min t.val (π / 2)) ≤ (edge M H s t.val).val ∧
      (edge M H s t.val).val ≤ (1 + 7 * u) * sv s (min t.val (π / 2)) ∧ 0 ≤ sv s (min t.val (π / 2)) ∧
      (edge M H s t.val).val ≤ 10 ^ 250 ∧ (s.kind = .rho → 0 < t.val) ∧ (s.kind = .zed → t.val < π / 2)) :=
  edge_spec M hH s ss t.val mt.low mt.small

/-- The far end `a` of the interval, and what holds there. -/
lemma far_end (M : ArithModel) {H} (hH : HostOk H) {B} (hB : BoxOk B) {lo hi : Side} (lok : RadOk lo.v)
    (hok : RadOk hi.v) {t0 t1 : Float64Val} (m0 : MarkOk t0) (m1 : MarkOk t1) {c : ℝ} (c0 : 0 < c)
    (c_pi : c ≤ π / 2 - 37 * u) (t0c : t0.val ≤ c) (cb : c ≤ min t1.val (π / 2)) (t1pos : 0 < t1.val)
    (ends : ∀ e, e = t0 ∨ e = t1 → (edge M H hi e.val).le (M.add_rn (edge M H lo e.val) (margin M H B)))
    (kinds : (lo.kind ≠ .rho ∧ hi.kind ≠ .zed) ∨ (lo.kind ≠ .zed ∧ hi.kind ≠ .rho)) :
    ∃ (a : Float64Val) (a' : ℝ), (a = t0 ∨ a = t1) ∧ a' = min a.val (π / 2) ∧ MarkOk a ∧
      (edge M H lo a.val).IsFin ∧ (edge M H hi a.val).IsFin ∧ sv hi c ≤ sv hi a' ∧
      (∀ θ ∈ Set.Ioo t0.val (min t1.val (π / 2)), sv lo a' ≤ sv lo θ) ∧
      ((a = t0 ∧ (∀ θ ∈ Set.Ioo t0.val c, sv hi θ - sv lo θ ≤ sv hi a' - sv lo a') ∧
          (∀ θ ∈ Set.Ioo c (min t1.val (π / 2)), sv hi θ - sv lo θ ≤ sv hi c - sv lo c)) ∨
        (a = t1 ∧ (∀ θ ∈ Set.Ioo c (min t1.val (π / 2)), sv hi θ - sv lo θ ≤ sv hi a' - sv lo a') ∧
          (∀ θ ∈ Set.Ioo t0.val c, sv hi θ - sv lo θ ≤ sv hi c - sv lo c))) := by
  have hu := u_nonneg
  have hu1 := u_hi
  have F0 := far_nonneg B
  obtain ⟨mf, mm0, mm1⟩ := margin_spec M hH hB
  have mle := margin_le_one M hH hB
  have pi3 := Real.pi_gt_three
  have c_half : c < π / 2 := by
    have : 0 < 37 * u := mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) u_lo)
    linarith
  have lv := lok.nonneg
  have hv := hok.nonneg
  have t00 := m0.nonneg
  have cos_t0 : 2 / 10 ^ 15 < Real.cos t0.val := cos_low t00 (by linarith)
  set b : ℝ := min t1.val (π / 2) with hbdef
  have bpi : b ≤ π / 2 := min_le_right _ _
  have bt : b ≤ t1.val := min_le_left _ _
  have at_t : ∀ (s : Side), RadOk s.v → ∀ t : Float64Val, MarkOk t → _ := fun s ss t mt => side_at M hH s ss t mt
  have lower_fin : ∀ t : Float64Val, MarkOk t → (lo.kind = .rho → t.val ≠ 0) →
      (lo.kind = .zed → 2 / 10 ^ 15 < Real.cos t.val) → (edge M H lo t.val).IsFin := by
    intro t mt n1 n2
    rcases at_t lo lok t mt with ⟨-, ⟨k, z⟩ | ⟨k, z⟩⟩ | h
    · exact absurd z (n1 k)
    · exact absurd z (not_le.2 (n2 k))
    · exact h.1
  rcases kinds with ⟨klo, khi⟩ | ⟨klo, khi⟩
  · have a'0 : min t0.val (π / 2) = t0.val := min_eq_left (by linarith)
    have lf : (edge M H lo t0.val).IsFin := lower_fin t0 m0 (fun k => absurd k klo) (fun _ => cos_t0)
    have hf0 : (edge M H hi t0.val).IsFin := by
      rcases at_t hi hok t0 m0 with ⟨e, ⟨k, z⟩ | ⟨k, -⟩⟩ | h
      · have test := ends t0 (Or.inl rfl)
        have l1 : (edge M H lo t0.val).val ≤ 10 ^ 250 ∧ 0 ≤ (edge M H lo t0.val).val := by
          rcases at_t lo lok t0 m0 with ⟨e', -⟩ | h'
          · rw [e'] at lf; exact lf.elim
          · refine ⟨h'.2.2.2.2.1, le_trans (mul_nonneg ?_ h'.2.2.2.1) h'.2.1⟩
            have k' : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
            linarith
        rw [e] at test
        exact absurd test (not_posInf_le (add_held M lf mf l1.2 l1.1 mm0 mle).1)
      · exact absurd k khi
      · exact h.1
    have rho0 : hi.kind = .rho → 0 < t0.val := by
      intro k
      rcases at_t hi hok t0 m0 with ⟨e, -⟩ | h
      · rw [e] at hf0; exact hf0.elim
      · exact h.2.2.2.2.2.1 k
    have hanti : ∀ x y : ℝ, t0.val ≤ x → x ≤ y → y ≤ π / 2 → sv hi y ≤ sv hi x := fun x y p q r =>
      sv_anti hi khi hv (fun k => lt_of_lt_of_le (rho0 k) p) q r
    have lmono : ∀ x y : ℝ, t0.val ≤ x → x ≤ y → y < π / 2 → sv lo x ≤ sv lo y := fun x y p q r =>
      sv_mono lo klo lv (t00.trans p) q fun _ => r
    refine ⟨t0, t0.val, Or.inl rfl, a'0.symm, m0, lf, hf0, hanti _ _ le_rfl t0c c_half.le, ?_, Or.inl
      ⟨rfl, ?_, ?_⟩⟩
    · exact fun θ h => lmono _ _ le_rfl h.1.le (lt_of_lt_of_le h.2 bpi)
    · intro θ h
      have θh : θ < π / 2 := lt_trans h.2 c_half
      exact sub_le_sub (hanti _ _ le_rfl h.1.le θh.le) (lmono _ _ le_rfl h.1.le θh)
    · intro θ h
      have θh : θ < π / 2 := lt_of_lt_of_le h.2 bpi
      exact sub_le_sub (hanti _ _ t0c h.1.le θh.le) (lmono _ _ t0c h.1.le θh)
  · have lf : (edge M H lo t1.val).IsFin :=
      lower_fin t1 m1 (fun _ => t1pos.ne') (fun k => absurd k klo)
    have hf1 : (edge M H hi t1.val).IsFin := by
      rcases at_t hi hok t1 m1 with ⟨e, ⟨k, -⟩ | ⟨k, z⟩⟩ | h
      · exact absurd k khi
      · have test := ends t1 (Or.inr rfl)
        have l1 : (edge M H lo t1.val).val ≤ 10 ^ 250 ∧ 0 ≤ (edge M H lo t1.val).val := by
          rcases at_t lo lok t1 m1 with ⟨e', -⟩ | h'
          · rw [e'] at lf; exact lf.elim
          · refine ⟨h'.2.2.2.2.1, le_trans (mul_nonneg ?_ h'.2.2.2.1) h'.2.1⟩
            have k' : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
            linarith
        rw [e] at test
        exact absurd test (not_posInf_le (add_held M lf mf l1.2 l1.1 mm0 mle).1)
      · exact h.1
    have zed1 : hi.kind = .zed → b < π / 2 := by
      intro k
      rcases at_t hi hok t1 m1 with ⟨e, -⟩ | h
      · rw [e] at hf1; exact hf1.elim
      · exact lt_of_le_of_lt bt (h.2.2.2.2.2.2 k)
    have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ b → sv hi x ≤ sv hi y := fun x y p q r =>
      sv_mono hi khi hv p q fun k => lt_of_le_of_lt r (zed1 k)
    have lanti : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ π / 2 → sv lo y ≤ sv lo x := fun x y p q r =>
      sv_anti lo klo lv (fun _ => p) q r
    refine ⟨t1, b, Or.inr rfl, rfl, m1, lf, hf1, hmono _ _ c0.le cb le_rfl, ?_, Or.inr ⟨rfl, ?_, ?_⟩⟩
    · exact fun θ h => lanti _ _ (lt_of_le_of_lt t00 h.1) h.2.le bpi
    · intro θ h
      have θ0 : 0 < θ := lt_trans c0 h.1
      exact sub_le_sub (hmono _ _ θ0.le h.2.le le_rfl) (lanti _ _ θ0 h.2.le bpi)
    · intro θ h
      have θ0 : 0 < θ := lt_of_le_of_lt t00 h.1
      exact sub_le_sub (hmono _ _ θ0.le h.2.le cb) (lanti _ _ θ0 h.2.le c_half.le)

/-- The differences of the two sides at both ends are finite or `-∞`. -/
lemma end_fin (M : ArithModel) {H} (hH : HostOk H) {B} (hB : BoxOk B) {lo hi : Side} (lok : RadOk lo.v)
    (hok : RadOk hi.v) {t0 t1 : Float64Val} (m0 : MarkOk t0) (m1 : MarkOk t1)
    (cos_t0 : 2 / 10 ^ 15 < Real.cos t0.val) (t1pos : 0 < t1.val)
    (ends : ∀ e, e = t0 ∨ e = t1 → (edge M H hi e.val).le (M.add_rn (edge M H lo e.val) (margin M H B)))
    (kinds : (lo.kind ≠ .rho ∧ hi.kind ≠ .zed) ∨ (lo.kind ≠ .zed ∧ hi.kind ≠ .rho))
    {a : Float64Val} (att : a = t0 ∨ a = t1) (haf : (edge M H hi a.val).IsFin) :
    ∀ t : Float64Val, t = t0 ∨ t = t1 → FinNeg (M.sub_rn (edge M H hi t.val) (edge M H lo t.val)) := by
  have hu := u_nonneg
  have hu1 := u_hi
  have F0 := far_nonneg B
  obtain ⟨mf, mm0, mm1⟩ := margin_spec M hH hB
  have mle := margin_le_one M hH hB
  have pi3 := Real.pi_gt_three
  have at_t : ∀ (s : Side), RadOk s.v → ∀ t : Float64Val, MarkOk t → _ := fun s ss t mt => side_at M hH s ss t mt
  have lower_fin : ∀ t : Float64Val, MarkOk t → (lo.kind = .rho → t.val ≠ 0) →
      (lo.kind = .zed → 2 / 10 ^ 15 < Real.cos t.val) → (edge M H lo t.val).IsFin := by
    intro t mt n1 n2
    rcases at_t lo lok t mt with ⟨-, ⟨k, z⟩ | ⟨k, z⟩⟩ | h
    · exact absurd z (n1 k)
    · exact absurd z (not_le.2 (n2 k))
    · exact h.1
  intro t tt
  have mt : MarkOk t := by rcases tt with rfl | rfl; exacts [m0, m1]
  have hf : (edge M H hi t.val).IsFin := by
    by_cases ta : t = a
    · rw [ta]; exact haf
    rcases att with ea | ea
    · -- the other end is `t1`
      have te : t = t1 := by
        rcases tt with h | h
        · exact absurd (h.trans ea.symm) ta
        · exact h
      have khi : hi.kind ≠ .zed ∨ (edge M H lo t.val).IsFin := by
        rcases kinds with ⟨-, k⟩ | ⟨k, -⟩
        · exact Or.inl k
        · exact Or.inr (by rw [te]; exact lower_fin t1 m1 (fun _ => t1pos.ne') (fun x => absurd x k))
      rcases at_t hi hok t mt with ⟨e, ⟨k, z⟩ | ⟨k, z⟩⟩ | h
      · rw [te] at z
        exact absurd z t1pos.ne'
      · have lf : (edge M H lo t.val).IsFin := by
          rcases khi with x | x
          · exact absurd k x
          · exact x
        have test := ends t tt
        have l1 : (edge M H lo t.val).val ≤ 10 ^ 250 ∧ 0 ≤ (edge M H lo t.val).val := by
          rcases at_t lo lok t mt with ⟨e', -⟩ | h'
          · rw [e'] at lf; exact lf.elim
          · refine ⟨h'.2.2.2.2.1, le_trans (mul_nonneg ?_ h'.2.2.2.1) h'.2.1⟩
            have k' : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
            linarith
        rw [e] at test
        exact absurd test (not_posInf_le (add_held M lf mf l1.2 l1.1 mm0 mle).1)
      · exact h.1
    · have te : t = t0 := by
        rcases tt with h | h
        · exact h
        · exact absurd (h.trans ea.symm) ta
      rcases at_t hi hok t mt with ⟨e, ⟨k, z⟩ | ⟨-, z⟩⟩ | h
      · have lf : (edge M H lo t.val).IsFin := by
          rw [te]
          refine lower_fin t0 m0 (fun x => ?_) (fun _ => cos_t0)
          rcases kinds with ⟨y, -⟩ | ⟨-, y⟩
          · exact absurd x y
          · exact absurd k y
        have test := ends t tt
        have l1 : (edge M H lo t.val).val ≤ 10 ^ 250 ∧ 0 ≤ (edge M H lo t.val).val := by
          rcases at_t lo lok t mt with ⟨e', -⟩ | h'
          · rw [e'] at lf; exact lf.elim
          · refine ⟨h'.2.2.2.2.1, le_trans (mul_nonneg ?_ h'.2.2.2.1) h'.2.1⟩
            have k' : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
            linarith
        rw [e] at test
        exact absurd test (not_posInf_le (add_held M lf mf l1.2 l1.1 mm0 mle).1)
      · rw [te] at z
        exact absurd z (not_le.2 cos_t0)
      · exact h.1
  rcases at_t lo lok t mt with ⟨e, -⟩ | h
  · exact Or.inr (by rw [e, sub_posInf_right M hf])
  · refine Or.inl ?_
    have e := sub_lit M hf h.1
    rw [e]
    refine (litv M ?_).1
    have hub : |(edge M H hi t.val).val| ≤ 10 ^ 250 := by
      rcases at_t hi hok t mt with ⟨e', -⟩ | h'
      · rw [e'] at hf; exact hf.elim
      · rw [abs_of_nonneg (le_trans (mul_nonneg (by
          have k' : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
          linarith) h'.2.2.2.1) h'.2.1)]
        exact h'.2.2.2.2.1
    have lub : |(edge M H lo t.val).val| ≤ 10 ^ 250 := by
      rw [abs_of_nonneg (le_trans (mul_nonneg (by
        have k' : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
        linarith) h.2.2.2.1) h.2.1)]
      exact h.2.2.2.2.1
    refine (abs_sub _ _).trans ((add_le_add hub lub).trans ?_)
    calc (10 : ℝ) ^ 250 + 10 ^ 250 ≤ 10 ^ 250 * 10 := by
          have : (0 : ℝ) ≤ 10 ^ 250 := by positivity
          linarith
      _ = 10 ^ 251 := (pow_succ _ _).symm
      _ ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- The number `gap` of line 118: finite, `≥ 0`, and not below the difference at the far end. -/
lemma gap_facts (M : ArithModel) {H} (hH : HostOk H) {lo hi : Side} (lok : RadOk lo.v) (hok : RadOk hi.v)
    {t0 t1 a : Float64Val} (ma : MarkOk a) (att : a = t0 ∨ a = t1) (laf : (edge M H lo a.val).IsFin)
    (haf : (edge M H hi a.val).IsFin)
    (efin : ∀ t : Float64Val, t = t0 ∨ t = t1 → FinNeg (M.sub_rn (edge M H hi t.val) (edge M H lo t.val)))
    {a' : ℝ} (va : (1 - 7 * u) * sv lo a' ≤ (edge M H lo a.val).val ∧
      (edge M H lo a.val).val ≤ (1 + 7 * u) * sv lo a' ∧ 0 ≤ sv lo a' ∧ (edge M H lo a.val).val ≤ 10 ^ 250) :
    (gap M H lo hi t0 t1).IsFin ∧ 0 ≤ (gap M H lo hi t0 t1).val ∧
      (M.sub_rn (edge M H hi a.val) (edge M H lo a.val)).val ≤ (gap M H lo hi t0 t1).val := by
  have hu := u_nonneg
  have hu1 := u_hi
  have at_t : ∀ (s : Side), RadOk s.v → ∀ t : Float64Val, MarkOk t → _ := fun s ss t mt => side_at M hH s ss t mt
  have zfin : float64Zero.IsFin := isFin_float64Zero
  have p1 := pymax_spec (efin t0 (Or.inl rfl)) (efin t1 (Or.inr rfl))
  have p2 := pymax_spec p1.1 (Or.inl zfin)
  have gf : (gap M H lo hi t0 t1).IsFin := (p2.2.2 zfin).1
  have g0 : 0 ≤ (gap M H lo hi t0 t1).val := by
    have := (p2.2.2 zfin).2
    rwa [val_float64Zero] at this
  have gap_ge : (M.sub_rn (edge M H hi a.val) (edge M H lo a.val)).val ≤ (gap M H lo hi t0 t1).val := by
    have sf : (M.sub_rn (edge M H hi a.val) (edge M H lo a.val)).IsFin := by
      rcases efin a att with h | h
      · exact h
      · exfalso
        rw [sub_lit M haf laf] at h
        have big : |(edge M H hi a.val).val - (edge M H lo a.val).val| ≤ 10 ^ 300 := by
          have hub : |(edge M H hi a.val).val| ≤ 10 ^ 250 := by
            rcases at_t hi hok a ma with ⟨e', -⟩ | h'
            · rw [e'] at haf; exact haf.elim
            · rw [abs_of_nonneg (le_trans (mul_nonneg (by
                have k' : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
                linarith) h'.2.2.2.1) h'.2.1)]
              exact h'.2.2.2.2.1
          have lub : |(edge M H lo a.val).val| ≤ 10 ^ 250 := by
            rw [abs_of_nonneg (le_trans (mul_nonneg (by
              have k' : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
              linarith) va.2.2.1) va.1)]
            exact va.2.2.2
          refine (abs_sub _ _).trans ((add_le_add hub lub).trans ?_)
          calc (10 : ℝ) ^ 250 + 10 ^ 250 ≤ 10 ^ 250 * 10 := by
                have : (0 : ℝ) ≤ 10 ^ 250 := by positivity
                linarith
            _ = 10 ^ 251 := (pow_succ _ _).symm
            _ ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have := (litv M big).1
        rw [h] at this
        exact this
    have s1 : (pymax (M.sub_rn (edge M H hi t0.val) (edge M H lo t0.val))
        (M.sub_rn (edge M H hi t1.val) (edge M H lo t1.val))).IsFin ∧
        (M.sub_rn (edge M H hi a.val) (edge M H lo a.val)).val ≤
          (pymax (M.sub_rn (edge M H hi t0.val) (edge M H lo t0.val))
            (M.sub_rn (edge M H hi t1.val) (edge M H lo t1.val))).val := by
      rcases att with h | h
      · rw [h] at sf ⊢
        exact p1.2.1 sf
      · rw [h] at sf ⊢
        exact p1.2.2 sf
    exact s1.2.trans (p2.2.1 s1.1).2
  exact ⟨gf, g0, gap_ge⟩

/-- If the upper side at the far end is beyond the cell, so is the lower one. -/
lemma far_low (M : ArithModel) {H} (hH : HostOk H) {B} (hB : BoxOk B) {lo hi : Side} {a : Float64Val}
    (laf : (edge M H lo a.val).IsFin) (haf : (edge M H hi a.val).IsFin)
    (test : (edge M H hi a.val).le (M.add_rn (edge M H lo a.val) (margin M H B))) {a' : ℝ}
    (va : (1 - 7 * u) * sv lo a' ≤ (edge M H lo a.val).val ∧ (edge M H lo a.val).val ≤ (1 + 7 * u) * sv lo a' ∧
      0 ≤ sv lo a' ∧ (edge M H lo a.val).val ≤ 10 ^ 250)
    (vh : (1 - 7 * u) * sv hi a' ≤ (edge M H hi a.val).val)
    (far : B.far * (1 + 1 / 10 ^ 10) < sv hi a') : B.far * (1 + 9 / 10 ^ 11) ≤ sv lo a' := by
  have hu := u_nonneg
  have hu1 := u_hi
  have F0 := far_nonneg B
  obtain ⟨mf, mm0, mm1⟩ := margin_spec M hH hB
  have mle := margin_le_one M hH hB
  have pi3 := Real.pi_gt_three
  have F1 : 1 ≤ B.far := le_trans (by norm_num) hB.far_ge
  set F : ℝ := B.far * (1 + 1 / 10 ^ 10) with hF
  have l0 : 0 ≤ (edge M H lo a.val).val := by
    refine le_trans (mul_nonneg ?_ va.2.2.1) va.1
    have k : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
    linarith
  obtain ⟨af, av⟩ := add_held M laf mf l0 va.2.2.2 mm0 mle
  have t := (le_fin haf af).1 test
  have h1 : (1 - 7 * u) * F ≤ (edge M H hi a.val).val := by
    refine le_trans (mul_le_mul_of_nonneg_left far.le ?_) vh
    have k : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
    linarith
  have h2 := t.trans av
  have h3 : (edge M H lo a.val).val + (margin M H B).val ≤
      (1 + 7 * u) * sv lo a' + B.far * (1 / 10 ^ 12 + u / 10 ^ 9) := add_le_add va.2.1 mm1
  have h4 : (1 - 7 * u) * F ≤ ((1 + 7 * u) * sv lo a' + B.far * (1 / 10 ^ 12 + u / 10 ^ 9)) * (1 + u) +
      etaMin :=
    h1.trans (h2.trans (add_le_add (mul_le_mul_of_nonneg_right h3 (by linarith)) le_rfl))
  by_contra hc'
  have hc' := lt_of_not_ge hc'
  have h5 : ((1 + 7 * u) * sv lo a' + B.far * (1 / 10 ^ 12 + u / 10 ^ 9)) * (1 + u) ≤
      ((1 + 7 * u) * (B.far * (1 + 9 / 10 ^ 11)) + B.far * (1 / 10 ^ 12 + u / 10 ^ 9)) * (1 + u) := by
    refine mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hc'.le ?_) le_rfl) ?_
    · linarith
    · linarith
  have h6 : ((1 + 7 * u) * (1 + 9 / 10 ^ 11) + (1 / 10 ^ 12 + u / 10 ^ 9)) * (1 + u) + 1 / 10 ^ 20 <
      (1 - 7 * u) * (1 + 1 / 10 ^ 10) := by
    have k1 : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
    have k2 : u * (1 / 10 ^ 9) ≤ u * 1 := mul_le_mul_of_nonneg_left (by norm_num) hu
    have k3 : u * (9 / 10 ^ 11) ≤ u * 1 := mul_le_mul_of_nonneg_left (by norm_num) hu
    have k4 : u * u * (9 / 10 ^ 11) ≤ u * (1 / 1000) * 1 :=
      mul_le_mul k1 (by norm_num) (by positivity) (mul_nonneg hu (by positivity))
    have k5 : u * u * (1 / 10 ^ 9) ≤ u * (1 / 1000) * 1 :=
      mul_le_mul k1 (by norm_num) (by positivity) (mul_nonneg hu (by positivity))
    have k6 : (100 : ℝ) * (1112 / 10 ^ 19) + 1 / 10 ^ 20 < 1 / 10 ^ 12 := by norm_num
    linarith [show ((1 + 7 * u) * (1 + 9 / 10 ^ 11) + (1 / 10 ^ 12 + u / 10 ^ 9)) * (1 + u) =
        1 + 9 / 10 ^ 11 + 1 / 10 ^ 12 + 8 * u + 8 * (u * (9 / 10 ^ 11)) + u * (1 / 10 ^ 12) +
          u * (1 / 10 ^ 9) + 7 * (u * u) + 7 * (u * u * (9 / 10 ^ 11)) + u * u * (1 / 10 ^ 9) by ring,
      show (1 - 7 * u) * (1 + 1 / 10 ^ 10) = 1 + 1 / 10 ^ 10 - 7 * u - 7 * (u * (1 / 10 ^ 10)) by ring,
      show u * (1 / 10 ^ 12) ≤ u * 1 from mul_le_mul_of_nonneg_left (by norm_num) hu,
      show u * (1 / 10 ^ 10) ≤ u * 1 from mul_le_mul_of_nonneg_left (by norm_num) hu]
  have h7 := mul_lt_mul_of_pos_left h6 (lt_of_lt_of_le one_pos F1)
  have h8 : etaMin ≤ B.far * (1 / 10 ^ 20) := by
    have k : (1 : ℝ) / 10 ^ 250 ≤ 1 / 10 ^ 20 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact (eta_small.trans k).trans (le_mul_of_one_le_left (by positivity) F1)
  refine absurd (h4.trans (add_le_add h5 h8)) (not_le.2 ?_)
  rw [hF]
  linarith [show B.far * (((1 + 7 * u) * (1 + 9 / 10 ^ 11) + (1 / 10 ^ 12 + u / 10 ^ 9)) * (1 + u) + 1 / 10 ^ 20) =
      ((1 + 7 * u) * (B.far * (1 + 9 / 10 ^ 11)) + B.far * (1 / 10 ^ 12 + u / 10 ^ 9)) * (1 + u) +
        B.far * (1 / 10 ^ 20) by ring,
    show B.far * ((1 - 7 * u) * (1 + 1 / 10 ^ 10)) = (1 - 7 * u) * (B.far * (1 + 1 / 10 ^ 10)) by ring]

/-- The exact difference at the far end is at most the number `gap` plus `16.1 u F`. -/
lemma far_diff (M : ArithModel) {H} {B} (hB : BoxOk B) {lo hi : Side} {a : Float64Val}
    (laf : (edge M H lo a.val).IsFin) (haf : (edge M H hi a.val).IsFin) {a' : ℝ}
    (va : (1 - 7 * u) * sv lo a' ≤ (edge M H lo a.val).val ∧ (edge M H lo a.val).val ≤ (1 + 7 * u) * sv lo a' ∧
      0 ≤ sv lo a' ∧ (edge M H lo a.val).val ≤ 10 ^ 250)
    (vh : (1 - 7 * u) * sv hi a' ≤ (edge M H hi a.val).val ∧ (edge M H hi a.val).val ≤ (1 + 7 * u) * sv hi a' ∧
      0 ≤ sv hi a')
    (haF : sv hi a' ≤ B.far * (1 + 1 / 10 ^ 10)) {g : ℝ} (g0 : 0 ≤ g)
    (gap_ge : (M.sub_rn (edge M H hi a.val) (edge M H lo a.val)).val ≤ g) :
    sv hi a' - sv lo a' ≤ g + 161 / 10 * (u * (B.far * (1 + 1 / 10 ^ 10))) := by
  have hu := u_nonneg
  have hu1 := u_hi
  have F0 := far_nonneg B
  set F : ℝ := B.far * (1 + 1 / 10 ^ 10) with hF
  have Fpos : 0 ≤ F := mul_nonneg F0 (by positivity)
  have uF0 := mul_nonneg hu Fpos
  by_cases h : sv hi a' ≤ sv lo a'
  · linarith
  have h := lt_of_not_ge h
  have x : u * sv lo a' ≤ u * F := mul_le_mul_of_nonneg_left (h.le.trans haF) hu
  have y : u * sv hi a' ≤ u * F := mul_le_mul_of_nonneg_left haF hu
  have diff : sv hi a' - sv lo a' - 14 * (u * F) ≤ (edge M H hi a.val).val - (edge M H lo a.val).val := by
    linarith [vh.1, va.2.1, show (1 - 7 * u) * sv hi a' = sv hi a' - 7 * (u * sv hi a') by ring,
      show (1 + 7 * u) * sv lo a' = sv lo a' + 7 * (u * sv lo a') by ring]
  have r : (edge M H hi a.val).val - (edge M H lo a.val).val ≤ g + 2 * (u * F) := by
    by_cases hx : (edge M H hi a.val).val ≤ (edge M H lo a.val).val
    · linarith
    have hx := lt_of_not_ge hx
    have l0 : 0 ≤ (edge M H lo a.val).val := by
      refine le_trans (mul_nonneg ?_ va.2.2.1) va.1
      have k : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
      linarith
    have hb : (edge M H hi a.val).val ≤ 2 * F := by
      refine vh.2.1.trans (mul_le_mul ?_ haF vh.2.2 zero_le_two)
      have k : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
      linarith
    have big : |(edge M H hi a.val).val - (edge M H lo a.val).val| ≤ 10 ^ 300 := by
      rw [abs_of_pos (sub_pos.2 hx)]
      have F85 : F ≤ 100000 := by
        rw [hF]
        exact (mul_le_mul hB.far_le (by norm_num : (1 : ℝ) + 1 / 10 ^ 10 ≤ 11 / 10) (by positivity)
          (by norm_num)).trans (by norm_num)
      refine (sub_le_self _ l0).trans (hb.trans ?_)
      refine le_trans (show 2 * F ≤ 10 ^ 6 by
        refine (mul_le_mul_of_nonneg_left F85 zero_le_two).trans (by norm_num)) ?_
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have s := litv M big
    have rv : (M.sub_rn (edge M H hi a.val) (edge M H lo a.val)).val =
        M.rn ((edge M H hi a.val).val - (edge M H lo a.val).val) := by
      rw [sub_lit M haf laf]
      exact s.2
    have fh : IsFloat64Unbounded (edge M H hi a.val).val := by
      obtain ⟨x, hx', ex⟩ := exists_finite_of_isFin haf
      rw [ex]
      exact hx'.1
    have fl : IsFloat64Unbounded (-(edge M H lo a.val).val) := by
      obtain ⟨x, hx', ex⟩ := exists_finite_of_isFin (isFin_neg_iff.2 laf)
      rw [← val_neg, ex]
      exact hx'.1
    have re := rn_add_err M fh fl
    rw [← sub_eq_add_neg] at re
    rw [abs_of_pos (sub_pos.2 hx)] at re
    have re := (abs_le.1 re).1
    have z : u * ((edge M H hi a.val).val - (edge M H lo a.val).val) ≤ u * (2 * F) :=
      mul_le_mul_of_nonneg_left ((sub_le_self _ l0).trans hb) hu
    rw [rv] at gap_ge
    linarith [show u * (2 * F) = 2 * (u * F) by ring]
  linarith

end defect.projected.Pieces
