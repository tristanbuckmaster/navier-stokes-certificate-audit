import Audit.defect.ProjectedPiecesEmptyEnds

/-!
# `defect/projected.py`, `ring_pieces`: an interval that is empty at its middle

Page: `projected.md`, `ring_pieces`, *Why*, step 5. `empty_area`: its area is at most `1.0224 · D · ℓ'`, `D` the
number of line 122 and `ℓ'` the smaller of `outer - inner` and the diagonal (held numbers).
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory

namespace defect.projected.Pieces

/-! ### The theorem -/

theorem empty_area (M : ArithModel) {H} (hH : HostOk H) {B inner outer inner' outer'}
    (ok : StepOk B inner outer) (sh : Shift inner outer inner' outer')
    {lo hi : Side} (lo_in : lo ∈ below B inner) (hi_in : hi ∈ above B outer)
    {t0 t1 : Float64Val} (m0 : MarkOk t0) (m1 : MarkOk t1) (w : t0.val + 9995 / 10 ^ 18 ≤ t1.val)
    (emp : (edge M H hi (middle M t0 t1).val).le (edge M H lo (middle M t0 t1).val))
    (ends : ∀ e, e = t0 ∨ e = t1 → (edge M H hi e.val).le (M.add_rn (edge M H lo e.val) (margin M H B)))
    (tan0 : lo.kind = .rho ∨ hi.kind = .rho → (H.tan t0.val).val ≠ 0) :
    PosInfty (candidate M H B inner outer lo hi t0 t1) ∧
    ((candidate M H B inner outer lo hi t0 t1).IsFin →
      (∫ θ in t0.val..t1.val, len B inner' outer' θ) ≤
        10224 / 10000 * (candidate M H B inner outer lo hi t0 t1).val * ellH B inner outer) := by
  have hu := u_nonneg
  have hu1 := u_hi
  have hB := ok.box
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_lt_d2
  have F1 : 1 ≤ B.far := le_trans (by norm_num) hB.far_ge
  have F0 := far_nonneg B
  have lok : RadOk lo.v := below_ok hB ok.inner_ok lo_in
  have hok : RadOk hi.v := above_ok hB ok.outer_ok hi_in
  have lv := lok.nonneg
  have hv := hok.nonneg
  obtain ⟨mf, mm0, mm1⟩ := margin_spec M hH hB
  have mle := margin_le_one M hH hB
  -- the middle
  have t00 := m0.nonneg
  have hi1 := m1.high
  have u90 : 90 * u ≤ 9995 / 10 ^ 18 := by unfold u; norm_num
  have t1r : t1.val ≤ 17 / 10 := by
    have a := m1.small
    have k : (1 : ℝ) / 10 ^ 14 ≤ 1 / 1000 := by norm_num
    linarith
  have md := abs_le.1 (middle_spec M m0.fin m1.fin t00
    (le_trans (add_le_add le_rfl (by norm_num : (99 : ℝ) / 10 ^ 16 ≤ 9995 / 10 ^ 18)) w) t1r)
  have cfin : (middle M t0 t1).IsFin ∨ True := Or.inr trivial
  generalize hc : (middle M t0 t1).val = c at emp md
  have c_lo : t0.val + 44 * u ≤ c := by linarith [md.1]
  have c_hi : c ≤ t1.val - 44 * u := by linarith [md.2]
  have c_pi : c ≤ π / 2 - 37 * u := by linarith [md.2]
  have c0 : 0 < c := by
    have : 0 < 44 * u := mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) u_lo)
    linarith
  have cbig : 1 / 10 ^ 100 ≤ c := by
    have a : (44 : ℝ) * (1110 / 10 ^ 19) ≤ 44 * u := mul_le_mul_of_nonneg_left u_lo (by norm_num)
    have b : (1 : ℝ) / 10 ^ 100 ≤ 44 * (1110 / 10 ^ 19) := by
      refine le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 20 ≤ 100))) ?_
      norm_num
    linarith
  have c_half : c < π / 2 := by
    have : 0 < 37 * u := mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) u_lo)
    linarith
  have c_small : c ≤ π / 2 + 1 / 10 ^ 14 := by
    have : (0 : ℝ) ≤ 1 / 10 ^ 14 := by positivity
    linarith
  have cos_c := cos_low c0.le c_pi
  have mc : min c (π / 2) = c := min_eq_left c_half.le
  -- both sides are finite at the middle
  have at_c : ∀ s : Side, RadOk s.v → (edge M H s c).IsFin ∧ (1 - 7 * u) * sv s c ≤ (edge M H s c).val ∧
      (edge M H s c).val ≤ (1 + 7 * u) * sv s c ∧ 0 ≤ sv s c := by
    intro s ss
    rcases edge_spec M hH s ss c (Or.inr cbig) c_small with ⟨-, ⟨-, z⟩ | ⟨-, z⟩⟩ | ⟨a, b, d, e, -⟩
    · exact absurd z c0.ne'
    · exact absurd z (not_le.2 cos_c)
    · rw [mc] at b d e
      exact ⟨a, b, d, e⟩
  obtain ⟨lcf, lc1, lc2, lc0⟩ := at_c lo lok
  obtain ⟨hcf, hc1, hc2, hc0⟩ := at_c hi hok
  have cv : (edge M H hi c).val ≤ (edge M H lo c).val := (le_fin hcf lcf).1 emp
  have rel_c : (1 - 7 * u) * sv hi c ≤ (1 + 7 * u) * sv lo c := hc1.trans (cv.trans lc2)
  -- two kinds that do not occur together
  have not_both : ∀ a0 a1 s c' : ℝ, a0 + 6 / 5 ≤ a1 → a1 ≤ 60000 → 0 ≤ a0 → 0 < s → s = c' →
      ¬ ((1 - 7 * u) * (a1 / s) ≤ (1 + 7 * u) * (a0 / c')) := by
    intro a0 a1 s c' gap le a00 s0 e h
    subst e
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right s0] at h
    have x : u * (a1 + a0) ≤ (1112 / 10 ^ 19) * 120000 :=
      mul_le_mul hu1 (by linarith) (by linarith) (by positivity)
    have y : (7 : ℝ) * ((1112 / 10 ^ 19) * 120000) < 6 / 5 := by norm_num
    linarith [show (1 - 7 * u) * a1 = a1 - 7 * (u * a1) by ring,
      show (1 + 7 * u) * a0 = a0 + 7 * (u * a0) by ring, show u * (a1 + a0) = u * a1 + u * a0 by ring]
  have kinds : (lo.kind ≠ .rho ∧ hi.kind ≠ .zed) ∨ (lo.kind ≠ .zed ∧ hi.kind ≠ .rho) := by
    have nrr : ¬ (lo.kind = .rho ∧ hi.kind = .rho) := by
      rintro ⟨a, b⟩
      have el : lo = ⟨.rho, B.r0⟩ := by
        rcases below_cases lo_in with e | e | e
        · rw [e] at a; cases a
        · exact e
        · rw [e] at a; cases a
      have eh : hi = ⟨.rho, B.r1⟩ := by
        rcases above_cases hi_in with ⟨o, -, e⟩ | e | e
        · rw [e] at b; cases b
        · exact e
        · rw [e] at b; cases b
      rw [el, eh] at rel_c
      exact not_both _ _ _ _ hB.wr hB.r1le hB.r0.nonneg
        (Real.sin_pos_of_pos_of_lt_pi c0 (by linarith)) rfl rel_c
    have nzz : ¬ (lo.kind = .zed ∧ hi.kind = .zed) := by
      rintro ⟨a, b⟩
      have el : lo = ⟨.zed, B.z0⟩ := by
        rcases below_cases lo_in with e | e | e
        · rw [e] at a; cases a
        · rw [e] at a; cases a
        · exact e
      have eh : hi = ⟨.zed, B.z1⟩ := by
        rcases above_cases hi_in with ⟨o, -, e⟩ | e | e
        · rw [e] at b; cases b
        · rw [e] at b; cases b
        · exact e
      rw [el, eh] at rel_c
      exact not_both _ _ _ _ hB.wz hB.z1le hB.z0.nonneg
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, c_half⟩) rfl rel_c
    revert nrr nzz
    cases lo.kind <;> cases hi.kind <;> simp
  -- the angles of the area
  set b : ℝ := min t1.val (π / 2) with hbdef
  have cb : c ≤ b := le_min (by linarith) c_half.le
  have bpi : b ≤ π / 2 := min_le_right _ _
  have bt : b ≤ t1.val := min_le_left _ _
  have t0c : t0.val ≤ c := by linarith
  have t1pos : 0 < t1.val := by linarith
  have cos_t0 : 2 / 10 ^ 15 < Real.cos t0.val := cos_low t00 (by linarith)
  -- the sides at the two ends
  set F : ℝ := B.far * (1 + 1 / 10 ^ 10) with hF
  have Fpos : 0 ≤ F := mul_nonneg F0 (by positivity)
  have at_t : ∀ (s : Side), RadOk s.v → ∀ t : Float64Val, MarkOk t → _ := fun s ss t mt => side_at M hH s ss t mt
  obtain ⟨a, a', att, ea', ma, laf, haf, hcle, lomono, sides⟩ :=
    far_end M hH hB lok hok m0 m1 c0 c_pi t0c cb t1pos ends kinds
  rw [← hbdef] at lomono sides
  have va : (1 - 7 * u) * sv lo a' ≤ (edge M H lo a.val).val ∧ (edge M H lo a.val).val ≤ (1 + 7 * u) * sv lo a' ∧
      0 ≤ sv lo a' ∧ (edge M H lo a.val).val ≤ 10 ^ 250 := by
    rcases at_t lo lok a ma with ⟨e, -⟩ | h
    · rw [e] at laf; exact laf.elim
    · rw [← ea'] at h
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have vh : (1 - 7 * u) * sv hi a' ≤ (edge M H hi a.val).val ∧ (edge M H hi a.val).val ≤ (1 + 7 * u) * sv hi a' ∧
      0 ≤ sv hi a' := by
    rcases at_t hi hok a ma with ⟨e, -⟩ | h
    · rw [e] at haf; exact haf.elim
    · rw [← ea'] at h
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  -- the gap of line 118
  have efin := end_fin M hH hB lok hok m0 m1 cos_t0 t1pos ends kinds att haf
  obtain ⟨gf, g0, gap_ge⟩ := gap_facts M hH lok hok ma att laf haf efin va
  have cand := candidate_spec M hH hB ok.inner_ok ok.outer_ok ok.gap lo hi m0.fin m1.fin m0.abs4 m1.abs4
    (le_trans (add_le_add le_rfl (by norm_num : (99 : ℝ) / 10 ^ 16 ≤ 9995 / 10 ^ 18)) w) tan0 gf g0
  refine ⟨cand.1, fun cf => ?_⟩
  have key := cand.2 cf
  have ell0 := ellH_pos hB ok.gap
  have q0 : 0 ≤ (candidate M H B inner outer lo hi t0 t1).val := by
    rcases cand.1 with ⟨-, h⟩ | h
    · exact h
    · rw [h] at cf; exact cf.elim
  generalize (candidate M H B inner outer lo hi t0 t1).val = q at key q0 ⊢
  generalize (gap M H lo hi t0 t1).val = g at key g0 gap_ge
  have i0 := ok.inner_ok.nonneg
  have iF := ok.inner_far
  have iF' : inner.val ≤ F := by
    refine iF.trans (mul_le_mul_of_nonneg_left ?_ F0)
    have k : (101 : ℝ) / 10 ^ 14 ≤ 1 / 10 ^ 10 := by norm_num
    linarith
  -- the length at one angle, from the two chosen sides
  have len_d : ∀ θ, 0 ≤ θ → θ ≤ π / 2 → (hi.kind = .const → hi.v.val ≤ F) →
      len B inner' outer' θ ≤ max (sv hi θ - sv lo θ + 62 / 10 * u * F) 0 := by
    intro θ θ0 θ1 hb
    unfold len
    rw [if_pos ⟨θ0, θ1⟩]
    refine max_le_max ?_ le_rfl
    have x := HiX_le sh hi_in θ
    have y := LoX_ge (B := B) ok.inner_ok sh.inner lo_in θ
    have x' : (if hi.kind = .const then 31 / 10 * u * hi.v.val else 0) ≤ 31 / 10 * u * F := by
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (hb h) (mul_nonneg (by norm_num) hu)
      · exact mul_nonneg (mul_nonneg (by norm_num) hu) Fpos
    have y' : (if lo.kind = .const then 31 / 10 * u * inner.val else 0) ≤ 31 / 10 * u * F := by
      split_ifs
      · exact mul_le_mul_of_nonneg_left iF' (mul_nonneg (by norm_num) hu)
      · exact mul_nonneg (mul_nonneg (by norm_num) hu) Fpos
    linarith [show 62 / 10 * u * F = 31 / 10 * u * F + 31 / 10 * u * F by ring]
  have sum_bound : 0 ≤ 10224 / 10000 * q * ellH B inner outer :=
    mul_nonneg (mul_nonneg (by norm_num) q0) ell0.le
  -- split at `b`: above `π/2` there is nothing
  have above0 : (∫ θ in b..t1.val, len B inner' outer' θ) = 0 := by
    have : (∫ θ in b..t1.val, len B inner' outer' θ) = ∫ _ in b..t1.val, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ h => ?_)
      rw [Set.uIoc_of_le bt] at h
      have : π / 2 < θ := by
        have h1 := h.1
        rw [hbdef] at h1
        rcases min_lt_iff.1 h1 with x | x
        · exact absurd h.2 (not_le.2 x)
        · exact x
      unfold len
      rw [if_neg (fun k => absurd k.2 (not_le.2 this))]
    rw [this, intervalIntegral.integral_zero]
  have split0 : (∫ θ in t0.val..t1.val, len B inner' outer' θ) = ∫ θ in t0.val..b, len B inner' outer' θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (len_int hB _ _ t0.val b) (len_int hB _ _ b t1.val),
      above0, add_zero]
  rw [split0]
  by_cases far : F < sv hi a'
  · -- the upper side is beyond the cell, so is the lower one
    have low : B.far * (1 + 9 / 10 ^ 11) ≤ sv lo a' := far_low M hH hB laf haf (ends a att) va vh.1 far
    have nothing : ∀ θ ∈ Set.Ioo t0.val b, len B inner' outer' θ ≤ 0 := by
      intro θ h
      have θ0 : 0 < θ := lt_of_le_of_lt t00 h.1
      have θ1 : θ < π / 2 := lt_of_lt_of_le h.2 bpi
      have big : B.far * (1 + 9 / 10 ^ 11) ≤ sv lo θ := low.trans (lomono θ h)
      have y := LoX_ge (B := B) ok.inner_ok sh.inner lo_in θ
      have z : B.far ≤ LoX B inner' θ := by
        refine le_trans ?_ y
        have y' : (if lo.kind = .const then 31 / 10 * u * inner.val else 0) ≤ 31 / 10 * u * F := by
          split_ifs
          · exact mul_le_mul_of_nonneg_left iF' (mul_nonneg (by norm_num) hu)
          · exact mul_nonneg (mul_nonneg (by norm_num) hu) Fpos
        have k : 31 / 10 * u * F ≤ B.far * (9 / 10 ^ 11) := by
          have k' : 31 / 10 * u * (1 + 1 / 10 ^ 10) ≤ 9 / 10 ^ 11 := by
            have x : 31 / 10 * u * (1 + 1 / 10 ^ 10) ≤ 31 / 10 * (1112 / 10 ^ 19) * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu1 (by norm_num)) (by norm_num) (by positivity) (by positivity)
            exact x.trans (by norm_num)
          have := mul_le_mul_of_nonneg_left k' F0
          rw [hF]
          linarith [show 31 / 10 * u * (B.far * (1 + 1 / 10 ^ 10)) =
            B.far * (31 / 10 * u * (1 + 1 / 10 ^ 10)) by ring]
        linarith
      have x := HiX_le_far hB outer' θ0 θ1
      unfold len
      split_ifs
      · exact max_le (by linarith) le_rfl
      · exact le_rfl
    have := int_le_const hB inner' outer' (C := 0) (le_min (by linarith : t0.val ≤ t1.val) (by linarith)) nothing
    rw [mul_zero] at this
    exact this.trans sum_bound
  have haF : sv hi a' ≤ F := le_of_not_gt far
  have hcF : sv hi c ≤ F := hcle.trans haF
  have constF : hi.kind = .const → hi.v.val ≤ F := by
    intro k
    have e : sv hi a' = hi.v.val := by
      unfold sv
      rw [k]
    linarith
  set D1 : ℝ := g + 23 * u * B.far with hD1
  set D2 : ℝ := 22 * u * B.far with hD2
  have uF : u * F ≤ u * B.far * (1001 / 1000) := by
    rw [hF, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by norm_num) F0) hu
  have uB : 0 ≤ u * B.far := mul_nonneg hu F0
  have D10 : 0 ≤ D1 := add_nonneg g0 (mul_nonneg (mul_nonneg (by norm_num) hu) F0)
  have D20 : 0 ≤ D2 := mul_nonneg (mul_nonneg (by norm_num) hu) F0
  have dc : sv hi c - sv lo c ≤ 141 / 10 * (u * F) := by
    by_cases h : sv hi c ≤ sv lo c
    · have := mul_nonneg hu Fpos
      linarith
    have h := lt_of_not_ge h
    have x : u * sv lo c ≤ u * F := mul_le_mul_of_nonneg_left (h.le.trans hcF) hu
    have y : u * sv hi c ≤ u * F := mul_le_mul_of_nonneg_left hcF hu
    have := mul_nonneg hu Fpos
    linarith [show (1 - 7 * u) * sv hi c = sv hi c - 7 * (u * sv hi c) by ring,
      show (1 + 7 * u) * sv lo c = sv lo c + 7 * (u * sv lo c) by ring]
  have da : sv hi a' - sv lo a' ≤ g + 161 / 10 * (u * F) := far_diff M hB laf haf va vh haF g0 gap_ge
  have lenA : ∀ θ, 0 ≤ θ → θ ≤ π / 2 → sv hi θ - sv lo θ ≤ sv hi a' - sv lo a' →
      len B inner' outer' θ ≤ D1 := by
    intro θ θ0 θ1 h
    refine (len_d θ θ0 θ1 constF).trans (max_le ?_ D10)
    have x : g + 161 / 10 * (u * F) + 62 / 10 * u * F ≤ D1 := by
      rw [hD1]
      linarith [show 62 / 10 * u * F = 62 / 10 * (u * F) by ring,
        show 23 * u * B.far = 23 * (u * B.far) by ring]
    linarith
  have lenC : ∀ θ, 0 ≤ θ → θ ≤ π / 2 → sv hi θ - sv lo θ ≤ sv hi c - sv lo c →
      len B inner' outer' θ ≤ D2 := by
    intro θ θ0 θ1 h
    refine (len_d θ θ0 θ1 constF).trans (max_le ?_ D20)
    rw [hD2]
    linarith [show 62 / 10 * u * F = 62 / 10 * (u * F) by ring, show 22 * u * B.far = 22 * (u * B.far) by ring]
  have parts : (∫ θ in t0.val..b, len B inner' outer' θ) =
      (∫ θ in t0.val..c, len B inner' outer' θ) + ∫ θ in c..b, len B inner' outer' θ :=
    (intervalIntegral.integral_add_adjacent_intervals (len_int hB _ _ _ _) (len_int hB _ _ _ _)).symm
  set Δ : ℝ := t1.val - t0.val with hΔ
  have Δ0 : 0 ≤ Δ := by
    have : (0 : ℝ) ≤ 9995 / 10 ^ 18 := by positivity
    linarith
  set h : ℝ := (1 / 2 + 1 / 90) * Δ with hh
  have len1 : c - t0.val ≤ h := by
    rw [hh, hΔ]
    linarith [md.2]
  have len2 : b - c ≤ h := by
    rw [hh, hΔ]
    linarith [md.1]
  have two : (∫ θ in t0.val..b, len B inner' outer' θ) ≤ h * (D1 + D2) := by
    rw [parts]
    have one : ∀ (x y D : ℝ), x ≤ y → y - x ≤ h → 0 ≤ D → (∀ θ ∈ Set.Ioo x y, len B inner' outer' θ ≤ D) →
        (∫ θ in x..y, len B inner' outer' θ) ≤ h * D := fun x y D xy yx D0 k =>
      (int_le_const hB _ _ xy k).trans (mul_le_mul_of_nonneg_right yx D0)
    have r1 : ∀ θ ∈ Set.Ioo t0.val c, 0 ≤ θ ∧ θ ≤ π / 2 := fun θ k =>
      ⟨t00.trans k.1.le, k.2.le.trans c_half.le⟩
    have r2 : ∀ θ ∈ Set.Ioo c b, 0 ≤ θ ∧ θ ≤ π / 2 := fun θ k =>
      ⟨c0.le.trans k.1.le, k.2.le.trans bpi⟩
    rcases sides with ⟨-, s1, s2⟩ | ⟨-, s1, s2⟩
    · have x := one _ _ D1 t0c len1 D10 fun θ k => lenA θ (r1 θ k).1 (r1 θ k).2 (s1 θ k)
      have y := one _ _ D2 cb len2 D20 fun θ k => lenC θ (r2 θ k).1 (r2 θ k).2 (s2 θ k)
      linarith [show h * (D1 + D2) = h * D1 + h * D2 by ring]
    · have x := one _ _ D2 t0c len1 D20 fun θ k => lenC θ (r1 θ k).1 (r1 θ k).2 (s2 θ k)
      have y := one _ _ D1 cb len2 D10 fun θ k => lenA θ (r2 θ k).1 (r2 θ k).2 (s1 θ k)
      linarith [show h * (D1 + D2) = h * D1 + h * D2 by ring]
  refine two.trans ?_
  have DD : D1 + D2 ≤ g + 64 * u * B.far := by
    rw [hD1, hD2]
    linarith [show 23 * u * B.far = 23 * (u * B.far) by ring, show 22 * u * B.far = 22 * (u * B.far) by ring,
      show 64 * u * B.far = 64 * (u * B.far) by ring]
  have h0 : 0 ≤ h := mul_nonneg (by norm_num) Δ0
  refine (mul_le_mul_of_nonneg_left DD h0).trans ?_
  have S0 : 0 ≤ g + 64 * u * B.far := add_nonneg g0 (mul_nonneg (mul_nonneg (by norm_num) hu) F0)
  have u13 : 0 < 1 - 13 * u := by
    have k : (13 : ℝ) * (1112 / 10 ^ 19) < 1 := by norm_num
    linarith
  have fac : (1 / 2 + 1 / 90) * (2 * (1 + 3 * u)) ≤ 10224 / 10000 * (1 - 13 * u) := by
    have k : (100 : ℝ) * (1112 / 10 ^ 19) ≤ 1 / 100000 := by norm_num
    linarith
  refine le_of_mul_le_mul_right ?_ u13
  have x := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 1 / 2 + 1 / 90 by norm_num)
  have y := mul_le_mul_of_nonneg_right fac (mul_nonneg q0 ell0.le)
  rw [hh]
  linarith [show (1 / 2 + 1 / 90) * Δ * (g + 64 * u * B.far) * (1 - 13 * u) =
      (1 / 2 + 1 / 90) * ((g + 64 * u * B.far) * Δ * (1 - 13 * u)) by ring,
    show (1 / 2 + 1 / 90) * (q * (2 * ellH B inner outer * (1 + 3 * u))) =
      (1 / 2 + 1 / 90) * (2 * (1 + 3 * u)) * (q * ellH B inner outer) by ring,
    show 10224 / 10000 * (1 - 13 * u) * (q * ellH B inner outer) =
      10224 / 10000 * q * ellH B inner outer * (1 - 13 * u) by ring]

end defect.projected.Pieces
