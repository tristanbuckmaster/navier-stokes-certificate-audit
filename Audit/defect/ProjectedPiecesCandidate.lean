import Audit.defect.ProjectedPiecesLen

/-!
# `defect/projected.py`, `ring_pieces`, line 122: the number of an interval that is empty at its middle

Page: `projected.md`, `ring_pieces`, *Why*, step 5. `candidate_spec`: the number is `≥ 0` or `+∞`, and if it is
finite it pays `(g + 64u·far)·Δ` over `span ≤ 2ℓ`.
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory

namespace defect.projected.Pieces

/-! ### The number of line 122 -/

/-- Line 122: the number is `≥ 0` or `+∞`; if it is finite, it pays `(g + 64u·far)·Δ` over `span ≤ 2ℓ`. -/
lemma candidate_spec (M : ArithModel) {H} (hH : HostOk H) {B} (hB : BoxOk B) {inner} (hin : RadOk inner)
    {outer} (hout : ∀ o, outer = some o → RadOk o) (hgap : ∀ o, outer = some o → inner.val < o.val)
    (lo hi : Side) {t0 t1 : Float64Val} (f0 : t0.IsFin) (f1 : t1.IsFin) (a0 : |t0.val| ≤ 4) (a1 : |t1.val| ≤ 4)
    (w : t0.val + 99 / 10 ^ 16 ≤ t1.val)
    (tan0 : lo.kind = .rho ∨ hi.kind = .rho → (H.tan t0.val).val ≠ 0)
    (gf : (gap M H lo hi t0 t1).IsFin) (g0 : 0 ≤ (gap M H lo hi t0 t1).val) :
    PosInfty (candidate M H B inner outer lo hi t0 t1) ∧
    ((candidate M H B inner outer lo hi t0 t1).IsFin →
      ((gap M H lo hi t0 t1).val + 64 * u * B.far) * (t1.val - t0.val) * (1 - 13 * u) ≤
        (candidate M H B inner outer lo hi t0 t1).val * (2 * ellH B inner outer * (1 + 3 * u))) := by
  have hu := u_nonneg
  have hu1 := u_hi
  have f1' : 1 ≤ B.far := le_trans (by norm_num) hB.far_ge
  have d65 := diag_ge hB
  obtain ⟨ff, fl, fh⟩ := farH_spec hH hB
  -- the factor 64u
  have c64 := litv M (x := 64 * u) (by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hu)]
    refine (mul_le_mul_of_nonneg_left hu1 (by norm_num)).trans ?_
    exact le_trans (by norm_num : (64 : ℝ) * (1112 / 10 ^ 19) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have r64 := rn_two M (x := 64 * u) (le_trans (by norm_num : (1 : ℝ) / 10 ^ 250 ≤ 64 * (1110 / 10 ^ 19))
    (mul_le_mul_of_nonneg_left u_lo (by norm_num)))
  rw [← c64.2] at r64
  -- the angle width
  have D0 : 99 / 10 ^ 16 ≤ t1.val - t0.val := by linarith
  have D8 : t1.val - t0.val ≤ 8 := by
    have x := (abs_le.1 a1).2
    have y := (abs_le.1 a0).1
    linarith
  have Δ0 : (0 : ℝ) < t1.val - t0.val := lt_of_lt_of_le (by positivity) D0
  have wd := litv M (x := t1.val - t0.val) (by
    rw [abs_of_pos Δ0]
    exact D8.trans (le_trans (by norm_num : (8 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have rw' := rn_two M (x := t1.val - t0.val) (le_trans (by norm_num : (1 : ℝ) / 10 ^ 250 ≤ 99 / 10 ^ 16) D0)
  have ew : M.sub_rn t1 t0 = lit M (t1.val - t0.val) := sub_lit M f1 f0
  -- the product 64u · far
  have c64_lo : 64 * (1110 / 10 ^ 19) * (1 / 2) ≤ (lit M (64 * u)).val := by
    refine le_trans ?_ r64.1
    refine mul_le_mul (mul_le_mul_of_nonneg_left u_lo (by norm_num)) (by linarith) (by norm_num)
      (mul_nonneg (by norm_num) hu)
  have c64_0 : 0 < (lit M (64 * u)).val := lt_of_lt_of_le (by positivity) c64_lo
  have c64_1 : (lit M (64 * u)).val ≤ 1 / 10 ^ 13 := by
    refine r64.2.trans ?_
    have x : 64 * u * (1 + u) ≤ 64 * (1112 / 10 ^ 19) * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu1 (by norm_num)) (by linarith) (by linarith) (by positivity)
    exact x.trans (by norm_num)
  have fH1 : 1 / 2 ≤ (farH H B).val := by
    have x : (1 : ℝ) * (1 / 2) ≤ B.far * (1 - 5 * u) := mul_le_mul f1' (by linarith) (by norm_num) (by linarith)
    linarith
  have fH2 : (farH H B).val ≤ 100000 := by
    have x : B.far * (1 + 5 * u) ≤ 85000 * (11 / 10) := mul_le_mul hB.far_le (by linarith) (by linarith) (by norm_num)
    exact fh.trans (x.trans (by norm_num))
  have p1lo : 64 * (1110 / 10 ^ 19) * (1 / 2) * (1 / 2) ≤ (lit M (64 * u)).val * (farH H B).val :=
    mul_le_mul c64_lo fH1 (by norm_num) c64_0.le
  have p1pos : 0 < (lit M (64 * u)).val * (farH H B).val := mul_pos c64_0 (by linarith)
  have p1 := litv M (x := (lit M (64 * u)).val * (farH H B).val) (by
    rw [abs_of_pos p1pos]
    refine (mul_le_mul c64_1 fH2 (by linarith) (by positivity)).trans ?_
    exact le_trans (by norm_num : (1 : ℝ) / 10 ^ 13 * 100000 ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have r1 := rn_two M (x := (lit M (64 * u)).val * (farH H B).val)
    (le_trans (by norm_num : (1 : ℝ) / 10 ^ 250 ≤ 64 * (1110 / 10 ^ 19) * (1 / 2) * (1 / 2)) p1lo)
  rw [← p1.2] at r1
  have e1 : M.mul_rn (lit M (64 * u)) (farH H B) = lit M ((lit M (64 * u)).val * (farH H B).val) :=
    mul_lit M c64.1 ff
  have P1low : 64 * u * B.far * (1 - 8 * u) ≤ (lit M ((lit M (64 * u)).val * (farH H B).val)).val := by
    refine le_trans ?_ r1.1
    have x : (64 * u * (1 - u)) * (B.far * (1 - 5 * u)) ≤ (lit M (64 * u)).val * (farH H B).val :=
      mul_le_mul r64.1 fl (mul_nonneg (far_nonneg B) (by linarith)) c64_0.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right x (by linarith))
    have y : 1 - 8 * u ≤ (1 - u) * (1 - 5 * u) * (1 - u) := by
      have z : u * u * u ≤ u * u * (1 / 10) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hu hu)
      have z2 := mul_nonneg hu hu
      linarith [show (1 - u) * (1 - 5 * u) * (1 - u) = 1 - 7 * u + 11 * (u * u) - 5 * (u * u * u) by ring]
    have z := mul_le_mul_of_nonneg_left y (show 0 ≤ 64 * u * B.far from
      mul_nonneg (mul_nonneg (by norm_num) hu) (far_nonneg B))
    linarith [show 64 * u * B.far * ((1 - u) * (1 - 5 * u) * (1 - u)) =
      64 * u * (1 - u) * (B.far * (1 - 5 * u)) * (1 - u) by ring]
  have P1pos : 0 < (lit M ((lit M (64 * u)).val * (farH H B).val)).val := by
    refine lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num) ?_) (by linarith)) (by linarith)) P1low
    exact lt_of_lt_of_le (by positivity) u_lo
  have P1lo : 1 / 10 ^ 15 ≤ (lit M ((lit M (64 * u)).val * (farH H B).val)).val := by
    refine le_trans ?_ P1low
    have x : 64 * (1110 / 10 ^ 19) * 1 * (1 / 2) ≤ 64 * u * B.far * (1 - 8 * u) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left u_lo (by norm_num)) f1' zero_le_one
        (mul_nonneg (by norm_num) hu)) (by linarith) (by norm_num)
        (mul_nonneg (mul_nonneg (by norm_num) hu) (far_nonneg B))
    exact le_trans (by norm_num) x
  -- tilt
  have tz : PosInfty (if lo.kind = .zed ∨ hi.kind = .zed then (H.tan t1.val).abs else float64Zero) := by
    split_ifs
    swap
    · exact Or.inl ⟨isFin_float64Zero, le_rfl⟩
    obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin (hH.tan t1.val)
    rw [ex]
    exact Or.inl ⟨trivial, abs_nonneg x⟩
  have tr : PosInfty (if lo.kind = .rho ∨ hi.kind = .rho then M.div_rn float64One (H.tan t0.val).abs
      else float64Zero) := by
    split_ifs with h
    swap
    · exact Or.inl ⟨isFin_float64Zero, le_rfl⟩
    have n := tan0 h
    obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin (hH.tan t0.val)
    rw [ex] at n ⊢
    refine pos_div M ?_ ?_ (Or.inl ⟨isFin_float64One, by rw [val_float64One]; exact zero_le_one⟩)
    · exact trivial
    · exact abs_pos.2 n
  have tiltp : PosInfty (tiltH M H lo hi t0 t1) :=
    pos_add M (pos_add M (Or.inl ⟨isFin_float64One, by rw [val_float64One]; exact zero_le_one⟩) tz) tr
  have tilt1 : (tiltH M H lo hi t0 t1).IsFin → 1 ≤ (tiltH M H lo hi t0 t1).val := by
    intro h
    unfold tiltH at h ⊢
    have h1 := (add_rn_isFin_args M h).1
    have h2 := (add_rn_isFin_args M h).2
    have h3 := (add_rn_isFin_args M h1).2
    have v1 : 1 ≤ (M.add_rn float64One
        (if lo.kind = .zed ∨ hi.kind = .zed then (H.tan t1.val).abs else float64Zero)).val := by
      have x0 : 0 ≤ (if lo.kind = .zed ∨ hi.kind = .zed then (H.tan t1.val).abs else float64Zero).val := by
        rcases tz with ⟨-, k⟩ | k
        · exact k
        · rw [k] at h3
          exact h3.elim
      rw [add_rn_finite M isFin_float64One h3] at h1 ⊢
      rw [roundRNVal_val M h1, val_float64One]
      have := rn_mono M (show (1 : ℝ) ≤ 1 + _ from le_add_of_nonneg_right x0)
      rwa [rn_one] at this
    have y0 : 0 ≤ (if lo.kind = .rho ∨ hi.kind = .rho then M.div_rn float64One (H.tan t0.val).abs
        else float64Zero).val := by
      rcases tr with ⟨-, k⟩ | k
      · exact k
      · rw [k] at h2
        exact h2.elim
    rw [add_rn_finite M h1 h2] at h ⊢
    rw [roundRNVal_val M h]
    have := rn_mono M (show (1 : ℝ) ≤ _ + _ from le_add_of_le_of_nonneg v1 y0)
    rwa [rn_one] at this
  -- the numerator
  have p2 := (pos_mul M p1.1 P1pos tiltp).1
  have n1 : PosInfty (M.add_rn (gap M H lo hi t0 t1)
      (M.mul_rn (M.mul_rn (lit M (64 * u)) (farH H B)) (tiltH M H lo hi t0 t1))) := by
    rw [e1]
    exact pos_add M (Or.inl ⟨gf, g0⟩) p2
  have wpos : 0 < (M.sub_rn t1 t0).val := by
    rw [ew, wd.2]
    exact lt_of_lt_of_le (mul_pos Δ0 (by linarith)) rw'.1
  have wf : (M.sub_rn t1 t0).IsFin := by rw [ew]; exact wd.1
  have num := (pos_mul M wf wpos n1).2
  -- the span
  have rz0 := hB.r0.nonneg
  have zz0 := hB.z0.nonneg
  have width : ∀ a b : Float64Val, a.IsFin → b.IsFin → 0 ≤ a.val → a.val + 6 / 5 ≤ b.val → b.val ≤ 60000 →
      (M.sub_rn b a).IsFin ∧ 1 ≤ (M.sub_rn b a).val ∧ (M.sub_rn b a).val ≤ (b.val - a.val) * (1 + u) ∧
        (M.sub_rn b a).val ≤ 100000 := by
    intro a b af bf p q r
    have q0 : (6 : ℝ) / 5 ≤ b.val - a.val := by linarith
    have l := litv M (x := b.val - a.val) (by
      rw [abs_of_nonneg (by linarith)]
      exact (show b.val - a.val ≤ 100000 by linarith).trans (le_trans (by norm_num : (100000 : ℝ) ≤ 10 ^ 5)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    have rr := rn_two M (x := b.val - a.val) (le_trans (by norm_num : (1 : ℝ) / 10 ^ 250 ≤ 6 / 5) q0)
    rw [sub_lit M bf af, l.2]
    refine ⟨l.1, ?_, rr.2, ?_⟩
    · refine le_trans ?_ rr.1
      have x : (6 : ℝ) / 5 * (9 / 10) ≤ (b.val - a.val) * (1 - u) :=
        mul_le_mul q0 (by linarith) (by norm_num) (by linarith)
      linarith
    · refine rr.2.trans ?_
      have x : (b.val - a.val) * (1 + u) ≤ 60000 * (11 / 10) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      exact x.trans (by norm_num)
  have wr := width B.r0 B.r1 hB.r0.1 hB.r1f rz0 hB.wr hB.r1le
  have wz := width B.z0 B.z1 hB.z0.1 hB.z1f zz0 hB.wz hB.z1le
  have rdiag : B.r1.val - B.r0.val ≤ B.diag :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have zdiag : B.z1.val - B.z0.val ≤ B.diag :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have mx : (pymax (M.sub_rn B.r1 B.r0) (M.sub_rn B.z1 B.z0)).IsFin ∧
      1 ≤ (pymax (M.sub_rn B.r1 B.r0) (M.sub_rn B.z1 B.z0)).val ∧
      (pymax (M.sub_rn B.r1 B.r0) (M.sub_rn B.z1 B.z0)).val ≤ B.diag * (1 + u) ∧
      (pymax (M.sub_rn B.r1 B.r0) (M.sub_rn B.z1 B.z0)).val ≤ 100000 := by
    unfold pymax
    have a := wr.2.2.1.trans (mul_le_mul_of_nonneg_right rdiag (show (0 : ℝ) ≤ 1 + u by linarith))
    have b := wz.2.2.1.trans (mul_le_mul_of_nonneg_right zdiag (show (0 : ℝ) ≤ 1 + u by linarith))
    split_ifs
    exacts [⟨wz.1, wz.2.1, b, wz.2.2.2⟩, ⟨wr.1, wr.2.1, a, wr.2.2.2⟩]
  generalize hm : pymax (M.sub_rn B.r1 B.r0) (M.sub_rn B.z1 B.z0) = m at mx
  have two : float64Two.val = 2 := val_float64Two
  have tm := litv M (x := 2 * m.val) (by
    rw [abs_of_nonneg (by linarith [mx.2.1])]
    exact (show 2 * m.val ≤ 200000 by linarith [mx.2.2.2]).trans (le_trans (by norm_num : (200000 : ℝ) ≤ 10 ^ 6)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have rm := rn_two M (x := 2 * m.val) (le_trans (by norm_num : (1 : ℝ) / 10 ^ 250 ≤ 2) (by linarith [mx.2.1]))
  have ewm : M.mul_rn float64Two m = lit M (2 * m.val) := by
    rw [mul_lit M isFin_float64Two mx.1, two]
  have W : (M.mul_rn float64Two m).IsFin ∧ 1 ≤ (M.mul_rn float64Two m).val ∧
      (M.mul_rn float64Two m).val ≤ 2 * B.diag * (1 + 3 * u) := by
    rw [ewm, tm.2]
    refine ⟨tm.1, ?_, rm.2.trans ?_⟩
    · refine le_trans ?_ rm.1
      have x : (2 : ℝ) * (9 / 10) ≤ 2 * m.val * (1 - u) :=
        mul_le_mul (by linarith [mx.2.1]) (by linarith) (by norm_num) (by linarith [mx.2.1])
      linarith
    · have x : 2 * m.val * (1 + u) ≤ 2 * (B.diag * (1 + u)) * (1 + u) :=
        mul_le_mul_of_nonneg_right (by linarith [mx.2.2.1]) (by linarith)
      refine x.trans ?_
      have y : (1 + u) * (1 + u) ≤ 1 + 3 * u := by
        have z : u * u ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hu
        linarith [show (1 + u) * (1 + u) = 1 + 2 * u + u * u by ring]
      have z := mul_le_mul_of_nonneg_left y (show 0 ≤ 2 * B.diag by linarith)
      linarith [show 2 * (B.diag * (1 + u)) * (1 + u) = 2 * B.diag * ((1 + u) * (1 + u)) by ring]
  have span : (spanH M B inner outer).IsFin ∧ 0 < (spanH M B inner outer).val ∧
      (spanH M B inner outer).val ≤ 2 * ellH B inner outer * (1 + 3 * u) := by
    have sw : spanH M B inner outer =
        outer.elim (M.mul_rn float64Two m) (fun o => pymin (M.sub_rn o inner) (M.mul_rn float64Two m)) := by
      unfold spanH
      rw [hm]
      cases outer <;> rfl
    rw [sw]
    cases houter : outer with
    | none => exact ⟨W.1, lt_of_lt_of_le one_pos W.2.1, W.2.2⟩
    | some o =>
      have ok := hout o houter
      have g := hgap o houter
      have i0 := hin.nonneg
      have df : |o.val - inner.val| ≤ 10 ^ 300 := by
        rw [abs_of_pos (sub_pos.2 g)]
        exact ((sub_le_self _ i0).trans ok.2.2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have l := litv M (x := o.val - inner.val) df
      have fo : IsFloat64Unbounded o.val := by
        obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin ok.1
        rw [ex]
        exact hx.1
      have fi : IsFloat64Unbounded (-inner.val) := by
        obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin (isFin_neg_iff.2 hin.1)
        rw [← val_neg, ex]
        exact hx.1
      have re := rn_add_err M fo fi
      rw [← sub_eq_add_neg] at re
      have d0 : 0 < o.val - inner.val := sub_pos.2 g
      rw [abs_of_pos d0] at re
      have up := (abs_le.1 re).2
      have dn := (abs_le.1 re).1
      have sp : 0 < M.rn (o.val - inner.val) := by
        have x : u * (o.val - inner.val) ≤ (1 / 2) * (o.val - inner.val) :=
          mul_le_mul_of_nonneg_right (by linarith) d0.le
        linarith
      have sf : (M.sub_rn o inner).IsFin := by rw [sub_lit M ok.1 hin.1]; exact l.1
      have sv' : (M.sub_rn o inner).val = M.rn (o.val - inner.val) := by rw [sub_lit M ok.1 hin.1]; exact l.2
      have sp' : 0 < (M.sub_rn o inner).val := by rw [sv']; exact sp
      have su : (M.sub_rn o inner).val ≤ 2 * (o.val - inner.val) * (1 + 3 * u) := by
        rw [sv']
        have x : 0 ≤ u * (o.val - inner.val) := mul_nonneg hu d0.le
        linarith [show 2 * (o.val - inner.val) * (1 + 3 * u) =
          2 * (o.val - inner.val) + 6 * (u * (o.val - inner.val)) by ring]
      show (pymin _ _).IsFin ∧ 0 < (pymin _ _).val ∧
        (pymin _ _).val ≤ 2 * min (o.val - inner.val) B.diag * (1 + 3 * u)
      have lt_iff : (M.mul_rn float64Two m).lt (M.sub_rn o inner) ↔
          (M.mul_rn float64Two m).val < (M.sub_rn o inner).val := by
        obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin W.1
        obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin sf
        rw [ex, ey]
        exact Iff.rfl
      have two_min : 2 * min (o.val - inner.val) B.diag * (1 + 3 * u) =
          min (2 * (o.val - inner.val) * (1 + 3 * u)) (2 * B.diag * (1 + 3 * u)) := by
        rw [mul_min_of_nonneg _ _ zero_le_two, min_mul_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ 1 + 3 * u)]
      unfold pymin
      split_ifs with h
      · have h' := lt_iff.1 h
        refine ⟨W.1, lt_of_lt_of_le one_pos W.2.1, ?_⟩
        rw [two_min]
        exact le_min (h'.le.trans su) W.2.2
      · have h' : (M.sub_rn o inner).val ≤ (M.mul_rn float64Two m).val :=
          le_of_not_gt fun c => h (lt_iff.2 c)
        refine ⟨sf, sp', ?_⟩
        rw [two_min]
        exact le_min su (h'.trans W.2.2)
  have ec : candidate M H B inner outer lo hi t0 t1 =
      M.div_rn (M.mul_rn (M.add_rn (gap M H lo hi t0 t1)
        (M.mul_rn (M.mul_rn (lit M (64 * u)) (farH H B)) (tiltH M H lo hi t0 t1))) (M.sub_rn t1 t0))
        (spanH M B inner outer) := rfl
  refine ⟨by rw [ec]; exact pos_div M span.1 span.2.1 num, fun fin => ?_⟩
  rw [ec] at fin ⊢
  have nf := div_rn_isFin_left M fin
  have n1f := (mul_rn_isFin_args M nf).1
  have p2f := (add_rn_isFin_args M n1f).2
  have tf := (mul_rn_isFin_args M p2f).2
  have T1 := tilt1 tf
  rw [e1] at fin nf n1f p2f ⊢
  -- value by value
  generalize tiltH M H lo hi t0 t1 = T at fin nf n1f p2f tf T1 ⊢
  generalize lit M ((lit M (64 * u)).val * (farH H B).val) = P1 at fin nf n1f p2f P1low P1lo P1pos p1 ⊢
  have P1f : P1.IsFin := (mul_rn_isFin_args M p2f).1
  have step : ∀ x : ℝ, 1 / 10 ^ 200 ≤ x → (lit M x).IsFin → x * (1 - u) ≤ (lit M x).val := by
    intro x hx h
    have r := rn_two M (x := x) (le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 200 ≤ 250))) hx)
    rw [show (lit M x).val = M.rn x from roundRNVal_val M h]
    exact r.1
  have m1 : (1 : ℝ) / 10 ^ 15 ≤ P1.val * T.val := P1lo.trans (le_mul_of_one_le_right P1pos.le T1)
  have m1' : (1 : ℝ) / 10 ^ 200 ≤ P1.val * T.val := le_trans (by norm_num) m1
  have e2 : M.mul_rn P1 T = lit M (P1.val * T.val) := mul_lit M P1f tf
  rw [e2] at fin nf n1f p2f ⊢
  have P2 := step _ m1' p2f
  generalize lit M (P1.val * T.val) = p2v at fin nf n1f p2f P2 ⊢
  have P2low : P1.val * (1 - u) ≤ p2v.val :=
    le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right P1pos.le T1) (by linarith)) P2
  have e3 : M.add_rn (gap M H lo hi t0 t1) p2v = lit M ((gap M H lo hi t0 t1).val + p2v.val) := add_lit M gf p2f
  rw [e3] at fin nf n1f ⊢
  have low2 : (1 : ℝ) / 10 ^ 16 ≤ p2v.val := by
    refine le_trans ?_ P2low
    have x : (1 : ℝ) / 10 ^ 15 * (1 / 2) ≤ P1.val * (1 - u) :=
      mul_le_mul P1lo (by linarith) (by norm_num) P1pos.le
    exact le_trans (by norm_num) x
  have N1 := step ((gap M H lo hi t0 t1).val + p2v.val)
    (le_trans (by norm_num) (le_add_of_nonneg_of_le g0 low2)) n1f
  have N1low : (1 : ℝ) / 10 ^ 17 ≤ (lit M ((gap M H lo hi t0 t1).val + p2v.val)).val := by
    refine le_trans ?_ N1
    have x : (1 : ℝ) / 10 ^ 16 * (1 / 2) ≤ ((gap M H lo hi t0 t1).val + p2v.val) * (1 - u) :=
      mul_le_mul (le_add_of_nonneg_of_le g0 low2) (by linarith) (by norm_num)
        (add_nonneg g0 (le_trans (by positivity) low2))
    exact le_trans (by norm_num) x
  generalize lit M ((gap M H lo hi t0 t1).val + p2v.val) = n1v at fin nf n1f N1 N1low ⊢
  have e4 : M.mul_rn n1v (M.sub_rn t1 t0) = lit M (n1v.val * (M.sub_rn t1 t0).val) := mul_lit M n1f wf
  rw [e4] at fin nf ⊢
  have Wlow : (t1.val - t0.val) * (1 - u) ≤ (M.sub_rn t1 t0).val := by
    rw [ew, wd.2]
    exact rw'.1
  have W16 : (1 : ℝ) / 10 ^ 16 ≤ (M.sub_rn t1 t0).val := by
    refine le_trans ?_ Wlow
    have x : (99 : ℝ) / 10 ^ 16 * (1 / 2) ≤ (t1.val - t0.val) * (1 - u) :=
      mul_le_mul D0 (by linarith) (by norm_num) Δ0.le
    exact le_trans (by norm_num) x
  have prod : (1 : ℝ) / 10 ^ 17 * (1 / 10 ^ 16) ≤ n1v.val * (M.sub_rn t1 t0).val :=
    mul_le_mul N1low W16 (by positivity) (le_trans (by positivity) N1low)
  have N := step (n1v.val * (M.sub_rn t1 t0).val) (le_trans (by norm_num) prod) nf
  have Nlow : (1 : ℝ) / 10 ^ 34 ≤ (lit M (n1v.val * (M.sub_rn t1 t0).val)).val := by
    refine le_trans ?_ N
    have x : (1 : ℝ) / 10 ^ 17 * (1 / 10 ^ 16) * (1 / 2) ≤ n1v.val * (M.sub_rn t1 t0).val * (1 - u) :=
      mul_le_mul prod (by linarith) (by norm_num) (le_trans (by positivity) prod)
    exact le_trans (by norm_num) x
  generalize lit M (n1v.val * (M.sub_rn t1 t0).val) = nv at fin nf N Nlow ⊢
  have e5 : M.div_rn nv (spanH M B inner outer) = lit M (nv.val / (spanH M B inner outer).val) :=
    div_lit M nf span.1 span.2.1.ne'
  rw [e5] at fin ⊢
  have sle : (spanH M B inner outer).val ≤ 10 ^ 6 := by
    refine span.2.2.trans ?_
    have dg : B.diag ≤ 100000 := by
      refine (Real.sqrt_le_left (by norm_num)).2 ?_
      have a := pow_le_pow_left₀ (le_trans (by norm_num) (show (6 : ℝ) / 5 ≤ B.r1.val - B.r0.val by linarith [hB.wr]))
        (show B.r1.val - B.r0.val ≤ 60000 by linarith [hB.r1le]) 2
      have b := pow_le_pow_left₀ (le_trans (by norm_num) (show (6 : ℝ) / 5 ≤ B.z1.val - B.z0.val by linarith [hB.wz]))
        (show B.z1.val - B.z0.val ≤ 60000 by linarith [hB.z1le]) 2
      exact (add_le_add a b).trans (by norm_num)
    have e : ellH B inner outer ≤ 100000 := by
      unfold ellH
      cases outer with
      | none => exact dg
      | some o => exact (min_le_right _ _).trans dg
    have x : 2 * ellH B inner outer * (1 + 3 * u) ≤ 2 * 100000 * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left e zero_le_two) (by linarith) (by linarith) (by norm_num)
    exact x.trans (by norm_num)
  have quo : (1 : ℝ) / 10 ^ 34 / 10 ^ 6 ≤ nv.val / (spanH M B inner outer).val :=
    div_le_div₀ (le_trans (by positivity) Nlow) Nlow span.2.1 sle
  have Q := step (nv.val / (spanH M B inner outer).val) (le_trans (by norm_num) quo) fin
  have key : nv.val * (1 - u) ≤
      (lit M (nv.val / (spanH M B inner outer).val)).val * (2 * ellH B inner outer * (1 + 3 * u)) := by
    have q0 : 0 ≤ (lit M (nv.val / (spanH M B inner outer).val)).val :=
      le_trans (mul_nonneg (le_trans (by positivity) quo) (by linarith)) Q
    refine le_trans ?_ (mul_le_mul_of_nonneg_left span.2.2 q0)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right Q span.2.1.le)
    rw [mul_right_comm, div_mul_cancel₀ _ span.2.1.ne']
  refine le_trans ?_ key
  -- the chain of factors
  have g64 : ((gap M H lo hi t0 t1).val + 64 * u * B.far) * (1 - 10 * u) ≤ n1v.val := by
    refine le_trans ?_ N1
    have a : 64 * u * B.far * (1 - 9 * u) ≤ p2v.val := by
      refine le_trans ?_ P2low
      refine le_trans ?_ (mul_le_mul_of_nonneg_right P1low (show (0 : ℝ) ≤ 1 - u by linarith))
      have x : 1 - 9 * u ≤ (1 - 8 * u) * (1 - u) := by
        linarith [mul_nonneg hu hu, show (1 - 8 * u) * (1 - u) = 1 - 9 * u + 8 * (u * u) by ring]
      have y := mul_le_mul_of_nonneg_left x (show 0 ≤ 64 * u * B.far from
        mul_nonneg (mul_nonneg (by norm_num) hu) (far_nonneg B))
      linarith [show 64 * u * B.far * ((1 - 8 * u) * (1 - u)) = 64 * u * B.far * (1 - 8 * u) * (1 - u) by ring]
    have F0 : 0 ≤ 64 * u * B.far := mul_nonneg (mul_nonneg (by norm_num) hu) (far_nonneg B)
    have b : ((gap M H lo hi t0 t1).val + 64 * u * B.far) * (1 - 9 * u) ≤ (gap M H lo hi t0 t1).val + p2v.val := by
      have c := mul_nonneg hu g0
      linarith [show ((gap M H lo hi t0 t1).val + 64 * u * B.far) * (1 - 9 * u) =
        (gap M H lo hi t0 t1).val - 9 * (u * (gap M H lo hi t0 t1).val) + 64 * u * B.far * (1 - 9 * u) by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b (show (0 : ℝ) ≤ 1 - u by linarith))
    rw [mul_assoc ((gap M H lo hi t0 t1).val + 64 * u * B.far)]
    refine mul_le_mul_of_nonneg_left ?_ (add_nonneg g0 F0)
    linarith [mul_nonneg hu hu, show (1 - 9 * u) * (1 - u) = 1 - 10 * u + 9 * (u * u) by ring]
  have S0 : 0 ≤ (gap M H lo hi t0 t1).val + 64 * u * B.far :=
    add_nonneg g0 (mul_nonneg (mul_nonneg (by norm_num) hu) (far_nonneg B))
  have n10 : 0 ≤ n1v.val := le_trans (by positivity) N1low
  have h1 : (((gap M H lo hi t0 t1).val + 64 * u * B.far) * (1 - 10 * u)) * ((t1.val - t0.val) * (1 - u)) ≤
      n1v.val * (M.sub_rn t1 t0).val :=
    mul_le_mul g64 Wlow (mul_nonneg Δ0.le (by linarith)) n10
  have h2 : (((gap M H lo hi t0 t1).val + 64 * u * B.far) * (1 - 10 * u)) * ((t1.val - t0.val) * (1 - u)) * (1 - u) ≤
      nv.val := le_trans (mul_le_mul_of_nonneg_right h1 (by linarith)) N
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 1 - u by linarith))
  have fac : 1 - 13 * u ≤ (1 - 10 * u) * (1 - u) * (1 - u) * (1 - u) := by
    have a : (1 - 10 * u) * (1 - u) * (1 - u) * (1 - u) =
        1 - 13 * u + (33 * (u * u) - 31 * (u * u * u) + 10 * (u * u * u * u)) := by ring
    have b : u * u * u ≤ u * u * 1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hu hu)
    have c : 0 ≤ u * u * u * u := mul_nonneg (mul_nonneg (mul_nonneg hu hu) hu) hu
    linarith [mul_nonneg hu hu]
  have z := mul_le_mul_of_nonneg_left fac (mul_nonneg S0 Δ0.le)
  refine le_trans z (le_of_eq ?_)
  ring

end defect.projected.Pieces
