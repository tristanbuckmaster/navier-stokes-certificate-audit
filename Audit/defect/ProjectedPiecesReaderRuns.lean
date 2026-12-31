import Audit.defect.ProjectedPiecesReader

/-!
# `defect/projected.py`, pieces: the calls have results

Page: `projected.md`, `ring_pieces` (lines 76-131) and `piece_rules` (lines 228-271). The theorems about these calls
speak of all results. Here results exist.

* `defect.projected.ring_pieces.exists_row`: a run which keeps a row (lines 108-130 for one pair of marks). The
  marks themselves (lines 93-103) stay outside Lean, as in `ProjectedPiecesContract.lean`.
* the example after it meets the hypotheses of `ring_pieces.left_out_none`.
* `defect.projected.piece_rules.exists_result`: lines 239-270 return with 8 nodes, for stand-in library functions.
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory

namespace defect.projected

open Pieces

/-! ### The hypotheses can be met, and the calls have results -/

/-- `b` is not above `c + m` if it is not above the number `c`. -/
lemma le_add_held (M : ArithModel) {b c m : Float64Val} (hb : b.IsFin) (hc : c.IsFin) (hm : m.IsFin)
    (m0 : 0 ≤ m.val) (bc : b.val ≤ c.val) (small : |c.val + m.val| ≤ 10 ^ 300) : b.le (M.add_rn c m) := by
  have q := litv M small
  rw [add_lit M hc hm]
  refine (le_fin hb q.1).2 ?_
  rw [q.2]
  have k := rn_mono M (show b.val ≤ c.val + m.val by linarith)
  obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin hb
  have e : M.rn b.val = b.val := by
    rw [ex]
    exact rn_of_isFloat64 M hx
  rwa [e] at k

/-- **`ring_pieces` has a result with a row**: the cell `[0,2] × [0,2]`, the ring `[0, ∞)`, the marks `0` and `1/2`
(the data of the example of `ring_pieces.contract`, which meets its hypotheses). -/
theorem ring_pieces.exists_row (M : ArithModel) :
    ∃ s, s ∈ pieces_loop M (Host.nearest M) ⟨float64Zero, float64Two, float64Zero, float64Two⟩ float64Zero none
      [float64Zero, lit M (1 / 2)] float64Zero ∧ s.1.length = 1 := by
  set H := Host.nearest M with hHd
  set B : Box := ⟨float64Zero, float64Two, float64Zero, float64Two⟩ with hBd
  set h := lit M (1 / 2) with hhd
  have hH : HostOk H := Host.nearest_ok M
  have hu := u_nonneg
  have hu1 := u_hi
  have z0 : float64Zero.val = 0 := val_float64Zero
  have two : float64Two.val = 2 := val_float64Two
  have rz : RadOk float64Zero := ⟨isFin_float64Zero, Or.inl z0, by rw [z0]; positivity⟩
  have box : BoxOk B :=
    ⟨rz, rz, isFin_float64Two, isFin_float64Two,
      by show float64Zero.val + 6 / 5 ≤ float64Two.val; rw [z0, two]; norm_num,
      by show float64Zero.val + 6 / 5 ≤ float64Two.val; rw [z0, two]; norm_num,
      by show float64Two.val ≤ 60000; rw [two]; norm_num, by show float64Two.val ≤ 60000; rw [two]; norm_num⟩
  have hh : h.IsFin ∧ h.val = 1 / 2 := by
    have l := litv M (x := 1 / 2) (by
      rw [abs_of_nonneg (by norm_num)]
      exact le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)))
    refine ⟨l.1, l.2.trans (rn_of_isFloat64 M ?_)⟩
    have e : (1 : ℝ) / 2 = ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) := by norm_num
    rw [e]
    exact ⟨⟨1, -1, by norm_num, by norm_num, rfl⟩, by
      refine le_trans ?_ (two_zpow_le_omegaMax (e := 0) (by norm_num))
      norm_num⟩
  have small : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 := by
    refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
    exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 100))
  have mg := margin_spec M hH box
  have mle := margin_le_one M hH box
  have big : (10 : ℝ) ^ 1 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  -- the upper side `2 / cos`
  set hi : Side := ⟨.zed, float64Two⟩ with hid
  have rt : RadOk float64Two := box.ok_r1
  have cos_low' : ∀ e : ℝ, 0 ≤ e → e ≤ 3 / 5 → 41 / 50 ≤ Real.cos e := by
    intro e e0 e1
    have a : 1 - e ^ 2 / 2 ≤ Real.cos e := Real.one_sub_sq_div_two_le_cos
    have b : e ^ 2 ≤ (3 / 5) ^ 2 := pow_le_pow_left₀ e0 e1 2
    have c : (41 : ℝ) / 50 ≤ 1 - (3 / 5) ^ 2 / 2 := by norm_num
    linarith
  have zed : ∀ e : ℝ, (e = 0 ∨ 1 / 10 ^ 100 ≤ e) → 0 ≤ e → e ≤ 3 / 5 →
      (edge M H hi e).IsFin ∧ 19 / 10 ≤ (edge M H hi e).val ∧ (edge M H hi e).val ≤ 5 / 2 := by
    intro e he e0 e1
    have c := cos_low' e e0 e1
    have pi3 := Real.pi_gt_three
    have ep : e ≤ π / 2 + 1 / 10 ^ 14 := by
      have : (0 : ℝ) ≤ 1 / 10 ^ 14 := by positivity
      linarith
    rcases edge_spec M hH hi rt e he ep with ⟨-, ⟨k, -⟩ | ⟨-, k⟩⟩ | ⟨f, a, b, -⟩
    · exact absurd k (by simp [hid])
    · exfalso
      have : (2 : ℝ) / 10 ^ 15 < 41 / 50 := by norm_num
      linarith
    have me : min e (π / 2) = e := min_eq_left (by linarith)
    rw [me] at a b
    have v : sv hi e = 2 / Real.cos e := by
      show float64Two.val / Real.cos e = _
      rw [two]
    rw [v] at a b
    have cp : 0 < Real.cos e := lt_of_lt_of_le (by norm_num) c
    have l : 2 ≤ 2 / Real.cos e := by
      rw [le_div_iff₀ cp]
      linarith [Real.cos_le_one e]
    have g : 2 / Real.cos e ≤ 100 / 41 := by
      rw [div_le_iff₀ cp]
      linarith
    refine ⟨f, le_trans ?_ a, b.trans ?_⟩
    · have k : (19 : ℝ) / 10 ≤ (1 - 7 * (1112 / 10 ^ 19)) * 2 := by norm_num
      refine k.trans (mul_le_mul (by linarith) l (by norm_num) ?_)
      have k' : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
      linarith
    · have k : (1 + 7 * (1112 / 10 ^ 19)) * (100 / 41) ≤ (5 : ℝ) / 2 := by norm_num
      exact (mul_le_mul (by linarith) g (div_nonneg zero_le_two cp.le) (by positivity)).trans k
  -- the middle
  have md := abs_le.1 (middle_spec M isFin_float64Zero hh.1 z0.ge
    (by rw [z0, hh.2]; norm_num) (by rw [hh.2]; norm_num))
  rw [z0, hh.2] at md
  have c1 : (middle M float64Zero h).val ≤ 3 / 5 := by
    have k : (1112 : ℝ) / 10 ^ 19 ≤ 1 / 10 := by norm_num
    linarith [md.2]
  have c0 : (1 : ℝ) / 10 ≤ (middle M float64Zero h).val := by
    have k : (1112 : ℝ) / 10 ^ 19 ≤ 1 / 10 := by norm_num
    linarith [md.1]
  have zc := zed (middle M float64Zero h).val (Or.inr (small.trans c0)) (le_trans (by norm_num) c0) c1
  have z00 := zed 0 (Or.inl rfl) le_rfl (by norm_num)
  have zh := zed (1 / 2) (Or.inr (small.trans (by norm_num))) (by norm_num) (by norm_num)
  have zend : ∀ e, e = float64Zero ∨ e = h →
      (edge M H hi e.val).IsFin ∧ 19 / 10 ≤ (edge M H hi e.val).val ∧ (edge M H hi e.val).val ≤ 5 / 2 := by
    intro e he
    rcases he with rfl | rfl
    · rw [z0]; exact z00
    · rw [hh.2]; exact zh
  -- the lower side `0`
  set lo : Side := ⟨.const, float64Zero⟩ with lod
  have lo_in : lo ∈ below B float64Zero := mem_below.2 (Or.inl rfl)
  have hi_in : hi ∈ above B none := mem_above.2 (Or.inr (Or.inr rfl))
  have le0 : ∀ e, ∀ s ∈ below B float64Zero, edge M H s e = float64Zero := by
    intro e s hs
    rcases mem_below.1 hs with rfl | ⟨k, -⟩ | ⟨k, -⟩
    · rfl
    · exact absurd k (by show ¬ 0 < float64Zero.val; rw [z0]; exact lt_irrefl _)
    · exact absurd k (by show ¬ 0 < float64Zero.val; rw [z0]; exact lt_irrefl _)
  have leo : ∀ e, edge M H lo e = float64Zero := fun e => rfl
  have neg : (M.sub_rn float64Zero (margin M H B)).IsFin ∧ (M.sub_rn float64Zero (margin M H B)).val ≤ 0 := by
    have q := litv M (x := float64Zero.val - (margin M H B).val) (by
      rw [z0, zero_sub, abs_neg, abs_of_nonneg mg.2.1]
      exact mle.trans (one_le_pow₀ (by norm_num)))
    rw [sub_lit M isFin_float64Zero mg.1]
    refine ⟨q.1, ?_⟩
    rw [q.2]
    have k := rn_mono M (show float64Zero.val - (margin M H B).val ≤ 0 by rw [z0]; linarith [mg.2.1])
    rwa [rn_zero] at k
  have ext : Extremal M H B float64Zero none lo hi float64Zero.val h.val := by
    have conv : ∀ e : ℝ, e = float64Zero.val ∨ e = h.val → ∃ t : Float64Val, (t = float64Zero ∨ t = h) ∧ e = t.val := by
      intro e he
      rcases he with rfl | rfl
      exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩]
    refine ⟨fun s hs e _ => ?_, fun s hs e he => ?_, fun e he => ?_⟩
    · rw [le0 e s hs, leo]
      refine (le_fin neg.1 isFin_float64Zero).2 ?_
      rw [z0]
      exact neg.2
    · obtain ⟨t, ht, rfl⟩ := conv e he
      have zt := zend t ht
      have bound : ∀ c : ℝ, 0 ≤ c → c ≤ 5 → |c + (margin M H B).val| ≤ 10 ^ 300 := by
        intro c a b
        rw [abs_of_nonneg (add_nonneg a mg.2.1)]
        exact (add_le_add b mle).trans (le_trans (by norm_num) big)
      have self : (edge M H hi t.val).le (M.add_rn (edge M H hi t.val) (margin M H B)) :=
        le_add_held M zt.1 zt.1 mg.1 mg.2.1 le_rfl (bound _ (le_trans (by norm_num) zt.2.1)
          (zt.2.2.trans (by norm_num)))
      rcases mem_above.1 hs with ⟨o, k, -⟩ | rfl | rfl
      · cases k
      swap
      · exact self
      rcases ht with rfl | rfl
      · have inf : edge M H ⟨.rho, B.r1⟩ float64Zero.val = .posInf := by
          show (if 0 < (H.sin float64Zero.val).val then M.div_rn float64Two (H.sin float64Zero.val) else .posInf)
            = .posInf
          rw [if_neg]
          rw [z0, hH.sin_zero]
          exact lt_irrefl _
        have add : M.add_rn .posInf (margin M H B) = .posInf := by
          obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin mg.1
          rw [ex, M.add_rn_eq]
          rfl
        rw [inf, add]
        obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin zt.1
        rw [ex]
        trivial
      · have pi3 := Real.pi_gt_three
        have hp : h.val ≤ π / 2 + 1 / 10 ^ 14 := by
          have : (0 : ℝ) ≤ 1 / 10 ^ 14 := by positivity
          rw [hh.2]; linarith
        rcases edge_spec M hH ⟨.rho, B.r1⟩ box.ok_r1 h.val (Or.inr (small.trans (by rw [hh.2]; norm_num))) hp with
          ⟨-, ⟨-, k⟩ | ⟨k, -⟩⟩ | ⟨f, a, b, -⟩
        · rw [hh.2] at k
          exact absurd k (by norm_num)
        · exact absurd k (by simp)
        have me : min h.val (π / 2) = 1 / 2 := by rw [hh.2]; exact min_eq_left (by linarith)
        rw [me] at a b
        have v : sv ⟨.rho, B.r1⟩ (1 / 2) = 2 / Real.sin (1 / 2) := by
          show float64Two.val / Real.sin (1 / 2) = _
          rw [two]
        rw [v] at a b
        have sp : 0 < Real.sin (1 / 2) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
        have s4 : 4 ≤ 2 / Real.sin (1 / 2) := by
          rw [le_div_iff₀ sp]
          linarith [Real.sin_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
        have s5 : 2 / Real.sin (1 / 2) ≤ 9 / 2 := by
          rw [div_le_iff₀ sp]
          have k := Real.sin_ge_sub_cube (x := 1 / 2) (by norm_num)
          have k2 : (4 : ℝ) / 9 ≤ 1 / 2 - (1 / 2) ^ 3 / 6 := by norm_num
          linarith
        have rl : 3 ≤ (edge M H ⟨.rho, B.r1⟩ h.val).val := by
          refine le_trans ?_ a
          have k : (3 : ℝ) ≤ (1 - 7 * (1112 / 10 ^ 19)) * 4 := by norm_num
          refine k.trans (mul_le_mul (by linarith) s4 (by norm_num) ?_)
          have k' : (7 : ℝ) * (1112 / 10 ^ 19) ≤ 1 := by norm_num
          linarith
        have ru : (edge M H ⟨.rho, B.r1⟩ h.val).val ≤ 5 := by
          refine b.trans ?_
          have k : (1 + 7 * (1112 / 10 ^ 19)) * (9 / 2) ≤ (5 : ℝ) := by norm_num
          exact (mul_le_mul (by linarith) s5 (div_nonneg zero_le_two sp.le) (by positivity)).trans k
        exact le_add_held M zt.1 f mg.1 mg.2.1 (zt.2.2.trans (le_trans (by norm_num) rl))
          (bound _ (le_trans (by norm_num) rl) ru)
    · obtain ⟨t, ht, rfl⟩ := conv e he
      have zt := zend t ht
      rw [leo]
      exact (le_fin neg.1 zt.1).2 (neg.2.trans (le_trans (by norm_num) zt.2.1))
  have wide : ¬ (M.sub_rn h float64Zero).lt (lit M (1 / 10 ^ 14)) := by
    intro w
    have k := short_width M (t0 := float64Zero) (t1 := h)
      ⟨isFin_float64Zero, Or.inl z0, by rw [z0]; linarith [Real.pi_pos]⟩
      ⟨hh.1, Or.inr (small.trans (by rw [hh.2]; norm_num)), by rw [hh.2]; linarith [Real.pi_gt_three]⟩ w
    rw [z0, hh.2, sub_zero] at k
    have b : (1 : ℝ) / 10 ^ 14 * (1 + u) ≤ 1 / 10 ^ 14 * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have c : (1 : ℝ) / 10 ^ 14 * 2 < 1 / 2 := by norm_num
    linarith
  have full : ¬ (edge M H hi (middle M float64Zero h).val).le (edge M H lo (middle M float64Zero h).val) := by
    intro k
    rw [leo, le_fin zc.1 isFin_float64Zero, z0] at k
    linarith [zc.2.1]
  have step : (some (⟨float64Zero, h, lo, hi⟩ : Row), float64Zero) ∈
      interval_step M H B float64Zero none float64Zero h float64Zero :=
    ⟨fun w => absurd w wide, fun _ => ⟨lo, lo_in, hi, hi_in, fun e => absurd e full, fun _ => ⟨ext, rfl⟩⟩⟩
  exact ⟨([⟨float64Zero, h, lo, hi⟩], float64Zero), ⟨_, step, ([], float64Zero), rfl, rfl⟩, rfl⟩

/-- The hypotheses of `left_out_none` can be met: the cell `[1,3] × [0,2]` and the polar cell `[0, 0]`, whose angles
end below the first corner of the cell. -/
example (M : ArithModel) :
    let H := Host.nearest M
    let B : Box := ⟨float64One, lit M 3, float64Zero, float64Two⟩
    BoxOk B ∧ min float64Zero.val (H.atan2 B.r1.val B.z0.val).val <
      max float64Zero.val (H.atan2 B.r0.val B.z1.val).val := by
  intro H B
  have z0 : float64Zero.val = 0 := val_float64Zero
  have one : float64One.val = 1 := val_float64One
  have two : float64Two.val = 2 := val_float64Two
  have three : (lit M 3).IsFin ∧ (lit M 3).val = 3 := by
    simpa using piece_rules.lit_int M 3 (by norm_num)
  have big : ∀ x : ℝ, 1 ≤ x → x ≤ 10 → 1 / 10 ^ 12 ≤ x ∧ x ≤ 10 ^ 100 := fun x a b =>
    ⟨le_trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num))) a,
      b.trans (le_self_pow₀ (by norm_num) (by norm_num))⟩
  have r1 : RadOk float64One :=
    ⟨isFin_float64One, Or.inr (by rw [one]; exact (big 1 le_rfl (by norm_num)).1),
      by rw [one]; exact (big 1 le_rfl (by norm_num)).2⟩
  have rz : RadOk float64Zero := ⟨isFin_float64Zero, Or.inl z0, by rw [z0]; positivity⟩
  have box : BoxOk B :=
    ⟨r1, rz, three.1, isFin_float64Two,
      by show float64One.val + 6 / 5 ≤ (lit M 3).val; rw [one, three.2]; norm_num,
      by show float64Zero.val + 6 / 5 ≤ float64Two.val; rw [z0, two]; norm_num,
      by show (lit M 3).val ≤ 60000; rw [three.2]; norm_num, by show float64Two.val ≤ 60000; rw [two]; norm_num⟩
  refine ⟨box, ?_⟩
  have p := first_pos (Host.nearest_ok M) box (show 0 < float64One.val by rw [one]; norm_num)
  rw [z0]
  exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le p (le_max_right _ _))

/-! ### `piece_rules` has a result -/

open piece_rules in
/-- With `log 1` in place of the three library values and `M = 0`, the counts are 8 and the call has a result. The
library functions of the example satisfy `LibOk` and `ExpOk`. -/
theorem piece_rules.exists_result (M : ArithModel) :
    ∃ (L : Lib) (m : ℝ → Float64Val), (∀ ρ ∈ rhos, LibOk L ρ) ∧ ExpOk L ∧ (∀ ρ ∈ rhos, (m ρ).IsFin) ∧
      ∃ r, r ∈ piece_rules.piece_rules M L float64One float64One float64One m m := by
  have one : float64One.val = 1 := val_float64One
  have two : float64Two.val = 2 := val_float64Two
  set L : Lib := ⟨fun _ => float64One, fun _ => float64One, fun _ => float64One⟩ with Ld
  refine ⟨L, fun _ => float64Zero, fun _ _ => ⟨⟨isFin_float64One, by show |float64One.val| ≤ 10; rw [one]; norm_num⟩,
      ⟨isFin_float64One, by show 1 / 4 ≤ float64One.val; rw [one]; norm_num,
        by show float64One.val ≤ 4; rw [one]; norm_num⟩⟩,
    ⟨fun _ _ => Or.inl ⟨isFin_float64One, by show 0 ≤ float64One.val; rw [one]; norm_num⟩⟩,
    fun _ _ => isFin_float64Zero, ?_⟩
  have int : ∀ k : ℤ, |k| ≤ 2 ^ 50 → (lit M (k : ℝ)).IsFin ∧ (lit M (k : ℝ)).val = k := lit_int M
  have l0 : (lit M 0).IsFin ∧ (lit M 0).val = 0 := by simpa using int 0 (by norm_num)
  have l1 : (lit M 1).IsFin ∧ (lit M 1).val = 1 := by simpa using int 1 (by norm_num)
  have l2 : (lit M 2).IsFin ∧ (lit M 2).val = 2 := by simpa using int 2 (by norm_num)
  have l8 : (lit M 8).IsFin ∧ (lit M 8).val = 8 := by simpa using int 8 (by norm_num)
  have l200 : (lit M 200).IsFin ∧ (lit M 200).val = 200 := by simpa using int 200 (by norm_num)
  have l9 : (lit M (10 ^ 9)).IsFin ∧ (lit M (10 ^ 9)).val = 10 ^ 9 :=
    lit_eq M _ (10 ^ 9) (by norm_num) (by norm_num)
  -- the numbers of one step
  have m' : M.add_rn float64Zero float64One = lit M 1 := by
    rw [add_lit M isFin_float64Zero isFin_float64One, val_float64Zero, one, zero_add]
  have s1 : M.sub_rn (lit M 1) float64One = lit M 0 := by
    rw [sub_lit M l1.1 isFin_float64One, l1.2, one, sub_self]
  have s2 : M.mul_rn float64Two float64One = lit M 2 := by
    rw [mul_lit M isFin_float64Two isFin_float64One, two, one, mul_one]
  have s3 : M.div_rn (lit M 0) (lit M 2) = lit M 0 := by
    rw [div_lit M l0.1 l2.1 (by rw [l2.2]; norm_num), l0.2, zero_div]
  have s4 : M.add_rn (lit M 0) float64One = lit M 1 := by
    rw [add_lit M l0.1 isFin_float64One, l0.2, one, zero_add]
  set A : ArithModel := Classical.choice arith_exists with hA
  have a4 : (lit A 4).IsFin ∧ (lit A 4).val = 4 := by
    simpa using lit_int A 4 (by norm_num)
  have cl : clamp (lit M 1) = lit A 4 := by
    obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin l1.1
    have xv : x = 1 := by
      have := l1.2
      rw [ex] at this
      exact this
    rw [ex]
    unfold clamp
    simp only
    rw [if_pos (by rw [xv]; norm_num)]
  have half : (lit M (4 / 8)).IsFin ∧ 1 / 4 ≤ (lit M (4 / 8)).val ∧ (lit M (4 / 8)).val ≤ 1 := by
    have q := litv M (x := 4 / 8) (by
      rw [abs_of_nonneg (by norm_num)]
      exact le_trans (by norm_num : (4 : ℝ) / 8 ≤ 1) (one_le_pow₀ (by norm_num)))
    have r := rn_two M (x := 4 / 8) (by norm_num)
    rw [← q.2] at r
    refine ⟨q.1, le_trans ?_ r.1, r.2.trans ?_⟩
    · have k : u ≤ 1 / 2 := le_trans u_hi (by norm_num)
      linarith
    · have k : u ≤ 1 / 2 := le_trans u_hi (by norm_num)
      linarith
  have ce : ceilF (lit M (4 / 8)) = lit A 1 := by
    obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin half.1
    have lo : 1 / 4 ≤ x := by
      have := half.2.1
      rw [ex] at this
      exact this
    have up : x ≤ 1 := by
      have := half.2.2
      rw [ex] at this
      exact this
    have c : ⌈x⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      norm_num
      exact ⟨by linarith, up⟩
    rw [ex]
    show lit A (⌈x⌉ : ℝ) = lit A 1
    rw [c, Int.cast_one]
  have a1 : (lit A 1).IsFin ∧ (lit A 1).val = 1 := by
    simpa using lit_int A 1 (by norm_num)
  have count : M.mul_rn (ceilF (M.div_rn (clamp (M.add_rn (M.div_rn (M.sub_rn (M.add_rn float64Zero float64One)
      float64One) (M.mul_rn float64Two float64One)) float64One)) (lit M 8))) (lit M 8) = lit M 8 := by
    rw [m', s1, s2, s3, s4, cl, div_lit M a4.1 l8.1 (by rw [l8.2]; norm_num), a4.2, l8.2, ce,
      mul_lit M a1.1 l8.1, a1.2, l8.2, one_mul]
  -- the loop
  have lt8 : (lit M 8).lt (lit M (10 ^ 9)) := by
    rw [lt_fin l8.1 l9.1, l8.2, l9.2]
    norm_num
  have not8 : ¬ (lit M 8).lt (lit M 8) := by
    rw [lt_fin l8.1 l8.1]
    exact lt_irrefl _
  have first : ∀ ρ, (step M L float64One float64Zero ρ ⟨lit M (10 ^ 9), float64Zero⟩).nodes = lit M 8 := by
    intro ρ
    unfold step
    simp only [Ld]
    rw [count, if_pos lt8]
  have keep : ∀ (ρ : ℝ) (s : State), s.nodes = lit M 8 → step M L float64One float64Zero ρ s = s := by
    intro ρ s e
    unfold step
    simp only [Ld]
    rw [count, if_neg (by rw [e]; exact not8)]
  have fold : ∀ (l : List ℝ) (s : State), s.nodes = lit M 8 →
      l.foldl (fun s ρ => step M L float64One float64Zero ρ s) s = s := by
    intro l
    induction l with
    | nil => exact fun s _ => rfl
    | cons a t ih =>
      intro s e
      rw [List.foldl_cons, keep a s e]
      exact ih s e
  have nodes : (rule M L float64One (fun _ => float64Zero)).nodes = lit M 8 := by
    unfold piece_rules.rule rhos
    rw [List.foldl_cons, fold _ _ (first _)]
    exact first _
  have le200 : (rule M L float64One (fun _ => float64Zero)).nodes.le (lit M 200) := by
    rw [nodes, le_fin l8.1 l200.1, l8.2, l200.2]
    norm_num
  exact ⟨_, le200, le200, rfl⟩

end defect.projected
