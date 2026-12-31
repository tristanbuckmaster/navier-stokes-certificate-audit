import Audit.holds.EnclosuresErrorsHelp

/-!
# `holds/enclosures.py`: `HoldErrors.cell_errors`, the test of a piece and the loop

Page: `enclosures.md`. The definitions and the statements are in `EnclosuresErrorsDefs.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

namespace HoldErrors.cell_errors

open err

/-! ## The loop, lines 606-639 -/

private lemma mid_spec (M : ArithModel) (lo hi : Float64Val) (fl : lo.IsFin) (fh : hi.IsFin)
    (h : lo.val ≤ hi.val) (sl : |lo.val| ≤ 5800) (sh : |hi.val| ≤ 5800) :
    (mid M lo hi).IsFin ∧ lo.val ≤ (mid M lo hi).val ∧ (mid M lo hi).val ≤ hi.val ∧ |(mid M lo hi).val| ≤ 5800 := by
  have ul := isFloat64Unbounded_val fl
  have uh := isFloat64Unbounded_val fh
  have big : (5800 : ℝ) * 2 ≤ omegaMax := by
    refine le_trans ?_ (two_zpow_le_omegaMax (e := 14) (by norm_num))
    norm_num
  have l1 := abs_le.1 sl
  have l2 := abs_le.1 sh
  have s1 : 2 * lo.val ≤ M.rn (lo.val + hi.val) := le_rn_of_le M (two_mul_unbounded ul) (by linarith)
  have s2 : M.rn (lo.val + hi.val) ≤ 2 * hi.val := by
    rw [← rn_of_unbounded M (two_mul_unbounded uh)]
    exact rn_mono M (by linarith)
  have af : (M.add_rn lo hi).IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨fl, fh, ?_⟩
    rw [abs_le]; constructor <;> linarith [l1.1, l1.2, l2.1, l2.2]
  have av := add_rn_val M af
  have two0 : float64Two.val ≠ 0 := by rw [val_float64Two]; norm_num
  have q1 : lo.val ≤ M.rn ((M.add_rn lo hi).val / 2) := le_rn_of_le M ul (by rw [av]; linarith)
  have q2 : M.rn ((M.add_rn lo hi).val / 2) ≤ hi.val := by
    conv_rhs => rw [← rn_of_unbounded M uh]
    exact rn_mono M (by rw [av]; linarith)
  have mf : (mid M lo hi).IsFin := by
    unfold mid
    rw [div_rn_finite M af isFin_float64Two two0, roundRNVal_isFin_iff, val_float64Two, abs_le]
    constructor <;> linarith [l1.1, l1.2, l2.1, l2.2]
  have mv : (mid M lo hi).val = M.rn ((M.add_rn lo hi).val / 2) := by
    unfold mid at mf ⊢
    rw [div_rn_val M af isFin_float64Two mf, val_float64Two]
  refine ⟨mf, mv ▸ q1, mv ▸ q2, ?_⟩
  rw [mv, abs_le]; constructor <;> linarith [l1.1, l2.2]

private lemma within_refl (p : Piece) : Within p p :=
  ⟨rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

private lemma within_trans {p q r : Piece} (h : Within p q) (k : Within q r) : Within p r := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := k
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, b6.trans a6, a7.trans b7, b8.trans a8,
    a9.trans b9⟩

/-- A list of good parts of `q` that covers `q`. -/
private def Cover (L : List Piece) (q : Piece) : Prop :=
  (∀ p ∈ L, Good p ∧ Within p q) ∧ ∀ v k : ℝ, Mem q v k → ∃ p ∈ L, Mem p v k

private lemma cover_self {q : Piece} (g : Good q) : Cover [q] q :=
  ⟨fun p hp => by
    rw [List.mem_singleton] at hp; subst hp; exact ⟨g, within_refl _⟩,
   fun v k h => ⟨q, by simp, h⟩⟩

private lemma cover_outer (M : ArithModel) {q : Piece} (g : Good q) : Cover (split_outer M q) q := by
  obtain ⟨mf, m1, m2, m3⟩ := mid_spec M _ _ g.a_fin g.b_fin g.ab g.a_size g.b_size
  refine ⟨fun p hp => ?_, fun v k h => ?_⟩
  · simp only [split_outer, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨⟨g.a_fin, mf, g.c_fin, g.d_fin, m1, g.cd, g.a_size, m3, g.c_size, g.d_size⟩,
        rfl, rfl, rfl, rfl, rfl, le_rfl, m2, le_rfl, le_rfl⟩
    · exact ⟨⟨mf, g.b_fin, g.c_fin, g.d_fin, m2, g.cd, m3, g.b_size, g.c_size, g.d_size⟩,
        rfl, rfl, rfl, rfl, rfl, m1, le_rfl, le_rfl, le_rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [split_outer, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rcases le_total v (mid M q.row.a q.row.b).val with hv | hv
    · exact Or.inl ⟨h1, hv, h3, h4⟩
    · exact Or.inr ⟨hv, h2, h3, h4⟩

private lemma cover_inner (M : ArithModel) {q : Piece} (g : Good q) : Cover (split_inner M q) q := by
  obtain ⟨mf, m1, m2, m3⟩ := mid_spec M _ _ g.c_fin g.d_fin g.cd g.c_size g.d_size
  refine ⟨fun p hp => ?_, fun v k h => ?_⟩
  · simp only [split_inner, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨⟨g.a_fin, g.b_fin, g.c_fin, mf, g.ab, m1, g.a_size, g.b_size, g.c_size, m3⟩,
        rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl, le_rfl, m2⟩
    · exact ⟨⟨g.a_fin, g.b_fin, mf, g.d_fin, g.ab, m2, g.a_size, g.b_size, m3, g.d_size⟩,
        rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl, m1, le_rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [split_inner, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rcases le_total k (mid M q.c q.d).val with hk | hk
    · exact Or.inl ⟨h1, h2, h3, hk⟩
    · exact Or.inr ⟨h1, h2, hk, h4⟩

private lemma cover_halves (M : ArithModel) {q : Piece} (g : Good q) (c0 c1 : Bool) : Cover (halves M q c0 c1) q := by
  have h : Cover (if c0 then split_outer M q else [q]) q := by
    split
    · exact cover_outer M g
    · exact cover_self g
  unfold halves
  set L := if c0 then split_outer M q else [q] with hL
  cases c1
  · exact h
  simp only [if_true]
  refine ⟨fun p hp => ?_, fun v k hm => ?_⟩
  · obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hp
    have := (cover_inner M (h.1 x hx).1).1 p hp
    exact ⟨this.1, within_trans this.2 (h.1 x hx).2⟩
  · obtain ⟨x, hx, hxm⟩ := h.2 v k hm
    obtain ⟨p, hp, hpm⟩ := (cover_inner M (h.1 x hx).1).2 v k hxm
    exact ⟨p, List.mem_flatMap.2 ⟨x, hx, hp⟩, hpm⟩

theorem loop.contract : loop.Contract := by
  intro M β tst n
  induction n with
  | zero =>
    intro ps _ out hout
    cases ps with
    | nil =>
      rw [loop, Prog.mem_pure] at hout
      subst hout
      exact ⟨fun p hp => absurd hp List.not_mem_nil, fun q hq => absurd hq List.not_mem_nil⟩
    | cons q qs =>
      rw [loop] at hout
      exact (Prog.mem_any.1 hout).elim
  | succ n ih =>
    intro ps good out hout
    cases ps with
    | nil =>
      rw [loop, Prog.mem_pure] at hout
      subst hout
      exact ⟨fun p hp => absurd hp List.not_mem_nil, fun q hq => absurd hq List.not_mem_nil⟩
    | cons q qs =>
      rw [loop, Prog.mem_bind] at hout
      obtain ⟨res, hres, hout⟩ := hout
      rw [Prog.mem_bind] at hout
      obtain ⟨rest, hrest, hout⟩ := hout
      rw [Prog.mem_pure] at hout
      rw [Prog.mem_each] at hres
      have gget : ∀ a : Fin (q :: qs).length, Good ((q :: qs).get a) := fun a => good _ (List.get_mem _ _)
      -- the list of the next round is read off `hrest`
      have IH0 := fun g => ih _ g rest hrest
      have IH := IH0 fun x hx => by
        obtain ⟨a, _, hx⟩ := List.mem_flatMap.1 hx
        split at hx
        · exact ((cover_halves M (gget a) _ _).1 x hx).1
        · exact absurd hx List.not_mem_nil
      subst hout
      refine ⟨fun p hp => ?_, fun x hx v k hm => ?_⟩
      · rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨a, _, ha⟩ := List.mem_filterMap.1 hp
          split at ha
          · exact absurd ha (by simp)
          rename_i hc
          obtain rfl := Option.some.inj ha
          refine ⟨⟨_, List.get_mem _ _, within_refl _⟩, ?_⟩
          have h := hres a
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
          have e : res a = (false, false, (res a).2.2) := Prod.ext hc.1 (Prod.ext hc.2 rfl)
          rwa [e] at h
        · obtain ⟨⟨x, hx, hw⟩, ht⟩ := IH.1 p hp
          obtain ⟨a, _, hx'⟩ := List.mem_flatMap.1 hx
          split at hx'
          · exact ⟨⟨_, List.get_mem _ _, within_trans hw ((cover_halves M (gget a) _ _).1 x hx').2⟩, ht⟩
          · exact absurd hx' List.not_mem_nil
      · obtain ⟨a, ha⟩ := List.get_of_mem hx
        by_cases hc : ((res a).1 || (res a).2.1) = true
        · obtain ⟨y, hy, hym⟩ := (cover_halves M (gget a) (res a).1 (res a).2.1).2 v k (ha ▸ hm)
          obtain ⟨p, hp, hpm, hpw⟩ := IH.2 y
            (List.mem_flatMap.2 ⟨a, List.mem_finRange a, by rw [if_pos hc]; exact hy⟩) v k hym
          refine ⟨p, List.mem_append_right _ hp, hpm, ?_⟩
          exact within_trans hpw (ha ▸ ((cover_halves M (gget a) _ _).1 y hy).2)
        · refine ⟨((q :: qs).get a, (res a).2.2), List.mem_append_left _ ?_, ha ▸ hm, ha ▸ within_refl _⟩
          exact List.mem_filterMap.2 ⟨a, List.mem_finRange a, by rw [if_neg hc]⟩

/-- There is a result if the test keeps every piece. -/
theorem loop.exists_result (M : ArithModel) (ps : List Piece) :
    ∃ out, out ∈ loop M (fun _ => (pure (false, false, ()) : Prog (Bool × Bool × Unit))) 1 ps := by
  cases ps with
  | nil => rw [loop]; exact Prog.exists_pure _
  | cons q qs =>
    rw [loop]
    refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_pure _) fun res hres => ?_
    refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
    have e : ∀ a, res a = (false, false, ()) := fun a => hres a
    have h0 : ((List.finRange (q :: qs).length).flatMap fun a =>
        if (res a).1 || (res a).2.1 then halves M ((q :: qs).get a) (res a).1 (res a).2.1 else []) = [] :=
      List.flatMap_eq_nil_iff.2 fun a _ => by rw [e a]; rfl
    rw [h0, loop]; exact Prog.exists_pure _

/-! ## The test of a piece, lines 612-621 -/

private lemma not_lt_bound {x y : Float64Val} (hx : x.IsFin) (M : ArithModel) {a b : Float64Val} (ha : a.IsFin)
    (hb : b.IsFin) (hy : y = M.mul_rn a b) (h0 : 0 ≤ a.val * b.val) (h : ¬ Float64Val.lt x y) :
    y.IsFin ∧ y.val ≤ x.val := by
  obtain ⟨xv, hxv, rfl⟩ := exists_finite_of_isFin hx
  have e : y = roundRNVal M.rn M.rn_mem (a.val * b.val) := by rw [hy, mul_rn_finite M ha hb]
  rw [e] at h ⊢
  unfold roundRNVal at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨trivial, not_lt.1 h⟩
  · exact absurd trivial h
  · have z : a.val * b.val = 0 := le_antisymm (not_lt.1 h2) h0
    rw [z, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

open Classical in
theorem test.contract : test.Contract := by
  intro M ι maj rho lebesgue tol Mo hmaj hMo hge hrho lf l1 l2 tf t0 t1 out hout h0 h1 quiet i
  unfold piece at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨o, ho, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨_, hreq, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  subst hout
  rw [Prog.mem_require] at hreq
  simp only at h0 h1 quiet ⊢
  have nc0 : ¬ coarse M o lebesgue tol 0 := of_decide_eq_false h0
  have nc1 : ¬ coarse M o lebesgue tol 1 := of_decide_eq_false h1
  have small_eps := hreq nc0 nc1
  unfold test at ho
  rw [Prog.mem_bind] at ho
  obtain ⟨pw, hpw, ho⟩ := ho
  rw [Prog.mem_bind] at ho
  obtain ⟨cheb, hcheb, ho⟩ := ho
  rw [Prog.mem_bind] at ho
  obtain ⟨m1, hm1, ho⟩ := ho
  rw [Prog.mem_bind] at ho
  obtain ⟨low, hlow, ho⟩ := ho
  rw [Prog.mem_pure] at ho
  subst ho
  simp only at small_eps quiet nc0 nc1 ⊢
  rw [Prog.mem_each] at hpw hcheb hm1 hlow
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have eta : etaMin / 2 ≤ 1 / 10 ^ 200 := by
    have h : etaMin ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
      unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h' : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 200 := by
      rw [zpow_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h1 : (10 : ℝ) ^ 200 ≤ (2 ^ 10) ^ 67 := by
        refine le_trans (show (10 : ℝ) ^ 200 ≤ (10 ^ 3) ^ 67 by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) ?_
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      refine h1.trans ?_
      rw [← pow_mul]
      exact_mod_cast pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 10 * 67 ≤ 1022 by norm_num)
    have e0 : 0 ≤ etaMin := etaMin_pos.le
    linarith
  -- the powers of the ellipse numbers
  have pwspec : ∀ r, (pw r).IsFin ∧ (1 - 6 * u) * (rho r).val ^ (-18 : ℤ) ≤ (pw r).val ∧ (pw r).val ≤ 1 + 6 * u := by
    intro r
    obtain ⟨rf, r1, r2⟩ := hrho r
    have rpos : 0 < (rho r).val := lt_of_lt_of_le (by norm_num) r1
    set y := (rho r).val ^ (-18 : ℤ) with hy
    have ypos : 0 < y := zpow_pos rpos _
    have yle : y ≤ 1 := by
      rw [hy, zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_zpow₀ (le_trans (by norm_num) r1) (by norm_num))
    have yge : 1 / 10 ^ 250 ≤ y := by
      have e : y = 1 / (rho r).val ^ 18 := by rw [hy, zpow_neg, inv_eq_one_div]; norm_cast
      rw [e]
      refine one_div_le_one_div_of_le (pow_pos rpos _) ?_
      refine (pow_le_pow_left₀ rpos.le r2 18).trans ?_
      refine (pow_le_pow_left₀ (by norm_num) (show (15 : ℝ) ≤ 10 ^ 2 by norm_num) 18).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have ya : |y| = y := abs_of_pos ypos
    have := hpw r rf (Or.inr (by rw [← hy, ya]; exact tiny_le yge)) (by
      rw [← hy, ya]
      refine yle.trans ?_
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
      exact le_trans (by norm_num) (two_zpow_le_omegaMax (e := 1) (by norm_num)))
    rw [← hy, ya] at this
    have h := abs_le.1 this.2
    have h6 := mul_le_mul_of_nonneg_left yle (show 0 ≤ 6 * u by positivity)
    refine ⟨this.1, by linarith [h.1], by linarith [h.2]⟩
  -- one quotient of line 612
  have key : ∀ a r, (ratio M (maj a r i) (rho r) (pw r)).IsFin →
      (maj a r i).IsFin ∧ 0 ≤ (ratio M (maj a r i) (rho r) (pw r)).val ∧
      (Monitor.small (maj a r i).val (ratio M (maj a r i) (rho r) (pw r)) = false →
        (1 + 98 / 100 / 10 ^ 9) * delta (Mo a r i) (rho r).val ≤ (ratio M (maj a r i) (rho r) (pw r)).val ∧
        ((maj a r i).val = 0 → (ratio M (maj a r i) (rho r) (pw r)).val = 0) ∧
        ((maj a r i).val ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ (ratio M (maj a r i) (rho r) (pw r)).val)) := by
    intro a r hf
    obtain ⟨rf, r1, r2⟩ := hrho r
    have h1a := mul_rn_isFin_args M hf
    set t := M.mul_rn float64Two (maj a r i) with ht
    set s := M.sub_rn (rho r) float64One with hs
    set q := M.div_rn t s with hq
    have tf : t.IsFin := div_rn_isFin_left M h1a.1
    have mf : (maj a r i).IsFin := (mul_rn_isFin_args M tf).2
    set m := (maj a r i).val with hm
    have m0 : 0 ≤ m := (hmaj a r i).2 mf
    have rm1 : (1 : ℝ) / 2 ≤ (rho r).val - 1 := by linarith
    have half : M.rn (1 / 2) = 1 / 2 := by
      have := rn_of_unbounded M (isFloat64Unbounded_zpow (e := -1) (by norm_num))
      simpa [one_div] using this
    have sf : s.IsFin := by
      refine (sub_rn_isFin_iff M).2 ⟨rf, isFin_float64One, ?_⟩
      rw [val_float64One]
      exact fin_of_le M (by linarith) (le_trans (show (rho r).val - 1 ≤ 10 ^ 2 by linarith)
        (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have sv : s.val = M.rn ((rho r).val - 1) := by rw [hs, sub_rn_val M sf, val_float64One]
    have shalf : 1 / 2 ≤ s.val := by rw [sv, ← half]; exact rn_mono M rm1
    have sle : s.val ≤ (1 + u) * ((rho r).val - 1) := by
      rw [sv]; exact rn_le_of_normal M (tiny_le (le_trans (by norm_num) rm1))
    have spos : 0 < s.val := lt_of_lt_of_le (by norm_num) shalf
    have tv : t.val = M.rn (2 * m) := by rw [ht, mul_rn_val M tf, val_float64Two]
    have t0' : 0 ≤ t.val := by rw [tv]; exact rn_nonneg M (by linarith)
    have qv : q.val = M.rn (t.val / s.val) := by rw [hq, div_rn_val M tf sf h1a.1]
    have q0 : 0 ≤ q.val := by rw [qv]; exact rn_nonneg M (div_nonneg t0' spos.le)
    have pwp := pwspec r
    have rpos : 0 < (rho r).val := lt_of_lt_of_le (by norm_num) r1
    have y0 : 0 ≤ (rho r).val ^ (-18 : ℤ) := (zpow_pos rpos _).le
    have h6 : 0 ≤ 1 - 6 * u := by unfold u; norm_num
    have pw0 : 0 ≤ (pw r).val := le_trans (mul_nonneg h6 y0) pwp.2.1
    have vv : (ratio M (maj a r i) (rho r) (pw r)).val = M.rn (q.val * (pw r).val) := by
      unfold ratio at hf ⊢
      rw [mul_rn_val M hf]
    refine ⟨mf, by rw [vv]; exact rn_nonneg M (mul_nonneg q0 pw0), fun qt => ?_⟩
    have mz : m = 0 → (ratio M (maj a r i) (rho r) (pw r)).val = 0 := by
      intro h
      have tz : t.val = 0 := by rw [tv, h, mul_zero, rn_zero]
      have qz : q.val = 0 := by rw [qv, tz, zero_div, rn_zero]
      rw [vv, qz, zero_mul, rn_zero]
    have big : m ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ (ratio M (maj a r i) (rho r) (pw r)).val := by
      intro h
      rw [Monitor.small_eq_false] at qt
      refine le_of_not_gt fun hc => h (qt hf ?_)
      rw [abs_of_nonneg (by rw [vv]; exact rn_nonneg M (mul_nonneg q0 pw0))]
      exact hc
    refine ⟨?_, mz, big⟩
    have mMo := hge a r i mf
    have Mo0 := hMo a r i
    rcases eq_or_ne m 0 with h | h
    · have : Mo a r i = 0 := by
        refine le_antisymm ?_ Mo0
        rw [← hm, h] at mMo
        have c : (0 : ℝ) < 1 + 99 / 100 / 10 ^ 9 := by positivity
        by_contra hc
        exact absurd mMo (not_le.2 (mul_pos c (not_le.1 hc)))
      rw [this, delta, mul_zero, zero_div, mul_zero, mz h]
    have yb := big h
    have p2 : ∀ a b : ℤ, a ≤ b → (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := fun a b h => zpow_le_zpow_right₀ (by norm_num) h
    have qpw : (2 : ℝ) ^ (-1022 : ℤ) ≤ q.val * (pw r).val :=
      normal_of_big M (by rw [← vv]; exact (p2 _ _ (by norm_num)).trans yb)
    have ylow : (1 - u) * (q.val * (pw r).val) ≤ (ratio M (maj a r i) (rho r) (pw r)).val := by
      rw [vv]; exact rn_ge_of_normal M qpw
    have yup : (ratio M (maj a r i) (rho r) (pw r)).val ≤ (1 + u) * (q.val * (pw r).val) := by
      rw [vv]; exact rn_le_of_normal M qpw
    have qbig : (2 : ℝ) ^ (-1002 : ℤ) ≤ q.val := by
      have h2 : (1 + u) * (pw r).val ≤ 2 := by
        have a1 := mul_le_mul_of_nonneg_left pwp.2.2 (show 0 ≤ 1 + u by linarith)
        have a2 : (1 + u) * (1 + 6 * u) ≤ 2 := by unfold u; norm_num
        linarith
      have h3 : (ratio M (maj a r i) (rho r) (pw r)).val ≤ q.val * 2 := by
        refine yup.trans (le_of_eq_of_le (show (1 + u) * (q.val * (pw r).val) = q.val * ((1 + u) * (pw r).val) by
          ring) (mul_le_mul_of_nonneg_left h2 q0))
      have e : (2 : ℝ) ^ (-1000 : ℤ) = 4 * (2 : ℝ) ^ (-1002 : ℤ) := by
        rw [show (-1000 : ℤ) = 2 + (-1002) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      have pos : (0 : ℝ) < (2 : ℝ) ^ (-1002 : ℤ) := zpow_pos (by norm_num) _
      linarith
    have tsn : (2 : ℝ) ^ (-1022 : ℤ) ≤ t.val / s.val :=
      normal_of_big M (by rw [← qv]; exact (p2 _ _ (by norm_num)).trans qbig)
    have qlow : (1 - u) * (t.val / s.val) ≤ q.val := by rw [qv]; exact rn_ge_of_normal M tsn
    have qup : q.val ≤ (1 + u) * (t.val / s.val) := by rw [qv]; exact rn_le_of_normal M tsn
    have tbig : (2 : ℝ) ^ (-1004 : ℤ) ≤ t.val := by
      have h2 : (1 + u) * (t.val / s.val) ≤ t.val * 4 := by
        have a1 : t.val / s.val ≤ t.val * 2 := by
          rw [div_le_iff₀ spos]
          have := mul_le_mul_of_nonneg_left shalf (mul_nonneg t0' (by norm_num : (0 : ℝ) ≤ 2))
          linarith
        have a2 : 1 + u ≤ 2 := by unfold u; norm_num
        have := mul_le_mul a2 a1 (div_nonneg t0' spos.le) (by norm_num)
        linarith
      have e : (2 : ℝ) ^ (-1002 : ℤ) = 4 * (2 : ℝ) ^ (-1004 : ℤ) := by
        rw [show (-1002 : ℤ) = 2 + (-1004) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      linarith [qbig.trans (qup.trans h2)]
    have mn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 * m :=
      normal_of_big M (by rw [← tv]; exact (p2 _ _ (by norm_num)).trans tbig)
    have tlow : (1 - u) * (2 * m) ≤ t.val := by rw [tv]; exact rn_ge_of_normal M mn
    set y := (rho r).val ^ (-18 : ℤ) with hy
    set d := (rho r).val - 1 with hd
    have dpos : 0 < d := lt_of_lt_of_le (by norm_num) rm1
    have up : 0 < 1 + u := by linarith
    have c1 : (1 - u) * (2 * m) / ((1 + u) * d) ≤ t.val / s.val :=
      div_le_div₀ t0' tlow spos sle
    have c2 : (1 - u) * ((1 - u) * (2 * m) / ((1 + u) * d)) ≤ q.val :=
      (mul_le_mul_of_nonneg_left c1 hu0).trans qlow
    have X0 : 0 ≤ (1 - u) * ((1 - u) * (2 * m) / ((1 + u) * d)) :=
      mul_nonneg hu0 (div_nonneg (mul_nonneg hu0 (by linarith)) (mul_pos up dpos).le)
    have c3 := mul_le_mul_of_nonneg_left (mul_le_mul c2 pwp.2.1 (mul_nonneg h6 y0) q0) hu0
    refine le_trans ?_ (c3.trans ylow)
    have ey : y = 1 / (rho r).val ^ 18 := by rw [hy, zpow_neg, inv_eq_one_div]; norm_cast
    have e1 : (1 - u) * ((1 - u) * ((1 - u) * (2 * m) / ((1 + u) * d)) * ((1 - 6 * u) * y))
        = ((1 - u) ^ 3 * (1 - 6 * u) / (1 + u)) * (2 * m / (d * (rho r).val ^ 18)) := by
      rw [ey]
      have := dpos.ne'
      have := up.ne'
      have := (pow_pos rpos 18).ne'
      field_simp
    rw [e1]
    have e2 : delta (Mo a r i) (rho r).val = 2 * Mo a r i / (d * (rho r).val ^ 18) := rfl
    rw [e2]
    have den : 0 < d * (rho r).val ^ 18 := mul_pos dpos (pow_pos rpos _)
    have kap : 1 + 98 / 100 / 10 ^ 9 ≤ (1 - u) ^ 3 * (1 - 6 * u) / (1 + u) * (1 + 99 / 100 / 10 ^ 9) := by
      unfold u; norm_num
    have kap0 : 0 ≤ (1 - u) ^ 3 * (1 - 6 * u) / (1 + u) := div_nonneg (mul_nonneg (pow_nonneg hu0 _) h6) up.le
    have mm : (1 + 99 / 100 / 10 ^ 9) * (2 * Mo a r i / (d * (rho r).val ^ 18)) ≤ 2 * m / (d * (rho r).val ^ 18) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) den.le
    have Mo1 : 0 ≤ 2 * Mo a r i / (d * (rho r).val ^ 18) := div_nonneg (by linarith) den.le
    refine (mul_le_mul_of_nonneg_right kap Mo1).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left mm kap0
  -- the two axes
  have nc : ∀ a, (∀ j, (cheb a j).IsFin) ∧
      ∀ j, ¬ Float64Val.lt (M.div_rn tol float64Two) (M.mul_rn (cheb a j) (![float64One, lebesgue] a)) := by
    intro a
    have h : ¬ coarse M ⟨pw, cheb, low, fun i => M.mul_rn (lit M (1 / 10 ^ 9)) (low i), fun i => M.add_rn
        (M.add_rn (M.mul_rn (M.add_rn (cheb 0 i) (M.mul_rn lebesgue (cheb 1 i))) float64Two)
          (M.mul_rn (lit M (1 / 10 ^ 9)) (low i)))
        (M.mul_rn (lit M (1 / 10 ^ 100)) (if Float64Val.lt float64Zero (M.mul_rn (lit M (1 / 10 ^ 9)) (low i))
          then float64One else float64Zero))⟩ lebesgue tol a := by
      fin_cases a
      · exact nc0
      · exact nc1
    rw [coarse, not_or, not_not, not_exists] at h
    exact ⟨h.2, h.1⟩
  have pick : ∀ a, ∃ r, cheb a i = ratio M (maj a r i) (rho r) (pw r) := fun a => by
    have := hcheb a
    rw [Prog.mem_each] at this
    exact (this i).1
  obtain ⟨r0, e0⟩ := pick 0
  obtain ⟨r1, e1⟩ := pick 1
  obtain ⟨a', ea⟩ : ∃ a, low i = m1 a i := (hlow i).1
  obtain ⟨r', er⟩ : ∃ r, m1 a' i = maj a' r i := by
    have := hm1 a'
    rw [Prog.mem_each] at this
    exact (this i).1
  have elow : low i = maj a' r' i := ea.trans er
  have f0 : (ratio M (maj 0 r0 i) (rho r0) (pw r0)).IsFin := e0 ▸ (nc 0).1 i
  have f1 : (ratio M (maj 1 r1 i) (rho r1) (pw r1)).IsFin := e1 ▸ (nc 1).1 i
  obtain ⟨mf0, c00, k0⟩ := key 0 r0 f0
  obtain ⟨mf1, c10, k1⟩ := key 1 r1 f1
  have K0 := k0 (quiet.1 0 r0 i)
  have K1 := k1 (quiet.1 1 r1 i)
  rw [← e0] at c00 K0 f0
  rw [← e1] at c10 K1 f1
  set c0 := cheb 0 i with hc0
  set c1 := cheb 1 i with hc1
  -- the tolerance
  have two0 : float64Two.val ≠ 0 := by rw [val_float64Two]; norm_num
  have halftol : 0 ≤ tol.val / float64Two.val ∧ tol.val / float64Two.val ≤ 1 / 10 ^ 7 := by
    rw [val_float64Two]
    exact ⟨by positivity, by linarith⟩
  have tvu : M.rn (tol.val / float64Two.val) ≤ 11 / 10 ^ 8 := by
    refine (rn_up M halftol.1 halftol.2).trans ?_
    have : (1 + u) * (1 / 10 ^ 7) + 1 / 10 ^ 200 ≤ 11 / 10 ^ 8 := by unfold u; norm_num
    linarith
  have tqf : (M.div_rn tol float64Two).IsFin := by
    rw [div_rn_finite M tf isFin_float64Two two0, roundRNVal_isFin_iff]
    exact fin_of_le M halftol.1 (halftol.2.trans (le_trans (show (1 : ℝ) / 10 ^ 7 ≤ 1 by norm_num)
      (one_le_pow₀ (by norm_num))))
  have tqv : (M.div_rn tol float64Two).val ≤ 11 / 10 ^ 8 := by
    rw [div_rn_val M tf isFin_float64Two tqf]; exact tvu
  have B0 : c0.val ≤ 11 / 10 ^ 8 := by
    have h := not_lt_bound tqf M f0 isFin_float64One rfl (by rw [val_float64One, mul_one]; exact c00)
      (by simpa using (nc 0).2 i)
    rw [mul_rn_val M h.1, val_float64One, mul_one, rn_of_unbounded M (isFloat64Unbounded_val f0)] at h
    exact h.2.trans tqv
  have lpos : 0 ≤ lebesgue.val := le_trans (by norm_num) l1
  have B1 : (M.mul_rn c1 lebesgue).IsFin ∧ M.rn (c1.val * lebesgue.val) ≤ 11 / 10 ^ 8 := by
    have h := not_lt_bound tqf M f1 lf rfl (mul_nonneg c10 lpos) (by simpa using (nc 1).2 i)
    refine ⟨h.1, ?_⟩
    rw [← mul_rn_val M h.1]; exact h.2.trans tqv
  set p1 := M.mul_rn lebesgue c1 with hp1
  have p1v0 : M.rn (lebesgue.val * c1.val) ≤ 11 / 10 ^ 8 := by rw [mul_comm]; exact B1.2
  have p10 : 0 ≤ lebesgue.val * c1.val := mul_nonneg lpos c10
  have p1f : p1.IsFin := by
    refine (mul_rn_isFin_iff M).2 ⟨lf, f1, ?_⟩
    rw [abs_of_nonneg (rn_nonneg M p10)]
    refine p1v0.trans (le_trans (show (11 : ℝ) / 10 ^ 8 ≤ 2 ^ (0 : ℤ) by norm_num) ?_)
    exact two_zpow_le_omegaMax (by norm_num)
  have p1v : p1.val = M.rn (lebesgue.val * c1.val) := mul_rn_val M p1f
  have p1n : 0 ≤ p1.val := by rw [p1v]; exact rn_nonneg M p10
  have p1le : p1.val ≤ 11 / 10 ^ 8 := p1v ▸ p1v0
  set S := M.add_rn c0 p1 with hS
  have S0 : 0 ≤ c0.val + p1.val := add_nonneg c00 p1n
  have Sup : M.rn (c0.val + p1.val) ≤ 23 / 10 ^ 8 := by
    refine (rn_up M S0 (show c0.val + p1.val ≤ 22 / 10 ^ 8 by linarith)).trans ?_
    have : (1 + u) * (22 / 10 ^ 8) + 1 / 10 ^ 200 ≤ 23 / 10 ^ 8 := by unfold u; norm_num
    linarith
  have Sf : S.IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨f0, p1f, ?_⟩
    exact fin_of_le M S0 (le_trans (show c0.val + p1.val ≤ 1 by linarith) (one_le_pow₀ (by norm_num)))
  have Sv : S.val = M.rn (c0.val + p1.val) := add_rn_val M Sf
  have Sn : 0 ≤ S.val := by rw [Sv]; exact rn_nonneg M S0
  have Sle : S.val ≤ 23 / 10 ^ 8 := Sv ▸ Sup
  set T := M.mul_rn S float64Two with hT
  have T2 : M.rn (S.val * 2) = 2 * S.val := by
    rw [mul_comm]
    exact rn_of_unbounded M (two_mul_unbounded (isFloat64Unbounded_val Sf))
  have Tf : T.IsFin := by
    refine (mul_rn_isFin_iff M).2 ⟨Sf, isFin_float64Two, ?_⟩
    rw [val_float64Two, T2, abs_of_nonneg (by linarith)]
    refine le_trans (show 2 * S.val ≤ 2 ^ (0 : ℤ) by rw [zpow_zero]; linarith) ?_
    exact two_zpow_le_omegaMax (by norm_num)
  have Tv : T.val = 2 * S.val := by rw [hT, mul_rn_val M Tf, val_float64Two, T2]
  -- the last term
  set l9 := lit M (1 / 10 ^ 9) with hl9
  have l9s := lit_spec M (x := 1 / 10 ^ 9) (by positivity)
    (le_trans (show (1 : ℝ) / 10 ^ 9 ≤ 1 by norm_num) (one_le_pow₀ (by norm_num)))
  have l9ge : (1 - u) * (1 / 10 ^ 9) ≤ l9.val := by
    rw [hl9, l9s.2]; exact rn_ge_of_normal M (tiny_le (by
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have l9n : 0 ≤ l9.val := le_trans (mul_nonneg hu0 (by positivity)) l9ge
  set eps := M.mul_rn l9 (low i) with heps
  have big51 := lit_spec M (x := 10 ^ 51) (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big51v : (lit M (10 ^ 51)).val ≤ 11 * 10 ^ 50 := by
    rw [big51.2]
    refine (rn_up M (by positivity) le_rfl).trans ?_
    have : (1 + u) * 10 ^ 51 + 1 / 10 ^ 200 ≤ 11 * 10 ^ 50 := by unfold u; norm_num
    linarith
  have lownn : NonNegOrInf (low i) := elow ▸ hmaj a' r' i
  have epsnn : NonNegOrInf eps := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin l9s.1 l9n) lownn
  have epslt : Float64Val.lt eps (lit M (10 ^ 51)) := small_eps i
  have epsf : eps.IsFin := by
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin big51.1
    rw [e] at epslt
    revert epslt epsnn
    cases eps with
    | finite _ _ => intro _ _; trivial
    | posInf => intro _ h; exact h.elim
    | negInf => intro h _; exact absurd rfl h.1
    | nan => intro _ h; exact h.elim
  have epsle : eps.val ≤ 11 * 10 ^ 50 := by
    obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin epsf
    obtain ⟨c, hc, ec⟩ := exists_finite_of_isFin big51.1
    have h2 := epslt
    rw [ea, ec] at h2
    have h3 : eps.val < (lit M (10 ^ 51)).val := by rw [ea, ec]; exact h2
    exact h3.le.trans big51v
  have epsn : 0 ≤ eps.val := epsnn.2 epsf
  have lowf : (low i).IsFin := (mul_rn_isFin_args M epsf).2
  set A := M.add_rn T eps with hA
  have A0 : 0 ≤ T.val + eps.val := by rw [Tv]; linarith
  have Aup : M.rn (T.val + eps.val) ≤ 12 * 10 ^ 50 := by
    refine (rn_up M A0 (show T.val + eps.val ≤ 111 * 10 ^ 49 by
      rw [Tv]; have : (1 : ℝ) ≤ 10 ^ 49 := one_le_pow₀ (by norm_num); linarith)).trans ?_
    have : (1 + u) * (111 * 10 ^ 49) + 1 / 10 ^ 200 ≤ 12 * 10 ^ 50 := by unfold u; norm_num
    linarith
  have Af : A.IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨Tf, epsf, ?_⟩
    refine fin_of_le M A0 (le_trans (show T.val + eps.val ≤ 10 ^ 52 by rw [Tv]; linarith)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have Av : A.val = M.rn (T.val + eps.val) := add_rn_val M Af
  set ind := if Float64Val.lt float64Zero eps then float64One else float64Zero with hind
  have indf : ind.IsFin ∧ 0 ≤ ind.val ∧ ind.val ≤ 1 := by
    rw [hind]; split
    · exact ⟨isFin_float64One, by rw [val_float64One]; norm_num, by rw [val_float64One]⟩
    · exact ⟨isFin_float64Zero, by rw [val_float64Zero], by rw [val_float64Zero]; norm_num⟩
  set l100 := lit M (1 / 10 ^ 100) with hl100
  have l100s := lit_spec M (x := 1 / 10 ^ 100) (by positivity)
    (le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
  have l100ge : (1 - u) * (1 / 10 ^ 100) ≤ l100.val := by
    rw [hl100, l100s.2]; exact rn_ge_of_normal M (tiny_le (by
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have l100pos : 0 < l100.val := by
    refine lt_of_lt_of_le (mul_pos ?_ (by positivity)) l100ge
    unfold u; norm_num
  have l100le : l100.val ≤ 1 := by
    rw [hl100, l100s.2]
    exact (rn_mono M (show (1 : ℝ) / 10 ^ 100 ≤ 1 by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))).trans (le_of_eq (rn_one M))
  set B := M.mul_rn l100 ind with hB
  have B00 : 0 ≤ l100.val * ind.val := mul_nonneg l100pos.le indf.2.1
  have Ble1 : l100.val * ind.val ≤ 1 := mul_le_one₀ l100le indf.2.1 indf.2.2
  have Bf : B.IsFin := by
    refine (mul_rn_isFin_iff M).2 ⟨l100s.1, indf.1, ?_⟩
    exact fin_of_le M B00 (Ble1.trans (one_le_pow₀ (by norm_num)))
  have Bv : B.val = M.rn (l100.val * ind.val) := mul_rn_val M Bf
  have Bn : 0 ≤ B.val := by rw [Bv]; exact rn_nonneg M B00
  have Ble : B.val ≤ 1 := by rw [Bv, ← rn_one M]; exact rn_mono M Ble1
  set R := M.add_rn A B with hR
  have An : 0 ≤ A.val := by rw [Av]; exact rn_nonneg M A0
  have Ale : A.val ≤ 12 * 10 ^ 50 := Av ▸ Aup
  have R0 : 0 ≤ A.val + B.val := add_nonneg An Bn
  have Rsum : A.val + B.val ≤ 13 * 10 ^ 50 := by
    have : (1 : ℝ) ≤ 10 ^ 50 := one_le_pow₀ (by norm_num)
    linarith
  have Rup : M.rn (A.val + B.val) ≤ 3 * 10 ^ 51 := by
    refine (rn_up M R0 Rsum).trans ?_
    have : (1 + u) * (13 * 10 ^ 50) + 1 / 10 ^ 200 ≤ 3 * 10 ^ 51 := by unfold u; norm_num
    linarith
  have Rf : R.IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨Af, Bf, ?_⟩
    refine fin_of_le M R0 (Rsum.trans (le_trans (show (13 : ℝ) * 10 ^ 50 ≤ 10 ^ 52 by norm_num)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have Rv : R.val = M.rn (A.val + B.val) := add_rn_val M Rf
  have Rge : (1 - u) * (A.val + B.val) ≤ R.val := by
    rw [Rv]; exact rn_add_ge M (isFloat64Unbounded_val Af) (isFloat64Unbounded_val Bf) R0
  have Age : (1 - u) * (T.val + eps.val) ≤ A.val := by
    rw [Av]; exact rn_add_ge M (isFloat64Unbounded_val Tf) (isFloat64Unbounded_val epsf) A0
  -- the sum of the two axes
  have Sge : (1 - u) * (c0.val + p1.val) ≤ S.val := by
    rw [Sv]; exact rn_add_ge M (isFloat64Unbounded_val f0) (isFloat64Unbounded_val p1f) S0
  have p1ge : (1 - u) * (519 / 100 * c1.val) ≤ p1.val := by
    have h519 : 519 / 100 * c1.val ≤ lebesgue.val * c1.val := mul_le_mul_of_nonneg_right l1 c10
    rcases eq_or_ne (maj 1 r1 i).val 0 with h | h
    · rw [K1.2.1 h, mul_zero, mul_zero]; exact p1n
    have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ lebesgue.val * c1.val := by
      have a1 : c1.val ≤ lebesgue.val * c1.val := le_mul_of_one_le_left c10 (le_trans (by norm_num) l1)
      exact le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (K1.2.2 h)) a1
    rw [p1v]
    exact (mul_le_mul_of_nonneg_left h519 hu0).trans (rn_ge_of_normal M big)
  have epsge : (1 - u) ^ 2 * (1 / 10 ^ 9) * ((1 + 99 / 100 / 10 ^ 9) * Mo a' r' i) ≤ eps.val := by
    have mf' : (maj a' r' i).IsFin := elow ▸ lowf
    have mMo := hge a' r' i mf'
    rcases eq_or_ne (low i).val 0 with h | h
    · have : (1 + 99 / 100 / 10 ^ 9) * Mo a' r' i = 0 := by
        refine le_antisymm ?_ (mul_nonneg (by positivity) (hMo _ _ _))
        rw [← elow, h] at mMo; exact mMo
      rw [this, mul_zero]; exact epsn
    have qt := quiet.2 i
    rw [Monitor.small_eq_false] at qt
    have eb : (2 : ℝ) ^ (-1000 : ℤ) ≤ eps.val := by
      refine le_of_not_gt fun hc => h (qt epsf ?_)
      rw [abs_of_nonneg epsn]; exact hc
    have ev : eps.val = M.rn (l9.val * (low i).val) := mul_rn_val M epsf
    have n9 : (2 : ℝ) ^ (-1022 : ℤ) ≤ l9.val * (low i).val :=
      normal_of_big M (by rw [← ev]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) eb)
    have low0 : 0 ≤ (low i).val := lownn.2 lowf
    have a1 : (1 - u) * (l9.val * (low i).val) ≤ eps.val := by rw [ev]; exact rn_ge_of_normal M n9
    have a2 : (1 + 99 / 100 / 10 ^ 9) * Mo a' r' i ≤ (low i).val := by rw [elow]; exact mMo
    have a3 := mul_le_mul l9ge a2 (mul_nonneg (by positivity) (hMo _ _ _)) l9n
    refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left a3 hu0).trans a1)
  refine ⟨Rf, Rv ▸ Rup, ?_, ?_⟩
  · refine ⟨r0, r1, a', r', mf0, mf1, elow ▸ lowf, ?_⟩
    set d0 := delta (Mo 0 r0 i) (rho r0).val with hd0
    set d1 := delta (Mo 1 r1 i) (rho r1).val with hd1
    have dnn : ∀ a r, 0 ≤ delta (Mo a r i) (rho r).val := by
      intro a r
      obtain ⟨_, q1, _⟩ := hrho r
      unfold delta
      exact div_nonneg (mul_nonneg (by norm_num) (hMo _ _ _))
        (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
    have s1 : (1 - u) * ((1 + 98 / 100 / 10 ^ 9) * d0 + (1 - u) * (519 / 100 * ((1 + 98 / 100 / 10 ^ 9) * d1)))
        ≤ S.val := by
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add K0.1 ?_) hu0) Sge
      refine le_trans ?_ p1ge
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left K1.1 (by norm_num)) hu0
    set k : ℝ := 1 + 98 / 100 / 10 ^ 9 with hk
    have k0' : 0 ≤ k := by rw [hk]; positivity
    have s2 : (1 - u) ^ 2 * k * (d0 + 519 / 100 * d1) ≤ S.val := by
      refine le_trans ?_ s1
      have h1 : (1 - u) * (k * d0) ≤ k * d0 :=
        mul_le_of_le_one_left (mul_nonneg k0' (dnn 0 r0)) one_sub_u_le_one
      have h2 := mul_le_mul_of_nonneg_left h1 hu0
      refine le_trans (le_of_eq (by ring :
        (1 - u) ^ 2 * k * (d0 + 519 / 100 * d1)
          = (1 - u) * ((1 - u) * (k * d0)) + (1 - u) * ((1 - u) * (519 / 100 * (k * d1))))) ?_
      rw [mul_add]
      exact add_le_add h2 le_rfl
    have r1' : (1 - u) ^ 2 * (2 * S.val + eps.val) ≤ R.val := by
      refine le_trans ?_ Rge
      rw [← Tv, sq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hu0
      linarith
    have fac : 1 ≤ (1 - u) ^ 4 * k := by rw [hk]; unfold u; norm_num
    have fac2 : 99 / 100 / 10 ^ 9 ≤ (1 - u) ^ 4 * (1 / 10 ^ 9) * (1 + 99 / 100 / 10 ^ 9) := by
      unfold u; norm_num
    have D0 : 0 ≤ d0 + 519 / 100 * d1 := add_nonneg (dnn 0 r0) (mul_nonneg (by norm_num) (dnn 1 r1))
    have part1 : 2 * (d0 + 519 / 100 * d1) ≤ (1 - u) ^ 2 * (2 * S.val) := by
      have a1 := mul_le_mul_of_nonneg_left s2 (pow_nonneg hu0 2)
      have a2 := mul_le_mul_of_nonneg_right fac D0
      have a3 : (1 - u) ^ 2 * ((1 - u) ^ 2 * k * (d0 + 519 / 100 * d1))
          = (1 - u) ^ 4 * k * (d0 + 519 / 100 * d1) := by ring
      linarith
    have part2 : 99 / 100 / 10 ^ 9 * Mo a' r' i ≤ (1 - u) ^ 2 * eps.val := by
      have a1 := mul_le_mul_of_nonneg_left epsge (pow_nonneg hu0 2)
      have a2 := mul_le_mul_of_nonneg_right fac2 (hMo a' r' i)
      have a3 : (1 - u) ^ 2 * ((1 - u) ^ 2 * (1 / 10 ^ 9) * ((1 + 99 / 100 / 10 ^ 9) * Mo a' r' i))
          = (1 - u) ^ 4 * (1 / 10 ^ 9) * (1 + 99 / 100 / 10 ^ 9) * Mo a' r' i := by ring
      linarith
    rw [mul_add] at r1'
    exact le_trans (add_le_add part1 part2) r1'
  · intro hz
    change R.val = 0 at hz
    have Bz : B.val = 0 := by
      have h := Rge
      rw [hz] at h
      have upos : 0 < 1 - u := by unfold u; norm_num
      have : A.val + B.val ≤ 0 := by
        by_contra hc
        exact absurd h (not_le.2 (mul_pos upos (not_le.1 hc)))
      linarith
    have noind : ¬ Float64Val.lt float64Zero eps := by
      intro h
      have e1 : ind = float64One := by rw [hind, if_pos h]
      have : B.val = l100.val := by
        rw [Bv, e1, val_float64One, mul_one, rn_of_unbounded M (isFloat64Unbounded_val l100s.1)]
      linarith
    have epsz : eps.val = 0 := by
      refine le_antisymm (le_of_not_gt fun h => noind ?_) epsn
      obtain ⟨v, hv, e⟩ := exists_finite_of_isFin epsf
      rw [e] at h ⊢
      exact h
    have qt := quiet.2 i
    rw [Monitor.small_eq_false] at qt
    have lz : (low i).val = 0 := qt epsf (by
      change |eps.val| < _
      rw [epsz, abs_zero]; exact zpow_pos (by norm_num) _)
    exact ⟨a', r', elow ▸ eq_zero_of_val lowf lz⟩

open Classical in
/-- The hypotheses can hold together and the piece is kept: all majorants are 0. -/
example (M : ArithModel) : ∃ out, out ∈ piece M (ι := Unit) (fun _ _ _ => float64Zero) (fun _ => float64Two)
    (lit M (5195 / 1000)) float64Zero ∧ out.1 = false ∧ out.2.1 = false ∧
    Quiet M (ι := Unit) (fun _ _ _ => float64Zero) (fun _ => float64Two) out.2.2 ∧
    (lit M (5195 / 1000)).IsFin ∧ 519 / 100 ≤ (lit M (5195 / 1000)).val ∧ (lit M (5195 / 1000)).val ≤ 52 / 10 := by
  have zmul : ∀ a b : Float64Val, a.IsFin → b.IsFin → a.val * b.val = 0 → M.mul_rn a b = float64Zero :=
    fun a b ha hb h => eq_zero_of_val (mul_zero_spec M ha hb h).1 (mul_zero_spec M ha hb h).2
  have leb := lit_spec M (x := 5195 / 1000) (by norm_num)
    (le_trans (show (5195 : ℝ) / 1000 ≤ 10 ^ 1 by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have eta : etaMin / 2 ≤ 1 / 10 ^ 4 := by
    have h : etaMin ≤ (2 : ℝ) ^ (-20 : ℤ) := by unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h' : (2 : ℝ) ^ (-20 : ℤ) ≤ 1 / 10 ^ 4 := by norm_num
    exact (half_le_self etaMin_pos.le).trans (h.trans h')
  have lebge : 519 / 100 ≤ (lit M (5195 / 1000)).val := by
    rw [leb.2]
    refine le_trans ?_ (rn_ge_of_normal M (tiny_le (le_trans (show (1 : ℝ) / 10 ^ 250 ≤ 1 by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (by norm_num))))
    unfold u; norm_num
  have leble : (lit M (5195 / 1000)).val ≤ 52 / 10 := by
    rw [leb.2]
    refine (rn_up M (by norm_num) le_rfl).trans ?_
    have : (1 + u) * (5195 / 1000) + 1 / 10 ^ 4 ≤ 52 / 10 := by unfold u; norm_num
    linarith
  obtain ⟨pw, hpw⟩ : ∃ pw, pw ∈ Lib.rel float64Two.IsFin (6 * u) (float64Two.val ^ (-18 : ℤ)) :=
    Lib.exists_rel (by have := u_nonneg; linarith)
  have pwf : pw.IsFin ∧ 0 ≤ pw.val := by
    have y0 : (0 : ℝ) < float64Two.val ^ (-18 : ℤ) := by rw [val_float64Two]; positivity
    have := hpw isFin_float64Two (Or.inr (by
      rw [abs_of_pos y0, val_float64Two]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))) (by
      rw [abs_of_pos y0, val_float64Two, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact le_trans (by norm_num) (two_zpow_le_omegaMax (e := 1) (by norm_num)))
    refine ⟨this.1, ?_⟩
    have h := (abs_le.1 this.2).1
    rw [abs_of_pos y0] at h
    have h6 := mul_le_mul_of_nonneg_right (show 6 * u ≤ 1 by unfold u; norm_num) y0.le
    linarith
  have s1 : (M.sub_rn float64Two float64One).IsFin ∧ (M.sub_rn float64Two float64One).val = 1 := by
    have e : float64Two.val - float64One.val = 1 := by rw [val_float64Two, val_float64One]; norm_num
    have hf : (M.sub_rn float64Two float64One).IsFin :=
      (sub_rn_isFin_iff M).2 ⟨isFin_float64Two, isFin_float64One, by
        rw [e, rn_one, abs_one]; exact le_trans (by norm_num) (two_zpow_le_omegaMax (e := 0) (by norm_num))⟩
    exact ⟨hf, by rw [sub_rn_val M hf, e, rn_one]⟩
  have r0 : ratio M float64Zero float64Two pw = float64Zero := by
    have t : M.mul_rn float64Two float64Zero = float64Zero :=
      zmul _ _ isFin_float64Two isFin_float64Zero (by rw [val_float64Zero, mul_zero])
    have q : M.div_rn float64Zero (M.sub_rn float64Two float64One) = float64Zero := by
      have z : float64Zero.val / (M.sub_rn float64Two float64One).val = 0 := by rw [val_float64Zero, zero_div]
      have hf : (M.div_rn float64Zero (M.sub_rn float64Two float64One)).IsFin := by
        rw [div_rn_finite M isFin_float64Zero s1.1 (by rw [s1.2]; norm_num), roundRNVal_isFin_iff, z, rn_zero,
          abs_zero]
        exact omegaMax_nonneg
      exact eq_zero_of_val hf (by rw [div_rn_val M isFin_float64Zero s1.1 hf, z, rn_zero])
    unfold ratio
    rw [t, q]
    exact zmul _ _ isFin_float64Zero pwf.1 (by rw [val_float64Zero, zero_mul])
  have zle : Float64Val.le float64Zero float64Zero := show (0 : ℝ) ≤ 0 from le_rfl
  have zmin : ∀ (κ : Type) [Nonempty κ], float64Zero ∈ err.amin (fun _ : κ => float64Zero) := fun κ _ =>
    ⟨⟨Classical.arbitrary κ, rfl⟩, Or.inr fun _ => zle⟩
  have l9 := lit_spec M (x := 1 / 10 ^ 9) (by positivity)
    (le_trans (show (1 : ℝ) / 10 ^ 9 ≤ 1 by norm_num) (one_le_pow₀ (by norm_num)))
  have eps0 : M.mul_rn (lit M (1 / 10 ^ 9)) float64Zero = float64Zero :=
    zmul _ _ l9.1 isFin_float64Zero (by rw [val_float64Zero, mul_zero])
  set o : Out Unit := ⟨fun _ => pw, fun _ _ => float64Zero, fun _ => float64Zero,
    fun i => M.mul_rn (lit M (1 / 10 ^ 9)) float64Zero, fun i => M.add_rn
      (M.add_rn (M.mul_rn (M.add_rn float64Zero (M.mul_rn (lit M (5195 / 1000)) float64Zero)) float64Two)
        (M.mul_rn (lit M (1 / 10 ^ 9)) float64Zero))
      (M.mul_rn (lit M (1 / 10 ^ 100)) (if Float64Val.lt float64Zero (M.mul_rn (lit M (1 / 10 ^ 9)) float64Zero)
        then float64One else float64Zero))⟩ with ho
  have otest : o ∈ test M (ι := Unit) (fun _ _ _ => float64Zero) (fun _ => float64Two) (lit M (5195 / 1000)) := by
    unfold test
    rw [Prog.mem_bind]
    refine ⟨fun _ => pw, fun _ => hpw, ?_⟩
    rw [Prog.mem_bind]
    refine ⟨fun _ _ => float64Zero, fun a => fun i => ?_, ?_⟩
    · simp only [r0]; exact zmin (Fin 6)
    rw [Prog.mem_bind]
    refine ⟨fun _ _ => float64Zero, fun a => fun i => zmin (Fin 6), ?_⟩
    rw [Prog.mem_bind]
    exact ⟨fun _ => float64Zero, fun i => zmin (Fin 2), by rw [Prog.mem_pure]⟩
  have tq : M.div_rn float64Zero float64Two = float64Zero := by
    have z : float64Zero.val / float64Two.val = 0 := by rw [val_float64Zero, zero_div]
    have two0 : float64Two.val ≠ 0 := by rw [val_float64Two]; norm_num
    have hf : (M.div_rn float64Zero float64Two).IsFin := by
      rw [div_rn_finite M isFin_float64Zero isFin_float64Two two0, roundRNVal_isFin_iff, z, rn_zero, abs_zero]
      exact omegaMax_nonneg
    exact eq_zero_of_val hf (by rw [div_rn_val M isFin_float64Zero isFin_float64Two hf, z, rn_zero])
  have nocoarse : ∀ a, ¬ coarse M o (lit M (5195 / 1000)) float64Zero a := by
    intro a h
    rcases h with ⟨i, h⟩ | h
    · have c : ∀ a : Fin 2, M.mul_rn float64Zero (![float64One, lit M (5195 / 1000)] a) = float64Zero := by
        intro a
        refine zmul _ _ isFin_float64Zero ?_ (by rw [val_float64Zero, zero_mul])
        fin_cases a
        · exact isFin_float64One
        · exact leb.1
      change Float64Val.lt (M.div_rn float64Zero float64Two) (M.mul_rn float64Zero _) at h
      rw [tq, c] at h
      exact lt_irrefl (0 : ℝ) h
    · exact h fun _ => isFin_float64Zero
  have eps51 : Float64Val.lt float64Zero (lit M (10 ^ 51)) := by
    have big := lit_spec M (x := 10 ^ 51) (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have pos : 0 < (lit M (10 ^ 51)).val := by
      rw [big.2]
      refine lt_of_lt_of_le ?_ (rn_ge_of_normal M (tiny_le (le_trans (show (1 : ℝ) / 10 ^ 250 ≤ 1 by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))))
      exact mul_pos (by unfold u; norm_num) (by positivity)
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin big.1
    rw [e] at pos ⊢
    exact pos
  refine ⟨(false, false, o), ?_, rfl, rfl, ⟨fun a r i => ?_, fun i => ?_⟩, leb.1, lebge, leble⟩
  · unfold piece
    rw [Prog.mem_bind]
    refine ⟨o, otest, ?_⟩
    rw [Prog.mem_bind]
    refine ⟨(), ?_, ?_⟩
    · rw [Prog.mem_require]
      intro _ _ i
      change Float64Val.lt (M.mul_rn (lit M (1 / 10 ^ 9)) float64Zero) (lit M (10 ^ 51))
      rw [eps0]; exact eps51
    · rw [Prog.mem_pure, decide_eq_false (nocoarse 0), decide_eq_false (nocoarse 1)]
  · rw [Monitor.small_eq_false]
    exact fun _ _ => val_float64Zero
  · rw [Monitor.small_eq_false]
    exact fun _ _ => val_float64Zero

end HoldErrors.cell_errors

end holds.enclosures

#print axioms holds.enclosures.HoldErrors.cell_errors.test.contract
#print axioms holds.enclosures.HoldErrors.cell_errors.loop.contract
