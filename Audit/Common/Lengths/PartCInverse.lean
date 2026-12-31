import Audit.Common.Lengths.Keys

/-!
# Part C: the balls of a node, and the radius of their inverse

The ball `nodeBall M v` is `v` rounded, with radius `v/1000` rounded. For `1/100 ≤ v ≤ 10` it is narrow
(`narrow_nodeBall`) and the radius of `ball_inv` of it is finite (`inv_fin`). Used by `PartCCell.lean`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.cell_grid
open Polynomial Set

namespace Common.Lengths.PartC

/-! ### The balls of the node -/

/-- `v` rounded, with radius `v/1000` rounded. -/
noncomputable def nodeBall (M : ArithModel) (v : ℝ) : RealBall := ⟨lit M v, float64Zero, lit M (v / 1000)⟩

private lemma nodeBall_facts (M : ArithModel) {v : ℝ} (lo : 1 / 100 ≤ v) (hi : v ≤ 10) :
    (nodeBall M v).hi.IsFin ∧ (nodeBall M v).rad.IsFin ∧ (nodeBall M v).hi.val = M.rn v ∧ (nodeBall M v).rad.val = M.rn (v / 1000) ∧
    |M.rn v - v| ≤ u * v + etaMin ∧ u * v + etaMin ≤ M.rn (v / 1000) ∧ M.rn (v / 1000) ≤ v / 900 ∧
    999 / 1000 * v ≤ M.rn v ∧ M.rn v ≤ 1001 / 1000 * v := by
  have v0 : 0 ≤ v := le_trans (by norm_num) lo
  have om : ∀ x : ℝ, 0 ≤ x → x ≤ 10 → |x| ≤ omegaMax := by
    intro x x0 x1
    rw [abs_of_nonneg x0]
    exact x1.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax)
  have h1 := lit_val M (om v v0 hi)
  have h2 := lit_val M (om (v / 1000) (by positivity) (by linarith))
  have e1 := abs_rn_sub_le_of_nonneg M v0
  have e2 := abs_rn_sub_le_of_nonneg M (show 0 ≤ v / 1000 by positivity)
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have η0 := etaMin_pos
  have η1 : etaMin ≤ 1 / 10 ^ 30 := bounds.arb_tables.etaMin_le
  have uv : u * v ≤ 1 / 10 ^ 15 * v := mul_le_mul_of_nonneg_right u1 v0
  have uv0 : 0 ≤ u * v := mul_nonneg u0 v0
  have ut : u * (v / 1000) = u * v / 1000 := by ring
  obtain ⟨a1, a2⟩ := abs_le.1 e1
  obtain ⟨b1, b2⟩ := abs_le.1 e2
  refine ⟨h1.1, h2.1, h1.2, h2.2, e1.trans (by linarith), by linarith, by linarith, by linarith, by linarith⟩

lemma narrow_nodeBall (M : ArithModel) {v : ℝ} (lo : 1 / 100 ≤ v) (hi : v ≤ 10) : Narrow (nodeBall M v) v := by
  obtain ⟨f1, f2, hh, hr, e1, r1, r2, -, -⟩ := nodeBall_facts M lo hi
  have v0 : 0 ≤ v := le_trans (by norm_num) lo
  have u0 := u_nonneg
  have η0 := etaMin_pos
  have uv0 : 0 ≤ u * v := mul_nonneg u0 v0
  have z : (nodeBall M v).lo.val = 0 := rfl
  refine ⟨f1, trivial, f2, ?_, ?_, ?_, ?_⟩
  · rw [hr]; linarith
  · rw [hr, abs_of_nonneg v0]
    have : (0 : ℝ) ≤ 1 / 10 ^ 200 := by positivity
    linarith
  · rw [z, abs_zero]; exact mul_nonneg u0 (abs_nonneg _)
  · rw [z, add_zero, hh, hr, abs_sub_comm]
    exact e1.trans r1

/-! ### The radius of an inverse is finite -/

private lemma tiny_le_one' : tiny ≤ 1 := by
  unfold tiny; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)

private lemma grow_le_two : grow ≤ 2 := by
  have : (2 : ℝ) ^ (-40 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  unfold grow; linarith

private lemma big_ge' {x : ℝ} (h : x ≤ 10 ^ 30) : x ≤ big := by
  refine h.trans (le_trans (show (10 : ℝ) ^ 30 ≤ 2 ^ (100 : ℤ) by norm_num) ?_)
  unfold big
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The ball `1 - a y` as `ball_inv` forms it: finite, with a midpoint close to the exact one. -/
private lemma residual (M : ArithModel) {a y : RealBall} {A Y : ℝ} (ha : BoundR a A) (hy : BoundR y Y)
    (hA : A ≤ 20) (hY : Y ≤ 500) (sa : SmallLow a.hi a.lo) (sy : SmallLow y.hi y.lo)
    (mid : |1 - (a.hi.val + a.lo.val) * (y.hi.val + y.lo.val)| ≤ 1 / 1000) (prod : |a.hi.val * y.hi.val| ≤ 2)
    {s : RealBall}
    (hs : s = ball_add_RR M ⟨float64One, float64Zero, float64Zero⟩ (ball_neg_R (ball_mul_RR M a y))) :
    BoundR s 100000 ∧ SmallLow s.hi s.lo ∧ |(ball_mul_RR M a y).hi.val| ≤ 2 ∧
    |s.hi.val| ≤ 2 * |1 - (a.hi.val + a.lo.val) * (y.hi.val + y.lo.val)| + 1 / 2 ^ 60 := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have η0 := etaMin_pos
  have η1 : etaMin ≤ 1 / 10 ^ 30 := bounds.arb_tables.etaMin_le
  have A0 := ha.nonneg
  have Y0 := hy.nonneg
  have P4 : (500 : ℝ) ≤ P400 := by
    unfold P400
    exact le_trans (by norm_num : (500 : ℝ) ≤ 2 ^ (10 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hp := mul_RR_size M ha hy (hA.trans (le_trans (by norm_num) P4)) (hY.trans P4)
  set p := ball_mul_RR M a y with hpdef
  have AY : A * Y ≤ 10000 := (mul_le_mul hA hY Y0 (by norm_num)).trans (by norm_num)
  have pB : BoundR p 30000 := by
    obtain ⟨p1, p2, p3, p4, p5⟩ := hp
    refine ⟨p1, p2, p3, p4, p5.trans ?_⟩
    have h1 : grow * (A * Y) ≤ 2 * 10000 := mul_le_mul grow_le_two AY (mul_nonneg A0 Y0) (by norm_num)
    have h2 : tiny * (1 + A + Y) ≤ 1 * 521 :=
      mul_le_mul tiny_le_one' (by linarith) (by linarith) (by norm_num)
    linarith
  obtain ⟨p1, p2, p3, p4, p5⟩ := pB
  obtain ⟨⟨n1, n2, n3⟩, -⟩ := ball_neg_R.contract p
  set q := ball_neg_R p with hq
  have qB : BoundR q 30000 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [n1]; exact isFin_neg_iff.2 p1
    · rw [n2]; exact isFin_neg_iff.2 p2
    · rw [n3]; exact p3
    · rw [n3]; exact p4
    · unfold sizeR at p5 ⊢
      rw [n1, n2, n3, val_neg, val_neg, abs_neg, abs_neg]; exact p5
  have oneB : BoundR ⟨float64One, float64Zero, float64Zero⟩ 1 := by
    refine ⟨isFin_float64One, trivial, trivial, le_rfl, ?_⟩
    change |float64One.val| + |(0 : ℝ)| + (0 : ℝ) ≤ 1
    rw [val_float64One]; simp
  have P9 : (30001 : ℝ) ≤ P900 := by
    unfold P900
    exact le_trans (by norm_num : (30001 : ℝ) ≤ 2 ^ (15 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have sB := add_RR_size M oneB qB (by linarith)
  rw [← hs] at sB
  have sB' : BoundR s 100000 := by
    obtain ⟨s1, s2, s3, s4, s5⟩ := sB
    refine ⟨s1, s2, s3, s4, s5.trans ?_⟩
    have h1 : grow * (1 + 30000) ≤ 2 * 30001 := mul_le_mul grow_le_two (by norm_num) (by norm_num) (by norm_num)
    linarith [tiny_le_one']
  have mp := (ball_mul_RR.contract M a y).2.2.2.1 sa sy (by rw [← hpdef]; exact p1)
  rw [← hpdef] at mp
  obtain ⟨-, -, -, plow, perr⟩ := mp
  have sq : SmallLow q.hi q.lo := by
    intro _
    rw [n1, n2]
    refine ⟨isFin_neg_iff.2 p2, ?_⟩
    rw [val_neg, val_neg, abs_neg, abs_neg]
    have := mul_nonneg u0 (abs_nonneg p.hi.val)
    linarith
  have s1low : SmallLow float64One float64Zero := fun _ => by
    refine ⟨trivial, ?_⟩
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) u0) (abs_nonneg _)
  have ms := (ball_add_RR.contract M ⟨float64One, float64Zero, float64Zero⟩ q).2.2.2.1 s1low sq
    (by rw [← hs]; exact sB'.1)
  rw [← hs] at ms
  obtain ⟨-, -, -, slow, serr⟩ := ms
  change |s.hi.val + s.lo.val - (float64One.val + (0 : ℝ) + q.hi.val + q.lo.val)| ≤
    4 * u ^ 2 * (|float64One.val| + |q.hi.val|) at serr
  rw [val_float64One, n1, n2, val_neg, val_neg, abs_neg, abs_one] at serr
  have u2 : u ^ 2 ≤ 1 / 10 ^ 30 := by
    have := pow_le_pow_left₀ u0 u1 2
    exact this.trans (by norm_num)
  have u20 : 0 ≤ u ^ 2 := sq_nonneg u
  have perr' : |p.hi.val + p.lo.val - (a.hi.val + a.lo.val) * (y.hi.val + y.lo.val)| ≤ 1 / 10 ^ 28 := by
    have h1 : 13 * u ^ 2 * |a.hi.val * y.hi.val| ≤ 13 * (1 / 10 ^ 30) * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left u2 (by norm_num)) prod (abs_nonneg _) (by positivity)
    linarith
  set m := (a.hi.val + a.lo.val) * (y.hi.val + y.lo.val) with hm
  have pm : |p.hi.val + p.lo.val| ≤ 1002 / 1000 := by
    have h1 := abs_sub_abs_le_abs_sub (p.hi.val + p.lo.val) m
    have h2 := abs_sub_abs_le_abs_sub m 1
    rw [abs_sub_comm, abs_one] at h2
    linarith
  have phi : |p.hi.val| ≤ 2 := by
    have h1 := abs_sub_abs_le_abs_add p.hi.val p.lo.val
    have h2 : u * |p.hi.val| ≤ 1 / 10 ^ 15 * |p.hi.val| := mul_le_mul_of_nonneg_right u1 (abs_nonneg _)
    linarith [abs_nonneg p.hi.val]
  have serr' : |s.hi.val + s.lo.val - (1 + -p.hi.val + -p.lo.val)| ≤ 1 / 10 ^ 28 := by
    rw [add_zero] at serr
    refine serr.trans ?_
    have h1 : 4 * u ^ 2 * (1 + |p.hi.val|) ≤ 4 * (1 / 10 ^ 30) * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left u2 (by norm_num)) (by linarith) (by positivity) (by positivity)
    linarith
  have smid : |s.hi.val + s.lo.val| ≤ |1 - m| + 2 / 10 ^ 28 := by
    have e : s.hi.val + s.lo.val = (s.hi.val + s.lo.val - (1 + -p.hi.val + -p.lo.val)) +
        ((1 - m) - (p.hi.val + p.lo.val - m)) := by ring
    rw [e]
    have h1 := abs_add_le (s.hi.val + s.lo.val - (1 + -p.hi.val + -p.lo.val)) ((1 - m) - (p.hi.val + p.lo.val - m))
    have h2 := abs_sub (1 - m) (p.hi.val + p.lo.val - m)
    linarith
  refine ⟨sB', fun _ => ⟨sB'.2.1, ?_⟩, phi, ?_⟩
  · refine slow.trans ?_
    have := mul_nonneg u0 (abs_nonneg s.hi.val)
    linarith
  · have h1 := abs_sub_abs_le_abs_add s.hi.val s.lo.val
    have h2 : u * |s.hi.val| ≤ 1 / 10 ^ 15 * |s.hi.val| := mul_le_mul_of_nonneg_right u1 (abs_nonneg _)
    have h3 : (5 : ℝ) / 10 ^ 28 ≤ 1 / 2 ^ 60 := by norm_num
    have h4 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 10 ^ 18 := by norm_num
    have m0 := abs_nonneg (1 - m)
    linarith [abs_nonneg s.hi.val]

lemma inv_fin (M : ArithModel) {v : ℝ} (lo : 1 / 100 ≤ v) (hi : v ≤ 10) : (ball_inv M (nodeBall M v)).rad.IsFin := by
  classical
  obtain ⟨f1, f2, hh, hr, e1, r1, r2, h1, h2⟩ := nodeBall_facts M lo hi
  have v0 : 0 ≤ v := le_trans (by norm_num) lo
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have η0 := etaMin_pos
  have η1 : etaMin ≤ 1 / 10 ^ 30 := bounds.arb_tables.etaMin_le
  set a := nodeBall M v with haa
  set H := M.rn v with hH
  set R := M.rn (v / 1000) with hR
  have H1 : 9 / 1000 ≤ H := by linarith
  have H2 : H ≤ 11 := by linarith
  have H0 : 0 < H := lt_of_lt_of_le (by norm_num) H1
  have R0 : 0 ≤ R := le_trans (add_nonneg (mul_nonneg u0 v0) η0.le) r1
  have RH : R ≤ H / 500 := by linarith
  have R1 : R ≤ 1 / 50 := by linarith
  obtain ⟨hi', lo', E, hs, hE, hres⟩ : ∃ hi' lo' E,
      arith.kernels.exact_arith.sum_exact_ordered M (M.div_rn float64One a.hi)
        (M.mul_rn (M.div_rn float64One a.hi)
          (ball_add_RR M ⟨float64One, float64Zero, float64Zero⟩ (ball_neg_R (ball_mul_RR M ⟨a.hi, a.lo, float64Zero⟩
            ⟨M.div_rn float64One a.hi, float64Zero, float64Zero⟩))).hi) = (hi', lo') ∧
      E = ball_bound_R M (ball_add_RR M ⟨float64One, float64Zero, float64Zero⟩
        (ball_neg_R (ball_mul_RR M a ⟨hi', lo', float64Zero⟩))) ∧
      ball_inv M a = ⟨hi', lo', if E.ltReal (1 / 2) then M.mul_ru (M.mul_ru float64Two (mid_bound M hi'.abs)) E
        else .posInf⟩ := ⟨_, _, _, rfl, rfl, by rw [ball_inv_def]⟩
  rw [hres]
  set q0 := M.div_rn float64One a.hi with hq0
  have ane : a.hi.val ≠ 0 := by rw [hh]; exact H0.ne'
  have inv1 : |1 / H| ≤ 200 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ H0]; linarith
  have qf : q0.IsFin ∧ q0.val = M.rn (1 / H) := by
    have e : q0 = roundRNVal M.rn M.rn_mem (1 / H) := by
      rw [hq0, div_rn_finite M isFin_float64One f1 ane, val_float64One, hh]
    have := rn_fin M (inv1.trans (big_ge' (by norm_num)))
    rw [e]; exact this
  set Q := M.rn (1 / H) with hQ
  have qe := abs_rn_sub_le M (1 / H)
  rw [← hQ, abs_of_nonneg (show 0 ≤ 1 / H by positivity)] at qe
  have HQ : |1 - H * Q| ≤ u + 6 * etaMin := by
    have e : 1 - H * Q = -(H * (Q - 1 / H)) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos H0]
    refine (mul_le_mul_of_nonneg_left qe H0.le).trans ?_
    have e' : H * (u * (1 / H) + etaMin / 2) = u + H * etaMin / 2 := by field_simp
    rw [e']
    have : H * etaMin ≤ 11 * etaMin := mul_le_mul_of_nonneg_right H2 η0.le
    linarith
  have Q1 : |Q| ≤ 201 := by
    have h3 := abs_sub_abs_le_abs_sub Q (1 / H)
    have h4 : u * (1 / H) ≤ 1 / 10 ^ 15 * 200 :=
      mul_le_mul u1 (le_trans (le_abs_self _) inv1) (by positivity) (by norm_num)
    linarith
  have Qlo : 1 / 12 ≤ Q := by
    have h3 : 1 / 11 ≤ 1 / H := one_div_le_one_div_of_le H0 H2
    have h4 : u * (1 / H) ≤ 1 / 10 ^ 15 * 200 :=
      mul_le_mul u1 (le_trans (le_abs_self _) inv1) (by positivity) (by norm_num)
    have := (abs_le.1 qe).1
    linarith
  have alo : a.lo = float64Zero := rfl
  have z0 : float64Zero.val = 0 := rfl
  have small0 : ∀ h : Float64Val, SmallLow h float64Zero := fun h _ => by
    refine ⟨trivial, ?_⟩
    rw [z0, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) u0) (abs_nonneg _)
  have centreB : BoundR ⟨a.hi, a.lo, float64Zero⟩ 11 := by
    refine ⟨f1, trivial, trivial, le_rfl, ?_⟩
    change |a.hi.val| + |(0 : ℝ)| + (0 : ℝ) ≤ 11
    rw [hh, abs_of_pos H0, abs_zero]; linarith
  have qB : BoundR ⟨q0, float64Zero, float64Zero⟩ 201 := by
    refine ⟨qf.1, trivial, trivial, le_rfl, ?_⟩
    change |q0.val| + |(0 : ℝ)| + (0 : ℝ) ≤ 201
    rw [qf.2, abs_zero, add_zero, add_zero]; exact Q1
  have HQ1 : |H * Q| ≤ 2 := by
    have h3 := abs_sub_abs_le_abs_sub (H * Q) 1
    rw [abs_sub_comm, abs_one] at h3
    linarith
  have res1 := residual M centreB qB (by norm_num) (by norm_num) (small0 a.hi) (small0 q0)
    (by
      change |1 - (a.hi.val + (0 : ℝ)) * (q0.val + (0 : ℝ))| ≤ 1 / 1000
      rw [add_zero, add_zero, hh, qf.2]; linarith)
    (by
      change |a.hi.val * q0.val| ≤ 2
      rw [hh, qf.2]; exact HQ1)
    rfl
  set d := ball_add_RR M ⟨float64One, float64Zero, float64Zero⟩
    (ball_neg_R (ball_mul_RR M ⟨a.hi, a.lo, float64Zero⟩ ⟨q0, float64Zero, float64Zero⟩)) with hd
  obtain ⟨dB, -, -, dhi⟩ := res1
  change |d.hi.val| ≤ 2 * |1 - (a.hi.val + (0 : ℝ)) * (q0.val + (0 : ℝ))| + 1 / 2 ^ 60 at dhi
  rw [add_zero, add_zero, hh, qf.2] at dhi
  have du : |d.hi.val| ≤ 3 * u := by
    have h3 : (1 : ℝ) / 2 ^ 60 ≤ u / 2 := by
      rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
    have h4 : 12 * etaMin ≤ u / 2 := by
      have : (1 : ℝ) / 10 ^ 20 ≤ u / 2 := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
      have : 12 * etaMin ≤ 1 / 10 ^ 20 := le_trans (mul_le_mul_of_nonneg_left η1 (by norm_num)) (by norm_num)
      linarith
    linarith
  have cf := mul_rn_le M (a := q0) (b := d.hi) (A := 201) (B := 3 * u) ⟨qf.1, by rw [qf.2]; exact Q1⟩
    ⟨dB.1, du⟩ (big_ge' (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left u1 (by norm_num : (0 : ℝ) ≤ 3)) (by norm_num)) (by norm_num)))
  set c := M.mul_rn q0 d.hi with hc
  have uη : etaMin ≤ u := by
    have : (1 : ℝ) / 10 ^ 30 ≤ u := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
    exact η1.trans this
  have cu : |c.val| ≤ 1000 * u := by
    refine cf.2.trans ?_
    have h3 : (1 + u) * (201 * (3 * u)) ≤ 11 / 10 * (201 * (3 * u)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) u0))
    linarith
  have cq : |c.val| ≤ |q0.val| := by
    rw [qf.2, abs_of_nonneg (le_trans (by norm_num) Qlo)]
    exact cu.trans (le_trans (mul_le_mul_of_nonneg_left u1 (by norm_num)) (le_trans (by norm_num) Qlo))
  have sumf := add_rn_le M (a := q0) (b := c) (A := 201) (B := 1)
    ⟨qf.1, by rw [qf.2]; exact Q1⟩ ⟨cf.1, cu.trans (le_trans (mul_le_mul_of_nonneg_left u1 (by norm_num))
      (by norm_num))⟩ (big_ge' (by norm_num))
  have con := arith.kernels.exact_arith.sum_exact_ordered.contract M hs
  have hie : hi' = M.add_rn q0 c := con.1
  obtain ⟨-, -, lof, -, sum, low⟩ := con.2.2 (fun _ _ => Or.inl cq) (hie ▸ sumf.1.1)
  have hif : hi'.IsFin := hie ▸ sumf.1.1
  have hib : |hi'.val| ≤ 203 := by
    rw [hie]
    refine sumf.1.2.trans ?_
    have : (1 + u) * (201 + 1) ≤ (1 + 1 / 10 ^ 15) * (201 + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    exact this.trans (by norm_num)
  have lob : |lo'.val| ≤ 1 := by
    refine low.trans ?_
    exact (mul_le_mul u1 hib (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have yB : BoundR ⟨hi', lo', float64Zero⟩ 500 := by
    refine ⟨hif, lof, trivial, le_rfl, ?_⟩
    change |hi'.val| + |lo'.val| + (0 : ℝ) ≤ 500
    linarith
  have ylow : SmallLow hi' lo' := fun _ => by
    refine ⟨lof, low.trans ?_⟩
    have := mul_nonneg u0 (abs_nonneg hi'.val)
    linarith
  have yv : hi'.val + lo'.val = Q + c.val := by rw [sum, qf.2]
  have mid2 : |1 - H * (hi'.val + lo'.val)| ≤ 1 / 2 ^ 30 := by
    rw [yv]
    have e : 1 - H * (Q + c.val) = (1 - H * Q) - H * c.val := by ring
    rw [e]
    have h3 := abs_sub (1 - H * Q) (H * c.val)
    have h4 : |H * c.val| ≤ 11 * (1000 * u) := by
      rw [abs_mul, abs_of_pos H0]
      exact mul_le_mul H2 cu (abs_nonneg _) (by norm_num)
    have h5 : 20000 * u ≤ 1 / 2 ^ 30 := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
    linarith
  have Hhi : H * |hi'.val| ≤ 101 / 100 := by
    have h3 := abs_sub_abs_le_abs_add hi'.val lo'.val
    have h4 : u * |hi'.val| ≤ 1 / 10 ^ 15 * |hi'.val| := mul_le_mul_of_nonneg_right u1 (abs_nonneg _)
    have h5 : |hi'.val| ≤ 1001 / 1000 * |hi'.val + lo'.val| := by linarith [abs_nonneg hi'.val]
    have h6 : H * |hi'.val + lo'.val| ≤ 1002 / 1000 := by
      have e : H * |hi'.val + lo'.val| = |H * (hi'.val + lo'.val)| := by rw [abs_mul, abs_of_pos H0]
      rw [e]
      have h7 := abs_sub_abs_le_abs_sub (H * (hi'.val + lo'.val)) 1
      rw [abs_sub_comm, abs_one] at h7
      have : (1 : ℝ) / 2 ^ 30 ≤ 1 / 1000 := by norm_num
      linarith
    have h8 := mul_le_mul_of_nonneg_left h5 H0.le
    have e : H * (1001 / 1000 * |hi'.val + lo'.val|) = 1001 / 1000 * (H * |hi'.val + lo'.val|) := by ring
    linarith
  have aB : BoundR a 11 := by
    refine ⟨f1, trivial, f2, by rw [hr]; exact R0, ?_⟩
    unfold sizeR
    rw [alo, z0, abs_zero, hh, hr, abs_of_pos H0]
    linarith
  have res2 := residual M aB yB (by norm_num) le_rfl (by rw [alo]; exact small0 _) ylow
    (by
      change |1 - (a.hi.val + (0 : ℝ)) * (hi'.val + lo'.val)| ≤ 1 / 1000
      rw [add_zero, hh]; exact mid2.trans (by norm_num))
    (by
      change |a.hi.val * hi'.val| ≤ 2
      rw [hh, abs_mul, abs_of_pos H0]; exact Hhi.trans (by norm_num))
    rfl
  set yb : RealBall := ⟨hi', lo', float64Zero⟩ with hyb
  set p := ball_mul_RR M a yb with hp
  set s := ball_add_RR M ⟨float64One, float64Zero, float64Zero⟩ (ball_neg_R p) with hsdef
  obtain ⟨sB, -, phi, shi⟩ := res2
  change |s.hi.val| ≤ 2 * |1 - (a.hi.val + (0 : ℝ)) * (hi'.val + lo'.val)| + 1 / 2 ^ 60 at shi
  rw [add_zero, hh] at shi
  have shi' : |s.hi.val| ≤ 1 / 2 ^ 28 := by
    have h3 : 2 * (1 / 2 ^ 30) + 1 / 2 ^ 60 ≤ (1 : ℝ) / 2 ^ 28 := by norm_num
    linarith
  -- the radius of the product
  have magv : ∀ b : RealBall, b.hi.IsFin → Up (mag_R b) |b.hi.val| := fun b hb => by
    obtain ⟨-, m2, m3⟩ := mag_R.contract b
    exact ⟨m2.2 hb, by rw [m3]; exact abs_nonneg _, le_of_eq m3⟩
  have P4 : (500 : ℝ) ≤ 4 * P400 := by
    have : (500 : ℝ) ≤ P400 := by
      unfold P400
      exact le_trans (by norm_num : (500 : ℝ) ≤ 2 ^ (10 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    linarith [P400_pos]
  have P0 : (0 : ℝ) ≤ 4 * P400 := by linarith [P400_pos]
  have c103 : Up float64Pow2Neg103 (2 ^ (-103 : ℤ)) :=
    ⟨trivial, show (0 : ℝ) ≤ 2 ^ (-103 : ℤ) by positivity, le_rfl⟩
  have c104 : Up float64Pow2Neg104 (2 ^ (-104 : ℤ)) :=
    ⟨trivial, show (0 : ℝ) ≤ 2 ^ (-104 : ℤ) by positivity, le_rfl⟩
  have maga : Up (mag_R a) H := by
    have := magv a f1
    rwa [hh, abs_of_pos H0] at this
  have ra : Up a.rad R := ⟨f2, by rw [hr]; exact R0, le_of_eq hr⟩
  have prad := product_radius_le M maga ra (magv yb hif) up_zero c103
    (le_trans (by linarith) P4) (le_trans (by linarith) P4) (le_trans (show |hi'.val| ≤ 500 by linarith) P4) P0
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have prad' : p.rad = product_radius M (mag_R a) a.rad (mag_R yb) float64Zero float64Pow2Neg103 := by
    rw [hp, ball_mul_RR_def]
  rw [← prad'] at prad
  have prB : Up p.rad (1 / 200) := by
    refine prad.mono ?_
    change (1 + 20 * u) * (H * |hi'.val| * 2 ^ (-103 : ℤ) + H * 0 + |hi'.val| * R + R * 0) +
      Q998 * (1 + H + |hi'.val| + R + 0) ≤ 1 / 200
    have h0 := abs_nonneg hi'.val
    have t1 : H * |hi'.val| * 2 ^ (-103 : ℤ) ≤ 1 / 10 ^ 20 :=
      (mul_le_mul_of_nonneg_right Hhi (by positivity)).trans (by norm_num)
    have t2 : |hi'.val| * R ≤ 1 / 400 := by
      have h3 := mul_le_mul_of_nonneg_left RH h0
      have e : |hi'.val| * (H / 500) = H * |hi'.val| / 500 := by ring
      linarith
    have t3 : Q998 ≤ 1 / 10 ^ 6 := by
      unfold Q998
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-998 : ℤ) ≤ -20 by norm_num)) (by norm_num)
    have t4 : Q998 * (1 + H + |hi'.val| + R + 0) ≤ 1 / 10 ^ 6 * 300 :=
      mul_le_mul t3 (by linarith) (by linarith) (by norm_num)
    have t0 : 0 ≤ H * |hi'.val| * 2 ^ (-103 : ℤ) + H * 0 + |hi'.val| * R + R * 0 := by
      have a1 : 0 ≤ H * |hi'.val| * 2 ^ (-103 : ℤ) := mul_nonneg (mul_nonneg H0.le h0) (by positivity)
      have a2 := mul_nonneg h0 R0
      linarith
    have t5 := mul_le_mul_of_nonneg_right (show 1 + 20 * u ≤ 1001 / 1000 by linarith) t0
    linarith
  -- the radius of the sum
  obtain ⟨⟨n1, -, n3⟩, -⟩ := ball_neg_R.contract p
  have srad : s.rad = M.fma_ru (M.add_ru (mag_R ⟨float64One, float64Zero, float64Zero⟩) (mag_R (ball_neg_R p)))
      float64Pow2Neg104 (M.add_ru float64Zero (ball_neg_R p).rad) := by rw [hsdef, ball_add_RR_def]
  rw [n3] at srad
  have m1 : Up (mag_R ⟨float64One, float64Zero, float64Zero⟩) 1 := by
    have := magv ⟨float64One, float64Zero, float64Zero⟩ isFin_float64One
    change Up _ |float64One.val| at this
    rwa [val_float64One, abs_one] at this
  have qfin : (ball_neg_R p).hi.IsFin := by
    have h3 := (ball_mul_RR.contract M a yb).2.2.2.1
    have pf : p.hi.IsFin := by
      have P4' : (500 : ℝ) ≤ P400 := by
        unfold P400
        exact le_trans (by norm_num : (500 : ℝ) ≤ 2 ^ (10 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      exact (mul_RR_size M aB yB (le_trans (by norm_num) P4') P4').1
    rw [n1]; exact isFin_neg_iff.2 pf
  have m2 : Up (mag_R (ball_neg_R p)) 2 := by
    refine (magv _ qfin).mono ?_
    rw [n1, val_neg, abs_neg]; exact phi
  have a1 := add_ru_up M m1 m2 (big_ge' (by norm_num))
  have a1' : Up (M.add_ru (mag_R ⟨float64One, float64Zero, float64Zero⟩) (mag_R (ball_neg_R p))) 4 := by
    refine a1.1.mono ?_
    have : (1 + 2 * u) * (1 + 2) ≤ (1 + 2 * (1 / 10 ^ 15)) * (1 + 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have : (1 + 2 * (1 / 10 ^ 15 : ℝ)) * (1 + 2) ≤ 7 / 2 := by norm_num
    have : (1 : ℝ) / 10 ^ 30 ≤ 1 / 2 := by norm_num
    linarith
  have a2 := add_ru_up M up_zero prB (big_ge' (by norm_num))
  have a2' : Up (M.add_ru float64Zero p.rad) (1 / 150) := by
    refine a2.1.mono ?_
    have : (1 + 2 * u) * (0 + 1 / 200) ≤ (1 + 2 * (1 / 10 ^ 15)) * (0 + 1 / 200) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have : (1 + 2 * (1 / 10 ^ 15 : ℝ)) * (0 + 1 / 200) ≤ 1 / 180 := by norm_num
    have : (1 : ℝ) / 10 ^ 30 ≤ 1 / 10000 := by norm_num
    linarith
  have a3 := fma_ru_up M a1' c104 a2' (big_ge' (by norm_num))
  rw [← srad] at a3
  have sr : Up s.rad (1 / 100) := by
    refine a3.1.mono ?_
    have h3 : (4 : ℝ) * 2 ^ (-104 : ℤ) + 1 / 150 ≤ 1 / 140 := by norm_num
    have : (1 + 2 * u) * (4 * 2 ^ (-104 : ℤ) + 1 / 150) ≤ (1 + 2 * (1 / 10 ^ 15)) * (1 / 140) :=
      mul_le_mul (by linarith) h3 (by positivity) (by norm_num)
    have : (1 + 2 * (1 / 10 ^ 15 : ℝ)) * (1 / 140) ≤ 1 / 120 := by norm_num
    have : (1 : ℝ) / 10 ^ 30 ≤ 1 / 1000 := by norm_num
    linarith
  -- `E`
  have shiL : Le s.hi (1 / 2 ^ 28) := ⟨sB.1, shi'⟩
  have P5 : (1 : ℝ) / 2 ^ 28 ≤ P500 := by
    have : (1 : ℝ) ≤ P500 := by unfold P500; exact one_le_zpow₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num) this
  have ms : Up (mag_R s) (1 / 2 ^ 28) := (magv s sB.1).mono shi'
  have mb := mid_bound_le M ms P5
  have mb' : Up (mid_bound M (mag_R s)) (1 / 2 ^ 27) := by
    refine mb.mono ?_
    have : (1 + 5 * u) * (1 / 2 ^ 28 + etaMin) ≤ (1 + 5 * (1 / 10 ^ 15)) * (1 / 2 ^ 28 + 1 / 10 ^ 30) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    exact this.trans (by norm_num)
  have Eup := add_ru_up M mb' sr (big_ge' (by norm_num))
  have Ee : E = M.add_ru (mid_bound M (mag_R s)) s.rad := by rw [hE, ball_bound_R_def]
  rw [← Ee] at Eup
  have EB : Up E (1 / 50) := by
    refine Eup.1.mono ?_
    have : (1 + 2 * u) * (1 / 2 ^ 27 + 1 / 100) ≤ (1 + 2 * (1 / 10 ^ 15)) * (1 / 2 ^ 27 + 1 / 100) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : (1 + 2 * (1 / 10 ^ 15 : ℝ)) * (1 / 2 ^ 27 + 1 / 100) ≤ 1 / 80 := by norm_num
    have : (1 : ℝ) / 10 ^ 30 ≤ 1 / 1000 := by norm_num
    linarith
  have Elt : E.ltReal (1 / 2) := by
    obtain ⟨w, hw, we⟩ := exists_finite_of_isFin EB.1
    have h3 := EB.2.2
    rw [we] at h3 ⊢
    change w < 1 / 2
    change w ≤ 1 / 50 at h3
    exact lt_of_le_of_lt h3 (by norm_num)
  change (if E.ltReal (1 / 2) then M.mul_ru (M.mul_ru float64Two (mid_bound M hi'.abs)) E else .posInf).IsFin
  rw [if_pos Elt]
  have two : Up float64Two 2 := ⟨trivial, by rw [val_float64Two]; norm_num, le_of_eq val_float64Two⟩
  have hb : Up hi'.abs 203 := up_abs ⟨hif, hib⟩
  have P5' : (203 : ℝ) ≤ P500 := by
    unfold P500
    exact le_trans (by norm_num : (203 : ℝ) ≤ 2 ^ (10 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have mh : Up (mid_bound M hi'.abs) 300 := by
    refine (mid_bound_le M hb P5').mono ?_
    have : (1 + 5 * u) * (203 + etaMin) ≤ (1 + 5 * (1 / 10 ^ 15)) * (203 + 1 / 10 ^ 30) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    exact this.trans (by norm_num)
  have t1 := mul_ru_up M two mh (big_ge' (by norm_num))
  have t1' : Up (M.mul_ru float64Two (mid_bound M hi'.abs)) 1000 := by
    refine t1.1.mono ?_
    have : (1 + 2 * u) * (2 * 300) ≤ (1 + 2 * (1 / 10 ^ 15)) * (2 * 300) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have : (1 + 2 * (1 / 10 ^ 15 : ℝ)) * (2 * 300) ≤ 700 := by norm_num
    have : (1 : ℝ) / 10 ^ 30 ≤ 1 := by norm_num
    linarith
  exact (mul_ru_up M t1' EB (big_ge' (by norm_num))).1.1

end Common.Lengths.PartC
