import Audit.Common.Lengths.PartBZeta

/-!
# Part B: the rows of `second_order_tests`

`orbit/box.py:617-627`, `:784-801`. The rows `a` are the high words of `R·curl` samples, at most `9·10^40`; the rows `c`
are cross balls, at most `21·10^90`; a row has fewer than `2·10^8` numbers. So the lengths and error lengths are at most
`10^48` and `10^96` (`short_of_sizes`). `second_statement : SecondStatement`; its hypotheses
are proved in part C and in `PartB.lean`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.box
open private root_nni from Audit.Common.Lengths.Parts
open private rational_result from Audit.arith.balls

open Common.Lengths.Order

namespace Common.Lengths.PartB

variable (M : ArithModel) (kl : Bool) (C : Cell)

/-! ### The cross balls -/

private lemma sums_one {A : Set (BallOf .real)} {n : ℕ} {x : BallOf .real} (h : Sums M A n x) :
    1 ≤ n ∧ (n = 1 → x ∈ A) := by
  induction h with
  | one h => exact ⟨le_rfl, fun _ => h⟩
  | add _ _ _ ih1 ih2 =>
    have h1 := ih1.1
    have h2 := ih2.1
    exact ⟨by omega, fun h => by omega⟩

/-- A sum of at most two balls. -/
lemma sums_two {A : Set (BallOf .real)} {E Y : ℝ} (hA : SBnd (k := .real) A E) (E0 : 0 ≤ E) (E1 : E ≤ 10 ^ 100)
    (h : 1001 / 1000 * (E + E) + 1 / 10 ^ 100 ≤ Y) : SBnd (k := .real) (sumsS M A 2) Y := by
  rintro x ⟨n, n2, hx⟩
  have one : E ≤ Y := by
    have t : (0 : ℝ) ≤ 1 / 10 ^ 100 := by positivity
    linarith
  cases hx with
  | one ha => exact Bnd.mono (k := .real) (hA _ ha) one
  | add ha hb hr =>
    have h1 := sums_one M ha
    have h2 := sums_one M hb
    have a1 := h1.2 (by omega)
    have b1 := h2.2 (by omega)
    exact set_add M (k₁ := .real) (k₂ := .real) (SBnd.single (k := .real) (hA _ a1))
      (SBnd.single (k := .real) (hA _ b1)) E0 E0 E1 E1 h x hr

/-- `r.inv()` of the node balls: at most `2.7·10^7 s`. -/
lemma rinv_size : SBnd (k := .real) (RinvSet M C) (27 * 10 ^ 6 * (1 - C.a)) := by
  rintro x ⟨it, ix, K, H, u, hu, rfl⟩
  have e : u = K.node.r := hu
  rw [e]
  have n := H.node
  have enc : Encloses K.node.r (C.R it) :=
    Encloses.of_finite n.r.1 n.r.2.1 n.r.2.2.1 n.r.2.2.2.2.2.1 n.r.2.2.2.2.2.2
  have f := C.t_facts it
  have Rpos : 0 < C.R it := f.2.2.2.1
  have t := (C.cell_facts.2.2 it).1
  refine Bnd.mono (k := .real) (inv_size M enc n.rinv).2 ?_
  rw [abs_of_pos Rpos, div_eq_mul_one_div]
  have h : 1 / C.R it ≤ 84 * 10 ^ 5 * (1 - C.a) :=
    f.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
  have s0 : 0 ≤ 1 - C.a := le_trans (by norm_num) (width_pos C).1
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
  have e2 : 31 / 10 * (84 * 10 ^ 5 * (1 - C.a)) = (31 / 10 * (84 * 10 ^ 5)) * (1 - C.a) := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_right (by norm_num) s0

/-- `constant_ball(1/ns)`. -/
lemma over_size {ns : ℕ} (ns1 : 1 ≤ ns) :
    SBnd (k := .real) {x : BallOf .real | x ∈ arith.balls.rational_to_ball M (1 / ns)} (102 / 100) := by
  intro x hx
  change RealBall at x
  set q : ℚ := 1 / ns with hq
  have c := arith.balls.rational_to_ball.contract M q hx
  obtain ⟨⟨hhi, hlo⟩, ⟨f1, f2, f3⟩, r0, -, low, -, -, -, -, -⟩ := c
  have nsR : (1 : ℝ) ≤ ns := by exact_mod_cast ns1
  have q01 : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 := by
    have e : (q : ℝ) = 1 / ns := by rw [hq]; push_cast; ring
    rw [e]
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact nsR⟩
  have one : IsFloat64 (1 : ℝ) := isFloat64_one
  have qom : |(q : ℝ)| ≤ omegaMax := by
    rw [abs_of_nonneg q01.1]
    exact q01.2.trans (le_trans (by norm_num) two_le_omegaMax)
  have hv : (lit M (q : ℝ)).val = M.rn (q : ℝ) := (lit_val M qom).2
  have h0 : 0 ≤ M.rn (q : ℝ) := rn_nonneg M q01.1
  have h1 : M.rn (q : ℝ) ≤ 1 := rn_le_of_le M one.1 q01.2
  have hi1 : |x.hi.val| ≤ 1 := by
    rw [hhi, hv, abs_of_nonneg h0]; exact h1
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have lo1 : |x.lo.val| ≤ 1 / 10 ^ 6 :=
    low.trans ((mul_le_mul u1 hi1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have rad1 : x.rad.val ≤ 1 / 1000 := by
    obtain ⟨h, l, rad, hh, hl, hrad, eq, -, -, r1, r2, ⟨v, hv, ev, alt⟩, -, -⟩ := rational_result M q hx
    have ex : x.rad.val = rad := by rw [eq]; rfl
    rw [ex]
    have small : |(q : ℝ) - h - l| ≤ 2 ^ (-10 : ℤ) := by
      have hb : 0 ≤ h ∧ h ≤ 1 := by
        rw [← r1]; exact ⟨rn_nonneg M q01.1, rn_le_of_le M one.1 q01.2⟩
      have d : |(q : ℝ) - h| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hb.1, hb.2, q01.1, q01.2]
      have r := abs_rn_sub_le M ((q : ℝ) - h)
      rw [r2, abs_sub_comm] at r
      have eta : etaMin ≤ 1 / 10 ^ 201 := etaMin_le
      have t : (1 : ℝ) / 10 ^ 201 ≤ 1 / 10 ^ 6 := by norm_num
      have m : u * |(q : ℝ) - h| ≤ 1 / 10 ^ 6 :=
        (mul_le_mul u1 d (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have c : (2 : ℝ) / 10 ^ 6 ≤ 2 ^ (-10 : ℤ) := by norm_num
      refine le_trans ?_ c
      have e6 : etaMin ≤ 1 / 10 ^ 6 := eta.trans t
      have half : etaMin / 2 ≤ 1 / 10 ^ 6 := by linarith [etaMin_pos]
      refine r.trans ((add_le_add m half).trans (le_of_eq ?_))
      ring
    have top : IsFloat64 ((2 : ℝ) ^ (-10 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
    have vn : v = M.rn |(q : ℝ) - h - l| := by
      have om : |(|(q : ℝ) - h - l|)| ≤ omegaMax := by
        rw [abs_abs]
        exact small.trans (le_trans (by norm_num) two_le_omegaMax)
      have a := (lit_val M om).2
      change (roundRNVal M.rn M.rn_mem |(q : ℝ) - h - l|).val = _ at a
      rw [ev] at a
      exact a
    have vt : v ≤ 2 ^ (-10 : ℤ) := by rw [vn]; exact rn_le_of_le M top.1 small
    have c : (2 : ℝ) ^ (-10 : ℤ) ≤ 1 / 1000 := by norm_num
    rcases alt with ⟨lt, nxt⟩ | ⟨-, rfl⟩
    · rw [ev] at nxt
      have a := nxt.1 _ top (lt_of_lt_of_le lt small)
      exact a.2.trans c
    · exact vt.trans c
  refine ⟨f1, f2, f3, r0, ?_⟩
  unfold sizeR
  linarith

/-- `w_test * Fraction(1, ns)`. -/
lemma scaled_size (weight : WeightStatement) {ns : ℕ} (ns1 : 1 ≤ ns) :
    SBnd (k := .real) (ScaledWeightSet M C ns) (103 / 100 * (2 * 10 ^ 17 / (1 - C.a) ^ 3)) := by
  obtain ⟨W0, W1, inv1⟩ := inv_cube C
  set W := 2 * 10 ^ 17 / (1 - C.a) ^ 3 with hW
  have W2 : 1 ≤ W := by
    have : W = 2 * 10 ^ 17 * (1 / (1 - C.a) ^ 3) := by rw [hW]; ring
    rw [this]
    linarith
  have ws : SBnd (k := .real) (WeightSet M C) W := weight_size M C weight
  have nsR : (1 : ℝ) ≤ ns := by exact_mod_cast ns1
  refine set_union (set_union (SBnd.mono (k := .real) ws (by linarith)) ?_) ?_
  · rintro x ⟨keepLow, y, hy, rfl⟩
    have q01 : 0 ≤ (1 / ns : ℝ) ∧ (1 / ns : ℝ) ≤ 1 :=
      ⟨by positivity, by rw [div_le_one (by linarith)]; exact nsR⟩
    have qom : |(1 / ns : ℝ)| ≤ omegaMax := by
      rw [abs_of_nonneg q01.1]
      exact q01.2.trans (le_trans (by norm_num) two_le_omegaMax)
    obtain ⟨ff, fv⟩ := lit_val M qom
    have f1 : |(lit M (1 / ns)).val| ≤ 1 := by
      rw [fv, abs_of_nonneg (rn_nonneg M q01.1)]
      exact rn_le_of_le M isFloat64_one.1 q01.2
    have p4 := P400_ge
    have fP : |(lit M (1 / ns)).val| ≤ P400 := f1.trans (le_trans (by norm_num) p4)
    have WP : W ≤ P400 := W1.trans (le_trans (by norm_num) p4)
    refine Bnd.mono (k := .real) (Common.Lengths.bnd_scale2 M keepLow ff fP (ws y hy) WP) ?_
    have gs : grow * (|(lit M (1 / ns)).val| * W) ≤ 1001 / 1000 * W :=
      mul_le_mul grow_le' (mul_le_of_le_one_left W0 f1) (mul_nonneg (abs_nonneg _) W0) (by norm_num)
    have t : tiny ≤ 1 / 10 ^ 3 := tiny_le.trans (by norm_num)
    linarith
  · refine set_mul M (k₁ := .real) (k₂ := .real) ws (over_size M ns1) W0 (by norm_num) (W1.trans (by norm_num))
      (by norm_num) ?_
    have t : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 ^ 3 := by norm_num
    linarith

/-- `CrossSet` with the samples of the two velocities as sets `V0`, `V2`. -/
def CrossOf (V0 V2 : Set (BallOf .real)) (ns : ℕ) : Set (BallOf .real) :=
  let q := QSet M C
  let ri := RinvSet M C
  let wt := ScaledWeightSet M C ns
  let w := mulR M (mulR M q ri) wt ∪ mulR M (mulR M q wt) ri ∪ mulR M (mulR M ri wt) q
  let uz := pm (mulR M V0 V2)
  sumsS M (mulR M w uz) 2 ∪ mulR M w (sumsS M uz 2) ∪
    {((⟨float64Zero, float64Zero, float64Zero⟩ : RealBall) : BallOf .real)}

lemma crossSet_eq (ns : ℕ) : CrossSet M kl C ns = CrossOf M C (VelSamples M kl C 0) (VelSamples M kl C 2) ns := rfl

/-- **The cross balls**: at most `21·10^90`, from the sizes of the samples of the velocities (`samples_size`). -/
lemma cross_size (weight : WeightStatement) {U0 U2 : Set (BallOf .real)}
    (vel0 : SBnd (k := .real) U0 (13 * 10 ^ 32 * (1 - C.a) ^ (1 + 0)))
    (vel2 : SBnd (k := .real) U2 (13 * 10 ^ 32 * (1 - C.a) ^ (1 + 2))) {ns : ℕ}
    (ns1 : 1 ≤ ns) : SBnd (k := .real) (CrossOf M C U0 U2 ns) (21 * 10 ^ 90) := by
  have s := width_pos C
  have a1 : 0 < 1 - C.a := lt_of_lt_of_le (by norm_num) s.1
  set σ := 1 - C.a with hσ
  have q := q_size M C
  have ri : SBnd (k := .real) (RinvSet M C) (27 * 10 ^ 6 * σ) := rinv_size M C
  have wt : SBnd (k := .real) (ScaledWeightSet M C ns) (103 / 100 * (2 * 10 ^ 17 / σ ^ 3)) :=
    scaled_size M C weight ns1
  set V := 103 / 100 * (2 * 10 ^ 17 / σ ^ 3) with hV
  have s3 : 0 < σ ^ 3 := pow_pos a1 _
  have V0 : 0 ≤ V := by positivity
  have V1 : V ≤ 3 * 10 ^ 32 := by
    have h := (inv_cube C).2.1
    rw [← hσ] at h
    rw [hV]; linarith
  have ri0 : 0 ≤ 27 * 10 ^ 6 * σ := by positivity
  have ri1 : 27 * 10 ^ 6 * σ ≤ 27 * 10 ^ 6 := mul_le_of_le_one_right (by norm_num) s.2
  have σlo : (1 : ℝ) / 10 ^ 5 ≤ σ := s.1
  have σV : σ * V = 206 * 10 ^ 15 / σ ^ 2 := by
    have ne : σ ≠ 0 := a1.ne'
    rw [hV]; field_simp; try ring
  have s21 : σ ^ 2 ≤ 1 := pow_le_one₀ a1.le s.2
  have s2 : 0 < σ ^ 2 := pow_pos a1 _
  set Wc := 59 * 10 ^ 23 / σ ^ 2 with hWc
  have Wc0 : 0 ≤ Wc := by positivity
  have Wc1 : Wc ≤ 59 * 10 ^ 33 := by
    rw [hWc, div_le_iff₀ s2]
    have h : (1 / 10 ^ 5 : ℝ) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (by norm_num) σlo 2
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left h (by norm_num))
  have Wc2 : 59 * 10 ^ 23 ≤ Wc := by
    rw [hWc, le_div_iff₀ s2]
    exact mul_le_of_le_one_right (by norm_num) s21
  -- the three bracketings of `q r⁻¹ wt`
  have last : ∀ x : ℝ, x ≤ 582 * 10 ^ 22 / σ ^ 2 → x + 1 / 10 ^ 100 ≤ Wc := by
    intro x hx
    have e : Wc = 582 * 10 ^ 22 / σ ^ 2 + 8 * 10 ^ 22 / σ ^ 2 := by rw [hWc]; ring
    have h : 8 * 10 ^ 22 ≤ 8 * 10 ^ 22 / σ ^ 2 := by
      rw [le_div_iff₀ s2]; exact mul_le_of_le_one_right (by norm_num) s21
    have t : (1 : ℝ) / 10 ^ 100 ≤ 8 * 10 ^ 22 := by norm_num
    linarith
  have t1 : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 ^ 50 := by norm_num
  have w1 : SBnd (k := .real) (mulR M (mulR M (QSet M C) (RinvSet M C)) (ScaledWeightSet M C ns)) Wc := by
    have qri : SBnd (k := .real) (mulR M (QSet M C) (RinvSet M C)) (282 * 10 ^ 5 * σ) := by
      refine set_mul M (k₁ := .real) (k₂ := .real) q ri (by norm_num) ri0 (by norm_num)
        (ri1.trans (by norm_num)) ?_
      have e : 1001 / 1000 * (104 / 100 * (27 * 10 ^ 6 * σ)) = (1001 / 1000 * (104 / 100) * (27 * 10 ^ 6)) * σ := by
        ring
      have c : (1001 / 1000 * (104 / 100) * (27 * 10 ^ 6) : ℝ) = 28108080 := by norm_num
      rw [e, c]
      have t : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 ^ 3 := by norm_num
      linarith
    refine set_mul M (k₁ := .real) (k₂ := .real) qri wt (by positivity) V0
      (le_trans (mul_le_of_le_one_right (by norm_num) s.2) (by norm_num)) (V1.trans (by norm_num)) (last _ ?_)
    have e : 1001 / 1000 * (282 * 10 ^ 5 * σ * V) = (1001 / 1000 * (282 * 10 ^ 5)) * (σ * V) := by ring
    rw [e, σV, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) s2.le
  have w2 : SBnd (k := .real) (mulR M (mulR M (QSet M C) (ScaledWeightSet M C ns)) (RinvSet M C)) Wc := by
    have qwt : SBnd (k := .real) (mulR M (QSet M C) (ScaledWeightSet M C ns)) (1042 / 1000 * V) := by
      refine set_mul M (k₁ := .real) (k₂ := .real) q wt (by norm_num) V0 (by norm_num) (V1.trans (by norm_num)) ?_
      have V2 : 1 ≤ V := by
        have h := (inv_cube C).2.2
        rw [← hσ] at h
        have e : V = 206 * 10 ^ 15 * (1 / σ ^ 3) := by rw [hV]; ring
        rw [e]; linarith
      have t : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 ^ 3 := by norm_num
      linarith
    refine set_mul M (k₁ := .real) (k₂ := .real) qwt ri (by positivity) ri0
      (le_trans (mul_le_mul_of_nonneg_left V1 (by norm_num)) (by norm_num)) (ri1.trans (by norm_num)) (last _ ?_)
    have e : 1001 / 1000 * (1042 / 1000 * V * (27 * 10 ^ 6 * σ))
        = (1001 / 1000 * (1042 / 1000) * (27 * 10 ^ 6)) * (σ * V) := by ring
    rw [e, σV, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) s2.le
  have w3 : SBnd (k := .real) (mulR M (mulR M (RinvSet M C) (ScaledWeightSet M C ns)) (QSet M C)) Wc := by
    have riwt : SBnd (k := .real) (mulR M (RinvSet M C) (ScaledWeightSet M C ns))
        (1002 / 1000 * (27 * 10 ^ 6 * σ * V)) := by
      refine set_mul M (k₁ := .real) (k₂ := .real) ri wt ri0 V0 (ri1.trans (by norm_num)) (V1.trans (by norm_num)) ?_
      have h : 1 ≤ 27 * 10 ^ 6 * σ * V := by
        rw [mul_assoc, σV]
        have h1 : 206 * 10 ^ 15 ≤ 206 * 10 ^ 15 / σ ^ 2 := by
          rw [le_div_iff₀ s2]; exact mul_le_of_le_one_right (by norm_num) s21
        exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left h1 (by norm_num))
      have t : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 ^ 4 := by norm_num
      linarith
    have prod : 27 * 10 ^ 6 * σ * V ≤ 27 * 10 ^ 6 * (3 * 10 ^ 32) := mul_le_mul ri1 V1 V0 (by norm_num)
    refine set_mul M (k₁ := .real) (k₂ := .real) riwt q (by positivity) (by norm_num)
      (le_trans (mul_le_mul_of_nonneg_left prod (by norm_num)) (by norm_num)) (by norm_num) (last _ ?_)
    have e : 1001 / 1000 * (1002 / 1000 * (27 * 10 ^ 6 * σ * V) * (104 / 100))
        = (1001 / 1000 * (1002 / 1000) * (104 / 100) * (27 * 10 ^ 6)) * (σ * V) := by ring
    rw [e, σV, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) s2.le
  have w := set_union (set_union w1 w2) w3
  -- the samples of the two velocities
  have v0 : SBnd (k := .real) U0 (13 * 10 ^ 32 * σ ^ (1 + 0)) := vel0
  have v2 : SBnd (k := .real) U2 (13 * 10 ^ 32 * σ ^ (1 + 2)) := vel2
  have u0 : 0 ≤ 13 * 10 ^ 32 * σ ^ (1 + 0) := by positivity
  have u2 : 0 ≤ 13 * 10 ^ 32 * σ ^ (1 + 2) := by positivity
  have U0le : 13 * 10 ^ 32 * σ ^ (1 + 0) ≤ 13 * 10 ^ 32 :=
    mul_le_of_le_one_right (by norm_num) (pow_le_one₀ a1.le s.2)
  have U2le : 13 * 10 ^ 32 * σ ^ (1 + 2) ≤ 13 * 10 ^ 32 :=
    mul_le_of_le_one_right (by norm_num) (pow_le_one₀ a1.le s.2)
  set Z := 170 * 10 ^ 64 * σ ^ 4 with hZ
  have Z0 : 0 ≤ Z := by positivity
  have Z1 : Z ≤ 170 * 10 ^ 64 := mul_le_of_le_one_right (by norm_num) (pow_le_one₀ a1.le s.2)
  have Z2 : 1 ≤ Z := by
    have h : (1 / 10 ^ 5 : ℝ) ^ 4 ≤ σ ^ 4 := pow_le_pow_left₀ (by norm_num) σlo 4
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 170 * 10 ^ 64 by norm_num))
  have uz : SBnd (k := .real) (pm (mulR M U0 U2)) Z := by
    have m : SBnd (k := .real) (mulR M U0 U2) Z := by
      refine set_mul M (k₁ := .real) (k₂ := .real) v0 v2 u0 u2 (U0le.trans (by norm_num))
        (U2le.trans (by norm_num)) ?_
      have e : 1001 / 1000 * (13 * 10 ^ 32 * σ ^ (1 + 0) * (13 * 10 ^ 32 * σ ^ (1 + 2)))
          = (1001 / 1000 * (13 * 10 ^ 32) * (13 * 10 ^ 32)) * σ ^ 4 := by ring
      have d : Z = (1001 / 1000 * (13 * 10 ^ 32) * (13 * 10 ^ 32)) * σ ^ 4 + (831 * 10 ^ 61) * σ ^ 4 := by
        rw [hZ]; ring
      have h : (1 / 10 ^ 5 : ℝ) ^ 4 ≤ σ ^ 4 := pow_le_pow_left₀ (by norm_num) σlo 4
      have t : (1 : ℝ) / 10 ^ 100 ≤ (831 * 10 ^ 61) * σ ^ 4 :=
        le_trans (by norm_num) (mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 831 * 10 ^ 61 by norm_num))
      rw [e, d]; linarith
    exact set_union m (set_neg m)
  -- the products
  have WZ : Wc * Z = 1003 * 10 ^ 88 * σ ^ 2 := by
    have ne : σ ≠ 0 := a1.ne'
    rw [hWc, hZ]; field_simp; try ring
  have WZ1 : Wc * Z ≤ 1003 * 10 ^ 88 := by
    rw [WZ]; exact mul_le_of_le_one_right (by norm_num) s21
  have WZ0 : 0 ≤ Wc * Z := mul_nonneg Wc0 Z0
  have Wc100 : Wc ≤ 10 ^ 100 := Wc1.trans (by norm_num)
  have Z100 : Z ≤ 10 ^ 100 := Z1.trans (by norm_num)
  have tn : (1 : ℝ) / 10 ^ 100 ≤ 1 := by norm_num
  refine set_union (set_union ?_ ?_) ?_
  · have wuz : SBnd (k := .real) (mulR M (mulR M (mulR M (QSet M C) (RinvSet M C)) (ScaledWeightSet M C ns) ∪
        mulR M (mulR M (QSet M C) (ScaledWeightSet M C ns)) (RinvSet M C) ∪
        mulR M (mulR M (RinvSet M C) (ScaledWeightSet M C ns)) (QSet M C))
        (pm (mulR M U0 U2))) (101 * 10 ^ 89) := by
      refine set_mul M (k₁ := .real) (k₂ := .real) w uz Wc0 Z0 Wc100 Z100 ?_
      linarith
    exact sums_two M wuz (by norm_num) (by norm_num) (by norm_num)
  · have two : SBnd (k := .real) (sumsS M (pm (mulR M U0 U2)) 2)
        (2003 / 1000 * Z) := by
      refine sums_two M uz Z0 Z100 ?_
      linarith
    refine set_mul M (k₁ := .real) (k₂ := .real) w two Wc0 (mul_nonneg (by norm_num) Z0) Wc100
      (le_trans (mul_le_mul_of_nonneg_left Z1 (by norm_num)) (by norm_num)) ?_
    have e : 1001 / 1000 * (Wc * (2003 / 1000 * Z)) = 1001 / 1000 * (2003 / 1000) * (Wc * Z) := by ring
    rw [e]
    linarith
  · intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    have z : float64Zero.val = 0 := rfl
    refine ⟨trivial, trivial, trivial, le_of_eq z.symm, ?_⟩
    unfold sizeR
    change |float64Zero.val| + |float64Zero.val| + float64Zero.val ≤ _
    rw [z, abs_zero]; norm_num

/-! ### The error length of `R·curl` -/

/-- One component of the loop of `curl_error`. -/
private lemma curl_step {m ns : ℕ} (b : Fin m → Fin ns → RealBall) (ns1 : 1 ≤ ns) (size : 3 * (m * ns) < 2 * 10 ^ 8)
    (hb : ∀ ν s, BoundR (b ν s) (9 * 10 ^ 40)) {q : Fin m → Float64Val}
    (hq : q ∈ row_square M (fun ν s => M.add_rn (b ν s).lo.abs (b ν s).rad)) {t : Float64Val}
    (ht : t ∈ Assume.torch.sum M q) : NonNegOrInf t ∧ (t.IsFin → t.val ≤ 7 * 10 ^ 89) := by
  have one : ∀ ν : Fin m, ns ≤ 2 * 10 ^ 8 ∧ ns ≤ m * ns := fun ν => by
    have h : ns ≤ m * ns := Nat.le_mul_of_pos_left ns (by have := ν.isLt; omega)
    exact ⟨by omega, h⟩
  have qnn : ∀ ν, NonNegOrInf (q ν) := fun ν => (row_square.contract M hq (one ν).1 ν).1
  refine ⟨(Assume.torch.sum_lower M ht qnn).1, fun f => ?_⟩
  rcases Nat.eq_zero_or_pos m with z | mpos
  · have h := torch_sum_le M (by omega : m ≤ 10 ^ 8) ht qnn f (E := 0)
      (fun ν => absurd ν.isLt (by omega))
    rw [mul_zero, mul_zero] at h
    exact h.trans (by norm_num)
  have msmall : m ≤ 10 ^ 8 := by
    have h : m ≤ m * ns := Nat.le_mul_of_pos_right m ns1
    omega
  have each : ∀ ν, (q ν).IsFin → (q ν).val ≤ (ns : ℝ) * (102 / 100 * (10 ^ 41) ^ 2) := by
    intro ν qf
    have h := (row_square_le M hq (one ν).1 ν qf (B := 10 ^ 41) (by positivity) fun fin s => by
      obtain ⟨-, -, -, r0, size_b⟩ := hb ν s
      unfold sizeR at size_b
      have a1 := abs_nonneg (b ν s).hi.val
      have d := abs_nonneg (b ν s).lo.val
      have l0 : NonNegOrInf (b ν s).lo.abs := nonNegOrInf_abs _
      have h2 := low_rad_le M (fin s) (L := |(b ν s).lo.val|) (R := (b ν s).rad.val) d r0 le_rfl l0 fun _ => by
        have e : (b ν s).lo.abs.val = |(b ν s).lo.val| := by rw [val_abs]
        have k : |(b ν s).lo.val| ≤ 102 / 100 * |(b ν s).lo.val| := le_mul_of_one_le_left d (by norm_num)
        have t : (0 : ℝ) ≤ 1 / 10 ^ 190 := by positivity
        rw [e]; linarith
      refine h2.trans ?_
      have t : (1 : ℝ) / 10 ^ 180 ≤ 1 := by norm_num
      linarith).2
    have nsR : (1 : ℝ) ≤ ns := by exact_mod_cast ns1
    have t : (1 : ℝ) / 10 ^ 190 ≤ 1 := by norm_num
    linarith
  have h := torch_sum_le M msmall ht qnn f each
  have mns : (m : ℝ) * ns ≤ 67 * 10 ^ 6 := by
    have h : m * ns ≤ 67 * 10 ^ 6 := by omega
    exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_right mns (show (0 : ℝ) ≤ 102 / 100 * (10 ^ 41) ^ 2 by positivity)
  rw [mul_assoc] at h2
  have c : (1001 : ℝ) / 1000 * (67 * 10 ^ 6 * (102 / 100 * (10 ^ 41) ^ 2)) ≤ 7 * 10 ^ 89 := by norm_num
  linarith

private lemma add_up {a t : Float64Val} (ha : NonNegOrInf a) (ht : NonNegOrInf t) (f : (M.add_rn a t).IsFin) :
    (M.add_rn a t).val ≤ (1 + u) * (a.val + t.val) ∧ a.IsFin ∧ t.IsFin := by
  have p := add_rn_isFin_args M f
  refine ⟨?_, p⟩
  rw [add_rn_val M f]
  exact rn_add_le M (isFloat64Unbounded_val p.1) (isFloat64Unbounded_val p.2) (add_nonneg (ha.2 p.1) (ht.2 p.2))

/-- `cell_quadratic.curl_error` for `R·curl` samples of size at most `9·10^40`: at most `10^48`. -/
lemma curl_error_le {m ns : ℕ} (b : Fin 3 → Fin m → Fin ns → RealBall) (ns1 : 1 ≤ ns)
    (size : 3 * (m * ns) < 2 * 10 ^ 8) (hb : ∀ i ν s, BoundR (b i ν s) (9 * 10 ^ 40)) {err : Float64Val}
    (result : err ∈ cell_quadratic.curl_error M b) : NonNegOrInf err ∧ (err.IsFin → err.val ≤ 10 ^ 48) := by
  rw [cell_quadratic.curl_error_def] at result
  obtain ⟨total, h, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  refine ⟨root_nni M total, fun f => ?_⟩
  rw [show List.finRange 3 = [0, 1, 2] from rfl] at h
  simp only [List.foldlM_cons, List.foldlM_nil] at h
  have step : ∀ (c : Fin 3) (acc r : Float64Val), r ∈ (do
      let q ← row_square M (fun ν s => M.add_rn (b c ν s).lo.abs (b c ν s).rad)
      let t ← Assume.torch.sum M q
      pure (M.add_rn acc t)) →
      ∃ t, NonNegOrInf t ∧ (t.IsFin → t.val ≤ 7 * 10 ^ 89) ∧ r = M.add_rn acc t := by
    intro c acc r hr
    obtain ⟨q, hq, hr⟩ := Prog.mem_bind.1 hr
    obtain ⟨t, ht, hr⟩ := Prog.mem_bind.1 hr
    have h := curl_step M (b c) ns1 size (hb c) hq ht
    exact ⟨t, h.1, h.2, Prog.mem_pure.1 hr⟩
  obtain ⟨x, hx, h⟩ := Prog.mem_bind.1 h
  obtain ⟨y, hy, h⟩ := Prog.mem_bind.1 h
  obtain ⟨z, hz, h⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_pure] at h
  subst h
  obtain ⟨t0, n0, l0, rfl⟩ := step 0 _ _ hx
  obtain ⟨t1, n1, l1, rfl⟩ := step 1 _ _ hy
  obtain ⟨t2, n2, l2', rfl⟩ := step 2 _ _ hz
  have sq : ∀ total : Float64Val, total = M.add_rn (M.add_rn (M.add_rn float64Zero t0) t1) t2 → total.IsFin →
      total.val ≤ (10 ^ 46) ^ 2 := by
    rintro total rfl tf
    have a0 := nonNegOrInf_add_rn M nonNegOrInf_zero n0
    have a1 := nonNegOrInf_add_rn M a0 n1
    obtain ⟨e2, f1, g2⟩ := add_up M a1 n2 tf
    obtain ⟨e1, f0, g1⟩ := add_up M a0 n1 f1
    obtain ⟨e0, -, g0⟩ := add_up M nonNegOrInf_zero n0 f0
    have z : float64Zero.val = 0 := rfl
    rw [z, zero_add] at e0
    have uu : 1 + u ≤ 1001 / 1000 := by unfold u; norm_num
    have u0 := u_nonneg
    have b0 := l0 g0
    have b1 := l1 g1
    have b2 := l2' g2
    have s0 : (M.add_rn float64Zero t0).val ≤ 8 * 10 ^ 89 :=
      e0.trans ((mul_le_mul uu b0 (n0.2 g0) (by norm_num)).trans (by norm_num))
    have s1 : (M.add_rn (M.add_rn float64Zero t0) t1).val ≤ 16 * 10 ^ 89 :=
      e1.trans ((mul_le_mul uu (add_le_add s0 b1) (add_nonneg (a0.2 f0) (n1.2 g1)) (by norm_num)).trans
        (by norm_num))
    exact e2.trans ((mul_le_mul uu (add_le_add s1 b2) (add_nonneg (a1.2 f1) (n2.2 g2)) (by norm_num)).trans
      (by norm_num))
  exact (sqrt_rn_le M f (by positivity) (sq _ rfl)).trans (by norm_num)

/-! ### The call -/

/-- `SecondCall` with the sets of the balls of the rows as arguments: `RS` for `R·curl`, `CS` for the cross balls. -/
def SecondCallOf (RS : Set (BallOf .real)) (CS : ℕ → Set (BallOf .real)) (X : Call) : Prop :=
  ∃ (R J m ns : ℕ) (a : Fin R → Fin (3 * (m * ns)) → Float64Val) (err_a : Fin R → Float64Val)
    (c : Fin J → Fin (3 * (m * ns)) → Float64Val) (err_c : Fin J → Float64Val),
    X = ⟨R, J, 3 * (m * ns), a, err_a, c, err_c⟩ ∧ 1 ≤ ns ∧ 3 * (m * ns) < 2 * 10 ^ 8 ∧
    (∀ l, ∃ b : Fin 3 → Fin m → Fin ns → RealBall, (∀ i ν s, (b i ν s : BallOf .real) ∈ RS) ∧
      (∀ i ν s, a l (finProdFinEquiv (i, finProdFinEquiv (ν, s))) = (b i ν s).hi) ∧
      err_a l ∈ cell_quadratic.curl_error M b) ∧
    (∀ j, ∃ b : Fin (3 * (m * ns)) → RealBall, (∀ p, (b p : BallOf .real) ∈ CS ns) ∧
      (∀ p, c j p = (b p).hi) ∧ err_c j ∈ cell_quadratic.cross_error M b)

lemma secondCall_iff (X : Call) :
    SecondCall M kl C X ↔ SecondCallOf M (RcurlSamples M kl C) (CrossSet M kl C) X := Iff.rfl

/-- The rows of one call, from the sizes of the `R·curl` balls and of the cross balls. -/
lemma short_of_sizes {RS : Set (BallOf .real)} {CS : ℕ → Set (BallOf .real)}
    (curl : ∀ x ∈ RS, BoundR x (9 * 10 ^ 40))
    (cross : ∀ ns, 1 ≤ ns → SBnd (k := .real) (CS ns) (21 * 10 ^ 90)) {X : Call}
    (h : SecondCallOf M RS CS X) : Short X (10 ^ 48) (10 ^ 96) := by
  obtain ⟨R, J, m, ns, a, ea, c, ec, rfl, ns1, short, rowa, rowc⟩ := h
  refine ⟨fun l => ?_, fun j => ?_, fun l j fa fc => ⟨?_, ?_⟩⟩
  · obtain ⟨b, mem, -, run⟩ := rowa l
    exact (curl_error_le M b ns1 short (fun i ν s => curl _ (mem i ν s)) run).1
  · obtain ⟨b, -, -, run⟩ := rowc j
    change NonNegOrInf (ec j)
    rw [cell_quadratic.cross_error_def] at run
    obtain ⟨q, -, run⟩ := Prog.mem_bind.1 run
    rw [Prog.mem_pure] at run
    rw [run]; exact root_nni M _
  · change (ea l).IsFin at fa
    change l2 (fun p => (a l p).val) ≤ 10 ^ 48 ∧ (ea l).val ≤ 10 ^ 48
    obtain ⟨b, mem, words, run⟩ := rowa l
    have hb : ∀ i ν s, BoundR (b i ν s) (9 * 10 ^ 40) := fun i ν s => curl _ (mem i ν s)
    refine ⟨?_, (curl_error_le M b ns1 short hb run).2 fa⟩
    refine (length_le short.le _ (A := 9 * 10 ^ 40) (by norm_num) fun p => ?_).trans (by norm_num)
    obtain ⟨⟨i, q⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨ν, s⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [words]
    obtain ⟨-, -, -, r0, size⟩ := hb i ν s
    unfold sizeR at size
    have := abs_nonneg (b i ν s).lo.val
    linarith
  · change (ec j).IsFin at fc
    change l2 (fun p => (c j p).val) ≤ 10 ^ 96 ∧ (ec j).val ≤ 10 ^ 96
    obtain ⟨b, mem, words, run⟩ := rowc j
    have hb : ∀ p, BoundR (b p) (21 * 10 ^ 90) := fun p => cross ns ns1 _ (mem p)
    have h := cross_error_length M short.le b (by norm_num) hb run fc
    have e : (fun p => (c j p).val) = fun p => (b p).hi.val := funext fun p => by rw [words]
    rw [e]
    exact ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩

/-- **Part B, third statement** (`SecondStatement`). -/
theorem second_statement : SecondStatement := by
  intro torus enclosed weight M kl C X h
  have s := width_pos C
  have s0 : 0 ≤ 1 - C.a := le_trans (by norm_num) s.1
  have vel : ∀ e ≤ 2, SBnd (k := .real) (VelSamples M kl C e) (13 * 10 ^ 32 * (1 - C.a) ^ (1 + e)) := by
    rintro e e2 x ⟨i, hx⟩
    exact samples_size M kl C torus enclosed .vel e2 i x hx
  refine short_of_sizes M (RS := RcurlSamples M kl C) (CS := CrossSet M kl C) ?_ ?_ h
  · rintro x ⟨i, hx⟩
    refine Bnd.mono (k := .real) (samples_size M kl C torus enclosed .rcurl (by omega : 0 ≤ 2) i x hx) ?_
    exact mul_le_of_le_one_right (by norm_num [Fld.sample]) (pow_le_one₀ s0 s.2)
  · intro ns ns1
    exact cross_size M C weight (vel 0 (by omega)) (vel 2 le_rfl) ns1

end Common.Lengths.PartB
