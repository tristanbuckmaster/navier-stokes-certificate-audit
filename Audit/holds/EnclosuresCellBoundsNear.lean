import Audit.holds.EnclosuresCellBoundsAngle
import Audit.holds.EnclosuresCellBoundsMax

/-!
# `holds/enclosures.py`, `HoldErrors._bounds`: before one pair of discs

What the monitor leaves to a disc that was inverted, and the constants as they are held. Used by
`EnclosuresCellBoundsPoint.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures.boundsproof

open holds.covers (Made Hands)
open holds.covers.param_map (vC rhoC zC RC Analytic Given)
open models.cell_models
open models.cell_models.prim

/-! ## What the monitor leaves to a disc that was inverted -/

/-- `Disc.inv` with no event: a centre that is at most `2^1000` is at most `2^202`, because the held modulus is at
most `2^200`. -/
lemma inv_small (M : ArithModel) {d out : Disc} (made : Made d) (fin : d.2.IsFin)
    (big : ‖ComplexF.val d.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) (mem : (out, false) ∈ holds.covers.Disc.inv M d) :
    ‖ComplexF.val d.1‖ ≤ (2 : ℝ) ^ (202 : ℤ) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  unfold holds.covers.Disc.inv at mem
  obtain ⟨s, hs, e1⟩ := Prog.mem_bind.1 mem
  obtain ⟨w, hw, e2⟩ := Prog.mem_bind.1 e1
  obtain ⟨p, hp, e3⟩ := Prog.mem_bind.1 e2
  obtain ⟨-, eev⟩ := Prod.ext_iff.1 (Prog.mem_pure.1 e3)
  have ev := (Bool.or_eq_false_iff.1 eev.symm).1
  obtain ⟨cf, -, -⟩ := made fin
  have sf : s.IsFin := hs.2.1 cf big
  set c := ‖ComplexF.val d.1‖ with hc
  by_cases low : (2 : ℝ) ^ (-301 : ℤ) ≤ c
  swap
  · exact (le_of_lt (not_le.1 low)).trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have rel := (abs_le.1 ((hs.2.2 sf).2.2.1 low)).1
  rw [← hc] at rel
  have c0 : 0 ≤ c := norm_nonneg _
  have uc : u * c ≤ 1 / 10 ^ 15 * c := mul_le_mul_of_nonneg_right hu1 c0
  have shi : s.val ≤ 2 * c := by
    have := (abs_le.1 ((hs.2.2 sf).2.2.1 low)).2
    rw [← hc] at this
    linarith
  have slo : c * (999 / 1000) ≤ s.val := by linarith
  have s0 : 0 ≤ s.val := le_trans (mul_nonneg c0 (by norm_num)) slo
  -- the factor `1 - 2e-15`
  have q := lit_dec M (x := 2 / 10 ^ 15) ((ten_pow_ge (show 15 ≤ 225 by norm_num)).trans (by norm_num))
    (by norm_num)
  set q2 := lit M (2 / 10 ^ 15) with hq2
  have q0 : 0 ≤ q2.val := le_trans (mul_nonneg one_sub_u_pos.le (by norm_num)) q.2.1
  have q1 : q2.val ≤ 1 / 1000 := by
    refine q.2.2.trans ?_
    have : (1 + u) * (2 / 10 ^ 15) ≤ (1 + 1 / 10 ^ 15) * (2 / 10 ^ 15) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    exact this.trans (by norm_num)
  have big1 : ∀ x : ℝ, |x| ≤ 10 → |x| ≤ (2 : ℝ) ^ (1000 : ℤ) := fun x hx =>
    hx.trans (le_trans (show (10 : ℝ) ≤ 2 ^ (4 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  have a1 : |float64One.val - q2.val| ≤ 10 := by
    rw [val_float64One, abs_le]
    constructor <;> linarith
  have S := holds.fields.sub_ok M isFin_float64One q.1 (big1 _ a1)
  rw [val_float64One, abs_of_nonneg (show (0 : ℝ) ≤ 1 - q2.val by linarith)] at S
  set f := M.sub_rn float64One q2 with hf
  have flo : 99 / 100 ≤ f.val := by
    have h1 := (abs_le.1 S.2).1
    have h2 : u * (1 - q2.val) ≤ 1 / 10 ^ 15 * 1 := mul_le_mul hu1 (by linarith) (by linarith) (by norm_num)
    linarith
  have fhi : f.val ≤ 101 / 100 := by
    have h1 := (abs_le.1 S.2).2
    have h2 : u * (1 - q2.val) ≤ 1 / 10 ^ 15 * 1 := mul_le_mul hu1 (by linarith) (by linarith) (by norm_num)
    linarith
  have f0 : 0 ≤ f.val := by linarith
  have sb : s.val ≤ (2 : ℝ) ^ (999 : ℤ) * 4 := by
    refine shi.trans ?_
    have e : (2 : ℝ) ^ (999 : ℤ) * 4 = 2 ^ (1000 : ℤ) * 2 := by
      rw [show (1000 : ℤ) = 999 + 1 by norm_num, zpow_add₀ two_ne_zero, zpow_one]; ring
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right big zero_le_two
  have sf1 : |s.val * f.val| ≤ omegaMax := by
    rw [abs_of_nonneg (mul_nonneg s0 f0)]
    have h1 := mul_le_mul sb (show f.val ≤ 2 by linarith) f0 (by positivity)
    refine h1.trans ?_
    have e : (2 : ℝ) ^ (999 : ℤ) * 4 * 2 = 2 ^ (1002 : ℤ) := by
      rw [show (1002 : ℤ) = 999 + 3 by norm_num, zpow_add₀ two_ne_zero]; norm_num; ring
    rw [e]
    exact two_zpow_le_omegaMax (by norm_num)
  have P : (M.mul_rn s f).IsFin ∧ (M.mul_rn s f).val = M.rn (s.val * f.val) := by
    rw [mul_rn_finite M sf S.1]
    exact lit_val M sf1
  have nle : (M.mul_rn s f).val ≤ (2 : ℝ) ^ (200 : ℤ) := by
    unfold holds.covers.disc_event_div at ev
    classical
    rw [decide_eq_false_iff_not] at ev
    exact le_of_not_gt fun g => ev ⟨P.1, g⟩
  have low200 : s.val * (49 / 50) ≤ (M.mul_rn s f).val := by
    rw [P.2]
    have h1 := mul_le_mul_of_nonneg_left flo s0
    have h2 := abs_rn_sub_le M (s.val * f.val)
    rw [abs_of_nonneg (mul_nonneg s0 f0)] at h2
    have h3 := (abs_le.1 h2).1
    have h4 : u * (s.val * f.val) ≤ 1 / 10 ^ 15 * (s.val * f.val) :=
      mul_le_mul_of_nonneg_right hu1 (mul_nonneg s0 f0)
    have h5 : (2 : ℝ) ^ (-302 : ℤ) ≤ s.val := by
      have e : (2 : ℝ) ^ (-301 : ℤ) = 2 ^ (-302 : ℤ) * 2 := by
        rw [show (-301 : ℤ) = -302 + 1 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      have := zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (-302)
      linarith
    have h6 : etaMin ≤ 1 / 10 ^ 6 * (2 : ℝ) ^ (-302 : ℤ) := by
      unfold etaMin
      have e : (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (-772 : ℤ) * 2 ^ (-302 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero]; norm_num
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg zero_le_two _)
      exact (zpow_le_zpow_right₀ one_le_two (show (-772 : ℤ) ≤ -20 by norm_num)).trans (by norm_num [zpow_neg])
    have h7 := h6.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))
    linarith
  have h200 : (2 : ℝ) ^ (202 : ℤ) = 2 ^ (200 : ℤ) * 4 := by
    rw [show (202 : ℤ) = 200 + 2 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have := zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) 200
  linarith

/-! ## The constants as they are held -/

lemma near_self {o : Float64Val} (h : o.IsFin) : NearC o o.val :=
  ⟨h, by rw [sub_self, abs_zero]; exact mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (abs_nonneg _)⟩

/-- `2 / (b - a)` as `kr`, `kz` are made. -/
lemma near_two_over (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin) (aa : |a.val| ≤ 10 ^ 8)
    (ba : |b.val| ≤ 10 ^ 8) (lo : (2 : ℝ) ^ (-100 : ℤ) ≤ b.val - a.val) :
    NearC (M.div_rn float64Two (M.sub_rn b a)) (2 / (b.val - a.val)) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  set D := b.val - a.val with hD
  have D0 : 0 < D := lt_of_lt_of_le (zpow_pos two_pos _) lo
  have Dhi : D ≤ 2 * 10 ^ 8 := by
    have h1 := (abs_le.1 aa).1
    have h2 := (abs_le.1 ba).2
    linarith
  have big : (10 ^ 9 : ℝ) ≤ 2 ^ (1000 : ℤ) :=
    le_trans (show (10 ^ 9 : ℝ) ≤ 2 ^ (30 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have d := holds.fields.sub_ok M bf af (by
    rw [← hD, abs_of_pos D0]; exact Dhi.trans (le_trans (by norm_num) big))
  rw [← hD, abs_of_pos D0] at d
  set h := (M.sub_rn b a).val with hh
  have uD : u * D ≤ 1 / 10 ^ 15 * D := mul_le_mul_of_nonneg_right hu1 D0.le
  have hl : D * (999 / 1000) ≤ h := by
    have := (abs_le.1 d.2).1
    linarith
  have h0 : 0 < h := lt_of_lt_of_le (mul_pos D0 (by norm_num)) hl
  have q : |(2 : ℝ) / h| ≤ 2 ^ (1000 : ℤ) := by
    rw [abs_of_pos (div_pos two_pos h0), div_le_iff₀ h0]
    have h1 : (2 : ℝ) ^ (-101 : ℤ) ≤ h := by
      have e : (2 : ℝ) ^ (-100 : ℤ) = 2 ^ (-101 : ℤ) * 2 := by
        rw [show (-100 : ℤ) = -101 + 1 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      have := zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (-101)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) 1000)
    rw [← zpow_add₀ two_ne_zero] at h2
    exact le_trans (le_trans (show (2 : ℝ) ≤ 2 ^ (1 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ one_le_two (by norm_num))) h2
  have w := holds.fields.div_ok M isFin_float64Two d.1 (by rw [← hh]; exact h0.ne') (by
    rw [val_float64Two, ← hh]; exact q)
  rw [val_float64Two, ← hh] at w
  refine ⟨w.1, recip_near D0 (d.2.trans (by
    have := mul_nonneg hu D0.le
    linarith)) (w.2.trans ?_) ?_⟩
  · have a0 := mul_nonneg hu (abs_nonneg (2 / h))
    have := etaMin_pos
    linarith
  · rw [abs_of_pos (div_pos two_pos D0), le_div_iff₀ D0]
    have h1 := mul_le_mul_of_nonneg_left Dhi (show (0 : ℝ) ≤ 1 / 10 ^ 20 by positivity)
    refine h1.trans ?_
    norm_num

/-- `torch_quotient` of `a = ±1` by a half width of the mesh. -/
lemma near_half (M : ArithModel) {a h q : Float64Val} {H : ℝ} (af : a.IsFin) (a1 : |a.val| = 1) (hf : h.IsFin)
    (Hlo : (2 : ℝ) ^ (-101 : ℤ) ≤ H) (Hhi : H ≤ 1) (he : |h.val - H| ≤ u * H)
    (hq : q ∈ holds.fields.torch_quotient M a h) : NearC q (a.val / H) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have H0 : 0 < H := lt_of_lt_of_le (zpow_pos two_pos _) Hlo
  have uH : u * H ≤ 1 / 10 ^ 15 * H := mul_le_mul_of_nonneg_right hu1 H0.le
  have he' := abs_le.1 he
  have hlo : (2 : ℝ) ^ (-102 : ℤ) ≤ h.val := by
    have e : (2 : ℝ) ^ (-101 : ℤ) = 2 ^ (-102 : ℤ) * 2 := by
      rw [show (-101 : ℤ) = -102 + 1 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    have := zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (-102)
    linarith [he'.1]
  have h0 : 0 < h.val := lt_of_lt_of_le (zpow_pos two_pos _) hlo
  have hhi : h.val ≤ 2 := by linarith [he'.2]
  have q1 : |a.val / h.val| ≤ 2 ^ (998 : ℤ) := by
    rw [abs_div, a1, abs_of_pos h0, div_le_iff₀ h0]
    have h2 := mul_le_mul_of_nonneg_left hlo (zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) 998)
    rw [← zpow_add₀ two_ne_zero] at h2
    exact le_trans (le_trans (show (1 : ℝ) ≤ 2 ^ (0 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ one_le_two (by norm_num))) h2
  have w := holds.fields.quot_ok M af hf
    (by rw [abs_of_pos h0]; exact (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans hlo)
    (by rw [abs_of_pos h0]; exact hhi.trans (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ))
      (zpow_le_zpow_right₀ one_le_two (by norm_num)))) q1 hq
  refine ⟨w.1, recip_near H0 (he.trans (by
    have := mul_nonneg hu H0.le
    linarith)) (w.2.trans ?_) ?_⟩
  · have u2 : u ^ 2 ≤ u := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) hu).trans (le_of_eq (mul_one u))
    have k : 2 * u + u ^ 2 ≤ 3 * u := by linarith
    have := mul_le_mul_of_nonneg_right k (abs_nonneg (a.val / h.val))
    linarith
  · rw [abs_div, a1, abs_of_pos H0, le_div_iff₀ H0]
    have h1 := mul_le_mul_of_nonneg_left Hhi (show (0 : ℝ) ≤ 1 / 10 ^ 20 by positivity)
    refine h1.trans ?_
    norm_num

/-- `1 / r_c ** 2` of line 463: a power of the C library and one quotient. -/
lemma near_inv_square (M : ArithModel) {r rc2 : Float64Val} (rf : r.IsFin) (lo : (2 : ℝ) ^ (-100 : ℤ) ≤ r.val)
    (hi : r.val ≤ 2 ^ (100 : ℤ)) (h : rc2 ∈ Lib.rel r.IsFin (8 * u) (r.val ^ 2)) :
    NearC (M.div_rn float64One rc2) (r.val ^ 2)⁻¹ ∧ |(M.div_rn float64One rc2).val| ≤ (2 : ℝ) ^ (201 : ℤ) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have r0 : 0 < r.val := lt_of_lt_of_le (zpow_pos two_pos _) lo
  set P := r.val ^ 2 with hP
  have P0 : 0 < P := pow_pos r0 2
  have Plo : (2 : ℝ) ^ (-200 : ℤ) ≤ P := by
    have h1 := pow_le_pow_left₀ (zpow_nonneg zero_le_two _) lo 2
    refine le_trans (le_of_eq ?_) h1
    rw [sq, ← zpow_add₀ two_ne_zero]; norm_num
  have Phi : P ≤ (2 : ℝ) ^ (200 : ℤ) := by
    have h1 := pow_le_pow_left₀ r0.le hi 2
    refine h1.trans (le_of_eq ?_)
    rw [sq, ← zpow_add₀ two_ne_zero]; norm_num
  have r2 := h rf (Or.inr (by
      rw [abs_of_pos P0]
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -200)) Plo))
    (by
      rw [abs_of_pos P0]
      have h1 : (2 : ℝ) ^ (201 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
      have e : (2 : ℝ) ^ (201 : ℤ) = 2 ^ (200 : ℤ) * 2 := by
        rw [show (201 : ℤ) = 200 + 1 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      linarith)
  rw [abs_of_pos P0] at r2
  have uP : u * P ≤ 1 / 10 ^ 15 * P := mul_le_mul_of_nonneg_right hu1 P0.le
  have h1 := (abs_le.1 r2.2).1
  have h2 := (abs_le.1 r2.2).2
  have half : P / 2 ≤ rc2.val := by linarith
  have v0 : 0 < rc2.val := lt_of_lt_of_le (half_pos P0) half
  have inv2 : 1 / rc2.val ≤ 2 * P⁻¹ := by
    have := one_div_le_one_div_of_le (half_pos P0) half
    refine this.trans (le_of_eq ?_)
    field_simp
  have Pinv : P⁻¹ ≤ (2 : ℝ) ^ (200 : ℤ) := by
    have := inv_anti₀ (zpow_pos two_pos _) Plo
    refine this.trans (le_of_eq ?_)
    rw [← zpow_neg]; norm_num
  have e201 : (2 : ℝ) ^ (201 : ℤ) = 2 * 2 ^ (200 : ℤ) := by
    rw [show (201 : ℤ) = 1 + 200 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
  have q : |(1 : ℝ) / rc2.val| ≤ 2 ^ (201 : ℤ) := by
    rw [abs_of_pos (div_pos one_pos v0), e201]
    exact inv2.trans (mul_le_mul_of_nonneg_left Pinv zero_le_two)
  have w := holds.fields.div_ok M isFin_float64One r2.1 v0.ne' (by
    rw [val_float64One]; exact q.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  rw [val_float64One] at w
  set o := M.div_rn float64One rc2 with ho
  have Pi0 : 0 < P⁻¹ := inv_pos.2 P0
  have d1 : |1 / rc2.val - P⁻¹| ≤ 17 * u * P⁻¹ := by
    have e : 1 / rc2.val - P⁻¹ = (P - rc2.val) * (1 / rc2.val) * P⁻¹ := by
      field_simp
    rw [e, abs_mul, abs_mul, abs_of_pos (div_pos one_pos v0), abs_of_pos Pi0, abs_sub_comm]
    refine mul_le_mul_of_nonneg_right ?_ Pi0.le
    have h3 := mul_le_mul r2.2 inv2 (div_pos one_pos v0).le (mul_nonneg (mul_nonneg (by norm_num) hu) P0.le)
    refine h3.trans (le_of_eq_of_le (b := 16 * u) ?_ (by linarith))
    field_simp
    ring
  have eta1 : etaMin ≤ u * P⁻¹ := by
    have h3 : (2 : ℝ) ^ (-200 : ℤ) ≤ P⁻¹ := by
      have := inv_anti₀ P0 Phi
      refine le_trans (le_of_eq ?_) this
      rw [← zpow_neg]
    have h4 : etaMin ≤ u * (2 : ℝ) ^ (-200 : ℤ) := by
      unfold etaMin u
      have e : (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (-874 : ℤ) * 2 ^ (-200 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero]; norm_num
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg zero_le_two _)
      refine (zpow_le_zpow_right₀ one_le_two (show (-874 : ℤ) ≤ -53 by norm_num)).trans (by norm_num [zpow_neg])
    exact h4.trans (mul_le_mul_of_nonneg_left h3 hu)
  have d2 : |o.val - P⁻¹| ≤ 20 * u * P⁻¹ := by
    have t := abs_sub_le o.val (1 / rc2.val) P⁻¹
    have h3 : u * |1 / rc2.val| ≤ u * (2 * P⁻¹) := by
      rw [abs_of_pos (div_pos one_pos v0)]
      exact mul_le_mul_of_nonneg_left inv2 hu
    have := w.2
    have := mul_nonneg hu Pi0.le
    linarith
  refine ⟨⟨w.1, by rw [abs_of_pos Pi0]; exact d2⟩, ?_⟩
  have t := abs_sub_abs_le_abs_sub o.val P⁻¹
  rw [abs_of_pos Pi0] at t
  have h3 : 20 * u * P⁻¹ ≤ P⁻¹ / 2 := by
    have := mul_le_mul_of_nonneg_right (show 20 * u ≤ 1 / 2 by linarith) Pi0.le
    linarith
  rw [e201]
  have := zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) 200
  linarith

end holds.enclosures.boundsproof
