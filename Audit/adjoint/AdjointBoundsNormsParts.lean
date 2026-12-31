import Audit.adjoint.AdjointBoundsNormsSteps

/-!
# `dual_norm_bounds`: steps of the proof, second part

The first term `base` (lines 674-675), the number `grad` (lines 679-682), and that `N` is never "not a number".
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect.dnb

open adjoint.adjoint_defect
open scoped Classical

attribute [local irreducible] pw bg

/-! ### The first term -/

/-- One addition keeps a lower bound of the form `(1-u)^k c - eta/2`. -/
lemma add_low {v c x y : ℝ} {k : ℕ} (hv : (1 - u) ^ k * c - etaMin / 2 ≤ v) (hx : 0 ≤ x)
    (hy : (1 - u) * (v + x) ≤ y) : (1 - u) ^ (k + 1) * (c + x) - etaMin / 2 ≤ y := by
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hv (le_refl x)) c0
  have h3 : (1 - u) ^ (k + 1) * x ≤ (1 - u) * x :=
    mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one c0 c1 (Nat.le_add_left 1 k)).trans_eq (pow_one _)) hx
  have h4 : (1 - u) * (etaMin / 2) ≤ etaMin / 2 :=
    mul_le_of_le_one_left (div_nonneg etaMin_nonneg zero_le_two) c1
  have e : (1 - u) * ((1 - u) ^ k * c - etaMin / 2 + x) =
      (1 - u) ^ (k + 1) * c + (1 - u) * x - (1 - u) * (etaMin / 2) := by rw [pow_succ]; ring
  rw [mul_add]
  linarith only [h2, h3, h4, e, hy]

/-- Line 674: `lin`. -/
lemma lin_low (M : ArithModel) {w0 : ℝ} (w00 : 0 ≤ w0) {w N1 N2 N3 N4 : Float64Val} (w0' : 0 ≤ w.val)
    (wlow : (1 - u) * w0 ≤ w.val) (p1 : 0 ≤ N1.val) (p2 : 0 ≤ N2.val) (p3 : 0 ≤ N3.val) (p4 : 0 ≤ N4.val)
    (fin : (M.add_rn (M.add_rn (M.add_rn (M.mul_rn w N1) N2) N3) N4).IsFin) :
    0 ≤ (M.add_rn (M.add_rn (M.add_rn (M.mul_rn w N1) N2) N3) N4).val ∧
    (1 - u) ^ 5 * (w0 * N1.val + N2.val + N3.val + N4.val) - etaMin ≤
      (M.add_rn (M.add_rn (M.add_rn (M.mul_rn w N1) N2) N3) N4).val := by
  have c0 := one_sub_u_nonneg
  have eta := etaMin_nonneg
  obtain ⟨a2f, -⟩ := add_rn_isFin_args M fin
  obtain ⟨a1f, -⟩ := add_rn_isFin_args M a2f
  obtain ⟨m1f, -⟩ := add_rn_isFin_args M a1f
  have v1 : (M.mul_rn w N1).val = M.rn (w.val * N1.val) := mul_rn_val M m1f
  have m10 : 0 ≤ (M.mul_rn w N1).val := v1 ▸ rn_nonneg M (mul_nonneg w0' p1)
  have l1 := rn_ge M (mul_nonneg w0' p1)
  rw [← v1] at l1
  have l2 := one_sub_mul_le_add_rn M a1f (add_nonneg m10 p2)
  have a10 : 0 ≤ (M.add_rn (M.mul_rn w N1) N2).val := le_trans (mul_nonneg c0 (add_nonneg m10 p2)) l2
  have l3 := one_sub_mul_le_add_rn M a2f (add_nonneg a10 p3)
  have a20 : 0 ≤ (M.add_rn (M.add_rn (M.mul_rn w N1) N2) N3).val :=
    le_trans (mul_nonneg c0 (add_nonneg a10 p3)) l3
  have l4 := one_sub_mul_le_add_rn M fin (add_nonneg a20 p4)
  refine ⟨le_trans (mul_nonneg c0 (add_nonneg a20 p4)) l4, ?_⟩
  have h1' : (1 - u) ^ 2 * (w0 * N1.val) - etaMin / 2 ≤ (M.mul_rn w N1).val := by
    have h1 : (1 - u) * ((1 - u) * w0 * N1.val) ≤ (1 - u) * (w.val * N1.val) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right wlow p1) c0
    have e : (1 - u) ^ 2 * (w0 * N1.val) = (1 - u) * ((1 - u) * w0 * N1.val) := by ring
    linarith only [h1, e, l1]
  have s2 := add_low h1' p2 l2
  have s3 := add_low s2 p3 l3
  have s4 := add_low s3 p4 l4
  have s5 : (1 - u) ^ 5 * (w0 * N1.val + N2.val + N3.val + N4.val) - etaMin / 2 ≤
      (M.add_rn (M.add_rn (M.add_rn (M.mul_rn w N1) N2) N3) N4).val := s4
  linarith only [s5, eta]

/-- Line 675: the square of `lin` over `w0`. -/
lemma quot_low (M : ArithModel) {lin w : Float64Val} {a : ℝ} (a0 : 0 ≤ a) (ahigh : a ≤ bg 514)
    (linlow : a - etaMin ≤ lin.val) (wf : w.IsFin) (whalf : 1 / 2 ≤ w.val)
    (qf : (M.div_rn (M.mul_rn lin lin) w).IsFin) :
    0 ≤ (M.div_rn (M.mul_rn lin lin) w).val ∧
      (1 - u) ^ 2 * (a ^ 2 / w.val) - 1 / 10 ^ 150 ≤ (M.div_rn (M.mul_rn lin lin) w).val := by
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have eta := etaMin_nonneg
  have wpos : 0 < w.val := lt_of_lt_of_le (by norm_num) whalf
  have w0' : 0 ≤ w.val := wpos.le
  have sqf : (M.mul_rn lin lin).IsFin := div_rn_isFin_left M qf
  have sqlow : a ^ 2 - bg 515 * etaMin ≤ lin.val ^ 2 := by
    have h1 : a ^ 2 - 2 * a * etaMin ≤ lin.val ^ 2 := by
      rcases le_or_gt etaMin a with h | h
      · have h2 := pow_le_pow_left₀ (sub_nonneg.2 h) linlow 2
        have e : (a - etaMin) ^ 2 = a ^ 2 - 2 * a * etaMin + etaMin ^ 2 := by ring
        linarith only [h2, e, sq_nonneg etaMin]
      · have h2 := mul_le_mul_of_nonneg_left (show a ≤ 2 * etaMin by linarith only [h, eta]) a0
        have e : a * a = a ^ 2 := by ring
        have e' : a * (2 * etaMin) = 2 * a * etaMin := by ring
        linarith only [h2, e, e', sq_nonneg lin.val]
    have h3 : 2 * a * etaMin ≤ bg 515 * etaMin := by
      refine mul_le_mul_of_nonneg_right ?_ eta
      rw [show 515 = 1 + 514 by norm_num, bg_add, bg_one]
      exact mul_le_mul_of_nonneg_left ahigh zero_le_two
    linarith only [h1, h3]
  have vs : (M.mul_rn lin lin).val = M.rn (lin.val * lin.val) := mul_rn_val M sqf
  have l5 := rn_ge M (mul_self_nonneg lin.val)
  rw [← vs, ← pow_two] at l5
  have sq0 : 0 ≤ (M.mul_rn lin lin).val := vs ▸ rn_nonneg M (mul_self_nonneg _)
  have vq : (M.div_rn (M.mul_rn lin lin) w).val = M.rn ((M.mul_rn lin lin).val / w.val) :=
    div_rn_val M sqf wf qf
  have l6 := rn_ge M (div_nonneg sq0 w0')
  rw [← vq] at l6
  have q0' : 0 ≤ (M.div_rn (M.mul_rn lin lin) w).val := vq ▸ rn_nonneg M (div_nonneg sq0 w0')
  refine ⟨q0', ?_⟩
  have h1 : (1 - u) * (a ^ 2 - bg 515 * etaMin) - etaMin / 2 ≤ (M.mul_rn lin lin).val := by
    have := mul_le_mul_of_nonneg_left sqlow c0
    linarith only [this, l5]
  have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 w0') c0
  have err : (1 - u) * (((1 - u) * (bg 515 * etaMin) + etaMin / 2) / w.val) ≤ bg 517 * etaMin := by
    have b0 : 0 ≤ bg 515 * etaMin := mul_nonneg (bg_nonneg _) eta
    have n : 0 ≤ (1 - u) * (bg 515 * etaMin) + etaMin / 2 :=
      add_nonneg (mul_nonneg c0 b0) (div_nonneg eta zero_le_two)
    have d : ((1 - u) * (bg 515 * etaMin) + etaMin / 2) / w.val ≤
        2 * ((1 - u) * (bg 515 * etaMin) + etaMin / 2) := by
      rw [div_le_iff₀ wpos]
      have := mul_le_mul_of_nonneg_left whalf n
      nlinarith only [this]
    refine (mul_le_of_le_one_left (div_nonneg n w0') c1).trans (d.trans ?_)
    have h5 : (1 - u) * (bg 515 * etaMin) ≤ bg 515 * etaMin := mul_le_of_le_one_left b0 c1
    have e : bg 517 * etaMin = 4 * (bg 515 * etaMin) := by
      rw [show 517 = 2 + 515 by norm_num, bg_add, bg_two]; ring
    have h6 : etaMin ≤ bg 515 * etaMin := le_mul_of_one_le_left eta (one_le_bg _)
    linarith only [h5, e, h6, eta]
  have e : (1 - u) * (((1 - u) * (a ^ 2 - bg 515 * etaMin) - etaMin / 2) / w.val) =
      (1 - u) ^ 2 * (a ^ 2 / w.val) -
        (1 - u) * (((1 - u) * (bg 515 * etaMin) + etaMin / 2) / w.val) := by ring
  have h7 : etaMin / 2 ≤ bg 517 * etaMin :=
    le_trans (by linarith only [eta]) (le_mul_of_one_le_left eta (one_le_bg _))
  have p' := pow_eta (e := 518) (by norm_num)
  have e8 : bg 518 * etaMin = 2 * (bg 517 * etaMin) := by
    rw [show 518 = 1 + 517 by norm_num, bg_add, bg_one]; ring
  linarith only [h3, l6, e, err, h7, p', e8]

/-- Lines 674-675 together. -/
lemma base_facts (M : ArithModel) {w0 : ℝ} (hw : w0 = 39 / 50) {N : Fin 10 → Float64Val}
    (hN : ∀ i, (N i).IsFin → 0 ≤ (N i).val ∧ (N i).val ≤ bg 512)
    (fin : (dual_norm_bounds.base M (lit M w0) N).IsFin) :
    (∀ i : Fin 10, i.val < 5 → (N i).IsFin) ∧ 0 ≤ (dual_norm_bounds.base M (lit M w0) N).val ∧
    Real.sqrt ((N 0).val ^ 2 + (w0 * (N 1).val + (N 2).val + (N 3).val + (N 4).val) ^ 2 / w0) - 1 / 10 ^ 60 ≤
      (dual_norm_bounds.base M (lit M w0) N).val := by
  obtain ⟨wf, wlow, whigh, whalf, wone⟩ := w_facts M hw
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have eta := etaMin_nonneg
  have w00 : 0 ≤ w0 := by rw [hw]; norm_num
  have wp0 : 0 < w0 := by rw [hw]; norm_num
  have wpos : 0 < (lit M w0).val := lt_of_lt_of_le (by norm_num) whalf
  dsimp only [dual_norm_bounds.base] at fin ⊢
  generalize lit M w0 = w at *
  obtain ⟨rf, -⟩ := mul_rn_isFin_args M fin
  obtain ⟨sf, -⟩ := sqrt_rn_isFin_args M rf
  obtain ⟨tf, qf⟩ := add_rn_isFin_args M sf
  have sqf := div_rn_isFin_left M qf
  obtain ⟨linf, -⟩ := mul_rn_isFin_args M sqf
  obtain ⟨a2f, n4f⟩ := add_rn_isFin_args M linf
  obtain ⟨a1f, n3f⟩ := add_rn_isFin_args M a2f
  obtain ⟨m1f, n2f⟩ := add_rn_isFin_args M a1f
  obtain ⟨-, n1f⟩ := mul_rn_isFin_args M m1f
  obtain ⟨n0f, -⟩ := mul_rn_isFin_args M tf
  have allf : ∀ i : Fin 10, i.val < 5 → (N i).IsFin := by
    rintro ⟨v, hv⟩ hi
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by
      change v < 5 at hi
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    exacts [n0f, n1f, n2f, n3f, n4f]
  obtain ⟨p0, q0⟩ := hN 0 n0f
  obtain ⟨p1, q1⟩ := hN 1 n1f
  obtain ⟨p2, q2⟩ := hN 2 n2f
  obtain ⟨p3, q3⟩ := hN 3 n3f
  obtain ⟨p4, q4⟩ := hN 4 n4f
  obtain ⟨lin0, linlow⟩ := lin_low M w00 wpos.le wlow p1 p2 p3 p4 linf
  have L0 : 0 ≤ w0 * (N 1).val + (N 2).val + (N 3).val + (N 4).val :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg w00 p1) p2) p3) p4
  have Lhigh : w0 * (N 1).val + (N 2).val + (N 3).val + (N 4).val ≤ bg 514 := by
    have h2 : w0 * (N 1).val ≤ (N 1).val := mul_le_of_le_one_left p1 (by rw [hw]; norm_num)
    have e : bg 514 = 4 * bg 512 := by rw [show 514 = 2 + 512 by norm_num, bg_add, bg_two]
    linarith only [h2, e, q1, q2, q3, q4]
  have ahigh : (1 - u) ^ 5 * (w0 * (N 1).val + (N 2).val + (N 3).val + (N 4).val) ≤ bg 514 :=
    (mul_le_of_le_one_left L0 (pow_le_one₀ c0 c1)).trans Lhigh
  obtain ⟨q0', qlow⟩ := quot_low M (mul_nonneg (pow_nonneg c0 5) L0) ahigh linlow wf whalf qf
  have vt : (M.mul_rn (N 0) (N 0)).val = M.rn ((N 0).val * (N 0).val) := mul_rn_val M tf
  have l7 := rn_ge M (mul_self_nonneg (N 0).val)
  rw [← vt, ← pow_two] at l7
  have t0 : 0 ≤ (M.mul_rn (N 0) (N 0)).val := vt ▸ rn_nonneg M (mul_self_nonneg _)
  exact ⟨allf, base_root M w00 wp0 wpos whigh t0 q0' l7 qlow sf rf fin⟩

/-! ### `grad` -/

/-- Line 678 or 680: `2 N_G`. -/
lemma two_g (M : ArithModel) {n7 : Float64Val} (f : n7.IsFin) (p : 0 ≤ n7.val) (q : n7.val ≤ bg 512) :
    (M.mul_rn float64Two n7).IsFin ∧ 0 ≤ (M.mul_rn float64Two n7).val ∧
      (M.mul_rn float64Two n7).val ≤ bg 513 ∧
      2 * n7.val ≤ (1 + 2 * u) * (M.mul_rn float64Two n7).val + etaMin := by
  have un := u_nonneg
  have uu : u ≤ 1 / 100 := u_le.trans (by norm_num)
  have eta := etaMin_nonneg
  have h513 : (2 : ℝ) * n7.val ≤ (2 : ℝ) ^ (513 : ℤ) := by
    have e : (2 : ℝ) ^ (513 : ℤ) = 2 * bg 512 := by
      rw [show (513 : ℤ) = ((513 : ℕ) : ℤ) by norm_num, bg_zpow, show 513 = 1 + 512 by norm_num, bg_add, bg_one]
    rw [e]; exact mul_le_mul_of_nonneg_left q zero_le_two
  have p2 : 0 ≤ 2 * n7.val := mul_nonneg zero_le_two p
  have le := le_two_pow_of_rn M (by norm_num : (-1074 : ℤ) ≤ 513) p2 h513
  have fin2 : (M.mul_rn float64Two n7).IsFin := by
    rw [mul_rn_finite M isFin_float64Two f, roundRNVal_isFin_iff, val_float64Two,
      abs_of_nonneg (rn_nonneg M p2)]
    exact le.trans (two_zpow_le_omegaMax (by norm_num))
  have v : (M.mul_rn float64Two n7).val = M.rn (2 * n7.val) := by
    rw [mul_rn_val M fin2, val_float64Two]
  refine ⟨fin2, v ▸ rn_nonneg M p2, ?_, ?_⟩
  · rw [v]
    refine le.trans_eq ?_
    rw [show (513 : ℤ) = ((513 : ℕ) : ℤ) by norm_num, bg_zpow]
  have l := rn_ge M p2
  rw [← v] at l
  have g0 : 0 ≤ (M.mul_rn float64Two n7).val := v ▸ rn_nonneg M p2
  have h1 := mul_le_mul_of_nonneg_left l (show (0 : ℝ) ≤ 1 + 2 * u by linarith only [un])
  have h2 : 2 * n7.val ≤ (1 + 2 * u) * ((1 - u) * (2 * n7.val)) := by
    have : 1 ≤ (1 + 2 * u) * (1 - u) := by
      nlinarith only [mul_nonneg un (show (0 : ℝ) ≤ 1 - 2 * u by linarith only [uu])]
    rw [← mul_assoc]; exact le_mul_of_one_le_left p2 this
  have h3 : (1 + 2 * u) * (etaMin / 2) ≤ etaMin := by
    have := mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 2 by linarith only [uu])
      (div_nonneg eta zero_le_two)
    linarith only [this]
  have e : (1 + 2 * u) * ((1 - u) * (2 * n7.val) - etaMin / 2) =
      (1 + 2 * u) * ((1 - u) * (2 * n7.val)) - (1 + 2 * u) * (etaMin / 2) := by ring
  linarith only [h1, h2, h3, e]

/-- Line 681: the quotient `N_G / (m - 1/2)`. -/
lemma quot_up (M : ArithModel) {m : ℝ} (m3 : 3 ≤ m) (m6 : m ≤ 10 ^ 6) {n7 : Float64Val} (p7 : 0 ≤ n7.val)
    (bf : (M.div_rn n7 (lit M (m - 1 / 2))).IsFin) :
    n7.IsFin ∧ 0 ≤ (M.div_rn n7 (lit M (m - 1 / 2))).val ∧
      n7.val / (m - 1 / 2) ≤ (1 + 3 * u) * ((M.div_rn n7 (lit M (m - 1 / 2))).val + etaMin / 2) := by
  have un := u_nonneg
  have uu : u ≤ 1 / 100 := u_le.trans (by norm_num)
  have c0 := one_sub_u_nonneg
  have eta := etaMin_nonneg
  have den : |m - 1 / 2| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith only [m3])]
    refine le_trans (show m - 1 / 2 ≤ (2 : ℝ) ^ (20 : ℤ) by
      have : (10 : ℝ) ^ 6 ≤ 2 ^ (20 : ℤ) := by norm_num
      linarith only [this, m6]) (two_zpow_le_omegaMax (by norm_num))
  obtain ⟨df, dv⟩ := lit_val M den
  have dn : (2 : ℝ) ^ (-1022 : ℤ) ≤ m - 1 / 2 :=
    small_normal (le_trans (by norm_num) (show (1 : ℝ) ≤ m - 1 / 2 by linarith only [m3]))
  have dlow := rn_ge_of_normal M dn
  have dhigh := rn_le_of_normal M dn
  rw [← dv] at dlow dhigh
  have md : 0 < m - 1 / 2 := by linarith only [m3]
  have Dpos : 0 < (lit M (m - 1 / 2)).val := lt_of_lt_of_le (mul_pos one_sub_u_pos md) dlow
  have f7 : n7.IsFin := div_rn_isFin_left M bf
  have vb : (M.div_rn n7 (lit M (m - 1 / 2))).val = M.rn (n7.val / (lit M (m - 1 / 2)).val) :=
    div_rn_val M f7 df bf
  generalize (lit M (m - 1 / 2)).val = D at dlow dhigh Dpos vb
  have b0 : 0 ≤ (M.div_rn n7 (lit M (m - 1 / 2))).val := vb ▸ rn_nonneg M (div_nonneg p7 Dpos.le)
  have lb := rn_ge M (div_nonneg p7 Dpos.le)
  rw [← vb] at lb
  generalize (M.div_rn n7 (lit M (m - 1 / 2))).val = b at b0 lb ⊢
  refine ⟨f7, b0, ?_⟩
  have h2 : (1 - u) * (n7.val / (m - 1 / 2)) ≤ (1 + u) * (b + etaMin / 2) := by
    have e : n7.val / (m - 1 / 2) ≤ (1 + u) * (n7.val / D) := by
      rw [← mul_div_assoc, div_le_div_iff₀ md Dpos]
      have := mul_le_mul_of_nonneg_left dhigh p7
      linarith only [this]
    have h1 := mul_le_mul_of_nonneg_left e c0
    have h3 := mul_le_mul_of_nonneg_left (show (1 - u) * (n7.val / D) ≤ b + etaMin / 2 by linarith only [lb])
      (show (0 : ℝ) ≤ 1 + u by linarith only [un])
    have e' : (1 - u) * ((1 + u) * (n7.val / D)) = (1 + u) * ((1 - u) * (n7.val / D)) := by ring
    linarith only [h1, h3, e']
  have h4 : (1 + u) ≤ (1 + 3 * u) * (1 - u) := by
    nlinarith only [mul_nonneg un (show (0 : ℝ) ≤ 1 - 3 * u by linarith only [uu])]
  have h5 := mul_le_mul_of_nonneg_right h4 (add_nonneg b0 (div_nonneg eta zero_le_two))
  have h6 : (1 - u) * (n7.val / (m - 1 / 2)) ≤ (1 - u) * ((1 + 3 * u) * (b + etaMin / 2)) := by
    have e : (1 + 3 * u) * (1 - u) * (b + etaMin / 2) = (1 - u) * ((1 + 3 * u) * (b + etaMin / 2)) := by ring
    linarith only [h2, h5, e]
  exact le_of_mul_le_mul_left h6 one_sub_u_pos

/-- Line 681: the value of `hypot` is large enough. `a`, `b` are its two arguments. -/
lemma grad_hyp {a b h e8 e9 g7 G S m lam : ℝ} (m3 : 3 ≤ m) (lam0 : 3 * etaMin ≤ lam)
    (b0 : 0 ≤ b) (p89 : 0 ≤ e8 + e9) (h0 : 0 ≤ h)
    (la : (1 - u) * (e8 + e9) ≤ a) (quot : g7 / (m - 1 / 2) ≤ (1 + 3 * u) * (b + etaMin / 2))
    (err : |h - hyp a b| ≤ 2 * u * hyp a b + etaMin)
    (G0 : 0 ≤ G) (S0 : 0 ≤ S) (G1 : G ≤ g7 + lam) (S1 : S ≤ e8 + e9 + 2 * lam) :
    hyp S (G / (m - 1 / 2)) ≤ (1 + 8 * u) * h + 5 * lam := by
  have un := u_nonneg
  have uu : u ≤ 1 / 100 := u_le.trans (by norm_num)
  have c0 := one_sub_u_nonneg
  have eta := etaMin_nonneg
  have lam00 : 0 ≤ lam := le_trans (mul_nonneg (by norm_num) eta) lam0
  have md : 0 < m - 1 / 2 := by linarith only [m3]
  have a0 : 0 ≤ a := le_trans (mul_nonneg c0 p89) la
  have k0 : (0 : ℝ) ≤ 1 + 3 * u := by linarith only [un]
  have sumle : e8 + e9 ≤ (1 + 3 * u) * a := by
    have h1 := mul_le_mul_of_nonneg_left la k0
    have : 1 ≤ (1 + 3 * u) * (1 - u) := by
      nlinarith only [mul_nonneg un (show (0 : ℝ) ≤ 2 - 3 * u by linarith only [uu])]
    have h2 := le_mul_of_one_le_left p89 this
    rw [mul_assoc] at h2
    exact h2.trans h1
  have root : hyp a b ≤ (1 + 3 * u) * h + 2 * etaMin := by
    have h1 := (abs_le.1 err).1
    have r0 := hyp_nonneg a b
    have h2 := mul_le_mul_of_nonneg_left (show (1 - 2 * u) * hyp a b ≤ h + etaMin by linarith only [h1]) k0
    have h3 : 1 ≤ (1 + 3 * u) * (1 - 2 * u) := by
      nlinarith only [mul_nonneg un (show (0 : ℝ) ≤ 1 - 6 * u by linarith only [uu])]
    have h4 := le_mul_of_one_le_left r0 h3
    rw [mul_assoc] at h4
    have h5 : (1 + 3 * u) * etaMin ≤ 2 * etaMin :=
      mul_le_mul_of_nonneg_right (by linarith only [uu]) eta
    have e : (1 + 3 * u) * (h + etaMin) = (1 + 3 * u) * h + (1 + 3 * u) * etaMin := by ring
    linarith only [h2, h4, h5, e]
  have big : hyp S (G / (m - 1 / 2)) ≤ (1 + 3 * u) * hyp a b + (1 + 3 * u) * etaMin + 3 * lam := by
    have gd : G / (m - 1 / 2) ≤ g7 / (m - 1 / 2) + lam := by
      refine (div_le_div_of_nonneg_right G1 md.le).trans ?_
      rw [add_div]
      have := div_le_self lam00 (show (1 : ℝ) ≤ m - 1 / 2 by linarith only [m3])
      linarith only [this]
    have h1 : hyp S (G / (m - 1 / 2)) ≤
        hyp ((1 + 3 * u) * a + 2 * lam) ((1 + 3 * u) * (b + etaMin / 2) + lam) :=
      hyp_mono S0 (div_nonneg G0 md.le) (by linarith only [S1, sumle]) (by linarith only [gd, quot])
    have h2 := hyp_add ((1 + 3 * u) * a) ((1 + 3 * u) * (b + etaMin / 2)) (2 * lam) lam
    have h3 := hyp_le_add (show (0 : ℝ) ≤ 2 * lam by linarith only [lam00]) lam00
    rw [hyp_smul k0] at h2
    have h4 := hyp_add a b 0 (etaMin / 2)
    rw [add_zero] at h4
    have h5 := hyp_le_add (le_refl (0 : ℝ)) (div_nonneg eta zero_le_two)
    have h6 := mul_le_mul_of_nonneg_left
      (show hyp a (b + etaMin / 2) ≤ hyp a b + etaMin by linarith only [h4, h5, eta]) k0
    have e : (1 + 3 * u) * (hyp a b + etaMin) = (1 + 3 * u) * hyp a b + (1 + 3 * u) * etaMin := by ring
    linarith only [h1, h2, h3, h6, e]
  have h1 := mul_le_mul_of_nonneg_left root k0
  have h2 : (1 + 3 * u) * ((1 + 3 * u) * h) ≤ (1 + 8 * u) * h := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h0
    nlinarith only [mul_nonneg un (show (0 : ℝ) ≤ 2 - 9 * u by linarith only [uu])]
  have h3 : (1 + 3 * u) * (2 * etaMin) + (1 + 3 * u) * etaMin ≤ 2 * lam := by
    have : (1 + 3 * u) * etaMin ≤ 2 * etaMin := mul_le_mul_of_nonneg_right (by linarith only [uu]) eta
    have e : (1 + 3 * u) * (2 * etaMin) = 2 * ((1 + 3 * u) * etaMin) := by ring
    linarith only [this, e, lam0]
  have e : (1 + 3 * u) * ((1 + 3 * u) * h + 2 * etaMin) =
      (1 + 3 * u) * ((1 + 3 * u) * h) + (1 + 3 * u) * (2 * etaMin) := by ring
  linarith only [big, h1, h2, h3, e]

/-- The number `grad` of one adjoint: it is large enough for `g`, and at most `2^513`. -/
lemma grad_facts (M : ArithModel) {m lam : ℝ} (m3 : 3 ≤ m) (m6 : m ≤ 10 ^ 6) (lam0 : 3 * etaMin ≤ lam)
    {N : Fin 10 → Float64Val} (hN : ∀ i, (N i).IsFin → 0 ≤ (N i).val ∧ (N i).val ≤ bg 512)
    (sharp : Prop) [Decidable sharp] {grad : Float64Val}
    (call : grad ∈ (if sharp then
        math_hypot (M.add_rn (N 8) (N 9)) (M.div_rn (N 7) (lit M (m - 1 / 2))) >>= fun h =>
          pure (if Float64Val.lt h (M.mul_rn float64Two (N 7)) then h else M.mul_rn float64Two (N 7))
      else pure (M.mul_rn float64Two (N 7)) : Prog Float64Val))
    (fin : grad.IsFin) :
    (N 7).IsFin ∧ 0 ≤ grad.val ∧ grad.val ≤ bg 513 ∧
    ∀ G S : ℝ, 0 ≤ G → 0 ≤ S → ((N 7).IsFin → G ≤ (N 7).val + lam) →
      ((N 8).IsFin → (N 9).IsFin → S ≤ (N 8).val + (N 9).val + 2 * lam) →
      gExact sharp G S m ≤ (1 + 8 * u) * grad.val + 5 * lam := by
  have un := u_nonneg
  have eta := etaMin_nonneg
  have lam00 : 0 ≤ lam := le_trans (mul_nonneg (by norm_num) eta) lam0
  have viaG : (N 7).IsFin → ∀ G : ℝ, ((N 7).IsFin → G ≤ (N 7).val + lam) →
      2 * G ≤ (1 + 8 * u) * (M.mul_rn float64Two (N 7)).val + 5 * lam := by
    intro f G hG
    obtain ⟨p, q⟩ := hN 7 f
    obtain ⟨-, g0, -, h⟩ := two_g M f p q
    have h1 := hG f
    have h2 := mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 1 + 8 * u by linarith only [un]) g0
    linarith only [h, h1, h2, lam0, lam00, eta]
  have plain : (M.mul_rn float64Two (N 7)).IsFin →
      (N 7).IsFin ∧ 0 ≤ (M.mul_rn float64Two (N 7)).val ∧ (M.mul_rn float64Two (N 7)).val ≤ bg 513 := by
    intro f
    obtain ⟨-, f7⟩ := mul_rn_isFin_args M f
    obtain ⟨p, q⟩ := hN 7 f7
    obtain ⟨-, g0, g1, -⟩ := two_g M f7 p q
    exact ⟨f7, g0, g1⟩
  by_cases hs : sharp
  swap
  · rw [if_neg hs] at call
    obtain rfl := Prog.mem_pure.1 call
    obtain ⟨f7, g0, g1⟩ := plain fin
    refine ⟨f7, g0, g1, fun G S _ _ hG _ => ?_⟩
    unfold gExact
    rw [if_neg hs]
    exact viaG f7 G hG
  rw [if_pos hs] at call
  obtain ⟨h, hh, call⟩ := Prog.mem_bind.1 call
  obtain rfl := Prog.mem_pure.1 call
  by_cases lt : Float64Val.lt h (M.mul_rn float64Two (N 7))
  swap
  · rw [if_neg lt] at fin ⊢
    obtain ⟨f7, g0, g1⟩ := plain fin
    refine ⟨f7, g0, g1, fun G S _ _ hG _ => ?_⟩
    unfold gExact
    rw [if_pos hs]
    exact (min_le_left _ _).trans (viaG f7 G hG)
  rw [if_pos lt] at fin ⊢
  obtain ⟨af, bf, err⟩ := hh.2 fin
  obtain ⟨f8, f9⟩ := add_rn_isFin_args M af
  obtain ⟨p8, -⟩ := hN 8 f8
  obtain ⟨p9, -⟩ := hN 9 f9
  have f7 : (N 7).IsFin := div_rn_isFin_left M bf
  obtain ⟨p7, q7⟩ := hN 7 f7
  obtain ⟨-, b0, quot⟩ := quot_up M m3 m6 p7 bf
  obtain ⟨g0f, -, g1, -⟩ := two_g M f7 p7 q7
  have h0 : 0 ≤ h.val := hh.1.2 fin
  have hle : h.val ≤ bg 513 := by
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin fin
    obtain ⟨y, hy, e⟩ := exists_finite_of_isFin g0f
    rw [e] at lt g1
    exact (le_of_lt (show x < y from lt)).trans g1
  refine ⟨f7, h0, hle, fun G S G0 S0 hG hS => ?_⟩
  have la := one_sub_mul_le_add_rn M af (add_nonneg p8 p9)
  have key := grad_hyp m3 lam0 b0 (add_nonneg p8 p9) h0 la quot err G0 S0 (hG f7) (hS f8 f9)
  unfold gExact
  rw [if_pos hs]
  exact (min_le_right _ _).trans key

/-! ### `N` is never "not a number" -/

/-- `+inf`, or a finite number `>= 0`. -/
def Good (x : Float64Val) : Prop := x = .posInf ∨ (x.IsFin ∧ 0 ≤ x.val)

lemma Good.nonNegOrInf {x : Float64Val} (h : Good x) : NonNegOrInf x ∧ x ≠ .nan := by
  rcases h with rfl | ⟨f, x0⟩
  · exact ⟨⟨by simp, fun h => h.elim⟩, by simp⟩
  · refine ⟨nonNegOrInf_of_fin f x0, ?_⟩
    rintro rfl
    exact f.elim

lemma good_round (M : ArithModel) {v : ℝ} (v0 : 0 ≤ v) : Good (roundRNVal M.rn M.rn_mem v) := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact Or.inr ⟨trivial, rn_nonneg M v0⟩
  · exact Or.inl rfl
  · have h0 : v = 0 := le_antisymm (le_of_not_gt h2) v0
    rw [h0, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

lemma good_add (M : ArithModel) {a b : Float64Val} (ha : Good a) (bf : b.IsFin) (b0 : 0 ≤ b.val) :
    Good (M.add_rn a b) := by
  rcases ha with rfl | ⟨af, a0⟩
  · obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin bf
    rw [M.add_rn_eq]
    exact Or.inl rfl
  · rw [add_rn_finite M af bf]
    exact good_round M (add_nonneg a0 b0)

lemma good_mul (M : ArithModel) {a c : Float64Val} (ha : Good a) (cf : c.IsFin) (c0 : 0 < c.val) :
    Good (M.mul_rn c a) := by
  rcases ha with rfl | ⟨af, a0⟩
  · obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin cf
    have y0 : 0 < y := c0
    refine Or.inl ?_
    rw [M.mul_rn_eq]
    simp [ieeeMul, y0.ne', y0]
  · rw [mul_rn_finite M cf af]
    exact good_round M (mul_nonneg c0.le a0)

lemma good_mul_left (M : ArithModel) {a c : Float64Val} (ha : Good a) (cf : c.IsFin) (c0 : 0 < c.val) :
    Good (M.mul_rn a c) := by
  rcases ha with rfl | ⟨af, a0⟩
  · obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin cf
    have y0 : 0 < y := c0
    refine Or.inl ?_
    rw [M.mul_rn_eq]
    simp [ieeeMul, y0.ne', y0]
  · rw [mul_rn_finite M af cf]
    exact good_round M (mul_nonneg a0 c0.le)

lemma good_sqrt (M : ArithModel) {a : Float64Val} (ha : Good a) : Good (M.sqrt_rn a) := by
  rcases ha with rfl | ⟨af, a0⟩
  · rw [M.sqrt_rn_eq]
    exact Or.inl rfl
  · rw [sqrt_rn_finite M af a0]
    exact good_round M (Real.sqrt_nonneg _)

lemma good_total (M : ArithModel) {k : ℕ} {parts : List (Fin k → Fin 10 → Float64Val)} {j : Fin k} {col : Fin 10}
    (h : ∀ P ∈ parts, ∀ j col, (P j col).IsFin ∧ 0 ≤ (P j col).val) :
    Good (dual_norm_bounds.total M parts j col) := by
  unfold dual_norm_bounds.total
  have gen : ∀ (l : List (Fin k → Fin 10 → Float64Val)), (∀ P ∈ l, (P j col).IsFin ∧ 0 ≤ (P j col).val) →
      ∀ t, Good t → Good (l.foldl (fun t P => M.add_rn t (P j col)) t) := by
    intro l
    induction l with
    | nil => exact fun _ t ht => ht
    | cons P l ih =>
      intro hl t ht
      rw [List.foldl_cons]
      refine ih (fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ)) _ ?_
      exact good_add M ht (hl P List.mem_cons_self).1 (hl P List.mem_cons_self).2
  exact gen parts (fun P hP => h P hP j col) _ (Or.inr ⟨isFin_float64Zero, val_float64Zero.ge⟩)

/-- A normal number in `[1/10^200, 32]` is held as a finite positive number. -/
lemma lit_pos (M : ArithModel) {x : ℝ} (lo : (1 : ℝ) / 10 ^ 200 ≤ x) (hi : x ≤ (2 : ℝ) ^ (5 : ℤ)) :
    (lit M x).IsFin ∧ 0 < (lit M x).val ∧ (lit M x).val ≤ (2 : ℝ) ^ (5 : ℤ) := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) lo
  have fit : |x| ≤ omegaMax := by
    rw [abs_of_nonneg x0.le]; exact hi.trans (two_zpow_le_omegaMax (by norm_num))
  obtain ⟨f, v⟩ := lit_val M fit
  refine ⟨f, ?_, ?_⟩
  · rw [v]
    exact lt_of_lt_of_le (mul_pos one_sub_u_pos x0) (rn_ge_of_normal M (small_normal lo))
  · rw [v]; exact le_two_pow_of_rn M (by norm_num) x0.le hi

/-- A product of two held positive numbers that are not tiny and at most `32`. -/
lemma mul_pos_fin (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin) (lo : (1 : ℝ) / 10 ^ 200 ≤ a.val * b.val)
    (hi : a.val * b.val ≤ (2 : ℝ) ^ (10 : ℤ)) : (M.mul_rn a b).IsFin ∧ 0 < (M.mul_rn a b).val ∧
      (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  have x0 : 0 < a.val * b.val := lt_of_lt_of_le (by positivity) lo
  have f : (M.mul_rn a b).IsFin := by
    rw [mul_rn_finite M af bf, roundRNVal_isFin_iff, abs_of_nonneg (rn_nonneg M x0.le)]
    exact (le_two_pow_of_rn M (by norm_num) x0.le hi).trans (two_zpow_le_omegaMax (by norm_num))
  have v := mul_rn_val M f
  refine ⟨f, ?_, v⟩
  rw [v]
  exact lt_of_lt_of_le (mul_pos one_sub_u_pos x0) (rn_ge_of_normal M (small_normal lo))

/-- Line 671 for a sum that is `+inf` or finite and `>= 0`. -/
lemma good_norm (M : ArithModel) {S : Float64Val} (hS : Good S) : Good (dual_norm_bounds.norm M S) := by
  have uu : u ≤ 1 / 100 := u_le.trans (by norm_num)
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_le_four
  obtain ⟨f4, p4, -⟩ := lit_pos M (x := 4) (by norm_num) (by norm_num)
  have v4 : (lit M 4).val = 4 := by
    have h := (int_exact M 4 (by norm_num)).2
    push_cast at h
    exact h
  obtain ⟨fp, -, pp⟩ := lit_pos M (x := Real.pi) (le_trans (by norm_num) pi3.le) (le_trans pi4 (by norm_num))
  have piv : 2 ≤ (lit M Real.pi).val := by
    have fit : |Real.pi| ≤ omegaMax := by
      rw [abs_of_nonneg Real.pi_pos.le]
      exact (le_trans pi4 (show (4 : ℝ) ≤ (2 : ℝ) ^ (5 : ℤ) by norm_num)).trans (two_zpow_le_omegaMax (by norm_num))
    rw [(lit_val M fit).2]
    have h := rn_ge_of_normal M (small_normal (x := Real.pi) (le_trans (by norm_num) pi3.le))
    refine le_trans ?_ h
    have := mul_le_mul (show (99 : ℝ) / 100 ≤ 1 - u by linarith only [uu]) pi3.le (by norm_num)
      one_sub_u_nonneg
    linarith only [this]
  have prod : (1 : ℝ) / 10 ^ 200 ≤ (lit M 4).val * (lit M Real.pi).val ∧
      (lit M 4).val * (lit M Real.pi).val ≤ (2 : ℝ) ^ (10 : ℤ) := by
    rw [v4]
    have e : (2 : ℝ) ^ (5 : ℤ) = 32 := by norm_num
    have e' : (2 : ℝ) ^ (10 : ℤ) = 1024 := by norm_num
    have t : (1 : ℝ) / 10 ^ 200 ≤ 1 := by norm_num
    constructor
    · linarith only [piv, t]
    · linarith only [pp, e, e']
  obtain ⟨fpf, fpp, -⟩ := mul_pos_fin M f4 fp prod.1 prod.2
  have cc : (M.add_rn (lit M 1) (lit M (1 / 10 ^ 6))).IsFin ∧ 0 < (M.add_rn (lit M 1) (lit M (1 / 10 ^ 6))).val := by
    have one : lit M 1 = float64One := roundRNVal_eq_self M isFloat64_one
    obtain ⟨ef, ep, -⟩ := lit_pos M (x := 1 / 10 ^ 6) (by norm_num) (by norm_num)
    have eh : (lit M (1 / 10 ^ 6)).val ≤ 1 := by
      have fit : |(1 : ℝ) / 10 ^ 6| ≤ omegaMax := by
        rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax
      rw [(lit_val M fit).2]
      exact rn_le_of_le M isFloat64Unbounded_one (by norm_num)
    rw [one]
    have x0 : 0 < float64One.val + (lit M (1 / 10 ^ 6)).val := by rw [val_float64One]; linarith only [ep]
    have hi : float64One.val + (lit M (1 / 10 ^ 6)).val ≤ (2 : ℝ) ^ (5 : ℤ) := by
      have e : (2 : ℝ) ^ (5 : ℤ) = 32 := by norm_num
      rw [val_float64One]; linarith only [eh, e]
    have f : (M.add_rn float64One (lit M (1 / 10 ^ 6))).IsFin := by
      rw [add_rn_finite M isFin_float64One ef, roundRNVal_isFin_iff, abs_of_nonneg (rn_nonneg M x0.le)]
      exact (le_two_pow_of_rn M (by norm_num) x0.le hi).trans (two_zpow_le_omegaMax (by norm_num))
    refine ⟨f, ?_⟩
    rw [add_rn_val M f]
    have n : (1 : ℝ) / 10 ^ 200 ≤ float64One.val + (lit M (1 / 10 ^ 6)).val := by
      have t : (1 : ℝ) / 10 ^ 200 ≤ 1 := by norm_num
      rw [val_float64One]; linarith only [ep, t]
    exact lt_of_lt_of_le (mul_pos one_sub_u_pos x0) (rn_ge_of_normal M (small_normal n))
  unfold dual_norm_bounds.norm
  exact good_sqrt M (good_mul_left M (good_mul M hS fpf fpp) cc.1 cc.2)

end adjoint.adjoint_defect.dnb
