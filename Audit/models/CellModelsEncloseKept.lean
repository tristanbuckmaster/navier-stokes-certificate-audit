import Audit.models.CellModelsEncloseNode

/-!
# `enclose`, lines 695-716: a kept label
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

/-- The phase: the rounded angle and `exp(i angle)` on the card. -/
lemma kept_phase (M : ArithModel) {w phi : Float64Val} {φ : ℝ} {e : ComplexF} (wf : w.IsFin) (wb : |w.val| ≤ 200)
    (pf : phi.IsFin) (pb : |phi.val| ≤ 400) (pphi : |phi.val - φ| ≤ 4000 * u)
    (he : e ∈ card_expi (M.mul_rn w phi)) :
    ComplexF.IsFin e ∧ ‖e.val - Complex.exp (((w.val * φ : ℝ) : ℂ) * Complex.I)‖ ≤ 880017 * u ∧
      ‖e.val‖ ≤ 1 + 16 * u := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  -- the phase
  have wp : |w.val * phi.val| ≤ 80000 := by
    rw [abs_mul]
    have := mul_le_mul wb pb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 200)
    linarith
  have big : (80000 : ℝ) ≤ 2 ^ (1000 : ℤ) :=
    le_trans (show (80000 : ℝ) ≤ 2 ^ (17 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have th := holds.fields.mul_ok M wf pf (wp.trans big)
  set θ := (M.mul_rn w phi).val with hθ
  have ex := he th.1
  have em := etaMin_small
  have emu : etaMin ≤ u := by
    have : (1 : ℝ) / 10 ^ 320 ≤ u :=
      (ten_inv (show 100 ≤ 320 by norm_num)).trans (by unfold u; norm_num)
    linarith
  have th_err : |θ - w.val * φ| ≤ 880001 * u := by
    have h1 := th.2
    have h2 : u * |w.val * phi.val| ≤ u * 80000 := mul_le_mul_of_nonneg_left wp hu
    have h3 : |w.val * phi.val - w.val * φ| ≤ 800000 * u := by
      rw [← mul_sub, abs_mul]
      have := mul_le_mul wb pphi (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 200)
      linarith
    have h4 := abs_sub_le θ (w.val * phi.val) (w.val * φ)
    linarith
  set E := Complex.exp (((w.val * φ : ℝ) : ℂ) * Complex.I) with hE
  have nE : ‖E‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have dE : ‖e.val - E‖ ≤ 880017 * u := by
    have h1 : ‖Complex.exp ((θ : ℂ) * Complex.I) - E‖ ≤ 880001 * u := by
      have h2 : Complex.exp ((θ : ℂ) * Complex.I) - E
          = E * (Complex.exp (Complex.I * ((θ - w.val * φ : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, hE, ← Complex.exp_add]
        congr 2
        push_cast; ring
      rw [h2, norm_mul, nE, one_mul]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rwa [Real.norm_eq_abs]
    have h3 := norm_sub_le_norm_sub_add_norm_sub e.val (Complex.exp ((θ : ℂ) * Complex.I)) E
    have h4 := ex.2
    rw [← hθ] at h4
    linarith
  have ne : ‖e.val‖ ≤ 1 + 16 * u := by
    have h1 := ex.2
    have h2 := norm_le_norm_add_norm_sub' e.val (Complex.exp ((θ : ℂ) * Complex.I))
    rw [← hθ] at h1
    rw [Complex.norm_exp_ofReal_mul_I] at h2
    linarith
  exact ⟨ex.1, dE, ne⟩

/-- The rounded sum of two complex numbers. -/
lemma kept_sum (M : ArithModel) (a b : ComplexF)
    (h : ComplexF.IsFin (M.add_rn a.1 b.1, M.add_rn a.2 b.2)) :
    ‖ComplexF.val (M.add_rn a.1 b.1, M.add_rn a.2 b.2) - (a.val + b.val)‖ ≤ u * ‖a.val + b.val‖ ∧
      ‖a.val + b.val‖ ≤ (1 + 2 * u) * ‖ComplexF.val (M.add_rn a.1 b.1, M.add_rn a.2 b.2)‖ := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  set d := ComplexF.val (M.add_rn a.1 b.1, M.add_rn a.2 b.2) with hd
  set z := a.val + b.val with hz
  have se : ‖d - z‖ ≤ u * ‖z‖ := by
    have f1 := h.1
    have f2 := h.2
    have h1 := add_rn_isFin_args M f1
    have h2 := add_rn_isFin_args M f2
    have r1 := rn_add_err M (isFloat64Unbounded_val h1.1) (isFloat64Unbounded_val h1.2)
    have r2 := rn_add_err M (isFloat64Unbounded_val h2.1) (isFloat64Unbounded_val h2.2)
    rw [← add_rn_val M f1] at r1
    rw [← add_rn_val M f2] at r2
    have k : ‖d - z‖ ^ 2 ≤ (u * ‖z‖) ^ 2 := by
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      have s1 := pow_le_pow_left₀ (abs_nonneg _) r1 2
      have s2 := pow_le_pow_left₀ (abs_nonneg _) r2 2
      rw [sq_abs, mul_pow, sq_abs] at s1 s2
      have e1 : (d - z).re = (M.add_rn a.1 b.1).val - (a.1.val + b.1.val) := rfl
      have e2 : (d - z).im = (M.add_rn a.2 b.2).val - (a.2.val + b.2.val) := rfl
      have e3 : z.re = a.1.val + b.1.val := rfl
      have e4 : z.im = a.2.val + b.2.val := rfl
      rw [e1, e2, e3, e4]
      rw [show u ^ 2 * ((a.1.val + b.1.val) * (a.1.val + b.1.val) + (a.2.val + b.2.val) * (a.2.val + b.2.val))
          = u ^ 2 * (a.1.val + b.1.val) ^ 2 + u ^ 2 * (a.2.val + b.2.val) ^ 2 by ring,
        ← sq, ← sq]
      exact add_le_add s1 s2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hu (norm_nonneg _))).1 k
  refine ⟨se, ?_⟩
  have h2 := norm_le_norm_add_norm_sub d z
  have h3 : (1 - u) * ‖z‖ ≤ ‖d‖ := by
    rw [show (1 - u) * ‖z‖ = ‖z‖ - u * ‖z‖ by ring]
    linarith
  have one : 1 ≤ (1 + 2 * u) * (1 - u) := by
    have : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hu
    rw [show (1 + 2 * u) * (1 - u) = 1 + u - 2 * (u * u) by ring]; linarith
  refine (le_mul_of_one_le_left (norm_nonneg _) one).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (by linarith)

/-- The deviation at a node, before the roundings of the bound. -/
lemma kept_main (M : ArithModel) {n : ℕ} (hn : n ≤ 9) (X V prod : Fin n → ComplexF) (e : ComplexF)
    (A P : Fin n → ℂ) (E : ℂ) (B md mk r m : ℝ) (nE : ‖E‖ = 1) (dE : ‖e.val - E‖ ≤ 880017 * u)
    (ne : ‖e.val‖ ≤ 1 + 16 * u) (ef : ComplexF.IsFin e) (hprod : ∀ c, prod c ∈ card_cmul (X c) e)
    (xf : ∀ c, (X c).IsFin) (pfin : ∀ c, (prod c).IsFin)
    (df : ∀ c, ComplexF.IsFin (M.add_rn (V c).1 (prod c).1, M.add_rn (V c).2 (prod c).2))
    (md0 : 0 ≤ md) (mk0 : 0 ≤ mk) (B0 : 0 ≤ B)
    (xl : l2 (fun c => (X c).val) ≤ (1 + 14 * u) * md + 1 / 10 ^ 158)
    (dl : l2 (fun c => ComplexF.val (M.add_rn (V c).1 (prod c).1, M.add_rn (V c).2 (prod c).2))
      ≤ (1 + 14 * u) * mk + 1 / 10 ^ 158)
    (nr : l2 (fun c => (X c).val - A c) ≤ 2 * B + u * l2 (fun c => (X c).val) + 1 / 10 ^ 320)
    (md2 : l2 (fun c => (V c).val + P c) ≤ 2 * r - m + 1 / 10 ^ 140) :
    l2 (fun c => A c * E - P c)
      ≤ 2 * B + 98 / 10 ^ 12 * md + (1 + 16 * u) * mk + 2 * r - m + 1 / 10 ^ 140 + 1 / 10 ^ 154 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  set x := fun c => (X c).val with hx
  set v := fun c => (V c).val with hv
  set pr := fun c => (prod c).val with hpr
  set d := fun c => ComplexF.val (M.add_rn (V c).1 (prod c).1, M.add_rn (V c).2 (prod c).2) with hd
  -- the product on the card
  have pe : ∀ c, ‖x c * e.val - pr c‖ ≤ 16 * u * (1 + 16 * u) * ‖x c‖ + (2 : ℝ) ^ (-1000 : ℤ) := by
    intro c
    have h1 := hprod c (xf c) ef (pfin c)
    rw [norm_sub_rev]
    refine h1.trans ?_
    have h2 : ‖(X c).val * e.val‖ ≤ (1 + 16 * u) * ‖x c‖ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ne (norm_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 16 * u by linarith)
    rw [← mul_assoc] at h3
    linarith
  -- the sum `V + prod`
  have se : ∀ c, ‖d c - (v c + pr c)‖ ≤ u * ‖v c + pr c‖ := fun c => (kept_sum M (V c) (prod c) (df c)).1
  have vp : ∀ c, ‖v c + pr c‖ ≤ (1 + 2 * u) * ‖d c‖ := fun c => (kept_sum M (V c) (prod c) (df c)).2
  set Ld := l2 d with hLd
  set Lx := l2 x with hLx
  have Ld0 : 0 ≤ Ld := l2_nonneg _
  have Lx0 : 0 ≤ Lx := l2_nonneg _
  have Lvp : l2 (fun c => v c + pr c) ≤ (1 + 2 * u) * Ld := by
    rw [hLd, ← l2_const_mul (by linarith)]
    refine l2_mono fun c => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact vp c
  -- the split
  have split : (fun c => A c * E - P c) = fun c =>
      ((((A c - x c) * E + x c * (E - e.val)) + (x c * e.val - pr c)) + (((v c + pr c) - d c) - (v c + P c)))
        + d c := by
    funext c; ring
  have n1 : l2 (fun c => (A c - x c) * E) = l2 (fun c => x c - A c) := by
    unfold l2; congr 1
    exact Finset.sum_congr rfl fun c _ => by rw [norm_mul, nE, mul_one, norm_sub_rev]
  have n2 : l2 (fun c => x c * (E - e.val)) ≤ 880017 * u * Lx := by
    rw [hLx, ← l2_const_mul (by linarith)]
    refine l2_mono fun c => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      mul_comm (880017 * u), norm_sub_rev]
    exact mul_le_mul_of_nonneg_left dE (norm_nonneg _)
  have n3 : l2 (fun c => x c * e.val - pr c) ≤ 16 * u * (1 + 16 * u) * Lx + 3 * (2 : ℝ) ^ (-1000 : ℤ) := by
    have k0 : (0 : ℝ) ≤ 16 * u * (1 + 16 * u) := mul_nonneg (by linarith) (by linarith)
    have h1 : l2 (fun c => x c * e.val - pr c) ≤ l2 (fun c => ((16 * u * (1 + 16 * u) : ℝ) : ℂ) * ((‖x c‖ : ℝ) : ℂ)
        + (((2 : ℝ) ^ (-1000 : ℤ) : ℝ) : ℂ)) := by
      refine l2_mono fun c => ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (mul_nonneg k0 (norm_nonneg _)) (by positivity))]
      exact pe c
    have h2 := l2_add_le (fun c => ((16 * u * (1 + 16 * u) : ℝ) : ℂ) * ((‖x c‖ : ℝ) : ℂ))
      (fun _ : Fin n => (((2 : ℝ) ^ (-1000 : ℤ) : ℝ) : ℂ))
    have h3 := l2_small hn (show (0 : ℝ) ≤ 2 ^ (-1000 : ℤ) by positivity)
      (fun _ : Fin n => (((2 : ℝ) ^ (-1000 : ℤ) : ℝ) : ℂ)) (fun _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    have h4 : l2 (fun c => ((‖x c‖ : ℝ) : ℂ)) = Lx := by
      rw [l2_ofReal (fun c => ‖x c‖), hLx]; rfl
    rw [l2_const_mul k0, h4] at h2
    linarith
  have n4 : l2 (fun c => (v c + pr c) - d c) ≤ u * ((1 + 2 * u) * Ld) := by
    have h1 : l2 (fun c => (v c + pr c) - d c) ≤ u * l2 (fun c => v c + pr c) := by
      rw [← l2_const_mul hu]
      refine l2_mono fun c => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu, norm_sub_rev]
      exact se c
    exact h1.trans (mul_le_mul_of_nonneg_left Lvp hu)
  have n5 : l2 (fun c => ((v c + pr c) - d c) - (v c + P c))
      ≤ u * ((1 + 2 * u) * Ld) + (2 * r - m + 1 / 10 ^ 140) := by
    have h1 := l2_add_le (fun c => (v c + pr c) - d c) (fun c => -(v c + P c))
    have h2 : l2 (fun c => -(v c + P c)) = l2 (fun c => v c + P c) := by
      unfold l2; congr 1
      exact Finset.sum_congr rfl fun c _ => by rw [norm_neg]
    simp only [← sub_eq_add_neg] at h1
    linarith
  have tri : l2 (fun c => A c * E - P c)
      ≤ l2 (fun c => x c - A c) + 880017 * u * Lx + (16 * u * (1 + 16 * u) * Lx + 3 * (2 : ℝ) ^ (-1000 : ℤ))
        + (u * ((1 + 2 * u) * Ld) + (2 * r - m + 1 / 10 ^ 140)) + Ld := by
    rw [split]
    have h1 := l2_add_le (fun c => (((A c - x c) * E + x c * (E - e.val)) + (x c * e.val - pr c))
      + (((v c + pr c) - d c) - (v c + P c))) d
    have h2 := l2_add_le (fun c => ((A c - x c) * E + x c * (E - e.val)) + (x c * e.val - pr c))
      (fun c => ((v c + pr c) - d c) - (v c + P c))
    have h3 := l2_add_le (fun c => (A c - x c) * E + x c * (E - e.val)) (fun c => x c * e.val - pr c)
    have h4 := l2_add_le (fun c => (A c - x c) * E) (fun c => x c * (E - e.val))
    linarith
  -- the terms with `Lx` and with `Ld`
  have gx : (u + 880017 * u + 16 * u * (1 + 16 * u)) * Lx ≤ 98 / 10 ^ 12 * md + 1 / 10 ^ 158 := by
    have k1 : u + 880017 * u + 16 * u * (1 + 16 * u) ≤ 978 / 10 ^ 13 := by unfold u; norm_num
    have k2 := mul_le_mul k1 xl Lx0 (by norm_num : (0 : ℝ) ≤ 978 / 10 ^ 13)
    have k3 : (978 : ℝ) / 10 ^ 13 * (1 + 14 * u) ≤ 98 / 10 ^ 12 := by unfold u; norm_num
    have k4 := mul_le_mul_of_nonneg_right k3 md0
    have k5 : (978 : ℝ) / 10 ^ 13 * (1 / 10 ^ 158) ≤ 1 / 10 ^ 158 := by
      have := mul_le_mul_of_nonneg_right (show (978 : ℝ) / 10 ^ 13 ≤ 1 by norm_num)
        (show (0 : ℝ) ≤ 1 / 10 ^ 158 by norm_num)
      linarith
    have e0 : (978 : ℝ) / 10 ^ 13 * ((1 + 14 * u) * md + 1 / 10 ^ 158)
        = 978 / 10 ^ 13 * (1 + 14 * u) * md + 978 / 10 ^ 13 * (1 / 10 ^ 158) := by ring
    linarith
  have gd : u * ((1 + 2 * u) * Ld) + Ld ≤ (1 + 16 * u) * mk + 2 * (1 / 10 ^ 158) := by
    have k1 : u * ((1 + 2 * u) * Ld) + Ld = (1 + u * (1 + 2 * u)) * Ld := by ring
    have k2 : 0 ≤ 1 + u * (1 + 2 * u) := by
      have := mul_nonneg hu (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
      linarith
    have uu : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
    have uuu : u * (u * u) ≤ u * u := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (mul_nonneg hu hu)
      rwa [one_mul] at this
    have k3 : (1 + u * (1 + 2 * u)) * (1 + 14 * u) ≤ 1 + 16 * u := by
      have e0 : (1 + u * (1 + 2 * u)) * (1 + 14 * u) = 1 + 15 * u + 16 * (u * u) + 28 * (u * (u * u)) := by ring
      linarith [mul_nonneg hu hu]
    have k4 := mul_le_mul_of_nonneg_left dl k2
    have k5 := mul_le_mul_of_nonneg_right k3 mk0
    have k6 : (1 + u * (1 + 2 * u)) * (1 / 10 ^ 158) ≤ 2 * (1 / 10 ^ 158) := by
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      have e0 : u * (1 + 2 * u) = u + 2 * (u * u) := by ring
      linarith
    have e0 : (1 + u * (1 + 2 * u)) * ((1 + 14 * u) * mk + 1 / 10 ^ 158)
        = (1 + u * (1 + 2 * u)) * (1 + 14 * u) * mk + (1 + u * (1 + 2 * u)) * (1 / 10 ^ 158) := by ring
    linarith
  have main : l2 (fun c => A c * E - P c)
      ≤ 2 * B + 98 / 10 ^ 12 * md + (1 + 16 * u) * mk + 2 * r - m + 1 / 10 ^ 140 + 1 / 10 ^ 154 := by
    have t2 : 3 * (2 : ℝ) ^ (-1000 : ℤ) ≤ 3 * (1 / 10 ^ 300) := by
      have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 ^ 300 :=
        (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -999)).trans two_pow_999
      linarith
    have small : (1 : ℝ) / 10 ^ 320 + 3 * (1 / 10 ^ 300) + 1 / 10 ^ 158 + 2 * (1 / 10 ^ 158) ≤ 1 / 10 ^ 154 := by
      have k1 := ten_inv (show 162 ≤ 320 by norm_num)
      have k2 := ten_inv (show 162 ≤ 300 by norm_num)
      have k : (1 : ℝ) / 10 ^ 162 + 3 * (1 / 10 ^ 162) + 1 / 10 ^ 158 + 2 * (1 / 10 ^ 158) ≤ 1 / 10 ^ 154 := by
        norm_num
      linarith
    have e0 : (u + 880017 * u + 16 * u * (1 + 16 * u)) * Lx
        = u * Lx + 880017 * u * Lx + 16 * u * (1 + 16 * u) * Lx := by ring
    linarith
  exact main

/-- The roundings of the bound with the phase (lines 710-716). -/
lemma kept_right {L B mdv mkv rv m sz sz1 errv err1v err2v rfv F ms cv sq Rv : ℝ}
    (bd0 : 0 ≤ sq) (be : sq * (1 + 8000 * u) ≤ errv + eta) (bl : B ≤ (1 + 7 * u) * sq + 1 / 10 ^ 160)
    (md0 : 0 ≤ mdv) (mds : mdv ≤ sz) (mk0 : 0 ≤ mkv) (mks : mkv ≤ sz1) (s0 : 0 ≤ sz) (er0 : 0 ≤ errv)
    (e10 : 0 ≤ err1v) (r0 : 0 ≤ rv) (F0 : 0 ≤ F) (ct1 : (1 - u) * (1 / 10 ^ 10) ≤ cv)
    (mm : (1 - u) * (cv * sz) - eta ≤ ms) (a1 : (1 - u) * (errv + ms) ≤ err1v)
    (a2 : (1 - u) * (err1v + rfv) ≤ err2v) (a3 : (1 - u) * (rv + F) ≤ rfv)
    (F1 : (1 - u) * (1 / 10 ^ 140) ≤ F)
    (R : sz1 * (1 + 9000 * u) + 2 * ((1 + 7 * u) * err2v) ≤ (1 + 10 * u) * Rv + 1 / 10 ^ 319)
    (main : L ≤ 2 * B + 98 / 10 ^ 12 * mdv + (1 + 16 * u) * mkv + 2 * rv - m + 1 / 10 ^ 140 + 1 / 10 ^ 154) :
    L ≤ (1 + 10 * u) * Rv - m := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have e2low : (1 + 5 * u) * err1v + (rv + F) ≤ (1 + 7 * u) * err2v := by
    have h1 := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ 1 + 7 * u by linarith)
    have h2 := mul_le_mul_of_nonneg_left a3
      (show (0 : ℝ) ≤ (1 + 7 * u) * (1 - u) from mul_nonneg (by linarith) one_sub_u_pos.le)
    have uu : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
    have uuu : u * (u * u) ≤ u * u := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (mul_nonneg hu hu)
      rwa [one_mul] at this
    have uu0 := mul_nonneg hu hu
    have c1 : 1 + 5 * u ≤ (1 + 7 * u) * (1 - u) := by
      have e0 : (1 + 7 * u) * (1 - u) = 1 + 6 * u - 7 * (u * u) := by ring
      linarith
    have c2 : 1 ≤ (1 + 7 * u) * (1 - u) * (1 - u) := by
      have e0 : (1 + 7 * u) * (1 - u) * (1 - u) = 1 + 5 * u - 13 * (u * u) + 7 * (u * (u * u)) := by ring
      linarith [mul_nonneg hu uu0]
    have k1 := mul_le_mul_of_nonneg_right c1 e10
    have k2 := le_mul_of_one_le_left (add_nonneg r0 F0) c2
    have e3 : (1 + 7 * u) * ((1 - u) * (err1v + rfv))
        = (1 + 7 * u) * (1 - u) * err1v
          + (1 + 7 * u) * (1 - u) * rfv := by ring
    have e4 : (1 + 7 * u) * (1 - u) * ((1 - u) * (rv + F))
        = (1 + 7 * u) * (1 - u) * (1 - u) * (rv + F) := by ring
    linarith
  have e1low : (1 + 3 * u) * errv + 1 / 10 ^ 10 * sz ≤ (1 + 5 * u) * err1v + 1 / 10 ^ 319 := by
    have h1 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 1 + 5 * u by linarith)
    have h2 := mul_le_mul_of_nonneg_left mm
      (show (0 : ℝ) ≤ (1 + 5 * u) * (1 - u) from mul_nonneg (by linarith) one_sub_u_pos.le)
    have h3 := mul_le_mul_of_nonneg_right ct1 s0
    have h4 := mul_le_mul_of_nonneg_left h3
      (show (0 : ℝ) ≤ (1 + 5 * u) * (1 - u) * (1 - u) from
        mul_nonneg (mul_nonneg (by linarith) one_sub_u_pos.le) one_sub_u_pos.le)
    have uu : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
    have uuu : u * (u * u) ≤ u * u := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (mul_nonneg hu hu)
      rwa [one_mul] at this
    have uu0 := mul_nonneg hu hu
    have uuu0 := mul_nonneg hu uu0
    have c1 : 1 + 3 * u ≤ (1 + 5 * u) * (1 - u) := by
      have e0 : (1 + 5 * u) * (1 - u) = 1 + 4 * u - 5 * (u * u) := by ring
      linarith
    have c2 : 1 ≤ (1 + 5 * u) * (1 - u) * (1 - u) * (1 - u) := by
      have e0 : (1 + 5 * u) * (1 - u) * (1 - u) * (1 - u)
          = 1 + 2 * u - 12 * (u * u) + 14 * (u * (u * u)) - 5 * (u * u * (u * u)) := by ring
      have u4 : u * u * (u * u) ≤ u * u * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) uu0
      linarith
    have k1 := mul_le_mul_of_nonneg_right c1 er0
    have k2 := le_mul_of_one_le_left (show 0 ≤ 1 / 10 ^ 10 * sz from mul_nonneg (by norm_num) s0) c2
    have k3 : (1 + 5 * u) * (1 - u) * eta ≤ 2 * (1 / 10 ^ 320) := by
      have k4 : (1 + 5 * u) * (1 - u) ≤ 2 := by
        have e0 : (1 + 5 * u) * (1 - u) = 1 + 4 * u - 5 * (u * u) := by ring
        linarith
      exact mul_le_mul k4 eta_small eta_nonneg (by norm_num)
    have k5 : (2 : ℝ) * (1 / 10 ^ 320) ≤ 1 / 10 ^ 319 := ten_mul (d := 1) rfl (by norm_num)
    have e3 : (1 + 5 * u) * ((1 - u) * (errv + ms))
        = (1 + 5 * u) * (1 - u) * errv + (1 + 5 * u) * (1 - u) * ms := by ring
    have e4 : (1 + 5 * u) * (1 - u) * ((1 - u) * (cv * sz) - eta)
        = (1 + 5 * u) * (1 - u) * (1 - u) * (cv * sz) - (1 + 5 * u) * (1 - u) * eta := by ring
    have e5 : (1 + 5 * u) * (1 - u) * (1 - u) * ((1 - u) * (1 / 10 ^ 10) * sz)
        = (1 + 5 * u) * (1 - u) * (1 - u) * (1 - u) * (1 / 10 ^ 10 * sz) := by ring
    linarith
  have errlow : sq ≤ errv + eta := by
    refine le_trans (le_mul_of_one_le_right bd0 (by linarith)) be
  have errlow2 : 2 * B ≤ 2 * ((1 + 3 * u) * errv) + 1 / 10 ^ 154 := by
    have h1 : B ≤ (1 + 7 * u) * sq + 1 / 10 ^ 160 := bl
    have h2 : (1 + 7 * u) * sq ≤ (1 + 3 * u) * (sq * (1 + 8000 * u)) := by
      have h3 : 1 + 7 * u ≤ (1 + 3 * u) * (1 + 8000 * u) := by
        have e0 : (1 + 3 * u) * (1 + 8000 * u) = 1 + 8003 * u + 24000 * (u * u) := by ring
        linarith [mul_nonneg hu hu]
      have h4 := mul_le_mul_of_nonneg_right h3 bd0
      have e0 : (1 + 3 * u) * (1 + 8000 * u) * sq
          = (1 + 3 * u) * (sq * (1 + 8000 * u)) := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_left be (show (0 : ℝ) ≤ 1 + 3 * u by linarith)
    have h6 : (1 + 3 * u) * eta ≤ 2 * (1 / 10 ^ 320) :=
      mul_le_mul (by linarith) eta_small eta_nonneg (by norm_num)
    have h7 : (2 : ℝ) * (1 / 10 ^ 160) + 2 * (2 * (1 / 10 ^ 320)) ≤ 1 / 10 ^ 154 := by
      have k1 := ten_inv (show 162 ≤ 320 by norm_num)
      have k : (2 : ℝ) * (1 / 10 ^ 160) + 2 * (2 * (1 / 10 ^ 162)) ≤ 1 / 10 ^ 154 := by norm_num
      linarith
    have e0 : (1 + 3 * u) * (errv + eta) = (1 + 3 * u) * errv + (1 + 3 * u) * eta := by ring
    linarith
  have s1a : (1 + 16 * u) * mkv ≤ sz1 * (1 + 9000 * u) := by
    have h1 : (1 + 16 * u) * mkv ≤ (1 + 9000 * u) * sz1 :=
      mul_le_mul (by linarith) mks mk0 (by linarith)
    linarith
  have s2a : 98 / 10 ^ 12 * mdv ≤ 2 * (1 / 10 ^ 10 * sz) := by
    have h1 : 98 / 10 ^ 12 * mdv ≤ 2 * (1 / 10 ^ 10) * sz :=
      mul_le_mul (by norm_num) mds md0 (by norm_num)
    linarith
  have tiny : (3 : ℝ) * (1 / 10 ^ 154) + 2 * (1 / 10 ^ 319) + 1 / 10 ^ 319
      ≤ (1 - u) * (1 / 10 ^ 140) := by
    have t1 : (1 : ℝ) / 10 ^ 319 ≤ 1 / 10 ^ 154 := ten_inv (by norm_num)
    have t2 : (6 : ℝ) * (1 / 10 ^ 154) ≤ 1 / 10 ^ 141 := ten_mul (d := 13) rfl (by norm_num)
    have t3 : (1 : ℝ) / 10 ^ 141 ≤ (1 - u) * (1 / 10 ^ 140) := by unfold u; norm_num
    linarith
  linarith

/-- The roundings of the free bound (line 710). -/
lemma kept_free {lA lx ldiff B mdv sz errv err1v ms cv sq F Rv : ℝ}
    (tri : lA ≤ lx + ldiff) (nr : ldiff ≤ 2 * B + u * lx + 1 / 10 ^ 320)
    (xl : lx ≤ (1 + 14 * u) * mdv + 1 / 10 ^ 158) (md0 : 0 ≤ mdv) (mds : mdv ≤ sz) (mdfl : F ≤ sz)
    (F1 : (1 - u) * (1 / 10 ^ 140) ≤ F) (bd0 : 0 ≤ sq) (be : sq * (1 + 8000 * u) ≤ errv + eta)
    (bl : B ≤ (1 + 7 * u) * sq + 1 / 10 ^ 160) (s0 : 0 ≤ sz) (er0 : 0 ≤ errv) (ms0 : 0 ≤ ms)
    (ct1 : (1 - u) * (1 / 10 ^ 10) ≤ cv) (mm : (1 - u) * (cv * sz) - eta ≤ ms)
    (a1 : (1 - u) * (errv + ms) ≤ err1v)
    (R : sz * (1 + 9000 * u) + 2 * ((1 + 7 * u) * err1v) ≤ (1 + 10 * u) * Rv + 1 / 10 ^ 319) :
    lA ≤ (1 + 10 * u) * Rv := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have h1 : lA ≤ (1 + u) * lx + 2 * B + 1 / 10 ^ 320 := by
    have e : (1 + u) * lx = lx + u * lx := by ring
    linarith
  have h2 : (1 + u) * lx ≤ (1 + 16 * u) * mdv + 2 * (1 / 10 ^ 158) := by
    have h3 := mul_le_mul_of_nonneg_left xl (show (0 : ℝ) ≤ 1 + u by linarith)
    have c1 : (1 + u) * (1 + 14 * u) ≤ 1 + 16 * u := by
      have : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hu
      rw [show (1 + u) * (1 + 14 * u) = 1 + 15 * u + 14 * (u * u) by ring]; linarith
    have c2 := mul_le_mul_of_nonneg_right c1 md0
    have c3 : (1 + u) * (1 / 10 ^ 158) ≤ 2 * (1 / 10 ^ 158) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have e : (1 + u) * ((1 + 14 * u) * mdv + 1 / 10 ^ 158)
        = (1 + u) * (1 + 14 * u) * mdv + (1 + u) * (1 / 10 ^ 158) := by ring
    linarith
  have h4 : 2 * B ≤ 2 * ((1 + 7 * u) * sq) + 2 * (1 / 10 ^ 160) := by linarith
  have h5 : (1 + 7 * u) * (sq * (1 + 8000 * u)) ≤ (1 + 7 * u) * (errv + eta) :=
    mul_le_mul_of_nonneg_left be (by linarith)
  have h6 : (1 + 7 * u) * sq ≤ (1 + 7 * u) * (sq * (1 + 8000 * u)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right bd0 (by linarith)) (by linarith)
  have h7 : (1 + 7 * u) * eta ≤ 2 * (1 / 10 ^ 320) :=
    mul_le_mul (by linarith) eta_small eta_nonneg (by norm_num)
  -- `err1 >= err`
  have h8 : (1 + 7 * u) * errv ≤ (1 + 7 * u) * err1v + (1 + 7 * u) * (u * errv) := by
    have k1 : (1 - u) * errv ≤ err1v := by
      have k2 : (1 - u) * errv ≤ (1 - u) * (errv + ms) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ms0) one_sub_u_pos.le
      exact k2.trans a1
    have k3 := mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 1 + 7 * u by linarith)
    have e : (1 + 7 * u) * ((1 - u) * errv) = (1 + 7 * u) * errv - (1 + 7 * u) * (u * errv) := by ring
    linarith
  -- the raise of `size` pays the loss on `err`
  have h9 : mdv * (1 + 9000 * u) ≤ sz * (1 + 9000 * u) := mul_le_mul_of_nonneg_right mds (by linarith)
  have mlow : (1 - 2 * u) * (1 / 10 ^ 10 * sz) - 2 * (1 / 10 ^ 320) ≤ ms := by
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ct1 s0) one_sub_u_pos.le
    have h10 : (1 - 2 * u) ≤ (1 - u) * (1 - u) := by
      rw [show (1 - u) * (1 - u) = 1 - 2 * u + u * u by ring]
      linarith [mul_nonneg hu hu]
    have h11 := mul_le_mul_of_nonneg_right h10 (show 0 ≤ 1 / 10 ^ 10 * sz from mul_nonneg (by norm_num) s0)
    have e : (1 - u) * ((1 - u) * (1 / 10 ^ 10) * sz) = (1 - u) * (1 - u) * (1 / 10 ^ 10 * sz) := by
      ring
    linarith [mm, eta_small, eta_nonneg]
  have e1b : (1 - u) * (errv + ms) ≤ err1v := a1
  have key : (1 + u) * errv + 1 / 10 ^ 11 * sz ≤ (1 + 7 * u) * err1v + 1 / 10 ^ 319 := by
    have k1 := mul_le_mul_of_nonneg_left e1b (show (0 : ℝ) ≤ 1 + 7 * u by linarith)
    have c1 : 1 + 2 * u ≤ (1 + 7 * u) * (1 - u) := by
      have : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hu
      rw [show (1 + 7 * u) * (1 - u) = 1 + 6 * u - 7 * (u * u) by ring]; linarith
    have c2 := mul_le_mul_of_nonneg_right c1 (add_nonneg er0 ms0)
    have c3 : (1 : ℝ) / 10 ^ 11 * sz ≤ (1 - 2 * u) * (1 / 10 ^ 10 * sz) := by
      have c4 : (1 : ℝ) / 10 ^ 11 ≤ (1 - 2 * u) * (1 / 10 ^ 10) := by unfold u; norm_num
      have c5 := mul_le_mul_of_nonneg_right c4 s0
      have e : (1 - 2 * u) * (1 / 10 ^ 10) * sz = (1 - 2 * u) * (1 / 10 ^ 10 * sz) := by ring
      linarith
    have c6 : (1 + u) * errv ≤ (1 + 2 * u) * errv := mul_le_mul_of_nonneg_right (by linarith) er0
    have c7 : ms ≤ (1 + 2 * u) * ms :=
      le_mul_of_one_le_left ms0 (by linarith)
    have c8 : (2 : ℝ) * (1 / 10 ^ 320) ≤ 1 / 10 ^ 319 := ten_mul (d := 1) rfl (by norm_num)
    have e : (1 + 7 * u) * ((1 - u) * (errv + ms))
        = (1 + 7 * u) * (1 - u) * (errv + ms) := by ring
    have e2 : (1 + 2 * u) * (errv + ms)
        = (1 + 2 * u) * errv + (1 + 2 * u) * ms := by ring
    linarith
  have errlow : 2 * B ≤ 2 * ((1 + u) * errv) + 1 / 10 ^ 154 := by
    have h1' : B ≤ (1 + 7 * u) * sq + 1 / 10 ^ 160 := bl
    have h2' : (1 + 7 * u) * sq ≤ (1 + u) * (sq * (1 + 8000 * u)) := by
      have h3 : 1 + 7 * u ≤ (1 + u) * (1 + 8000 * u) := by
        have e0 : (1 + u) * (1 + 8000 * u) = 1 + 8001 * u + 8000 * (u * u) := by ring
        linarith [mul_nonneg hu hu]
      have h4' := mul_le_mul_of_nonneg_right h3 bd0
      have e0 : (1 + u) * (1 + 8000 * u) * sq
          = (1 + u) * (sq * (1 + 8000 * u)) := by ring
      linarith
    have h5' := mul_le_mul_of_nonneg_left be (show (0 : ℝ) ≤ 1 + u by linarith)
    have h6' : (1 + u) * eta ≤ 2 * (1 / 10 ^ 320) := mul_le_mul (by linarith) eta_small eta_nonneg (by norm_num)
    have h7' : (2 : ℝ) * (1 / 10 ^ 160) + 2 * (2 * (1 / 10 ^ 320)) ≤ 1 / 10 ^ 154 := by
      have k1 := ten_inv (show 162 ≤ 320 by norm_num)
      have k : (2 : ℝ) * (1 / 10 ^ 160) + 2 * (2 * (1 / 10 ^ 162)) ≤ 1 / 10 ^ 154 := by norm_num
      linarith
    have e0 : (1 + u) * (errv + eta) = (1 + u) * errv + (1 + u) * eta := by ring
    linarith
  have s2a : (1 + 16 * u) * mdv ≤ sz * (1 + 9000 * u) := by
    have h1' : (1 + 16 * u) * mdv ≤ (1 + 9000 * u) * sz :=
      mul_le_mul (by linarith) mds md0 (by linarith)
    linarith
  have big : (1 : ℝ) / 10 ^ 152 ≤ 2 * (1 / 10 ^ 11 * sz) := by
    have k1 : (1 : ℝ) / 10 ^ 152 ≤ 2 * (1 / 10 ^ 11 * ((1 - u) * (1 / 10 ^ 140))) := by unfold u; norm_num
    exact k1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (F1.trans mdfl) (by norm_num))
      (by norm_num))
  have tiny : (1 : ℝ) / 10 ^ 320 + 2 * (1 / 10 ^ 158) + 1 / 10 ^ 154 + 2 * (1 / 10 ^ 319) + 1 / 10 ^ 319
      ≤ 1 / 10 ^ 152 := by
    have k1 := ten_inv (show 162 ≤ 320 by norm_num)
    have k2 := ten_inv (show 162 ≤ 319 by norm_num)
    have k : (1 : ℝ) / 10 ^ 162 + 2 * (1 / 10 ^ 158) + 1 / 10 ^ 154 + 2 * (1 / 10 ^ 162) + 1 / 10 ^ 162
        ≤ 1 / 10 ^ 152 := by norm_num
    linarith
  linarith

theorem enclose.node_kept_proof : enclose.node_kept := by
  intro M n X V allow w phi r A P φ m hn hallow rnn near model m0 wf wb pf pb pphi out hm
  simp only [enclose_node_kept, card_norm_real, Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at hm
  obtain ⟨md, hmd, bd, ⟨s, hs, rfl⟩, e, he, prod, hprod, mk, hmk, rfl⟩ := hm
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have cn := card_norm_spec M hn hmd
  have bn := norm_sum M hn hallow hs
  have fl := floor_spec M
  have fl0 : 0 ≤ (lit M (1 / 10 ^ 140)).val := le_trans (mul_nonneg one_sub_u_pos.le (by norm_num)) fl.2
  have cl := clampLow_spec fl.1 fl0 cn.1
  set size := clampLow (lit M (1 / 10 ^ 140)) md with hsize
  set err := M.mul_rn (M.sqrt_rn s) (one_plus M (1 / 10 ^ 12)) with herr
  have enn : NonNegOrInf err := nonNegOrInf_mul_rn M bn.1 (one_plus_nni M (by norm_num))
  set cten := lit M (1 / 10 ^ 10) with hcten
  have ct := lit_dec M (x := 1 / 10 ^ 10) (ten_pow_ge (by norm_num)) (by norm_num)
  have ctnn : NonNegOrInf cten := lit_nni M (by norm_num)
  have msnn : NonNegOrInf (M.mul_rn cten size) := nonNegOrInf_mul_rn M ctnn cl.1
  set err1 := M.add_rn err (M.mul_rn cten size) with herr1
  have e1nn : NonNegOrInf err1 := nonNegOrInf_add_rn M enn msnn
  set dev : Fin n → ComplexF := fun c => (M.add_rn (V c).1 (prod c).1, M.add_rn (V c).2 (prod c).2) with hdev
  have dn := card_norm_spec M hn hmk
  have cl1 := clampLow_spec fl.1 fl0 dn.1
  set size1 := clampLow (lit M (1 / 10 ^ 140)) mk with hsize1
  have rfnn : NonNegOrInf (M.add_rn r (lit M (1 / 10 ^ 140))) := nonNegOrInf_add_rn M rnn (lit_nni M (by norm_num))
  set err2 := M.add_rn err1 (M.add_rn r (lit M (1 / 10 ^ 140))) with herr2
  have e2nn : NonNegOrInf err2 := nonNegOrInf_add_rn M e1nn rfnn
  refine ⟨raised_nni M cl1.1 e2nn, raised_nni M cl.1 e1nn, fun hf => ?_, fun hf => ?_⟩
  · -- the upper bound
    change (raised M size1 err2).IsFin at hf
    change l2 (fun c => A c * Complex.exp (((w.val * φ : ℝ) : ℂ) * Complex.I) - P c)
      ≤ (1 + 10 * u) * (raised M size1 err2).val - m
    obtain ⟨s1f, e2f, s10, e20, R⟩ := raised_spec M cl1.1 e2nn hf
    have a2 := add_low M e1nn rfnn e2f
    have a3 := add_low M rnn (lit_nni M (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 140)) a2.2.1
    have a1 := add_low M enn msnn a2.1
    have mm := mul_low M ctnn cl.1 a1.2.1
    have sf := mm.2.1
    have s0 := mm.2.2.2.1
    obtain ⟨mdf, mds, mdfl⟩ := cl.2 sf
    obtain ⟨xf, md0, xl⟩ := cn.2 mdf
    obtain ⟨bdf, bd0, be⟩ := err_first M bn.1 a1.1
    obtain ⟨af, -, bl⟩ := bn.2 bdf
    obtain ⟨mkf, mks, mkfl⟩ := cl1.2 s1f
    obtain ⟨df, mk0, dl⟩ := dn.2 mkf
    have rf := a3.1
    have r0 := a3.2.2.1
    -- what is finite
    have part : ∀ c, (V c).IsFin ∧ (prod c).IsFin := by
      intro c
      have h1 := add_rn_isFin_args M (df c).1
      have h2 := add_rn_isFin_args M (df c).2
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
    have md2 := model rf fun c => (part c).1
    obtain ⟨ef, dE, ne⟩ := kept_phase M wf wb pf pb pphi he
    set B := Real.sqrt (∑ c, (allow c).val ^ 2) with hB
    have main := kept_main M hn X V prod e A P (Complex.exp (((w.val * φ : ℝ) : ℂ) * Complex.I)) B md.val mk.val
      r.val m (Complex.norm_exp_ofReal_mul_I _) dE ne ef hprod xf (fun c => (part c).2) df md0 mk0
      (Real.sqrt_nonneg _) xl dl (near af xf) md2
    have mm := mul_low M ctnn cl.1 a1.2.1
    exact kept_right bd0 be bl md0 mds mk0 mks s0 a1.2.2.1 a2.2.2.1 r0 a3.2.2.2.1 ct.2.1 mm.2.2.2.2 a1.2.2.2.2
      a2.2.2.2.2 a3.2.2.2.2 fl.2 R main
  · -- the free bound
    change (raised M size err1).IsFin at hf
    change l2 A ≤ (1 + 10 * u) * (raised M size err1).val
    obtain ⟨sf, e1f, s0, e10, R⟩ := raised_spec M cl.1 e1nn hf
    have a1 := add_low M enn msnn e1f
    obtain ⟨mdf, mds, mdfl⟩ := cl.2 sf
    obtain ⟨xf, md0, xl⟩ := cn.2 mdf
    obtain ⟨bdf, bd0, be⟩ := err_first M bn.1 a1.1
    obtain ⟨af, -, bl⟩ := bn.2 bdf
    have nr := near af xf
    set x := fun c => (X c).val with hx
    have tri : l2 A ≤ l2 x + l2 (fun c => x c - A c) := by
      have h1 := l2_add_le x (fun c => A c - x c)
      have h2 : (fun c => x c + (A c - x c)) = A := by funext c; ring
      rw [h2] at h1
      have h3 : l2 (fun c => A c - x c) = l2 (fun c => x c - A c) := by
        unfold l2; congr 1; exact Finset.sum_congr rfl fun c _ => by rw [norm_sub_rev]
      linarith
    set B := Real.sqrt (∑ c, (allow c).val ^ 2) with hB
    have B0 : 0 ≤ B := Real.sqrt_nonneg _
    have L0 : 0 ≤ l2 x := l2_nonneg _
    have mm := mul_low M ctnn cl.1 a1.2.1
    exact kept_free tri nr xl md0 mds mdfl fl.2 bd0 be bl s0 a1.2.2.1 a1.2.2.2.1 ct.2.1 mm.2.2.2.2 a1.2.2.2.2 R

/-! ### A kept label that is not stored in the mesh cell -/

theorem enclose.node_model_proof : enclose.node_model := by
  intro M n V r P m hn rnn model m0 out hm
  simp only [enclose_node_model, Prog.mem_bind, Prog.mem_pure] at hm
  obtain ⟨mk, hmk, rfl⟩ := hm
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have fl := floor_spec M
  have fl0 : 0 ≤ (lit M (1 / 10 ^ 140)).val := le_trans (mul_nonneg one_sub_u_pos.le (by norm_num)) fl.2
  have dn := card_norm_spec M hn hmk
  have cl1 := clampLow_spec fl.1 fl0 dn.1
  set size1 := clampLow (lit M (1 / 10 ^ 140)) mk with hsize1
  have Fnn : NonNegOrInf (lit M (1 / 10 ^ 140)) := lit_nni M (by norm_num)
  have rfnn : NonNegOrInf (M.add_rn r (lit M (1 / 10 ^ 140))) := nonNegOrInf_add_rn M rnn Fnn
  have znn : NonNegOrInf float64Zero := nonNegOrInf_zero
  set err2 := M.add_rn float64Zero (M.add_rn r (lit M (1 / 10 ^ 140))) with herr2
  have e2nn : NonNegOrInf err2 := nonNegOrInf_add_rn M znn rfnn
  refine ⟨raised_nni M cl1.1 e2nn, fun hf => ?_⟩
  change (raised M size1 err2).IsFin at hf
  change l2 P ≤ (1 + 10 * u) * (raised M size1 err2).val - m
  obtain ⟨s1f, e2f, s10, e20, R⟩ := raised_spec M cl1.1 e2nn hf
  have a2 := add_low M znn rfnn e2f
  have a3 := add_low M rnn Fnn a2.2.1
  obtain ⟨mkf, mks, mkfl⟩ := cl1.2 s1f
  obtain ⟨Vf, mk0, vl⟩ := dn.2 mkf
  have md := model a3.1 Vf
  set w := (M.add_rn r (lit M (1 / 10 ^ 140))).val with hw
  set F := (lit M (1 / 10 ^ 140)).val with hF
  have r0 : 0 ≤ r.val := a3.2.2.1
  have w0 : 0 ≤ w := a2.2.2.2.1
  have low2 : (1 - u) * w ≤ err2.val := by
    have h := a2.2.2.2.2
    rwa [val_float64Zero, zero_add] at h
  have E : (1 - u) * ((1 - u) * (r.val + F)) ≤ err2.val :=
    (mul_le_mul_of_nonneg_left a3.2.2.2.2 one_sub_u_pos.le).trans low2
  have c1 : 1 ≤ (1 + 7 * u) * ((1 - u) * (1 - u)) := by
    have uu : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
    have uuu0 := mul_nonneg hu (mul_nonneg hu hu)
    have e : (1 + 7 * u) * ((1 - u) * (1 - u)) = 1 + 5 * u - 13 * (u * u) + 7 * (u * (u * u)) := by ring
    linarith
  have rF : r.val + F ≤ (1 + 7 * u) * err2.val := by
    have h1 := le_mul_of_one_le_left (add_nonneg r0 fl0) c1
    have h2 := mul_le_mul_of_nonneg_left E (show (0 : ℝ) ≤ 1 + 7 * u by linarith)
    have e : (1 + 7 * u) * ((1 - u) * ((1 - u) * (r.val + F)))
        = (1 + 7 * u) * ((1 - u) * (1 - u)) * (r.val + F) := by ring
    linarith
  have Fbig : (3 / 4) * (1 / 10 ^ 140) ≤ F := by
    refine le_trans ?_ fl.2
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have tri : l2 P ≤ l2 (fun c => (V c).val) + l2 (fun c => (V c).val + P c) := by
    have h1 := l2_add_le (fun c => (V c).val + P c) (fun c => -(V c).val)
    have h2 : (fun c => (V c).val + P c + -(V c).val) = P := by funext c; ring
    rw [h2] at h1
    have h3 : l2 (fun c => -(V c).val) = l2 (fun c => (V c).val) := by
      unfold l2; congr 1; exact Finset.sum_congr rfl fun c _ => by rw [norm_neg]
    linarith
  have big : (1 + 14 * u) * mk.val ≤ size1.val * (1 + 9000 * u) := by
    have h1 := mul_le_mul_of_nonneg_left mks (show (0 : ℝ) ≤ 1 + 14 * u by linarith)
    have h2 := mul_le_mul_of_nonneg_right (show 1 + 14 * u ≤ 1 + 9000 * u by linarith) s10
    linarith
  -- `10 ^ 319` is not evaluated
  have k1 : (1 : ℝ) / 10 ^ 319 ≤ 1 / 10 ^ 158 := ten_inv (by norm_num)
  have k2 : (2 : ℝ) * (1 / 10 ^ 158) ≤ (1 / 4) * (1 / 10 ^ 140) := by norm_num
  linarith

end models.cell_models
