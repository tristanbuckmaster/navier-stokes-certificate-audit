import Audit.adjoint.adjoint_defect
import Audit.adjoint.norms_far
import Audit.adjoint.NormsCellAll

/-!
# `adjoint/norms.py`

Page: `norms.md`. Here: `gradient_frame`, the steps of `prepare` and `evaluate` that calculate, and `norm_bounds`.
Helpers: `norms_round.lean`, `norms_far.lean`.

`l3_bound` and `cell_norms`: `NormsCell*.lean`, brought in by the import of `NormsCellAll.lean`.
`NormsCellFrame.lean` proves the hypothesis of `cell_norms.contract` on `gradient_frame` from the theorem here.

Supporting theorem RND-355 (`gradient_frame`) asks that no rounded number is below the normal range, that the moduli are not
below it, and has no loss `2^-1072` in the input. So the bound of the page is proved here directly.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus)

namespace adjoint.norms

/-! ## `gradient_frame`, lines 33-66 -/

/-- A sum of two stored complex numbers: one rounded addition in each part. -/
noncomputable def cadd (M : ArithModel) (a b : ComplexF) : ComplexF := (M.add_rn a.1 b.1, M.add_rn a.2 b.2)

/-- A difference of two stored complex numbers: one rounded subtraction in each part. -/
noncomputable def csub (M : ArithModel) (a b : ComplexF) : ComplexF := (M.sub_rn a.1 b.1, M.sub_rn a.2 b.2)

/-- A real number times a complex one: one rounded product in each part (`Assumptions.md`, section 8, L1). -/
noncomputable def cscale (M : ArithModel) (x : Float64Val) (a : ComplexF) : ComplexF := (M.mul_rn x a.1, M.mul_rn x a.2)

/-- The nine sums of lines 50-59, in the order of the operations of the text. -/
noncomputable def frame_sum (M : ArithModel) (m : Fin 16 → ComplexF) (x q : Float64Val) : Fin 9 → ComplexF :=
  ![m 1, m 4, m 7, cadd M (m 2) (m 3), csub M (m 15) (m 6),
    csub M (cadd M (cscale M x (m 3)) (m 0)) (cscale M q (m 5)),
    csub M (cscale M x (m 6)) (cscale M q (m 8)),
    csub M (m 10) (cscale M x (m 6)),
    cadd M (cadd M (m 11) (m 0)) (cscale M x (m 3))]

/-- The nine sums of radii of lines 62-64, in the order of the text. -/
noncomputable def radius_sum (M : ArithModel) (e : Fin 16 → Float64Val) : Fin 9 → Float64Val :=
  ![e 1, e 4, e 7, M.add_rn (e 2) (e 3), M.add_rn (e 15) (e 6), M.add_rn (M.add_rn (e 3) (e 0)) (e 5),
    M.add_rn (e 6) (e 8), M.add_rn (e 10) (e 6), M.add_rn (M.add_rn (e 11) (e 0)) (e 3)]

/-- `gradient_frame`, lines 33-66: `frame` and `radii`. Line 61: `e = rad + (8 u) |m|`, with the modulus of the card.
Line 65: every radius times `UP = 1 + 1e-9`. -/
noncomputable def gradient_frame (M : ArithModel) (mid : Fin 16 → ComplexF) (rad : Fin 16 → Float64Val)
    (x q : Float64Val) : Prog ((Fin 9 → ComplexF) × (Fin 9 → Float64Val)) := do
  let μ ← Prog.each fun s => torch_modulus (mid s)
  let e := fun s => M.add_rn (rad s) (M.mul_rn (lit M (8 * u)) (μ s))
  pure (frame_sum M mid x q, fun c => M.mul_rn (radius_sum M e c) (M.add_rn (lit M 1) (lit M (1 / 10 ^ 9))))

theorem gradient_frame.exists_result (M : ArithModel) (mid : Fin 16 → ComplexF) (rad : Fin 16 → Float64Val)
    (x q : Float64Val) : ∃ r, r ∈ gradient_frame M mid rad x q := by
  unfold gradient_frame
  exact Prog.exists_bind (Prog.exists_each fun _ => adjoint.adjoint_defect.torch_modulus.exists_result _)
    fun _ _ => Prog.exists_pure _

/-- The nine exact components, `R` times the gradient in the moving frame. -/
def frame_exact (z : Fin 16 → ℂ) (x q : ℝ) : Fin 9 → ℂ :=
  ![z 1, z 4, z 7, z 2 + z 3, z 15 - z 6, (x : ℂ) * z 3 + z 0 - (q : ℂ) * z 5,
    (x : ℂ) * z 6 - (q : ℂ) * z 8, z 10 - (x : ℂ) * z 6, z 11 + z 0 + (x : ℂ) * z 3]

/-- The components of the input that enter each of the nine sums. -/
def enters : Fin 9 → List (Fin 16) :=
  ![[1], [4], [7], [2, 3], [15, 6], [3, 0, 5], [6, 8], [10, 6], [11, 0, 3]]

/-! ### Complex numbers part by part -/

/-- Errors of both parts, each at most `u` times a number plus `h`. -/
private lemma norm_parts {d c : ℂ} {h : ℝ} (h0 : 0 ≤ h) (re : |d.re| ≤ u * |c.re| + h)
    (im : |d.im| ≤ u * |c.im| + h) : ‖d‖ ≤ u * ‖c‖ + 3 / 2 * h := by
  have u0 := u_nonneg
  let c' : ℂ := ⟨|c.re|, |c.im|⟩
  have nc : ‖c'‖ = ‖c‖ := by
    simp only [c', Complex.norm_eq_sqrt_sq_add_sq, sq_abs]
  let w : ℂ := (u : ℂ) * c' + ⟨h, h⟩
  have wre : w.re = u * |c.re| + h := by simp [w, c']
  have wim : w.im = u * |c.im| + h := by simp [w, c']
  have dw : ‖d‖ ≤ ‖w‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, wre, wim]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · rw [← sq_abs d.re]; exact pow_le_pow_left₀ (abs_nonneg _) re 2
    · rw [← sq_abs d.im]; exact pow_le_pow_left₀ (abs_nonneg _) im 2
  have hh : ‖(⟨h, h⟩ : ℂ)‖ ≤ 3 / 2 * h := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    change h ^ 2 + h ^ 2 ≤ (3 / 2 * h) ^ 2
    nlinarith [sq_nonneg h]
  refine dw.trans ((norm_add_le _ _).trans (add_le_add (le_of_eq ?_) hh))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg u0, nc]

private lemma cadd_err (M : ArithModel) {a b : ComplexF} (f : (cadd M a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ ‖(cadd M a b).val - (a.val + b.val)‖ ≤ u * ‖a.val + b.val‖ := by
  obtain ⟨f1, f2⟩ := f
  obtain ⟨a1, b1⟩ := add_rn_isFin_args M f1
  obtain ⟨a2, b2⟩ := add_rn_isFin_args M f2
  refine ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ?_⟩
  have h := norm_parts (d := (cadd M a b).val - (a.val + b.val)) (c := a.val + b.val) (h := 0) le_rfl
    (by simpa [cadd, ComplexF.val] using add_rn_rel_err M f1)
    (by simpa [cadd, ComplexF.val] using add_rn_rel_err M f2)
  simpa using h

private lemma csub_err (M : ArithModel) {a b : ComplexF} (f : (csub M a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ ‖(csub M a b).val - (a.val - b.val)‖ ≤ u * ‖a.val - b.val‖ := by
  obtain ⟨f1, f2⟩ := f
  obtain ⟨a1, b1⟩ := sub_rn_isFin_args M f1
  obtain ⟨a2, b2⟩ := sub_rn_isFin_args M f2
  refine ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ?_⟩
  have h := norm_parts (d := (csub M a b).val - (a.val - b.val)) (c := a.val - b.val) (h := 0) le_rfl
    (by simpa [csub, ComplexF.val] using sub_rn_rel_err M f1)
    (by simpa [csub, ComplexF.val] using sub_rn_rel_err M f2)
  simpa using h

private lemma norm_smul_unit {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (d : ℂ) : ‖(x : ℂ) * d‖ ≤ ‖d‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg x0]
  exact mul_le_of_le_one_left (norm_nonneg _) x1

/-- The product with the stored high word `xh` of `x`: error against the exact `x a`, and size. -/
private lemma cscale_err (M : ArithModel) {x : ℝ} {xh : Float64Val} {a : ComplexF} (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (near : |xh.val - x| ≤ 101 / 100 * u * x) (f : (cscale M xh a).IsFin) :
    xh.IsFin ∧ a.IsFin ∧ ‖(cscale M xh a).val - (x : ℂ) * a.val‖ ≤ 21 / 10 * u * ‖a.val‖ + 3 / 4 * etaMin ∧
      ‖(cscale M xh a).val‖ ≤ (1 + 21 / 10 * u) * ‖a.val‖ + 3 / 4 * etaMin := by
  obtain ⟨f1, f2⟩ := f
  obtain ⟨x_fin, a1⟩ := mul_rn_isFin_args M f1
  obtain ⟨-, a2⟩ := mul_rn_isFin_args M f2
  have u0 := u_nonneg
  have near' : |xh.val - x| ≤ 101 / 100 * u :=
    near.trans (mul_le_of_le_one_right (by positivity) x1)
  have xhabs : |xh.val| ≤ 1 + 101 / 100 * u := by
    have h := abs_sub_abs_le_abs_sub xh.val x
    rw [abs_of_nonneg x0] at h
    linarith
  have part : (cscale M xh a).val - (xh.val : ℂ) * a.val =
      ⟨(M.mul_rn xh a.1).val - xh.val * a.1.val, (M.mul_rn xh a.2).val - xh.val * a.2.val⟩ := by
    apply Complex.ext <;> simp [cscale, ComplexF.val]
  have half : 0 ≤ etaMin / 2 := by linarith [etaMin_nonneg]
  have r := norm_parts (d := (cscale M xh a).val - (xh.val : ℂ) * a.val) (c := (xh.val : ℂ) * a.val)
    (h := etaMin / 2) half
    (by rw [part]; simpa [ComplexF.val] using mul_rn_abs_err M f1)
    (by rw [part]; simpa [ComplexF.val] using mul_rn_abs_err M f2)
  have na := norm_nonneg a.val
  have size : ‖(xh.val : ℂ) * a.val‖ ≤ (1 + 101 / 100 * u) * ‖a.val‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right xhabs na
  have gap : ‖(xh.val : ℂ) * a.val - (x : ℂ) * a.val‖ ≤ 101 / 100 * u * ‖a.val‖ := by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right near' na
  have r' : ‖(cscale M xh a).val - (xh.val : ℂ) * a.val‖ ≤
      u * ((1 + 101 / 100 * u) * ‖a.val‖) + 3 / 4 * etaMin := by
    have := mul_le_mul_of_nonneg_left size u0
    linarith
  have err : ‖(cscale M xh a).val - (x : ℂ) * a.val‖ ≤ 21 / 10 * u * ‖a.val‖ + 3 / 4 * etaMin := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((xh.val : ℂ) * a.val) _).trans ?_
    have c : u * (1 + 101 / 100 * u) + 101 / 100 * u ≤ 21 / 10 * u := by rw [u_eq]; norm_num
    have := mul_le_mul_of_nonneg_right c na
    linarith
  refine ⟨x_fin, ⟨a1, a2⟩, err, ?_⟩
  have h := norm_le_norm_add_norm_sub' (cscale M xh a).val ((x : ℂ) * a.val)
  have := norm_smul_unit x0 x1 a.val
  linarith

/-! ### The nine sums -/

/-- The rounding of each of the nine sums, against the exact factors `x` and `q`. -/
private lemma frame_err (M : ArithModel) {m : Fin 16 → ComplexF} {x q : ℝ} {xh qh : Float64Val}
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hx : |xh.val - x| ≤ 101 / 100 * u * x) (hq : |qh.val - q| ≤ 101 / 100 * u * q)
    (c : Fin 9) (f : (frame_sum M m xh qh c).IsFin) :
    (∀ s ∈ enters c, (m s).IsFin) ∧
    ‖(frame_sum M m xh qh c).val - frame_exact (fun s => (m s).val) x q c‖ ≤
      5 * u * ((enters c).map fun s => ‖(m s).val‖).sum + 8 / 5 * etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have n : ∀ s, 0 ≤ ‖(m s).val‖ := fun s => norm_nonneg _
  have hu : u = 1 / 9007199254740992 := by rw [u_eq]; norm_num
  have plain : ∀ s, (m s).IsFin → (m s).IsFin ∧ 0 ≤ 5 * u * ‖(m s).val‖ + 8 / 5 * etaMin := by
    intro s h
    refine ⟨h, ?_⟩
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 5 by norm_num) u0) (n s)
    linarith
  fin_cases c <;> simp [frame_sum, frame_exact, enters] at f ⊢
  · exact plain 1 f
  · exact plain 4 f
  · exact plain 7 f
  · obtain ⟨a, b, h⟩ := cadd_err M f
    refine ⟨⟨a, b⟩, h.trans ?_⟩
    have t := mul_le_mul_of_nonneg_left (norm_add_le (m 2).val (m 3).val) u0
    have := mul_nonneg u0 (n 2); have := mul_nonneg u0 (n 3)
    linarith
  · obtain ⟨a, b, h⟩ := csub_err M f
    refine ⟨⟨a, b⟩, h.trans ?_⟩
    have t := mul_le_mul_of_nonneg_left (norm_sub_le (m 15).val (m 6).val) u0
    have := mul_nonneg u0 (n 15); have := mul_nonneg u0 (n 6)
    linarith
  · obtain ⟨fA, fQ, h⟩ := csub_err M f
    obtain ⟨fP, f0, hA⟩ := cadd_err M fA
    obtain ⟨-, f3, eP, sP⟩ := cscale_err M x0 x1 hx fP
    obtain ⟨-, f5, eQ, sQ⟩ := cscale_err M q0 q1 hq fQ
    refine ⟨⟨f3, f0, f5⟩, ?_⟩
    generalize cscale M xh (m 3) = P at *
    generalize cscale M qh (m 5) = Q at *
    generalize cadd M P (m 0) = A at *
    generalize (csub M A Q).val = F at *
    have tri : ‖F - ((x : ℂ) * (m 3).val + (m 0).val - (q : ℂ) * (m 5).val)‖ ≤
        ‖F - (A.val - Q.val)‖ + ‖A.val - (P.val + (m 0).val)‖ + ‖P.val - (x : ℂ) * (m 3).val‖ +
          ‖Q.val - (q : ℂ) * (m 5).val‖ := by
      have e : F - ((x : ℂ) * (m 3).val + (m 0).val - (q : ℂ) * (m 5).val) =
          (F - (A.val - Q.val)) + (A.val - (P.val + (m 0).val)) + (P.val - (x : ℂ) * (m 3).val) +
            -(Q.val - (q : ℂ) * (m 5).val) := by ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) (le_of_eq (norm_neg _)))
    have sum : ‖P.val + (m 0).val‖ ≤ ‖P.val‖ + ‖(m 0).val‖ := norm_add_le _ _
    have sA : ‖A.val‖ ≤ (1 + u) * (‖P.val‖ + ‖(m 0).val‖) := by
      have t := norm_le_norm_add_norm_sub' A.val (P.val + (m 0).val)
      have := mul_le_mul_of_nonneg_left sum u0
      linarith
    have diff : ‖A.val - Q.val‖ ≤ ‖A.val‖ + ‖Q.val‖ := norm_sub_le _ _
    have h1 := mul_le_mul_of_nonneg_left (diff.trans (add_le_add sA le_rfl)) u0
    have h2 := mul_le_mul_of_nonneg_left sum u0
    have sP' := mul_le_mul_of_nonneg_left sP (show 0 ≤ u * (2 + u) by positivity)
    have sQ' := mul_le_mul_of_nonneg_left sQ u0
    have := n 0; have := n 3; have := n 5
    refine tri.trans ?_
    rw [hu] at h hA h1 h2 sP' sQ' eP eQ ⊢
    linarith
  · obtain ⟨fP, fQ, h⟩ := csub_err M f
    obtain ⟨-, f6, eP, sP⟩ := cscale_err M x0 x1 hx fP
    obtain ⟨-, f8, eQ, sQ⟩ := cscale_err M q0 q1 hq fQ
    refine ⟨⟨f6, f8⟩, ?_⟩
    generalize cscale M xh (m 6) = P at *
    generalize cscale M qh (m 8) = Q at *
    generalize (csub M P Q).val = F at *
    have tri : ‖F - ((x : ℂ) * (m 6).val - (q : ℂ) * (m 8).val)‖ ≤
        ‖F - (P.val - Q.val)‖ + ‖P.val - (x : ℂ) * (m 6).val‖ + ‖Q.val - (q : ℂ) * (m 8).val‖ := by
      have e : F - ((x : ℂ) * (m 6).val - (q : ℂ) * (m 8).val) =
          (F - (P.val - Q.val)) + (P.val - (x : ℂ) * (m 6).val) + -(Q.val - (q : ℂ) * (m 8).val) := by ring
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_of_eq (norm_neg _)))
    have h1 := mul_le_mul_of_nonneg_left ((norm_sub_le P.val Q.val).trans (add_le_add sP sQ)) u0
    have := n 6; have := n 8
    refine tri.trans ?_
    rw [hu] at h h1 eP eQ ⊢
    linarith
  · obtain ⟨f10, fP, h⟩ := csub_err M f
    obtain ⟨-, f6, eP, sP⟩ := cscale_err M x0 x1 hx fP
    refine ⟨⟨f10, f6⟩, ?_⟩
    generalize cscale M xh (m 6) = P at *
    generalize (csub M (m 10) P).val = F at *
    have tri : ‖F - ((m 10).val - (x : ℂ) * (m 6).val)‖ ≤
        ‖F - ((m 10).val - P.val)‖ + ‖P.val - (x : ℂ) * (m 6).val‖ := by
      have e : F - ((m 10).val - (x : ℂ) * (m 6).val) =
          (F - ((m 10).val - P.val)) + -(P.val - (x : ℂ) * (m 6).val) := by ring
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (le_of_eq (norm_neg _)))
    have h1 := mul_le_mul_of_nonneg_left ((norm_sub_le (m 10).val P.val).trans (add_le_add le_rfl sP)) u0
    have := n 6; have := n 10
    refine tri.trans ?_
    rw [hu] at h h1 eP ⊢
    linarith
  · obtain ⟨fA, fP, h⟩ := cadd_err M f
    obtain ⟨f11, f0, hA⟩ := cadd_err M fA
    obtain ⟨-, f3, eP, sP⟩ := cscale_err M x0 x1 hx fP
    refine ⟨⟨f11, f0, f3⟩, ?_⟩
    generalize cscale M xh (m 3) = P at *
    generalize cadd M (m 11) (m 0) = A at *
    generalize (cadd M A P).val = F at *
    have tri : ‖F - ((m 11).val + (m 0).val + (x : ℂ) * (m 3).val)‖ ≤
        ‖F - (A.val + P.val)‖ + ‖A.val - ((m 11).val + (m 0).val)‖ + ‖P.val - (x : ℂ) * (m 3).val‖ := by
      have e : F - ((m 11).val + (m 0).val + (x : ℂ) * (m 3).val) =
          (F - (A.val + P.val)) + (A.val - ((m 11).val + (m 0).val)) + (P.val - (x : ℂ) * (m 3).val) := by ring
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have sum : ‖(m 11).val + (m 0).val‖ ≤ ‖(m 11).val‖ + ‖(m 0).val‖ := norm_add_le _ _
    have sA : ‖A.val‖ ≤ (1 + u) * (‖(m 11).val‖ + ‖(m 0).val‖) := by
      have t := norm_le_norm_add_norm_sub' A.val ((m 11).val + (m 0).val)
      have := mul_le_mul_of_nonneg_left sum u0
      linarith
    have h1 := mul_le_mul_of_nonneg_left ((norm_add_le A.val P.val).trans (add_le_add sA sP)) u0
    have h2 := mul_le_mul_of_nonneg_left sum u0
    have := n 0; have := n 3; have := n 11
    refine tri.trans ?_
    rw [hu] at h hA h1 h2 eP ⊢
    linarith

/-- The same sums with the exact numbers: coefficients are at most 1. -/
private lemma frame_exact_diff (z w : Fin 16 → ℂ) {x q : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (q0 : 0 ≤ q)
    (q1 : q ≤ 1) (c : Fin 9) :
    ‖frame_exact z x q c - frame_exact w x q c‖ ≤ ((enters c).map fun s => ‖z s - w s‖).sum := by
  have px : ∀ s, ‖(x : ℂ) * (z s - w s)‖ ≤ ‖z s - w s‖ := fun s => norm_smul_unit x0 x1 _
  have pq : ∀ s, ‖(q : ℂ) * (z s - w s)‖ ≤ ‖z s - w s‖ := fun s => norm_smul_unit q0 q1 _
  fin_cases c <;> simp [frame_exact, enters]
  · rw [add_sub_add_comm]; exact norm_add_le _ _
  · rw [sub_sub_sub_comm]; exact norm_sub_le _ _
  · have e : (x : ℂ) * z 3 + z 0 - (q : ℂ) * z 5 - ((x : ℂ) * w 3 + w 0 - (q : ℂ) * w 5) =
        (x : ℂ) * (z 3 - w 3) + (z 0 - w 0) - (q : ℂ) * (z 5 - w 5) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le ((x : ℂ) * (z 3 - w 3)) (z 0 - w 0)
    have := px 3; have := pq 5
    linarith
  · have e : (x : ℂ) * z 6 - (q : ℂ) * z 8 - ((x : ℂ) * w 6 - (q : ℂ) * w 8) =
        (x : ℂ) * (z 6 - w 6) - (q : ℂ) * (z 8 - w 8) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := px 6; have := pq 8
    linarith
  · have e : z 10 - (x : ℂ) * z 6 - (w 10 - (x : ℂ) * w 6) = (z 10 - w 10) - (x : ℂ) * (z 6 - w 6) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := px 6
    linarith
  · have e : z 11 + z 0 + (x : ℂ) * z 3 - (w 11 + w 0 + (x : ℂ) * w 3) =
        (z 11 - w 11) + (z 0 - w 0) + (x : ℂ) * (z 3 - w 3) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (z 11 - w 11) (z 0 - w 0)
    have := px 3
    linarith

/-- A sum of one, two or three radii: it is finite only if all are, and then loses at most `(1 - u)^2`. -/
private lemma radius_sum_low (M : ArithModel) {e : Fin 16 → Float64Val} (nn : ∀ s, NonNegOrInf (e s)) (c : Fin 9) :
    NonNegOrInf (radius_sum M e c) ∧ ((radius_sum M e c).IsFin →
      (∀ s ∈ enters c, (e s).IsFin) ∧
      (1 - u) ^ 2 * ((enters c).map fun s => (e s).val).sum ≤ (radius_sum M e c).val) := by
  have u0 := u_nonneg
  have u1 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have sq1 : (1 - u) ^ 2 ≤ 1 := one_sub_u_pow_le_one 2
  have sq2 : (1 - u) ^ 2 ≤ 1 - u := by
    have := one_sub_u_pow_anti (show 1 ≤ 2 by norm_num)
    rwa [pow_one] at this
  have one : ∀ s, NonNegOrInf (e s) ∧ ((e s).IsFin → (e s).IsFin ∧ (1 - u) ^ 2 * (e s).val ≤ (e s).val) :=
    fun s => ⟨nn s, fun f => ⟨f, mul_le_of_le_one_left ((nn s).2 f) sq1⟩⟩
  have two : ∀ a b, NonNegOrInf (M.add_rn (e a) (e b)) ∧ ((M.add_rn (e a) (e b)).IsFin →
      ((e a).IsFin ∧ (e b).IsFin) ∧ (1 - u) ^ 2 * ((e a).val + (e b).val) ≤ (M.add_rn (e a) (e b)).val) := by
    intro a b
    refine ⟨nonNegOrInf_add_rn M (nn a) (nn b), fun f => ?_⟩
    obtain ⟨fa, fb⟩ := add_rn_isFin_args M f
    have h0 := add_nonneg ((nn a).2 fa) ((nn b).2 fb)
    exact ⟨⟨fa, fb⟩, (mul_le_mul_of_nonneg_right sq2 h0).trans (one_sub_mul_le_add_rn M f h0)⟩
  have three : ∀ a b d, NonNegOrInf (M.add_rn (M.add_rn (e a) (e b)) (e d)) ∧
      ((M.add_rn (M.add_rn (e a) (e b)) (e d)).IsFin → ((e a).IsFin ∧ (e b).IsFin ∧ (e d).IsFin) ∧
        (1 - u) ^ 2 * ((e a).val + ((e b).val + (e d).val)) ≤ (M.add_rn (M.add_rn (e a) (e b)) (e d)).val) := by
    intro a b d
    have ab := nonNegOrInf_add_rn M (nn a) (nn b)
    refine ⟨nonNegOrInf_add_rn M ab (nn d), fun f => ?_⟩
    obtain ⟨fab, fd⟩ := add_rn_isFin_args M f
    obtain ⟨fa, fb⟩ := add_rn_isFin_args M fab
    have hd := (nn d).2 fd
    have h1 := one_sub_mul_le_add_rn M fab (add_nonneg ((nn a).2 fa) ((nn b).2 fb))
    have h2 := one_sub_mul_le_add_rn M f (add_nonneg (ab.2 fab) hd)
    refine ⟨⟨fa, fb, fd⟩, le_trans ?_ h2⟩
    have h3 : (1 - u) * ((e d).val) ≤ (e d).val := mul_le_of_le_one_left hd one_sub_u_le_one
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h3) u1
    refine le_trans (le_of_eq ?_) h4
    ring
  fin_cases c <;> simp [radius_sum, enters]
  · exact one 1
  · exact one 4
  · exact one 7
  · exact two 2 3
  · exact two 15 6
  · exact three 3 0 5
  · exact two 6 8
  · exact two 10 6
  · exact three 11 0 3

/-- `gradient_frame`. Assumed: `x̂`, `q̂` are the high words of the balls of `x` and `q = 1 - x^2`; the radii are not
negative; where `mid` and `rad` are finite, the exact component `z` is within `rad + 2^-1072` of `mid`.
Then, for each of the nine components:
1. the radius is never negative and never `-∞`;
2. if `frame` and `radii` are finite, then all numbers that enter the component are finite, and
   `|f - frame| ≤ radii + 2^-1070`. -/
theorem gradient_frame.contract (M : ArithModel) {mid : Fin 16 → ComplexF} {rad : Fin 16 → Float64Val}
    {xh qh : Float64Val} {z : Fin 16 → ℂ} {x q : ℝ}
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (q_def : q = 1 - x ^ 2)
    -- `node_symbols` (`orbit/box.py:97-104`), `node_ball` (`orbit/cell_grid.py:208-249`); radius dropped, L4.
    (hx : |xh.val - x| ≤ 101 / 100 * u * x) (hq : |qh.val - q| ≤ 101 / 100 * u * q)
    -- `amplitudes.contract`, conclusion 1.
    (rad_nonneg : ∀ s, NonNegOrInf (rad s))
    -- `amplitudes.contract`, conclusion 2, or `centre_amplitudes` (page `norms.md`).
    (encloses : ∀ s, (mid s).IsFin → (rad s).IsFin → ‖z s - (mid s).val‖ ≤ (rad s).val + 2 ^ (-1072 : ℤ))
    {frame : Fin 9 → ComplexF} {radii : Fin 9 → Float64Val}
    (out : (frame, radii) ∈ gradient_frame M mid rad xh qh) :
    (∀ c, NonNegOrInf (radii c)) ∧
    (∀ c, (frame c).IsFin → (radii c).IsFin →
      (∀ s ∈ enters c, (mid s).IsFin ∧ (rad s).IsFin) ∧
      ‖frame_exact z x q c - (frame c).val‖ ≤ (radii c).val + 2 ^ (-1070 : ℤ)) := by
  unfold gradient_frame at out
  obtain ⟨μ, hμ, out⟩ := Prog.mem_bind.1 out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu : u = 1 / 9007199254740992 := by rw [u_eq]; norm_num
  have q0 : 0 ≤ q := by rw [q_def]; nlinarith
  have q1 : q ≤ 1 := by rw [q_def]; nlinarith [sq_nonneg x]
  set e : Fin 16 → Float64Val := fun s => M.add_rn (rad s) (M.mul_rn (lit M (8 * u)) (μ s)) with he
  set UPv := M.add_rn (lit M 1) (lit M (1 / 10 ^ 9)) with hUP
  -- the two constants
  have big : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → |c| ≤ omegaMax := fun c c0 c1 => by
    rw [abs_of_nonneg c0]; exact c1.trans one_le_omegaMax
  have u8 : (8 : ℝ) * u = 2 ^ (-50 : ℤ) := by rw [u_eq]; norm_num
  have eight : (lit M (8 * u)).IsFin ∧ (lit M (8 * u)).val = 8 * u := by
    have h := lit_val M (x := 8 * u) (big _ (by positivity) (by rw [u_eq]; norm_num))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [u8]; exact rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))
  have eight_nn : NonNegOrInf (lit M (8 * u)) :=
    nonNegOrInf_of_fin eight.1 (by rw [eight.2]; positivity)
  have mu_nn : ∀ s, NonNegOrInf (μ s) := fun s => (hμ s).1
  have t_nn : ∀ s, NonNegOrInf (M.mul_rn (lit M (8 * u)) (μ s)) :=
    fun s => nonNegOrInf_mul_rn M eight_nn (mu_nn s)
  have e_nn : ∀ s, NonNegOrInf (e s) := fun s => nonNegOrInf_add_rn M (rad_nonneg s) (t_nn s)
  have one_lit : (lit M 1).IsFin ∧ (lit M 1).val = 1 := by
    have h := lit_val M (x := 1) (big _ zero_le_one le_rfl)
    exact ⟨h.1, h.2.trans (rn_one M)⟩
  have g9 := lit_val M (x := 1 / 10 ^ 9) (big _ (by positivity) (by norm_num))
  have g9low : (1 - u) * (1 / 10 ^ 9) ≤ M.rn (1 / 10 ^ 9) := by
    refine rn_ge_of_normal M ?_
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-30 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact h1.trans (by norm_num)
  have g9nn : 0 ≤ M.rn (1 / 10 ^ 9) := rn_nonneg M (by positivity)
  have UP_nn : NonNegOrInf UPv := nonNegOrInf_add_rn M
    (nonNegOrInf_of_fin one_lit.1 (by rw [one_lit.2]; norm_num))
    (nonNegOrInf_of_fin g9.1 (by rw [g9.2]; exact g9nn))
  have UP_low : UPv.IsFin → 1 + 10 ^ 6 * u ≤ UPv.val := by
    intro f
    rw [hUP, add_rn_val M (hUP ▸ f), one_lit.2, g9.2]
    have h := rn_ge_of_normal M (x := 1 + M.rn (1 / 10 ^ 9))
      (le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ 0 by norm_num)) (by norm_num))
        (le_add_of_nonneg_right g9nn))
    refine le_trans ?_ h
    have c : 1 + 10 ^ 6 * u ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 9)) := by rw [u_eq]; norm_num
    exact c.trans (mul_le_mul_of_nonneg_left (by linarith) one_sub_u_nonneg)
  -- one summand of a radius
  have summand : ∀ s, (e s).IsFin → (mid s).IsFin ∧ (rad s).IsFin ∧
      (1 - u) * (rad s).val + 78 / 10 * u * ‖(mid s).val‖ - 51 / 100 * etaMin ≤ (e s).val := by
    intro s f
    have f' : (M.add_rn (rad s) (M.mul_rn (lit M (8 * u)) (μ s))).IsFin := f
    obtain ⟨rfin, tfin⟩ := add_rn_isFin_args M f'
    obtain ⟨-, mfin⟩ := mul_rn_isFin_args M tfin
    obtain ⟨zfin, -, hi, lo⟩ := (hμ s).2 mfin
    refine ⟨zfin, rfin, ?_⟩
    set n := ‖(mid s).val‖ with hn
    have n0 : 0 ≤ n := norm_nonneg _
    have m0 : 0 ≤ (μ s).val := (mu_nn s).2 mfin
    have mlow : (1 - 5 * u) * n - 3 * etaMin ≤ (μ s).val := by
      rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) n with h | h
      · have := (abs_le.1 (hi h)).1
        linarith
      · have := (abs_le.1 (lo h)).1
        have : 0 ≤ 5 * u * n := mul_nonneg (mul_nonneg (by norm_num) u0) n0
        linarith
    have tv : (M.mul_rn (lit M (8 * u)) (μ s)).val = M.rn (8 * u * (μ s).val) := by
      rw [mul_rn_val M tfin, eight.2]
    have tlow : 8 * u * (μ s).val - u * (8 * u * (μ s).val) - etaMin / 2 ≤
        (M.mul_rn (lit M (8 * u)) (μ s)).val := by
      rw [tv]
      have := (abs_le.1 (abs_rn_sub_le_of_nonneg M (x := 8 * u * (μ s).val)
        (mul_nonneg (mul_nonneg (by norm_num) u0) m0))).1
      linarith
    have tlow' : 79 / 10 * u * n - 501 / 1000 * etaMin ≤ (M.mul_rn (lit M (8 * u)) (μ s)).val := by
      refine le_trans ?_ tlow
      have h := mul_le_mul_of_nonneg_left mlow (show 0 ≤ 8 * u * (1 - u) by
        exact mul_nonneg (mul_nonneg (by norm_num) u0) one_sub_u_nonneg)
      rw [hu] at h ⊢
      linarith
    have t0 : 0 ≤ (M.mul_rn (lit M (8 * u)) (μ s)).val := (t_nn s).2 tfin
    have r0 := (rad_nonneg s).2 rfin
    have h := one_sub_mul_le_add_rn M f' (add_nonneg r0 t0)
    refine le_trans ?_ h
    have h2 := mul_le_mul_of_nonneg_left tlow' (one_sub_u_nonneg)
    rw [hu] at h2 ⊢
    linarith
  refine ⟨fun c => nonNegOrInf_mul_rn M (radius_sum_low M e_nn c).1 UP_nn, fun c ffin rfin => ?_⟩
  obtain ⟨Sfin, UPfin⟩ := mul_rn_isFin_args M rfin
  obtain ⟨Snn, Slow⟩ := radius_sum_low M e_nn c
  obtain ⟨efin, Slow⟩ := Slow Sfin
  have hmid : ∀ s ∈ enters c, (mid s).IsFin := fun s hs => (summand s (efin s hs)).1
  have hrad : ∀ s ∈ enters c, (rad s).IsFin := fun s hs => (summand s (efin s hs)).2.1
  refine ⟨fun s hs => ⟨hmid s hs, hrad s hs⟩, ?_⟩
  obtain ⟨-, rounding⟩ := frame_err M (m := mid) x0 x1 q0 q1 hx hq c ffin
  have exact_part := frame_exact_diff z (fun s => (mid s).val) x0 x1 q0 q1 c
  -- the three sums over the entries of the component
  set l := enters c with hl
  set Rd := (l.map fun s => (rad s).val).sum with hRd
  set Mn := (l.map fun s => ‖(mid s).val‖).sum with hMn
  set E := (l.map fun s => (e s).val).sum with hE
  have len : l.length ≤ 3 := by rw [hl]; fin_cases c <;> simp [enters]
  have len' : (l.length : ℝ) ≤ 3 := by exact_mod_cast len
  have Mn0 : 0 ≤ Mn := List.sum_nonneg fun a ha => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha; exact norm_nonneg _
  have Rd0 : 0 ≤ Rd := List.sum_nonneg fun a ha => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha; exact (rad_nonneg s).2 (hrad s hs)
  have E0 : 0 ≤ E := List.sum_nonneg fun a ha => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha; exact (e_nn s).2 (efin s hs)
  have lists : ∀ t : List (Fin 16), (∀ s ∈ t, (e s).IsFin) →
      (1 - u) * (t.map fun s => (rad s).val).sum + 78 / 10 * u * (t.map fun s => ‖(mid s).val‖).sum
        - t.length * (51 / 100 * etaMin) ≤ (t.map fun s => (e s).val).sum := by
    intro t
    induction t with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      have h1 := (summand a (h a List.mem_cons_self)).2.2
      have h2 := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have Elow : (1 - u) * Rd + 78 / 10 * u * Mn - 153 / 100 * etaMin ≤ E := by
    have h := lists l efin
    have := mul_le_mul_of_nonneg_right len' (show 0 ≤ 51 / 100 * etaMin from mul_nonneg (by norm_num) e0)
    linarith
  have enc : (l.map fun s => ‖z s - (mid s).val‖).sum ≤ Rd + 12 * etaMin := by
    have q4 : (2 : ℝ) ^ (-1072 : ℤ) = 4 * etaMin := by
      rw [etaMin_eq, show (-1072 : ℤ) = 2 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
        show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
    have key : ∀ t : List (Fin 16), (∀ s ∈ t, (mid s).IsFin ∧ (rad s).IsFin) →
        (t.map fun s => ‖z s - (mid s).val‖).sum ≤
          (t.map fun s => (rad s).val).sum + t.length * (4 * etaMin) := by
      intro t
      induction t with
      | nil => intro _; simp
      | cons a t ih =>
        intro h
        have h1 := encloses a (h a List.mem_cons_self).1 (h a List.mem_cons_self).2
        rw [q4] at h1
        have h2 := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    have h := key l fun s hs => ⟨hmid s hs, hrad s hs⟩
    have := mul_le_mul_of_nonneg_right len' (show 0 ≤ 4 * etaMin from mul_nonneg (by norm_num) e0)
    linarith
  -- the radius
  have S0 : 0 ≤ (radius_sum M e c).val := Snn.2 Sfin
  have Rlow : Rd + 7 * u * Mn - 22 / 10 * etaMin ≤ (M.mul_rn (radius_sum M e c) UPv).val := by
    have up := UP_low UPfin
    have prod0 : 0 ≤ (radius_sum M e c).val * UPv.val := mul_nonneg S0 (UP_nn.2 UPfin)
    have h1 : (1 - u) * ((radius_sum M e c).val * UPv.val) - etaMin / 2 ≤
        (M.mul_rn (radius_sum M e c) UPv).val := by
      rw [mul_rn_val M rfin]
      have := (abs_le.1 (abs_rn_sub_le_of_nonneg M prod0)).1
      linarith
    set K : ℝ := (1 - u) * (1 + 10 ^ 6 * u) * (1 - u) ^ 2 with hK
    have K0 : 0 ≤ K := by
      rw [hK]; exact mul_nonneg (mul_nonneg one_sub_u_nonneg (by positivity)) (sq_nonneg _)
    have h2 : K * E ≤ (1 - u) * ((radius_sum M e c).val * UPv.val) := by
      have a := mul_le_mul Slow up (by positivity) S0
      have b := mul_le_mul_of_nonneg_left a (one_sub_u_nonneg)
      refine le_trans (le_of_eq ?_) b
      rw [hK]; ring
    have h3 := mul_le_mul_of_nonneg_left Elow K0
    have k1 : 1 ≤ K * (1 - u) := by rw [hK, u_eq]; norm_num
    have k2 : 7 ≤ K * (78 / 10) := by rw [hK, u_eq]; norm_num
    have k3 : K * (153 / 100) ≤ 17 / 10 := by rw [hK, u_eq]; norm_num
    have a1 := le_mul_of_one_le_left Rd0 k1
    have a2 := mul_le_mul_of_nonneg_right k2 (mul_nonneg u0 Mn0)
    have a3 := mul_le_mul_of_nonneg_right k3 e0
    linarith
  -- together
  have q16 : (2 : ℝ) ^ (-1070 : ℤ) = 16 * etaMin := by
    rw [etaMin_eq, show (-1070 : ℤ) = 4 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
      show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num]
  have tri := norm_sub_le_norm_sub_add_norm_sub (frame_exact z x q c)
    (frame_exact (fun s => (mid s).val) x q c) (frame_sum M mid xh qh c).val
  rw [norm_sub_rev (frame_exact (fun s => (mid s).val) x q c)] at tri
  have uMn := mul_nonneg u0 Mn0
  rw [q16]
  linarith

/-- The assumptions of `gradient_frame.contract` can hold: everything 0 at `x = 0`, `q = 1`. -/
example : ∃ (x q : ℝ) (xh qh : Float64Val) (mid : Fin 16 → ComplexF) (rad : Fin 16 → Float64Val) (z : Fin 16 → ℂ),
    0 ≤ x ∧ x ≤ 1 ∧ q = 1 - x ^ 2 ∧ |xh.val - x| ≤ 101 / 100 * u * x ∧ |qh.val - q| ≤ 101 / 100 * u * q ∧
    (∀ s, NonNegOrInf (rad s)) ∧
    (∀ s, (mid s).IsFin → (rad s).IsFin → ‖z s - (mid s).val‖ ≤ (rad s).val + 2 ^ (-1072 : ℤ)) := by
  refine ⟨0, 1, float64Zero, float64One, fun _ => (float64Zero, float64Zero), fun _ => float64Zero, fun _ => 0,
    le_rfl, zero_le_one, by norm_num, by simp [float64Zero, Float64Val.val], ?_, fun _ => nonNegOrInf_zero,
    fun _ _ _ => ?_⟩
  · have := u_nonneg
    simp only [float64One, Float64Val.val, sub_self, abs_zero]
    positivity
  · have e : ComplexF.val (float64Zero, float64Zero) = 0 := by
      apply Complex.ext <;> simp [ComplexF.val, float64Zero, Float64Val.val]
    rw [e]; simp only [sub_self, norm_zero, float64Zero, Float64Val.val, zero_add]
    positivity

/-! ## `prepare`, lines 269-275 and 278-282

Outside Lean: the options and the known answer test (lines 263-264), the grid, the plans, the shares, the dry run and
the tables. `bound` is the fraction of line 270 or 272; `t i` is the exact value of the left end `t_breaks[i]`. -/

open adjoint.norms_stage (npPow UP)

structure Prepared where
  kappa_bound : Float64Val
  R_m : ℚ

/-- `radii` of lines 280-281, as a set, and `R_m` of line 282. -/
def R_m_of {n : ℕ} (L0 : ℚ) (t : Fin n → ℚ) (chi_class : Fin n → ℕ) : ℚ :=
  if h : ((Finset.univ.filter fun i => chi_class i ≠ 0).image fun i => L0 * t i / (1 - t i)).Nonempty
  then ((Finset.univ.filter fun i => chi_class i ≠ 0).image fun i => L0 * t i / (1 - t i)).min' h
  else 10 ^ 30

/-- `adjoint.norms.prepare`. `float(bound)` of line 273 is the nearest double, and an error if there is none. A left end
`1` would divide by zero. -/
noncomputable def prepare (M : ArithModel) (chi : Bool) (bound L0 : ℚ) {n : ℕ} (t : Fin n → ℚ)
    (chi_class : Fin n → ℕ) : Prog Prepared := do
  Prog.require (lit M (bound : ℝ)).IsFin
  let kb := M.mul_rn (lit M (bound : ℝ)) (UP M)
  -- line 274
  Prog.require (kb.IsFin ∧ kb.val < (lit M (5 / 100)).val ∧ (chi = true ∨ kb.val = 0))
  Prog.require (∀ i, chi_class i ≠ 0 → t i ≠ 1)
  pure ⟨kb, R_m_of L0 t chi_class⟩

/-- `prepare`, conclusions 1 and 4 of the page. Assumed: the bound is `≥ 0` (a fraction of absolute values, line 272,
or the one of `norms_stage`), `L0 > 0`, and a left end of a cell of class `≠ 0` lies in `(0, 1)` (such a cell is not
the first one). If the call returns:
1. `kb` is a double with `0 ≤ kb < 0.05`; `bound ≤ kb` for `bound = 0` or `bound ≥ 2^-1022`, and always
   `bound ≤ kb + 2^-1074`; if `χ` is missing, `kb = 0`;
2. `R_m > 0`; every `R` with `0 ≤ R ≤ R_m` has `t = R/(R+L0)` not beyond the left end of any cell of class `≠ 0`
   (so `χ(R) = 0` there); and `R_m` is the radius of such a left end if there is a cell of class `≠ 0`. -/
theorem prepare.contract (M : ArithModel) (chi : Bool) (bound L0 : ℚ) {n : ℕ} (t : Fin n → ℚ)
    (chi_class : Fin n → ℕ) (bound0 : 0 ≤ bound) (L00 : 0 < L0)
    (inner : ∀ i, chi_class i ≠ 0 → 0 < t i ∧ t i < 1) (r : Prepared) (out : r ∈ prepare M chi bound L0 t chi_class) :
    (r.kappa_bound.IsFin ∧ 0 ≤ r.kappa_bound.val ∧ r.kappa_bound.val < 1 / 20 ∧
      (bound = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ (bound : ℝ) → (bound : ℝ) ≤ r.kappa_bound.val) ∧
      (bound : ℝ) ≤ r.kappa_bound.val + 2 ^ (-1074 : ℤ) ∧ (chi = true ∨ r.kappa_bound.val = 0)) ∧
    (0 < r.R_m ∧
      (∀ i, chi_class i ≠ 0 → ∀ R : ℚ, 0 ≤ R → R ≤ r.R_m → R / (R + L0) ≤ t i) ∧
      ((∃ i, chi_class i ≠ 0) → ∃ i, chi_class i ≠ 0 ∧ r.R_m = L0 * t i / (1 - t i))) := by
  obtain ⟨_, f, out⟩ := out
  obtain ⟨_, ⟨fk, small, hchi⟩, out⟩ := out
  obtain ⟨_, _, out⟩ := out
  obtain rfl := Prog.mem_pure.1 out
  have b0 : (0 : ℝ) ≤ (bound : ℝ) := by exact_mod_cast bound0
  have vb : (lit M (bound : ℝ)).val = M.rn (bound : ℝ) := roundRNVal_val M f
  have rb0 : 0 ≤ M.rn (bound : ℝ) := rn_nonneg M b0
  obtain ⟨-, hUP⟩ := UP_low M
  have UP1 : 1 ≤ (UP M).val := le_trans (by norm_num) hUP
  have vk : (M.mul_rn (lit M (bound : ℝ)) (UP M)).val = M.rn (M.rn (bound : ℝ) * (UP M).val) := by
    rw [mul_rn_val M fk, vb]
  have above : M.rn (bound : ℝ) ≤ (M.mul_rn (lit M (bound : ℝ)) (UP M)).val := by
    have h := rn_mono M (le_mul_of_one_le_right rb0 UP1)
    rwa [rn_of_unbounded M (M.rn_mem _), ← vk] at h
  have k0 := rb0.trans above
  refine ⟨⟨fk, k0, ?_, ?_, ?_, hchi⟩, ?_⟩
  · by_contra h
    rw [not_lt] at h
    obtain ⟨g, v5⟩ := lit_small M (x := 5 / 100) (by norm_num) (le_trans (by norm_num : (5 : ℝ) / 100 ≤ 1)
      (one_le_zpow₀ one_le_two (by norm_num)))
    have h' := rn_mono M (show (5 : ℝ) / 100 ≤ (M.mul_rn (lit M (bound : ℝ)) (UP M)).val by
      linarith)
    rw [rn_of_unbounded M (isFloat64Unbounded_val fk), ← v5] at h'
    exact absurd small (not_lt.2 h')
  · rintro (h | h)
    · rw [h] at k0 ⊢; simpa using k0
    · have u0 := u_nonneg
      have half : etaMin / 2 ≤ u * (bound : ℝ) := by
        have e : etaMin / 2 = u * (2 : ℝ) ^ (-1022 : ℤ) := by
          rw [etaMin_eq, u_eq, show (-1074 : ℤ) = -53 + -1022 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
            zpow_add₀ (two_ne_zero' ℝ), zpow_one,
            show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; rfl]
          ring
        rw [e]; exact mul_le_mul_of_nonneg_left h u0
      have a : (1 - 2 * u) * (bound : ℝ) ≤ M.rn (bound : ℝ) := by
        have := rn_ge M b0
        linarith
      have u2 : (0 : ℝ) ≤ 1 - 2 * u := by rw [u_eq]; norm_num
      have m := fin_mul_low M fk (x := (1 - 2 * u) * (bound : ℝ)) (y := 1 + 9 / 10 ^ 10)
        (mul_nonneg u2 b0) (by norm_num) (by rw [vb]; exact a) hUP
      have k : 1 + u ≤ (1 - u) * ((1 - 2 * u) * (1 + 9 / 10 ^ 10)) := by rw [u_eq]; norm_num
      have c := mul_le_mul_of_nonneg_right k b0
      have ex : (1 - u) * ((1 - 2 * u) * (bound : ℝ) * (1 + 9 / 10 ^ 10)) =
          (1 - u) * ((1 - 2 * u) * (1 + 9 / 10 ^ 10)) * (bound : ℝ) := by ring
      have := m.1
      linarith
  · rw [← etaMin_eq]
    rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) (bound : ℝ) with h | h
    swap
    · have a := abs_rn_sub_le_of_nonneg M b0
      have c : u * (bound : ℝ) ≤ etaMin / 2 := by
        have e : etaMin / 2 = u * (2 : ℝ) ^ (-1022 : ℤ) := by
          rw [etaMin_eq, u_eq, show (-1074 : ℤ) = -53 + -1022 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
            zpow_add₀ (two_ne_zero' ℝ), zpow_one,
            show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; rfl]
          ring
        rw [e]; exact mul_le_mul_of_nonneg_left h.le u_nonneg
      have := (abs_le.1 a).1
      linarith
    · have u0 := u_nonneg
      have half : etaMin / 2 ≤ u * (bound : ℝ) := by
        have e : etaMin / 2 = u * (2 : ℝ) ^ (-1022 : ℤ) := by
          rw [etaMin_eq, u_eq, show (-1074 : ℤ) = -53 + -1022 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
            zpow_add₀ (two_ne_zero' ℝ), zpow_one,
            show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; rfl]
          ring
        rw [e]; exact mul_le_mul_of_nonneg_left h u0
      have a : (1 - 2 * u) * (bound : ℝ) ≤ M.rn (bound : ℝ) := by
        have := rn_ge M b0
        linarith
      have u2 : (0 : ℝ) ≤ 1 - 2 * u := by rw [u_eq]; norm_num
      have m := fin_mul_low M fk (x := (1 - 2 * u) * (bound : ℝ)) (y := 1 + 9 / 10 ^ 10)
        (mul_nonneg u2 b0) (by norm_num) (by rw [vb]; exact a) hUP
      have k : 1 + u ≤ (1 - u) * ((1 - 2 * u) * (1 + 9 / 10 ^ 10)) := by rw [u_eq]; norm_num
      have c := mul_le_mul_of_nonneg_right k b0
      have ex : (1 - u) * ((1 - 2 * u) * (bound : ℝ) * (1 + 9 / 10 ^ 10)) =
          (1 - u) * ((1 - 2 * u) * (1 + 9 / 10 ^ 10)) * (bound : ℝ) := by ring
      have := m.1
      have := etaMin_nonneg
      linarith
  -- `R_m`
  have pos : ∀ i, chi_class i ≠ 0 → 0 < L0 * t i / (1 - t i) := fun i h =>
    div_pos (mul_pos L00 (inner i h).1) (sub_pos.2 (inner i h).2)
  have mem : ∀ i, chi_class i ≠ 0 →
      L0 * t i / (1 - t i) ∈ (Finset.univ.filter fun i => chi_class i ≠ 0).image fun i => L0 * t i / (1 - t i) :=
    fun i h => Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have attained : ∀ h : ((Finset.univ.filter fun i => chi_class i ≠ 0).image
      fun i => L0 * t i / (1 - t i)).Nonempty, ∃ i, chi_class i ≠ 0 ∧ R_m_of L0 t chi_class = L0 * t i / (1 - t i) := by
    intro h
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 (Finset.min'_mem _ h)
    refine ⟨i, (Finset.mem_filter.1 hi).2, ?_⟩
    rw [R_m_of, dif_pos h, e]
  refine ⟨?_, ?_, ?_⟩
  · show 0 < R_m_of L0 t chi_class
    by_cases h : ((Finset.univ.filter fun i => chi_class i ≠ 0).image fun i => L0 * t i / (1 - t i)).Nonempty
    · obtain ⟨i, hi, e⟩ := attained h
      rw [e]; exact pos i hi
    · rw [R_m_of, dif_neg h]; positivity
  · intro i hi R R0 hR
    have le : R_m_of L0 t chi_class ≤ L0 * t i / (1 - t i) := by
      rw [R_m_of, dif_pos ⟨_, mem i hi⟩]
      exact Finset.min'_le _ _ (mem i hi)
    have h := (le_div_iff₀ (sub_pos.2 (inner i hi).2)).1 (hR.trans le)
    rw [div_le_iff₀ (by linarith)]
    have ex : R * (1 - t i) = R - R * t i := by ring
    have ex2 : t i * (R + L0) = R * t i + L0 * t i := by ring
    linarith
  · rintro ⟨i, hi⟩
    exact attained ⟨_, mem i hi⟩

theorem prepare.exists_result (M : ArithModel) (chi : Bool) (bound L0 : ℚ) {n : ℕ} (t : Fin n → ℚ)
    (chi_class : Fin n → ℕ) (f : (lit M (bound : ℝ)).IsFin)
    (kb : (M.mul_rn (lit M (bound : ℝ)) (UP M)).IsFin ∧
      (M.mul_rn (lit M (bound : ℝ)) (UP M)).val < (lit M (5 / 100)).val ∧
      (chi = true ∨ (M.mul_rn (lit M (bound : ℝ)) (UP M)).val = 0))
    (ht : ∀ i, chi_class i ≠ 0 → t i ≠ 1) : ∃ r, r ∈ prepare M chi bound L0 t chi_class :=
  ⟨_, (), f, (), kb, (), ht, rfl⟩

/-- The assumptions of `prepare.contract` can hold, and the call returns: bound 0, one cell of class 1 at `t = 1/2`. -/
example (M : ArithModel) : ∃ (r : Prepared), r ∈ prepare M true 0 10 (fun _ : Fin 1 => 1 / 2) (fun _ => 1) := by
  have z : lit M ((0 : ℚ) : ℝ) = float64Zero := by
    have big : (0 : ℝ) ≤ 2 ^ (400 : ℤ) := zpow_nonneg zero_le_two _
    obtain ⟨f, v⟩ := lit_small M (x := 0) le_rfl big
    rw [Rat.cast_zero]
    exact eq_of_isFin_val f trivial (by rw [v, rn_zero]; rfl)
  have m : M.mul_rn float64Zero (UP M) = float64Zero := mul_rn_zero_left M (UP_low M).1
  refine prepare.exists_result M true 0 10 _ _ (by rw [z]; trivial) ?_ (fun _ _ => by norm_num)
  rw [z, m]
  refine ⟨trivial, ?_, Or.inl rfl⟩
  obtain ⟨f, v⟩ := lit_small M (x := 5 / 100) (by norm_num) (le_trans (by norm_num : (5 : ℝ) / 100 ≤ 1)
    (one_le_zpow₀ one_le_two (by norm_num)))
  have low : (2 : ℝ) ^ (-5 : ℤ) ≤ M.rn (5 / 100) := by
    have h := rn_mono M (show (2 : ℝ) ^ (-5 : ℤ) ≤ 5 / 100 by norm_num)
    rwa [rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))] at h
  rw [val_float64Zero, v]
  exact lt_of_lt_of_le (zpow_pos two_pos _) low

/-! ## `evaluate`, lines 316-317 and 322

Outside Lean: the loop over the busy cells with its new attempts, the call of `cell_norms`, the rows of `tangent_l3`
and the dictionary. -/

/-- The entries of the six arrays of `SUMS`: `nz` adjoints, `nb` forces, `n` directions, `K` keys. -/
abbrev Entry (nz nb n K : ℕ) := (Fin (nz + nb) ⊕ Fin (nz + nb)) ⊕ (Fin nz ⊕ Fin n) ⊕ (Unit ⊕ Fin K)

/-- `adjoint.norms.evaluate`: `S` is the sum of the arrays of the busy cells, one after the other (`S1 c` for the cell
`c`), here a sum in some order; `R_m` is `float(R_m) * (1 - 1e-12)`. -/
noncomputable def evaluate (M : ArithModel) {m : ℕ} {E : Type} (S1 : Fin m → E → Float64Val) (R_m : ℚ) :
    Prog ((E → Float64Val) × Float64Val) := do
  let S ← Prog.each fun e => Assume.torch.sum M fun c => S1 c e
  Prog.require (lit M (R_m : ℝ)).IsFin
  pure (S, M.mul_rn (lit M (R_m : ℝ)) (M.sub_rn (lit M 1) (lit M (1 / 10 ^ 12))))

/-- `evaluate`, conclusions 1 and 4 of the page. Assumed: at most `10^5` cells and `0.01 ≤ R_m ≤ 10^30`. Then:
1. if the entries `e` of all cells are numbers `≥ 0` or `+∞`, so is `S e`, and a finite `S e` comes from finite
   entries with `∑ S1 ≤ S e (1 + 2·10^-11)`;
2. `R_m` as a double is finite, `> 0` and at most `(1 - 9·10^-13) R_m`. -/
theorem evaluate.contract (M : ArithModel) {m : ℕ} (hm : m ≤ 100000) {E : Type} (S1 : Fin m → E → Float64Val)
    (R_m : ℚ) (low : (1 : ℝ) / 100 ≤ (R_m : ℝ)) (high : (R_m : ℝ) ≤ 10 ^ 30)
    (r : (E → Float64Val) × Float64Val) (out : r ∈ evaluate M S1 R_m) :
    (∀ e, (∀ c, NonNegOrInf (S1 c e)) → NonNegOrInf (r.1 e) ∧
      ((r.1 e).IsFin → (∀ c, (S1 c e).IsFin) ∧ ∑ c, (S1 c e).val ≤ (r.1 e).val * (1 + 2 / 10 ^ 11))) ∧
    (r.2.IsFin ∧ 0 < r.2.val ∧ r.2.val ≤ (1 - 9 / 10 ^ 13) * (R_m : ℝ)) := by
  obtain ⟨S, hS, out⟩ := out
  obtain ⟨_, f, out⟩ := out
  obtain rfl := Prog.mem_pure.1 out
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  refine ⟨fun e nn => ?_, ?_⟩
  · obtain ⟨sn, sl⟩ := Assume.torch.sum_lower M (hS e) nn
    refine ⟨sn, fun fs => ?_⟩
    obtain ⟨fin, sl⟩ := sl fs
    refine ⟨fin, ?_⟩
    have X0 : 0 ≤ ∑ c, (S1 c e).val := Finset.sum_nonneg fun c _ => (nn c).2 (fin c)
    have shrink : 1 - 100000 * u ≤ (1 - u) ^ (m - 1) := by
      refine le_trans ?_ (bernoulli_one_sub_u _)
      have h : ((m - 1 : ℕ) : ℝ) ≤ 100000 := by exact_mod_cast le_trans (Nat.sub_le _ _) hm
      have := mul_le_mul_of_nonneg_right h u0
      linarith
    have a := (mul_le_mul_of_nonneg_right shrink X0).trans sl
    have k : 1 ≤ (1 - 100000 * u) * (1 + 2 / 10 ^ 11) := by rw [u_eq]; norm_num
    have b := mul_le_mul_of_nonneg_right k X0
    have c := mul_le_mul_of_nonneg_right a (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 11 by norm_num)
    have ex : (1 - 100000 * u) * (∑ c, (S1 c e).val) * (1 + 2 / 10 ^ 11) =
        (1 - 100000 * u) * (1 + 2 / 10 ^ 11) * ∑ c, (S1 c e).val := by ring
    simp only
    linarith
  · have R0 : (0 : ℝ) ≤ (R_m : ℝ) := le_trans (by norm_num) low
    have vR : (lit M (R_m : ℝ)).val = M.rn (R_m : ℝ) := roundRNVal_val M f
    have e20 : etaMin ≤ 1 / 10 ^ 40 := by
      have a : etaMin ≤ (2 : ℝ) ^ (-140 : ℤ) := by
        rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact a.trans (by norm_num)
    have big : (1 : ℝ) ≤ 2 ^ (400 : ℤ) := by
      have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (0 : ℤ) ≤ 400 by norm_num)
      rwa [zpow_zero] at this
    obtain ⟨f1, v1⟩ := lit_small M zero_le_one big
    obtain ⟨f2, v2⟩ := lit_small M (x := 1 / 10 ^ 12) (by norm_num) (le_trans (by norm_num) big)
    rw [rn_one] at v1
    set d := M.rn (1 / 10 ^ 12) with hd
    have dl : 999999 / 10 ^ 18 ≤ d := by
      have h := rn_ge M (x := 1 / 10 ^ 12) (by norm_num)
      have k : 999999 / 10 ^ 18 + 1 / 10 ^ 40 ≤ (1 - u) * (1 / 10 ^ 12) := by rw [u_eq]; norm_num
      linarith
    have du : d ≤ 1 / 10 ^ 11 := by
      have h := rn_le M (x := 1 / 10 ^ 12) (by norm_num)
      have k : (1 + u) * (1 / 10 ^ 12) + 1 / 10 ^ 40 ≤ 1 / 10 ^ 11 := by rw [u_eq]; norm_num
      linarith
    have diff0 : (0 : ℝ) ≤ 1 - d := by
      have : (1 : ℝ) / 10 ^ 11 ≤ 1 := by norm_num
      linarith
    have diff1 : 1 - d ≤ 1 := by
      have : (0 : ℝ) ≤ 999999 / 10 ^ 18 := by norm_num
      linarith
    have one : IsFloat64Unbounded (1 : ℝ) := isFloat64Unbounded_one
    have c0 : 0 ≤ M.rn (1 - d) := rn_nonneg M diff0
    have c1 : M.rn (1 - d) ≤ 1 := by
      have h := rn_mono M diff1
      rwa [rn_one] at h
    have fc : (M.sub_rn (lit M 1) (lit M (1 / 10 ^ 12))).IsFin := by
      refine (sub_rn_isFin_iff M).2 ⟨f1, f2, ?_⟩
      rw [v1, v2, abs_of_nonneg c0]
      exact c1.trans one_le_omegaMax
    have vc : (M.sub_rn (lit M 1) (lit M (1 / 10 ^ 12))).val = M.rn (1 - d) := by
      rw [sub_rn_val M fc, v1, v2]
    have cu : M.rn (1 - d) ≤ 1 - 99 / 10 ^ 14 := by
      have h := rn_le M diff0
      have k : (1 + u) * (1 - 999999 / 10 ^ 18) + 1 / 10 ^ 40 ≤ 1 - 99 / 10 ^ 14 := by rw [u_eq]; norm_num
      have m := mul_le_mul_of_nonneg_left (show 1 - d ≤ 1 - 999999 / 10 ^ 18 by linarith)
        (show (0 : ℝ) ≤ 1 + u by linarith)
      linarith
    have cl : 99 / 100 ≤ M.rn (1 - d) := by
      have h := rn_ge M diff0
      have k : 99 / 100 + 1 / 10 ^ 40 ≤ (1 - u) * (1 - 1 / 10 ^ 11) := by rw [u_eq]; norm_num
      have m := mul_le_mul_of_nonneg_left (show 1 - 1 / 10 ^ 11 ≤ 1 - d by linarith) one_sub_u_nonneg
      linarith
    have Ru : M.rn (R_m : ℝ) ≤ (1 + 2 * u) * (R_m : ℝ) := by
      have h := rn_le M R0
      have a : etaMin / 2 ≤ u * (R_m : ℝ) := by
        have k : (1 : ℝ) / 10 ^ 40 ≤ u * (1 / 100) := by rw [u_eq]; norm_num
        have m := mul_le_mul_of_nonneg_left low u0
        linarith
      linarith
    have Rl : 1 / 200 ≤ M.rn (R_m : ℝ) := by
      have h := rn_ge M R0
      have k : 1 / 200 + 1 / 10 ^ 40 ≤ (1 - u) * (1 / 100) := by rw [u_eq]; norm_num
      have m := mul_le_mul_of_nonneg_left low one_sub_u_nonneg
      linarith
    have R'0 : 0 ≤ M.rn (R_m : ℝ) := le_trans (by norm_num) Rl
    have p0 : 0 ≤ M.rn (R_m : ℝ) * M.rn (1 - d) := mul_nonneg R'0 c0
    have p1 : M.rn (R_m : ℝ) * M.rn (1 - d) ≤ (1 + 2 * u) * (R_m : ℝ) * (1 - 99 / 10 ^ 14) :=
      mul_le_mul Ru cu c0 (mul_nonneg (by linarith) R0)
    have pu : M.rn (R_m : ℝ) * M.rn (1 - d) ≤ 2 ^ (400 : ℤ) := by
      have a : M.rn (R_m : ℝ) * M.rn (1 - d) ≤ M.rn (R_m : ℝ) := mul_le_of_le_one_right R'0 c1
      have k : (1 + 2 * u) * (10 ^ 30 : ℝ) ≤ 2 ^ (400 : ℤ) := by
        have k' : (1 + 2 * u) * (10 ^ 30 : ℝ) ≤ 10 ^ 100 := by rw [u_eq]; norm_num
        exact k'.trans big400
      have m := mul_le_mul_of_nonneg_left high (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
      exact a.trans (Ru.trans (m.trans k))
    have fm : (M.mul_rn (lit M (R_m : ℝ)) (M.sub_rn (lit M 1) (lit M (1 / 10 ^ 12)))).IsFin := by
      refine (mul_rn_isFin_iff M).2 ⟨f, fc, ?_⟩
      rw [vR, vc, abs_of_nonneg (rn_nonneg M p0)]
      have h := rn_mono M pu
      rw [rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))] at h
      exact h.trans (two_zpow_le_omegaMax (by norm_num))
    have vm : (M.mul_rn (lit M (R_m : ℝ)) (M.sub_rn (lit M 1) (lit M (1 / 10 ^ 12)))).val =
        M.rn (M.rn (R_m : ℝ) * M.rn (1 - d)) := by rw [mul_rn_val M fm, vR, vc]
    refine ⟨fm, ?_, ?_⟩ <;> simp only <;> rw [vm]
    · have h := rn_ge M p0
      have a : 1 / 200 * (99 / 100) ≤ M.rn (R_m : ℝ) * M.rn (1 - d) := mul_le_mul Rl cl (by norm_num) R'0
      have b := mul_le_mul_of_nonneg_left a one_sub_u_nonneg
      have k : (1 : ℝ) / 10 ^ 40 < (1 - u) * (1 / 200 * (99 / 100)) := by rw [u_eq]; norm_num
      linarith
    · have h := rn_le M p0
      have m := mul_le_mul_of_nonneg_left p1 (show (0 : ℝ) ≤ 1 + u by linarith)
      have k : (1 + u) * ((1 + 2 * u) * (1 - 99 / 10 ^ 14)) + 1 / 10 ^ 30 ≤ 1 - 9 / 10 ^ 13 := by
        rw [u_eq]; norm_num
      have a : etaMin / 2 ≤ 1 / 10 ^ 30 * (R_m : ℝ) := by
        have k : (1 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 30 * (1 / 100) := by norm_num
        have m := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ 1 / 10 ^ 30 by norm_num)
        linarith
      have c := mul_le_mul_of_nonneg_right k R0
      have ex : (1 + u) * ((1 + 2 * u) * (R_m : ℝ) * (1 - 99 / 10 ^ 14)) =
          (1 + u) * ((1 + 2 * u) * (1 - 99 / 10 ^ 14)) * (R_m : ℝ) := by ring
      have ex2 : ((1 + u) * ((1 + 2 * u) * (1 - 99 / 10 ^ 14)) + 1 / 10 ^ 30) * (R_m : ℝ) =
          (1 + u) * ((1 + 2 * u) * (1 - 99 / 10 ^ 14)) * (R_m : ℝ) + 1 / 10 ^ 30 * (R_m : ℝ) := by ring
      linarith

theorem evaluate.exists_result (M : ArithModel) {m : ℕ} {E : Type} (S1 : Fin m → E → Float64Val) (R_m : ℚ)
    (f : (lit M (R_m : ℝ)).IsFin) : ∃ r, r ∈ evaluate M S1 R_m := by
  refine Prog.exists_bind (Prog.exists_each fun e => Assume.torch.exists_sum M _) fun S _ => ?_
  exact ⟨_, (), f, rfl⟩

/-- The assumptions of `evaluate.contract` can hold, and the call returns: no cell, `R_m = 1`. -/
example (M : ArithModel) : ∃ r, r ∈ evaluate M (m := 0) (E := Unit) (fun c => c.elim0) 1 := by
  refine evaluate.exists_result M _ 1 ?_
  have big : (1 : ℝ) ≤ 2 ^ (400 : ℤ) := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (0 : ℤ) ≤ 400 by norm_num)
    rwa [zpow_zero] at this
  rw [Rat.cast_one]
  exact (lit_small M zero_le_one big).1

/-! ## `norm_bounds`, lines 331-383

Outside Lean: the tests that the parts fit together (`cover`, `agrees`), and the mathematics of the norms: that the
sums bound integrals over the cells, and that the exact numbers below bound the norms of the table of the page. The
pows of the C library and of NumPy are `npPow` (relative error at most `10^-8`); the sums of NumPy are sums in some
order. -/

/-- The entry `j` of `zeta_sq`, `zeta_sup_sq`, `zeta_cube`, `grad_cube`, `box_cube`, `centre_fourth`. -/
def zsq {nz nb n K : ℕ} (j : Fin (nz + nb)) : Entry nz nb n K := .inl (.inl j)
def zsup {nz nb n K : ℕ} (j : Fin (nz + nb)) : Entry nz nb n K := .inl (.inr j)
def zcube {nz nb n K : ℕ} (j : Fin nz) : Entry nz nb n K := .inr (.inl (.inl j))
def gcube {nz nb n K : ℕ} (i : Fin n) : Entry nz nb n K := .inr (.inl (.inr i))
def bcube {nz nb n K : ℕ} : Entry nz nb n K := .inr (.inr (.inl ()))
def fourth {nz nb n K : ℕ} (k : Fin K) : Entry nz nb n K := .inr (.inr (.inr k))

/-- The eight entries of the result. -/
structure Bounds (nz nb n : ℕ) where
  zeta_L2 : Fin nz → Float64Val
  zeta_L2_sup : Fin nz → Float64Val
  zeta_L3_sup : Fin nz → Float64Val
  beta : Float64Val
  b_L2 : Fin nb → Float64Val
  T3 : Fin n → Float64Val
  g3 : Float64Val
  far : Float64Val

/-- `pair` of line 371: 1 for the key 0, else 2. -/
def pair (k : ℤ × ℤ) : ℕ := if k = (0, 0) then 1 else 2

/-- `4 * math.pi * sum * (1 + 1e-6)`, line 355, after the sum. -/
noncomputable def scaled (M : ArithModel) (total : Float64Val) : Float64Val :=
  M.mul_rn (M.mul_rn (M.mul_rn (lit M 4) (lit M Real.pi)) total) (M.add_rn (lit M 1) (lit M (1 / 10 ^ 6)))

/-- `adjoint.norms.norm_bounds`. `parts p` are the sums of the part `p`, `kb` and `R_m` the two doubles of the parts,
`partner k` the place of the key `(b, a)` for the key `k = (a, b)` (line 364 tests that it is there). The powers of
Python floats (lines 361, 362) raise instead of giving `inf`. -/
noncomputable def norm_bounds (M : ArithModel) {P nz nb n K : ℕ} (parts : Fin P → Entry nz nb n K → Float64Val)
    (kb R_m : Float64Val) (keys : Fin K → ℤ × ℤ) (partner : Fin K → Fin K) : Prog (Bounds nz nb n) := do
  -- line 353
  Prog.require (∀ p e, (parts p e).IsFin ∧ 0 ≤ (parts p e).val)
  -- line 355
  let S ← Prog.each fun e => (do
    let total ← Assume.torch.sum M fun p => parts p e
    pure (scaled M total) : Prog Float64Val)
  -- line 356
  Prog.require (∀ e, (S e).IsFin ∧ 0 ≤ (S e).val)
  -- lines 361-362
  let p3 ← npPow R_m 3
  Prog.require p3.IsFin
  let H0 ← npPow (M.div_rn (M.mul_rn (lit M 4) (lit M Real.pi)) (M.mul_rn (lit M 3) p3)) (lit M (1 / 12)).val
  let p12 ← npPow (lit M 3) 12
  Prog.require p12.IsFin
  let c ← npPow (M.div_rn (lit M (479001600 : ℕ)) p12) (lit M (1 / 12)).val
  let H1 := M.mul_rn H0 c
  -- lines 364-370
  Prog.require (∀ k, (keys k).1 + (keys k).2 ≠ 0 → keys (partner k) = ((keys k).2, (keys k).1))
  let X ← Prog.each fun k => npPow (if (keys k).1 + (keys k).2 ≠ 0 then
    M.div_rn (M.add_rn (S (fourth k)) (S (fourth (partner k)))) (lit M 2) else S (fourth k)) (1 / 4)
  -- lines 371-373
  let total ← Assume.torch.sum M fun k => M.mul_rn (M.mul_rn (lit M (pair (keys k))) (X k))
    (M.add_rn (M.mul_rn (lit M (301 / 100)) H0) (M.mul_rn (lit M (((keys k).1 - (keys k).2).natAbs : ℕ)) H1))
  let far := M.mul_rn (M.mul_rn kb total) (UP M)
  -- lines 376-383
  let third := (lit M (1 / 3)).val
  let L3 ← Prog.each fun j => npPow (S (zcube j)) third
  let T ← Prog.each fun i => npPow (S (gcube i)) third
  let box ← npPow (S bcube) third
  let forces ← Assume.torch.sum M fun l : Fin nb => S (zsup (Fin.natAdd nz l))
  pure
    { zeta_L2 := fun j => M.sqrt_rn (S (zsq (Fin.castAdd nb j)))
      zeta_L2_sup := fun j => M.sqrt_rn (S (zsup (Fin.castAdd nb j)))
      zeta_L3_sup := fun j => M.mul_rn (L3 j) (UP M)
      beta := M.sqrt_rn forces
      b_L2 := fun l => M.sqrt_rn (S (zsq (Fin.natAdd nz l)))
      T3 := fun i => M.mul_rn (T i) (UP M)
      g3 := M.mul_rn (M.add_rn box far) (UP M)
      far := far }

/-! The exact numbers. -/

/-- `4π` times the sum over the parts of the entry `e`. -/
noncomputable def Q {P nz nb n K : ℕ} (parts : Fin P → Entry nz nb n K → Float64Val) (e : Entry nz nb n K) : ℝ :=
  4 * Real.pi * ∑ p, (parts p e).val

/-- `X_k` of the page. -/
noncomputable def X_exact {P nz nb n K : ℕ} (parts : Fin P → Entry nz nb n K → Float64Val) (keys : Fin K → ℤ × ℤ)
    (partner : Fin K → Fin K) (k : Fin K) : ℝ :=
  (if (keys k).1 + (keys k).2 ≠ 0 then (Q parts (fourth k) + Q parts (fourth (partner k))) / 2
    else Q parts (fourth k)) ^ (1 / 4 : ℝ)

/-- `far` of the page: `kb Σ mult(k) X_k (3.01 H₀ + |k₁−k₂| H₁)`. -/
noncomputable def far_exact {P nz nb n K : ℕ} (parts : Fin P → Entry nz nb n K → Float64Val) (kb R : ℝ)
    (keys : Fin K → ℤ × ℤ) (partner : Fin K → Fin K) : ℝ :=
  kb * ∑ k, (pair (keys k) : ℝ) * X_exact parts keys partner k *
    (301 / 100 * H0_exact R + (((keys k).1 - (keys k).2).natAbs : ℝ) * H1_exact R)

/-! ### The contract of `norm_bounds` -/

/-- `norm_bounds`. Assumed: at most 16 parts, 1000 forces, 2000 keys, `|k₁-k₂| ≤ 200`, `0.01 ≤ R_m ≤ 10^30`,
`0 ≤ kb ≤ 1`. (The tests on the parts and on the sums, lines 353 and 356, and the test of line 364 are part of the
definition.) If the call returns, each finite entry is, up to `10^-21`, at least the exact number formed from the sums:
`Q(e) = 4π ∑_p parts p e`, and `far_exact` for `far`; `g3` is at least `Q(box)^(1/3) + far_exact`. -/
theorem norm_bounds.contract (M : ArithModel) {P nz nb n K : ℕ} (hP : P ≤ 16) (hb : nb ≤ 1000) (hK : K ≤ 2000)
    (parts : Fin P → Entry nz nb n K → Float64Val) (kb R_m : Float64Val) (keys : Fin K → ℤ × ℤ)
    (partner : Fin K → Fin K) (waves : ∀ k, ((keys k).1 - (keys k).2).natAbs ≤ 200)
    (low : (1 : ℝ) / 100 ≤ R_m.val) (high : R_m.val ≤ 10 ^ 30) (kb0 : 0 ≤ kb.val)
    (kb1 : kb.val ≤ 1) (r : Bounds nz nb n) (out : r ∈ norm_bounds M parts kb R_m keys partner) :
    (∀ j, (r.zeta_L2 j).IsFin → Real.sqrt (Q parts (zsq (Fin.castAdd nb j))) ≤ (r.zeta_L2 j).val + 1 / 10 ^ 21) ∧
    (∀ j, (r.zeta_L2_sup j).IsFin →
      Real.sqrt (Q parts (zsup (Fin.castAdd nb j))) ≤ (r.zeta_L2_sup j).val + 1 / 10 ^ 21) ∧
    (∀ j, (r.zeta_L3_sup j).IsFin → Q parts (zcube j) ^ (1 / 3 : ℝ) ≤ (r.zeta_L3_sup j).val + 1 / 10 ^ 21) ∧
    (r.beta.IsFin → Real.sqrt (∑ l, Q parts (zsup (Fin.natAdd nz l))) ≤ r.beta.val + 1 / 10 ^ 21) ∧
    (∀ l, (r.b_L2 l).IsFin → Real.sqrt (Q parts (zsq (Fin.natAdd nz l))) ≤ (r.b_L2 l).val + 1 / 10 ^ 21) ∧
    (∀ i, (r.T3 i).IsFin → Q parts (gcube i) ^ (1 / 3 : ℝ) ≤ (r.T3 i).val + 1 / 10 ^ 21) ∧
    (r.far.IsFin → far_exact parts kb.val R_m.val keys partner ≤ r.far.val + 1 / 10 ^ 21) ∧
    (r.g3.IsFin → Q parts bcube ^ (1 / 3 : ℝ) + far_exact parts kb.val R_m.val keys partner ≤
      r.g3.val + 1 / 10 ^ 21) := by
  obtain ⟨_, sums, out⟩ := out
  obtain ⟨S, hS, out⟩ := out
  obtain ⟨_, Sf, out⟩ := out
  obtain ⟨p3, h3, out⟩ := out
  obtain ⟨_, f3, out⟩ := out
  obtain ⟨H0, hH, out⟩ := out
  obtain ⟨p12, h12, out⟩ := out
  obtain ⟨_, f12, out⟩ := out
  obtain ⟨c, hc, out⟩ := out
  obtain ⟨_, partners, out⟩ := out
  obtain ⟨X, hX, out⟩ := out
  obtain ⟨total, ht, out⟩ := out
  obtain ⟨L3, hL, out⟩ := out
  obtain ⟨T, hT, out⟩ := out
  obtain ⟨box, hbox, out⟩ := out
  obtain ⟨forces, hf, out⟩ := out
  obtain rfl := Prog.mem_pure.1 out
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have p0 := Real.pi_pos
  have eta4 : 8 * etaMin ≤ (2 : ℝ) ^ (-1060 : ℤ) := by
    have h : (2 : ℝ) ^ (-1071 : ℤ) = 8 * etaMin := by
      rw [etaMin_eq, show (-1071 : ℤ) = 3 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
        show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
    rw [← h]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have Q0 : ∀ e, 0 ≤ Q parts e := fun e =>
    mul_nonneg (by linarith) (Finset.sum_nonneg fun p _ => (sums p e).2)
  -- the scaled sums
  have held : ∀ e, Q parts e * (1 + 98 / 10 ^ 8) ≤ (S e).val + 4 * etaMin := by
    intro e
    obtain ⟨t, htt, eq⟩ := hS e
    have eq := Prog.mem_pure.1 eq
    have f := (Sf e).1
    rw [eq] at f ⊢
    exact (scaled_low M hP htt (fun p => sums p e) f).1
  have held9 : ∀ e, Q parts e * (1 + 9 / 10 ^ 7) ≤ (S e).val + 4 * etaMin := fun e =>
    le_trans (mul_le_mul_of_nonneg_left (by norm_num) (Q0 e)) (held e)
  have d4 : 4 * etaMin ≤ (2 : ℝ) ^ (-1060 : ℤ) := le_trans (by linarith) eta4
  have Snn : ∀ e, NonNegOrInf (S e) := fun e => nonNegOrInf_of_fin (Sf e).1 (Sf e).2
  have sq : ∀ e, (M.sqrt_rn (S e)).IsFin → Real.sqrt (Q parts e) ≤ (M.sqrt_rn (S e)).val + 1 / 10 ^ 21 :=
    fun e f => sqrt_out M (Sf e).1 (Sf e).2 (Q0 e) (mul_nonneg (by norm_num) etaMin_nonneg) d4 (held9 e) f
  have big : (4 : ℝ) ≤ 2 ^ (400 : ℤ) := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (2 : ℤ) ≤ 400 by norm_num)
    exact le_trans (by norm_num) this
  have third : |(lit M (1 / 3)).val - 1 / 3| ≤ u := by
    obtain ⟨-, v⟩ := lit_small M (x := 1 / 3) (by norm_num) (le_trans (by norm_num) big)
    rw [v]
    have a := abs_rn_sub_le_of_nonneg M (x := 1 / 3) (by norm_num)
    have b : etaMin / 2 ≤ u / 2 := by
      have k : (1 : ℝ) / 10 ^ 200 ≤ u := by rw [u_eq]; norm_num
      have := e200
      linarith
    linarith
  -- the cube roots
  have cube : ∀ e f, f ∈ npPow (S e) (lit M (1 / 3)).val → f.IsFin →
      Q parts e ^ (1 / 3 : ℝ) * (1 + 17 / 10 ^ 8) ≤ f.val + (2 : ℝ) ^ (-264 : ℤ) ∧ 0 ≤ f.val :=
    fun e f hf' ff => pow_out hf' (Snn e) ff (Q0 e) (mul_nonneg (by norm_num) etaMin_nonneg) d4 (by norm_num) (by norm_num) third
      (fun _ => held9 e)
  have small : (2 : ℝ) ^ (-264 : ℤ) + etaMin ≤ 1 / 10 ^ 21 := by
    have a := two264
    have := e200
    have b : (1 : ℝ) / 10 ^ 70 + 1 / 10 ^ 200 ≤ 1 / 10 ^ 21 := by norm_num
    linarith
  have upc : ∀ e f, f ∈ npPow (S e) (lit M (1 / 3)).val → (M.mul_rn f (UP M)).IsFin →
      Q parts e ^ (1 / 3 : ℝ) ≤ (M.mul_rn f (UP M)).val + 1 / 10 ^ 21 := by
    intro e f hf' fin
    have ff := (mul_rn_isFin_args M fin).1
    obtain ⟨a, f0⟩ := cube e f hf' ff
    have b := up_out M f0 fin
    have q : Q parts e ^ (1 / 3 : ℝ) ≤ Q parts e ^ (1 / 3 : ℝ) * (1 + 17 / 10 ^ 8) :=
      le_mul_of_one_le_right (Real.rpow_nonneg (Q0 e) _) (by norm_num)
    linarith
  -- `beta`
  have beta : (M.sqrt_rn forces).IsFin →
      Real.sqrt (∑ l, Q parts (zsup (Fin.natAdd nz l))) ≤ (M.sqrt_rn forces).val + 1 / 10 ^ 21 :=
    beta_low M hb (fun l => Q0 _) (fun l => Sf _) (fun l => held _) hf
  -- `far`
  obtain ⟨⟨H0n, cn⟩, Hs⟩ := H_low M low high h3 f3 hH h12 f12 hc
  have H1n : NonNegOrInf (M.mul_rn H0 c) := nonNegOrInf_mul_rn M H0n cn
  obtain ⟨l2f, l2v⟩ := lit_nat M (n := 2) (by norm_num)
  simp only [Nat.cast_ofNat] at l2f l2v
  have Xx0 : ∀ k, 0 ≤ X_exact parts keys partner k := fun k => by
    unfold X_exact
    refine Real.rpow_nonneg ?_ _
    split_ifs
    · exact div_nonneg (add_nonneg (Q0 _) (Q0 _)) zero_le_two
    · exact Q0 _
  have Xs : ∀ k, NonNegOrInf (X k) ∧ ((X k).IsFin →
      X_exact parts keys partner k * (1 + 17 / 10 ^ 8) ≤ (X k).val + (2 : ℝ) ^ (-264 : ℤ)) := by
    intro k
    have h := hX k
    dsimp only at h
    unfold X_exact
    by_cases hk : (keys k).1 + (keys k).2 ≠ 0
    · rw [if_pos hk] at h
      rw [if_pos hk]
      have av := avg_hold M (Sf (fourth k)) (Sf (fourth (partner k))) l2f l2v (Q0 _) (Q0 _) (held (fourth k))
        (held (fourth (partner k)))
      exact ⟨h.1 av.1, fun fx => (pow_out (q := 1 / 4) (d := 8 * etaMin) h av.1 fx
        (div_nonneg (add_nonneg (Q0 _) (Q0 _)) zero_le_two) (by linarith) eta4 le_rfl (by norm_num)
        (by rw [sub_self, abs_zero]; exact u0) av.2).1⟩
    · rw [if_neg hk] at h
      rw [if_neg hk]
      refine ⟨h.1 (Snn _), fun fx => (pow_out (q := 1 / 4) (d := 4 * etaMin) h (Snn _) fx (Q0 _)
        (mul_nonneg (by norm_num) etaMin_nonneg) d4 le_rfl (by norm_num) (by rw [sub_self, abs_zero]; exact u0) (fun _ => held9 _)).1⟩
  have pr : ∀ k : ℤ × ℤ, 1 ≤ pair k ∧ pair k ≤ 2 := fun k => by unfold pair; split_ifs <;> omega
  set w : Fin K → Float64Val := fun k => M.mul_rn (M.mul_rn (lit M (pair (keys k))) (X k))
    (M.add_rn (M.mul_rn (lit M (301 / 100)) H0)
      (M.mul_rn (lit M (((keys k).1 - (keys k).2).natAbs : ℕ)) (M.mul_rn H0 c))) with hw
  have wn : ∀ k, NonNegOrInf (w k) := by
    intro k
    have l : ∀ x : ℝ, 0 ≤ x → x ≤ 2 ^ (400 : ℤ) → NonNegOrInf (lit M x) := fun x x0 xb => by
      obtain ⟨f, v⟩ := lit_small M x0 xb
      exact nonNegOrInf_of_fin f (by rw [v]; exact rn_nonneg M x0)
    have ln : ∀ m : ℕ, m ≤ 1000000000 → NonNegOrInf (lit M m) := fun m hm => by
      obtain ⟨f, v⟩ := lit_nat M hm
      exact nonNegOrInf_of_fin f (by rw [v]; exact Nat.cast_nonneg _)
    refine nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (ln _ (le_trans (pr _).2 (by norm_num))) (Xs k).1)
      (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M (l _ (by norm_num) (le_trans (by norm_num) big)) H0n)
        (nonNegOrInf_mul_rn M (ln _ (le_trans (waves k) (by norm_num))) H1n))
  have far : (M.mul_rn (M.mul_rn kb total) (UP M)).IsFin →
      far_exact parts kb.val R_m.val keys partner ≤ (M.mul_rn (M.mul_rn kb total) (UP M)).val + 1 / 10 ^ 50 ∧
        0 ≤ (M.mul_rn (M.mul_rn kb total) (UP M)).val := by
    intro fin
    have E0 : ∀ k, 0 ≤ (pair (keys k) : ℝ) * X_exact parts keys partner k *
        (301 / 100 * H0_exact R_m.val + (((keys k).1 - (keys k).2).natAbs : ℝ) * H1_exact R_m.val) := by
      intro k
      have h := Xx0 k
      have q : (0 : ℝ) ≤ H0_exact R_m.val := by
        unfold H0_exact
        have : 0 < R_m.val := lt_of_lt_of_le (by norm_num) low
        exact Real.rpow_nonneg (div_nonneg (by linarith) (by positivity)) _
      have q1 : (0 : ℝ) ≤ H1_exact R_m.val := mul_nonneg q (Real.rpow_nonneg (by norm_num) _)
      positivity
    exact far_low M hK wn E0 (fun k f => term_low M (pr _).1 (pr _).2 (waves k) (Xs k).1 H0n H1n f (Xx0 k)
      (Xs k).2 Hs) kb0 kb1 ht fin
  refine ⟨fun j f => sq _ f, fun j f => sq _ f, fun j f => upc _ _ (hL j) f, beta, fun l f => sq _ f,
    fun i f => upc _ _ (hT i) f, fun f => ?_, fun f => ?_⟩
  · have a := (far f).1
    have : (1 : ℝ) / 10 ^ 50 ≤ 1 / 10 ^ 21 := by norm_num
    linarith
  · have fadd := (mul_rn_isFin_args M f).1
    obtain ⟨fbox, ffar⟩ := add_rn_isFin_args M fadd
    obtain ⟨a, far0⟩ := far ffar
    obtain ⟨b, box0⟩ := cube bcube box hbox fbox
    have s := fin_add_low M fadd box0 far0
    obtain ⟨-, hU⟩ := UP_low M
    have m := (fin_mul_low M f (x := (M.add_rn box (M.mul_rn (M.mul_rn kb total) (UP M))).val)
      (y := 1 + 9 / 10 ^ 10) s.2 (by norm_num) le_rfl hU).1
    have k : (1 : ℝ) ≤ (1 - u) * (1 - u) * (1 + 9 / 10 ^ 10) := by rw [u_eq]; norm_num
    have c1 := mul_le_mul_of_nonneg_left k (add_nonneg box0 far0)
    have c2 := mul_le_mul_of_nonneg_left s.1
      (mul_nonneg one_sub_u_nonneg (show (0 : ℝ) ≤ 1 + 9 / 10 ^ 10 by norm_num))
    have q : Q parts bcube ^ (1 / 3 : ℝ) ≤ Q parts bcube ^ (1 / 3 : ℝ) * (1 + 17 / 10 ^ 8) :=
      le_mul_of_one_le_right (Real.rpow_nonneg (Q0 _) _) (by norm_num)
    have sm : (2 : ℝ) ^ (-264 : ℤ) + 1 / 10 ^ 50 + etaMin ≤ 1 / 10 ^ 21 := by
      have a := two264
      have := e200
      have b : (1 : ℝ) / 10 ^ 70 + 1 / 10 ^ 50 + 1 / 10 ^ 200 ≤ 1 / 10 ^ 21 := by norm_num
      linarith
    have ex : (1 - u) * ((M.add_rn box (M.mul_rn (M.mul_rn kb total) (UP M))).val * (1 + 9 / 10 ^ 10)) =
        (1 - u) * (1 + 9 / 10 ^ 10) * (M.add_rn box (M.mul_rn (M.mul_rn kb total) (UP M))).val := by ring
    have ex2 : (1 - u) * (1 + 9 / 10 ^ 10) * ((1 - u) * (box.val + (M.mul_rn (M.mul_rn kb total) (UP M)).val)) =
        (box.val + (M.mul_rn (M.mul_rn kb total) (UP M)).val) * ((1 - u) * (1 - u) * (1 + 9 / 10 ^ 10)) := by ring
    linarith

/-- A result of `norm_bounds` exists if the four tests of the definition can be passed. -/
theorem norm_bounds.exists_result (M : ArithModel) {P nz nb n K : ℕ} (parts : Fin P → Entry nz nb n K → Float64Val)
    (kb R_m : Float64Val) (keys : Fin K → ℤ × ℤ) (partner : Fin K → Fin K)
    (hparts : ∀ p e, (parts p e).IsFin ∧ 0 ≤ (parts p e).val) (tot : Entry nz nb n K → Float64Val)
    (htot : ∀ e, tot e ∈ Assume.torch.sum M fun p => parts p e)
    (hS : ∀ e, (scaled M (tot e)).IsFin ∧ 0 ≤ (scaled M (tot e)).val)
    (p3 : Float64Val) (h3 : p3 ∈ npPow R_m 3) (f3 : p3.IsFin)
    (p12 : Float64Val) (h12 : p12 ∈ npPow (lit M 3) 12) (f12 : p12.IsFin)
    (hpart : ∀ k, (keys k).1 + (keys k).2 ≠ 0 → keys (partner k) = ((keys k).2, (keys k).1)) :
    ∃ r, r ∈ norm_bounds M parts kb R_m keys partner := by
  have any : ∀ (x : Float64Val) (e : ℝ), ∃ f, f ∈ npPow x e := adjoint.norms_stage.npPow.exists_result M
  obtain ⟨H0, hH⟩ := any (M.div_rn (M.mul_rn (lit M 4) (lit M Real.pi)) (M.mul_rn (lit M 3) p3))
    (lit M (1 / 12)).val
  obtain ⟨c, hc⟩ := any (M.div_rn (lit M (479001600 : ℕ)) p12) (lit M (1 / 12)).val
  have hX' : ∀ k : Fin K, ∃ f, f ∈ npPow (if (keys k).1 + (keys k).2 ≠ 0 then
      M.div_rn (M.add_rn (scaled M (tot (fourth k))) (scaled M (tot (fourth (partner k))))) (lit M 2)
      else scaled M (tot (fourth k))) (1 / 4) := fun k => any _ _
  choose X hX using hX'
  obtain ⟨total, ht⟩ := Assume.torch.exists_sum M fun k => M.mul_rn (M.mul_rn (lit M (pair (keys k))) (X k))
    (M.add_rn (M.mul_rn (lit M (301 / 100)) H0)
      (M.mul_rn (lit M (((keys k).1 - (keys k).2).natAbs : ℕ)) (M.mul_rn H0 c)))
  have hL' : ∀ j : Fin nz, ∃ f, f ∈ npPow (scaled M (tot (zcube j))) (lit M (1 / 3)).val := fun j => any _ _
  choose L3 hL using hL'
  have hT' : ∀ i : Fin n, ∃ f, f ∈ npPow (scaled M (tot (gcube i))) (lit M (1 / 3)).val := fun i => any _ _
  choose T hT using hT'
  obtain ⟨box, hbox⟩ := any (scaled M (tot bcube)) (lit M (1 / 3)).val
  obtain ⟨forces, hf⟩ := Assume.torch.exists_sum M fun l : Fin nb => scaled M (tot (zsup (Fin.natAdd nz l)))
  exact ⟨_, (), hparts, fun e => scaled M (tot e), fun e => ⟨tot e, htot e, rfl⟩, (), hS, p3, h3, (), f3, H0, hH,
    p12, h12, (), f12, c, hc, (), hpart, X, hX, total, ht, L3, hL, T, hT, box, hbox, forces, hf, rfl⟩

/-- The assumptions of `norm_bounds.contract` can hold, and the call returns: no parts and no entries but `box`,
`R_m = 1`, `kb = 0`. -/
example (M : ArithModel) : ∃ (r : Bounds 0 0 0),
    r ∈ norm_bounds M (fun (_ : Fin 0) (_ : Entry 0 0 0 0) => float64Zero) float64Zero float64One
      (Fin.elim0 : Fin 0 → ℤ × ℤ) Fin.elim0 ∧
    (1 : ℝ) / 100 ≤ float64One.val ∧ float64One.val ≤ 10 ^ 30 ∧ 0 ≤ float64Zero.val ∧ float64Zero.val ≤ 1 := by
  have big : (2 : ℝ) ≤ 2 ^ (400 : ℤ) := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (1 : ℤ) ≤ 400 by norm_num)
    rwa [zpow_one] at this
  obtain ⟨f1, v1⟩ := lit_small M zero_le_one (one_le_two.trans big)
  obtain ⟨f2, v2⟩ := lit_small M (x := 1 / 10 ^ 6) (by norm_num) (le_trans (by norm_num) big)
  rw [rn_one] at v1
  have d0 : 0 ≤ M.rn (1 / 10 ^ 6) := rn_nonneg M (by norm_num)
  have d1 : M.rn (1 / 10 ^ 6) ≤ 1 := by
    have h := rn_mono M (show (1 : ℝ) / 10 ^ 6 ≤ 1 by norm_num)
    rwa [rn_one] at h
  have fa : (M.add_rn (lit M 1) (lit M (1 / 10 ^ 6))).IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨f1, f2, ?_⟩
    rw [v1, v2]
    have le : |1 + M.rn (1 / 10 ^ 6)| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : IsFloat64Unbounded (2 : ℝ) := by
      have := isFloat64Unbounded_zpow (e := 1) (by norm_num)
      rwa [zpow_one] at this
    exact (abs_rn_le_of_abs_le M h2 le).trans two_le_omegaMax
  have z : scaled M float64Zero = float64Zero := by
    unfold scaled
    rw [mul_rn_zero_right M (fourPi_fin M), mul_rn_zero_left M fa]
  have e3 : float64One ∈ npPow float64One 3 :=
    npPow_exact trivial trivial (by rw [val_float64One]; exact zero_le_one)
      (fun _ => by rw [val_float64One, Real.one_rpow])
  obtain ⟨t3, w3⟩ := lit_nat M (n := 3) (by norm_num)
  obtain ⟨t5, w5⟩ := lit_nat M (n := 531441) (by norm_num)
  simp only [Nat.cast_ofNat] at t3 w3 t5 w5
  have e12 : lit M 531441 ∈ npPow (lit M 3) 12 :=
    npPow_exact t3 t5 (by rw [w5]; norm_num)
      (fun _ => by rw [w5, w3, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
  obtain ⟨r, hr⟩ := norm_bounds.exists_result M (fun (_ : Fin 0) (_ : Entry 0 0 0 0) => float64Zero) float64Zero
    float64One (Fin.elim0 : Fin 0 → ℤ × ℤ) Fin.elim0 (fun p => p.elim0) (fun _ => float64Zero)
    (fun _ => Or.inr ⟨rfl, rfl⟩) (fun _ => by rw [z, val_float64Zero]; exact ⟨trivial, le_rfl⟩)
    float64One e3 trivial _ e12 t5 (fun k => k.elim0)
  refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
  · rw [val_float64One]; norm_num
  · rw [val_float64One]; norm_num
  · rw [val_float64Zero]
  · rw [val_float64Zero]; exact zero_le_one

end adjoint.norms

#print axioms adjoint.norms.gradient_frame.contract
#print axioms adjoint.norms.prepare.contract
#print axioms adjoint.norms.evaluate.contract
#print axioms adjoint.norms.norm_bounds.contract
