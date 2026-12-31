import Audit.adjoint.adjoint_defect
import Audit.adjoint.AdjointCellAnalysisProof
import Audit.orbit.box

/-!
# `adjoint/adjoint_defect.py`: the two Fourier tables of `cell_bounds` (lines 393-394)

Page: `adjoint_defect.md`, section `cell_bounds`, Why (c): each entry of the held tables is within `4.0001 u / N`.

`cell_bounds.tables.contract`: from a `twiddle` whose entries are within `2 u` of the roots of unity (the conclusion
of the page's section `twiddle`, assumed here as in `synthesis.contract`), each of the two tables has finite entries
within `4.0001 u / N` of the root of unity divided by `N`. These are the two hypotheses on the tables of
`cell_bounds.analysis.contract` and `cell_bounds.remainder_rounding.contract`.

Model. An array divided by a number of Python is `torch_div_number` (`Assumptions.md`, section 8, L5): each part is
divided by itself, with one or two roundings.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts orbit.box

/-- Line 393, one entry: `view_as_real(twiddle(N2, n, -k)) / N2`, the two parts. -/
noncomputable def cell_bounds.back2 (M : ArithModel) (N2 : ℕ) (tw : ℕ → ℤ → ℤ → ComplexF) (n k : ℕ) :
    Prog (Fin 2 → Float64Val) := do
  let re ← torch_div_number M (tw N2 (n : ℤ) (-(k : ℤ))).1 (lit M N2)
  let im ← torch_div_number M (tw N2 (n : ℤ) (-(k : ℤ))).2 (lit M N2)
  pure ![re, im]

/-- Line 394, one entry: `twiddle(N1, -(i - J1), n) / N1`. -/
noncomputable def cell_bounds.back1 (M : ArithModel) (N1 J1 : ℕ) (tw : ℕ → ℤ → ℤ → ComplexF) (i n : ℕ) :
    Prog ComplexF := do
  let re ← torch_div_number M (tw N1 (-((i : ℤ) - (J1 : ℤ))) (n : ℤ)).1 (lit M N1)
  let im ← torch_div_number M (tw N1 (-((i : ℤ) - (J1 : ℤ))) (n : ℤ)).2 (lit M N1)
  pure (re, im)

def cell_bounds.tables.Contract : Prop :=
  ∀ (M : ArithModel) (N1 N2 J1 J2 : ℕ) (tw : ℕ → ℤ → ℤ → ComplexF),
    1 ≤ N1 → N1 ≤ 403 → 1 ≤ N2 → N2 ≤ 403 →
    -- `twiddle`, "Concludes"
    (∀ a b : ℤ, (tw N1 a b).IsFin ∧ ‖(tw N1 a b).val - root N1 (a * b)‖ ≤ 2 * u) →
    (∀ a b : ℤ, (tw N2 a b).IsFin ∧ ‖(tw N2 a b).val - root N2 (a * b)‖ ≤ 2 * u) →
    ∀ (B2 : Fin N2 → Fin (J2 + 1) → Fin 2 → Float64Val) (B1 : Fin (2 * J1 + 1) → Fin N1 → ComplexF),
    (∀ (n : Fin N2) (k : Fin (J2 + 1)), B2 n k ∈ cell_bounds.back2 M N2 tw n k) →
    (∀ (i : Fin (2 * J1 + 1)) (n : Fin N1), B1 i n ∈ cell_bounds.back1 M N1 J1 tw i n) →
    (∀ n k, (B2 n k 0).IsFin ∧ (B2 n k 1).IsFin ∧
      ‖(⟨(B2 n k 0).val, (B2 n k 1).val⟩ : ℂ) -
          TwoStep.rt N2 (-(((k : ℕ) : ℤ) * ((n : ℕ) : ℤ))) / (N2 : ℂ)‖ ≤ 40001 / 10000 * u / N2) ∧
    (∀ i n, (B1 i n).IsFin ∧
      ‖(B1 i n).val - TwoStep.rt N1 (-((((i : ℕ) : ℤ) - (J1 : ℤ)) * ((n : ℕ) : ℤ))) / (N1 : ℂ)‖ ≤
        40001 / 10000 * u / N1)

namespace cell_bounds

/-- One part divided by `N`: finite, and the product with a number `r` near `1/N`, rounded once. -/
lemma part_quotient (M : ArithModel) {N : ℕ} (N1 : 1 ≤ N) (N4 : N ≤ 403) {p r : Float64Val} (pf : p.IsFin)
    (p2 : |p.val| ≤ 2) (h : r ∈ torch_div_number M p (lit M N)) :
    r.IsFin ∧ ∃ s : ℝ, |s - 1 / (N : ℝ)| ≤ u * (1 / (N : ℝ)) ∧
      |r.val - p.val * s| ≤ u * |p.val * s| + etaMin := by
  have un := u_nonneg
  have uu : u ≤ 1 / 100 := u_le.trans (by norm_num)
  have eta := etaMin_nonneg
  have Np : (0 : ℝ) < N := by exact_mod_cast N1
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have inv0 : (0 : ℝ) ≤ 1 / N := by positivity
  have inv1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one Np]; exact N1'
  have litN : (lit M (N : ℝ)).IsFin ∧ (lit M (N : ℝ)).val = N := by
    have f : IsFloat64 (((N : ℤ)) : ℝ) := isFloat64_int (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast N4 : (N : ℤ) ≤ 403) (by norm_num))
    push_cast at f
    unfold lit
    rw [roundRNVal_eq_self M f]
    exact ⟨trivial, rfl⟩
  have big : (4 : ℝ) ≤ omegaMax := by
    have : (2 : ℝ) ^ (2 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
    exact le_trans (by norm_num) this
  have one : (float64One : Float64Val).IsFin := isFin_float64One
  have Nne : (lit M (N : ℝ)).val ≠ 0 := by rw [litN.2]; exact Np.ne'
  have rnle : ∀ a : ℝ, |a| ≤ 2 → |M.rn a - a| ≤ u * |a| + etaMin ∧ |M.rn a| ≤ omegaMax := by
    intro a ha
    have h := abs_rn_sub_le M a
    refine ⟨by linarith, ?_⟩
    have t := abs_sub_abs_le_abs_sub (M.rn a) a
    have e1 : etaMin ≤ 1 := by
      rw [etaMin_eq]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
    have m := mul_le_mul uu ha (abs_nonneg _) (by norm_num)
    linarith
  rcases h with h | h
  · have a1 : |(1 : ℝ) / N| ≤ 2 := by rw [abs_of_nonneg inv0]; linarith
    obtain ⟨e1, b1⟩ := rnle _ a1
    set s := M.rn (1 / N) with hs
    have inv : M.div_rn float64One (lit M N) = roundRNVal M.rn M.rn_mem (1 / N) := by
      rw [div_rn_finite M one litN.1 Nne, val_float64One, litN.2]
    have invf : (M.div_rn float64One (lit M N)).IsFin ∧ (M.div_rn float64One (lit M N)).val = s := by
      rw [inv]
      unfold roundRNVal
      rw [dif_pos b1]
      exact ⟨trivial, rfl⟩
    have sn : |s - 1 / (N : ℝ)| ≤ u * (1 / N) := by
      have nrm : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / N := by
        have q : (2 : ℝ) ^ (-9 : ℤ) ≤ 1 / N := by
          rw [show (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 by norm_num]
          exact one_div_le_one_div_of_le Np (by exact_mod_cast (show N ≤ 512 by omega))
        exact (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans q
      exact rn_rel_err_pos M nrm
    have s2 : |p.val * s| ≤ 4 := by
      rw [abs_mul]
      have sa : |s| ≤ 2 := by
        have t := abs_sub_abs_le_abs_sub s (1 / (N : ℝ))
        rw [abs_of_nonneg inv0] at t
        have := mul_le_mul uu inv1 inv0 (by norm_num)
        linarith
      exact (mul_le_mul p2 sa (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have err := abs_rn_sub_le M (p.val * s)
    have bnd : |M.rn (p.val * s)| ≤ omegaMax := by
      have t := abs_sub_abs_le_abs_sub (M.rn (p.val * s)) (p.val * s)
      have e1 : etaMin ≤ 1 := by
        rw [etaMin_eq]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
      have m := mul_le_mul uu s2 (abs_nonneg _) (by norm_num)
      have : (8 : ℝ) ≤ omegaMax := by
        have : (2 : ℝ) ^ (3 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
        exact le_trans (by norm_num) this
      linarith
    have rv : r = roundRNVal M.rn M.rn_mem (p.val * s) := by
      rw [h, mul_rn_finite M pf invf.1, invf.2]
    have rf : r.IsFin ∧ r.val = M.rn (p.val * s) := by
      rw [rv]
      unfold roundRNVal
      rw [dif_pos bnd]
      exact ⟨trivial, rfl⟩
    refine ⟨rf.1, s, sn, ?_⟩
    rw [rf.2]
    linarith
  · have pn : |p.val / (N : ℝ)| ≤ 2 := by
      rw [abs_div, abs_of_pos Np, div_le_iff₀ Np]
      nlinarith
    obtain ⟨e1, b1⟩ := rnle _ pn
    have rv : r = roundRNVal M.rn M.rn_mem (p.val / N) := by
      rw [h, div_rn_finite M pf litN.1 Nne, litN.2]
    have rf : r.IsFin ∧ r.val = M.rn (p.val / N) := by
      rw [rv]
      unfold roundRNVal
      rw [dif_pos b1]
      exact ⟨trivial, rfl⟩
    refine ⟨rf.1, 1 / N, by rw [sub_self, abs_zero]; exact mul_nonneg un inv0, ?_⟩
    rw [rf.2, mul_one_div]
    exact e1

/-- One complex entry of either table. -/
lemma entry (M : ArithModel) {N : ℕ} (N1 : 1 ≤ N) (N4 : N ≤ 403) {z : ComplexF} {a : ℤ} (zf : z.IsFin)
    (near : ‖z.val - root N a‖ ≤ 2 * u) {re im : Float64Val} (hre : re ∈ torch_div_number M z.1 (lit M N))
    (him : im ∈ torch_div_number M z.2 (lit M N)) :
    re.IsFin ∧ im.IsFin ∧ ‖(⟨re.val, im.val⟩ : ℂ) - TwoStep.rt N a / (N : ℂ)‖ ≤ 40001 / 10000 * u / N := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  have w1 : ‖root N a‖ = 1 := norm_root N a
  have zn : ‖z.val‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' z.val (root N a)
    have u2 : u ≤ 1 / 100 := uu.trans (by norm_num)
    linarith
  have zr : |z.1.val| ≤ 2 := (Complex.abs_re_le_norm z.val).trans zn
  have zi : |z.2.val| ≤ 2 := (Complex.abs_im_le_norm z.val).trans zn
  have Np : (0 : ℝ) < N := by exact_mod_cast N1
  have one_part : ∀ {p r : Float64Val}, p.IsFin → |p.val| ≤ 2 → r ∈ torch_div_number M p (lit M N) →
      r.IsFin ∧ |r.val - p.val / N| ≤ (2 * u + u ^ 2) / N * |p.val| + etaMin := by
    intro p r pf p2 h
    obtain ⟨rf, s, s1, e1⟩ := part_quotient M N1 N4 pf p2 h
    refine ⟨rf, ?_⟩
    have sa : |s| ≤ (1 + u) / N := by
      have t := abs_sub_abs_le_abs_sub s (1 / (N : ℝ))
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / N by positivity)] at t
      have e : (1 + u) / (N : ℝ) = 1 / N + u * (1 / N) := by ring
      linarith
    have ps : |p.val * s| ≤ |p.val| * ((1 + u) / N) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left sa (abs_nonneg _)
    have second : |p.val * s - p.val / N| ≤ |p.val| * (u * (1 / N)) := by
      rw [show p.val * s - p.val / N = p.val * (s - 1 / N) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left s1 (abs_nonneg _)
    have tri := abs_sub_le r.val (p.val * s) (p.val / N)
    have m := mul_le_mul_of_nonneg_left ps un
    have e : (2 * u + u ^ 2) / (N : ℝ) * |p.val| = u * (|p.val| * ((1 + u) / N)) + |p.val| * (u * (1 / N)) := by
      ring
    linarith
  obtain ⟨rf, e1⟩ := one_part zf.1 zr hre
  obtain ⟨mf, e2⟩ := one_part zf.2 zi him
  refine ⟨rf, mf, ?_⟩
  set k : ℝ := (2 * u + u ^ 2) / N with hk
  have k0 : 0 ≤ k := by rw [hk]; positivity
  set c : ℂ := (⟨re.val, im.val⟩ : ℂ) - z.val / (N : ℂ) with hc
  have cre : c.re = re.val - z.1.val / N := by
    rw [hc, Complex.sub_re, Complex.div_natCast_re]; rfl
  have cim : c.im = im.val - z.2.val / N := by
    rw [hc, Complex.sub_im, Complex.div_natCast_im]; rfl
  have h1 : ‖c‖ ≤ k * ‖z.val‖ + 2 * etaMin := by
    have a := norm_le_of_parts (z := c) (a := k * |z.val.re| + etaMin) (b := k * |z.val.im| + etaMin)
      (by rw [cre]; exact e1) (by rw [cim]; exact e2)
    have spl : (⟨k * |z.val.re| + etaMin, k * |z.val.im| + etaMin⟩ : ℂ) =
        (k : ℂ) * ⟨|z.val.re|, |z.val.im|⟩ + ⟨etaMin, etaMin⟩ := by
      rw [Complex.ext_iff]; constructor <;> simp
    rw [spl] at a
    refine a.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_mul, Complex.norm_of_nonneg k0, norm_abs_parts]
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
      change |etaMin| + |etaMin| = 2 * etaMin
      rw [abs_of_nonneg eta]; ring
  have h2 : ‖z.val / (N : ℂ) - TwoStep.rt N a / (N : ℂ)‖ ≤ 2 * u / N := by
    rw [div_sub_div_same, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right near Np.le
  have h3 : ‖z.val‖ ≤ 1 + 2 * u := by
    have := norm_le_norm_add_norm_sub' z.val (root N a)
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 k0
  have small : 2 * etaMin ≤ u / 10 ^ 9 / N := by
    have e0 : etaMin ≤ 1 / 10 ^ 40 := eta_200.trans (by
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have u1 : (1 : ℝ) / 10 ^ 17 ≤ u := by rw [u_eq]; norm_num
    have N4' : (N : ℝ) ≤ 403 := by exact_mod_cast N4
    rw [le_div_iff₀ Np]
    have m := mul_le_mul (mul_le_mul_of_nonneg_left e0 (show (0 : ℝ) ≤ 2 by norm_num)) N4' Np.le
      (by positivity)
    have t : (2 : ℝ) * (1 / 10 ^ 40) * 403 ≤ 1 / 10 ^ 17 / 10 ^ 9 := by norm_num
    linarith
  have last : k * (1 + 2 * u) + u / 10 ^ 9 / N + 2 * u / N ≤ 40001 / 10000 * u / N := by
    have e : k * (1 + 2 * u) + u / 10 ^ 9 / N + 2 * u / N =
        ((2 * u + u ^ 2) * (1 + 2 * u) + u / 10 ^ 9 + 2 * u) / N := by rw [hk]; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ Np.le
    have i : (2 * u + u ^ 2) * (1 + 2 * u) + u / 10 ^ 9 + 2 * u = u * ((2 + u) * (1 + 2 * u) + 1 / 10 ^ 9 + 2) := by
      ring
    have j : (2 + u) * (1 + 2 * u) + 1 / 10 ^ 9 + 2 ≤ (40001 : ℝ) / 10000 := by
      have := mul_le_mul (show 2 + u ≤ 2 + 1 / 10 ^ 15 by linarith)
        (show 1 + 2 * u ≤ 1 + 2 * (1 / 10 ^ 15) by linarith) (by positivity) (by norm_num)
      have t : (2 + 1 / 10 ^ 15) * (1 + 2 * (1 / 10 ^ 15)) + 1 / 10 ^ 9 + 2 ≤ (40001 : ℝ) / 10000 := by norm_num
      linarith
    rw [i]
    exact (mul_le_mul_of_nonneg_left j un).trans (le_of_eq (by ring))
  have tri := norm_sub_le_norm_sub_add_norm_sub (⟨re.val, im.val⟩ : ℂ) (z.val / (N : ℂ))
    (TwoStep.rt N a / (N : ℂ))
  rw [← hc] at tri
  linarith

/-- **The tables of `cell_bounds`.** -/
theorem tables.contract : cell_bounds.tables.Contract := by
  intro M N1 N2 J1 J2 tw n1 n14 n2 n24 tw1 tw2 B2 B1 h2 h1
  constructor
  · intro n k
    have h := h2 n k
    unfold cell_bounds.back2 at h
    obtain ⟨re, hre, h⟩ := Prog.mem_bind.1 h
    obtain ⟨im, him, h⟩ := Prog.mem_bind.1 h
    have e := Prog.mem_pure.1 h
    have t := tw2 ((n : ℕ) : ℤ) (-((k : ℕ) : ℤ))
    have a : ((n : ℕ) : ℤ) * -((k : ℕ) : ℤ) = -(((k : ℕ) : ℤ) * ((n : ℕ) : ℤ)) := by ring
    rw [a] at t
    have E := entry M n2 n24 t.1 t.2 hre him
    rw [e]
    exact E
  · intro i n
    have h := h1 i n
    unfold cell_bounds.back1 at h
    obtain ⟨re, hre, h⟩ := Prog.mem_bind.1 h
    obtain ⟨im, him, h⟩ := Prog.mem_bind.1 h
    have e := Prog.mem_pure.1 h
    have t := tw1 (-(((i : ℕ) : ℤ) - (J1 : ℤ))) ((n : ℕ) : ℤ)
    rw [neg_mul] at t
    have E := entry M n1 n14 t.1 t.2 hre him
    rw [e]
    exact ⟨⟨E.1, E.2.1⟩, E.2.2⟩

/-- The calls have results for every `twiddle`. -/
theorem back2.exists_result (M : ArithModel) (N2 : ℕ) (tw : ℕ → ℤ → ℤ → ComplexF) (n k : ℕ) :
    ∃ r, r ∈ cell_bounds.back2 M N2 tw n k := by
  unfold cell_bounds.back2
  exact Prog.exists_bind (torch_div_number.exists_result M _ _) fun _ _ =>
    Prog.exists_bind (torch_div_number.exists_result M _ _) fun _ _ => Prog.exists_pure _

theorem back1.exists_result (M : ArithModel) (N1 J1 : ℕ) (tw : ℕ → ℤ → ℤ → ComplexF) (i n : ℕ) :
    ∃ r, r ∈ cell_bounds.back1 M N1 J1 tw i n := by
  unfold cell_bounds.back1
  exact Prog.exists_bind (torch_div_number.exists_result M _ _) fun _ _ =>
    Prog.exists_bind (torch_div_number.exists_result M _ _) fun _ _ => Prog.exists_pure _

/-- The hypotheses of `tables.contract` can hold together: `N1 = N2 = 1`, where every root is 1. -/
example (M : ArithModel) : ∃ (B2 : Fin 1 → Fin (0 + 1) → Fin 2 → Float64Val)
    (B1 : Fin (2 * 0 + 1) → Fin 1 → ComplexF), (∀ n k, (B2 n k 0).IsFin) ∧ ∀ i n, (B1 i n).IsFin := by
  have r1 : ∀ a : ℤ, root 1 a = 1 := by
    intro a
    have e : (((2 * Real.pi * a / ((1 : ℕ) : ℝ) : ℝ)) : ℂ) * Complex.I = (a : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    unfold root
    rw [e, Complex.exp_int_mul_two_pi_mul_I]
  have tw : ∀ a b : ℤ, ComplexF.IsFin (float64One, float64Zero) ∧
      ‖ComplexF.val (float64One, float64Zero) - root 1 (a * b)‖ ≤ 2 * u := by
    intro a b
    have v : ComplexF.val (float64One, float64Zero) = 1 := by
      apply Complex.ext <;> simp [ComplexF.val, val_float64One, val_float64Zero]
    refine ⟨⟨isFin_float64One, isFin_float64Zero⟩, ?_⟩
    rw [r1, v, sub_self, norm_zero]
    exact mul_nonneg zero_le_two u_nonneg
  choose B2 h2 using fun (n : Fin 1) (k : Fin (0 + 1)) =>
    back2.exists_result M 1 (fun _ _ _ => (float64One, float64Zero)) n k
  choose B1 h1 using fun (i : Fin (2 * 0 + 1)) (n : Fin 1) =>
    back1.exists_result M 1 0 (fun _ _ _ => (float64One, float64Zero)) i n
  have h := tables.contract M 1 1 0 0 (fun _ _ _ => (float64One, float64Zero)) le_rfl (by norm_num) le_rfl
    (by norm_num) tw tw B2 B1 h2 h1
  exact ⟨B2, B1, fun n k => (h.1 n k).1, fun i n => (h.2 i n).1⟩

#print axioms adjoint.adjoint_defect.cell_bounds.tables.contract

end cell_bounds

end adjoint.adjoint_defect
