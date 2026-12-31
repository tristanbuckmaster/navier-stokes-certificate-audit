import Audit.Common.Library
import Audit.Common.Cells
import Audit.Common.BallExpr
import Audit.arith.backends
import Audit.cells.budgets
import Audit.cells.kernels.sampled_bound
import Audit.arith.kernels.exact_arith
import NSOrbit.Statements.SupSampling
import NSOrbit.Proofs.SamplingS0
import NSOrbit.Proofs.SamplingS1Cos

/-!
# `cells/suprema.py`: suprema over a cell

Page: `suprema.md`. Here: `roots_of_unity`, one step of `CellSuprema.__init__`, and `sampled_bound` (first lines
140-143, the number `err`, with the fact that a finite `err` gives `Moderate`; then the whole function),
`values_at_nodes`, and the definitions of `sup` and `sup_complex`. Their statements stand in `SupremaSup.lean`, the
proofs in `SupremaSupProofs.lean`.
Not here: `legendre_at_chebyshev_zeros`, `constants`.

`M` is the rounded arithmetic of the card or of the processor (both round to nearest).

What the statements take from others, as visible hypotheses:
* the tables of `BallBackend.table` of `arith/backends.py`: `TableEncloses` in `roots_of_unity`, `TableContains` in
  `CellSuprema.__init__`, both as `arith/backends.md`, `BallBackend.table`, concludes. That function has a theorem
  (`BallBackend.table.contract`), but no theorem gets these two properties from it;
* `legendre_at_chebyshev_zeros`: `LegendreEncloses`, as `suprema.md` concludes (it has no Lean);
* the cosine of the C library (`Common/Assumptions.md`, section 8, L10; no document): `math_cos`;
* the power 1/2 of Python, which is the C function `pow`: `pow_half` (relative error `2u`, measured; only at the two
  fixed numbers 7/2 and 2 of lines 31-32) and `pow_half_proved` (relative error `2 ^ (-36)`, proved from the published
  source; lines 145 and 152, so `sampled_bound` and all that uses it);
* in `sampled_bound.contract`: the balls enclose (`balls`; `values_at_nodes.contract` gives it), and for the symmetric
  shape the exact matrix is symmetric (`symmetric` there, from `sup`, line 236);
* the kernel: `Audit/cells/kernels/sampled_bound.lean`, `sampled_extremes`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open arith.kernels.balls arith.kernels.exact_arith cells.kernels.sampled_bound
open scoped Matrix

namespace cells.suprema

private lemma small_le_omega {x : ℝ} (h : x ≤ 16) : x ≤ omegaMax := by
  refine le_omegaMax_of_le_two_zpow (h.trans ?_)
  exact le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℤ)) (zpow_le_zpow_right₀ one_le_two (by norm_num))

/-! ### The power 1/2 and the two constants `KAPPA_TRACE_FREE`, `KAPPA_GENERAL` (lines 31-32) -/

/-- The root rounded to nearest is within `2u`: the result that shows that the two assumed sets below are not empty. -/
private lemma exists_near_sqrt (M : ArithModel) {x : Float64Val} (hf : x.IsFin) (h0 : 0 ≤ x.val) :
    ∃ r : Float64Val, r.IsFin ∧ |r.val - Real.sqrt x.val| ≤ 2 * u * Real.sqrt x.val := by
  have dbl := isFloat64Unbounded_val hf
  have small : Real.sqrt x.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |Real.sqrt x.val| := by
    rcases h0.eq_or_lt with z | z
    · left; rw [← z, Real.sqrt_zero]
    right
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have eta : etaMin ≤ x.val := by
      obtain ⟨n, hn⟩ := exists_int_mul_etaMin dbl
      rw [hn] at z ⊢
      have n0 : (0 : ℝ) < n := pos_of_mul_pos_left z etaMin_nonneg
      have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 n0 : 0 < n)
      exact le_mul_of_one_le_left etaMin_nonneg n1
    refine le_trans ?_ (Real.sqrt_le_sqrt eta)
    have sq : ((2 : ℝ) ^ (-537 : ℤ)) ^ 2 = etaMin := by
      rw [etaMin_eq, ← zpow_natCast, ← zpow_mul]; norm_num
    rw [← sq, Real.sqrt_sq (by positivity)]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have r := rn_rel_err M small
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at r
  have om : x.val ≤ omegaMax := by
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hf
    exact le_trans (le_abs_self _) hv.2
  have sq : Real.sqrt x.val ≤ omegaMax := by
    rcases le_or_gt x.val 1 with a | a
    · refine le_trans (Real.sqrt_le_sqrt a) ?_
      rw [Real.sqrt_one]; exact le_trans one_le_two two_le_omegaMax
    · refine le_trans ?_ om
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
  have fin : (lit M (Real.sqrt x.val)).IsFin :=
    (lit_val M (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact sq)).1
  have val := (lit_val M (x := Real.sqrt x.val) (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact sq)).2
  refine ⟨lit M (Real.sqrt x.val), fin, ?_⟩
  rw [val]
  exact r.trans (mul_le_mul_of_nonneg_right (by linarith [u_nonneg]) (Real.sqrt_nonneg _))

/-- The power 1/2 of `x` in Python, the C function `pow`, at the two fixed numbers 7/2 and 2 of lines 31-32; it is
used at these two arguments only. For `x = 7/2` and `x = 2` a finite result with relative error `2u` (1 ulp,
`Common/Assumptions.md`, section 5; measured by the makers of the library, not proved); a finite result only for a
finite argument. At every other argument nothing is said about the value. -/
def pow_half (x : Float64Val) : Prog Float64Val := Prog.any fun r => (r.IsFin → x.IsFin) ∧
  (x.IsFin → x.val = 7 / 2 ∨ x.val = 2 → r.IsFin ∧ |r.val - Real.sqrt x.val| ≤ 2 * u * Real.sqrt x.val)

theorem exists_pow_half (M : ArithModel) (x : Float64Val) : ∃ r, r ∈ pow_half x := by
  by_cases h : x.IsFin ∧ 0 ≤ x.val
  swap
  · exact ⟨.posInf, fun f => f.elim, fun a b => absurd ⟨a, by rcases b with b | b <;> rw [b] <;> norm_num⟩ h⟩
  obtain ⟨r, rf, rv⟩ := exists_near_sqrt M h.1 h.2
  exact ⟨r, fun _ => h.1, fun _ _ => ⟨rf, rv⟩⟩

/-- The power 1/2 of `x` in Python, the C function `pow`, with the bound that is proved from the published source; used
at lines 145 and 152. Assumed: for `x ≥ 0` finite a finite result with relative error at most `2 ^ (-36)`, and a finite
result only for a finite argument.

Source of the bound: `Common/Sources.md`, "Proof for the power 1/2 of a double". From `e_pow.c` of the
GNU C library 2.39 and its two tables, read from the library file of the certified run's container, it follows that
`|pow(x, 1/2) / sqrt x - 1| ≤ 8.2e-12 < 2 ^ (-36)` for every finite double `x > 0`, and that the value at `x = 0`
is 0. That proof is by hand and by a script, not in Lean. It takes as given that the machine code of the file is this
source and that rounding is to nearest. The second part (a finite result only for a finite argument) is not part of
that proof; it is assumed as in `pow_half` (at an infinite argument and at "not a number" the power is not finite). -/
def pow_half_proved (x : Float64Val) : Prog Float64Val := Prog.any fun r => (r.IsFin → x.IsFin) ∧
  (x.IsFin → 0 ≤ x.val → r.IsFin ∧ |r.val - Real.sqrt x.val| ≤ 2 ^ (-36 : ℤ) * Real.sqrt x.val)

theorem exists_pow_half_proved (M : ArithModel) (x : Float64Val) : ∃ r, r ∈ pow_half_proved x := by
  by_cases h : x.IsFin ∧ 0 ≤ x.val
  swap
  · exact ⟨.posInf, fun f => f.elim, fun a b => absurd ⟨a, b⟩ h⟩
  obtain ⟨r, rf, rv⟩ := exists_near_sqrt M h.1 h.2
  exact ⟨r, fun _ => h.1, fun _ _ => ⟨rf, rv.trans (mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num)
    (Real.sqrt_nonneg _))⟩⟩

/-- Line 31: the root of 3.5 (taken with `pow`) times the sum of 1 and 10⁻¹⁵. Python computes it once, when the module
is loaded. -/
noncomputable def KAPPA_TRACE_FREE (M : ArithModel) : Prog Float64Val := do
  let r ← pow_half (lit M (7 / 2))
  return M.mul_rn r (M.add_rn float64One (lit M (1 / 10 ^ 15)))

/-- Line 32: the quotient of 3 and the root of 2 (taken with `pow`), times the sum of 1 and 10⁻¹⁵. -/
noncomputable def KAPPA_GENERAL (M : ArithModel) : Prog Float64Val := do
  let r ← pow_half (lit M 2)
  return M.mul_rn (M.div_rn (lit M 3) r) (M.add_rn float64One (lit M (1 / 10 ^ 15)))

/-- The factor `1 + 1e-15`. -/
private lemma kappa_factor (M : ArithModel) :
    (M.add_rn float64One (lit M (1 / 10 ^ 15))).IsFin ∧
      1 + 7 * u ≤ (M.add_rn float64One (lit M (1 / 10 ^ 15))).val ∧
      (M.add_rn float64One (lit M (1 / 10 ^ 15))).val ≤ 3 / 2 := by
  have h1 : (1 : ℝ) / 10 ^ 15 ≤ 1 := by norm_num
  have h0 : (0 : ℝ) ≤ 1 / 10 ^ 15 := by positivity
  obtain ⟨lf, lv⟩ := lit_val M (x := 1 / 10 ^ 15)
    (by rw [abs_of_nonneg h0]; exact h1.trans (one_le_two.trans two_le_omegaMax))
  have nrm : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 15 := by
    have a : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact a.trans (by norm_num)
  have lo := rn_ge_of_normal M nrm
  have hi := rn_le_of_normal M nrm
  rw [← lv] at lo hi
  set L := (lit M (1 / 10 ^ 15)).val with hL
  have u0 := u_nonneg
  have L0 : 0 ≤ L := le_trans (mul_nonneg one_sub_u_nonneg h0) lo
  have L1 : L ≤ 1 / 4 := le_trans hi (by rw [u_eq]; norm_num)
  have one : float64One.val = 1 := val_float64One
  have s0 : 0 ≤ float64One.val + L := by rw [one]; linarith
  have f : (M.add_rn float64One (lit M (1 / 10 ^ 15))).IsFin := by
    rw [add_rn_finite M isFin_float64One lf]
    refine (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M ?_)
    rw [← hL, abs_of_nonneg s0, one]
    exact le_trans (by linarith) two_le_omegaMax
  have v := add_rn_val M f
  have a := rn_add_ge M (isFloat64Unbounded_val isFin_float64One) (isFloat64Unbounded_val lf) s0
  have b := rn_add_le M (isFloat64Unbounded_val isFin_float64One) (isFloat64Unbounded_val lf) s0
  rw [← v, ← hL, one] at a b
  refine ⟨f, le_trans ?_ a, b.trans ?_⟩
  · have k : 1 + 7 * u ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 15)) := by rw [u_eq]; norm_num
    exact k.trans (mul_le_mul_of_nonneg_left (by linarith) one_sub_u_nonneg)
  · have k : (1 + u) * (1 + 1 / 4) ≤ (3 / 2 : ℝ) := by rw [u_eq]; norm_num
    exact (mul_le_mul_of_nonneg_left (by linarith) (by linarith : (0 : ℝ) ≤ 1 + u)).trans k

/-- A product `a * f` with `a >= 1` and the factor `f`. -/
private lemma kappa_product (M : ArithModel) {a f : Float64Val} (af : a.IsFin) (ff : f.IsFin) {t : ℝ}
    (t1 : 1 ≤ t) (lo : (1 - 4 * u) * t ≤ a.val) (hi : a.val ≤ 3) (flo : 1 + 7 * u ≤ f.val) (fhi : f.val ≤ 3 / 2) :
    (M.mul_rn a f).IsFin ∧ t ≤ (M.mul_rn a f).val := by
  have u0 := u_nonneg
  have k0 : (0 : ℝ) ≤ 1 - 4 * u := by rw [u_eq]; norm_num
  have a1 : (1 - 4 * u) ≤ a.val := le_trans (le_mul_of_one_le_right k0 t1) lo
  have a0 : 0 ≤ a.val := k0.trans a1
  have f0 : 0 ≤ f.val := le_trans (by positivity) flo
  have p0 : 0 ≤ a.val * f.val := mul_nonneg a0 f0
  have pf : (M.mul_rn a f).IsFin := by
    rw [mul_rn_finite M af ff]
    refine (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M ?_)
    rw [abs_of_nonneg p0]
    refine (mul_le_mul hi fhi f0 (by norm_num)).trans (le_trans ?_ ten_pow_100_le_omegaMax)
    exact le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 100 ≠ 0))
  have nrm : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val * f.val := by
    have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by
      have h' : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact h'.trans (by norm_num)
    have k : (1 / 2 : ℝ) ≤ (1 - 4 * u) * 1 := by rw [u_eq]; norm_num
    have f1 : (1 : ℝ) ≤ f.val := le_trans (by linarith) flo
    exact h.trans (k.trans (mul_le_mul a1 f1 zero_le_one a0))
  refine ⟨pf, ?_⟩
  rw [mul_rn_val M pf]
  refine le_trans ?_ (rn_ge_of_normal M nrm)
  have k : 1 ≤ (1 - u) * (1 - 4 * u) * (1 + 7 * u) := by rw [u_eq]; norm_num
  have h1 : (1 - 4 * u) * t * (1 + 7 * u) ≤ a.val * f.val := mul_le_mul lo flo (by positivity) a0
  have h2 := mul_le_mul_of_nonneg_left h1 one_sub_u_nonneg
  have h3 := mul_le_mul_of_nonneg_right k (le_trans zero_le_one t1)
  have e : (1 - u) * ((1 - 4 * u) * t * (1 + 7 * u)) = (1 - u) * (1 - 4 * u) * (1 + 7 * u) * t := by ring
  linarith

private lemma kappa_trace_free_spec (M : ArithModel) {k : Float64Val} (h : k ∈ KAPPA_TRACE_FREE M) :
    k.IsFin ∧ 0 < k.val ∧ 7 / 2 ≤ k.val ^ 2 := by
  unfold KAPPA_TRACE_FREE at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨r, hr, rfl⟩ := h
  have seven : IsFloat64 (7 / 2) := by
    have h := isFloat64_dyadic (m := 7) (e := -1) (by norm_num) (by norm_num) (by norm_num)
    have e : ((7 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) = 7 / 2 := by norm_num
    rwa [e] at h
  have big : |(7 / 2 : ℝ)| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]
    refine le_trans ?_ ten_pow_100_le_omegaMax
    exact le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 100 ≠ 0))
  obtain ⟨lf, lv⟩ := lit_val M big
  rw [rn_of_isFloat64 M seven] at lv
  obtain ⟨rf, rv⟩ := hr.2 lf (Or.inl lv)
  rw [lv] at rv
  set s := Real.sqrt (7 / 2) with hs
  have s1 : 1 ≤ s := by rw [hs, Real.one_le_sqrt]; norm_num
  have s2 : s ≤ 2 := by rw [hs, Real.sqrt_le_left (by norm_num)]; norm_num
  have s0 : 0 ≤ s := le_trans zero_le_one s1
  have rv' := abs_le.1 rv
  have u0 := u_nonneg
  have u1 : 2 * u ≤ 1 / 4 := by rw [u_eq]; norm_num
  have v := mul_le_mul_of_nonneg_right u1 s0
  obtain ⟨ff, flo, fhi⟩ := kappa_factor M
  have lo : (1 - 4 * u) * s ≤ r.val := by
    have : 0 ≤ u * s := mul_nonneg u0 s0
    linarith [rv'.1]
  obtain ⟨pf, pv⟩ := kappa_product M rf ff s1 lo (by linarith [rv'.2]) flo fhi
  refine ⟨pf, lt_of_lt_of_le zero_lt_one (s1.trans pv), ?_⟩
  have := pow_le_pow_left₀ s0 pv 2
  rwa [hs, Real.sq_sqrt (by norm_num)] at this

private lemma kappa_general_spec (M : ArithModel) {k : Float64Val} (h : k ∈ KAPPA_GENERAL M) :
    k.IsFin ∧ 0 < k.val ∧ 9 / 2 ≤ k.val ^ 2 := by
  unfold KAPPA_GENERAL at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨r, hr, rfl⟩ := h
  have small : ∀ y : ℝ, |y| ≤ 10 → |y| ≤ omegaMax := fun y hy => by
    refine hy.trans (le_trans ?_ ten_pow_100_le_omegaMax)
    exact le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 100 ≠ 0)
  obtain ⟨tf, tv⟩ := lit_val M (x := 2) (small 2 (by rw [abs_of_nonneg] <;> norm_num))
  rw [rn_of_isFloat64 M isFloat64_two] at tv
  obtain ⟨hf, hv⟩ := lit_val M (x := 3) (small 3 (by rw [abs_of_nonneg] <;> norm_num))
  rw [rn_of_isFloat64 M isFloat64_three] at hv
  obtain ⟨rf, rv⟩ := hr.2 tf (Or.inr tv)
  rw [tv] at rv
  set q := Real.sqrt 2 with hq
  have q2 : q ^ 2 = 2 := by rw [hq]; exact Real.sq_sqrt zero_le_two
  have q1 : 7 / 5 ≤ q := by
    rw [hq]; refine Real.le_sqrt_of_sq_le ?_; norm_num
  have q3 : q ≤ 3 / 2 := by rw [hq, Real.sqrt_le_left (by norm_num)]; norm_num
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) q1
  have rv' := abs_le.1 rv
  have u0 := u_nonneg
  have u1 : 2 * u ≤ 1 / 100 := by rw [u_eq]; norm_num
  have v := mul_le_mul_of_nonneg_right u1 q0.le
  have rlo : (1 - 2 * u) * q ≤ r.val := by linarith [rv'.1]
  have rhi : r.val ≤ (1 + 2 * u) * q := by linarith [rv'.2]
  have r1 : 1 ≤ r.val := by linarith [rv'.1]
  have r0 : 0 < r.val := lt_of_lt_of_le zero_lt_one r1
  set t : ℝ := 3 / q with ht
  have tq : t * q = 3 := by rw [ht]; field_simp
  have t1 : 1 ≤ t := by rw [ht, le_div_iff₀ q0]; linarith
  have t0 : 0 ≤ t := le_trans zero_le_one t1
  have quot : 3 / r.val ≤ 5 / 2 := by
    rw [div_le_iff₀ r0]; linarith [rv'.1]
  have quot0 : 0 ≤ 3 / r.val := by positivity
  have df : (M.div_rn (lit M 3) r).IsFin := by
    rw [div_rn_finite M hf rf r0.ne', hv]
    refine (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (small _ ?_))
    rw [abs_of_nonneg quot0]; exact quot.trans (by norm_num)
  have dv := div_rn_val M hf rf df
  rw [hv] at dv
  have nrm : (2 : ℝ) ^ (-1022 : ℤ) ≤ 3 / r.val := by
    have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
    refine h.trans ?_
    rw [le_div_iff₀ r0]; linarith [rv'.2]
  have lo := rn_ge_of_normal M nrm
  have hi := rn_le_of_normal M nrm
  rw [← dv] at lo hi
  have tr : t ≤ (1 + 2 * u) * (3 / r.val) := by
    rw [mul_div_assoc', le_div_iff₀ r0]
    have := mul_le_mul_of_nonneg_left rhi t0
    have e : t * ((1 + 2 * u) * q) = (1 + 2 * u) * (t * q) := by ring
    rw [e, tq] at this
    linarith
  have dlo : (1 - 4 * u) * t ≤ (M.div_rn (lit M 3) r).val := by
    refine le_trans ?_ lo
    have k : (1 - 4 * u) * (1 + 2 * u) ≤ 1 - u := by rw [u_eq]; norm_num
    have k0 : (0 : ℝ) ≤ 1 - 4 * u := by rw [u_eq]; norm_num
    have h1 := mul_le_mul_of_nonneg_left tr k0
    have h2 := mul_le_mul_of_nonneg_right k quot0
    have e : (1 - 4 * u) * ((1 + 2 * u) * (3 / r.val)) = (1 - 4 * u) * (1 + 2 * u) * (3 / r.val) := by ring
    linarith
  have dhi : (M.div_rn (lit M 3) r).val ≤ 3 := by
    refine hi.trans ?_
    have k : (1 + u) * (5 / 2) ≤ (3 : ℝ) := by rw [u_eq]; norm_num
    exact (mul_le_mul_of_nonneg_left quot (by linarith : (0 : ℝ) ≤ 1 + u)).trans k
  obtain ⟨ff, flo, fhi⟩ := kappa_factor M
  obtain ⟨pf, pv⟩ := kappa_product M df ff t1 dlo dhi flo fhi
  refine ⟨pf, lt_of_lt_of_le zero_lt_one (t1.trans pv), ?_⟩
  have := pow_le_pow_left₀ t0 pv 2
  have e : t ^ 2 = 9 / 2 := by rw [ht, div_pow, q2]; norm_num
  rwa [e] at this

/-! ### `roots_of_unity` -/

/-- One call of `BALLS.table` for an array of exact numbers, indexed by `ι`. -/
abbrev TableCall (ι : Type) := (ι → ℝ) → Prog (ι → RealBall)

/-- What `arith/backends.md`, `BallBackend.table`, concludes (1 and 2): the balls enclose, all words are finite and
`|l| ≤ u |h| + η`. -/
def TableEncloses {ι : Type} (table : TableCall ι) : Prop :=
  ∀ X T, T ∈ table X → ∀ i, ((T i).hi.IsFin ∧ (T i).lo.IsFin ∧ (T i).rad.IsFin) ∧
    |X i - ((T i).hi.val + (T i).lo.val)| ≤ (T i).rad.val ∧ |(T i).lo.val| ≤ u * |(T i).hi.val| + etaMin

/-- The exact numbers of line 78: cosine (column 0) and sine (column 1) of `2 pi m / N`. -/
noncomputable def exactRoots (N : ℕ) : Fin N × Fin 2 → ℝ := fun p =>
  if p.2 = 0 then Real.cos (2 * Real.pi * (p.1.val : ℝ) / N) else Real.sin (2 * Real.pi * (p.1.val : ℝ) / N)

/-- `roots_of_unity`, lines 73-81. The store `ROOTS_OF_UNITY` only returns the result of an earlier call again. -/
noncomputable irreducible_def roots_of_unity (M : ArithModel) (N : ℕ) (table : TableCall (Fin N × Fin 2)) :
    Prog (Fin N → ComplexF) := do
  let T ← table (exactRoots N)
  let largest ← torch.max fun k => (T (finProdFinEquiv.symm k)).rad
  Prog.require (largest.le (lit M (2 ^ (-99 : ℤ))))
  return fun m => ((T (m, 0)).hi, (T (m, 1)).hi)

private lemma lit99 (M : ArithModel) :
    (lit M (2 ^ (-99 : ℤ))).IsFin ∧ (lit M (2 ^ (-99 : ℤ))).val = 2 ^ (-99 : ℤ) := by
  obtain ⟨h1, h2⟩ := lit_val M (x := 2 ^ (-99 : ℤ)) (by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
  refine ⟨h1, h2.trans (rn_of_isFloat64 M ?_)⟩
  have h := isFloat64_dyadic (m := 1) (e := -99) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- A finite number that is not above a number that is not above `2^-99`. -/
private lemma le_le {x y z : Float64Val} (xf : x.IsFin) (zf : z.IsFin) (h1 : x.le y) (h2 : y.le z) :
    x.val ≤ z.val := by
  obtain ⟨a, ha, rfl⟩ := exists_finite_of_isFin xf
  obtain ⟨c, hc, rfl⟩ := exists_finite_of_isFin zf
  rcases y with ⟨b, hb⟩ | _ | _ | _
  · exact le_trans (α := ℝ) h1 h2
  all_goals first | exact h1.elim | exact h2.elim

/-- A result exists if the table can give radii `≤ 2^-99` (256 bits are far more than enough). -/
theorem roots_of_unity.exists_result (M : ArithModel) {N : ℕ} (hN : 0 < N) (table : TableCall (Fin N × Fin 2))
    (tight : ∃ T ∈ table (exactRoots N), ∀ p, (T p).rad.IsFin ∧ (T p).rad.val ≤ 2 ^ (-99 : ℤ)) :
    ∃ r, r ∈ roots_of_unity M N table := by
  obtain ⟨T, hT, small⟩ := tight
  obtain ⟨l, hl⟩ := torch.exists_max (n := N * 2) (Nat.mul_pos hN two_pos) fun k => (T (finProdFinEquiv.symm k)).rad
  have le : l.le (lit M (2 ^ (-99 : ℤ))) := by
    obtain ⟨k, rfl⟩ := hl.1
    obtain ⟨f, v⟩ := small (finProdFinEquiv.symm k)
    obtain ⟨a, ha, e⟩ := exists_finite_of_isFin f
    obtain ⟨b, hb, e'⟩ := exists_finite_of_isFin (lit99 M).1
    have hv := (lit99 M).2
    rw [e'] at hv ⊢
    dsimp only
    rw [e] at v ⊢
    change a ≤ b
    change a ≤ _ at v
    change b = _ at hv
    rw [hv]; exact v
  rw [roots_of_unity_def]
  exact ⟨_, T, hT, l, hl, (), le, rfl⟩

private lemma root_eq (N m : ℕ) : root N (m : ℤ) =
    ⟨Real.cos (2 * Real.pi * (m : ℝ) / N), Real.sin (2 * Real.pi * (m : ℝ) / N)⟩ := by
  have e : root N (m : ℤ) = Complex.exp (((2 * Real.pi * (m : ℝ) / N : ℝ) : ℂ) * Complex.I) := by
    unfold root; congr 1; push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    add_zero, zero_add]

/-- The two parts of the high words against a point of the unit circle. -/
private lemma root_error {c s x y : ℝ} (unit : ‖(⟨x, y⟩ : ℂ)‖ = 1)
    (hx : |x - c| ≤ u * |c| + (2 ^ (-99 : ℤ) + etaMin)) (hy : |y - s| ≤ u * |s| + (2 ^ (-99 : ℤ) + etaMin)) :
    ‖(⟨c, s⟩ : ℂ) - ⟨x, y⟩‖ ≤ u * (1 + 1 / 2 ^ 40) ∧ ‖(⟨c, s⟩ : ℂ)‖ ≤ 1 + 2 * u := by
  set d : ℝ := 2 ^ (-99 : ℤ) + etaMin with hd
  set n : ℝ := ‖(⟨c, s⟩ : ℂ)‖ with hn
  have u0 := u_nonneg
  have n0 : 0 ≤ n := norm_nonneg _
  have n2 : n ^ 2 = c ^ 2 + s ^ 2 := by
    rw [hn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have eta : etaMin ≤ 2 ^ (-200 : ℤ) := by rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have d0 : 0 ≤ d := add_nonneg (by positivity) etaMin_nonneg
  have d1 : 3 * d ≤ 4 * 2 ^ (-99 : ℤ) := by
    have : (2 : ℝ) ^ (-200 : ℤ) * 3 ≤ 2 ^ (-99 : ℤ) := by norm_num
    linarith
  have d2 : 2 * d ^ 2 ≤ (2 ^ (-98 : ℤ)) ^ 2 := by
    have e : (2 : ℝ) ^ (-98 : ℤ) = 2 * 2 ^ (-99 : ℤ) := by norm_num
    have p : (0 : ℝ) ≤ 2 ^ (-99 : ℤ) := by positivity
    have d3 : d ≤ 4 / 3 * (2 : ℝ) ^ (-99 : ℤ) := by
      generalize (2 : ℝ) ^ (-99 : ℤ) = q at d1 ⊢
      linarith
    have := pow_le_pow_left₀ d0 d3 2
    rw [e]; nlinarith [sq_nonneg ((2 : ℝ) ^ (-99 : ℤ))]
  -- the length of the difference
  have cs : |c| + |s| ≤ 3 / 2 * n := by
    have h : (|c| + |s|) ^ 2 ≤ (3 / 2 * n) ^ 2 := by
      have a := sq_abs c
      have b := sq_abs s
      nlinarith [sq_nonneg (|c| - |s|)]
    exact le_of_sq_le_sq h (by positivity)
  have diff : ‖(⟨c, s⟩ : ℂ) - ⟨x, y⟩‖ ≤ u * n + 2 ^ (-98 : ℤ) := by
    have sq : ‖(⟨c, s⟩ : ℂ) - ⟨x, y⟩‖ ^ 2 ≤ (u * n + 2 ^ (-98 : ℤ)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      have ax : (c - x) * (c - x) ≤ (u * |c| + d) ^ 2 := by
        rw [← sq, ← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have ay : (s - y) * (s - y) ≤ (u * |s| + d) ^ 2 := by
        rw [← sq, ← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      have mid : 2 * u * d * (|c| + |s|) ≤ 2 * (u * n) * 2 ^ (-98 : ℤ) := by
        have e : (2 : ℝ) ^ (-98 : ℤ) = 2 * 2 ^ (-99 : ℤ) := by norm_num
        calc 2 * u * d * (|c| + |s|) ≤ 2 * u * d * (3 / 2 * n) :=
              mul_le_mul_of_nonneg_left cs (mul_nonneg (mul_nonneg zero_le_two u0) d0)
          _ = u * n * (3 * d) := by ring
          _ ≤ u * n * (4 * 2 ^ (-99 : ℤ)) := mul_le_mul_of_nonneg_left d1 (mul_nonneg u0 n0)
          _ = _ := by rw [e]; ring
      have a := sq_abs c
      have b := sq_abs s
      have exp : (u * |c| + d) ^ 2 + (u * |s| + d) ^ 2 =
          u ^ 2 * n ^ 2 + 2 * u * d * (|c| + |s|) + 2 * d ^ 2 := by
        rw [n2, ← a, ← b]; ring
      nlinarith
    exact le_of_sq_le_sq sq (add_nonneg (mul_nonneg u0 n0) (by positivity))
  have len : n ≤ 1 + 2 * u := by
    have t := norm_add_le ((⟨c, s⟩ : ℂ) - ⟨x, y⟩) ⟨x, y⟩
    rw [sub_add_cancel, unit, ← hn] at t
    have t' : (1 - u) * n ≤ 1 + 2 ^ (-98 : ℤ) := by linarith
    have c' : (1 : ℝ) + 2 ^ (-98 : ℤ) ≤ (1 - u) * (1 + 2 * u) := by rw [u_eq]; norm_num
    exact le_of_mul_le_mul_left (t'.trans c') one_sub_u_pos
  refine ⟨diff.trans ?_, len⟩
  have c' : u * (1 + 2 * u) + 2 ^ (-98 : ℤ) ≤ u * (1 + 1 / 2 ^ 40) := by rw [u_eq]; norm_num
  exact le_trans (by have := mul_le_mul_of_nonneg_left len u0; linarith) c'

/-- **`roots_of_unity`.** For a returned array: entry `m` is finite, within `u (1 + 2^-40)` of `e^{2 pi i m / N}`,
and of
size at most `1 + 2 u`. -/
theorem roots_of_unity.contract (M : ArithModel) {N : ℕ} {table : TableCall (Fin N × Fin 2)}
    (encloses : TableEncloses table) {out : Fin N → ComplexF} (ran : out ∈ roots_of_unity M N table) (m : Fin N) :
    (out m).IsFin ∧ ‖(out m).val - root N (m.val : ℤ)‖ ≤ u * (1 + 1 / 2 ^ 40) ∧ ‖(out m).val‖ ≤ 1 + 2 * u := by
  rw [roots_of_unity_def] at ran
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at ran
  obtain ⟨T, hT, l, hl, -, le, rfl⟩ := ran
  have e := encloses _ _ hT
  have radius : ∀ p, (T p).rad.val ≤ 2 ^ (-99 : ℤ) := by
    intro p
    have f := (e p).1.2.2
    have all : (T p).rad.le l := by
      rcases hl.2 with h | h
      · rw [h] at le; exact le.elim
      · simpa using h (finProdFinEquiv p)
    exact (le_le f (lit99 M).1 all le).trans_eq (lit99 M).2
  have part : ∀ j : Fin 2, |exactRoots N (m, j) - (T (m, j)).hi.val| ≤
      u * |(T (m, j)).hi.val| + (2 ^ (-99 : ℤ) + etaMin) := by
    intro j
    obtain ⟨-, h1, h2⟩ := e (m, j)
    have t := abs_add_le (exactRoots N (m, j) - ((T (m, j)).hi.val + (T (m, j)).lo.val)) (T (m, j)).lo.val
    have s : exactRoots N (m, j) - ((T (m, j)).hi.val + (T (m, j)).lo.val) + (T (m, j)).lo.val =
        exactRoots N (m, j) - (T (m, j)).hi.val := by ring
    rw [s] at t
    have r := radius (m, j)
    linarith
  have unit : ‖(⟨exactRoots N (m, 0), exactRoots N (m, 1)⟩ : ℂ)‖ = 1 := by
    have h : (⟨exactRoots N (m, 0), exactRoots N (m, 1)⟩ : ℂ) = root N (m.val : ℤ) := by
      rw [root_eq]; rfl
    rw [h]
    have h' : root N (m.val : ℤ) =
        Complex.exp (((2 * Real.pi * (m.val : ℝ) / N : ℝ) : ℂ) * Complex.I) := by
      unfold root; congr 1; push_cast; ring
    rw [h', Complex.norm_exp_ofReal_mul_I]
  obtain ⟨a, b⟩ := root_error unit (part 0) (part 1)
  have er : root N (m.val : ℤ) = ⟨exactRoots N (m, 0), exactRoots N (m, 1)⟩ := by rw [root_eq]; rfl
  exact ⟨⟨(e (m, 0)).1.1, (e (m, 1)).1.1⟩, er ▸ a, b⟩

/-! ### `CellSuprema.__init__`, one step: lines 187-193, 195-197, 203-209

The step: the test "the trace of `G` is 0" with the choice of `kappa`, the sampling factor, and the two scaled
Legendre tables. -/

/-- `math.pi`. -/
noncomputable def mathPi : ℝ := 884279719003555 / 2 ^ 48

/-- `math.cos`. The page assumes a relative error `2 * 10^-13` on `[0, pi/4]`. A computed argument can lie a few `u`
above `pi/4`, so the interval here is `[0, 4/5]`. -/
noncomputable def math_cos (x : Float64Val) : Prog Float64Val :=
  Lib.rel (x.IsFin ∧ 0 ≤ x.val ∧ x.val ≤ 4 / 5) (2 / 10 ^ 13) (Real.cos x.val)

/-- `math.pi * m / K` with whole numbers `m` and `K`. -/
noncomputable def angle (M : ArithModel) (m K : ℕ) : Float64Val :=
  M.div_rn (M.mul_rn (lit M mathPi) (lit M (m : ℝ))) (lit M (K : ℝ))

/-- Lines 187-193. `G i c` is the entry `(c, c)` of `G` for the coefficient and part (real or imaginary) `i`.
`.any()` is true if some number is not 0 ("not a number" counts). -/
def traceFree (M : ArithModel) {ι : Type} (G : ι → Fin 3 → Float64Val) : Prop :=
  let pair_sum := fun i => M.add_rn (G i 0) (G i 1)
  let recovered := fun i => M.sub_rn (pair_sum i) (G i 0)
  let two_sum_error := fun i => M.add_rn (M.sub_rn (G i 0) (M.sub_rn (pair_sum i) (recovered i)))
    (M.sub_rn (G i 1) (recovered i))
  ¬ ((∃ i, M.add_rn (pair_sum i) (G i 2) ≠ float64Zero) ∨ (∃ i, two_sum_error i ≠ float64Zero))

/-- `legendre_at_chebyshev_zeros(N, D)`: a table of balls with `N` rows and `D` columns. -/
abbrev LegendreCall := (N D : ℕ) → Prog (Fin N → Fin D → RealBall)

/-- The zero `x_i = cos((2i+1) pi / (2N))` of `T_N`. -/
noncomputable def chebyshevZero (N i : ℕ) : ℝ := Real.cos ((2 * i + 1) * Real.pi / (2 * N))

/-- What `suprema.md`, `legendre_at_chebyshev_zeros`, concludes. It has no Lean. -/
def LegendreEncloses (table : LegendreCall) : Prop :=
  ∀ N D T, T ∈ table N D → ∀ (i : Fin N) (a : Fin D),
    Encloses (T i a) (Real.sqrt (2 * a.val + 1) * Cells.legendre a.val (chebyshevZero N i.val))

/-- `BALLS.table` of one exact number encloses it (`arith/backends.md`, `BallBackend.table`, 1). -/
def TableContains (table : ℝ → Prog RealBall) : Prop := ∀ x b, b ∈ table x → Encloses b x

/-- What the step leaves: the test of the trace, `kappa`, the sampling factor, and the two tables. -/
structure InitStep (d os : ℕ) where
  trace_free : Prop
  kappa : Float64Val
  sampling_factor : Float64Val
  legendre_r : Fin (os * (d + 2)) → Fin (d + 3) → RealBall
  legendre_z : Fin (os * (d + 2)) → Fin (d + 1) → RealBall

open Classical in
/-- `CellSuprema.__init__`, lines 172-175 (only what the step uses), 187-199 and 200-210. `n1`, `n2` are the largest
`|n|` and `|l|` of the labels, `os` the oversampling. A conversion of a whole number that is too large raises. The
test of line 199 computes with fractions and raises for a number that is not finite. -/
noncomputable irreducible_def CellSuprema.__init__ (M : ArithModel) (legendre : LegendreCall)
    (table : ℝ → Prog RealBall) (B : Cells.Box) {ι : Type} (G : ι → Fin 3 → Float64Val) (d os n1 n2 : ℕ) :
    Prog (InitStep d os) := do
  Prog.require (2 ≤ os)
  let free ← KAPPA_TRACE_FREE M
  let general ← KAPPA_GENERAL M
  let N1 := max 1 (2 * os * n1)
  let N2 := max 1 (2 * os * n2)
  let n_rz := os * (d + 2)
  Prog.require ((N1 : ℝ) ≤ omegaMax ∧ (N2 : ℝ) ≤ omegaMax ∧ ((2 * n_rz : ℕ) : ℝ) ≤ omegaMax)
  let c1 ← math_cos (angle M (d + 2) (2 * n_rz))
  let c2 ← math_cos (angle M d (2 * n_rz))
  let c3 ← math_cos (angle M n1 N1)
  let c4 ← math_cos (angle M n2 N2)
  let sampling_factor := M.div_rn (cells.budgets.UP M) (M.mul_rn (M.mul_rn (M.mul_rn c1 c2) c3) c4)
  let h_r := M.sub_rn B.r2 B.r1
  let h_z := M.sub_rn B.z2 B.z1
  Prog.require (B.r1.IsFin ∧ B.r2.IsFin ∧ B.z1.IsFin ∧ B.z2.IsFin ∧ h_r.IsFin ∧ h_z.IsFin ∧
    h_r.val = B.r2.val - B.r1.val ∧ h_z.val = B.z2.val - B.z1.val)
  let T ← legendre n_rz (d + 3)
  let inverse_sqrt_h_r ← table (1 / Real.sqrt h_r.val)
  let inverse_sqrt_h_z ← table (1 / Real.sqrt h_z.val)
  return ⟨traceFree M G, if traceFree M G then free else general, sampling_factor,
    fun i a => ball_mul_RR M (T i a) inverse_sqrt_h_r,
    fun i b => ball_mul_RR M (T i (Fin.castLE (by omega) b)) inverse_sqrt_h_z⟩

/-! #### The trace -/

private lemma trace_step (M : ArithModel) {g1 g2 g3 : Float64Val}
    (t : M.add_rn (M.add_rn g1 g2) g3 = float64Zero)
    (e : M.add_rn (M.sub_rn g1 (M.sub_rn (M.add_rn g1 g2) (M.sub_rn (M.add_rn g1 g2) g1)))
      (M.sub_rn g2 (M.sub_rn (M.add_rn g1 g2) g1)) = float64Zero) :
    g1.IsFin ∧ g2.IsFin ∧ g3.IsFin ∧ g1.val + g2.val + g3.val = 0 := by
  have two : sum_exact M g1 g2 = (M.add_rn g1 g2, float64Zero) := by
    rw [sum_exact_def, ← e]
  obtain ⟨-, -, exact, -⟩ := sum_exact.contract M two
  obtain ⟨sf, se, -⟩ := exact trivial
  have z : float64Zero.val = 0 := rfl
  rw [z, add_zero] at se
  have tf : (M.add_rn (M.add_rn g1 g2) g3).IsFin := by rw [t]; trivial
  have g3f := (add_rn_isFin_args M tf).2
  have v := add_rn_val M tf
  rw [t, z] at v
  have err := rn_add_err M (isFloat64Unbounded_val sf) (isFloat64Unbounded_val g3f)
  rw [← v, zero_sub, abs_neg] at err
  have zero : (M.add_rn g1 g2).val + g3.val = 0 := by
    have u1 : u < 1 := by rw [u_eq]; norm_num
    have h := abs_nonneg ((M.add_rn g1 g2).val + g3.val)
    refine abs_eq_zero.1 (le_antisymm ?_ h)
    nlinarith
  exact ⟨(add_rn_isFin_args M sf).1, (add_rn_isFin_args M sf).2, g3f, by rw [← se]; exact zero⟩

/-! #### The sampling factor -/

private lemma mathPi_near : |mathPi - Real.pi| ≤ u * Real.pi ∧ 0 < mathPi ∧ mathPi ≤ 4 := by
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  refine ⟨?_, by unfold mathPi; positivity, by unfold mathPi; norm_num⟩
  have p3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have d : |mathPi - Real.pi| ≤ 3 * u := by
    rw [abs_le, u_eq]
    unfold mathPi
    constructor <;> norm_num <;> linarith
  exact d.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left p3 u_nonneg)

private lemma mathPi_double : IsFloat64 mathPi := by
  have h := isFloat64_dyadic (m := 884279719003555) (e := -48) (by norm_num) (by norm_num) (by norm_num)
  have e : mathPi = ((884279719003555 : ℤ) : ℝ) * 2 ^ (-48 : ℤ) := by unfold mathPi; norm_num
  rw [e]; exact h

/-- A whole number that fits is stored with a relative error `u`. -/
private lemma lit_nat (M : ArithModel) (m : ℕ) (h : (m : ℝ) ≤ omegaMax) :
    (lit M (m : ℝ)).IsFin ∧ |(lit M (m : ℝ)).val - m| ≤ u * m ∧ 0 ≤ (lit M (m : ℝ)).val := by
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨f, v⟩ := lit_val M (x := (m : ℝ)) (by rwa [abs_of_nonneg m0])
  have normal : (m : ℝ) = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |(m : ℝ)| := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · left; simp [h0]
    · right
      rw [abs_of_nonneg m0]
      have one : (1 : ℝ) ≤ m := by exact_mod_cast h0
      exact le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) one
  have r := rn_rel_err M normal
  rw [abs_of_nonneg m0] at r
  exact ⟨f, v ▸ r, v ▸ rn_nonneg M m0⟩

/-- The computed argument of the cosine against the exact angle `pi m / K`, for `m / K ≤ 1/4`. -/
private lemma angle_spec (M : ArithModel) {m K : ℕ} (K0 : 0 < K) (quarter : 4 * m ≤ K) (big : (K : ℝ) ≤ omegaMax) :
    (angle M m K).IsFin ∧ 0 ≤ (angle M m K).val ∧ (angle M m K).val ≤ 4 / 5 ∧
      |(angle M m K).val - Real.pi * m / K| ≤ 5 * u := by
  have Kpos : (0 : ℝ) < K := by exact_mod_cast K0
  have mK : (4 : ℝ) * m ≤ K := by exact_mod_cast quarter
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have mbig : (m : ℝ) ≤ omegaMax := by linarith
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
  obtain ⟨mf, me, mn⟩ := lit_nat M m mbig
  obtain ⟨kf, ke, kn⟩ := lit_nat M K big
  obtain ⟨pn, p0, p4⟩ := mathPi_near
  obtain ⟨pf, pv⟩ := lit_val M (x := mathPi) (by
    rw [abs_of_nonneg p0.le]; exact small_le_omega (p4.trans (by norm_num)))
  rw [rn_of_isFloat64 M mathPi_double] at pv
  set p := (lit M mathPi).val with hp
  set mh := (lit M (m : ℝ)).val with hmh
  set kh := (lit M (K : ℝ)).val with hkh
  set t : ℝ := Real.pi * m / K with ht
  have pi0 := Real.pi_pos
  have pi4 : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 0.7855 := by
    rw [ht, div_le_iff₀ Kpos]
    have := mul_le_mul pi4 (show (m : ℝ) ≤ K / 4 by linarith) m0 (by norm_num)
    linarith
  obtain ⟨k1, k2⟩ := abs_le.1 ke
  obtain ⟨m1, m2⟩ := abs_le.1 me
  have khpos : 0 < kh := by nlinarith
  -- the product
  have y0 : 0 ≤ p * mh := by rw [pv]; exact mul_nonneg p0.le mn
  have pnormal : p * mh = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |p * mh| := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · left
      have : mh = 0 := by
        have : |mh - (m : ℝ)| ≤ 0 := me.trans (by simp [h0])
        have := abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
        rw [h0] at this; simpa using this
      rw [this, mul_zero]
    · right
      rw [abs_of_nonneg y0]
      have one : (1 : ℝ) ≤ m := by exact_mod_cast h0
      have mh1 : (1 / 2 : ℝ) ≤ mh := by nlinarith
      have p3 : (3 : ℝ) ≤ p := by rw [pv]; unfold mathPi; norm_num
      have : (1 : ℝ) ≤ p * mh := by nlinarith
      exact le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) this
  have yr := rn_rel_err M pnormal
  rw [abs_of_nonneg y0] at yr
  have yb : |M.rn (p * mh)| ≤ omegaMax := by
    rw [abs_of_nonneg (rn_nonneg M y0)]
    have h1 : M.rn (p * mh) ≤ (1 + u) * (p * mh) := by linarith [(abs_le.1 yr).2]
    have h2 : p * mh ≤ 3.1416 * ((1 + u) * m) := by
      refine mul_le_mul ?_ (by linarith) mn (by norm_num)
      rw [pv]; unfold mathPi; norm_num
    have h3 : (1 + u) * (p * mh) ≤ 4 * m := by
      refine le_trans (mul_le_mul_of_nonneg_left h2 (by linarith)) ?_
      have c : (1 + u) * (3.1416 * (1 + u)) ≤ 4 := by rw [u_eq]; norm_num
      calc (1 + u) * (3.1416 * ((1 + u) * m)) = ((1 + u) * (3.1416 * (1 + u))) * m := by ring
        _ ≤ 4 * m := mul_le_mul_of_nonneg_right c m0
    linarith
  have mulf : (M.mul_rn (lit M mathPi) (lit M (m : ℝ))).IsFin := by
    rw [mul_rn_finite M pf mf, ← hp, ← hmh]
    exact (roundRNVal_isFin_iff M).2 yb
  have mulv : (M.mul_rn (lit M mathPi) (lit M (m : ℝ))).val = M.rn (p * mh) := by
    rw [mul_rn_val M mulf, ← hp, ← hmh]
  set y := M.rn (p * mh) with hy
  have yn : 0 ≤ y := rn_nonneg M y0
  -- the quotient `y / kh` against `t`
  have low : (1 - u) ^ 2 / (1 + u) * (Real.pi * (1 - u) * m / K) ≤ y / kh * 1 ∧ True := by
    refine ⟨?_, trivial⟩
    rw [mul_one]
    have a1 : Real.pi * (1 - u) ≤ p := by
      rw [pv]; linarith [(abs_le.1 pn).1]
    have a2 : (1 - u) * m ≤ mh := by linarith
    have a3 : (1 - u) * (p * mh) ≤ y := by linarith [(abs_le.1 yr).1]
    have a4 : kh ≤ (1 + u) * K := by linarith
    have a5 : (1 - u) * ((Real.pi * (1 - u)) * ((1 - u) * m)) ≤ y := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) a3
      exact mul_le_mul a1 a2 (mul_nonneg (by linarith) m0) (by rw [pv]; exact p0.le)
    rw [le_div_iff₀ khpos]
    refine le_trans (mul_le_mul_of_nonneg_left a4 ?_) (le_trans (le_of_eq ?_) a5)
    · exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (div_nonneg (mul_nonneg (mul_nonneg pi0.le
        (by linarith)) m0) Kpos.le)
    · field_simp
  have high : y / kh ≤ (1 + u) ^ 3 / (1 - u) * t := by
    have a1 : p ≤ Real.pi * (1 + u) := by rw [pv]; linarith [(abs_le.1 pn).2]
    have a2 : mh ≤ (1 + u) * m := by linarith
    have a3 : y ≤ (1 + u) * (p * mh) := by linarith [(abs_le.1 yr).2]
    have a4 : (1 - u) * K ≤ kh := by linarith
    have a5 : y ≤ (1 + u) * ((Real.pi * (1 + u)) * ((1 + u) * m)) :=
      a3.trans (mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 mn (mul_nonneg pi0.le (by linarith))) (by linarith))
    rw [div_le_iff₀ khpos]
    refine a5.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a4 ?_))
    · rw [ht]
      have : (1 : ℝ) - u ≠ 0 := by linarith
      field_simp
    · exact mul_nonneg (div_nonneg (pow_nonneg (by linarith) 3) (by linarith)) t0
  have q0 : 0 ≤ y / kh := div_nonneg yn khpos.le
  have qhi : y / kh ≤ t + 41 / 10 * u * t := by
    refine high.trans ?_
    have c : (1 + u) ^ 3 / (1 - u) ≤ 1 + 41 / 10 * u := by
      rw [div_le_iff₀ (by linarith), u_eq]; norm_num
    exact (mul_le_mul_of_nonneg_right c t0).trans_eq (by ring)
  have qlo : t - 41 / 10 * u * t ≤ y / kh := by
    have h := low.1
    rw [mul_one] at h
    refine le_trans ?_ h
    have c : 1 - 41 / 10 * u ≤ (1 - u) ^ 2 / (1 + u) * (1 - u) := by
      rw [show (1 - u) ^ 2 / (1 + u) * (1 - u) = (1 - u) ^ 3 / (1 + u) by ring, le_div_iff₀ (by linarith), u_eq]
      norm_num
    have e : (1 - u) ^ 2 / (1 + u) * (Real.pi * (1 - u) * m / K) = (1 - u) ^ 2 / (1 + u) * (1 - u) * t := by
      rw [ht]; ring
    rw [e]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right c t0)
  have ut : u * t ≤ u * 0.7855 := mul_le_mul_of_nonneg_left t1 u0
  have qr := abs_rn_sub_le_of_nonneg M q0
  have eta : etaMin ≤ u / 100 := by
    rw [etaMin_eq, u_eq]
    have : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact this.trans (by norm_num)
  have u6 : u * 0.7855 ≤ 1 / 10 ^ 6 := by rw [u_eq]; norm_num
  have qs : y / kh ≤ 0.786 := by linarith
  have total : |M.rn (y / kh) - t| ≤ 5 * u := by
    have uq : u * (y / kh) ≤ u * 0.786 := mul_le_mul_of_nonneg_left qs u0
    obtain ⟨q1, q2⟩ := abs_le.1 qr
    rw [abs_le]
    constructor <;> linarith
  have rb : M.rn (y / kh) ≤ 4 / 5 := by
    have := (abs_le.1 total).2
    linarith
  have r0 : 0 ≤ M.rn (y / kh) := rn_nonneg M q0
  have eq : angle M m K = roundRNVal M.rn M.rn_mem (y / kh) := by
    unfold angle
    rw [div_rn_finite M mulf kf (by rw [← hkh]; exact khpos.ne'), mulv, ← hkh]
  have fin : (angle M m K).IsFin := by
    rw [eq]
    refine (roundRNVal_isFin_iff M).2 ?_
    rw [abs_of_nonneg r0]
    exact rb.trans (le_trans (by norm_num) two_le_omegaMax)
  have val : (angle M m K).val = M.rn (y / kh) := by
    rw [eq] at fin ⊢
    exact roundRNVal_val M fin
  exact ⟨fin, val ▸ r0, val ▸ rb, val ▸ total⟩

/-- One computed cosine against the exact one. -/
private lemma cos_spec (M : ArithModel) {m K : ℕ} (K0 : 0 < K) (quarter : 4 * m ≤ K) (big : (K : ℝ) ≤ omegaMax)
    {c : Float64Val} (hc : c ∈ math_cos (angle M m K)) :
    c.IsFin ∧ 69 / 100 ≤ c.val ∧ c.val ≤ 101 / 100 ∧ 0 < Real.cos (Real.pi * m / K) ∧
      c.val ≤ Real.cos (Real.pi * m / K) * ((1 + 8 * u) * (1 + 2 / 10 ^ 13)) := by
  obtain ⟨f, x0, x1, err⟩ := angle_spec M K0 quarter big
  set x := (angle M m K).val with hx
  set t : ℝ := Real.pi * m / K with ht
  have Kpos : (0 : ℝ) < K := by exact_mod_cast K0
  have mK : (4 : ℝ) * m ≤ K := by exact_mod_cast quarter
  have t0 : 0 ≤ t := by have := Real.pi_pos; positivity
  have t1 : t ≤ Real.pi / 4 := by
    rw [ht, div_le_iff₀ Kpos]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ K / 4 by linarith) Real.pi_pos.le
    linarith
  have c7 : (707 / 1000 : ℝ) ≤ Real.cos t := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi t0 (by linarith [Real.pi_pos]) t1
    rw [Real.cos_pi_div_four] at h
    have s : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by rw [u_eq]; norm_num
  have near : |Real.cos x - Real.cos t| ≤ 5 * u := (Real.abs_cos_sub_cos_le x t).trans err
  obtain ⟨n1, n2⟩ := abs_le.1 near
  have cx0 : (706 / 1000 : ℝ) ≤ Real.cos x := by linarith
  have cx1 : Real.cos x ≤ 1 := Real.cos_le_one x
  obtain ⟨cf, ce⟩ := hc ⟨f, x0, x1⟩ (Or.inr (by
      rw [abs_of_nonneg (by linarith)]
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -10))
        (le_trans (by norm_num) cx0))) (by
      rw [abs_of_nonneg (by linarith)]
      have := two_le_omegaMax
      linarith)
  rw [abs_of_nonneg (show 0 ≤ Real.cos x by linarith)] at ce
  obtain ⟨c1, c2⟩ := abs_le.1 ce
  have up : Real.cos x ≤ Real.cos t * (1 + 8 * u) := by
    have h : 5 * u ≤ Real.cos t * (8 * u) := by
      have := mul_le_mul_of_nonneg_right c7 (show 0 ≤ 8 * u by linarith)
      linarith
    linarith
  refine ⟨cf, by nlinarith, by nlinarith, by linarith, ?_⟩
  calc c.val ≤ Real.cos x * (1 + 2 / 10 ^ 13) := by linarith
    _ ≤ Real.cos t * (1 + 8 * u) * (1 + 2 / 10 ^ 13) := mul_le_mul_of_nonneg_right up (by norm_num)
    _ = _ := by ring

/-- A product of two numbers in `[1/10, 3]`, rounded. -/
private lemma prod_spec (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin) {la lb ha hb : ℝ}
    (a1 : la ≤ a.val) (b1 : lb ≤ b.val) (a2 : a.val ≤ ha) (b2 : b.val ≤ hb) (la0 : 1 / 10 ≤ la) (lb0 : 1 / 10 ≤ lb)
    (hh : ha * hb ≤ 3) :
    (M.mul_rn a b).IsFin ∧ la * lb * (1 - u) ≤ (M.mul_rn a b).val ∧ (M.mul_rn a b).val ≤ ha * hb * (1 + u) ∧
      (M.mul_rn a b).val ≤ a.val * b.val * (1 + u) := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by rw [u_eq]; norm_num
  have x0 : (1 / 100 : ℝ) ≤ a.val * b.val := by
    have := mul_le_mul (la0.trans a1) (lb0.trans b1) (by norm_num) (by linarith)
    linarith
  have x1 : a.val * b.val ≤ ha * hb := mul_le_mul a2 b2 (by linarith) (by linarith)
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val * b.val := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-10 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact this.trans (le_trans (by norm_num) x0)
  have lo := rn_ge_of_normal M normal
  have hi := rn_le_of_normal M normal
  have rb : |M.rn (a.val * b.val)| ≤ omegaMax := by
    rw [abs_of_nonneg (rn_nonneg M (by linarith))]
    have h16 : (16 : ℝ) ≤ omegaMax := small_le_omega le_rfl
    have : (1 + u) * (a.val * b.val) ≤ (1 + 1 / 10 ^ 6) * 3 :=
      mul_le_mul (by linarith) (x1.trans hh) (by linarith) (by norm_num)
    linarith
  have fin : (M.mul_rn a b).IsFin := by
    rw [mul_rn_finite M af bf]; exact (roundRNVal_isFin_iff M).2 rb
  have val := mul_rn_val M fin
  refine ⟨fin, ?_, ?_, ?_⟩
  · rw [val]
    refine le_trans ?_ lo
    rw [mul_comm (1 - u)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul a1 b1 (by linarith) (by linarith)) (by linarith)
  · rw [val]
    refine hi.trans ?_
    rw [mul_comm (1 + u)]
    exact mul_le_mul_of_nonneg_right x1 (by linarith)
  · rw [val]; linarith

/-- Lines 195-197: `UP` divided by the rounded product of the four cosines. -/
private lemma factor_spec (M : ArithModel) {c1 c2 c3 c4 : Float64Val} {t1 t2 t3 t4 : ℝ}
    (h1 : c1.IsFin ∧ 69 / 100 ≤ c1.val ∧ c1.val ≤ 101 / 100 ∧ 0 < t1 ∧ c1.val ≤ t1 * ((1 + 8 * u) * (1 + 2 / 10 ^ 13)))
    (h2 : c2.IsFin ∧ 69 / 100 ≤ c2.val ∧ c2.val ≤ 101 / 100 ∧ 0 < t2 ∧ c2.val ≤ t2 * ((1 + 8 * u) * (1 + 2 / 10 ^ 13)))
    (h3 : c3.IsFin ∧ 69 / 100 ≤ c3.val ∧ c3.val ≤ 101 / 100 ∧ 0 < t3 ∧ c3.val ≤ t3 * ((1 + 8 * u) * (1 + 2 / 10 ^ 13)))
    (h4 : c4.IsFin ∧ 69 / 100 ≤ c4.val ∧ c4.val ≤ 101 / 100 ∧ 0 < t4 ∧
      c4.val ≤ t4 * ((1 + 8 * u) * (1 + 2 / 10 ^ 13))) :
    let F := M.div_rn (cells.budgets.UP M) (M.mul_rn (M.mul_rn (M.mul_rn c1 c2) c3) c4)
    F.IsFin ∧ 1 / (t1 * t2 * t3 * t4) ≤ F.val ∧ F.val ≤ 16 := by
  intro F
  obtain ⟨f1, l1, g1, p1, e1⟩ := h1
  obtain ⟨f2, l2, g2, p2, e2⟩ := h2
  obtain ⟨f3, l3, g3, p3, e3⟩ := h3
  obtain ⟨f4, l4, g4, p4, e4⟩ := h4
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by rw [u_eq]; norm_num
  obtain ⟨q1, q1l, q1h, q1e⟩ := prod_spec M f1 f2 l1 l2 g1 g2 (by norm_num) (by norm_num) (by norm_num)
  set p12 := M.mul_rn c1 c2
  have l12 : (47 / 100 : ℝ) ≤ p12.val := le_trans (by rw [u_eq]; norm_num) q1l
  have g12 : p12.val ≤ 103 / 100 := le_trans q1h (by rw [u_eq]; norm_num)
  obtain ⟨q2, q2l, q2h, q2e⟩ := prod_spec M q1 f3 l12 l3 g12 g3 (by norm_num) (by norm_num) (by norm_num)
  set p123 := M.mul_rn p12 c3
  have l123 : (32 / 100 : ℝ) ≤ p123.val := le_trans (by rw [u_eq]; norm_num) q2l
  have g123 : p123.val ≤ 105 / 100 := le_trans q2h (by rw [u_eq]; norm_num)
  obtain ⟨q3, q3l, q3h, q3e⟩ := prod_spec M q2 f4 l123 l4 g123 g4 (by norm_num) (by norm_num) (by norm_num)
  set p := M.mul_rn p123 c4 with hp
  have pl : (22 / 100 : ℝ) ≤ p.val := le_trans (by rw [u_eq]; norm_num) q3l
  have ph : p.val ≤ 11 / 10 := le_trans q3h (by rw [u_eq]; norm_num)
  have pe : p.val ≤ c1.val * c2.val * c3.val * c4.val * (1 + u) ^ 3 := by
    have a : p12.val * c3.val ≤ c1.val * c2.val * (1 + u) * c3.val := mul_le_mul_of_nonneg_right q1e (by linarith)
    have b : p123.val ≤ c1.val * c2.val * c3.val * (1 + u) ^ 2 := by
      refine q2e.trans ((mul_le_mul_of_nonneg_right a (by linarith)).trans_eq (by ring))
    refine q3e.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b (by linarith : (0:ℝ) ≤ c4.val))
      (by linarith)).trans_eq (by ring))
  obtain ⟨upf, upv⟩ := cells.budgets.UP_val M
  have p0 : 0 < p.val := by linarith
  set T := t1 * t2 * t3 * t4 with hT
  have T0 : 0 < T := by positivity
  set K : ℝ := (1 + 8 * u) * (1 + 2 / 10 ^ 13) with hK
  have pT : p.val ≤ T * (K ^ 4 * (1 + u) ^ 3) := by
    have c0 : ∀ c : Float64Val, 69 / 100 ≤ c.val → 0 ≤ c.val := fun c h => by linarith
    have K0 : 0 ≤ K := by positivity
    have prod : c1.val * c2.val * c3.val * c4.val ≤ (t1 * K) * (t2 * K) * (t3 * K) * (t4 * K) :=
      mul_le_mul (mul_le_mul (mul_le_mul e1 e2 (c0 _ l2) (mul_nonneg p1.le K0)) e3 (c0 _ l3)
        (mul_nonneg (mul_nonneg p1.le K0) (mul_nonneg p2.le K0))) e4 (c0 _ l4)
        (mul_nonneg (mul_nonneg (mul_nonneg p1.le K0) (mul_nonneg p2.le K0)) (mul_nonneg p3.le K0))
    refine pe.trans ((mul_le_mul_of_nonneg_right prod (by positivity)).trans_eq ?_)
    rw [hT]; ring
  have quot0 : 0 < (1 + 9008 * u) / p.val := div_pos (by linarith) p0
  have quot1 : (1 + 9008 * u) / p.val ≤ 5 := by
    rw [div_le_iff₀ p0]; linarith
  have quot2 : 1 / 2 ≤ (1 + 9008 * u) / p.val := by
    rw [le_div_iff₀ p0]; linarith
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 + 9008 * u) / p.val := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-10 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact this.trans (le_trans (by norm_num) quot2)
  have lo := rn_ge_of_normal M normal
  have hi := rn_le_of_normal M normal
  have eq : F = roundRNVal M.rn M.rn_mem ((1 + 9008 * u) / p.val) := by
    change M.div_rn (cells.budgets.UP M) p = _
    rw [div_rn_finite M upf q3 p0.ne', upv]
  have fin : F.IsFin := by
    rw [eq]
    refine (roundRNVal_isFin_iff M).2 ?_
    rw [abs_of_nonneg (rn_nonneg M quot0.le)]
    have h16 : (16 : ℝ) ≤ omegaMax := small_le_omega le_rfl
    have : (1 + u) * ((1 + 9008 * u) / p.val) ≤ (1 + 1 / 10 ^ 6) * 5 :=
      mul_le_mul (by linarith) quot1 quot0.le (by norm_num)
    linarith
  have val : F.val = M.rn ((1 + 9008 * u) / p.val) := by
    rw [eq] at fin ⊢; exact roundRNVal_val M fin
  have top : F.val ≤ 16 := by
    rw [val]
    have h5 : (1 + u) * ((1 + 9008 * u) / p.val) ≤ (1 + 1 / 10 ^ 6) * 5 :=
      mul_le_mul (by linarith) quot1 quot0.le (by norm_num)
    exact hi.trans (h5.trans (by norm_num))
  refine ⟨fin, ?_, top⟩
  rw [val]
  refine le_trans ?_ lo
  have cst : K ^ 4 * (1 + u) ^ 3 ≤ (1 - u) * (1 + 9008 * u) := by rw [hK, u_eq]; norm_num
  rw [← mul_div_assoc, div_le_div_iff₀ T0 p0, one_mul]
  refine pT.trans ?_
  rw [mul_comm T]
  exact mul_le_mul_of_nonneg_right cst T0.le

/-! #### The tables -/

private lemma table_spec (M : ArithModel) {t b : RealBall} {a : ℕ} {s z h : ℝ}
    (ht : Encloses t (Real.sqrt (2 * a + 1) * Cells.legendre a z)) (hb : Encloses b (1 / Real.sqrt h))
    (lo : ℝ) (hh : h ≠ 0 → (2 * (lo + h * (z + 1) / 2) - lo - (lo + h)) / h = z)
    (hs : s = lo + h) :
    Encloses (ball_mul_RR M t b) (Cells.onBasis lo s a (lo + h * (z + 1) / 2)) := by
  have m := (ball_mul_RR.contract M t b).1 _ _ ht hb
  have e : Cells.onBasis lo s a (lo + h * (z + 1) / 2) =
      Real.sqrt (2 * a + 1) * Cells.legendre a z * (1 / Real.sqrt h) := by
    have hd : s - lo = h := by rw [hs]; ring
    unfold Cells.onBasis
    rw [hd, Real.sqrt_div (by positivity), hs]
    rcases eq_or_ne h 0 with h0 | h0
    · simp [h0]
    · rw [hh h0]; ring
  rw [e]; exact m

/-! #### The contract of the step -/

/-- **`CellSuprema.__init__`, the step.** For a returned state:
* if the trace test passes, `G` is finite and its trace is exactly 0 for every coefficient and part;
* `kappa` is finite and positive with `kappa^2 >= 7/2`, and `kappa^2 >= 9/2` unless the trace is 0 everywhere;
* `sampling_factor` is finite and at least `1 / (cos(pi (d+2) / (2N)) cos(pi d / (2N)) cos(pi n1 / N1) cos(pi n2 / N2))`
  with `N = os (d+2)`, `N1 = max(1, 2 os n1)`, `N2 = max(1, 2 os n2)`, and at most 16 (all four angles are at most
  `pi/4`, since `os ≥ 2`; the page does not say this);
* the tables enclose `p_a(r_i)`, `a ≤ d+2`, and `q_b(z_j)`, `b ≤ d`, at the nodes whose scaled variables are the zeros
  of `T_N`. -/
theorem CellSuprema.__init__.contract (M : ArithModel) {legendre : LegendreCall} {table : ℝ → Prog RealBall}
    (legendre_encloses : LegendreEncloses legendre) (table_contains : TableContains table) {B : Cells.Box}
    {ι : Type} {G : ι → Fin 3 → Float64Val} {d os n1 n2 : ℕ} {out : InitStep d os}
    (ran : out ∈ CellSuprema.__init__ M legendre table B G d os n1 n2) :
    (out.trace_free → ∀ i, (∀ c, (G i c).IsFin) ∧ (G i 0).val + (G i 1).val + (G i 2).val = 0) ∧
    (out.kappa.IsFin ∧ 0 < out.kappa.val ∧ 7 / 2 ≤ out.kappa.val ^ 2 ∧
      (¬ (∀ i, (∀ c, (G i c).IsFin) ∧ (G i 0).val + (G i 1).val + (G i 2).val = 0) → 9 / 2 ≤ out.kappa.val ^ 2)) ∧
    (out.sampling_factor.IsFin ∧
      1 / (Real.cos (Real.pi * (d + 2 : ℕ) / (2 * (os * (d + 2)) : ℕ)) *
        Real.cos (Real.pi * d / (2 * (os * (d + 2)) : ℕ)) *
        Real.cos (Real.pi * n1 / (max 1 (2 * os * n1) : ℕ)) *
        Real.cos (Real.pi * n2 / (max 1 (2 * os * n2) : ℕ))) ≤ out.sampling_factor.val ∧
      out.sampling_factor.val ≤ 16) ∧
    (∀ i a, Encloses (out.legendre_r i a) (Cells.onBasis B.r1.val B.r2.val a.val
      (B.r1.val + (B.r2.val - B.r1.val) * (chebyshevZero (os * (d + 2)) i.val + 1) / 2))) ∧
    (∀ j b, Encloses (out.legendre_z j b) (Cells.onBasis B.z1.val B.z2.val b.val
      (B.z1.val + (B.z2.val - B.z1.val) * (chebyshevZero (os * (d + 2)) j.val + 1) / 2))) := by
  rw [CellSuprema.__init___def] at ran
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at ran
  obtain ⟨-, os2, kf, hkf, kg, hkg, -, ⟨b1, b2, b3⟩, c1, h1, c2, h2, c3, h3, c4, h4, -, ⟨-, -, -, -, -, -, er, ez⟩, T, hT, ir, hir,
    
    iz, hiz, rfl⟩ := ran
  have n_rz : 0 < os * (d + 2) := Nat.mul_pos (by omega) (by omega)
  have q1 : 4 * (d + 2) ≤ 2 * (os * (d + 2)) := by
    have := Nat.mul_le_mul_right (d + 2) os2
    omega
  have q2 : 4 * d ≤ 2 * (os * (d + 2)) := by omega
  have q3 : ∀ n, 4 * n ≤ max 1 (2 * os * n) := by
    intro n
    have := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 os2)
    omega
  have p1 : ∀ n, 0 < max 1 (2 * os * n) := fun n => by omega
  have zero : traceFree M G → ∀ i, (∀ c, (G i c).IsFin) ∧ (G i 0).val + (G i 1).val + (G i 2).val = 0 := by
    intro free i
    unfold traceFree at free
    simp only [not_or, not_exists, not_not] at free
    obtain ⟨g0, g1, g2, z⟩ := trace_step M (free.1 i) (free.2 i)
    exact ⟨fun c => by fin_cases c <;> assumption, z⟩
  have kf' := kappa_trace_free_spec M hkf
  have kg' := kappa_general_spec M hkg
  refine ⟨fun free i => zero free i, ?_, ?_, fun i a => ?_, fun j b => ?_⟩
  · dsimp only
    split_ifs with free
    · exact ⟨kf'.1, kf'.2.1, kf'.2.2, fun n => absurd (zero free) n⟩
    · exact ⟨kg'.1, kg'.2.1, le_trans (by norm_num) kg'.2.2, fun _ => kg'.2.2⟩
  · exact factor_spec M (cos_spec M (by omega) q1 b3 h1) (cos_spec M (by omega) q2 b3 h2)
      (cos_spec M (p1 n1) (q3 n1) b1 h3) (cos_spec M (p1 n2) (q3 n2) b2 h4)
  · have t := legendre_encloses _ _ _ hT i a
    have s := table_contains _ _ hir
    rw [er] at s
    exact table_spec M t s B.r1.val (fun h0 => by field_simp; ring) (by ring)
  · have t := legendre_encloses _ _ _ hT j (Fin.castLE (by omega) b)
    have s := table_contains _ _ hiz
    rw [ez] at s
    exact table_spec M t s B.z1.val (fun h0 => by field_simp; ring) (by ring)

/-! #### All assumptions at once -/

private lemma unknown_real (x : ℝ) : ∃ b : RealBall, Encloses b x := by
  have h := BallOf.unknown_encloses .real (z := (x : ℂ)) fun _ => by simp
  exact ⟨BallOf.unknown .real, h.1⟩

/-- A result exists: the unit cell, degree 0, oversampling 2, the label `(0, 0)`, tables that claim nothing. -/
theorem CellSuprema.__init__.exists_example (M : ArithModel) :
    ∃ (legendre : LegendreCall) (table : ℝ → Prog RealBall) (B : Cells.Box) (out : InitStep 0 2),
      LegendreEncloses legendre ∧ TableContains table ∧ B.Valid ∧
      out ∈ CellSuprema.__init__ M legendre table B (fun _ : Unit => fun _ => float64Zero) 0 2 0 0 := by
  let legendre : LegendreCall := fun N D => Prog.any fun T => ∀ (i : Fin N) (a : Fin D),
    Encloses (T i a) (Real.sqrt (2 * a.val + 1) * Cells.legendre a.val (chebyshevZero N i.val))
  let table : ℝ → Prog RealBall := fun x => Prog.any fun b => Encloses b x
  let B : Cells.Box := ⟨float64Zero, float64One, float64Zero, float64One⟩
  have valid : B.Valid := ⟨trivial, trivial, trivial, trivial, le_rfl,
    by simp [B, float64Zero, float64One, Float64Val.val], by simp [B, float64Zero, float64One, Float64Val.val]⟩
  have one : M.sub_rn float64One float64Zero = float64One := by
    rw [sub_rn_eq_add_rn_neg]
    have v : float64One.val + float64Zero.neg.val = 1 := by
      rw [val_float64One, val_neg, val_float64Zero, neg_zero, add_zero]
    have d : IsFloat64 (float64One.val + float64Zero.neg.val) := by
      rw [v]
      have h := isFloat64_dyadic (m := 1) (e := 0) (by norm_num) (by norm_num) (by norm_num)
      simpa using h
    rw [add_rn_of_exact M isFin_float64One (isFin_neg_iff.2 (show float64Zero.IsFin from trivial)) d]
    exact eq_of_isFin_val trivial isFin_float64One (by
      change float64One.val + float64Zero.neg.val = float64One.val
      rw [v, val_float64One])
  have big : ∀ k : ℕ, k ≤ 16 → (k : ℝ) ≤ omegaMax := fun k hk => by
    have h16 : (16 : ℝ) ≤ omegaMax := small_le_omega le_rfl
    exact le_trans (by exact_mod_cast hk) h16
  have cos : ∀ x, ∃ c, c ∈ math_cos x := fun x => Lib.exists_rel (by rw [u_eq]; norm_num)
  obtain ⟨c1, h1⟩ := cos (angle M (0 + 2) (2 * (2 * (0 + 2))))
  obtain ⟨c2, h2⟩ := cos (angle M 0 (2 * (2 * (0 + 2))))
  obtain ⟨c3, h3⟩ := cos (angle M 0 (max 1 (2 * 2 * 0)))
  choose T hT using fun (i : Fin (2 * (0 + 2))) (a : Fin (0 + 3)) =>
    unknown_real (Real.sqrt (2 * a.val + 1) * Cells.legendre a.val (chebyshevZero (2 * (0 + 2)) i.val))
  obtain ⟨ir, hir⟩ := unknown_real (1 / Real.sqrt (M.sub_rn B.r2 B.r1).val)
  obtain ⟨iz, hiz⟩ := unknown_real (1 / Real.sqrt (M.sub_rn B.z2 B.z1).val)
  obtain ⟨p, hp⟩ := exists_pow_half M (lit M (7 / 2))
  obtain ⟨q, hq⟩ := exists_pow_half M (lit M 2)
  have hkf : M.mul_rn p (M.add_rn float64One (lit M (1 / 10 ^ 15))) ∈ KAPPA_TRACE_FREE M := by
    unfold KAPPA_TRACE_FREE
    simp only [Prog.mem_bind, Prog.mem_pure]
    exact ⟨p, hp, rfl⟩
  have hkg : M.mul_rn (M.div_rn (lit M 3) q) (M.add_rn float64One (lit M (1 / 10 ^ 15))) ∈ KAPPA_GENERAL M := by
    unfold KAPPA_GENERAL
    simp only [Prog.mem_bind, Prog.mem_pure]
    exact ⟨q, hq, rfl⟩
  classical
  refine ⟨legendre, table, B, ⟨traceFree M (fun _ : Unit => fun _ => float64Zero),
    if traceFree M (fun _ : Unit => fun _ => float64Zero) then
      M.mul_rn p (M.add_rn float64One (lit M (1 / 10 ^ 15)))
    else M.mul_rn (M.div_rn (lit M 3) q) (M.add_rn float64One (lit M (1 / 10 ^ 15))),
    M.div_rn (cells.budgets.UP M) (M.mul_rn (M.mul_rn (M.mul_rn c1 c2) c3) c3),
    fun i a => ball_mul_RR M (T i a) ir, fun i b => ball_mul_RR M (T i (Fin.castLE (by omega) b)) iz⟩,
    fun _ _ _ h => h, fun _ _ h => h, valid, ?_⟩
  have exact : (M.sub_rn B.r2 B.r1).IsFin ∧ (M.sub_rn B.r2 B.r1).val = B.r2.val - B.r1.val := by
    change (M.sub_rn float64One float64Zero).IsFin ∧ (M.sub_rn float64One float64Zero).val =
      float64One.val - float64Zero.val
    rw [one, val_float64Zero, sub_zero]; exact ⟨isFin_float64One, rfl⟩
  rw [CellSuprema.__init___def]
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure]
  refine ⟨(), le_rfl, _, hkf, _, hkg, (), ⟨big _ (by omega), big _ (by omega), big _ (by omega)⟩, c1, h1, c2, h2,
    c3, h3, c3, h3,
    (), ⟨trivial, trivial, trivial, trivial, exact.1, exact.1, exact.2, exact.2⟩, T, hT, ir, hir, iz, hiz, rfl⟩

/-! ### `sampled_bound`, lines 140-143: the number `err`

`A` holds the arguments of the kernel (`A.V` are the high words `mid`), `F` the exact numbers and the radii
(`Audit/cells/kernels/sampled_bound.lean`). -/

namespace sampled_bound

/-- Line 140: (4n + 3G + 16)·u, with n harmonics and G groups. -/
noncomputable def chain (M : ArithModel) (A : Arguments) : Float64Val :=
  lit M (((4 * A.n_harm + 3 * A.n_groups + 16 : ℕ) : ℝ) * 2 ^ (-53 : ℤ))

/-- Line 141, one harmonic. -/
noncomputable def term (M : ArithModel) (A : Arguments) (F : Field) (x h c : ℕ) : Float64Val :=
  let mid := A.V (A.place x h c)
  M.mul_rn (lit M (101 / 100))
    (M.add_rn (M.mul_rn (chain M A) (M.add_rn mid.1.abs mid.2.abs)) (M.mul_rn float64Two (F.rad x h c)))

/-- Lines 140-143. -/
noncomputable irreducible_def error (M : ArithModel) (A : Arguments) (F : Field) : Prog Float64Val := do
  let per_point ← Prog.each fun x : Fin A.n_points => Prog.each fun c : Fin A.shape.nc =>
    torch.sum M fun h : Fin A.n_harm => term M A F x.val h.val c.val
  let sums ← Prog.each fun x => torch.sum M fun c => M.mul_rn (per_point x c) (per_point x c)
  let frobenius_squared ← torch.max sums
  let root ← pow_half_proved frobenius_squared
  return M.add_rn (M.mul_rn (M.mul_rn root float64Two) (lit M (1 + 2 ^ (-30 : ℤ)))) (lit M (1 / 10 ^ 300))

theorem exists_error (M : ArithModel) (A : Arguments) (F : Field) (points : 0 < A.n_points) :
    ∃ r, r ∈ error M A F := by
  rw [error_def]
  exact Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => torch.exists_sum M _) fun _ _ =>
    Prog.exists_bind (Prog.exists_each fun _ => torch.exists_sum M _) fun _ _ =>
    Prog.exists_bind (torch.exists_max points _) fun _ _ =>
    Prog.exists_bind (exists_pow_half_proved M _) fun _ _ => Prog.exists_pure _

private lemma nni_abs_sum (M : ArithModel) (z : ComplexF) : NonNegOrInf (M.add_rn z.1.abs z.2.abs) :=
  nonNegOrInf_add_rn M (nonNegOrInf_abs _) (nonNegOrInf_abs _)

private lemma chain_spec (M : ArithModel) (A : Arguments) (n_lt : A.n_harm < 2 ^ 20) (g : A.n_groups ≤ 16) :
    (chain M A).IsFin ∧ (2 : ℝ) ^ (-49 : ℤ) ≤ (chain M A).val := by
  set k : ℕ := 4 * A.n_harm + 3 * A.n_groups + 16 with hk
  have k1 : (16 : ℝ) ≤ k := by exact_mod_cast (by omega : 16 ≤ k)
  have k2 : (k : ℝ) ≤ 2 ^ 23 := by exact_mod_cast (by omega : k ≤ 2 ^ 23)
  have p : (0 : ℝ) < 2 ^ (-53 : ℤ) := by positivity
  have lo : (2 : ℝ) ^ (-49 : ℤ) ≤ (k : ℝ) * 2 ^ (-53 : ℤ) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right k1 p.le)
    norm_num
  have hi : (k : ℝ) * 2 ^ (-53 : ℤ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right k2 p.le).trans ?_
    norm_num
  obtain ⟨f, v⟩ := lit_val M (x := (k : ℝ) * 2 ^ (-53 : ℤ)) (by
    rw [abs_of_nonneg (le_trans (by positivity) lo)]; exact hi.trans (le_trans one_le_two two_le_omegaMax))
  have dbl : IsFloat64 ((2 : ℝ) ^ (-49 : ℤ)) := by
    have h := isFloat64_dyadic (m := 1) (e := -49) (by norm_num) (by norm_num) (by norm_num)
    simpa using h
  refine ⟨f, ?_⟩
  unfold chain
  rw [v]
  exact (rn_of_isFloat64 M dbl).symm.le.trans (rn_mono M lo)

/-- One finite term bounds the size of its high word. -/
private lemma term_spec (M : ArithModel) (A : Arguments) (F : Field) (n_lt : A.n_harm < 2 ^ 20)
    (g : A.n_groups ≤ 16) {x h c : ℕ} (rad : NonNegOrInf (F.rad x h c)) :
    NonNegOrInf (term M A F x h c) ∧ ((term M A F x h c).IsFin →
      (A.V (A.place x h c)).IsFin ∧ (F.rad x h c).IsFin ∧
      highSize A x h c ≤ 2 ^ 50 * ((term M A F x h c).val + 2 * etaMin)) := by
  obtain ⟨cf, cl⟩ := chain_spec M A n_lt g
  have c0 : 0 ≤ (chain M A).val := le_trans (by positivity) cl
  have cn : NonNegOrInf (chain M A) := nonNegOrInf_of_fin cf c0
  have two : NonNegOrInf float64Two := by
    have h := isFin_float64Two
    exact nonNegOrInf_of_fin h (by rw [val_float64Two]; norm_num)
  have l1 : (1 : ℝ) ≤ (101 / 100 : ℝ) := by norm_num
  obtain ⟨lf, lv⟩ := lit_val M (x := 101 / 100) (by
    rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) two_le_omegaMax)
  have l101 : 1 ≤ (lit M (101 / 100)).val := by
    rw [lv]
    exact (rn_of_isFloat64 M (show IsFloat64 (1 : ℝ) by
      simpa using isFloat64_dyadic (m := 1) (e := 0) (by norm_num) (by norm_num) (by norm_num))).symm.le.trans (rn_mono M l1)
  have ln : NonNegOrInf (lit M (101 / 100)) := nonNegOrInf_of_fin lf (le_trans zero_le_one l101)
  set mid := A.V (A.place x h c) with hmid
  have sn := nni_abs_sum M mid
  have an := nonNegOrInf_mul_rn M cn sn
  have bn := nonNegOrInf_mul_rn M two rad
  have wn := nonNegOrInf_add_rn M an bn
  have tn := nonNegOrInf_mul_rn M ln wn
  refine ⟨tn, fun fin => ?_⟩
  change (M.mul_rn (lit M (101 / 100)) (M.add_rn (M.mul_rn (chain M A) (M.add_rn mid.1.abs mid.2.abs))
    (M.mul_rn float64Two (F.rad x h c)))).IsFin at fin
  change mid.IsFin ∧ _ ∧ highSize A x h c ≤ 2 ^ 50 * ((M.mul_rn (lit M (101 / 100))
    (M.add_rn (M.mul_rn (chain M A) (M.add_rn mid.1.abs mid.2.abs))
    (M.mul_rn float64Two (F.rad x h c)))).val + 2 * etaMin)
  have wf := (mul_rn_isFin_args M fin).2
  obtain ⟨af, bf⟩ := add_rn_isFin_args M wf
  have sf := (mul_rn_isFin_args M af).2
  have rf := (mul_rn_isFin_args M bf).2
  obtain ⟨re, im⟩ := add_rn_isFin_args M sf
  refine ⟨⟨isFin_abs_iff.1 re, isFin_abs_iff.1 im⟩, rf, ?_⟩
  have u0 := u_nonneg
  have q0 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have eta := etaMin_nonneg
  have s1 : (1 - u) * highSize A x h c ≤ (M.add_rn mid.1.abs mid.2.abs).val := by
    have h := one_sub_mul_le_add_rn M sf (by rw [val_abs, val_abs]; positivity)
    rwa [val_abs, val_abs] at h
  have h0 : 0 ≤ highSize A x h c := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have s0 := sn.2 sf
  have a1 : (chain M A).val * (M.add_rn mid.1.abs mid.2.abs).val * (1 - u) - etaMin ≤
      (M.mul_rn (chain M A) (M.add_rn mid.1.abs mid.2.abs)).val := by
    have h := (abs_le.1 (mul_rn_abs_err M af)).1
    rw [abs_of_nonneg (mul_nonneg c0 s0)] at h
    linarith
  have w1 : (1 - u) * (M.mul_rn (chain M A) (M.add_rn mid.1.abs mid.2.abs)).val ≤
      (M.add_rn (M.mul_rn (chain M A) (M.add_rn mid.1.abs mid.2.abs)) (M.mul_rn float64Two (F.rad x h c))).val := by
    have h := one_sub_mul_le_add_rn M wf (add_nonneg (an.2 af) (bn.2 bf))
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (bn.2 bf)) q0) h
  have w0 := wn.2 wf
  have t1 : (M.add_rn (M.mul_rn (chain M A) (M.add_rn mid.1.abs mid.2.abs)) (M.mul_rn float64Two (F.rad x h c))).val
      * (1 - u) - etaMin ≤ (M.mul_rn (lit M (101 / 100)) (M.add_rn (M.mul_rn (chain M A)
        (M.add_rn mid.1.abs mid.2.abs)) (M.mul_rn float64Two (F.rad x h c)))).val := by
    have h := (abs_le.1 (mul_rn_abs_err M fin)).1
    have l0 : 0 ≤ (lit M (101 / 100)).val := le_trans zero_le_one l101
    rw [abs_of_nonneg (mul_nonneg l0 w0)] at h
    have big := le_mul_of_one_le_left w0 l101
    have := mul_le_mul_of_nonneg_right big q0
    linarith
  set s := (M.add_rn mid.1.abs mid.2.abs).val
  set a := (M.mul_rn (chain M A) (M.add_rn mid.1.abs mid.2.abs)).val
  set w := (M.add_rn (M.mul_rn (chain M A) (M.add_rn mid.1.abs mid.2.abs)) (M.mul_rn float64Two (F.rad x h c))).val
  set t := (M.mul_rn (lit M (101 / 100)) (M.add_rn (M.mul_rn (chain M A)
    (M.add_rn mid.1.abs mid.2.abs)) (M.mul_rn float64Two (F.rad x h c)))).val
  have q1 : 1 - u ≤ 1 := one_sub_u_le_one
  -- `(1-u)^4 chain |h| ≤ t + 3 eta`
  have c1 : (2 : ℝ) ^ (-49 : ℤ) * ((1 - u) * highSize A x h c) * (1 - u) - etaMin ≤ a := by
    refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right ?_ q0) _) a1
    exact mul_le_mul cl s1 (mul_nonneg q0 h0) c0
  have c2 := mul_le_mul_of_nonneg_left c1 q0
  have c3 := mul_le_mul_of_nonneg_right (c2.trans w1) q0
  have c4 := (sub_le_sub_right c3 etaMin).trans t1
  have e2 : (1 - u) * ((1 - u) * etaMin) ≤ etaMin := by
    have := mul_le_of_le_one_left eta (mul_le_one₀ q1 q0 q1 : (1 - u) * (1 - u) ≤ 1)
    linarith
  have e3 : (1 - u) * (etaMin * (1 - u)) ≤ etaMin := by rw [mul_comm etaMin]; exact e2
  have main : (2 : ℝ) ^ (-49 : ℤ) * (1 - u) ^ 4 * highSize A x h c ≤ t + 2 * etaMin := by
    have e : (1 - u) * (2 ^ (-49 : ℤ) * ((1 - u) * highSize A x h c) * (1 - u) - etaMin) * (1 - u) =
        2 ^ (-49 : ℤ) * (1 - u) ^ 4 * highSize A x h c - (1 - u) * (etaMin * (1 - u)) := by ring
    rw [e] at c4
    linarith
  have cst : (1 : ℝ) ≤ 2 ^ 50 * (2 ^ (-49 : ℤ) * (1 - u) ^ 4) := by rw [u_eq]; norm_num
  calc highSize A x h c ≤ (2 ^ 50 * (2 ^ (-49 : ℤ) * (1 - u) ^ 4)) * highSize A x h c := le_mul_of_one_le_left h0 cst
    _ = 2 ^ 50 * (2 ^ (-49 : ℤ) * (1 - u) ^ 4 * highSize A x h c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left main (by positivity)

/-- **A finite `err` gives `Moderate`** (`suprema.md`, `sampled_bound`, (K1); the contract of `sampled_extremes` takes
`Moderate`): at every point and component the high words and radii are finite and `sum_h |h|_1 ≤ 10^170`. -/
theorem moderate_of_finite_error (M : ArithModel) {A : Arguments} {F : Field} (given : Assumed A F)
    {err : Float64Val} (out : err ∈ error M A F) (fin : err.IsFin) :
    ∀ x < A.n_points, ∀ c < A.shape.nc, Moderate A F x c := by
  intro x hx c hc
  rw [error_def] at out
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at out
  obtain ⟨per, hper, sums, hsums, frob, hfrob, root, hroot, rfl⟩ := out
  have rootf : root.IsFin :=
    (mul_rn_isFin_args M (mul_rn_isFin_args M (add_rn_isFin_args M fin).1).1).1
  have frobf : frob.IsFin := hroot.1 rootf
  have radn : ∀ x < A.n_points, ∀ h < A.n_harm, ∀ c < A.shape.nc, NonNegOrInf (F.rad x h c) :=
    fun x hx h hh c hc => (given.balls x hx h hh c hc).1
  have tn : ∀ (x : Fin A.n_points) (c : Fin A.shape.nc) (h : Fin A.n_harm),
      NonNegOrInf (term M A F x.val h.val c.val) := fun x c h =>
    (term_spec M A F given.n_lt given.groups_le (radn _ x.isLt _ h.isLt _ c.isLt)).1
  have pn := fun x c => torch.sum_lower M (hper x c) (tn x c)
  have sqn : ∀ x c, NonNegOrInf (M.mul_rn (per x c) (per x c)) := fun x c =>
    nonNegOrInf_mul_rn M (pn x c).1 (pn x c).1
  have sn := fun x => torch.sum_lower M (hsums x) (sqn x)
  -- the largest sum is finite, so every sum is
  set X : Fin A.n_points := ⟨x, hx⟩
  set C : Fin A.shape.nc := ⟨c, hc⟩
  have le : (sums X).le frob := by
    rcases hfrob.2 with h | h
    · rw [h] at frobf; exact frobf.elim
    · exact h X
  have sf : (sums X).IsFin ∧ (sums X).val ≤ frob.val := by
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin frobf
    have n := (sn X).1
    revert le n
    rcases sums X with ⟨a, ha⟩ | _ | _ | _ <;>
      simp [Float64Val.le, Float64Val.IsFin, Float64Val.val, NonNegOrInf]
    exact fun h _ => h
  have frobom : frob.val ≤ omegaMax := by
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin frobf
    exact le_trans (le_abs_self _) hv.2
  obtain ⟨sqf, sqle⟩ := (sn X).2 sf.1
  have pf := (mul_rn_isFin_args M (sqf C)).1
  have p0 := (pn X C).1.2 pf
  have nc : A.shape.nc - 1 ≤ 8 := by cases A.shape <;> simp [Shape.nc]
  have one_sq : (1 - u) ^ 8 * (M.mul_rn (per X C) (per X C)).val ≤ omegaMax := by
    have s1 : (M.mul_rn (per X C) (per X C)).val ≤ ∑ c, (M.mul_rn (per X c) (per X c)).val :=
      Finset.single_le_sum (f := fun c => (M.mul_rn (per X c) (per X c)).val)
        (fun i _ => (sqn X i).2 (sqf i)) (Finset.mem_univ C)
    have s0 : 0 ≤ ∑ c, (M.mul_rn (per X c) (per X c)).val :=
      Finset.sum_nonneg fun i _ => (sqn X i).2 (sqf i)
    have anti := one_sub_u_pow_anti nc
    calc (1 - u) ^ 8 * (M.mul_rn (per X C) (per X C)).val
        ≤ (1 - u) ^ (A.shape.nc - 1) * ∑ c, (M.mul_rn (per X c) (per X c)).val :=
          mul_le_mul anti s1 ((sqn X C).2 (sqf C)) (one_sub_u_pow_nonneg _)
      _ ≤ omegaMax := sqle.trans (sf.2.trans frobom)
  have pbig : (per X C).val ≤ 2 ^ 513 := by
    set p := (per X C).val
    rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) (p * p) with big | small
    swap
    · have h1 : p * p < 1 := lt_of_lt_of_le small (zpow_le_one_of_nonpos₀ one_le_two (by norm_num))
      have h2 : p ≤ 1 := by nlinarith
      exact h2.trans (one_le_pow₀ one_le_two)
    have r := rn_ge_of_normal M big
    rw [← mul_rn_val M (sqf C)] at r
    have om : omegaMax ≤ 2 ^ 1024 := by
      unfold omegaMax; exact sub_le_self _ (pow_nonneg zero_le_two _)
    have h9 : (1 - u) ^ 9 * (p * p) ≤ 2 ^ 1024 := by
      have e : (1 - u) ^ 9 * (p * p) = (1 - u) ^ 8 * ((1 - u) * (p * p)) := by
        rw [pow_succ]; ring
      rw [e]
      exact (mul_le_mul_of_nonneg_left r (one_sub_u_pow_nonneg 8)).trans (one_sq.trans om)
    have half : (1 / 2 : ℝ) ≤ (1 - u) ^ 9 := by rw [u_eq]; norm_num
    have h2 : p * p ≤ 2 ^ 1026 := by
      have := (mul_le_mul_of_nonneg_right half (mul_self_nonneg p)).trans h9
      have e : (2 : ℝ) ^ 1026 = 4 * 2 ^ 1024 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
      have p1024 : (0 : ℝ) ≤ 2 ^ 1024 := pow_nonneg zero_le_two _
      rw [e]
      generalize (2 : ℝ) ^ 1024 = B at this p1024 ⊢
      linarith
    have e : (2 : ℝ) ^ 1026 = 2 ^ 513 * 2 ^ 513 := by rw [← pow_add]
    rw [e] at h2
    exact nonneg_le_nonneg_of_sq_le_sq (pow_nonneg zero_le_two _) h2
  obtain ⟨termf, sumle⟩ := (pn X C).2 pf
  have ts := fun h : Fin A.n_harm =>
    (term_spec M A F given.n_lt given.groups_le (radn _ X.isLt _ h.isLt _ C.isLt)).2 (termf h)
  refine ⟨fun h hh => ⟨(ts ⟨h, hh⟩).1, (ts ⟨h, hh⟩).2.1⟩, ?_⟩
  have total : ∑ h : Fin A.n_harm, (term M A F X.val h.val C.val).val ≤ 2 ^ 514 := by
    have half : (1 / 2 : ℝ) ≤ (1 - u) ^ (A.n_harm - 1) := by
      have c1 := bernoulli_one_sub_u (A.n_harm - 1)
      have n := given.n_lt
      have c2 : ((A.n_harm - 1 : ℕ) : ℝ) ≤ 2 ^ 20 := by exact_mod_cast (by omega : A.n_harm - 1 ≤ 2 ^ 20)
      have c3 := mul_le_mul_of_nonneg_right c2 u_nonneg
      have c4 : (2 : ℝ) ^ 20 * u ≤ 1 / 2 := by rw [u_eq]; norm_num
      linarith
    have s0 : 0 ≤ ∑ h : Fin A.n_harm, (term M A F X.val h.val C.val).val :=
      Finset.sum_nonneg fun h _ => (tn X C h).2 (termf h)
    have h1 := (mul_le_mul_of_nonneg_right half s0).trans (sumle.trans pbig)
    have e : (2 : ℝ) ^ 514 = 2 * 2 ^ 513 := by rw [pow_succ']
    rw [e]; linarith only [h1]
  have eta : (A.n_harm : ℝ) * (2 * etaMin) ≤ 1 := by
    have n := given.n_lt
    have c2 : (A.n_harm : ℝ) ≤ 2 ^ 20 := by exact_mod_cast n.le
    have c3 : etaMin ≤ 2 ^ (-30 : ℤ) := by rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    refine (mul_le_mul c2 (mul_le_mul_of_nonneg_left c3 zero_le_two) (mul_nonneg zero_le_two etaMin_nonneg)
      (by positivity)).trans ?_
    norm_num
  rw [Finset.sum_range]
  calc ∑ h : Fin A.n_harm, highSize A x h.val c
      ≤ ∑ h : Fin A.n_harm, 2 ^ 50 * ((term M A F X.val h.val C.val).val + 2 * etaMin) :=
        Finset.sum_le_sum fun h _ => (ts h).2.2
    _ = 2 ^ 50 * (∑ h : Fin A.n_harm, (term M A F X.val h.val C.val).val + A.n_harm * (2 * etaMin)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ 2 ^ 50 * (2 ^ 514 + 1) := mul_le_mul_of_nonneg_left (add_le_add total eta) (by positivity)
    _ ≤ 10 ^ 170 := by
        have h1 : (2 : ℝ) ^ 93 ≤ 10 ^ 28 := by norm_num
        have h2 : (2 : ℝ) ^ (93 * 6) ≤ 10 ^ (28 * 6) := by
          rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (pow_nonneg zero_le_two _) h1 6
        have e1 : (2 : ℝ) ^ 50 * 2 ^ 514 = 2 ^ (93 * 6) * 2 ^ 6 := by rw [← pow_add, ← pow_add]
        have e2 : (10 : ℝ) ^ 170 = 10 ^ (28 * 6) * 10 ^ 2 := by rw [← pow_add]
        have e3 : (2 : ℝ) ^ 50 ≤ 2 ^ (93 * 6) := pow_le_pow_right₀ one_le_two (by norm_num)
        have e4 : (2 : ℝ) ^ 6 = 64 := by norm_num
        have e5 : (10 : ℝ) ^ 2 = 100 := by norm_num
        have e6 : (0 : ℝ) ≤ 2 ^ 50 := pow_nonneg zero_le_two _
        rw [mul_add, mul_one, e1, e2, e4, e5]
        generalize (2 : ℝ) ^ (93 * 6) = P at h2 e3 ⊢
        generalize (10 : ℝ) ^ (28 * 6) = Q at h2 ⊢
        linarith

end sampled_bound

/-! ### `sampled_bound`, lines 108-159 -/

/-- What `sampled_bound` gets: the array of balls (`mid` the high words, by place; `rad` the radii; `n_points`,
`n_harm` and the number of components of `shape` are its three lengths), the labels `(n h, l h)`, the numbers of
angles and the two options. -/
structure Values where
  shape : Shape
  complex : Bool
  n_points : ℕ
  n_harm : ℕ
  mid : ℕ → ComplexF
  rad : ℕ → ℕ → ℕ → Float64Val
  n : ℕ → ℤ
  l : ℕ → ℤ
  N1 : ℕ
  N2 : ℕ

/-- The different values of `l` of the labels. -/
def Values.groups (B : Values) : Finset ℤ := (Finset.range B.n_harm).image B.l

/-- `l_groups[j]`, the values of `l` in rising order (line 114). -/
def Values.lg (B : Values) (j : ℕ) : ℤ :=
  if h : j < B.groups.card then B.groups.orderEmbOfFin rfl ⟨j, h⟩ else 0

open Classical in
/-- `group_start[j]`: the first place of `l_groups[j]` in `l_orders`, and after the last group `n_harmonics`
(line 125). -/
noncomputable def Values.start (B : Values) (j : ℕ) : ℕ :=
  if h : j < B.groups.card ∧ ∃ i, i < B.n_harm ∧ B.l i = B.lg j then Nat.find h.2 else B.n_harm

/-- The tests of lines 115-122. An empty list of labels raises at `l_groups[0]`. That there are 9 or 3 components is in
`shape`, and that `harmonics` and the array have the same length is in `n_harm`. -/
def Values.Layout (B : Values) : Prop :=
  0 < B.n_harm ∧ (∀ i j, i ≤ j → j < B.n_harm → B.l i ≤ B.l j) ∧ 0 ≤ B.l 0 ∧ B.groups.card ≤ 16 ∧
    (B.complex = true → B.groups.card = 1 ∧ B.N2 = 1) ∧ B.n_harm < 2 ^ 20

/-- The entry number `k` mod `N` of the table of roots, as `phases` picks it (lines 86-87). -/
def pick {N : ℕ} (w : Fin N → ComplexF) (k : ℤ) : ComplexF :=
  if h : (k % (N : ℤ)).toNat < N then w ⟨(k % (N : ℤ)).toNat, h⟩ else (float64Zero, float64Zero)

/-- The arguments of one launch of the kernel (lines 123-134). -/
noncomputable def Values.arguments (B : Values) (w1 : Fin B.N1 → ComplexF) (w2 : Fin B.N2 → ComplexF)
    (upper lower : Float64Val) (mode : ℕ) : Arguments where
  shape := B.shape
  complex := B.complex
  V := B.mid
  roots1 := fun p => pick w1 (B.n (p / B.N1) * (p % B.N1 : ℕ))
  roots2 := fun p => pick w2 (B.lg (p / B.N2) * (p % B.N2 : ℕ))
  group_start := B.start
  n_harm := B.n_harm
  n_groups := B.groups.card
  N1 := B.N1
  N2 := B.N2
  mode := mode
  upper := upper
  lower := lower
  n_points := B.n_points

/-- The exact numbers behind the arrays. -/
def Values.field (B : Values) (V : ℕ → ℕ → ℕ → ℂ) (lo : ℕ → ℕ → ℕ → ComplexF) : Field :=
  ⟨V, lo, B.rad, B.n, B.l⟩

/-- The exact sum `g(x, a, b)`, component `c`: the real part of the sum over all labels for a real field, the sum
itself for a complex one. -/
noncomputable def Values.exact (B : Values) (V : ℕ → ℕ → ℕ → ℂ) (x a b c : ℕ) : ℂ :=
  if B.complex then ∑ h ∈ Finset.range B.n_harm, V x h c * root B.N1 (B.n h * a)
  else ((∑ h ∈ Finset.range B.n_harm, V x h c * root B.N1 (B.n h * a) * root B.N2 (B.l h * b)).re : ℂ)

/-- Line 154. -/
noncomputable def widening (M : ArithModel) (upper lower : Float64Val) (k : ℕ) : Float64Val :=
  M.add_rn (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k))) (M.add_rn upper.abs lower.abs))
    (lit M (1 / 10 ^ 90))

/-- Line 156. -/
noncomputable def margin (M : ArithModel) (upper lower w err : Float64Val) : Float64Val :=
  M.add_rn (M.add_rn w err)
    (M.mul_rn (lit M (2 / 10 ^ 13)) (M.add_rn (M.add_rn (M.add_rn upper.abs lower.abs) w) err))

/-- The launch of the second pass with the number `k` of the attempt. -/
noncomputable def Values.second (B : Values) (M : ArithModel) (w1 : Fin B.N1 → ComplexF) (w2 : Fin B.N2 → ComplexF)
    (upper lower : Float64Val) (k : ℕ) : Arguments :=
  B.arguments w1 w2 (M.add_rn upper (widening M upper lower k)) (M.sub_rn lower (widening M upper lower k)) 1

open Classical in
/-- Lines 153-159: the attempts, in order. The array of the second pass starts with zeros. After the last attempt
the call stops, so there is no result. -/
noncomputable def attempts (M : ArithModel) (B : Values) (w1 : Fin B.N1 → ComplexF) (w2 : Fin B.N2 → ComplexF)
    (err upper lower : Float64Val) : List ℕ → Prog (Float64Val × Float64Val)
  | [] => Prog.any fun _ => False
  | k :: rest =>
    sampled_extremes M (B.second M w1 w2 upper lower k) (fun _ => float64Zero) >>= fun out =>
      if out 0 = float64Zero then
        pure (M.add_rn upper (margin M upper lower (widening M upper lower k) err),
          M.sub_rn lower (margin M upper lower (widening M upper lower k) err))
      else attempts M B w1 w2 err upper lower rest

open Classical in
/-- Lines 147-151: the candidates from the first pass. The maximum of Python of `largest` and 0 is 0 only if
0 is greater than
`largest`. -/
noncomputable def candidates (shape : Shape) (largest minus_smallest : Float64Val) :
    Prog (Float64Val × Float64Val) :=
  match shape with
  | .symmetric => pure (largest, minus_smallest.neg)
  | _ => do
    let r ← pow_half_proved (if largest.lt float64Zero then float64Zero else largest)
    pure (r, float64Zero)

open Classical in
/-- `sampled_bound`, lines 108-159. The first pass gives any two numbers. The status of line 138 is -1 for the
symmetric shape with a complex field; other failures of a launch only remove results. `max` of Python at line 148 gives
the first number unless the second one is greater. -/
noncomputable irreducible_def sampled_bound (M : ArithModel) (table : (N : ℕ) → TableCall (Fin N × Fin 2))
    (B : Values) : Prog (Float64Val × Float64Val) := do
  Prog.require B.Layout
  let w1 ← roots_of_unity M B.N1 (table B.N1)
  let w2 ← roots_of_unity M B.N2 (table B.N2)
  let err ← sampled_bound.error M (B.arguments w1 w2 float64Zero float64Zero 0)
    (B.field (fun _ _ _ => 0) (fun _ _ _ => (float64Zero, float64Zero)))
  Prog.require (¬ (B.shape = .symmetric ∧ B.complex = true))
  let first ← Prog.any fun _ : Float64Val × Float64Val => True
  Prog.require (err.IsFin ∧ (if first.1.lt first.2 then first.2 else first.1).lt (lit M ((10 ^ 23) ^ 13)))
  let start ← candidates B.shape first.1 first.2
  attempts M B w1 w2 err start.1 start.2 [0, 1, 2, 3, 4]

/-! #### The groups -/

namespace Values

variable {B : Values}

private lemma lg_mem {j : ℕ} (h : j < B.groups.card) : ∃ i, i < B.n_harm ∧ B.l i = B.lg j := by
  have m : B.lg j ∈ B.groups := by
    rw [lg, dif_pos h]; exact Finset.orderEmbOfFin_mem _ _ _
  simpa [groups] using m

private lemma lg_lt {j k : ℕ} (jk : j < k) (hk : k < B.groups.card) : B.lg j < B.lg k := by
  rw [lg, lg, dif_pos (jk.trans hk), dif_pos hk]
  exact (B.groups.orderEmbOfFin rfl).strictMono jk

private lemma lg_surj {i : ℕ} (h : i < B.n_harm) : ∃ j < B.groups.card, B.lg j = B.l i := by
  have m : B.l i ∈ B.groups := Finset.mem_image.2 ⟨i, Finset.mem_range.2 h, rfl⟩
  have : B.l i ∈ Set.range (B.groups.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact m
  obtain ⟨j, hj⟩ := this
  exact ⟨j.val, j.isLt, by rw [lg, dif_pos j.isLt]; exact hj⟩

private lemma start_spec {j : ℕ} (h : j < B.groups.card) :
    B.start j < B.n_harm ∧ B.l (B.start j) = B.lg j ∧
      ∀ i < B.start j, i < B.n_harm → B.l i ≠ B.lg j := by
  classical
  have ex := lg_mem h
  have e : B.start j = Nat.find ex := by
    rw [start, dif_pos ⟨h, ex⟩]
  rw [e]
  refine ⟨(Nat.find_spec ex).1, (Nat.find_spec ex).2, fun i hi n eq => Nat.find_min ex hi ⟨n, eq⟩⟩

private lemma start_end {j : ℕ} (h : ¬ j < B.groups.card) : B.start j = B.n_harm := by
  classical
  rw [start, dif_neg (fun c => h c.1)]

private lemma start_le (j : ℕ) : B.start j ≤ B.n_harm := by
  by_cases h : j < B.groups.card
  · exact (start_spec h).1.le
  · exact (start_end h).le

private lemma start_zero (L : B.Layout) : B.start 0 = 0 := by
  obtain ⟨n0, mono, -⟩ := L
  have c : 0 < B.groups.card := Finset.card_pos.2 ⟨B.l 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 n0, rfl⟩⟩
  have e : B.lg 0 = B.l 0 := by
    obtain ⟨i, hi, ei⟩ := lg_mem c
    obtain ⟨k, hk, ek⟩ := lg_surj n0
    have a := mono 0 i (Nat.zero_le _) hi
    have b : B.lg 0 ≤ B.lg k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h]
      · exact (lg_lt h hk).le
    omega
  obtain ⟨-, -, first⟩ := start_spec c
  by_contra h
  exact first 0 (Nat.pos_of_ne_zero h) n0 e.symm

private lemma start_lt (L : B.Layout) {j : ℕ} (h : j < B.groups.card) : B.start j < B.start (j + 1) := by
  by_cases h' : j + 1 < B.groups.card
  swap
  · rw [start_end h']; exact (start_spec h).1
  obtain ⟨n1, e1, -⟩ := start_spec h
  obtain ⟨n2, e2, -⟩ := start_spec h'
  by_contra c
  have a := L.2.1 _ _ (not_lt.1 c) n1
  have b := lg_lt (B := B) (Nat.lt_succ_self j) h'
  rw [e1, e2] at a
  exact absurd a (not_le.2 b)

private lemma of_group (L : B.Layout) {j h : ℕ} (hj : j < B.groups.card) (lo : B.start j ≤ h)
    (hi : h < B.start (j + 1)) : B.l h = B.lg j := by
  have hn : h < B.n_harm := lt_of_lt_of_le hi (start_le _)
  obtain ⟨k, hk, ek⟩ := lg_surj hn
  obtain ⟨n1, e1, -⟩ := start_spec hj
  have a := L.2.1 _ _ lo hn
  rw [e1, ← ek] at a
  rcases lt_trichotomy k j with c | c | c
  · exact absurd a (not_le.2 (lg_lt c hj))
  · rw [← ek, c]
  have hj' : j + 1 < B.groups.card := by omega
  obtain ⟨n2, e2, first⟩ := start_spec hj'
  have b := L.2.1 _ _ hi.le n2
  rw [e2] at b
  have d : B.lg (j + 1) ≤ B.lg k := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt c) with e | e
    · exact (congrArg B.lg e).le
    · exact (lg_lt e hk).le
  exact absurd (le_antisymm b (by rw [← ek]; exact d)) (first h hi hn)

end Values

/-! #### The roots -/

private lemma root_emod {N : ℕ} (hN : 0 < N) (k : ℤ) : root N (k % (N : ℤ)) = root N k := by
  have N0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have split : (k : ℂ) = ((k % (N : ℤ) : ℤ) : ℂ) + (N : ℂ) * ((k / (N : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv k N).symm
  have e : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ)
      = 2 * (Real.pi : ℂ) * Complex.I * ((k % (N : ℤ) : ℤ) : ℂ) / (N : ℂ)
        + ((k / (N : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [split]
    field_simp
  unfold root
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma pick_spec {N : ℕ} (hN : 0 < N) {w : Fin N → ComplexF} {ε : ℝ}
    (h : ∀ m : Fin N, (w m).IsFin ∧ ‖(w m).val - root N (m.val : ℤ)‖ ≤ ε) (k : ℤ) :
    (pick w k).IsFin ∧ ‖(pick w k).val - root N k‖ ≤ ε := by
  have n0 : (0 : ℤ) < N := by exact_mod_cast hN
  have a := Int.emod_nonneg k n0.ne'
  have b := Int.emod_lt_of_pos k n0
  have c : (k % (N : ℤ)).toNat < N := by omega
  rw [pick, dif_pos c]
  obtain ⟨f, e⟩ := h ⟨_, c⟩
  refine ⟨f, ?_⟩
  have d : (((k % (N : ℤ)).toNat : ℕ) : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg a
  rwa [d, root_emod hN] at e

private lemma roots_pos (M : ArithModel) {N : ℕ} {table : TableCall (Fin N × Fin 2)} {w : Fin N → ComplexF}
    (h : w ∈ roots_of_unity M N table) : 0 < N := by
  rw [roots_of_unity_def] at h
  simp only [Prog.mem_bind] at h
  obtain ⟨T, -, l, hl, -⟩ := h
  obtain ⟨⟨i, -⟩, -⟩ := hl
  have := i.pos
  omega

/-- The arguments of every launch satisfy what the kernel asks. -/
private lemma assumed (M : ArithModel) {table : (N : ℕ) → TableCall (Fin N × Fin 2)}
    (tables : ∀ N, TableEncloses (table N)) {B : Values} (L : B.Layout)
    (status : ¬ (B.shape = .symmetric ∧ B.complex = true))
    {w1 : Fin B.N1 → ComplexF} (h1 : w1 ∈ roots_of_unity M B.N1 (table B.N1))
    {w2 : Fin B.N2 → ComplexF} (h2 : w2 ∈ roots_of_unity M B.N2 (table B.N2))
    {V : ℕ → ℕ → ℕ → ℂ} {lo : ℕ → ℕ → ℕ → ComplexF}
    (balls : ∀ x < B.n_points, ∀ h < B.n_harm, ∀ c < B.shape.nc,
      EnclosesC ⟨(B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).1, (lo x h c).1,
        (B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).2, (lo x h c).2, B.rad x h c⟩ (V x h c))
    {upper lower : Float64Val} {mode : ℕ} (nonneg : mode = 1 → B.shape ≠ .symmetric → 0 ≤ upper.val) :
    Assumed (B.arguments w1 w2 upper lower mode) (B.field V lo) := by
  have n1 := roots_pos M h1
  have n2 := roots_pos M h2
  have r1 := fun m => roots_of_unity.contract M (tables B.N1) h1 m
  have r2 := fun m => roots_of_unity.contract M (tables B.N2) h2 m
  refine
    { groups_le := L.2.2.2.1
      n_lt := L.2.2.2.2.2
      start_zero := Values.start_zero L
      start_last := Values.start_end (lt_irrefl _)
      start_lt := fun j hj => Values.start_lt L hj
      complex_one := fun c => (L.2.2.2.2.1 c).1
      symmetric_real := fun s => by
        cases c : B.complex
        · exact c
        · exact absurd ⟨s, c⟩ status
      table1 := ?_
      table2 := ?_
      balls := balls
      upper_nonneg := nonneg }
  · intro h _ a ha
    change a < B.N1 at ha
    have d : (h * B.N1 + a) / B.N1 = h := by
      rw [add_comm, Nat.add_mul_div_right _ _ n1, Nat.div_eq_of_lt ha, zero_add]
    have md : (h * B.N1 + a) % B.N1 = a := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt ha]
    change (pick w1 (B.n ((h * B.N1 + a) / B.N1) * (((h * B.N1 + a) % B.N1 : ℕ) : ℤ))).IsFin ∧
      ‖(pick w1 (B.n ((h * B.N1 + a) / B.N1) * (((h * B.N1 + a) % B.N1 : ℕ) : ℤ))).val
        - root B.N1 (B.n h * a)‖ ≤ _
    rw [d, md]
    exact pick_spec n1 (fun m => ⟨(r1 m).1, (r1 m).2.1⟩) _
  · intro j hj b hb
    change b < B.N2 at hb
    have d : (j * B.N2 + b) / B.N2 = j := by
      rw [add_comm, Nat.add_mul_div_right _ _ n2, Nat.div_eq_of_lt hb, zero_add]
    have md : (j * B.N2 + b) % B.N2 = b := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hb]
    have p := pick_spec n2 (w := w2) (fun m => ⟨(r2 m).1, (r2 m).2.1⟩) (B.lg j * b)
    change (pick w2 (B.lg ((j * B.N2 + b) / B.N2) * (((j * B.N2 + b) % B.N2 : ℕ) : ℤ))).IsFin ∧ ∀ h ∈
      Finset.Ico (B.start j) (B.start (j + 1)),
      ‖(pick w2 (B.lg ((j * B.N2 + b) / B.N2) * (((j * B.N2 + b) % B.N2 : ℕ) : ℤ))).val
        - root B.N2 (B.l h * b)‖ ≤ _
    rw [d, md]
    refine ⟨p.1, fun h hh => ?_⟩
    rw [Finset.mem_Ico] at hh
    rw [Values.of_group L hj hh.1 hh.2]
    exact p.2

/-! #### Rounded operations that do not overflow -/

lemma big_le_omega {x : ℝ} (h : x ≤ (10 ^ 153) ^ 2) : x ≤ omegaMax := by
  have a : (10 : ℝ) ^ 153 ≤ 2 ^ (10 * 51 : ℕ) := by
    rw [show (153 : ℕ) = 3 * 51 from rfl, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 51
  have a2 : ((10 : ℝ) ^ 153) ^ 2 ≤ 2 ^ (10 * 51 * 2 : ℕ) := by
    rw [pow_mul (2 : ℝ) (10 * 51) 2]; exact pow_le_pow_left₀ (by positivity) a 2
  have c : (2 : ℝ) ^ (10 * 51 * 2 : ℕ) ≤ 2 ^ (1023 : ℕ) := pow_le_pow_right₀ one_le_two (by norm_num)
  have d : (2 : ℝ) ^ (1023 : ℕ) ≤ omegaMax := by
    have e1 : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ (1023 : ℕ) * 2 := by
      rw [show (1024 : ℤ) = ((1023 + 1 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_succ]
    have e2 : (2 : ℝ) ^ (971 : ℤ) ≤ 2 ^ (1023 : ℕ) := by
      rw [show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast]
      exact pow_le_pow_right₀ one_le_two (by norm_num)
    unfold omegaMax
    rw [e1]
    generalize (2 : ℝ) ^ (1023 : ℕ) = P at e2 ⊢
    linarith
  exact h.trans (a2.trans (c.trans d))

private lemma inv10 {a b : ℕ} (h : a ≤ b) : (1 : ℝ) / 10 ^ b ≤ 1 / 10 ^ a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private lemma eta_le {D : ℝ} (D0 : 0 < D) (h : D ≤ 2 ^ (1074 : ℕ)) : etaMin ≤ 1 / D := by
  rw [etaMin_eq, show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  exact inv_anti₀ D0 h

private lemma fin_add (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val + b.val| ≤ (10 ^ 153) ^ 2) :
    (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) ∧
      |(M.add_rn a b).val - (a.val + b.val)| ≤ u * |a.val + b.val| := by
  have f : (M.add_rn a b).IsFin := by
    rw [add_rn_finite M ha hb]
    exact (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (big_le_omega h))
  have v := add_rn_val M f
  exact ⟨f, v, by rw [v]; exact rn_add_err M (isFloat64Unbounded_val ha) (isFloat64Unbounded_val hb)⟩

private lemma fin_sub (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val - b.val| ≤ (10 ^ 153) ^ 2) :
    (M.sub_rn a b).IsFin ∧ |(M.sub_rn a b).val - (a.val - b.val)| ≤ u * |a.val - b.val| := by
  have f : (M.sub_rn a b).IsFin := by
    rw [sub_rn_finite M ha hb]
    exact (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (big_le_omega h))
  have e := rn_add_err M (isFloat64Unbounded_val ha) (isFloat64Unbounded_neg (isFloat64Unbounded_val hb))
  rw [← sub_eq_add_neg] at e
  exact ⟨f, by rw [sub_rn_val M f]; exact e⟩

private lemma fin_mul (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val * b.val| ≤ (10 ^ 153) ^ 2) :
    (M.mul_rn a b).IsFin ∧ |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val| + etaMin / 2 := by
  have f : (M.mul_rn a b).IsFin := by
    rw [mul_rn_finite M ha hb]
    exact (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (big_le_omega h))
  exact ⟨f, by rw [mul_rn_val M f]; exact abs_rn_sub_le M _⟩

private lemma fin_lit (M : ArithModel) {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ (10 ^ 153) ^ 2) :
    (lit M x).IsFin ∧ (lit M x).val = M.rn x ∧ (1 - u) * x - etaMin / 2 ≤ (lit M x).val ∧
      (lit M x).val ≤ (1 + u) * x + etaMin / 2 ∧ 0 ≤ (lit M x).val := by
  obtain ⟨f, v⟩ := lit_val M (x := x) (by rw [abs_of_nonneg h0]; exact big_le_omega h)
  exact ⟨f, v, by rw [v]; exact rn_ge M h0, by rw [v]; exact rn_le M h0, by rw [v]; exact rn_nonneg M h0⟩

private lemma tiny : etaMin ≤ 1 / 10 ^ 200 := by
  refine eta_le (by positivity) ?_
  have a : (10 : ℝ) ^ 200 ≤ 2 ^ (4 * 200 : ℕ) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) 200
  exact a.trans (pow_le_pow_right₀ one_le_two (by norm_num))

/-! #### The number `err` -/

/-- `sum_h ((4n+3G+16) u |h|_1 + 2 rad)`. -/
private noncomputable def bsum (A : Arguments) (F : Field) (x c : ℕ) : ℝ :=
  ∑ h ∈ Finset.range A.n_harm,
    ((4 * A.n_harm + 3 * A.n_groups + 16) * u * highSize A x h c + 2 * (F.rad x h c).val)

private lemma sqrt_sub_le (a b : ℝ) (hb : 0 ≤ b) : Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a - b) := by
  rw [sub_le_iff_le_add]
  have s := Real.sqrt_nonneg (a - b)
  have t := Real.sqrt_nonneg b
  rcases le_or_gt 0 (a - b) with h | h
  · rw [Real.sqrt_le_left (add_nonneg s t)]
    nlinarith [Real.sq_sqrt h, Real.sq_sqrt hb, mul_nonneg s t]
  · exact le_trans (Real.sqrt_le_sqrt (by linarith)) (le_add_of_nonneg_left s)

private lemma mink {ι : Type*} [Fintype ι] (f g h : ι → ℝ) (h0 : ∀ i, 0 ≤ h i) (le : ∀ i, h i ≤ f i + g i) :
    Real.sqrt (∑ i, h i ^ 2) ≤ Real.sqrt (∑ i, f i ^ 2) + Real.sqrt (∑ i, g i ^ 2) := by
  have a : Real.sqrt (∑ i, h i ^ 2) ≤ Real.sqrt (∑ i, (f i + g i) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (h0 i) (le i) 2)
  have b := norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℝ ι) (WithLp.toLp 2 g)
  simp only [EuclideanSpace.norm_eq, PiLp.add_apply, Real.norm_eq_abs, sq_abs] at b
  exact a.trans b

private lemma term_low (M : ArithModel) (A : Arguments) (F : Field) {x h c : ℕ} (nh : A.n_harm < 2 ^ 20)
    (g : A.n_groups ≤ 16) (rad0 : NonNegOrInf (F.rad x h c))
    (f : (sampled_bound.term M A F x h c).IsFin) :
    1009 / 1000 * ((4 * A.n_harm + 3 * A.n_groups + 16) * u * highSize A x h c + 2 * (F.rad x h c).val)
      - 3 * etaMin ≤ (sampled_bound.term M A F x h c).val ∧ 0 ≤ (sampled_bound.term M A F x h c).val := by
  unfold sampled_bound.term at f ⊢
  set mid := A.V (A.place x h c) with hmid
  obtain ⟨fl, fa⟩ := mul_rn_isFin_args M f
  obtain ⟨f1, f2⟩ := add_rn_isFin_args M fa
  obtain ⟨fc, fs⟩ := mul_rn_isFin_args M f1
  obtain ⟨-, fr⟩ := mul_rn_isFin_args M f2
  obtain ⟨fre, fim⟩ := add_rn_isFin_args M fs
  have u0 := u_nonneg
  have v0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have e0 := etaMin_nonneg
  have r0 : 0 ≤ (F.rad x h c).val := rad0.2 fr
  have H : highSize A x h c = mid.1.abs.val + mid.2.abs.val := by
    rw [val_abs, val_abs]; rfl
  have H0 : 0 ≤ highSize A x h c := by
    unfold highSize; positivity
  -- the chain length is exact
  set k : ℕ := 4 * A.n_harm + 3 * A.n_groups + 16 with hk
  have kv : ((k : ℕ) : ℝ) = 4 * A.n_harm + 3 * A.n_groups + 16 := by rw [hk]; push_cast; ring
  have chain : (sampled_bound.chain M A).val = k * u := by
    have dy : IsFloat64 ((k : ℝ) * 2 ^ (-53 : ℤ)) := by
      have h := isFloat64_dyadic (m := (k : ℤ)) (e := -53)
        (by
          rw [abs_of_nonneg (by positivity)]
          have a : (k : ℤ) ≤ 2 ^ 23 := by exact_mod_cast (by omega : k ≤ 2 ^ 23)
          exact a.trans (by norm_num))
        (by norm_num) (by norm_num)
      simpa using h
    have v := roundRNVal_val M (x := (k : ℝ) * 2 ^ (-53 : ℤ)) (by
      have := fc; unfold sampled_bound.chain lit at this; exact this)
    unfold sampled_bound.chain lit
    rw [← hk, v, rn_of_isFloat64 M dy, u_eq]
  have s := rn_add_ge M (isFloat64Unbounded_val fre) (isFloat64Unbounded_val fim)
    (by rw [val_abs, val_abs]; positivity)
  rw [← add_rn_val M fs, ← H] at s
  have s0 : 0 ≤ (M.add_rn mid.1.abs mid.2.abs).val := le_trans (mul_nonneg v0 H0) s
  have m1 : (1 - u) * ((sampled_bound.chain M A).val * (M.add_rn mid.1.abs mid.2.abs).val) - etaMin / 2 ≤
      (M.mul_rn (sampled_bound.chain M A) (M.add_rn mid.1.abs mid.2.abs)).val := by
    rw [mul_rn_val M f1]
    exact rn_ge M (mul_nonneg (by rw [chain]; positivity) s0)
  have m10 : 0 ≤ (M.mul_rn (sampled_bound.chain M A) (M.add_rn mid.1.abs mid.2.abs)).val := by
    rw [mul_rn_val M f1]
    exact rn_nonneg M (mul_nonneg (by rw [chain]; positivity) s0)
  have two : float64Two.val = 2 := rfl
  have m2 : (1 - u) * (2 * (F.rad x h c).val) - etaMin / 2 ≤ (M.mul_rn float64Two (F.rad x h c)).val := by
    rw [mul_rn_val M f2, two]
    exact rn_ge M (by positivity)
  have m20 : 0 ≤ (M.mul_rn float64Two (F.rad x h c)).val := by
    rw [mul_rn_val M f2, two]
    exact rn_nonneg M (by positivity)
  have a := rn_add_ge M (isFloat64Unbounded_val f1) (isFloat64Unbounded_val f2) (add_nonneg m10 m20)
  rw [← add_rn_val M fa] at a
  have a0 := le_trans (mul_nonneg v0 (add_nonneg m10 m20)) a
  have lv := (fin_lit M (x := 101 / 100) (by norm_num) (by norm_num))
  have t : (1 - u) * ((lit M (101 / 100)).val * (M.add_rn (M.mul_rn (sampled_bound.chain M A)
        (M.add_rn mid.1.abs mid.2.abs)) (M.mul_rn float64Two (F.rad x h c))).val) - etaMin / 2 ≤
      (M.mul_rn (lit M (101 / 100)) (M.add_rn (M.mul_rn (sampled_bound.chain M A)
        (M.add_rn mid.1.abs mid.2.abs)) (M.mul_rn float64Two (F.rad x h c)))).val := by
    rw [mul_rn_val M f]
    exact rn_ge M (mul_nonneg lv.2.2.2.2 a0)
  have t0 : 0 ≤ (M.mul_rn (lit M (101 / 100)) (M.add_rn (M.mul_rn (sampled_bound.chain M A)
        (M.add_rn mid.1.abs mid.2.abs)) (M.mul_rn float64Two (F.rad x h c)))).val := by
    rw [mul_rn_val M f]
    exact rn_nonneg M (mul_nonneg lv.2.2.2.2 a0)
  refine ⟨?_, t0⟩
  rw [← kv]
  set H' := highSize A x h c
  set r := (F.rad x h c).val
  set l := (lit M (101 / 100)).val with hl
  set S := (M.add_rn mid.1.abs mid.2.abs).val
  set P := (M.mul_rn (sampled_bound.chain M A) (M.add_rn mid.1.abs mid.2.abs)).val
  set Q := (M.mul_rn float64Two (F.rad x h c)).val
  set R := (M.add_rn (M.mul_rn (sampled_bound.chain M A) (M.add_rn mid.1.abs mid.2.abs))
    (M.mul_rn float64Two (F.rad x h c))).val
  have eta1 : etaMin ≤ 1 / 10 ^ 200 := tiny
  have lbig : (1 - u) * (101 / 100) - etaMin / 2 ≤ l := lv.2.2.1
  have l1 : (100999 : ℝ) / 100000 ≤ l := by
    refine le_trans ?_ lbig
    have : (100999 : ℝ) / 100000 + 1 / 10 ^ 200 ≤ (1 - u) * (101 / 100) := by rw [u_eq]; norm_num
    linarith
  have l2 : l ≤ 2 := by
    have h1 : l ≤ (1 + u) * (101 / 100) + etaMin / 2 := lv.2.2.2.1
    have : (1 + u) * (101 / 100) + 1 / 10 ^ 200 ≤ (2 : ℝ) := by rw [u_eq]; norm_num
    linarith
  set ku : ℝ := k * u with hku
  have ku0 : 0 ≤ ku := by positivity
  rw [chain] at m1
  have P1 : (1 - u) ^ 2 * (ku * H') - etaMin / 2 ≤ P := by
    refine le_trans ?_ m1
    have : (1 - u) * (ku * H') ≤ ku * S := by
      have := mul_le_mul_of_nonneg_left s ku0
      linarith
    have := mul_le_mul_of_nonneg_left this v0
    nlinarith
  have Q1 : (1 - u) ^ 2 * (2 * r) - etaMin / 2 ≤ Q := by
    refine le_trans ?_ m2
    have : (1 - u) ^ 2 * (2 * r) ≤ (1 - u) * (2 * r) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [sq]; exact mul_le_of_le_one_left v0 one_sub_u_le_one
    linarith
  have R1 : (1 - u) ^ 3 * (ku * H' + 2 * r) - etaMin ≤ R := by
    refine le_trans ?_ a
    have := mul_le_mul_of_nonneg_left (add_le_add P1 Q1) v0
    have e : (1 - u) * etaMin ≤ etaMin := mul_le_of_le_one_left e0 one_sub_u_le_one
    nlinarith
  set β : ℝ := ku * H' + 2 * r with hβ
  have β0 : 0 ≤ β := add_nonneg (mul_nonneg ku0 H0) (by positivity)
  have R2 : l * ((1 - u) ^ 3 * β) - 2 * etaMin ≤ l * R := by
    have h1 := mul_le_mul_of_nonneg_left R1 lv.2.2.2.2
    have h2 := mul_le_mul_of_nonneg_right l2 e0
    nlinarith
  have c4 : (1009 : ℝ) / 1000 ≤ (1 - u) ^ 4 * (100999 / 100000) := by rw [u_eq]; norm_num
  have main : 1009 / 1000 * β ≤ (1 - u) * (l * ((1 - u) ^ 3 * β)) := by
    have h1 : 1009 / 1000 * β ≤ (1 - u) ^ 4 * (100999 / 100000) * β := mul_le_mul_of_nonneg_right c4 β0
    have h2 : (1 - u) ^ 4 * (100999 / 100000) * β ≤ (1 - u) ^ 4 * l * β :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l1 (pow_nonneg v0 4)) β0
    have e : (1 - u) * (l * ((1 - u) ^ 3 * β)) = (1 - u) ^ 4 * l * β := by ring
    linarith
  refine le_trans ?_ t
  have h3 := mul_le_mul_of_nonneg_left R2 v0
  have e : (1 - u) * (2 * etaMin) ≤ 2 * etaMin := mul_le_of_le_one_left (by positivity) one_sub_u_le_one
  have e2 : 0 ≤ etaMin / 2 := by positivity
  have e3 : (1 - u) * (l * ((1 - u) ^ 3 * β) - 2 * etaMin) =
      (1 - u) * (l * ((1 - u) ^ 3 * β)) - (1 - u) * (2 * etaMin) := by ring
  linarith

/-- The arithmetic of lines 145: from the root of the largest sum `f` to the number `err`. -/
private lemma err_num (M : ArithModel) {root : Float64Val} {f : ℝ} (f0 : 0 ≤ f) (fom : f ≤ omegaMax)
    (rf : root.IsFin) (rv : |root.val - Real.sqrt f| ≤ 2 ^ (-36 : ℤ) * Real.sqrt f)
    (fin : (M.add_rn (M.mul_rn (M.mul_rn root float64Two) (lit M (1 + 2 ^ (-30 : ℤ)))) (lit M (1 / 10 ^ 300))).IsFin) :
    let err := M.add_rn (M.mul_rn (M.mul_rn root float64Two) (lit M (1 + 2 ^ (-30 : ℤ)))) (lit M (1 / 10 ^ 300))
    2 * Real.sqrt f - 4 * etaMin ≤ err.val ∧ 0 ≤ err.val ∧ err.val ≤ 10 ^ 160 := by
  intro err
  have u0 := u_nonneg
  have v0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have v1 : (1 - u) ≤ 1 := one_sub_u_le_one
  have e0 := etaMin_nonneg
  have small : etaMin ≤ 1 := tiny.trans (by norm_num)
  obtain ⟨fy, fz⟩ := add_rn_isFin_args M fin
  obtain ⟨fm, fc⟩ := mul_rn_isFin_args M fy
  have s0 := Real.sqrt_nonneg f
  have rv' := abs_le.1 rv
  have rlo : (1 - 2 ^ (-36 : ℤ)) * Real.sqrt f ≤ root.val := by linarith [rv'.1]
  have u2 : (0 : ℝ) ≤ 1 - 2 ^ (-36 : ℤ) := by norm_num
  have root0 : 0 ≤ root.val := le_trans (mul_nonneg u2 s0) rlo
  have sq512 : Real.sqrt f ≤ (2 ^ 256) ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine fom.trans ?_
    unfold omegaMax
    refine (sub_le_self _ (by positivity)).trans_eq ?_
    rw [show (1024 : ℤ) = ((256 * 2 * 2 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul, pow_mul]
  have rhi : root.val ≤ 2 * (2 ^ 256) ^ 2 := by
    have h1 : root.val ≤ (1 + 2 ^ (-36 : ℤ)) * Real.sqrt f := by linarith [rv'.2]
    have h2 : (1 + 2 ^ (-36 : ℤ) : ℝ) ≤ 2 := by norm_num
    exact h1.trans (mul_le_mul h2 sq512 s0 (by norm_num))
  have two : float64Two.val = 2 := rfl
  have c30 : (lit M (1 + 2 ^ (-30 : ℤ))).val = 1 + 2 ^ (-30 : ℤ) := by
    have v := roundRNVal_val M (x := 1 + (2 : ℝ) ^ (-30 : ℤ)) (by have := fc; unfold lit at this; exact this)
    unfold lit
    rw [v, rn_of_isFloat64 M isFloat64_sumFactor]
  have z0 : 0 ≤ (lit M (1 / 10 ^ 300)).val ∧ (lit M (1 / 10 ^ 300)).val ≤ 1 := by
    have h0 : (0 : ℝ) ≤ 1 / 10 ^ 300 := by positivity
    have h1 : (1 : ℝ) / 10 ^ 300 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have v := roundRNVal_val M (x := (1 : ℝ) / 10 ^ 300) (by have := fz; unfold lit at this; exact this)
    unfold lit
    rw [v]
    exact ⟨rn_nonneg M h0, (rn_mono M h1).trans_eq (rn_of_isFloat64 M isFloat64_one)⟩
  have m0 : 0 ≤ root.val * float64Two.val := by rw [two]; positivity
  have m1 : (M.mul_rn root float64Two).val = M.rn (root.val * 2) := by rw [mul_rn_val M fm, two]
  have m10 : 0 ≤ (M.mul_rn root float64Two).val := by rw [m1]; exact rn_nonneg M (by positivity)
  have m1lo : (1 - u) * (root.val * 2) - etaMin / 2 ≤ (M.mul_rn root float64Two).val := by
    rw [m1]; exact rn_ge M (by positivity)
  have m1hi : (M.mul_rn root float64Two).val ≤ (1 + u) * (root.val * 2) + etaMin / 2 := by
    rw [m1]; exact rn_le M (by positivity)
  set m := (M.mul_rn root float64Two).val with hm
  have c0 : (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ) := by positivity
  have yv : (M.mul_rn (M.mul_rn root float64Two) (lit M (1 + 2 ^ (-30 : ℤ)))).val
      = M.rn (m * (1 + 2 ^ (-30 : ℤ))) := by rw [mul_rn_val M fy, c30]
  have y0 : 0 ≤ (M.mul_rn (M.mul_rn root float64Two) (lit M (1 + 2 ^ (-30 : ℤ)))).val := by
    rw [yv]; exact rn_nonneg M (mul_nonneg m10 c0)
  have ylo : (1 - u) * (m * (1 + 2 ^ (-30 : ℤ))) - etaMin / 2 ≤
      (M.mul_rn (M.mul_rn root float64Two) (lit M (1 + 2 ^ (-30 : ℤ)))).val := by
    rw [yv]; exact rn_ge M (mul_nonneg m10 c0)
  have yhi : (M.mul_rn (M.mul_rn root float64Two) (lit M (1 + 2 ^ (-30 : ℤ)))).val ≤
      (1 + u) * (m * (1 + 2 ^ (-30 : ℤ))) + etaMin / 2 := by
    rw [yv]; exact rn_le M (mul_nonneg m10 c0)
  set y := (M.mul_rn (M.mul_rn root float64Two) (lit M (1 + 2 ^ (-30 : ℤ)))).val with hy
  have ev : (M.add_rn (M.mul_rn (M.mul_rn root float64Two) (lit M (1 + 2 ^ (-30 : ℤ)))) (lit M (1 / 10 ^ 300))).val
      = M.rn (y + (lit M (1 / 10 ^ 300)).val) := add_rn_val M fin
  have sum0 : 0 ≤ y + (lit M (1 / 10 ^ 300)).val := add_nonneg y0 z0.1
  have elo : (1 - u) * (y + (lit M (1 / 10 ^ 300)).val) ≤
      (M.add_rn (M.mul_rn (M.mul_rn root float64Two) (lit M (1 + 2 ^ (-30 : ℤ)))) (lit M (1 / 10 ^ 300))).val := by
    rw [ev]
    exact rn_add_ge M (isFloat64Unbounded_val fy) (isFloat64Unbounded_val fz) sum0
  have ehi : (M.add_rn (M.mul_rn (M.mul_rn root float64Two) (lit M (1 + 2 ^ (-30 : ℤ)))) (lit M (1 / 10 ^ 300))).val
      ≤ (1 + u) * (y + (lit M (1 / 10 ^ 300)).val) + etaMin / 2 := by
    rw [ev]; exact rn_le M sum0
  have errge : 2 * Real.sqrt f - 4 * etaMin ≤
      (M.add_rn (M.mul_rn (M.mul_rn root float64Two) (lit M (1 + 2 ^ (-30 : ℤ)))) (lit M (1 / 10 ^ 300))).val := by
    refine le_trans ?_ elo
    have a : (1 - u) * y ≤ (1 - u) * (y + (lit M (1 / 10 ^ 300)).val) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right z0.1) v0
    refine le_trans ?_ a
    set c : ℝ := 1 + 2 ^ (-30 : ℤ) with hc
    have c2 : c ≤ 2 := by rw [hc]; norm_num
    have v1 : (1 - u) ≤ 1 := one_sub_u_le_one
    have b1 : (1 - u) * (((1 - u) * (root.val * 2) - etaMin / 2) * c) - etaMin / 2 ≤ y := by
      refine le_trans ?_ ylo
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m1lo c0) v0
      linarith
    have b2 : (1 - u) ^ 2 * c * (root.val * 2) - 2 * etaMin ≤ y := by
      refine le_trans ?_ b1
      have d : (1 - u) * (etaMin / 2 * c) ≤ etaMin := by
        have h1 : etaMin / 2 * c ≤ etaMin := by
          have := mul_le_mul_of_nonneg_left c2 (by positivity : (0 : ℝ) ≤ etaMin / 2)
          linarith
        exact (mul_le_of_le_one_left (by positivity) v1).trans h1
      nlinarith
    have k : (1 : ℝ) ≤ (1 - u) ^ 3 * c * (1 - 2 ^ (-36 : ℤ)) := by rw [hc, u_eq]; norm_num
    have b3 : 2 * Real.sqrt f ≤ (1 - u) ^ 3 * c * (root.val * 2) := by
      have h1 := mul_le_mul_of_nonneg_right k (mul_nonneg zero_le_two s0)
      have h2 : (1 - u) ^ 3 * c * ((1 - 2 ^ (-36 : ℤ)) * Real.sqrt f * 2) ≤ (1 - u) ^ 3 * c * (root.val * 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [rlo]) (mul_nonneg (pow_nonneg v0 3) c0)
      refine (one_mul _).symm.le.trans (h1.trans (le_trans (le_of_eq ?_) h2))
      ring
    have h3 := mul_le_mul_of_nonneg_left b2 v0
    have d : (1 - u) * (2 * etaMin) ≤ 2 * etaMin := mul_le_of_le_one_left (by positivity) v1
    nlinarith
  have errv : err.val = M.rn (y + (lit M (1 / 10 ^ 300)).val) := ev
  refine ⟨errge, by rw [errv]; exact rn_nonneg M sum0, ?_⟩
  refine ehi.trans ?_
  have c2 : (1 + 2 ^ (-30 : ℤ) : ℝ) ≤ 2 := by norm_num
  have u1 : (1 + u : ℝ) ≤ 2 := by rw [u_eq]; norm_num
  have big : (1 : ℝ) ≤ (2 ^ 256) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
  have last : 128 * ((2 : ℝ) ^ 256) ^ 2 ≤ 10 ^ 160 := by norm_num
  have mh : m ≤ 10 * (2 ^ 256) ^ 2 := by
    have h1 : (1 + u) * (root.val * 2) ≤ 2 * (2 * (2 ^ 256) ^ 2 * 2) :=
      mul_le_mul u1 (mul_le_mul_of_nonneg_right rhi zero_le_two) (by positivity) zero_le_two
    generalize ((2 : ℝ) ^ 256) ^ 2 = P at h1 big ⊢
    calc m ≤ (1 + u) * (root.val * 2) + etaMin / 2 := m1hi
      _ ≤ 2 * (2 * P * 2) + 1 / 2 := add_le_add h1 (div_le_div_of_nonneg_right small zero_le_two)
      _ ≤ 10 * P := by linarith only [big]
  have yh : y ≤ 44 * (2 ^ 256) ^ 2 := by
    have h1 : (1 + u) * (m * (1 + 2 ^ (-30 : ℤ))) ≤ 2 * (10 * (2 ^ 256) ^ 2 * 2) :=
      mul_le_mul u1 (mul_le_mul mh c2 c0 (by positivity)) (mul_nonneg m10 c0) zero_le_two
    generalize ((2 : ℝ) ^ 256) ^ 2 = P at h1 big ⊢
    calc y ≤ (1 + u) * (m * (1 + 2 ^ (-30 : ℤ))) + etaMin / 2 := yhi
      _ ≤ 2 * (10 * P * 2) + 1 / 2 := add_le_add h1 (div_le_div_of_nonneg_right small zero_le_two)
      _ ≤ 44 * P := by linarith only [big]
  have zh : (lit M (1 / 10 ^ 300)).val ≤ 1 := z0.2
  have h1 : (1 + u) * (y + (lit M (1 / 10 ^ 300)).val) ≤ 2 * (44 * (2 ^ 256) ^ 2 + 1) :=
    mul_le_mul u1 (add_le_add yh zh) sum0 zero_le_two
  refine le_trans ?_ last
  generalize ((2 : ℝ) ^ 256) ^ 2 = P at h1 big ⊢
  linarith

private lemma bsum_nonneg (A : Arguments) (F : Field) {x c : ℕ} (h0 : ∀ h < A.n_harm, 0 ≤ (F.rad x h c).val) :
    0 ≤ bsum A F x c := by
  refine Finset.sum_nonneg fun h hh => ?_
  rw [Finset.mem_range] at hh
  have r := h0 h hh
  have : 0 ≤ highSize A x h c := by unfold highSize; positivity
  have := u_nonneg
  positivity

/-- Line 142: one sum `p_c`. -/
private lemma per_low (M : ArithModel) {A : Arguments} {F : Field} (nlt : A.n_harm < 2 ^ 20) (gle : A.n_groups ≤ 16)
    {x c : ℕ} (rad : ∀ h < A.n_harm, NonNegOrInf (F.rad x h c)) (radf : ∀ h < A.n_harm, (F.rad x h c).IsFin)
    {p : Float64Val} (hp : p ∈ torch.sum M fun h : Fin A.n_harm => sampled_bound.term M A F x h.val c)
    (termf : ∀ h : Fin A.n_harm, NonNegOrInf (sampled_bound.term M A F x h.val c)) (pf : p.IsFin) :
    1008 / 1000 * bsum A F x c ≤ p.val + 2 ^ 22 * etaMin := by
  have e0 := etaMin_nonneg
  have u0 := u_nonneg
  obtain ⟨tf, sumle⟩ := (torch.sum_lower M hp termf).2 pf
  have tl := fun h : Fin A.n_harm => term_low M A F nlt gle (rad _ h.isLt) (tf h)
  have t1 : 1009 / 1000 * bsum A F x c - A.n_harm * (3 * etaMin) ≤
      ∑ h : Fin A.n_harm, (sampled_bound.term M A F x h.val c).val := by
    have s1 := Finset.sum_le_sum (s := Finset.univ) fun h (_ : h ∈ Finset.univ) => (tl h).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at s1
    unfold bsum
    rw [Finset.sum_range]
    exact s1
  have T0 : 0 ≤ ∑ h : Fin A.n_harm, (sampled_bound.term M A F x h.val c).val :=
    Finset.sum_nonneg fun h _ => (tl h).2
  have half : (9999 / 10000 : ℝ) ≤ (1 - u) ^ (A.n_harm - 1) := by
    have c1 := bernoulli_one_sub_u (A.n_harm - 1)
    have c2 : ((A.n_harm - 1 : ℕ) : ℝ) ≤ 2 ^ 20 := by exact_mod_cast (by omega : A.n_harm - 1 ≤ 2 ^ 20)
    have c3 := mul_le_mul_of_nonneg_right c2 u_nonneg
    have c4 : (2 : ℝ) ^ 20 * u ≤ 1 / 10000 := by rw [u_eq]; norm_num
    linarith
  have h1 := (mul_le_mul_of_nonneg_right half T0).trans sumle
  have n2 : (A.n_harm : ℝ) * (3 * etaMin) ≤ 2 ^ 22 * etaMin := by
    have : (A.n_harm : ℝ) ≤ 2 ^ 20 := by exact_mod_cast nlt.le
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 3 * etaMin)
    have e : (2 : ℝ) ^ 22 = 2 ^ 20 * 4 := by rw [show (22 : ℕ) = 20 + 2 from rfl, pow_add]; norm_num
    have z : 0 ≤ (2 : ℝ) ^ 20 * etaMin := by positivity
    rw [e]; linarith
  have b0 : 0 ≤ bsum A F x c := bsum_nonneg A F fun h hh => (rad h hh).2 (radf h hh)
  linarith

/-- Line 143 against `bsum`: pure estimates of the square roots. -/
private lemma norm_chain {n : ℕ} (nc9 : n ≤ 9) (p b : Fin n → ℝ) (b0 : ∀ c, 0 ≤ b c) {f e : ℝ}
    (per_lo : ∀ c, 1008 / 1000 * b c ≤ p c + 2 ^ 22 * etaMin)
    (frob_lo : (1 - u) ^ 9 * (∑ c, p c ^ 2) - 5 * etaMin ≤ f) (errge : 2 * Real.sqrt f - 4 * etaMin ≤ e) :
    201 / 100 * Real.sqrt (∑ c, b c ^ 2) ≤ e + 1 / 10 ^ 150 := by
  have u0 := u_nonneg
  have v0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have e0 := etaMin_nonneg
  have eta1 : etaMin ≤ 1 / 10 ^ 200 := tiny
  have norm1 := mink p (fun _ => 2 ^ 22 * etaMin) (fun c => 1008 / 1000 * b c)
    (fun c => mul_nonneg (by norm_num) (b0 c)) per_lo
  have lhs : Real.sqrt (∑ c : Fin n, (1008 / 1000 * b c) ^ 2)
      = 1008 / 1000 * Real.sqrt (∑ c : Fin n, b c ^ 2) := by
    simp only [mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have rhs : Real.sqrt (∑ _c : Fin n, ((2 : ℝ) ^ 22 * etaMin) ^ 2) ≤ 3 * (2 ^ 22 * etaMin) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_le_left (by positivity)]
    have : (n : ℝ) ≤ 9 := by exact_mod_cast nc9
    have := mul_le_mul_of_nonneg_right this (sq_nonneg ((2 : ℝ) ^ 22 * etaMin))
    nlinarith
  rw [lhs] at norm1
  set S : ℝ := ∑ c, p c ^ 2 with hS
  set N : ℝ := Real.sqrt (∑ c : Fin n, b c ^ 2) with hN
  have N0 : 0 ≤ N := Real.sqrt_nonneg _
  have S0 : 0 ≤ S := Finset.sum_nonneg fun c _ => sq_nonneg _
  have sS := Real.sqrt_nonneg S
  have r1 : (1 - 10 * u) * Real.sqrt S ≤ Real.sqrt ((1 - u) ^ 9 * S) := by
    have k : (1 - 10 * u) ^ 2 ≤ (1 - u) ^ 9 := by rw [u_eq]; norm_num
    have k0 : (0 : ℝ) ≤ 1 - 10 * u := by rw [u_eq]; norm_num
    rw [Real.sqrt_mul (pow_nonneg v0 9)]
    refine mul_le_mul_of_nonneg_right ?_ sS
    rw [← Real.sqrt_sq k0]
    exact Real.sqrt_le_sqrt k
  have r2 : Real.sqrt (5 * etaMin) ≤ 1 / 10 ^ 151 := by
    rw [Real.sqrt_le_left (by positivity)]
    have a : (10 : ℝ) ^ 101 ≤ 2 ^ (10 * 33 + 7 : ℕ) := by
      rw [show (101 : ℕ) = 3 * 33 + 2 from rfl, pow_add, pow_add, pow_mul, pow_mul]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) 33) (by norm_num) (by positivity)
        (by positivity)
    have b : ((10 : ℝ) ^ 101) ^ 3 ≤ 2 ^ (1074 : ℕ) := by
      refine (pow_le_pow_left₀ (by positivity) a 3).trans ?_
      rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)
    have e2 := eta_le (by positivity) b
    have c : 5 * (1 / ((10 : ℝ) ^ 101) ^ 3) ≤ (1 / 10 ^ 151) ^ 2 := by norm_num
    linarith
  have r3 := (sqrt_sub_le ((1 - u) ^ 9 * S) (5 * etaMin) (by positivity)).trans (Real.sqrt_le_sqrt frob_lo)
  have low : (1 - 10 * u) * Real.sqrt S - 1 / 10 ^ 151 ≤ Real.sqrt f := by linarith
  have k1 : (201 / 100 : ℝ) ≤ 2 * (1 - 10 * u) * (1008 / 1000) := by rw [u_eq]; norm_num
  have k2 : (0 : ℝ) ≤ 1 - 10 * u := by rw [u_eq]; norm_num
  have k3 : (1 - 10 * u : ℝ) ≤ 1 := by linarith
  beta_reduce at norm1
  have low2 : (1 - 10 * u) * (1008 / 1000 * N - 3 * (2 ^ 22 * etaMin)) - 1 / 10 ^ 151 ≤ Real.sqrt f := by
    refine le_trans ?_ low
    have := mul_le_mul_of_nonneg_left (show 1008 / 1000 * N - 3 * (2 ^ 22 * etaMin) ≤ Real.sqrt S from
      sub_le_iff_le_add.2 (norm1.trans (add_le_add le_rfl rhs))) k2
    linarith
  have small : 2 * (3 * (2 ^ 22 * etaMin)) + 4 * etaMin ≤ 1 / 10 ^ 151 := by
    have h1 : (2 * (3 * 2 ^ 22) + 4) * (1 / 10 ^ 200 : ℝ) ≤ 1 / 10 ^ 151 := by norm_num
    have h2 := mul_le_mul_of_nonneg_left eta1 (by norm_num : (0 : ℝ) ≤ 2 * (3 * 2 ^ 22) + 4)
    linarith
  have d : (1 - 10 * u) * (3 * (2 ^ 22 * etaMin)) ≤ 3 * (2 ^ 22 * etaMin) :=
    mul_le_of_le_one_left (by positivity) k3
  have h1 := mul_le_mul_of_nonneg_right k1 N0
  have h2 : (3 : ℝ) / 10 ^ 151 ≤ 1 / 10 ^ 150 := by norm_num
  nlinarith

private lemma err_bounds (M : ArithModel) {A : Arguments} {F : Field} (given : Assumed A F)
    {err : Float64Val} (out : err ∈ sampled_bound.error M A F) (fin : err.IsFin) :
    0 < A.n_points ∧ 0 ≤ err.val ∧ err.val ≤ 10 ^ 160 ∧ ∀ x < A.n_points,
      201 / 100 * Real.sqrt (∑ c : Fin A.shape.nc, bsum A F x c.val ^ 2) ≤ err.val + 1 / 10 ^ 150 := by
  have out0 := out
  have moderate := sampled_bound.moderate_of_finite_error M given out0 fin
  rw [sampled_bound.error_def] at out
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at out
  obtain ⟨per, hper, sums, hsums, frob, hfrob, root, hroot, rfl⟩ := out
  have u0 := u_nonneg
  have v0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have e0 := etaMin_nonneg
  have eta1 : etaMin ≤ 1 / 10 ^ 200 := tiny
  obtain ⟨fy, fz⟩ := add_rn_isFin_args M fin
  obtain ⟨fm, -⟩ := mul_rn_isFin_args M fy
  obtain ⟨rootf, -⟩ := mul_rn_isFin_args M fm
  have frobf : frob.IsFin := hroot.1 rootf
  have radn : ∀ x < A.n_points, ∀ h < A.n_harm, ∀ c < A.shape.nc, NonNegOrInf (F.rad x h c) :=
    fun x hx h hh c hc => (given.balls x hx h hh c hc).1
  have termf : ∀ (x : Fin A.n_points) (c : Fin A.shape.nc) (h : Fin A.n_harm),
      NonNegOrInf (sampled_bound.term M A F x.val h.val c.val) := by
    intro x c h
    have r := radn _ x.isLt _ h.isLt _ c.isLt
    have a : NonNegOrInf (M.add_rn (A.V (A.place x.val h.val c.val)).1.abs (A.V (A.place x.val h.val c.val)).2.abs) :=
      nonNegOrInf_add_rn M (nonNegOrInf_abs _) (nonNegOrInf_abs _)
    have c0 : NonNegOrInf (sampled_bound.chain M A) := by
      have k : ((4 * A.n_harm + 3 * A.n_groups + 16 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) ≤ (10 ^ 153) ^ 2 := by
        have n := given.n_lt
        have g := given.groups_le
        have k2 : ((4 * A.n_harm + 3 * A.n_groups + 16 : ℕ) : ℝ) ≤ 2 ^ 23 := by
          exact_mod_cast (by omega : 4 * A.n_harm + 3 * A.n_groups + 16 ≤ 2 ^ 23)
        have z : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
        exact (mul_le_mul k2 z (by positivity) (by positivity)).trans (by norm_num)
      have l := fin_lit M (by positivity) k
      exact nonNegOrInf_of_fin l.1 l.2.2.2.2
    have two : NonNegOrInf float64Two := nonNegOrInf_of_fin trivial (by
      change (0 : ℝ) ≤ 2; norm_num)
    have l101 := fin_lit M (x := 101 / 100) (by norm_num) (by norm_num)
    exact nonNegOrInf_mul_rn M (nonNegOrInf_of_fin l101.1 l101.2.2.2.2)
      (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M c0 a) (nonNegOrInf_mul_rn M two r))
  have pn := fun x c => torch.sum_lower M (hper x c) (termf x c)
  have sqn : ∀ x c, NonNegOrInf (M.mul_rn (per x c) (per x c)) := fun x c =>
    nonNegOrInf_mul_rn M (pn x c).1 (pn x c).1
  have sn := fun x => torch.sum_lower M (hsums x) (sqn x)
  obtain ⟨⟨x0, hx0⟩, hmax⟩ := hfrob
  replace hx0 : sums x0 = frob := by first | exact hx0 | exact hx0.symm
  have points : 0 < A.n_points := x0.pos
  have frob0 : 0 ≤ frob.val := by rw [← hx0]; exact (sn x0).1.2 (hx0 ▸ frobf)
  have frobom : frob.val ≤ omegaMax := by
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin frobf
    exact le_trans (le_abs_self _) hv.2
  obtain ⟨rf, rv⟩ := hroot.2 frobf frob0
  obtain ⟨rf, rv⟩ := hroot.2 frobf frob0
  obtain ⟨errge, err0, errhi⟩ := err_num M frob0 frobom rf rv fin
  refine ⟨points, err0, errhi, fun x hx => ?_⟩
  set X : Fin A.n_points := ⟨x, hx⟩ with hX
  have le : (sums X).le frob := by
    rcases hmax with h | h
    · rw [h] at frobf; exact frobf.elim
    · exact h X
  have sf : (sums X).IsFin ∧ (sums X).val ≤ frob.val := by
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin frobf
    have n := (sn X).1
    revert le n
    rcases sums X with ⟨a, ha⟩ | _ | _ | _ <;>
      simp [Float64Val.le, Float64Val.IsFin, Float64Val.val, NonNegOrInf]
    exact fun h _ => h
  obtain ⟨sqf, sqle⟩ := (sn X).2 sf.1
  have pf := fun c => (mul_rn_isFin_args M (sqf c)).1
  have nc : A.shape.nc - 1 ≤ 8 := by cases A.shape <;> simp [Shape.nc]
  have nc9 : A.shape.nc ≤ 9 := by cases A.shape <;> simp [Shape.nc]
  set p : Fin A.shape.nc → ℝ := fun c => (per X c).val with hp
  have p0 : ∀ c, 0 ≤ p c := fun c => (pn X c).1.2 (pf c)
  have sq_lo : ∀ c, (1 - u) * p c ^ 2 - etaMin / 2 ≤ (M.mul_rn (per X c) (per X c)).val := by
    intro c
    rw [mul_rn_val M (sqf c), sq]
    exact rn_ge M (mul_self_nonneg _)
  have frob_lo : (1 - u) ^ 9 * (∑ c, p c ^ 2) - 5 * etaMin ≤ frob.val := by
    refine le_trans ?_ sf.2
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right (one_sub_u_pow_anti nc)
      (Finset.sum_nonneg fun c _ => (sqn X c).2 (sqf c))) sqle)
    have s1 : ∑ c, ((1 - u) * p c ^ 2 - etaMin / 2) ≤ ∑ c, (M.mul_rn (per X c) (per X c)).val :=
      Finset.sum_le_sum fun c _ => sq_lo c
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at s1
    have s2 := mul_le_mul_of_nonneg_left s1 (pow_nonneg v0 8)
    have s3 : (1 - u) ^ 8 * ((A.shape.nc : ℝ) * (etaMin / 2)) ≤ 5 * etaMin := by
      have h1 : (A.shape.nc : ℝ) * (etaMin / 2) ≤ 5 * etaMin := by
        have : (A.shape.nc : ℝ) ≤ 9 := by exact_mod_cast nc9
        have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ etaMin / 2)
        linarith
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ v0 one_sub_u_le_one)).trans h1
    have e : (1 - u) ^ 9 * (∑ c, p c ^ 2) = (1 - u) ^ 8 * ((1 - u) * ∑ c, p c ^ 2) := by
      rw [pow_succ]; ring
    rw [mul_sub] at s2
    linarith
  have radf : ∀ (c : Fin A.shape.nc), ∀ h < A.n_harm, (F.rad x h c.val).IsFin := fun c h hh =>
    ((moderate x hx c.val c.isLt).1 h hh).2
  have b0 : ∀ c : Fin A.shape.nc, 0 ≤ bsum A F x c.val := fun c =>
    bsum_nonneg A F fun h hh => (radn _ hx _ hh _ c.isLt).2 (radf c h hh)
  have per_lo : ∀ c : Fin A.shape.nc, 1008 / 1000 * bsum A F x c.val ≤ p c + 2 ^ 22 * etaMin := fun c =>
    per_low M given.n_lt given.groups_le (fun h hh => radn _ hx _ hh _ c.isLt) (radf c) (hper X c)
      (termf X c) (pf c)
  exact norm_chain nc9 p (fun c => bsum A F x c.val) b0 per_lo frob_lo errge

/-! #### The computed field, the widening and the margin -/

private lemma field_err (M : ArithModel) {A : Arguments} {F : Field} (given : Assumed A F)
    {err : Float64Val} (out : err ∈ sampled_bound.error M A F) (fin : err.IsFin) {out0 out' : ℕ → Float64Val}
    (ran : out' ∈ sampled_extremes M A out0) {x a b : ℕ} (hx : x < A.n_points) (ha : a < A.N1) (hb : b < A.N2) :
    (∀ c < A.shape.nc, (sampled_extremes.value M A x a b c).IsFin) ∧
    Real.sqrt (∑ c ∈ Finset.range A.shape.nc,
        ‖(sampled_extremes.value M A x a b c).val - exactSum A F x a b c‖ ^ 2) ≤ err.val / 2 + 1 / 10 ^ 150 := by
  obtain ⟨-, e0, -, low⟩ := err_bounds M given out fin
  have moderate := sampled_bound.moderate_of_finite_error M given out fin
  have K1 := (sampled_extremes.contract M A F given ran).1
  have k := fun c (hc : c < A.shape.nc) => K1 x hx c hc (moderate x hx c hc) a ha b hb
  refine ⟨fun c hc => (k c hc).1, ?_⟩
  have nc9 : A.shape.nc ≤ 9 := by cases A.shape <;> simp [Shape.nc]
  have c0 : (0 : ℝ) ≤ 1 + 1 / 2 ^ 29 := by positivity
  have b0 : ∀ c : Fin A.shape.nc, 0 ≤ bsum A F x c.val := by
    intro c
    refine Finset.sum_nonneg fun h hh => ?_
    rw [Finset.mem_range] at hh
    have r := ((given.balls x hx h hh c.val c.isLt).1).2 ((moderate x hx c.val c.isLt).1 h hh).2
    have : 0 ≤ highSize A x h c.val := by unfold highSize; positivity
    have := u_nonneg
    positivity
  rw [Finset.sum_range]
  have m := mink (fun c : Fin A.shape.nc => (1 + 1 / 2 ^ 29) * bsum A F x c.val) (fun _ => 1 / 10 ^ 300)
    (fun c : Fin A.shape.nc => ‖(sampled_extremes.value M A x a b c.val).val - exactSum A F x a b c.val‖)
    (fun _ => norm_nonneg _) (fun c => (k c.val c.isLt).2)
  have lhs : Real.sqrt (∑ c : Fin A.shape.nc, ((1 + 1 / 2 ^ 29) * bsum A F x c.val) ^ 2)
      = (1 + 1 / 2 ^ 29) * Real.sqrt (∑ c : Fin A.shape.nc, bsum A F x c.val ^ 2) := by
    simp only [mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c0]
  have t300 : (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 200 := inv10 (by norm_num)
  have t0 : (0 : ℝ) ≤ 1 / 10 ^ 300 := by positivity
  generalize (1 : ℝ) / 10 ^ 300 = t at m t300 t0
  have rhs : Real.sqrt (∑ _c : Fin A.shape.nc, t ^ 2) ≤ 3 * t := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_le_left (by positivity)]
    have h9 : (A.shape.nc : ℝ) ≤ 9 := by exact_mod_cast nc9
    have := mul_le_mul_of_nonneg_right h9 (sq_nonneg t)
    have e : (3 * t) ^ 2 = 9 * t ^ 2 := by ring
    rw [e]; exact this
  rw [lhs] at m
  have l := low x hx
  set N : ℝ := Real.sqrt (∑ c : Fin A.shape.nc, bsum A F x c.val ^ 2) with hN
  have N0 : 0 ≤ N := Real.sqrt_nonneg _
  have h1 : (1 + 1 / 2 ^ 29) * N ≤ (err.val + 1 / 10 ^ 150) / 2 := by
    have k1 : ((1 : ℝ) + 1 / 2 ^ 29) ≤ 201 / 100 / 2 := by norm_num
    have := mul_le_mul_of_nonneg_right k1 N0
    linarith
  have h2 : (3 : ℝ) * (1 / 10 ^ 200) ≤ 1 / 10 ^ 150 / 2 := by norm_num
  linarith

private lemma widening_val (M : ArithModel) {upper lower : Float64Val} {k : ℕ} (hk : k ≤ 4)
    (f : (widening M upper lower k).IsFin) :
    upper.IsFin ∧ lower.IsFin ∧ (1 - 3 * u) * (1 / 10 ^ 90) ≤ (widening M upper lower k).val ∧
      (widening M upper lower k).val ≤ 11 / 1000 * (|upper.val| + |lower.val|) + 1 / 10 ^ 89 := by
  unfold widening at f ⊢
  obtain ⟨f2, f90⟩ := add_rn_isFin_args M f
  obtain ⟨f1, fS⟩ := mul_rn_isFin_args M f2
  obtain ⟨fc1, fc2⟩ := mul_rn_isFin_args M f1
  obtain ⟨fu, fl⟩ := add_rn_isFin_args M fS
  have u' := isFin_abs_iff.1 fu
  have l' := isFin_abs_iff.1 fl
  have u0 := u_nonneg
  have v0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have e0 := etaMin_nonneg
  have eta1 : etaMin ≤ 1 / 10 ^ 200 := tiny
  have c1 := fin_lit M (x := 1 / 10 ^ 6) (by positivity) (by norm_num)
  have ten : (10 : ℝ) ^ k ≤ 10 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
  have c2 := fin_lit M (x := (10 : ℝ) ^ k) (by positivity) (ten.trans (by norm_num))
  have c9 := fin_lit M (x := 1 / 10 ^ 90) (by positivity) (by norm_num)
  set Z0 : ℝ := |upper.val| + |lower.val| with hS0
  have S00 : 0 ≤ Z0 := by positivity
  have Sv : (M.add_rn upper.abs lower.abs).val = M.rn Z0 := by rw [add_rn_val M fS, val_abs, val_abs]
  have S0 : 0 ≤ (M.add_rn upper.abs lower.abs).val := by rw [Sv]; exact rn_nonneg M S00
  have Shi : (M.add_rn upper.abs lower.abs).val ≤ (1 + u) * Z0 := by
    rw [Sv, hS0, ← val_abs, ← val_abs]
    exact rn_add_le M (isFloat64Unbounded_val fu) (isFloat64Unbounded_val fl)
      (by rw [val_abs, val_abs]; positivity)
  have c2hi : (lit M ((10 : ℝ) ^ k)).val ≤ 10001 := by
    refine c2.2.2.2.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left ten (by positivity : (0 : ℝ) ≤ 1 + u)
    have : (1 + u) * 10 ^ 4 + 1 / 10 ^ 200 ≤ (10001 : ℝ) := by rw [u_eq]; norm_num
    linarith
  have c1hi : (lit M (1 / 10 ^ 6)).val ≤ 1000001 / 10 ^ 12 := by
    refine c1.2.2.2.1.trans ?_
    have : (1 + u) * (1 / 10 ^ 6) + 1 / 10 ^ 200 ≤ (1000001 / 10 ^ 12 : ℝ) := by rw [u_eq]; norm_num
    linarith
  have m1v : (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k))).val
      = M.rn ((lit M (1 / 10 ^ 6)).val * (lit M ((10 : ℝ) ^ k)).val) := mul_rn_val M f1
  have p0 := mul_nonneg c1.2.2.2.2 c2.2.2.2.2
  have m10 : 0 ≤ (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k))).val := by
    rw [m1v]; exact rn_nonneg M p0
  have m1hi : (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k))).val ≤ 101 / 10000 := by
    rw [m1v]
    refine (rn_le M p0).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul c1hi c2hi c2.2.2.2.2 (by positivity))
      (by positivity : (0 : ℝ) ≤ 1 + u)
    have : (1 + u) * (1000001 / 10 ^ 12 * 10001) + 1 / 10 ^ 200 ≤ (101 / 10000 : ℝ) := by rw [u_eq]; norm_num
    linarith
  set m1 := (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k))).val with hm1
  set S := (M.add_rn upper.abs lower.abs).val with hS
  have m2v : (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k))) (M.add_rn upper.abs lower.abs)).val
      = M.rn (m1 * S) := mul_rn_val M f2
  have m20 : 0 ≤ (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k)))
      (M.add_rn upper.abs lower.abs)).val := by rw [m2v]; exact rn_nonneg M (mul_nonneg m10 S0)
  have m2hi : (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k)))
      (M.add_rn upper.abs lower.abs)).val ≤ 102 / 10000 * Z0 + etaMin := by
    rw [m2v]
    refine (rn_le M (mul_nonneg m10 S0)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul m1hi Shi S0 (by positivity))
      (by positivity : (0 : ℝ) ≤ 1 + u)
    have k1 : (1 + u) * (101 / 10000 * (1 + u)) ≤ (102 / 10000 : ℝ) := by rw [u_eq]; norm_num
    have h2 := mul_le_mul_of_nonneg_right k1 S00
    have e : (1 + u) * (101 / 10000 * ((1 + u) * Z0)) = (1 + u) * (101 / 10000 * (1 + u)) * Z0 := by ring
    linarith
  set m2 := (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k)))
    (M.add_rn upper.abs lower.abs)).val with hm2
  have c90 := c9.2.2.2.2
  have wv : (M.add_rn (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k)))
      (M.add_rn upper.abs lower.abs)) (lit M (1 / 10 ^ 90))).val = M.rn (m2 + (lit M (1 / 10 ^ 90)).val) :=
    add_rn_val M f
  have wlo := rn_add_ge M (isFloat64Unbounded_val f2) (isFloat64Unbounded_val f90) (add_nonneg m20 c90)
  have whi := rn_add_le M (isFloat64Unbounded_val f2) (isFloat64Unbounded_val f90) (add_nonneg m20 c90)
  rw [wv]
  refine ⟨u', l', ?_, ?_⟩
  · refine le_trans ?_ wlo
    have c9lo := c9.2.2.1
    have h1 : (1 - u) * ((1 - u) * (1 / 10 ^ 90) - etaMin / 2) ≤
        (1 - u) * (m2 + (lit M (1 / 10 ^ 90)).val) :=
      mul_le_mul_of_nonneg_left (by linarith) v0
    refine le_trans ?_ h1
    have k1 : (1 - 3 * u) * (1 / 10 ^ 90) + 1 / 10 ^ 200 ≤ (1 - u) * ((1 - u) * (1 / 10 ^ 90)) := by
      rw [u_eq]; norm_num
    have d : (1 - u) * (etaMin / 2) ≤ etaMin / 2 := mul_le_of_le_one_left (by positivity) one_sub_u_le_one
    have e : (1 - u) * ((1 - u) * (1 / 10 ^ 90) - etaMin / 2)
        = (1 - u) * ((1 - u) * (1 / 10 ^ 90)) - (1 - u) * (etaMin / 2) := by ring
    linarith
  · refine whi.trans ?_
    have c9hi := c9.2.2.2.1
    have h1 := mul_le_mul_of_nonneg_left (add_le_add m2hi c9hi) (by positivity : (0 : ℝ) ≤ 1 + u)
    refine h1.trans ?_
    have k1 : (1 + u) * (102 / 10000) ≤ (11 / 1000 : ℝ) := by rw [u_eq]; norm_num
    have k2 : (1 + u) * (etaMin + ((1 + u) * (1 / 10 ^ 90) + etaMin / 2)) ≤ 1 / 10 ^ 89 := by
      have u1 : (1 + u : ℝ) ≤ 2 := by rw [u_eq]; norm_num
      have h2 : (1 + u) * (etaMin + ((1 + u) * (1 / 10 ^ 90) + etaMin / 2)) ≤
          2 * (1 / 10 ^ 200 + (2 * (1 / 10 ^ 90) + 1 / 10 ^ 200)) := by
        refine mul_le_mul u1 ?_ (by positivity) zero_le_two
        refine add_le_add eta1 (add_le_add (mul_le_mul_of_nonneg_right u1 (by positivity)) ?_)
        linarith
      exact h2.trans (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right k1 S00
    have e : (1 + u) * (102 / 10000 * Z0 + etaMin + ((1 + u) * (1 / 10 ^ 90) + etaMin / 2))
        = (1 + u) * (102 / 10000) * Z0 + (1 + u) * (etaMin + ((1 + u) * (1 / 10 ^ 90) + etaMin / 2)) := by ring
    linarith

private lemma widening_fin (M : ArithModel) {upper lower : Float64Val} {k : ℕ} (hk : k ≤ 4) (fu : upper.IsFin)
    (fl : lower.IsFin) (A : |upper.val| ≤ (10 ^ 150) ^ 2) (B : |lower.val| ≤ (10 ^ 150) ^ 2) :
    (widening M upper lower k).IsFin := by
  have u1 : (1 + u : ℝ) ≤ 2 := by rw [u_eq]; norm_num
  have eta1 : etaMin ≤ 1 := tiny.trans (by norm_num)
  have c1 := fin_lit M (x := 1 / 10 ^ 6) (by positivity) (by norm_num)
  have ten : (10 : ℝ) ^ k ≤ 10 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
  have c2 := fin_lit M (x := (10 : ℝ) ^ k) (by positivity) (ten.trans (by norm_num))
  have c9 := fin_lit M (x := 1 / 10 ^ 90) (by positivity) (by norm_num)
  have c1hi : (lit M (1 / 10 ^ 6)).val ≤ 1 := by
    refine c1.2.2.2.1.trans ?_
    have h := mul_le_mul_of_nonneg_right u1 (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 6)
    have : (2 : ℝ) * (1 / 10 ^ 6) + 1 / 2 ≤ 1 := by norm_num
    linarith
  have c2hi : (lit M ((10 : ℝ) ^ k)).val ≤ 10 ^ 5 := by
    refine c2.2.2.2.1.trans ?_
    have h := mul_le_mul u1 ten (by positivity) zero_le_two
    have : (2 : ℝ) * 10 ^ 4 + 1 / 2 ≤ 10 ^ 5 := by norm_num
    linarith
  have c9hi : (lit M (1 / 10 ^ 90)).val ≤ 1 := by
    refine c9.2.2.2.1.trans ?_
    have h := mul_le_mul_of_nonneg_right u1 (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 90)
    have : (2 : ℝ) * (1 / 10 ^ 90) + 1 / 2 ≤ 1 := by norm_num
    linarith
  have au : upper.abs.IsFin := isFin_abs_iff.2 fu
  have al : lower.abs.IsFin := isFin_abs_iff.2 fl
  have S := fin_add M au al (by
    rw [val_abs, val_abs, abs_of_nonneg (by positivity)]
    exact (add_le_add A B).trans (by norm_num))
  have S0 : 0 ≤ (M.add_rn upper.abs lower.abs).val := by
    rw [S.2.1, val_abs, val_abs]; exact rn_nonneg M (by positivity)
  have Shi : (M.add_rn upper.abs lower.abs).val ≤ 4 * (10 ^ 150) ^ 2 := by
    rw [S.2.1, val_abs, val_abs]
    refine (rn_le M (by positivity)).trans ?_
    have h := mul_le_mul u1 (add_le_add A B) (by positivity) zero_le_two
    have r : (1 + u) * (|upper.val| + |lower.val|) ≤ 2 * (|upper.val| + |lower.val|) :=
      mul_le_mul_of_nonneg_right u1 (by positivity)
    have e2 := rn_add_le M (isFloat64Unbounded_val au) (isFloat64Unbounded_val al)
      (by rw [val_abs, val_abs]; positivity)
    have h4 : (1 + u) * (|upper.val| + |lower.val|) ≤ (1 + u) * ((10 ^ 150) ^ 2 + (10 ^ 150) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add A B) (by have := u_nonneg; positivity)
    have h5 : (1 + u) * ((10 ^ 150) ^ 2 + (10 ^ 150) ^ 2 : ℝ) + etaMin / 2 ≤ 4 * (10 ^ 150) ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_right u1 (by positivity : (0 : ℝ) ≤ (10 ^ 150) ^ 2 + (10 ^ 150) ^ 2)
      have h7 : (2 : ℝ) * ((10 ^ 150) ^ 2 + (10 ^ 150) ^ 2) + 1 ≤ 5 * (10 ^ 150) ^ 2 := by
        have : (1 : ℝ) ≤ (10 ^ 150) ^ 2 := one_le_pow₀ (by norm_num)
        linarith
      have h8 : (1 + u) * ((10 ^ 150) ^ 2 + (10 ^ 150) ^ 2 : ℝ) + 1 ≤ 4 * (10 ^ 150) ^ 2 := by
        have k : (1 + u) * 2 ≤ (3 : ℝ) := by rw [u_eq]; norm_num
        have k' := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ (10 ^ 150) ^ 2)
        have one : (1 : ℝ) ≤ (10 ^ 150) ^ 2 := one_le_pow₀ (by norm_num)
        have e : (1 + u) * ((10 ^ 150) ^ 2 + (10 ^ 150) ^ 2 : ℝ) = (1 + u) * 2 * (10 ^ 150) ^ 2 := by ring
        rw [e]
        generalize ((10 : ℝ) ^ 150) ^ 2 = P at k' one ⊢
        linarith
      linarith [etaMin_nonneg]
    linarith
  have m1 := fin_mul M c1.1 c2.1 (by
    rw [abs_of_nonneg (mul_nonneg c1.2.2.2.2 c2.2.2.2.2)]
    exact (mul_le_mul c1hi c2hi c2.2.2.2.2 zero_le_one).trans (by norm_num))
  have m10 : 0 ≤ (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k))).val := by
    rw [mul_rn_val M m1.1]; exact rn_nonneg M (mul_nonneg c1.2.2.2.2 c2.2.2.2.2)
  have m1hi : (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k))).val ≤ 10 ^ 5 := by
    rw [mul_rn_val M m1.1]
    refine (rn_le M (mul_nonneg c1.2.2.2.2 c2.2.2.2.2)).trans ?_
    have h := mul_le_mul u1 (mul_le_mul c1hi c2hi c2.2.2.2.2 zero_le_one)
      (mul_nonneg c1.2.2.2.2 c2.2.2.2.2) zero_le_two
    have h' := mul_le_mul u1 (mul_le_mul c1hi (show (lit M ((10 : ℝ) ^ k)).val ≤ 10 ^ 4 * 2 by
        refine c2.2.2.2.1.trans ?_
        have h := mul_le_mul_of_nonneg_left ten (by have := u_nonneg; positivity : (0 : ℝ) ≤ 1 + u)
        have : (1 + u) * 10 ^ 4 + 1 / 2 ≤ (10 ^ 4 * 2 : ℝ) := by rw [u_eq]; norm_num
        linarith) c2.2.2.2.2 zero_le_one) (mul_nonneg c1.2.2.2.2 c2.2.2.2.2) zero_le_two
    have : (2 : ℝ) * (1 * (10 ^ 4 * 2)) + 1 / 2 ≤ 10 ^ 5 := by norm_num
    linarith
  have m2 := fin_mul M m1.1 S.1 (by
    rw [abs_of_nonneg (mul_nonneg m10 S0)]
    exact (mul_le_mul m1hi Shi S0 (by positivity)).trans (by norm_num))
  have m20 : 0 ≤ (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k)))
      (M.add_rn upper.abs lower.abs)).val := by
    rw [mul_rn_val M m2.1]; exact rn_nonneg M (mul_nonneg m10 S0)
  have m2hi : (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 6)) (lit M ((10 : ℝ) ^ k)))
      (M.add_rn upper.abs lower.abs)).val ≤ (10 ^ 153) ^ 2 * (9 / 10) := by
    rw [mul_rn_val M m2.1]
    refine (rn_le M (mul_nonneg m10 S0)).trans ?_
    have h := mul_le_mul u1 (mul_le_mul m1hi Shi S0 (by positivity)) (mul_nonneg m10 S0) zero_le_two
    have : (2 : ℝ) * (10 ^ 5 * (4 * (10 ^ 150) ^ 2)) + 1 / 2 ≤ (10 ^ 153) ^ 2 * (9 / 10) := by norm_num
    linarith
  unfold widening
  refine (fin_add M m2.1 c9.1 ?_).1
  rw [abs_of_nonneg (add_nonneg m20 c9.2.2.2.2)]
  have : ((10 : ℝ) ^ 153) ^ 2 * (9 / 10) + 1 ≤ (10 ^ 153) ^ 2 := by norm_num
  linarith

/-- Lines 154-155: the margin is finite and large enough. `X` is a bound of all the numbers. -/
private lemma margin_spec (M : ArithModel) {upper lower w err : Float64Val} (fu : upper.IsFin) (fl : lower.IsFin)
    (fw : w.IsFin) (fe : err.IsFin) {X : ℝ} (X1 : (10 : ℝ) ^ 100 ≤ X)
    (small : ∀ y : ℝ, |y| ≤ 100 * X → |y| ≤ (10 ^ 153) ^ 2) (A : |upper.val| ≤ X) (B : |lower.val| ≤ X)
    (w91 : 1 / 10 ^ 91 ≤ w.val) (wX : w.val ≤ X) (E0 : 0 ≤ err.val) (E' : err.val ≤ X) :
    (margin M upper lower w err).IsFin ∧ 0 ≤ (margin M upper lower w err).val ∧
      err.val + 1700 * u * (|upper.val| + |lower.val| + w.val) +
          3 * u * (|upper.val| + |lower.val| + w.val + err.val) ≤ (margin M upper lower w err).val - w.val ∧
      (margin M upper lower w err).val ≤ 2 * (|upper.val| + |lower.val| + w.val + err.val) := by
  set T : ℝ := |upper.val| + |lower.val| + w.val with hT
  have u0 := u_nonneg
  have v0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have e0 := etaMin_nonneg
  have eta1 : etaMin ≤ 1 / 10 ^ 200 := tiny
  have w0 : 0 ≤ w.val := le_trans (by positivity) w91
  have Xbig : (1 : ℝ) ≤ X := le_trans (one_le_pow₀ (by norm_num)) X1
  have T0 : 0 ≤ T := by positivity
  have TX : T ≤ 3 * X := by rw [hT]; linarith only [A, B, wX]
  have Tw : w.val ≤ T := by
    rw [hT]; linarith only [abs_nonneg upper.val, abs_nonneg lower.val]
  have T91 : (1 : ℝ) / 10 ^ 91 ≤ T := w91.trans Tw
  have Xs : X ≤ 100 * X := by linarith only [Xbig]
  -- the margin
  have au : upper.abs.IsFin := isFin_abs_iff.2 fu
  have al : lower.abs.IsFin := isFin_abs_iff.2 fl
  set Z0 : ℝ := |upper.val| + |lower.val| with hZ0
  have Z00 : 0 ≤ Z0 := by positivity
  have ZT : Z0 + w.val = T := hT.symm
  have ZX : Z0 ≤ 2 * X := by rw [hZ0]; linarith only [A, B]
  have S := fin_add M au al (small _ (by rw [val_abs, val_abs, abs_of_nonneg Z00]; linarith))
  have Sv : (M.add_rn upper.abs lower.abs).val = M.rn Z0 := by rw [S.2.1, val_abs, val_abs]
  set s := (M.add_rn upper.abs lower.abs).val with hs
  have s0 : 0 ≤ s := by rw [Sv]; exact rn_nonneg M Z00
  have serr : |s - Z0| ≤ u * Z0 := by
    have h := S.2.2
    rwa [val_abs, val_abs, ← hZ0, abs_of_nonneg Z00] at h
  have slo : (1 - u) * Z0 ≤ s := by linarith [(abs_le.1 serr).1]
  have shi : s ≤ (1 + u) * Z0 := by linarith [(abs_le.1 serr).2]
  have u2 : (1 + u : ℝ) ≤ 101 / 100 := by rw [u_eq]; norm_num
  have shiX : s ≤ 3 * X := by
    have := mul_le_mul u2 ZX Z00 (by positivity)
    linarith
  have sum : ∀ a b : Float64Val, a.IsFin → b.IsFin → 0 ≤ a.val → 0 ≤ b.val → a.val + b.val ≤ 100 * X →
      (M.add_rn a b).IsFin ∧ 0 ≤ (M.add_rn a b).val ∧ (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val ∧
      (M.add_rn a b).val ≤ (1 + u) * (a.val + b.val) := by
    intro a b ha hb a0 b0 h
    have r := fin_add M ha hb (small _ (by rwa [abs_of_nonneg (add_nonneg a0 b0)]))
    have e := r.2.2
    rw [abs_of_nonneg (add_nonneg a0 b0)] at e
    have e' := abs_le.1 e
    refine ⟨r.1, ?_, by linarith [e'.1], by linarith [e'.2]⟩
    rw [r.2.1]; exact rn_nonneg M (add_nonneg a0 b0)
  have e1 := sum w err fw fe w0 E0 (by linarith)
  have e2 := sum _ w S.1 fw s0 w0 (by linarith)
  set t1 := (M.add_rn w err).val with ht1
  set t2 := (M.add_rn (M.add_rn upper.abs lower.abs) w).val with ht2
  have t2hi : t2 ≤ 5 * X := by
    have := mul_le_mul u2 (show s + w.val ≤ 4 * X by linarith) (add_nonneg s0 w0) (by positivity)
    have h := e2.2.2.2
    rw [← hs] at h
    linarith
  have e3 := sum _ err e2.1 fe e2.2.1 E0 (by rw [← ht2]; linarith)
  set t3 := (M.add_rn (M.add_rn (M.add_rn upper.abs lower.abs) w) err).val with ht3
  have t2lo : (1 - u) ^ 2 * T ≤ t2 := by
    refine le_trans ?_ e2.2.2.1
    rw [← hs, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ v0
    have h1 : (1 - u) * w.val ≤ w.val := mul_le_of_le_one_left w0 one_sub_u_le_one
    have e : (1 - u) * T = (1 - u) * Z0 + (1 - u) * w.val := by rw [← ZT]; ring
    linarith
  have t3lo : (1 - u) ^ 3 * (T + err.val) ≤ t3 := by
    refine le_trans ?_ e3.2.2.1
    rw [← ht2, pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ v0
    have h1 : (1 - u) ^ 2 * err.val ≤ err.val :=
      mul_le_of_le_one_left E0 (pow_le_one₀ v0 one_sub_u_le_one)
    rw [mul_add]; linarith
  have t3hi : t3 ≤ 2 * (T + err.val) := by
    have h3 := e3.2.2.2
    rw [← ht2] at h3
    have h2 := e2.2.2.2
    rw [← hs] at h2
    have a : s + w.val ≤ (1 + u) * T := by
      have h1 : w.val ≤ (1 + u) * w.val := le_mul_of_one_le_left w0 (by linarith)
      have e : (1 + u) * T = (1 + u) * Z0 + (1 + u) * w.val := by rw [← ZT]; ring
      linarith
    have b : t2 ≤ (1 + u) * ((1 + u) * T) := h2.trans (mul_le_mul_of_nonneg_left a (by positivity))
    have c : t2 + err.val ≤ (1 + u) * ((1 + u) * (T + err.val)) := by
      have h1 : err.val ≤ (1 + u) * ((1 + u) * err.val) := by
        refine le_trans (le_mul_of_one_le_left E0 (by linarith : (1 : ℝ) ≤ 1 + u)) ?_
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left E0 (by linarith)) (by positivity)
      have e : (1 + u) * ((1 + u) * (T + err.val)) = (1 + u) * ((1 + u) * T) + (1 + u) * ((1 + u) * err.val) := by
        ring
      linarith
    have d := h3.trans (mul_le_mul_of_nonneg_left c (by positivity : (0 : ℝ) ≤ 1 + u))
    have k : (1 + u) * ((1 + u) * (1 + u)) ≤ (2 : ℝ) := by rw [u_eq]; norm_num
    have g := mul_le_mul_of_nonneg_right k (add_nonneg T0 E0)
    have e : (1 + u) * ((1 + u) * ((1 + u) * (T + err.val))) = (1 + u) * ((1 + u) * (1 + u)) * (T + err.val) := by
      ring
    linarith
  have t30 : 0 ≤ t3 := e3.2.1
  have τ := fin_lit M (x := 2 / 10 ^ 13) (by positivity) (by norm_num)
  set τv := (lit M (2 / 10 ^ 13)).val with hτ
  have τhi : τv ≤ 1 / 10 ^ 12 := by
    refine τ.2.2.2.1.trans ?_
    have : (1 + u) * (2 / 10 ^ 13) + 1 / 10 ^ 200 ≤ (1 / 10 ^ 12 : ℝ) := by rw [u_eq]; norm_num
    linarith
  have τlo : (1 - 3 * u) * (2 / 10 ^ 13) ≤ τv := by
    refine le_trans ?_ τ.2.2.1
    have : (1 - 3 * u) * (2 / 10 ^ 13) + 1 / 10 ^ 200 ≤ (1 - u) * (2 / 10 ^ 13 : ℝ) := by rw [u_eq]; norm_num
    linarith
  have τ0 : 0 ≤ τv := τ.2.2.2.2
  have prod : τv * t3 ≤ 1 / 10 ^ 12 * (2 * (T + err.val)) := mul_le_mul τhi t3hi t30 (by positivity)
  have m3f := fin_mul M τ.1 e3.1 (small _ (by
    rw [← hτ, ← ht3, abs_of_nonneg (mul_nonneg τ0 t30)]
    refine prod.trans ?_
    have h1 : (1 : ℝ) / 10 ^ 12 * (2 * (T + err.val)) ≤ 1 * (2 * (T + err.val)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith))
  set m3 := (M.mul_rn (lit M (2 / 10 ^ 13)) (M.add_rn (M.add_rn (M.add_rn upper.abs lower.abs) w) err)).val with hm3
  have m3v : m3 = M.rn (τv * t3) := mul_rn_val M m3f.1
  have m30 : 0 ≤ m3 := by rw [m3v]; exact rn_nonneg M (mul_nonneg τ0 t30)
  have m3lo : 1800 * u * (T + err.val) - etaMin ≤ m3 := by
    rw [m3v]
    refine le_trans ?_ (rn_ge M (mul_nonneg τ0 t30))
    have h1 : (1 - 3 * u) * (2 / 10 ^ 13) * ((1 - u) ^ 3 * (T + err.val)) ≤ τv * t3 :=
      mul_le_mul τlo t3lo (mul_nonneg (pow_nonneg v0 3) (add_nonneg T0 E0)) τ0
    have h2 := mul_le_mul_of_nonneg_left h1 v0
    have k : 1800 * u ≤ (1 - u) * ((1 - 3 * u) * (2 / 10 ^ 13) * (1 - u) ^ 3) := by rw [u_eq]; norm_num
    have h3 := mul_le_mul_of_nonneg_right k (add_nonneg T0 E0)
    have e : (1 - u) * ((1 - 3 * u) * (2 / 10 ^ 13) * ((1 - u) ^ 3 * (T + err.val)))
        = (1 - u) * ((1 - 3 * u) * (2 / 10 ^ 13) * (1 - u) ^ 3) * (T + err.val) := by ring
    linarith
  have m3hi : m3 ≤ 1 / 10 ^ 11 * (T + err.val) := by
    rw [m3v]
    refine (rn_le M (mul_nonneg τ0 t30)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left prod (by positivity : (0 : ℝ) ≤ 1 + u)
    have k : (1 + u) * (1 / 10 ^ 12 * 2) + 1 / 10 ^ 100 ≤ (1 / 10 ^ 11 : ℝ) := by rw [u_eq]; norm_num
    have h2 := mul_le_mul_of_nonneg_right k (add_nonneg T0 E0)
    have h3 : etaMin ≤ 1 / 10 ^ 100 * (T + err.val) := by
      have a : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 100 * (1 / 10 ^ 91) := by norm_num
      have b : (1 : ℝ) / 10 ^ 100 * (1 / 10 ^ 91) ≤ 1 / 10 ^ 100 * (T + err.val) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have e : (1 + u) * (1 / 10 ^ 12 * (2 * (T + err.val))) = (1 + u) * (1 / 10 ^ 12 * 2) * (T + err.val) := by ring
    linarith
  have t10 : 0 ≤ t1 := e1.2.1
  have t1X : t1 ≤ 3 * X := by
    have := mul_le_mul u2 (show w.val + err.val ≤ 2 * X by linarith) (add_nonneg w0 E0) (by positivity)
    linarith [e1.2.2.2]
  have m3X : m3 ≤ X := by
    refine m3hi.trans ?_
    have h1 : (1 : ℝ) / 10 ^ 11 * (T + err.val) ≤ 1 / 10 * (T + err.val) :=
      mul_le_mul_of_nonneg_right (by norm_num) (add_nonneg T0 E0)
    linarith
  have mm := sum _ _ e1.1 m3f.1 t10 m30 (by rw [← ht1, ← hm3]; linarith)
  have mf : (margin M upper lower w err).IsFin := mm.1
  set m := (margin M upper lower w err).val with hm
  have m0 : 0 ≤ m := mm.2.1
  have mlo : (1 - u) * (t1 + m3) ≤ m := mm.2.2.1
  have mhi : m ≤ (1 + u) * (t1 + m3) := mm.2.2.2
  have mT : m ≤ 2 * (T + err.val) := by
    have a : t1 ≤ (1 + u) * (T + err.val) :=
      e1.2.2.2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have b : t1 + m3 ≤ (1 + u + 1 / 10 ^ 11) * (T + err.val) := by
      rw [add_mul]; linarith
    have c := mhi.trans (mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 1 + u))
    have k : (1 + u) * (1 + u + 1 / 10 ^ 11) ≤ (2 : ℝ) := by rw [u_eq]; norm_num
    have g := mul_le_mul_of_nonneg_right k (add_nonneg T0 E0)
    rw [← mul_assoc] at c
    linarith
  have mbig : w.val + err.val - 2 * u * (w.val + err.val) + (1 - u) * m3 ≤ m := by
    refine le_trans ?_ mlo
    have a := mul_le_mul_of_nonneg_left e1.2.2.1 v0
    have b : w.val + err.val - 2 * u * (w.val + err.val) ≤ (1 - u) * ((1 - u) * (w.val + err.val)) := by
      have e : (1 - u) * ((1 - u) * (w.val + err.val))
          = w.val + err.val - 2 * u * (w.val + err.val) + u ^ 2 * (w.val + err.val) := by ring
      have := mul_nonneg (sq_nonneg u) (add_nonneg w0 E0)
      linarith
    rw [mul_add]; linarith
  have mX : m ≤ 10 * X := by linarith
  have key : err.val + 1700 * u * T + 3 * u * (T + err.val) ≤ m - w.val := by
    have a : (1 - u) * (1800 * u * (T + err.val) - etaMin) ≤ (1 - u) * m3 := mul_le_mul_of_nonneg_left m3lo v0
    have b : 1797 * u * (T + err.val) - etaMin ≤ (1 - u) * (1800 * u * (T + err.val) - etaMin) := by
      have k : 1797 * u ≤ (1 - u) * (1800 * u) := by rw [u_eq]; norm_num
      have g := mul_le_mul_of_nonneg_right k (add_nonneg T0 E0)
      have d : (1 - u) * etaMin ≤ etaMin := mul_le_of_le_one_left e0 one_sub_u_le_one
      have e : (1 - u) * (1800 * u * (T + err.val) - etaMin)
          = (1 - u) * (1800 * u) * (T + err.val) - (1 - u) * etaMin := by ring
      linarith
    have c : 2 * u * (w.val + err.val) ≤ 2 * u * (T + err.val) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have d : etaMin ≤ 90 * u * T := by
      have h1 : (1 : ℝ) / 10 ^ 200 ≤ 90 * u * (1 / 10 ^ 91) := by rw [u_eq]; norm_num
      have h2 : 90 * u * (1 / 10 ^ 91) ≤ 90 * u * T := mul_le_mul_of_nonneg_left T91 (by positivity)
      exact eta1.trans (h1.trans h2)
    have f : 0 ≤ u * err.val := mul_nonneg u0 E0
    have f2 : 0 ≤ u * T := mul_nonneg u0 T0
    linarith only [mbig, a, b, c, d, f, f2]
  exact ⟨mf, m0, key, mT⟩

private lemma step (M : ArithModel) {upper lower err : Float64Val} {k : ℕ} (hk : k ≤ 4) (fu : upper.IsFin)
    (fl : lower.IsFin) (fe : err.IsFin) (A : |upper.val| ≤ (10 ^ 150) ^ 2) (B : |lower.val| ≤ (10 ^ 150) ^ 2)
    (E0 : 0 ≤ err.val) (E : err.val ≤ 10 ^ 160) :
    let w := widening M upper lower k
    let T := |upper.val| + |lower.val| + w.val
    let U := M.add_rn upper (margin M upper lower w err)
    let L := M.sub_rn lower (margin M upper lower w err)
    U.IsFin ∧ L.IsFin ∧ 1 / 10 ^ 91 ≤ w.val ∧
      |(M.add_rn upper w).val - (upper.val + w.val)| ≤ u * T ∧
      |(M.sub_rn lower w).val - (lower.val - w.val)| ≤ u * T ∧
      err.val + 1700 * u * T ≤ U.val - (upper.val + w.val) ∧
      err.val + 1700 * u * T ≤ (lower.val - w.val) - L.val ∧
      (0 ≤ upper.val → 1 / 10 ^ 90 ≤ U.val) := by
  intro w T U L
  have u0 := u_nonneg
  have v0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have e0 := etaMin_nonneg
  have eta1 : etaMin ≤ 1 / 10 ^ 200 := tiny
  have fw : w.IsFin := widening_fin M hk fu fl A B
  obtain ⟨-, -, wlo, whi⟩ := widening_val M hk fw
  change (1 - 3 * u) * (1 / 10 ^ 90) ≤ w.val at wlo
  change w.val ≤ 11 / 1000 * (|upper.val| + |lower.val|) + 1 / 10 ^ 89 at whi
  have w91 : (1 : ℝ) / 10 ^ 91 ≤ w.val := le_trans (by rw [u_eq]; norm_num) wlo
  have w0 : 0 ≤ w.val := le_trans (by positivity) w91
  set X : ℝ := (10 ^ 150) ^ 2 with hX
  have X1 : (10 : ℝ) ^ 100 ≤ X := by rw [hX, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have X6 : X * 10 ^ 6 = (10 ^ 153) ^ 2 := by rw [hX, ← pow_mul, ← pow_mul, ← pow_add]
  have E' : err.val ≤ X := E.trans (by rw [hX, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have Xbig : (1 : ℝ) ≤ X := le_trans (one_le_pow₀ (by norm_num)) X1
  have wX : w.val ≤ X := by
    refine whi.trans ?_
    have : (1 : ℝ) / 10 ^ 89 ≤ 1 / 2 := by norm_num
    linarith
  have T0 : 0 ≤ T := by positivity
  have TX : T ≤ 3 * X := by simp only [T]; linarith
  have Tw : w.val ≤ T := by
    simp only [T]; linarith [abs_nonneg upper.val, abs_nonneg lower.val]
  have T91 : (1 : ℝ) / 10 ^ 91 ≤ T := w91.trans Tw
  have small : ∀ y : ℝ, |y| ≤ 100 * X → |y| ≤ (10 ^ 153) ^ 2 := fun y h => by
    refine h.trans ?_
    have X0 : 0 ≤ X := le_trans zero_le_one Xbig
    linarith
  have Xs : X ≤ 100 * X := by linarith
  -- the two shifted numbers
  have p1 : |upper.val + w.val| ≤ T := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg w0]; simp only [T]; linarith [abs_nonneg lower.val]
  have p2 : |lower.val - w.val| ≤ T := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg w0]; simp only [T]; linarith [abs_nonneg upper.val]
  have U1 := fin_add M fu fw (small _ (p1.trans (by linarith)))
  have L1 := fin_sub M fl fw (small _ (p2.trans (by linarith)))
  -- the margin
  obtain ⟨mf, m0, key, mT⟩ := margin_spec M fu fl fw fe X1 small A B w91 wX E0 E'
  change err.val + 1700 * u * T + 3 * u * (T + err.val) ≤ (margin M upper lower w err).val - w.val at key
  change (margin M upper lower w err).val ≤ 2 * (T + err.val) at mT
  set m := (margin M upper lower w err).val with hm
  have mX : m ≤ 10 * X := by linarith only [mT, TX, E']
  -- the two results
  have q1 : |upper.val + m| ≤ 3 * (T + err.val) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg m0]
    have : |upper.val| ≤ T := by simp only [T]; linarith [abs_nonneg lower.val]
    linarith
  have q2 : |lower.val - m| ≤ 3 * (T + err.val) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg m0]
    have : |lower.val| ≤ T := by simp only [T]; linarith [abs_nonneg upper.val]
    linarith
  have UU := fin_add M fu mf (small _ (by rw [← hm]; exact q1.trans (by linarith)))
  have LL := fin_sub M fl mf (small _ (by rw [← hm]; exact q2.trans (by linarith)))
  refine ⟨UU.1, LL.1, w91, ?_, ?_, ?_, ?_, fun up => ?_⟩
  · exact U1.2.2.trans (mul_le_mul_of_nonneg_left p1 u0)
  · exact L1.2.trans (mul_le_mul_of_nonneg_left p2 u0)
  · have h := (abs_le.1 (UU.2.2.trans (mul_le_mul_of_nonneg_left (show |upper.val + (margin M upper lower w err).val|
      ≤ 3 * (T + err.val) by rw [← hm]; exact q1) u0))).1
    rw [← hm] at h
    change err.val + 1700 * u * T ≤ (M.add_rn upper (margin M upper lower w err)).val - (upper.val + w.val)
    linarith
  · have h := (abs_le.1 (LL.2.trans (mul_le_mul_of_nonneg_left (show |lower.val - (margin M upper lower w err).val|
      ≤ 3 * (T + err.val) by rw [← hm]; exact q2) u0))).2
    rw [← hm] at h
    change err.val + 1700 * u * T ≤ (lower.val - w.val) - (M.sub_rn lower (margin M upper lower w err)).val
    linarith
  · have le : m ≤ (M.add_rn upper (margin M upper lower w err)).val := by
      rw [UU.2.1, ← hm]
      exact le_rn_of_le M (isFloat64Unbounded_val mf) (by linarith)
    have big : 1 / 10 ^ 90 ≤ m := by
      have a : w.val + 1700 * u * T ≤ m := by
        have : 0 ≤ u * (T + err.val) := mul_nonneg u0 (add_nonneg T0 E0)
        linarith
      have b : 1700 * u * w.val ≤ 1700 * u * T := mul_le_mul_of_nonneg_left Tw (by positivity)
      have c := mul_le_mul_of_nonneg_left wlo (by positivity : (0 : ℝ) ≤ 1 + 1700 * u)
      have d : (1 : ℝ) / 10 ^ 90 ≤ (1 + 1700 * u) * ((1 - 3 * u) * (1 / 10 ^ 90)) := by rw [u_eq]; norm_num
      have e : (1 + 1700 * u) * w.val = w.val + 1700 * u * w.val := by ring
      linarith
    exact big.trans le

/-! #### The bounds of one sample, and the symmetric candidates -/

/-- Lines 147-155 for a symmetric shape: if the lower end is not above the upper one, both candidates are of
moderate size. -/
private lemma sym_moderate {a b w U1 L1 Q : ℝ} (w0 : 0 ≤ w) (whi : w ≤ 11 / 1000 * (|a| + |b|) + 1 / 10 ^ 89)
    (Uerr : |U1 - (a + w)| ≤ u * |a + w|) (Lerr : |L1 - (b - w)| ≤ u * |b - w|)
    (both : L1 - (500 * u * (|U1| + |L1|) + 1 / 10 ^ 150) ≤ U1 + (500 * u * (|U1| + |L1|) + 1 / 10 ^ 150))
    (P : (1 : ℝ) ≤ Q) (au : a ≤ 2 * Q) (bl : -(2 * Q) ≤ b) : |a| ≤ 10 * Q ∧ |b| ≤ 10 * Q := by
  have u0 := u_nonneg
  have Ub : |U1| ≤ (1 + u) * (|a| + w) := by
    have h := abs_sub_abs_le_abs_sub U1 (a + w)
    have t : |a + w| ≤ |a| + w := (abs_add_le _ _).trans (by rw [abs_of_nonneg w0])
    have m := mul_le_mul_of_nonneg_left t u0
    linarith
  have Lb : |L1| ≤ (1 + u) * (|b| + w) := by
    have h := abs_sub_abs_le_abs_sub L1 (b - w)
    have t : |b - w| ≤ |b| + w := (abs_sub _ _).trans (by rw [abs_of_nonneg w0])
    have m := mul_le_mul_of_nonneg_left t u0
    linarith
  have gap : b - a ≤ 23 / 1000 * (|a| + |b|) + 1 := by
    have U2 : U1 ≤ a + w + u * (|a| + w) := by
      have t : |a + w| ≤ |a| + w := (abs_add_le _ _).trans (by rw [abs_of_nonneg w0])
      linarith [(abs_le.1 Uerr).2, mul_le_mul_of_nonneg_left t u0]
    have L2 : b - w - u * (|b| + w) ≤ L1 := by
      have t : |b - w| ≤ |b| + w := (abs_sub _ _).trans (by rw [abs_of_nonneg w0])
      linarith [(abs_le.1 Lerr).1, mul_le_mul_of_nonneg_left t u0]
    set Z := |a| + |b| + 2 * w with hZ
    have Z0 : 0 ≤ Z := by positivity
    have UL : |U1| + |L1| ≤ (1 + u) * Z := by
      have e : (1 + u) * Z = (1 + u) * (|a| + w) + (1 + u) * (|b| + w) := by rw [hZ]; ring
      linarith
    have t1 := mul_le_mul_of_nonneg_left UL (by positivity : (0 : ℝ) ≤ 500 * u)
    have k1 : u + 2 * (500 * u * (1 + u)) ≤ 1 / 10 ^ 12 := by rw [u_eq]; norm_num
    have t2 := mul_le_mul_of_nonneg_right k1 Z0
    have e : u * (|a| + w) + u * (|b| + w) = u * Z := by rw [hZ]; ring
    have e2 : (u + 2 * (500 * u * (1 + u))) * Z = u * Z + 2 * (500 * u * ((1 + u) * Z)) := by ring
    have main : b - a ≤ 2 * w + 1 / 10 ^ 12 * Z + 2 / 10 ^ 150 := by linarith
    have e3 : (1 : ℝ) / 10 ^ 12 * Z = 1 / 10 ^ 12 * (|a| + |b|) + 1 / 10 ^ 12 * (2 * w) := by rw [hZ]; ring
    have small : (2 : ℝ) * (1 / 10 ^ 89) + 1 / 10 ^ 12 * (2 * (1 / 10 ^ 89)) + 2 / 10 ^ 150 ≤ 1 := by norm_num
    have S0 : 0 ≤ |a| + |b| := by positivity
    have k2 : 2 * (11 / 1000) + 1 / 10 ^ 12 + 1 / 10 ^ 12 * (2 * (11 / 1000)) ≤ (23 / 1000 : ℝ) := by norm_num
    have t3 := mul_le_mul_of_nonneg_right k2 S0
    have t4 := mul_le_mul_of_nonneg_left whi (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 12 * 2)
    linarith
  rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases abs_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rw [ha, hb] at gap ⊢ <;> constructor <;> linarith only [gap, au, bl, P, ha', hb']

/-- Vector: the norm of the exact sample is at most `U`. -/
private lemma vec_bound {g g' : ℕ → ℂ} {K E U : ℝ} (h : Real.sqrt (∑ c ∈ Finset.range 3, ‖g' c‖ ^ 2) ≤ K)
    (ge : Real.sqrt (∑ c ∈ Finset.range 3, ‖g' c - g c‖ ^ 2) ≤ E) (total : K + E ≤ U) :
    Real.sqrt (∑ c ∈ Finset.range 3, ‖g c‖ ^ 2) ≤ U := by
  have m := mink (fun c : Fin 3 => ‖g' c.val‖) (fun c : Fin 3 => ‖g' c.val - g c.val‖)
    (fun c : Fin 3 => ‖g c.val‖) (fun _ => norm_nonneg _) (fun c => by
      have t := norm_sub_le (g' c.val) (g' c.val - g c.val)
      rwa [sub_sub_cancel] at t)
  rw [← Finset.sum_range (fun c => ‖g c‖ ^ 2), ← Finset.sum_range (fun c => ‖g' c‖ ^ 2),
    ← Finset.sum_range (fun c => ‖g' c - g c‖ ^ 2)] at m
  linarith only [m, h, ge, total]

/-- Matrix: the norm of the exact sample times `v` is at most `U` times the norm of `v`. -/
private lemma mat_bound {g g' : ℕ → ℂ} {K E U : ℝ} (v : Fin 3 → ℂ)
    (h : Real.sqrt (∑ r : Fin 3, ‖∑ s : Fin 3, g' (3 * r.val + s.val) * v s‖ ^ 2)
      ≤ K * Real.sqrt (∑ s, ‖v s‖ ^ 2))
    (ge : Real.sqrt (∑ c ∈ Finset.range 9, ‖g' c - g c‖ ^ 2) ≤ E) (total : K + E ≤ U) :
    Real.sqrt (∑ r : Fin 3, ‖∑ s : Fin 3, g (3 * r.val + s.val) * v s‖ ^ 2)
      ≤ U * Real.sqrt (∑ s, ‖v s‖ ^ 2) := by
  set Nv : ℝ := Real.sqrt (∑ s, ‖v s‖ ^ 2) with hNv
  have Nv0 : 0 ≤ Nv := Real.sqrt_nonneg _
  set d : Fin 3 → ℝ := fun r => Real.sqrt (∑ s : Fin 3, ‖g' (3 * r.val + s.val) - g (3 * r.val + s.val)‖ ^ 2) with hd
  have row : ∀ r : Fin 3, ‖∑ s : Fin 3, g (3 * r.val + s.val) * v s‖ ≤
      ‖∑ s : Fin 3, g' (3 * r.val + s.val) * v s‖ + d r * Nv := by
    intro r
    have diff : ‖∑ s : Fin 3, (g' (3 * r.val + s.val) - g (3 * r.val + s.val)) * v s‖ ≤ d r * Nv := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul]
      rw [hd, hNv, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have e : ∑ s : Fin 3, g (3 * r.val + s.val) * v s = (∑ s : Fin 3, g' (3 * r.val + s.val) * v s)
        - ∑ s : Fin 3, (g' (3 * r.val + s.val) - g (3 * r.val + s.val)) * v s := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl diff)
  have m := mink (fun r : Fin 3 => ‖∑ s : Fin 3, g' (3 * r.val + s.val) * v s‖) (fun r => d r * Nv)
    (fun r : Fin 3 => ‖∑ s : Fin 3, g (3 * r.val + s.val) * v s‖) (fun _ => norm_nonneg _) row
  have dsum : Real.sqrt (∑ r : Fin 3, (d r * Nv) ^ 2) ≤ E * Nv := by
    have e : ∑ r : Fin 3, (d r * Nv) ^ 2 = (∑ c ∈ Finset.range 9, ‖g' c - g c‖ ^ 2) * Nv ^ 2 := by
      have s : ∀ r : Fin 3, d r ^ 2 = ∑ s : Fin 3, ‖g' (3 * r.val + s.val) - g (3 * r.val + s.val)‖ ^ 2 :=
        fun r => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      simp only [mul_pow, ← Finset.sum_mul, s]
      congr 1
      simp [Fin.sum_univ_three, Finset.sum_range_succ]
      ring
    rw [e, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq Nv0]
    exact mul_le_mul_of_nonneg_right ge Nv0
  have t := mul_le_mul_of_nonneg_right total Nv0
  have e : (K + E) * Nv = K * Nv + E * Nv := by ring
  linarith only [m, h, dsum, t, e]

/-- Symmetric: the quadratic forms of the exact and of the computed matrix (upper half) differ by at most
`3 E / 2`. -/
private lemma quad_diff {g g' : ℕ → ℂ} {E : ℝ} (v : Fin 3 → ℝ) (hv : ∑ r, v r ^ 2 = 1)
    (symmetric : ∀ r s : Fin 3, g (3 * r.val + s.val) = g (3 * s.val + r.val))
    (ge : Real.sqrt (∑ c ∈ Finset.range 9, ‖g' c - g c‖ ^ 2) ≤ E) (E0 : 0 ≤ E) :
    |(∑ r : Fin 3, ∑ s : Fin 3, v r * (g (3 * r.val + s.val)).re * v s)
      - ∑ r : Fin 3, ∑ s : Fin 3, v r * (g' (3 * min r.val s.val + max r.val s.val)).re * v s| ≤ 3 / 2 * E := by
  set q := ∑ r : Fin 3, ∑ s : Fin 3, v r * (g (3 * r.val + s.val)).re * v s with hq
  set q' := ∑ r : Fin 3, ∑ s : Fin 3, v r * (g' (3 * min r.val s.val + max r.val s.val)).re * v s with hq'
  set e : ℕ → ℝ := fun c => ‖g' c - g c‖ with he
  set m : Fin 3 × Fin 3 → ℕ := fun p => 3 * min p.1.val p.2.val + max p.1.val p.2.val with hm
  have sym : ∀ r s : Fin 3, g (3 * r.val + s.val) = g (m (r, s)) := by
    intro r s
    rcases le_total r.val s.val with h | h
    · simp only [hm, min_eq_left h, max_eq_right h]
    · simp only [hm, min_eq_right h, max_eq_left h]
      exact symmetric r s
  have one : q - q' = ∑ p : Fin 3 × Fin 3, v p.1 * ((g (m p)).re - (g' (m p)).re) * v p.2 := by
    rw [Fintype.sum_prod_type]
    simp only [hq, hq']
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sym r s]
    change v r * (g (m (r, s))).re * v s - v r * (g' (m (r, s))).re * v s = _
    ring
  have two : |q - q'| ≤ ∑ p : Fin 3 × Fin 3, (|v p.1| * |v p.2|) * e (m p) := by
    rw [one]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, abs_mul]
    have h : |(g (m p)).re - (g' (m p)).re| ≤ e (m p) := by
      rw [← Complex.sub_re, he]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_sub_rev]
    have := mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg (v p.1)) (abs_nonneg (v p.2)))
    calc |v p.1| * |(g (m p)).re - (g' (m p)).re| * |v p.2|
        = |v p.1| * |v p.2| * |(g (m p)).re - (g' (m p)).re| := by ring
      _ ≤ _ := this
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin 3 × Fin 3 => |v p.1| * |v p.2|)
    (fun p => e (m p))
  have unit : ∑ p : Fin 3 × Fin 3, (|v p.1| * |v p.2|) ^ 2 = 1 := by
    simp only [mul_pow, sq_abs]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, hv, one_mul]
  have twice : ∑ p : Fin 3 × Fin 3, e (m p) ^ 2 ≤ 2 * ∑ c ∈ Finset.range 9, e c ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_three, Finset.sum_range_succ, hm]
    nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 4),
      sq_nonneg (e 5), sq_nonneg (e 6), sq_nonneg (e 7), sq_nonneg (e 8)]
  rw [unit, one_mul] at cs
  have S9 : ∑ c ∈ Finset.range 9, e c ^ 2 ≤ E ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) ge 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  have s0 : 0 ≤ ∑ p : Fin 3 × Fin 3, (|v p.1| * |v p.2|) * e (m p) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
  have s1 : (∑ p : Fin 3 × Fin 3, (|v p.1| * |v p.2|) * e (m p)) ^ 2 ≤ (3 / 2 * E) ^ 2 := by
    have h := cs.trans (twice.trans (mul_le_mul_of_nonneg_left S9 zero_le_two))
    linarith only [h, show (3 / 2 * E) ^ 2 = 9 / 4 * E ^ 2 by ring, sq_nonneg E]
  exact two.trans (le_of_sq_le_sq s1 (by positivity))

/-- Symmetric: the margin covers the eigensolver, the sum `L1`, `U1` and the error of the samples. -/
private lemma sym_final {a b w T U1 L1 Uv Lv q q' err : ℝ} (w0 : 0 ≤ w) (hT : T = |a| + |b| + w) (T0 : 0 ≤ T)
    (U1e : |U1 - (a + w)| ≤ u * T) (L1e : |L1 - (b - w)| ≤ u * T) (e0 : 0 ≤ err)
    (Uge : err + 1700 * u * T ≤ Uv - (a + w)) (Lle : err + 1700 * u * T ≤ (b - w) - Lv)
    (room : 3 / 10 ^ 150 ≤ 600 * u * T)
    (S : L1 - (500 * u * (|U1| + |L1|) + 1 / 10 ^ 150) ≤ q' ∧ q' ≤ U1 + (500 * u * (|U1| + |L1|) + 1 / 10 ^ 150))
    (dq : |q - q'| ≤ 3 / 2 * (err / 2 + 1 / 10 ^ 150)) : Lv ≤ q ∧ q ≤ Uv := by
  have u0 := u_nonneg
  have uT : 0 ≤ u * T := mul_nonneg u0 T0
  have dq' := abs_le.1 dq
  have aU : |U1| ≤ |a| + w + u * T := by
    have h := abs_sub_abs_le_abs_sub U1 (a + w)
    have t : |a + w| ≤ |a| + w := (abs_add_le _ _).trans (by rw [abs_of_nonneg w0])
    linarith
  have aL : |L1| ≤ |b| + w + u * T := by
    have h := abs_sub_abs_le_abs_sub L1 (b - w)
    have t : |b - w| ≤ |b| + w := (abs_sub _ _).trans (by rw [abs_of_nonneg w0])
    linarith
  have UL : |U1| + |L1| ≤ 2 * ((1 + u) * T) := by
    have e : 2 * ((1 + u) * T) = 2 * T + 2 * (u * T) := by ring
    have : |a| + |b| + 2 * w ≤ 2 * T := by
      rw [hT]; linarith only [abs_nonneg a, abs_nonneg b]
    linarith
  have t1 := mul_le_mul_of_nonneg_left UL (by positivity : (0 : ℝ) ≤ 500 * u)
  have k1 : 500 * u * (2 * (1 + u)) ≤ 1001 * u := by rw [u_eq]; norm_num
  have t2 := mul_le_mul_of_nonneg_right k1 T0
  have e1 : 500 * u * (2 * ((1 + u) * T)) = 500 * u * (2 * (1 + u)) * T := by ring
  have h1 := (abs_le.1 U1e).2
  have h2 := (abs_le.1 L1e).1
  have small : (1 : ℝ) / 10 ^ 150 + 3 / 2 * (1 / 10 ^ 150) ≤ 3 / 10 ^ 150 := by norm_num
  have E2 : 3 / 2 * (err / 2 + 1 / 10 ^ 150) = 3 / 4 * err + 3 / 2 * (1 / 10 ^ 150) := by ring
  constructor
  · linarith only [S.1, dq'.1, dq'.2, t1, t2, e1, h1, h2, small, E2, Lle, room, e0, uT]
  · linarith only [S.2, dq'.1, dq'.2, t1, t2, e1, h1, h2, small, E2, Uge, room, e0, uT]

/-! #### The contract -/

private lemma attempts_mem (M : ArithModel) (B : Values) (w1 : Fin B.N1 → ComplexF) (w2 : Fin B.N2 → ComplexF)
    (err upper lower : Float64Val) {r : Float64Val × Float64Val} :
    ∀ ks : List ℕ, r ∈ attempts M B w1 w2 err upper lower ks → ∃ k ∈ ks, ∃ out,
      out ∈ sampled_extremes M (B.second M w1 w2 upper lower k) (fun _ => float64Zero) ∧ out 0 = float64Zero ∧
      r = (M.add_rn upper (margin M upper lower (widening M upper lower k) err),
        M.sub_rn lower (margin M upper lower (widening M upper lower k) err)) := by
  intro ks
  induction ks with
  | nil => intro h; rw [attempts] at h; exact h.elim
  | cons k rest ih =>
    intro h
    rw [attempts, Prog.mem_bind] at h
    obtain ⟨out, ho, h⟩ := h
    split_ifs at h with z
    · exact ⟨k, List.mem_cons_self .., out, ho, z, Prog.mem_pure.1 h⟩
    · obtain ⟨j, hj, rest'⟩ := ih h
      exact ⟨j, List.mem_cons_of_mem _ hj, rest'⟩

open Classical in
private lemma candidate_bounds (M : ArithModel) {p q : Float64Val}
    (less : (if p.lt q then q else p).lt (lit M ((10 ^ 23) ^ 13))) :
    p ≠ .nan ∧ p ≠ .posInf ∧ (p.IsFin → p.val ≤ 2 * (10 ^ 23) ^ 13) ∧ (q.IsFin → q.val ≤ 2 * (10 ^ 23) ^ 13) := by
  have c := fin_lit M (x := (10 ^ 23) ^ 13) (by positivity) (by norm_num)
  have chi : (lit M ((10 ^ 23) ^ 13)).val ≤ 2 * (10 ^ 23) ^ 13 := by
    refine c.2.2.2.1.trans ?_
    have u1 : (1 + u : ℝ) ≤ 3 / 2 := by rw [u_eq]; norm_num
    have h := mul_le_mul_of_nonneg_right u1 (by positivity : (0 : ℝ) ≤ (10 ^ 23) ^ 13)
    have e : etaMin / 2 ≤ (10 ^ 23) ^ 13 / 2 := by
      have a : etaMin ≤ 1 := tiny.trans (by norm_num)
      have b : (1 : ℝ) ≤ (10 ^ 23) ^ 13 := one_le_pow₀ (by norm_num)
      linarith
    linarith
  obtain ⟨v, hv, cv⟩ := exists_finite_of_isFin c.1
  rw [cv] at less chi
  change v ≤ 2 * (10 ^ 23) ^ 13 at chi
  rcases p with ⟨a, ha⟩ | _ | _ | _ <;> rcases q with ⟨b, hb⟩ | _ | _ | _ <;>
    simp only [Float64Val.lt, if_true, if_false] at less <;>
    (try split_ifs at less) <;>
    simp_all [Float64Val.lt, Float64Val.IsFin, Float64Val.val] <;>
    first
      | linarith
      | (constructor <;> linarith)

/-- The run of `sampled_bound` as far as the second pass: the candidates and `error` are of moderate size, the second
pass did not set the status, and the pair is the pair of line 158. -/
private lemma run_spec (M : ArithModel) {table : (N : ℕ) → TableCall (Fin N × Fin 2)}
    (tables : ∀ N, TableEncloses (table N)) {B : Values} {V : ℕ → ℕ → ℕ → ℂ} {lo : ℕ → ℕ → ℕ → ComplexF}
    (balls : ∀ x < B.n_points, ∀ h < B.n_harm, ∀ c < B.shape.nc,
      EnclosesC ⟨(B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).1, (lo x h c).1,
        (B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).2, (lo x h c).2, B.rad x h c⟩ (V x h c))
    (symmetric : B.shape = .symmetric → ∀ x < B.n_points, ∀ a < B.N1, ∀ b < B.N2, ∀ r s : Fin 3,
      B.exact V x a b (3 * r.val + s.val) = B.exact V x a b (3 * s.val + r.val))
    {U L : Float64Val} (ran : (U, L) ∈ sampled_bound M table B) :
    ∃ (w1 : Fin B.N1 → ComplexF) (w2 : Fin B.N2 → ComplexF) (upper lower err : Float64Val) (k : ℕ)
      (out : ℕ → Float64Val),
      k ≤ 4 ∧ Assumed (B.second M w1 w2 upper lower k) (B.field V lo) ∧
      out ∈ sampled_extremes M (B.second M w1 w2 upper lower k) (fun _ => float64Zero) ∧ out 0 = float64Zero ∧
      err ∈ sampled_bound.error M (B.second M w1 w2 upper lower k) (B.field V lo) ∧ err.IsFin ∧ 0 ≤ err.val ∧
      err.val ≤ 10 ^ 160 ∧ upper.IsFin ∧ lower.IsFin ∧ |upper.val| ≤ (10 ^ 150) ^ 2 ∧
      |lower.val| ≤ (10 ^ 150) ^ 2 ∧ (B.shape ≠ .symmetric → 0 ≤ upper.val) ∧
      U = M.add_rn upper (margin M upper lower (widening M upper lower k) err) ∧
      L = M.sub_rn lower (margin M upper lower (widening M upper lower k) err) := by
  classical
  rw [sampled_bound_def] at ran
  simp only [Prog.mem_bind, Prog.mem_require] at ran
  obtain ⟨-, lay, w1, h1, w2, h2, err, herr, -, status, first, -, -, ⟨errf, less⟩, start, hstart, hat⟩ := ran
  obtain ⟨k, hk, out, hrun, zero, res⟩ := attempts_mem M B w1 w2 err start.1 start.2 _ hat
  have k4 : k ≤ 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj res
  clear res hat hk
  have n1 := roots_pos M h1
  have n2 := roots_pos M h2
  set upper := start.1 with hup
  set lower := start.2 with hlo
  have c := candidate_bounds M less
  -- the norms: the candidates are a root and 0
  have norm : B.shape ≠ .symmetric →
      upper.IsFin ∧ lower.IsFin ∧ 0 ≤ upper.val ∧ |upper.val| ≤ (10 ^ 150) ^ 2 ∧ |lower.val| ≤ (10 ^ 150) ^ 2 := by
    intro ns
    have h : start ∈ (pow_half_proved (if first.1.lt float64Zero then float64Zero else first.1) >>= fun r =>
        pure (r, float64Zero)) := by
      unfold candidates at hstart
      revert hstart ns
      cases B.shape <;> intro hstart ns
      · exact hstart
      · exact hstart
      · exact absurd rfl ns
    rw [Prog.mem_bind] at h
    obtain ⟨r, hr, e⟩ := h
    have e' := Prog.mem_pure.1 e
    have m0 : ∃ m0 : Float64Val, m0 = (if first.1.lt float64Zero then float64Zero else first.1) ∧ m0.IsFin ∧
        0 ≤ m0.val ∧ m0.val ≤ 2 * (10 ^ 23) ^ 13 := by
      refine ⟨_, rfl, ?_⟩
      have z : float64Zero.val = 0 := rfl
      have zf : float64Zero.IsFin := trivial
      have big : (0 : ℝ) ≤ 2 * (10 ^ 23) ^ 13 := by positivity
      split_ifs with neg
      · exact ⟨zf, z.ge, z.le.trans big⟩
      · have c1 := c.1
        have c2 := c.2.1
        have c3 := c.2.2.1
        revert neg c1 c2 c3
        rcases first.1 with ⟨a, ha⟩ | _ | _ | _
        · intro neg _ _ c3
          change ¬ a < 0 at neg
          exact ⟨trivial, not_lt.1 neg, c3 trivial⟩
        · intro _ _ c2 _; exact absurd rfl c2
        · intro neg _ _ _; exact absurd (show Float64Val.lt .negInf float64Zero from trivial) neg
        · intro _ c1 _ _; exact absurd rfl c1
    obtain ⟨m, me, mf, m00, mhi⟩ := m0
    rw [← me] at hr
    obtain ⟨rf, rv⟩ := hr.2 mf m00
    have sq : Real.sqrt m.val ≤ 10 ^ 150 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact mhi.trans (by norm_num)
    have rv' := abs_le.1 rv
    have s0 := Real.sqrt_nonneg m.val
    have u2 : (0 : ℝ) ≤ 1 - 2 ^ (-36 : ℤ) := by norm_num
    have r0 : 0 ≤ r.val := le_trans (mul_nonneg u2 s0) (by linarith [rv'.1])
    have rhi : r.val ≤ (10 ^ 150) ^ 2 := by
      have a : r.val ≤ (1 + 2 ^ (-36 : ℤ)) * Real.sqrt m.val := by linarith [rv'.2]
      have b : (1 + 2 ^ (-36 : ℤ) : ℝ) ≤ 2 := by norm_num
      have d := a.trans (mul_le_mul b sq s0 zero_le_two)
      exact d.trans (by norm_num)
    have eu : upper = r := by rw [hup, e']
    have el : lower = float64Zero := by rw [hlo, e']
    rw [eu, el]
    refine ⟨rf, trivial, r0, by rwa [abs_of_nonneg r0], ?_⟩
    change |(0 : ℝ)| ≤ (10 ^ 150) ^ 2
    rw [abs_zero]; positivity
  set A := B.second M w1 w2 upper lower k with hA
  set F := B.field V lo with hF
  have given : Assumed A F := by
    refine assumed M tables lay status h1 h2 balls (fun _ ns => ?_)
    obtain ⟨uf, -, u0', -, -⟩ := norm ns
    by_cases f : (M.add_rn upper (widening M upper lower k)).IsFin
    · rw [add_rn_val M f]
      have wf := (add_rn_isFin_args M f).2
      have w0 := (widening_val M k4 wf).2.2.1
      have : (0 : ℝ) ≤ (1 - 3 * u) * (1 / 10 ^ 90) := by rw [u_eq]; norm_num
      exact rn_nonneg M (add_nonneg u0' (this.trans w0))
    · have z : (M.add_rn upper (widening M upper lower k)).val = 0 := by
        revert f
        cases M.add_rn upper (widening M upper lower k) <;> intro f
        · exact absurd trivial f
        all_goals rfl
      rw [z]
  have errA : err ∈ sampled_bound.error M A F := by
    have e : sampled_bound.error M A F = sampled_bound.error M (B.arguments w1 w2 float64Zero float64Zero 0)
        (B.field (fun _ _ _ => 0) (fun _ _ _ => (float64Zero, float64Zero))) := by
      simp only [sampled_bound.error_def]; rfl
    rw [e]; exact herr
  obtain ⟨points, e0, ehi, -⟩ := err_bounds M given errA errf
  have pass := (sampled_extremes.contract M A F given hrun).2 rfl
  have pass' := pass.2.2 zero
  have u0 := u_nonneg
  -- the candidates are of moderate size in every shape
  have base : upper.IsFin ∧ lower.IsFin ∧ |upper.val| ≤ (10 ^ 150) ^ 2 ∧ |lower.val| ≤ (10 ^ 150) ^ 2 := by
    by_cases ns : B.shape = .symmetric
    swap
    · obtain ⟨a, b, -, d, e⟩ := norm ns
      exact ⟨a, b, d, e⟩
    have st : start = (first.1, first.2.neg) := by
      unfold candidates at hstart
      rw [ns] at hstart
      exact Prog.mem_pure.1 hstart
    have eu : upper = first.1 := by rw [hup, st]
    have el : lower = first.2.neg := by rw [hlo, st]
    obtain ⟨-, U1f, L1f, q⟩ := (pass' 0 points 0 n1 0 n2).2.2 ns
    change (M.add_rn upper (widening M upper lower k)).IsFin at U1f
    change (M.sub_rn lower (widening M upper lower k)).IsFin at L1f
    obtain ⟨uf, wf⟩ := add_rn_isFin_args M U1f
    obtain ⟨lf, -⟩ := sub_rn_isFin_args M L1f
    have e3 : ∑ r : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) r ^ 2 = 1 := by simp [Fin.sum_univ_three]
    have q' := q ![1, 0, 0] e3
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, one_mul, mul_one, zero_mul, mul_zero, add_zero] at q'
    have both := q'.1.trans q'.2
    change (M.sub_rn lower (widening M upper lower k)).val
          - (500 * u * (|(M.add_rn upper (widening M upper lower k)).val|
            + |(M.sub_rn lower (widening M upper lower k)).val|) + 1 / 10 ^ 150)
        ≤ (M.add_rn upper (widening M upper lower k)).val
          + (500 * u * (|(M.add_rn upper (widening M upper lower k)).val|
            + |(M.sub_rn lower (widening M upper lower k)).val|) + 1 / 10 ^ 150) at both
    obtain ⟨-, -, wlo, whi⟩ := widening_val M k4 wf
    have w0 : 0 ≤ (widening M upper lower k).val :=
      le_trans (by rw [u_eq]; norm_num : (0 : ℝ) ≤ (1 - 3 * u) * (1 / 10 ^ 90)) wlo
    have Uerr : |(M.add_rn upper (widening M upper lower k)).val - (upper.val + (widening M upper lower k).val)|
        ≤ u * |upper.val + (widening M upper lower k).val| := by
      rw [add_rn_val M U1f]
      exact rn_add_err M (isFloat64Unbounded_val uf) (isFloat64Unbounded_val wf)
    have Lerr : |(M.sub_rn lower (widening M upper lower k)).val - (lower.val - (widening M upper lower k).val)|
        ≤ u * |lower.val - (widening M upper lower k).val| := by
      have h := rn_add_err M (isFloat64Unbounded_val lf) (isFloat64Unbounded_neg (isFloat64Unbounded_val wf))
      rw [← sub_eq_add_neg] at h
      rw [sub_rn_val M L1f]; exact h
    have au : upper.val ≤ 2 * (10 ^ 23) ^ 13 := by
      rw [eu]; exact c.2.2.1 (eu ▸ uf)
    have bl : -(2 * (10 ^ 23) ^ 13) ≤ lower.val := by
      have f2 : first.2.IsFin := isFin_neg_iff.1 (el ▸ lf)
      rw [el, val_neg]
      exact neg_le_neg (c.2.2.2 f2)
    have X : ((10 : ℝ) ^ 150) ^ 2 = 10 * (10 ^ 23) ^ 13 := by rw [← pow_mul, ← pow_mul, ← pow_succ']
    have P : (1 : ℝ) ≤ (10 ^ 23) ^ 13 := one_le_pow₀ (by norm_num)
    have fin := sym_moderate w0 whi Uerr Lerr both P au bl
    rw [← X] at fin
    exact ⟨uf, lf, fin.1, fin.2⟩
  obtain ⟨uf, lf, au, bl⟩ := base
  exact ⟨w1, w2, upper, lower, err, k, out, k4, given, hrun, zero, errA, errf, e0, ehi, uf, lf, au, bl,
    fun ns => (norm ns).2.2.1, rfl, rfl⟩

/-- **`sampled_bound`** (`suprema.md`, lines 108-159). Assumed: `BallBackend.table` encloses (for the roots), the
balls enclose the exact numbers `V` (`values_at_nodes`, no fault), and for the symmetric shape the exact matrix is
symmetric at each sample (`sup`, line 236). For a returned pair `(U, L)`: both are finite, for a norm `U >= 10^-90`, and
at every sample the exact field is bounded: `|g| <= U` for a vector, `|g v| <= U |v|` for a matrix,
`L <= v g v <= U` for unit vectors `v` and a symmetric matrix. -/
theorem sampled_bound.contract (M : ArithModel) {table : (N : ℕ) → TableCall (Fin N × Fin 2)}
    (tables : ∀ N, TableEncloses (table N)) {B : Values} {V : ℕ → ℕ → ℕ → ℂ} {lo : ℕ → ℕ → ℕ → ComplexF}
    (balls : ∀ x < B.n_points, ∀ h < B.n_harm, ∀ c < B.shape.nc,
      EnclosesC ⟨(B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).1, (lo x h c).1,
        (B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).2, (lo x h c).2, B.rad x h c⟩ (V x h c))
    (symmetric : B.shape = .symmetric → ∀ x < B.n_points, ∀ a < B.N1, ∀ b < B.N2, ∀ r s : Fin 3,
      B.exact V x a b (3 * r.val + s.val) = B.exact V x a b (3 * s.val + r.val))
    {U L : Float64Val} (ran : (U, L) ∈ sampled_bound M table B) :
    U.IsFin ∧ L.IsFin ∧ (B.shape ≠ .symmetric → 1 / 10 ^ 90 ≤ U.val) ∧
    ∀ x < B.n_points, ∀ a < B.N1, ∀ b < B.N2,
      let g := B.exact V x a b
      (B.shape = .vector → Real.sqrt (∑ c ∈ Finset.range 3, ‖g c‖ ^ 2) ≤ U.val) ∧
      (B.shape = .matrix → ∀ v : Fin 3 → ℂ,
        Real.sqrt (∑ r : Fin 3, ‖∑ s : Fin 3, g (3 * r.val + s.val) * v s‖ ^ 2) ≤
          U.val * Real.sqrt (∑ s, ‖v s‖ ^ 2)) ∧
      (B.shape = .symmetric → ∀ v : Fin 3 → ℝ, ∑ r, v r ^ 2 = 1 →
        let q := ∑ r : Fin 3, ∑ s : Fin 3, v r * (g (3 * r.val + s.val)).re * v s
        L.val ≤ q ∧ q ≤ U.val) := by
  obtain ⟨w1, w2, upper, lower, err, k, out, k4, given, hrun, zero, errA, errf, e0, ehi, uf, lf, au, bl, up0, rfl,
    rfl⟩ := run_spec M tables balls symmetric ran
  set A := B.second M w1 w2 upper lower k with hA
  set F := B.field V lo with hF
  have pass' := ((sampled_extremes.contract M A F given hrun).2 rfl).2.2 zero
  have u0 := u_nonneg
  obtain ⟨Uf, Lf, w91, U1e, L1e, Uge, Lle, U90⟩ := step M k4 uf lf errf au bl e0 ehi
  set w := (widening M upper lower k).val with hw
  set T : ℝ := |upper.val| + |lower.val| + w with hT
  set Uv := (M.add_rn upper (margin M upper lower (widening M upper lower k) err)).val with hUv
  set Lv := (M.sub_rn lower (margin M upper lower (widening M upper lower k) err)).val with hLv
  set U1 := (M.add_rn upper (widening M upper lower k)).val with hU1
  set L1 := (M.sub_rn lower (widening M upper lower k)).val with hL1
  have w0 : 0 ≤ w := le_trans (by positivity) w91
  have T0 : 0 ≤ T := by positivity
  have T91 : 1 / 10 ^ 91 ≤ T := w91.trans (by rw [hT]; linarith [abs_nonneg upper.val, abs_nonneg lower.val])
  have uT : 0 ≤ u * T := mul_nonneg u0 T0
  have room : 3 / 10 ^ 150 ≤ 600 * u * T := by
    have h1 : (3 : ℝ) / 10 ^ 150 ≤ 600 * u * (1 / 10 ^ 91) := by rw [u_eq]; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left T91 (by positivity))
  refine ⟨Uf, Lf, fun ns => U90 (up0 ns), fun x hx a ha b hb => ?_⟩
  intro g
  obtain ⟨gf, ge⟩ := field_err M given errA errf hrun hx ha hb
  change ∀ c < B.shape.nc, (sampled_extremes.value M A x a b c).IsFin at gf
  change Real.sqrt (∑ c ∈ Finset.range B.shape.nc,
    ‖(sampled_extremes.value M A x a b c).val - g c‖ ^ 2) ≤ err.val / 2 + 1 / 10 ^ 150 at ge
  have P := pass' x hx a ha b hb
  set g' := fun c => (sampled_extremes.value M A x a b c).val with hg'
  set E : ℝ := err.val / 2 + 1 / 10 ^ 150 with hE
  have E0 : 0 ≤ E := by positivity
  -- the bound of the norms
  have total : B.shape ≠ .symmetric → U1 * (1 + 1000 * u) + 1 / 10 ^ 150 + E ≤ Uv := by
    intro ns
    have up := up0 ns
    have h1 := (abs_le.1 U1e).2
    have aT : upper.val + w ≤ T := by
      rw [hT]; linarith [le_abs_self upper.val, abs_nonneg lower.val]
    have U1T : U1 ≤ (1 + u) * T := by
      have e : (1 + u) * T = T + u * T := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_right U1T (by positivity : (0 : ℝ) ≤ 1000 * u)
    have k1 : (1 + u) * (1000 * u) ≤ 1001 * u := by rw [u_eq]; norm_num
    have h3 := mul_le_mul_of_nonneg_right k1 T0
    have e : (1 + u) * T * (1000 * u) = (1 + u) * (1000 * u) * T := by ring
    have e2 : U1 * (1 + 1000 * u) = U1 + U1 * (1000 * u) := by ring
    have small : (2 : ℝ) / 10 ^ 150 ≤ 3 / 10 ^ 150 := by norm_num
    linarith
  refine ⟨fun shape => ?_, fun shape => ?_, fun shape => ?_⟩
  · have ns : B.shape ≠ .symmetric := by rw [shape]; exact fun h => nomatch h
    have v := P.1 shape
    have h := v.2 (add_rn_isFin_args M Uf |>.1 |> fun _ => by
      have f : (M.add_rn upper (widening M upper lower k)).IsFin :=
        (fin_add M uf (widening_fin M k4 uf lf au bl) (by
          have w300 : w ≤ (10 ^ 150) ^ 2 := by
            have h := (widening_val M k4 (widening_fin M k4 uf lf au bl)).2.2.2
            rw [← hw] at h
            have : (11 : ℝ) / 1000 * ((10 ^ 150) ^ 2 + (10 ^ 150) ^ 2) + 1 / 10 ^ 89 ≤ (10 ^ 150) ^ 2 := by norm_num
            linarith
          refine (abs_add_le _ _).trans ?_
          rw [← hw, abs_of_nonneg w0]
          have : ((10 : ℝ) ^ 150) ^ 2 + (10 ^ 150) ^ 2 ≤ (10 ^ 153) ^ 2 := by norm_num
          linarith)).1
      exact f)
    change Real.sqrt (∑ c ∈ Finset.range 3, ‖g' c‖ ^ 2) ≤ U1 * (1 + 1000 * u) + 1 / 10 ^ 150 at h
    refine vec_bound h ?_ (total ns)
    rw [shape] at ge
    exact ge
  · have ns : B.shape ≠ .symmetric := by rw [shape]; exact fun h => nomatch h
    intro v
    have h := (P.2.1 shape).2.2 v
    change Real.sqrt (∑ r : Fin 3, ‖∑ s : Fin 3, g' (3 * r.val + s.val) * v s‖ ^ 2)
      ≤ (U1 * (1 + 1000 * u) + 1 / 10 ^ 150) * Real.sqrt (∑ s, ‖v s‖ ^ 2) at h
    refine mat_bound v h ?_ (total ns)
    rw [shape] at ge
    exact ge
  · intro v hv q
    have S := (P.2.2 shape).2.2.2 v hv
    set q' := ∑ r : Fin 3, ∑ s : Fin 3, v r * (sampled_extremes.value M A x a b
      (3 * min r.val s.val + max r.val s.val)).1.val * v s with hq'
    change L1 - (500 * u * (|U1| + |L1|) + 1 / 10 ^ 150) ≤ q' ∧ q' ≤ U1 + (500 * u * (|U1| + |L1|) + 1 / 10 ^ 150) at S
    rw [shape] at ge
    change Real.sqrt (∑ c ∈ Finset.range 9, ‖g' c - g c‖ ^ 2) ≤ E at ge
    have re : ∀ c, (g' c).re = (sampled_extremes.value M A x a b c).1.val := fun _ => rfl
    have dq : |q - q'| ≤ 3 / 2 * E := by
      rw [hq']
      simp only [← re]
      exact quad_diff v hv (symmetric shape x hx a ha b hb) ge E0
    exact sym_final w0 hT T0 U1e L1e e0 Uge Lle room S dq

/-! #### All assumptions at once -/

open NSOrbit.Rnd1b in
private lemma zero_ball :
    EnclosesC ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩ 0 := by
  refine ⟨nonNegOrInf_zero, ?_⟩
  have d : Real.sqrt (partErrSq float64Zero float64Zero (0 : ℂ).re
      + partErrSq float64Zero float64Zero (0 : ℂ).im) = 0 := by
    simp [partErrSq, float64Zero]
  have s : ∀ dl, WideSizeCond 0 0 0 dl := fun dl =>
    ⟨isFloat64_zero, isFloat64_zero, isFloat64_zero, le_rfl, Or.inl (by simp)⟩
  change (0 : ℝ) ≤ 0 ∧ Real.sqrt (partErrSq float64Zero float64Zero (0 : ℂ).re
      + partErrSq float64Zero float64Zero (0 : ℂ).im) ≤ 0 ∧ WideSizeCond 0 0 0 _ ∧ WideSizeCond 0 0 0 _
  exact ⟨le_rfl, d.le, s _, s _⟩

/-- A result exists and all assumptions hold: one point, one harmonic `(0, 0)`, one angle in each direction, the
number 0 with radius 0, a vector. -/
theorem sampled_bound.exists_example (M : ArithModel) :
    ∃ (table : (N : ℕ) → TableCall (Fin N × Fin 2)) (B : Values) (V : ℕ → ℕ → ℕ → ℂ)
      (lo : ℕ → ℕ → ℕ → ComplexF) (r : Float64Val × Float64Val),
      (∀ N, TableEncloses (table N)) ∧
      (∀ x < B.n_points, ∀ h < B.n_harm, ∀ c < B.shape.nc,
        EnclosesC ⟨(B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).1, (lo x h c).1,
          (B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).2, (lo x h c).2, B.rad x h c⟩ (V x h c)) ∧
      (B.shape = .symmetric → ∀ x < B.n_points, ∀ a < B.N1, ∀ b < B.N2, ∀ r s : Fin 3,
        B.exact V x a b (3 * r.val + s.val) = B.exact V x a b (3 * s.val + r.val)) ∧
      r ∈ sampled_bound M table B := by
  classical
  have zf : float64Zero.IsFin := trivial
  have of : float64One.IsFin := isFin_float64One
  have zv : float64Zero.val = 0 := rfl
  have ov : float64One.val = 1 := val_float64One
  let table : (N : ℕ) → TableCall (Fin N × Fin 2) := fun N X => Prog.any fun T => ∀ i,
    ((T i).hi.IsFin ∧ (T i).lo.IsFin ∧ (T i).rad.IsFin) ∧
    |X i - ((T i).hi.val + (T i).lo.val)| ≤ (T i).rad.val ∧ |(T i).lo.val| ≤ u * |(T i).hi.val| + etaMin
  let B : Values := ⟨.vector, false, 1, 1, fun _ => (float64Zero, float64Zero), fun _ _ _ => float64Zero,
    fun _ => 0, fun _ => 0, 1, 1⟩
  have tables : ∀ N, TableEncloses (table N) := fun N X T h => h
  have balls : ∀ x < B.n_points, ∀ h < B.n_harm, ∀ c < B.shape.nc,
      EnclosesC ⟨(B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).1, float64Zero,
        (B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).2, float64Zero, B.rad x h c⟩ 0 :=
    fun _ _ _ _ _ _ => zero_ball
  have groups : B.groups = {0} := by
    simp [Values.groups, B]
  have card : B.groups.card = 1 := by rw [groups]; rfl
  have lay : B.Layout := by
    refine ⟨Nat.one_pos, fun _ _ _ _ => le_rfl, le_rfl, by rw [card]; norm_num, fun h => absurd h (by simp [B]), ?_⟩
    change 1 < 2 ^ 20
    norm_num
  -- the roots of one angle
  have roots : (fun _ : Fin 1 => ((float64One, float64Zero) : ComplexF)) ∈ roots_of_unity M 1 (table 1) := by
    rw [roots_of_unity_def]
    simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure]
    let T : Fin 1 × Fin 2 → RealBall := fun i =>
      if i.2 = 0 then ⟨float64One, float64Zero, float64Zero⟩ else ⟨float64Zero, float64Zero, float64Zero⟩
    have rad : ∀ i, (T i).rad = float64Zero := fun i => by
      simp only [T]; split_ifs <;> rfl
    refine ⟨T, ?_, float64Zero, ?_, (), ?_, ?_⟩
    · intro i
      have e0 : ∀ i : Fin 1 × Fin 2, exactRoots 1 i = if i.2 = 0 then 1 else 0 := by
        intro i
        have i1 : i.1.val = 0 := by have := i.1.isLt; omega
        simp [exactRoots, i1]
      have en := etaMin_nonneg
      have un := u_nonneg
      rw [e0 i]
      by_cases h : i.2 = 0
      · simp only [T, h, if_true]
        refine ⟨⟨of, zf, zf⟩, by rw [ov, zv]; norm_num, ?_⟩
        rw [zv, abs_zero]; positivity
      · simp only [T, h, if_false]
        refine ⟨⟨zf, zf, zf⟩, by rw [zv]; norm_num, ?_⟩
        rw [zv, abs_zero]; positivity
    · refine ⟨⟨⟨0, by norm_num⟩, (rad _).symm⟩, Or.inr fun i => ?_⟩
      change (T (finProdFinEquiv.symm i)).rad.le float64Zero
      rw [rad]
      change float64Zero.val ≤ float64Zero.val
      exact le_rfl
    · have l := fin_lit M (x := 2 ^ (-99 : ℤ)) (by positivity)
        ((zpow_le_one_of_nonpos₀ one_le_two (by norm_num)).trans (one_le_pow₀ (by norm_num)))
      obtain ⟨v, hv, e⟩ := exists_finite_of_isFin l.1
      have v0 := l.2.2.2.2
      rw [e] at v0 ⊢
      exact v0
    · funext m
      have m0 : m = 0 := Subsingleton.elim _ _
      subst m0
      simp [T]
  set w : Fin 1 → ComplexF := fun _ => (float64One, float64Zero) with hw
  -- the number `err`
  have m00 : M.mul_rn float64Zero float64Zero = float64Zero := by
    have h := fin_mul M zf zf (by rw [zv]; simp)
    exact eq_of_isFin_val h.1 zf (by rw [mul_rn_val M h.1, zv, mul_zero, rn_of_isFloat64 M isFloat64_zero])
  have a00 : M.add_rn float64Zero float64Zero = float64Zero := by
    rw [add_rn_of_exact M zf zf (by rw [zv, add_zero]; exact isFloat64_zero)]
    exact eq_of_isFin_val trivial zf (by
      change float64Zero.val + float64Zero.val = float64Zero.val
      rw [zv, add_zero])
  have mz : ∀ x : Float64Val, x.IsFin → M.mul_rn x float64Zero = float64Zero := by
    intro x hx
    have h := fin_mul M hx zf (by rw [zv, mul_zero, abs_zero]; positivity)
    exact eq_of_isFin_val h.1 zf (by rw [mul_rn_val M h.1, zv, mul_zero, rn_of_isFloat64 M isFloat64_zero])
  have zm : ∀ x : Float64Val, x.IsFin → M.mul_rn float64Zero x = float64Zero := by
    intro x hx
    have h := fin_mul M zf hx (by rw [zv, zero_mul, abs_zero]; positivity)
    exact eq_of_isFin_val h.1 zf (by rw [mul_rn_val M h.1, zv, zero_mul, rn_of_isFloat64 M isFloat64_zero])
  have az : float64Zero.abs = float64Zero :=
    eq_of_isFin_val (isFin_abs_iff.2 zf) zf (by rw [val_abs, zv, abs_zero])
  set A0 := B.arguments w w float64Zero float64Zero 0 with hA0
  set F0 := B.field (fun _ _ _ => 0) (fun _ _ _ => (float64Zero, float64Zero)) with hF0
  have chainf : (sampled_bound.chain M A0).IsFin := by
    refine (fin_lit M (by positivity) ?_).1
    have e : A0.n_groups = 1 := card
    have e2 : A0.n_harm = 1 := rfl
    rw [e, e2]
    have z : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
    have := mul_le_mul_of_nonneg_left z (by positivity : (0 : ℝ) ≤ ((4 * 1 + 3 * 1 + 16 : ℕ) : ℝ))
    refine this.trans ?_
    norm_num
  have l101 := (fin_lit M (x := 101 / 100) (by norm_num) (by norm_num)).1
  have term0 : ∀ x h c, sampled_bound.term M A0 F0 x h c = float64Zero := by
    intro x h c
    change M.mul_rn (lit M (101 / 100)) (M.add_rn (M.mul_rn (sampled_bound.chain M A0)
      (M.add_rn float64Zero.abs float64Zero.abs)) (M.mul_rn float64Two float64Zero)) = float64Zero
    rw [az, a00, mz _ chainf, mz _ (show float64Two.IsFin from trivial), a00, mz _ l101]
  have c30 := (fin_lit M (x := 1 + 2 ^ (-30 : ℤ)) (by positivity) (by
    have z : (2 : ℝ) ^ (-30 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
    have : (2 : ℝ) ≤ (10 ^ 153) ^ 2 := by norm_num
    linarith)).1
  have z300 := fin_lit M (x := 1 / 10 ^ 300) (by positivity)
    ((inv10 (Nat.zero_le 300)).trans (by norm_num))
  set err := lit M (1 / 10 ^ 300) with herr
  have errf : err.IsFin := z300.1
  have herrm : err ∈ sampled_bound.error M A0 F0 := by
    rw [sampled_bound.error_def]
    simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure]
    refine ⟨fun _ _ => float64Zero, fun x c => ?_, fun _ => float64Zero, fun x => ?_, float64Zero, ?_,
      float64Zero, ?_, ?_⟩
    · refine Or.inl ⟨.leaf float64Zero, ?_, rfl⟩
      have e : (fun h : Fin A0.n_harm => sampled_bound.term M A0 F0 x.val h.val c.val)
          = (fun _ : Fin 1 => float64Zero) := funext fun _ => term0 _ _ _
      rw [e]; exact List.Perm.refl _
    · refine Or.inl ⟨.add (.add (.leaf float64Zero) (.leaf float64Zero)) (.leaf float64Zero), ?_, ?_⟩
      · have e : (fun _ : Fin A0.shape.nc => M.mul_rn float64Zero float64Zero)
            = (fun _ : Fin 3 => float64Zero) := funext fun _ => m00
        rw [e]; exact List.Perm.refl _
      · simp [NSOrbit.OutsideFactsV2.SumTree.evalRN, a00]
    · refine ⟨⟨⟨0, Nat.one_pos⟩, rfl⟩, Or.inr fun _ => ?_⟩
      change float64Zero.val ≤ float64Zero.val
      exact le_rfl
    · refine ⟨fun _ => zf, fun _ _ => ⟨zf, ?_⟩⟩
      rw [zv, Real.sqrt_zero]; simp
    · rw [zm _ (show float64Two.IsFin from trivial), zm _ c30]
      have e : M.add_rn float64Zero err = err := by
        rw [add_rn_of_exact M zf errf (by rw [zv, zero_add]; exact isFloat64_val errf)]
        exact eq_of_isFin_val trivial errf (by
          change float64Zero.val + err.val = err.val
          rw [zv, zero_add])
      exact e.symm
  -- the candidates
  have zz : ¬ float64Zero.lt float64Zero := by
    change ¬ float64Zero.val < float64Zero.val
    exact lt_irrefl _
  have less : float64Zero.lt (lit M ((10 ^ 23) ^ 13)) := by
    have c := fin_lit M (x := (10 ^ 23) ^ 13) (by positivity) (by norm_num)
    have pos : 0 < (lit M ((10 ^ 23) ^ 13)).val := by
      refine lt_of_lt_of_le ?_ c.2.2.1
      have a : etaMin ≤ 1 := tiny.trans (by norm_num)
      have b : (10 : ℝ) ≤ (10 ^ 23) ^ 13 :=
        (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 23 ≠ 0)).trans
          (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num : 13 ≠ 0))
      have d : (1 / 2 : ℝ) ≤ 1 - u := by rw [u_eq]; norm_num
      have e := mul_le_mul d b (by norm_num) one_sub_u_nonneg
      linarith
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin c.1
    rw [e] at pos ⊢
    exact pos
  have half : float64Zero ∈ pow_half_proved float64Zero :=
    ⟨fun _ => zf, fun _ _ => ⟨zf, by rw [zv, Real.sqrt_zero]; simp⟩⟩
  -- the second pass of the first attempt
  set W := widening M float64Zero float64Zero 0 with hWdef
  have bnd : |float64Zero.val| ≤ ((10 : ℝ) ^ 150) ^ 2 := by rw [zv, abs_zero]; positivity
  have Wf : W.IsFin := widening_fin M (by norm_num) zf zf bnd bnd
  have Wlo := (widening_val M (by norm_num : 0 ≤ 4) Wf).2.2.1
  have W91 : (1 : ℝ) / 10 ^ 91 ≤ W.val := le_trans (by rw [u_eq]; norm_num) Wlo
  have Whi : W.val ≤ 1 := by
    have h := (widening_val M (by norm_num : 0 ≤ 4) Wf).2.2.2
    rw [zv, abs_zero, add_zero, mul_zero, zero_add, ← hWdef] at h
    exact h.trans (by norm_num)
  have W0 : 0 ≤ W.val := le_trans (by positivity) W91
  have U1 := fin_add M zf Wf (by
    rw [zv, zero_add, abs_of_nonneg W0]; exact Whi.trans (one_le_pow₀ (by norm_num)))
  have U1v : (M.add_rn float64Zero W).val = W.val := by
    rw [U1.2.1, zv, zero_add, rn_of_isFloat64 M (isFloat64_val Wf)]
  set A := B.second M w w float64Zero float64Zero 0 with hA
  set F := B.field (fun _ _ _ => 0) (fun _ _ _ => (float64Zero, float64Zero)) with hF
  have status : ¬ (B.shape = .symmetric ∧ B.complex = true) := fun h => absurd h.2 (by simp [B])
  have given : Assumed A F := assumed M tables lay status roots roots balls (fun _ _ => by
    change 0 ≤ (M.add_rn float64Zero W).val
    rw [U1v]; exact W0)
  have errA : err ∈ sampled_bound.error M A F := by
    have e : sampled_bound.error M A F = sampled_bound.error M A0 F0 := by
      simp only [sampled_bound.error_def]; rfl
    rw [e]; exact herrm
  obtain ⟨out, hrun⟩ := sampled_extremes.exists_result M A (fun _ => float64Zero)
  have ct := sampled_extremes.contract M A F given hrun
  have moderate := sampled_bound.moderate_of_finite_error M given errA errf
  have all : sampled_extremes.allPass M A := by
    intro x hx a ha b hb
    have small : ∀ c < 3, (sampled_extremes.value M A x a b c).IsFin ∧
        |(sampled_extremes.value M A x a b c).1.val| ≤ 1 / 10 ^ 300 ∧
        |(sampled_extremes.value M A x a b c).2.val| ≤ 1 / 10 ^ 300 := by
      intro c hc
      have k := ct.1 x hx c hc (moderate x hx c hc) a ha b hb
      have ex : exactSum A F x a b c = 0 := by
        change (if false = true then _ else _) = (0 : ℂ)
        simp [F, Values.field]
      have bz : ∑ h ∈ Finset.range A.n_harm,
          ((4 * A.n_harm + 3 * A.n_groups + 16) * u * highSize A x h c + 2 * (F.rad x h c).val) = 0 := by
        refine Finset.sum_eq_zero fun h _ => ?_
        have hs : highSize A x h c = 0 := by
          change |float64Zero.val| + |float64Zero.val| = 0
          simp [zv]
        have rz : (F.rad x h c).val = 0 := rfl
        rw [hs, rz]; ring
      rw [ex, sub_zero, bz, mul_zero, zero_add] at k
      refine ⟨k.1, ?_, ?_⟩
      · exact (Complex.abs_re_le_norm (sampled_extremes.value M A x a b c).val).trans k.2
      · exact (Complex.abs_im_le_norm (sampled_extremes.value M A x a b c).val).trans k.2
    change (sampled_extremes.squareSum M (sampled_extremes.value M A x a b)).lt
      (M.mul_rn (M.add_rn float64Zero W) (M.add_rn float64Zero W))
    have le2 : ∀ y : ℝ, |y| ≤ 1 / 10 ^ 200 → |M.rn y| ≤ 4 / 10 ^ 200 := by
      intro y hy
      have h := abs_rn_sub_le M y
      have t := abs_sub_abs_le_abs_sub (M.rn y) y
      have u1 : u * |y| ≤ 1 / 2 * |y| :=
        mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num) (abs_nonneg _)
      have e : etaMin / 2 ≤ 1 / 10 ^ 200 := by
        have a : etaMin ≤ 1 / 10 ^ 200 := tiny
        linarith [etaMin_nonneg]
      have d : (3 : ℝ) / 2 * (1 / 10 ^ 200) + 1 / 10 ^ 200 ≤ 4 / 10 ^ 200 := by norm_num
      linarith
    have op : ∀ (a b : Float64Val), a.IsFin → b.IsFin → |a.val| ≤ 1 / 10 ^ 150 → |b.val| ≤ 1 / 10 ^ 150 →
        (M.mul_rn a b).IsFin ∧ |(M.mul_rn a b).val| ≤ 4 / 10 ^ 200 := by
      intro a b fa fb ha hb
      have p : |a.val * b.val| ≤ 1 / 10 ^ 200 := by
        rw [abs_mul]
        exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans (by norm_num)
      have f := (fin_mul M fa fb (p.trans ((by norm_num : (1 : ℝ) / 10 ^ 200 ≤ 1).trans (one_le_pow₀ (by norm_num))))).1
      exact ⟨f, by rw [mul_rn_val M f]; exact le2 _ p⟩
    have pl : ∀ (a b : Float64Val) (e : ℝ), a.IsFin → b.IsFin → 0 ≤ e → e ≤ 1 → |a.val| ≤ e → |b.val| ≤ e →
        (M.add_rn a b).IsFin ∧ |(M.add_rn a b).val| ≤ 3 * e := by
      intro a b e fa fb e0 e1 ha hb
      have s : |a.val + b.val| ≤ 2 * e := (abs_add_le _ _).trans (by linarith)
      have r := fin_add M fa fb (s.trans ((by linarith : 2 * e ≤ 10).trans
        ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 153 ≠ 0)).trans
          (le_self_pow₀ (one_le_pow₀ (by norm_num)) two_ne_zero))))
      refine ⟨r.1, ?_⟩
      have t := abs_sub_abs_le_abs_sub (M.add_rn a b).val (a.val + b.val)
      have u1 : u * |a.val + b.val| ≤ 1 / 2 * |a.val + b.val| :=
        mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num) (abs_nonneg _)
      linarith [r.2.2]
    have part : ∀ c < 3, (M.add_rn (M.mul_rn (sampled_extremes.value M A x a b c).1
          (sampled_extremes.value M A x a b c).1) (M.mul_rn (sampled_extremes.value M A x a b c).2
          (sampled_extremes.value M A x a b c).2)).IsFin ∧
        |(M.add_rn (M.mul_rn (sampled_extremes.value M A x a b c).1 (sampled_extremes.value M A x a b c).1)
          (M.mul_rn (sampled_extremes.value M A x a b c).2 (sampled_extremes.value M A x a b c).2)).val|
          ≤ 3 * (4 / 10 ^ 200) := by
      intro c hc
      obtain ⟨f, h1, h2⟩ := small c hc
      have s : (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 150 := inv10 (by norm_num)
      have m1 := op _ _ f.1 f.1 (h1.trans s) (h1.trans s)
      have m2 := op _ _ f.2 f.2 (h2.trans s) (h2.trans s)
      exact pl _ _ _ m1.1 m2.1 (by positivity) (by norm_num) m1.2 m2.2
    have s0 : float64Zero.IsFin ∧ |float64Zero.val| ≤ 3 * (4 / 10 ^ 200) := ⟨zf, by rw [zv, abs_zero]; positivity⟩
    have a0 := pl _ _ _ s0.1 (part 0 (by norm_num)).1 (by positivity) (by norm_num) s0.2 (part 0 (by norm_num)).2
    have a1 := pl _ _ _ a0.1 (part 1 (by norm_num)).1 (by positivity) (by norm_num) a0.2
      ((part 1 (by norm_num)).2.trans (by norm_num))
    have a2 := pl _ _ _ a1.1 (part 2 (by norm_num)).1 (by positivity) (by norm_num) a1.2
      ((part 2 (by norm_num)).2.trans (by norm_num))
    have sq : (sampled_extremes.squareSum M (sampled_extremes.value M A x a b)).IsFin ∧
        (sampled_extremes.squareSum M (sampled_extremes.value M A x a b)).val ≤ 1 / 10 ^ 190 := by
      simp only [sampled_extremes.squareSum, List.foldl_cons, List.foldl_nil]
      exact ⟨a2.1, (le_abs_self _).trans (a2.2.trans (by norm_num))⟩
    have uu : (M.mul_rn (M.add_rn float64Zero W) (M.add_rn float64Zero W)).IsFin ∧
        1 / 10 ^ 183 ≤ (M.mul_rn (M.add_rn float64Zero W) (M.add_rn float64Zero W)).val := by
      have p : |(M.add_rn float64Zero W).val * (M.add_rn float64Zero W).val| ≤ (10 ^ 153) ^ 2 := by
        rw [U1v, abs_of_nonneg (mul_nonneg W0 W0)]
        exact (mul_le_mul Whi Whi W0 zero_le_one).trans (by rw [one_mul]; exact one_le_pow₀ (by norm_num))
      have f := fin_mul M U1.1 U1.1 p
      refine ⟨f.1, ?_⟩
      rw [mul_rn_val M f.1, U1v]
      refine le_trans ?_ (rn_ge M (mul_nonneg W0 W0))
      have q : (1 : ℝ) / 10 ^ 182 ≤ W.val * W.val := by
        refine le_trans (by norm_num) (mul_le_mul W91 W91 (by positivity) W0)
      have d : (1 / 2 : ℝ) ≤ 1 - u := by rw [u_eq]; norm_num
      have h := mul_le_mul d q (by positivity) one_sub_u_nonneg
      have e : etaMin / 2 ≤ 1 / 10 ^ 200 := by
        have a : etaMin ≤ 1 / 10 ^ 200 := tiny
        linarith [etaMin_nonneg]
      have k : (1 : ℝ) / 10 ^ 183 + 1 / 10 ^ 200 ≤ 1 / 2 * (1 / 10 ^ 182) := by norm_num
      linarith
    obtain ⟨p, hp, pe⟩ := exists_finite_of_isFin sq.1
    obtain ⟨q, hq, qe⟩ := exists_finite_of_isFin uu.1
    have h1 := sq.2
    have h2 := uu.2
    rw [pe] at h1
    rw [qe] at h2
    rw [pe, qe]
    change p < q
    change p ≤ _ at h1
    change _ ≤ q at h2
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by norm_num) h2)
  have stays : out = fun _ => float64Zero := (ct.2 rfl).1 all
  rw [stays] at hrun
  refine ⟨table, B, fun _ _ _ => 0, fun _ _ _ => (float64Zero, float64Zero),
    (M.add_rn float64Zero (margin M float64Zero float64Zero W err),
      M.sub_rn float64Zero (margin M float64Zero float64Zero W err)),
    tables, balls, (fun h => absurd h (by simp [B])), ?_⟩
  rw [sampled_bound_def]
  simp only [Prog.mem_bind, Prog.mem_require]
  refine ⟨(), lay, w, roots, w, roots, err, herrm, (), status, (float64Zero, float64Zero), trivial, (),
    ⟨errf, ?_⟩, (float64Zero, float64Zero), ?_, ?_⟩
  · change (if float64Zero.lt float64Zero then float64Zero else float64Zero).lt (lit M ((10 ^ 23) ^ 13))
    rw [ite_self]; exact less
  · change (float64Zero, float64Zero) ∈ (pow_half_proved
      (if float64Zero.lt float64Zero then float64Zero else float64Zero) >>= fun r => pure (r, float64Zero))
    rw [ite_self, Prog.mem_bind]
    exact ⟨float64Zero, half, Prog.mem_pure.2 rfl⟩
  · change _ ∈ attempts M B w w err float64Zero float64Zero [0, 1, 2, 3, 4]
    rw [attempts, Prog.mem_bind]
    refine ⟨fun _ => float64Zero, hrun, ?_⟩
    rw [if_pos rfl]
    exact Prog.mem_pure.2 rfl

/-! ## `values_at_nodes`, `sup`, `sup_complex`

The product of balls (`ar.mm`, real left factor, complex right one) is the field `mm` of `NodeCalls`: a set of results
with conclusions 1 and 3 of `BallBackend.mm` in `arith/backends.md`. It is taken twice, in `values_at_nodes`. What is
stated below about `values_at_nodes`, `sup` and `sup_complex` is stated for every `NodeCalls`. Two of them matter:
`NodeCalls.backend M S fits dispatch smw`, the definition `BallBackend.mm` of `arith/backends.lean` with one backend
object `S`, where `fits : BackendFits S` says that the tables of moduli of the object fit (supplier: the maker of `ar`
and `ModuliPlan.__init__` / `device_struct`; that the program's struct is the Lean one is by reading); and
`NodeCalls.anyResult`, every result with these properties. -/

/-- The call `ar.mm` with a real left factor and a complex right one: a set of results, with what the page concludes. -/
class NodeCalls where
  mm : {m n p : ℕ} → BallMat .real m n → BallMat .complex n p → Prog (BallMat .complex m p × Bool)
  mm_ok : ∀ {m n p : ℕ} (A : BallMat .real m n) (B : BallMat .complex n p) (out : BallMat .complex m p × Bool),
    out ∈ mm A B → out.2 = false →
    ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (X * Y) ∧
      ((∀ i j, (out.1 i j).rad.IsFin) →
        (0 < p → ∀ i s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
        (0 < m → p ≤ 2000000 → ∀ s j, (B s j).hi.IsFin ∧ (B s j).rad.IsFin))

/-- Every result that the page allows. -/
@[reducible] def NodeCalls.anyResult : NodeCalls where
  mm {m _ p} A B := Prog.any fun out => out.2 = false →
    ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (X * Y) ∧
      ((∀ i j, (out.1 i j).rad.IsFin) →
        (0 < p → ∀ i s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
        (0 < m → p ≤ 2000000 → ∀ s j, (B s j).hi.IsFin ∧ (B s j).rad.IsFin))
  mm_ok _ _ _ h := h

/-- The call as the program makes it. -/
@[reducible] noncomputable def NodeCalls.backend (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) : NodeCalls where
  mm A B := arith.backends.BallBackend.mm M S dispatch smw (k₁ := .real) (k₂ := .complex) A B
  mm_ok := fun {m _ p} A B out h no_report X Y hX hY => by
    obtain ⟨e, radii, -⟩ := arith.backends.BallBackend.mm.contract M S fits dispatch smw (k₁ := .real)
      (k₂ := .complex) A B h no_report X Y hX hY
    exact ⟨e, fun fin => ⟨fun hp i s => (radii i ⟨0, hp⟩ (fin i ⟨0, hp⟩)).1 s,
      fun hm small s j => (radii ⟨0, hm⟩ j (fin ⟨0, hm⟩ j)).2 (Or.inr small) s⟩⟩

/-- Each call has a run with the mark off. Proved for `anyResult` only. -/
class NodeCalls.Total [NodeCalls] : Prop where
  mm : ∀ {m n p : ℕ} (A : BallMat .real m n) (B : BallMat .complex n p), ∃ P, (P, false) ∈ NodeCalls.mm A B

theorem NodeCalls.anyResult_total : @NodeCalls.Total NodeCalls.anyResult := by
  letI := NodeCalls.anyResult
  exact ⟨fun _ _ => ⟨fun _ _ => .unknown .complex, fun _ _ _ _ _ =>
    ⟨fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h),
    fun h => ⟨fun hp i _ => absurd (h i ⟨0, hp⟩) (BallOf.not_isFin_unknown .complex),
      fun hm _ _ j => absurd (h ⟨0, hm⟩ j) (BallOf.not_isFin_unknown .complex)⟩⟩⟩⟩

variable [NodeCalls]

/-! ### The product with a real left factor -/

/-- The product of `values_at_nodes`. -/
def values_at_nodes.mm {m n p : ℕ} (A : BallMat .real m n) (B : BallMat .complex n p) :
    Prog (BallMat .complex m p × Bool) := NodeCalls.mm A B

theorem values_at_nodes.mm.exists_result [NodeCalls.Total] {m n p : ℕ} (A : BallMat .real m n)
    (B : BallMat .complex n p) : ∃ P, (P, false) ∈ values_at_nodes.mm A B := NodeCalls.Total.mm A B

/-! ### `values_at_nodes`, lines 216-227 -/

/-- The array of values: the entry `(jN+i, h, c)` is `val i j h c`. `fault` says that a product set the fault word. -/
structure NodeValues (N nh nc : ℕ) where
  val : Fin N → Fin N → Fin nh → Fin nc → BallOf .complex
  fault : Bool

/-- `CellSuprema.values_at_nodes`: a product in `r` (the first `D` columns of the table), then one in `z`. The views
only change the order of the entries. -/
noncomputable def CellSuprema.values_at_nodes {N D0 nz D nh nc : ℕ} (legendre_r : BallMat .real N D0)
    (legendre_z : BallMat .real N nz) (hD : D ≤ D0) (X : Fin nh → Fin nc → Fin D → Fin nz → ComplexF) :
    Prog (NodeValues N nh nc) := do
  let r1 ← values_at_nodes.mm (fun i a => legendre_r i (Fin.castLE hD a))
    (fun a (col : Fin (nh * nc * nz)) =>
      BallOf.point (k := .complex) (X (finProdFinEquiv.symm (finProdFinEquiv.symm col).1).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm col).1).2 a (finProdFinEquiv.symm col).2))
  let r2 ← values_at_nodes.mm legendre_z
    (fun b (col : Fin (N * (nh * nc))) =>
      r1.1 (finProdFinEquiv.symm col).1 (finProdFinEquiv ((finProdFinEquiv.symm col).2, b)))
  pure ⟨fun i j h c => r2.1 j (finProdFinEquiv (i, finProdFinEquiv (h, c))), r1.2 || r2.2⟩

/-- `values_at_nodes`, the page's conclusion: the ball at `(i, j, h, c)` encloses the value of the polynomial of the
label `h`, component `c`, at the node. `p i a`, `q j b` are the exact entries of the tables. The second part is what a
finite radius of all balls says (from conclusion 3 of `mm`): all coefficients are finite. The page assumes finite
coefficients; for another one `val` is 0 and the first part says little. -/
def CellSuprema.values_at_nodes.Contract : Prop :=
  ∀ (N D0 nz D nh nc : ℕ) (Lr : BallMat .real N D0) (Lz : BallMat .real N nz) (hD : D ≤ D0)
    (X : Fin nh → Fin nc → Fin D → Fin nz → ComplexF) (p : Fin N → Fin D → ℝ) (q : Fin N → Fin nz → ℝ),
    (∀ i a, (Lr i (Fin.castLE hD a)).Encloses (p i a : ℂ)) → (∀ j b, (Lz j b).Encloses (q j b : ℂ)) →
    ∀ out ∈ CellSuprema.values_at_nodes Lr Lz hD X, out.fault = false →
      (∀ i j h c, (out.val i j h c).Encloses (∑ a, ∑ b, ComplexF.val (X h c a b) * (p i a : ℂ) * (q j b : ℂ))) ∧
      (0 < N → nh * nc * nz ≤ 2000000 → N * (nh * nc) ≤ 2000000 → (∀ i j h c, (out.val i j h c).rad.IsFin) →
        ∀ h c a b, (X h c a b).1.IsFin ∧ (X h c a b).2.IsFin)

theorem CellSuprema.values_at_nodes.contract : CellSuprema.values_at_nodes.Contract := by
  intro N D0 nz D nh nc Lr Lz hD X p q hp hq out ran clean
  unfold CellSuprema.values_at_nodes at ran
  simp only [Prog.mem_bind, Prog.mem_pure] at ran
  obtain ⟨r1, h1, r2, h2, rfl⟩ := ran
  obtain ⟨c1, c2⟩ := Bool.or_eq_false_iff.1 clean
  have e1 := NodeCalls.mm_ok _ _ _ h1 c1 (Matrix.of fun i a => (p i a : ℂ))
    (Matrix.of fun a (col : Fin (nh * nc * nz)) =>
      ComplexF.val (X (finProdFinEquiv.symm (finProdFinEquiv.symm col).1).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm col).1).2 a (finProdFinEquiv.symm col).2))
    hp (fun a col => BallOf.point_encloses (k := .complex) _)
  have e2 := NodeCalls.mm_ok _ _ _ h2 c2 (Matrix.of fun j b => (q j b : ℂ))
    (Matrix.of fun b (col : Fin (N * (nh * nc))) =>
      ∑ a, (p (finProdFinEquiv.symm col).1 a : ℂ) * ComplexF.val (X
        (finProdFinEquiv.symm (finProdFinEquiv.symm col).2).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm col).2).2 a b))
    hq (fun b col => by
      have h := e1.1 (finProdFinEquiv.symm col).1 (finProdFinEquiv ((finProdFinEquiv.symm col).2, b))
      simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply] at h ⊢
      exact h)
  refine ⟨fun i j h c => ?_, fun N0 s1 s2 rads h c a b => ?_⟩
  · have h' := e2.1 j (finProdFinEquiv (i, finProdFinEquiv (h, c)))
    simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply] at h'
    have e : (∑ a, ∑ b, ComplexF.val (X h c a b) * (p i a : ℂ) * (q j b : ℂ)) =
        ∑ b, (q j b : ℂ) * ∑ a, (p i a : ℂ) * ComplexF.val (X h c a b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e]
    exact h'
  · have all2 : ∀ j (col : Fin (N * (nh * nc))), (r2.1 j col).rad.IsFin := by
      intro j col
      have h := rads (finProdFinEquiv.symm col).1 j
        (finProdFinEquiv.symm (finProdFinEquiv.symm col).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm col).2).2
      simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using h
    have f2 := (e2.2 all2).2 N0 s2
    have all1 : ∀ i (col : Fin (nh * nc * nz)), (r1.1 i col).rad.IsFin := by
      intro i col
      have h := (f2 (finProdFinEquiv.symm col).2 (finProdFinEquiv (i, (finProdFinEquiv.symm col).1))).2
      simpa only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply] using h
    have f1 := ((e1.2 all1).2 N0 s1 a (finProdFinEquiv (finProdFinEquiv (h, c), b))).1
    simp only [Equiv.symm_apply_apply] at f1
    exact f1

/-! ### Samples: two statements of N10 -/

/-- Equal angles cover the circle. -/
private lemma sup_equal_samples : NSOrbit.EqualSamples := by
  intro M φ hM θ
  have hM_int : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let t : ℝ := (θ - φ) * (M : ℝ) / (2 * Real.pi)
  let n : ℤ := round t
  let r : ℤ := n % (M : ℤ)
  let k : ℤ := n / (M : ℤ)
  let p : ℕ := r.toNat
  have hr_nn : 0 ≤ r := Int.emod_nonneg n hM_int.ne'
  have hr_lt : r < (M : ℤ) := Int.emod_lt_of_pos n hM_int
  have hp_lt : p < M := (Int.toNat_lt hr_nn).mpr hr_lt
  have hp_cast : (p : ℝ) = (r : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hr_nn
  have hn_split : (n : ℝ) = (r : ℝ) + (M : ℝ) * (k : ℝ) := by
    have h : r + (M : ℤ) * k = n := Int.emod_add_mul_ediv n (M : ℤ)
    exact_mod_cast h.symm
  refine ⟨φ + 2 * Real.pi * (p : ℝ) / (M : ℝ), ⟨p, hp_lt, rfl⟩, k, ?_⟩
  have hdiff : θ - (φ + 2 * Real.pi * (p : ℝ) / (M : ℝ)) - 2 * Real.pi * (k : ℝ) =
      (2 * Real.pi / (M : ℝ)) * (t - (n : ℝ)) := by
    rw [hn_split, hp_cast]
    dsimp [t]
    field_simp [hM_ne, h2pi_ne]
    ring
  have hround : |t - (n : ℝ)| ≤ 1 / 2 := abs_sub_round t
  have hcoef_nn : (0 : ℝ) ≤ 2 * Real.pi / (M : ℝ) := by positivity
  calc
    |θ - (φ + 2 * Real.pi * (p : ℝ) / (M : ℝ)) - 2 * Real.pi * (k : ℝ)|
        = |(2 * Real.pi / (M : ℝ)) * (t - (n : ℝ))| := by rw [hdiff]
    _ = (2 * Real.pi / (M : ℝ)) * |t - (n : ℝ)| := by
          rw [abs_mul, abs_of_nonneg hcoef_nn]
    _ ≤ (2 * Real.pi / (M : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hround hcoef_nn
    _ = Real.pi / (M : ℝ) := by ring

/-- N10 for equal angles. -/
private theorem sup_sup03 : NSOrbit.SUP_03 := by
  intro n N c T B hN hT h2n hB a
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ : 0 ≤ Real.pi / (N : ℝ) := by positivity
  have hangle_lt : (n : ℝ) * (Real.pi / (N : ℝ)) < Real.pi / 2 := by
    have h2n_r : (2 : ℝ) * (n : ℝ) < (N : ℝ) := by exact_mod_cast h2n
    rw [mul_div_assoc', div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hcov : NSOrbit.Covers {x | ∃ s < N, x = 2 * Real.pi * (s : ℝ) / (N : ℝ)} (Real.pi / (N : ℝ)) := by
    simpa [zero_add] using sup_equal_samples N 0 hN
  have hbound : ∀ x ∈ {x | ∃ s < N, x = 2 * Real.pi * (s : ℝ) / (N : ℝ)}, ‖NSOrbit.trigSum n c x‖ ≤ B := by
    rintro x ⟨s, hs, rfl⟩
    rw [← hT, Complex.norm_real, Real.norm_eq_abs]
    exact hB ⟨s, hs⟩
  have hres := NSOrbit.trigCovering_ok ℂ n c
    {x | ∃ s < N, x = 2 * Real.pi * (s : ℝ) / (N : ℝ)} (Real.pi / (N : ℝ)) B
    hδ hangle_lt.le hcov hbound a
  rw [← hT, Complex.norm_real, Real.norm_eq_abs] at hres
  have heq : Real.pi * (n : ℝ) / (N : ℝ) = (n : ℝ) * (Real.pi / (N : ℝ)) := by ring
  have hcos_pos : 0 < Real.cos (Real.pi * (n : ℝ) / (N : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    rw [heq]
    constructor
    · nlinarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ]
    · exact hangle_lt
  have hmul : |T a| * Real.cos (Real.pi * (n : ℝ) / (N : ℝ)) ≤ B := by rwa [heq]
  exact (le_div_iff₀ hcos_pos).mpr hmul

/-- N10 for the zeros of `T_N`. -/
private theorem sup_sup05 : NSOrbit.SUP_05 := by
  intro n N p B hdeg hn h2 x hx
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  obtain ⟨d, hd⟩ := NSOrbit.SamplingS1Cos.exists_trigSum_eq_eval_cos p n hdeg
  let δ : ℝ := Real.pi / (2 * (N : ℝ))
  let X : Set ℝ := {θ | ∃ q < 2 * N, θ = δ + 2 * Real.pi * (q : ℝ) / ((2 * N : ℕ) : ℝ)}
  have hcov : NSOrbit.Covers X δ := by
    have h := sup_equal_samples (2 * N) δ (by omega)
    have hrad : Real.pi / ((2 * N : ℕ) : ℝ) = δ := by
      simp only [δ, Nat.cast_mul, Nat.cast_ofNat]
    rwa [hrad] at h
  have hδ_nn : 0 ≤ δ := by positivity
  have hnd_lt : (n : ℝ) * δ < Real.pi / 2 := by
    have hn_real : (n : ℝ) < (N : ℝ) := by exact_mod_cast hn
    simp only [δ]
    rw [show (n : ℝ) * (Real.pi / (2 * (N : ℝ))) = Real.pi / 2 * ((n : ℝ) / (N : ℝ)) by ring]
    have hfrac : (n : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hn_real
    nlinarith
  have hbound : ∀ y ∈ X, ‖NSOrbit.trigSum n d y‖ ≤ B := by
    intro y hy
    rcases hy with ⟨q, hq, rfl⟩
    rw [hd, Complex.norm_real, Real.norm_eq_abs]
    have hy_eq : δ + 2 * Real.pi * (q : ℝ) / ((2 * N : ℕ) : ℝ) =
        (2 * (q : ℝ) + 1) * Real.pi / (2 * (N : ℝ)) := by
      simp only [δ, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
    rw [hy_eq]
    by_cases hqN : q < N
    · exact h2 ⟨q, hqN⟩
    · have hi_lt : 2 * N - 1 - q < N := by omega
      have hcast : ((2 * N - 1 - q : ℕ) : ℝ) = 2 * (N : ℝ) - 1 - (q : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      have hcos : Real.cos ((2 * (q : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) =
          Real.cos ((2 * ((2 * N - 1 - q : ℕ) : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) := by
        have hsum : (2 * (q : ℝ) + 1) * Real.pi / (2 * (N : ℝ)) =
            2 * Real.pi - (2 * ((2 * N - 1 - q : ℕ) : ℝ) + 1) * Real.pi / (2 * (N : ℝ)) := by
          rw [hcast]
          field_simp
          ring
        rw [hsum, Real.cos_two_pi_sub]
      rw [hcos]
      exact h2 ⟨2 * N - 1 - q, hi_lt⟩
  have hres := NSOrbit.trigCovering_ok ℂ n d X δ B hδ_nn hnd_lt.le hcov hbound (Real.arccos x)
  rw [hd, Real.cos_arccos hx.1 hx.2, Complex.norm_real, Real.norm_eq_abs] at hres
  have harg : (n : ℝ) * δ = Real.pi * (n : ℝ) / (2 * (N : ℝ)) := by
    simp only [δ]
    ring
  have hcos_pos : 0 < Real.cos (Real.pi * (n : ℝ) / (2 * (N : ℝ))) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 ≤ Real.pi * (n : ℝ) / (2 * (N : ℝ)) := by positivity
      linarith
    · rwa [← harg]
  rw [harg] at hres
  exact (le_div_iff₀ hcos_pos).mpr hres

/-! ### From the samples to every point -/

/-- The factor `1 / (c1 c2 c3 c4)` of the theorem on samples. -/
noncomputable def sampleFactor (m1 m2 k1 k2 N N1 N2 : ℕ) : ℝ :=
  1 / (Real.cos (Real.pi * m1 / (2 * N)) * Real.cos (Real.pi * m2 / (2 * N)) *
    Real.cos (Real.pi * k1 / N1) * Real.cos (Real.pi * k2 / N2))

/-- A field on the cell, in the local variables `x`, `y` in `[-1, 1]`: polynomials `φ a` in `x` and `ψ b` in `y`,
coefficients `c h a b`, labels `H h`. -/
noncomputable def fieldAt {K D E : ℕ} (H : Fin K → ℤ × ℤ) (φ : Fin D → Polynomial ℝ) (ψ : Fin E → Polynomial ℝ)
    (c : Fin K → Fin D → Fin E → ℂ) (x y α β : ℝ) : ℂ :=
  ∑ h, (∑ a, ∑ b, c h a b * (((φ a).eval x : ℝ) : ℂ) * (((ψ b).eval y : ℝ) : ℂ)) *
    Complex.exp (((((H h).1 : ℝ) * α + ((H h).2 : ℝ) * β : ℝ) : ℂ) * Complex.I)

lemma fieldAt_swap {K D E : ℕ} (H : Fin K → ℤ × ℤ) (φ : Fin D → Polynomial ℝ) (ψ : Fin E → Polynomial ℝ)
    (c : Fin K → Fin D → Fin E → ℂ) (x y α β : ℝ) :
    fieldAt H φ ψ c x y α β = fieldAt H ψ φ (fun h b a => c h a b) y x α β := by
  unfold fieldAt
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private lemma fieldAt_poly {K D E m : ℕ} (H : Fin K → ℤ × ℤ) (φ : Fin D → Polynomial ℝ) (ψ : Fin E → Polynomial ℝ)
    (dφ : ∀ a, (φ a).natDegree ≤ m) (c : Fin K → Fin D → Fin E → ℂ) (y α β κ : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ x, p.eval x = (fieldAt H φ ψ c x y α β).re - κ := by
  set S : Fin D → ℂ := fun a => ∑ h, (∑ b, c h a b * (((ψ b).eval y : ℝ) : ℂ)) *
    Complex.exp (((((H h).1 : ℝ) * α + ((H h).2 : ℝ) * β : ℝ) : ℂ) * Complex.I) with hS
  refine ⟨(∑ a, Polynomial.C (S a).re * φ a) - Polynomial.C κ, ?_, fun x => ?_⟩
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => (Polynomial.natDegree_C_mul_le _ _).trans (dφ a)
  · have e : fieldAt H φ ψ c x y α β = ∑ a, S a * (((φ a).eval x : ℝ) : ℂ) := by
      unfold fieldAt
      simp only [hS, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e, Complex.re_sum, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_finset_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, Complex.re_mul_ofReal]

private lemma re_trig {K k : ℕ} (n : Fin K → ℤ) (hn : ∀ h, (n h).natAbs ≤ k) (d : Fin K → ℂ) (κ : ℝ) :
    ∃ c : ℤ → ℂ, ∀ α : ℝ,
      (((∑ h, d h * Complex.exp ((n h : ℂ) * α * Complex.I)).re - κ : ℝ) : ℂ) = NSOrbit.trigSum k c α := by
  refine ⟨fun z => (∑ h, ((if n h = z then d h / 2 else 0) + (if -n h = z then (starRingEnd ℂ) (d h) / 2 else 0))) -
    (if (0 : ℤ) = z then (κ : ℂ) else 0), fun α => ?_⟩
  have mem : ∀ h, n h ∈ Finset.Icc (-(k : ℤ)) k ∧ -n h ∈ Finset.Icc (-(k : ℤ)) k := by
    intro h
    have := hn h
    simp only [Finset.mem_Icc]
    omega
  have zmem : (0 : ℤ) ∈ Finset.Icc (-(k : ℤ)) k := by simp
  have one : ∀ (z0 : ℤ) (v : ℂ), z0 ∈ Finset.Icc (-(k : ℤ)) k →
      ∑ z ∈ Finset.Icc (-(k : ℤ)) k, Complex.exp ((z : ℂ) * α * Complex.I) * (if z0 = z then v else 0) =
        Complex.exp ((z0 : ℂ) * α * Complex.I) * v := by
    intro z0 v hz
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, if_pos hz]
  have two : ∀ h, Complex.exp ((n h : ℂ) * α * Complex.I) * (d h / 2) +
      Complex.exp (((-n h : ℤ) : ℂ) * α * Complex.I) * ((starRingEnd ℂ) (d h) / 2) =
      (((d h * Complex.exp ((n h : ℂ) * α * Complex.I)).re : ℝ) : ℂ) := by
    intro h
    have e : Complex.exp (((-n h : ℤ) : ℂ) * α * Complex.I) =
        (starRingEnd ℂ) (Complex.exp ((n h : ℂ) * α * Complex.I)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
      ring
    rw [e, Complex.re_eq_add_conj, map_mul]
    ring
  unfold NSOrbit.trigSum
  simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  rw [one 0 (κ : ℂ) zmem]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_add, Finset.sum_add_distrib]
  have three : ∀ h,
      (∑ z ∈ Finset.Icc (-(k : ℤ)) k, Complex.exp ((z : ℂ) * α * Complex.I) * (if n h = z then d h / 2 else 0)) +
        ∑ z ∈ Finset.Icc (-(k : ℤ)) k,
          Complex.exp ((z : ℂ) * α * Complex.I) * (if -n h = z then (starRingEnd ℂ) (d h) / 2 else 0) =
      (((d h * Complex.exp ((n h : ℂ) * α * Complex.I)).re : ℝ) : ℂ) := fun h => by
    rw [one _ _ (mem h).1, one _ _ (mem h).2, two h]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun h (_ : h ∈ Finset.univ) => three h]
  rw [Complex.ofReal_sub, Complex.re_sum, Complex.ofReal_sum]
  simp

private lemma four_bound {m1 m2 k1 k2 N N1 N2 : ℕ} (T : ℝ → ℝ → ℝ → ℝ → ℝ) (B : ℝ)
    (h1 : m1 < N) (h2 : m2 < N) (h3 : 2 * k1 < N1) (h4 : 2 * k2 < N2)
    (px : ∀ y α β, ∃ p : Polynomial ℝ, p.natDegree ≤ m1 ∧ ∀ x, p.eval x = T x y α β)
    (py : ∀ x α β, ∃ p : Polynomial ℝ, p.natDegree ≤ m2 ∧ ∀ y, p.eval y = T x y α β)
    (ta : ∀ x y β, ∃ c : ℤ → ℂ, ∀ α, (T x y α β : ℂ) = NSOrbit.trigSum k1 c α)
    (tb : ∀ x y α, ∃ c : ℤ → ℂ, ∀ β, (T x y α β : ℂ) = NSOrbit.trigSum k2 c β)
    (samples : ∀ i < N, ∀ j < N, ∀ s < N1, ∀ t < N2,
      |T (chebyshevZero N i) (chebyshevZero N j) (2 * Real.pi * s / N1) (2 * Real.pi * t / N2)| ≤ B) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ α β, |T x y α β| ≤ B * sampleFactor m1 m2 k1 k2 N N1 N2 := by
  intro x hx y hy α β
  have A : ∀ j < N, ∀ s < N1, ∀ t < N2, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |T x (chebyshevZero N j) (2 * Real.pi * s / N1) (2 * Real.pi * t / N2)| ≤
        B / Real.cos (Real.pi * m1 / (2 * N)) := by
    intro j hj s hs t ht x hx
    obtain ⟨p, hp, e⟩ := px (chebyshevZero N j) (2 * Real.pi * s / N1) (2 * Real.pi * t / N2)
    rw [← e]
    refine sup_sup05 m1 N p B hp h1 (fun i => ?_) x hx
    rw [e]
    exact samples i.val i.isLt j hj s hs t ht
  have C : ∀ s < N1, ∀ t < N2, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |T x y (2 * Real.pi * s / N1) (2 * Real.pi * t / N2)| ≤
        B / Real.cos (Real.pi * m1 / (2 * N)) / Real.cos (Real.pi * m2 / (2 * N)) := by
    intro s hs t ht x hx y hy
    obtain ⟨p, hp, e⟩ := py x (2 * Real.pi * s / N1) (2 * Real.pi * t / N2)
    rw [← e]
    refine sup_sup05 m2 N p _ hp h2 (fun j => ?_) y hy
    rw [e]
    exact A j.val j.isLt s hs t ht x hx
  have D : ∀ t < N2, ∀ α, |T x y α (2 * Real.pi * t / N2)| ≤
      B / Real.cos (Real.pi * m1 / (2 * N)) / Real.cos (Real.pi * m2 / (2 * N)) / Real.cos (Real.pi * k1 / N1) := by
    intro t ht α
    obtain ⟨c, e⟩ := ta x y (2 * Real.pi * t / N2)
    exact sup_sup03 k1 N1 c (fun a => T x y a (2 * Real.pi * t / N2)) _ (by omega) e h3
      (fun s => C s.val s.isLt t ht x hx y hy) α
  obtain ⟨c, e⟩ := tb x y α
  have E := sup_sup03 k2 N2 c (fun b => T x y α b) _ (by omega) e h4 (fun t => D t.val t.isLt α) β
  refine E.trans (le_of_eq ?_)
  unfold sampleFactor
  rw [div_div, div_div, div_div, mul_one_div]
  simp only [mul_assoc]

lemma field_bound {K D E N N1 N2 m1 m2 k1 k2 : ℕ} (H : Fin K → ℤ × ℤ) (φ : Fin D → Polynomial ℝ)
    (ψ : Fin E → Polynomial ℝ) (c : Fin K → Fin D → Fin E → ℂ) (κ B : ℝ)
    (h1 : m1 < N) (h2 : m2 < N) (h3 : 2 * k1 < N1) (h4 : 2 * k2 < N2)
    (dφ : ∀ a, (φ a).natDegree ≤ m1) (dψ : ∀ b, (ψ b).natDegree ≤ m2)
    (n1 : ∀ h, (H h).1.natAbs ≤ k1) (n2 : ∀ h, (H h).2.natAbs ≤ k2)
    (samples : ∀ i < N, ∀ j < N, ∀ s < N1, ∀ t < N2,
      |(fieldAt H φ ψ c (chebyshevZero N i) (chebyshevZero N j) (2 * Real.pi * s / N1)
        (2 * Real.pi * t / N2)).re - κ| ≤ B) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ α β,
      |(fieldAt H φ ψ c x y α β).re - κ| ≤ B * sampleFactor m1 m2 k1 k2 N N1 N2 := by
  refine four_bound (fun x y α β => (fieldAt H φ ψ c x y α β).re - κ) B h1 h2 h3 h4 ?_ ?_ ?_ ?_ samples
  · intro y α β
    exact fieldAt_poly H φ ψ dφ c y α β κ
  · intro x α β
    obtain ⟨p, hp, e⟩ := fieldAt_poly H ψ φ dψ (fun h b a => c h a b) x α β κ
    exact ⟨p, hp, fun y => by rw [e, ← fieldAt_swap]⟩
  · intro x y β
    obtain ⟨c', hc⟩ := re_trig (fun h => (H h).1) n1 (fun h =>
      (∑ a, ∑ b, c h a b * (((φ a).eval x : ℝ) : ℂ) * (((ψ b).eval y : ℝ) : ℂ)) *
        Complex.exp (((H h).2 : ℂ) * β * Complex.I)) κ
    refine ⟨c', fun α => ?_⟩
    rw [← hc]
    unfold fieldAt
    congr 3
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · intro x y α
    obtain ⟨c', hc⟩ := re_trig (fun h => (H h).2) n2 (fun h =>
      (∑ a, ∑ b, c h a b * (((φ a).eval x : ℝ) : ℂ) * (((ψ b).eval y : ℝ) : ℂ)) *
        Complex.exp (((H h).1 : ℂ) * α * Complex.I)) κ
    refine ⟨c', fun β => ?_⟩
    rw [← hc]
    unfold fieldAt
    congr 3
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

lemma fieldAt_lin {ι : Type} [Fintype ι] {K D E : ℕ} (H : Fin K → ℤ × ℤ) (φ : Fin D → Polynomial ℝ)
    (ψ : Fin E → Polynomial ℝ) (w : ι → ℂ) (cs : ι → Fin K → Fin D → Fin E → ℂ) (x y α β : ℝ) :
    fieldAt H φ ψ (fun h a b => ∑ i, w i * cs i h a b) x y α β = ∑ i, w i * fieldAt H φ ψ (cs i) x y α β := by
  unfold fieldAt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-! ### Norms by pairing -/

private lemma re_pair_le {ι : Type} [Fintype ι] (w g : ι → ℂ) :
    |(∑ r, w r * g r).re| ≤ Real.sqrt (∑ r, ‖w r‖ ^ 2) * Real.sqrt (∑ r, ‖g r‖ ^ 2) := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private lemma norm_of_pair {ι : Type} [Fintype ι] (g : ι → ℂ) {B : ℝ} (B0 : 0 ≤ B)
    (h : ∀ w : ι → ℂ, ∑ r, ‖w r‖ ^ 2 = 1 → |(∑ r, w r * g r).re| ≤ B) : Real.sqrt (∑ r, ‖g r‖ ^ 2) ≤ B := by
  set G := Real.sqrt (∑ r, ‖g r‖ ^ 2) with hG
  have S0 : 0 ≤ ∑ r, ‖g r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have G2 : G ^ 2 = ∑ r, ‖g r‖ ^ 2 := Real.sq_sqrt S0
  rcases (show 0 ≤ G from Real.sqrt_nonneg _).eq_or_lt with z | z
  · rw [← z]
    exact B0
  have unit : ∑ r, ‖(starRingEnd ℂ) (g r) / (G : ℂ)‖ ^ 2 = 1 := by
    simp only [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z, div_pow]
    rw [← Finset.sum_div, ← G2]
    exact div_self (pow_ne_zero _ z.ne')
  have pair : (∑ r, (starRingEnd ℂ) (g r) / (G : ℂ) * g r) = (G : ℂ) := by
    have e : ∀ r, (starRingEnd ℂ) (g r) / (G : ℂ) * g r = ((‖g r‖ ^ 2 : ℝ) : ℂ) / (G : ℂ) := by
      intro r
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj']
      push_cast
      ring
    simp only [e]
    rw [← Finset.sum_div, ← Complex.ofReal_sum, ← G2]
    have gne : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 z.ne'
    rw [Complex.ofReal_pow, sq, mul_div_assoc, div_self gne, mul_one]
  have h' := h _ unit
  rw [pair, Complex.ofReal_re, abs_of_pos z] at h'
  exact h'

/-- The two bounds of norms that `sampled_bound` gives at a sample, for the nine or three complex numbers `g`. -/
def NormAt (shape : Shape) (g : ℕ → ℂ) (U : ℝ) : Prop :=
  (shape = .vector → Real.sqrt (∑ c : Fin 3, ‖g c.val‖ ^ 2) ≤ U) ∧
  (shape = .matrix → ∀ v : Fin 3 → ℂ,
    Real.sqrt (∑ r : Fin 3, ‖∑ s : Fin 3, g (3 * r.val + s.val) * v s‖ ^ 2) ≤ U * Real.sqrt (∑ s, ‖v s‖ ^ 2))

/-- Bounds of norms at the samples give the same bounds everywhere, times the factor of the theorem on samples. -/
lemma norm_bounds {K D E N N1 N2 m1 m2 k1 k2 : ℕ} (H : Fin K → ℤ × ℤ) (φ : Fin D → Polynomial ℝ)
    (ψ : Fin E → Polynomial ℝ) (cs : ℕ → Fin K → Fin D → Fin E → ℂ) (shape : Shape) (U : ℝ) (U0 : 0 ≤ U)
    (h1 : m1 < N) (h2 : m2 < N) (h3 : 2 * k1 < N1) (h4 : 2 * k2 < N2)
    (dφ : ∀ a, (φ a).natDegree ≤ m1) (dψ : ∀ b, (ψ b).natDegree ≤ m2)
    (n1 : ∀ h, (H h).1.natAbs ≤ k1) (n2 : ∀ h, (H h).2.natAbs ≤ k2)
    (F0 : 0 ≤ sampleFactor m1 m2 k1 k2 N N1 N2)
    (samples : ∀ i < N, ∀ j < N, ∀ s < N1, ∀ t < N2,
      NormAt shape (fun c => fieldAt H φ ψ (cs c) (chebyshevZero N i) (chebyshevZero N j) (2 * Real.pi * s / N1)
        (2 * Real.pi * t / N2)) U) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ α β,
      NormAt shape (fun c => fieldAt H φ ψ (cs c) x y α β) (U * sampleFactor m1 m2 k1 k2 N N1 N2) := by
  intro x hx y hy α β
  refine ⟨fun sv => ?_, fun sm v => ?_⟩
  · refine norm_of_pair (fun c : Fin 3 => fieldAt H φ ψ (cs c.val) x y α β) (mul_nonneg U0 F0) fun w hw => ?_
    have b := field_bound H φ ψ (fun h a b => ∑ c : Fin 3, w c * cs c.val h a b) 0 U h1 h2 h3 h4 dφ dψ n1 n2
      (fun i hi j hj s hs t ht => by
        rw [sub_zero, fieldAt_lin H φ ψ w (fun c => cs c.val)]
        refine (re_pair_le _ _).trans ?_
        rw [hw, Real.sqrt_one, one_mul]
        exact (samples i hi j hj s hs t ht).1 sv) x hx y hy α β
    rwa [sub_zero, fieldAt_lin H φ ψ w (fun c => cs c.val)] at b
  · have V0 : 0 ≤ Real.sqrt (∑ s, ‖v s‖ ^ 2) := Real.sqrt_nonneg _
    have e : U * sampleFactor m1 m2 k1 k2 N N1 N2 * Real.sqrt (∑ s, ‖v s‖ ^ 2) =
        U * Real.sqrt (∑ s, ‖v s‖ ^ 2) * sampleFactor m1 m2 k1 k2 N N1 N2 := by ring
    rw [e]
    refine norm_of_pair (fun r : Fin 3 => ∑ s : Fin 3, fieldAt H φ ψ (cs (3 * r.val + s.val)) x y α β * v s)
      (mul_nonneg (mul_nonneg U0 V0) F0) fun w hw => ?_
    have lin : ∀ x y α β, fieldAt H φ ψ (fun h a b => ∑ p : Fin 3 × Fin 3,
        (w p.1 * v p.2) * cs (3 * p.1.val + p.2.val) h a b) x y α β =
        ∑ r : Fin 3, w r * ∑ s : Fin 3, fieldAt H φ ψ (cs (3 * r.val + s.val)) x y α β * v s := by
      intro x y α β
      rw [fieldAt_lin H φ ψ (fun p : Fin 3 × Fin 3 => w p.1 * v p.2) (fun p => cs (3 * p.1.val + p.2.val)),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    have b := field_bound H φ ψ (fun h a b => ∑ p : Fin 3 × Fin 3,
      (w p.1 * v p.2) * cs (3 * p.1.val + p.2.val) h a b) 0 (U * Real.sqrt (∑ s, ‖v s‖ ^ 2))
      h1 h2 h3 h4 dφ dψ n1 n2
      (fun i hi j hj s hs t ht => by
        rw [sub_zero, lin]
        refine (re_pair_le _ _).trans ?_
        rw [hw, Real.sqrt_one, one_mul]
        exact (samples i hi j hj s hs t ht).2 sm v) x hx y hy α β
    rwa [sub_zero, lin] at b

/-! ### The labels and the conjugate pairs -/

/-- `l > 0`, or `l = 0` and `n ≥ 0` (line 238). -/
def upperLabel (a : ℤ × ℤ) : Prop := 0 < a.2 ∨ (a.2 = 0 ∧ 0 ≤ a.1)

open Classical in
private lemma pairs_sum {K : ℕ} (H : Fin K → ℤ × ℤ) (inj : Function.Injective H) (m : Fin K → Fin K)
    (hm : ∀ i, H (m i) = -H i) (g : Fin K → ℝ) (gm : ∀ i, g (m i) = g i) :
    ∑ h, g h = ∑ h ∈ Finset.univ.filter (fun h => upperLabel (H h)), (if H h = 0 then 1 else 2) * g h := by
  have mm : ∀ i, m (m i) = i := fun i => inj (by rw [hm, hm, neg_neg])
  have low : ∑ h ∈ Finset.univ.filter (fun h => ¬ upperLabel (H h)), g h =
      ∑ h ∈ (Finset.univ.filter (fun h => upperLabel (H h))).filter (fun h => H h ≠ 0), g h := by
    refine Finset.sum_bij' (fun a _ => m a) (fun a _ => m a) ?_ ?_ (fun a _ => mm a) (fun a _ => mm a)
      (fun a _ => (gm a).symm)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      unfold upperLabel at ha ⊢
      rw [hm]
      simp only [Prod.fst_neg, Prod.snd_neg, ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.ext_iff, Prod.fst_zero,
        Prod.snd_zero] at ha ⊢
      unfold upperLabel at ha ⊢
      rw [hm]
      simp only [Prod.fst_neg, Prod.snd_neg]
      omega
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => upperLabel (H h)), low,
    Finset.sum_filter (fun h => H h ≠ 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases z : H h = 0
  · simp [z]
  · rw [if_pos z, if_neg z]
    ring

/-- A field whose labels come in conjugate pairs is real, and it is the sum over the upper half with the weights. -/
lemma field_real {K D E : ℕ} (H : Fin K → ℤ × ℤ) (inj : Function.Injective H) (m : Fin K → Fin K)
    (hm : ∀ i, H (m i) = -H i) (φ : Fin D → Polynomial ℝ) (ψ : Fin E → Polynomial ℝ)
    (c : Fin K → Fin D → Fin E → ℂ) (cm : ∀ h a b, c (m h) a b = (starRingEnd ℂ) (c h a b))
    (S : Finset (Fin K)) (Sup : ∀ h ∈ S, upperLabel (H h))
    (Sz : ∀ h, upperLabel (H h) → h ∉ S → ∀ a b, c h a b = 0) (x y α β : ℝ) :
    (fieldAt H φ ψ c x y α β).im = 0 ∧
    (fieldAt H φ ψ c x y α β).re = ∑ h ∈ S, (if H h = 0 then 1 else 2) *
      ((∑ a, ∑ b, c h a b * (((φ a).eval x : ℝ) : ℂ) * (((ψ b).eval y : ℝ) : ℂ)) *
        Complex.exp (((((H h).1 : ℝ) * α + ((H h).2 : ℝ) * β : ℝ) : ℂ) * Complex.I)).re := by
  classical
  set t : Fin K → ℂ := fun h => (∑ a, ∑ b, c h a b * (((φ a).eval x : ℝ) : ℂ) * (((ψ b).eval y : ℝ) : ℂ)) *
    Complex.exp (((((H h).1 : ℝ) * α + ((H h).2 : ℝ) * β : ℝ) : ℂ) * Complex.I) with ht
  have F : fieldAt H φ ψ c x y α β = ∑ h, t h := rfl
  have tm : ∀ h, t (m h) = (starRingEnd ℂ) (t h) := by
    intro h
    simp only [ht, map_mul, map_sum, cm, Complex.conj_ofReal]
    congr 1
    rw [← Complex.exp_conj, hm]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  have mm : ∀ i, m (m i) = i := fun i => inj (by rw [hm, hm, neg_neg])
  have im : (∑ h, t h).im = 0 := by
    have e : ∑ h, t (m h) = ∑ h, t h :=
      Fintype.sum_bijective m (Function.Involutive.bijective mm) _ _ (fun _ => rfl)
    simp only [tm] at e
    rw [← map_sum] at e
    exact Complex.conj_eq_iff_im.1 e
  refine ⟨F ▸ im, ?_⟩
  rw [F, Complex.re_sum, pairs_sum H inj m hm (fun h => (t h).re) (fun h => by rw [tm, Complex.conj_re])]
  symm
  refine Finset.sum_subset (fun h hh => Finset.mem_filter.2 ⟨Finset.mem_univ _, Sup h hh⟩) fun h hh no => ?_
  have z := Sz h (Finset.mem_filter.1 hh).2 no
  simp [z]

lemma sum_list {α : Type} [Fintype α] [DecidableEq α] {β : Type} [AddCommMonoid β] (l all : List α)
    (p : α → Bool) (perm : l.Perm (all.filter p)) (nd : all.Nodup) (full : ∀ a, a ∈ all) (f : α → β) :
    ∑ h : Fin l.length, f (l.get h) = ∑ a ∈ Finset.univ.filter (fun a => p a = true), f a := by
  have ndl : l.Nodup := perm.symm.nodup (nd.filter _)
  have e : l.toFinset = Finset.univ.filter (fun a => p a = true) := by
    ext a
    simp [List.mem_toFinset, perm.mem_iff, full]
  rw [← e, List.sum_toFinset f ndl, ← Fin.sum_univ_fun_getElem]
  rfl

/-! ### The arrays between `values_at_nodes` and `sampled_bound` -/

/-- The entry `(x, h, c)` of the array, `x = j N + i`. -/
noncomputable def nodeBall {N nh nc : ℕ} (W : Fin N → Fin N → Fin nh → Fin nc → BallOf .complex) (x h c : ℕ) :
    ComplexBall :=
  if hx : x % N < N ∧ x / N < N ∧ h < nh ∧ c < nc then
    W ⟨x % N, hx.1⟩ ⟨x / N, hx.2.1⟩ ⟨h, hx.2.2.1⟩ ⟨c, hx.2.2.2⟩
  else BallOf.point (k := .complex) (float64Zero, float64Zero)

/-- What `sampled_bound` gets: the balls, the labels and the numbers of angles. -/
noncomputable def nodeValues (shape : Shape) (cplx : Bool) {N nh : ℕ}
    (W : Fin N → Fin N → Fin nh → Fin shape.nc → BallOf .complex) (lab : Fin nh → ℤ × ℤ) (N1 N2 : ℕ) : Values where
  shape := shape
  complex := cplx
  n_points := N * N
  n_harm := nh
  mid k := ((nodeBall W (k / (nh * shape.nc)) (k % (nh * shape.nc) / shape.nc) (k % (nh * shape.nc) % shape.nc)).hi,
    (nodeBall W (k / (nh * shape.nc)) (k % (nh * shape.nc) / shape.nc) (k % (nh * shape.nc) % shape.nc)).ihi)
  rad x h c := (nodeBall W x h c).rad
  n h := if hh : h < nh then (lab ⟨h, hh⟩).1 else 0
  l h := if hh : h < nh then (lab ⟨h, hh⟩).2 else 0
  N1 := N1
  N2 := N2

lemma flat_index {x h c nh nc : ℕ} (hh : h < nh) (hc : c < nc) :
    (x * nh * nc + (h * nc + c)) / (nh * nc) = x ∧ (x * nh * nc + (h * nc + c)) % (nh * nc) / nc = h ∧
      (x * nh * nc + (h * nc + c)) % (nh * nc) % nc = c := by
  have lt : h * nc + c < nh * nc := by
    have := Nat.mul_le_mul_right nc (Nat.succ_le_of_lt hh)
    rw [Nat.succ_mul] at this
    omega
  have e : x * nh * nc + (h * nc + c) = (h * nc + c) + (nh * nc) * x := by ring
  have q : (x * nh * nc + (h * nc + c)) / (nh * nc) = x := by
    rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt lt, zero_add]
  have r : (x * nh * nc + (h * nc + c)) % (nh * nc) = h * nc + c := by
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  have c0 : 0 < nc := by omega
  refine ⟨q, ?_, ?_⟩
  · rw [r, Nat.add_comm, Nat.add_mul_div_right _ _ c0, Nat.div_eq_of_lt hc, zero_add]
  · rw [r, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

lemma node_index {N i j : ℕ} (hi : i < N) (hj : j < N) :
    j * N + i < N * N ∧ (j * N + i) % N = i ∧ (j * N + i) / N = j := by
  have N0 : 0 < N := by omega
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    omega
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ N0, Nat.div_eq_of_lt hi, zero_add]

/-! ### What a run of `sampled_bound` gives besides its contract -/

/-- Sizes of `U` and `L`, finite radii, and for the symmetric shape a gap between `U` and `L`. -/
lemma run_facts (M : ArithModel) {table : (N : ℕ) → TableCall (Fin N × Fin 2)}
    (tables : ∀ N, TableEncloses (table N)) {B : Values} {V : ℕ → ℕ → ℕ → ℂ} {lo : ℕ → ℕ → ℕ → ComplexF}
    (balls : ∀ x < B.n_points, ∀ h < B.n_harm, ∀ c < B.shape.nc,
      EnclosesC ⟨(B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).1, (lo x h c).1,
        (B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).2, (lo x h c).2, B.rad x h c⟩ (V x h c))
    (symmetric : B.shape = .symmetric → ∀ x < B.n_points, ∀ a < B.N1, ∀ b < B.N2, ∀ r s : Fin 3,
      B.exact V x a b (3 * r.val + s.val) = B.exact V x a b (3 * s.val + r.val))
    {U L : Float64Val} (ran : (U, L) ∈ sampled_bound M table B) :
    |U.val| ≤ 100 * ((10 : ℝ) ^ 150) ^ 2 ∧ |L.val| ≤ 100 * ((10 : ℝ) ^ 150) ^ 2 ∧
    (∀ x < B.n_points, ∀ h < B.n_harm, ∀ c < B.shape.nc, (B.rad x h c).IsFin) ∧
    (B.shape = .symmetric → 0 < B.n_points → 0 < B.N1 → 0 < B.N2 → 1 / 10 ^ 105 ≤ U.val - L.val) := by
  obtain ⟨w1, w2, upper, lower, err, k, out, k4, given, hrun, zero, errA, errf, e0, ehi, uf, lf, au, bl, up0, rfl,
    rfl⟩ := run_spec M tables balls symmetric ran
  have moder := sampled_bound.moderate_of_finite_error M given errA errf
  have u0 := u_nonneg
  obtain ⟨Uf, Lf, w91, U1e, L1e, Uge, Lle, U90⟩ := step M k4 uf lf errf au bl e0 ehi
  have wf := widening_fin M k4 uf lf au bl
  have whi := (widening_val M k4 wf).2.2.2
  set w := (widening M upper lower k).val with hw
  have X6 : ((10 : ℝ) ^ 153) ^ 2 = 10 ^ 6 * ((10 : ℝ) ^ 150) ^ 2 := by
    rw [show (153 : ℕ) = 3 + 150 from rfl, pow_add, mul_pow, ← pow_mul (10 : ℝ) 3 2]
  have X1 : (10 : ℝ) ^ 100 ≤ ((10 : ℝ) ^ 150) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have E160 : (10 : ℝ) ^ 160 ≤ ((10 : ℝ) ^ 150) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big : (1000 : ℝ) ≤ 10 ^ 100 :=
    le_trans (by norm_num : (1000 : ℝ) ≤ 10 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  set X : ℝ := ((10 : ℝ) ^ 150) ^ 2 with hX
  have X1000 : (1000 : ℝ) ≤ X := big.trans X1
  have eta1 : etaMin ≤ 1 := tiny.trans (by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have w0 : 0 ≤ w := le_trans (by positivity) w91
  have d89 : (1 : ℝ) / 10 ^ 89 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have wX : w ≤ X := by linarith only [whi, au, bl, d89, X1000]
  -- the margin
  have mfin : (margin M upper lower (widening M upper lower k) err).IsFin := (add_rn_isFin_args M Uf).2
  have mbound : |(margin M upper lower (widening M upper lower k) err).val| ≤ 20 * X := by
    unfold margin at mfin ⊢
    obtain ⟨f1, f2⟩ := add_rn_isFin_args M mfin
    obtain ⟨fc, f3⟩ := mul_rn_isFin_args M f2
    obtain ⟨f4, -⟩ := add_rn_isFin_args M f3
    obtain ⟨f5, -⟩ := add_rn_isFin_args M f4
    have au' : |upper.abs.val| ≤ X := by rw [val_abs, abs_abs]; exact au
    have al' : |lower.abs.val| ≤ X := by rw [val_abs, abs_abs]; exact bl
    have awf : |(widening M upper lower k).val| ≤ X := by rw [← hw, abs_of_nonneg w0]; exact wX
    have aerr : |err.val| ≤ X := by rw [abs_of_nonneg e0]; exact ehi.trans E160
    have u1 : u ≤ 1 / 100 := by rw [u_eq]; norm_num
    have addle : ∀ {a b : Float64Val} {A B : ℝ}, a.IsFin → b.IsFin → |a.val| ≤ A → |b.val| ≤ B →
        A + B ≤ 100 * X → (M.add_rn a b).IsFin ∧ |(M.add_rn a b).val| ≤ (101 / 100) * (A + B) := by
      intro a b A B fa fb ha hb s
      have t := (abs_add_le a.val b.val).trans (add_le_add ha hb)
      obtain ⟨f, -, e⟩ := fin_add M fa fb (by rw [X6]; linarith only [t, s, X1000])
      refine ⟨f, ?_⟩
      have h1 := abs_sub_abs_le_abs_sub (M.add_rn a b).val (a.val + b.val)
      have h2 := mul_le_mul_of_nonneg_right u1 (abs_nonneg (a.val + b.val))
      linarith only [h1, h2, e, t]
    have s1 := addle (isFin_abs_iff.2 uf) (isFin_abs_iff.2 lf) au' al' (by linarith only [X1000])
    have s2 := addle s1.1 wf s1.2 awf (by linarith only [X1000])
    have s3 := addle s2.1 errf s2.2 aerr (by linarith only [X1000])
    have c13 := fin_lit M (x := 2 / 10 ^ 13) (by positivity) (le_trans (by norm_num) (one_le_pow₀ (by norm_num)))
    have chi : |(lit M (2 / 10 ^ 13)).val| ≤ 1 := by
      rw [abs_of_nonneg c13.2.2.2.2]
      refine c13.2.2.2.1.trans ?_
      have h := mul_le_mul_of_nonneg_right (show (1 + u : ℝ) ≤ 2 by rw [u_eq]; norm_num)
        (by positivity : (0 : ℝ) ≤ 2 / 10 ^ 13)
      have : (2 : ℝ) * (2 / 10 ^ 13) + 1 / 2 ≤ 1 := by norm_num
      linarith only [h, this, eta1]
    have t3 : |(lit M (2 / 10 ^ 13)).val * (M.add_rn (M.add_rn (M.add_rn upper.abs lower.abs)
        (widening M upper lower k)) err).val| ≤ 5 * X := by
      rw [abs_mul]
      have h := mul_le_mul chi s3.2 (abs_nonneg _) zero_le_one
      linarith only [h, X1000]
    obtain ⟨fp, ep⟩ := fin_mul M c13.1 s3.1 (by rw [X6]; linarith only [t3, X1000])
    have bp : |(M.mul_rn (lit M (2 / 10 ^ 13)) (M.add_rn (M.add_rn (M.add_rn upper.abs lower.abs)
        (widening M upper lower k)) err)).val| ≤ 6 * X := by
      have h1 := abs_sub_abs_le_abs_sub (M.mul_rn (lit M (2 / 10 ^ 13)) (M.add_rn (M.add_rn (M.add_rn upper.abs
        lower.abs) (widening M upper lower k)) err)).val ((lit M (2 / 10 ^ 13)).val *
        (M.add_rn (M.add_rn (M.add_rn upper.abs lower.abs) (widening M upper lower k)) err).val)
      have h2 := mul_le_mul_of_nonneg_right u1 (abs_nonneg ((lit M (2 / 10 ^ 13)).val *
        (M.add_rn (M.add_rn (M.add_rn upper.abs lower.abs) (widening M upper lower k)) err).val))
      linarith only [h1, h2, ep, t3, eta1, X1000]
    have q := addle wf errf awf aerr (by linarith only [X1000])
    have r := addle q.1 fp q.2 bp (by linarith only [X1000])
    exact r.2.trans (by linarith only [X1000])
  have u1 : u ≤ 1 / 100 := by rw [u_eq]; norm_num
  have outer : ∀ {a b : ℝ}, |a| ≤ X → |b| ≤ 20 * X → |a + b| ≤ 21 * X ∧ |a - b| ≤ 21 * X := by
    intro a b ha hb
    exact ⟨(abs_add_le a b).trans (by linarith only [ha, hb]), (abs_sub a b).trans (by linarith only [ha, hb])⟩
  have Ub : |(M.add_rn upper (margin M upper lower (widening M upper lower k) err)).val| ≤ 100 * X := by
    have t := (outer au mbound).1
    obtain ⟨-, -, e⟩ := fin_add M uf mfin (by rw [X6]; linarith only [t, X1000])
    have h1 := abs_sub_abs_le_abs_sub (M.add_rn upper (margin M upper lower (widening M upper lower k) err)).val
      (upper.val + (margin M upper lower (widening M upper lower k) err).val)
    have h2 := mul_le_mul_of_nonneg_right u1
      (abs_nonneg (upper.val + (margin M upper lower (widening M upper lower k) err).val))
    linarith only [h1, h2, e, t, X1000]
  have Lb : |(M.sub_rn lower (margin M upper lower (widening M upper lower k) err)).val| ≤ 100 * X := by
    have t := (outer bl mbound).2
    obtain ⟨-, e⟩ := fin_sub M lf mfin (by rw [X6]; linarith only [t, X1000])
    have h1 := abs_sub_abs_le_abs_sub (M.sub_rn lower (margin M upper lower (widening M upper lower k) err)).val
      (lower.val - (margin M upper lower (widening M upper lower k) err).val)
    have h2 := mul_le_mul_of_nonneg_right u1
      (abs_nonneg (lower.val - (margin M upper lower (widening M upper lower k) err).val))
    linarith only [h1, h2, e, t, X1000]
  refine ⟨Ub, Lb, fun x hx h hh c hc => ((moder x hx c hc).1 h hh).2, fun shape x0 a0 b0 => ?_⟩
  set A := B.second M w1 w2 upper lower k with hA
  set F := B.field V lo with hF
  have pass' := ((sampled_extremes.contract M A F given hrun).2 rfl).2.2 zero
  have P := pass' 0 x0 0 a0 0 b0
  set v : Fin 3 → ℝ := fun r => if r = 0 then 1 else 0 with hv
  have v1 : ∑ r, v r ^ 2 = 1 := by simp [hv, Fin.sum_univ_three]
  have S := (P.2.2 shape).2.2.2 v v1
  set q' := ∑ r : Fin 3, ∑ s : Fin 3, v r * (sampled_extremes.value M A 0 0 0
    (3 * min r.val s.val + max r.val s.val)).1.val * v s with hq'
  set U1 := (M.add_rn upper (widening M upper lower k)).val with hU1
  set L1 := (M.sub_rn lower (widening M upper lower k)).val with hL1
  change L1 - (500 * u * (|U1| + |L1|) + 1 / 10 ^ 150) ≤ q' ∧ q' ≤ U1 + (500 * u * (|U1| + |L1|) + 1 / 10 ^ 150) at S
  set T : ℝ := |upper.val| + |lower.val| + w with hT
  have T91 : 1 / 10 ^ 91 ≤ T := w91.trans (by rw [hT]; linarith only [abs_nonneg upper.val, abs_nonneg lower.val])
  have T0 : 0 ≤ T := le_trans (by positivity) T91
  have uT : 0 ≤ u * T := mul_nonneg u0 T0
  have uTT : u * T ≤ T / 100 := by
    have := mul_le_mul_of_nonneg_right u1 T0
    linarith only [this]
  have aU1 : |U1| ≤ |upper.val| + w + u * T := by
    have h1 := abs_sub_abs_le_abs_sub U1 (upper.val + w)
    have h2 := abs_add_le upper.val w
    rw [abs_of_nonneg w0] at h2
    linarith only [h1, h2, U1e]
  have aL1 : |L1| ≤ |lower.val| + w + u * T := by
    have h1 := abs_sub_abs_le_abs_sub L1 (lower.val - w)
    have h2 := abs_sub lower.val w
    rw [abs_of_nonneg w0] at h2
    linarith only [h1, h2, L1e]
  have sum : |U1| + |L1| ≤ 201 / 100 * T := by
    have : w ≤ T - |upper.val| - |lower.val| := by rw [hT]; linarith only []
    have u2T : u * T ≤ T / 1000 := by
      have h := mul_le_mul_of_nonneg_right (show u ≤ 1 / 1000 by rw [u_eq]; norm_num) T0
      linarith only [h]
    linarith only [aU1, aL1, u2T, this, hT, T0, abs_nonneg upper.val, abs_nonneg lower.val]
  have e500 : 500 * u * (|U1| + |L1|) ≤ 1005 * u * T := by
    have h := mul_le_mul_of_nonneg_left sum (by positivity : (0 : ℝ) ≤ 500 * u)
    have e : 500 * u * (201 / 100 * T) = 1005 * (u * T) := by ring
    have e' : 1005 * u * T = 1005 * (u * T) := by ring
    linarith only [h, e, e']
  have h1 := (abs_le.1 U1e)
  have h2 := (abs_le.1 L1e)
  have low : 1 / 10 ^ 105 ≤ 1388 * (u * T) - 2 / 10 ^ 150 := by
    have h := mul_le_mul_of_nonneg_left T91 u0
    have : (1 : ℝ) / 10 ^ 105 ≤ 1388 * (u * (1 / 10 ^ 91)) - 2 / 10 ^ 150 := by rw [u_eq]; norm_num
    linarith only [h, this]
  have e1700 : 1700 * u * T = 1700 * (u * T) := by ring
  have e1005 : 1005 * u * T = 1005 * (u * T) := by ring
  linarith only [S.1, S.2, e500, h1.1, h1.2, h2.1, h2.2, low, Uge, Lle, e0, e1700, e1005]

/-! ### The last lines of `sup` -/

/-- Line 254: `(upper + lower) / 2 + F * (upper - lower) / 2 * UP + 1e-13 * (abs(upper) + abs(lower))`. -/
noncomputable def maxForm (M : ArithModel) (F U L : Float64Val) : Float64Val :=
  M.add_rn
    (M.add_rn (M.div_rn (M.add_rn U L) (lit M 2))
      (M.mul_rn (M.div_rn (M.mul_rn F (M.sub_rn U L)) (lit M 2)) (cells.budgets.UP M)))
    (M.mul_rn (lit M (1 / 10 ^ 13)) (M.add_rn U.abs L.abs))

lemma norm_value (M : ArithModel) {U F0 : Float64Val} (fU : U.IsFin) (fF : F0.IsFin)
    (U90 : 1 / 10 ^ 90 ≤ U.val) (Ub : U.val ≤ 100 * ((10 : ℝ) ^ 150) ^ 2) (F1 : 1 ≤ F0.val) (F16 : F0.val ≤ 16) :
    (M.mul_rn (M.mul_rn U F0) (cells.budgets.UP M)).IsFin ∧
      U.val * F0.val ≤ (M.mul_rn (M.mul_rn U F0) (cells.budgets.UP M)).val := by
  have u0 := u_nonneg
  have v0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have X6 : ((10 : ℝ) ^ 153) ^ 2 = 10 ^ 6 * ((10 : ℝ) ^ 150) ^ 2 := by
    rw [show (153 : ℕ) = 3 + 150 from rfl, pow_add, mul_pow, ← pow_mul (10 : ℝ) 3 2]
  have X1 : (10 : ℝ) ^ 100 ≤ ((10 : ℝ) ^ 150) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big : (1000 : ℝ) ≤ 10 ^ 100 :=
    le_trans (by norm_num : (1000 : ℝ) ≤ 10 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  set X : ℝ := ((10 : ℝ) ^ 150) ^ 2 with hX
  have X1000 : (1000 : ℝ) ≤ X := big.trans X1
  have eta : etaMin ≤ 1 / 10 ^ 200 := tiny
  have eta1 : etaMin ≤ 1 := eta.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  obtain ⟨fUP, vUP⟩ := cells.budgets.UP_val M
  have U0 : 0 ≤ U.val := le_trans (by positivity) U90
  have F00 : 0 ≤ F0.val := le_trans zero_le_one F1
  have P0 : 0 ≤ U.val * F0.val := mul_nonneg U0 F00
  have UP' : U.val ≤ U.val * F0.val := le_mul_of_one_le_right U0 F1
  have Pb : U.val * F0.val ≤ 1600 * X :=
    (mul_le_mul Ub F16 F00 (by positivity)).trans_eq (by ring)
  obtain ⟨fp, ep⟩ := fin_mul M fU fF (by rw [X6, abs_of_nonneg P0]; linarith only [Pb, X1000])
  rw [abs_of_nonneg P0] at ep
  set p := M.mul_rn U F0 with hp
  have u1 : u ≤ 1 / 100 := by rw [u_eq]; norm_num
  have uP := mul_le_mul_of_nonneg_right u1 P0
  have pl := (abs_le.1 ep).1
  have ph := (abs_le.1 ep).2
  have p0 : 0 ≤ p.val := by
    rw [hp, mul_rn_val M fp]; exact rn_nonneg M P0
  have UPv : (cells.budgets.UP M).val = 1 + 9008 * u := vUP
  have UP2 : (cells.budgets.UP M).val ≤ 2 := by rw [UPv, u_eq]; norm_num
  have UP0 : 0 ≤ (cells.budgets.UP M).val := by rw [UPv]; positivity
  have pb : p.val * (cells.budgets.UP M).val ≤ 4000 * X := by
    have h : p.val ≤ 1700 * X := by linarith only [ph, uP, Pb, eta1, X1000]
    exact (mul_le_mul h UP2 UP0 (by positivity)).trans (by linarith only [X1000])
  have pU0 : 0 ≤ p.val * (cells.budgets.UP M).val := mul_nonneg p0 UP0
  obtain ⟨fs, es⟩ := fin_mul M fp fUP (by rw [X6, abs_of_nonneg pU0]; linarith only [pb, X1000])
  rw [abs_of_nonneg pU0] at es
  refine ⟨fs, le_trans ?_ (show (1 - u) * (p.val * (cells.budgets.UP M).val) - etaMin / 2 ≤ _ by
    have := (abs_le.1 es).1
    have e : (1 - u) * (p.val * (cells.budgets.UP M).val) =
        p.val * (cells.budgets.UP M).val - u * (p.val * (cells.budgets.UP M).val) := by ring
    linarith only [this, e])⟩
  set P := U.val * F0.val with hPdef
  have pl' : (1 - u) * P - etaMin / 2 ≤ p.val := by
    have e : (1 - u) * P = P - u * P := by ring
    linarith only [pl, e]
  have k : (1 : ℝ) + 9000 * u ≤ (1 - u) * (1 - u) * (1 + 9008 * u) := by rw [u_eq]; norm_num
  have h1 := mul_le_mul_of_nonneg_right k P0
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pl' UP0) v0
  have e : (1 - u) * (p.val * (cells.budgets.UP M).val) = (1 - u) * (p.val * (cells.budgets.UP M).val) := rfl
  have e2 : (1 - u) * (((1 - u) * P - etaMin / 2) * (cells.budgets.UP M).val) =
      (1 - u) * (1 - u) * (1 + 9008 * u) * P - (1 - u) * (1 + 9008 * u) * (etaMin / 2) := by rw [UPv]; ring
  have k2 : (1 - u) * (1 + 9008 * u) ≤ 2 := by rw [u_eq]; norm_num
  have h3 := mul_le_mul_of_nonneg_right k2 (show 0 ≤ etaMin / 2 by have := etaMin_nonneg; positivity)
  have big9 : 2 * etaMin ≤ 9000 * u * P := by
    have hP : (1 : ℝ) / 10 ^ 90 ≤ P := U90.trans UP'
    have h := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ 9000 * u)
    have : (2 : ℝ) * (1 / 10 ^ 200) ≤ 9000 * u * (1 / 10 ^ 90) := by rw [u_eq]; norm_num
    linarith only [h, this, eta]
  have e3 : (1 + 9000 * u) * P = P + 9000 * u * P := by ring
  have eta0 : 0 ≤ etaMin := etaMin_nonneg
  linarith only [h1, h2, e2, h3, big9, e3, eta0]

lemma max_value (M : ArithModel) {U L F0 : Float64Val} (fU : U.IsFin) (fL : L.IsFin) (fF : F0.IsFin)
    (Ub : |U.val| ≤ 100 * ((10 : ℝ) ^ 150) ^ 2) (Lb : |L.val| ≤ 100 * ((10 : ℝ) ^ 150) ^ 2)
    (gap : 1 / 10 ^ 105 ≤ U.val - L.val) (F1 : 1 ≤ F0.val) (F16 : F0.val ≤ 16) :
    (maxForm M F0 U L).IsFin ∧ (U.val + L.val) / 2 + F0.val * (U.val - L.val) / 2 ≤ (maxForm M F0 U L).val := by
  have u0 := u_nonneg
  have v0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have u1 : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
  have X6 : ((10 : ℝ) ^ 153) ^ 2 = 10 ^ 6 * ((10 : ℝ) ^ 150) ^ 2 := by
    rw [show (153 : ℕ) = 3 + 150 from rfl, pow_add, mul_pow, ← pow_mul (10 : ℝ) 3 2]
  have X1 : (10 : ℝ) ^ 100 ≤ ((10 : ℝ) ^ 150) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big : (100000 : ℝ) ≤ 10 ^ 100 :=
    le_trans (by norm_num : (100000 : ℝ) ≤ 10 ^ 5) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  set X : ℝ := ((10 : ℝ) ^ 150) ^ 2 with hX
  have Xb : (100000 : ℝ) ≤ X := big.trans X1
  obtain ⟨fUP, vUP⟩ := cells.budgets.UP_val M
  have UPv : (cells.budgets.UP M).val = 1 + 9008 * u := vUP
  have UP2 : (cells.budgets.UP M).val ≤ 1001 / 1000 := by rw [UPv, u_eq]; norm_num
  have UP1 : (1 : ℝ) ≤ (cells.budgets.UP M).val := by rw [UPv]; linarith only [u0]
  set a : ℝ := |U.val| + |L.val| with ha
  set D : ℝ := U.val - L.val with hD
  have Da : D ≤ a := by
    rw [hD, ha]; linarith only [le_abs_self U.val, neg_le_abs L.val]
  have D0 : 0 ≤ D := le_trans (by positivity) gap
  have a105 : 1 / 10 ^ 105 ≤ a := gap.trans Da
  have a0 : 0 ≤ a := le_trans (by positivity) a105
  have aX : a ≤ 200 * X := by rw [ha]; linarith only [Ub, Lb]
  have eta : etaMin ≤ 1 / 10 ^ 200 := tiny
  have eta0 := etaMin_nonneg
  have etaa : etaMin ≤ a / 1000000 := by
    have : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 105 / 1000000 := by norm_num
    linarith only [eta, this, a105]
  have F00 : 0 ≤ F0.val := le_trans zero_le_one F1
  -- the number 2
  have two : (lit M 2).IsFin ∧ (lit M 2).val = 2 := by
    obtain ⟨f, v⟩ := lit_val M (x := 2) (by
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact big_le_omega (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))))
    exact ⟨f, v.trans (rn_of_unbounded M ⟨2, 0, by norm_num, by norm_num, by norm_num⟩)⟩
  -- the steps
  have small : ∀ {z : ℝ}, |z| ≤ 100000 * X → |z| ≤ ((10 : ℝ) ^ 153) ^ 2 := by
    intro z h
    rw [X6]; linarith only [h, Xb]
  have half : ∀ {x : Float64Val}, x.IsFin → |x.val| ≤ 100000 * X →
      (M.div_rn x (lit M 2)).IsFin ∧ |(M.div_rn x (lit M 2)).val - x.val / 2| ≤ u * |x.val / 2| + etaMin / 2 := by
    intro x fx hx
    have h0 : (lit M 2).val ≠ 0 := by rw [two.2]; norm_num
    have hh : |x.val / (lit M 2).val| ≤ 100000 * X := by
      rw [two.2, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [hx, abs_nonneg x.val]
    have f : (M.div_rn x (lit M 2)).IsFin := by
      rw [div_rn_finite M fx two.1 h0]
      exact (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (big_le_omega (small hh)))
    refine ⟨f, ?_⟩
    rw [div_rn_val M fx two.1 f, two.2]
    exact abs_rn_sub_le M _
  have sab : |U.val + L.val| ≤ a := abs_add_le _ _
  obtain ⟨fx, -, ex⟩ := fin_add M fU fL (small (by linarith only [sab, aX, Xb]))
  have ex' : |(M.add_rn U L).val - (U.val + L.val)| ≤ u * a := ex.trans (mul_le_mul_of_nonneg_left sab u0)
  have ua : u * a ≤ a / 1000 := by
    have := mul_le_mul_of_nonneg_right u1 a0
    linarith only [this]
  have ax : |(M.add_rn U L).val| ≤ a + u * a := by
    have := abs_sub_abs_le_abs_sub (M.add_rn U L).val (U.val + L.val)
    linarith only [this, ex', sab]
  obtain ⟨fm, em⟩ := half fx (by linarith only [ax, ua, aX, Xb])
  set m := (M.div_rn (M.add_rn U L) (lit M 2)).val with hm
  have em' : |m - (M.add_rn U L).val / 2| ≤ u * a + etaMin / 2 := by
    refine em.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ u0) le_rfl)
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [ax, ua, a0]
  have dab : |U.val - L.val| = D := abs_of_nonneg D0
  obtain ⟨fd, ed⟩ := fin_sub M fU fL (small (by rw [dab]; linarith only [Da, aX, Xb]))
  rw [dab] at ed
  set d := (M.sub_rn U L).val with hd
  have uD : u * D ≤ D / 1000 := by
    have := mul_le_mul_of_nonneg_right u1 D0
    linarith only [this]
  have dl : D - u * D ≤ d := by linarith only [(abs_le.1 ed).1]
  have dh : d ≤ D + u * D := by linarith only [(abs_le.1 ed).2]
  have d0 : 0 ≤ d := by linarith only [dl, uD, D0]
  have Fd0 : 0 ≤ F0.val * d := mul_nonneg F00 d0
  have Fdh : F0.val * d ≤ 17 * a :=
    (mul_le_mul F16 (show d ≤ 1001 / 1000 * a by linarith only [dh, uD, Da]) d0 (by norm_num)).trans
      (by linarith only [a0])
  obtain ⟨fp, ep⟩ := fin_mul M fF fd (small (by rw [← hd, abs_of_nonneg Fd0]; linarith only [Fdh, aX, Xb]))
  rw [← hd, abs_of_nonneg Fd0] at ep
  set p := (M.mul_rn F0 (M.sub_rn U L)).val with hp
  have p0 : 0 ≤ p := by
    rw [hp, mul_rn_val M fp]; exact rn_nonneg M (by rw [← hd]; exact Fd0)
  have uFd : u * (F0.val * d) ≤ F0.val * d / 1000 := by
    have := mul_le_mul_of_nonneg_right u1 Fd0
    linarith only [this]
  have pl : F0.val * d - u * (F0.val * d) - etaMin / 2 ≤ p := by linarith only [(abs_le.1 ep).1]
  have ph : p ≤ 18 * a := by linarith only [(abs_le.1 ep).2, uFd, Fdh, etaa, a0]
  obtain ⟨fq, eq⟩ := half fp (by rw [← hp, abs_of_nonneg p0]; linarith only [ph, aX, Xb])
  rw [← hp, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p / 2)] at eq
  set q := (M.div_rn (M.mul_rn F0 (M.sub_rn U L)) (lit M 2)).val with hq
  have q0 : 0 ≤ q := by
    rw [hq, div_rn_val M fp two.1 fq, two.2]; exact rn_nonneg M (by rw [← hp]; positivity)
  have up2 : u * (p / 2) ≤ p / 2 / 1000 := by
    have := mul_le_mul_of_nonneg_right u1 (show 0 ≤ p / 2 by positivity)
    linarith only [this]
  have ql : p / 2 - u * (p / 2) - etaMin / 2 ≤ q := by linarith only [(abs_le.1 eq).1]
  have qh : q ≤ 10 * a := by linarith only [(abs_le.1 eq).2, up2, ph, etaa, a0]
  have qU0 : 0 ≤ q * (cells.budgets.UP M).val := mul_nonneg q0 (le_trans zero_le_one UP1)
  have qUh : q * (cells.budgets.UP M).val ≤ 11 * a :=
    (mul_le_mul qh UP2 (le_trans zero_le_one UP1) (by positivity)).trans (by linarith only [a0])
  obtain ⟨fr, er⟩ := fin_mul M fq fUP (small (by rw [← hq, abs_of_nonneg qU0]; linarith only [qUh, aX, Xb]))
  rw [← hq, abs_of_nonneg qU0] at er
  set rr := (M.mul_rn (M.div_rn (M.mul_rn F0 (M.sub_rn U L)) (lit M 2)) (cells.budgets.UP M)).val with hrr
  have rr0 : 0 ≤ rr := by
    rw [hrr, mul_rn_val M fr]; exact rn_nonneg M (by rw [← hq]; exact qU0)
  have rrh : rr ≤ 12 * a := by
    have h := mul_le_mul_of_nonneg_right u1 qU0
    linarith only [(abs_le.1 er).2, h, qUh, etaa, a0]
  have rrl : F0.val * D / 2 - 3 * etaMin ≤ rr := by
    have FD0 : 0 ≤ F0.val * D := mul_nonneg F00 D0
    have s1 : (1 - u) * (F0.val * D) ≤ F0.val * d := by
      have h := mul_le_mul_of_nonneg_left dl F00
      have e : (1 - u) * (F0.val * D) = F0.val * (D - u * D) := by ring
      linarith only [h, e]
    have s2 : (1 - u) * ((1 - u) * (F0.val * D)) - etaMin / 2 ≤ p := by
      have h := mul_le_mul_of_nonneg_left s1 v0
      have e : (1 - u) * (F0.val * d) = F0.val * d - u * (F0.val * d) := by ring
      linarith only [h, e, pl]
    have s3 : (1 - u) * (((1 - u) * ((1 - u) * (F0.val * D)) - etaMin / 2) / 2) - etaMin / 2 ≤ q := by
      have h := mul_le_mul_of_nonneg_left (show ((1 - u) * ((1 - u) * (F0.val * D)) - etaMin / 2) / 2 ≤ p / 2 by
        linarith only [s2]) v0
      have e : (1 - u) * (p / 2) = p / 2 - u * (p / 2) := by ring
      linarith only [h, e, ql]
    have s4 : (1 - u) * (q * (cells.budgets.UP M).val) - etaMin / 2 ≤ rr := by
      have e : (1 - u) * (q * (cells.budgets.UP M).val) =
          q * (cells.budgets.UP M).val - u * (q * (cells.budgets.UP M).val) := by ring
      linarith only [(abs_le.1 er).1, e]
    have UP0 : 0 ≤ (cells.budgets.UP M).val := le_trans zero_le_one UP1
    have s5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s3 UP0) v0
    have e : (1 - u) * (((1 - u) * (((1 - u) * ((1 - u) * (F0.val * D)) - etaMin / 2) / 2) - etaMin / 2) *
        (cells.budgets.UP M).val) =
        ((1 - u) * (1 - u) * (1 - u) * (1 - u) * (1 + 9008 * u)) * (F0.val * D) / 2 -
          (((1 - u) * (1 - u) * (1 + 9008 * u)) / 4 + ((1 - u) * (1 + 9008 * u)) / 2) * etaMin := by
      rw [UPv]; ring
    have k1 : (1 : ℝ) ≤ (1 - u) * (1 - u) * (1 - u) * (1 - u) * (1 + 9008 * u) := by rw [u_eq]; norm_num
    have k2 : ((1 - u) * (1 - u) * (1 + 9008 * u)) / 4 + ((1 - u) * (1 + 9008 * u)) / 2 ≤ 2 := by
      rw [u_eq]; norm_num
    have h1 := mul_le_mul_of_nonneg_right k1 FD0
    have h2 := mul_le_mul_of_nonneg_right k2 eta0
    linarith only [s4, s5, e, h1, h2, eta0]
  have am : |m| ≤ a := by
    have h1 := abs_sub_abs_le_abs_sub m ((M.add_rn U L).val / 2)
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
    linarith only [h1, em', ax, ua, etaa, a0]
  have mr : |m + rr| ≤ 13 * a :=
    (abs_add_le _ _).trans (by rw [abs_of_nonneg rr0]; linarith only [am, rrh])
  obtain ⟨ft, -, et⟩ := fin_add M fm fr (small (by rw [← hm, ← hrr]; linarith only [mr, aX, Xb]))
  rw [← hm, ← hrr] at et
  set t := (M.add_rn (M.div_rn (M.add_rn U L) (lit M 2))
    (M.mul_rn (M.div_rn (M.mul_rn F0 (M.sub_rn U L)) (lit M 2)) (cells.budgets.UP M))).val with ht
  have et' : |t - (m + rr)| ≤ 13 * (u * a) := by
    have h := mul_le_mul_of_nonneg_left mr u0
    have e : u * (13 * a) = 13 * (u * a) := by ring
    linarith only [et, h, e]
  -- the last term
  have aU : |U.abs.val| = |U.val| := by rw [val_abs, abs_abs]
  have aL : |L.abs.val| = |L.val| := by rw [val_abs, abs_abs]
  have sa : U.abs.val + L.abs.val = a := by rw [val_abs, val_abs]
  obtain ⟨fy, -, ey⟩ := fin_add M (isFin_abs_iff.2 fU) (isFin_abs_iff.2 fL)
    (small (by rw [sa, abs_of_nonneg a0]; linarith only [aX, Xb]))
  rw [sa, abs_of_nonneg a0] at ey
  set y := (M.add_rn U.abs L.abs).val with hy
  have yl : a - a / 1000 ≤ y := by linarith only [(abs_le.1 ey).1, ua]
  have yh : y ≤ a + a / 1000 := by linarith only [(abs_le.1 ey).2, ua]
  have y0 : 0 ≤ y := by linarith only [yl, a0]
  have c13 := fin_lit M (x := 1 / 10 ^ 13) (by positivity)
    (le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (one_le_pow₀
      (one_le_pow₀ (by norm_num))))
  set c := (lit M (1 / 10 ^ 13)).val with hc
  have eta13 : etaMin ≤ 1 / 10 ^ 16 := eta.trans (by norm_num)
  have cl : 99 / 100 * (1 / 10 ^ 13) ≤ c := by
    refine le_trans ?_ c13.2.2.1
    have h := mul_le_mul_of_nonneg_right (show (999 / 1000 : ℝ) ≤ 1 - u by linarith only [u1])
      (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 13)
    have : (99 / 100 : ℝ) * (1 / 10 ^ 13) ≤ 999 / 1000 * (1 / 10 ^ 13) - 1 / 10 ^ 16 / 2 := by norm_num
    linarith only [h, this, eta13]
  have ch : c ≤ 2 / 10 ^ 13 := by
    refine c13.2.2.2.1.trans ?_
    have h := mul_le_mul_of_nonneg_right (show (1 + u : ℝ) ≤ 1001 / 1000 by linarith only [u1])
      (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 13)
    have : (1001 / 1000 : ℝ) * (1 / 10 ^ 13) + 1 / 10 ^ 16 / 2 ≤ 2 / 10 ^ 13 := by norm_num
    linarith only [h, this, eta13]
  have c0 : 0 ≤ c := c13.2.2.2.2
  have cy0 : 0 ≤ c * y := mul_nonneg c0 y0
  have c1 : c ≤ 1 / 1000 := ch.trans (by norm_num)
  have cyh : c * y ≤ a / 500 := by
    refine (mul_le_mul c1 yh y0 (by norm_num)).trans (by linarith only [a0])
  obtain ⟨fe, ee⟩ := fin_mul M c13.1 fy (small (by rw [← hc, ← hy, abs_of_nonneg cy0]; linarith only [cyh, aX, Xb]))
  rw [← hc, ← hy, abs_of_nonneg cy0] at ee
  set e := (M.mul_rn (lit M (1 / 10 ^ 13)) (M.add_rn U.abs L.abs)).val with he
  have cya : 97 / 100 * (1 / 10 ^ 13) * a ≤ c * y := by
    have h := mul_le_mul cl (show 99 / 100 * a ≤ y by linarith only [yl, a0]) (by positivity) c0
    have e' : 99 / 100 * (1 / 10 ^ 13) * (99 / 100 * a) = 9801 / 10000 * (1 / 10 ^ 13) * a := by ring
    have h' := mul_le_mul_of_nonneg_right
      (show (97 / 100 : ℝ) * (1 / 10 ^ 13) ≤ 9801 / 10000 * (1 / 10 ^ 13) by norm_num) a0
    linarith only [h, e', h']
  have ucy : u * (c * y) ≤ c * y / 1000 := by
    have := mul_le_mul_of_nonneg_right u1 cy0
    linarith only [this]
  have el : 96 / 100 * (1 / 10 ^ 13) * a - etaMin / 2 ≤ e := by
    have h1 := (abs_le.1 ee).1
    have h2 : 96 / 100 * (1 / 10 ^ 13) * a ≤ 999 / 1000 * (97 / 100 * (1 / 10 ^ 13) * a) := by
      have h := mul_le_mul_of_nonneg_right
        (show (96 / 100 : ℝ) * (1 / 10 ^ 13) ≤ 999 / 1000 * (97 / 100 * (1 / 10 ^ 13)) by norm_num) a0
      have e' : 999 / 1000 * (97 / 100 * (1 / 10 ^ 13)) * a = 999 / 1000 * (97 / 100 * (1 / 10 ^ 13) * a) := by ring
      linarith only [h, e']
    linarith only [h1, h2, ucy, cya]
  have eh : e ≤ a / 100 := by linarith only [(abs_le.1 ee).2, ucy, cyh, etaa, a0]
  have e0 : 0 ≤ e := by
    rw [he, mul_rn_val M fe]; exact rn_nonneg M (by rw [← hc, ← hy]; exact cy0)
  have at' : |t + e| ≤ 15 * a := by
    have h1 := abs_sub_abs_le_abs_sub t (m + rr)
    have h2 := abs_add_le t e
    rw [abs_of_nonneg e0] at h2
    linarith only [h1, h2, et', mr, ua, eh, a0]
  obtain ⟨fs, -, es⟩ := fin_add M ft fe (small (by rw [← ht, ← he]; linarith only [at', aX, Xb]))
  rw [← ht, ← he] at es
  refine ⟨fs, ?_⟩
  change _ ≤ (M.add_rn (M.add_rn (M.div_rn (M.add_rn U L) (lit M 2))
    (M.mul_rn (M.div_rn (M.mul_rn F0 (M.sub_rn U L)) (lit M 2)) (cells.budgets.UP M)))
    (M.mul_rn (lit M (1 / 10 ^ 13)) (M.add_rn U.abs L.abs))).val
  set s := (M.add_rn (M.add_rn (M.div_rn (M.add_rn U L) (lit M 2))
    (M.mul_rn (M.div_rn (M.mul_rn F0 (M.sub_rn U L)) (lit M 2)) (cells.budgets.UP M)))
    (M.mul_rn (lit M (1 / 10 ^ 13)) (M.add_rn U.abs L.abs))).val with hs
  have es' : |s - (t + e)| ≤ 15 * (u * a) := by
    have h := mul_le_mul_of_nonneg_left at' u0
    have e' : u * (15 * a) = 15 * (u * a) := by ring
    linarith only [es, h, e']
  have ml : (U.val + L.val) / 2 - 2 * (u * a) - etaMin ≤ m := by
    linarith only [(abs_le.1 em').1, (abs_le.1 ex').1, mul_nonneg u0 a0, eta0]
  have room : 50 * (u * a) + 5 * etaMin ≤ 96 / 100 * (1 / 10 ^ 13) * a := by
    have h := mul_le_mul_of_nonneg_right
      (show 50 * u + 5 / 1000000 * (1 / 10 ^ 9) ≤ 96 / 100 * (1 / 10 ^ 13) by rw [u_eq]; norm_num) a0
    have eta9 : etaMin ≤ a * (1 / 10 ^ 15) := by
      have : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 105 * (1 / 10 ^ 15) := by norm_num
      have h' := mul_le_mul_of_nonneg_right a105 (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 15)
      linarith only [eta, this, h']
    have e1 : (50 * u + 5 / 1000000 * (1 / 10 ^ 9)) * a = 50 * (u * a) + 5 * (a * (1 / 10 ^ 15)) := by
      norm_num; ring
    linarith only [h, eta9, e1]
  have e2 : F0.val * (U.val - L.val) / 2 = F0.val * D / 2 := by rw [hD]
  linarith only [(abs_le.1 es').1, (abs_le.1 et').1, ml, rrl, el, room, e2, mul_nonneg u0 a0, eta0]

/-! ### `sup` and `sup_complex` -/

/-- An entry of a tensor that counts as not zero (a "not a number" does). -/
def nonzero (z : ComplexF) : Prop := ¬ (z.1.IsFin ∧ z.1.val = 0 ∧ z.2.IsFin ∧ z.2.val = 0)

/-- `a == b` of two doubles: the same finite number or the same infinity. A "not a number" equals nothing. The model
has one zero. -/
def feq (a b : Float64Val) : Prop := a = b ∧ a ≠ .nan

/-- The test `a == b.conj()` of one entry. Equal infinities pass it, as in the program. -/
def conjugates (a b : ComplexF) : Prop := feq a.1 b.1 ∧ feq a.2 b.2.neg

/-- A complex number times a real one, part by part. -/
noncomputable def timesReal (M : ArithModel) (w : ℝ) (z : ComplexF) : ComplexF :=
  (M.mul_rn (lit M w) z.1, M.mul_rn (lit M w) z.2)

/-- The weight of a label of the upper half. -/
noncomputable def weight (a : ℤ × ℤ) : ℝ := if a = 0 then 1 else 2

/-- The largest `|n|` of the labels. -/
def labelMax {K : ℕ} (f : Fin K → ℤ) : ℕ := Finset.univ.sup fun h => (f h).natAbs

/-- `max(1, 2 * oversampling * n)`. -/
def angleCount (os n : ℕ) : ℕ := max 1 (2 * os * n)

open Classical in
/-- Lines 238-239: the labels of the upper half with a nonzero coefficient, sorted by `l` (the sort of Python is
stable, as `mergeSort` is). -/
noncomputable def upperList {K nc D E : ℕ} (H : Fin K → ℤ × ℤ) (C : Fin K → Fin nc → Fin D → Fin E → ComplexF) :
    List (Fin K) :=
  ((List.finRange K).filter fun i => decide (upperLabel (H i) ∧ ∃ c a b, nonzero (C i c a b))).mergeSort
    fun i j => decide ((H i).2 ≤ (H j).2)

/-- Lines 240-242: the doubled coefficients of the list. -/
noncomputable def weighted (M : ArithModel) {K nc D E : ℕ} (H : Fin K → ℤ × ℤ)
    (C : Fin K → Fin nc → Fin D → Fin E → ComplexF) :
    Fin (upperList H C).length → Fin nc → Fin D → Fin E → ComplexF :=
  fun h c a b => timesReal M (weight (H ((upperList H C).get h))) (C ((upperList H C).get h) c a b)

open Classical in
/-- `CellSuprema.sup`, lines 229-254. `legendre_r`, `legendre_z`, `F0` are what `__init__` left; `shape` is `.symmetric`
for `kind='max'`. `table` is `BALLS.table` for the roots of unity. The fault word is read after the call of
`sampled_bound`. -/
noncomputable def CellSuprema.sup (M : ArithModel) (table : (N : ℕ) → TableCall (Fin N × Fin 2)) {d os K D : ℕ}
    (legendre_r : BallMat .real (os * (d + 2)) (d + 3)) (legendre_z : BallMat .real (os * (d + 2)) (d + 1))
    (F0 : Float64Val) (H : Fin K → ℤ × ℤ) (shape : Shape) (hD : D ≤ d + 3)
    (C : Fin K → Fin shape.nc → Fin D → Fin (d + 1) → ComplexF) : Prog Float64Val :=
  if ∀ h c a b, ¬ nonzero (C h c a b) then pure float64Zero
  else do
    Prog.require (∀ i, ∃ j, H j = -H i)
    Prog.require (∀ i j, H j = -H i → ∀ c a b, conjugates (C j c a b) (C i c a b))
    Prog.require (shape = .symmetric → ∀ i (r s : Fin 3) (c c' : Fin shape.nc), c.val = 3 * r.val + s.val →
      c'.val = 3 * s.val + r.val → ∀ a b, feq (C i c a b).1 (C i c' a b).1 ∧ feq (C i c a b).2 (C i c' a b).2)
    let V ← CellSuprema.values_at_nodes legendre_r legendre_z hD (weighted M H C)
    let out ← sampled_bound M table (nodeValues shape false V.val (fun h => H ((upperList H C).get h))
      (angleCount os (labelMax fun h => (H h).1)) (angleCount os (labelMax fun h => (H h).2)))
    Prog.require (V.fault = false)
    pure (if shape = .symmetric then maxForm M F0 out.1 out.2
      else M.mul_rn (M.mul_rn out.1 F0) (cells.budgets.UP M))

open Classical in
/-- Lines 258-259: the labels with this `l` and a nonzero coefficient. -/
noncomputable def complexList {K nc D E : ℕ} (H : Fin K → ℤ × ℤ) (C : Fin K → Fin nc → Fin D → Fin E → ComplexF)
    (l : ℤ) : List (Fin K) :=
  (List.finRange K).filter fun i => decide ((H i).2 = l ∧ ∃ c a b, nonzero (C i c a b))

open Classical in
/-- `CellSuprema.sup_complex`, lines 256-269. -/
noncomputable def CellSuprema.sup_complex (M : ArithModel) (table : (N : ℕ) → TableCall (Fin N × Fin 2))
    {d os K : ℕ} (legendre_r : BallMat .real (os * (d + 2)) (d + 3))
    (legendre_z : BallMat .real (os * (d + 2)) (d + 1)) (F0 : Float64Val) (H : Fin K → ℤ × ℤ) (shape : Shape)
    (C : Fin K → Fin shape.nc → Fin (d + 1) → Fin (d + 1) → ComplexF) (l : ℤ) : Prog Float64Val :=
  if ∀ h, (H h).2 = l → ∀ c a b, ¬ nonzero (C h c a b) then pure float64Zero
  else do
    let V ← CellSuprema.values_at_nodes legendre_r legendre_z (show d + 1 ≤ d + 3 by omega)
      (fun h => C ((complexList H C l).get h))
    let out ← sampled_bound M table (nodeValues shape true V.val (fun h => ((H ((complexList H C l).get h)).1, 0))
      (angleCount os (labelMax fun h => (H h).1)) 1)
    Prog.require (V.fault = false)
    pure (M.mul_rn (M.mul_rn out.1 F0) (cells.budgets.UP M))

end cells.suprema

#print axioms cells.suprema.roots_of_unity.contract
#print axioms cells.suprema.roots_of_unity.exists_result
#print axioms cells.suprema.CellSuprema.__init__.contract
#print axioms cells.suprema.CellSuprema.__init__.exists_example
#print axioms cells.suprema.sampled_bound.moderate_of_finite_error
#print axioms cells.suprema.sampled_bound.exists_error
#print axioms cells.suprema.sampled_bound.contract
#print axioms cells.suprema.sampled_bound.exists_example
#print axioms cells.suprema.CellSuprema.values_at_nodes.contract
#print axioms cells.suprema.NodeCalls.backend
#print axioms cells.suprema.NodeCalls.anyResult_total
