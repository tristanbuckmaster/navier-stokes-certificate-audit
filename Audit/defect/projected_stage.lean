import Audit.Common.Library
import Audit.defect.ProjectedFloat

/-!
# `defect/projected_stage.py`: the raised weight of a cell, and the merge

Page: `projected_stage.md`. In `_cells` only one step rounds. In `_merge` the numbers `x_pi` and `R_rows` are raised
and written as decimal texts; `tau` is an exact product. No supporting theorem is used; the proofs are direct.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace defect.projected_stage

/-- `_cells`, one step: line 43 alone, the raised weight `RN(f (1 + 2^-22))` of one cell with the weight `f`. -/
noncomputable def _cells (M : ArithModel) (f : Float64Val) : Float64Val :=
  M.mul_rn f (lit M (1 + 2 ^ (-22 : ℤ)))

/-- `f` is finite and positive: tests of lines 36-37. The range `2^-1022 ≤ f ≤ 1` is supplied by
`checks/data_conditions.py:1617` and `count/count.py:143` (page, `_cells`). -/
theorem _cells.contract (M : ArithModel) {f : Float64Val} (finite : f.IsFin) (positive : 0 < f.val) :
    _cells M f = lit M (f.val * (1 + 2 ^ (-22 : ℤ))) ∧
    Float64Val.le f (_cells M f) ∧
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ f.val → f.val ≤ 1 →
      (_cells M f).IsFin ∧ (1 - u) * (1 + 2 ^ (-22 : ℤ)) * f.val ≤ (_cells M f).val) := by
  set c : ℝ := 1 + 2 ^ (-22 : ℤ) with hc
  have c1 : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have c2 : c ≤ 2 := by rw [hc]; norm_num
  have exact_c : M.rn c = c := by
    have e : c = (((2 ^ 22 + 1 : ℤ)) : ℝ) * (2 : ℝ) ^ (-22 : ℤ) := by rw [hc]; norm_num
    rw [e]
    exact rn_of_unbounded M (isFloat64Unbounded_dyadic (by norm_num) (by norm_num))
  obtain ⟨cf, cv⟩ := lit_val M (x := c) (by
    rw [abs_of_nonneg (by linarith)]; exact c2.trans two_le_omegaMax)
  have eq : _cells M f = lit M (f.val * c) := by
    rw [_cells, ← hc, mul_rn_finite M finite cf, cv, exact_c]; rfl
  have le : f.val ≤ f.val * c := le_mul_of_one_le_right positive.le c1
  refine ⟨eq, ?_, fun low high => ?_⟩
  · have up : f.val ≤ M.rn (f.val * c) := le_rn_of_le M (isFloat64Unbounded_val finite) le
    have pos : 0 < f.val * c := lt_of_lt_of_le positive le
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin finite
    rw [eq]
    unfold lit roundRNVal
    split_ifs
    · exact up
    · trivial
  · have top : |f.val * c| ≤ omegaMax := by
      rw [abs_of_nonneg (le_trans positive.le le)]
      exact le_trans (mul_le_mul high c2 (by linarith) zero_le_one) (by simpa using two_le_omegaMax)
    obtain ⟨h1, h2⟩ := lit_val M top
    rw [eq]
    refine ⟨h1, ?_⟩
    have er := (abs_le.1 (rn_rel_err_pos M (low.trans le))).1
    rw [h2]
    linarith

/-- The assumptions can be met. -/
example (M : ArithModel) : ∃ f : Float64Val, f.IsFin ∧ 0 < f.val ∧ (_cells M f).IsFin := by
  refine ⟨float64One, isFin_float64One, by rw [val_float64One]; norm_num, ?_⟩
  refine ((_cells.contract M isFin_float64One (by rw [val_float64One]; norm_num)).2.2 ?_
    (by rw [val_float64One])).1
  rw [val_float64One]
  exact le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ 0 by norm_num)) (by norm_num)

/-! ### `_merge` -/

/-- Lines 104-121, the steps that compute. Inputs: `X` is `xN` of `projected_bound`; `ρ1`, `z1` are the outer sides
of the boxes of the cells; `nodes p K` is the number of nodes of part `p` on cell `K`; `T` is the table `T_l`, `f` the
weights of the cells. The four outputs are `x_pi`, `R_rows`, `tau` and `tl`, as exact numbers.

`hypot` is NumPy's, with a relative error of at most `9000 u`. A text with 18 digits is a number within `10^-17`
relatively; the text of `repr` is a number that rounds back to the same double (`Assumptions.md`, N7 and section 6).
Loading the parts, `require_same_inputs`, `projected_bound` and the records that are only copied are not here. -/
noncomputable def _merge {ι Λ : Type} [Fintype ι] [Nonempty ι] [Fintype Λ] [Nonempty Λ] (M : ArithModel)
    (X : Float64Val) (ρ1 z1 : ι → Float64Val) (nodes : Fin 8 → ι → ℕ) (T : Λ → Float64Val) (f : ι → Float64Val) :
    Prog (ℝ × ℝ × ℝ × (Λ → ℝ)) := do
  Prog.require (∀ K, ∑ p, nodes p K ≤ 10 ^ 9)
  Prog.require (X.IsFin ∧ 0 ≤ X.val)
  let v := M.mul_rn X (M.add_rn float64One (lit M (1 / 10 ^ 15)))
  Prog.require v.IsFin
  let x_pi ← Prog.any fun d : ℝ => |d - v.val| ≤ |v.val| / 10 ^ 17
  let h ← Prog.each fun K => Lib.rel True (9000 * u) (Real.sqrt ((ρ1 K).val ^ 2 + (z1 K).val ^ 2))
  let hmax ← Prog.any fun m : Float64Val => (∃ K, m = h K) ∧ ∀ K, (h K).val ≤ m.val
  let R := M.mul_rn hmax (M.add_rn float64One (lit M (1 / 10 ^ 12)))
  Prog.require R.IsFin
  let R_rows ← Prog.any fun d : ℝ => M.rn d = R.val
  let tl ← Prog.each fun l => Prog.any fun d : ℝ => M.rn d = (T l).val
  pure (x_pi, R_rows,
    Finset.univ.sup' Finset.univ_nonempty (fun l => (T l).val)
      * Finset.univ.sup' Finset.univ_nonempty (fun K => (f K).val), tl)

/-- A decimal that rounds to a normal double `T` differs from `T` by at most a relative `u`. -/
private lemma text_close (M : ArithModel) {T d : ℝ} (hT : IsFloat64Unbounded T)
    (low : (2 : ℝ) ^ (-1022 : ℤ) ≤ T) (e : M.rn d = T) : |d - T| ≤ u * T := by
  have T0 : 0 < T := lt_of_lt_of_le (zpow_pos two_pos _) low
  obtain ⟨k, k1, k2⟩ := exists_mem_Ico_zpow (x := T) (y := (2 : ℝ)) T0 one_lt_two
  have kl : -1022 ≤ k := by
    have h := low.trans_lt k2
    have := (zpow_lt_zpow_iff_right₀ one_lt_two).1 h
    omega
  obtain ⟨n, hn⟩ := defect.projected.Rel.grid hT (k := k) (by rwa [abs_of_pos T0])
  set g : ℝ := (2 : ℝ) ^ (k - 52) with hg
  have g0 : 0 < g := zpow_pos two_pos _
  have gk : (2 : ℝ) ^ k = (2 : ℝ) ^ (52 : ℤ) * g := by
    rw [hg, ← zpow_add₀ two_ne_zero]
    congr 1
    omega
  have gk1 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (53 : ℤ) * g := by
    rw [hg, ← zpow_add₀ two_ne_zero]
    congr 1
    omega
  have nlo : (2 : ℤ) ^ 52 ≤ n := by
    have h : (2 : ℝ) ^ (52 : ℤ) * g ≤ (n : ℝ) * g := by
      rw [← gk, ← hn]
      exact k1
    have := le_of_mul_le_mul_right h g0
    exact_mod_cast this
  have nhi : n < 2 ^ 53 := by
    have h : (n : ℝ) * g < (2 : ℝ) ^ (53 : ℤ) * g := by
      rw [← gk1, ← hn]
      exact k2
    have := lt_of_mul_lt_mul_right h g0.le
    exact_mod_cast this
  have nb : ∀ j : ℤ, 0 ≤ j → j ≤ 2 ^ 53 → IsFloat64Unbounded ((j : ℝ) * g) := by
    intro j j0 j1
    rcases lt_or_eq_of_le j1 with h | h
    · exact ⟨j, k - 52, by rw [abs_of_nonneg j0]; omega, by omega, rfl⟩
    · refine ⟨2 ^ 52, k - 51, by norm_num, by omega, ?_⟩
      rw [h, hg, show k - 51 = k - 52 + 1 by omega, zpow_add_one₀ two_ne_zero]
      push_cast
      ring
  have near : ∀ y, IsFloat64Unbounded y → |T - d| ≤ |y - d| := by
    intro y hy
    have h := M.rn_nearest d y hy
    rwa [e] at h
  have up : d - T ≤ g / 2 := by
    by_contra c
    have h := near (((n + 1 : ℤ) : ℝ) * g) (nb _ (by omega) (by omega))
    have e1 : ((n + 1 : ℤ) : ℝ) * g = T + g := by
      rw [hn]
      push_cast
      ring
    rw [e1] at h
    have c' := not_le.1 c
    have a1 : |T - d| = d - T := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith)
    have a2 : |T + g - d| < d - T := by
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [a1] at h
    exact absurd (h.trans_lt a2) (lt_irrefl _)
  have down : T - d ≤ g / 2 := by
    by_contra c
    have h := near (((n - 1 : ℤ) : ℝ) * g) (nb _ (by omega) (by omega))
    have e1 : ((n - 1 : ℤ) : ℝ) * g = T - g := by
      rw [hn]
      push_cast
      ring
    rw [e1] at h
    have c' := not_le.1 c
    have a1 : |T - d| = T - d := abs_of_nonneg (by linarith)
    have a2 : |T - g - d| < T - d := by
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [a1] at h
    exact absurd (h.trans_lt a2) (lt_irrefl _)
  have half : g / 2 ≤ u * T := by
    have h : g / 2 = u * (2 : ℝ) ^ k := by
      have ue : u * (2 : ℝ) ^ (52 : ℤ) = 1 / 2 := by
        rw [u_eq, ← zpow_add₀ two_ne_zero]
        norm_num
      rw [gk, ← mul_assoc, ue]
      ring
    rw [h]
    exact mul_le_mul_of_nonneg_left k1 u_nonneg
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- `1 + 10^-15` as the program rounds it is at least `1 + 10 u`. -/
private lemma factor_x (M : ArithModel) :
    (M.add_rn float64One (lit M (1 / 10 ^ 15))).IsFin ∧
    1 + 10 * u ≤ (M.add_rn float64One (lit M (1 / 10 ^ 15))).val ∧
    (M.add_rn float64One (lit M (1 / 10 ^ 15))).val ≤ 2 := by
  have hu := u_nonneg
  have um : u ≤ 1 / 1000 := le_trans u_le (by norm_num)
  have small : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 15 := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -60)) ?_
    norm_num
  have om : |(1 : ℝ) / 10 ^ 15| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
    norm_num
  obtain ⟨ef, ev⟩ := lit_val M om
  set e := M.rn (1 / 10 ^ 15) with he
  have el : (1 - u) * (1 / 10 ^ 15) ≤ e := rn_ge_of_normal M small
  have eu : e ≤ (1 + u) * (1 / 10 ^ 15) := rn_le_of_normal M small
  have ten : 9 * u ≤ 1 / 10 ^ 15 ∧ (1 : ℝ) / 10 ^ 15 ≤ 10 * u := by
    rw [u_eq]
    norm_num
  have f1 : IsFloat64Unbounded (1 : ℝ) := by
    refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
    simp
  have fe : IsFloat64Unbounded e := M.rn_mem _
  have e0 : 0 ≤ e := rn_nonneg M (by positivity)
  have eb : e ≤ 1 / 2 := by
    refine eu.trans ?_
    have h : 1 + u ≤ 2 := by linarith only [um]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    norm_num
  have om1 : |1 + e| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith only [e0])]
    exact le_trans (by linarith only [eb]) two_le_omegaMax
  obtain ⟨sf, sv⟩ := lit_val M om1
  have sum : M.add_rn float64One (lit M (1 / 10 ^ 15)) = lit M (1 + e) := by
    rw [add_rn_finite M isFin_float64One ef, val_float64One, ev]
    rfl
  rw [sum, sv]
  set F := M.rn (1 + e) with hF
  have low : (1 - u) * (1 + e) ≤ F := rn_add_ge M f1 fe (by linarith only [e0])
  have two : F ≤ 2 := rn_le_of_le M (f := 2)
    ⟨2, 0, by norm_num, by norm_num, by simp⟩ (by linarith only [eb])
  have key : 1 + 8 * u < (1 - u) * (1 + (1 - u) * (1 / 10 ^ 15)) := by
    rw [u_eq]
    norm_num
  have F8 : 1 + 8 * u < F := by
    refine key.trans_le (le_trans ?_ low)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl el) (by linarith only [um])
  have F1 : 1 ≤ F := le_trans (by linarith only [hu]) F8.le
  -- `F` is a double `>= 1`, so a multiple of `2 u`
  have F10 : 1 + 10 * u ≤ F := by
    obtain ⟨n, hn⟩ := defect.projected.Rel.grid (M.rn_mem (1 + e)) (k := 0) (by
      rw [zpow_zero]
      exact F1.trans (le_abs_self _))
    rw [← hF, zero_sub] at hn
    have two_u : (2 : ℝ) ^ (-52 : ℤ) = 2 * u := by
      rw [u_eq, show (-52 : ℤ) = 1 + -53 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    have one : (1 : ℝ) = ((2 ^ 52 : ℤ) : ℝ) * (2 * u) := by
      rw [← two_u]
      norm_num
    rw [two_u] at hn
    have u0 : 0 < u := u_pos
    have at_ : ∀ j : ℤ, ((2 ^ 52 + j : ℤ) : ℝ) * (2 * u) = 1 + 2 * (j : ℝ) * u := by
      intro j
      rw [Int.cast_add, add_mul, ← one]
      ring
    have gt : (((2 ^ 52 + 4 : ℤ)) : ℝ) * (2 * u) < (n : ℝ) * (2 * u) := by
      rw [← hn, at_]
      refine lt_of_le_of_lt (le_of_eq ?_) F8
      push_cast
      ring
    have n4 : (2 : ℤ) ^ 52 + 4 < n := by
      have := lt_of_mul_lt_mul_right gt (by positivity : (0 : ℝ) ≤ 2 * u)
      exact_mod_cast this
    have n5 : (2 : ℤ) ^ 52 + 5 ≤ n := by omega
    have le : (((2 ^ 52 + 5 : ℤ)) : ℝ) * (2 * u) ≤ (n : ℝ) * (2 * u) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast n5) (by positivity)
    rw [at_, ← hn] at le
    refine le_trans (le_of_eq ?_) le
    push_cast
    ring
  exact ⟨sf, F10, two⟩

/-- `1 + 10^-12` as the program rounds it is at least `1 + 9006 u`. -/
private lemma factor_R (M : ArithModel) :
    (M.add_rn float64One (lit M (1 / 10 ^ 12))).IsFin ∧
    1 + 9006 * u ≤ (M.add_rn float64One (lit M (1 / 10 ^ 12))).val ∧
    (M.add_rn float64One (lit M (1 / 10 ^ 12))).val ≤ 2 := by
  have hu := u_nonneg
  have um : u ≤ 1 / 1000 := le_trans u_le (by norm_num)
  have small : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 12 := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -60)) ?_
    norm_num
  have om : |(1 : ℝ) / 10 ^ 12| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
    norm_num
  obtain ⟨ef, ev⟩ := lit_val M om
  set e := M.rn (1 / 10 ^ 12) with he
  have el : (1 - u) * (1 / 10 ^ 12) ≤ e := rn_ge_of_normal M small
  have eu : e ≤ (1 + u) * (1 / 10 ^ 12) := rn_le_of_normal M small
  have f1 : IsFloat64Unbounded (1 : ℝ) := by
    refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
    simp
  have fe : IsFloat64Unbounded e := M.rn_mem _
  have e0 : 0 ≤ e := rn_nonneg M (by positivity)
  have eb : e ≤ 1 / 2 := by
    refine eu.trans ?_
    have h : 1 + u ≤ 2 := by linarith only [um]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    norm_num
  have om1 : |1 + e| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith only [e0])]
    exact le_trans (by linarith only [eb]) two_le_omegaMax
  obtain ⟨sf, sv⟩ := lit_val M om1
  have sum : M.add_rn float64One (lit M (1 / 10 ^ 12)) = lit M (1 + e) := by
    rw [add_rn_finite M isFin_float64One ef, val_float64One, ev]
    rfl
  rw [sum, sv]
  have low : (1 - u) * (1 + e) ≤ M.rn (1 + e) := rn_add_ge M f1 fe (by linarith only [e0])
  have two : M.rn (1 + e) ≤ 2 := rn_le_of_le M (f := 2)
    ⟨2, 0, by norm_num, by norm_num, by simp⟩ (by linarith only [eb])
  have key : 1 + 9006 * u ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 12)) := by
    rw [u_eq]
    norm_num
  exact ⟨sf, key.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl el) (by linarith only [um])) low),
    two⟩

/-- `merge`. Hypotheses: the boxes (test `defect/projected.py:422-423`), the table `T_l` (normal doubles, nearest to
the exact row weights `τ_l`), the weights `f_K` (positive).

Conclusions, in the order of the page: the tests that passed; `x_pi`; the sum `S^π` against `S`; `R_rows`; `tau`;
`tl`. The second says `S^π ≤ x_pi + 1.1 a0 + 10^-320` **if** `S ≤ X + a0`, which is the contract of
`projected_bound` (`projected_bound.contract`, relative to its hypotheses). -/
theorem _merge.contract {ι Λ : Type} [Fintype ι] [Nonempty ι] [Fintype Λ] [Nonempty Λ] (M : ArithModel)
    {X : Float64Val} {ρ1 z1 : ι → Float64Val} {nodes : Fin 8 → ι → ℕ} {T : Λ → Float64Val} {f : ι → Float64Val}
    {τ : Λ → ℝ}
    (ρ_low : ∀ K, 1 ≤ (ρ1 K).val) (ρ_high : ∀ K, (ρ1 K).val ≤ 60000) (z_high : ∀ K, |(z1 K).val| ≤ 60000)
    (T_normal : ∀ l, (2 : ℝ) ^ (-1022 : ℤ) ≤ (T l).val) (T_fin : ∀ l, (T l).IsFin)
    (τ0 : ∀ l, 0 ≤ τ l) (T_near : ∀ l, (1 - u) * τ l ≤ (T l).val)
    (f_pos : ∀ K, 0 < (f K).val)
    {x_pi R_rows tau : ℝ} {tl : Λ → ℝ} (out : (x_pi, R_rows, tau, tl) ∈ _merge M X ρ1 z1 nodes T f) :
    ((∀ K, ∑ p, nodes p K ≤ 10 ^ 9) ∧ X.IsFin ∧ 0 ≤ X.val) ∧
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ X.val → (1 + 8 * u) * X.val ≤ x_pi) ∧
    (∀ (J : Type) [Fintype J] (lab : J → Λ) (c : J → ℝ) (a0 : ℝ), (∀ j, 0 ≤ c j) → 0 ≤ a0 →
      Real.sqrt (∑ j, (T (lab j)).val * c j) ≤ X.val + a0 →
      Real.sqrt (∑ j, τ (lab j) * c j) ≤ x_pi + 11 / 10 * a0 + 1 / 10 ^ 320) ∧
    (∀ K (ρ z : ℝ), 0 ≤ ρ → ρ ≤ (ρ1 K).val → 0 ≤ z → z ≤ (z1 K).val → Real.sqrt (ρ ^ 2 + z ^ 2) ≤ R_rows) ∧
    (tau = Finset.univ.sup' Finset.univ_nonempty (fun l => (T l).val)
        * Finset.univ.sup' Finset.univ_nonempty (fun K => (f K).val) ∧
      ∀ l K, (1 - u) * (τ l * (f K).val) ≤ tau) ∧
    (∀ l, |tl l - (T l).val| ≤ u * (T l).val) := by
  have hu := u_nonneg
  have um : u ≤ 1 / 1000 := le_trans u_le (by norm_num)
  unfold _merge at out
  simp only [Prog.mem_bind] at out
  obtain ⟨_, nod, _, ⟨Xf, X0⟩, _, vf, x, hx, h, hh, hm, ⟨hm_ex, hm_max⟩, _, Rf, R,
    hR, t, ht, last⟩ := out
  obtain ⟨e1, e2, e3, e4⟩ : x_pi = x ∧ R_rows = R ∧
      tau = Finset.univ.sup' Finset.univ_nonempty (fun l => (T l).val)
        * Finset.univ.sup' Finset.univ_nonempty (fun K => (f K).val) ∧ tl = t := by
    have e : (x_pi, R_rows, tau, tl) = (x, R,
        Finset.univ.sup' Finset.univ_nonempty (fun l => (T l).val)
          * Finset.univ.sup' Finset.univ_nonempty (fun K => (f K).val), t) := last
    simpa only [Prod.mk.injEq] using e
  subst e1 e2 e4
  -- `x_pi`
  obtain ⟨Ff, F10, F2⟩ := factor_x M
  set F := (M.add_rn float64One (lit M (1 / 10 ^ 15))) with hF
  have vv : (M.mul_rn X F).val = M.rn (X.val * F.val) := mul_rn_val M vf
  have F1 : 1 ≤ F.val := le_trans (by linarith only [hu]) F10
  have v0 : 0 ≤ (M.mul_rn X F).val := by
    rw [vv]
    exact rn_nonneg M (mul_nonneg X0 (le_trans zero_le_one F1))
  have xlow : (M.mul_rn X F).val * (1 - 1 / 10 ^ 17) ≤ x_pi := by
    have hx' : |x_pi - (M.mul_rn X F).val| ≤ |(M.mul_rn X F).val| / 10 ^ 17 := by
      exact hx
    have h1 := (abs_le.1 hx').1
    rw [abs_of_nonneg v0] at h1
    have e : (M.mul_rn X F).val * (1 - 1 / 10 ^ 17)
        = (M.mul_rn X F).val - (M.mul_rn X F).val / 10 ^ 17 := by ring
    rw [e]
    linarith only [h1]
  have c17 : (0 : ℝ) ≤ 1 - 1 / 10 ^ 17 := by norm_num
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ X.val → (1 + 8 * u) * X.val ≤ x_pi := by
    intro low
    refine le_trans ?_ xlow
    have p : X.val * (1 + 10 * u) ≤ X.val * F.val := mul_le_mul_of_nonneg_left F10 X0
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ X.val * F.val :=
      low.trans (le_mul_of_one_le_right X0 F1)
    have r := rn_ge_of_normal M n
    rw [vv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_trans
      (mul_le_mul_of_nonneg_left p (by linarith only [um])) r) c17)
    have num : 1 + 8 * u ≤ (1 - u) * (1 + 10 * u) * (1 - 1 / 10 ^ 17) := by
      rw [u_eq]
      norm_num
    refine (mul_le_mul_of_nonneg_right num X0).trans (le_of_eq ?_)
    ring
  have x0 : 0 ≤ x_pi := le_trans (mul_nonneg v0 c17) xlow
  refine ⟨⟨nod, Xf, X0⟩, big, ?_, ?_, ⟨e3, ?_⟩, ?_⟩
  · -- the sum with the exact row weights
    intro J _ lab c a0 c0 a00 S
    set A := ∑ j, (T (lab j)).val * c j with hA
    set B := ∑ j, τ (lab j) * c j with hB
    have B0 : 0 ≤ B := Finset.sum_nonneg fun j _ => mul_nonneg (τ0 _) (c0 j)
    have AB : (1 - u) * B ≤ A := by
      rw [hA, hB, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (T_near _) (c0 j)
    have num : (1 : ℝ) ≤ (1 - u) * (1 + 51 / 100 * u) ^ 2 := by
      rw [u_eq]
      norm_num
    have root : Real.sqrt B ≤ (1 + 51 / 100 * u) * Real.sqrt A := by
      have k0 : 0 ≤ 1 + 51 / 100 * u := by positivity
      have h1 : B ≤ (1 + 51 / 100 * u) ^ 2 * A := by
        calc B = 1 * B := (one_mul B).symm
          _ ≤ ((1 - u) * (1 + 51 / 100 * u) ^ 2) * B := mul_le_mul_of_nonneg_right num B0
          _ = (1 + 51 / 100 * u) ^ 2 * ((1 - u) * B) := by ring
          _ ≤ (1 + 51 / 100 * u) ^ 2 * A := mul_le_mul_of_nonneg_left AB (sq_nonneg _)
      refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k0]
    have k0 : 0 ≤ 1 + 51 / 100 * u := by positivity
    have S' := root.trans (mul_le_mul_of_nonneg_left S k0)
    have pa : (1 + 51 / 100 * u) * a0 ≤ 11 / 10 * a0 := by
      refine mul_le_mul_of_nonneg_right ?_ a00
      linarith only [um]
    have px : (1 + 51 / 100 * u) * X.val ≤ x_pi + 1 / 10 ^ 320 := by
      by_cases low : (2 : ℝ) ^ (-1022 : ℤ) ≤ X.val
      · have h := big low
        have h2 : (1 + 51 / 100 * u) * X.val ≤ (1 + 8 * u) * X.val :=
          mul_le_mul_of_nonneg_right (by linarith only [hu]) X0
        have p : (0 : ℝ) ≤ 1 / 10 ^ 320 := by positivity
        linarith only [h, h2, p]
      · have Xs : X.val ≤ (2 : ℝ) ^ (-1022 : ℤ) := le_of_lt (not_le.1 low)
        have up : X.val ≤ (M.mul_rn X F).val := by
          rw [vv]
          exact le_rn_of_le M (isFloat64Unbounded_val Xf) (le_mul_of_one_le_right X0 F1)
        have h1 := (mul_le_mul_of_nonneg_right up c17).trans xlow
        have tiny : (2 : ℝ) ^ (-1022 : ℤ) * (1 / 10 ^ 16) ≤ 1 / 10 ^ 320 := by
          have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 304 := by
            rw [zpow_neg, ← one_div, show (1022 : ℤ) = ((1022 : ℕ) : ℤ) from rfl, zpow_natCast]
            refine one_div_le_one_div_of_le (by positivity) ?_
            have h : ((10 : ℝ) ^ 3) ^ 102 ≤ (2 ^ 10) ^ 102 :=
              pow_le_pow_left₀ (by positivity) (by norm_num) 102
            rw [← pow_mul, ← pow_mul] at h
            exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 304 ≤ 3 * 102)).trans
              (h.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
          refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
          rw [show (10 : ℝ) ^ 320 = 10 ^ 304 * 10 ^ 16 from pow_add 10 304 16]
          field_simp
        have d : 51 / 100 * u + 1 / 10 ^ 17 ≤ (1 : ℝ) / 10 ^ 16 := by
          rw [u_eq]
          norm_num
        have h2 : (51 / 100 * u + 1 / 10 ^ 17) * X.val ≤ 1 / 10 ^ 320 := by
          refine (mul_le_mul d Xs X0 (by positivity)).trans ?_
          rw [mul_comm]
          exact tiny
        have e : (1 + 51 / 100 * u) * X.val
            = X.val * (1 - 1 / 10 ^ 17) + (51 / 100 * u + 1 / 10 ^ 17) * X.val := by ring
        rw [e]
        exact add_le_add h1 h2
    refine S'.trans ?_
    rw [mul_add]
    linarith only [pa, px]
  · -- `R_rows`
    intro K ρ z ρ0 ρle z0 zle
    have corner : Real.sqrt (ρ ^ 2 + z ^ 2) ≤ Real.sqrt ((ρ1 K).val ^ 2 + (z1 K).val ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ ρ0 ρle 2) (pow_le_pow_left₀ z0 zle 2))
    refine corner.trans ?_
    set y := Real.sqrt ((ρ1 K).val ^ 2 + (z1 K).val ^ 2) with hy
    have y1 : 1 ≤ y := by
      refine Real.le_sqrt_of_sq_le ?_
      have a := pow_le_pow_left₀ zero_le_one (ρ_low K) 2
      have b := sq_nonneg (z1 K).val
      linarith only [a, b]
    have yle : y ≤ 100000 := by
      refine (Real.sqrt_le_left (by norm_num)).2 ?_
      have a := pow_le_pow_left₀ (le_trans zero_le_one (ρ_low K)) (ρ_high K) 2
      have b : (z1 K).val ^ 2 ≤ 60000 ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (z_high K) 2
      nlinarith only [a, b]
    have y0 : 0 ≤ y := le_trans zero_le_one y1
    have ya : |y| = y := abs_of_nonneg y0
    obtain ⟨hf, he⟩ := hh K trivial (Or.inr (by
      rw [ya]
      refine le_trans ?_ y1
      rw [show (1 : ℝ) = 2 ^ (0 : ℤ) from (zpow_zero 2).symm]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num))) (by
      rw [ya]
      have big := ten_pow_100_le_omegaMax
      have n : (100000 : ℝ) * 2 ≤ 10 ^ 100 := by norm_num
      linarith only [big, n, yle])
    rw [← hy, ya] at he
    have low : (1 - 9000 * u) * y ≤ (hm.val) := by
      have a := (abs_le.1 he).1
      have b := hm_max K
      have e : (1 - 9000 * u) * y = y - 9000 * u * y := by ring
      rw [e]
      linarith only [a, b]
    have high : hm.val ≤ 200000 := by
      obtain ⟨K', e⟩ := hm_ex
      have y'0 : 0 ≤ Real.sqrt ((ρ1 K').val ^ 2 + (z1 K').val ^ 2) := Real.sqrt_nonneg _
      have y'1 : 1 ≤ Real.sqrt ((ρ1 K').val ^ 2 + (z1 K').val ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        have a := pow_le_pow_left₀ zero_le_one (ρ_low K') 2
        have b := sq_nonneg (z1 K').val
        linarith only [a, b]
      have y'le : Real.sqrt ((ρ1 K').val ^ 2 + (z1 K').val ^ 2) ≤ 100000 := by
        refine (Real.sqrt_le_left (by norm_num)).2 ?_
        have a := pow_le_pow_left₀ (le_trans zero_le_one (ρ_low K')) (ρ_high K') 2
        have b : (z1 K').val ^ 2 ≤ 60000 ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (z_high K') 2
        nlinarith only [a, b]
      obtain ⟨-, he'⟩ := hh K' trivial (Or.inr (by
        rw [abs_of_nonneg y'0]
        refine le_trans ?_ y'1
        rw [show (1 : ℝ) = 2 ^ (0 : ℤ) from (zpow_zero 2).symm]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num))) (by
        rw [abs_of_nonneg y'0]
        have big := ten_pow_100_le_omegaMax
        have n : (100000 : ℝ) * 2 ≤ 10 ^ 100 := by norm_num
        linarith only [big, n, y'le])
      rw [abs_of_nonneg y'0, ← e] at he'
      have a := (abs_le.1 he').2
      have s : 9000 * u ≤ 1 := by
        rw [u_eq]
        norm_num
      have b := mul_le_of_le_one_left y'0 s
      linarith only [a, b, y'le]
    have hmf : hm.IsFin := by
      obtain ⟨K', e⟩ := hm_ex
      have p := mul_rn_isFin_args M Rf
      exact p.1
    obtain ⟨Gf, G9, G2⟩ := factor_R M
    set G := M.add_rn float64One (lit M (1 / 10 ^ 12)) with hG
    have Rv : (M.mul_rn hm G).val = M.rn (hm.val * G.val) := mul_rn_val M Rf
    have s9 : (0 : ℝ) ≤ 1 - 9000 * u := by
      rw [u_eq]
      norm_num
    have low0 : 0 ≤ hm.val := le_trans (mul_nonneg s9 y0) low
    have G0 : 0 ≤ G.val := le_trans (by positivity) G9
    have prod : (1 - 9000 * u) * (1 + 9006 * u) * y ≤ hm.val * G.val := by
      have h := mul_le_mul low G9 (by positivity) low0
      exact le_trans (le_of_eq (by ring)) h
    have num : 1 + 4 * u ≤ (1 - u) * ((1 - 9000 * u) * (1 + 9006 * u)) := by
      rw [u_eq]
      norm_num
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ hm.val * G.val := by
      refine le_trans ?_ prod
      have h : (1 : ℝ) / 2 ≤ (1 - 9000 * u) * (1 + 9006 * u) := by
        rw [u_eq]
        norm_num
      refine le_trans ?_ (mul_le_mul h y1 zero_le_one (le_trans (by norm_num) h))
      rw [mul_one]
      refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -1)) (le_of_eq ?_)
      norm_num
    have Rlow : (1 + 4 * u) * y ≤ (M.mul_rn hm G).val := by
      rw [Rv]
      refine le_trans ?_ (rn_ge_of_normal M normal)
      refine (mul_le_mul_of_nonneg_right num y0).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left prod (by linarith only [um])
    have near := abs_rn_sub_le M R_rows
    rw [hR] at near
    have Rpos : y ≤ (M.mul_rn hm G).val := le_trans (le_mul_of_one_le_left y0 (by linarith only [hu])) Rlow
    have eta : etaMin / 2 ≤ u := by
      have h : etaMin ≤ u := by
        rw [etaMin_eq, u_eq]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have e0 := etaMin_nonneg
      linarith only [h, e0]
    have d0 : 0 ≤ R_rows := by
      by_contra c
      have c' := le_of_lt (not_le.1 c)
      have h := rn_le_of_le M (x := R_rows) (f := 0) isFloat64Unbounded_zero c'
      rw [hR] at h
      linarith only [h, Rpos, y1]
    rw [abs_of_nonneg d0] at near
    have a := (abs_le.1 near).2
    by_contra c
    have c' := not_le.1 c
    have h1 : u * R_rows ≤ u * y := mul_le_mul_of_nonneg_left c'.le hu
    have h2 : u ≤ u * y := le_mul_of_one_le_right hu y1
    have e : (1 + 4 * u) * y = y + 4 * (u * y) := by ring
    have uy : 0 ≤ u * y := mul_nonneg hu y0
    have u0 : 0 < u := u_pos
    linarith only [Rlow, a, c', h1, h2, eta, e, uy, u0]
  · -- `tau`
    intro l K
    rw [e3, ← mul_assoc]
    have a : (1 - u) * τ l ≤ Finset.univ.sup' Finset.univ_nonempty (fun l => (T l).val) :=
      (T_near l).trans (Finset.le_sup' (fun l => (T l).val) (Finset.mem_univ l))
    have b : (f K).val ≤ Finset.univ.sup' Finset.univ_nonempty (fun K => (f K).val) :=
      Finset.le_sup' (fun K => (f K).val) (Finset.mem_univ K)
    refine mul_le_mul a b (f_pos K).le (le_trans ?_ a)
    exact mul_nonneg (by linarith only [um]) (τ0 l)
  · -- `tl`
    intro l
    have fl : IsFloat64Unbounded (T l).val := isFloat64Unbounded_val (T_fin l)
    exact text_close M fl (T_normal l) (ht l)

/-- The assumptions can be met, and there is a result: one cell with the box side `ρ1 = 2`, `z1 = 1`, one row weight
`1`, the weight `1` of the cell, `X = 1`. -/
example (M : ArithModel) : ∃ x_pi R_rows tau tl,
    (x_pi, R_rows, tau, tl) ∈ _merge (ι := Unit) (Λ := Unit) M float64One (fun _ => float64Two)
      (fun _ => float64One) (fun _ _ => 1) (fun _ => float64One) (fun _ => float64One) := by
  have one0 : (0 : ℝ) ≤ float64One.val := by
    rw [val_float64One]
    norm_num
  obtain ⟨Ff, F10, F2⟩ := factor_x M
  obtain ⟨Gf, G9, G2⟩ := factor_R M
  have F0 : 0 ≤ (M.add_rn float64One (lit M (1 / 10 ^ 15))).val :=
    le_trans (add_nonneg zero_le_one (mul_nonneg (by norm_num) u_nonneg)) F10
  have v : (M.mul_rn float64One (M.add_rn float64One (lit M (1 / 10 ^ 15)))).IsFin := by
    rw [mul_rn_finite M isFin_float64One Ff, val_float64One, one_mul]
    exact (lit_val M (by rw [abs_of_nonneg F0]; exact F2.trans two_le_omegaMax)).1
  set y : ℝ := Real.sqrt ((float64Two).val ^ 2 + (float64One).val ^ 2) with hy
  obtain ⟨h, hh⟩ := Lib.exists_rel (ok := True) (e := 9000 * u) (y := y)
    (le_mul_of_one_le_left u_nonneg (by norm_num))
  have y1 : 1 ≤ y := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [val_float64Two, val_float64One]
    norm_num
  have y3 : y ≤ 3 := by
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    rw [val_float64Two, val_float64One]
    norm_num
  have y0 : 0 ≤ y := le_trans zero_le_one y1
  have big : (100 : ℝ) ≤ omegaMax := le_trans (by norm_num) ten_pow_100_le_omegaMax
  obtain ⟨hf, he⟩ := hh trivial (Or.inr (by
    rw [abs_of_nonneg y0]
    refine le_trans ?_ y1
    rw [show (1 : ℝ) = 2 ^ (0 : ℤ) from (zpow_zero 2).symm]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num))) (by
    rw [abs_of_nonneg y0]
    linarith only [big, y3])
  rw [abs_of_nonneg y0] at he
  have hb : |h.val| ≤ 10 := by
    have s : 9000 * u ≤ 1 := by
      rw [u_eq]
      norm_num
    have b := mul_le_of_le_one_left y0 s
    have a := he.trans b
    have := abs_sub_abs_le_abs_sub h.val y
    rw [abs_of_nonneg y0] at this
    linarith only [a, this, y3]
  have R : (M.mul_rn h (M.add_rn float64One (lit M (1 / 10 ^ 12)))).IsFin := by
    rw [mul_rn_finite M hf Gf]
    refine (lit_val M ?_).1
    have G0 : 0 ≤ (M.add_rn float64One (lit M (1 / 10 ^ 12))).val :=
      le_trans (add_nonneg zero_le_one (mul_nonneg (by norm_num) u_nonneg)) G9
    rw [abs_mul, abs_of_nonneg G0]
    refine (mul_le_mul hb G2 G0 (by norm_num)).trans ?_
    linarith only [big]
  set v' := M.mul_rn float64One (M.add_rn float64One (lit M (1 / 10 ^ 15))) with hv'
  set R' := M.mul_rn h (M.add_rn float64One (lit M (1 / 10 ^ 12))) with hR'
  have Ru : IsFloat64Unbounded R'.val := isFloat64Unbounded_val R
  refine ⟨v'.val, R'.val,
    Finset.univ.sup' Finset.univ_nonempty (fun _ : Unit => float64One.val)
      * Finset.univ.sup' Finset.univ_nonempty (fun _ : Unit => float64One.val),
    fun _ => (float64One).val, ?_⟩
  unfold _merge
  simp only [Prog.mem_bind]
  refine ⟨(), ?_, (), ⟨isFin_float64One, one0⟩, (), v, v'.val, ?_, fun _ => h,
    fun _ => hh, h, ⟨⟨(), rfl⟩, fun _ => le_rfl⟩, (), R, R'.val, ?_, fun _ => (float64One).val,
    fun _ => ?_, rfl⟩
  · intro _
    simp
  · change |v'.val - v'.val| ≤ |v'.val| / 10 ^ 17
    rw [sub_self, abs_zero]
    positivity
  · exact rn_of_unbounded M Ru
  · exact rn_of_unbounded M (isFloat64Unbounded_val isFin_float64One)

/-- On the inputs of that example the hypotheses of the contract hold, with `τ = 1`. -/
example : (1 ≤ float64Two.val ∧ float64Two.val ≤ 60000 ∧ |float64One.val| ≤ 60000) ∧
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ float64One.val ∧ float64One.IsFin) ∧
    ((0 : ℝ) ≤ 1 ∧ (1 - u) * 1 ≤ float64One.val ∧ 0 < float64One.val) := by
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 :=
    le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ 0 by norm_num)) (le_of_eq (zpow_zero 2))
  have hu := u_nonneg
  rw [val_float64Two, val_float64One, abs_one, mul_one]
  exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨low, isFin_float64One⟩,
    zero_le_one, sub_le_self _ hu, one_pos⟩

end defect.projected_stage

#print axioms defect.projected_stage._cells.contract
#print axioms defect.projected_stage._merge.contract
