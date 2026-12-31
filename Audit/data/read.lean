import Audit.Common.Prog
import Audit.Common.Float
import Audit.defect.projected_stage
import NSOrbit.Proofs.KitFloat

/-!
# `data/read.py`: `Data.orbit_parameters`, `Data.certificate_cells`

Page: `read.md`. Of both functions only the one rounding step is here: fractions of the data become doubles.

Outside Lean: reading the files, the other entries of the outputs (exact), and the order and the tests of the cells.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Classical

namespace data.read

/-- `float(q)` of a fraction `q` (Python; `Assumptions.md`, section 8, L10): the nearest double, ties to even; if it
is too large, Python raises and the call returns nothing. -/
noncomputable def float (M : ArithModel) (q : ℚ) : Prog Float64Val := do
  Prog.require (|M.rn q| ≤ omegaMax)
  pure (lit M q)

/-- The one fact behind the three conversions. -/
lemma float_spec (M : ArithModel) {q : ℚ} {d : Float64Val} (h : d ∈ float M q) :
    d.IsFin ∧ d.val = M.rn q := by
  obtain ⟨_, t, h⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_require] at t
  obtain rfl := Prog.mem_pure.1 h
  have f : (lit M q).IsFin := (roundRNVal_isFin_iff M).2 t
  exact ⟨f, roundRNVal_val M f⟩

lemma float_exists (M : ArithModel) {q : ℚ} (h : |M.rn q| ≤ omegaMax) : ∃ d, d ∈ float M q :=
  Prog.exists_bind (Prog.exists_require h) fun _ _ => Prog.exists_pure _

/-- `Data.orbit_parameters`, line 772 with lines 777-780: the table `c` of the `k × k` couplings. `c i j` is the
fraction of the file. -/
noncomputable def Data.orbit_parameters (M : ArithModel) (k : ℕ) (c : Fin k → Fin k → ℚ) :
    Prog (Fin k → Fin k → Float64Val) := do
  Prog.require (1 ≤ k)
  let d ← Prog.each fun i => Prog.each fun j => float M (c i j)
  Prog.require (∀ i j, c i j = 0 ∨ (1 : ℚ) / 2 ^ 1022 ≤ |c i j|)
  pure d

/-- **`Data.orbit_parameters`** (page). If the call returns, every coupling is stored as the finite double next to it,
with relative error at most `u`; and it is 0 or of size at least `2^-1022`. -/
theorem Data.orbit_parameters.contract (M : ArithModel) (k : ℕ) (c : Fin k → Fin k → ℚ)
    (d : Fin k → Fin k → Float64Val) (out : d ∈ Data.orbit_parameters M k c) :
    ∀ i j, (d i j).IsFin ∧ (d i j).val = M.rn (c i j) ∧ |(d i j).val - c i j| ≤ u * |(c i j : ℝ)| ∧
      (c i j = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |(c i j : ℝ)|) := by
  intro i j
  unfold Data.orbit_parameters at out
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at out
  obtain ⟨_, -, e, he, _, size, rfl⟩ := out
  obtain ⟨f, v⟩ := float_spec M (he i j)
  have s : c i j = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |(c i j : ℝ)| := by
    refine (size i j).imp_right fun h => ?_
    have h' : (((1 : ℚ) / 2 ^ 1022 : ℚ) : ℝ) ≤ ((|c i j| : ℚ) : ℝ) := Rat.cast_le.2 h
    rw [Rat.cast_abs] at h'
    refine le_trans (le_of_eq ?_) h'
    rw [zpow_neg, zpow_ofNat, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, one_div]
  refine ⟨f, v, ?_, s⟩
  rw [v]
  exact rn_rel_err M (s.imp_left fun h => by rw [h, Rat.cast_zero])

/-- A result exists if no coupling is too large and each is 0 or large enough. -/
theorem Data.orbit_parameters.exists_result (M : ArithModel) (k : ℕ) (c : Fin k → Fin k → ℚ) (hk : 1 ≤ k)
    (top : ∀ i j, |M.rn (c i j)| ≤ omegaMax) (size : ∀ i j, c i j = 0 ∨ (1 : ℚ) / 2 ^ 1022 ≤ |c i j|) :
    ∃ d, d ∈ Data.orbit_parameters M k c := by
  unfold Data.orbit_parameters
  refine Prog.exists_bind (Prog.exists_require hk) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun i => Prog.exists_each fun j => float_exists M (top i j)) fun _ _ => ?_
  exact Prog.exists_bind (Prog.exists_require size) fun _ _ => Prog.exists_pure _

/-- `Data.certificate_cells`, line 847, the entry `tl`: the row weights of the projected defect, one double for each
stored fraction `tau l`. -/
noncomputable def Data.certificate_cells (M : ArithModel) {L : ℕ} (tau : Fin L → ℚ) : Prog (Fin L → Float64Val) :=
  Prog.each fun l => float M (tau l)

/-- **`Data.certificate_cells`**, the entry `tl` (page, conclusion 3). Each entry is finite and is the double nearest
to the fraction. If it is at least `2^-1022` (data check, `checks/data_conditions.py:1610`), it is below the fraction by
at most the factor `1 - u`; and the raised weight of line 43 of `defect/projected_stage.py` pays for it: for every
weight `f` in `[2^-1022, 1]`, `tau f ≤ tl · RN(f (1 + 2^-22))`. -/
theorem Data.certificate_cells.contract (M : ArithModel) {L : ℕ} (tau : Fin L → ℚ) (tl : Fin L → Float64Val)
    (out : tl ∈ Data.certificate_cells M tau) :
    ∀ l, (tl l).IsFin ∧ (tl l).val = M.rn (tau l) ∧
      (∀ g : ℝ, IsFloat64Unbounded g → |(tl l).val - tau l| ≤ |g - tau l|) ∧
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ (tl l).val →
        (1 - u) * (tau l : ℝ) ≤ (tl l).val ∧
        ∀ f : Float64Val, f.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ f.val → f.val ≤ 1 →
          (defect.projected_stage._cells M f).IsFin ∧
          (tau l : ℝ) * f.val ≤ (tl l).val * (defect.projected_stage._cells M f).val) := by
  intro l
  obtain ⟨fin, v⟩ := float_spec M (out l)
  refine ⟨fin, v, fun g hg => by rw [v]; exact M.rn_nearest _ g hg, fun low => ?_⟩
  have u0 := u_nonneg
  have u1 := u_lt_one
  have t0 : 0 ≤ (tl l).val := le_trans (by positivity) low
  -- rounding of the fraction: relative to the fraction if it is normal, else at most `eta / 2 = u 2^-1022`
  have down : (1 - u) * (tau l : ℝ) ≤ (tl l).val := by
    by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(tau l : ℝ)|
    · have e := rn_rel_err_of_ge M h
      rw [← v] at e
      have e' := (abs_le.1 e).1
      rcases le_total 0 (tau l : ℝ) with p | p
      · rw [abs_of_nonneg p] at e'; linarith
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) p) t0
    · have e := abs_rn_sub_le M (tau l : ℝ)
      rw [← v, etaMin_half_eq_u_mul] at e
      have e' := (abs_le.1 e).1
      have h1 := mul_le_mul_of_nonneg_left (not_le.1 h).le u0
      have h2 := mul_le_mul_of_nonneg_left low u0
      have key : (tau l : ℝ) ≤ (1 + 2 * u) * (tl l).val - 0 * u := by
        have h3 : (tau l : ℝ) ≤ (tl l).val + 2 * (u * (2 : ℝ) ^ (-1022 : ℤ)) := by linarith
        linarith
      have h4 := mul_le_mul_of_nonneg_left key (show 0 ≤ 1 - u by linarith)
      have h5 : (1 - u) * ((1 + 2 * u) * (tl l).val - 0 * u) ≤ (1 + u) * (tl l).val := by
        have := mul_nonneg (mul_nonneg u0 u0) t0
        nlinarith
      by_cases s : (tau l : ℝ) ≤ (tl l).val
      · have := mul_le_mul_of_nonneg_left s (show 0 ≤ 1 - u by linarith)
        have := mul_nonneg u0 t0
        linarith
      · exfalso
        -- then the fraction is above a double at or above `2^-1022`, so it is normal
        have : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(tau l : ℝ)| :=
          le_trans (le_trans low (not_le.1 s).le) (le_abs_self _)
        exact h this
  refine ⟨down, fun f ff flo fhi => ?_⟩
  have f0 : 0 < f.val := lt_of_lt_of_le (by positivity) flo
  obtain ⟨wf, wv⟩ := (defect.projected_stage._cells.contract M ff f0).2.2 flo fhi
  refine ⟨wf, ?_⟩
  have big : 1 ≤ (1 - u) * ((1 - u) * (1 + 2 ^ (-22 : ℤ))) := by unfold u; norm_num
  have h1 : (1 - u) * (1 + 2 ^ (-22 : ℤ)) * f.val ≤ (defect.projected_stage._cells M f).val := wv
  have h2 : 0 ≤ (1 - u) * (1 + 2 ^ (-22 : ℤ)) * f.val :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) f0.le
  rcases le_total (tau l : ℝ) 0 with p | p
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg p f0.le) (mul_nonneg t0 (le_trans h2 h1))
  · have h3 := mul_le_mul down h1 h2 t0
    refine le_trans ?_ h3
    have h4 := mul_le_mul_of_nonneg_right big (mul_nonneg p f0.le)
    rw [one_mul] at h4
    exact le_trans h4 (le_of_eq (by ring))

/-- A result exists if no weight is too large. -/
theorem Data.certificate_cells.exists_result (M : ArithModel) {L : ℕ} (tau : Fin L → ℚ)
    (top : ∀ l, |M.rn (tau l)| ≤ omegaMax) : ∃ tl, tl ∈ Data.certificate_cells M tau :=
  Prog.exists_each fun l => float_exists M (top l)

/-- The assumptions can be met: the weight 400 is stored, and it is at least `2^-1022`. -/
example (M : ArithModel) : ∃ tl, tl ∈ Data.certificate_cells M (fun _ : Fin 1 => (400 : ℚ)) ∧
    (2 : ℝ) ^ (-1022 : ℤ) ≤ (tl 0).val := by
  have h400 : IsFloat64 400 := by simpa using isFloat64_natCast (n := 400) (by norm_num)
  have r : M.rn ((400 : ℚ) : ℝ) = 400 := by
    have e : ((400 : ℚ) : ℝ) = 400 := by norm_num
    rw [e, rn_of_isFloat64 M h400]
  have top : |M.rn ((400 : ℚ) : ℝ)| ≤ omegaMax := by rw [r]; exact h400.2
  obtain ⟨tl, h⟩ := Data.certificate_cells.exists_result M (fun _ : Fin 1 => (400 : ℚ)) fun _ => top
  refine ⟨tl, h, ?_⟩
  rw [(float_spec M (h 0)).2, r]
  exact le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ 0 by norm_num)) (by norm_num)

end data.read

#print axioms data.read.Data.orbit_parameters.contract
#print axioms data.read.Data.certificate_cells.contract
