import Audit.holds.EnclosuresCell
import Audit.Common.CheckedProduct

/-!
# One number of a matrix product of cuBLAS: facts that `HoldErrors.cell` and `HoldErrors._majorants` need

Helper file of `enclosures.lean`. One entry of a product of two real matrices is assumed to be `CheckedSigned`
(`Common/CheckedProduct.lean`; `Assumptions.md`, section 5, row "Matrix products"). Here: no underflow and no
cancellation for numbers `>= 0` (at most `2^17` products), exact zeros, and finiteness.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures.celltree

lemma val_nonneg {x : Float64Val} (h : NonNegOrInf x) : 0 ≤ x.val := by
  cases x with
  | finite v hv => exact h.2 trivial
  | posInf => exact le_rfl
  | negInf => exact le_rfl
  | nan => exact le_rfl

lemma sqrt_nni (M : ArithModel) {x : Float64Val} (h : NonNegOrInf x) : NonNegOrInf (M.sqrt_rn x) := by
  rw [M.sqrt_rn_eq]
  cases x with
  | finite v hv =>
    have v0 : 0 ≤ v := h.2 trivial
    change NonNegOrInf (if 0 ≤ v then roundRNVal M.rn M.rn_mem (Real.sqrt v) else .nan)
    rw [if_pos v0]
    exact models.cell_models.nonNegOrInf_round M (Real.sqrt_nonneg _)
  | posInf =>
    change NonNegOrInf Float64Val.posInf
    exact ⟨by simp, fun h => h.elim⟩
  | negInf => exact absurd rfl h.1
  | nan =>
    change NonNegOrInf Float64Val.nan
    exact ⟨by simp, fun h => h.elim⟩

lemma round_zero (M : ArithModel) : roundRNVal M.rn M.rn_mem 0 = float64Zero := by
  have f : (roundRNVal M.rn M.rn_mem 0).IsFin :=
    (roundRNVal_isFin_iff M).2 (by rw [rn_zero, abs_zero]; exact omegaMax_nonneg)
  refine eq_of_isFin_val f isFin_float64Zero ?_
  rw [roundRNVal_val M f, rn_zero, val_float64Zero]

/-! ## One entry of a product of matrices

The argument `ArithModel` is not used: it keeps the calls of these lemmas as they were. -/

section entry
variable {N : ℕ} {a b : Fin N → Float64Val} {r : Float64Val}

lemma mm_quiet (_ : ArithModel) (h : CheckedSigned a b r) (len : N ≤ 2 ^ 17) (a0 : ∀ i, 0 ≤ (a i).val)
    (b0 : ∀ i, 0 ≤ (b i).val)
    (q : ∀ i, (a i).val * (b i).val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |(a i).val * (b i).val|) (rf : r.IsFin) :
    (∀ i, (a i).IsFin ∧ (b i).IsFin) ∧ (1 - u) ^ (N + 1) * ∑ i, (a i).val * (b i).val ≤ r.val ∧
      r.val ≤ (1 + u) ^ (N + 1) * ∑ i, (a i).val * (b i).val ∧ (r.val = 0 ∨ (2 : ℝ) ^ (-1004 : ℤ) ≤ r.val) :=
  h.checked.quiet len a0 b0 q rf

/-- At most 49 quiet products of numbers `>= 0`: the relative error is at most `49.1 u`. -/
lemma mm_rel (_ : ArithModel) (h : CheckedSigned a b r) (len : N ≤ 49) (a0 : ∀ i, 0 ≤ (a i).val)
    (b0 : ∀ i, 0 ≤ (b i).val)
    (q : ∀ i, (a i).val * (b i).val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |(a i).val * (b i).val|) (rf : r.IsFin) :
    (1 - 491 / 10 * u) * ∑ i, (a i).val * (b i).val ≤ r.val ∧
      r.val ≤ (1 + 491 / 10 * u) * ∑ i, (a i).val * (b i).val := by
  have hu0 := u_nonneg
  have p0 : ∀ i, 0 ≤ (a i).val * (b i).val := fun i => mul_nonneg (a0 i) (b0 i)
  set S := ∑ i, (a i).val * (b i).val with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => p0 i
  have sa : ∑ i, |(a i).val * (b i).val| = S := Finset.sum_congr rfl fun i _ => abs_of_nonneg (p0 i)
  have er := h.checked.error rf
  rw [sa, ← hS] at er
  rcases S0.eq_or_lt with z | pos
  · have rz := h.checked.zero rf (by rw [sa]; exact z.symm)
    rw [← z, rz, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  have big : (2 : ℝ) ^ (-1003 : ℤ) ≤ S := by
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hS ▸ pos.ne' : ∑ i, (a i).val * (b i).val ≠ 0)
    have w := (q i).resolve_left hi
    rw [abs_of_nonneg (p0 i)] at w
    exact w.trans (Finset.single_le_sum (fun j _ => p0 j) (Finset.mem_univ i))
  have n49 : (N : ℝ) ≤ 49 := by exact_mod_cast len
  have loss : productLoss true N ≤ u / 100 * S := by
    have nu : (N : ℝ) * u ≤ 49 * u := mul_le_mul_of_nonneg_right n49 hu0
    have small : 49 * u ≤ 1 / 100 := by unfold u; norm_num
    have p2 : (1 + u) ^ N ≤ 2 := by
      have := one_add_u_pow_le N (nu.trans (small.trans (by norm_num)))
      linarith
    have h1 : productLoss true N ≤ 98 * (etaMin / 2) := by
      unfold productLoss
      rw [if_pos rfl]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith [etaMin_pos])
      have := mul_le_mul p2 n49 (Nat.cast_nonneg _) zero_le_two
      linarith
    have h2 : 98 * (etaMin / 2) ≤ u / 100 * 2 ^ (-1003 : ℤ) := by
      have e : etaMin = u * 2 ^ (-1003 : ℤ) * 2 ^ (-18 : ℤ) := by
        unfold u etaMin
        rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; norm_num
      have w : 0 ≤ u * 2 ^ (-1003 : ℤ) := mul_nonneg hu0 (zpow_nonneg zero_le_two _)
      have c : 49 * (2 : ℝ) ^ (-18 : ℤ) ≤ 1 / 100 := by norm_num
      have := mul_le_mul_of_nonneg_left c w
      rw [e]; linarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left big (by positivity)))
  have c : ((N : ℝ) + 1 / 20) * u * S + u / 100 * S ≤ 491 / 10 * u * S := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (N : ℝ) + 1 / 20 + 1 / 100 ≤ 491 / 10 by linarith) hu0) S0
    linarith
  have w := abs_le.1 (er.trans ((add_le_add le_rfl loss).trans c))
  constructor <;> linarith [w.1, w.2]

lemma mm_nni (_ : ArithModel) (h : CheckedSigned a b r) (a0 : ∀ i, NonNegOrInf (a i)) (b0 : ∀ i, NonNegOrInf (b i)) :
    NonNegOrInf r := h.nni a0 b0

lemma mm_zero (_ : ArithModel) (h : CheckedSigned a b r) (af : ∀ i, (a i).IsFin) (bf : ∀ i, (b i).IsFin)
    (z : ∀ i, (a i).val * (b i).val = 0) : r = float64Zero := h.checked.zero_of fun i => ⟨af i, bf i, z i⟩

lemma mm_bounded (_ : ArithModel) (h : CheckedSigned a b r) {k : ℤ} (hk0 : -1074 ≤ k) (hk : k ≤ 900) (len : N ≤ 10000)
    (hl : ∀ i, (a i).IsFin ∧ (b i).IsFin ∧ |(a i).val * (b i).val| ≤ (2 : ℝ) ^ k) :
    r.IsFin ∧ |r.val| ≤ 4 * N * (2 : ℝ) ^ k := by
  have eta : etaMin ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk0
  obtain ⟨fin, le⟩ := h.checked.small (len.trans (by norm_num)) (zpow_nonneg zero_le_two k)
    (zpow_le_zpow_right₀ one_le_two hk) hl
  refine ⟨fin, le.trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((2 : ℝ) ^ k)) eta)
    (show (0 : ℝ) ≤ 2 * N by positivity)
  exact h1.trans (le_of_eq (by ring))

lemma mm_exists (M : ArithModel) (_ : 0 < N) (a b : Fin N → Float64Val) : ∃ r, CheckedSigned a b r :=
  exists_checkedSigned M a b

end entry

end holds.enclosures.celltree
