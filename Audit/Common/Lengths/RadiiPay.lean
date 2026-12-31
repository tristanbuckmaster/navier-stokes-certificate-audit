import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The radii pay for the small squares

Page: `Common/Lengths.md`, section 1. Numbers only. The facts about one call of `add_pairing` are hypotheses, in the
form in which `orbit/box.md`, `add_pairing`, *Why* 3 to 5 and "Number of calls", states them.
-/

namespace Common.Lengths

/-- One of the two rows of a call, as far as section 1 needs it: the computed length, the computed error length, and
whether all its numbers (high words, low words and radii) are exactly `0`. -/
structure Row where
  len : ℝ
  err : ℝ
  zero : Prop

/-- A row of a call with `n` entries is *tiny*: its error length plus `1.01 n u` times its length is below `2·10⁻¹⁴⁹`
and the row is not exactly `0` (`u = 2⁻⁵³`). -/
def Row.Tiny (n : ℕ) (r : Row) : Prop := ¬ r.zero ∧ r.err + 1.01 * n * (2 : ℝ) ^ (-53 : ℤ) * r.len < 2e-149

/-- **Section 1.** `calls` are the calls of `add_pairing` for one entry of a table, `lost c` the part of the loss by
small squares that call `c` does not pay from its own radius. If in every call with a tiny row the length and the error
length of the *other* row are at most `8.7·10¹⁰⁸`, then all that is lost is below what is to spare in the final radius.

Hypotheses from `orbit/box.md`, `add_pairing`:
* `count`: "Number of calls": fewer than `1.84·10¹¹`.
* `room`: "What is left over": at least `5·10⁻³⁷` of the final radius is to spare.
* `neither` (*Why* 3 and 5): if neither row is tiny, the call pays its loss itself.
* `first_only`, `second_only` (*Why* 4 and 5): if one row is tiny, the call loses at most `3.1·10⁻¹⁵⁷ · L`, where `L`
  is the larger of the length and the error length of the other row.
* `both` (*Why* 4): if both are tiny, at most `5·10⁻²⁹⁰` remains (written `5 / 10 ^ 290`). -/
theorem radii_pay {ι : Type*} (calls : Finset ι) (n : ι → ℕ) (first second : ι → Row) (lost : ι → ℝ) (spare : ℝ)
    (count : (calls.card : ℝ) < 1.84e11) (room : 5e-37 ≤ spare)
    (neither : ∀ c ∈ calls, ¬ (first c).Tiny (n c) → ¬ (second c).Tiny (n c) → lost c ≤ 0)
    (first_only : ∀ c ∈ calls, (first c).Tiny (n c) → ¬ (second c).Tiny (n c) →
      lost c ≤ 3.1e-157 * max (second c).len (second c).err)
    (second_only : ∀ c ∈ calls, ¬ (first c).Tiny (n c) → (second c).Tiny (n c) →
      lost c ≤ 3.1e-157 * max (first c).len (first c).err)
    (both : ∀ c ∈ calls, (first c).Tiny (n c) → (second c).Tiny (n c) → lost c ≤ 5 / 10 ^ 290)
    (long_second : ∀ c ∈ calls, (first c).Tiny (n c) → max (second c).len (second c).err ≤ 8.7e108)
    (long_first : ∀ c ∈ calls, (second c).Tiny (n c) → max (first c).len (first c).err ≤ 8.7e108) :
    ∑ c ∈ calls, lost c < spare := by
  set B : ℝ := 3.1e-157 * 8.7e108 with hB
  have B0 : (0 : ℝ) < B := by rw [hB]; norm_num
  have each : ∀ c ∈ calls, lost c ≤ B := by
    intro c hc
    by_cases h1 : (first c).Tiny (n c) <;> by_cases h2 : (second c).Tiny (n c)
    · refine (both c hc h1 h2).trans ?_
      have : (5 : ℝ) / 10 ^ 290 ≤ 5 / 10 ^ 100 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      exact this.trans (by rw [hB]; norm_num)
    · exact (first_only c hc h1 h2).trans (mul_le_mul_of_nonneg_left (long_second c hc h1) (by norm_num))
    · exact (second_only c hc h1 h2).trans (mul_le_mul_of_nonneg_left (long_first c hc h2) (by norm_num))
    · exact (neither c hc h1 h2).trans B0.le
  calc ∑ c ∈ calls, lost c ≤ (calls.card : ℝ) * B := by
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul calls lost B each
    _ ≤ 1.84e11 * B := mul_le_mul_of_nonneg_right count.le B0.le
    _ < 5e-37 := by rw [hB]; norm_num
    _ ≤ spare := room

/-- The hypotheses of `radii_pay` can all hold: one call with a tiny first row and a second row of length 1. -/
example : ∑ c ∈ ({()} : Finset Unit), (fun _ => (0 : ℝ)) c < (5e-37 : ℝ) := by
  have tiny : (Row.mk 0 0 False).Tiny 1 := ⟨not_false, by norm_num⟩
  have large : ¬ (Row.mk 1 0 False).Tiny 1 := fun h => by
    have := h.2
    norm_num at this
  exact radii_pay ({()} : Finset Unit) (fun _ => 1) (fun _ => ⟨0, 0, False⟩) (fun _ => ⟨1, 0, False⟩) (fun _ => 0)
    5e-37 (by norm_num) le_rfl (fun _ _ h _ => (h tiny).elim) (fun _ _ _ _ => by norm_num)
    (fun _ _ h _ => (h tiny).elim) (fun _ _ _ h => (large h).elim) (fun _ _ _ => by norm_num)
    (fun _ _ h => (large h).elim)

end Common.Lengths
