import Audit.Common.ExteriorForm.ProofSumOfCells
import Audit.Common.ExteriorForm.ProofSingleLabels
import Audit.Common.ExteriorForm.ProofTestedLabels
import Audit.Common.ExteriorForm.ProofZeroLabels

/-!
# `ExteriorForm.md`, the theorem of section 2

`theorem Common.ExteriorForm.outside_nonneg : outside_nonneg_statement`.

(a) is `sum_of_cells` and (b) is `single_labels`. For (c), (E8) sends a label with `n ≠ 0` or `|l| > lmax` to
`tested_labels`, and every other label `(0, l)` to `zero_labels`. So the sum of all `o_ι^Ω` is not negative, hence
`𝓠_Ω ≥ 0`, hence `Σ_K J_K ≤ 𝓕`.
-/

namespace Common.ExteriorForm

open MeasureTheory
open Common.CellForm

/-- **The theorem of section 2**: (a), (b), (c), and `Σ_K J_K ≤ 𝓕`. -/
theorem outside_nonneg : outside_nonneg_statement := by
  intro G H₀ nc cell U P D h1 hU hR hL h2 h3 h4 h5 hsqr h8
  have hH := h1.H₀_pos
  obtain ⟨⟨hQq, hHq⟩, hcell, hQo, hF⟩ := sum_of_cells G H₀ nc cell U P D h1 hU h2 h3 h4 h5 hsqr
  obtain ⟨_, hint, hsum, hle⟩ := single_labels G H₀ nc cell U P D hH hU h3 h5
  -- the labels that the tests at points cover
  have tested : ∀ ι : Label, ι.1 ≠ 0 ∨ (G.lmax : ℤ) < |ι.2| →
      (∀ᵐ x ∂muA (outside H₀), 0 ≤ outDens G D U ι x) ∧ 0 ≤ oOut G H₀ D U ι :=
    fun ι h => tested_labels G H₀ nc cell U P D hH hU hR h3 h5 ι (h8.six ι h)
  -- (c), for all labels
  have hpos : ∀ ι : Label, 0 ≤ oOut G H₀ D U ι := by
    intro ι
    by_cases h : ι.1 ≠ 0 ∨ (G.lmax : ℤ) < |ι.2|
    · exact (tested ι h).2
    · rw [not_or, not_not, not_lt] at h
      obtain ⟨n, l⟩ := ι
      obtain ⟨rfl, hl⟩ : n = 0 ∧ |l| ≤ (G.lmax : ℤ) := h
      exact (zero_labels G H₀ nc cell U P D hH hU hR hL h3 h5 l (h8.seven l hl)).2
  refine ⟨⟨hQq, hHq, hQo, hcell⟩, hF, ⟨hint, hsum, hle⟩, hpos, fun ι h => (tested ι h).1, ?_⟩
  have h0 : 0 ≤ Qform G (outside H₀) U P := (tsum_nonneg hpos).trans hle
  rw [hF]
  linarith

end Common.ExteriorForm

#print axioms Common.ExteriorForm.outside_nonneg
