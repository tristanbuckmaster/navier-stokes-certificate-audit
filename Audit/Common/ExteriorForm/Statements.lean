import Audit.Common.ExteriorForm.Setting

/-!
# The statements of five theorems of `Common/ExteriorForm.md`

Each `…_statement` is a `Prop` that says what the theorem `Common.ExteriorForm.<name>` proves. The proofs stand in the
files `Proof….lean` of this folder; `theorem Common.ExteriorForm.<name> : <name>_statement` is the whole claim.

(`square_inequality`, step 4, has its statement and proof in `Square.lean`.)
-/

namespace Common.ExteriorForm

open MeasureTheory Set Matrix
open Common.CellForm

noncomputable section

/-- **Step 1, conclusion (a).** `𝓕 = Σ_K J_K + 𝓠_Ω(U)`, with the sums and integrals of `𝓠` and
of the holds existing; the rows are the same on both sides. -/
def sum_of_cells_statement : Prop :=
  ∀ (G : Globals) (H₀ : ℝ) (nc : ℕ) (cell : Fin nc → CellSpec) (U : Fld) (P : Profile) (D : Outer),
    E1 H₀ cell → Fld.Good G.m quadrant U → E2gradp G cell → E3 G H₀ cell → E4 G H₀ cell → E5 H₀ cell P D →
    HoldSq G cell →
      (QFinite G quadrant U P ∧ HoldFinite G quadrant U) ∧
      (∀ i, QFinite G (cell i).K.set U P ∧ HoldFinite G (cell i).K.set U) ∧
      QFinite G (outside H₀) U P ∧
      bigF G cell U P = (∑ i, JK G (cell i) U P) + Qform G (outside H₀) U P

/-- **Step 2, conclusion (b).** `𝓠_Ω(U) ≥ Σ_ι o_ι^Ω`, over all labels. -/
def single_labels_statement : Prop :=
  ∀ (G : Globals) (H₀ : ℝ) (nc : ℕ) (cell : Fin nc → CellSpec) (U : Fld) (P : Profile) (D : Outer),
    0 < H₀ → Fld.Good G.m quadrant U → E3 G H₀ cell → E5 H₀ cell P D →
      QFinite G (outside H₀) U P ∧
      (∀ ι, Integrable (outDens G D U ι) (muA (outside H₀))) ∧
      (Summable fun ι : Label => oOut G H₀ D U ι) ∧
      ∑' ι : Label, oOut G H₀ D U ι ≤ Qform G (outside H₀) U P

/-- **Step 3.** A label that the test at points covers, itself or its negative: the integrand of `o_ι^Ω` is not
negative. (That `n ≠ 0` or `|l| > lmax` stands only in (E8).) -/
def tested_labels_statement : Prop :=
  ∀ (G : Globals) (H₀ : ℝ) (nc : ℕ) (cell : Fin nc → CellSpec) (U : Fld) (P : Profile) (D : Outer),
    0 < H₀ → Fld.Good G.m quadrant U → IsRealField quadrant U → E3 G H₀ cell → E5 H₀ cell P D →
    ∀ ι : Label, E6 G H₀ D ι ∨ E6 G H₀ D (-ι) →
      (∀ᵐ x ∂muA (outside H₀), 0 ≤ outDens G D U ι x) ∧ 0 ≤ oOut G H₀ D U ι

/-- **Step 5.** The labels with `n = 0` that the numbers of (E7) cover: `o_{(0,l)}^Ω ≥ 0`. -/
def zero_labels_statement : Prop :=
  ∀ (G : Globals) (H₀ : ℝ) (nc : ℕ) (cell : Fin nc → CellSpec) (U : Fld) (P : Profile) (D : Outer),
    0 < H₀ → Fld.Good G.m quadrant U → IsRealField quadrant U → Lines H₀ U → E3 G H₀ cell → E5 H₀ cell P D →
    ∀ l : ℤ, E7 G H₀ D (0, l) ∨ E7 G H₀ D (0, -l) →
      Integrable (outDens G D U (0, l)) (muA (outside H₀)) ∧ 0 ≤ oOut G H₀ D U (0, l)

/-- **The theorem of section 2**: (a), (b), (c), and so `𝓕 ≥ Σ_K J_K`, with the sums and integrals of `𝓠`, of the
holds and of the `o_ι^Ω` existing; the rows are the same on both sides. -/
def outside_nonneg_statement : Prop :=
  ∀ (G : Globals) (H₀ : ℝ) (nc : ℕ) (cell : Fin nc → CellSpec) (U : Fld) (P : Profile) (D : Outer),
    E1 H₀ cell → Fld.Good G.m quadrant U → IsRealField quadrant U → Lines H₀ U → E2gradp G cell →
    E3 G H₀ cell → E4 G H₀ cell → E5 H₀ cell P D → HoldSq G cell → E8 G H₀ D →
      -- (a)
      (QFinite G quadrant U P ∧ HoldFinite G quadrant U ∧ QFinite G (outside H₀) U P ∧
        ∀ i, QFinite G (cell i).K.set U P ∧ HoldFinite G (cell i).K.set U) ∧
      bigF G cell U P = (∑ i, JK G (cell i) U P) + Qform G (outside H₀) U P ∧
      -- (b)
      ((∀ ι : Label, Integrable (outDens G D U ι) (muA (outside H₀))) ∧
        (Summable fun ι : Label => oOut G H₀ D U ι) ∧
        ∑' ι : Label, oOut G H₀ D U ι ≤ Qform G (outside H₀) U P) ∧
      -- (c)
      (∀ ι : Label, 0 ≤ oOut G H₀ D U ι) ∧
      (∀ ι : Label, ι.1 ≠ 0 ∨ (G.lmax : ℤ) < |ι.2| → ∀ᵐ x ∂muA (outside H₀), 0 ≤ outDens G D U ι x) ∧
      -- nothing negative is left outside the square of the cells
      (∑ i, JK G (cell i) U P) ≤ bigF G cell U P

end

end Common.ExteriorForm
