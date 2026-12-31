import Audit.bounds.SubCellFull
import Audit.bounds.SubCellExampleRun

/-!
# `_sub_cell_suprema.contract`: an example in the branch without labels

`Limits` and `Ok` hold together for the sub-cell of `SubCellExampleData.lean` with `L0 = 10` and no label, in every
model of the arithmetic. **No example shows that the hypotheses of `LabelRun` (with labels) can hold together.**
-/

open NSOrbit NSOrbit.KitFloat Common

namespace bounds.second_model_suprema.SubCell.Ex

open bounds.second_model_suprema bounds.second_model_suprema.SubCell

variable (M : ArithModel)

/-- The same sub-cell without labels. -/
noncomputable def dat0 : Data 0 1 1 :=
  { dat M (lit M 10) with beta := Fin.elim0, coef := fun h => h.elim0, ex := fun h => h.elim0, e := fun h => h.elim0 }

theorem no_label_holds : Limits M (dat0 M) ∧ Ok (noLabel M (dat0 M)) ∧
    ConcludesAll (dat0 M) (fun h => h.elim0) (fun h => h.elim0) (fun h => h.elim0) (noLabel M (dat0 M)) := by
  obtain ⟨s, a1, a2, a3, a4, a5, a6, a7⟩ := speed_hypotheses_hold M
  have lim : Limits M (dat0 M) := ⟨⟨s.fin, s.ta0, s.tb1, s.wideT, s.ha0, s.hb1, s.wideX, s.leastT0, s.leastT1,
    s.leastX0, s.leastX1⟩, a1, a2, a3, a4, a5, a6⟩
  have ok : Ok (noLabel M (dat0 M)) := ⟨trivial, trivial, trivial, trivial, trivial, a7, a7⟩
  exact ⟨lim, ok, _sub_cell_suprema.contract M _ lim (Or.inl ⟨rfl, rfl⟩) ok⟩

end bounds.second_model_suprema.SubCell.Ex

#print axioms bounds.second_model_suprema.SubCell.Ex.no_label_holds
