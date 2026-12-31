import Audit.holds.EnclosuresCellTable
import Audit.holds.EnclosuresCellStages

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: the assumptions of its statement hold together

Helper file of `enclosures.lean`. The statement `HoldErrors.cell.Contract` is not proved. Here: there is a call that
satisfies all its assumptions, the monitor condition `NoEvents` too. The arguments are those of
`EnclosuresCellTable.lean` (`p = 4`, one mode, one hold, coefficients 0), so every majorant is 0 or "not a number".
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.enclosures.celltree
open holds.enclosures.cellproof

namespace holds.enclosures.table

private lemma zn_val {x : Float64Val} (h : ZN x) : x.val = 0 := by
  rcases h with rfl | rfl
  · exact val_float64Zero
  · rfl

/-- With all coefficients 0 no watched product of a call makes an event. -/
lemma noEvents_of_zero (M : ArithModel) {p K k : ℕ} (A : CellArgs p K k)
    (g0 : ∀ f a h m n, A.g f a h m n = (float64Zero, float64Zero)) (f : Fin 2) (a : Fin K) (R : CellRun p k)
    (hR : R ∈ majorants_and_values M A f a) (jet : ℕ × ℕ) (out : CellOut p k) (hout : out ∈ derivatives M A R jet) :
    NoEvents M R out := by
  unfold majorants_and_values at hR
  obtain ⟨T, -, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨raised, hraised, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨A1, hA1, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨Atil, hAtil, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨C1, -, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨C, -, hR⟩ := Prog.mem_bind.1 hR
  rw [Prog.mem_pure] at hR
  subst hR
  unfold derivatives at hout
  obtain ⟨Dv, -, hout⟩ := Prog.mem_bind.1 hout
  obtain ⟨V1, -, hout⟩ := Prog.mem_bind.1 hout
  obtain ⟨V, -, hout⟩ := Prog.mem_bind.1 hout
  obtain ⟨De, -, hout⟩ := Prog.mem_bind.1 hout
  obtain ⟨E1, hE1, hout⟩ := Prog.mem_bind.1 hout
  obtain ⟨E2, hE2, hout⟩ := Prog.mem_bind.1 hout
  obtain ⟨r1, -, hout⟩ := Prog.mem_bind.1 hout
  obtain ⟨r2, -, hout⟩ := Prog.mem_bind.1 hout
  obtain ⟨total, -, hout⟩ := Prog.mem_bind.1 hout
  rw [Prog.mem_pure] at hout
  subst hout
  have small : |(1 / 10 ^ 80 : ℝ)| ≤ omegaMax := by
    rw [abs_of_pos (by positivity)]
    exact le_trans (by norm_num) one_le_omegaMax
  have fl := holds.enclosures.cellproof.floor80 M
  have raised0 : ∀ h m n, raised h m n = float64Zero := by
    intro h m n
    have hh := Prog.mem_each.1 hraised h
    obtain ⟨w, hw, hh⟩ := Prog.mem_bind.1 hh
    rw [Prog.mem_pure] at hh
    rw [hh]
    have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ (lit M (1 / 10 ^ 80)).val :=
      (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -300)).trans fl.2.1
    refine (raised_moduli.contract .complex _ _ _ fl.1 tiny w hw (m, n)).2.1.2 ?_
    change ComplexF.IsFin (A.g f a h m n) ∧ ComplexF.val (A.g f a h m n) = 0
    rw [g0]
    refine ⟨⟨isFin_float64Zero, isFin_float64Zero⟩, ?_⟩
    exact Complex.ext val_float64Zero val_float64Zero
  have zA1 : ∀ h r c, (A1 h r c).val = 0 := fun h r c =>
    val_zero_entry (Prog.mem_any.1 (Prog.mem_each.1 hA1 h) r c)
      (fun j => by rw [raised0 h j c, val_float64Zero, mul_zero])
  have zAt : ∀ h r c, (Atil h r c).val = 0 := fun h r c =>
    val_zero_entry (Prog.mem_any.1 (Prog.mem_each.1 hAtil h) r c) (fun j => by rw [zA1 h r j, zero_mul])
  have zE1 : ∀ h r c, (E1 h r c).val = 0 := fun h r c =>
    val_zero_entry (Prog.mem_any.1 (Prog.mem_each.1 hE1 h) r c) (fun j => by rw [zAt h j c, mul_zero])
  have zE2 : ∀ h r c, (E2 h r c).val = 0 := fun h r c =>
    val_zero_entry (Prog.mem_any.1 (Prog.mem_each.1 hE2 h) r c) (fun j => by rw [zE1 h r j, zero_mul])
  refine ⟨fun h r c j => Or.inl ?_, fun h r c j => Or.inl ?_, fun h r c j => Or.inl ?_, fun h r c j => Or.inl ?_,
    fun h m n => Or.inl (zE2 h m n)⟩
  · dsimp only; rw [raised0, val_float64Zero, mul_zero]
  · dsimp only; rw [zA1 _ _ _, zero_mul]
  · dsimp only; rw [zAt _ _ _, mul_zero]
  · dsimp only; rw [zE1 _ _ _, zero_mul]

/-- The four assumptions of `HoldErrors.cell.Contract` hold together. -/
theorem _root_.holds.enclosures.HoldErrors.cell.exists_call (M : ArithModel) :
    ∃ (A : CellArgs 4 1 1) (X : Fin 2 → Matrix (Fin (4 + 2)) (Fin (4 + 2)) ℝ) (H : Fin 2 → ℝ), CellFacts M A X H ∧
      ∃ R : Fin 2 → CellRun 4 1, (∀ f, R f ∈ majorants_and_values M A f 0) ∧
        ∃ out, out ∈ derivatives M A (R 0) (0, 0) ∧ NoEvents M (R 0) out := by
  refine ⟨table.A M, table.X, table.H, table.facts M, ?_⟩
  choose R hR using fun f => majorants_and_values_exists M (table.A M) f 0
  obtain ⟨out, hout⟩ := derivatives_exists M (table.A M) (R 0) (0, 0)
  exact ⟨R, hR, out, hout, noEvents_of_zero M (table.A M) (fun _ _ _ _ _ => rfl) 0 0 (R 0) (hR 0) (0, 0) out hout⟩

end holds.enclosures.table

#print axioms holds.enclosures.HoldErrors.cell.exists_call
