import NSOrbit.Statements.Rnd3aB
import NSOrbit.Proofs.Rnd208Main

open NSOrbit.Rnd3a

namespace NSOrbit

theorem rnd_220 : RND_220 := by
  intro M c mu t B Z x hi lo hc hmu ht hsplit
  have hpi : 0 < piBelow ∧ piBelow < Real.pi := by
    have h208 := rnd_208
    exact ⟨by norm_num [piBelow], lt_trans h208.1 h208.2.1⟩
  rcases hpi with ⟨hpl_pos, hpl_lt⟩
  have hpi_pos : 0 < Real.pi := lt_trans hpl_pos hpl_lt
  refine ⟨?_, ?_, ?_, hsplit.2.2.2.2.2⟩
  · simp only [globalKappaCoefficient]
    have hle : c * mu ^ 2 / (4 * Real.pi) ≤ c * mu ^ 2 / (4 * piBelow) := by
      gcongr
    linarith
  · simp only [globalZetaCoefficient]
    ring
  · simp only [globalZetaCoefficient]
    have heq : (1 / (4 * piBelow * t) + Z) - Z = 1 / (4 * piBelow * t) := by ring
    rw [heq]
    gcongr

end NSOrbit
