import NSOrbit.Statements.Rnd3aA

open NSOrbit.Rnd3a

namespace NSOrbit

theorem rnd_208 : RND_208 := by
  have hlo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hhi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  refine ⟨?_, ?_, ?_⟩
  · norm_num [piBelow, piDouble]
  · have : piDouble < (3.14159265358979323846 : ℝ) := by norm_num [piDouble]
    linarith
  · have : (3.14159265358979323847 : ℝ) < piDouble * (1 + u / 2) := by norm_num [piDouble, u]
    linarith

end NSOrbit
