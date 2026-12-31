import Mathlib
import NSOrbit.Statements.ChebyshevSeries
import NSOrbit.Proofs.Sup46cMain

namespace NSOrbit

theorem est_17 : EST_17 := by
  intro n ρ M U f p hn hρ hM hU hsub hf hbound hdeg hinterp x hx
  let c : Fin (n + 1) → ℂ := fun k => p.coeff k.val
  have heval : ∀ z : ℂ, evalPolyE c z = p.eval z := by
    intro z
    simp only [evalPolyE, c, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k * p.coeff k)]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hspec := (sup_46c ℂ ρ M U f n hρ hM hn hU hsub hf hbound).2 c
  have hinterp' : ∀ j ≤ n, evalPolyE c (Polynomial.Chebyshev.node n j : ℂ) =
      f (Polynomial.Chebyshev.node n j : ℂ) := by
    intro j hj
    rw [heval]
    exact hinterp j hj
  simpa [heval] using hspec hinterp' x hx

end NSOrbit
