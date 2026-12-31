import Audit.cells.cell_geometry

/-!
# `curl_of` and the curl in cylinder coordinates

Page: `cell_geometry.md`, section `curl_of`. `CylCurl.cylCurl_mode` is the identity for one Fourier mode;
`curl_of.contract_curl` joins it with the enclosure of the three differences.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace CylCurl

/-- The curl in cylinder coordinates `(r, θ, z)` of the field `u` with components `u 0` (radial), `u 1` (angular), `u 2` (axial). -/
noncomputable def cylCurl (u : Fin 3 → ℝ → ℝ → ℝ → ℂ) (r θ z : ℝ) : Fin 3 → ℂ :=
  ![(1 / (r : ℂ)) * deriv (fun t => u 2 r t z) θ - deriv (fun t => u 1 r θ t) z,
    deriv (fun t => u 0 r θ t) z - deriv (fun t => u 2 t θ z) r,
    (1 / (r : ℂ)) * deriv (fun t : ℝ => (t : ℂ) * u 1 t θ z) r - (1 / (r : ℂ)) * deriv (fun t => u 0 r t z) θ]

/-- The gradient array of one Fourier mode `v(r,z) e^{ikθ}`: first index the component `a`, second the direction
(0 radial, 1 angular, 2 axial). -/
noncomputable def modeGrad (k : ℤ) (v : Fin 3 → ℝ → ℝ → ℂ) (r z : ℝ) (a b : Fin 3) : ℂ :=
  if b = 0 then deriv (fun t => v a t z) r
  else if b = 1 then
    (Complex.I * (k : ℂ) * v a r z + (![-(v 1 r z), v 0 r z, 0] : Fin 3 → ℂ) a) / (r : ℂ)
  else deriv (fun t => v a r t) z

private lemma vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma deriv_mul_exp_mode (a : ℂ) (k : ℤ) (θ : ℝ) :
    deriv (fun t : ℝ => a * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) θ =
      Complex.I * (k : ℂ) * a * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.I * (k : ℂ) * z) (Complex.I * (k : ℂ) * 1) (θ : ℂ) :=
    (hasDerivAt_id' (θ : ℂ)).const_mul (Complex.I * (k : ℂ))
  have h2 : HasDerivAt (fun z : ℂ => Complex.exp (Complex.I * (k : ℂ) * z))
      (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * (Complex.I * (k : ℂ) * 1)) (θ : ℂ) :=
    h1.cexp
  have h3 : HasDerivAt (fun z : ℂ => a * Complex.exp (Complex.I * (k : ℂ) * z))
      (a * (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * (Complex.I * (k : ℂ) * 1))) (θ : ℂ) :=
    h2.const_mul a
  have h4 : HasDerivAt (fun t : ℝ => a * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
      (a * (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * (Complex.I * (k : ℂ) * 1))) θ :=
    h3.comp_ofReal
  rw [h4.deriv]
  ring

private lemma deriv_ofReal_mul_mode (f : ℝ → ℂ) (c : ℂ) (r : ℝ)
    (hf : DifferentiableAt ℝ f r) :
    deriv (fun t : ℝ => (t : ℂ) * (f t * c)) r =
      f r * c + (r : ℂ) * (deriv f r * c) := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r :=
    (hasDerivAt_id' (r : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => f t * c) (deriv f r * c) r :=
    hf.hasDerivAt.mul_const c
  have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * (f t * c))
      (1 * (f r * c) + (r : ℂ) * (deriv f r * c)) r :=
    h1.mul h2
  rw [h3.deriv, one_mul]

theorem cylCurl_mode (k : ℤ) (v : Fin 3 → ℝ → ℝ → ℂ) (r θ z : ℝ) (hr : r ≠ 0)
    (hv : DifferentiableAt ℝ (fun t => v 1 t z) r) (c : Fin 3) :
    cylCurl (fun a s t w => v a s w * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) r θ z c
      = (modeGrad k v r z (c + 2) (c + 1) - modeGrad k v r z (c + 1) (c + 2))
          * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have e2 : deriv (fun t : ℝ => (t : ℂ) * (v 1 t z * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))) r =
      v 1 r z * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
        + (r : ℂ) * (deriv (fun t => v 1 t z) r * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) :=
    deriv_ofReal_mul_mode (fun t => v 1 t z) _ r hv
  fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cylCurl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, modeGrad, Fin.reduceAdd, Fin.reduceEq, reduceIte, e2, deriv_mul_exp_mode,
      deriv_mul_const_field] <;>
    field_simp <;> ring

end CylCurl

namespace cells.cell_geometry

/-- **`curl_of`, the curl.** Column `j` of the matrices belongs to the mode `v j (r,z) e^{ikθ}`, row `i` to a linear
functional `φ i j` of functions of `(r,z)`, `r ≠ 0`. If `A a b` encloses these functionals of `s_ab` (the gradient
array `CylCurl.modeGrad`), then `curl_of` encloses the same functionals of the three components of the curl of the
mode in cylinder coordinates (at `θ = 0`; at any `θ` there is the factor `e^{ikθ}`, `CylCurl.cylCurl_mode`). -/
theorem curl_of.contract_curl (M : ArithModel) {kd : Kind} {m n : ℕ} (A : Fin 3 → Fin 3 → BallMat kd m n) (k : ℤ)
    (v : Fin n → Fin 3 → ℝ → ℝ → ℂ)
    (smooth : ∀ j (r z : ℝ), r ≠ 0 → DifferentiableAt ℝ (fun t => v j 1 t z) r)
    (φ : Fin m → Fin n → (({p : ℝ × ℝ // p.1 ≠ 0} → ℂ) →ₗ[ℂ] ℂ))
    (encloses : ∀ a b, EnclosesMat (A a b)
      (Matrix.of fun i j => φ i j fun p => CylCurl.modeGrad k (v j) p.1.1 p.1.2 a b)) (c : Fin 3) :
    EnclosesMat (curl_of M A c) (Matrix.of fun i j => φ i j fun p =>
      CylCurl.cylCurl (fun a s t w => v j a s w * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) p.1.1 0 p.1.2 c) := by
  intro i j
  have e : (fun p : {p : ℝ × ℝ // p.1 ≠ 0} =>
        CylCurl.cylCurl (fun a s t w => v j a s w * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) p.1.1 0 p.1.2 c)
      = (fun p => CylCurl.modeGrad k (v j) p.1.1 p.1.2 (c + 2) (c + 1))
        - (fun p => CylCurl.modeGrad k (v j) p.1.1 p.1.2 (c + 1) (c + 2)) := by
    funext p
    rw [CylCurl.cylCurl_mode k (v j) p.1.1 0 p.1.2 p.2 (smooth j _ _ p.2)]
    simp
  rw [Matrix.of_apply, e, map_sub]
  exact ballSub_encloses M (encloses _ _ i j) (encloses _ _ i j)

end cells.cell_geometry

#print axioms cells.cell_geometry.curl_of.contract_curl
