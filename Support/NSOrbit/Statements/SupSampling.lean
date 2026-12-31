import NSOrbit.Statements.Sampling

open scoped BigOperators
open Polynomial
namespace NSOrbit

def SUP_01 : Prop :=
  ∀ (n : ℕ) (c : ℤ → ℂ) (T : ℝ → ℝ) (a₀ M s : ℝ),
    1 ≤ n →
    (∀ a : ℝ, (T a : ℂ) = trigSum n c a) →
    (∀ a : ℝ, |T a| ≤ M) →
    T a₀ = M → 0 < M →
    |s| ≤ Real.pi / (n : ℝ) →
    M * Real.cos ((n : ℝ) * s) ≤ T (a₀ + s)

def SUP_02 : Prop :=
  ∀ (n : ℕ) (c : ℤ → ℂ) (T : ℝ → ℝ) (X : Set ℝ) (d B : ℝ),
    (∀ a : ℝ, (T a : ℂ) = trigSum n c a) →
    X.Nonempty → 0 ≤ d →
    Covers X d →
    (n : ℝ) * d < Real.pi / 2 →
    (∀ x ∈ X, |T x| ≤ B) →
    ∀ a : ℝ, |T a| ≤ B / Real.cos ((n : ℝ) * d)

def SUP_03 : Prop :=
  ∀ (n N : ℕ) (c : ℤ → ℂ) (T : ℝ → ℝ) (B : ℝ),
    1 ≤ N →
    (∀ a : ℝ, (T a : ℂ) = trigSum n c a) →
    2 * n < N →
    (∀ s : Fin N, |T (2 * Real.pi * (s.val : ℝ) / (N : ℝ))| ≤ B) →
    ∀ a : ℝ, |T a| ≤ B / Real.cos (Real.pi * (n : ℝ) / (N : ℝ))

def SUP_04 : Prop :=
  ∀ (n N : ℕ) (p : ℝ[X]) (θ : Fin N → ℝ) (d B : ℝ),
    1 ≤ N → p.natDegree ≤ n →
    (∀ i : Fin N, θ i ∈ Set.Icc 0 Real.pi) →
    0 ≤ d →
    (∀ a ∈ Set.Icc 0 Real.pi, ∃ i : Fin N, |a - θ i| ≤ d) →
    (n : ℝ) * d < Real.pi / 2 →
    (∀ i : Fin N, |p.eval (Real.cos (θ i))| ≤ B) →
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ B / Real.cos ((n : ℝ) * d)

def SUP_05 : Prop :=
  ∀ (n N : ℕ) (p : ℝ[X]) (B : ℝ),
    p.natDegree ≤ n →
    n < N →
    (∀ i : Fin N,
      |p.eval (Real.cos ((2 * (i.val : ℝ) + 1) * Real.pi / (2 * (N : ℝ))))| ≤ B) →
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |p.eval x| ≤ B / Real.cos (Real.pi * (n : ℝ) / (2 * (N : ℝ)))

def SUP_06 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (nrm : V → ℝ) (I : Type) (X : Set I) (A : Submodule ℝ (I → ℝ)) (c : ℝ) (f : I → V) (B : ℝ),
    (∀ v : V, 0 ≤ nrm v) →
    1 ≤ c →
    (∀ g ∈ A, ∀ b : ℝ, (∀ y ∈ X, |g y| ≤ b) → ∀ x : I, |g x| ≤ c * b) →
    (∀ w : V, ∃ h : V →ₗ[ℝ] ℝ, h w = nrm w ∧ ∀ v : V, |h v| ≤ nrm v) →
    (∀ h : V →ₗ[ℝ] ℝ, (fun x : I => h (f x)) ∈ A) →
    (∀ y ∈ X, nrm (f y) ≤ B) →
    ∀ x : I, nrm (f x) ≤ c * B

def SUP_07 : Prop :=
  ∀ (p : ℕ) (I : Fin p → Type) (X : ∀ j : Fin p, Set (I j))
    (A : ∀ j : Fin p, Submodule ℝ (I j → ℝ)) (c : Fin p → ℝ)
    (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (nrm : V → ℝ) (f : (∀ j : Fin p, I j) → V) (B : ℝ),
    (∀ j : Fin p, (X j).Nonempty) →
    (∀ j : Fin p, 1 ≤ c j) →
    (∀ v : V, 0 ≤ nrm v) →
    (∀ w : V, ∃ h : V →ₗ[ℝ] ℝ, h w = nrm w ∧ ∀ v : V, |h v| ≤ nrm v) →
    (∀ j : Fin p, ∀ g ∈ A j, ∀ b : ℝ, (∀ y ∈ X j, |g y| ≤ b) → ∀ x : I j, |g x| ≤ c j * b) →
    (∀ (j : Fin p) (x : ∀ i : Fin p, I i) (h : V →ₗ[ℝ] ℝ),
      (fun t : I j => h (f (Function.update x j t))) ∈ A j) →
    (∀ x : (∀ j : Fin p, I j), (∀ j : Fin p, x j ∈ X j) → nrm (f x) ≤ B) →
    ∀ x : (∀ j : Fin p, I j), nrm (f x) ≤ (∏ j : Fin p, c j) * B

def SUP_08 : Prop :=
  ∀ (I : Type) (X : Set I) (f : I → ℝ) (c L U : ℝ),
    1 ≤ c →
    (∀ (a b : ℝ), (∀ y ∈ X, |f y + a| ≤ b) → ∀ x : I, |f x + a| ≤ c * b) →
    X.Nonempty →
    (∀ y ∈ X, L ≤ f y ∧ f y ≤ U) →
    ∀ x : I, f x ≤ (U + L) / 2 + c * ((U - L) / 2)

def SUP_09 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (nrm : V → ℝ) (I : Type) (X : Set I) (A : Submodule ℝ (I → ℝ)) (c : ℝ)
    (f : I → V) (w : V) (A₀ D : ℝ),
    (∀ v : V, 0 ≤ nrm v) →
    1 ≤ c →
    (∀ g ∈ A, ∀ b : ℝ, (∀ y ∈ X, |g y| ≤ b) → ∀ x : I, |g x| ≤ c * b) →
    (∀ u : V, ∃ h : V →ₗ[ℝ] ℝ, h u = nrm u ∧ ∀ v : V, |h v| ≤ nrm v) →
    (∀ h : V →ₗ[ℝ] ℝ, (fun x : I => h (f x)) ∈ A) →
    (∀ a : ℝ, (fun _ : I => a) ∈ A) →
    X.Nonempty →
    (∀ y ∈ X, nrm (f y) ≤ A₀ ∧ nrm (f y - w) ≤ D) →
    ∀ x : I, nrm (f x) ≤ A₀ + (c - 1) * D

noncomputable def gaussAngles {N : ℕ} (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  Real.arccos (2 * y ⟨N - 1 - i.val, by omega⟩ - 1)

noncomputable def gaussCoveringRadius {N : ℕ} (hN : 1 ≤ N) (θ : Fin N → ℝ) : ℝ :=
  Finset.univ.fold max
    (max (θ ⟨0, hN⟩) (Real.pi - θ ⟨N - 1, by omega⟩))
    (fun i : Fin (N - 1) => (θ ⟨i.val + 1, by omega⟩ - θ ⟨i.val, by omega⟩) / 2)

def SUP_35 : Prop :=
  ∀ (N : ℕ) (hN : 1 ≤ N) (y : Fin N → ℝ),
    (∀ i : Fin N, y i ∈ Set.Ioo (0 : ℝ) 1) →
    StrictMono y →
    ∀ a ∈ Set.Icc (0 : ℝ) Real.pi,
      ∃ i : Fin N, |a - gaussAngles y i| ≤ gaussCoveringRadius hN (gaussAngles y)

end NSOrbit
