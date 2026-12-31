import Mathlib

open scoped BigOperators ComplexConjugate
open Polynomial
namespace NSOrbit

noncomputable def trigSum {E : Type} [AddCommGroup E] [Module ℂ E] (n : ℕ) (c : ℤ → E) (θ : ℝ) : E :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) • c k

def Covers (X : Set ℝ) (δ : ℝ) : Prop := ∀ θ : ℝ, ∃ x ∈ X, ∃ k : ℤ, |θ - x - 2 * Real.pi * k| ≤ δ

def TrigCovering : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) (c : ℤ → E) (X : Set ℝ) (δ B : ℝ),
    0 ≤ δ → n * δ ≤ Real.pi / 2 → Covers X δ →
    (∀ x ∈ X, ‖trigSum n c x‖ ≤ B) → ∀ θ : ℝ, ‖trigSum n c θ‖ * Real.cos (n * δ) ≤ B

noncomputable def cellField {E : Type} [AddCommGroup E] [Module ℂ E] {ι κ : Type} [Fintype ι] [Fintype κ]
    (H : Finset (ℤ × ℤ)) (P : ι → ℝ[X]) (R : κ → ℝ[X]) (c : ℤ × ℤ → ι → κ → E) (u v θ σ : ℝ) : E :=
  ∑ h ∈ H, Complex.exp (((h.1 : ℂ) * θ + (h.2 : ℂ) * σ) * Complex.I) •
    ∑ a, ∑ b, (((P a).eval u * (R b).eval v : ℝ) : ℂ) • c h a b

def CellCovering : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ι κ : Type) [Fintype ι] [Fintype κ] (H : Finset (ℤ × ℤ))
    (P : ι → ℝ[X]) (R : κ → ℝ[X]) (c : ℤ × ℤ → ι → κ → E) (m₁ m₂ n₁ n₂ : ℕ) (X₁ X₂ Y₁ Y₂ : Set ℝ) (δ₁ δ₂ ε₁ ε₂ B : ℝ),
    (∀ a, (P a).natDegree ≤ m₁) → (∀ b, (R b).natDegree ≤ m₂) → (∀ h ∈ H, h.1.natAbs ≤ n₁ ∧ h.2.natAbs ≤ n₂) →
    0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ ε₁ → 0 ≤ ε₂ →
    m₁ * δ₁ ≤ Real.pi / 2 → m₂ * δ₂ ≤ Real.pi / 2 → n₁ * ε₁ ≤ Real.pi / 2 → n₂ * ε₂ ≤ Real.pi / 2 →
    Covers X₁ δ₁ → Covers X₂ δ₂ → Covers Y₁ ε₁ → Covers Y₂ ε₂ →
    (∀ α ∈ X₁, ∀ β ∈ X₂, ∀ θ ∈ Y₁, ∀ σ ∈ Y₂, ‖cellField H P R c (Real.cos α) (Real.cos β) θ σ‖ ≤ B) →
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ θ σ : ℝ,
      ‖cellField H P R c u v θ σ‖ *
        (Real.cos (m₁ * δ₁) * Real.cos (m₂ * δ₂) * Real.cos (n₁ * ε₁) * Real.cos (n₂ * ε₂)) ≤ B

def CellCoveringUpper : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (H : Finset (ℤ × ℤ))
    (P : ι → ℝ[X]) (R : κ → ℝ[X]) (c : ℤ × ℤ → ι → κ → ℂ) (m₁ m₂ n₁ n₂ : ℕ) (X₁ X₂ Y₁ Y₂ : Set ℝ)
    (δ₁ δ₂ ε₁ ε₂ L U F : ℝ),
    (∀ a, (P a).natDegree ≤ m₁) → (∀ b, (R b).natDegree ≤ m₂) → (∀ h ∈ H, h.1.natAbs ≤ n₁ ∧ h.2.natAbs ≤ n₂) →
    0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ ε₁ → 0 ≤ ε₂ →
    m₁ * δ₁ ≤ Real.pi / 2 → m₂ * δ₂ ≤ Real.pi / 2 → n₁ * ε₁ ≤ Real.pi / 2 → n₂ * ε₂ ≤ Real.pi / 2 →
    Covers X₁ δ₁ → Covers X₂ δ₂ → Covers Y₁ ε₁ → Covers Y₂ ε₂ →
    1 ≤ F * (Real.cos (m₁ * δ₁) * Real.cos (m₂ * δ₂) * Real.cos (n₁ * ε₁) * Real.cos (n₂ * ε₂)) →
    (∀ α ∈ X₁, ∀ β ∈ X₂, ∀ θ ∈ Y₁, ∀ σ ∈ Y₂, (cellField H P R c (Real.cos α) (Real.cos β) θ σ).re ∈ Set.Icc L U) →
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ θ σ : ℝ,
      (cellField H P R c u v θ σ).re ≤ (U + L) / 2 + F * ((U - L) / 2)

def CircleChain : Prop :=
  ∀ (M : ℕ) (w : ℕ → ℂ) (δ : ℝ), 0 < M → w M = w 0 → 0 ≤ δ → δ ≤ 3 / 2 → (∀ p < M, w p ≠ 0) →
    (∀ p < M, 0 < (conj (w p) * w (p + 1)).im) →
    (∀ p < M, (1 - (2 * δ) ^ 2 / 2 + (2 * δ) ^ 4 / 24) * (‖w p‖ * ‖w (p + 1)‖) ≤ (conj (w p) * w (p + 1)).re) →
    Covers {x | ∃ p < M, x = Complex.arg (w p)} δ

def CosBounds : Prop :=
  ∀ x : ℝ, 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧ Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24

def EqualSamples : Prop :=
  ∀ (M : ℕ) (φ : ℝ), 0 < M → Covers {x | ∃ p < M, x = φ + 2 * Real.pi * p / M} (Real.pi / M)
end NSOrbit
