import Mathlib

open scoped BigOperators ComplexConjugate
open Polynomial

namespace NSOrbit

noncomputable def bernsteinA (ρ : ℝ) : ℝ := (ρ + ρ⁻¹) / 2

noncomputable def bernsteinB (ρ : ℝ) : ℝ := (ρ - ρ⁻¹) / 2

def bernsteinEllipse (ρ : ℝ) : Set ℂ :=
  {z : ℂ | (z.re / bernsteinA ρ) ^ 2 + (z.im / bernsteinB ρ) ^ 2 = 1}

def bernsteinRegion (ρ : ℝ) : Set ℂ :=
  {z : ℂ | (z.re / bernsteinA ρ) ^ 2 + (z.im / bernsteinB ρ) ^ 2 ≤ 1}

noncomputable def chebCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : ℝ) (f : ℂ → E) (k : ℕ) : E :=
  ((if k = 0 then (1 : ℂ) else 2) / (2 * Real.pi * Complex.I)) •
    ∮ z in C(0, ρ), z ^ (-(k : ℤ) - 1) • f ((z + z⁻¹) / 2)

def evalPolyE {E : Type} [AddCommGroup E] [Module ℂ E] {n : ℕ}
    (c : Fin (n + 1) → E) (z : ℂ) : E :=
  ∑ k : Fin (n + 1), z ^ k.val • c k

def radialDenom (L0 r_c : ℝ) (t : ℂ) : ℂ :=
  (L0 : ℂ) ^ 2 * t ^ 2 + (r_c : ℂ) ^ 2 * (1 - t) ^ 2

noncomputable def radialPole (L0 r_c : ℝ) : ℂ :=
  (((r_c ^ 2 : ℝ) : ℂ) + ((L0 * r_c : ℝ) : ℂ) * Complex.I) / ((L0 ^ 2 + r_c ^ 2 : ℝ) : ℂ)

noncomputable def radialGapSq (L0 r_c mid A B : ℝ) : ℝ :=
  (max (|(radialPole L0 r_c).re - mid| - A) 0) ^ 2 + (max ((radialPole L0 r_c).im - B) 0) ^ 2

noncomputable def radialWeight (L0 r_c : ℝ) (kt ks kd : ℕ) (t : ℂ) : ℂ :=
  t ^ (-(kt : ℤ)) * (1 - t) ^ (-(ks : ℤ)) * (radialDenom L0 r_c t) ^ (-(kd : ℤ))

noncomputable def angularWeight (ky kv : ℕ) (x : ℂ) : ℂ :=
  (1 - x) ^ (-(ky : ℤ)) * (1 + x) ^ (-(kv : ℤ))

noncomputable def chebZero (n i : ℕ) : ℝ :=
  -Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))

noncomputable def chebTransform (n k i : ℕ) : ℝ :=
  (if k = 0 then (1 : ℝ) else 2) / (n : ℝ) * (-1 : ℝ) ^ k *
    Real.cos ((k : ℝ) * (2 * (i : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))

noncomputable def chebCoeff2D (n_t n_x : ℕ) (V : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  ∑ i ∈ Finset.range n_t, ∑ j ∈ Finset.range n_x,
    (chebTransform n_t a i : ℂ) * V i j * (chebTransform n_x b j : ℂ)

noncomputable def ellipseArcCenter (ρ : ℝ) (N k : ℕ) : ℂ :=
  let φ : ℝ := ((k : ℝ) + 1 / 2) * Real.pi / (N : ℝ)
  ((bernsteinA ρ * Real.cos φ : ℝ) : ℂ) + ((bernsteinB ρ * Real.sin φ : ℝ) : ℂ) * Complex.I

noncomputable def ellipseArcRadius (ρ : ℝ) (N : ℕ) : ℝ :=
  bernsteinA ρ * Real.pi / (2 * (N : ℝ))

noncomputable def bernsteinH (c : ℂ) (r : ℝ) : ℝ :=
  max ((‖c - 1‖ + ‖c + 1‖) / 2 + r) 1

noncomputable def bernsteinR (c : ℂ) (r : ℝ) : ℝ :=
  bernsteinH c r + Real.sqrt ((bernsteinH c r) ^ 2 - 1)

noncomputable def legendreP : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 =>
      C ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) * X * legendreP (n + 1) -
      C (((n : ℝ) + 1) / ((n : ℝ) + 2)) * legendreP n

def SUP_46a : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (ρ M : ℝ) (U : Set ℂ) (f : ℂ → E),
    1 < ρ → 0 ≤ M →
    IsOpen U → bernsteinRegion ρ ⊆ U → AnalyticOnNhd ℂ f U →
    (∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) →
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun k : ℕ => (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) • chebCoeff ρ f k)
        (f (x : ℂ))) ∧
    TendstoUniformlyOn
      (fun N (x : ℝ) => ∑ k ∈ Finset.range N,
        (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) • chebCoeff ρ f k)
      (fun x : ℝ => f (x : ℂ)) Filter.atTop (Set.Icc (-1 : ℝ) 1) ∧
    ‖chebCoeff ρ f 0‖ ≤ M ∧
    ∀ k : ℕ, 1 ≤ k → ‖chebCoeff ρ f k‖ ≤ 2 * M * ρ ^ (-(k : ℤ))

def SUP_46b : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (ρ M : ℝ) (U : Set ℂ) (f : ℂ → E) (n : ℕ),
    1 < ρ → 0 ≤ M →
    IsOpen U → bernsteinRegion ρ ⊆ U → AnalyticOnNhd ℂ f U →
    (∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) →
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖f (x : ℂ) - ∑ k ∈ Finset.range (n + 1),
        (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) • chebCoeff ρ f k‖ ≤
        2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1)

def SUP_46c : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (ρ M : ℝ) (U : Set ℂ) (f : ℂ → E) (n : ℕ),
    1 < ρ → 0 ≤ M → 1 ≤ n →
    IsOpen U → bernsteinRegion ρ ⊆ U → AnalyticOnNhd ℂ f U →
    (∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) →
    (∃ c : Fin (n + 1) → E, ∀ j ≤ n,
      evalPolyE c (Polynomial.Chebyshev.node n j : ℂ) = f (Polynomial.Chebyshev.node n j : ℂ)) ∧
    (∀ c : Fin (n + 1) → E,
      (∀ j ≤ n, evalPolyE c (Polynomial.Chebyshev.node n j : ℂ) =
        f (Polynomial.Chebyshev.node n j : ℂ)) →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖f (x : ℂ) - evalPolyE c (x : ℂ)‖ ≤ 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1))

def EST_17 : Prop :=
  ∀ (n : ℕ) (ρ M : ℝ) (U : Set ℂ) (f : ℂ → ℂ) (p : ℂ[X]),
    1 ≤ n → 1 < ρ → 0 ≤ M →
    IsOpen U → bernsteinRegion ρ ⊆ U → AnalyticOnNhd ℂ f U →
    (∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) →
    p.natDegree ≤ n →
    (∀ j ≤ n, p.eval (Polynomial.Chebyshev.node n j : ℂ) = f (Polynomial.Chebyshev.node n j : ℂ)) →
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖f (x : ℂ) - p.eval (x : ℂ)‖ ≤ 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1)

def EST_18 : Prop :=
  (∀ (a b L0 r_c ρ : ℝ) (kt ks kd : ℕ),
    0 ≤ a → a < b → b ≤ 1 → 0 < L0 → 0 < r_c → 1 < ρ →
    let mid := (a + b) / 2
    let h := (b - a) / 2
    let A := h * bernsteinA ρ
    let B := h * bernsteinB ρ
    let E := {t : ℂ | ((t.re - mid) / A) ^ 2 + (t.im / B) ^ 2 ≤ 1}
    let M := (mid - A) ^ (-(kt : ℤ)) * (1 - mid - A) ^ (-(ks : ℤ)) *
      ((L0 ^ 2 + r_c ^ 2) * radialGapSq L0 r_c mid A B) ^ (-(kd : ℤ))
    (kt = 0 ∨ 0 < mid - A) →
    (ks = 0 ∨ 0 < 1 - mid - A) →
    (kd = 0 ∨ 0 < radialGapSq L0 r_c mid A B) →
    (∃ U : Set ℂ, IsOpen U ∧ E ⊆ U ∧ AnalyticOnNhd ℂ (radialWeight L0 r_c kt ks kd) U) ∧
    ∀ t ∈ E, ‖radialWeight L0 r_c kt ks kd t‖ ≤ M) ∧
  (∀ (a b ρ : ℝ) (ky kv : ℕ),
    -1 ≤ a → a < b → b ≤ 1 → 1 < ρ →
    let mid := (a + b) / 2
    let h := (b - a) / 2
    let A := h * bernsteinA ρ
    let B := h * bernsteinB ρ
    let E := {x : ℂ | ((x.re - mid) / A) ^ 2 + (x.im / B) ^ 2 ≤ 1}
    let M := (1 - mid - A) ^ (-(ky : ℤ)) * (1 + mid - A) ^ (-(kv : ℤ))
    (ky = 0 ∨ 0 < 1 - mid - A) →
    (kv = 0 ∨ 0 < 1 + mid - A) →
    (∃ U : Set ℂ, IsOpen U ∧ E ⊆ U ∧ AnalyticOnNhd ℂ (angularWeight ky kv) U) ∧
    ∀ x ∈ E, ‖angularWeight ky kv x‖ ≤ M)

def SUP_47 : Prop :=
  (∀ (a b L0 r_c ρ : ℝ) (kt ks kd n : ℕ),
    0 ≤ a → a < b → b ≤ 1 → 0 < L0 → 0 < r_c → 1 < ρ → 1 ≤ n →
    let mid := (a + b) / 2
    let rad := (b - a) / 2
    let A := rad * bernsteinA ρ
    let B := rad * bernsteinB ρ
    let M := (mid - A) ^ (-(kt : ℤ)) * (1 - mid - A) ^ (-(ks : ℤ)) *
      ((L0 ^ 2 + r_c ^ 2) * radialGapSq L0 r_c mid A B) ^ (-(kd : ℤ))
    (kt = 0 ∨ 0 < mid - A) →
    (ks = 0 ∨ 0 < 1 - mid - A) →
    (kd = 0 ∨ 0 < radialGapSq L0 r_c mid A B) →
    (∃ U : Set ℂ, IsOpen U ∧ bernsteinRegion ρ ⊆ U ∧
      AnalyticOnNhd ℂ (fun z => radialWeight L0 r_c kt ks kd ((mid : ℂ) + (rad : ℂ) * z)) U ∧
      ∀ z ∈ bernsteinRegion ρ, ‖radialWeight L0 r_c kt ks kd ((mid : ℂ) + (rad : ℂ) * z)‖ ≤ M) ∧
    (∀ p : ℂ[X], p.natDegree ≤ n →
      (∀ k ≤ n,
        p.eval (((mid + rad * Polynomial.Chebyshev.node n k : ℝ) : ℂ)) =
        radialWeight L0 r_c kt ks kd (((mid + rad * Polynomial.Chebyshev.node n k : ℝ) : ℂ))) →
      ∀ t ∈ Set.Icc a b,
        ‖radialWeight L0 r_c kt ks kd (t : ℂ) - p.eval (t : ℂ)‖ ≤
          4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1))) ∧
  (∀ (a b ρ : ℝ) (ky kv n : ℕ),
    -1 ≤ a → a < b → b ≤ 1 → 1 < ρ → 1 ≤ n →
    let mid := (a + b) / 2
    let rad := (b - a) / 2
    let A := rad * bernsteinA ρ
    let M := (1 - mid - A) ^ (-(ky : ℤ)) * (1 + mid - A) ^ (-(kv : ℤ))
    (ky = 0 ∨ 0 < 1 - mid - A) →
    0 < 1 + mid - A →
    (∃ U : Set ℂ, IsOpen U ∧ bernsteinRegion ρ ⊆ U ∧
      AnalyticOnNhd ℂ (fun z => angularWeight ky kv ((mid : ℂ) + (rad : ℂ) * z)) U ∧
      ∀ z ∈ bernsteinRegion ρ, ‖angularWeight ky kv ((mid : ℂ) + (rad : ℂ) * z)‖ ≤ M) ∧
    (∀ p : ℂ[X], p.natDegree ≤ n →
      (∀ k ≤ n,
        p.eval (((mid + rad * Polynomial.Chebyshev.node n k : ℝ) : ℂ)) =
        angularWeight ky kv (((mid + rad * Polynomial.Chebyshev.node n k : ℝ) : ℂ))) →
      ∀ x ∈ Set.Icc a b,
        ‖angularWeight ky kv (x : ℂ) - p.eval (x : ℂ)‖ ≤
          4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1)))

def SUP_60a : Prop :=
  ∀ (n_t n_x D_t D_x : ℕ) (coeff : ℕ → ℕ → ℂ),
    D_t < n_t → D_x < n_x →
    let P : ℂ → ℂ → ℂ := fun u v =>
      ∑ p ∈ Finset.range (D_t + 1), ∑ q ∈ Finset.range (D_x + 1), coeff p q * u ^ p * v ^ q
    let Ctilde := chebCoeff2D n_t n_x (fun i j => P (chebZero n_t i : ℂ) (chebZero n_x j : ℂ))
    ∀ u v : ℂ,
      P u v = ∑ a ∈ Finset.range n_t, ∑ b ∈ Finset.range n_x,
        Ctilde a b * (Polynomial.Chebyshev.T ℂ (a : ℤ)).eval u *
          (Polynomial.Chebyshev.T ℂ (b : ℤ)).eval v

def SUP_60b : Prop :=
  ∀ (n_t n_x : ℕ) (V W : ℕ → ℕ → ℂ) (ε : ℝ),
    1 ≤ n_t → 1 ≤ n_x →
    (∀ i < n_t, ∀ j < n_x, ‖V i j - W i j‖ ≤ ε) →
    ∀ a < n_t, ∀ b < n_x,
      ‖chebCoeff2D n_t n_x V a b - chebCoeff2D n_t n_x W a b‖ ≤ 2 * ε

def SUP_64a : Prop :=
  ∀ (ρ : ℝ) (N : ℕ),
    1 < ρ → 1 ≤ N →
    ∀ z ∈ bernsteinEllipse ρ, 0 ≤ z.im →
      ∃ k < N, ‖z - ellipseArcCenter ρ N k‖ ≤ ellipseArcRadius ρ N

def SUP_64b : Prop :=
  ∀ (c : ℂ) (r : ℝ) (k : ℕ) (z : ℂ),
    0 ≤ r → ‖z - c‖ ≤ r →
    ‖(Polynomial.Chebyshev.T ℂ (k : ℤ)).eval z‖ ≤ (bernsteinR c r) ^ k

def SUP_64c : Prop :=
  ∀ (c : ℂ) (r : ℝ) (k : ℕ) (z : ℂ),
    0 ≤ r → ‖z - c‖ ≤ r →
    ‖((legendreP k).map (algebraMap ℝ ℂ)).eval z‖ ≤ (bernsteinR c r) ^ k

def SUP_65a : Prop :=
  ∀ (g u ρ : ℝ) (N : ℕ) (hN : 1 ≤ N),
    0 < u → 1 < ρ →
    let T : ℂ → ℂ := fun z => (g : ℂ) + (u : ℂ) * z
    let Tk : Fin N → ℂ := fun k => T (ellipseArcCenter ρ N k.val)
    let R : ℝ := u * ellipseArcRadius ρ N
    let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
    ∀ z ∈ bernsteinEllipse ρ,
      ‖T z‖ ≤ Finset.univ.sup' hne (fun k => ‖Tk k‖ + R) ∧
      ‖1 - T z‖ ≤ Finset.univ.sup' hne (fun k => ‖1 - Tk k‖ + R)

def SUP_65b : Prop :=
  ∀ (g u ρ : ℝ) (N : ℕ) (hN : 1 ≤ N),
    0 < u → 1 < ρ →
    let T : ℂ → ℂ := fun z => (g : ℂ) + (u : ℂ) * z
    let Tk : Fin N → ℂ := fun k => T (ellipseArcCenter ρ N k.val)
    let R : ℝ := u * ellipseArcRadius ρ N
    let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
    (0 < g - u * bernsteinA ρ →
      (∃ U : Set ℂ, IsOpen U ∧ bernsteinRegion ρ ⊆ U ∧ AnalyticOnNhd ℂ (fun z => (T z)⁻¹) U) ∧
      (0 < Finset.univ.inf' hne (fun k => ‖Tk k‖ - R) →
        ∀ z ∈ bernsteinEllipse ρ,
          ‖(T z)⁻¹‖ ≤ (Finset.univ.inf' hne (fun k => ‖Tk k‖ - R))⁻¹)) ∧
    (g + u * bernsteinA ρ < 1 →
      (∃ U : Set ℂ, IsOpen U ∧ bernsteinRegion ρ ⊆ U ∧
        AnalyticOnNhd ℂ (fun z => (1 - T z)⁻¹) U) ∧
      (0 < Finset.univ.inf' hne (fun k => ‖1 - Tk k‖ - R) →
        ∀ z ∈ bernsteinEllipse ρ,
          ‖(1 - T z)⁻¹‖ ≤ (Finset.univ.inf' hne (fun k => ‖1 - Tk k‖ - R))⁻¹))

def SUP_65c : Prop :=
  ∀ (g u ρ S0 : ℝ) (p : ℂ) (N : ℕ) (hN : 1 ≤ N),
    0 < u → 1 < ρ → 0 < S0 →
    let T : ℂ → ℂ := fun z => (g : ℂ) + (u : ℂ) * z
    let Tk : Fin N → ℂ := fun k => T (ellipseArcCenter ρ N k.val)
    let R : ℝ := u * ellipseArcRadius ρ N
    let d : ℂ → ℂ := fun t => (S0 : ℂ) * (t - p) * (t - conj p)
    let z_p : ℂ := (p - (g : ℂ)) / (u : ℂ)
    let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
    let m₁ : ℝ := Finset.univ.inf' hne (fun k => ‖Tk k - p‖ - R)
    let m₂ : ℝ := Finset.univ.inf' hne (fun k => ‖Tk k - conj p‖ - R)
    ρ + ρ⁻¹ < ‖z_p - 1‖ + ‖z_p + 1‖ →
    (∃ U : Set ℂ, IsOpen U ∧ bernsteinRegion ρ ⊆ U ∧ AnalyticOnNhd ℂ (fun z => (d (T z))⁻¹) U) ∧
    (0 < m₁ → 0 < m₂ →
      ∀ z ∈ bernsteinEllipse ρ, ‖(d (T z))⁻¹‖ ≤ (S0 * m₁ * m₂)⁻¹)

def SUP_65d : Prop :=
  (∀ (T Tk : ℂ) (R : ℝ),
    ‖T - Tk‖ ≤ R →
    let R' : ℝ := R * Real.cosh (|Tk.im| + R)
    ‖Complex.sin T - Complex.sin Tk‖ ≤ R' ∧ ‖Complex.cos T - Complex.cos Tk‖ ≤ R') ∧
  (∀ (g u ρ : ℝ),
    0 < u → 1 < ρ →
    0 < g - u * bernsteinA ρ → g + u * bernsteinA ρ < Real.pi →
    ∃ U : Set ℂ, IsOpen U ∧ bernsteinRegion ρ ⊆ U ∧
      AnalyticOnNhd ℂ (fun z => (Complex.sin ((g : ℂ) + (u : ℂ) * z))⁻¹) U)

end NSOrbit
