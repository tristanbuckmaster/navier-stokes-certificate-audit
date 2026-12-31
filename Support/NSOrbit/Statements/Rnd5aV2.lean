import NSOrbit.Statements.Rnd5aA

open scoped BigOperators Classical
open NSOrbit.Rnd3a NSOrbit.Rnd5a NSOrbit.Rnd5aA

namespace NSOrbit

def RND_400_V2 : Prop :=
  (∀ (M : ArithModel) (j k : ℕ) (X Y : ℝ) (X' Y' : Float64Val),
    0 ≤ X → 0 ≤ Y → X'.IsFin → Y'.IsFin → HasCount j X X'.val → HasCount k Y Y'.val →
    (InNormRange (X'.val * Y'.val) → HasCount (j + k + 1) (X * Y) (M.mul_rn X' Y').val) ∧
    (0 < Y → InNormRange (X'.val / Y'.val) →
      HasCount (j + k + 1) (X / Y) (M.div_rn X' Y').val)) ∧
  (∀ (M : ArithModel) (j k : ℕ) (X Y : ℝ) (X' Y' : Float64Val),
    0 ≤ X → 0 ≤ Y → X'.IsFin → Y'.IsFin → HasCount j X X'.val → HasCount k Y Y'.val →
    |X'.val + Y'.val| ≤ omegaMax →
    HasCount (max j k + 1) (X + Y) (M.add_rn X' Y').val) ∧
  (∀ (M : ArithModel) (n : ℕ) (_hn : 0 < n) (ks : Fin n → ℕ) (Xs : Fin n → ℝ)
    (Xs' : Fin n → Float64Val) (s' : Float64Val),
    (∀ i, 0 ≤ Xs i) → (∀ i, (Xs' i).IsFin) → (∀ i, HasCount (ks i) (Xs i) (Xs' i).val) →
    OutsideFactsV3.IsSumTreeResult M Xs' s' → s'.IsFin →
    HasCount (Finset.univ.sup ks + (n - 1)) (∑ i, Xs i) s'.val) ∧
  (∀ (M : ArithModel) (k : ℕ) (X : ℝ) (X' : Float64Val),
    0 ≤ X → X'.IsFin → HasCount k X X'.val →
    (InNormRange (Real.sqrt X'.val) →
      HasCount ((k + 1) / 2 + 1) (Real.sqrt X) (M.sqrt_rn X').val) ∧
    (InNormRange (X'.val * X'.val) →
      HasCount (2 * k + 1) (X * X) (M.mul_rn X' X').val)) ∧
  (∀ (M : ArithModel) (L : ArithLibsV5) (site j k : ℕ) (X Y : ℝ) (X' Y' : Float64Val),
    HLib M L → 0 ≤ X → 0 ≤ Y → X'.IsFin → Y'.IsFin →
    HasCount j X X'.val → HasCount k Y Y'.val →
    (∀ p : ℕ, (p = 2 ∨ p = 3) →
      HasCount (p * j + 8) (X ^ p) (L.powIntHost site X'.val (p : ℤ))) ∧
    HasCount ((j + 1) / 2 + 8) (Real.sqrt X) (L.powHost site X'.val (1 / 2)) ∧
    HasCount (max j k + 8) (Real.sqrt (X ^ 2 + Y ^ 2)) (L.hypotHost site X'.val Y'.val)) ∧
  (∀ (n : ℕ), (n : ℝ) * u ≤ 1 / 10 ^ 3 →
    1 - (n : ℝ) * u ≤ (1 - u) ^ n ∧
    ((1 - u) ^ n)⁻¹ ≤ 1 + (n : ℝ) * u + 2 * (n : ℝ) ^ 2 * u ^ 2)

end NSOrbit
