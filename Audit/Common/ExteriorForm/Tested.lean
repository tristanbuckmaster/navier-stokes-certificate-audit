import Mathlib.Tactic

/-!
# A label that the tests at points cover (`ExteriorForm.md`, step 3): the pointwise part

This is only the inequality between real numbers at one point of `Ω`. It is **not** the theorem
`Common.ExteriorForm.tested_labels`, which needs the labels, the fields and the integral.

The names are those of the page. `Gs`, `Gw` stand for `|∇s|`, `|∇ω|`, and `S`, `W`, `V` for `|s|`, `|ω|`, `|v|`.
`h`, `e`, `aω`, `as`, `av` are `h°`, `e°`, `a_ω°`, `a_s°`, `a_v°`; `lam`, `g0`, `g1`, `κ`, `ℓ` are `λ°`, `g₀°`, `g₁°`,
`κ°`, `ℓ`. The hypotheses `h𝒜`, `h𝒱`, `hdisc` are the three inequalities of (E6) with
`𝒜 = a_s° − ½κ°g₁°ℓ + 2 min(a_ω° − λ° + e°p₁², 0) + h°p₂²` and `𝒱 = a_v° − ½κ°g₁°/ℓ`.
No sign of `κ`, `g0`, `g1`, `ℓ` is needed.
-/

namespace Common.ExteriorForm

/-- A quadratic form `α S² + β V² - c S V` with `α, β ≥ 0` and `c² ≤ 4αβ` is not negative. -/
private lemma cross_le {α β c S V : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : c ^ 2 ≤ 4 * α * β) :
    c * S * V ≤ α * S ^ 2 + β * V ^ 2 := by
  have h0 : 0 ≤ α * S ^ 2 + β * V ^ 2 := add_nonneg (mul_nonneg hα (sq_nonneg _)) (mul_nonneg hβ (sq_nonneg _))
  have h1 : (c * S * V) ^ 2 ≤ (α * S ^ 2 + β * V ^ 2) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg (S * V))
    nlinarith [sq_nonneg (α * S ^ 2 - β * V ^ 2)]
  exact (abs_le_of_sq_le_sq' h1 h0).2

/-- **Step 3 at one point.** The integrand of `o_ι^Ω` is not negative. -/
theorem tested_labels_pointwise {h e aω as av lam g0 g1 κ ℓ p₁ p₂ σ Gs Gw S W V : ℝ}
    (hh : 0 ≤ h) (he : 0 ≤ e) (hσ : 0 ≤ σ)
    (h𝒜 : σ ≤ as - κ * g1 * ℓ / 2 + 2 * min (aω - lam + e * p₁ ^ 2) 0 + h * p₂ ^ 2)
    (h𝒱 : 0 ≤ av - κ * g1 / ℓ / 2 + σ * p₁ ^ 2)
    (hdisc : (κ * g0) ^ 2
      ≤ 4 * (as - κ * g1 * ℓ / 2 + 2 * min (aω - lam + e * p₁ ^ 2) 0 + h * p₂ ^ 2 - σ)
          * (av - κ * g1 / ℓ / 2 + σ * p₁ ^ 2))
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hS : 0 ≤ S) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (hGw : p₁ * W ≤ Gw) (hGs : p₂ * S ≤ Gs) (hWS : W ^ 2 ≤ 2 * S ^ 2) (hVS : p₁ * V ≤ S) :
    0 ≤ h * Gs ^ 2 + e * Gw ^ 2 + (aω - lam) * W ^ 2 + (as - κ * g1 * ℓ / 2) * S ^ 2
        + (av - κ * g1 / ℓ / 2) * V ^ 2 - κ * g0 * S * V := by
  -- the gradients
  have h1 : h * (p₂ * S) ^ 2 ≤ h * Gs ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hp₂ hS) hGs 2) hh
  have h2 : e * (p₁ * W) ^ 2 ≤ e * Gw ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hp₁ hW) hGw 2) he
  -- the curl: its weight may be negative, and `|ω|² ≤ 2|s|²`
  have h3 : 2 * min (aω - lam + e * p₁ ^ 2) 0 * S ^ 2 ≤ (aω - lam + e * p₁ ^ 2) * W ^ 2 := by
    have h4 : min (aω - lam + e * p₁ ^ 2) 0 * (2 * S ^ 2) ≤ min (aω - lam + e * p₁ ^ 2) 0 * W ^ 2 :=
      mul_le_mul_of_nonpos_left hWS (min_le_right _ _)
    have h5 : min (aω - lam + e * p₁ ^ 2) 0 * W ^ 2 ≤ (aω - lam + e * p₁ ^ 2) * W ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    linarith
  -- the part `σ |s|²` pays for `σ p₁² |v|²`
  have h6 : σ * (p₁ * V) ^ 2 ≤ σ * S ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hp₁ hV) hVS 2) hσ
  have h7 := cross_le (S := S) (V := V) (sub_nonneg.2 h𝒜) h𝒱 hdisc
  nlinarith

end Common.ExteriorForm
