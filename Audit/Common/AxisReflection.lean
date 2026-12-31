import Audit.Common.AxisArc

/-!
# Next to the axis: the amplitudes as trigonometric polynomials in the angle

`models/cell_models.md`, `enclose`, "Why" item 5 (b), (c) and, with `AxisArc.arc_change`, (d) to (f). For a fixed
radius the page has `A_h = Q^(2 p_q) H(x)` with `x = cos psi`, `Q = sin psi`, a polynomial `H`, and
`2 p_q + deg H <= 46` (the counted degrees; `AmplitudeTrees.count_table`). Here:

* `isTrig_sin_pow`: such a function is a trigonometric polynomial of degree at most 46 in `psi`;
* `axis_change`: the family `psi -> (A_h)` changes its norm sum only by the sign of entries under `psi -> -psi`, and
  from the bound `Z` on the side `|psi0| <= psi <= 0.0282` it moves by at most `7200 u Z` from `psi0` to `psi'`.

That the point `(r, psi)` of the arc lies in the box (item 5 (a)) is the hypothesis `bound`.
-/

open Real Polynomial

namespace AxisReflection

/-- A trigonometric polynomial of degree at most `n` with complex coefficients. -/
def IsTrig (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ a b : ℕ → ℂ, ∀ ψ : ℝ, f ψ = ∑ j ∈ Finset.range (n + 1), (cos (j * ψ) • a j + sin (j * ψ) • b j)

lemma IsTrig.add {n f g} (hf : IsTrig n f) (hg : IsTrig n g) : IsTrig n (fun ψ => f ψ + g ψ) := by
  obtain ⟨a, b, h⟩ := hf
  obtain ⟨a', b', h'⟩ := hg
  refine ⟨fun j => a j + a' j, fun j => b j + b' j, fun ψ => ?_⟩
  simp only [h ψ, h' ψ, smul_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by abel

lemma IsTrig.const_mul {n f} (hf : IsTrig n f) (c : ℂ) : IsTrig n (fun ψ => c * f ψ) := by
  obtain ⟨a, b, h⟩ := hf
  refine ⟨fun j => c * a j, fun j => c * b j, fun ψ => ?_⟩
  simp only [h ψ, Finset.mul_sum, Complex.real_smul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma isTrig_zero (n : ℕ) : IsTrig n (fun _ => 0) := ⟨0, 0, fun ψ => by simp⟩

lemma isTrig_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i ∈ s, IsTrig n (f i)) :
    IsTrig n (fun ψ => ∑ i ∈ s, f i ψ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTrig_zero n
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma isTrig_cos (n k : ℕ) (hk : k ≤ n) (c : ℂ) : IsTrig n (fun ψ => cos (k * ψ) • c) := by
  refine ⟨fun j => if j = k then c else 0, 0, fun ψ => ?_⟩
  simp only [Pi.zero_apply, smul_zero, add_zero, smul_ite]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k, if_pos (Finset.mem_range.2 (by omega))]

lemma isTrig_sin (n k : ℕ) (hk : k ≤ n) (c : ℂ) : IsTrig n (fun ψ => sin (k * ψ) • c) := by
  refine ⟨0, fun j => if j = k then c else 0, fun ψ => ?_⟩
  simp only [Pi.zero_apply, smul_zero, zero_add, smul_ite]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k, if_pos (Finset.mem_range.2 (by omega))]

/-- The product with `cos psi` or `sin psi` raises the degree by at most one. -/
lemma IsTrig.mul_cos_sin {n f} (hf : IsTrig n f) :
    IsTrig (n + 1) (fun ψ => (cos ψ : ℂ) * f ψ) ∧ IsTrig (n + 1) (fun ψ => (sin ψ : ℂ) * f ψ) := by
  obtain ⟨a, b, h⟩ := hf
  -- the four products of one term
  have key : ∀ j ∈ Finset.range (n + 1), ∀ c : ℂ,
      IsTrig (n + 1) (fun ψ => (cos ψ : ℂ) * (cos (j * ψ) • c)) ∧
      IsTrig (n + 1) (fun ψ => (cos ψ : ℂ) * (sin (j * ψ) • c)) ∧
      IsTrig (n + 1) (fun ψ => (sin ψ : ℂ) * (cos (j * ψ) • c)) ∧
      IsTrig (n + 1) (fun ψ => (sin ψ : ℂ) * (sin (j * ψ) • c)) := by
    intro j hj c
    have jn : j ≤ n := by have := Finset.mem_range.1 hj; omega
    rcases j with _ | i
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have e : (fun ψ : ℝ => (cos ψ : ℂ) * (cos (((0 : ℕ) : ℝ) * ψ) • c))
            = fun ψ => cos (((1 : ℕ) : ℝ) * ψ) • c := by
          funext ψ; simp [Complex.real_smul]
        rw [e]; exact isTrig_cos _ 1 (by omega) c
      · have e : (fun ψ : ℝ => (cos ψ : ℂ) * (sin (((0 : ℕ) : ℝ) * ψ) • c)) = fun _ => 0 := by
          funext ψ; simp
        rw [e]; exact isTrig_zero _
      · have e : (fun ψ : ℝ => (sin ψ : ℂ) * (cos (((0 : ℕ) : ℝ) * ψ) • c))
            = fun ψ => sin (((1 : ℕ) : ℝ) * ψ) • c := by
          funext ψ; simp [Complex.real_smul]
        rw [e]; exact isTrig_sin _ 1 (by omega) c
      · have e : (fun ψ : ℝ => (sin ψ : ℂ) * (sin (((0 : ℕ) : ℝ) * ψ) • c)) = fun _ => 0 := by
          funext ψ; simp
        rw [e]; exact isTrig_zero _
    have up : ∀ ψ : ℝ, (((i + 1 + 1 : ℕ)) : ℝ) * ψ = (((i + 1 : ℕ)) : ℝ) * ψ + ψ := by
      intro ψ; push_cast; ring
    have down : ∀ ψ : ℝ, ((i : ℕ) : ℝ) * ψ = (((i + 1 : ℕ)) : ℝ) * ψ - ψ := by
      intro ψ; push_cast; ring
    have i2 : i + 1 + 1 ≤ n + 1 := by omega
    have i0 : i ≤ n + 1 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e : (fun ψ : ℝ => (cos ψ : ℂ) * (cos (((i + 1 : ℕ) : ℝ) * ψ) • c))
          = fun ψ => cos (((i + 1 + 1 : ℕ) : ℝ) * ψ) • ((1 / 2 : ℂ) * c)
            + cos (((i : ℕ) : ℝ) * ψ) • ((1 / 2 : ℂ) * c) := by
        funext ψ
        rw [up, down, cos_add, cos_sub]
        simp only [Complex.real_smul]; push_cast; ring
      rw [e]; exact (isTrig_cos _ _ i2 _).add (isTrig_cos _ _ i0 _)
    · have e : (fun ψ : ℝ => (cos ψ : ℂ) * (sin (((i + 1 : ℕ) : ℝ) * ψ) • c))
          = fun ψ => sin (((i + 1 + 1 : ℕ) : ℝ) * ψ) • ((1 / 2 : ℂ) * c)
            + sin (((i : ℕ) : ℝ) * ψ) • ((1 / 2 : ℂ) * c) := by
        funext ψ
        rw [up, down, sin_add, sin_sub]
        simp only [Complex.real_smul]; push_cast; ring
      rw [e]; exact (isTrig_sin _ _ i2 _).add (isTrig_sin _ _ i0 _)
    · have e : (fun ψ : ℝ => (sin ψ : ℂ) * (cos (((i + 1 : ℕ) : ℝ) * ψ) • c))
          = fun ψ => sin (((i + 1 + 1 : ℕ) : ℝ) * ψ) • ((1 / 2 : ℂ) * c)
            + sin (((i : ℕ) : ℝ) * ψ) • (-(1 / 2 : ℂ) * c) := by
        funext ψ
        rw [up, down, sin_add, sin_sub]
        simp only [Complex.real_smul]; push_cast; ring
      rw [e]; exact (isTrig_sin _ _ i2 _).add (isTrig_sin _ _ i0 _)
    · have e : (fun ψ : ℝ => (sin ψ : ℂ) * (sin (((i + 1 : ℕ) : ℝ) * ψ) • c))
          = fun ψ => cos (((i : ℕ) : ℝ) * ψ) • ((1 / 2 : ℂ) * c)
            + cos (((i + 1 + 1 : ℕ) : ℝ) * ψ) • (-(1 / 2 : ℂ) * c) := by
        funext ψ
        rw [up, down, cos_add, cos_sub]
        simp only [Complex.real_smul]; push_cast; ring
      rw [e]; exact (isTrig_cos _ _ i0 _).add (isTrig_cos _ _ i2 _)
  constructor
  · have e : (fun ψ => (cos ψ : ℂ) * f ψ) = fun ψ => ∑ j ∈ Finset.range (n + 1),
        ((cos ψ : ℂ) * (cos (j * ψ) • a j) + (cos ψ : ℂ) * (sin (j * ψ) • b j)) := by
      funext ψ
      rw [h ψ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
    rw [e]
    exact isTrig_sum _ _ fun j hj => (key j hj (a j)).1.add (key j hj (b j)).2.1
  · have e : (fun ψ => (sin ψ : ℂ) * f ψ) = fun ψ => ∑ j ∈ Finset.range (n + 1),
        ((sin ψ : ℂ) * (cos (j * ψ) • a j) + (sin ψ : ℂ) * (sin (j * ψ) • b j)) := by
      funext ψ
      rw [h ψ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
    rw [e]
    exact isTrig_sum _ _ fun j hj => (key j hj (a j)).2.2.1.add (key j hj (b j)).2.2.2

lemma IsTrig.mono {n m f} (h : IsTrig n f) (le : n ≤ m) : IsTrig m f := by
  obtain ⟨a, b, h⟩ := h
  have e : f = fun ψ => ∑ j ∈ Finset.range (n + 1), (cos (j * ψ) • a j + sin (j * ψ) • b j) := funext h
  rw [e]
  refine isTrig_sum _ _ fun j hj => ?_
  have : j ≤ m := by have := Finset.mem_range.1 hj; omega
  exact (isTrig_cos _ _ this _).add (isTrig_sin _ _ this _)

/-- `cos^k psi` has degree at most `k`, and `sin^m psi cos^k psi` at most `m + k`. -/
lemma isTrig_sin_cos_pow (m k : ℕ) : IsTrig (m + k) (fun ψ => (sin ψ : ℂ) ^ m * (cos ψ : ℂ) ^ k) := by
  induction m with
  | zero =>
    induction k with
    | zero =>
      have e : (fun ψ : ℝ => (sin ψ : ℂ) ^ 0 * (cos ψ : ℂ) ^ 0) = fun ψ => cos (((0 : ℕ) : ℝ) * ψ) • (1 : ℂ) := by
        funext ψ; simp
      rw [e]; exact isTrig_cos _ 0 (by omega) _
    | succ k ih =>
      have e : (fun ψ : ℝ => (sin ψ : ℂ) ^ 0 * (cos ψ : ℂ) ^ (k + 1))
          = fun ψ => (cos ψ : ℂ) * ((sin ψ : ℂ) ^ 0 * (cos ψ : ℂ) ^ k) := by
        funext ψ; ring
      rw [e]; exact ih.mul_cos_sin.1.mono (by omega)
  | succ m ih =>
    have e : (fun ψ : ℝ => (sin ψ : ℂ) ^ (m + 1) * (cos ψ : ℂ) ^ k)
        = fun ψ => (sin ψ : ℂ) * ((sin ψ : ℂ) ^ m * (cos ψ : ℂ) ^ k) := by
      funext ψ; ring
    rw [e]; exact ih.mul_cos_sin.2.mono (by omega)

/-- **Item 5 (b).** `sin^m psi H(cos psi)` with `m + deg H <= n` has degree at most `n` in `psi`. -/
theorem isTrig_sin_pow (n m : ℕ) (H : ℂ[X]) (h : m + H.natDegree ≤ n) :
    IsTrig n (fun ψ => (sin ψ : ℂ) ^ m * H.eval (cos ψ : ℂ)) := by
  have e : (fun ψ : ℝ => (sin ψ : ℂ) ^ m * H.eval (cos ψ : ℂ))
      = fun ψ => ∑ k ∈ Finset.range (H.natDegree + 1), H.coeff k * ((sin ψ : ℂ) ^ m * (cos ψ : ℂ) ^ k) := by
    funext ψ
    rw [eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  refine isTrig_sum _ _ fun k hk => ((isTrig_sin_cos_pow m k).mono ?_).const_mul _
  have := Finset.mem_range.1 hk
  omega

/-- **Item 5 (b) to (f).** The entries `A_h(psi) = sin^(m_h) psi H_h(cos psi)` with `m_h + deg H_h <= 46`, with the
norm `sum_h |.|`. If the sum is at most `Z` for `|psi0| <= psi <= 0.0282`, then it moves by at most `7200 u Z` from
`psi0` to any `psi'` with `|psi' - psi0| <= 2.05 u`. The weights `c_h` of the page are part of `H_h`. -/
theorem axis_change {K : ℕ} (m : Fin K → ℕ) (H : Fin K → ℂ[X]) (deg : ∀ h, m h + (H h).natDegree ≤ 46)
    (A : Fin K → ℝ → ℂ) (hA : ∀ h ψ, A h ψ = (sin ψ : ℂ) ^ m h * (H h).eval (cos ψ : ℂ))
    (ψ0 ψ' Z : ℝ) (h0 : |ψ0| ≤ 1.12e-4)
    (bound : ∀ ψ, |ψ0| ≤ ψ → ψ ≤ 0.0282 → ∑ h, ‖A h ψ‖ ≤ Z)
    (hψ : |ψ' - ψ0| ≤ 2.05 * (2 : ℝ) ^ (-53 : ℤ)) :
    ∑ h, ‖A h ψ' - A h ψ0‖ ≤ 7200 * (2 : ℝ) ^ (-53 : ℤ) * Z := by
  have trig : ∀ h, IsTrig 46 (A h) := fun h => by
    have e : A h = fun ψ => (sin ψ : ℂ) ^ m h * (H h).eval (cos ψ : ℂ) := funext (hA h)
    rw [e]; exact isTrig_sin_pow 46 (m h) (H h) (deg h)
  choose a b ab using trig
  -- reflection
  have even : ∀ ψ, ∑ h, ‖A h (-ψ)‖ = ∑ h, ‖A h ψ‖ := by
    intro ψ
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hA, hA, sin_neg, cos_neg, norm_mul, norm_mul, norm_pow, norm_pow, Complex.ofReal_neg, norm_neg]
  -- the family as one function with values in the sum norm
  let g : ℝ → PiLp 1 (fun _ : Fin K => ℂ) := fun ψ => WithLp.toLp 1 (fun h => A h ψ)
  have gn : ∀ ψ, ‖g ψ‖ = ∑ h, ‖A h ψ‖ := fun ψ => by
    rw [PiLp.norm_eq_of_L1]
  have gd : ∀ ψ ψ₂, ‖g ψ - g ψ₂‖ = ∑ h, ‖A h ψ - A h ψ₂‖ := fun ψ ψ₂ => by
    rw [PiLp.norm_eq_of_L1]
    rfl
  have hg : ∀ ψ, g ψ = ∑ j ∈ Finset.range 47, (cos (j * ψ) • WithLp.toLp 1 (fun h => a h j)
      + sin (j * ψ) • WithLp.toLp 1 (fun h => b h j)) := by
    intro ψ
    refine PiLp.ext fun h => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact ab h ψ
  have h := AxisArc.arc_change _ _ g hg ψ0 ψ' Z h0 (fun ψ lo hi => by
    rw [gn]
    rcases le_total 0 ψ with s | s
    · rw [abs_of_nonneg s] at lo hi
      exact bound ψ lo hi
    · rw [abs_of_nonpos s] at lo hi
      rw [← even]
      exact bound (-ψ) lo hi) hψ
  rwa [gd] at h

/-- The hypotheses hold together: one entry `sin psi cos psi`, `Z = 1`. -/
example : ∑ _h : Fin 1, ‖(sin 0 : ℂ) * (cos 0 : ℂ) - (sin 0 : ℂ) * (cos 0 : ℂ)‖ ≤ 7200 * (2 : ℝ) ^ (-53 : ℤ) * 1 := by
  refine axis_change (K := 1) (fun _ => 1) (fun _ => X) (fun _ => by simp) (fun _ ψ => (sin ψ : ℂ) * (cos ψ : ℂ))
    (fun _ ψ => by simp) 0 0 1 (by norm_num) (fun ψ _ _ => ?_) (by rw [sub_self, abs_zero]; positivity)
  rw [Fin.sum_univ_one, norm_mul, Complex.norm_real, Complex.norm_real]
  exact mul_le_one₀ (abs_sin_le_one ψ) (norm_nonneg _) (abs_cos_le_one ψ)

end AxisReflection

#print axioms AxisReflection.axis_change
