import NSOrbit.Statements.Rnd2aB

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aB

namespace NSOrbit.LapRnd119Form

lemma form_congr {M N : ℕ → ℕ → ℂ} {x : ℕ → ℂ} {n : ℕ} (h : ∀ i < n, ∀ j < n, M i j = N i j) :
    hermForm M x n = hermForm N x n := by
  unfold hermForm
  refine congrArg Complex.re (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_)
  rw [h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]

lemma form_add (M N : ℕ → ℕ → ℂ) (x : ℕ → ℂ) (n : ℕ) :
    hermForm (fun i j => M i j + N i j) x n = hermForm M x n + hermForm N x n := by
  unfold hermForm
  rw [← Complex.add_re, ← Finset.sum_add_distrib]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma form_scale (d : ℕ → ℝ) (A : ℕ → ℕ → ℂ) (y : ℕ → ℂ) (n : ℕ) :
    hermForm (fun i j => (d i : ℂ) * A i j * (d j : ℂ)) y n =
      hermForm A (fun i => (d i : ℂ) * y i) n := by
  unfold hermForm
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [map_mul, Complex.conj_ofReal]
  ring

lemma form_diag (g : ℕ → ℝ) (y : ℕ → ℂ) (n : ℕ) :
    hermForm (fun i j => if i = j then (g i : ℂ) else 0) y n =
      ∑ i ∈ Finset.range n, g i * ‖y i‖ ^ 2 := by
  unfold hermForm
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · dsimp only
    rw [if_pos rfl]
    have h : conj (y i) * (g i : ℂ) * y i = ((g i * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
      have h2 : conj (y i) * y i = ((‖y i‖ : ℂ)) ^ 2 := by
        rw [mul_comm]; exact Complex.mul_conj' (y i)
      push_cast
      rw [← h2]; ring
    rw [h, Complex.ofReal_re]
  · intro j _ hj
    dsimp only
    rw [if_neg (Ne.symm hj)]; ring
  · intro h; exact absurd hi h

lemma form_gram_nonneg (F : ℕ → ℕ → ℂ) (k : ℕ) (y : ℕ → ℂ) (n : ℕ) :
    0 ≤ hermForm (fun i j => ∑ c ∈ Finset.range k, F i c * conj (F j c)) y n := by
  unfold hermForm
  have h : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        conj (y i) * (∑ c ∈ Finset.range k, F i c * conj (F j c)) * y j) =
      ∑ c ∈ Finset.range k,
        (∑ i ∈ Finset.range n, conj (y i) * F i c) *
          conj (∑ i ∈ Finset.range n, conj (y i) * F i c) := by
    calc (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          conj (y i) * (∑ c ∈ Finset.range k, F i c * conj (F j c)) * y j)
        = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ c ∈ Finset.range k,
            (conj (y i) * F i c) * (conj (F j c) * y j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
      _ = ∑ i ∈ Finset.range n, ∑ c ∈ Finset.range k, ∑ j ∈ Finset.range n,
            (conj (y i) * F i c) * (conj (F j c) * y j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ c ∈ Finset.range k, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (conj (y i) * F i c) * (conj (F j c) * y j) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, Complex.conj_conj, mul_comm (conj (F j c))]
  rw [h, Complex.re_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

lemma form_block (S : ℕ → ℕ → ℂ) (y : ℕ → ℂ) (k n : ℕ) (hkn : k ≤ n) :
    hermForm (fun i j => if k ≤ i ∧ k ≤ j then S i j else 0) y n =
      hermForm (fun a b => S (k + a) (k + b)) (fun a => y (k + a)) (n - k) := by
  unfold hermForm
  refine congrArg Complex.re ?_
  have split : ∀ f : ℕ → ℂ, (∀ i < k, f i = 0) →
      ∑ i ∈ Finset.range n, f i = ∑ a ∈ Finset.range (n - k), f (k + a) := by
    intro f hf
    conv_lhs => rw [show n = k + (n - k) by omega]
    rw [Finset.sum_range_add, Finset.sum_eq_zero (fun i hi => hf i (Finset.mem_range.mp hi)),
      zero_add]
  rw [split]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [split]
    · refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [if_pos ⟨Nat.le_add_right k a, Nat.le_add_right k b⟩]
    · intro j hj
      dsimp only
      rw [if_neg (fun h => by omega)]; ring
  · intro i hi
    refine Finset.sum_eq_zero fun j _ => ?_
    dsimp only
    rw [if_neg (fun h => by omega)]; ring

lemma form_abs_le (M : ℕ → ℕ → ℂ) (x y : ℕ → ℂ) (n : ℕ) (B : ℕ → ℕ → ℝ)
    (hB : ∀ i < n, ∀ j < n, B i j = B j i)
    (h : ∀ i < n, ∀ j < n, ‖M i j‖ * ‖x i‖ * ‖x j‖ ≤ B i j * ‖y i‖ * ‖y j‖)
    (hB0 : ∀ i < n, ∀ j < n, 0 ≤ B i j) :
    |hermForm M x n| ≤ ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, B i j) * ‖y i‖ ^ 2 := by
  unfold hermForm
  refine le_trans (Complex.abs_re_le_norm _) ?_
  refine le_trans (norm_sum_le _ _) ?_
  have h1 : ∀ i ∈ Finset.range n, ‖∑ j ∈ Finset.range n, conj (x i) * M i j * x j‖ ≤
      ∑ j ∈ Finset.range n, (B i j * ‖y i‖ ^ 2 / 2 + B i j * ‖y j‖ ^ 2 / 2) := by
    intro i hi
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have e : ‖x i‖ * ‖M i j‖ * ‖x j‖ = ‖M i j‖ * ‖x i‖ * ‖x j‖ := by ring
    rw [e]
    refine le_trans (h i hi' j hj') ?_
    have h2 : 0 ≤ B i j * (‖y i‖ - ‖y j‖) ^ 2 := mul_nonneg (hB0 i hi' j hj') (sq_nonneg _)
    nlinarith [h2]
  refine le_trans (Finset.sum_le_sum h1) (le_of_eq ?_)
  have hsw : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, B i j * ‖y j‖ ^ 2 / 2) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, B i j * ‖y i‖ ^ 2 / 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [hB j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi)]
  simp only [Finset.sum_add_distrib]
  rw [hsw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end NSOrbit.LapRnd119Form
