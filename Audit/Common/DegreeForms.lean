import Audit.Common.DegreeCount

/-!
# The counted degrees in the form of the cell at the origin and of the other cells

Page `bounds/cell_polynomials.md`, `counted_degrees`. `cheb_form`: the form that the hypotheses `poly` and `degrees`
of `mode_on_box.contract` ask for. `origin_shift`: the change at the cell at the origin, from the boundedness that the
page shows.
-/

open Polynomial

noncomputable section

namespace DegreeCount

/-! ## The Chebyshev form on a cell -/

lemma cheb_expand (p : ℝ[X]) (n : ℕ) (h : p.natDegree ≤ n) :
    ∃ c : ℕ → ℝ, ∀ u : ℝ, p.eval u = ∑ i ∈ Finset.range (n + 1), c i * (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval u := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0, fun u => ?_⟩
    have : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero h
    conv_lhs => rw [this]
    simp
  | succ n ih =>
    set T1 := Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) with hT
    have deg : T1.natDegree = n + 1 := by rw [hT, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have lead : T1.coeff (n + 1) = 2 ^ n := by
      have := Polynomial.Chebyshev.leadingCoeff_T ℝ ((n + 1 : ℕ) : ℤ)
      rw [leadingCoeff, ← hT, deg, Int.natAbs_natCast] at this
      simpa using this
    set r := p.coeff (n + 1) / 2 ^ n with hr
    have low : (p - C r * T1).natDegree ≤ n := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_
      rw [coeff_sub, coeff_C_mul]
      rcases (Nat.succ_le_of_lt hm).eq_or_lt with e | e
      · have em : m = n + 1 := by omega
        rw [em, lead, hr]; field_simp; ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m),
          coeff_eq_zero_of_natDegree_lt (by omega : T1.natDegree < m), mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih _ low
    refine ⟨fun i => if i = n + 1 then r else c i, fun u => ?_⟩
    have h1 := hc u
    rw [eval_sub, eval_C_mul] at h1
    rw [Finset.sum_range_succ]
    simp only [if_true]
    rw [← hT]
    have : ∑ i ∈ Finset.range (n + 1), (if i = n + 1 then r else c i) * (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval u =
        ∑ i ∈ Finset.range (n + 1), c i * (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval u := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_neg (by have := Finset.mem_range.1 hi; omega)]
    rw [this]; linarith

/-- **The form asked by `mode_on_box.contract`** (`poly` and `degrees`): in local coordinates `t = α u + β`,
`x = γ v + δ` of a cell a polynomial of `V dt dx` is a sum of products of Chebyshev polynomials with coefficients
that vanish beyond the degrees. `N`, `K` are any sizes above the degrees (test at line 325). -/
theorem cheb_form {dt dx : ℤ} {P : ℝ → ℝ → ℂ} (hP : P ∈ V dt dx) (α β γ δ : ℝ) {N K : ℕ}
    (hN : dt < N) (hK : dx < K) :
    ∃ c : Fin N → Fin K → ℂ, (∀ (a : Fin N) (b : Fin K), c a b ≠ 0 → ((a : ℕ) : ℤ) ≤ dt ∧ ((b : ℕ) : ℤ) ≤ dx) ∧
      ∀ u v : ℝ, P (α * u + β) (γ * v + δ) = ∑ a : Fin N, ∑ b : Fin K, c a b *
        (((Polynomial.Chebyshev.T ℝ ((a : ℕ) : ℤ)).eval u * (Polynomial.Chebyshev.T ℝ ((b : ℕ) : ℤ)).eval v : ℝ) : ℂ) := by
  induction hP using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z, i, j, hi, hj, rfl⟩ := hf
    have lin : ∀ (p q : ℝ) (m : ℕ), ((C p * X + C q) ^ m : ℝ[X]).natDegree ≤ m := by
      intro p q m
      refine natDegree_pow_le.trans ?_
      have : (C p * X + C q : ℝ[X]).natDegree ≤ 1 := natDegree_linear_le
      exact (Nat.mul_le_mul le_rfl this).trans (by omega)
    obtain ⟨l, hl⟩ := cheb_expand _ i (lin α β i)
    obtain ⟨r, hr⟩ := cheb_expand _ j (lin γ δ j)
    have iN : i + 1 ≤ N := by omega
    have jK : j + 1 ≤ K := by omega
    have extend : ∀ (m M : ℕ) (_ : m + 1 ≤ M) (g : ℕ → ℝ),
        ∑ a : Fin M, (if (a : ℕ) < m + 1 then g a else 0) = ∑ a ∈ Finset.range (m + 1), g a := by
      intro m M h g
      rw [Fin.sum_univ_eq_sum_range (fun a => if a < m + 1 then g a else 0), ← Finset.sum_filter]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    refine ⟨fun a b => if (a : ℕ) < i + 1 ∧ (b : ℕ) < j + 1 then z * ((l a * r b : ℝ) : ℂ) else 0,
      fun a b h => ?_, fun u v => ?_⟩
    · simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at h
      exact ⟨by omega, by omega⟩
    · set A : ℕ → ℝ := fun a => l a * (Polynomial.Chebyshev.T ℝ (a : ℤ)).eval u with hA
      set B : ℕ → ℝ := fun b => r b * (Polynomial.Chebyshev.T ℝ (b : ℤ)).eval v with hB
      have s1 : (α * u + β) ^ i = ∑ a : Fin N, (if (a : ℕ) < i + 1 then A a else 0) := by
        rw [extend i N iN A]
        have := hl u
        rwa [eval_pow, eval_add, eval_C_mul, eval_X, eval_C] at this
      have s2 : (γ * v + δ) ^ j = ∑ b : Fin K, (if (b : ℕ) < j + 1 then B b else 0) := by
        rw [extend j K jK B]
        have := hr v
        rwa [eval_pow, eval_add, eval_C_mul, eval_X, eval_C] at this
      show z * ((α * u + β : ℝ) : ℂ) ^ i * ((γ * v + δ : ℝ) : ℂ) ^ j = _
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, s1, s2]
      push_cast
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h1 : (a : ℕ) < i + 1 <;> by_cases h2 : (b : ℕ) < j + 1 <;>
        simp only [h1, h2, hA, hB, if_true, if_false, and_self, and_true, true_and, and_false, false_and] <;>
        push_cast <;> ring
  | zero =>
    exact ⟨0, fun a b h => (h rfl).elim, fun u v => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, c1, c2⟩ := hf
    obtain ⟨c', c1', c2'⟩ := hg
    refine ⟨c + c', fun a b h => ?_, fun u v => ?_⟩
    · by_cases z : c a b = 0
      · exact c1' a b (by simpa [z] using h)
      · exact c1 a b z
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, c2, c2']
  | smul s f _ hf =>
    obtain ⟨c, c1, c2⟩ := hf
    refine ⟨s • c, fun a b h => c1 a b fun z => h (by simp [z]), fun u v => ?_⟩
    simp only [Pi.smul_apply, c2, Finset.smul_sum, smul_mul_assoc]

/-! ## The cell at the origin -/

/-- A real combination of polynomials of `V nt nx` has the coefficient form. -/
lemma coeff_form {nt nx : ℤ} {P : ℝ → ℝ → ℂ} (hP : P ∈ V nt nx) :
    ∃ Q : ℕ → ℂ[X], (∀ a, Q a ≠ 0 → (a : ℤ) ≤ nt) ∧ (∀ a, Q a ≠ 0 → ((Q a).natDegree : ℤ) ≤ nx) ∧
      ∀ t x : ℝ, P t x = ∑ a ∈ Finset.range (nt + 1).toNat, (Q a).eval (x : ℂ) * (t : ℂ) ^ a := by
  induction hP using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨c, i, j, hi, hj, rfl⟩ := hf
    refine ⟨fun a => if a = i then C c * X ^ j else 0, fun a h => ?_, fun a h => ?_, fun t x => ?_⟩
    · have : a = i := by by_contra n; exact h (if_neg n)
      omega
    · have e : a = i := by by_contra n; exact h (if_neg n)
      simp only [if_pos e]
      have := natDegree_C_mul_X_pow_le c j
      omega
    · have mem : i ∈ Finset.range (nt + 1).toNat := by rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single i]
      · show c * (t : ℂ) ^ i * (x : ℂ) ^ j = Polynomial.eval (x : ℂ) (if i = i then C c * X ^ j else 0) * (t : ℂ) ^ i
        rw [if_pos rfl, eval_mul, eval_C, eval_pow, eval_X]; ring
      · intro a _ n
        simp [n]
      · exact fun n => (n mem).elim
  | zero => exact ⟨0, fun a h => (h rfl).elim, fun a h => (h rfl).elim, fun t x => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨Q, q1, q2, q3⟩ := hf
    obtain ⟨R, r1, r2, r3⟩ := hg
    refine ⟨Q + R, fun a h => ?_, fun a h => ?_, fun t x => ?_⟩
    · by_cases z : Q a = 0
      · exact r1 a (by simpa [z] using h)
      · exact q1 a z
    · rcases eq_or_ne (Q a) 0 with z | z
      · rw [Pi.add_apply, z, zero_add] at h ⊢; exact r2 a h
      rcases eq_or_ne (R a) 0 with z' | z'
      · rw [Pi.add_apply, z', add_zero] at h ⊢; exact q2 a z
      have := natDegree_add_le (Q a) (R a)
      have a1 := q2 a z
      have a2 := r2 a z'
      rw [Pi.add_apply]; omega
    · simp only [Pi.add_apply, q3, r3, eval_add, add_mul, Finset.sum_add_distrib]
  | smul s f _ hf =>
    obtain ⟨Q, q1, q2, q3⟩ := hf
    refine ⟨fun a => C (s : ℂ) * Q a, fun a h => q1 a fun z => h (by simp [z]), fun a h => ?_, fun t x => ?_⟩
    · have z : Q a ≠ 0 := fun z => h (by simp [z])
      have b1 := natDegree_C_mul_le (s : ℂ) (Q a)
      have b2 := q2 a z
      show (((C (s : ℂ) * Q a).natDegree : ℕ) : ℤ) ≤ nx
      omega
    · simp only [Pi.smul_apply, q3, eval_mul, eval_C, Finset.smul_sum, Complex.real_smul, mul_assoc]

/-- A polynomial in `t` that is `O(t^m)` near 0 has no terms below `t^m`. -/
lemma low_coeffs (p : ℂ[X]) (m : ℕ) {B : ℝ} (h : ∀ t : ℝ, 0 < t → t < 1 → ‖p.eval (t : ℂ)‖ ≤ B * t ^ m) :
    ∀ i < m, p.coeff i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro im
    obtain ⟨r, hr⟩ : (X : ℂ[X]) ^ i ∣ p := X_pow_dvd_iff.2 fun j hj => ih j hj (by omega)
    have c : p.coeff i = r.eval 0 := by
      rw [hr, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
    rw [c]
    have le : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → ‖r.eval (t : ℂ)‖ ≤ B * t ^ (m - i) := by
      intro t ht
      have a := h t ht.1 ht.2
      rw [hr, eval_mul, eval_pow, eval_X, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1] at a
      have e : t ^ m = t ^ i * t ^ (m - i) := by rw [← pow_add]; congr 1; omega
      rw [e, ← mul_assoc, mul_comm B, mul_assoc] at a
      exact le_of_mul_le_mul_left a (pow_pos ht.1 i)
    have l1 : Filter.Tendsto (fun t : ℝ => ‖r.eval (t : ℂ)‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖r.eval 0‖) := by
      have c : Continuous fun t : ℝ => ‖r.eval (t : ℂ)‖ := (r.continuous.comp Complex.continuous_ofReal).norm
      have := c.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have l2 : Filter.Tendsto (fun t : ℝ => B * t ^ (m - i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have c : Continuous fun t : ℝ => B * t ^ (m - i) := continuous_const.mul (continuous_pow _)
      have := c.tendsto 0
      rw [zero_pow (by omega), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have ev : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖r.eval (t : ℂ)‖ ≤ B * t ^ (m - i) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact le t ht
    have := le_of_tendsto_of_tendsto l1 l2 ev
    exact norm_le_zero_iff.1 this

/-- **The change at the origin** (`counted_degrees`, "(2) P is divisible"): if `|P(t, x)| <= B(x) t^m` as `t` goes to 0
for all `x` of an interval, then `P = t^m P1` there with `P1` of degree at most `nt - m` in `t`. -/
theorem origin_shift {nt nx : ℤ} {P : ℝ → ℝ → ℂ} (hP : P ∈ V nt nx) (m : ℕ) {x0 x1 : ℝ} (lt : x0 < x1)
    (bounded : ∀ x ∈ Set.Ioo x0 x1, ∃ B : ℝ, ∀ t : ℝ, 0 < t → t < 1 → ‖P t x‖ ≤ B * t ^ m) :
    ∃ P1 ∈ V (nt - m) nx, ∀ t x : ℝ, P t x = (t : ℂ) ^ m * P1 t x := by
  obtain ⟨Q, q1, q2, q3⟩ := coeff_form hP
  set n := (nt + 1).toNat with hn
  have zero : ∀ i < m, i < n → Q i = 0 := by
    intro i im iN
    refine eq_zero_of_infinite_isRoot _ ?_
    have inj : Set.InjOn (fun x : ℝ => (x : ℂ)) (Set.Ioo x0 x1) := Complex.ofReal_injective.injOn
    refine ((Set.Ioo_infinite lt).image inj).mono ?_
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨B, hB⟩ := bounded x hx
    set p : ℂ[X] := ∑ a ∈ Finset.range n, C ((Q a).eval (x : ℂ)) * X ^ a with hp
    have pv : ∀ t : ℝ, p.eval (t : ℂ) = P t x := by
      intro t
      rw [q3, hp, eval_finsetSum]
      simp
    have h := low_coeffs p m (B := B) (fun t t0 t1 => by rw [pv]; exact hB t t0 t1) i im
    rw [hp, finsetSum_coeff] at h
    simp only [coeff_C_mul_X_pow] at h
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 iN)] at h
    exact h
  refine ⟨∑ a ∈ Finset.range n, fun t x : ℝ => if m ≤ a then (Q a).eval (x : ℂ) * (t : ℂ) ^ (a - m) else 0,
    Submodule.sum_mem _ fun a ha => ?_, fun t x => ?_⟩
  · have z : (fun _ _ : ℝ => (0 : ℂ)) = 0 := rfl
    by_cases h : m ≤ a
    swap
    · simp only [if_neg h, z]; exact zero_mem _
    simp only [if_pos h]
    rcases eq_or_ne (Q a) 0 with e | e
    · simp only [e, eval_zero, zero_mul, z]; exact zero_mem _
    have d1 := q1 a e
    have d2 := q2 a e
    have eq : (fun t x : ℝ => (Q a).eval (x : ℂ) * (t : ℂ) ^ (a - m)) =
        ∑ j ∈ Finset.range ((Q a).natDegree + 1),
          fun t x : ℝ => (Q a).coeff j * (t : ℂ) ^ (a - m) * (x : ℂ) ^ j := by
      funext t x
      rw [Finset.sum_apply, Finset.sum_apply, (Q a).eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [eq]
    refine Submodule.sum_mem _ fun j hj => mono_mem _ (by omega) ?_
    have := Finset.mem_range.1 hj
    omega
  · rw [q3, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases h : m ≤ a
    · rw [if_pos h]
      have e : (t : ℂ) ^ a = (t : ℂ) ^ m * (t : ℂ) ^ (a - m) := by rw [← pow_add]; congr 1; omega
      rw [e]; ring
    · rw [if_neg h, zero (a) (by omega) (Finset.mem_range.1 ha)]; simp

end DegreeCount

#print axioms DegreeCount.cheb_form
#print axioms DegreeCount.origin_shift
