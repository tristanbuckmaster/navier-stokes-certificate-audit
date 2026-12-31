import Mathlib

/-!
Neutral lemmas, statements about finite sums, lists and a numbering; only Mathlib.
`cornerSolve`, `solveFill`, `blockSolve`: solving with an invertible square block inside a larger linear system.
`splitNumbers`: the values on the two parts of a split list fit into one vector. `place_lt`, `place_inj`,
`place_fill`: a numbering of four blocks of runs followed by 16 places is injective and lies below `24 q + 42`.
-/

open scoped Matrix

namespace ThetaLinear

/-- Solve with an invertible block, one more column on the right side. -/
theorem cornerSolve :
  ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ), IsUnit C.det → ∀ (r : Fin n → ℝ) (g h : Fin n → ℂ) (t : ℂ),
    (∀ i, ∑ m, (C i m : ℂ) * g m + (r i : ℂ) * t = h i) →
    ∀ i, g i = ∑ m, ((C⁻¹ i m : ℝ) : ℂ) * h m - ((∑ m, C⁻¹ i m * r m : ℝ) : ℂ) * t := by
  intro n C hC r g h t hEq i
  have hinv : ∀ k : Fin n, ∑ m : Fin n, C⁻¹ i m * C m k = if i = k then 1 else 0 := by
    intro k
    have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul C hC) i) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  have hinvC : ∀ k : Fin n,
      (∑ m : Fin n, ((C⁻¹ i m : ℝ) : ℂ) * (C m k : ℂ)) = if i = k then (1 : ℂ) else 0 := by
    intro k
    have hk := congrArg (fun x : ℝ => (x : ℂ)) (hinv k)
    rw [Complex.ofReal_sum] at hk
    simp only [Complex.ofReal_mul] at hk
    rw [hk]
    split_ifs <;> simp
  have hmain : ∑ m : Fin n, ((C⁻¹ i m : ℝ) : ℂ) * h m =
      g i + ((∑ m : Fin n, C⁻¹ i m * r m : ℝ) : ℂ) * t := by
    calc
      ∑ m : Fin n, ((C⁻¹ i m : ℝ) : ℂ) * h m
          = ∑ m : Fin n, ((C⁻¹ i m : ℝ) : ℂ) * (∑ k : Fin n, (C m k : ℂ) * g k + (r m : ℂ) * t) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← hEq m]
      _ = ∑ m : Fin n, (((C⁻¹ i m : ℝ) : ℂ) * (∑ k : Fin n, (C m k : ℂ) * g k) +
            ((C⁻¹ i m : ℝ) : ℂ) * ((r m : ℂ) * t)) := by
            refine Finset.sum_congr rfl fun m _ => by rw [mul_add]
      _ = (∑ m : Fin n, ((C⁻¹ i m : ℝ) : ℂ) * (∑ k : Fin n, (C m k : ℂ) * g k)) +
            (∑ m : Fin n, ((C⁻¹ i m : ℝ) : ℂ) * ((r m : ℂ) * t)) := by
            rw [Finset.sum_add_distrib]
      _ = (∑ m : Fin n, ∑ k : Fin n, ((C⁻¹ i m : ℝ) : ℂ) * ((C m k : ℂ) * g k)) +
            (∑ m : Fin n, (((C⁻¹ i m : ℝ) : ℂ) * (r m : ℂ)) * t) := by
            congr 1
            · refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
            · refine Finset.sum_congr rfl fun m _ => by rw [← mul_assoc]
      _ = (∑ k : Fin n, ∑ m : Fin n, (((C⁻¹ i m : ℝ) : ℂ) * (C m k : ℂ)) * g k) +
            ((∑ m : Fin n, ((C⁻¹ i m : ℝ) : ℂ) * (r m : ℂ)) * t) := by
            congr 1
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun m _ => by rw [← mul_assoc]
            · rw [Finset.sum_mul]
      _ = (∑ k : Fin n, (∑ m : Fin n, ((C⁻¹ i m : ℝ) : ℂ) * (C m k : ℂ)) * g k) +
            ((∑ m : Fin n, C⁻¹ i m * r m : ℝ) : ℂ) * t := by
            congr 1
            · refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
            · rw [Complex.ofReal_sum]
              simp only [Complex.ofReal_mul]
      _ = (∑ k : Fin n, (if i = k then (1 : ℂ) else 0) * g k) +
            ((∑ m : Fin n, C⁻¹ i m * r m : ℝ) : ℂ) * t := by
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hinvC k]
      _ = g i + ((∑ m : Fin n, C⁻¹ i m * r m : ℝ) : ℂ) * t := by
            congr 1
            simp [ite_mul]
  rw [hmain]
  ring

/-- The same for a table: the first n rows come from the block, the last row and the last column are given. -/
theorem solveFill :
  ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ), IsUnit C.det → ∀ (r : Fin n → ℝ) (g : ℕ → ℕ → ℂ) (h : Fin n → Fin n → ℂ),
    (∀ j l : Fin n, ∑ m : Fin n, (C j m : ℂ) * g m l + (r j : ℂ) * g n l = h j l) →
    ∀ (e : Fin (n + 1) → Fin (n + 1) → ℂ),
    (∀ j l, e j l = if j.val = n ∨ l.val = n then g j l else 0) →
    ∀ (fill : Fin (n + 1) → Fin (n + 1) → ℝ),
    (∀ j m, fill j m = if m.val = n then (if hj : j.val < n then -∑ i, C⁻¹ ⟨j, hj⟩ i * r i else 1) else 0) →
    ∀ j l : Fin (n + 1),
      (∑ b : Fin n, (if l.val = b.val then (1 : ℂ) else 0) *
          ∑ m : Fin n, (∑ i : Fin n, (if j.val = i.val then (1 : ℂ) else 0) * ((C⁻¹ i m : ℝ) : ℂ)) * h m b) +
        (∑ b : Fin (n + 1), ((if l = b then (1 : ℂ) else 0) - (if l.val = n ∧ b.val = n then 1 else 0)) *
          ∑ m, (fill j m : ℂ) * e m b) +
        (∑ b : Fin (n + 1), (if l.val = n ∧ b.val = n then (1 : ℂ) else 0) * e j b) = g j l := by
  intro n C hC r g h hEq e he fill hfill j l
  by_cases hl : l.val = n
  · have hS1 : (∑ b : Fin n, (if l.val = b.val then (1 : ℂ) else 0) *
        ∑ m : Fin n, (∑ i : Fin n, (if j.val = i.val then (1 : ℂ) else 0) * ((C⁻¹ i m : ℝ) : ℂ)) * h m b) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : l.val ≠ b.val := by
        have hb := b.isLt
        omega
      rw [if_neg hne, zero_mul]
    have hS2 : (∑ b : Fin (n + 1), ((if l = b then (1 : ℂ) else 0) - (if l.val = n ∧ b.val = n then 1 else 0)) *
        ∑ m, (fill j m : ℂ) * e m b) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val = n
      · have hlb : l = b := Fin.ext (by omega)
        rw [if_pos hlb, if_pos ⟨hl, hb⟩, sub_self, zero_mul]
      · have hlb : l ≠ b := fun h' => hb (by rw [← h']; exact hl)
        have hnb : ¬ (l.val = n ∧ b.val = n) := fun h' => hb h'.2
        rw [if_neg hlb, if_neg hnb, sub_self, zero_mul]
    have hS3 : (∑ b : Fin (n + 1), (if l.val = n ∧ b.val = n then (1 : ℂ) else 0) * e j b) = g j l := by
      have hsingle : (∑ b : Fin (n + 1), (if l.val = n ∧ b.val = n then (1 : ℂ) else 0) * e j b) =
          (if l.val = n ∧ l.val = n then (1 : ℂ) else 0) * e j l := by
        refine Finset.sum_eq_single l ?_ ?_
        · intro b _ hbl
          have hbv : b.val ≠ n := fun h' => hbl (Fin.ext (h'.trans hl.symm))
          have hnb : ¬ (l.val = n ∧ b.val = n) := fun h' => hbv h'.2
          rw [if_neg hnb, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsingle, if_pos ⟨hl, hl⟩, one_mul, he j l, if_pos (Or.inr hl)]
    rw [hS1, hS2, hS3, zero_add, zero_add]
  · have hl_lt : l.val < n := by
      have hlt := l.isLt
      omega
    let l' : Fin n := ⟨l.val, hl_lt⟩
    have hS3 : (∑ b : Fin (n + 1), (if l.val = n ∧ b.val = n then (1 : ℂ) else 0) * e j b) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have hnb : ¬ (l.val = n ∧ b.val = n) := fun h' => hl h'.1
      rw [if_neg hnb, zero_mul]
    have hS2_step1 : (∑ b : Fin (n + 1), ((if l = b then (1 : ℂ) else 0) - (if l.val = n ∧ b.val = n then 1 else 0)) *
        ∑ m, (fill j m : ℂ) * e m b) =
        ∑ m, (fill j m : ℂ) * e m l := by
      have hsingle : (∑ b : Fin (n + 1), ((if l = b then (1 : ℂ) else 0) - (if l.val = n ∧ b.val = n then 1 else 0)) *
          ∑ m, (fill j m : ℂ) * e m b) =
          ((if l = l then (1 : ℂ) else 0) - (if l.val = n ∧ l.val = n then 1 else 0)) *
            ∑ m, (fill j m : ℂ) * e m l := by
        refine Finset.sum_eq_single l ?_ ?_
        · intro b _ hbl
          have hnb : ¬ (l.val = n ∧ b.val = n) := fun h' => hl h'.1
          rw [if_neg hbl.symm, if_neg hnb, sub_self, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hnl : ¬ (l.val = n ∧ l.val = n) := fun h' => hl h'.1
      rw [hsingle, if_pos (rfl : l = l), if_neg hnl, sub_zero, one_mul]
    have hS2 : (∑ b : Fin (n + 1), ((if l = b then (1 : ℂ) else 0) - (if l.val = n ∧ b.val = n then 1 else 0)) *
        ∑ m, (fill j m : ℂ) * e m b) = (fill j ⟨n, Nat.lt_succ_self n⟩ : ℂ) * g n l := by
      rw [hS2_step1]
      have hsingle : (∑ m : Fin (n + 1), (fill j m : ℂ) * e m l) =
          (fill j ⟨n, Nat.lt_succ_self n⟩ : ℂ) * e ⟨n, Nat.lt_succ_self n⟩ l := by
        refine Finset.sum_eq_single (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ?_ ?_
        · intro m _ hm
          have hmv : m.val ≠ n := fun h' => hm (Fin.ext h')
          rw [hfill j m, if_neg hmv, Complex.ofReal_zero, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hnv : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val = n := rfl
      rw [hsingle, he ⟨n, Nat.lt_succ_self n⟩ l, if_pos (Or.inl hnv)]
    have hS1_b : (∑ b : Fin n, (if l.val = b.val then (1 : ℂ) else 0) *
        ∑ m : Fin n, (∑ i : Fin n, (if j.val = i.val then (1 : ℂ) else 0) * ((C⁻¹ i m : ℝ) : ℂ)) * h m b) =
        ∑ m : Fin n, (∑ i : Fin n, (if j.val = i.val then (1 : ℂ) else 0) * ((C⁻¹ i m : ℝ) : ℂ)) * h m l' := by
      have hsingle : (∑ b : Fin n, (if l.val = b.val then (1 : ℂ) else 0) *
          ∑ m : Fin n, (∑ i : Fin n, (if j.val = i.val then (1 : ℂ) else 0) * ((C⁻¹ i m : ℝ) : ℂ)) * h m b) =
          (if l.val = l'.val then (1 : ℂ) else 0) *
            ∑ m : Fin n, (∑ i : Fin n, (if j.val = i.val then (1 : ℂ) else 0) * ((C⁻¹ i m : ℝ) : ℂ)) * h m l' := by
        refine Finset.sum_eq_single l' ?_ ?_
        · intro b _ hbl
          have hbv : l.val ≠ b.val := fun h' => hbl (Fin.ext h'.symm)
          rw [if_neg hbv, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hlv : l.val = l'.val := rfl
      rw [hsingle, if_pos hlv, one_mul]
    by_cases hj : j.val < n
    · let j' : Fin n := ⟨j.val, hj⟩
      have hS1_inner : ∀ m : Fin n,
          (∑ i : Fin n, (if j.val = i.val then (1 : ℂ) else 0) * ((C⁻¹ i m : ℝ) : ℂ)) =
          ((C⁻¹ j' m : ℝ) : ℂ) := by
        intro m
        have hsingle : (∑ i : Fin n, (if j.val = i.val then (1 : ℂ) else 0) * ((C⁻¹ i m : ℝ) : ℂ)) =
            (if j.val = j'.val then (1 : ℂ) else 0) * ((C⁻¹ j' m : ℝ) : ℂ) := by
          refine Finset.sum_eq_single j' ?_ ?_
          · intro i _ hij
            have hiv : j.val ≠ i.val := fun h' => hij (Fin.ext h'.symm)
            rw [if_neg hiv, zero_mul]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        have hjv : j.val = j'.val := rfl
        rw [hsingle, if_pos hjv, one_mul]
      have hS1_val : (∑ m : Fin n,
          (∑ i : Fin n, (if j.val = i.val then (1 : ℂ) else 0) * ((C⁻¹ i m : ℝ) : ℂ)) * h m l') =
          ∑ m : Fin n, ((C⁻¹ j' m : ℝ) : ℂ) * h m l' := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hS1_inner m]
      have hfill_val : fill j ⟨n, Nat.lt_succ_self n⟩ = -∑ m : Fin n, C⁻¹ j' m * r m := by
        have hnv : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val = n := rfl
        rw [hfill j ⟨n, Nat.lt_succ_self n⟩, if_pos hnv, dif_pos hj]
      have hcs : g j l = ∑ m : Fin n, ((C⁻¹ j' m : ℝ) : ℂ) * h m l' -
          ((∑ m : Fin n, C⁻¹ j' m * r m : ℝ) : ℂ) * g n l :=
        cornerSolve n C hC r (fun m : Fin n => g m l) (fun m : Fin n => h m l') (g n l)
          (fun i => hEq i l') j'
      rw [hS1_b, hS1_val, hS2, hS3, hfill_val, Complex.ofReal_neg, hcs]
      ring
    · have hj_eq : j.val = n := by
        have hlt := j.isLt
        omega
      have hS1_zero : (∑ m : Fin n,
          (∑ i : Fin n, (if j.val = i.val then (1 : ℂ) else 0) * ((C⁻¹ i m : ℝ) : ℂ)) * h m l') = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        have hinner : (∑ i : Fin n, (if j.val = i.val then (1 : ℂ) else 0) * ((C⁻¹ i m : ℝ) : ℂ)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : j.val ≠ i.val := by
            have hi := i.isLt
            omega
          rw [if_neg hne, zero_mul]
        rw [hinner, zero_mul]
      have hfill_val : fill j ⟨n, Nat.lt_succ_self n⟩ = 1 := by
        have hnv : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val = n := rfl
        rw [hfill j ⟨n, Nat.lt_succ_self n⟩, if_pos hnv, dif_neg hj]
      rw [hS1_b, hS1_zero, hS2, hS3, hfill_val, zero_add, add_zero, Complex.ofReal_one, one_mul, hj_eq]

/-- Unknown numbers at the places kappa of a vector, from the rows rho of a linear system. -/
theorem blockSolve :
  ∀ (m n p : ℕ) (F : Matrix (Fin p) (Fin n) ℝ) (ρ : Fin m → Fin p) (κ : Fin m → Fin n), Function.Injective κ →
    IsUnit (Matrix.of fun i j => F (ρ i) (κ j)).det →
    ∀ (t t0 : Fin n → ℂ) (f : Fin p → ℂ), (∀ c, (∀ j, c ≠ κ j) → t0 c = t c) → (∀ j, t0 (κ j) = 0) →
    (∀ s, ∑ c, (F s c : ℂ) * t c + f s = 0) →
    ∀ j, t (κ j) = ∑ i, (((-(Matrix.of fun i j => F (ρ i) (κ j))⁻¹) j i : ℝ) : ℂ) *
      (∑ c, (F (ρ i) c : ℂ) * t0 c + f (ρ i)) := by
  intro m n p F ρ κ hκ hGdet t t0 f ht0_out ht0_in hSys j
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => F (ρ i) (κ j)
  have hdiff : ∀ s : Fin p,
      ∑ c : Fin n, (F s c : ℂ) * (t c - t0 c) = ∑ k : Fin m, (F s (κ k) : ℂ) * t (κ k) := by
    intro s
    calc
      ∑ c : Fin n, (F s c : ℂ) * (t c - t0 c)
          = ∑ c ∈ (Finset.univ : Finset (Fin m)).image κ, (F s c : ℂ) * (t c - t0 c) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
            have hnot : ∀ k : Fin m, c ≠ κ k := by
              intro k hk
              apply hc
              exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩
            rw [ht0_out c hnot, sub_self, mul_zero]
      _ = ∑ k : Fin m, (F s (κ k) : ℂ) * (t (κ k) - t0 (κ k)) := by
            rw [Finset.sum_image (by intro a _ b _ h; exact hκ h)]
      _ = ∑ k : Fin m, (F s (κ k) : ℂ) * t (κ k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [ht0_in k, sub_zero]
  have hGeq : ∀ i : Fin m,
      ∑ k : Fin m, (G i k : ℂ) * t (κ k) + ((0 : ℝ) : ℂ) * (0 : ℂ) =
        -(∑ c : Fin n, (F (ρ i) c : ℂ) * t0 c + f (ρ i)) := by
    intro i
    rw [mul_zero, add_zero]
    have h1 : ∑ k : Fin m, (G i k : ℂ) * t (κ k) = ∑ k : Fin m, (F (ρ i) (κ k) : ℂ) * t (κ k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [G]
    rw [h1, ← hdiff (ρ i)]
    calc
      ∑ c : Fin n, (F (ρ i) c : ℂ) * (t c - t0 c)
          = ∑ c : Fin n, ((F (ρ i) c : ℂ) * t c - (F (ρ i) c : ℂ) * t0 c) := by
            refine Finset.sum_congr rfl fun c _ => by rw [mul_sub]
      _ = (∑ c : Fin n, (F (ρ i) c : ℂ) * t c) - (∑ c : Fin n, (F (ρ i) c : ℂ) * t0 c) := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ c : Fin n, (F (ρ i) c : ℂ) * t c + f (ρ i)) -
            (∑ c : Fin n, (F (ρ i) c : ℂ) * t0 c + f (ρ i)) := by ring
      _ = 0 - (∑ c : Fin n, (F (ρ i) c : ℂ) * t0 c + f (ρ i)) := by rw [hSys (ρ i)]
      _ = -(∑ c : Fin n, (F (ρ i) c : ℂ) * t0 c + f (ρ i)) := zero_sub _
  have hcs := cornerSolve m G hGdet (fun _ => 0) (fun k => t (κ k))
    (fun i => -(∑ c : Fin n, (F (ρ i) c : ℂ) * t0 c + f (ρ i))) 0 hGeq j
  simp only [mul_zero, sub_zero] at hcs
  rw [hcs]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((G⁻¹ j i : ℝ) : ℂ) * -(∑ c : Fin n, (F (ρ i) c : ℂ) * t0 c + f (ρ i)) =
    (((-G⁻¹) j i : ℝ) : ℂ) * (∑ c : Fin n, (F (ρ i) c : ℂ) * t0 c + f (ρ i))
  rw [Matrix.neg_apply, Complex.ofReal_neg]
  ring

private lemma getElem_eq_of_eq {α : Type} {l : List α} {i j : ℕ}
    {hi : i < l.length} {hj : j < l.length} (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h
  rfl

theorem splitNumbers :
  ∀ (α : Type) [DecidableEq α] (L : List α) (p : α → Bool) (val : α → ℂ),
    ∃ y : Fin ((L.filter fun e => !p e).length + (L.filter fun e => p e).length) → ℂ, ∀ e ∈ L,
      ∃ h : (if p e then (L.filter fun e => !p e).length + (L.filter fun e => p e).idxOf e
          else (L.filter fun e => !p e).idxOf e) <
          (L.filter fun e => !p e).length + (L.filter fun e => p e).length,
        y ⟨_, h⟩ = val e := by
  intro α _ L p val
  let A : List α := L.filter fun e => !p e
  let B : List α := L.filter fun e => p e
  change ∃ y : Fin (A.length + B.length) → ℂ, ∀ e ∈ L,
    ∃ h : (if p e then A.length + B.idxOf e else A.idxOf e) < A.length + B.length,
      y ⟨_, h⟩ = val e
  refine ⟨fun i =>
    if h : i.val < A.length then val (A[i.val]'h)
    else val (B[i.val - A.length]'(by have := i.isLt; omega)), ?_⟩
  intro e he
  have hp_cases : p e = false ∨ p e = true := by cases p e <;> simp
  rcases hp_cases with hp | hp
  · have hpf : ¬ (p e = true) := by rw [hp]; decide
    rw [if_neg hpf]
    have heA : e ∈ A := List.mem_filter.mpr ⟨he, by rw [hp]; rfl⟩
    have hltA : A.idxOf e < A.length := List.idxOf_lt_length_iff.mpr heA
    refine ⟨by omega, ?_⟩
    dsimp only
    rw [dif_pos hltA]
    congr 1
    simp [List.getElem_idxOf, heA, hltA]
  · rw [if_pos hp]
    have heB : e ∈ B := List.mem_filter.mpr ⟨he, hp⟩
    have hltB : B.idxOf e < B.length := List.idxOf_lt_length_iff.mpr heB
    refine ⟨by omega, ?_⟩
    dsimp only
    rw [dif_neg (by omega : ¬ A.length + B.idxOf e < A.length)]
    congr 1
    trans B[B.idxOf e]'hltB
    · apply getElem_eq_of_eq
      omega
    · simp [List.getElem_idxOf, heB, hltB]

/-- Indices of the entries of a long vector. -/
inductive Slot
  | A (f : Fin 4) (a : Fin 3) (i : ℕ)
  | B (f : Fin 4) (c : Fin 2) (i : ℕ)
  | C (f : Fin 4) (i : ℕ)
  | D (j i : Fin 2) (c : Fin 4)

def len (q : ℕ) (f : Fin 4) : ℕ := if f.val < 2 then q + 1 else q + 2

def start (q : ℕ) : Fin 4 → ℕ := ![0, 6 * q + 5, 12 * q + 10, 18 * q + 18]

def pos (q : ℕ) : Slot → ℕ
  | .A f a i => start q f + a.val * len q f + i
  | .B f c i => start q f + 3 * len q f + c.val * (q + 1) + i
  | .C f i => start q f + 3 * len q f + (2 * q + 2) + i
  | .D j i c => 24 * q + 26 + (8 * j.val + 4 * i.val + c.val)

def Slot.Ok (q : ℕ) : Slot → Prop
  | .A f _ i => i < len q f
  | .B _ _ i => i < q + 1
  | .C _ i => i < q
  | .D _ _ _ => True

private def blockEnd (q : ℕ) (f : Fin 4) : ℕ :=
  start q f + 3 * len q f + 3 * q + 2

private lemma blockEnd_le (q : ℕ) (f : Fin 4) : blockEnd q f ≤ 24 * q + 26 := by
  fin_cases f <;> simp [blockEnd, start, len] <;> omega

private lemma blockEnd_le_start_of_lt (q : ℕ) (f f' : Fin 4) (h : f.val < f'.val) :
    blockEnd q f ≤ start q f' := by
  fin_cases f <;> fin_cases f' <;> simp [blockEnd, start, len] at h ⊢ <;> omega

private lemma block_eq_of_overlap (q : ℕ) {f f' : Fin 4} {p p' : ℕ}
    (h1 : start q f ≤ p) (h2 : p < blockEnd q f)
    (h3 : start q f' ≤ p') (h4 : p' < blockEnd q f') (heq : p = p') : f = f' := by
  subst heq
  apply Fin.ext
  by_contra hne
  rcases (by omega : f.val < f'.val ∨ f'.val < f.val) with hlt | hgt
  · have := blockEnd_le_start_of_lt q f f' hlt
    omega
  · have := blockEnd_le_start_of_lt q f' f hgt
    omega

private lemma mul_add_inj {a a' i i' m : ℕ} (hi : i < m) (hi' : i' < m)
    (h : a * m + i = a' * m + i') : a = a' ∧ i = i' := by
  have ha : a = a' := by
    by_contra hne
    rcases (by omega : a < a' ∨ a' < a) with hlt | hgt
    · have h1 : (a + 1) * m ≤ a' * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.succ_mul] at h1
      omega
    · have h1 : (a' + 1) * m ≤ a * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.succ_mul] at h1
      omega
  subst ha
  exact ⟨rfl, by omega⟩

private lemma pos_A_bounds (q : ℕ) (f : Fin 4) (a : Fin 3) (i : ℕ) (hi : i < len q f) :
    start q f ≤ pos q (.A f a i) ∧ pos q (.A f a i) < start q f + 3 * len q f := by
  have ha : a.val * len q f ≤ 2 * len q f :=
    Nat.mul_le_mul_right (len q f) (by have := a.isLt; omega)
  simp only [pos]
  omega

private lemma pos_B_bounds (q : ℕ) (f : Fin 4) (c : Fin 2) (i : ℕ) (hi : i < q + 1) :
    start q f + 3 * len q f ≤ pos q (.B f c i) ∧
    pos q (.B f c i) < start q f + 3 * len q f + (2 * q + 2) := by
  have hc : c.val * (q + 1) ≤ 1 * (q + 1) :=
    Nat.mul_le_mul_right (q + 1) (by have := c.isLt; omega)
  simp only [pos]
  omega

private lemma pos_C_bounds (q : ℕ) (f : Fin 4) (i : ℕ) (hi : i < q) :
    start q f + 3 * len q f + (2 * q + 2) ≤ pos q (.C f i) ∧
    pos q (.C f i) < blockEnd q f := by
  simp only [pos, blockEnd]
  omega

private lemma pos_D_bounds (q : ℕ) (j i : Fin 2) (c : Fin 4) :
    24 * q + 26 ≤ pos q (.D j i c) ∧ pos q (.D j i c) < 24 * q + 42 := by
  have hj := j.isLt
  have hi := i.isLt
  have hc := c.isLt
  simp only [pos]
  omega

private lemma pos_A_block (q : ℕ) (f : Fin 4) (a : Fin 3) (i : ℕ) (hi : i < len q f) :
    start q f ≤ pos q (.A f a i) ∧ pos q (.A f a i) < blockEnd q f := by
  have ⟨h1, h2⟩ := pos_A_bounds q f a i hi
  simp only [blockEnd]
  omega

private lemma pos_B_block (q : ℕ) (f : Fin 4) (c : Fin 2) (i : ℕ) (hi : i < q + 1) :
    start q f ≤ pos q (.B f c i) ∧ pos q (.B f c i) < blockEnd q f := by
  have ⟨h1, h2⟩ := pos_B_bounds q f c i hi
  simp only [blockEnd]
  omega

private lemma pos_C_block (q : ℕ) (f : Fin 4) (i : ℕ) (hi : i < q) :
    start q f ≤ pos q (.C f i) ∧ pos q (.C f i) < blockEnd q f := by
  have ⟨h1, h2⟩ := pos_C_bounds q f i hi
  omega

theorem place_lt : ∀ (q : ℕ) (e : Slot), e.Ok q → pos q e < 24 * q + 42 := by
  intro q e hok
  cases e with
  | A f a i =>
    have ⟨_, h2⟩ := pos_A_block q f a i hok
    have hle := blockEnd_le q f
    omega
  | B f c i =>
    have ⟨_, h2⟩ := pos_B_block q f c i hok
    have hle := blockEnd_le q f
    omega
  | C f i =>
    have ⟨_, h2⟩ := pos_C_block q f i hok
    have hle := blockEnd_le q f
    omega
  | D j i c =>
    have ⟨_, h2⟩ := pos_D_bounds q j i c
    omega

theorem place_inj : ∀ (q : ℕ) (e e' : Slot), e.Ok q → e'.Ok q → pos q e = pos q e' → e = e' := by
  intro q e e' hok hok' hpos
  cases e with
  | A f a i =>
    have ⟨hb1, hb2⟩ := pos_A_block q f a i hok
    have ⟨_, ht2⟩ := pos_A_bounds q f a i hok
    cases e' with
    | A f' a' i' =>
      have ⟨hb1', hb2'⟩ := pos_A_block q f' a' i' hok'
      have hf : f = f' := block_eq_of_overlap q hb1 hb2 hb1' hb2' hpos
      subst hf
      simp only [pos] at hpos
      have hmul : a.val * len q f + i = a'.val * len q f + i' := by omega
      have ⟨ha, hi⟩ := mul_add_inj hok hok' hmul
      have ha' : a = a' := Fin.ext ha
      subst ha'
      subst hi
      rfl
    | B f' c' i' =>
      have ⟨hb1', hb2'⟩ := pos_B_block q f' c' i' hok'
      have hf : f = f' := block_eq_of_overlap q hb1 hb2 hb1' hb2' hpos
      subst hf
      have ⟨ht1', _⟩ := pos_B_bounds q f c' i' hok'
      omega
    | C f' i' =>
      have ⟨hb1', hb2'⟩ := pos_C_block q f' i' hok'
      have hf : f = f' := block_eq_of_overlap q hb1 hb2 hb1' hb2' hpos
      subst hf
      have ⟨ht1', _⟩ := pos_C_bounds q f i' hok'
      omega
    | D j' i' c' =>
      have ⟨hd1', _⟩ := pos_D_bounds q j' i' c'
      have hle := blockEnd_le q f
      omega
  | B f c i =>
    have ⟨hb1, hb2⟩ := pos_B_block q f c i hok
    have ⟨ht1, ht2⟩ := pos_B_bounds q f c i hok
    cases e' with
    | A f' a' i' =>
      have ⟨hb1', hb2'⟩ := pos_A_block q f' a' i' hok'
      have hf : f = f' := block_eq_of_overlap q hb1 hb2 hb1' hb2' hpos
      subst hf
      have ⟨_, ht2'⟩ := pos_A_bounds q f a' i' hok'
      omega
    | B f' c' i' =>
      have ⟨hb1', hb2'⟩ := pos_B_block q f' c' i' hok'
      have hf : f = f' := block_eq_of_overlap q hb1 hb2 hb1' hb2' hpos
      subst hf
      simp only [pos] at hpos
      have hmul : c.val * (q + 1) + i = c'.val * (q + 1) + i' := by omega
      have ⟨hc, hi⟩ := mul_add_inj hok hok' hmul
      have hc' : c = c' := Fin.ext hc
      subst hc'
      subst hi
      rfl
    | C f' i' =>
      have ⟨hb1', hb2'⟩ := pos_C_block q f' i' hok'
      have hf : f = f' := block_eq_of_overlap q hb1 hb2 hb1' hb2' hpos
      subst hf
      have ⟨ht1', _⟩ := pos_C_bounds q f i' hok'
      omega
    | D j' i' c' =>
      have ⟨hd1', _⟩ := pos_D_bounds q j' i' c'
      have hle := blockEnd_le q f
      omega
  | C f i =>
    have ⟨hb1, hb2⟩ := pos_C_block q f i hok
    have ⟨ht1, _⟩ := pos_C_bounds q f i hok
    cases e' with
    | A f' a' i' =>
      have ⟨hb1', hb2'⟩ := pos_A_block q f' a' i' hok'
      have hf : f = f' := block_eq_of_overlap q hb1 hb2 hb1' hb2' hpos
      subst hf
      have ⟨_, ht2'⟩ := pos_A_bounds q f a' i' hok'
      omega
    | B f' c' i' =>
      have ⟨hb1', hb2'⟩ := pos_B_block q f' c' i' hok'
      have hf : f = f' := block_eq_of_overlap q hb1 hb2 hb1' hb2' hpos
      subst hf
      have ⟨_, ht2'⟩ := pos_B_bounds q f c' i' hok'
      omega
    | C f' i' =>
      have ⟨hb1', hb2'⟩ := pos_C_block q f' i' hok'
      have hf : f = f' := block_eq_of_overlap q hb1 hb2 hb1' hb2' hpos
      subst hf
      simp only [pos] at hpos
      have hi : i = i' := by omega
      subst hi
      rfl
    | D j' i' c' =>
      have ⟨hd1', _⟩ := pos_D_bounds q j' i' c'
      have hle := blockEnd_le q f
      omega
  | D j i c =>
    have ⟨hd1, _⟩ := pos_D_bounds q j i c
    cases e' with
    | A f' a' i' =>
      have ⟨_, hb2'⟩ := pos_A_block q f' a' i' hok'
      have hle' := blockEnd_le q f'
      omega
    | B f' c' i' =>
      have ⟨_, hb2'⟩ := pos_B_block q f' c' i' hok'
      have hle' := blockEnd_le q f'
      omega
    | C f' i' =>
      have ⟨_, hb2'⟩ := pos_C_block q f' i' hok'
      have hle' := blockEnd_le q f'
      omega
    | D j' i' c' =>
      have hj := j.isLt
      have hi := i.isLt
      have hc := c.isLt
      have hj' := j'.isLt
      have hi' := i'.isLt
      have hc' := c'.isLt
      simp only [pos] at hpos
      have h1 : j = j' := Fin.ext (by omega)
      have h2 : i = i' := Fin.ext (by omega)
      have h3 : c = c' := Fin.ext (by omega)
      subst h1
      subst h2
      subst h3
      rfl

theorem place_fill : ∀ (q : ℕ) (val : Slot → ℂ), ∃ x : Fin (24 * q + 42) → ℂ, ∀ e : Slot, e.Ok q →
    ∃ h : pos q e < 24 * q + 42, x ⟨pos q e, h⟩ = val e := by
  intro q val
  classical
  refine ⟨fun i => if h : ∃ s : Slot, s.Ok q ∧ pos q s = i.val then val h.choose else 0, ?_⟩
  intro e hok
  refine ⟨place_lt q e hok, ?_⟩
  have hex : ∃ s : Slot, s.Ok q ∧ pos q s = pos q e := ⟨e, hok, rfl⟩
  dsimp only
  rw [dif_pos hex]
  have hspec := hex.choose_spec
  have heq : hex.choose = e := place_inj q hex.choose e hspec.1 hok hspec.2
  rw [heq]

end ThetaLinear

#print axioms ThetaLinear.cornerSolve
#print axioms ThetaLinear.solveFill
#print axioms ThetaLinear.blockSolve
#print axioms ThetaLinear.splitNumbers
#print axioms ThetaLinear.place_lt
#print axioms ThetaLinear.place_inj
#print axioms ThetaLinear.place_fill
