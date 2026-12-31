import Audit.Common.Fields
import Audit.Common.Library
import Audit.Common.Prog

/-!
# Splines and their polar form (for `bounds/bernstein.py`)

Exact mathematics, no rounding. The definitions `bspline`, `blossomLevel`, `blossom` and the proofs from
`denom_pos` to `blossomLevel_convex` are those of the supporting theorem `SUP-50` (`NSOrbit/Proofs/Sup50Main.lean` of
commit 0603b28aa), copied because its statement file loads a file that must not be imported. New here: the expansion
in the Bernstein basis, the derivative, and the two-variable forms.
-/

open scoped BigOperators

namespace bounds.bernstein.Blossom

/-- Cox-de Boor; a term with divisor 0 counts as 0. -/
noncomputable def bspline (K : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, x => if K i ≤ x ∧ x < K (i + 1) then 1 else 0
  | k + 1, i, x =>
      let d₁ := K (i + k + 1) - K i
      let d₂ := K (i + k + 2) - K (i + 1)
      (if d₁ = 0 then 0 else (x - K i) / d₁ * bspline K k i x) +
      (if d₂ = 0 then 0 else (K (i + k + 2) - x) / d₂ * bspline K k (i + 1) x)

/-- De Boor's recursion with the argument `u l` on level `l + 1`. -/
noncomputable def blossomLevel (k : ℕ → ℝ) (d mu : ℕ) (c : ℕ → ℂ) (u : ℕ → ℝ) : ℕ → ℕ → ℂ
  | 0, i => c (mu - d + i)
  | l + 1, i =>
      let lo := k (mu - d + i)
      let hi := k (mu + i - l)
      let w : ℝ := (u l - lo) / (hi - lo)
      ((1 - w : ℝ) : ℂ) * blossomLevel k d mu c u l (i - 1) + (w : ℂ) * blossomLevel k d mu c u l i

/-- The polar form of the polynomial of the spline with coefficients `c` on `[k mu, k (mu + 1))`. -/
noncomputable def blossom (k : ℕ → ℝ) (d mu : ℕ) (c : ℕ → ℂ) (u : ℕ → ℝ) : ℂ := blossomLevel k d mu c u d d

lemma denom_pos {k : ℕ → ℝ} {d mu l i : ℕ}
    (hd : d ≤ mu) (hk : Monotone k) (hlt : k mu < k (mu + 1))
    (hli : l + 1 ≤ i) (hid : i ≤ d) :
    0 < k (mu + i - l) - k (mu - d + i) := by
  have h1 : k (mu - d + i) ≤ k mu := hk (by omega)
  have h2 : k (mu + 1) ≤ k (mu + i - l) := hk (by omega)
  linarith

lemma blossomLevel_congr {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℂ} {u₁ u₂ : ℕ → ℝ} :
    ∀ {m i : ℕ}, (∀ r < m, u₁ r = u₂ r) →
      blossomLevel k d mu c u₁ m i = blossomLevel k d mu c u₂ m i
  | 0, _, _ => rfl
  | m + 1, i, h => by
    simp only [blossomLevel]
    have hm : u₁ m = u₂ m := h m (Nat.lt_succ_self m)
    have h1 := blossomLevel_congr (k := k) (d := d) (mu := mu) (c := c) (u₁ := u₁) (u₂ := u₂)
      (m := m) (i := i - 1) (fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self m)))
    have h2 := blossomLevel_congr (k := k) (d := d) (mu := mu) (c := c) (u₁ := u₁) (u₂ := u₂)
      (m := m) (i := i) (fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self m)))
    rw [hm, h1, h2]

/-! ### Part (a): affine in each argument -/

lemma blossomLevel_affine (k : ℕ → ℝ) (d mu : ℕ) (c : ℕ → ℂ)
    (u : ℕ → ℝ) (l : ℕ) (α x y : ℝ) : ∀ m i,
    blossomLevel k d mu c (Function.update u l ((1 - α) * x + α * y)) m i =
      ((1 - α : ℝ) : ℂ) * blossomLevel k d mu c (Function.update u l x) m i +
      (α : ℂ) * blossomLevel k d mu c (Function.update u l y) m i
  | 0, i => by
    simp only [blossomLevel]; push_cast; ring
  | m + 1, i => by
    simp only [blossomLevel]
    by_cases hml : m = l
    · subst hml
      have hcongr_x : ∀ j,
          blossomLevel k d mu c (Function.update u m ((1 - α) * x + α * y)) m j =
          blossomLevel k d mu c (Function.update u m x) m j := fun j =>
        blossomLevel_congr (fun r hr => by
          simp only [Function.update_apply, if_neg (ne_of_lt hr)])
      have hcongr_y : ∀ j,
          blossomLevel k d mu c (Function.update u m y) m j =
          blossomLevel k d mu c (Function.update u m x) m j := fun j =>
        blossomLevel_congr (fun r hr => by
          simp only [Function.update_apply, if_neg (ne_of_lt hr)])
      simp only [Function.update_self, hcongr_x, hcongr_y]
      push_cast; ring
    · have ih1 := blossomLevel_affine k d mu c u l α x y m (i - 1)
      have ih2 := blossomLevel_affine k d mu c u l α x y m i
      simp only [Function.update_of_ne hml, ih1, ih2]
      push_cast; ring

/-! ### Part (b): symmetry -/

def swapAdj (u : ℕ → ℝ) (l : ℕ) : ℕ → ℝ :=
  fun r => if r = l then u (l + 1) else if r = l + 1 then u l else u r

lemma swap_step_alg {a b K K' x y p0 p1 p2 : ℂ}
    (h1 : K - b ≠ 0) (h2 : K - a ≠ 0) (h3 : K' - b ≠ 0) :
    (1 - (x - b) / (K - b)) * ((1 - (y - a) / (K - a)) * p0 + (y - a) / (K - a) * p1) +
      (x - b) / (K - b) * ((1 - (y - b) / (K' - b)) * p1 + (y - b) / (K' - b) * p2) =
    (1 - (y - b) / (K - b)) * ((1 - (x - a) / (K - a)) * p0 + (x - a) / (K - a) * p1) +
      (y - b) / (K - b) * ((1 - (x - b) / (K' - b)) * p1 + (x - b) / (K' - b) * p2) := by
  field_simp [h1, h2, h3]
  ring

lemma blossomLevel_swapAdj_two {k : ℕ → ℝ} {d mu l i : ℕ} {c : ℕ → ℂ} {u : ℕ → ℝ}
    (hd : d ≤ mu) (hk : Monotone k) (hlt : k mu < k (mu + 1))
    (hli : l + 2 ≤ i) (hid : i ≤ d) :
    blossomLevel k d mu c (swapAdj u l) (l + 2) i = blossomLevel k d mu c u (l + 2) i := by
  have hcongr : ∀ j,
      blossomLevel k d mu c (swapAdj u l) l j = blossomLevel k d mu c u l j := fun j =>
    blossomLevel_congr (fun r hr => by
      dsimp only [swapAdj]
      rw [if_neg (ne_of_lt hr), if_neg (by omega)])
  have hd1 : k (mu + i - (l + 1)) - k (mu - d + i) ≠ 0 :=
    ne_of_gt (denom_pos hd hk hlt (by omega) hid)
  have hd2 : k (mu + (i - 1) - l) - k (mu - d + (i - 1)) ≠ 0 :=
    ne_of_gt (denom_pos hd hk hlt (by omega) (by omega))
  have hd3 : k (mu + i - l) - k (mu - d + i) ≠ 0 :=
    ne_of_gt (denom_pos hd hk hlt (by omega) hid)
  have hKeq : mu + (i - 1) - l = mu + i - (l + 1) := by omega
  have hs0 : swapAdj u l l = u (l + 1) := by simp [swapAdj]
  have hs1 : swapAdj u l (l + 1) = u l := by simp [swapAdj]
  have hd1c : (k (mu + i - (l + 1)) : ℂ) - (k (mu - d + i) : ℂ) ≠ 0 := by exact_mod_cast hd1
  have hd2c : (k (mu + i - (l + 1)) : ℂ) - (k (mu - d + (i - 1)) : ℂ) ≠ 0 := by
    rw [← hKeq]; exact_mod_cast hd2
  have hd3c : (k (mu + i - l) : ℂ) - (k (mu - d + i) : ℂ) ≠ 0 := by exact_mod_cast hd3
  simp only [blossomLevel, hs0, hs1, hcongr, hKeq]
  push_cast
  exact swap_step_alg hd1c hd2c hd3c

lemma blossomLevel_swapAdj {k : ℕ → ℝ} {d mu l : ℕ} {c : ℕ → ℂ} {u : ℕ → ℝ}
    (hd : d ≤ mu) (hk : Monotone k) (hlt : k mu < k (mu + 1)) :
    ∀ t i, l + 2 + t ≤ i → i ≤ d →
      blossomLevel k d mu c (swapAdj u l) (l + 2 + t) i =
        blossomLevel k d mu c u (l + 2 + t) i
  | 0, i, hli, hid => blossomLevel_swapAdj_two hd hk hlt (by omega) hid
  | t + 1, i, hli, hid => by
    rw [show l + 2 + (t + 1) = (l + 2 + t) + 1 by omega]
    simp only [blossomLevel]
    have hneq1 : l + 2 + t ≠ l := by omega
    have hneq2 : l + 2 + t ≠ l + 1 := by omega
    have hu : swapAdj u l (l + 2 + t) = u (l + 2 + t) := by
      simp [swapAdj, hneq1, hneq2]
    have ih1 := blossomLevel_swapAdj (l := l) (c := c) (u := u) hd hk hlt t (i - 1) (by omega) (by omega)
    have ih2 := blossomLevel_swapAdj (l := l) (c := c) (u := u) hd hk hlt t i (by omega) hid
    rw [hu, ih1, ih2]

lemma blossom_swapAdj {k : ℕ → ℝ} {d mu l : ℕ} {c : ℕ → ℂ} {u : ℕ → ℝ}
    (hd : d ≤ mu) (hk : Monotone k) (hlt : k mu < k (mu + 1)) (hl : l + 1 < d) :
    blossom k d mu c (swapAdj u l) = blossom k d mu c u := by
  unfold blossom
  have h := blossomLevel_swapAdj (k := k) (d := d) (mu := mu) (l := l) (c := c) (u := u)
    hd hk hlt (d - (l + 2)) d (by omega) le_rfl
  rwa [show l + 2 + (d - (l + 2)) = d by omega] at h

def permAct (d : ℕ) (u : ℕ → ℝ) (σ : Equiv.Perm (Fin d)) : ℕ → ℝ :=
  fun l => if h : l < d then u (σ ⟨l, h⟩).val else u l

lemma permAct_mul (d : ℕ) (u : ℕ → ℝ) (σ τ : Equiv.Perm (Fin d)) :
    permAct d u (σ * τ) = permAct d (permAct d u σ) τ := by
  funext l
  by_cases h : l < d
  · simp only [permAct, h, dite_true, (τ ⟨l, h⟩).isLt, Equiv.Perm.mul_apply, Fin.eta]
  · simp only [permAct, h, dite_false]

lemma permAct_swap_adj {d : ℕ} {i j : Fin d} (hij : j.val = i.val + 1) (u : ℕ → ℝ) :
    permAct d u (Equiv.swap i j) = swapAdj u i.val := by
  funext r
  simp only [permAct, swapAdj]
  by_cases h1 : r = i.val
  · have hlt : r < d := by omega
    have hfin : (⟨r, hlt⟩ : Fin d) = i := Fin.ext h1
    simp only [hlt, dite_true, if_pos h1, hfin, Equiv.swap_apply_left, hij]
  · by_cases h2 : r = i.val + 1
    · have hlt : r < d := by omega
      have hfin : (⟨r, hlt⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
      simp only [hlt, dite_true, if_neg h1, if_pos h2, hfin, Equiv.swap_apply_right]
    · simp only [if_neg h1, if_neg h2]
      split_ifs with hr
      · have hn1 : (⟨r, hr⟩ : Fin d) ≠ i := fun h => h1 (congrArg Fin.val h)
        have hn2 : (⟨r, hr⟩ : Fin d) ≠ j := fun h => h2 (by have := congrArg Fin.val h; dsimp only at this; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2]
      · rfl

lemma blossom_swap_lt {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℂ}
    (hd : d ≤ mu) (hk : Monotone k) (hlt : k mu < k (mu + 1)) :
    ∀ n (i j : Fin d) (u : ℕ → ℝ), j.val = i.val + 1 + n →
      blossom k d mu c (permAct d u (Equiv.swap i j)) = blossom k d mu c u
  | 0, i, j, u, hji => by
    rw [permAct_swap_adj (by omega) u]
    exact blossom_swapAdj hd hk hlt (by omega)
  | n + 1, i, j, u, hji => by
    let m : Fin d := ⟨j.val - 1, by omega⟩
    have hm_adj : j.val = m.val + 1 := by dsimp [m]; omega
    have hmj_ne : m ≠ i := fun h => by
      have := congrArg Fin.val h; dsimp [m] at this; omega
    have hij_ne : i ≠ j := fun h => by
      have := congrArg Fin.val h; omega
    have hmj_ne' : m ≠ j := fun h => by
      have := congrArg Fin.val h; dsimp [m] at this; omega
    have hconj : Equiv.swap i j =
        Equiv.swap m j * Equiv.swap i m * Equiv.swap m j := by
      apply Equiv.ext
      intro x
      simp only [Equiv.Perm.mul_apply]
      by_cases hx1 : x = i
      · subst hx1
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hmj_ne.symm hij_ne,
          Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hx2 : x = j
        · subst hx2
          rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hmj_ne.symm hij_ne]
        · by_cases hx3 : x = m
          · subst hx3
            rw [Equiv.swap_apply_of_ne_of_ne hmj_ne hmj_ne',
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij_ne.symm hmj_ne'.symm,
              Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2,
              Equiv.swap_apply_of_ne_of_ne hx3 hx2,
              Equiv.swap_apply_of_ne_of_ne hx1 hx3,
              Equiv.swap_apply_of_ne_of_ne hx3 hx2]
    rw [hconj, permAct_mul, permAct_mul]
    rw [permAct_swap_adj hm_adj, blossom_swapAdj hd hk hlt (by omega)]
    rw [blossom_swap_lt hd hk hlt n i m _ (by dsimp [m]; omega)]
    rw [permAct_swap_adj hm_adj, blossom_swapAdj hd hk hlt (by omega)]

lemma blossom_swap {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℂ}
    (hd : d ≤ mu) (hk : Monotone k) (hlt : k mu < k (mu + 1))
    (i j : Fin d) (u : ℕ → ℝ) :
    blossom k d mu c (permAct d u (Equiv.swap i j)) = blossom k d mu c u := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact blossom_swap_lt hd hk hlt (j.val - i.val - 1) i j u (by omega)
  · have : i = j := Fin.ext h
    subst this
    have : permAct d u (Equiv.swap i i) = u := by
      funext l; simp [permAct]
    rw [this]
  · rw [Equiv.swap_comm]
    exact blossom_swap_lt hd hk hlt (i.val - j.val - 1) j i u (by omega)

lemma blossom_perm {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℂ}
    (hd : d ≤ mu) (hk : Monotone k) (hlt : k mu < k (mu + 1))
    (σ : Equiv.Perm (Fin d)) :
    ∀ u : ℕ → ℝ, blossom k d mu c (permAct d u σ) = blossom k d mu c u := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    intro u
    have : permAct d u 1 = u := by funext l; simp [permAct]
    rw [this]
  | swap_mul f i j _ ih =>
    intro u
    rw [permAct_mul, ih (permAct d u (Equiv.swap i j)), blossom_swap hd hk hlt i j u]

/-! ### Part (c): B-spline identity -/

lemma bspline_support {k : ℕ → ℝ} {mu : ℕ} {t : ℝ}
    (hk : Monotone k) (ht : t ∈ Set.Ico (k mu) (k (mu + 1))) :
    ∀ m j, bspline k m j t ≠ 0 → j ≤ mu ∧ mu ≤ j + m
  | 0, j, h => by
    simp only [bspline] at h
    split_ifs at h with hmem
    · constructor
      · by_contra hgt; push Not at hgt
        have := hk (show mu + 1 ≤ j by omega); linarith [ht.2, hmem.1]
      · by_contra hlt'; push Not at hlt'
        have := hk (show j + 1 ≤ mu by omega); linarith [ht.1, hmem.2]
    · exact absurd rfl h
  | m + 1, j, h => by
    simp only [bspline] at h
    by_cases h1 : (if k (j + m + 1) - k j = 0 then (0 : ℝ) else (t - k j) / (k (j + m + 1) - k j) * bspline k m j t) ≠ 0
    · split_ifs at h1 with hd1
      · exact absurd rfl h1
      · have hne : bspline k m j t ≠ 0 := right_ne_zero_of_mul h1
        have ⟨a, b⟩ := bspline_support hk ht m j hne
        exact ⟨a, by omega⟩
    · push Not at h1
      have h2 : (if k (j + m + 2) - k (j + 1) = 0 then (0 : ℝ) else (k (j + m + 2) - t) / (k (j + m + 2) - k (j + 1)) * bspline k m (j + 1) t) ≠ 0 := by
        intro hz; apply h; rw [h1, hz, add_zero]
      split_ifs at h2 with hd2
      · exact absurd rfl h2
      · have hne : bspline k m (j + 1) t ≠ 0 := right_ne_zero_of_mul h2
        have ⟨a, b⟩ := bspline_support hk ht m (j + 1) hne
        exact ⟨by omega, by omega⟩

lemma blossomLevel_bspline_step {k : ℕ → ℝ} {d mu l : ℕ} {c : ℕ → ℂ} {t : ℝ}
    (hd : d ≤ mu) (hk : Monotone k) (hlt : k mu < k (mu + 1))
    (ht : t ∈ Set.Ico (k mu) (k (mu + 1))) (hld : l < d) :
    ∑ i ∈ Finset.Icc l d,
      blossomLevel k d mu c (fun _ => t) l i * (bspline k (d - l) (mu - d + i) t : ℂ) =
    ∑ i ∈ Finset.Icc (l + 1) d,
      blossomLevel k d mu c (fun _ => t) (l + 1) i * (bspline k (d - (l + 1)) (mu - d + i) t : ℂ) := by
  set m : ℕ := d - (l + 1)
  have hdl : d - l = m + 1 := by omega
  rw [hdl]
  have hsplit : ∀ i ∈ Finset.Icc l d,
      blossomLevel k d mu c (fun _ => t) l i * (bspline k (m + 1) (mu - d + i) t : ℂ) =
        blossomLevel k d mu c (fun _ => t) l i *
          (if k (mu - d + i + m + 1) - k (mu - d + i) = 0 then (0 : ℂ)
           else (((t - k (mu - d + i)) / (k (mu - d + i + m + 1) - k (mu - d + i)) : ℝ) : ℂ) *
                (bspline k m (mu - d + i) t : ℂ)) +
        blossomLevel k d mu c (fun _ => t) l i *
          (if k (mu - d + i + m + 2) - k (mu - d + i + 1) = 0 then (0 : ℂ)
           else (((k (mu - d + i + m + 2) - t) / (k (mu - d + i + m + 2) - k (mu - d + i + 1)) : ℝ) : ℂ) *
                (bspline k m (mu - d + i + 1) t : ℂ)) := by
    intro i _
    simp only [bspline, Complex.ofReal_add, mul_add]
    congr 1 <;> (split_ifs <;> simp)
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hsum1 :
      ∑ i ∈ Finset.Icc l d,
        blossomLevel k d mu c (fun _ => t) l i *
          (if k (mu - d + i + m + 1) - k (mu - d + i) = 0 then (0 : ℂ)
           else (((t - k (mu - d + i)) / (k (mu - d + i + m + 1) - k (mu - d + i)) : ℝ) : ℂ) *
                (bspline k m (mu - d + i) t : ℂ)) =
      ∑ i ∈ Finset.Icc (l + 1) d,
        (((t - k (mu - d + i)) / (k (mu + i - l) - k (mu - d + i)) : ℝ) : ℂ) *
          blossomLevel k d mu c (fun _ => t) l i * (bspline k m (mu - d + i) t : ℂ) := by
    have hmem : l ∈ Finset.Icc l d := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hzero :
        blossomLevel k d mu c (fun _ => t) l l *
          (if k (mu - d + l + m + 1) - k (mu - d + l) = 0 then (0 : ℂ)
           else (((t - k (mu - d + l)) / (k (mu - d + l + m + 1) - k (mu - d + l)) : ℝ) : ℂ) *
                (bspline k m (mu - d + l) t : ℂ)) = 0 := by
      have hbs : bspline k m (mu - d + l) t = 0 := by
        by_contra hne
        have ⟨_, h2⟩ := bspline_support hk ht m (mu - d + l) hne
        omega
      simp [hbs]
    rw [hzero, zero_add]
    have her : (Finset.Icc l d).erase l = Finset.Icc (l + 1) d := by
      ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [her]
    apply Finset.sum_congr rfl
    intro i hi
    have ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have hidx : mu - d + i + m + 1 = mu + i - l := by omega
    rw [hidx, if_neg (ne_of_gt (denom_pos hd hk hlt hi1 hi2))]
    ring
  have hsum2 :
      ∑ i ∈ Finset.Icc l d,
        blossomLevel k d mu c (fun _ => t) l i *
          (if k (mu - d + i + m + 2) - k (mu - d + i + 1) = 0 then (0 : ℂ)
           else (((k (mu - d + i + m + 2) - t) / (k (mu - d + i + m + 2) - k (mu - d + i + 1)) : ℝ) : ℂ) *
                (bspline k m (mu - d + i + 1) t : ℂ)) =
      ∑ i ∈ Finset.Icc (l + 1) d,
        ((1 - (t - k (mu - d + i)) / (k (mu + i - l) - k (mu - d + i)) : ℝ) : ℂ) *
          blossomLevel k d mu c (fun _ => t) l (i - 1) * (bspline k m (mu - d + i) t : ℂ) := by
    have hmem : d ∈ Finset.Icc l d := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hzero :
        blossomLevel k d mu c (fun _ => t) l d *
          (if k (mu - d + d + m + 2) - k (mu - d + d + 1) = 0 then (0 : ℂ)
           else (((k (mu - d + d + m + 2) - t) / (k (mu - d + d + m + 2) - k (mu - d + d + 1)) : ℝ) : ℂ) *
                (bspline k m (mu - d + d + 1) t : ℂ)) = 0 := by
      have hbs : bspline k m (mu - d + d + 1) t = 0 := by
        by_contra hne
        have ⟨h1, _⟩ := bspline_support hk ht m (mu - d + d + 1) hne
        omega
      simp [hbs]
    rw [hzero, zero_add]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_Icc] at hj
      have hidx1 : mu - d + j + 1 = mu - d + (j + 1) := by omega
      have hidx2 : mu - d + j + m + 2 = mu + (j + 1) - l := by omega
      have hdpos := denom_pos hd hk hlt (l := l) (i := j + 1) (by omega) (by omega)
      rw [hidx1, hidx2, if_neg (ne_of_gt hdpos)]
      simp only [Nat.add_sub_cancel]
      have hcoef : (k (mu + (j + 1) - l) - t) / (k (mu + (j + 1) - l) - k (mu - d + (j + 1))) =
          1 - (t - k (mu - d + (j + 1))) / (k (mu + (j + 1) - l) - k (mu - d + (j + 1))) := by
        have hne : k (mu + (j + 1) - l) - k (mu - d + (j + 1)) ≠ 0 := ne_of_gt hdpos
        field_simp [hne]; ring
      rw [hcoef]; ring
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [blossomLevel]
  ring

lemma blossom_bspline {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℂ} {t : ℝ}
    (hd : d ≤ mu) (hk : Monotone k) (hlt : k mu < k (mu + 1))
    (ht : t ∈ Set.Ico (k mu) (k (mu + 1))) :
    blossom k d mu c (fun _ => t) =
      ∑ i ∈ Finset.range (d + 1), c (mu - d + i) * (bspline k d (mu - d + i) t : ℂ) := by
  have hinv : ∀ l ≤ d,
      ∑ i ∈ Finset.Icc 0 d, blossomLevel k d mu c (fun _ => t) 0 i * (bspline k d (mu - d + i) t : ℂ) =
      ∑ i ∈ Finset.Icc l d, blossomLevel k d mu c (fun _ => t) l i * (bspline k (d - l) (mu - d + i) t : ℂ) := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hld
      exact (ih (by omega)).trans (blossomLevel_bspline_step hd hk hlt ht (by omega))
  have h := hinv d le_rfl
  have hL : ∑ i ∈ Finset.Icc 0 d, blossomLevel k d mu c (fun _ => t) 0 i * (bspline k d (mu - d + i) t : ℂ) =
      ∑ i ∈ Finset.range (d + 1), c (mu - d + i) * (bspline k d (mu - d + i) t : ℂ) := by
    have hset : Finset.Icc 0 d = Finset.range (d + 1) := by ext x; simp
    rw [hset]; rfl
  have hR : ∑ i ∈ Finset.Icc d d, blossomLevel k d mu c (fun _ => t) d i * (bspline k (d - d) (mu - d + i) t : ℂ) =
      blossom k d mu c (fun _ => t) := by
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, show mu - d + d = mu by omega]
    simp only [bspline, ht.1, ht.2, and_self, if_true, Complex.ofReal_one, mul_one, blossom]
  rw [← hL, h, hR]

/-! ### Part (d): convex weights independent of `c` -/

lemma blossomLevel_convex {k : ℕ → ℝ} {d mu : ℕ} {u : ℕ → ℝ}
    (hd : d ≤ mu) (hk : Monotone k) (hlt : k mu < k (mu + 1))
    (hu : ∀ l < d, u l ∈ Set.Icc (k mu) (k (mu + 1))) :
    ∀ l i, l ≤ i → i ≤ d →
      ∃ W : Fin (d + 1) → ℝ, (∀ r, 0 ≤ W r) ∧ (∑ r : Fin (d + 1), W r = 1) ∧
        ∀ c : ℕ → ℂ, blossomLevel k d mu c u l i =
          ∑ r : Fin (d + 1), (W r : ℂ) * c (mu - d + r.val)
  | 0, i, _, hid => by
    let idx : Fin (d + 1) := ⟨i, by omega⟩
    refine ⟨Pi.single idx 1, ?_, ?_, ?_⟩
    · intro r; simp only [Pi.single_apply]; split_ifs <;> norm_num
    · rw [Finset.sum_eq_single idx]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ idx) h
    · intro c
      rw [Finset.sum_eq_single idx]
      · simp [blossomLevel, idx]
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ idx) h
  | l + 1, i, hli, hid => by
    obtain ⟨W1, hW1_nn, hW1_sum, hW1_eq⟩ :=
      blossomLevel_convex hd hk hlt hu l (i - 1) (by omega) (by omega)
    obtain ⟨W2, hW2_nn, hW2_sum, hW2_eq⟩ :=
      blossomLevel_convex hd hk hlt hu l i (by omega) hid
    set lo : ℝ := k (mu - d + i)
    set hi : ℝ := k (mu + i - l)
    set w : ℝ := (u l - lo) / (hi - lo)
    have hdp : 0 < hi - lo := denom_pos hd hk hlt hli hid
    have hum := hu l (by omega)
    have hlo_le : lo ≤ u l := (hk (by omega : mu - d + i ≤ mu)).trans hum.1
    have hhi_ge : u l ≤ hi := hum.2.trans (hk (by omega : mu + 1 ≤ mu + i - l))
    have hw_nn : 0 ≤ w := div_nonneg (sub_nonneg.mpr hlo_le) hdp.le
    have hw_le1 : w ≤ 1 := (div_le_one hdp).mpr (by linarith)
    refine ⟨fun r => (1 - w) * W1 r + w * W2 r, ?_, ?_, ?_⟩
    · intro r; exact add_nonneg (mul_nonneg (by linarith) (hW1_nn r)) (mul_nonneg hw_nn (hW2_nn r))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hW1_sum, hW2_sum]; ring
    · intro c
      simp only [blossomLevel]
      change ((1 - w : ℝ) : ℂ) * blossomLevel k d mu c u l (i - 1) +
          (w : ℂ) * blossomLevel k d mu c u l i = _
      rw [hW1_eq c, hW2_eq c, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _; push_cast; ring


/-! ## The expansion in the Bernstein basis -/

/-- The first `m - j` arguments are `a`, the next `j` are `b`, the others come from `u`. -/
def pattern (a b : ℝ) (u : ℕ → ℝ) (m j : ℕ) : ℕ → ℝ := fun l => if l < m - j then a else if l < m then b else u l

/-- The arguments of row `j` (line 151): `d - j` times `a`, then `j` times `b`. -/
def rowArgs (a b : ℝ) (d j : ℕ) : ℕ → ℝ := fun l => if l < d - j then a else b

lemma blossom_congr {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℂ} {u v : ℕ → ℝ} (h : ∀ r < d, u r = v r) :
    blossom k d mu c u = blossom k d mu c v := blossomLevel_congr h

lemma blossom_affine (k : ℕ → ℝ) (d mu : ℕ) (c : ℕ → ℂ) (u : ℕ → ℝ) (l : ℕ) (α x y : ℝ) :
    blossom k d mu c (Function.update u l ((1 - α) * x + α * y)) =
      ((1 - α : ℝ) : ℂ) * blossom k d mu c (Function.update u l x) +
        (α : ℂ) * blossom k d mu c (Function.update u l y) :=
  blossomLevel_affine k d mu c u l α x y d d

lemma blossom_swap_args {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℂ} (hd : d ≤ mu) (hk : Monotone k)
    (hlt : k mu < k (mu + 1)) {i j : ℕ} (hi : i < d) (hj : j < d) (u v : ℕ → ℝ) (h1 : v i = u j) (h2 : v j = u i)
    (h3 : ∀ r < d, r ≠ i → r ≠ j → v r = u r) : blossom k d mu c v = blossom k d mu c u := by
  rw [← blossom_perm (c := c) hd hk hlt (Equiv.swap (⟨i, hi⟩ : Fin d) ⟨j, hj⟩) u]
  refine blossom_congr fun r hr => ?_
  unfold permAct
  rw [dif_pos hr]
  by_cases hri : r = i
  · subst hri
    rw [Equiv.swap_apply_left]
    exact h1
  by_cases hrj : r = j
  · subst hrj
    rw [Equiv.swap_apply_right]
    exact h2
  rw [Equiv.swap_apply_of_ne_of_ne (by simpa [Fin.ext_iff] using hri) (by simpa [Fin.ext_iff] using hrj)]
  exact h3 r hr hri hrj

/-- If the first `m` arguments are `(1 - y) a + y b`, the polar form is the Bernstein average over the patterns. -/
lemma blossom_expand {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℂ} (hd : d ≤ mu) (hk : Monotone k)
    (hlt : k mu < k (mu + 1)) (a b y : ℝ) :
    ∀ m ≤ d, ∀ u : ℕ → ℝ, (∀ l < m, u l = (1 - y) * a + y * b) →
      blossom k d mu c u = ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (((y ^ j * (1 - y) ^ (m - j) : ℝ) : ℂ) * blossom k d mu c (pattern a b u m j)) := by
  intro m
  induction m with
  | zero =>
    intro _ u _
    have : pattern a b u 0 0 = u := by funext l; simp [pattern]
    simp [this]
  | succ m ih =>
    intro hm u hu
    have hmd : m < d := hm
    have step : blossom k d mu c u =
        ((1 - y : ℝ) : ℂ) * blossom k d mu c (Function.update u m a) +
          (y : ℂ) * blossom k d mu c (Function.update u m b) := by
      have e : u = Function.update u m ((1 - y) * a + y * b) := by
        rw [← hu m (Nat.lt_succ_self m), Function.update_eq_self]
      conv_lhs => rw [e]
      exact blossom_affine k d mu c u m y a b
    have low : ∀ x : ℝ, ∀ l < m, Function.update u m x l = (1 - y) * a + y * b := fun x l hl => by
      rw [Function.update_of_ne (by omega)]; exact hu l (by omega)
    rw [step, ih (by omega) _ (low a), ih (by omega) _ (low b)]
    -- the two patterns of `m` arguments and one more argument are patterns of `m + 1` arguments
    have pb : ∀ j ≤ m, pattern a b (Function.update u m b) m j = pattern a b u (m + 1) (j + 1) := by
      intro j hj
      funext l
      unfold pattern
      have e : m + 1 - (j + 1) = m - j := by omega
      rw [e]
      by_cases h1 : l < m - j
      · rw [if_pos h1, if_pos h1]
      rw [if_neg h1, if_neg h1]
      by_cases h2 : l < m
      · rw [if_pos h2, if_pos (by omega)]
      rw [if_neg h2]
      by_cases h3 : l = m
      · subst h3; rw [Function.update_self, if_pos (by omega)]
      · rw [Function.update_of_ne h3, if_neg (by omega)]
    have pa : ∀ j ≤ m, blossom k d mu c (pattern a b (Function.update u m a) m j)
        = blossom k d mu c (pattern a b u (m + 1) j) := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        refine blossom_congr fun r _ => ?_
        unfold pattern
        simp only [Nat.sub_zero]
        by_cases h1 : r < m
        · rw [if_pos h1, if_pos (by omega)]
        rw [if_neg h1, if_neg h1]
        by_cases h3 : r = m
        · subst h3; rw [Function.update_self, if_pos (by omega)]
        · rw [Function.update_of_ne h3, if_neg (by omega), if_neg (by omega)]
      · have e1 : m + 1 - j = m - j + 1 := by omega
        have vmj : pattern a b (Function.update u m a) m j (m - j) = b := by
          unfold pattern
          rw [if_neg (lt_irrefl _), if_pos (by omega)]
        have vm : pattern a b (Function.update u m a) m j m = a := by
          unfold pattern
          rw [if_neg (by omega), if_neg (lt_irrefl _), Function.update_self]
        have wmj : pattern a b u (m + 1) j (m - j) = a := by
          unfold pattern
          rw [if_pos (by omega)]
        have wm : pattern a b u (m + 1) j m = b := by
          unfold pattern
          rw [if_neg (by omega), if_pos (Nat.lt_succ_self m)]
        refine (blossom_swap_args hd hk hlt (i := m - j) (j := m) (by omega) hmd _ _ ?_ ?_ ?_).symm
        · rw [wmj, vm]
        · rw [wm, vmj]
        · intro r _ r1 r2
          unfold pattern
          rw [e1]
          by_cases h1 : r < m - j
          · rw [if_pos h1, if_pos (by omega)]
          rw [if_neg h1, if_neg (by omega)]
          by_cases h2 : r < m
          · rw [if_pos h2, if_pos (by omega)]
          rw [if_neg h2, if_neg (by omega), Function.update_of_ne r2]
    -- Pascal's rule
    set G : ℕ → ℂ := fun j => blossom k d mu c (pattern a b u (m + 1) j) with hG
    have pas := Finset.sum_choose_succ_mul (R := ℂ)
      (fun p q => ((y ^ p * (1 - y) ^ q : ℝ) : ℂ) * G p) m
    refine Eq.trans ?_ pas.symm
    rw [Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ?_) (Finset.sum_congr rfl fun j hj => ?_)
    · have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      have e : m + 1 - j = (m - j) + 1 := by omega
      rw [pa j hjm, e, hG, pow_succ (1 - y)]
      push_cast; ring
    · have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      rw [pb j hjm, hG, pow_succ y]
      push_cast; ring

/-- The Bernstein polynomial number `j` of degree `d`. -/
def basis (d j : ℕ) (y : ℝ) : ℝ := (d.choose j : ℝ) * (y ^ j * (1 - y) ^ (d - j))

lemma basis_nonneg {d j : ℕ} {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 ≤ basis d j y :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))

lemma sum_basis (d : ℕ) (y : ℝ) : ∑ j ∈ Finset.range (d + 1), basis d j y = 1 := by
  have h := add_pow y (1 - y) d
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h.symm
  unfold basis; ring

/-- The polynomial of the spline on the cell number `mu`: the polar form with all arguments equal. -/
noncomputable def poly (k : ℕ → ℝ) (d mu : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ := blossom k d mu c (fun _ => t)

/-- `p t = Σ_j B_j(y) G(a, ..., a, b, ..., b)` with `t = (1 - y) a + y b`, for every `y`. -/
lemma poly_expand {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℂ} (hd : d ≤ mu) (hk : Monotone k)
    (hlt : k mu < k (mu + 1)) (a b y : ℝ) :
    poly k d mu c ((1 - y) * a + y * b) =
      ∑ j ∈ Finset.range (d + 1), (basis d j y : ℂ) * blossom k d mu c (rowArgs a b d j) := by
  unfold poly
  rw [blossom_expand hd hk hlt a b y d le_rfl _ (fun _ _ => rfl)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : blossom k d mu c (pattern a b (fun _ => (1 - y) * a + y * b) d j)
      = blossom k d mu c (rowArgs a b d j) :=
    blossom_congr fun r hr => by
      unfold pattern rowArgs
      by_cases h : r < d - j
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_pos hr]
  rw [e]
  unfold basis; push_cast; ring

/-- On its cell the polynomial is the spline. -/
lemma poly_eq_spline {k : ℕ → ℝ} {d mu n : ℕ} {c : ℕ → ℂ} {t : ℝ} (hd : d ≤ mu) (hk : Monotone k)
    (hn : mu < n) (ht : t ∈ Set.Ico (k mu) (k (mu + 1))) :
    ∑ i ∈ Finset.range n, c i * (bspline k d i t : ℂ) = poly k d mu c t := by
  have hlt : k mu < k (mu + 1) := lt_of_le_of_lt ht.1 ht.2
  unfold poly
  rw [blossom_bspline hd hk hlt ht]
  have supp : ∀ i, i ∉ Finset.Ico (mu - d) (mu + 1) → c i * (bspline k d i t : ℂ) = 0 := by
    intro i hi
    have : bspline k d i t = 0 := by
      by_contra h
      have := bspline_support hk ht d i h
      exact hi (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    rw [this]; simp
  have e1 : ∑ i ∈ Finset.range n, c i * (bspline k d i t : ℂ)
      = ∑ i ∈ Finset.Ico (mu - d) (mu + 1), c i * (bspline k d i t : ℂ) := by
    refine (Finset.sum_subset (fun i hi => ?_) (fun i _ hi => supp i hi)).symm
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_range.2 (by omega)
  rw [e1, Finset.sum_Ico_eq_sum_range, show mu + 1 - (mu - d) = d + 1 by omega]

/-! ## The derivative -/

lemma blossomLevel_linear (k : ℕ → ℝ) (d mu : ℕ) (x y : ℂ) (c₁ c₂ : ℕ → ℂ) (u : ℕ → ℝ) : ∀ m i,
    blossomLevel k d mu (fun n => x * c₁ n + y * c₂ n) u m i
      = x * blossomLevel k d mu c₁ u m i + y * blossomLevel k d mu c₂ u m i
  | 0, i => rfl
  | m + 1, i => by
    simp only [blossomLevel]
    rw [blossomLevel_linear k d mu x y c₁ c₂ u m (i - 1), blossomLevel_linear k d mu x y c₁ c₂ u m i]
    ring

lemma blossom_linear (k : ℕ → ℝ) (d mu : ℕ) (x y : ℂ) (c₁ c₂ : ℕ → ℂ) (u : ℕ → ℝ) :
    blossom k d mu (fun n => x * c₁ n + y * c₂ n) u = x * blossom k d mu c₁ u + y * blossom k d mu c₂ u :=
  blossomLevel_linear k d mu x y c₁ c₂ u d d

/-- `(c (n+1) - c n) / (k (n+d+1) - k (n+1))`. -/
noncomputable def delta (k : ℕ → ℝ) (d : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  (c (n + 1) - c n) / ((k (n + d + 1) - k (n + 1) : ℝ) : ℂ)

/-- The coefficients of the derivative, lines 160-162: `deg * (c (n+1) - c n) / gap`. -/
noncomputable def derivCoef (k : ℕ → ℝ) (d : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ := (d : ℂ) * delta k d c n

/-- The first level of the recursion with the argument `v`. -/
noncomputable def firstLevel (k : ℕ → ℝ) (d : ℕ) (c : ℕ → ℂ) (v : ℝ) (n : ℕ) : ℂ :=
  ((1 - (v - k (n + 1)) / (k (n + d + 1) - k (n + 1)) : ℝ) : ℂ) * c n
    + (((v - k (n + 1)) / (k (n + d + 1) - k (n + 1)) : ℝ) : ℂ) * c (n + 1)

/-- After the first level the recursion is that of degree `d - 1` on the knots moved by one. -/
lemma blossomLevel_first {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℂ} {v : ℝ} {s u : ℕ → ℝ} (hd : d ≤ mu) (hd1 : 1 ≤ d)
    (h0 : u 0 = v) (hs : ∀ l, u (l + 1) = s l) : ∀ m i, m + 1 ≤ i → i ≤ d →
      blossomLevel k d mu c u (m + 1) i
        = blossomLevel (fun n => k (n + 1)) (d - 1) (mu - 1) (firstLevel k d c v) s m (i - 1)
  | 0, i, hi, hid => by
    simp only [blossomLevel, h0]
    unfold firstLevel
    have e1 : mu - 1 - (d - 1) + (i - 1) = mu - d + (i - 1) := by omega
    have e2 : mu - d + (i - 1) + 1 = mu - d + i := by omega
    have e3 : mu - d + (i - 1) + d + 1 = mu + i - 0 := by omega
    rw [e1, e2, e3]
  | m + 1, i, hi, hid => by
    have ih1 := blossomLevel_first (k := k) (c := c) hd hd1 h0 hs m (i - 1) (by omega) (by omega)
    have ih2 := blossomLevel_first (k := k) (c := c) hd hd1 h0 hs m i (by omega) hid
    conv_lhs => rw [blossomLevel]
    conv_rhs => rw [blossomLevel]
    have e1 : mu - 1 - (d - 1) + (i - 1) + 1 = mu - d + i := by omega
    have e2 : mu - 1 + (i - 1) - m + 1 = mu + i - (m + 1) := by omega
    simp only [ih1, ih2, hs, e1, e2]

/-- `v` first, then `t` for all other arguments. -/
def cons (v t : ℝ) : ℕ → ℝ := fun l => if l = 0 then v else t

lemma blossom_cons_sub {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℂ} (hd : d ≤ mu) (hd1 : 1 ≤ d) (α β t : ℝ) :
    blossom k d mu c (cons β t) - blossom k d mu c (cons α t)
      = ((β - α : ℝ) : ℂ) * poly (fun n => k (n + 1)) (d - 1) (mu - 1) (delta k d c) t := by
  have h : ∀ v, blossom k d mu c (cons v t)
      = blossom (fun n => k (n + 1)) (d - 1) (mu - 1) (firstLevel k d c v) (fun _ => t) := by
    intro v
    have := blossomLevel_first (k := k) (c := c) (v := v) (s := fun _ => t) (u := cons v t) hd hd1 rfl
      (fun l => by simp [cons]) (d - 1) d (by omega) le_rfl
    rw [show d - 1 + 1 = d by omega] at this
    exact this
  have split : firstLevel k d c β = fun n => 1 * firstLevel k d c α n + ((β - α : ℝ) : ℂ) * delta k d c n := by
    funext n
    unfold firstLevel delta
    push_cast
    ring
  rw [h β, h α, split, blossom_linear]
  unfold poly
  ring

/-- The derivative of the polynomial of a spline is the polynomial of the spline with the coefficients
`deg * difference / gap`, one degree lower, on the knots without the first. -/
lemma hasDerivAt_poly {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℂ} (hd : d ≤ mu) (hd1 : 1 ≤ d) (hk : Monotone k)
    (hlt : k mu < k (mu + 1)) (t : ℝ) :
    HasDerivAt (poly k d mu c) (poly (fun n => k (n + 1)) (d - 1) (mu - 1) (derivCoef k d c) t) t := by
  set G : ℕ → ℂ := fun j => blossom k d mu c (rowArgs t (t + 1) d j) with hG
  have expand : ∀ s : ℝ, poly k d mu c s = ∑ j ∈ Finset.range (d + 1), (basis d j (s - t) : ℂ) * G j := by
    intro s
    have h := poly_expand (c := c) hd hk hlt t (t + 1) (s - t)
    have e : (1 - (s - t)) * t + (s - t) * (t + 1) = s := by ring
    rwa [e] at h
  -- only the first two Bernstein polynomials have a derivative at 0
  have db : ∀ j, HasDerivAt (fun y => basis d j y)
      (if j = 0 then -(d : ℝ) else if j = 1 then (d : ℝ) else 0) 0 := by
    intro j
    have h1 := (hasDerivAt_pow j (0 : ℝ))
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_sub 1).pow (d - j)
    have h := (h1.mul h2).const_mul (d.choose j : ℝ)
    refine h.congr_deriv ?_
    simp only [id_eq, sub_zero, Pi.pow_apply, one_pow, mul_one]
    rcases j with _ | _ | j
    · simp
    · simp
    · simp
  have ds : HasDerivAt (fun s => ∑ j ∈ Finset.range (d + 1), (basis d j (s - t) : ℂ) * G j)
      (∑ j ∈ Finset.range (d + 1), ((if j = 0 then -(d : ℝ) else if j = 1 then (d : ℝ) else 0 : ℝ) : ℂ) * G j) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h : HasDerivAt (fun y => basis d j y)
        (if j = 0 then -(d : ℝ) else if j = 1 then (d : ℝ) else 0) (t - t) := by
      rw [sub_self]; exact db j
    have h' := HasDerivAt.comp_sub_const t t h
    exact (h'.ofReal_comp).mul_const (G j)
  have val : ∑ j ∈ Finset.range (d + 1), ((if j = 0 then -(d : ℝ) else if j = 1 then (d : ℝ) else 0 : ℝ) : ℂ) * G j
      = (d : ℂ) * (G 1 - G 0) := by
    have sub : ({0, 1} : Finset ℕ) ⊆ Finset.range (d + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact Finset.mem_range.2 (by omega)
    rw [← Finset.sum_subset sub]
    · rw [Finset.sum_pair zero_ne_one]
      simp; ring
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [if_neg hx.1, if_neg hx.2]; simp
  have g0 : G 0 = blossom k d mu c (cons t t) := by
    refine blossom_congr fun r hr => ?_
    unfold rowArgs cons
    rw [Nat.sub_zero, if_pos hr, ite_self]
  have g1 : G 1 = blossom k d mu c (cons (t + 1) t) := by
    refine blossom_swap_args hd hk hlt (i := 0) (j := d - 1) (by omega) (by omega) _ _ ?_ ?_ ?_
    · unfold rowArgs cons
      by_cases h : d - 1 = 0
      · rw [if_pos h, if_neg (show ¬ 0 < d - 1 by omega)]
      · rw [if_neg h, if_pos (show 0 < d - 1 by omega)]
    · unfold rowArgs cons
      rw [if_neg (lt_irrefl _), if_pos rfl]
    · intro r hr r0 r1
      unfold rowArgs cons
      rw [if_pos (show r < d - 1 by omega), if_neg r0]
  have diff := blossom_cons_sub (k := k) (c := c) hd hd1 t (t + 1) t
  rw [add_sub_cancel_left, Complex.ofReal_one, one_mul, ← g0, ← g1] at diff
  have lin : poly (fun n => k (n + 1)) (d - 1) (mu - 1) (derivCoef k d c) t
      = (d : ℂ) * poly (fun n => k (n + 1)) (d - 1) (mu - 1) (delta k d c) t := by
    have e : derivCoef k d c = fun n => (d : ℂ) * delta k d c n + 0 * delta k d c n := by
      funext n; unfold derivCoef; ring
    unfold poly
    rw [e, blossom_linear]; ring
  have f : poly k d mu c = fun s => ∑ j ∈ Finset.range (d + 1), (basis d j (s - t) : ℂ) * G j := funext expand
  rw [f, lin, ← diff, ← val]
  exact ds

end bounds.bernstein.Blossom
