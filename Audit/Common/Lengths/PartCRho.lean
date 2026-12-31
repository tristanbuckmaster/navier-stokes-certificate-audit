import Audit.Common.Lengths.PartCWords

/-!
# Part C: the rests of the rounding to integers, from above

The sum of the squares of the rests of `row_integers` for one row (`rho_up`). `PartCAbove.lean` puts it into
`MiddlesAbove`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables
open arith.kernels.exact_arith arith.kernels.residue_product

namespace Common.Lengths.PartC

variable (M : ArithModel)

/-- **The sum of the squares of the rests of one row**, from above. `x a` bounds the words of position `a`. -/
lemma rho_up (g : RowIntegerArgs) (m : RowArrays) (noexp : g.inner_exp = none) (lo : g.has_lo = true)
    (i : ℕ) {s : ℤ} (row : g.row_exp i = s) (s_lo : -480 ≤ s) (s_hi : s ≤ 480) (x : ℕ → ℝ)
    (words : ∀ a < g.n_inner, (m.hi (i * g.ld + a)).IsFin ∧ (m.lo (i * g.ld + a)).IsFin ∧
      |(m.hi (i * g.ld + a)).val| + |(m.lo (i * g.ld + a)).val| = x a ∧ x a ≤ 2 ^ (400 : ℤ) ∧
      (2 : ℝ) ^ s * x a ≤ 2 ^ (124 : ℤ))
    (len : g.n_inner ≤ 80802) (partial_ : ℤ → Float64Val) (n_part : ℕ) (_cover : g.n_inner ≤ n_part * 512)
    (written : ∀ k < n_part, partial_ (i * n_part + k) =
      warp_sum_ru M (fun lane => thread_rest_sq M false g m i k lane.val) 0) :
    ∃ rho : ℝ, Up ((List.range n_part).foldl (fun rho k => M.add_ru rho (partial_ (i * n_part + k))) float64Zero) rho ∧
      rho ≤ (1 + 1 / 10 ^ 8) * ((2 : ℝ) ^ s) ^ 2 * (∑ a ∈ Finset.range g.n_inner, x a ^ 2) + 2 ^ (-720 : ℤ) := by
  have u0 := u_nonneg
  have u1 := u_tiny
  have η0 := eta_pos'
  have η1 := eta_le_one
  have two_s : (0 : ℝ) < 2 ^ s := by positivity
  set C : ℕ → ℝ := fun a => (1 + 4 * u) * ((2 : ℝ) ^ s * x a) + 2 ^ (-397 : ℤ) with hC
  set F : ℕ → ℝ := fun a => if a < g.n_inner then C a ^ 2 else 0 with hF
  have F0 : ∀ a, 0 ≤ F a := fun a => by
    simp only [hF]; split
    · exact sq_nonneg _
    · exact le_rfl
  have x0 : ∀ a < g.n_inner, 0 ≤ x a := fun a ha => by
    rw [← (words a ha).2.2.1]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have C0 : ∀ a < g.n_inner, 0 ≤ C a := fun a ha => by
    have := x0 a ha
    simp only [hC]; positivity
  have C126 : ∀ a < g.n_inner, C a ≤ 2 ^ (126 : ℤ) := by
    intro a ha
    have h1 := (words a ha).2.2.2.2
    have h2 := mul_le_mul (show 1 + 4 * u ≤ 2 by linarith) h1 (mul_nonneg two_s.le (x0 a ha)) (by norm_num)
    have h3 : (2 : ℝ) ^ (-397 : ℤ) ≤ 2 ^ (125 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h4 : 2 * (2 : ℝ) ^ (124 : ℤ) = 2 ^ (125 : ℤ) := by
      rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h5 : (2 : ℝ) ^ (126 : ℤ) = 2 ^ (125 : ℤ) + 2 ^ (125 : ℤ) := by
      rw [← two_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    simp only [hC]; linarith
  have F252 : ∀ a, F a ≤ 2 ^ (252 : ℤ) := by
    intro a
    simp only [hF]
    split
    · rename_i ha
      refine (pow_le_pow_left₀ (C0 a ha) (C126 a ha) 2).trans_eq ?_
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    · positivity
  -- one thread
  set S : ℕ → ℕ → ℝ := fun γ lane => ∑ seg ∈ Finset.range 4, ∑ e ∈ Finset.range 4,
    F (((γ * 4 + seg) * 32 + lane) * 4 + e) with hS
  have S0 : ∀ γ lane, 0 ≤ S γ lane := fun γ lane =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => F0 _
  have S256 : ∀ γ lane, S γ lane ≤ 2 ^ (256 : ℤ) := by
    intro γ lane
    refine (Finset.sum_le_card_nsmul _ _ ((2 : ℝ) ^ (254 : ℤ)) fun seg _ => ?_).trans ?_
    · refine (Finset.sum_le_card_nsmul _ _ (2 ^ (252 : ℤ)) fun e _ => F252 _).trans ?_
      rw [Finset.card_range, nsmul_eq_mul]
      exact two_mul_le (k := 2) (by norm_num) (by positivity) le_rfl (by norm_num)
    · rw [Finset.card_range, nsmul_eq_mul]
      exact two_mul_le (k := 2) (by norm_num) (by positivity) le_rfl (by norm_num)
  have eta16 : (16 : ℝ) * etaMin ≤ 16 := by linarith
  have thread : ∀ γ lane : ℕ, Up (thread_rest_sq M false g m i γ lane) ((1 + 2 * u) ^ 16 * (S γ lane + 16 * etaMin)) := by
    intro γ lane
    rw [thread_fold]
    set L := (thread_segments g γ lane).flatMap fun seg => (List.range 4).map fun e => first_entry γ lane seg + e with hL
    set L' := L.filter (fun a => a < g.n_inner) with hL'
    have segs : (thread_segments g γ lane).Sublist (List.range 4) := List.filter_sublist
    have len : L'.length ≤ 16 := by
      refine (List.length_filter_le _ _).trans ?_
      rw [hL, List.length_flatMap]
      simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
      have := segs.length_le
      rw [List.length_range] at this
      omega
    have sum : (L'.map fun a => C a ^ 2).sum ≤ S γ lane := by
      have a : ∀ l : List ℕ, ((l.filter fun a => a < g.n_inner).map fun a => C a ^ 2).sum = (l.map F).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons b l ih =>
          by_cases h : b < g.n_inner
          · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ih, List.map_cons,
              List.sum_cons]
            simp only [hF, if_pos h]
          · rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, List.sum_cons]
            simp only [hF, if_neg h, zero_add]
      have b : (L.map F).sum =
          ((thread_segments g γ lane).map fun seg => ∑ e ∈ Finset.range 4, F (first_entry γ lane seg + e)).sum := by
        rw [hL]
        generalize thread_segments g γ lane = l
        induction l with
        | nil => rfl
        | cons seg l ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map]
          congr 1
      rw [hL', a, b]
      refine (List.Sublist.sum_le_sum (segs.map _) fun y hy => ?_).trans_eq ?_
      · obtain ⟨seg, -, rfl⟩ := List.mem_map.1 hy
        exact Finset.sum_nonneg fun _ _ => F0 _
      · rfl
    have sum0 : 0 ≤ (L'.map fun a => C a ^ 2).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
        exact sq_nonneg _
    have entry : ∀ a ∈ L', ∃ A : ℝ, Up (entry_number M false g m i a 0).size A ∧ A * A ≤ C a ^ 2 := by
      intro a ha
      have an : a < g.n_inner := by simpa using (List.mem_filter.1 ha).2
      obtain ⟨hh, hl, e, xb, -⟩ := words a an
      have up := entry_up M g m noexp lo i a row s_lo s_hi hh hl (e ▸ xb)
      rw [e] at up
      exact ⟨C a, up, le_of_eq (sq (C a)).symm⟩
    have mono : (1 + 2 * u) ^ L'.length * (0 + (L'.map fun a => C a ^ 2).sum + L'.length * etaMin) ≤
        (1 + 2 * u) ^ 16 * (S γ lane + 16 * etaMin) := by
      rw [zero_add]
      have n : (L'.length : ℝ) ≤ 16 := by exact_mod_cast len
      exact mul_le_mul (pow_le_pow_right₀ (by linarith) len)
        (add_le_add sum (mul_le_mul_of_nonneg_right n η0.le))
        (add_nonneg sum0 (mul_nonneg (Nat.cast_nonneg _) η0.le)) (by positivity)
    have small : (1 + 2 * u) ^ 16 * (S γ lane + 16 * etaMin) ≤ 2 ^ (990 : ℤ) := by
      have p2 : (1 + 2 * u) ^ 16 ≤ (2 : ℝ) ^ (1 : ℤ) := by rw [zpow_one]; exact pow_le_two (by norm_num)
      exact two_mul_le p2 (add_nonneg (S0 _ _) (by linarith))
        (two_add (S256 γ lane) (eta16.trans (le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℤ)) (two_le (by norm_num))))
          (le_refl _)) (by norm_num)
    exact (fold_up M (fun a => (entry_number M false g m i a 0).size) (fun a => C a ^ 2) L' entry float64Zero up_zero
      (mono.trans small)).mono mono
  -- one warp
  set G : ℕ → ℝ := fun γ => ∑ t ∈ Finset.range 512, F (γ * 512 + t) with hG
  have G0 : ∀ γ, 0 ≤ G γ := fun γ => Finset.sum_nonneg fun _ _ => F0 _
  have G262 : ∀ γ, G γ ≤ 2 ^ (261 : ℤ) := by
    intro γ
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ (252 : ℤ)) fun e _ => F252 _).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    exact two_mul_le (k := 9) (by norm_num) (by positivity) le_rfl (by norm_num)
  set P : ℕ → ℝ := fun γ => if γ * 512 < g.n_inner then (1 + 2 * u) ^ 21 * (G γ + 600 * etaMin) else 0 with hP
  have P0 : ∀ γ, 0 ≤ P γ := fun γ => by
    simp only [hP]; split
    · exact mul_nonneg (by positivity) (add_nonneg (G0 _) (by linarith))
    · exact le_rfl
  have P270 : ∀ γ, P γ ≤ 2 ^ (270 : ℤ) := fun γ => by
    simp only [hP]; split
    · have a : (600 : ℝ) * etaMin ≤ 600 := by linarith
      have p2 : (1 + 2 * u) ^ 21 ≤ (2 : ℝ) ^ (1 : ℤ) := by rw [zpow_one]; exact pow_le_two (by norm_num)
      exact two_mul_le p2 (add_nonneg (G0 _) (by linarith))
        (two_add (G262 γ) (a.trans (le_trans (by norm_num : (600 : ℝ) ≤ 2 ^ (10 : ℤ)) (two_le (by norm_num))))
          (le_refl _)) (by norm_num)
    · positivity
  have warp : ∀ k < n_part, k * 512 < g.n_inner → Up (partial_ (i * n_part + k)) (P k) := by
    intro k hk used
    rw [written k hk]
    set X : Fin 32 → ℝ := fun lane => (1 + 2 * u) ^ 16 * (S k lane.val + 16 * etaMin) with hX
    have X900 : ∀ l, X l ≤ 2 ^ (900 : ℤ) := by
      intro l
      have p2 : (1 + 2 * u) ^ 16 ≤ (2 : ℝ) ^ (1 : ℤ) := by rw [zpow_one]; exact pow_le_two (by norm_num)
      exact two_mul_le p2 (add_nonneg (S0 _ _) (by linarith))
        (two_add (S256 k l.val) (eta16.trans (le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℤ)) (two_le (by norm_num))))
          (le_refl _)) (by norm_num)
    have w := warp_up M (s := fun lane => thread_rest_sq M false g m i k lane.val) (x := X)
      (fun l => thread k l.val) X900
    refine w.mono ?_
    have sum : ∑ l, X l = (1 + 2 * u) ^ 16 * (G k + 512 * etaMin) := by
      rw [hX, ← Finset.mul_sum, Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun l => S k l),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show ∑ l ∈ Finset.range 32, S k l = G k from sum_digits F k]
      push_cast; ring
    have Pk : P k = (1 + 2 * u) ^ 21 * (G k + 600 * etaMin) := if_pos used
    rw [sum, Pk, show (21 : ℕ) = 5 + 16 from rfl, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have one : (1 : ℝ) ≤ (1 + 2 * u) ^ 16 := one_le_pow₀ (by linarith)
    have a : 31 * etaMin ≤ (1 + 2 * u) ^ 16 * (31 * etaMin) := le_mul_of_one_le_left (by linarith) one
    have b : G k + 512 * etaMin + 31 * etaMin ≤ G k + 600 * etaMin := by linarith
    have c := mul_le_mul_of_nonneg_left b (le_trans zero_le_one one)
    linarith
  have empty : ∀ k < n_part, ¬ k * 512 < g.n_inner → partial_ (i * n_part + k) = float64Zero := by
    intro k hk unused
    rw [written k hk]
    refine warp_zero M _ fun l => ?_
    rw [thread_fold]
    have : (((thread_segments g k l.val).flatMap fun seg => (List.range 4).map fun e => first_entry k l.val seg + e).filter
        fun a => a < g.n_inner) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      obtain ⟨seg, -, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
      have : k * 512 ≤ first_entry k l.val seg := by unfold first_entry; omega
      simp only [decide_eq_true_eq]; omega
    rw [this]; rfl
  -- the sum over the warps
  have used158 : ∀ k, k * 512 < g.n_inner → k < 158 := fun k h => by omega
  have sumP : ∀ k, ∑ j ∈ Finset.range k, P j ≤ 2 ^ (278 : ℤ) := by
    intro k
    have z : ∀ j, 158 ≤ j → P j = 0 := fun j hj => if_neg fun h => by have := used158 j h; omega
    have a : ∑ j ∈ Finset.range k, P j ≤ ∑ j ∈ Finset.range 200, P j := by
      have e : ∑ j ∈ Finset.range k, P j = ∑ j ∈ (Finset.range k).filter (· < 200), P j := by
        refine (Finset.sum_filter_of_ne fun j _ ne => ?_).symm
        by_contra c
        exact ne (z j (by omega))
      rw [e]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => P0 j
      rw [Finset.mem_filter] at hj
      exact Finset.mem_range.2 hj.2
    refine a.trans ((Finset.sum_le_card_nsmul _ _ (2 ^ (270 : ℤ)) fun j _ => P270 j).trans ?_)
    rw [Finset.card_range, nsmul_eq_mul]
    exact two_mul_le (k := 8) (by norm_num) (by positivity) le_rfl (by norm_num)
  have fold : ∀ k ≤ n_part,
      Up ((List.range k).foldl (fun rho (k : ℕ) => M.add_ru rho (partial_ (i * n_part + k))) float64Zero)
      ((1 + 2 * u) ^ (min k 200) * (∑ j ∈ Finset.range k, P j + (min k 200 : ℕ) * etaMin)) := by
    intro k
    induction k with
    | zero => intro _; simpa using up_zero
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl]
      set r := (List.range k).foldl (fun rho (k : ℕ) => M.add_ru rho (partial_ (i * n_part + k))) float64Zero with hr
      have nn : ∀ j : ℕ, 0 ≤ ∑ j ∈ Finset.range j, P j := fun j => Finset.sum_nonneg fun _ _ => P0 _
      have mm : ∀ j : ℕ, 0 ≤ ((min j 200 : ℕ) : ℝ) * etaMin := fun j => mul_nonneg (Nat.cast_nonneg _) η0.le
      by_cases used : k * 512 < g.n_inner
      · have k158 := used158 k used
        have m1 : min k 200 = k := by omega
        have m2 : min (k + 1) 200 = k + 1 := by omega
        rw [m1] at prev
        rw [m2, Finset.sum_range_succ]
        have q := warp k (by omega) used
        have small : (1 + 2 * u) ^ k * (∑ j ∈ Finset.range k, P j + (k : ℕ) * etaMin) + P k ≤ big := by
          refine big_of ?_
          have a : (k : ℝ) * etaMin ≤ 200 := by
            have : (k : ℝ) ≤ 200 := by exact_mod_cast (show k ≤ 200 by omega)
            exact (mul_le_mul this η1 η0.le (by norm_num)).trans_eq (mul_one _)
          have p2 : (1 + 2 * u) ^ k ≤ (2 : ℝ) ^ (1 : ℤ) := by rw [zpow_one]; exact pow_le_two (by omega)
          have b := two_mul_le (b := 280) p2 (add_nonneg (nn k) (mul_nonneg (Nat.cast_nonneg _) η0.le))
            (two_add (sumP k) (a.trans (le_trans (by norm_num : (200 : ℝ) ≤ 2 ^ (8 : ℤ)) (two_le (by norm_num))))
              (le_refl _)) (by norm_num)
          exact two_add b ((P270 k).trans (two_le (by norm_num))) (by norm_num)
        have h := (add_ru_up M prev q small).1
        refine h.mono ?_
        set p := (1 + 2 * u) ^ k with hp
        have p1 : 1 ≤ p := one_le_pow₀ (by linarith)
        set A := ∑ j ∈ Finset.range k, P j with hA
        have e : (1 + 2 * u) ^ (k + 1) = (1 + 2 * u) * p := by rw [pow_succ, mul_comm]
        rw [e]
        have h1 : P k ≤ p * P k := le_mul_of_one_le_left (P0 k) p1
        have h2 : etaMin ≤ (1 + 2 * u) * p * etaMin :=
          le_mul_of_one_le_left η0.le (one_le_mul_of_one_le_of_one_le (by linarith) p1)
        have h3 : (1 + 2 * u) * (p * (A + k * etaMin) + P k) ≤ (1 + 2 * u) * (p * (A + P k + k * etaMin)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have x : (1 + 2 * u) * p * (A + P k + ((k + 1 : ℕ) : ℝ) * etaMin) =
            (1 + 2 * u) * (p * (A + P k + k * etaMin)) + (1 + 2 * u) * p * etaMin := by push_cast; ring
        rw [x]; linarith
      · rw [empty k (by omega) used]
        have e : M.add_ru r float64Zero = r := by
          obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin prev.1
          rw [add_ru_finite M prev.1 (show float64Zero.IsFin from trivial), ev]
          have z : float64Zero.val = 0 := rfl
          have : (Float64Val.finite v hv).val + float64Zero.val = v := by rw [z, add_zero]; rfl
          rw [this, roundRUVal_eq_self M hv]
        rw [e]
        refine prev.mono ?_
        have le : min k 200 ≤ min (k + 1) 200 := by omega
        have le' : ((min k 200 : ℕ) : ℝ) ≤ (min (k + 1) 200 : ℕ) := by exact_mod_cast le
        refine mul_le_mul (pow_le_pow_right₀ (by linarith) le) ?_ (add_nonneg (nn k) (mm k)) (by positivity)
        rw [Finset.sum_range_succ]
        have := P0 k
        have := mul_le_mul_of_nonneg_right le' η0.le
        linarith
  refine ⟨_, by
    simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.foldl_map]
    exact fold n_part le_rfl, ?_⟩
  -- the size of the bound
  set N2 := ∑ a ∈ Finset.range g.n_inner, x a ^ 2 with hN2
  have N20 : 0 ≤ N2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have CC : ∑ a ∈ Finset.range g.n_inner, C a ^ 2 ≤
      (1 + 1 / 10 ^ 10) * ((2 : ℝ) ^ s) ^ 2 * N2 + 2 ^ (-730 : ℤ) := by
    have one : ∀ a < g.n_inner, C a ^ 2 ≤ (1 + 1 / 10 ^ 10) * ((2 : ℝ) ^ s) ^ 2 * x a ^ 2 + 2 ^ (-750 : ℤ) := by
      intro a ha
      set A := (1 + 4 * u) * ((2 : ℝ) ^ s * x a) with hA
      set t : ℝ := 2 ^ (-397 : ℤ) with ht
      have young : (A + t) ^ 2 ≤ (1 + 1 / 2 ^ 40) * A ^ 2 + (1 + 2 ^ 40) * t ^ 2 := by
        have h := sq_nonneg (A / 2 ^ 20 - t * 2 ^ 20)
        have e : (A / 2 ^ 20 - t * 2 ^ 20) ^ 2 = 1 / 2 ^ 40 * A ^ 2 - 2 * A * t + 2 ^ 40 * t ^ 2 := by ring
        rw [e] at h
        linarith [show (A + t) ^ 2 = A ^ 2 + 2 * A * t + t ^ 2 by ring]
      have t2 : (1 + 2 ^ 40) * t ^ 2 ≤ 2 ^ (-750 : ℤ) := by
        have e : t ^ 2 = 2 ^ (-794 : ℤ) := by
          rw [ht, ← zpow_natCast, ← zpow_mul]; norm_num
        have b : (1 + 2 ^ 40 : ℝ) ≤ 2 ^ (41 : ℤ) := by norm_num
        rw [e]
        refine (mul_le_mul_of_nonneg_right b (by positivity)).trans ?_
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have k : (1 + 1 / 2 ^ 40) * (1 + 4 * u) ^ 2 ≤ 1 + 1 / 10 ^ 10 := by
        have : (1 + 4 * u) ^ 2 ≤ (1 + 4 * (1 / 10 ^ 15)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (by norm_num)
      have m := mul_le_mul_of_nonneg_right k (show 0 ≤ ((2 : ℝ) ^ s * x a) ^ 2 by positivity)
      have e1 : (1 + 1 / 2 ^ 40) * A ^ 2 = (1 + 1 / 2 ^ 40) * (1 + 4 * u) ^ 2 * ((2 : ℝ) ^ s * x a) ^ 2 := by
        rw [hA]; ring
      have e2 : (1 + 1 / 10 ^ 10) * ((2 : ℝ) ^ s) ^ 2 * x a ^ 2 = (1 + 1 / 10 ^ 10) * ((2 : ℝ) ^ s * x a) ^ 2 := by
        ring
      change (A + t) ^ 2 ≤ _
      rw [e2]; linarith
    refine (Finset.sum_le_sum fun a ha => one a (Finset.mem_range.1 ha)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine add_le_add le_rfl ?_
    have n : (g.n_inner : ℝ) ≤ 2 ^ (17 : ℤ) := by
      have : (g.n_inner : ℝ) ≤ 80802 := by exact_mod_cast len
      exact this.trans (by norm_num)
    refine (mul_le_mul_of_nonneg_right n (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- only the first 158 warps count
  have sum : ∑ j ∈ Finset.range n_part, P j ≤
      (1 + 2 * u) ^ 21 * (∑ a ∈ Finset.range g.n_inner, C a ^ 2 + 100000 * etaMin) := by
    set m0 := min n_part 158 with hm0
    have e : ∑ j ∈ Finset.range n_part, P j = ∑ j ∈ Finset.range m0, P j := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj nj => ?_).symm
      rw [Finset.mem_range] at hj nj
      exact if_neg fun h => by have := used158 j h; omega
    have le : ∀ j ∈ Finset.range m0, P j ≤ (1 + 2 * u) ^ 21 * (G j + 600 * etaMin) := by
      intro j _
      simp only [hP]; split
      · exact le_rfl
      · exact mul_nonneg (by positivity) (add_nonneg (G0 _) (by linarith))
    have blocks : ∀ b, ∑ j ∈ Finset.range b, G j = ∑ t ∈ Finset.range (b * 512), F t := by
      intro b
      induction b with
      | zero => simp
      | succ b ih => rw [Finset.sum_range_succ, ih, Nat.add_mul, one_mul, Finset.sum_range_add]
    have FC : ∑ t ∈ Finset.range (m0 * 512), F t ≤ ∑ a ∈ Finset.range g.n_inner, C a ^ 2 := by
      have a : ∑ t ∈ Finset.range (m0 * 512), F t = ∑ t ∈ (Finset.range (m0 * 512)).filter (· < g.n_inner), F t := by
        refine (Finset.sum_filter_of_ne fun t _ ne => ?_).symm
        by_contra c
        exact ne (if_neg c)
      have b : ∑ t ∈ Finset.range g.n_inner, F t = ∑ a ∈ Finset.range g.n_inner, C a ^ 2 :=
        Finset.sum_congr rfl fun t ht => if_pos (Finset.mem_range.1 ht)
      rw [a, ← b]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => F0 t
      rw [Finset.mem_filter] at ht
      exact Finset.mem_range.2 ht.2
    rw [e]
    refine (Finset.sum_le_sum le).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, blocks, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add FC ?_) (by positivity)
    have : (m0 : ℝ) ≤ 158 := by exact_mod_cast (show m0 ≤ 158 by omega)
    have h := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 600 * etaMin by linarith)
    linarith
  have m200 : min n_part 200 ≤ 200 := Nat.min_le_right _ _
  have CC0 : 0 ≤ ∑ a ∈ Finset.range g.n_inner, C a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have eta730 : 100200 * etaMin ≤ (2 : ℝ) ^ (-730 : ℤ) := by
    have e : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := by unfold etaMin; norm_num
    rw [e]
    have a : (100200 : ℝ) ≤ 2 ^ (17 : ℤ) := by norm_num
    refine (mul_le_mul_of_nonneg_right a (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have inner : ∑ j ∈ Finset.range n_part, P j + (min n_part 200 : ℕ) * etaMin ≤
      (1 + 2 * u) ^ 21 * (∑ a ∈ Finset.range g.n_inner, C a ^ 2 + 100200 * etaMin) := by
    have one : (1 : ℝ) ≤ (1 + 2 * u) ^ 21 := one_le_pow₀ (by linarith)
    have a : ((min n_part 200 : ℕ) : ℝ) * etaMin ≤ (1 + 2 * u) ^ 21 * (200 * etaMin) := by
      have : ((min n_part 200 : ℕ) : ℝ) ≤ 200 := by exact_mod_cast m200
      exact (mul_le_mul_of_nonneg_right this η0.le).trans (le_mul_of_one_le_left (by linarith) one)
    have e : (1 + 2 * u) ^ 21 * (∑ a ∈ Finset.range g.n_inner, C a ^ 2 + 100200 * etaMin) =
        (1 + 2 * u) ^ 21 * (∑ a ∈ Finset.range g.n_inner, C a ^ 2 + 100000 * etaMin) +
          (1 + 2 * u) ^ 21 * (200 * etaMin) := by ring
    rw [e]; linarith
  have pw : (1 + 2 * u) ^ (min n_part 200) * (1 + 2 * u) ^ 21 ≤ 1 + 1 / 10 ^ 9 := by
    rw [← pow_add]
    refine (pow_two_u_le (by omega)).trans ?_
    have : (2 : ℝ) ^ (-34 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
    linarith
  have last : ∑ a ∈ Finset.range g.n_inner, C a ^ 2 + 100200 * etaMin ≤
      (1 + 1 / 10 ^ 10) * ((2 : ℝ) ^ s) ^ 2 * N2 + 2 ^ (-729 : ℤ) := by
    have e : (2 : ℝ) ^ (-730 : ℤ) + 2 ^ (-730 : ℤ) = 2 ^ (-729 : ℤ) := by
      rw [← two_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    linarith
  have Z0 : 0 ≤ ∑ a ∈ Finset.range g.n_inner, C a ^ 2 + 100200 * etaMin := by linarith
  calc (1 + 2 * u) ^ (min n_part 200) * (∑ j ∈ Finset.range n_part, P j + (min n_part 200 : ℕ) * etaMin)
      ≤ (1 + 2 * u) ^ (min n_part 200) *
          ((1 + 2 * u) ^ 21 * (∑ a ∈ Finset.range g.n_inner, C a ^ 2 + 100200 * etaMin)) :=
        mul_le_mul_of_nonneg_left inner (by positivity)
    _ = (1 + 2 * u) ^ (min n_part 200) * (1 + 2 * u) ^ 21 *
          (∑ a ∈ Finset.range g.n_inner, C a ^ 2 + 100200 * etaMin) := by ring
    _ ≤ (1 + 1 / 10 ^ 9) * ((1 + 1 / 10 ^ 10) * ((2 : ℝ) ^ s) ^ 2 * N2 + 2 ^ (-729 : ℤ)) :=
        mul_le_mul pw last Z0 (by positivity)
    _ ≤ (1 + 1 / 10 ^ 8) * ((2 : ℝ) ^ s) ^ 2 * N2 + 2 ^ (-720 : ℤ) := by
        have a : (1 + 1 / 10 ^ 9) * (1 + 1 / 10 ^ 10) ≤ (1 : ℝ) + 1 / 10 ^ 8 := by norm_num
        have m := mul_le_mul_of_nonneg_right a (show 0 ≤ ((2 : ℝ) ^ s) ^ 2 * N2 by positivity)
        have b : (1 + 1 / 10 ^ 9) * (2 : ℝ) ^ (-729 : ℤ) ≤ 2 ^ (-720 : ℤ) := by
          have e : (2 : ℝ) ^ (-720 : ℤ) = 2 ^ (9 : ℤ) * 2 ^ (-729 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          rw [e]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        have e : (1 + 1 / 10 ^ 9) * ((1 + 1 / 10 ^ 10) * ((2 : ℝ) ^ s) ^ 2 * N2 + 2 ^ (-729 : ℤ)) =
            (1 + 1 / 10 ^ 9) * (1 + 1 / 10 ^ 10) * (((2 : ℝ) ^ s) ^ 2 * N2) +
              (1 + 1 / 10 ^ 9) * 2 ^ (-729 : ℤ) := by ring
        rw [e]; linarith

end Common.Lengths.PartC
