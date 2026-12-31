import Audit.Common.Lengths.BallSizesSums
import Audit.Common.Lengths.BallSizesTorus
import Audit.arith.kernels.residue_product

/-!
# Part C: the loop of one thread and `warp_sum_ru` from above

`fold_up` and `square_sum_up` (`row_square_sum` of `arith/kernels/residue_product.lean`), `warp_up` (`warp_sum_ru`).
`PartCNorms.lean` puts them together.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common
open arith.kernels.exact_arith arith.kernels.residue_product

namespace Common.Lengths.PartC

variable (M : ArithModel)

lemma big_of {x : ℝ} (h : x ≤ (2 : ℝ) ^ (990 : ℤ)) : x ≤ big :=
  h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

lemma pow_le_two {n : ℕ} (hn : n ≤ 2 ^ 17) : (1 + 2 * u) ^ n ≤ 2 := by
  refine (pow_two_u_le hn).trans ?_
  have : (2 : ℝ) ^ (-34 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  linarith

lemma two_le {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h

lemma two_add {x y : ℝ} {a b : ℤ} (hx : x ≤ (2 : ℝ) ^ a) (hy : y ≤ (2 : ℝ) ^ a) (h : a + 1 ≤ b) :
    x + y ≤ (2 : ℝ) ^ b := by
  refine le_trans (add_le_add hx hy) (le_trans (le_of_eq ?_) (two_le h))
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring

lemma two_mul_le {c x : ℝ} {k a b : ℤ} (hc : c ≤ (2 : ℝ) ^ k) (x0 : 0 ≤ x) (hx : x ≤ (2 : ℝ) ^ a)
    (h : k + a ≤ b) : c * x ≤ (2 : ℝ) ^ b := by
  refine le_trans (mul_le_mul hc hx x0 (by positivity)) (le_trans (le_of_eq ?_) (two_le h))
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

lemma ten105 : 2 * (10 : ℝ) ^ 105 ≤ (2 : ℝ) ^ (400 : ℤ) := by
  have h : (10 : ℝ) ^ 105 ≤ (2 : ℝ) ^ (350 : ℤ) := by
    have e : (10 : ℝ) ^ 105 = (10 ^ 3) ^ 35 := by rw [← pow_mul]
    have f : (2 : ℝ) ^ (350 : ℤ) = (2 ^ 10) ^ 35 := by
      rw [← pow_mul, ← zpow_natCast]; congr 1
    rw [e, f]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 35
  exact two_mul_le (k := 1) (by norm_num) (by positivity) h (by norm_num)

/-! ### The loop of one thread -/

/-- The bound of the square of one position of size `s`. -/
noncomputable def sq1 (s : ℝ) : ℝ := (1 + 5 * u) * s ^ 2 + 2 ^ (-670 : ℤ)

lemma sq1_nonneg (s : ℝ) : 0 ≤ sq1 s := by
  have := u_nonneg
  unfold sq1; positivity

private lemma square_le {s : ℝ} (s0 : 0 ≤ s) (sP : s ≤ 2 ^ (400 : ℤ)) :
    ((1 + 2 * u) * s + etaMin) * ((1 + 2 * u) * s + etaMin) ≤ sq1 s := by
  have u0 := u_nonneg
  have u1 := u_tiny
  have η0 := eta_pos'
  have e : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := by unfold etaMin; norm_num
  have a : (1 + 2 * u) * (1 + 2 * u) ≤ 1 + 5 * u := by
    have : u * u ≤ u * (1 / 10 ^ 15) := mul_le_mul_of_nonneg_left u1 u0
    linarith
  have b : 2 * (1 + 2 * u) * s * etaMin ≤ (2 : ℝ) ^ (-671 : ℤ) := by
    have h1 : 2 * (1 + 2 * u) ≤ 4 := by linarith
    have h2 := mul_le_mul (mul_le_mul h1 sP s0 (by norm_num)) e.le η0.le (by positivity)
    refine h2.trans ?_
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact two_le (by norm_num)
  have c : etaMin * etaMin ≤ (2 : ℝ) ^ (-671 : ℤ) := by
    rw [e, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have d : (2 : ℝ) ^ (-671 : ℤ) + 2 ^ (-671 : ℤ) = 2 ^ (-670 : ℤ) := by
    rw [← two_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have m := mul_le_mul_of_nonneg_right a (sq_nonneg s)
  have x : ((1 + 2 * u) * s + etaMin) * ((1 + 2 * u) * s + etaMin) =
      (1 + 2 * u) * (1 + 2 * u) * s ^ 2 + 2 * (1 + 2 * u) * s * etaMin + etaMin * etaMin := by ring
  unfold sq1
  rw [x]
  linarith

lemma fold_up (size : ℕ → Float64Val) (c : ℕ → ℝ) (l : List ℕ)
    (h : ∀ a ∈ l, ∃ A : ℝ, Up (size a) A ∧ A * A ≤ c a) (start : Float64Val) {Q : ℝ} (hs : Up start Q)
    (bound : (1 + 2 * u) ^ l.length * (Q + (l.map c).sum + l.length * etaMin) ≤ (2 : ℝ) ^ (990 : ℤ)) :
    Up (l.foldl (fun sq a => M.fma_ru (size a) (size a) sq) start)
      ((1 + 2 * u) ^ l.length * (Q + (l.map c).sum + l.length * etaMin)) := by
  have u0 := u_nonneg
  have η0 := eta_pos'
  have one : (1 : ℝ) ≤ 1 + 2 * u := by linarith
  induction l generalizing start Q with
  | nil => simpa using hs
  | cons a l ih =>
    obtain ⟨A, hA, hc⟩ := h a List.mem_cons_self
    have c0 : 0 ≤ (l.map c).sum := by
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      obtain ⟨B, -, hB⟩ := h b (List.mem_cons_of_mem _ hb)
      exact le_trans (mul_self_nonneg B) hB
    have Q0 := hs.nonneg
    have ca : 0 ≤ c a := le_trans (mul_self_nonneg A) hc
    simp only [List.length_cons, List.map_cons, List.sum_cons] at bound ⊢
    set n := l.length with hn
    set S := (l.map c).sum with hS
    have nη : 0 ≤ (n : ℝ) * etaMin := mul_nonneg (Nat.cast_nonneg _) η0.le
    have tot : 0 ≤ Q + (c a + S) + ((n + 1 : ℕ) : ℝ) * etaMin := by
      have : 0 ≤ ((n + 1 : ℕ) : ℝ) * etaMin := mul_nonneg (Nat.cast_nonneg _) η0.le
      linarith
    have small : Q + (c a + S) + ((n + 1 : ℕ) : ℝ) * etaMin ≤ (2 : ℝ) ^ (990 : ℤ) :=
      le_trans (le_mul_of_one_le_left tot (one_le_pow₀ one)) bound
    have s1 := (fma_ru_up M hA hA hs (big_of (by
      have : 0 ≤ ((n + 1 : ℕ) : ℝ) * etaMin := mul_nonneg (Nat.cast_nonneg _) η0.le
      linarith))).1
    have next : (1 + 2 * u) * (A * A + Q) + etaMin + S + n * etaMin ≤
        (1 + 2 * u) * (Q + (c a + S) + ((n + 1 : ℕ) : ℝ) * etaMin) := by
      have e : (1 + 2 * u) * (Q + (c a + S) + ((n + 1 : ℕ) : ℝ) * etaMin) =
          (1 + 2 * u) * (c a + Q) + (1 + 2 * u) * (S + n * etaMin) + (1 + 2 * u) * etaMin := by
        push_cast; ring
      have h1 : (1 + 2 * u) * (A * A + Q) ≤ (1 + 2 * u) * (c a + Q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : S + n * etaMin ≤ (1 + 2 * u) * (S + n * etaMin) := le_mul_of_one_le_left (by linarith) one
      have h3 : etaMin ≤ (1 + 2 * u) * etaMin := le_mul_of_one_le_left η0.le one
      rw [e]; linarith
    have step : (1 + 2 * u) ^ n * ((1 + 2 * u) * (A * A + Q) + etaMin + S + n * etaMin) ≤
        (1 + 2 * u) ^ (n + 1) * (Q + (c a + S) + ((n + 1 : ℕ) : ℝ) * etaMin) := by
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left next (by positivity)
    exact (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ s1 (step.trans bound)).mono step

/-- `row_square_sum` of one thread from above. -/
lemma square_sum_up (D : Rows) (noexp : D.inner_exp = none) (i first step : ℕ) (size : ℕ → ℝ)
    (words : ∀ a < D.n_vals, D.finite i a ∧ |D.h i a| + |D.l i a| ≤ size a ∧ size a ≤ 2 ^ (400 : ℤ))
    (len : D.n_vals ≤ 2 ^ 17) :
    Up (D.square_sum M i first step) ((1 + 2 * u) ^ D.n_vals *
      (((row_positions D.n_vals first step).map fun a => sq1 (size a)).sum + D.n_vals * etaMin)) ∧
    (1 + 2 * u) ^ D.n_vals * (((row_positions D.n_vals first step).map fun a => sq1 (size a)).sum +
      D.n_vals * etaMin) ≤ 2 ^ (830 : ℤ) := by
  have u0 := u_nonneg
  have u1 := u_tiny
  have η0 := eta_pos'
  have η1 := eta_le_one
  set l := row_positions D.n_vals first step with hl
  have lmem : ∀ a ∈ l, a < D.n_vals := by
    intro a ha
    rw [hl, row_positions, List.mem_filter, List.mem_range] at ha
    exact ha.1
  have llen : l.length ≤ D.n_vals := by
    rw [hl, row_positions]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  have each : ∀ a ∈ l, sq1 (size a) ≤ 2 ^ (802 : ℤ) := by
    intro a ha
    obtain ⟨-, w, sP⟩ := words a (lmem a ha)
    have s0 : 0 ≤ size a := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) w
    have h1 : (1 + 5 * u) * size a ^ 2 ≤ 2 * (2 ^ (400 : ℤ)) ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ s0 sP 2) (sq_nonneg _) (by norm_num)
    have e : 2 * ((2 : ℝ) ^ (400 : ℤ)) ^ 2 = 2 ^ (801 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h2 : (2 : ℝ) ^ (-670 : ℤ) ≤ 2 ^ (801 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact two_add (h1.trans_eq e) h2 (by norm_num)
  have sum : (l.map fun a => sq1 (size a)).sum ≤ 2 ^ (17 : ℤ) * 2 ^ (802 : ℤ) := by
    refine (List.sum_le_card_nsmul _ (2 ^ (802 : ℤ)) fun x hx => ?_).trans ?_
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact each a ha
    · rw [nsmul_eq_mul, List.length_map]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast llen.trans len
  have sum0 : 0 ≤ (l.map fun a => sq1 (size a)).sum := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact sq1_nonneg _
  have nη : (D.n_vals : ℝ) * etaMin ≤ 2 ^ (17 : ℤ) := by
    have : (D.n_vals : ℝ) ≤ 2 ^ (17 : ℤ) := by exact_mod_cast len
    exact (mul_le_mul this η1 η0.le (by positivity)).trans_eq (mul_one _)
  have inner0 : 0 ≤ (l.map fun a => sq1 (size a)).sum + D.n_vals * etaMin :=
    add_nonneg sum0 (mul_nonneg (Nat.cast_nonneg _) η0.le)
  have total : (1 + 2 * u) ^ D.n_vals * ((l.map fun a => sq1 (size a)).sum + D.n_vals * etaMin) ≤
      2 ^ (830 : ℤ) := by
    have p2 : (1 + 2 * u) ^ D.n_vals ≤ (2 : ℝ) ^ (1 : ℤ) := by rw [zpow_one]; exact pow_le_two len
    refine two_mul_le p2 inner0 (two_add (a := 819) (sum.trans ?_) (nη.trans (two_le (by norm_num)))
      (le_refl _)) (by norm_num)
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; exact two_le (by norm_num)
  refine ⟨?_, total⟩
  have mono : (1 + 2 * u) ^ l.length * (0 + (l.map fun a => sq1 (size a)).sum + l.length * etaMin) ≤
      (1 + 2 * u) ^ D.n_vals * ((l.map fun a => sq1 (size a)).sum + D.n_vals * etaMin) := by
    rw [zero_add]
    have n : (l.length : ℝ) ≤ D.n_vals := by exact_mod_cast llen
    exact mul_le_mul (pow_le_pow_right₀ (by linarith) llen)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right n η0.le))
      (add_nonneg sum0 (mul_nonneg (Nat.cast_nonneg _) η0.le)) (by positivity)
  have rs : ∀ a ∈ l, ∃ A : ℝ, Up (row_size M (D.high i) (D.low i) D.shift D.inner_exp D.inner_sign a) A ∧
      A * A ≤ sq1 (size a) := by
    intro a ha
    obtain ⟨⟨fh, fl⟩, w, sP⟩ := words a (lmem a ha)
    have s0 : 0 ≤ size a := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) w
    refine ⟨(1 + 2 * u) * size a + etaMin, ?_, square_le s0 sP⟩
    have le : size a ≤ (1 + 2 * u) * size a + etaMin := by
      have := mul_nonneg (mul_nonneg zero_le_two u0) s0
      linarith
    rw [noexp]
    unfold row_size
    change |(D.high i a).val| + |low_val (D.low i) a| ≤ size a at w
    cases hlo : D.low i with
    | none =>
      rw [hlo] at w
      change |(D.high i a).val| + |(0 : ℝ)| ≤ size a at w
      rw [abs_zero, add_zero] at w
      exact (up_abs (le_self fh)).mono (w.trans le)
    | some lo =>
      rw [hlo] at w
      change |(D.high i a).val| + |(lo a).val| ≤ size a at w
      have h := (add_ru_up M (up_abs (le_self fh)) (up_abs (le_self (fl lo hlo)))
        (w.trans (sP.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))).1
      exact h.mono (add_le_add (mul_le_mul_of_nonneg_left w (by linarith)) le_rfl)
  have f := fold_up M (fun a => row_size M (D.high i) (D.low i) D.shift D.inner_exp D.inner_sign a)
    (fun a => sq1 (size a)) l rs float64Zero up_zero
    (mono.trans (total.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  unfold Rows.square_sum
  rw [row_square_sum_def]
  exact f.mono mono

/-! ### `warp_sum_ru` -/

private lemma round_up {s : Fin 32 → Float64Val} {x : Fin 32 → ℝ} (x0 : ∀ i, 0 ≤ x i)
    (xP : ∀ i, x i ≤ 2 ^ (900 : ℤ)) {d D : ℕ} (stride : Fin 32) {m c : ℕ} (m5 : m ≤ 4) (c31 : c ≤ 15)
    (split : ∀ k i : Fin 32, (i.val % d = k.val % d ↔ i.val % D = k.val % D ∨ i.val % D = (k ^^^ stride).val % D) ∧
      ¬ (i.val % D = k.val % D ∧ i.val % D = (k ^^^ stride).val % D))
    (h : ∀ k : Fin 32, Up (s k) ((1 + 2 * u) ^ m * (∑ i : Fin 32 with i.val % D = k.val % D, x i + c * etaMin)))
    (k : Fin 32) : Up (M.add_ru (s k) (Assume.cuda.shfl_xor s stride k))
      ((1 + 2 * u) ^ (m + 1) * (∑ i : Fin 32 with i.val % d = k.val % d, x i + (2 * c + 1 : ℕ) * etaMin)) := by
  have u0 := u_nonneg
  have η0 := eta_pos'
  have η1 := eta_le_one
  have one : (1 : ℝ) ≤ 1 + 2 * u := by linarith
  have total : ∀ j : Fin 32, (1 + 2 * u) ^ m * (∑ i : Fin 32 with i.val % D = j.val % D, x i + c * etaMin) ≤
      2 ^ (907 : ℤ) := by
    intro j
    have a : ∑ i : Fin 32 with i.val % D = j.val % D, x i ≤ 32 * 2 ^ (900 : ℤ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => x0 i).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 ^ (900 : ℤ)) fun i _ => xP i).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have b : (c : ℝ) * etaMin ≤ 32 := by
      have : (c : ℝ) ≤ 32 := by exact_mod_cast c31.trans (by norm_num)
      exact (mul_le_mul this η1 η0.le (by norm_num)).trans_eq (mul_one _)
    have sum0 : 0 ≤ ∑ i : Fin 32 with i.val % D = j.val % D, x i := Finset.sum_nonneg fun i _ => x0 i
    have p2 : (1 + 2 * u) ^ m ≤ (2 : ℝ) ^ (1 : ℤ) := by rw [zpow_one]; exact pow_le_two (m5.trans (by norm_num))
    refine two_mul_le p2 (add_nonneg sum0 (mul_nonneg (Nat.cast_nonneg _) η0.le))
      (two_add (a := 905) (a.trans (two_mul_le (k := 5) (by norm_num) (by positivity) le_rfl (by norm_num)))
        (b.trans (le_trans (by norm_num : (32 : ℝ) ≤ 2 ^ (5 : ℤ)) (two_le (by norm_num)))) (le_refl _))
      (by norm_num)
  have su : ∑ i : Fin 32 with i.val % d = k.val % d, x i =
      (∑ i : Fin 32 with i.val % D = k.val % D, x i) +
        ∑ i : Fin 32 with i.val % D = (k ^^^ stride).val % D, x i := by
    rw [← Finset.sum_union (Finset.disjoint_filter.2 fun i _ h1 h2 => (split k i).2 ⟨h1, h2⟩),
      ← Finset.filter_or]
    exact Finset.sum_congr (Finset.filter_congr fun i _ => (split k i).1) fun _ _ => rfl
  have pair : Assume.cuda.shfl_xor s stride k = s (k ^^^ stride) := rfl
  rw [pair]
  have hb : (2 : ℝ) ^ (907 : ℤ) + 2 ^ (907 : ℤ) ≤ big := big_of (two_add le_rfl le_rfl (by norm_num))
  have a := (add_ru_up M (h k) (h (k ^^^ stride)) ((add_le_add (total k) (total _)).trans hb)).1
  refine a.mono ?_
  set p := (1 + 2 * u) ^ m with hp
  have p1 : 1 ≤ p := one_le_pow₀ one
  have e : (1 + 2 * u) ^ (m + 1) = (1 + 2 * u) * p := by rw [pow_succ, mul_comm]
  rw [e, su]
  set A := ∑ i : Fin 32 with i.val % D = k.val % D, x i
  set B := ∑ i : Fin 32 with i.val % D = (k ^^^ stride).val % D, x i
  have h1 : etaMin ≤ (1 + 2 * u) * p * etaMin :=
    le_mul_of_one_le_left η0.le (one_le_mul_of_one_le_of_one_le one p1)
  have e2 : (1 + 2 * u) * p * (A + B + (2 * c + 1 : ℕ) * etaMin) =
      (1 + 2 * u) * (p * (A + c * etaMin) + p * (B + c * etaMin)) + (1 + 2 * u) * p * etaMin := by
    push_cast; ring
  rw [e2]; linarith

/-- `warp_sum_ru` from above. -/
lemma warp_up {s : Fin 32 → Float64Val} {x : Fin 32 → ℝ} (h : ∀ k, Up (s k) (x k)) (xP : ∀ i, x i ≤ 2 ^ (900 : ℤ)) :
    Up (warp_sum_ru M s 0) ((1 + 2 * u) ^ 5 * (∑ i, x i + 31 * etaMin)) := by
  have x0 : ∀ i, 0 ≤ x i := fun i => (h i).nonneg
  have r0 : ∀ k : Fin 32, Up (s k) ((1 + 2 * u) ^ 0 * (∑ i : Fin 32 with i.val % 32 = k.val % 32, x i +
      (0 : ℕ) * etaMin)) := by
    intro k
    have e : (Finset.univ.filter fun i : Fin 32 => i.val % 32 = k.val % 32) = {k} := by
      ext i
      have := i.isLt; have := k.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [e]; simpa using h k
  have r1 := round_up M x0 xP (d := 16) (D := 32) 16 (m := 0) (c := 0) (by norm_num) (by norm_num)
    (by decide +kernel) r0
  have r2 := round_up M x0 xP (d := 8) (D := 16) 8 (m := 1) (c := 1) (by norm_num) (by norm_num)
    (by decide +kernel) r1
  have r3 := round_up M x0 xP (d := 4) (D := 8) 4 (m := 2) (c := 3) (by norm_num) (by norm_num)
    (by decide +kernel) r2
  have r4 := round_up M x0 xP (d := 2) (D := 4) 2 (m := 3) (c := 7) (by norm_num) (by norm_num)
    (by decide +kernel) r3
  have r5 := round_up M x0 xP (d := 1) (D := 2) 1 (m := 4) (c := 15) (by norm_num) (by norm_num)
    (by decide +kernel) r4
  rw [warp_sum_ru_def]
  refine (r5 0).mono (le_of_eq ?_)
  have e : (Finset.univ.filter fun i : Fin 32 => i.val % 1 = (0 : Fin 32).val % 1) = Finset.univ := by
    refine Finset.filter_true_of_mem fun i _ => ?_
    simp [Nat.mod_one]
  rw [e]
  norm_num

end Common.Lengths.PartC
