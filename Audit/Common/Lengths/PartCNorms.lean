import Audit.Common.Lengths.PartCWarp

/-!
# Part C: the norm kernels from above

The contracts of `row_norms_by_warp` and `row_norms_by_block` (`arith/kernels/residue_product.lean`) bound the norm of a
row from below. Here the other side (`warp_up`, `block_up`, `row_up`): the computed norm is at most `1 + 10^-6` times
the exact norm of the stored words, plus `2^-300`, if the words are at most `2^400`, there is no exponent per position
and the row has at most `2^17` positions.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common
open arith.kernels.exact_arith arith.kernels.residue_product

namespace Common.Lengths.PartC

variable (M : ArithModel)

/-! ### The norm of a row -/

/-- The root and the store: from a sum of squares to the norm. -/
private lemma norm_of_sum {sq : Float64Val} {n : ℕ} {size : ℕ → ℝ} {Q : ℝ} (hn : n ≤ 2 ^ 17) (bits : ℤ)
    (h : Up sq Q) (hQ : Q ≤ (1 + 2 * u) ^ (n + 20) *
      (∑ a ∈ Finset.range n, sq1 (size a) + (300 * n + 400) * etaMin)) (QP : Q ≤ 2 ^ (990 : ℤ)) :
    Up (store_row_norm M sq bits).norm
      (1000001 / 1000000 * Real.sqrt (∑ a ∈ Finset.range n, size a ^ 2) + 2 ^ (-300 : ℤ)) := by
  have u0 := u_nonneg
  have u1 := u_tiny
  have η0 := eta_pos'
  have q0 := h.nonneg
  have nP : (n : ℝ) ≤ 2 ^ (17 : ℤ) := by exact_mod_cast hn
  set N2 := ∑ a ∈ Finset.range n, size a ^ 2 with hN2
  have N20 : 0 ≤ N2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have inner : ∑ a ∈ Finset.range n, sq1 (size a) + (300 * n + 400) * etaMin ≤ (1 + 5 * u) * N2 + 2 ^ (-640 : ℤ) := by
    have e : ∑ a ∈ Finset.range n, sq1 (size a) = (1 + 5 * u) * N2 + n * 2 ^ (-670 : ℤ) := by
      unfold sq1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have a : (n : ℝ) * 2 ^ (-670 : ℤ) ≤ 2 ^ (-650 : ℤ) := by
      refine (mul_le_mul_of_nonneg_right nP (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have b : (300 * (n : ℝ) + 400) * etaMin ≤ 2 ^ (-650 : ℤ) := by
      have e2 : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := by unfold etaMin; norm_num
      have c : 300 * (n : ℝ) + 400 ≤ 2 ^ (27 : ℤ) := by
        have : 300 * (2 : ℝ) ^ (17 : ℤ) + 400 ≤ 2 ^ (27 : ℤ) := by norm_num
        linarith
      rw [e2]
      refine (mul_le_mul_of_nonneg_right c (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have d : (2 : ℝ) ^ (-650 : ℤ) + 2 ^ (-650 : ℤ) ≤ 2 ^ (-640 : ℤ) := by
      rw [← two_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [e]; linarith
  have pw : (1 + 2 * u) ^ (n + 20) ≤ 1 + 1 / 10 ^ 9 := by
    have : (1 + 2 * u) ^ (n + 20) ≤ 1 + 2 ^ (-32 : ℤ) := by
      have a := pow_two_u_le hn
      have b := pow_two_u_le (n := 20) (by norm_num)
      rw [pow_add]
      have c : (0 : ℝ) ≤ (1 + 2 * u) ^ 20 := by positivity
      refine (mul_le_mul a b c (by positivity)).trans ?_
      norm_num
    refine this.trans ?_
    norm_num
  have Qle : Q ≤ (1 + 1 / 10 ^ 7) * N2 + 2 ^ (-638 : ℤ) := by
    have inner0 : 0 ≤ ∑ a ∈ Finset.range n, sq1 (size a) + (300 * n + 400) * etaMin :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq1_nonneg _)
        (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)) η0.le)
    refine hQ.trans ((mul_le_mul pw inner inner0 (by positivity)).trans ?_)
    have a : (1 + 1 / 10 ^ 9) * (1 + 5 * u) ≤ 1 + 1 / 10 ^ 7 := by
      have : (1 + 1 / 10 ^ 9) * (1 + 5 * u) ≤ (1 + 1 / 10 ^ 9) * (1 + 5 * (1 / 10 ^ 15)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact this.trans (by norm_num)
    have b : (1 + 1 / 10 ^ 9) * (2 : ℝ) ^ (-640 : ℤ) ≤ 2 ^ (-638 : ℤ) := by
      have : (2 : ℝ) ^ (-638 : ℤ) = 4 * 2 ^ (-640 : ℤ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rw [this]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have c := mul_le_mul_of_nonneg_right a N20
    have e : (1 + 1 / 10 ^ 9) * ((1 + 5 * u) * N2 + 2 ^ (-640 : ℤ)) =
        (1 + 1 / 10 ^ 9) * (1 + 5 * u) * N2 + (1 + 1 / 10 ^ 9) * 2 ^ (-640 : ℤ) := by ring
    rw [e]; linarith
  have root : Real.sqrt sq.val ≤ (1 + 1 / 10 ^ 7) * Real.sqrt N2 + 2 ^ (-319 : ℤ) := by
    have r0 := Real.sqrt_nonneg N2
    have t0 : (0 : ℝ) ≤ 2 ^ (-319 : ℤ) := by positivity
    have y0 : 0 ≤ (1 + 1 / 10 ^ 7) * Real.sqrt N2 + 2 ^ (-319 : ℤ) := by positivity
    rw [Real.sqrt_le_left y0]
    refine (h.2.2.trans Qle).trans ?_
    have sq2 : Real.sqrt N2 ^ 2 = N2 := Real.sq_sqrt N20
    have a : (1 + 1 / 10 ^ 7) * N2 ≤ ((1 + 1 / 10 ^ 7) * Real.sqrt N2) ^ 2 := by
      rw [mul_pow, sq2]
      exact mul_le_mul_of_nonneg_right (by norm_num) N20
    have b : (2 : ℝ) ^ (-638 : ℤ) = ((2 : ℝ) ^ (-319 : ℤ)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    have c : 0 ≤ 2 * ((1 + 1 / 10 ^ 7) * Real.sqrt N2) * 2 ^ (-319 : ℤ) := by positivity
    rw [add_sq, b]; linarith
  have rootbig : Real.sqrt sq.val ≤ big := by
    refine big_of ?_
    have r0 : (0 : ℝ) ≤ 2 ^ (990 : ℤ) := by positivity
    rw [Real.sqrt_le_left r0]
    refine (h.2.2.trans QP).trans (le_self_pow₀ ?_ (by norm_num))
    exact one_le_zpow₀ (by norm_num) (by norm_num)
  have nrm : (store_row_norm M sq bits).norm = dsqrt_ru M sq := by rw [store_row_norm_def]
  rw [nrm]
  obtain ⟨v, hv, e⟩ := exists_finite_of_isFin h.1
  have v0 : 0 ≤ v := by have := h.2.1; rwa [e] at this
  have d : dsqrt_ru M sq = roundRUVal M.ru M.ru_mem (Real.sqrt v) := by rw [e]; exact if_pos v0
  have sv : sq.val = v := by rw [e]; rfl
  rw [sv] at root rootbig
  rw [d]
  refine (ru_fin M (Real.sqrt_nonneg v) rootbig).1.mono ?_
  have r0 := Real.sqrt_nonneg N2
  have a := mul_le_mul_of_nonneg_left root (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
  have b : (1 + 2 * u) * (1 + 1 / 10 ^ 7) ≤ 1000001 / 1000000 := by
    have : (1 + 2 * u) * (1 + 1 / 10 ^ 7) ≤ (1 + 2 * (1 / 10 ^ 15)) * (1 + 1 / 10 ^ 7) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact this.trans (by norm_num)
  have c := mul_le_mul_of_nonneg_right b r0
  have t : (1 + 2 * u) * (2 : ℝ) ^ (-319 : ℤ) + etaMin ≤ 2 ^ (-300 : ℤ) := by
    have e2 : etaMin ≤ (2 : ℝ) ^ (-319 : ℤ) := by
      have : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := by unfold etaMin; norm_num
      rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h1 : (1 + 2 * u) * (2 : ℝ) ^ (-319 : ℤ) ≤ 2 * 2 ^ (-319 : ℤ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 3 * (2 : ℝ) ^ (-319 : ℤ) ≤ 2 ^ (-300 : ℤ) := by
      have : (2 : ℝ) ^ (-300 : ℤ) = 2 ^ (19 : ℤ) * 2 ^ (-319 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rw [this]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have e3 : (1 + 2 * u) * ((1 + 1 / 10 ^ 7) * Real.sqrt N2 + 2 ^ (-319 : ℤ)) =
      (1 + 2 * u) * (1 + 1 / 10 ^ 7) * Real.sqrt N2 + (1 + 2 * u) * 2 ^ (-319 : ℤ) := by ring
  rw [e3] at a
  linarith

private lemma list_sum_nonneg {l : List ℕ} {f : ℕ → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ (l.map f).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact h a

/-- What a norm kernel writes for one row, from above. -/
def NormUp (D : Rows) (size : ℕ → ℝ) (nrm : Float64Val) : Prop :=
  Up nrm (1000001 / 1000000 * Real.sqrt (∑ a ∈ Finset.range D.n_vals, size a ^ 2) + 2 ^ (-300 : ℤ))

/-- The hypotheses on the words of row `i`. -/
def Words (D : Rows) (i : ℕ) (size : ℕ → ℝ) : Prop :=
  ∀ a < D.n_vals, D.finite i a ∧ |D.h i a| + |D.l i a| ≤ size a ∧ size a ≤ 2 ^ (400 : ℤ)

private lemma by_warp_row (D : Rows) (noexp : D.inner_exp = none) (i : ℕ) (size : ℕ → ℝ) (words : Words D i size)
    (len : D.n_vals ≤ 2 ^ 17) (bits : ℤ) :
    NormUp D size (store_row_norm M (warp_sum_ru M (fun lane => D.square_sum M i lane.val 32) 0) bits).norm := by
  have u0 := u_nonneg
  have η0 := eta_pos'
  set p := (1 + 2 * u) ^ D.n_vals with hp
  have p0 : 0 ≤ p := by positivity
  set X : Fin 32 → ℝ := fun lane => p *
    (((row_positions D.n_vals lane.val 32).map fun a => sq1 (size a)).sum + D.n_vals * etaMin) with hX
  have t := fun lane : Fin 32 => square_sum_up M D noexp i lane.val 32 size words len
  have w := warp_up M (s := fun lane => D.square_sum M i lane.val 32) (x := X) (fun k => (t k).1)
    (fun k => (t k).2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have sum : ∑ lane, X lane = p * (∑ a ∈ Finset.range D.n_vals, sq1 (size a) + 32 * (D.n_vals * etaMin)) := by
    rw [hX, ← Finset.mul_sum, Finset.sum_add_distrib, sum_row_positions D.n_vals 32 (by norm_num),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have S0 : 0 ≤ ∑ a ∈ Finset.range D.n_vals, sq1 (size a) := Finset.sum_nonneg fun _ _ => sq1_nonneg _
  have tot : ∑ lane, X lane ≤ 2 ^ (906 : ℤ) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ (900 : ℤ)) fun k _ =>
      (t k).2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact two_mul_le (k := 5) (by norm_num) (by positivity) le_rfl (by norm_num)
  have tot0 : 0 ≤ ∑ lane, X lane := Finset.sum_nonneg fun k _ => (t k).1.nonneg
  have η1 := eta_le_one
  have Q990 : (1 + 2 * u) ^ 5 * (∑ lane, X lane + 31 * etaMin) ≤ 2 ^ (990 : ℤ) := by
    have a : (31 : ℝ) * etaMin ≤ 31 := by linarith
    have p2 : (1 + 2 * u) ^ 5 ≤ (2 : ℝ) ^ (1 : ℤ) := by rw [zpow_one]; exact pow_le_two (by norm_num)
    exact two_mul_le p2 (add_nonneg tot0 (mul_nonneg (by norm_num) η0.le))
      (two_add tot (a.trans (le_trans (by norm_num : (31 : ℝ) ≤ 2 ^ (5 : ℤ)) (two_le (by norm_num)))) (le_refl _))
      (by norm_num)
  -- the count of the absolute terms
  have len' : (D.n_vals : ℝ) ≤ 2 ^ (17 : ℤ) := by exact_mod_cast len
  refine norm_of_sum M (n := D.n_vals) (size := size) len bits w ?_ Q990
  rw [sum, pow_add]
  have pw : (1 + 2 * u) ^ 5 ≤ (1 + 2 * u) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  set S := ∑ a ∈ Finset.range D.n_vals, sq1 (size a) with hS
  have nη : 0 ≤ (D.n_vals : ℝ) * etaMin := mul_nonneg (Nat.cast_nonneg _) η0.le
  have p1 : 1 ≤ p := one_le_pow₀ (by linarith)
  have a : p * (S + 32 * (D.n_vals * etaMin)) + 31 * etaMin ≤ p * (S + (300 * D.n_vals + 400) * etaMin) := by
    have h1 : 31 * etaMin ≤ p * (31 * etaMin) := le_mul_of_one_le_left (by linarith) p1
    have h2 : S + 32 * (D.n_vals * etaMin) + 31 * etaMin ≤ S + (300 * D.n_vals + 400) * etaMin := by
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 p0
    linarith
  have S1 : 0 ≤ S + (300 * D.n_vals + 400) * etaMin := by linarith
  calc (1 + 2 * u) ^ 5 * (p * (S + 32 * (D.n_vals * etaMin)) + 31 * etaMin)
      ≤ (1 + 2 * u) ^ 20 * (p * (S + (300 * D.n_vals + 400) * etaMin)) :=
        mul_le_mul pw a (add_nonneg (mul_nonneg p0 (by linarith)) (by linarith)) (by positivity)
    _ = p * (1 + 2 * u) ^ 20 * (S + (300 * D.n_vals + 400) * etaMin) := by ring

/-- The steps of `block_sum_ru` (as in `exact_arith.lean`, where they are not exported). -/
private lemma block_steps {B P : ℕ} (full : 32 ∣ B) (places : B / 32 ≤ P)
    {x s : Fin B → Float64Val} {per_warp after : Fin P → Float64Val}
    (out : (s, after) ∈ block_sum_ru M full x per_warp) :
    ∃ z : Fin B → Float64Val, s = Assume.cuda.by_warp full (warp_sum_ru M) z ∧
      (∀ (j : Fin P) (h : j.val < B / 32),
        after j = Assume.cuda.by_warp full (warp_sum_ru M) x ⟨32 * j.val, by omega⟩) ∧
      (∀ (τ : Fin B) (h : τ.val % 32 < B / 32), z τ = after ⟨τ.val % 32, by omega⟩) ∧
      ∀ τ : Fin B, B / 32 ≤ τ.val % 32 → z τ = float64Zero := by
  have hW : (B + 31) / 32 = B / 32 := by omega
  rw [block_sum_ru_def] at out
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure, Prod.mk.injEq, hW] at out
  obtain ⟨new, hw, z, hz, rfl, rfl⟩ := out
  have hw := hw (by
    intro τ j v h
    beta_reduce at h
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have := τ.isLt; omega)
  beta_reduce at hw
  refine ⟨z, rfl, fun j hj => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · rcases hw j with ⟨τ, h⟩ | ⟨h, -⟩
    · split_ifs at h with h0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      congr 1; apply Fin.ext; simp only; omega
    · refine absurd ?_ (h ⟨32 * j.val, by omega⟩
        (Assume.cuda.by_warp full (warp_sum_ru M) x ⟨32 * j.val, by omega⟩))
      rw [if_pos (show 32 * j.val % 32 = 0 by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]; omega
  · have := hz τ
    rw [if_pos hτ] at this
    exact this _
  · have := hz τ
    rw [if_neg (by omega)] at this
    exact this

private lemma sum_blocks (F : ℕ → ℝ) (a b : ℕ) :
    ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, F (i * b + j) = ∑ t ∈ Finset.range (a * b), F t := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih, Nat.add_mul, one_mul, Finset.sum_range_add]

private lemma by_block_row (D : Rows) (noexp : D.inner_exp = none) (i : ℕ) (size : ℕ → ℝ) (words : Words D i size)
    (len : D.n_vals ≤ 2 ^ 17) (bits : ℤ) (per_warp : Fin 32 → Float64Val)
    (r : (Fin 256 → Float64Val) × (Fin 32 → Float64Val))
    (hr : r ∈ block_sum_ru M (B := 256) (P := 32) (by norm_num) (fun t => D.square_sum M i t.val 256) per_warp) :
    NormUp D size (store_row_norm M (r.1 0) bits).norm := by
  have u0 := u_nonneg
  have η0 := eta_pos'
  have η1 := eta_le_one
  set p := (1 + 2 * u) ^ D.n_vals with hp
  have p0 : 0 ≤ p := by positivity
  set X : ℕ → ℝ := fun t => p *
    (((row_positions D.n_vals t 256).map fun a => sq1 (size a)).sum + D.n_vals * etaMin) with hX
  have t := fun τ : Fin 256 => square_sum_up M D noexp i τ.val 256 size words len
  obtain ⟨z, e, after, z1, z0⟩ := block_steps M (B := 256) (P := 32) (by norm_num) (by norm_num) hr
  have nη : 0 ≤ (D.n_vals : ℝ) * etaMin := mul_nonneg (Nat.cast_nonneg _) η0.le
  have X0 : ∀ t, 0 ≤ X t := fun t => mul_nonneg p0 (add_nonneg (list_sum_nonneg fun _ => sq1_nonneg _) nη)
  have X830 : ∀ t < 256, X t ≤ 2 ^ (830 : ℤ) := fun τ h => (t ⟨τ, h⟩).2
  -- the sum of one warp
  set W : ℕ → ℝ := fun j => (1 + 2 * u) ^ 5 * (∑ k ∈ Finset.range 32, X (j * 32 + k) + 31 * etaMin) with hW
  have W0 : ∀ j, 0 ≤ W j := fun j =>
    mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun _ _ => X0 _) (by linarith))
  have inner : ∀ j < 8, ∑ k ∈ Finset.range 32, X (j * 32 + k) ≤ 2 ^ (835 : ℤ) := by
    intro j hj
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ (830 : ℤ)) fun k hk => X830 _ ?_).trans ?_
    · have := Finset.mem_range.1 hk; omega
    · rw [Finset.card_range, nsmul_eq_mul]
      exact two_mul_le (k := 5) (by norm_num) (by positivity) le_rfl (by norm_num)
  have Wsmall : ∀ j < 8, W j ≤ 2 ^ (840 : ℤ) := by
    intro j hj
    have a : (31 : ℝ) * etaMin ≤ 31 := by linarith
    have p2 : (1 + 2 * u) ^ 5 ≤ (2 : ℝ) ^ (1 : ℤ) := by rw [zpow_one]; exact pow_le_two (by norm_num)
    exact two_mul_le p2 (add_nonneg (Finset.sum_nonneg fun _ _ => X0 _) (by linarith))
      (two_add (inner j hj) (a.trans (le_trans (by norm_num : (31 : ℝ) ≤ 2 ^ (5 : ℤ)) (two_le (by norm_num))))
        (le_refl _)) (by norm_num)
  have le900 : ∀ y : ℝ, y ≤ 2 ^ (840 : ℤ) → y ≤ 2 ^ (900 : ℤ) := fun y h =>
    h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  -- the first round
  set Z : Fin 32 → ℝ := fun k => if k.val < 8 then W k.val else 0 with hZ
  have zZ : ∀ k : Fin 32, Up (z ⟨k.val, by omega⟩) (Z k) := by
    intro k
    have hk := k.isLt
    have mod : k.val % 32 = k.val := Nat.mod_eq_of_lt hk
    by_cases h : k.val < 8
    · have e1 := z1 ⟨k.val, by omega⟩ (show k.val % 32 < 256 / 32 by omega)
      have e2 := after ⟨k.val, hk⟩ (show k.val < 256 / 32 by omega)
      have e3 : (⟨k.val % 32, by omega⟩ : Fin 32) = ⟨k.val, hk⟩ := Fin.ext mod
      rw [e3, e2] at e1
      have w := warp_up M (s := fun l : Fin 32 => D.square_sum M i (k.val * 32 + l.val) 256)
        (x := fun l : Fin 32 => X (k.val * 32 + l.val))
        (fun l => (t ⟨k.val * 32 + l.val, by have := l.isLt; omega⟩).1)
        (fun l => le900 _ ((X830 _ (by have := l.isLt; omega)).trans
          (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
      rw [Fin.sum_univ_eq_sum_range (fun l => X (k.val * 32 + l))] at w
      have e4 : Z k = W k.val := if_pos h
      rw [e1, e4]
      unfold Assume.cuda.by_warp
      have e5 : (fun l : Fin 32 => D.square_sum M i (32 * k.val / 32 * 32 + l.val) 256) =
          fun l : Fin 32 => D.square_sum M i (k.val * 32 + l.val) 256 := by
        funext l
        rw [show 32 * k.val / 32 * 32 + l.val = k.val * 32 + l.val by omega]
      have e6 : (⟨32 * k.val % 32, by omega⟩ : Fin 32) = 0 := Fin.ext (by simp)
      dsimp only
      rw [e5, e6]
      exact w
    · have e1 := z0 ⟨k.val, by omega⟩ (show 256 / 32 ≤ k.val % 32 by omega)
      have e4 : Z k = 0 := if_neg h
      rw [e1, e4]
      exact up_zero
  have Z900 : ∀ k, Z k ≤ 2 ^ (840 : ℤ) := by
    intro k
    simp only [hZ]
    split
    · exact Wsmall _ ‹_›
    · positivity
  have w := warp_up M zZ (fun k => le900 _ (Z900 k))
  have sumZ : ∑ k, Z k = ∑ j ∈ Finset.range 8, W j := by
    rw [hZ, Fin.sum_univ_eq_sum_range (fun k => if k < 8 then W k else 0), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have res : r.1 0 = warp_sum_ru M (fun k : Fin 32 => z ⟨k.val, by omega⟩) 0 := by
    rw [e]
    unfold Assume.cuda.by_warp
    have e5 : (fun l : Fin 32 => z ⟨(0 : Fin 256).val / 32 * 32 + l.val, by have := l.isLt; simp; omega⟩) =
        fun l : Fin 32 => z ⟨l.val, by omega⟩ := by
      funext l
      exact congrArg z (Fin.ext (by simp))
    exact congrArg (fun f => warp_sum_ru M f 0) e5
  rw [res]
  have allW : ∑ j ∈ Finset.range 8, W j =
      (1 + 2 * u) ^ 5 * (∑ τ ∈ Finset.range 256, X τ + 248 * etaMin) := by
    rw [hW, ← Finset.mul_sum, Finset.sum_add_distrib, sum_blocks X 8 32, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have S : ∑ τ ∈ Finset.range 256, X τ =
      p * (∑ a ∈ Finset.range D.n_vals, sq1 (size a) + 256 * (D.n_vals * etaMin)) := by
    rw [hX, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Fin.sum_univ_eq_sum_range (fun τ => ((row_positions D.n_vals τ 256).map fun a => sq1 (size a)).sum),
      sum_row_positions D.n_vals 256 (by norm_num), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  set S0 := ∑ a ∈ Finset.range D.n_vals, sq1 (size a) with hS0
  have S00 : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => sq1_nonneg _
  have len' : (D.n_vals : ℝ) ≤ 2 ^ (17 : ℤ) := by exact_mod_cast len
  have Q990 : (1 + 2 * u) ^ 5 * (∑ k, Z k + 31 * etaMin) ≤ 2 ^ (990 : ℤ) := by
    have a : (31 : ℝ) * etaMin ≤ 31 := by linarith
    have tot : ∑ k, Z k ≤ 2 ^ (845 : ℤ) := by
      refine (Finset.sum_le_card_nsmul _ _ (2 ^ (840 : ℤ)) fun k _ => Z900 k).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact two_mul_le (k := 5) (by norm_num) (by positivity) le_rfl (by norm_num)
    have tot0 : 0 ≤ ∑ k, Z k := Finset.sum_nonneg fun k _ => (zZ k).nonneg
    have p2 : (1 + 2 * u) ^ 5 ≤ (2 : ℝ) ^ (1 : ℤ) := by rw [zpow_one]; exact pow_le_two (by norm_num)
    exact two_mul_le p2 (add_nonneg tot0 (by linarith))
      (two_add tot (a.trans (le_trans (by norm_num : (31 : ℝ) ≤ 2 ^ (5 : ℤ)) (two_le (by norm_num)))) (le_refl _))
      (by norm_num)
  refine norm_of_sum M (n := D.n_vals) (size := size) len bits w ?_ Q990
  rw [sumZ, allW, S, pow_add, ← hS0]
  have p1 : 1 ≤ p := one_le_pow₀ (by linarith)
  have pw : (1 + 2 * u) ^ 10 ≤ (1 + 2 * u) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have one5 : (1 : ℝ) ≤ (1 + 2 * u) ^ 5 := one_le_pow₀ (by linarith)
  set q := (1 + 2 * u) ^ 5 with hq
  have q10 : (1 + 2 * u) ^ 10 = q * q := by rw [hq, ← pow_add]
  have a : p * (S0 + 256 * (D.n_vals * etaMin)) + 248 * etaMin + 31 * etaMin ≤
      p * (S0 + (300 * D.n_vals + 400) * etaMin) := by
    have h1 : 279 * etaMin ≤ p * (279 * etaMin) := le_mul_of_one_le_left (by linarith) p1
    have h2 : S0 + 256 * (D.n_vals * etaMin) + 279 * etaMin ≤ S0 + (300 * D.n_vals + 400) * etaMin := by
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 p0
    linarith
  have S1 : 0 ≤ S0 + (300 * D.n_vals + 400) * etaMin := by linarith
  have P0 : 0 ≤ p * (S0 + 256 * (D.n_vals * etaMin)) := mul_nonneg p0 (by linarith)
  have b : q * (q * (p * (S0 + 256 * (D.n_vals * etaMin)) + 248 * etaMin) + 31 * etaMin) ≤
      q * q * (p * (S0 + 256 * (D.n_vals * etaMin)) + 248 * etaMin + 31 * etaMin) := by
    have h : 31 * etaMin ≤ q * (31 * etaMin) := le_mul_of_one_le_left (by linarith) one5
    have h' := mul_le_mul_of_nonneg_left h (le_trans zero_le_one one5)
    have h'' : q * (31 * etaMin) ≤ q * (q * (31 * etaMin)) := h'
    have e1 : q * (q * (p * (S0 + 256 * (D.n_vals * etaMin)) + 248 * etaMin) + 31 * etaMin) =
        q * q * (p * (S0 + 256 * (D.n_vals * etaMin)) + 248 * etaMin) + q * (31 * etaMin) := by ring
    have e2 : q * q * (p * (S0 + 256 * (D.n_vals * etaMin)) + 248 * etaMin + 31 * etaMin) =
        q * q * (p * (S0 + 256 * (D.n_vals * etaMin)) + 248 * etaMin) + q * (q * (31 * etaMin)) := by ring
    linarith
  calc q * (q * (p * (S0 + 256 * (D.n_vals * etaMin)) + 248 * etaMin) + 31 * etaMin)
      ≤ q * q * (p * (S0 + 256 * (D.n_vals * etaMin)) + 248 * etaMin + 31 * etaMin) := b
    _ ≤ (1 + 2 * u) ^ 20 * (p * (S0 + (300 * D.n_vals + 400) * etaMin)) := by
        rw [← q10]
        exact mul_le_mul pw a (by linarith) (by positivity)
    _ = p * (1 + 2 * u) ^ 20 * (S0 + (300 * D.n_vals + 400) * etaMin) := by ring

/-! ### Both kernels -/

/-- **The norm kernels from above**, both forms of `rp.row_norms`. -/
theorem row_norms_up (D : Rows) (noexp : D.inner_exp = none) {n : ℕ} (bits : ℤ) (before after : Norms)
    (kernel : (∃ blocks, n ≤ blocks * 4 ∧ row_norms_by_warp M D n blocks bits before = after) ∨
      after ∈ row_norms_by_block M D n bits before)
    (len : D.n_vals ≤ 2 ^ 17) {i : ℕ} (hi : i < n) (size : ℕ → ℝ) (words : Words D i size) :
    NormUp D size (after.norm i) := by
  rcases kernel with ⟨blocks, enough, run⟩ | run
  · rw [row_norms_by_warp_def] at run
    subst run
    have w : i < n ∧ i < blocks * 4 := ⟨hi, by omega⟩
    change NormUp D size (if i < n ∧ i < blocks * 4 then _ else _)
    rw [if_pos w]
    exact by_warp_row M D noexp i size words len bits
  · rw [row_norms_by_block_def] at run
    obtain ⟨sq, each, run⟩ := Prog.mem_bind.1 run
    rw [Prog.mem_pure] at run
    subst run
    obtain ⟨per_warp, -, h⟩ := Prog.mem_bind.1 (Prog.mem_each.1 each ⟨i, hi⟩)
    obtain ⟨r, hr, h⟩ := Prog.mem_bind.1 h
    rw [Prog.mem_pure] at h
    change NormUp D size (if h : i < n then _ else _)
    rw [dif_pos hi]
    dsimp only
    rw [h]
    exact by_block_row M D noexp i size words len bits per_warp r hr

end Common.Lengths.PartC
