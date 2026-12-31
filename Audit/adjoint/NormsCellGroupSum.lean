import Audit.adjoint.NormsCellGroup

/-!
# `l3_bound` of `adjoint/norms.py`: one group

From the sizes `h` to the root of the two sums over the nodes (lines 175-178). Helpers for `l3_bound.contract`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.norms.NC

/-- One group: the exact sizes `G` at the `N` samples of the `n` nodes against the computed sizes `h`. `F = h * h`,
`B = F * F`, the means over the samples, the products with the weights and the sums over the nodes. Both sums are
finite; then `I_2^{1/6} I_4^{1/6}`, with the exact weights, is below the computed root up to a small number. -/
lemma group_bound (M : ArithModel) {n N : ℕ} (hn : n ≤ 10000) (N0 : 0 < N) (N401 : N ≤ 401)
    {G : Fin n → Fin N → ℝ} {h : Fin n → Fin N → Float64Val} {W2 W4 : Fin n → ℝ} {w2 w4 m2 m4 : Fin n → Float64Val}
    {I2 I4 : Float64Val} (G0 : ∀ i s, 0 ≤ G i s) (hh : ∀ i s, NonNegOrInf (h i s))
    (near : ∀ i s, (h i s).IsFin → G i s ≤ (1 + 2 * u) * (h i s).val + 2 / 10 ^ 150)
    (hm2 : ∀ i, m2 i ∈ torch_mean M (fun s => M.mul_rn (h i s) (h i s)))
    (hm4 : ∀ i, m4 i ∈ torch_mean M (fun s => M.mul_rn (M.mul_rn (h i s) (h i s)) (M.mul_rn (h i s) (h i s))))
    (n2 : ∀ i, NonNegOrInf (w2 i)) (n4 : ∀ i, NonNegOrInf (w4 i))
    (s2 : ∀ i, (w2 i).IsFin → 1 / 10 ^ 30 ≤ (w2 i).val ∧ (w2 i).val ≤ 11 * 10 ^ 59)
    (s4 : ∀ i, (w4 i).IsFin → 1 / 10 ^ 30 ≤ (w4 i).val ∧ (w4 i).val ≤ 11 * 10 ^ 59)
    (hI2 : I2 ∈ Assume.torch.sum M (fun i => M.mul_rn (m2 i) (w2 i)))
    (hI4 : I4 ∈ Assume.torch.sum M (fun i => M.mul_rn (m4 i) (w4 i)))
    (f2 : I2.IsFin) (f4 : I4.IsFin) :
    (∀ i, (w2 i).IsFin ∧ (w4 i).IsFin) ∧ (∀ i s, (h i s).IsFin) ∧ 0 ≤ I2.val ∧ 0 ≤ I4.val ∧
    ((∀ i, 0 ≤ W2 i ∧ W2 i ≤ (w2 i).val) → (∀ i, 0 ≤ W4 i ∧ W4 i ≤ (w4 i).val) →
      (∑ i, W2 i * ((∑ s, G i s ^ 2) / N)) ^ (1 / 6 : ℝ) * (∑ i, W4 i * ((∑ s, G i s ^ 4) / N)) ^ (1 / 6 : ℝ) ≤
        (1 + 75 / 10 ^ 11) * (I2.val * I4.val) ^ (1 / 6 : ℝ) + 1 / 10 ^ 32) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have es := eta_small
  have hu := u_val
  have NR : (0 : ℝ) < N := Nat.cast_pos.2 N0
  have N4 : (N : ℝ) ≤ 401 := by exact_mod_cast N401
  -- names of the stored numbers
  set F : Fin n → Fin N → Float64Val := fun i s => M.mul_rn (h i s) (h i s) with hF
  set B : Fin n → Fin N → Float64Val := fun i s => M.mul_rn (F i s) (F i s) with hB
  have Fn : ∀ i s, NonNegOrInf (F i s) := fun i s => nonNegOrInf_mul_rn M (hh i s) (hh i s)
  have Bn : ∀ i s, NonNegOrInf (B i s) := fun i s => nonNegOrInf_mul_rn M (Fn i s) (Fn i s)
  have M2 := fun i => mean_low M N0 N401 (hm2 i) (Fn i)
  have M4 := fun i => mean_low M N0 N401 (hm4 i) (Bn i)
  have t2n : ∀ i, NonNegOrInf (M.mul_rn (m2 i) (w2 i)) := fun i => nonNegOrInf_mul_rn M (M2 i).1 (n2 i)
  have t4n : ∀ i, NonNegOrInf (M.mul_rn (m4 i) (w4 i)) := fun i => nonNegOrInf_mul_rn M (M4 i).1 (n4 i)
  obtain ⟨T2, sum2, one2⟩ := long_sum M hn hI2 t2n f2
  obtain ⟨T4, sum4, one4⟩ := long_sum M hn hI4 t4n f4
  have m2f := fun i => mul_rn_isFin_args M (T2 i).1
  have m4f := fun i => mul_rn_isFin_args M (T4 i).1
  have Ff : ∀ i s, (F i s).IsFin := fun i s => ((M2 i).2 (m2f i).1).1 s
  have Bf : ∀ i s, (B i s).IsFin := fun i s => ((M4 i).2 (m4f i).1).1 s
  have hf : ∀ i s, (h i s).IsFin := fun i s => (mul_rn_isFin_args M (Ff i s)).1
  have I20 : 0 ≤ I2.val := ((Assume.torch.sum_lower M hI2 t2n).1).2 f2
  have I40 : 0 ≤ I4.val := ((Assume.torch.sum_lower M hI4 t4n).1).2 f4
  refine ⟨fun i => ⟨(m2f i).2, (m4f i).2⟩, hf, I20, I40, fun hW2 hW4 => ?_⟩
  have h0 : ∀ i s, 0 ≤ (h i s).val := fun i s => (hh i s).2 (hf i s)
  have F0 : ∀ i s, 0 ≤ (F i s).val := fun i s => (Fn i s).2 (Ff i s)
  have B0 : ∀ i s, 0 ≤ (B i s).val := fun i s => (Bn i s).2 (Bf i s)
  have Flow : ∀ i s, (1 - u) * ((h i s).val * (h i s).val) - etaMin / 2 ≤ (F i s).val := fun i s =>
    mul_low M (Ff i s) (h0 i s) (h0 i s) le_rfl le_rfl
  have Blow : ∀ i s, (1 - u) * ((F i s).val * (F i s).val) - etaMin / 2 ≤ (B i s).val := fun i s =>
    mul_low M (Bf i s) (F0 i s) (F0 i s) le_rfl le_rfl
  have P2 : ∀ i s, G i s ^ 2 ≤ (1 + 1 / 10 ^ 14) * (F i s).val + 1 / 10 ^ 278 := fun i s =>
    second_power (G0 i s) (h0 i s) (near i s (hf i s)) (Flow i s)
  have P4 : ∀ i s, G i s ^ 4 ≤ (1 + 4 / 10 ^ 14) * (B i s).val + etaMin := fun i s =>
    fourth_power (P2 i s) (F0 i s) (Blow i s)
  -- the means
  have mean_up : ∀ (P Q : Fin N → ℝ) (a b m : ℝ), 0 ≤ a → (∀ s, P s ≤ a * Q s + b) →
      (1 - 1 / 10 ^ 13) * ((∑ s, Q s) / N) - etaMin ≤ m → 0 ≤ m →
      (∑ s, P s) / N ≤ a * ((1 + 2 / 10 ^ 13) * (m + etaMin)) + b := by
    intro P Q a b m a0 hP low m0
    have s1 : ∑ s, P s ≤ a * (∑ s, Q s) + N * b := by
      refine (Finset.sum_le_sum fun s _ => hP s).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have s2' : (∑ s, P s) / N ≤ a * ((∑ s, Q s) / N) + b := by
      rw [div_le_iff₀ NR]
      refine s1.trans (le_of_eq ?_)
      field_simp
    refine s2'.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ a0) le_rfl)
    have k : (1 : ℝ) ≤ (1 + 2 / 10 ^ 13) * (1 - 1 / 10 ^ 13) := by bnum
    have c : (1 - 1 / 10 ^ 13) * ((∑ s, Q s) / N) ≤ m + etaMin := by linarith
    have d := mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 13 by bnum)
    rcases le_or_gt 0 ((∑ s, Q s) / N) with q | q
    · have g := mul_le_mul_of_nonneg_right k q
      linarith
    · have : (0 : ℝ) ≤ (1 + 2 / 10 ^ 13) * (m + etaMin) := mul_nonneg (by bnum) (by linarith)
      linarith
  have m20 : ∀ i, 0 ≤ (m2 i).val := fun i => (M2 i).1.2 (m2f i).1
  have m40 : ∀ i, 0 ≤ (m4 i).val := fun i => (M4 i).1.2 (m4f i).1
  -- one node
  have node : ∀ (W x y : ℝ) (w mm : Float64Val), (M.mul_rn mm w).IsFin → 0 ≤ mm.val → 0 ≤ w.val →
      w.val ≤ 11 * 10 ^ 59 → W ≤ w.val → 0 ≤ x → 0 ≤ y → x ≤ (1 + 4 / 10 ^ 13) * mm.val + y →
      W * x ≤ (1 + 7 / 10 ^ 13) * (M.mul_rn mm w).val + etaMin + 11 * 10 ^ 59 * y := by
    intro W x y w mm f m0 w0 wb Ww x0 y0 hx
    have low : (1 - u) * (mm.val * w.val) - etaMin / 2 ≤ (M.mul_rn mm w).val :=
      mul_low M f m0 w0 le_rfl le_rfl
    have a : W * x ≤ w.val * ((1 + 4 / 10 ^ 13) * mm.val + y) := mul_le_mul Ww hx x0 w0
    have b : (1 + 4 / 10 ^ 13) * (mm.val * w.val) ≤ (1 + 7 / 10 ^ 13) * ((M.mul_rn mm w).val + etaMin / 2) := by
      have c : (1 + 4 / 10 ^ 13 : ℝ) ≤ (1 + 7 / 10 ^ 13) * (1 - u) := by rw [hu]; bnum
      have d := mul_le_mul_of_nonneg_right c (mul_nonneg m0 w0)
      have g := mul_le_mul_of_nonneg_left (show (1 - u) * (mm.val * w.val) ≤ (M.mul_rn mm w).val + etaMin / 2 by
        linarith) (show (0 : ℝ) ≤ 1 + 7 / 10 ^ 13 by bnum)
      linarith
    have c : w.val * y ≤ 11 * 10 ^ 59 * y := mul_le_mul_of_nonneg_right wb y0
    have d : (1 + 7 / 10 ^ 13) * (etaMin / 2) ≤ etaMin := by
      have : (1 + 7 / 10 ^ 13 : ℝ) * (etaMin / 2) ≤ 2 * (etaMin / 2) :=
        mul_le_mul_of_nonneg_right (by bnum) (by linarith)
      linarith
    linarith
  have node2 : ∀ i, W2 i * ((∑ s, G i s ^ 2) / N) ≤
      (1 + 7 / 10 ^ 13) * (M.mul_rn (m2 i) (w2 i)).val + 3 / 10 ^ 218 := by
    intro i
    have a := mean_up (fun s => G i s ^ 2) (fun s => (F i s).val) _ _ (m2 i).val
      (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 14 by bnum) (P2 i) ((M2 i).2 (m2f i).1).2 (m20 i)
    have b : (∑ s, G i s ^ 2) / N ≤ (1 + 4 / 10 ^ 13) * (m2 i).val + 2 / 10 ^ 278 := by
      refine a.trans ?_
      have k : (1 + 1 / 10 ^ 14 : ℝ) * (1 + 2 / 10 ^ 13) ≤ 1 + 4 / 10 ^ 13 := by bnum
      have c := mul_le_mul_of_nonneg_right k (add_nonneg (m20 i) e0)
      have d : (1 + 4 / 10 ^ 13) * etaMin ≤ 1 / 10 ^ 278 := by
        have : (1 + 4 / 10 ^ 13 : ℝ) * etaMin ≤ 2 * (1 / 10 ^ 323) := mul_le_mul (by bnum) es e0 (by bnum)
        exact this.trans (by bnum)
      have r : (1 : ℝ) / 10 ^ 278 + 1 / 10 ^ 278 = 2 / 10 ^ 278 := by ring
      linarith
    have c := node (W2 i) _ (2 / 10 ^ 278) (w2 i) (m2 i) (T2 i).1 (m20 i) ((n2 i).2 (m2f i).2)
      (s2 i (m2f i).2).2 (hW2 i).2 (div_nonneg (Finset.sum_nonneg fun s _ => sq_nonneg _) NR.le)
      (by bnum) b
    have d : etaMin + 11 * 10 ^ 59 * (2 / 10 ^ 278) ≤ 3 / 10 ^ 218 := by
      refine (add_le_add es le_rfl).trans ?_
      bnum
    linarith
  have node4 : ∀ i, W4 i * ((∑ s, G i s ^ 4) / N) ≤
      (1 + 7 / 10 ^ 13) * (M.mul_rn (m4 i) (w4 i)).val + 34 / 10 ^ 263 := by
    intro i
    have a := mean_up (fun s => G i s ^ 4) (fun s => (B i s).val) _ _ (m4 i).val
      (show (0 : ℝ) ≤ 1 + 4 / 10 ^ 14 by bnum) (P4 i) ((M4 i).2 (m4f i).1).2 (m40 i)
    have b : (∑ s, G i s ^ 4) / N ≤ (1 + 4 / 10 ^ 13) * (m4 i).val + 3 * etaMin := by
      refine a.trans ?_
      have k : (1 + 4 / 10 ^ 14 : ℝ) * (1 + 2 / 10 ^ 13) ≤ 1 + 4 / 10 ^ 13 := by bnum
      have c := mul_le_mul_of_nonneg_right k (add_nonneg (m40 i) e0)
      have d : (1 + 4 / 10 ^ 13) * etaMin ≤ 2 * etaMin := mul_le_mul_of_nonneg_right (by bnum) e0
      linarith
    have c := node (W4 i) _ (3 * etaMin) (w4 i) (m4 i) (T4 i).1 (m40 i) ((n4 i).2 (m4f i).2)
      (s4 i (m4f i).2).2 (hW4 i).2
      (div_nonneg (Finset.sum_nonneg fun s _ => pow_nonneg (G0 i s) _) NR.le) (by positivity) b
    have d : etaMin + 11 * 10 ^ 59 * (3 * etaMin) ≤ 34 / 10 ^ 263 := by
      have : etaMin + 11 * 10 ^ 59 * (3 * etaMin) ≤ 1 / 10 ^ 323 + 11 * 10 ^ 59 * (3 * (1 / 10 ^ 323)) :=
        add_le_add es (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left es (by bnum)) (by bnum))
      refine this.trans ?_
      bnum
    linarith
  -- the sums over the nodes
  have total : ∀ (X t : Fin n → ℝ) (I d D : ℝ), (∀ i, X i ≤ (1 + 7 / 10 ^ 13) * t i + d) → 0 ≤ d → 0 ≤ I →
      (∑ i, t i) ≤ (1 + 1 / 10 ^ 11) * I → 10000 * d ≤ D → ∑ i, X i ≤ (1 + 2 / 10 ^ 11) * I + D := by
    intro X t I d D hX d0 I0 ht hD
    have a : ∑ i, X i ≤ (1 + 7 / 10 ^ 13) * (∑ i, t i) + n * d := by
      refine (Finset.sum_le_sum fun i _ => hX i).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have b := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 1 + 7 / 10 ^ 13 by bnum)
    have c : (1 + 7 / 10 ^ 13) * ((1 + 1 / 10 ^ 11) * I) ≤ (1 + 2 / 10 ^ 11) * I := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by bnum) I0
    have nb : (n : ℝ) ≤ 10000 := by exact_mod_cast hn
    have g := mul_le_mul_of_nonneg_right nb d0
    linarith
  have X2 := total _ (fun i => (M.mul_rn (m2 i) (w2 i)).val) I2.val _ (3 / 10 ^ 214) node2 (by bnum) I20
    sum2 (by bnum)
  have X4 := total _ (fun i => (M.mul_rn (m4 i) (w4 i)).val) I4.val _ (34 / 10 ^ 259) node4 (by bnum) I40
    sum4 (by bnum)
  have X20 : 0 ≤ ∑ i, W2 i * ((∑ s, G i s ^ 2) / N) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hW2 i).1 (div_nonneg (Finset.sum_nonneg fun s _ => sq_nonneg _) NR.le)
  have X40 : 0 ≤ ∑ i, W4 i * ((∑ s, G i s ^ 4) / N) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hW4 i).1 (div_nonneg (Finset.sum_nonneg fun s _ => pow_nonneg (G0 i s) _) NR.le)
  have root0 : 0 ≤ (I2.val * I4.val) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (mul_nonneg I20 I40) _
  by_cases big : ∃ i s, 1 / 10 ^ 54 < G i s
  · obtain ⟨i, s, hG⟩ := big
    have Fbig : 9 / 10 ^ 109 ≤ (F i s).val := by
      have a : (1 / 10 ^ 54 : ℝ) ^ 2 ≤ G i s ^ 2 := pow_le_pow_left₀ (by bnum) hG.le 2
      have b := a.trans (P2 i s)
      have c : (9 / 10 ^ 109 : ℝ) * (1 + 1 / 10 ^ 14) + 1 / 10 ^ 278 ≤ (1 / 10 ^ 54) ^ 2 := by bnum
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 1 + 1 / 10 ^ 14 by bnum)
      linarith
    have Bbig : 8 / 10 ^ 217 ≤ (B i s).val := by
      have a : (9 / 10 ^ 109 : ℝ) * (9 / 10 ^ 109) ≤ (F i s).val * (F i s).val :=
        mul_le_mul Fbig Fbig (by bnum) (F0 i s)
      have b := mul_le_mul_of_nonneg_left a one_sub_u_nonneg
      have c : (8 / 10 ^ 217 : ℝ) + 1 / 10 ^ 323 ≤ (1 - u) * ((9 / 10 ^ 109) * (9 / 10 ^ 109)) := by
        rw [hu]; bnum
      have d := Blow i s
      linarith
    have low : ∀ (Q : Fin N → Float64Val) (mm : Float64Val) (q : ℝ), (∀ s, 0 ≤ (Q s).val) → q ≤ (Q s).val →
        0 ≤ q → (1 - 1 / 10 ^ 13) * ((∑ s, (Q s).val) / N) - etaMin ≤ mm.val →
        q / 402 - etaMin ≤ mm.val := by
      intro Q mm q Q0 hq q0 hm
      have a : q / 401 ≤ (∑ s, (Q s).val) / N := by
        have b : q ≤ ∑ s, (Q s).val := hq.trans (Finset.single_le_sum (fun j _ => Q0 j) (Finset.mem_univ s))
        exact (div_le_div_of_nonneg_left q0 NR N4).trans (div_le_div_of_nonneg_right b NR.le)
      have b := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 1 - 1 / 10 ^ 13 by bnum)
      have c : q / 402 ≤ (1 - 1 / 10 ^ 13) * (q / 401) := by
        have := mul_le_mul_of_nonneg_left (show (1 / 402 : ℝ) ≤ (1 - 1 / 10 ^ 13) * (1 / 401) by bnum) q0
        linarith
      linarith
    have big2 : 2 / 10 ^ 111 ≤ (m2 i).val := by
      have a := low (F i) (m2 i) _ (F0 i) Fbig (by bnum) ((M2 i).2 (m2f i).1).2
      have b : (2 / 10 ^ 111 : ℝ) + 1 / 10 ^ 323 ≤ 9 / 10 ^ 109 / 402 := by bnum
      linarith
    have big4 : 19 / 10 ^ 220 ≤ (m4 i).val := by
      have a := low (B i) (m4 i) _ (B0 i) Bbig (by bnum) ((M4 i).2 (m4f i).1).2
      have b : (19 / 10 ^ 220 : ℝ) + 1 / 10 ^ 323 ≤ 8 / 10 ^ 217 / 402 := by bnum
      linarith
    have I2low : 1 / 10 ^ 141 ≤ I2.val := by
      have a := mul_low M (T2 i).1 (x := 2 / 10 ^ 111) (y := 1 / 10 ^ 30) (by bnum) (by bnum) big2
        (s2 i (m2f i).2).1
      have b : (19 / 10 ^ 142 : ℝ) + 1 / 10 ^ 323 ≤ (1 - u) * ((2 / 10 ^ 111) * (1 / 10 ^ 30)) := by
        rw [hu]; bnum
      have c := one2 i
      have d : (1 / 10 ^ 141 : ℝ) * (1 + 1 / 10 ^ 11) ≤ 19 / 10 ^ 142 := by bnum
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 1 + 1 / 10 ^ 11 by bnum)
      linarith
    have I4low : 18 / 10 ^ 250 ≤ I4.val := by
      have a := mul_low M (T4 i).1 (x := 19 / 10 ^ 220) (y := 1 / 10 ^ 30) (by bnum) (by bnum) big4
        (s4 i (m4f i).2).1
      have b : (185 / 10 ^ 251 : ℝ) + 1 / 10 ^ 323 ≤ (1 - u) * ((19 / 10 ^ 220) * (1 / 10 ^ 30)) := by
        rw [hu]; bnum
      have c := one4 i
      have d : (18 / 10 ^ 250 : ℝ) * (1 + 1 / 10 ^ 11) ≤ 185 / 10 ^ 251 := by bnum
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 1 + 1 / 10 ^ 11 by bnum)
      linarith
    have Y2 : ∑ i, W2 i * ((∑ s, G i s ^ 2) / N) ≤ (1 + 1 / 10 ^ 10) * I2.val := by
      have a : (3 / 10 ^ 214 : ℝ) ≤ (1 / 10 ^ 10 - 2 / 10 ^ 11) * (1 / 10 ^ 141) := by bnum
      have b := mul_le_mul_of_nonneg_left I2low (show (0 : ℝ) ≤ 1 / 10 ^ 10 - 2 / 10 ^ 11 by bnum)
      linarith
    have Y4 : ∑ i, W4 i * ((∑ s, G i s ^ 4) / N) ≤ (1 + 3 / 10 ^ 9) * I4.val := by
      have a : (34 / 10 ^ 259 : ℝ) ≤ (3 / 10 ^ 9 - 2 / 10 ^ 11) * (18 / 10 ^ 250) := by bnum
      have b := mul_le_mul_of_nonneg_left I4low (show (0 : ℝ) ≤ 3 / 10 ^ 9 - 2 / 10 ^ 11 by bnum)
      linarith
    have prod : (∑ i, W2 i * ((∑ s, G i s ^ 2) / N)) * (∑ i, W4 i * ((∑ s, G i s ^ 4) / N)) ≤
        (1 + 75 / 10 ^ 11) ^ 6 * (I2.val * I4.val) := by
      refine (mul_le_mul Y2 Y4 X40 (mul_nonneg (by bnum) I20)).trans ?_
      have k : (1 + 1 / 10 ^ 10) * (1 + 3 / 10 ^ 9) ≤ (1 + 75 / 10 ^ 11 : ℝ) ^ 6 := by
        refine le_trans ?_ (one_add_mul_le_pow (by bnum) 6)
        bnum
      have := mul_le_mul_of_nonneg_right k (mul_nonneg I20 I40)
      linarith
    rw [← Real.mul_rpow X20 X40]
    refine (Real.rpow_le_rpow (mul_nonneg X20 X40) prod (by bnum)).trans ?_
    rw [Real.mul_rpow (pow_nonneg (by bnum) _) (mul_nonneg I20 I40), ← Real.rpow_natCast_mul (by bnum)]
    have one : ((6 : ℕ) : ℝ) * (1 / 6) = 1 := by bnum
    rw [one, Real.rpow_one]
    exact le_add_of_nonneg_right (by bnum)
  · have small : ∀ i s, G i s ≤ 1 / 10 ^ 54 := fun i s => le_of_not_gt fun c => big ⟨i, s, c⟩
    have up : ∀ (W : Fin n → ℝ) (w : Fin n → Float64Val) (p : ℕ),
        (∀ i, 0 ≤ W i ∧ W i ≤ (w i).val) → (∀ i, (w i).val ≤ 11 * 10 ^ 59) →
        ∑ i, W i * ((∑ s, G i s ^ p) / N) ≤ (n * (11 * 10 ^ 59)) * (1 / 10 ^ 54) ^ p := by
      intro W w p hW wb
      have one : ∀ i, W i * ((∑ s, G i s ^ p) / N) ≤ (11 * 10 ^ 59) * (1 / 10 ^ 54) ^ p := by
        intro i
        refine mul_le_mul ((hW i).2.trans (wb i)) ?_
          (div_nonneg (Finset.sum_nonneg fun s _ => pow_nonneg (G0 i s) _) NR.le) (by bnum)
        rw [div_le_iff₀ NR]
        refine (Finset.sum_le_sum fun s _ => pow_le_pow_left₀ (G0 i s) (small i s) p).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      refine (Finset.sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have nb : (n : ℝ) ≤ 10000 := by exact_mod_cast hn
    have K0 : (0 : ℝ) ≤ n * (11 * 10 ^ 59) := mul_nonneg (Nat.cast_nonneg _) (by bnum)
    have s := small_group (G := 1 / 10 ^ 54) X20 X40 K0 (by bnum)
      (up W2 w2 2 hW2 fun i => (s2 i (m2f i).2).2) (up W4 w4 4 hW4 fun i => (s4 i (m4f i).2).2)
    have K13 : ((n : ℝ) * (11 * 10 ^ 59)) ^ (1 / 3 : ℝ) ≤ 3 * 10 ^ 21 := by
      have a : (n : ℝ) * (11 * 10 ^ 59) ≤ (3 * 10 ^ 21) ^ 3 :=
        (mul_le_mul_of_nonneg_right nb (by bnum)).trans (by bnum)
      refine (Real.rpow_le_rpow K0 a (by bnum)).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast_mul (by bnum)]
      have one : ((3 : ℕ) : ℝ) * (1 / 3) = 1 := by bnum
      rw [one, Real.rpow_one]
    have t := s.trans (mul_le_mul_of_nonneg_right K13 (by bnum : (0 : ℝ) ≤ 1 / 10 ^ 54))
    have k : (3 * 10 ^ 21 : ℝ) * (1 / 10 ^ 54) ≤ 1 / 10 ^ 32 := by bnum
    have r := mul_nonneg (show (0 : ℝ) ≤ 1 + 75 / 10 ^ 11 by bnum) root0
    linarith

/-- The root that the program takes: `torch.sqrt(I2 * I4) ** (1 / 3)`. -/
lemma root_bound (M : ArithModel) {I2 I4 r : Float64Val} (n2 : NonNegOrInf I2) (n4 : NonNegOrInf I4)
    (h : r ∈ torch_power (M.sqrt_rn (M.mul_rn I2 I4)) (lit M (1 / 3))) :
    NonNegOrInf r ∧ (r.IsFin → I2.IsFin ∧ I4.IsFin ∧ 0 ≤ r.val ∧
      (I2.val * I4.val) ^ (1 / 6 : ℝ) ≤ (1 + 3 / 10 ^ 12) * r.val + 1 / 10 ^ 52) := by
  have u0 := u_nonneg
  have hu := u_val
  have es := eta_small
  have e0 := etaMin_nonneg
  have pn := nonNegOrInf_mul_rn M n2 n4
  have sn := sqrt_nni M pn
  have big : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → |c| ≤ omegaMax := fun c c0 c1 => by
    rw [abs_of_nonneg c0]; exact c1.trans one_le_omegaMax
  obtain ⟨third_fin, ev⟩ := lit_val M (x := 1 / 3) (big _ (by bnum) (by bnum))
  have eq : |(lit M (1 / 3)).val - 1 / 3| ≤ u := by
    rw [ev]
    have a := abs_rn_sub_le_of_nonneg M (x := 1 / 3) (by bnum)
    refine a.trans ?_
    have : etaMin / 2 ≤ u / 2 := by
      have : (1 : ℝ) / 10 ^ 323 ≤ u := by rw [hu]; bnum
      linarith
    linarith
  have third_pos : 0 < (lit M (1 / 3)).val := by
    have a := (abs_le.1 eq).1
    have b : u < 1 / 3 := by rw [hu]; bnum
    linarith
  replace h := h third_fin third_pos
  refine ⟨h.1 sn, fun f => ?_⟩
  obtain ⟨sf, low⟩ := h.2 f
  have r0 : 0 ≤ r.val := (h.1 sn).2 f
  obtain ⟨pf, p0, slow⟩ := sqrt_low M sf
  obtain ⟨f2, f4⟩ := mul_rn_isFin_args M pf
  refine ⟨f2, f4, r0, ?_⟩
  have I20 := n2.2 f2
  have I40 := n4.2 f4
  have s0 := sn.2 sf
  have lo : (M.sqrt_rn (M.mul_rn I2 I4)).val = 0 ∨
      (2 : ℝ) ^ (-1074 : ℤ) ≤ (M.sqrt_rn (M.mul_rn I2 I4)).val := by
    rcases s0.eq_or_lt with a | a
    · exact Or.inl a.symm
    · exact Or.inr (pos_float sf a)
  have hi : (M.sqrt_rn (M.mul_rn I2 I4)).val ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    refine (le_abs_self _).trans ((abs_val_le_omegaMax sf).trans ?_)
    unfold omegaMax
    exact sub_le_self _ (zpow_nonneg zero_le_two _)
  have pw := rpow_near (q := 1 / 3) lo hi (by bnum) eq
  have low' := low s0
  set s := (M.sqrt_rn (M.mul_rn I2 I4)).val with hs
  set p := (M.mul_rn I2 I4).val with hp
  -- the product
  have plow : (1 - u) * (I2.val * I4.val) - etaMin / 2 ≤ p := mul_low M pf I20 I40 le_rfl le_rfl
  have a : I2.val * I4.val ≤ (1 + 2 * u) * (p + etaMin / 2) := by
    have c : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; bnum
    have d := mul_le_mul_of_nonneg_right c (mul_nonneg I20 I40)
    have g := mul_le_mul_of_nonneg_left (show (1 - u) * (I2.val * I4.val) ≤ p + etaMin / 2 by linarith)
      (show 0 ≤ 1 + 2 * u by rw [hu]; bnum)
    linarith
  -- its sixth root
  have c6 : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → c ≤ d ^ 6 → c ^ (1 / 6 : ℝ) ≤ d := by
    intro c d c0 d0 h
    refine (Real.rpow_le_rpow c0 h (by bnum)).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast_mul d0]
    have one : ((6 : ℕ) : ℝ) * (1 / 6) = 1 := by bnum
    rw [one, Real.rpow_one]
  have b : (I2.val * I4.val) ^ (1 / 6 : ℝ) ≤ (1 + 2 * u) * (p ^ (1 / 6 : ℝ) + 1 / 10 ^ 53) := by
    have pe : 0 ≤ p + etaMin / 2 := by linarith
    have sub := Real.rpow_add_le_add_rpow p0 (show 0 ≤ etaMin / 2 by linarith) (p := 1 / 6) (by bnum)
      (by bnum)
    have tiny : (etaMin / 2) ^ (1 / 6 : ℝ) ≤ 1 / 10 ^ 53 := by
      refine c6 _ _ (by linarith) (by bnum) ?_
      have : (1 : ℝ) / 10 ^ 323 ≤ (1 / 10 ^ 53) ^ 6 := by bnum
      linarith
    have k : (1 + 2 * u) ^ (1 / 6 : ℝ) ≤ 1 + 2 * u := by
      have one : (1 : ℝ) ≤ 1 + 2 * u := by linarith
      have := Real.rpow_le_rpow_of_exponent_le one (show (1 / 6 : ℝ) ≤ 1 by bnum)
      rwa [Real.rpow_one] at this
    refine (Real.rpow_le_rpow (mul_nonneg I20 I40) a (by bnum)).trans ?_
    rw [Real.mul_rpow (by linarith) pe]
    exact mul_le_mul k (sub.trans (add_le_add le_rfl tiny)) (Real.rpow_nonneg pe _) (by linarith)
  have d : p ^ (1 / 6 : ℝ) = Real.sqrt p ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul p0]
    bnum
  have g : Real.sqrt p ^ (1 / 3 : ℝ) ≤ (1 + 2 * u) * s ^ (1 / 3 : ℝ) := by
    have c : Real.sqrt p ≤ (1 + 2 * u) * s := by
      have c : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; bnum
      have d := mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg p)
      have g := mul_le_mul_of_nonneg_left slow (show 0 ≤ 1 + 2 * u by linarith)
      linarith
    have k : (1 + 2 * u) ^ (1 / 3 : ℝ) ≤ 1 + 2 * u := by
      have one : (1 : ℝ) ≤ 1 + 2 * u := by linarith
      have := Real.rpow_le_rpow_of_exponent_le one (show (1 / 3 : ℝ) ≤ 1 by bnum)
      rwa [Real.rpow_one] at this
    refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) c (by bnum)).trans ?_
    rw [Real.mul_rpow (by linarith) s0]
    exact mul_le_mul_of_nonneg_right k (Real.rpow_nonneg s0 _)
  have t : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 ^ 60 := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (show (-1000 : ℤ) ≤ -264 by bnum)) (two264.trans ?_)
    exact one_div_le_one_div_of_le (by bnum) (pow_le_pow_right₀ (by bnum) (by bnum))
  have w0 : 0 ≤ s ^ (1 / 3 : ℝ) := Real.rpow_nonneg s0 _
  -- the computed power
  have h1 : s ^ (1 / 3 : ℝ) * (1 - 2 / 10 ^ 12) ≤ r.val + 1 / 10 ^ 60 := by
    have c := mul_le_mul_of_nonneg_left pw (show (0 : ℝ) ≤ 1 - 6 * u by rw [hu]; bnum)
    have k : (1 - 2 / 10 ^ 12 : ℝ) ≤ (1 - 6 * u) * (1 - 1 / 10 ^ 12) := by rw [hu]; bnum
    have d := mul_le_mul_of_nonneg_left k w0
    linarith
  have h2 : (I2.val * I4.val) ^ (1 / 6 : ℝ) ≤
      (1 + 2 * u) * ((1 + 2 * u) * s ^ (1 / 3 : ℝ) + 1 / 10 ^ 53) := by
    refine b.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [d]
    exact add_le_add g le_rfl
  have k : (1 + 2 * u) * (1 + 2 * u) ≤ (1 + 3 / 10 ^ 12) * (1 - 2 / 10 ^ 12) := by rw [hu]; bnum
  have m := mul_le_mul_of_nonneg_right k w0
  have m' := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 3 / 10 ^ 12 by bnum)
  have tail : (1 + 2 * u) * (1 / 10 ^ 53) + (1 + 3 / 10 ^ 12) * (1 / 10 ^ 60) ≤ (1 / 10 ^ 52 : ℝ) := by
    rw [hu]; bnum
  linarith

end adjoint.norms.NC
