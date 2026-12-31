import Audit.holds.MergeErrorsProofs

/-!
# `holds/merge.py`: the proof of `merge_parts.contract`

The statement is in `merge.lean`. The lines on the errors of the cells are in `MergeErrorsProofs.lean`. The other
lines of the step are one lemma each, so that no declaration is too large for the elaborator.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)

open private eta_tiny add_low mul_low lit_ge dot_low both_signs_spec tiny201 far_spec GH_entry single_sum single_sq
  exact_bounds sqrt_sub pow_half_low pow_half_of python_low minkowski comb_le from Audit.holds.merge
open private UP_spec errors_low from Audit.holds.MergeErrorsProofs

namespace holds.merge

private lemma eta200 : etaMin ≤ 1 / 10 ^ 200 :=
  eta_tiny.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))

/-- `sqrt (w * sum of the errors)`, lines 135-137: `_exact (sqrt (s * 4 * pi) * UP)` is at least `sqrt (4 pi E)`. -/
private lemma root_line (M : ArithModel) {s z : Float64Val} {q : ℚ} {E S : ℝ}
    (hz : z ∈ pow_half (M.mul_rn (M.mul_rn s (lit M 4)) (lit M Real.pi)))
    (hq : q ∈ _exact M (M.mul_rn z (UP M)))
    (hs : s.IsFin → (1 - 8100 * u) * E ≤ s.val)
    (s0 : s.IsFin → 0 ≤ s.val) (hE : E = 0 ∨ 1 / 10 ^ 201 ≤ E) (hS : S ≤ E) :
    Real.sqrt (4 * Real.pi * S) ≤ (q : ℝ) := by
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have U := UP_spec M
  have U0 : 0 ≤ (UP M).val := le_trans (by positivity) U.2
  have pos : (M.mul_rn z (UP M)).IsFin → 0 ≤ (M.mul_rn z (UP M)).val := by
    intro f
    have zf := (mul_rn_isFin_args M f).1
    rw [mul_rn_val M f]
    exact rn_nonneg M (mul_nonneg (pow_half_low hz zf).2.2.2 U0)
  have eb := exact_bounds M hq pos
  have mf := mul_rn_isFin_args M eb.1
  have zf := mf.1
  have z0 := (pow_half_low hz zf).2.2.2
  have pi0 := Real.pi_pos
  have E0 : 0 ≤ E := by
    rcases hE with h | h
    exacts [h.ge, le_trans (by positivity) h]
  rcases hE with hE | hE
  · have : 4 * Real.pi * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_trans hS hE.le)
    rw [Real.sqrt_eq_zero'.2 this]; exact eb.2.2.1
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hS (by positivity))).trans ?_
  set T := Real.sqrt (4 * Real.pi * E) with hT
  have T0 : 0 ≤ T := Real.sqrt_nonneg _
  have Tbig : 1 / 10 ^ 101 ≤ T := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (1 / 10 ^ 101 : ℝ) ^ 2 ≤ 1 / 10 ^ 201 := by
      rw [div_pow, one_pow, ← pow_mul]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    refine h1.trans (hE.trans (le_mul_of_one_le_left E0 ?_))
    have := Real.pi_gt_three
    linarith
  have four : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
    have l := lit_ge M (x := 4) (by norm_num) (by norm_num)
    refine ⟨l.1, ?_⟩
    rw [l.2.1]
    have f4 : IsFloat64Unbounded 4 := by
      have := isFloat64Unbounded_zpow (e := 2) (by norm_num)
      norm_num at this
      exact this
    exact rn_of_unbounded M f4
  have P := lit_ge M (x := Real.pi) (le_trans (by norm_num) Real.pi_gt_three.le) (by linarith [Real.pi_lt_four])
  have P0 : 0 ≤ (lit M Real.pi).val := le_trans (mul_nonneg hu0 pi0.le) P.2.2
  have P4 : (lit M Real.pi).val ≤ 4 := by
    rw [P.2.1]
    have f4 : IsFloat64Unbounded 4 := by
      have := isFloat64Unbounded_zpow (e := 2) (by norm_num)
      norm_num at this
      exact this
    exact (rn_mono M (le_of_lt Real.pi_lt_four)).trans_eq (rn_of_unbounded M f4)
  have low := (pow_half_of hz zf (y := (1 - u) ^ 3 * (1 - 8100 * u) * (4 * Real.pi * E)) (fun wf _ => by
    have a := mul_rn_isFin_args M wf
    have sf := (mul_rn_isFin_args M a.1).1
    have m1 := mul_low M a.1 (by rw [four.2]; exact mul_nonneg (s0 sf) (by norm_num))
    rw [four.2] at m1
    have m2 := mul_low M wf (mul_nonneg m1.2 P0)
    have h1 := hs sf
    have m3 : (1 - u) * (s.val * 4) * (lit M Real.pi).val - 2 * etaMin
        ≤ (M.mul_rn s (lit M 4)).val * (lit M Real.pi).val := by
      have h3 := mul_le_mul_of_nonneg_right m1.1 P0
      have h4 := mul_le_mul_of_nonneg_left P4 (show 0 ≤ etaMin / 2 by linarith)
      have e : ((1 - u) * (s.val * 4) - etaMin / 2) * (lit M Real.pi).val
          = (1 - u) * (s.val * 4) * (lit M Real.pi).val - etaMin / 2 * (lit M Real.pi).val := by ring
      linarith
    have c0 : (0 : ℝ) ≤ 1 - 8100 * u := by unfold u; norm_num
    have s4 : 0 ≤ (1 - u) * (s.val * 4) := mul_nonneg hu0 (mul_nonneg (s0 sf) (by norm_num))
    have m4 : (1 - u) * ((1 - 8100 * u) * E * 4) * ((1 - u) * Real.pi)
        ≤ (1 - u) * (s.val * 4) * (lit M Real.pi).val :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by norm_num)) hu0) P.2.2
        (mul_nonneg hu0 pi0.le) s4
    have m5 := mul_le_mul_of_nonneg_left (show (1 - u) * ((1 - 8100 * u) * E * 4) * ((1 - u) * Real.pi)
        - 2 * etaMin ≤ (M.mul_rn s (lit M 4)).val * (lit M Real.pi).val by linarith) hu0
    have h5 : (1 - u) * (2 * etaMin) ≤ 2 * etaMin :=
      mul_le_of_le_one_left (by linarith) one_sub_u_le_one
    have e : (1 - u) ^ 3 * (1 - 8100 * u) * (4 * Real.pi * E)
        = (1 - u) * ((1 - u) * ((1 - 8100 * u) * E * 4) * ((1 - u) * Real.pi)) := by ring
    have e2 : (1 - u) * ((1 - u) * ((1 - 8100 * u) * E * 4) * ((1 - u) * Real.pi) - 2 * etaMin)
        = (1 - u) * ((1 - u) * ((1 - 8100 * u) * E * 4) * ((1 - u) * Real.pi)) - (1 - u) * (2 * etaMin) := by ring
    rw [e]
    linarith [m2.1])).1
  have sq : (1 - 4052 * u) * T ≤ Real.sqrt ((1 - u) ^ 3 * (1 - 8100 * u) * (4 * Real.pi * E)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, hT, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by positivity)
  have c3 : (0 : ℝ) ≤ 1 - 3 * u := by unfold u; norm_num
  have z1 : (1 - 4055 * u) * T - 1 / 10 ^ 160 ≤ z.val := by
    refine le_trans (sub_le_sub_right ?_ _) low
    have h1 := mul_le_mul_of_nonneg_left sq c3
    refine le_trans ?_ h1
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) T0
  have m := (mul_low M eb.1 (mul_nonneg z0 U0)).1
  have m' : (1 - u) * (z.val * (1 + 9998 / 10 ^ 16)) - etaMin / 2 ≤ (M.mul_rn z (UP M)).val :=
    le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left U.2 z0) hu0) _) m
  have q1 := eb.2.2.2.1
  have q2 := le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left m' hu0) _) q1
  have h6 := mul_le_mul_of_nonneg_left z1 (show (0 : ℝ) ≤ (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) from
    mul_nonneg hu0 (mul_nonneg hu0 (by positivity)))
  have h7 : (1 + 1 / 10 ^ 13) * T ≤ (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) * ((1 - 4055 * u) * T) := by
    rw [← mul_assoc _ (1 - 4055 * u)]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) T0
  have h8 : (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) * (1 / 10 ^ 160) ≤ 2 * (1 / 10 ^ 160) :=
    mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by positivity)
  have h9 : (1 - u) * (etaMin / 2) ≤ etaMin := by
    have := mul_le_of_le_one_left (show 0 ≤ etaMin / 2 by linarith) one_sub_u_le_one
    linarith
  have h10 : 2 * (1 / 10 ^ 160 : ℝ) + 2 * etaMin ≤ 1 / 10 ^ 13 * (1 / 10 ^ 101) := by
    have a : etaMin ≤ 1 / 10 ^ 160 := eta_tiny.trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have b : 4 * (1 / 10 ^ 160 : ℝ) ≤ 1 / 10 ^ 13 * (1 / 10 ^ 101) := by norm_num
    linarith
  have h11 := mul_le_mul_of_nonneg_left Tbig (show (0 : ℝ) ≤ 1 / 10 ^ 13 by positivity)
  have e1 : (1 - u) * ((1 - u) * (z.val * (1 + 9998 / 10 ^ 16)) - etaMin / 2) - etaMin / 2
      = (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) * z.val - (1 - u) * (etaMin / 2) - etaMin / 2 := by ring
  have e2 : (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) * ((1 - 4055 * u) * T - 1 / 10 ^ 160)
      = (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) * ((1 - 4055 * u) * T)
        - (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) * (1 / 10 ^ 160) := by ring
  have e3 : (1 + 1 / 10 ^ 13) * T = T + 1 / 10 ^ 13 * T := by ring
  linarith

private lemma dot_zero (M : ArithModel) {N : ℕ} {a b : Fin N → Float64Val} {r : Float64Val} (h : r ∈ dot M a b)
    (rf : r.IsFin) (hx : ∀ i, (a i).IsFin ∧ (b i).IsFin ∧ (a i).val * (b i).val = 0) : r.val = 0 := by
  change IsMatmulRealResult M a b r ∨ (N = 0 ∧ r = float64Zero) at h
  rcases h with ⟨t, perm, rfl⟩ | ⟨_, rfl⟩
  swap
  · exact val_float64Zero
  have tz : ∀ t : DotTree, (∀ x ∈ leafPairs t, x.1.val * x.2.val = 0) → (t.evalRN M).IsFin →
      (t.evalRN M).val = 0 := by
    intro t
    induction t with
    | prod a b =>
      intro h hf
      have z := h (a, b) (by simp [leafPairs])
      simp only [DotTree.evalRN] at hf ⊢
      simp only at z
      rw [mul_rn_val M hf, z, rn_zero]
    | add t1 t2 i1 i2 =>
      intro h hf
      simp only [DotTree.evalRN] at hf ⊢
      have args := add_rn_isFin_args M hf
      rw [add_rn_val M hf, i1 (fun x hx => h x (by simp [leafPairs, hx])) args.1,
        i2 (fun x hx => h x (by simp [leafPairs, hx])) args.2, add_zero, rn_zero]
    | fma a b t ih =>
      intro h hf
      have z := h (a, b) (by simp [leafPairs])
      simp only [DotTree.evalRN] at hf ⊢
      have args := fma_rn_isFin_args M hf
      simp only at z
      rw [fma_rn_val M hf, z, ih (fun x hx => h x (by simp [leafPairs, hx])) args.2.2, add_zero, rn_zero]
  exact tz t (fun x hx' => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hx')
    exact (hx i).2.2) rf

private lemma pow_half_zero {x r : Float64Val} (h : r ∈ pow_half x) (rf : r.IsFin) (z : x.val = 0) : r.val = 0 := by
  obtain ⟨_, _, e⟩ := h rf
  rw [z, Real.sqrt_zero, mul_zero, sub_zero] at e
  exact abs_nonpos_iff.1 e

private lemma UPpos_line (M : ArithModel) (x : Float64Val) (h : x.IsFin → 0 ≤ x.val) (f : (M.mul_rn x (UP M)).IsFin) :
    0 ≤ (M.mul_rn x (UP M)).val := by
  have U := UP_spec M
  rw [mul_rn_val M f]
  exact rn_nonneg M (mul_nonneg (h (mul_rn_isFin_args M f).1) (le_trans (by positivity) U.2))

private lemma qsum_line {k : ℕ} (G : Fin 3 → Fin k → Fin k → ℝ) (y : Fin k → ℝ) :
    ∑ p, ∑ i, ∑ j, y i * y j * G p i j = ∑ i, ∑ j, y i * y j * ∑ p, G p i j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The trace test and `positive_definite`: the diagonal of `GH` and `lam` are not negative, and the form of the
exact Gram matrix is at most `lam` plus the rounding. -/
private lemma trace_line (M : ArithModel) {k : ℕ} (g : Fin 3 → Fin k → Fin k → Float64Val)
    (G : Fin 3 → Fin k → Fin k → ℝ) (n1 n2 : ℕ) (n1p n2p : Fin 3 → ℕ)
    (hP : ∀ p, PartGram k (g p) (G p) (n1p p) (n2p p)) (hn1 : ∀ p, n1p p ≤ n1) (hn2 : ∑ p, n2p p + 3 ≤ n2)
    (hk : k ≤ 1000) (hN : ((n1 : ℝ) + n2 + 1) * u ≤ 52 / 10 ^ 12) (lam : Float64Val) (lamf : lam.IsFin)
    (GH : Fin k → Fin k → Float64Val) (hGH : GH = merge_parts.GH M g) (GHf : ∀ i j, (GH i j).IsFin)
    (piv : positive_definite.Pivots k (merge_parts.shifted M lam GH))
    (htr : 18 / 10 ^ 5 < ∑ i, (GH i i).val) :
    (∀ i, 0 ≤ (GH i i).val) ∧ 0 ≤ lam.val ∧ ∀ y : Fin k → ℝ, 0 ≤ ∑ i, ∑ j, y i * y j * ∑ p, G p i j ∧
      ∑ i, ∑ j, y i * y j * ∑ p, G p i j
        ≤ (∑ i, y i ^ 2) * (lam.val + 53 / 10 ^ 12 * ∑ i, (GH i i).val) := by
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have trH : 18 / 10 ^ 5 < ∑ i, (GH i i).val := htr
  set tH := ∑ i, (GH i i).val with htH
  have kpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    swap
    · exact h
    subst h
    rw [htH] at trH
    norm_num at trH
  have ghc := merge_parts.GH.contract M k g G n1 n2 n1p n2p hP hn1 hn2 hk hN (by rw [← hGH]; exact GHf)
    (by rw [← hGH]; exact htr)
  rw [← hGH] at ghc
  have GHnn : ∀ i, 0 ≤ (GH i i).val := by
    intro i
    have e := GH_entry M g (fun p => (hP p).fin) i i (by rw [← hGH]; exact GHf i i)
    have gnn : ∀ p, 0 ≤ (g p i i).val := fun p => ((hP p).gnn i).2 ((hP p).fin i i)
    have gs : 0 ≤ (merge_parts.gram_sum M g i i).val := by
      have f := e.1
      unfold merge_parts.gram_sum at f ⊢
      have f2 := add_rn_isFin_args M f
      have f1 := add_rn_isFin_args M f2.1
      have a := (add_low M f1.1 (by rw [val_float64Zero, zero_add]; exact gnn 0)).2
      have b := (add_low M f2.1 (add_nonneg a (gnn 1))).2
      exact (add_low M f (add_nonneg b (gnn 2))).2
    have a := (add_low M e.2.2.1 (add_nonneg gs gs)).2
    have f : (M.div_rn (M.add_rn (merge_parts.gram_sum M g i i) (merge_parts.gram_sum M g i i)) float64Two).IsFin := by
      have := GHf i i
      rw [hGH] at this
      exact this
    rw [hGH]
    change 0 ≤ (M.div_rn _ float64Two).val
    rw [div_rn_val M e.2.2.1 isFin_float64Two f, val_float64Two]
    exact rn_nonneg M (div_nonneg a (by norm_num))
  -- `positive_definite`
  have shifted : ∀ i j, merge_parts.shifted M lam GH i j = (if i = j then lam.val else 0) - (GH i j).val := by
    intro i j
    unfold merge_parts.shifted
    split_ifs with h
    · rw [h]
    have zf : (M.mul_rn lam float64Zero).IsFin := (mul_rn_isFin_iff M).2 ⟨lamf, isFin_float64Zero, by
      rw [val_float64Zero, mul_zero, rn_zero, abs_zero]; exact omegaMax_nonneg⟩
    have zv : (M.mul_rn lam float64Zero).val = 0 := by rw [mul_rn_val M zf, val_float64Zero, mul_zero, rn_zero]
    have gu : IsFloat64Unbounded (-(GH i j).val) := isFloat64Unbounded_neg (isFloat64Unbounded_val (GHf i j))
    have sf : (M.sub_rn (M.mul_rn lam float64Zero) (GH i j)).IsFin := by
      refine (sub_rn_isFin_iff M).2 ⟨zf, GHf i j, ?_⟩
      rw [zv, zero_sub, rn_of_unbounded M gu, abs_neg]
      exact abs_val_le_omegaMax (GHf i j)
    rw [sub_rn_val M sf, zv, zero_sub, rn_of_unbounded M gu]
  have pd : ∀ y : Fin k → ℝ, ∑ i, ∑ j, y i * y j * (GH i j).val ≤ lam.val * ∑ i, y i ^ 2 := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp
    have sym : ∀ i j, merge_parts.shifted M lam GH i j = merge_parts.shifted M lam GH j i := by
      intro i j
      rw [shifted, shifted, ghc.1 i j]
      by_cases h : i = j
      · rw [h]
      · rw [if_neg h, if_neg (Ne.symm h)]
    have h := positive_definite.contract k _ sym piv y hy
    have e : ∑ i, ∑ j, y i * merge_parts.shifted M lam GH i j * y j
        = lam.val * (∑ i, y i ^ 2) - ∑ i, ∑ j, y i * y j * (GH i j).val := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have d : ∑ j, y i * (if i = j then lam.val else 0) * y j = lam.val * y i ^ 2 := by
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl]; ring
        · intro j _ h; rw [if_neg (Ne.symm h)]; ring
        · simp
      rw [← d, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [shifted]; ring
    linarith
  have lam0 : 0 ≤ lam.val := by
    have h := pd (Pi.single ⟨0, kpos⟩ 1)
    rw [single_sum (fun a b => (GH a b).val), single_sq, mul_one] at h
    exact (GHnn _).trans h
  refine ⟨GHnn, lam0, fun y => ?_⟩
  have Q0 : 0 ≤ ∑ i, ∑ j, y i * y j * ∑ p, G p i j := by
    rw [← qsum_line G y]; exact Finset.sum_nonneg fun p _ => (hP p).psd y
  refine ⟨Q0, ?_⟩
  have h1 := ghc.2.2 y
  rw [← htH] at h1
  have e : ∑ i, ∑ j, y i * y j * ((∑ p, G p i j) - (GH i j).val)
      = (∑ i, ∑ j, y i * y j * ∑ p, G p i j) - ∑ i, ∑ j, y i * y j * (GH i j).val := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [e] at h1
  have h2 := (le_abs_self _).trans h1
  have h3 := pd y
  have e2 : (∑ i, y i ^ 2) * (lam.val + 53 / 10 ^ 12 * tH)
      = lam.val * (∑ i, y i ^ 2) + 53 / 10 ^ 12 * tH * ∑ i, y i ^ 2 := by ring
  linarith

private lemma D_line {k nm nc nK : ℕ} {mode : Fin nm → ℤ × ℤ} {IX : Fin nc → Fin nm → ℝ}
    {G : Fin 3 → Fin k → Fin k → ℝ} {tl r2 : Fin 3 → Float64Val} {E : Type} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {D P : Fin k → E} (F : Fields E (nK := nK) mode IX G tl r2 D P)
    (GQ0 : ∀ (p : Fin 3) (y : Fin k → ℝ), 0 ≤ ∑ i, ∑ j, y i * y j * G p i j) (y : Fin k → ℝ) :
    ‖∑ h, y h • D h‖ ≤ Real.sqrt (∑ i, ∑ j, y i * y j * ∑ p, G p i j)
      + Real.sqrt (∑ i, y i ^ 2) * Real.sqrt (∑ p, F.T p) := by
  have qsum := qsum_line G
  set TT := ∑ p, F.T p with hTT
  set Y := Real.sqrt (∑ i, y i ^ 2) with hY
  have Y0 : 0 ≤ Y := Real.sqrt_nonneg _
  have h1 : ‖∑ h, y h • D h‖ ≤ Real.sqrt (∑ p, F.Np p y ^ 2) := Real.le_sqrt_of_sq_le (F.parts y)
  have h2 : Real.sqrt (∑ p, F.Np p y ^ 2) ≤ Real.sqrt (∑ p,
      (Real.sqrt (∑ i, ∑ j, y i * y j * G p i j) + Y * Real.sqrt (F.T p)) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (F.Np_le p y).1 (F.Np_le p y).2 2)
  have h3 := minkowski Finset.univ (fun p => Real.sqrt (∑ i, ∑ j, y i * y j * G p i j))
    (fun p => Y * Real.sqrt (F.T p))
  have e1 : ∑ p, Real.sqrt (∑ i, ∑ j, y i * y j * G p i j) ^ 2 = ∑ i, ∑ j, y i * y j * ∑ p, G p i j := by
    rw [← qsum y]; exact Finset.sum_congr rfl fun p _ => Real.sq_sqrt (GQ0 p y)
  have e2 : ∑ p, (Y * Real.sqrt (F.T p)) ^ 2 = Y ^ 2 * TT := by
    rw [hTT, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (F.T_nonneg p)]
  rw [e1, e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Y0] at h3
  exact h1.trans (h2.trans h3)

private lemma P_line {k nm nc nK : ℕ} {mode : Fin nm → ℤ × ℤ} {IX : Fin nc → Fin nm → ℝ}
    {G : Fin 3 → Fin k → Fin k → ℝ} {tl r2 : Fin 3 → Float64Val} {E : Type} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {D P : Fin k → E} (F : Fields E (nK := nK) mode IX G tl r2 D P)
    (y : Fin k → ℝ) :
    ‖∑ h, y h • P h‖ ≤ Real.sqrt (∑ i, y i ^ 2)
      * (9700001 / 10 ^ 7 * Real.sqrt (∑ p, (r2 p).val) + 895 / 10 * (F.Lam / 10 ^ 266 + 1 / 10 ^ 150)) := by
  have r20 : ∀ p, 0 ≤ (r2 p).val := fun p => (F.r2_ge p).2.1
  set R := ∑ p, (r2 p).val with hR
  have R0 : 0 ≤ R := Finset.sum_nonneg fun p _ => r20 p
  set d0 := F.Lam / 10 ^ 266 + 1 / 10 ^ 150 with hd0
  have d00 : 0 ≤ d0 := add_nonneg (div_nonneg F.Lam_nonneg (by positivity)) (by positivity)
  refine le_trans (comb_le y P F.P_le) (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have h1 : Real.sqrt (∑ K, F.sK K ^ 2) ≤ Real.sqrt (∑ K, (97 / 100 * Real.sqrt (F.errK K) + d0) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun K _ => pow_le_pow_left₀ (F.sK_le K).1 (F.sK_le K).2 2)
  have h2 := minkowski Finset.univ (fun K => 97 / 100 * Real.sqrt (F.errK K)) (fun _ : Fin nK => d0)
  have sumerr : ∑ K, F.errK K ≤ (1 + 1 / 10 ^ 11) * R := by
    have e : ∑ K, F.errK K = ∑ p, ∑ K, (if F.partK K = p then F.errK K else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun K _ => by simp
    rw [e, hR, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => (F.r2_ge p).2.2
  have e1 : ∑ K, (97 / 100 * Real.sqrt (F.errK K)) ^ 2 = (97 / 100) ^ 2 * ∑ K, F.errK K := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ => by rw [mul_pow, Real.sq_sqrt (F.errK_nonneg K)]
  have a : Real.sqrt (∑ K, (97 / 100 * Real.sqrt (F.errK K)) ^ 2) ≤ 9700001 / 10 ^ 7 * Real.sqrt R := by
    rw [e1]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow (9700001 / 10 ^ 7 : ℝ), Real.sq_sqrt R0]
    refine (mul_le_mul_of_nonneg_left sumerr (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) R0
  have b : Real.sqrt (∑ _K : Fin nK, d0 ^ 2) ≤ 895 / 10 * d0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by norm_num) d00, ?_⟩
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : (nK : ℝ) ≤ 8000 := by exact_mod_cast F.nK_le
    exact this.trans (by norm_num)
  exact h1.trans (h2.trans (add_le_add a b))

/-- `ET`, line of the tail sum, and its root. -/
private lemma tail_line (M : ArithModel) {k nm nc nK : ℕ} {mode : Fin nm → ℤ × ℤ} {IX : Fin nc → Fin nm → ℝ}
    {G : Fin 3 → Fin k → Fin k → ℝ} {tl r2 : Fin 3 → Float64Val} {E : Type} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {D P : Fin k → E} (F : Fields E (nK := nK) mode IX G tl r2 D P)
    (tail : Float64Val) (htail : tail ∈ python_sum tl) (q_ET : ℚ) (hq_ET : q_ET ∈ _exact M tail) :
    tail.IsFin ∧ (1 - 13 * u) * ((1 - 1 / 10 ^ 3) * ∑ p, F.T p) ≤ tail.val ∧
      Real.sqrt (∑ p, F.T p) ≤ 1001 / 1000 * Real.sqrt (q_ET : ℝ) := by
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have three : ((3 : ℕ) : ℝ) + 10 ≤ 10000 := by norm_num
  set TT := ∑ p, F.T p with hTT
  have TT0 : 0 ≤ TT := Finset.sum_nonneg fun p _ => F.T_nonneg p
  have tl0 : ∀ p, 0 ≤ (tl p).val := fun p =>
    le_trans (mul_nonneg (by norm_num) (F.T_nonneg p)) (F.tl_ge p).2.1
  set L := ∑ p, (tl p).val with hL
  have L0 : 0 ≤ L := Finset.sum_nonneg fun p _ => tl0 p
  have LT : (1 - 1 / 10 ^ 3) * TT ≤ L := by
    rw [hTT, Finset.mul_sum]; exact Finset.sum_le_sum fun p _ => (F.tl_ge p).2.1
  have taill : tail.IsFin → (1 - 13 * u) * L ≤ tail.val ∧ 0 ≤ tail.val := by
    intro f
    have l := python_low htail f (fun _ => tl0) three
    refine ⟨le_trans (le_of_eq ?_) l.2.1, l.2.2⟩
    rw [hL]; norm_num
  have eT := exact_bounds M hq_ET (fun f => (taill f).2)
  have tailf := eT.1
  have rootTT : Real.sqrt TT ≤ 1001 / 1000 * Real.sqrt (q_ET : ℝ) := by
    have q0 := eT.2.2.1
    have Lz : L = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ L := by
      by_cases all : ∀ p, (tl p).val = 0
      · exact Or.inl (Finset.sum_eq_zero fun p _ => all p)
      obtain ⟨p, hp⟩ := not_forall.1 all
      exact Or.inr (((F.tl_ge p).2.2.resolve_left hp).trans
        (Finset.single_le_sum (fun p _ => tl0 p) (Finset.mem_univ p)))
    rcases Lz with z | big
    · have : TT = 0 := le_antisymm
        (le_of_mul_le_mul_left (LT.trans (z.le.trans (mul_zero _).ge)) (by norm_num)) TT0
      rw [this, Real.sqrt_zero]; positivity
    have h1 : (1 - 16 * u) * L ≤ (q_ET : ℝ) := by
      have h2 := eT.2.2.2.1
      have h3 := mul_le_mul_of_nonneg_left (taill tailf).1 hu0
      have h4 : etaMin ≤ u * L := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left big u0)
        unfold etaMin u
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h5 : (1 - 15 * u) * L ≤ (1 - u) * ((1 - 13 * u) * L) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) L0
      have : 0 ≤ u * L := mul_nonneg u0 L0
      linarith
    have h6 : TT ≤ (1001 / 1000) ^ 2 * (q_ET : ℝ) := by
      have h7 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left LT (show (0 : ℝ) ≤ 1 - 16 * u by unfold u; norm_num))
        (show (0 : ℝ) ≤ (1001 / 1000) ^ 2 by norm_num)
      have h8 : TT ≤ (1001 / 1000) ^ 2 * ((1 - 16 * u) * ((1 - 1 / 10 ^ 3) * TT)) := by
        rw [← mul_assoc, ← mul_assoc]
        exact le_mul_of_one_le_left TT0 (by unfold u; norm_num)
      exact h8.trans (h7.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt q0]
    exact h6
  have c13 : (0 : ℝ) ≤ 1 - 13 * u := by unfold u; norm_num
  exact ⟨tailf, le_trans (mul_le_mul_of_nonneg_left LT c13) (taill tailf).1, rootTT⟩

private lemma xi2_line (M : ArithModel) (r2 : Fin 3 → Float64Val) (r20 : ∀ p, 0 ≤ (r2 p).val) (xi2 : Float64Val)
    (hxi2 : xi2 ∈ python_sum r2) (q_R2 : ℚ) (hq_R2 : q_R2 ∈ _exact M xi2) :
    xi2.IsFin ∧ (1 - 13 * u) * (∑ p, (r2 p).val) ≤ xi2.val ∧
      9700001 / 10 ^ 7 * Real.sqrt (∑ p, (r2 p).val) ≤ Real.sqrt (q_R2 : ℝ) + 2 * (1 / 10 ^ 160) := by
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  set R := ∑ p, (r2 p).val with hR
  have R0 : 0 ≤ R := Finset.sum_nonneg fun p _ => r20 p
  have three : ((3 : ℕ) : ℝ) + 10 ≤ 10000 := by norm_num
  have xi2l : xi2.IsFin → (1 - 13 * u) * R ≤ xi2.val ∧ 0 ≤ xi2.val := by
    intro f
    have l := python_low hxi2 f (fun _ => r20) three
    refine ⟨le_trans (le_of_eq ?_) l.2.1, l.2.2⟩
    rw [hR]; norm_num
  have eR := exact_bounds M hq_R2 (fun f => (xi2l f).2)
  have xi2f := eR.1
  have rootR : 9700001 / 10 ^ 7 * Real.sqrt R ≤ Real.sqrt (q_R2 : ℝ) + 2 * (1 / 10 ^ 160) := by
    have q0 := eR.2.2.1
    have h0 : (1 - 15 * u) * R ≤ (q_R2 : ℝ) + etaMin := by
      have h1 := eR.2.2.2.1
      have h2 := mul_le_mul_of_nonneg_left (xi2l xi2f).1 hu0
      have h5 : (1 - 15 * u) * R ≤ (1 - u) * ((1 - 13 * u) * R) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) R0
      linarith
    have h1 : 9700001 / 10 ^ 7 * Real.sqrt R ≤ Real.sqrt ((q_R2 : ℝ) + etaMin) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt R0]
      exact le_trans (mul_le_mul_of_nonneg_right (by unfold u; norm_num) R0) h0
    have h3 := sqrt_sub ((q_R2 : ℝ) + etaMin) eta0
    rw [add_sub_cancel_right] at h3
    have h4 : Real.sqrt etaMin ≤ 1 / 10 ^ 160 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      refine eta_tiny.trans ?_
      rw [div_pow, one_pow, ← pow_mul]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have z : (0 : ℝ) ≤ 1 / 10 ^ 160 := by positivity
    linarith
  exact ⟨xi2f, (xi2l xi2f).1, rootR⟩

private lemma rx_line (r2 : Fin 3 → Float64Val) (r20 : ∀ p, 0 ≤ (r2 p).val) (xi2 rootXi2 : Float64Val)
    (xi2l : (1 - 13 * u) * (∑ p, (r2 p).val) ≤ xi2.val)
    (rx2 : xi2.IsFin ∧ 0 ≤ xi2.val ∧ (1 - 3 * u) * Real.sqrt xi2.val ≤ rootXi2.val ∧ 0 ≤ rootXi2.val) :
    971 / 1000 * Real.sqrt (∑ p, (r2 p).val) ≤ rootXi2.val := by
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  set R := ∑ p, (r2 p).val with hR
  have R0 : 0 ≤ R := Finset.sum_nonneg fun p _ => r20 p
  have h1 : (1 - 7 * u) * Real.sqrt R ≤ Real.sqrt xi2.val := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt R0]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ R0) xi2l
    unfold u; norm_num
  have c : (0 : ℝ) ≤ 1 - 3 * u := by unfold u; norm_num
  refine le_trans ?_ rx2.2.2.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 c)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (Real.sqrt_nonneg _)

/-- The first of the two bounds of `xi`: the Frobenius bound. -/
private lemma frob_line (M : ArithModel) {k nm nc nK : ℕ} {mode : Fin nm → ℤ × ℤ} {IX : Fin nc → Fin nm → ℝ}
    {G : Fin 3 → Fin k → Fin k → ℝ} {tl r2 : Fin 3 → Float64Val} {E : Type} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {D P : Fin k → E} (F : Fields E (nK := nK) mode IX G tl r2 D P)
    (hnc : nc ≤ 8000) (hnm : nm ≤ 208) (eX2 : Fin nc → Fin nm → Float64Val)
    (heX : ∀ q a, (eX2 q a).IsFin ∧ 0 ≤ IX q a ∧ IX q a ≤ (eX2 q a).val ∧
      ((eX2 q a).val = 0 ∨ 1 / 10 ^ 201 ≤ (eX2 q a).val))
    (r20 : ∀ p, 0 ≤ (r2 p).val) (xi2 rootXi2 : Float64Val) (hxi2 : xi2 ∈ python_sum r2) (xi2f : xi2.IsFin)
    (hrootXi2 : rootXi2 ∈ pow_half xi2) (rx2f : rootXi2.IsFin) (rx0 : 0 ≤ rootXi2.val)
    (dots : Fin nc → Float64Val) (hdots : ∀ i, dots i ∈ dot M (eX2 i) (both_signs mode)) (s : Float64Val)
    (hs : s ∈ torch.sum M dots) (rootF : Float64Val)
    (hrootF : rootF ∈ pow_half (M.mul_rn (M.mul_rn (M.mul_rn s (lit M 4)) (lit M Real.pi)) (UP M)))
    (mf0 : (M.add_rn rootF rootXi2).IsFin) :
    0 ≤ (M.add_rn rootF rootXi2).val ∧ ∀ y : Fin k → ℝ, ∃ a, ‖∑ h, y h • D h‖ ≤ Real.sqrt (∑ i, y i ^ 2) * a ∧ 0 ≤ a ∧
      (1 - 6 / 10 ^ 13) * (a + rootXi2.val) - 8 * (1 / 10 ^ 160) ≤ (M.add_rn rootF rootXi2).val ∧
      ((∀ p, (r2 p).val = 0) → (a = 0 ∧ (M.add_rn rootF rootXi2).val = 0) ∨ 1 / 10 ^ 101 ≤ a) := by
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have U := UP_spec M
  have U0 : 0 ≤ (UP M).val := le_trans (by positivity) U.2
  have U1 : 1 ≤ (UP M).val := le_trans (le_add_of_nonneg_right (by positivity)) U.2
  have m0 : ∀ a, 0 ≤ mult_of (mode a) := fun a => le_trans zero_le_one (both_signs_spec mode a).2.2
  have m1 : ∀ a, 1 ≤ mult_of (mode a) := fun a => (both_signs_spec mode a).2.2
  have zero_big : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ), (∀ i ∈ s, f i = 0 ∨ 1 / 10 ^ 201 ≤ f i) →
      ∑ i ∈ s, f i = 0 ∨ 1 / 10 ^ 201 ≤ ∑ i ∈ s, f i := by
    intro ι s f h
    have nn : ∀ i ∈ s, 0 ≤ f i := fun i hi => by
      rcases h i hi with c | c
      exacts [c.ge, le_trans (by positivity) c]
    by_cases all : ∀ i ∈ s, f i = 0
    · exact Or.inl (Finset.sum_eq_zero all)
    obtain ⟨i, hi⟩ := not_forall.1 all
    obtain ⟨hi, ne⟩ := Classical.not_imp.1 hi
    exact Or.inr (((h i hi).resolve_left ne).trans (Finset.single_le_sum nn hi))
  have term0 : ∀ (x : Float64Val), (x.val = 0 ∨ 1 / 10 ^ 201 ≤ x.val) → ∀ a,
      mult_of (mode a) * x.val = 0 ∨ 1 / 10 ^ 201 ≤ mult_of (mode a) * x.val := by
    intro x h a
    rcases h with h | h
    · exact Or.inl (by rw [h, mul_zero])
    · exact Or.inr (h.trans (le_mul_of_one_le_left (le_trans (by positivity) h) (m1 a)))
  set EX := ∑ q, ∑ a, mult_of (mode a) * (eX2 q a).val with hEX
  have z : (0 : ℝ) ≤ 1 / 10 ^ 160 := by positivity
  set m := M.add_rn rootF rootXi2 with h
  have mf : m.IsFin := mf0
  have m0' : 0 ≤ m.val := by
    have f := add_rn_isFin_args M (h ▸ mf)
    have rf := pow_half_low hrootF f.1
    have mv := (add_low M (h ▸ mf) (add_nonneg rf.2.2.2 rx0)).2
    rwa [← h] at mv
  refine ⟨m0', fun y => ?_⟩
  set Y := Real.sqrt (∑ i, y i ^ 2) with hY
  have Y0 : 0 ≤ Y := Real.sqrt_nonneg _
  have f := add_rn_isFin_args M (h ▸ mf)
  have rf := pow_half_low hrootF f.1
  have UPf := mul_rn_isFin_args M rf.1
  have four_f := mul_rn_isFin_args M UPf.1
  have sf := (mul_rn_isFin_args M four_f.1).1
  have dn : ∀ q a, 0 ≤ (eX2 q a).val := fun q a => le_trans (heX q a).2.1 (heX q a).2.2.1
  have dl : ∀ q, (dots q).IsFin → (1 - u) ^ nm * (∑ a, mult_of (mode a) * (eX2 q a).val) ≤ (dots q).val ∧
      0 ≤ (dots q).val := by
    intro q df
    have low := dot_low M (hdots q) df fun a => by
      have b := both_signs_spec mode a
      refine ⟨(heX q a).1, b.1, ?_⟩
      rw [b.2.1]
      rcases (heX q a).2.2.2 with c | c
      · exact Or.inl (by rw [c, zero_mul])
      · exact Or.inr ((tiny201.trans c).trans (le_mul_of_one_le_right (dn q a) b.2.2))
    have e : ∑ a, (eX2 q a).val * (both_signs mode a).val = ∑ a, mult_of (mode a) * (eX2 q a).val :=
      Finset.sum_congr rfl fun a _ => by rw [(both_signs_spec mode a).2.1, mul_comm]
    rw [e] at low
    exact ⟨low.1, le_trans (mul_nonneg (pow_nonneg hu0 _)
      (Finset.sum_nonneg fun a _ => mul_nonneg (m0 a) (dn q a))) low.1⟩
  have dnn : ∀ q, NonNegOrInf (dots q) := by
    intro q
    refine ⟨?_, fun df => (dl q df).2⟩
    have h := hdots q
    change IsMatmulRealResult M _ _ (dots q) ∨ (nm = 0 ∧ dots q = float64Zero) at h
    intro hn
    rcases h with ⟨t, perm, e⟩ | ⟨_, e⟩
    swap
    · rw [e] at hn; exact nonNegOrInf_zero.1 hn
    have nn : ∀ t : DotTree, (∀ x ∈ leafPairs t, NonNegOrInf x.1 ∧ NonNegOrInf x.2) →
        NonNegOrInf (t.evalRN M) := by
      intro t
      induction t with
      | prod a b =>
        intro h
        have := h (a, b) (by simp [leafPairs])
        exact nonNegOrInf_mul_rn M this.1 this.2
      | add t1 t2 i1 i2 =>
        intro h
        exact nonNegOrInf_add_rn M (i1 fun x hx => h x (by simp [leafPairs, hx]))
          (i2 fun x hx => h x (by simp [leafPairs, hx]))
      | fma a b t ih =>
        intro h
        have := h (a, b) (by simp [leafPairs])
        exact nonNegOrInf_fma_rn M this.1 this.2 (ih fun x hx => h x (by simp [leafPairs, hx]))
    have := nn t (fun x hx => by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hx)
      have b := both_signs_spec mode a
      exact ⟨nonNegOrInf_of_fin (heX q a).1 (dn q a),
        nonNegOrInf_of_fin b.1 (by rw [b.2.1]; exact m0 a)⟩)
    rw [← e] at this
    exact this.1 hn
  have sl := torch.sum_lower M hs dnn
  have ssum := sl.2 sf
  have s0 : 0 ≤ s.val := sl.1.2 sf
  have EX0 : 0 ≤ EX := Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => mul_nonneg (m0 a) (dn q a)
  have sEX : (1 - 8300 * u) * EX ≤ s.val := by
    have h1 : (1 - u) ^ (nc - 1) * ((1 - u) ^ nm * EX) ≤ s.val := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu0 _)) ssum.2
      rw [hEX, Finset.mul_sum]
      exact Finset.sum_le_sum fun q _ => (dl q (ssum.1 q)).1
    refine le_trans (mul_le_mul_of_nonneg_right ?_ EX0) (le_trans (le_of_eq (mul_assoc _ _ _)) h1)
    rw [← pow_add]
    have b := bernoulli_one_sub_u (nc - 1 + nm)
    refine le_trans ?_ b
    have h2 : ((nc - 1 + nm : ℕ) : ℝ) ≤ 8300 := by
      have : nc - 1 + nm ≤ 8300 := by omega
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right h2 u0
    linarith
  set A := Real.sqrt (4 * Real.pi * EX) with hA
  have pi0 := Real.pi_pos
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  have EXz : EX = 0 ∨ 1 / 10 ^ 201 ≤ EX :=
    zero_big _ _ fun q _ => zero_big _ _ fun a _ => term0 _ (heX q a).2.2.2 a
  refine ⟨A, ?_, A0, ?_, fun r2z => ?_⟩
  · refine comb_le y D (le_trans F.D_le (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (heX q a).2.2.1 (m0 a)
  swap
  · rcases EXz with hz | hz
    swap
    · refine Or.inr (Real.le_sqrt_of_sq_le ?_)
      have h1 : (1 / 10 ^ 101 : ℝ) ^ 2 ≤ 1 / 10 ^ 201 := by
        rw [div_pow, one_pow, ← pow_mul]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      refine h1.trans (hz.trans (le_mul_of_one_le_left EX0 ?_))
      have := Real.pi_gt_three
      linarith
    refine Or.inl ⟨by rw [hA, hz, mul_zero, Real.sqrt_zero], ?_⟩
    have ez : ∀ q a, (eX2 q a).val = 0 := fun q a => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => Finset.sum_nonneg fun a _ =>
        mul_nonneg (m0 a) (dn q a)).1 hz q (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (m0 a) (dn q a)).1 h1 a
        (Finset.mem_univ _)
      exact (mul_eq_zero.1 h2).resolve_left (ne_of_gt (lt_of_lt_of_le one_pos (m1 a)))
    have dz : ∀ q, (dots q).IsFin ∧ (dots q).val = 0 := fun q =>
      ⟨ssum.1 q, dot_zero M (hdots q) (ssum.1 q) fun a =>
        ⟨(heX q a).1, (both_signs_spec mode a).1, by rw [ez, zero_mul]⟩⟩
    have sz := holds.enclosures.err.sum_zero M hs dz
    have f := add_rn_isFin_args M (h ▸ mf)
    have rf := pow_half_low hrootF f.1
    have UPf := mul_rn_isFin_args M rf.1
    have four_f := mul_rn_isFin_args M UPf.1
    have m4z : (M.mul_rn s (lit M 4)).val = 0 := by rw [mul_rn_val M four_f.1, sz.2, zero_mul, rn_zero]
    have mpz : (M.mul_rn (M.mul_rn s (lit M 4)) (lit M Real.pi)).val = 0 := by
      rw [mul_rn_val M UPf.1, m4z, zero_mul, rn_zero]
    have wz : (M.mul_rn (M.mul_rn (M.mul_rn s (lit M 4)) (lit M Real.pi)) (UP M)).val = 0 := by
      rw [mul_rn_val M rf.1, mpz, zero_mul, rn_zero]
    have rFz : rootF.val = 0 := pow_half_zero hrootF f.1 wz
    have x2z : xi2.val = 0 := by
      obtain ⟨_, e⟩ := hxi2 xi2f
      have h1 := e fun i => r20 i
      rw [Finset.sum_eq_zero fun i _ => r2z i, mul_zero, sub_zero] at h1
      exact abs_nonpos_iff.1 h1
    have rxz : rootXi2.val = 0 := pow_half_zero hrootXi2 rx2f x2z
    have fm : (M.add_rn rootF rootXi2).IsFin := h ▸ mf
    rw [h, add_rn_val M fm, rFz, rxz, add_zero, rn_zero]
  have four : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
    have l := lit_ge M (x := 4) (by norm_num) (by norm_num)
    refine ⟨l.1, ?_⟩
    rw [l.2.1]
    have f4 : IsFloat64Unbounded 4 := by
      have := isFloat64Unbounded_zpow (e := 2) (by norm_num)
      norm_num at this
      exact this
    exact rn_of_unbounded M f4
  have Pi := lit_ge M (x := Real.pi) (le_trans (by norm_num) Real.pi_gt_three.le) (by linarith [Real.pi_lt_four])
  have Pi0 : 0 ≤ (lit M Real.pi).val := le_trans (mul_nonneg hu0 pi0.le) Pi.2.2
  have Pi4 : (lit M Real.pi).val ≤ 4 := by
    rw [Pi.2.1]
    have f4 : IsFloat64Unbounded 4 := by
      have := isFloat64Unbounded_zpow (e := 2) (by norm_num)
      norm_num at this
      exact this
    exact (rn_mono M (le_of_lt Real.pi_lt_four)).trans_eq (rn_of_unbounded M f4)
  have s40 := (mul_low M four_f.1 (by rw [four.2]; exact mul_nonneg s0 (by norm_num)))
  rw [four.2] at s40
  have w1 := (mul_low M UPf.1 (mul_nonneg s40.2 Pi0))
  have w2 := (mul_low M rf.1 (mul_nonneg w1.2 U0))
  have wlow : (1 - u) ^ 4 * (1 - 8300 * u) * (4 * Real.pi * EX) - 8 * etaMin
      ≤ (M.mul_rn (M.mul_rn (M.mul_rn s (lit M 4)) (lit M Real.pi)) (UP M)).val := by
    have c0 : (0 : ℝ) ≤ 1 - 8300 * u := by unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_right s40.1 Pi0
    have h4 := mul_le_mul_of_nonneg_left Pi4 (show 0 ≤ etaMin / 2 by linarith)
    have h5 : (1 - u) * ((1 - 8300 * u) * EX * 4) * ((1 - u) * Real.pi)
        ≤ (1 - u) * (s.val * 4) * (lit M Real.pi).val :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sEX (by norm_num)) hu0) Pi.2.2
        (mul_nonneg hu0 pi0.le) (mul_nonneg hu0 (mul_nonneg s0 (by norm_num)))
    have h6 : (1 - u) * ((1 - 8300 * u) * EX * 4) * ((1 - u) * Real.pi) - 2 * etaMin
        ≤ (M.mul_rn s (lit M 4)).val * (lit M Real.pi).val := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 hu0
    have h8 : (1 - u) * (2 * etaMin) ≤ 2 * etaMin := mul_le_of_le_one_left (by linarith) one_sub_u_le_one
    have h9 : (1 - u) * ((1 - u) * ((1 - 8300 * u) * EX * 4) * ((1 - u) * Real.pi)) - 3 * etaMin
        ≤ (M.mul_rn (M.mul_rn s (lit M 4)) (lit M Real.pi)).val := by linarith [w1.1]
    have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left U1 w1.2) hu0
    rw [mul_one] at h10
    have h11 := mul_le_mul_of_nonneg_left h9 hu0
    have h12 : (1 - u) * (3 * etaMin) ≤ 3 * etaMin := mul_le_of_le_one_left (by linarith) one_sub_u_le_one
    have e : (1 - u) ^ 4 * (1 - 8300 * u) * (4 * Real.pi * EX)
        = (1 - u) * ((1 - u) * ((1 - u) * ((1 - 8300 * u) * EX * 4) * ((1 - u) * Real.pi))) := by ring
    rw [e]
    linarith [w2.1]
  have low := (pow_half_of hrootF f.1 (fun _ _ => wlow)).1
  have sq : (1 - 4153 * u) * A ≤ Real.sqrt ((1 - u) ^ 4 * (1 - 8300 * u) * (4 * Real.pi * EX)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, hA, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by positivity)
  have rFge : (1 - 5 / 10 ^ 13) * A - 1 / 10 ^ 160 ≤ rootF.val := by
    refine le_trans (sub_le_sub_right ?_ _) low
    have c3 : (0 : ℝ) ≤ 1 - 3 * u := by unfold u; norm_num
    refine le_trans ?_ (mul_le_mul_of_nonneg_left sq c3)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) A0
  have mv := (add_low M (h ▸ mf) (add_nonneg rf.2.2.2 rx0)).1
  rw [← h] at mv
  have k1 : (0 : ℝ) ≤ 1 - 5 / 10 ^ 13 := by norm_num
  have k2 : (1 - 5 / 10 ^ 13) * (A + rootXi2.val) - 1 / 10 ^ 160 ≤ rootF.val + rootXi2.val := by
    have : (1 - 5 / 10 ^ 13) * rootXi2.val ≤ rootXi2.val := mul_le_of_le_one_left rx0 (by norm_num)
    rw [mul_add]; linarith
  have k3 := le_trans (mul_le_mul_of_nonneg_left k2 hu0) mv
  have k4 : (1 - 6 / 10 ^ 13) * (A + rootXi2.val) ≤ (1 - u) * ((1 - 5 / 10 ^ 13) * (A + rootXi2.val)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (add_nonneg A0 rx0)
  have k5 : (1 - u) * (1 / 10 ^ 160) ≤ 1 / 10 ^ 160 := mul_le_of_le_one_left z one_sub_u_le_one
  have e : (1 - u) * ((1 - 5 / 10 ^ 13) * (A + rootXi2.val) - 1 / 10 ^ 160)
      = (1 - u) * ((1 - 5 / 10 ^ 13) * (A + rootXi2.val)) - (1 - u) * (1 / 10 ^ 160) := by ring
  linarith

/-- The second of the two bounds of `xi`: the operator bound. -/
private lemma op_line (M : ArithModel) {k nm nc nK : ℕ} {mode : Fin nm → ℤ × ℤ} {IX : Fin nc → Fin nm → ℝ}
    {G : Fin 3 → Fin k → Fin k → ℝ} {tl r2 : Fin 3 → Float64Val} {E : Type} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {D P : Fin k → E} (F : Fields E (nK := nK) mode IX G tl r2 D P)
    (hk : k ≤ 1000) (GQ0 : ∀ (p : Fin 3) (y : Fin k → ℝ), 0 ≤ ∑ i, ∑ j, y i * y j * G p i j)
    (GH : Fin k → Fin k → Float64Val) (GHf : ∀ i j, (GH i j).IsFin) (GHnn : ∀ i, 0 ≤ (GH i i).val)
    (trH : 18 / 10 ^ 5 < ∑ i, (GH i i).val) (lam : Float64Val) (lam0 : 0 ≤ lam.val)
    (Qle : ∀ y : Fin k → ℝ, 0 ≤ ∑ i, ∑ j, y i * y j * ∑ p, G p i j ∧
      ∑ i, ∑ j, y i * y j * ∑ p, G p i j
        ≤ (∑ i, y i ^ 2) * (lam.val + 53 / 10 ^ 12 * ∑ i, (GH i i).val))
    (tail : Float64Val) (taill : (1 - 13 * u) * ((1 - 1 / 10 ^ 3) * ∑ p, F.T p) ≤ tail.val)
    (rootXi2 : Float64Val) (rx0 : 0 ≤ rootXi2.val) (tr : Float64Val) (htrm : tr ∈ torch.sum M fun i => GH i i)
    (rootL : Float64Val) (hrootL : rootL ∈ pow_half (M.add_rn lam (M.mul_rn (lit M (1 / 10 ^ 9)) tr)))
    (rootT : Float64Val) (hrootT : rootT ∈ pow_half tail)
    (mf0 : (M.add_rn (M.mul_rn (lit M (1001 / 1000)) (M.add_rn rootL rootT)) rootXi2).IsFin) :
    0 ≤ (M.add_rn (M.mul_rn (lit M (1001 / 1000)) (M.add_rn rootL rootT)) rootXi2).val ∧ ∀ y : Fin k → ℝ, ∃ a, ‖∑ h, y h • D h‖ ≤ Real.sqrt (∑ i, y i ^ 2) * a ∧ 0 ≤ a ∧
      (1 - 6 / 10 ^ 13) * (a + rootXi2.val) - 8 * (1 / 10 ^ 160) ≤ (M.add_rn (M.mul_rn (lit M (1001 / 1000)) (M.add_rn rootL rootT)) rootXi2).val ∧
      ((∀ p, (r2 p).val = 0) → (a = 0 ∧ (M.add_rn (M.mul_rn (lit M (1001 / 1000)) (M.add_rn rootL rootT)) rootXi2).val = 0) ∨ 1 / 10 ^ 101 ≤ a) := by
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have c13 : (0 : ℝ) ≤ 1 - 13 * u := by unfold u; norm_num
  have z : (0 : ℝ) ≤ 1 / 10 ^ 160 := by positivity
  have etau : etaMin ≤ 1 / 10 ^ 160 := eta_tiny.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have Dfield := D_line F GQ0
  set tH := ∑ i, (GH i i).val with htH
  set TT := ∑ p, F.T p with hTT
  have TT0 : 0 ≤ TT := Finset.sum_nonneg fun p _ => F.T_nonneg p
  set m := M.add_rn (M.mul_rn (lit M (1001 / 1000)) (M.add_rn rootL rootT)) rootXi2 with h
  have mf : m.IsFin := mf0
  have m0' : 0 ≤ m.val := by
    have f := add_rn_isFin_args M (h ▸ mf)
    have mm := mul_rn_isFin_args M f.1
    have ad := add_rn_isFin_args M mm.2
    have rL := pow_half_low hrootL ad.1
    have rT := pow_half_low hrootT ad.2
    have l1001 := lit_ge M (x := 1001 / 1000) (by norm_num) (by norm_num)
    have l0 : 0 ≤ (lit M (1001 / 1000)).val := le_trans (mul_nonneg hu0 (by norm_num)) l1001.2.2
    have ad1 := add_low M mm.2 (add_nonneg rL.2.2.2 rT.2.2.2)
    have pr := mul_low M f.1 (mul_nonneg l0 ad1.2)
    have mv := (add_low M (h ▸ mf) (add_nonneg pr.2 rx0)).2
    rwa [← h] at mv
  refine ⟨m0', fun y => ?_⟩
  set Y := Real.sqrt (∑ i, y i ^ 2) with hY
  have Y0 : 0 ≤ Y := Real.sqrt_nonneg _
  have f := add_rn_isFin_args M (h ▸ mf)
  have mm := mul_rn_isFin_args M f.1
  have ad := add_rn_isFin_args M mm.2
  have rL := pow_half_low hrootL ad.1
  have rT := pow_half_low hrootT ad.2
  set Q := ∑ i, ∑ j, y i * y j * ∑ p, G p i j with hQ
  set v := lam.val + 53 / 10 ^ 12 * tH with hv
  have tH0 : 0 ≤ tH := le_trans (by positivity) trH.le
  have v0 : 0 ≤ v := add_nonneg lam0 (mul_nonneg (by norm_num) tH0)
  have Qv : Real.sqrt Q ≤ Y * Real.sqrt v := by
    rw [hY, ← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt (Qle y).2
  set ST := Real.sqrt TT with hST
  have ST0 : 0 ≤ ST := Real.sqrt_nonneg _
  refine ⟨Real.sqrt v + ST, ?_, add_nonneg (Real.sqrt_nonneg _) ST0, ?_, fun _ => Or.inr ?_⟩
  · refine (Dfield y).trans ?_
    rw [mul_add]
    exact add_le_add Qv le_rfl
  swap
  · have h1 : (1 / 10 ^ 101 : ℝ) ≤ Real.sqrt v := by
      refine Real.le_sqrt_of_sq_le ?_
      have h2 : (1 / 10 ^ 101 : ℝ) ^ 2 ≤ 53 / 10 ^ 12 * (18 / 10 ^ 5) := by norm_num
      have h3 := mul_le_mul_of_nonneg_left trH.le (show (0 : ℝ) ≤ 53 / 10 ^ 12 by positivity)
      rw [hv]
      linarith
    exact h1.trans (le_add_of_nonneg_right ST0)
  have trf : tr.IsFin := by
    have a := add_rn_isFin_args M rL.1
    exact (mul_rn_isFin_args M a.2).2
  have trl := torch.sum_lower M htrm fun i => nonNegOrInf_of_fin (GHf i i) (GHnn i)
  have tr0 : 0 ≤ tr.val := trl.1.2 trf
  have trge : (1 - 1000 * u) * tH ≤ tr.val := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ tH0) (trl.2 trf).2
    refine le_trans ?_ (bernoulli_one_sub_u (k - 1))
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ 1000 := by exact_mod_cast le_trans (Nat.sub_le _ _) hk
    have := mul_le_mul_of_nonneg_right h2 u0
    linarith
  have l9 := lit_ge M (x := 1 / 10 ^ 9)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [div_le_iff₀ (by positivity)]; norm_num)
  have l90 : 0 ≤ (lit M (1 / 10 ^ 9)).val := le_trans (mul_nonneg hu0 (by positivity)) l9.2.2
  have arg : (1 - u) * v - 8 * etaMin
      ≤ (M.add_rn lam (M.mul_rn (lit M (1 / 10 ^ 9)) tr)).val := by
    have a := add_rn_isFin_args M rL.1
    have p := mul_low M a.2 (mul_nonneg l90 tr0)
    have q := (add_low M rL.1 (add_nonneg lam0 p.2)).1
    refine le_trans ?_ q
    have c : (0 : ℝ) ≤ 1 - 1000 * u := by unfold u; norm_num
    have h1 : (1 - u) * (1 / 10 ^ 9) * ((1 - 1000 * u) * tH) ≤ (lit M (1 / 10 ^ 9)).val * tr.val :=
      mul_le_mul l9.2.2 trge (mul_nonneg c tH0) l90
    have h2 := mul_le_mul_of_nonneg_left h1 hu0
    have h3 : 53 / 10 ^ 12 * tH ≤ (1 - u) * ((1 - u) * (1 / 10 ^ 9) * ((1 - 1000 * u) * tH)) := by
      have e : (1 - u) * ((1 - u) * (1 / 10 ^ 9) * ((1 - 1000 * u) * tH))
          = ((1 - u) * ((1 - u) * (1 / 10 ^ 9)) * (1 - 1000 * u)) * tH := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) tH0
    have h4 : v - etaMin / 2 ≤ lam.val + (M.mul_rn (lit M (1 / 10 ^ 9)) tr).val := by
      rw [hv]; linarith [p.1]
    have h5 := mul_le_mul_of_nonneg_left h4 hu0
    have h6 : (1 - u) * (etaMin / 2) ≤ 8 * etaMin := by
      have := mul_le_of_le_one_left (show 0 ≤ etaMin / 2 by linarith) one_sub_u_le_one
      linarith
    have e : (1 - u) * (v - etaMin / 2) = (1 - u) * v - (1 - u) * (etaMin / 2) := by ring
    linarith
  have rLge : (1 - 4 * u) * Real.sqrt v - 1 / 10 ^ 160 ≤ rootL.val := by
    have low := (pow_half_of hrootL ad.1 (fun _ _ => arg)).1
    refine le_trans (sub_le_sub_right ?_ _) low
    have h1 : (1 - u) * Real.sqrt v ≤ Real.sqrt ((1 - u) * v) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt v0, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hu0 one_sub_u_le_one) v0
    have c3 : (0 : ℝ) ≤ 1 - 3 * u := by unfold u; norm_num
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 c3)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (Real.sqrt_nonneg _)
  have rTge : 999499 / 10 ^ 6 * ST ≤ rootT.val := by
    have h1 : 9994998 / 10 ^ 7 * ST ≤ Real.sqrt tail.val := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, hST, Real.sq_sqrt TT0]
      have h2 := taill
      refine le_trans ?_ h2
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) TT0
    have c3 : (0 : ℝ) ≤ 1 - 3 * u := by unfold u; norm_num
    refine le_trans ?_ rT.2.2.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 c3)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) ST0
  have l1001 := lit_ge M (x := 1001 / 1000) (by norm_num) (by norm_num)
  have l0 : 0 ≤ (lit M (1001 / 1000)).val := le_trans (mul_nonneg hu0 (by norm_num)) l1001.2.2
  have ad1 := add_low M mm.2 (add_nonneg rL.2.2.2 rT.2.2.2)
  have pr := mul_low M f.1 (mul_nonneg l0 ad1.2)
  have mv := (add_low M (h ▸ mf) (add_nonneg pr.2 rx0)).1
  rw [← h] at mv
  have P1 : Real.sqrt v + ST - 4 * (1 / 10 ^ 160)
      ≤ (M.mul_rn (lit M (1001 / 1000)) (M.add_rn rootL rootT)).val := by
    have h1 : (1 - 4 * u) * Real.sqrt v + 999499 / 10 ^ 6 * ST - 1 / 10 ^ 160
        ≤ rootL.val + rootT.val := by linarith
    have h2 := le_trans (mul_le_mul_of_nonneg_left h1 hu0) ad1.1
    have h3 := mul_le_mul_of_nonneg_right l1001.2.2 ad1.2
    have h4 := le_trans (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (1 - u) * (1001 / 1000) from
      mul_nonneg hu0 (by norm_num))) h3
    have h5 := le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left h4 hu0) (etaMin / 2)) pr.1
    have k1 : Real.sqrt v ≤ (1 - u) * ((1 - u) * (1001 / 1000)) * ((1 - u) * (1 - 4 * u)) * Real.sqrt v :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) (by unfold u; norm_num)
    have k2 : ST ≤ (1 - u) * ((1 - u) * (1001 / 1000)) * ((1 - u) * (999499 / 10 ^ 6)) * ST :=
      le_mul_of_one_le_left ST0 (by unfold u; norm_num)
    have k3 : (1 - u) * ((1 - u) * (1001 / 1000)) * ((1 - u) * (1 / 10 ^ 160)) ≤ 2 * (1 / 10 ^ 160) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) z
    have e : (1 - u) * ((1 - u) * (1001 / 1000) *
          ((1 - u) * ((1 - 4 * u) * Real.sqrt v + 999499 / 10 ^ 6 * ST - 1 / 10 ^ 160)))
        = (1 - u) * ((1 - u) * (1001 / 1000)) * ((1 - u) * (1 - 4 * u)) * Real.sqrt v
          + (1 - u) * ((1 - u) * (1001 / 1000)) * ((1 - u) * (999499 / 10 ^ 6)) * ST
          - (1 - u) * ((1 - u) * (1001 / 1000)) * ((1 - u) * (1 / 10 ^ 160)) := by ring
    linarith
  have k2 : Real.sqrt v + ST + rootXi2.val - 4 * (1 / 10 ^ 160)
      ≤ (M.mul_rn (lit M (1001 / 1000)) (M.add_rn rootL rootT)).val + rootXi2.val := by linarith
  have k3 := le_trans (mul_le_mul_of_nonneg_left k2 hu0) mv
  have S0 : 0 ≤ Real.sqrt v + ST + rootXi2.val := add_nonneg (add_nonneg (Real.sqrt_nonneg _) ST0) rx0
  have k4 : (1 - 6 / 10 ^ 13) * (Real.sqrt v + ST + rootXi2.val)
      ≤ (1 - u) * (Real.sqrt v + ST + rootXi2.val) :=
    mul_le_mul_of_nonneg_right (by unfold u; norm_num) S0
  have k5 : (1 - u) * (4 * (1 / 10 ^ 160)) ≤ 8 * (1 / 10 ^ 160) := by
    have := mul_le_of_le_one_left (show (0 : ℝ) ≤ 4 * (1 / 10 ^ 160) by positivity) one_sub_u_le_one
    linarith
  have e : (1 - u) * (Real.sqrt v + ST + rootXi2.val - 4 * (1 / 10 ^ 160))
      = (1 - u) * (Real.sqrt v + ST + rootXi2.val) - (1 - u) * (4 * (1 / 10 ^ 160)) := by ring
  linarith

/-- `chi`: the last sum, with the factor `UP`, is at least `sqrt w0 * eps_Xi + eps_Xh`. -/
private lemma chi_line (M : ArithModel) (w0 : ℚ) (hw1 : 1 / 10 ^ 100 ≤ w0) (hw2 : w0 ≤ 39 / 50)
    (rootW : Float64Val) (hrootW : rootW ∈ pow_half (lit M ↑w0)) (m rX : Float64Val) (m0' : 0 ≤ m.val)
    (rXnn : 0 ≤ rX.val) (cols : rX.val ≠ 0 → 98 / 100 / 10 ^ 30 ≤ rX.val)
    (mbig : rX.val = 0 → m.val = 0 ∨ 1 / 10 ^ 102 ≤ m.val) (q_Xi q_Xh q_chi : ℚ)
    (hq_Xi : q_Xi ∈ _exact M (M.mul_rn m (UP M))) (hq_Xh : q_Xh ∈ _exact M rX)
    (hq_chi : q_chi ∈ _exact M (M.mul_rn (M.add_rn (M.mul_rn (M.mul_rn rootW (UP M)) (M.mul_rn m (UP M))) rX) (UP M))) :
    Real.sqrt (w0 : ℝ) * (q_Xi : ℝ) + (q_Xh : ℝ) ≤ (q_chi : ℝ) := by
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have U := UP_spec M
  have U0 : 0 ≤ (UP M).val := le_trans (by positivity) U.2
  have U1 : 1 ≤ (UP M).val := le_trans (le_add_of_nonneg_right (by positivity)) U.2
  have eXi := exact_bounds M hq_Xi (fun f => UPpos_line M m (fun _ => m0') f)
  have xif : (M.mul_rn m (UP M)).IsFin := (_exact.contract M _ _ hq_Xi).1
  set xi := M.mul_rn m (UP M) with hxi
  have xi0 : 0 ≤ xi.val := eXi.2.1
  have eXh := exact_bounds M hq_Xh (fun _ => rXnn)
  have rX0 : 0 ≤ rX.val := eXh.2.1
  have Xz : rX.val = 0 → q_Xh = 0 := fun z => (_exact.contract M _ _ hq_Xh).2.2.2.2 z
  have chif : (M.mul_rn (M.add_rn (M.mul_rn (M.mul_rn rootW (UP M)) xi) rX) (UP M)).IsFin :=
    (_exact.contract M _ _ hq_chi).1
  have c1 := mul_rn_isFin_args M chif
  have c2 := add_rn_isFin_args M c1.1
  have c3' := mul_rn_isFin_args M c2.1
  have c4 := mul_rn_isFin_args M c3'.1
  have rW := pow_half_low hrootW c4.1
  have w0R : (1 : ℝ) / 10 ^ 100 ≤ (w0 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hw1
    push_cast at h
    exact h
  have w1R : (w0 : ℝ) ≤ 39 / 50 := by
    have h := (Rat.cast_le (K := ℝ)).2 hw2
    push_cast at h
    exact h
  have lw := lit_ge M (x := (w0 : ℝ)) w0R (le_trans w1R (by norm_num))
  set SW := Real.sqrt (w0 : ℝ) with hSW
  have SW0 : 0 ≤ SW := Real.sqrt_nonneg _
  have SW1 : SW ≤ 1 := by
    rw [hSW]; exact Real.sqrt_le_iff.2 ⟨zero_le_one, le_trans w1R (by norm_num)⟩
  have SWbig : 1 / 10 ^ 50 ≤ SW := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) w0R)
    rw [div_pow, one_pow, ← pow_mul]
  have rWge : (1 - 4 * u) * SW ≤ rootW.val := by
    have h1 : (1 - u) * SW ≤ Real.sqrt (lit M (w0 : ℝ)).val := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ lw.2.2)
      rw [mul_pow, hSW, Real.sq_sqrt (le_trans (by positivity) w0R), sq]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hu0 one_sub_u_le_one) (le_trans (by positivity) w0R)
    have c : (0 : ℝ) ≤ 1 - 3 * u := by unfold u; norm_num
    refine le_trans ?_ rW.2.2.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 c)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) SW0
  have PW : (1 + 4 / 10 ^ 13) * SW ≤ (M.mul_rn rootW (UP M)).val ∧ 0 ≤ (M.mul_rn rootW (UP M)).val := by
    have k : (0 : ℝ) ≤ 1 - 4 * u := by unfold u; norm_num
    have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ rootW.val * (UP M).val := by
      refine le_trans ?_ (le_mul_of_one_le_right rW.2.2.2 U1)
      refine le_trans ?_ rWge
      have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - 4 * u) * (1 / 10 ^ 50) := by
        refine le_trans tiny201 ?_
        have h2 : (1 : ℝ) / 10 ^ 201 ≤ 1 / 2 * (1 / 10 ^ 50) := by
          rw [one_div_mul_one_div]
          refine one_div_le_one_div_of_le (by positivity) ?_
          rw [show (201 : ℕ) = 1 + 200 from rfl, pow_add, pow_one]
          exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)
            (by norm_num)
        exact h2.trans (mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by positivity))
      exact h1.trans (mul_le_mul_of_nonneg_left SWbig k)
    rw [mul_rn_val M c3'.1]
    refine ⟨?_, rn_nonneg M (mul_nonneg rW.2.2.2 U0)⟩
    refine le_trans ?_ (rn_ge_of_normal M big)
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul rWge U.2 (by positivity) rW.2.2.2) hu0
    refine le_trans ?_ h3
    have e : (1 - u) * ((1 - 4 * u) * SW * (1 + 9998 / 10 ^ 16))
        = ((1 - u) * (1 - 4 * u) * (1 + 9998 / 10 ^ 16)) * SW := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) SW0
  have CHI : SW * (q_Xi : ℝ) + (q_Xh : ℝ) ≤ (q_chi : ℝ) := by
    have Bz : SW * xi.val + rX.val = 0 ∨ 1 / 10 ^ 155 ≤ SW * xi.val + rX.val := by
      rcases eq_or_ne rX.val 0 with z | ne
      swap
      · refine Or.inr (le_trans ?_ (le_add_of_nonneg_left (mul_nonneg SW0 xi0)))
        exact le_trans (by norm_num) (cols ne)
      rcases mbig z with h | h
      · have xz : xi.val = 0 := by
          rw [hxi, mul_rn_val M xif, h, zero_mul, rn_zero]
        exact Or.inl (by rw [xz, z, mul_zero, add_zero])
      · refine Or.inr ?_
        rw [z, add_zero]
        have p : (1 - u) * (m.val * (UP M).val) - etaMin / 2 ≤ xi.val := (mul_low M xif (mul_nonneg m0' U0)).1
        have h1 : (1 / 10 ^ 103 : ℝ) ≤ xi.val := by
          have h2 := le_trans h (le_mul_of_one_le_right m0' U1)
          have h3 := mul_le_mul_of_nonneg_left h2 hu0
          have h4 : (1 / 10 ^ 103 : ℝ) ≤ (1 - u) * (1 / 10 ^ 102) - 1 / 10 ^ 200 / 2 := by unfold u; norm_num
          linarith [eta200]
        refine le_trans ?_ (mul_le_mul SWbig h1 (by positivity) SW0)
        rw [one_div_mul_one_div, ← pow_add]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have p1 := mul_low M c2.1 (mul_nonneg PW.2 xi0)
    have p2 := add_low M c1.1 (add_nonneg p1.2 rX0)
    have p3 := mul_low M chif (mul_nonneg p2.2 U0)
    have eC := exact_bounds M hq_chi (fun _ => p3.2)
    set B := SW * xi.val + rX.val with hB
    have B0 : 0 ≤ B := add_nonneg (mul_nonneg SW0 xi0) rX0
    rcases Bz with Bz | Bz
    · have s0 := mul_nonneg SW0 xi0
      have rz : rX.val = 0 := by linarith
      have sz : SW * xi.val = 0 := by linarith
      have xz : xi.val = 0 :=
        (mul_eq_zero.1 sz).resolve_left (ne_of_gt (lt_of_lt_of_le (by positivity) SWbig))
      have qz : q_Xi = 0 := (_exact.contract M _ _ hq_Xi).2.2.2.2 xz
      rw [qz, Xz rz, Rat.cast_zero, mul_zero, add_zero]
      exact eC.2.2.1
    have a1 : (1 + 4 / 10 ^ 13) * SW * xi.val ≤ (M.mul_rn rootW (UP M)).val * xi.val :=
      mul_le_mul_of_nonneg_right PW.1 xi0
    have a2 : (1 - u) * B - etaMin / 2
        ≤ (M.mul_rn (M.mul_rn rootW (UP M)) xi).val + rX.val := by
      have h1 := mul_le_mul_of_nonneg_left a1 hu0
      have h2 : (1 - u) * (SW * xi.val) ≤ (1 - u) * ((1 + 4 / 10 ^ 13) * SW * xi.val) := by
        refine mul_le_mul_of_nonneg_left ?_ hu0
        rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg SW0 xi0) (by norm_num)
      have h3 : (1 - u) * rX.val ≤ rX.val := mul_le_of_le_one_left rX0 one_sub_u_le_one
      have e : (1 - u) * B = (1 - u) * (SW * xi.val) + (1 - u) * rX.val := by rw [hB]; ring
      linarith [p1.1]
    have a3 : (1 - u) * ((1 - u) * B - etaMin / 2)
        ≤ (M.add_rn (M.mul_rn (M.mul_rn rootW (UP M)) xi) rX).val :=
      le_trans (mul_le_mul_of_nonneg_left a2 hu0) p2.1
    have a4 : (1 - u) * ((M.add_rn (M.mul_rn (M.mul_rn rootW (UP M)) xi) rX).val * (1 + 9998 / 10 ^ 16))
        - etaMin / 2 ≤ (M.mul_rn (M.add_rn (M.mul_rn (M.mul_rn rootW (UP M)) xi) rX) (UP M)).val :=
      le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left U.2 p2.2) hu0) _) p3.1
    have a5 := le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a3
        (show (0 : ℝ) ≤ 1 + 9998 / 10 ^ 16 by positivity)) hu0) _) a4) hu0) _) eC.2.2.2.1
    have b1 : SW * (q_Xi : ℝ) ≤ SW * ((1 + u) * xi.val) + etaMin / 2 := by
      have h1 := mul_le_mul_of_nonneg_left eXi.2.2.2.2 SW0
      have h2 := mul_le_of_le_one_left (show 0 ≤ etaMin / 2 by linarith) SW1
      have e : SW * ((1 + u) * xi.val + etaMin / 2) = SW * ((1 + u) * xi.val) + SW * (etaMin / 2) := by ring
      linarith
    have b2 := eXh.2.2.2.2
    have b3 : SW * (q_Xi : ℝ) + (q_Xh : ℝ) ≤ (1 + u) * B + etaMin := by
      have e : (1 + u) * B = SW * ((1 + u) * xi.val) + (1 + u) * rX.val := by rw [hB]; ring
      linarith
    have k : (1 + u) * B + 8 * etaMin
        ≤ (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * B) * (1 + 9998 / 10 ^ 16))) := by
      have e : (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * B) * (1 + 9998 / 10 ^ 16)))
          = ((1 - u) ^ 4 * (1 + 9998 / 10 ^ 16)) * B := by ring
      rw [e]
      have h1 : (1 + u) + 4 / 10 ^ 13 ≤ (1 - u) ^ 4 * (1 + 9998 / 10 ^ 16) := by unfold u; norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 B0
      have h3 : 8 * etaMin ≤ 4 / 10 ^ 13 * B := by
        have h6 : 8 * (1 / 10 ^ 200 : ℝ) ≤ 4 / 10 ^ 13 * (1 / 10 ^ 155) := by norm_num
        have h7 := mul_le_mul_of_nonneg_left Bz (show (0 : ℝ) ≤ 4 / 10 ^ 13 by positivity)
        linarith [eta200]
      linarith
    have e : (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * B - etaMin / 2) * (1 + 9998 / 10 ^ 16)) - etaMin / 2)
          - etaMin / 2
        = (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * B) * (1 + 9998 / 10 ^ 16)))
          - (1 - u) * ((1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16))) * (etaMin / 2)
          - (1 - u) * (etaMin / 2) - etaMin / 2 := by ring
    have d1 : (1 - u) * ((1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16))) ≤ 2 := by unfold u; norm_num
    have h1 := mul_le_mul_of_nonneg_right d1 (show 0 ≤ etaMin / 2 by linarith)
    have h2 := mul_le_of_le_one_left (show 0 ≤ etaMin / 2 by linarith) one_sub_u_le_one
    linarith
  exact CHI

/-- The two bounds of the fields of the step. -/
private lemma fields_line (M : ArithModel) {k nm nc nK : ℕ} {mode : Fin nm → ℤ × ℤ} {IX : Fin nc → Fin nm → ℝ}
    {G : Fin 3 → Fin k → Fin k → ℝ} {tl r2 : Fin 3 → Float64Val} {E : Type} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {D P : Fin k → E} (F : Fields E (nK := nK) mode IX G tl r2 D P)
    (rX m rootXi2 : Float64Val) (m0' : 0 ≤ m.val) (rx0 : 0 ≤ rootXi2.val)
    (rx2ge : 971 / 1000 * Real.sqrt (∑ p, (r2 p).val) ≤ rootXi2.val) (q_Xi q_ET q_R2 : ℚ)
    (hq_Xi : q_Xi ∈ _exact M (M.mul_rn m (UP M)))
    (rootR : 9700001 / 10 ^ 7 * Real.sqrt (∑ p, (r2 p).val) ≤ Real.sqrt (q_R2 : ℝ) + 2 * (1 / 10 ^ 160))
    (rootTT : Real.sqrt (∑ p, F.T p) ≤ 1001 / 1000 * Real.sqrt (q_ET : ℝ))
    (GQ0 : ∀ (p : Fin 3) (y : Fin k → ℝ), 0 ≤ ∑ i, ∑ j, y i * y j * G p i j)
    (nocol : rX.val = 0 → nK = 0 ∧ ∀ p, (r2 p).val = 0)
    (m_low : ∀ y : Fin k → ℝ, ∃ a, ‖∑ h, y h • D h‖ ≤ Real.sqrt (∑ i, y i ^ 2) * a ∧ 0 ≤ a ∧
      (1 - 6 / 10 ^ 13) * (a + rootXi2.val) - 8 * (1 / 10 ^ 160) ≤ m.val ∧
      ((∀ p, (r2 p).val = 0) → (a = 0 ∧ m.val = 0) ∨ 1 / 10 ^ 101 ≤ a)) :
    (∀ y : Fin k → ℝ, ‖∑ h, y h • (D h + P h)‖ ≤
      Real.sqrt (∑ i, y i ^ 2) * ((q_Xi : ℝ)
        + if rX.val = 0 then 0 else 90 * (F.Lam / 10 ^ 266 + 1 / 10 ^ 150))) ∧
    (∀ y : Fin k → ℝ, ‖∑ h, y h • (D h + P h)‖ ≤
      1001 / 1000 * (Real.sqrt (∑ i, ∑ j, y i * y j * ∑ p, G p i j)
          + Real.sqrt (∑ i, y i ^ 2) * Real.sqrt (q_ET : ℝ))
        + Real.sqrt (∑ i, y i ^ 2) * Real.sqrt (q_R2 : ℝ)
        + Real.sqrt (∑ i, y i ^ 2)
          * (if rX.val = 0 then 0 else 90 * (F.Lam / 10 ^ 266 + 1 / 10 ^ 150))) := by
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have U := UP_spec M
  have U0 : 0 ≤ (UP M).val := le_trans (by positivity) U.2
  have U1 : 1 ≤ (UP M).val := le_trans (le_add_of_nonneg_right (by positivity)) U.2
  have r20 : ∀ p, 0 ≤ (r2 p).val := fun p => (F.r2_ge p).2.1
  have eXi := exact_bounds M hq_Xi (fun f => UPpos_line M m (fun _ => m0') f)
  have xif : (M.mul_rn m (UP M)).IsFin := (_exact.contract M _ _ hq_Xi).1
  set xi := M.mul_rn m (UP M) with hxi
  have Dfield := D_line F GQ0
  have Pfield := P_line F
  set TT := ∑ p, F.T p with hTT
  set R := ∑ p, (r2 p).val with hR
  set d0 := F.Lam / 10 ^ 266 + 1 / 10 ^ 150 with hd0
  have d0ge : 1 / 10 ^ 150 ≤ d0 := le_add_of_nonneg_left (div_nonneg F.Lam_nonneg (by positivity))
  have d00 : 0 ≤ d0 := le_trans (by positivity) d0ge
  have join : ∀ y : Fin k → ℝ, ‖∑ h, y h • (D h + P h)‖ ≤ ‖∑ h, y h • D h‖ + ‖∑ h, y h • P h‖ := by
    intro y
    have e : ∑ h, y h • (D h + P h) = (∑ h, y h • D h) + ∑ h, y h • P h := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun h _ => smul_add _ _ _
    rw [e]; exact norm_add_le _ _
  have tau : ∀ t : ℝ, t ≤ 20 * (1 / 10 ^ 160) → t ≤ 1 / 10 * d0 := by
    intro t ht
    have h1 : 20 * (1 / 10 ^ 160 : ℝ) ≤ 1 / 10 * (1 / 10 ^ 150) := by
      rw [show (160 : ℕ) = 150 + 10 from rfl, pow_add]
      have e : (20 : ℝ) * (1 / (10 ^ 150 * 10 ^ 10)) = (20 / 10 ^ 10) * (1 / 10 ^ 150) := by
        generalize (10 : ℝ) ^ 150 = B
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact ht.trans (h1.trans (mul_le_mul_of_nonneg_left d0ge (by norm_num)))
  have etau : etaMin ≤ 1 / 10 ^ 160 := eta_tiny.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have Pzero : rX.val = 0 → ∀ y : Fin k → ℝ, ‖∑ h, y h • P h‖ = 0 := by
    intro z y
    refine le_antisymm (le_trans (comb_le y P F.P_le) (le_of_eq ?_)) (norm_nonneg _)
    have : ∑ K, F.sK K ^ 2 = 0 := Finset.sum_eq_zero fun K _ => by
      have h1 := K.isLt
      have h2 := (nocol z).1
      exact absurd h1 (by omega)
    rw [this, Real.sqrt_zero, mul_zero]
  have xiq : ∀ a : ℝ, 0 ≤ a → (1 - 6 / 10 ^ 13) * (a + rootXi2.val) - 8 * (1 / 10 ^ 160) ≤ m.val →
      (1 + 3 / 10 ^ 13) * (a + rootXi2.val) - (16 * (1 / 10 ^ 160) + 2 * etaMin) ≤ (q_Xi : ℝ) := by
    intro a a0 mlow
    have rx0 := rx0
    have S0 : 0 ≤ a + rootXi2.val := add_nonneg a0 rx0
    have z : (0 : ℝ) ≤ 1 / 10 ^ 160 := by positivity
    have p1 : (1 - u) * (m.val * (UP M).val) - etaMin / 2 ≤ xi.val := (mul_low M xif (mul_nonneg m0' U0)).1
    have p2 : (1 - u) * (m.val * (1 + 9998 / 10 ^ 16)) - etaMin / 2 ≤ xi.val :=
      le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left U.2 m0') hu0) _) p1
    have p3 := le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left p2 hu0) _) eXi.2.2.2.1
    have p4 := mul_le_mul_of_nonneg_left mlow (show (0 : ℝ) ≤ (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) from
      mul_nonneg hu0 (mul_nonneg hu0 (by positivity)))
    have k1 : (1 + 3 / 10 ^ 13) * (a + rootXi2.val)
        ≤ (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) * (1 - 6 / 10 ^ 13) * (a + rootXi2.val) :=
      mul_le_mul_of_nonneg_right (by unfold u; norm_num) S0
    have k2 : (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) * (8 * (1 / 10 ^ 160)) ≤ 16 * (1 / 10 ^ 160) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) z
    have eta1 : 0 ≤ etaMin / 2 := by linarith
    have k3 : (1 - u) * (etaMin / 2) ≤ etaMin := by
      have := mul_le_of_le_one_left eta1 one_sub_u_le_one
      linarith
    have e1 : (1 - u) * ((1 - u) * (m.val * (1 + 9998 / 10 ^ 16)) - etaMin / 2) - etaMin / 2
        = (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) * m.val - (1 - u) * (etaMin / 2) - etaMin / 2 := by ring
    have e2 : (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16))
          * ((1 - 6 / 10 ^ 13) * (a + rootXi2.val) - 8 * (1 / 10 ^ 160))
        = (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) * (1 - 6 / 10 ^ 13) * (a + rootXi2.val)
          - (1 - u) * ((1 - u) * (1 + 9998 / 10 ^ 16)) * (8 * (1 / 10 ^ 160)) := by ring
    linarith
  have first : ∀ y : Fin k → ℝ, ‖∑ h, y h • (D h + P h)‖ ≤
      Real.sqrt (∑ i, y i ^ 2) * ((q_Xi : ℝ) + if rX.val = 0 then 0 else 90 * d0) := by
    intro y
    set Y := Real.sqrt (∑ i, y i ^ 2) with hY
    have Y0 : 0 ≤ Y := Real.sqrt_nonneg _
    obtain ⟨a, Da, a0, mlow, zc⟩ := m_low y
    have q := xiq a a0 mlow
    have rx0 := rx0
    have S0 : 0 ≤ a + rootXi2.val := add_nonneg a0 rx0
    rcases eq_or_ne rX.val 0 with z | ne
    · rw [if_pos z, add_zero]
      refine (join y).trans (le_trans (add_le_add Da (Pzero z y).le) ?_)
      rw [add_zero]
      refine mul_le_mul_of_nonneg_left ?_ Y0
      rcases zc (nocol z).2 with h | h
      · rw [h.1]; exact eXi.2.2.1
      have h1 : (1 + 3 / 10 ^ 13) * a ≤ (1 + 3 / 10 ^ 13) * (a + rootXi2.val) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right rx0) (by positivity)
      have h2 : 16 * (1 / 10 ^ 160 : ℝ) + 2 * etaMin ≤ 3 / 10 ^ 13 * (1 / 10 ^ 101) := by
        have a1 : 16 * (1 / 10 ^ 160 : ℝ) + 2 * (1 / 10 ^ 200) ≤ 3 / 10 ^ 13 * (1 / 10 ^ 101) := by norm_num
        linarith [eta200]
      have h3 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 3 / 10 ^ 13 by positivity)
      linarith
    · rw [if_neg ne]
      refine (join y).trans (le_trans (add_le_add Da (Pfield y)) ?_)
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ Y0
      have rR : 9700001 / 10 ^ 7 * Real.sqrt R ≤ rootXi2.val :=
        le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) rx2ge
      have k1 : a + rootXi2.val ≤ (1 + 3 / 10 ^ 13) * (a + rootXi2.val) := le_mul_of_one_le_left S0 (by norm_num)
      have tt := tau (16 * (1 / 10 ^ 160) + 2 * etaMin) (by linarith [etau])
      linarith
  have second : ∀ y : Fin k → ℝ, ‖∑ h, y h • (D h + P h)‖ ≤
      1001 / 1000 * (Real.sqrt (∑ i, ∑ j, y i * y j * ∑ p, G p i j)
          + Real.sqrt (∑ i, y i ^ 2) * Real.sqrt (q_ET : ℝ))
        + Real.sqrt (∑ i, y i ^ 2) * Real.sqrt (q_R2 : ℝ)
        + Real.sqrt (∑ i, y i ^ 2) * (if rX.val = 0 then 0 else 90 * d0) := by
    intro y
    set Y := Real.sqrt (∑ i, y i ^ 2) with hY
    have Y0 : 0 ≤ Y := Real.sqrt_nonneg _
    set SQ := Real.sqrt (∑ i, ∑ j, y i * y j * ∑ p, G p i j) with hSQ
    have SQ0 : 0 ≤ SQ := Real.sqrt_nonneg _
    have h2 := mul_le_mul_of_nonneg_left rootTT Y0
    have h5 : SQ ≤ 1001 / 1000 * SQ := le_mul_of_one_le_left SQ0 (by norm_num)
    have e1 : Y * (1001 / 1000 * Real.sqrt (q_ET : ℝ)) = 1001 / 1000 * (Y * Real.sqrt (q_ET : ℝ)) := by ring
    have e4 : 1001 / 1000 * (SQ + Y * Real.sqrt (q_ET : ℝ))
        = 1001 / 1000 * SQ + 1001 / 1000 * (Y * Real.sqrt (q_ET : ℝ)) := by ring
    rcases eq_or_ne rX.val 0 with z | ne
    · rw [if_pos z, mul_zero, add_zero]
      have h1 := (join y).trans (add_le_add (Dfield y) (Pzero z y).le)
      rw [← hY, ← hSQ, add_zero] at h1
      have : 0 ≤ Y * Real.sqrt (q_R2 : ℝ) := mul_nonneg Y0 (Real.sqrt_nonneg _)
      linarith
    · rw [if_neg ne]
      have h1 := (join y).trans (add_le_add (Dfield y) (Pfield y))
      rw [← hY, ← hSQ] at h1
      have d01 : 0 ≤ d0 := d00
      have h3 : 9700001 / 10 ^ 7 * Real.sqrt R + 895 / 10 * d0 ≤ Real.sqrt (q_R2 : ℝ) + 898 / 10 * d0 := by
        have zz : (0 : ℝ) ≤ 1 / 10 ^ 160 := by positivity
        have := tau (2 * (1 / 10 ^ 160)) (by linarith)
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 Y0
      have h6 := mul_le_mul_of_nonneg_left (show 898 / 10 * d0 ≤ 90 * d0 by linarith) Y0
      have e2 : Y * (Real.sqrt (q_R2 : ℝ) + 898 / 10 * d0) = Y * Real.sqrt (q_R2 : ℝ) + Y * (898 / 10 * d0) := by
        ring
      linarith
  exact ⟨first, second⟩

theorem merge_parts.contract : merge_parts.Contract := by
  intro M k nm nc ncX nK mode eb2 eX2 J g n1 n2 tl r2 rX w0 Ib IX G n1p n2p rho E _ _ D P F hnc hncX hk hlen heb
    heX hP hn1 hn2 hN htr hcase hw1 hw2 out hout
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have U := UP_spec M
  have U0 : 0 ≤ (UP M).val := le_trans (by positivity) U.2
  have U1 : 1 ≤ (UP M).val := le_trans (le_add_of_nonneg_right (by positivity)) U.2
  have rXnn : 0 ≤ rX.val := by
    rcases hcase with ⟨rho0, h⟩ | ⟨_, h, _⟩
    · exact le_trans (mul_nonneg (by norm_num) (add_nonneg rho0 (by positivity))) h
    · exact h.ge
  have cols : rX.val ≠ 0 → 0 ≤ rho ∧ (1 + 9 / 10 ^ 10) * (rho + 98 / 100 / 10 ^ 30) ≤ rX.val := fun ne =>
    hcase.resolve_right fun h => ne h.2.1
  have nocol : rX.val = 0 → nK = 0 ∧ ∀ p, (r2 p).val = 0 := by
    intro z
    rcases hcase with ⟨rho0, h⟩ | ⟨h1, _, h2⟩
    · exfalso
      have : (0 : ℝ) < (1 + 9 / 10 ^ 10) * (rho + 98 / 100 / 10 ^ 30) :=
        mul_pos (by norm_num) (add_pos_of_nonneg_of_pos rho0 (by positivity))
      linarith
    · exact ⟨h1, h2⟩
  rw [merge_parts_def] at hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨errors, herr, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨_, _, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨tail, htail, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨xi2, hxi2, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨z, _, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨_, hreq, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨dots, hdots, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨s, hs, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨rootF, hrootF, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨rootXi2, hrootXi2, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨tr, htrm, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨rootL, hrootL, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨rootT, hrootT, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨rootW, hrootW, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨sum_eb, hsum_eb, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨sum_eX, hsum_eX, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨rootB, hrootB, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨rootEl, hrootEl, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨q_b, hq_b, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨q_l, hq_l, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨q_Xi, hq_Xi, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨q_Xh, hq_Xh, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨q_chi, hq_chi, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨q_ET, hq_ET, hout⟩ := hout
  try dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨q_R2, hq_R2, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  subst hout
  rw [Prog.mem_require] at hreq
  obtain ⟨lamf, GHf, piv⟩ := hreq
  -- page, step 1: `tr GH > 1.8e-4`, so some `gram` is not 0, so a block was added
  have hnm : 2400 * nm ≤ n1 := by
    refine hlen ?_
    by_contra hz
    have zero : ∀ p i j, (g p i j).val = 0 := fun p i j => by
      by_contra h
      exact hz ⟨p, i, j, h⟩
    have each : ∀ i : Fin k, (merge_parts.GH M g i i).val ≤ 1 / 10 ^ 200 := fun i => by
      have h := (GH_entry M g (fun p => (hP p).fin) i i (GHf i i)).2.2.2
      simp only [zero, abs_zero, Finset.sum_const_zero, add_zero, zero_div, mul_zero, zero_add, sub_zero] at h
      refine (le_abs_self _).trans (h.trans (le_trans ?_ eta200))
      have := etaMin_pos
      linarith
    have h1 : ∑ i, (merge_parts.GH M g i i).val ≤ (k : ℝ) * (1 / 10 ^ 200) := by
      refine (Finset.sum_le_sum fun i _ => each i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (k : ℝ) * (1 / 10 ^ 200) ≤ 1000 * (1 / 10 ^ 200) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    have h3 : (1000 : ℝ) * (1 / 10 ^ 200) ≤ 18 / 10 ^ 5 := by
      have h4 : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 8 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      refine (mul_le_mul_of_nonneg_left h4 (by norm_num)).trans (by norm_num)
    linarith
  have nm195 : nm ≤ 3752 := by
    have h1 : (n1 : ℝ) * u ≤ 52 / 10 ^ 12 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ u0) hN
      have := Nat.cast_nonneg (α := ℝ) n2
      linarith
    have c : (52 : ℝ) / 10 ^ 12 ≤ 500000 * u := by unfold u; norm_num
    have h2 : (n1 : ℝ) ≤ 500000 :=
      le_of_mul_le_mul_right (h1.trans c) (by unfold u; norm_num : (0 : ℝ) < u)
    have h3 : n1 ≤ 500000 := by exact_mod_cast h2
    omega
  rw [Prog.mem_each] at herr hdots
  try dsimp only
  set lam := M.mul_rn z (lit M (1001 / 1000)) with hlam
  obtain ⟨GH, hGH⟩ : ∃ X, X = merge_parts.GH M g := ⟨_, rfl⟩
  simp only [← hGH] at GHf piv htr hq_chi hrootL htrm
  -- the errors of the cells
  have cell_b := fun q => errors_low M nm195 mode (eb2 q) (J q) (fun a κ => (eb2 q a κ).val)
    (fun a κ => ⟨(heb q a κ).1, le_rfl, (heb q a κ).2.2.2⟩) (errors q) (herr q)
  have cell_I := fun q => errors_low M nm195 mode (eb2 q) (J q) (Ib q)
    (fun a κ => ⟨(heb q a κ).1, (heb q a κ).2.2.1, (heb q a κ).2.2.2⟩) (errors q) (herr q)
  have m0 : ∀ a, 0 ≤ mult_of (mode a) := fun a => le_trans zero_le_one (both_signs_spec mode a).2.2
  have m1 : ∀ a, 1 ≤ mult_of (mode a) := fun a => (both_signs_spec mode a).2.2
  have zero_big : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ), (∀ i ∈ s, f i = 0 ∨ 1 / 10 ^ 201 ≤ f i) →
      ∑ i ∈ s, f i = 0 ∨ 1 / 10 ^ 201 ≤ ∑ i ∈ s, f i := by
    intro ι s f h
    have nn : ∀ i ∈ s, 0 ≤ f i := fun i hi => by
      rcases h i hi with c | c
      exacts [c.ge, le_trans (by positivity) c]
    by_cases all : ∀ i ∈ s, f i = 0
    · exact Or.inl (Finset.sum_eq_zero all)
    obtain ⟨i, hi⟩ := not_forall.1 all
    obtain ⟨hi, ne⟩ := Classical.not_imp.1 hi
    exact Or.inr (((h i hi).resolve_left ne).trans (Finset.single_le_sum nn hi))
  -- the sums of the entries of `e2`, one kind
  set Eb := ∑ q, ∑ a, mult_of (mode a) * (eb2 q a 0).val with hEb
  set El := ∑ q, ∑ a, mult_of (mode a) * (eb2 q a 1).val with hEl
  have term0 : ∀ (x : Float64Val), (x.val = 0 ∨ 1 / 10 ^ 201 ≤ x.val) → ∀ a,
      mult_of (mode a) * x.val = 0 ∨ 1 / 10 ^ 201 ≤ mult_of (mode a) * x.val := by
    intro x h a
    rcases h with h | h
    · exact Or.inl (by rw [h, mul_zero])
    · exact Or.inr (h.trans (le_mul_of_one_le_left (le_trans (by positivity) h) (m1 a)))
  have Ebz : Eb = 0 ∨ 1 / 10 ^ 201 ≤ Eb :=
    zero_big _ _ fun q _ => zero_big _ _ fun a _ => term0 _ (heb q a 0).2.2.2 a
  have Elz : El = 0 ∨ 1 / 10 ^ 201 ≤ El :=
    zero_big _ _ fun q _ => zero_big _ _ fun a _ => term0 _ (heb q a 1).2.2.2 a
  have e2nn : ∀ q a κ, 0 ≤ (eb2 q a κ).val := fun q a κ => le_trans (heb q a κ).2.1 (heb q a κ).2.2.1
  have ncn : (nc : ℝ) + 10 ≤ 8010 := by
    have : (nc : ℝ) ≤ 8000 := by exact_mod_cast hnc
    linarith
  -- the two sums of `errors`
  have sum_line : ∀ (f : Fin nc → Float64Val) (v : Fin nc → ℝ) (sm : Float64Val), sm ∈ python_sum f →
      (∀ q, 0 ≤ v q) → (∀ q, (f q).IsFin → v q ≤ (f q).val) →
      (sm.IsFin → (1 - 8100 * u) * ∑ q, v q ≤ sm.val) ∧ (sm.IsFin → 0 ≤ sm.val) := by
    intro f v sm h v0 vf
    have key : sm.IsFin → (1 - 8100 * u) * ∑ q, v q ≤ sm.val ∧ 0 ≤ sm.val := by
      intro sf
      have l := python_low h sf (fun ff q => le_trans (v0 q) (vf q (ff q))) (le_trans ncn (by norm_num))
      refine ⟨le_trans ?_ l.2.1, l.2.2⟩
      have c : 1 - 8100 * u ≤ 1 - ((nc : ℝ) + 10) * u := by
        have := mul_le_mul_of_nonneg_right (le_trans ncn (show (8010 : ℝ) ≤ 8100 by norm_num)) u0
        linarith
      have c0 : 0 ≤ 1 - 8100 * u := by unfold u; norm_num
      exact mul_le_mul c (Finset.sum_le_sum fun q _ => vf q (l.1 q)) (Finset.sum_nonneg fun q _ => v0 q)
        (c0.trans c)
    exact ⟨fun sf => (key sf).1, fun sf => (key sf).2⟩
  have lb := sum_line (fun q => (errors q).1) (fun q => ∑ a, mult_of (mode a) * (eb2 q a 0).val) sum_eb hsum_eb
    (fun q => Finset.sum_nonneg fun a _ => mul_nonneg (m0 a) (e2nn q a 0)) (fun q => (cell_b q).1)
  have ll := sum_line (fun q => (errors q).2.1) (fun q => ∑ a, mult_of (mode a) * (eb2 q a 1).val) sum_eX hsum_eX
    (fun q => Finset.sum_nonneg fun a _ => mul_nonneg (m0 a) (e2nn q a 1)) (fun q => (cell_b q).2.1)
  have SbE : ∑ q, ∑ a, mult_of (mode a) * Ib q a 0 ≤ Eb := Finset.sum_le_sum fun q _ =>
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (heb q a 0).2.2.1 (m0 a)
  have SlE : ∑ q, ∑ a, mult_of (mode a) * Ib q a 1 ≤ El := Finset.sum_le_sum fun q _ =>
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (heb q a 1).2.2.1 (m0 a)
  have bline := root_line M hrootB hq_b lb.1 lb.2 Ebz SbE
  have lline := root_line M hrootEl hq_l ll.1 ll.2 Elz SlE
  -- the finite numbers
  have UPpos : ∀ x : Float64Val, (x.IsFin → 0 ≤ x.val) → (M.mul_rn x (UP M)).IsFin →
      0 ≤ (M.mul_rn x (UP M)).val := by
    intro x h f
    rw [mul_rn_val M f]
    exact rn_nonneg M (mul_nonneg (h (mul_rn_isFin_args M f).1) U0)
  -- the roots of `xi2`, the tail, `rootXi2`
  have r20 : ∀ p, 0 ≤ (r2 p).val := fun p => (F.r2_ge p).2.1
  obtain ⟨xi2f, xi2l, rootR⟩ := xi2_line M r2 r20 xi2 hxi2 q_R2 hq_R2
  obtain ⟨_, taill, rootTT⟩ := tail_line M F tail htail q_ET hq_ET
  set m := py_min (M.add_rn rootF rootXi2)
    (M.add_rn (M.mul_rn (lit M (1001 / 1000)) (M.add_rn rootL rootT)) rootXi2) with hm
  have xif : (M.mul_rn m (UP M)).IsFin := (_exact.contract M _ _ hq_Xi).1
  have mf : m.IsFin := (mul_rn_isFin_args M xif).1
  have which : m = M.add_rn rootF rootXi2 ∨
      m = M.add_rn (M.mul_rn (lit M (1001 / 1000)) (M.add_rn rootL rootT)) rootXi2 := by
    rw [hm]; unfold py_min; split
    exacts [Or.inr rfl, Or.inl rfl]
  have rx2f : rootXi2.IsFin := by
    rcases which with h | h
    · exact (add_rn_isFin_args M (h ▸ mf)).2
    · exact (add_rn_isFin_args M (h ▸ mf)).2
  have rx2 := pow_half_low hrootXi2 rx2f
  have rx0 := rx2.2.2.2
  have rx2ge := rx_line r2 r20 xi2 rootXi2 xi2l rx2
  -- the trace and `positive_definite`
  have trH : 18 / 10 ^ 5 < ∑ i, (GH i i).val := htr
  obtain ⟨GHnn, lam0, Qle⟩ := trace_line M g G n1 n2 n1p n2p hP hn1 hn2 hk hN lam lamf GH hGH GHf piv trH
  have GQ0 : ∀ (p : Fin 3) (y : Fin k → ℝ), 0 ≤ ∑ i, ∑ j, y i * y j * G p i j := fun p => (hP p).psd
  -- `xi` covers the smaller bound
  have nm208 : nm ≤ 208 := by
    have h1 : (n1 : ℝ) * u ≤ 52 / 10 ^ 12 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ u0) hN
      have := Nat.cast_nonneg (α := ℝ) n2
      linarith
    have c : (52 : ℝ) / 10 ^ 12 ≤ 500000 * u := by unfold u; norm_num
    have h2 : (n1 : ℝ) ≤ 500000 :=
      le_of_mul_le_mul_right (h1.trans c) (by unfold u; norm_num : (0 : ℝ) < u)
    have h3 : n1 ≤ 500000 := by exact_mod_cast h2
    omega
  have m_all : 0 ≤ m.val ∧ ∀ y : Fin k → ℝ, ∃ a, ‖∑ h, y h • D h‖ ≤ Real.sqrt (∑ i, y i ^ 2) * a ∧ 0 ≤ a ∧
      (1 - 6 / 10 ^ 13) * (a + rootXi2.val) - 8 * (1 / 10 ^ 160) ≤ m.val ∧
      ((∀ p, (r2 p).val = 0) → (a = 0 ∧ m.val = 0) ∨ 1 / 10 ^ 101 ≤ a) := by
    rcases which with h | h
    · have f := frob_line M F hncX nm208 eX2 heX r20 xi2 rootXi2 hxi2 xi2f hrootXi2 rx2f rx0 dots hdots s hs rootF
        hrootF (h ▸ mf)
      rw [← h] at f
      exact f
    · have f := op_line M F hk GQ0 GH GHf GHnn trH lam lam0 Qle tail taill rootXi2 rx0 tr htrm rootL hrootL rootT
        hrootT (h ▸ mf)
      rw [← h] at f
      exact f
  obtain ⟨m0', m_low⟩ := m_all
  obtain ⟨first, second⟩ := fields_line M F rX m rootXi2 m0' rx0 rx2ge q_Xi q_ET q_R2 hq_Xi rootR rootTT GQ0 nocol
    m_low
  have eXh := exact_bounds M hq_Xh (fun _ => rXnn)
  have Xh : rX.val ≠ 0 → rho + 97 / 100 / 10 ^ 30 ≤ (q_Xh : ℝ) := by
    intro ne
    obtain ⟨hrho, hrX⟩ := cols ne
    have h1 := eXh.2.2.2.1
    have h2 := mul_le_mul_of_nonneg_left hrX hu0
    have h3 : rho + 98 / 100 / 10 ^ 30 ≤ (1 - u) * ((1 + 9 / 10 ^ 10) * (rho + 98 / 100 / 10 ^ 30)) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (add_nonneg hrho (by positivity)) (by unfold u; norm_num)
    have h4 : etaMin ≤ 1 / 100 / 10 ^ 30 := eta200.trans (by norm_num)
    linarith
  have Xz : rX.val = 0 → q_Xh = 0 := fun z => (_exact.contract M _ _ hq_Xh).2.2.2.2 z
  have mbig : rX.val = 0 → m.val = 0 ∨ 1 / 10 ^ 102 ≤ m.val := by
    intro z
    obtain ⟨a, _, a0, mlow, zc⟩ := m_low 0
    rcases zc (nocol z).2 with h | h
    · exact Or.inl h.2
    refine Or.inr (le_trans ?_ mlow)
    have h1 := mul_le_mul_of_nonneg_left (le_trans h (le_add_of_nonneg_right rx2.2.2.2))
      (show (0 : ℝ) ≤ 1 - 6 / 10 ^ 13 by norm_num)
    refine le_trans ?_ (sub_le_sub_right h1 _)
    norm_num
  -- `chi`
  have cols' : rX.val ≠ 0 → 98 / 100 / 10 ^ 30 ≤ rX.val := by
    intro ne
    obtain ⟨c0, c1⟩ := cols ne
    have h2 : (98 : ℝ) / 100 / 10 ^ 30 ≤ (1 + 9 / 10 ^ 10) * (rho + 98 / 100 / 10 ^ 30) :=
      le_trans (le_add_of_nonneg_left c0) (le_mul_of_one_le_left (add_nonneg c0 (by positivity)) (by norm_num))
    exact h2.trans c1
  have CHI := chi_line M w0 hw1 hw2 rootW hrootW m rX m0' rXnn cols' mbig q_Xi q_Xh q_chi hq_Xi hq_Xh hq_chi
  set d0 := F.Lam / 10 ^ 266 + 1 / 10 ^ 150 with hd0
  have Lam233 : 90 * d0 ≤ 1 / 10 ^ 31 := by
    have h1 : F.Lam / 10 ^ 266 ≤ 1 / 10 ^ 33 := by
      have e : (10 : ℝ) ^ 266 = 10 ^ 233 * 10 ^ 33 := pow_add (10 : ℝ) 233 33
      refine (div_le_div_of_nonneg_right F.Lam_le (by positivity)).trans (le_of_eq ?_)
      rw [e, ← div_div, div_self (show (10 : ℝ) ^ 233 ≠ 0 by positivity)]
    have h2 : 90 * (1 / 10 ^ 150 : ℝ) ≤ 10 * (1 / 10 ^ 33) := by norm_num
    have h3 : 100 * (1 / 10 ^ 33 : ℝ) = 1 / 10 ^ 31 := by norm_num
    rw [hd0]; linarith
  have dle : (if rX.val = 0 then (0 : ℝ) else 90 * d0) ≤ 1 / 10 ^ 31 := by
    split_ifs
    exacts [by positivity, Lam233]
  try rw [← hGH]
  exact ⟨fun q => (cell_I q).1, fun q => (cell_I q).2.1,
    fun q f => le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => by
      split_ifs
      exacts [rfl, (mul_zero _).symm])) ((cell_I q).2.2 f),
    by trivial, ⟨dle, first, second, Xh, Xz, CHI⟩, bline, lline⟩

end holds.merge

#print axioms holds.merge.merge_parts.contract
