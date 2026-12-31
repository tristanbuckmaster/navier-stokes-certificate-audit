import Audit.Common.Lengths.PartCNorms
import Audit.Common.Lengths.TorusData

/-!
# Part C: the norm and the words of a row

The norm and the words that a norm kernel without fault leaves (`words_of_kernel`, `norm_of_words`), the size of one
entry of `row_integers` (`entry_up`), and the sums of one warp as sums over positions. Used by `PartCRho.lean`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables
open arith.kernels.exact_arith arith.kernels.residue_product

namespace Common.Lengths.PartC

variable (M : ArithModel)

/-! ### The norm and the words of a row, from the norm kernel without fault -/

lemma words_of_kernel (D : Rows) (noexp : D.inner_exp = none) {n : ℕ} (bits : ℤ) (bits_lo : 24 ≤ bits)
    (bits_hi : bits ≤ 124) (before after : Norms)
    (kernel : (∃ blocks, n ≤ blocks * 4 ∧ row_norms_by_warp M D n blocks bits before = after) ∨
      after ∈ row_norms_by_block M D n bits before)
    (nofault : ¬ after.fault) {i : ℕ} (hi : i < n) :
    (after.norm i).IsFin ∧ 0 ≤ (after.norm i).val ∧
      Words D i (fun a => |D.h i a| + |D.l i a|) ∧
      ((after.norm i).val ≠ 0 → (2 : ℝ) ^ (-537 : ℤ) ≤ (after.norm i).val) ∧
      (after.norm i).val ≤ 2 ^ (400 : ℤ) ∧
      (∀ a < D.n_vals, |D.h i a| + |D.l i a| ≤ (after.norm i).val) ∧
      ∃ s, StoreOk M bits (after.norm i) s ∧ (∀ e, after.row_exp = some e → e i = s) ∧
        Float64Val.lt (after.norm i) (lit M (10 ^ 105)) := by
  have exps : ∀ a < D.n_vals, |D.e a| ≤ 1022 := by
    intro a _
    unfold Rows.e
    rw [noexp]
    simp [inner_e]
  have ok : NormsOk M D n bits before after := by
    rcases kernel with ⟨blocks, enough, run⟩ | run
    · exact row_norms_by_warp.contract M exps enough run
    · exact row_norms_by_block.contract M exps run
  obtain ⟨rows, -, -, -, faults⟩ := ok
  have moderate : Float64Val.lt (after.norm i) (lit M (10 ^ 105)) := by
    by_contra c
    exact nofault (faults.2 ⟨i, hi, c⟩)
  obtain ⟨s, ⟨nn, sum, store⟩, sexp⟩ := rows i hi
  have st := store bits_lo bits_hi
  have fin := (st.1 moderate).1
  have v0 := nn.2 fin
  obtain ⟨finw, le, -, floor⟩ := sum fin
  -- the norm is below the limit of the store
  have top : (after.norm i).val ≤ 2 ^ (400 : ℤ) := by
    have om : |(10 : ℝ) ^ 105| ≤ omegaMax := by
      rw [abs_of_nonneg (by positivity)]
      exact (le_trans (le_mul_of_one_le_left (by positivity) one_le_two) ten105).trans
        (two_zpow_le_omegaMax (e := 400) (by norm_num))
    obtain ⟨lf, lv⟩ := lit_val M om
    have rn : M.rn ((10 : ℝ) ^ 105) ≤ 2 * 10 ^ 105 := by
      have h := M.rn_nearest ((10 : ℝ) ^ 105) 0 isFloat64Unbounded_zero
      rw [zero_sub, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 10 ^ 105 by positivity)] at h
      have := (abs_le.1 h).2
      linarith
    have lt : (after.norm i).val < (lit M (10 ^ 105)).val := by
      have m := moderate
      obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin fin
      obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin lf
      rw [ea, eb] at m ⊢
      exact m
    rw [lv] at lt
    exact le_of_lt (lt_of_lt_of_le lt (rn.trans ten105))
  have below : ∀ a < D.n_vals, |D.h i a| + |D.l i a| ≤ (after.norm i).val := by
    intro a ha
    have one : D.weighted i a ≤ (after.norm i).val ^ 2 := by
      refine le_trans (Finset.single_le_sum (f := D.weighted i) (fun b _ => ?_) (Finset.mem_range.2 ha)) le
      exact sq_nonneg _
    have w : D.weighted i a = (|D.h i a| + |D.l i a|) ^ 2 := by
      unfold Rows.weighted weighted_sq
      rw [noexp]
      simp [inner_e, Rows.h, Rows.l]
    rw [w] at one
    have a0 : 0 ≤ |D.h i a| + |D.l i a| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    exact (pow_le_pow_iff_left₀ a0 v0 two_ne_zero).1 one
  exact ⟨fin, v0, fun a ha => ⟨finw a ha, le_rfl, (below a ha).trans top⟩, floor, top, below, s, st, sexp, moderate⟩

/-! ### The words of a complex row -/

lemma sum_pairs (f : ℕ → ℝ) (K : ℕ) :
    ∑ a ∈ Finset.range (K * 2), f a = ∑ t ∈ Finset.range K, (f (2 * t) + f (2 * t + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show (K + 1) * 2 = K * 2 + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ (n := K), ih, Nat.mul_comm K 2]
    ring

lemma norm_of_words {n K : ℕ} {a : Fin n → Fin K → ComplexBall} {D : Rows} (W : WordRows a D) (i : Fin n) :
    Real.sqrt (∑ b ∈ Finset.range D.n_vals, (|D.h i b| + |D.l i b|) ^ 2) = wordNorm (a i) := by
  obtain ⟨nv, -, high, l, low, lw⟩ := W
  unfold wordNorm
  congr 1
  rw [nv, sum_pairs, ← Fin.sum_univ_eq_sum_range (fun t => (|D.h i (2 * t)| + |D.l i (2 * t)|) ^ 2 +
    (|D.h i (2 * t + 1)| + |D.l i (2 * t + 1)|) ^ 2)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have lval : ∀ b, D.l i b = (l (((i : ℕ) : ℤ) * D.ld + (b : ℤ))).val := by
    intro b
    unfold Rows.l Rows.low
    rw [low]
    rfl
  unfold wordSq Rows.h
  rw [(high i t).1, (high i t).2, lval, lval, (lw i t).1, (lw i t).2]

/-! ### The rests of the rounding to integers -/

/-- The size of one entry of `row_integers`, without low exponents. -/
lemma entry_up (g : RowIntegerArgs) (m : RowArrays) (noexp : g.inner_exp = none) (lo : g.has_lo = true)
    (i a : ℕ) {s : ℤ} (row : g.row_exp i = s) (s_lo : -480 ≤ s) (s_hi : s ≤ 480)
    (hh : (m.hi (i * g.ld + a)).IsFin) (hl : (m.lo (i * g.ld + a)).IsFin)
    (hw : |(m.hi (i * g.ld + a)).val| + |(m.lo (i * g.ld + a)).val| ≤ 2 ^ (400 : ℤ)) :
    Up (entry_number M false g m i a 0).size
      ((1 + 4 * u) * ((2 : ℝ) ^ s * (|(m.hi (i * g.ld + a)).val| + |(m.lo (i * g.ld + a)).val|)) +
        2 ^ (-397 : ℤ)) := by
  have u0 := u_nonneg
  have u1 := u_tiny
  have η0 := eta_pos'
  obtain ⟨sf, sv⟩ := pow2i_val (e := s) (by omega) (by omega)
  have two_s : (0 : ℝ) < 2 ^ s := by positivity
  have s480 : (2 : ℝ) ^ s ≤ 2 ^ (480 : ℤ) := zpow_le_zpow_right₀ (by norm_num) s_hi
  have eta400 : etaMin ≤ (2 : ℝ) ^ (-400 : ℤ) := by
    have : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := by unfold etaMin; norm_num
    rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have pos400 : (0 : ℝ) < 2 ^ (-400 : ℤ) := by positivity
  have rest : ∀ x : Float64Val, x.IsFin → |x.val| ≤ 2 ^ (400 : ℤ) →
      (nearest_int128 M x (pow2i s)).2.1.IsFin ∧
        |(nearest_int128 M x (pow2i s)).2.1.val| ≤ (1 + u) * (|x.val| * 2 ^ s) + 2 * 2 ^ (-400 : ℤ) := by
    intro x xf xb
    have lx : Le x |x.val| := le_self xf
    have ls : Le (pow2i s) (2 ^ s) := ⟨sf, by rw [sv, abs_of_pos two_s]⟩
    have prod : |x.val| * 2 ^ s ≤ big := by
      refine (mul_le_mul xb s480 two_s.le (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have q := mul_rn_le M lx ls prod
    obtain ⟨qv, qh, hq⟩ := exists_finite_of_isFin q.1
    have qb : |qv| ≤ (1 + u) * (|x.val| * 2 ^ s) + etaMin := by
      have := q.2; rwa [hq] at this
    have bound0 : 0 ≤ (1 + u) * (|x.val| * 2 ^ s) := by positivity
    rw [nearest_int128_def]
    dsimp only
    rw [hq, rint_finite qh]
    split
    · obtain ⟨pf, pv⟩ := pow2i_val (e := -400) (by norm_num) (by norm_num)
      refine ⟨pf, ?_⟩
      rw [pv, abs_of_pos pos400]; linarith
    · have d : |qv - rintZ qv| ≤ |qv| := abs_sub_rintZ_le qv
      have r : |M.rn (qv - rintZ qv)| ≤ |qv| := by
        have a := isFloat64Unbounded_val (x := Float64Val.finite |qv| (by
          have := (Float64Val.abs (.finite qv qh))
          exact isFloat64_abs qh)) trivial
        exact abs_rn_le_of_abs_le M a d
      have om : |qv - rintZ qv| ≤ omegaMax := d.trans (by
        have := qh.2; exact this)
      have e : M.sub_rn (.finite qv qh) (.finite (rintZ qv) (isFloat64_rintZ qh)) = lit M (qv - rintZ qv) := by
        rw [sub_rn_finite M (a := .finite qv qh) (b := .finite _ (isFloat64_rintZ qh)) trivial trivial]
        rfl
      obtain ⟨lf, lv⟩ := lit_val M om
      rw [e]
      refine ⟨lf, ?_⟩
      rw [lv]
      linarith
  have at_ : ((i : ℤ) * g.ld + ((a * parts false + 0 : ℕ) : ℤ)) = (i : ℤ) * g.ld + (a : ℤ) := by
    simp [parts]
  have ex : g.row_exp i + inner_e 0 g.inner_exp g.inner_sign a = s := by
    rw [noexp, row]; simp [inner_e]
  have hb1 : |(m.hi (i * g.ld + a)).val| ≤ 2 ^ (400 : ℤ) := by linarith [abs_nonneg (m.lo (i * g.ld + a)).val]
  have hb2 : |(m.lo (i * g.ld + a)).val| ≤ 2 ^ (400 : ℤ) := by linarith [abs_nonneg (m.hi (i * g.ld + a)).val]
  obtain ⟨f1, b1⟩ := rest _ hh hb1
  obtain ⟨f2, b2⟩ := rest _ hl hb2
  have size : (entry_number M false g m i a 0).size =
      M.add_ru (nearest_int128 M (m.hi (i * g.ld + a)) (pow2i s)).2.1.abs
        (nearest_int128 M (m.lo (i * g.ld + a)) (pow2i s)).2.1.abs := by
    unfold entry_number
    simp only [ex, at_, lo, if_true]
  rw [size]
  set A := |(m.hi (i * g.ld + a)).val| with hA
  set B := |(m.lo (i * g.ld + a)).val| with hB
  have A0 : 0 ≤ A := abs_nonneg _
  have B0 : 0 ≤ B := abs_nonneg _
  have big1 : (1 + u) * (A * 2 ^ s) + 2 * 2 ^ (-400 : ℤ) + ((1 + u) * (B * 2 ^ s) + 2 * 2 ^ (-400 : ℤ)) ≤ big := by
    have s1 : (A + B) * 2 ^ s ≤ 2 ^ (880 : ℤ) := by
      refine (mul_le_mul hw s480 two_s.le (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; exact two_le (by norm_num)
    have t : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have v := mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith) (show 0 ≤ (A + B) * 2 ^ s by positivity)
    have w : (2 : ℝ) ^ (881 : ℤ) + 4 ≤ big :=
      big_of (two_add le_rfl (le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℤ)) (two_le (by norm_num))) (by norm_num))
    have x : 2 * (2 : ℝ) ^ (880 : ℤ) = 2 ^ (881 : ℤ) := by
      rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    generalize (2 : ℝ) ^ (-400 : ℤ) = q at *
    generalize (2 : ℝ) ^ (881 : ℤ) = P at *
    generalize (2 : ℝ) ^ (880 : ℤ) = R at *
    generalize (2 : ℝ) ^ s = S at *
    have e : (1 + u) * (A * S) + 2 * q + ((1 + u) * (B * S) + 2 * q) = (1 + u) * ((A + B) * S) + 4 * q := by ring
    rw [e]
    linarith only [v, s1, t, w, x]
  have h := (add_ru_up M (up_abs ⟨f1, b1⟩) (up_abs ⟨f2, b2⟩) big1).1
  refine h.mono ?_
  have e397 : (2 : ℝ) ^ (-397 : ℤ) = 8 * 2 ^ (-400 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have k : (1 + 2 * u) * (1 + u) ≤ 1 + 4 * u := by
    have : u * u ≤ u * (1 / 10 ^ 15) := mul_le_mul_of_nonneg_left u1 u0
    linarith
  have z : 0 ≤ 2 ^ s * (A + B) := by positivity
  have kk := mul_le_mul_of_nonneg_right k z
  have t : (1 + 2 * u) * (4 * 2 ^ (-400 : ℤ)) + etaMin ≤ 8 * 2 ^ (-400 : ℤ) := by
    have := mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 3 / 2 by linarith)
      (show (0 : ℝ) ≤ 4 * 2 ^ (-400 : ℤ) by positivity)
    linarith
  have e : (1 + 2 * u) * ((1 + u) * (A * 2 ^ s) + 2 * 2 ^ (-400 : ℤ) + ((1 + u) * (B * 2 ^ s) + 2 * 2 ^ (-400 : ℤ)))
      = (1 + 2 * u) * (1 + u) * (2 ^ s * (A + B)) + (1 + 2 * u) * (4 * 2 ^ (-400 : ℤ)) := by ring
  rw [e397, e]
  linarith

/-- The position of thread `lane` of block `γ`: segment `seg`, entry `e`. -/
lemma sum_digits (F : ℕ → ℝ) (γ : ℕ) :
    ∑ lane ∈ Finset.range 32, ∑ seg ∈ Finset.range 4, ∑ e ∈ Finset.range 4, F (((γ * 4 + seg) * 32 + lane) * 4 + e) =
      ∑ t ∈ Finset.range 512, F (γ * 512 + t) := by
  have blocks : ∀ (G : ℕ → ℝ) (a b : ℕ), ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, G (i * b + j) =
      ∑ t ∈ Finset.range (a * b), G t := by
    intro G a b
    induction a with
    | zero => simp
    | succ a ih => rw [Finset.sum_range_succ, ih, Nat.add_mul, one_mul, Finset.sum_range_add]
  rw [Finset.sum_comm]
  have inner : ∀ seg, ∑ lane ∈ Finset.range 32, ∑ e ∈ Finset.range 4, F (((γ * 4 + seg) * 32 + lane) * 4 + e) =
      ∑ t ∈ Finset.range 128, F (γ * 512 + (seg * 128 + t)) := by
    intro seg
    rw [← blocks (fun t => F (γ * 512 + (seg * 128 + t))) 32 4]
    refine Finset.sum_congr rfl fun lane _ => Finset.sum_congr rfl fun e _ => ?_
    congr 1; omega
  simp only [inner]
  exact blocks (fun t => F (γ * 512 + t)) 4 128

lemma warp_zero (s : Fin 32 → Float64Val) (h : ∀ k, s k = float64Zero) : warp_sum_ru M s 0 = float64Zero := by
  have z : IsFloat64 (0 : ℝ) := isFloat64_zero
  have add : M.add_ru float64Zero float64Zero = float64Zero := by
    rw [add_ru_finite M (a := float64Zero) (b := float64Zero) trivial trivial]
    have e : float64Zero.val + float64Zero.val = (0 : ℝ) := by change (0 : ℝ) + 0 = 0; norm_num
    rw [e, roundRUVal_eq_self M z]
    rfl
  have c : s = fun _ => float64Zero := funext h
  rw [warp_sum_ru_def, c]
  simp only [List.foldl, Assume.cuda.shfl_xor, add]

/-- The positions of one thread of `row_integers` for a real matrix, below the length. -/
lemma thread_fold (g : RowIntegerArgs) (m : RowArrays) (i γ lane : ℕ) :
    thread_rest_sq M false g m i γ lane =
      (((thread_segments g γ lane).flatMap fun seg => (List.range 4).map fun e => first_entry γ lane seg + e).filter
        fun a => a < g.n_inner).foldl
        (fun sq a => M.fma_ru (entry_number M false g m i a 0).size (entry_number M false g m i a 0).size sq)
        float64Zero := by
  unfold thread_rest_sq
  rw [List.foldl_filter, List.foldl_flatMap]
  refine List.foldl_ext _ _ _ fun sq seg _ => ?_
  rw [List.foldl_map]
  refine List.foldl_ext _ _ _ fun sq e _ => ?_
  have one : List.range (parts false) = [0] := by simp [parts, List.range_succ]
  rw [one]
  simp only [List.foldl, decide_eq_true_eq]

end Common.Lengths.PartC
