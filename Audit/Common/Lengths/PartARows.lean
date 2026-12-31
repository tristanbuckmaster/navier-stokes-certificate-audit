import Audit.Common.Lengths.PartAForce
import Audit.Common.Lengths.PartASize
import Audit.Common.Lengths.PartAAnalyse

/-!
# Part A, last statement: the rows `a` of `centre_tests` and `tangent_tests` (`FRowsStatement`)

Page `Common/Lengths.md`. The rows are `amp.flatten(1)` of `analyse_samples` of balls of F, the error lengths the root
of the sum of `err2` (`pair_with_tests`). The bound of the matrix `D` comes from the test `max(|low| + radius) < 2u` of
`test_field_analysis`, which holds when the error length of the other side is finite (`matrix_radius`, `word_small`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.box
open NSOrbit.OutsideFactsV2 (SumTree)

namespace Common.Lengths

/-- The test of `test_field_analysis` (`orbit/box.py:514-515`): if the error is finite, the radius of every entry of
the matrix is at most `2u`. -/
private lemma matrix_radius (M : ArithModel) {Kc P nk : ℕ} {size : Fin Kc → ℕ}
    (b : (k : Fin Kc) → Fin (size k) → ComplexBall) (E : Fin P → Fin nk → ComplexBall)
    (rads : ∀ s j, NonNegOrInf (E s j).rad) {out : (k : Fin Kc) → Fin (size k) → ComplexF}
    {D : Fin P → Fin nk → ComplexF} {e : Float64Val} (result : (out, D, e) ∈ test_field_analysis M b E)
    (ef : e.IsFin) (s : Fin P) (j : Fin nk) : (E s j).rad.IsFin ∧ (E s j).rad.val ≤ 2 * u := by
  rw [test_field_analysis_def] at result
  obtain ⟨low, -, result⟩ := Prog.mem_bind.1 result
  obtain ⟨S, -, result⟩ := Prog.mem_bind.1 result
  obtain ⟨dist, hdist, result⟩ := Prog.mem_bind.1 result
  obtain ⟨largest, hmax, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  obtain ⟨-, -, rfl⟩ := result
  have hf := (add_rn_isFin_args M ef).2
  have test : largest.lt (lit M (2 ^ (-52 : ℤ))) := by
    by_contra h
    unfold zero_or_nan at hf
    rw [if_neg h] at hf
    exact hf
  obtain ⟨⟨i0, hi0⟩, hall⟩ := hmax
  have ei : finProdFinEquiv.symm (finProdFinEquiv (s, j)) = (s, j) := Equiv.symm_apply_apply _ _
  have le : (dist s j).le largest := by
    rcases hall with hnan | hall
    · rw [hnan] at test
      simp [Float64Val.lt] at test
    · have := hall (finProdFinEquiv (s, j))
      dsimp only at this
      rwa [ei] at this
  obtain ⟨a, ha, hd⟩ := Prog.mem_bind.1 (hdist s j)
  rw [Prog.mem_pure] at hd
  have L52 := lit_exact M (x := (2 : ℝ) ^ (-52 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num))
  obtain ⟨lv, hlv, el⟩ := exists_finite_of_isFin L52.1
  have lvv : lv = 2 * u := by
    have := L52.2
    rw [el] at this
    simp only [Float64Val.val] at this
    rw [this]; unfold u; norm_num
  rw [el] at test
  have nn : NonNegOrInf (dist s j) := by
    rw [hd]; exact nonNegOrInf_add_rn M ha.1 (rads s j)
  have fin : (dist s j).IsFin ∧ (dist s j).val < 2 * u := by
    have nn1 := nn.1
    revert le test nn1
    cases dist s j <;> cases largest <;> simp [Float64Val.le, Float64Val.lt, Float64Val.IsFin, Float64Val.val]
    intro h1 h2
    linarith
  have ft : (M.add_rn a (E s j).rad).IsFin := hd ▸ fin.1
  have args := add_rn_isFin_args M ft
  refine ⟨args.2, ?_⟩
  have a0 := ha.1.2 args.1
  have dv : (dist s j).val = M.rn (a.val + (E s j).rad.val) := by rw [hd]; exact add_rn_val M ft
  have mono := rn_mono M (show (E s j).rad.val ≤ a.val + (E s j).rad.val by linarith)
  rw [rn_of_unbounded M (isFloat64Unbounded_val args.2)] at mono
  linarith [fin.2]

/-- A finite high word of a ball of a number of size at most 1 with radius at most `2u`. -/
private lemma part_small {h l : Float64Val} {r dl x : ℝ} (w : WidePart h l r dl x) (err : partErrSq h l x ≤ r ^ 2)
    (f : h.IsFin) (r0 : 0 ≤ r) (r2 : r ≤ 2 * u) (x1 : |x| ≤ 1) : |h.val| ≤ 102 / 100 := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin f
  cases l with
  | finite lv hl =>
    have low : |lv| ≤ 2 * u * |v| := NSOrbit.Rnd39Aux1.wideSizeCond_lo_le_two_u w
    have d : |x - v - lv| ≤ r := abs_le_of_sq_le_sq err r0
    have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
    change |v| ≤ 102 / 100
    have h1 : |v| ≤ |x| + |x - v - lv| + |lv| := by
      have e : v = x - (x - v - lv) - lv := by ring
      calc |v| = |x - (x - v - lv) - lv| := by rw [← e]
        _ ≤ |x - (x - v - lv)| + |lv| := abs_sub _ _
        _ ≤ |x| + |x - v - lv| + |lv| := add_le_add (abs_sub _ _) le_rfl
    have h2 := mul_le_mul_of_nonneg_right (show 2 * u ≤ 1 / 1000 by linarith) (abs_nonneg v)
    linarith
  | posInf => exact w.elim
  | negInf => exact w.elim
  | nan => exact w.elim

private lemma partErrSq_nonneg' (h l : Float64Val) (x : ℝ) : 0 ≤ partErrSq h l x := by
  unfold partErrSq
  split
  · exact sq_nonneg _
  · exact le_rfl

private lemma word_small {a : ComplexBall} {z : ℂ} (enc : EnclosesC a z) (rf : a.rad.IsFin)
    (r2 : a.rad.val ≤ 2 * u) (z1 : ‖z‖ ≤ 1) :
    (a.hi.IsFin → |a.hi.val| ≤ 102 / 100) ∧ (a.ihi.IsFin → |a.ihi.val| ≤ 102 / 100) := by
  obtain ⟨h1, l1, h2, l2, rad⟩ := a
  obtain ⟨r, hr, rfl⟩ := exists_finite_of_isFin rf
  have w := enc.2
  change 0 ≤ r ∧ _ at w
  obtain ⟨r0, dist, w1, w2⟩ := w
  change r ≤ 2 * u at r2
  have s := (Real.sqrt_le_left r0).1 dist
  have p1 := partErrSq_nonneg' h1 l1 z.re
  have p2 := partErrSq_nonneg' h2 l2 z.im
  refine ⟨fun f => ?_, fun f => ?_⟩
  · exact part_small w1 (le_trans (le_add_of_nonneg_right p2) s) f r0 r2 ((Complex.abs_re_le_norm z).trans z1)
  · exact part_small w2 (le_trans (le_add_of_nonneg_left p1) s) f r0 r2 ((Complex.abs_im_le_norm z).trans z1)

/-- An upper bound of a sum of the card, over a tree of rounded additions. -/
private lemma tree_upper' (M : ArithModel) (T : SumTree) (hl : ∀ v ∈ T.leafVals, NonNegOrInf v) :
    NonNegOrInf (T.evalRN M) ∧ 1 ≤ T.leafVals.length ∧ ((T.evalRN M).IsFin →
      0 ≤ (T.leafVals.map Float64Val.val).sum ∧
      (T.evalRN M).val ≤ (1 + u) ^ (T.leafVals.length - 1) * (T.leafVals.map Float64Val.val).sum) := by
  induction T with
  | leaf v =>
    have h := hl v (by simp [SumTree.leafVals])
    exact ⟨h, by simp [SumTree.leafVals],
      fun hf => by simpa [SumTree.leafVals, SumTree.evalRN] using h.2 hf⟩
  | add t1 t2 ih1 ih2 =>
    obtain ⟨a1, b1, c1⟩ := ih1 fun v hv => hl v (by simp [SumTree.leafVals, hv])
    obtain ⟨a2, b2, c2⟩ := ih2 fun v hv => hl v (by simp [SumTree.leafVals, hv])
    refine ⟨nonNegOrInf_add_rn M a1 a2, by simp [SumTree.leafVals]; omega, fun hf => ?_⟩
    have hab := add_rn_isFin_args M hf
    obtain ⟨e1, f1⟩ := c1 hab.1
    obtain ⟨e2, f2⟩ := c2 hab.2
    have u0 := u_nonneg
    have hv : (SumTree.add t1 t2).leafVals = t1.leafVals ++ t2.leafVals := rfl
    rw [hv, List.map_append, List.sum_append, List.length_append]
    refine ⟨add_nonneg e1 e2, ?_⟩
    have ev : ((SumTree.add t1 t2).evalRN M).val = M.rn ((t1.evalRN M).val + (t2.evalRN M).val) := add_rn_val M hf
    rw [ev]
    have half := rn_add_le M (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2)
      (add_nonneg (a1.2 hab.1) (a2.2 hab.2))
    set m := t1.leafVals.length with hm
    set n := t2.leafVals.length with hn
    have e : m + n - 1 = (m + n - 2) + 1 := by omega
    have pm : (1 + u) ^ (m - 1) ≤ (1 + u) ^ (m + n - 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have pn : (1 + u) ^ (n - 1) ≤ (1 + u) ^ (m + n - 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have s := add_le_add (f1.trans (mul_le_mul_of_nonneg_right pm e1)) (f2.trans (mul_le_mul_of_nonneg_right pn e2))
    refine half.trans ((mul_le_mul_of_nonneg_left s (by linarith)).trans (le_of_eq ?_))
    rw [e, pow_succ]; ring

/-- The error length of one row of `pair_with_tests`: its entries are finite, and it is bounded by their sum. -/
private lemma row_error_up (M : ArithModel) {P : ℕ} {e : Fin P → Float64Val} {s : Float64Val}
    (hs : s ∈ Assume.torch.sum M e) (nn : ∀ p, NonNegOrInf (e p)) (f : (M.sqrt_rn s).IsFin) (small : P ≤ 10 ^ 8)
    {E : ℝ} (E0 : 0 ≤ E) (E1 : E ≤ 14 * 10 ^ 82) (bound : (∀ p, (e p).IsFin) → ∀ p, (e p).val ≤ E ^ 2) :
    (∀ p, (e p).IsFin) ∧ (M.sqrt_rn s).val ≤ 10 ^ 88 := by
  have sf := (sqrt_rn_isFin_args M f).1
  have fin : ∀ p, (e p).IsFin := fun p =>
    (((Assume.torch.sum_lower M hs nn).2 sf).1 p)
  refine ⟨fin, ?_⟩
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have up : s.val ≤ (1 + u) ^ (P - 1) * ∑ p, (e p).val := by
    rcases hs with hs | ⟨rfl, rfl⟩
    · obtain ⟨T, hp, rfl⟩ := hs
      have ht := tree_upper' M T fun v hv => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 hv); exact nn i
      have hlen : T.leafVals.length = P := by rw [hp.length_eq, List.length_ofFn]
      have hsum : (T.leafVals.map Float64Val.val).sum = ∑ i, (e i).val := by
        rw [(hp.map _).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
      have := (ht.2.2 sf).2
      rwa [hlen, hsum] at this
    · simp [float64Zero, Float64Val.val]
  have pw : (1 + u) ^ (P - 1) ≤ 2 := by
    have h1 : (1 + u) ^ (P - 1) ≤ Real.exp ((P - 1 : ℕ) * u) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) _
    have PR : ((P - 1 : ℕ) : ℝ) ≤ 10 ^ 8 := by exact_mod_cast (show P - 1 ≤ 10 ^ 8 by omega)
    have nu : ((P - 1 : ℕ) : ℝ) * u ≤ 1 / 10 ^ 7 :=
      (mul_le_mul PR u1 u0 (by norm_num)).trans (by norm_num)
    have nu0 : 0 ≤ ((P - 1 : ℕ) : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) u0
    have h2 := Real.abs_exp_sub_one_le (x := ((P - 1 : ℕ) : ℝ) * u) (by rw [abs_of_nonneg nu0]; linarith)
    rw [abs_of_nonneg nu0] at h2
    have h3 := le_abs_self (Real.exp (((P - 1 : ℕ) : ℝ) * u) - 1)
    linarith
  have sum : ∑ p, (e p).val ≤ 10 ^ 8 * E ^ 2 := by
    have h : ∑ p, (e p).val ≤ ∑ _p : Fin P, E ^ 2 := Finset.sum_le_sum fun p _ => bound fin p
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast small) (sq_nonneg _))
  have sum0 : 0 ≤ ∑ p, (e p).val := Finset.sum_nonneg fun p _ => (nn p).2 (fin p)
  have sv : s.val ≤ (15000 * E) ^ 2 := by
    refine up.trans ((mul_le_mul pw sum sum0 (by norm_num)).trans ?_)
    have e' : (15000 * E) ^ 2 = 225000000 * E ^ 2 := by ring
    rw [e']
    have := sq_nonneg E
    linarith
  have root : Real.sqrt s.val ≤ 15000 * E := by
    rw [Real.sqrt_le_left (by positivity)]; exact sv
  rw [sqrt_rn_val M f]
  refine (rn_abs_le M _ |> le_trans (le_abs_self _)).trans ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := mul_le_mul (show 1 + u ≤ 1 + 1 / 10 ^ 9 by linarith) root (Real.sqrt_nonneg _) (by norm_num)
  have e1 : etaMin ≤ 1 := eta_le_one
  have big : (1 + 1 / 10 ^ 9 : ℝ) * (15000 * (14 * 10 ^ 82)) + 1 ≤ 10 ^ 88 := by norm_num
  have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left E1 (show (0 : ℝ) ≤ 15000 by norm_num))
    (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 9 by norm_num)
  linarith only [h, e1, big, m]

private lemma root_nonneg (M : ArithModel) (v : Float64Val) : NonNegOrInf (M.sqrt_rn v) := by
  refine ⟨fun h => ?_, fun h => by rw [sqrt_rn_val M h]; exact rn_nonneg M (Real.sqrt_nonneg _)⟩
  rw [M.sqrt_rn_eq] at h
  rcases v with ⟨x, hx⟩ | _ | _ | _
  · dsimp only at h
    split at h
    · unfold roundRNVal at h
      split at h
      · cases h
      rename_i h3
      split at h
      · cases h
      rename_i h4
      have h5 : Real.sqrt x = 0 := le_antisymm (not_lt.1 h4) (Real.sqrt_nonneg _)
      exact h3 (by rw [h5, rn_zero, abs_zero]; exact omegaMax_nonneg)
    · cases h
  all_goals cases h

/-- **A4.** -/
theorem fRows : FRowsStatement := by
  intro torus enclosed M M0 lastError last kept kl C X hX
  obtain ⟨R, J, m, T, a, ea, c, ec, D, err2, z2, rfl, K0, small, N1, N2, hF, hZ, pairing⟩ := hX
  rw [pair_with_tests_def] at pairing
  obtain ⟨zs, hzs, pairing⟩ := Prog.mem_bind.1 pairing
  obtain ⟨es, hes, pairing⟩ := Prog.mem_bind.1 pairing
  rw [Prog.mem_pure] at pairing
  simp only [Prod.mk.injEq] at pairing
  obtain ⟨rfl, rfl⟩ := pairing
  have ok := torus M T hZ.data
  obtain ⟨E, hE, hD, hrun⟩ := hZ.run
  -- the true matrix
  have mat := orbit.torus.torus_matrix.contract M hZ.data.kc T.N1pos T.N2pos T.keys (some float64One) T.N2 T.roots1
    T.roots2 ok.h1 ok.h2 ok.small1 ok.small2 (fun v h => by cases h; trivial) E hE
  set Ev : Fin (T.N1 * T.N2) → Fin T.K → ℂ := fun s k =>
    ((if (some float64One : Option Float64Val) = none then orbit.torus.mult (T.keys k)
      else (orbit.torus.factor (some float64One) (T.keys k)).val) : ℝ) *
      orbit.torus.entry T.N1 T.N2 (T.keys k) (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 with hEv
  have enc : ∀ s k, EnclosesC (E s k) (Ev s k) := by
    intro s k
    have h := (mat (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 k).1
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
    exact h
  have one : ∀ s k, ‖Ev s k‖ ≤ 1 := by
    intro s k
    have f : (orbit.torus.factor (some float64One) (T.keys k)).val = 1 := rfl
    simp only [hEv, reduceCtorEq, if_false, f, Complex.ofReal_one, one_mul]
    exact (norm_entry _ _ _ _ _).le
  have rads : ∀ s k, NonNegOrInf (E s k).rad := fun s k => (enc s k).1
  -- the sizes
  have F : ∀ x ∈ FSet M kl C, BoundR x (13 * 10 ^ 82) := fSize torus enclosed fForce M kl C
  have nS : T.N1 * T.N2 ≤ 2 * 10 ^ 8 := (Nat.mul_le_mul N1 N2).trans (by norm_num)
  have P : 3 * m ≤ 10 ^ 8 := by
    have : 3 * m * 2 ≤ 3 * m * (T.K * 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have ea0 : ∀ i, NonNegOrInf (ea i) := fun i => by
    have h := hes i
    obtain ⟨s, -, h⟩ := Prog.mem_bind.1 h
    rw [Prog.mem_pure] at h
    rw [h]; exact root_nonneg M s
  refine ⟨ea0, fun i j fa fc => ?_⟩
  change (ea i).IsFin at fa
  change (ec j).IsFin at fc
  change l2 (fun l => (a i l).val) ≤ 10 ^ 88 ∧ (ea i).val ≤ 10 ^ 88
  -- the errors of the other side are finite
  have z2nn : ∀ j p, NonNegOrInf (z2 j p) := by
    intro j p
    obtain ⟨⟨q, ν⟩, rfl⟩ := finProdFinEquiv.surjective p
    rcases hrun j q ν with ⟨-, out, D', h⟩ | ⟨Kc, size, cols, b, -, out, D', e, h, -, he⟩
    · rw [test_field_analysis_def] at h
      obtain ⟨low, -, h⟩ := Prog.mem_bind.1 h
      obtain ⟨S, hS, h⟩ := Prog.mem_bind.1 h
      obtain ⟨dist, -, h⟩ := Prog.mem_bind.1 h
      obtain ⟨largest, -, h⟩ := Prog.mem_bind.1 h
      rw [Prog.mem_pure] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, h⟩ := h
      rw [List.finRange_zero, List.foldlM_nil, Prog.mem_pure] at hS
      rw [h, hS]
      refine nonNegOrInf_add_rn M nonNegOrInf_zero ?_
      unfold zero_or_nan; split_ifs
      · exact nonNegOrInf_zero
      · exact ⟨by simp, fun h => h.elim⟩
    · rw [test_field_analysis_def] at h
      rw [he]
      obtain ⟨low, -, h⟩ := Prog.mem_bind.1 h
      obtain ⟨S, hS, h⟩ := Prog.mem_bind.1 h
      obtain ⟨dist, -, h⟩ := Prog.mem_bind.1 h
      obtain ⟨largest, -, h⟩ := Prog.mem_bind.1 h
      rw [Prog.mem_pure] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, h⟩ := h
      rw [h]
      have fold : ∀ (l : List (Fin Kc)) (acc S : Float64Val), NonNegOrInf acc →
          S ∈ l.foldlM (fun acc k => do
            let s ← row_square M (fun (_ : Fin 1) t => M.add_rn (low k t) (b k t).rad)
            pure (M.add_rn acc (s 0))) acc → NonNegOrInf S := by
        intro l
        induction l with
        | nil =>
          intro acc S hacc hS
          rw [List.foldlM_nil, Prog.mem_pure] at hS
          rw [hS]; exact hacc
        | cons k l ih =>
          intro acc S hacc hS
          rw [List.foldlM_cons] at hS
          obtain ⟨y, hy, hS⟩ := Prog.mem_bind.1 hS
          obtain ⟨sq, hsq, hy⟩ := Prog.mem_bind.1 hy
          rw [Prog.mem_pure] at hy
          refine ih y S ?_ hS
          rw [hy]
          exact nonNegOrInf_add_rn M hacc (row_square.acc M hsq 0).1.1
      refine nonNegOrInf_add_rn M (fold _ _ _ nonNegOrInf_zero hS) ?_
      unfold zero_or_nan; split_ifs
      · exact nonNegOrInf_zero
      · exact ⟨by simp, fun h => h.elim⟩
  have zfin : ∀ p, (z2 j p).IsFin := by
    obtain ⟨s, hs, h⟩ := Prog.mem_bind.1 (hzs j)
    rw [Prog.mem_pure] at h
    rw [h] at fc
    exact ((Assume.torch.sum_lower M hs (z2nn j)).2 (sqrt_rn_isFin_args M fc).1).1
  -- the matrix, as soon as there is a component and a node
  have Dsmall : ∀ (q : Fin 3) (ν : Fin m) s t, (D s t).IsFin → |(D s t).val| ≤ 102 / 100 := by
    intro q ν s t f
    have radius : ∀ s k, (E s k).rad.IsFin ∧ (E s k).rad.val ≤ 2 * u := by
      intro s k
      have zf := zfin (finProdFinEquiv (q, ν))
      rcases hrun j q ν with ⟨-, out, D', h⟩ | ⟨Kc, size, cols, b, -, out, D', e, h, -, he⟩
      · exact matrix_radius M _ E rads h zf s k
      · exact matrix_radius M b E rads h (he ▸ zf) s k
    obtain ⟨⟨k, w⟩, rfl⟩ := finProdFinEquiv.surjective t
    have small := word_small (enc s k) (radius s k).1 (radius s k).2 (one s k)
    have hw : w = 0 ∨ w = 1 := by omega
    rcases hw with rfl | rfl
    · rw [(hD s k).1] at f ⊢; exact small.1 f
    · rw [(hD s k).2] at f ⊢; exact small.2 f
  -- the samples of one row and component
  have run : ∀ (q : Fin 3) (y : Fin m → Fin (T.N1 * T.N2) → RealBall) amp e,
      (∀ ν s, (y ν s : BallOf .real) ∈ FSet M kl C) → (amp, e) ∈ analyse_samples M M0 lastError y D → ∀ ν : Fin m,
      (∀ t, (amp ν t).IsFin → |(amp ν t).val| ≤ 11 / 10 * (13 * 10 ^ 82)) ∧
        ∀ ν', NonNegOrInf (e ν') ∧ ((e ν').IsFin → (e ν').val ≤ (102 / 100 * (13 * 10 ^ 82)) ^ 2) := by
    intro q y amp e hy result ν
    have h := analyse_upper M M0 lastError last kept y D amp e (13 * 10 ^ 82) nS hZ.data.keys (by norm_num)
      (by norm_num) (fun ν s => F _ (hy ν s)) (Dsmall q ν) result
    exact ⟨h.1 ν, h.2⟩
  have err2nn : ∀ p, NonNegOrInf (err2 i p) := by
    intro p
    obtain ⟨⟨q, ν⟩, rfl⟩ := finProdFinEquiv.surjective p
    rcases hF i q with h | ⟨y, hy, amp, e, result, -, he⟩
    · rw [(h ν).2]; exact nonNegOrInf_zero
    · rw [he ν]; exact ((run q y amp e hy result ν).2 ν).1
  constructor
  · have entry : ∀ l, |(a i l).val| ≤ 11 / 10 * (13 * 10 ^ 82) := by
      intro l
      obtain ⟨⟨p, t⟩, rfl⟩ := finProdFinEquiv.surjective l
      obtain ⟨⟨q, ν⟩, rfl⟩ := finProdFinEquiv.surjective p
      change |(a i (flat q ν t)).val| ≤ _
      rcases hF i q with h | ⟨y, hy, amp, e, result, ha, -⟩
      · rw [(h ν).1 t]
        change |(0 : ℝ)| ≤ _
        norm_num
      · rw [ha ν t]
        by_cases f : (amp ν t).IsFin
        · exact (run q y amp e hy result ν).1 t f
        · have z : (amp ν t).val = 0 := by
            revert f
            cases amp ν t <;> simp [Float64Val.IsFin, Float64Val.val]
          rw [z]; norm_num
    refine (length_le small.le _ (by norm_num) entry).trans (by norm_num)
  · obtain ⟨s, hs, h⟩ := Prog.mem_bind.1 (hes i)
    rw [Prog.mem_pure] at h
    rw [h] at fa ⊢
    refine (row_error_up M hs err2nn fa P (E := 102 / 100 * (13 * 10 ^ 82)) (by norm_num) (by norm_num)
      (fun fin p => ?_)).2
    obtain ⟨⟨q, ν⟩, rfl⟩ := finProdFinEquiv.surjective p
    rcases hF i q with h | ⟨y, hy, amp, e, result, -, he⟩
    · rw [(h ν).2]
      exact sq_nonneg (102 / 100 * (13 * 10 ^ 82) : ℝ)
    · have f := fin (finProdFinEquiv (q, ν))
      rw [he ν] at f ⊢
      exact ((run q y amp e hy result ν).2 ν).2 f

end Common.Lengths
