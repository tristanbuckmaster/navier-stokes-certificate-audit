import Audit.holds.MergeProofs

/-!
# `holds/merge.py`: results exist, and the two joined inequalities of the page

`merge_parts.errors` and `merge_parts` are relations (the order of a matrix product and of a sum is not known), so it
is shown here that they have results. The page states, as "Both ways", two inequalities that follow from
`merge_parts.contract`; they are stated and proved here.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult leftDotTree leftDotTree_leafPairs)

namespace holds.merge

/-! ## Results exist -/

/-- A product of two vectors has a result. -/
lemma dot_has (M : ArithModel) {N : ℕ} (a b : Fin N → Float64Val) : ∃ r, r ∈ dot M a b := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact ⟨float64Zero, Prog.mem_any.2 (Or.inr ⟨h, rfl⟩)⟩
  · exact ⟨_, Prog.mem_any.2 (Or.inl ⟨leftDotTree h a b, by rw [leftDotTree_leafPairs], rfl⟩)⟩

/-- The lines on the errors of one cell have a result, for all inputs. -/
theorem merge_parts.errors.exists_result (M : ArithModel) {nm : ℕ} (mode : Fin nm → ℤ × ℤ)
    (e : Fin nm → Fin 2 → Float64Val) (J : ℤ) : ∃ out, out ∈ merge_parts.errors M mode e J := by
  unfold merge_parts.errors
  refine Prog.exists_bind (dot_has M _ _) fun _ _ => ?_
  refine Prog.exists_bind (dot_has M _ _) fun _ _ => ?_
  refine Prog.exists_bind (dot_has M _ _) fun _ _ => ?_
  exact Prog.exists_pure _

/-- One step of a `do` block with a chosen value. -/
private lemma step {α β : Type} {p : Prog α} {f : α → Prog β} (a : α) (ha : a ∈ p) (h : ∃ b, b ∈ f a) :
    ∃ b, b ∈ p >>= f := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, Prog.mem_bind.2 ⟨a, ha, hb⟩⟩

/-- A finite double between 0 and `B`. -/
private def Upto (x : Float64Val) (B : ℝ) : Prop := x.IsFin ∧ 0 ≤ x.val ∧ x.val ≤ B

private lemma pow_unbounded {k : ℕ} : IsFloat64Unbounded ((2 : ℝ) ^ k) := by
  have h := isFloat64Unbounded_zpow (e := (k : ℤ)) (by omega)
  rwa [zpow_natCast] at h

private lemma pow_omega {k : ℕ} (hk : k ≤ 1023) : (2 : ℝ) ^ k ≤ omegaMax := by
  have h := two_zpow_le_omegaMax (e := (k : ℤ)) (by exact_mod_cast hk)
  rwa [zpow_natCast] at h

private lemma round_upto (M : ArithModel) {x : ℝ} {k : ℕ} (hk : k ≤ 1023) (h0 : 0 ≤ x) (h : x ≤ 2 ^ k) :
    |M.rn x| ≤ omegaMax ∧ 0 ≤ M.rn x ∧ M.rn x ≤ 2 ^ k := by
  have l : M.rn x ≤ 2 ^ k := (rn_mono M h).trans_eq (rn_of_unbounded M pow_unbounded)
  have n := rn_nonneg M h0
  exact ⟨by rw [abs_of_nonneg n]; exact l.trans (pow_omega hk), n, l⟩

private lemma upto_lit (M : ArithModel) {x : ℝ} (k : ℕ) (h0 : 0 ≤ x) (h : x ≤ 2 ^ k) (hk : k ≤ 1023) :
    Upto (lit M x) (2 ^ k) := by
  have r := round_upto M hk h0 h
  have l := lit_val M (x := x) (by rw [abs_of_nonneg h0]; exact h.trans (pow_omega hk))
  exact ⟨l.1, by rw [l.2]; exact r.2.1, by rw [l.2]; exact r.2.2⟩

private lemma upto_mul (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Upto a A) (hb : Upto b B) (k : ℕ)
    (h : A * B ≤ 2 ^ k) (hk : k ≤ 1023) : Upto (M.mul_rn a b) (2 ^ k) := by
  have h0 : 0 ≤ a.val * b.val := mul_nonneg ha.2.1 hb.2.1
  have r := round_upto M hk h0 ((mul_le_mul ha.2.2 hb.2.2 hb.2.1 (ha.2.1.trans ha.2.2)).trans h)
  have f : (M.mul_rn a b).IsFin := (mul_rn_isFin_iff M).2 ⟨ha.1, hb.1, r.1⟩
  exact ⟨f, by rw [mul_rn_val M f]; exact r.2.1, by rw [mul_rn_val M f]; exact r.2.2⟩

private lemma upto_add (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Upto a A) (hb : Upto b B) (k : ℕ)
    (h : A + B ≤ 2 ^ k) (hk : k ≤ 1023) : Upto (M.add_rn a b) (2 ^ k) := by
  have h0 : 0 ≤ a.val + b.val := add_nonneg ha.2.1 hb.2.1
  have r := round_upto M hk h0 ((add_le_add ha.2.2 hb.2.2).trans h)
  have f : (M.add_rn a b).IsFin := (add_rn_isFin_iff M).2 ⟨ha.1, hb.1, r.1⟩
  exact ⟨f, by rw [add_rn_val M f]; exact r.2.1, by rw [add_rn_val M f]; exact r.2.2⟩

/-- A product with the factor 0 is 0. -/
private lemma zero_times (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hz : a.val = 0) (hb : b.IsFin) :
    (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = 0 := by
  have f : (M.mul_rn a b).IsFin := (mul_rn_isFin_iff M).2
    ⟨ha, hb, by rw [hz, zero_mul, rn_zero, abs_zero]; exact omegaMax_nonneg⟩
  exact ⟨f, by rw [mul_rn_val M f, hz, zero_mul, rn_zero]⟩

/-- The root of 0 may be 0. -/
private lemma root_zero {x : Float64Val} (hx : x.IsFin) (hz : x.val = 0) : float64Zero ∈ pow_half x :=
  Prog.mem_any.2 fun _ => ⟨hx, hz.ge, by rw [val_float64Zero, hz, Real.sqrt_zero, sub_zero, abs_zero, mul_zero]⟩

/-- The rounded square root of a number that is not small is admitted by `pow_half`. -/
private lemma root_upto (M : ArithModel) {x : Float64Val} {k : ℕ} (hx : x.IsFin) (h1 : 1 / 2 ≤ x.val)
    (h2 : x.val ≤ 2 ^ k) (hk : k ≤ 1023) : M.sqrt_rn x ∈ pow_half x ∧ Upto (M.sqrt_rn x) (2 ^ k) := by
  have x0 : 0 ≤ x.val := le_trans (by norm_num) h1
  set s := Real.sqrt x.val with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have sk : s ≤ 2 ^ k := Real.sqrt_le_iff.2
    ⟨by positivity, h2.trans (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero)⟩
  have s12 : 1 / 2 ≤ s := Real.le_sqrt_of_sq_le (le_trans (by norm_num) h1)
  have r := round_upto M hk s0 sk
  have e : M.sqrt_rn x = roundRNVal M.rn M.rn_mem s := sqrt_rn_finite M hx x0
  have f : (M.sqrt_rn x).IsFin := by rw [e, roundRNVal_isFin_iff]; exact r.1
  have v : (M.sqrt_rn x).val = M.rn s := by
    rw [e] at f ⊢
    exact roundRNVal_val M f
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |s| := by
    rw [abs_of_nonneg s0]
    refine le_trans ?_ s12
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have err := rn_rel_err_of_ge M big
  rw [abs_of_nonneg s0] at err
  refine ⟨Prog.mem_any.2 fun _ => ⟨hx, x0, ?_⟩, f, by rw [v]; exact r.2.1, by rw [v]; exact r.2.2⟩
  rw [v, ← hs]
  refine err.trans (mul_le_mul_of_nonneg_right ?_ s0)
  have := u_nonneg
  linarith

/-- The whole step has a result, for data that satisfy the hypotheses of `merge_parts.contract` (the data of the
example in `merge.lean`: one hold, no cell, `G = 1`, no columns). All numbers of this result are finite. -/
theorem merge_parts.exists_result (M : ArithModel) :
    ∃ g : Fin 3 → Fin 1 → Fin 1 → Float64Val, 18 / 10 ^ 5 < ∑ i, (merge_parts.GH M g i i).val ∧
      ∃ out, out ∈ merge_parts M (fun (a : Fin 0) => a.elim0) (fun (q : Fin 0) => q.elim0)
        (fun (q : Fin 0) => q.elim0) (fun (q : Fin 0) => q.elim0) g 0 3 (fun _ => float64Zero)
        (fun _ => float64Zero) float64Zero (39 / 50) := by
  have zf := isFin_float64Zero
  have z0 : float64Zero.val = 0 := val_float64Zero
  have Z : Upto float64Zero (2 ^ 0) := ⟨zf, z0.ge, by rw [z0]; positivity⟩
  have O : Upto float64One (2 ^ 0) :=
    ⟨isFin_float64One, by rw [val_float64One]; norm_num, by rw [val_float64One]; norm_num⟩
  have T : Upto float64Two (2 ^ 1) :=
    ⟨isFin_float64Two, by rw [val_float64Two]; norm_num, by rw [val_float64Two]; norm_num⟩
  have u1 : IsFloat64Unbounded 1 := by simpa using pow_unbounded (k := 0)
  have u2 : IsFloat64Unbounded 2 := by simpa using pow_unbounded (k := 1)
  have r1 : M.rn 1 = 1 := rn_one M
  have r2' : M.rn 2 = 2 := rn_of_unbounded M u2
  set g : Fin 3 → Fin 1 → Fin 1 → Float64Val := fun p _ _ => if p = 0 then float64One else float64Zero with hg
  have addz : ∀ a b : Float64Val, a.IsFin → b.IsFin → ∀ z : ℝ, a.val + b.val = z → IsFloat64Unbounded z →
      |z| ≤ omegaMax → (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = z := by
    intro a b ha hb z e hz hz'
    have f : (M.add_rn a b).IsFin := (add_rn_isFin_iff M).2 ⟨ha, hb, by rw [e, rn_of_unbounded M hz]; exact hz'⟩
    exact ⟨f, by rw [add_rn_val M f, e, rn_of_unbounded M hz]⟩
  have a1 : |(1 : ℝ)| ≤ omegaMax := by rw [abs_one]; simpa using pow_omega (k := 0) (by norm_num)
  have a2 : |(2 : ℝ)| ≤ omegaMax := by rw [abs_two]; simpa using pow_omega (k := 1) (by norm_num)
  have S : (merge_parts.gram_sum M g 0 0).IsFin ∧ (merge_parts.gram_sum M g 0 0).val = 1 := by
    have h0 : g 0 0 0 = float64One := rfl
    have h1 : g 1 0 0 = float64Zero := rfl
    have h2 : g 2 0 0 = float64Zero := rfl
    unfold merge_parts.gram_sum
    rw [h0, h1, h2]
    have s1 := addz float64Zero float64One zf isFin_float64One 1 (by rw [z0, val_float64One, zero_add]) u1 a1
    have s2 := addz _ float64Zero s1.1 zf 1 (by rw [s1.2, z0, add_zero]) u1 a1
    exact addz _ float64Zero s2.1 zf 1 (by rw [s2.2, z0, add_zero]) u1 a1
  have GH1 : (merge_parts.GH M g 0 0).IsFin ∧ (merge_parts.GH M g 0 0).val = 1 := by
    have s := addz _ _ S.1 S.1 2 (by rw [S.2]; norm_num) u2 a2
    have two0 : float64Two.val ≠ 0 := by rw [val_float64Two]; norm_num
    have q : (M.add_rn (merge_parts.gram_sum M g 0 0) (merge_parts.gram_sum M g 0 0)).val / float64Two.val = 1 := by
      rw [s.2, val_float64Two]; norm_num
    have f : (M.div_rn (M.add_rn (merge_parts.gram_sum M g 0 0) (merge_parts.gram_sum M g 0 0)) float64Two).IsFin := by
      rw [div_rn_finite M s.1 isFin_float64Two two0, roundRNVal_isFin_iff, q, r1]
      exact a1
    unfold merge_parts.GH
    exact ⟨f, by rw [div_rn_val M s.1 isFin_float64Two f, q, r1]⟩
  have tr : 18 / 10 ^ 5 < ∑ i, (merge_parts.GH M g i i).val := by
    rw [Fin.sum_univ_one, GH1.2]; norm_num
  refine ⟨g, tr, ?_⟩
  -- the fixed numbers
  have U : Upto (UP M) (2 ^ 1) := by
    unfold UP
    exact upto_add M O (upto_lit M 0 (by positivity) (by norm_num) (by norm_num)) 1 (by norm_num) (by norm_num)
  have L4 : Upto (lit M 4) (2 ^ 2) := upto_lit M 2 (by norm_num) (by norm_num) (by norm_num)
  have Lpi : Upto (lit M Real.pi) (2 ^ 2) :=
    upto_lit M 2 Real.pi_pos.le (Real.pi_le_four.trans (by norm_num)) (by norm_num)
  have Lk : Upto (lit M (1001 / 1000)) (2 ^ 1) := upto_lit M 1 (by norm_num) (by norm_num) (by norm_num)
  have Le : Upto (lit M (1 / 10 ^ 9)) (2 ^ 0) := upto_lit M 0 (by positivity) (by norm_num) (by norm_num)
  -- a zero under a root, times 4, times pi
  have four_pi : ∀ x : Float64Val, x.IsFin → x.val = 0 →
      (M.mul_rn (M.mul_rn x (lit M 4)) (lit M Real.pi)).IsFin ∧
        (M.mul_rn (M.mul_rn x (lit M 4)) (lit M Real.pi)).val = 0 := by
    intro x hx hz
    have p := zero_times M hx hz L4.1
    exact zero_times M p.1 p.2 Lpi.1
  have psum : ∀ {n : ℕ} (x : Fin n → Float64Val), (∀ i, x i = float64Zero) → float64Zero ∈ python_sum x := by
    intro n x hx
    refine Prog.mem_any.2 fun _ => ⟨fun i => by rw [hx]; exact zf, fun _ => ?_⟩
    simp only [hx, z0, Finset.sum_const_zero, sub_zero, abs_zero, mul_zero, le_refl]
  -- the proposal for the eigenvalue
  set lam := M.mul_rn float64Two (lit M (1001 / 1000)) with hlam
  have lam4 : Upto lam (2 ^ 2) := upto_mul M T Lk 2 (by norm_num) (by norm_num)
  have lam2 : 2 ≤ lam.val := by
    have k1 : (1 : ℝ) ≤ (lit M (1001 / 1000)).val := by
      rw [(lit_val M (x := 1001 / 1000) (by
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1001 / 1000)]
        exact le_trans (by norm_num) (pow_omega (k := 1) (by norm_num)))).2]
      exact r1.ge.trans (rn_mono M (by norm_num))
    rw [hlam, mul_rn_val M lam4.1, val_float64Two]
    exact r2'.ge.trans (rn_mono M (by linarith))
  have piv : positive_definite.Pivots 1 (merge_parts.shifted M lam (merge_parts.GH M g)) := by
    refine ⟨?_, trivial⟩
    unfold merge_parts.shifted
    rw [if_pos rfl, GH1.2]
    linarith
  -- the second bound of the norm: all finite
  have G : Upto (merge_parts.GH M g 0 0) (2 ^ 0) :=
    ⟨GH1.1, by rw [GH1.2]; norm_num, by rw [GH1.2]; norm_num⟩
  set tr1 := merge_parts.GH M g 0 0 with htr1
  have arg4 : Upto (M.add_rn lam (M.mul_rn (lit M (1 / 10 ^ 9)) tr1)) (2 ^ 3) :=
    upto_add M lam4 (upto_mul M Le G 0 (by norm_num) (by norm_num)) 3 (by norm_num) (by norm_num)
  have arg1 : 1 / 2 ≤ (M.add_rn lam (M.mul_rn (lit M (1 / 10 ^ 9)) tr1)).val := by
    have p := upto_mul M Le G 0 (by norm_num) (by norm_num)
    rw [add_rn_val M arg4.1]
    have h : (1 : ℝ) ≤ lam.val + (M.mul_rn (lit M (1 / 10 ^ 9)) tr1).val := by have := p.2.1; linarith
    exact le_trans (by norm_num) (r1.ge.trans (rn_mono M h))
  have rootL := root_upto M arg4.1 arg1 arg4.2.2 (by norm_num)
  have W : Upto (lit M ((39 / 50 : ℚ) : ℝ)) (2 ^ 0) := by
    refine upto_lit M 0 ?_ ?_ (by norm_num) <;> push_cast <;> norm_num
  have W1 : 1 / 2 ≤ (lit M ((39 / 50 : ℚ) : ℝ)).val := by
    have h : (1 / 2 : ℝ) ≤ ((39 / 50 : ℚ) : ℝ) := by push_cast; norm_num
    have l := lit_val M (x := ((39 / 50 : ℚ) : ℝ)) (by
      rw [abs_of_nonneg (le_trans (by norm_num) h)]
      refine le_trans ?_ (pow_omega (k := 0) (by norm_num))
      push_cast; norm_num)
    have half : IsFloat64Unbounded (1 / 2 : ℝ) := by
      have p := isFloat64Unbounded_zpow (e := -1) (by norm_num)
      rwa [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at p
    rw [l.2]
    exact (rn_of_unbounded M half).ge.trans (rn_mono M h)
  have rootW := root_upto M W.1 W1 W.2.2 (by norm_num)
  -- the program
  rw [merge_parts_def]
  refine step (fun q => q.elim0) (Prog.mem_each.2 fun q => q.elim0) ?_
  refine step () (Prog.mem_require.2 (by unfold u; norm_num)) ?_
  refine step float64Zero (psum _ fun _ => rfl) ?_
  refine step float64Zero (psum _ fun _ => rfl) ?_
  refine step float64Two (Prog.mem_any.2 trivial) ?_
  refine step () (Prog.mem_require.2 ⟨lam4.1, fun i j => ?_, piv⟩) ?_
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact GH1.1
  refine step (fun q => q.elim0) (Prog.mem_each.2 fun q => q.elim0) ?_
  refine step float64Zero (Or.inr ⟨rfl, rfl⟩) ?_
  have A := four_pi float64Zero zf z0
  have B := zero_times M A.1 A.2 U.1
  refine step float64Zero (root_zero B.1 B.2) ?_
  refine step float64Zero (root_zero zf z0) ?_
  have leaf : tr1 ∈ torch.sum M fun i => merge_parts.GH M g i i :=
    Prog.mem_any.2 (Or.inl ⟨NSOrbit.OutsideFactsV2.SumTree.leaf tr1, by
      simp [NSOrbit.OutsideFactsV2.SumTree.leafVals, htr1, List.ofFn_succ], rfl⟩)
  refine step tr1 leaf ?_
  refine step _ rootL.1 ?_
  refine step float64Zero (root_zero zf z0) ?_
  refine step _ rootW.1 ?_
  refine step float64Zero (psum _ fun q => q.elim0) ?_
  refine step float64Zero (psum _ fun q => q.elim0) ?_
  have C := four_pi float64Zero zf z0
  refine step float64Zero (root_zero C.1 C.2) ?_
  refine step float64Zero (root_zero C.1 C.2) ?_
  -- the texts: every number is finite
  have P := zero_times M zf z0 U.1
  obtain ⟨q_b, hb⟩ := _exact.exists_result M P.1
  refine step q_b hb ?_
  refine step q_b hb ?_
  have frob : Upto (M.add_rn float64Zero float64Zero) (2 ^ 1) :=
    upto_add M Z Z 1 (by norm_num) (by norm_num)
  have op : Upto (M.add_rn (M.mul_rn (lit M (1001 / 1000))
      (M.add_rn (M.sqrt_rn (M.add_rn lam (M.mul_rn (lit M (1 / 10 ^ 9)) tr1))) float64Zero)) float64Zero) (2 ^ 6) :=
    upto_add M (upto_mul M Lk (upto_add M rootL.2 Z 4 (by norm_num) (by norm_num)) 5 (by norm_num) (by norm_num))
      Z 6 (by norm_num) (by norm_num)
  have smaller : Upto (py_min (M.add_rn float64Zero float64Zero) (M.add_rn (M.mul_rn (lit M (1001 / 1000))
      (M.add_rn (M.sqrt_rn (M.add_rn lam (M.mul_rn (lit M (1 / 10 ^ 9)) tr1))) float64Zero)) float64Zero))
      (2 ^ 6) := by
    unfold py_min
    split_ifs
    exacts [op, ⟨frob.1, frob.2.1, frob.2.2.trans (by norm_num)⟩]
  have xi := upto_mul M smaller U 7 (by norm_num) (by norm_num)
  obtain ⟨q_Xi, hXi⟩ := _exact.exists_result M xi.1
  refine step q_Xi hXi ?_
  obtain ⟨q_0, h0⟩ := _exact.exists_result M zf
  refine step q_0 h0 ?_
  have chi := upto_mul M (upto_add M (upto_mul M (upto_mul M rootW.2 U 1 (by norm_num) (by norm_num)) xi 8
    (by norm_num) (by norm_num)) Z 9 (by norm_num) (by norm_num)) U 10 (by norm_num) (by norm_num)
  obtain ⟨q_chi, hchi⟩ := _exact.exists_result M chi.1
  refine step q_chi hchi ?_
  refine step q_0 h0 ?_
  refine step q_0 h0 ?_
  exact Prog.exists_pure _

/-! ## The two joined inequalities (page, "Both ways") -/

open Classical in
/-- The page: `sqrt w0 N + |c| rho <= |c| eps_chi`, and the same with the second bound of the norm in place of
`eps_Xi`. The hypotheses are those of `merge_parts.contract` and `rX = 0 → rho = 0`: `rho` is a sum over the cells that
have columns, so it is 0 if there is none. -/
def merge_parts.both.Contract : Prop :=
  ∀ (M : ArithModel) (k nm nc ncX nK : ℕ) (mode : Fin nm → ℤ × ℤ)
    (eb2 : Fin nc → Fin nm → Fin 2 → Float64Val) (eX2 : Fin ncX → Fin nm → Float64Val) (J : Fin nc → ℤ)
    (g : Fin 3 → Fin k → Fin k → Float64Val) (n1 n2 : ℕ) (tl r2 : Fin 3 → Float64Val) (rX : Float64Val) (w0 : ℚ)
    (Ib : Fin nc → Fin nm → Fin 2 → ℝ) (IX : Fin ncX → Fin nm → ℝ) (G : Fin 3 → Fin k → Fin k → ℝ)
    (n1p n2p : Fin 3 → ℕ) (rho : ℝ) (E : Type) [SeminormedAddCommGroup E] [NormedSpace ℝ E] (D P : Fin k → E)
    (_ : Fields E (nK := nK) mode IX G tl r2 D P),
    nc ≤ 8000 → ncX ≤ 8000 → k ≤ 1000 → ((∃ p i j, (g p i j).val ≠ 0) → 2400 * nm ≤ n1) →
    (∀ q a κ, (eb2 q a κ).IsFin ∧ 0 ≤ Ib q a κ ∧ Ib q a κ ≤ (eb2 q a κ).val ∧
      ((eb2 q a κ).val = 0 ∨ 1 / 10 ^ 201 ≤ (eb2 q a κ).val)) →
    (∀ q a, (eX2 q a).IsFin ∧ 0 ≤ IX q a ∧ IX q a ≤ (eX2 q a).val ∧
      ((eX2 q a).val = 0 ∨ 1 / 10 ^ 201 ≤ (eX2 q a).val)) →
    (∀ p, PartGram k (g p) (G p) (n1p p) (n2p p)) → (∀ p, n1p p ≤ n1) → (∑ p, n2p p) + 3 ≤ n2 →
    ((n1 : ℝ) + n2 + 1) * u ≤ 52 / 10 ^ 12 → 18 / 10 ^ 5 < ∑ i, (merge_parts.GH M g i i).val →
    (0 ≤ rho ∧ (1 + 9 / 10 ^ 10) * (rho + 98 / 100 / 10 ^ 30) ≤ rX.val) ∨
      (nK = 0 ∧ rX.val = 0 ∧ ∀ p, (r2 p).val = 0) →
    1 / 10 ^ 100 ≤ w0 → w0 ≤ 39 / 50 → (rX.val = 0 → rho = 0) →
    ∀ out ∈ merge_parts M mode eb2 eX2 J g n1 n2 tl r2 rX w0, ∀ y : Fin k → ℝ,
      Real.sqrt (w0 : ℝ) * ‖∑ h, y h • (D h + P h)‖ + Real.sqrt (∑ i, y i ^ 2) * rho
          ≤ Real.sqrt (∑ i, y i ^ 2) * (out.eps_chi : ℝ) ∧
      Real.sqrt (w0 : ℝ) * ‖∑ h, y h • (D h + P h)‖ + Real.sqrt (∑ i, y i ^ 2) * rho
          ≤ Real.sqrt (w0 : ℝ) * (1001 / 1000 * (Real.sqrt (∑ i, ∑ j, y i * y j * ∑ p, G p i j)
                + Real.sqrt (∑ i, y i ^ 2) * Real.sqrt (out.ET : ℝ))
              + Real.sqrt (∑ i, y i ^ 2) * Real.sqrt (out.round_Xi2 : ℝ))
            + Real.sqrt (∑ i, y i ^ 2) * (out.round_Xh : ℝ)

theorem merge_parts.both.contract : merge_parts.both.Contract := by
  intro M k nm nc ncX nK mode eb2 eX2 J g n1 n2 tl r2 rX w0 Ib IX G n1p n2p rho E _ _ D P F hnc hncX hk hlen heb
    heX hP hn1 hn2 hN htr hcase hw1 hw2 hrho out hout y
  have c := merge_parts.contract M k nm nc ncX nK mode eb2 eX2 J g n1 n2 tl r2 rX w0 Ib IX G n1p n2p rho E D P F
    hnc hncX hk hlen heb heX hP hn1 hn2 hN htr hcase hw1 hw2 out hout
  obtain ⟨_, _, _, _, h, _, _⟩ := c
  obtain ⟨dle, first, second, Xh, Xz, CHI⟩ := h
  set delta : ℝ := if rX.val = 0 then 0 else 90 * (F.Lam / 10 ^ 266 + 1 / 10 ^ 150) with hdelta
  set Y := Real.sqrt (∑ i, y i ^ 2) with hY
  have Y0 : 0 ≤ Y := Real.sqrt_nonneg _
  set w := Real.sqrt (w0 : ℝ) with hw
  have w0' : 0 ≤ w := Real.sqrt_nonneg _
  have w1 : w ≤ 1 := by
    have h1 : (w0 : ℝ) ≤ 1 := by
      have h2 : w0 ≤ 1 := hw2.trans (by norm_num)
      exact_mod_cast h2
    exact Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; exact h1⟩
  have pay : w * delta + rho ≤ (out.round_Xh : ℝ) := by
    by_cases z : rX.val = 0
    · rw [hrho z, Xz z, hdelta, if_pos z]
      simp
    · have d0 : 0 ≤ delta := by
        rw [hdelta, if_neg z]
        have := F.Lam_nonneg
        positivity
      have h1 : w * delta ≤ delta := mul_le_of_le_one_left d0 w1
      have h2 : (1 : ℝ) / 10 ^ 31 ≤ 97 / 100 / 10 ^ 30 := by norm_num
      have h3 := Xh z
      linarith
  have pay' := mul_le_mul_of_nonneg_left pay Y0
  constructor
  · have a := mul_le_mul_of_nonneg_left (first y) w0'
    have b := mul_le_mul_of_nonneg_left CHI Y0
    have e : w * (Y * ((out.eps_Xi : ℝ) + delta)) + Y * rho
        = Y * (w * (out.eps_Xi : ℝ)) + Y * (w * delta + rho) := by ring
    have e' : Y * (w * (out.eps_Xi : ℝ) + (out.round_Xh : ℝ))
        = Y * (w * (out.eps_Xi : ℝ)) + Y * (out.round_Xh : ℝ) := by ring
    linarith
  · have a := mul_le_mul_of_nonneg_left (second y) w0'
    rw [mul_add] at a
    have e : w * (Y * delta) + Y * rho = Y * (w * delta + rho) := by ring
    linarith

end holds.merge

#print axioms holds.merge.merge_parts.errors.exists_result
#print axioms holds.merge.merge_parts.exists_result
#print axioms holds.merge.merge_parts.both.contract
