import Audit.adjoint.NormsCellSample

/-!
# `l3_bound`: the computed sizes bound the exact sizes at the samples (lines 170-174)

`each_mode`: one component, one sample. `weighted_near`: the weighted root over the components.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root rv cv)
open adjoint.norms_stage (UP)
open arith.fma_products
open adjoint.norms.NC

namespace adjoint.norms

namespace NC

/-- The exact value of one component at one sample is at most the computed one plus the radius sum. -/
lemma each_mode {C n K : ℕ} (keys : Fin K → ℤ × ℤ) (inj : Function.Injective keys)
    (noneg : ∀ i j, keys i = -keys j → keys i = 0) (W201 : gwidth keys ≤ 201)
    (g : Fin (labels keys).card) (c : Fin C) (nd : Fin n) (s : ℤ) {N : ℕ} (tw : ℤ → ℤ → ComplexF)
    (roots : ∀ j : ℤ, ‖(tw s j).val - root N (s * j)‖ ≤ 2 * u)
    (mid : Fin C → Fin n → Fin K → ComplexF) (rad : Fin C → Fin n → Fin K → Float64Val)
    (z : Fin C → Fin n → Fin K → ℂ) {w : ComplexF}
    (P : ∀ part < 2, BoundP true part (fun j : Fin (gwidth keys) => tw s ((j : ℕ) : ℤ))
      (fun j => coefOf keys mid j (column c nd g)) (part_of w part))
    (f1 : w.1.IsFin) (f2 : w.2.IsFin)
    (encl : ∀ k, ‖z c nd k - (mid c nd k).val‖ ≤ (rad c nd k).val + 2 ^ (-1070 : ℤ)) :
    ‖∑ p : members keys g, root N (s * (place keys g p.1 : ℤ)) * exactMode (z c nd) p.1‖ ≤
      ‖w.val‖ + ((∑ p ∈ members keys g,
        ((rad c nd p.1).val + (4 * gwidth keys + 4) * u * ‖(mid c nd p.1).val‖)) + 6000 * etaMin) := by
  have u0 := u_nonneg
  have card_le : (members keys g).card ≤ 201 := by
    have a := Fintype.card_le_of_injective (β := Fin (gwidth keys))
      (fun p : members keys g => (⟨place keys g p.1, place_lt keys p.2⟩ : Fin (gwidth keys)))
      (fun a b e => place_inj keys inj noneg g (Fin.mk.inj e))
    rw [Fintype.card_coe, Fintype.card_fin] at a
    omega
  have ce := complex_error (W := gwidth keys) W201
    (x := fun j : Fin (gwidth keys) => tw s ((j : ℕ) : ℤ))
    (y := fun j : Fin (gwidth keys) => coefOf keys mid j (column c nd g))
    (w := w)
    (fun part hp => P part hp)
    (fun j => by
      have a := roots ((j : ℕ) : ℤ)
      have b := norm_le_norm_add_norm_sub' (tw s ((j : ℕ) : ℤ)).val (root N (s * ((j : ℕ) : ℤ)))
      rw [norm_root] at b
      linarith)
    f1 f2
  have col : ∀ j : Fin (gwidth keys), coefOf keys mid j (column c nd g) = coefAt keys mid c nd g j.val := by
    intro j
    have e1 : finProdFinEquiv.symm (column c nd g) = (finProdFinEquiv (c, nd), g) :=
      finProdFinEquiv.symm_apply_apply _
    have e2 : finProdFinEquiv.symm (finProdFinEquiv (c, nd)) = (c, nd) := finProdFinEquiv.symm_apply_apply _
    show coefAt keys mid (finProdFinEquiv.symm (finProdFinEquiv.symm (column c nd g)).1).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm (column c nd g)).1).2
        (finProdFinEquiv.symm (column c nd g)).2 j.val = coefAt keys mid c nd g j.val
    rw [e1]
    show coefAt keys mid (finProdFinEquiv.symm (finProdFinEquiv (c, nd))).1
        (finProdFinEquiv.symm (finProdFinEquiv (c, nd))).2 g j.val = coefAt keys mid c nd g j.val
    rw [e2]
  simp only [col] at ce
  have zz : ComplexF.val (float64Zero, float64Zero) = 0 := by
    apply Complex.ext <;> simp [ComplexF.val, val_float64Zero]
  have s1 := sum_extend (β := ℂ) (place_inj keys inj noneg g) (fun p : members keys g => place_lt keys p.2)
    (fun p => stored (mid c nd) p.1) (float64Zero, float64Zero)
    (fun (j : Fin (gwidth keys)) (y : ComplexF) => (tw s ((j : ℕ) : ℤ)).val * y.val)
    (fun j => by rw [zz, mul_zero])
  have s2' := sum_extend (β := ℝ) (place_inj keys inj noneg g) (fun p : members keys g => place_lt keys p.2)
    (fun p => stored (mid c nd) p.1) (float64Zero, float64Zero)
    (fun (_ : Fin (gwidth keys)) (y : ComplexF) => ‖y.val‖) (fun _ => by rw [zz, norm_zero])
  unfold coefAt at ce
  rw [s1, s2'] at ce
  have se := sample_error (α := members keys g) (W := gwidth keys) (by
      rw [Fintype.card_coe]; exact card_le)
    (f := w.val) (x := fun p => (tw s (place keys g p.1 : ℤ)).val)
    (rt := fun p => root N (s * (place keys g p.1 : ℤ)))
    (y := fun p => (stored (mid c nd) p.1).val) (ex := fun p => exactMode (z c nd) p.1)
    (e := fun p => (rad c nd p.1.1).val) rfl ce
    (fun p => roots _) (fun p => norm_root _ _) (fun p => by
      rw [(stored_val (mid c nd) (z c nd) p.1).2, norm_sub_rev]
      have a := encl p.1.1
      have b : (2 : ℝ) ^ (-1070 : ℤ) = 16 * etaMin := by
        rw [etaMin_eq, show (-1070 : ℤ) = 4 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]
        norm_num
      rwa [b] at a)
  have Ee : ∑ p : members keys g, ((rad c nd p.1.1).val + (4 * gwidth keys + 4) * u * ‖(stored (mid c nd) p.1).val‖) =
      ∑ p ∈ members keys g, ((rad c nd p.1).val + (4 * gwidth keys + 4) * u * ‖(mid c nd p.1).val‖) := by
    refine (Finset.sum_coe_sort (members keys g)
      (fun p => (rad c nd p.1).val + (4 * gwidth keys + 4) * u * ‖(stored (mid c nd) p).val‖)).trans ?_
    exact Finset.sum_congr rfl fun p _ => by rw [(stored_val (mid c nd) (z c nd) p).1]
  rw [Ee] at se
  linarith

/-- Lines 173-174: from the components to the size that is squared. -/
lemma weighted_near (M : ArithModel) {C : ℕ} (C9 : C ≤ 9) {cw : Fin C → Float64Val} {cc E : Fin C → ℝ}
    {y : Fin C → ℂ} {x : Fin C → ComplexF} {S err : Float64Val} {cm : ℝ}
    (each : ∀ c, ‖y c‖ ≤ ‖(x c).val‖ + (E c + 6000 * etaMin)) (cc_le : ∀ c, 0 ≤ cc c ∧ cc c ≤ (cw c).val)
    (cw0 : ∀ c, 0 ≤ (cw c).val) (cm_ge : ∀ c, (cw c).val ≤ cm) (cm0 : 0 ≤ cm) (cm1 : cm ≤ 10 ^ 20)
    (E0 : ∀ c, 0 ≤ E c)
    (mlow : Real.sqrt (∑ c, (cw c).val * (((x c).1.val) ^ 2 + ((x c).2.val) ^ 2)) ≤
      (1 + 1 / 10 ^ 12) * (M.sqrt_rn S).val + 1 / 10 ^ 150)
    (elow : Real.sqrt cm * (∑ c, E c) - 1 / 10 ^ 300 ≤ err.val)
    (S_nn : NonNegOrInf S) (mf : (M.sqrt_rn S).IsFin) (err_nn : NonNegOrInf err)
    (fh : (M.add_rn (M.mul_rn (M.sqrt_rn S) (UP M)) err).IsFin) :
    Real.sqrt (∑ c, cc c * ‖y c‖ ^ 2) ≤
      (1 + 2 * u) * (M.add_rn (M.mul_rn (M.sqrt_rn S) (UP M)) err).val + 2 / 10 ^ 150 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have es := eta_small
  have hu := u_val
  have UPf := UP_low M
  have UPn : NonNegOrInf (UP M) := nonNegOrInf_of_fin UPf.1 (le_trans (by bnum) UPf.2)
  have δ0 : 0 ≤ 6000 * etaMin := by linarith
  have q1 : Real.sqrt cm ≤ 10 ^ 10 := by
    rw [Real.sqrt_le_left (by bnum)]
    exact cm1.trans (by bnum)
  have step1 : Real.sqrt (∑ c, cc c * ‖y c‖ ^ 2) ≤
      Real.sqrt (∑ c, (cw c).val * (‖(x c).val‖ + (E c + 6000 * etaMin)) ^ 2) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun c _ => ?_)
    exact mul_le_mul (cc_le c).2 (pow_le_pow_left₀ (norm_nonneg _) (each c) 2) (sq_nonneg _) (cw0 c)
  have step2 := sqrt_weighted_add Finset.univ (fun c => (cw c).val) (fun c => ‖(x c).val‖)
    (fun c => E c + 6000 * etaMin) (fun c _ => cw0 c)
  have step3 := sqrt_weighted_le Finset.univ (fun c => (cw c).val) (fun c => E c + 6000 * etaMin) (cm := cm)
    (fun c _ => cm_ge c) cm0 (fun c _ => add_nonneg (E0 c) δ0)
  have step4 : Real.sqrt cm * ∑ c, (E c + 6000 * etaMin) ≤ Real.sqrt cm * (∑ c, E c) + 1 / 10 ^ 300 := by
    rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine add_le_add le_rfl ?_
    have a : (C : ℝ) * (6000 * etaMin) ≤ 9 * (6000 * etaMin) := mul_le_mul_of_nonneg_right (by exact_mod_cast C9) δ0
    have b := mul_le_mul q1 a (mul_nonneg (Nat.cast_nonneg _) δ0) (by bnum : (0 : ℝ) ≤ 10 ^ 10)
    refine b.trans ?_
    have e : (10 : ℝ) ^ 10 * (9 * (6000 * etaMin)) = (10 ^ 10 * 9 * 6000) * etaMin := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left es (by bnum)).trans ?_
    bnum
  have Tn : Real.sqrt (∑ c, (cw c).val * ‖(x c).val‖ ^ 2) ≤
      (1 + 1 / 10 ^ 12) * (M.sqrt_rn S).val + 1 / 10 ^ 150 := by
    refine le_trans (le_of_eq ?_) mlow
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun c _ => ?_)
    have e : ‖(x c).val‖ ^ 2 = (x c).1.val ^ 2 + (x c).2.val ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (x c).1.val * (x c).1.val + (x c).2.val * (x c).2.val = _
      ring
    rw [e]
  have Gb : Real.sqrt (∑ c, cc c * ‖y c‖ ^ 2) ≤ (1 + 1 / 10 ^ 12) * (M.sqrt_rn S).val + 1 / 10 ^ 150 +
      err.val + 2 / 10 ^ 300 := by
    have two : (1 : ℝ) / 10 ^ 300 + 1 / 10 ^ 300 = 2 / 10 ^ 300 := by ring
    linarith
  set m := (M.sqrt_rn S).val with hm
  have m0 : 0 ≤ m := (sqrt_nni M S_nn).2 mf
  obtain ⟨fm, fe, a0, b0, low⟩ := add_low M fh (nonNegOrInf_mul_rn M (sqrt_nni M S_nn) UPn) err_nn
  have mu : (1 - u) * (m * (1 + 9 / 10 ^ 10)) - etaMin / 2 ≤ (M.mul_rn (M.sqrt_rn S) (UP M)).val :=
    mul_low M fm m0 (by bnum) le_rfl UPf.2
  have mu' : (1 + 1 / 10 ^ 12) * m - etaMin / 2 ≤ (M.mul_rn (M.sqrt_rn S) (UP M)).val := by
    have k : (1 + 1 / 10 ^ 12 : ℝ) ≤ (1 - u) * (1 + 9 / 10 ^ 10) := by rw [hu]; bnum
    have := mul_le_mul_of_nonneg_right k m0
    linarith
  have hlow : (M.mul_rn (M.sqrt_rn S) (UP M)).val + err.val ≤
      (1 + 2 * u) * (M.add_rn (M.mul_rn (M.sqrt_rn S) (UP M)) err).val := by
    have c : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; bnum
    have d := mul_le_mul_of_nonneg_right c (add_nonneg a0 b0)
    have g' := mul_le_mul_of_nonneg_left low (show 0 ≤ 1 + 2 * u by linarith)
    linarith
  have tiny : (1 : ℝ) / 10 ^ 150 + 2 / 10 ^ 300 + etaMin / 2 ≤ 2 / 10 ^ 150 := by
    have a : etaMin ≤ 1 / 10 ^ 300 := es.trans (by bnum)
    have b : 3 * (1 / 10 ^ 300) ≤ (1 : ℝ) / 10 ^ 150 := by bnum
    have e1 : (2 : ℝ) / 10 ^ 300 = 2 * (1 / 10 ^ 300) := (mul_one_div _ _).symm
    have e2 : (2 : ℝ) / 10 ^ 150 = 2 * (1 / 10 ^ 150) := (mul_one_div _ _).symm
    rw [e1, e2]
    generalize (1 : ℝ) / 10 ^ 300 = p at a b ⊢
    generalize (1 : ℝ) / 10 ^ 150 = q at b ⊢
    linarith
  linarith

end NC

end adjoint.norms
