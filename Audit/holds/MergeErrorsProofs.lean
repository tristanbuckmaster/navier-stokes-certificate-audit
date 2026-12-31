import Audit.holds.merge
import Audit.holds.EnclosuresErrorsHelp
import Batteries.Tactic.OpenPrivate

/-!
# `holds/merge.py`: the proof of `merge_parts.errors.contract`

The statement is in `merge.lean`. `merge_parts.contract` is proved in `MergeProofs.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)

open private eta_tiny add_low mul_low lit_ge dot_low both_signs_spec tiny201 far_spec GH_entry single_sum single_sq
  exact_bounds sqrt_sub pow_half_low pow_half_of python_low minkowski comb_le from Audit.holds.merge

namespace holds.merge

private lemma UP_spec (M : ArithModel) : (UP M).IsFin ∧ 1 + 9998 / 10 ^ 16 ≤ (UP M).val := by
  have l := lit_ge M (x := 1 / 10 ^ 12)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [div_le_iff₀ (by positivity)]; norm_num)
  have l0 : 0 ≤ (lit M (1 / 10 ^ 12)).val := le_trans (mul_nonneg one_sub_u_nonneg (by positivity)) l.2.2
  have l1 : (lit M (1 / 10 ^ 12)).val ≤ 1 := by
    rw [l.2.1]
    exact (rn_mono M (show (1 : ℝ) / 10 ^ 12 ≤ 1 by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))).trans (le_of_eq (rn_one M))
  have hf : (UP M).IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨isFin_float64One, l.1, ?_⟩
    rw [val_float64One, abs_of_nonneg (rn_nonneg M (by linarith))]
    have h2 : M.rn (1 + (lit M (1 / 10 ^ 12)).val) ≤ 2 := by
      have f2 : IsFloat64Unbounded 2 := by simpa using isFloat64Unbounded_zpow (e := 1) (by norm_num)
      exact (rn_mono M (by linarith)).trans_eq (rn_of_unbounded M f2)
    refine h2.trans (le_trans ?_ (two_zpow_le_omegaMax (e := 1) (by norm_num)))
    norm_num
  refine ⟨hf, ?_⟩
  have a := (add_low M hf (by rw [val_float64One]; linarith)).1
  rw [val_float64One] at a
  refine le_trans ?_ a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl l.2.2) one_sub_u_nonneg)
  unfold u; norm_num

/-- One dot with the multiplicities, times `UP`. -/
private lemma err_line (M : ArithModel) {nm : ℕ} (hnm : nm ≤ 3752) (mode : Fin nm → ℤ × ℤ)
    (x : Fin nm → Float64Val) (v : Fin nm → ℝ)
    (hx : ∀ a, (x a).IsFin → v a ≤ (x a).val)
    (hz : ∀ a, (x a).IsFin ∧ ((x a).val = 0 ∨ 1 / 10 ^ 201 ≤ (x a).val))
    (d : Float64Val) (hd : d ∈ dot M x (both_signs mode)) (hf : (M.mul_rn d (UP M)).IsFin) :
    ∑ a, mult_of (mode a) * v a ≤ (M.mul_rn d (UP M)).val := by
  have hu0 := one_sub_u_nonneg
  have df := (mul_rn_isFin_args M hf).1
  have nonneg : ∀ a, 0 ≤ (x a).val := fun a => by
    rcases (hz a).2 with h | h
    exacts [h.ge, le_trans (by positivity) h]
  have low := dot_low M hd df fun a => by
    have b := both_signs_spec mode a
    refine ⟨(hz a).1, b.1, ?_⟩
    rw [b.2.1]
    rcases (hz a).2 with h | h
    · exact Or.inl (by rw [h, zero_mul])
    · exact Or.inr ((tiny201.trans h).trans (le_mul_of_one_le_right (nonneg a) b.2.2))
  have eq : ∑ a, (x a).val * (both_signs mode a).val = ∑ a, mult_of (mode a) * (x a).val :=
    Finset.sum_congr rfl fun a _ => by rw [(both_signs_spec mode a).2.1, mul_comm]
  rw [eq] at low
  set S := ∑ a, mult_of (mode a) * (x a).val with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun a _ =>
    mul_nonneg (le_trans zero_le_one (both_signs_spec mode a).2.2) (nonneg a)
  have vS : ∑ a, mult_of (mode a) * v a ≤ S := Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (hx a (hz a).1) (le_trans zero_le_one (both_signs_spec mode a).2.2)
  refine vS.trans ?_
  have U := UP_spec M
  have U1 : 1 ≤ (UP M).val := le_trans (le_add_of_nonneg_right (by positivity)) U.2
  have d0 : 0 ≤ d.val := le_trans (mul_nonneg (pow_nonneg hu0 _) S0) low.1
  have ge : (1 - u) * (d.val * (UP M).val) ≤ (M.mul_rn d (UP M)).val := by
    rw [mul_rn_val M hf]
    rcases low.2 with h | h
    · rw [h, zero_mul, mul_zero, rn_zero]
    · exact rn_ge_of_normal M (h.trans (le_mul_of_one_le_right d0 U1))
  refine le_trans ?_ ge
  have h1 := mul_le_mul low.1 U.2 (by positivity) d0
  have h2 := mul_le_mul_of_nonneg_left h1 hu0
  refine le_trans ?_ h2
  have e : (1 - u) * ((1 - u) ^ nm * S * (1 + 9998 / 10 ^ 16))
      = ((1 - u) ^ (nm + 1) * (1 + 9998 / 10 ^ 16)) * S := by
    rw [pow_succ']; ring
  rw [e]
  refine le_mul_of_one_le_left S0 ?_
  have b := bernoulli_one_sub_u (nm + 1)
  have h3 : ((nm + 1 : ℕ) : ℝ) ≤ 3753 := by exact_mod_cast Nat.add_le_add_right hnm 1
  have h4 : 1 - 3753 * u ≤ (1 - u) ^ (nm + 1) := by
    refine le_trans ?_ b
    have := mul_le_mul_of_nonneg_right h3 u_nonneg
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (by positivity))
  unfold u; norm_num

/-- The three numbers of a cell against the sums of the entries of `e2`. -/
private lemma errors_low (M : ArithModel) {nm : ℕ} (hnm : nm ≤ 3752) (mode : Fin nm → ℤ × ℤ)
    (e : Fin nm → Fin 2 → Float64Val) (J : ℤ) (I : Fin nm → Fin 2 → ℝ)
    (he : ∀ a κ, (e a κ).IsFin ∧ I a κ ≤ (e a κ).val ∧ ((e a κ).val = 0 ∨ 1 / 10 ^ 201 ≤ (e a κ).val))
    (out : Float64Val × Float64Val × Float64Val) (h : out ∈ merge_parts.errors M mode e J) :
    (out.1.IsFin → ∑ a, mult_of (mode a) * I a 0 ≤ out.1.val) ∧
    (out.2.1.IsFin → ∑ a, mult_of (mode a) * I a 1 ≤ out.2.1.val) ∧
    (out.2.2.IsFin → ∑ a, mult_of (mode a) * (if J < |(mode a).1| then I a 1 else 0) ≤ out.2.2.val) := by
  unfold merge_parts.errors at h
  rw [Prog.mem_bind] at h
  obtain ⟨eb, heb, h⟩ := h
  rw [Prog.mem_bind] at h
  obtain ⟨eX, heX, h⟩ := h
  rw [Prog.mem_bind] at h
  obtain ⟨xD, hxD, h⟩ := h
  rw [Prog.mem_pure] at h
  subst h
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_⟩
  · exact err_line M hnm mode (fun a => e a 0) (fun a => I a 0) (fun a _ => (he a 0).2.1)
      (fun a => ⟨(he a 0).1, (he a 0).2.2⟩) eb heb f
  · exact err_line M hnm mode (fun a => e a 1) (fun a => I a 1) (fun a _ => (he a 1).2.1)
      (fun a => ⟨(he a 1).1, (he a 1).2.2⟩) eX heX f
  · have fs := fun a => far_spec M mode J a (e a 1) (he a 1).1
    refine err_line M hnm mode (fun a => M.mul_rn (e a 1) (far mode J a))
      (fun a => if J < |(mode a).1| then I a 1 else 0) (fun a _ => ?_) (fun a => ⟨(fs a).1, ?_⟩) xD hxD f
    · rw [(fs a).2]; split_ifs
      exacts [(he a 1).2.1, le_rfl]
    · rw [(fs a).2]; split_ifs
      exacts [(he a 1).2.2, Or.inl rfl]

theorem merge_parts.errors.contract : merge_parts.errors.Contract := by
  intro M nm mode e J I hnm he out h
  have l := errors_low M hnm mode e J I (fun a κ => ⟨(he a κ).1, (he a κ).2.2.1, (he a κ).2.2.2⟩) out h
  refine ⟨l.1, l.2.1, fun f => le_trans (le_of_eq ?_) (l.2.2 f)⟩
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  exacts [rfl, (mul_zero _).symm]

end holds.merge

#print axioms holds.merge.merge_parts.errors.contract
