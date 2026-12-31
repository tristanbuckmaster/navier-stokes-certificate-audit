import Audit.holds.EnclosuresErrorsHelp

/-!
# `holds/enclosures.py`: `HoldErrors.cell_errors`, the floor as the program has it

Page: `enclosures.md`. The statement `col_bound.Contract` of `EnclosuresErrorsDefs.lean` asks that a raised modulus
which is not 0 is at least `10^-60`. The floor of the program is the double written `1e-60`, and that double lies a
little below `10^-60`. So that statement does not cover an entry that was raised to the floor. Here the statement
asks only `99/100 * 10^-60`, which the double satisfies (`floor_ge`). The proof is the one of
`EnclosuresErrorsColumns.lean` with this number. The same for `stored_sq` is in `EnclosuresErrorsStored.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

namespace HoldErrors.cell_errors

open err

/-- The double written `1e-60` is at least `99/100 * 10^-60`. -/
lemma floor_ge (M : ArithModel) : 99 / 100 / 10 ^ 60 ≤ (lit M (1 / 10 ^ 60)).val := by
  have hl := lit_spec M (x := 1 / 10 ^ 60) (by positivity) (by norm_num)
  rw [hl.2]
  refine le_trans ?_ (rn_ge_of_normal M (tiny_le (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num)))))
  unfold u; norm_num

/-- `col_bound.Contract` with the floor of the program. -/
def col_bound.FloorContract : Prop :=
  ∀ (M : ArithModel) (m : ℕ) (C : Fin m → ℂ) (b : Fin m → Float64Val) (i j : ℕ) (width : Float64Val),
    m ≤ 9000 → i ≤ 48 → j ≤ 48 → (∀ a, err.Raised (99 / 100 / 10 ^ 60) (C a) (b a)) →
    width.IsFin → 0 < width.val → width.val ≤ 100000 →
    ∀ out ∈ col_bound M b i j width, out.IsFin →
      Real.sqrt (∑ a, ‖C a‖ ^ 2) * Real.sqrt (2 * i + 1) * Real.sqrt (2 * j + 1) / width.val ≤ out.val

private lemma legendre_norm_spec (M : ArithModel) (i : ℕ) (hi : i ≤ 48) :
    (legendre_norm M i).IsFin ∧ (1 - u) * Real.sqrt (2 * i + 1) ≤ (legendre_norm M i).val ∧
      1 / 2 ≤ (1 - u) * Real.sqrt (2 * i + 1) := by
  have hi' : (i : ℝ) ≤ 48 := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ 2 * i + 1 := by positivity
  have h1 : (1 : ℝ) ≤ 2 * i + 1 := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
  have hl := lit_spec M h0 (le_trans (show (2 * (i : ℝ) + 1) ≤ 100 by linarith)
    (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have hx : M.rn (2 * i + 1) = 2 * i + 1 := by
    have hc : ((2 * i + 1 : ℕ) : ℝ) = 2 * i + 1 := by push_cast; ring
    rw [← hc]
    exact rn_of_isFloat64 M (isFloat64_natCast (le_trans (show 2 * i + 1 ≤ 97 by omega) (by norm_num)))
  have hv : (lit M (2 * i + 1)).val = 2 * i + 1 := by rw [hl.2, hx]
  have s1 : 1 ≤ Real.sqrt (2 * i + 1) := Real.one_le_sqrt.2 h1
  have s2 : Real.sqrt (2 * i + 1) ≤ 10 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  have hfin : (legendre_norm M i).IsFin := by
    unfold legendre_norm
    rw [sqrt_rn_finite M hl.1 (by rw [hv]; exact h0), roundRNVal_isFin_iff, hv]
    exact fin_of_le M (Real.sqrt_nonneg _) (le_trans s2
      (le_trans (by norm_num : (10 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have hval : (legendre_norm M i).val = M.rn (Real.sqrt (2 * i + 1)) := by
    unfold legendre_norm at hfin ⊢
    rw [sqrt_rn_val M hfin, hv]
  refine ⟨hfin, ?_, ?_⟩
  · rw [hval]; exact rn_ge_of_normal M (tiny_le (le_trans (by norm_num) s1))
  · have h2 : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
    have := mul_le_mul h2 s1 (by norm_num) one_sub_u_nonneg
    linarith

theorem col_bound.floor_contract : col_bound.FloorContract := by
  intro M m C b i j width hm hi hj hR wf wpos wle out hout hfin
  unfold col_bound at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨sq, hsq, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨q, hq, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  subst hout
  set one := onePlus M (1 / 10 ^ 12) with hone
  have hargs := mul_rn_isFin_args M hfin
  have qf : q.IsFin := hargs.1
  have op := onePlus_spec M (x := 1 / 10 ^ 12)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have one_ge : 1 + 9 / 10 ^ 13 ≤ one.val := le_trans (by unfold u; norm_num) op.2.1
  set root := M.sqrt_rn sq with hroot
  set nn := M.mul_rn (legendre_norm M i) (legendre_norm M j) with hnn
  set top := M.mul_rn root nn with htop
  have inv_fin_val : ∀ inv : Float64Val, inv = M.div_rn float64One width → inv.IsFin →
      inv.val = M.rn (1 / width.val) := by
    intro inv hinv hf
    subst hinv
    rw [div_rn_val M isFin_float64One wf hf, val_float64One]
  have topf : top.IsFin := by
    rw [err.div_number, Prog.mem_any] at hq
    rcases hq with rfl | rfl
    · exact (mul_rn_isFin_args M qf).1
    · exact div_rn_isFin_left M qf
  have ta := mul_rn_isFin_args M topf
  have sqf : sq.IsFin := (sqrt_rn_isFin_args M ta.1).1
  have top0 : 0 ≤ top.val := by
    have r0 : 0 ≤ root.val := by rw [hroot, sqrt_rn_val M ta.1]; exact rn_nonneg M (Real.sqrt_nonneg _)
    have n0 : 0 ≤ nn.val := by
      have a := mul_rn_isFin_args M ta.2
      rw [hnn, mul_rn_val M ta.2]
      refine rn_nonneg M (mul_nonneg ?_ ?_)
      · exact le_trans (mul_nonneg one_sub_u_nonneg (Real.sqrt_nonneg _)) (legendre_norm_spec M i hi).2.1
      · exact le_trans (mul_nonneg one_sub_u_nonneg (Real.sqrt_nonneg _)) (legendre_norm_spec M j hj).2.1
    rw [htop, mul_rn_val M topf]
    exact rn_nonneg M (mul_nonneg r0 n0)
  have q0 : 0 ≤ q.val := by
    rw [err.div_number, Prog.mem_any] at hq
    rcases hq with h | h
    · have a := mul_rn_isFin_args M (h ▸ qf)
      rw [h, mul_rn_val M (h ▸ qf), inv_fin_val _ rfl a.2]
      exact rn_nonneg M (mul_nonneg top0 (rn_nonneg M (by positivity)))
    · rw [h, div_rn_val M topf wf (h ▸ qf)]
      exact rn_nonneg M (div_nonneg top0 wpos.le)
  have out0 : 0 ≤ (M.mul_rn q one).val := by
    rw [mul_rn_val M hfin]
    exact rn_nonneg M (mul_nonneg q0 (le_trans (by positivity) one_ge))
  set S := ∑ a, ‖C a‖ ^ 2 with hS
  by_cases S0 : S = 0
  · rw [S0, Real.sqrt_zero]
    simpa using out0
  obtain ⟨a0, ha0⟩ : ∃ a, C a ≠ 0 := by
    by_contra h
    push Not at h
    exact S0 (Finset.sum_eq_zero fun a _ => by rw [h a, norm_zero]; ring)
  have b0 : ∀ a, 0 ≤ (b a).val := fun a => (hR a).2.1
  have big : ∀ a, (b a).val ≠ 0 → 99 / 100 / 10 ^ 60 ≤ (b a).val := fun a h =>
    (hR a).2.2.2.1 fun hc => h ((hR a).2.2.1 hc)
  set Sb := ∑ a, (b a).val ^ 2 with hSb
  have SbS : (1 - 6 * u) ^ 2 * S ≤ Sb := by
    rw [hS, hSb, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    have h6 : 0 ≤ 1 - 6 * u := by unfold u; norm_num
    exact pow_le_pow_left₀ (mul_nonneg h6 (norm_nonneg _)) (hR a).2.2.2.2 2
  have Sbig : (99 / 100 / 10 ^ 60) ^ 2 ≤ Sb := by
    have h1 : (b a0).val ≠ 0 := by
      have := (hR a0).2.2.2.1 ha0
      intro h; rw [h] at this
      exact absurd this (not_le.2 (by positivity))
    refine le_trans (pow_le_pow_left₀ (by positivity) (big a0 h1) 2) ?_
    exact Finset.single_le_sum (f := fun a => (b a).val ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a0)
  have mpos : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact a0.elim0)
  have terms : ∀ a, NonNegOrInf (M.mul_rn (b a) (b a)) := fun a =>
    have h := nonNegOrInf_of_fin (hR a).1 (b0 a)
    nonNegOrInf_mul_rn M h h
  have sl := (torch.sum_lower M hsq terms).2 sqf
  have term_ge : ∀ a, (1 - u) * (b a).val ^ 2 ≤ (M.mul_rn (b a) (b a)).val := by
    intro a
    have hf := sl.1 a
    rcases eq_or_ne (b a).val 0 with h | h
    · rw [h, mul_rn_val M hf, h, mul_zero, rn_zero]; simp
    · have hb := big a h
      rw [pow_two]
      refine mul_ge M hf (b0 a) (b0 a) le_rfl le_rfl (tiny_le ?_)
      refine le_trans ?_ (mul_le_mul hb hb (by positivity) (b0 a))
      norm_num
  have hu0 := one_sub_u_nonneg
  have sq_ge : ((1 - u) ^ 4500 * Real.sqrt Sb) ^ 2 ≤ sq.val := by
    have Sb0 : 0 ≤ Sb := le_trans (by positivity) Sbig
    rw [mul_pow, Real.sq_sqrt Sb0, ← pow_mul]
    refine le_trans ?_ sl.2
    have h1 : (1 - u) * Sb ≤ ∑ a, (M.mul_rn (b a) (b a)).val := by
      rw [hSb, Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => term_ge a
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (pow_nonneg hu0 _))
    rw [← mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 one_sub_u_le_one (by omega)) Sb0
  have sqrtSb : 99 / 100 / 10 ^ 60 ≤ Real.sqrt Sb := Real.le_sqrt_of_sq_le Sbig
  have p4500 : (1 : ℝ) / 2 ≤ (1 - u) ^ 4500 := half_le_pow 4500 (by norm_num)
  -- the large power gets a name: `linarith` would multiply out `(1 - u) ^ 4500` in every hypothesis.
  obtain ⟨P, hP⟩ : ∃ P : ℝ, Named P ((1 - u) ^ 4500) := ⟨_, ⟨rfl⟩⟩
  rw [← hP.eq] at sq_ge p4500
  have P0 : 0 ≤ P := le_trans (by positivity) p4500
  set A := P * Real.sqrt Sb with hA
  have Abig : 1 / 2 * (99 / 100 / 10 ^ 60) ≤ A := mul_le_mul p4500 sqrtSb (by positivity) P0
  have A0 : 0 ≤ A := le_trans (by positivity) Abig
  have root_ge : (1 - u) * A ≤ root.val := by
    rw [hroot, sqrt_rn_val M ta.1]
    refine (rn_ge_of_normal M (tiny_le (le_trans ?_ Abig))).trans (rn_mono M (Real.le_sqrt_of_sq_le sq_ge))
    norm_num
  have ni := legendre_norm_spec M i hi
  have nj := legendre_norm_spec M j hj
  set si := Real.sqrt (2 * i + 1) with hsi
  set sj := Real.sqrt (2 * j + 1) with hsj
  set B := (1 - u) * (((1 - u) * si) * ((1 - u) * sj)) with hB
  have Bbig : 1 / 8 ≤ B := by
    have h2 : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
    have h3 := mul_le_mul ni.2.2 nj.2.2 (by norm_num) (le_trans (by norm_num) ni.2.2)
    have := mul_le_mul h2 h3 (by norm_num) hu0
    linarith
  have nn_ge : B ≤ nn.val :=
    mul_ge M ta.2 (le_trans (by norm_num) ni.2.2) (le_trans (by norm_num) nj.2.2) ni.2.1 nj.2.1
      (tiny_le (le_trans (by norm_num) (mul_le_mul ni.2.2 nj.2.2 (by norm_num) (le_trans (by norm_num) ni.2.2))))
  have B0 : 0 ≤ B := le_trans (by norm_num) Bbig
  have A1 : 1 / 10 ^ 61 ≤ (1 - u) * A := by
    have h2 : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
    refine le_trans ?_ (mul_le_mul h2 Abig (by positivity) hu0)
    norm_num
  set R := (1 - u) * (((1 - u) * A) * B) with hR'
  have top_ge : R ≤ top.val :=
    mul_ge M topf (mul_nonneg hu0 A0) B0 root_ge nn_ge
      (tiny_le (le_trans (by norm_num) (mul_le_mul A1 Bbig (by norm_num) (mul_nonneg hu0 A0))))
  have Rbig : 1 / 10 ^ 63 ≤ R := by
    have h2 : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
    refine le_trans ?_ (mul_le_mul h2 (mul_le_mul A1 Bbig (by norm_num) (mul_nonneg hu0 A0)) (by positivity) hu0)
    norm_num
  have R0 : 0 ≤ R := le_trans (by positivity) Rbig
  set w := width.val with hw
  have Rw : 1 / 10 ^ 68 ≤ R / w := by
    rw [le_div_iff₀ wpos]
    refine le_trans (mul_le_mul_of_nonneg_left wle (by positivity)) (le_trans ?_ Rbig)
    norm_num
  have q_ge : (1 - u) ^ 2 * (R / w) ≤ q.val := by
    rw [err.div_number, Prog.mem_any] at hq
    rcases hq with h | h
    · have a := mul_rn_isFin_args M (h ▸ qf)
      have iw : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / w :=
        tiny_le (le_trans (by norm_num) (one_div_le_one_div_of_le wpos wle))
      have inv_ge : (1 - u) * (1 / w) ≤ (M.div_rn float64One width).val := by
        rw [inv_fin_val _ rfl a.2]; exact rn_ge_of_normal M iw
      have h5 : 1 / 10 ^ 69 ≤ R * ((1 - u) * (1 / w)) := by
        have h2 : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
        have : R * ((1 - u) * (1 / w)) = (1 - u) * (R / w) := by ring
        rw [this]
        refine le_trans ?_ (mul_le_mul h2 Rw (by positivity) hu0)
        norm_num
      rw [h]
      refine le_trans (le_of_eq (by ring)) (mul_ge M (h ▸ qf) R0 (mul_nonneg hu0 (by positivity)) top_ge inv_ge
        (tiny_le (le_trans (by norm_num) h5)))
    · rw [h, div_rn_val M topf wf (h ▸ qf), ← hw]
      have h1 : (1 - u) * (R / w) ≤ M.rn (top.val / w) :=
        (rn_ge_of_normal M (tiny_le (le_trans (by norm_num) Rw))).trans
          (rn_mono M (div_le_div_of_nonneg_right top_ge wpos.le))
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg R0 wpos.le)) h1
      exact pow_le_of_le_one hu0 one_sub_u_le_one two_ne_zero
  have q2 : 1 / 10 ^ 69 ≤ (1 - u) ^ 2 * (R / w) := by
    have p2 : (1 : ℝ) / 2 ≤ (1 - u) ^ 2 := half_le_pow 2 (by norm_num)
    refine le_trans ?_ (mul_le_mul p2 Rw (by positivity) (pow_nonneg hu0 _))
    norm_num
  have out_ge : (1 - u) * (((1 - u) ^ 2 * (R / w)) * (1 + 9 / 10 ^ 13)) ≤ (M.mul_rn q one).val := by
    refine mul_ge M hfin (le_trans (by positivity) q2) (by positivity) q_ge one_ge (tiny_le ?_)
    refine le_trans ?_ (mul_le_mul q2 (show (1 : ℝ) ≤ 1 + 9 / 10 ^ 13 by
      exact le_add_of_nonneg_right (by positivity)) (by norm_num) (le_trans (by positivity) q2))
    rw [mul_one]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine le_trans ?_ out_ge
  have h6 : 0 ≤ 1 - 6 * u := by unfold u; norm_num
  have sb : (1 - 6 * u) * Real.sqrt S ≤ Real.sqrt Sb := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]
    exact SbS
  have factor : 1 ≤ (1 - u) ^ 4508 * ((1 - 6 * u) * (1 + 9 / 10 ^ 13)) := by
    have h1 := bernoulli_one_sub_u 4508
    have h2 : 0 ≤ (1 - 6 * u) * (1 + 9 / 10 ^ 13) := mul_nonneg h6 (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 h2)
    unfold u; norm_num
  have e : (1 - u) * (((1 - u) ^ 2 * (R / w)) * (1 + 9 / 10 ^ 13))
      = ((1 - u) ^ 4508 * (1 + 9 / 10 ^ 13)) * (Real.sqrt Sb * si * sj / w) := by
    rw [hR', hA, hB, show (4508 : ℕ) = 4500 + 8 from rfl, pow_add, ← hP.eq]
    ring
  rw [e]
  have X0 : 0 ≤ Real.sqrt S * si * sj / w :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) wpos.le
  calc Real.sqrt S * si * sj / w = 1 * (Real.sqrt S * si * sj / w) := (one_mul _).symm
    _ ≤ ((1 - u) ^ 4508 * ((1 - 6 * u) * (1 + 9 / 10 ^ 13))) * (Real.sqrt S * si * sj / w) :=
      mul_le_mul_of_nonneg_right factor X0
    _ = ((1 - u) ^ 4508 * (1 + 9 / 10 ^ 13)) * (((1 - 6 * u) * Real.sqrt S) * si * sj / w) := by
      generalize (1 - u) ^ 4508 = T; ring
    _ ≤ ((1 - u) ^ 4508 * (1 + 9 / 10 ^ 13)) * (Real.sqrt Sb * si * sj / w) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hu0 _) (by positivity))
      refine div_le_div_of_nonneg_right ?_ wpos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sb (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- The hypotheses of the statement can hold together: one column with the coefficient 1. -/
example : (∀ a : Fin 1, err.Raised (99 / 100 / 10 ^ 60) ((fun _ => (1 : ℂ)) a) ((fun _ => float64One) a)) ∧
    float64One.IsFin ∧ 0 < float64One.val ∧ float64One.val ≤ 100000 := by
  have h1 : (99 : ℝ) / 100 / 10 ^ 60 ≤ 1 := by norm_num
  have h2 : 1 - 6 * u ≤ 1 := by have := u_nonneg; linarith
  refine ⟨fun _ => ⟨isFin_float64One, by rw [val_float64One]; norm_num, fun h => absurd h one_ne_zero,
    fun _ => by rw [val_float64One]; exact h1, by rw [val_float64One, norm_one, mul_one]; exact h2⟩,
    isFin_float64One, by rw [val_float64One]; norm_num, by rw [val_float64One]; norm_num⟩

end HoldErrors.cell_errors

end holds.enclosures

#print axioms holds.enclosures.HoldErrors.cell_errors.col_bound.floor_contract
#print axioms holds.enclosures.HoldErrors.cell_errors.floor_ge
