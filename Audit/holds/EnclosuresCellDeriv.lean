import Audit.holds.EnclosuresCellEntries
import Audit.holds.EnclosuresCellStages
import Audit.holds.EnclosuresCellSteps

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: the derivative matrices

Helper file of `enclosures.lean`. The held powers of `derivative / h` against the exact ones,.
-/

open NSOrbit NSOrbit.KitFloat Common Assume Polynomial
open holds.enclosures.celltree
open holds.fields (torch_quotient legP basis vertex vertex_rows bubble jacobi)

namespace holds.enclosures.cellproof

/-! ## The derivative matrices -/

/-- The exact matrix `(derivative / h)^e`. -/
noncomputable def Dr (p : ℕ) (H : Fin 2 → ℝ) (side : Fin 2) (e : ℕ) : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ :=
  ((H side)⁻¹ • derivativeExact p) ^ e

lemma first_entry (p : ℕ) (H : Fin 2 → ℝ) (side : Fin 2) (r c : Fin (p + 2)) :
    ((H side)⁻¹ • derivativeExact p) r c = derivativeExact p r c / H side := by
  rw [Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

section
variable (M : ArithModel) {p K k : ℕ} {A : CellArgs p K k} {X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
  {H : Fin 2 → ℝ}

lemma derivative_nat (r c : Fin (p + 2)) (hp : p + 1 ≤ 48) :
    derivativeExact p r c = 0 ∨ (1 ≤ derivativeExact p r c ∧ derivativeExact p r c ≤ 97 ∧ r.val < c.val ∧
      (c.val - r.val) % 2 = 1) := by
  unfold derivativeExact
  split_ifs with h
  · refine Or.inr ⟨?_, ?_, h.1, h.2⟩
    · have : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
      linarith
    · have : (r.val : ℝ) ≤ 48 := by
        have := r.isLt
        exact_mod_cast (by omega : r.val ≤ 48)
      linarith
  · exact Or.inl rfl

lemma first_nonneg (facts : CellFacts M A X H) (side : Fin 2) (r c : Fin (p + 2)) :
    0 ≤ ((H side)⁻¹ • derivativeExact p) r c ∧
      (((H side)⁻¹ • derivativeExact p) r c ≠ 0 →
        1 ≤ ((H side)⁻¹ • derivativeExact p) r c ∧ r.val < c.val ∧ (c.val - r.val) % 2 = 1) := by
  obtain ⟨h1, h2⟩ := facts.H_range side
  have Hpos : 0 < H side := lt_of_lt_of_le (zpow_pos two_pos _) h1
  rw [first_entry]
  rcases derivative_nat r c facts.p_hi with z | ⟨a, _, b, d⟩
  · rw [z, zero_div]; exact ⟨le_rfl, fun w => absurd rfl w⟩
  · have : 1 ≤ derivativeExact p r c / H side := by
      rw [le_div_iff₀ Hpos]; linarith
    exact ⟨zero_le_one.trans this, fun _ => ⟨this, b, d⟩⟩

lemma quotient_value (facts : CellFacts M A X H) (side : Fin 2) (r c : Fin (p + 2)) {d : Float64Val}
    (h : d ∈ torch_quotient M (A.derivative r c) (A.half side)) :
    d.IsFin ∧ NonNegOrInf d ∧
    |d.val - ((H side)⁻¹ • derivativeExact p) r c| ≤ 4 * u * ((H side)⁻¹ • derivativeExact p) r c := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  obtain ⟨H1, H2⟩ := facts.H_range side
  have Hpos : 0 < H side := lt_of_lt_of_le (zpow_pos two_pos _) H1
  obtain ⟨af, av⟩ := facts.derivative_exact r c
  have bf := facts.half_fin side
  have be := facts.half_err side
  have be' := be
  rw [abs_le] at be'
  set b := (A.half side).val with hb
  obtain ⟨bpos, blo, bhi⟩ := sum_err.near_bounds u b (H side) hu0 hu H1 H2 be
  rw [first_entry]
  have babs : |(A.half side).val| = b := abs_of_pos bpos
  have blo' : (2 : ℝ) ^ (-900 : ℤ) ≤ |(A.half side).val| := by
    rw [babs]; exact (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans blo
  have bhi' : |(A.half side).val| ≤ 2 ^ (900 : ℤ) := by
    rw [babs]
    refine bhi.trans ?_
    have h1 : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (900 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    rwa [zpow_one] at h1
  rcases derivative_nat r c facts.p_hi with z | ⟨lo, hi, _, _⟩
  · have a0 : (A.derivative r c).val = 0 := by rw [av, z]
    have dz : d = float64Zero := by
      rcases Prog.mem_any.1 h with h | h
      · have one : (M.div_rn float64One (A.half side)).IsFin := by
          rw [div_rn_finite M isFin_float64One bf (by rw [← hb]; exact bpos.ne'), val_float64One, ← hb]
          refine (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M ?_)
          rw [abs_of_nonneg (div_nonneg zero_le_one bpos.le), div_le_iff₀ bpos]
          have h1 : (2 : ℝ) ^ (61 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
          have h3 : (2 : ℝ) ^ (61 : ℤ) * 2 ^ (-61 : ℤ) = 1 := by
            rw [← zpow_add₀ two_ne_zero]; norm_num
          have h4 := mul_le_mul h1 blo (zpow_nonneg zero_le_two _) omegaMax_nonneg
          linarith
        rw [h, mul_rn_finite M af one, a0, zero_mul, celltree.round_zero]
      · rw [h, div_rn_finite M af bf (by rw [← hb]; exact bpos.ne'), a0, zero_div, celltree.round_zero]
    rw [dz, z, zero_div, mul_zero, val_float64Zero, sub_self, abs_zero]
    exact ⟨isFin_float64Zero, nonNegOrInf_zero, le_rfl⟩
  · set n := derivativeExact p r c with hn
    have n0 : 0 ≤ n := zero_le_one.trans lo
    have size : |(A.derivative r c).val / (A.half side).val| ≤ 2 ^ (998 : ℤ) := by
      rw [av, ← hb, abs_of_nonneg (div_nonneg n0 bpos.le), div_le_iff₀ bpos]
      have h1 : (2 : ℝ) ^ (998 : ℤ) * 2 ^ (-61 : ℤ) = 2 ^ (937 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero]; norm_num
      have h2 : (2 : ℝ) ^ (7 : ℤ) ≤ 2 ^ (937 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left blo (zpow_nonneg zero_le_two (998 : ℤ))
      have h4 : (97 : ℝ) ≤ 2 ^ (7 : ℤ) := by norm_num
      exact (hi.trans h4).trans ((h2.trans (le_of_eq h1.symm)).trans h3)
    obtain ⟨df, derr⟩ := holds.fields.quot_ok M af bf blo' bhi' size h
    rw [av, ← hb] at derr
    set y := n / b with hy
    have ylo : 1 / 2 ≤ y := by
      rw [hy, le_div_iff₀ bpos]; linarith
    have y0 : 0 ≤ y := by linarith
    have eta : 2 * etaMin ≤ u / 100 * y := by
      have h1 := holds.fields.eta_le_u
      have h2 : u / 10 ^ 40 ≤ u / 400 := by
        exact div_le_div_of_nonneg_left hu0 (by norm_num) (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left ylo (show 0 ≤ u / 100 by linarith)
      linarith
    have d1 : |d.val - y| ≤ 202 / 100 * u * y := by
      refine derr.trans ?_
      have num : 2 * u + u ^ 2 ≤ 201 / 100 * u := by unfold u; norm_num
      have := mul_le_mul_of_nonneg_right num (abs_nonneg y)
      rw [abs_of_nonneg y0] at this ⊢
      linarith
    have d2 : |y - n / H side| ≤ u * y := by
      have bne : b ≠ 0 := bpos.ne'
      have Hne : H side ≠ 0 := Hpos.ne'
      have e1 : y - n / H side = y * ((H side - b) / H side) := by
        rw [hy]; field_simp
        try ring
      rw [e1, abs_mul, abs_of_nonneg y0, mul_comm u]
      refine mul_le_mul_of_nonneg_left ?_ y0
      rw [abs_div, abs_of_pos Hpos, div_le_iff₀ Hpos, abs_sub_comm]
      exact be
    have yz : y ≤ (1 + 2 * u) * (n / H side) := by
      have h1 : (1 - u) * H side ≤ b := by linarith [be'.1]
      have h2 : y * ((1 - u) * H side) ≤ n := by
        have := mul_le_mul_of_nonneg_left h1 y0
        have bne : b ≠ 0 := bpos.ne'
        have e2 : y * b = n := by rw [hy]; field_simp
        linarith
      have h3 : y * (1 - u) ≤ n / H side := by
        rw [le_div_iff₀ Hpos, mul_assoc]; exact h2
      have num : 1 ≤ (1 + 2 * u) * (1 - u) := by unfold u; norm_num
      have h4 := mul_le_mul_of_nonneg_left num y0
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + 2 * u by linarith)
      have e3 : y * ((1 + 2 * u) * (1 - u)) = (1 + 2 * u) * (y * (1 - u)) := by ring
      linarith
    have tri : |d.val - n / H side| ≤ 302 / 100 * u * y := by
      refine (abs_sub_le _ y _).trans ((add_le_add d1 d2).trans (le_of_eq (by ring)))
    have fin : |d.val - n / H side| ≤ 4 * u * (n / H side) := by
      refine tri.trans ?_
      have h1 := mul_le_mul_of_nonneg_left yz (show 0 ≤ 302 / 100 * u by linarith)
      have num : 302 / 100 * u * (1 + 2 * u) ≤ 4 * u := by unfold u; norm_num
      have h2 := mul_le_mul_of_nonneg_right num (div_nonneg n0 Hpos.le)
      rw [mul_assoc (302 / 100 * u) (1 + 2 * u)] at h2
      exact h1.trans h2
    refine ⟨df, nonNegOrInf_of_fin df ?_, fin⟩
    rw [abs_le] at d1
    have num : 202 / 100 * u ≤ 1 := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right num y0
    linarith [d1.1]

lemma power_value (facts : CellFacts M A X H) (side : Fin 2) (e : ℕ) (he : e ≤ 2)
    {D : Fin (p + 2) → Fin (p + 2) → Float64Val} (h : D ∈ power M A side e) (r c : Fin (p + 2)) :
    NonNegOrInf (D r c) ∧ 0 ≤ Dr p H side e r c ∧
    ((D r c).IsFin → |(D r c).val - Dr p H side e r c| ≤ epsD e * Dr p H side e r c) ∧
    ((D r c).val ≠ 0 → Dr p H side e r c ≠ 0) := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  unfold power at h
  obtain ⟨E, hE, h⟩ := Prog.mem_bind.1 h
  have q := fun r c => quotient_value M facts side r c (Prog.mem_each.1 (Prog.mem_each.1 hE r) c)
  have pos := fun r c => (first_nonneg M facts side r c).1
  obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  · rw [if_pos rfl, Prog.mem_pure] at h
    subst h
    have d0 : Dr p H side 0 = 1 := pow_zero _
    have en : epsD 0 = 0 := if_pos rfl
    rw [d0, en, Matrix.one_apply]
    dsimp only
    split_ifs with w
    · exact ⟨nonNegOrInf_one, zero_le_one, fun _ => by rw [val_float64One]; simp, fun _ => one_ne_zero⟩
    · exact ⟨nonNegOrInf_zero, le_rfl, fun _ => by rw [val_float64Zero]; simp,
        fun w' => absurd val_float64Zero w'⟩
  · rw [if_neg (by norm_num), if_pos rfl, Prog.mem_pure] at h
    subst h
    have d1 : Dr p H side 1 = (H side)⁻¹ • derivativeExact p := pow_one _
    have en : epsD 1 = 4 * u := by unfold epsD; rw [if_neg (by norm_num), if_pos rfl]
    rw [d1, en]
    refine ⟨(q r c).2.1, pos r c, fun _ => (q r c).2.2, fun ne z => ne ?_⟩
    have w := (q r c).2.2
    rw [z, sub_zero, mul_zero] at w
    exact abs_nonpos_iff.1 w
  · rw [if_neg (by norm_num), if_neg (by norm_num)] at h
    have hm := (Prog.mem_any.1 h) r c
    have d2 : Dr p H side 2 r c = ∑ k, ((H side)⁻¹ • derivativeExact p) r k
        * ((H side)⁻¹ • derivativeExact p) k c := by
      unfold Dr; rw [sq, Matrix.mul_apply]
    have en : epsD 2 = 65 * u := by unfold epsD; rw [if_neg (by norm_num), if_neg (by norm_num)]
    rw [d2, en]
    set S := ∑ k, ((H side)⁻¹ • derivativeExact p) r k * ((H side)⁻¹ • derivativeExact p) k c with hS
    have S0 : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (pos r k) (pos k c)
    have nn : NonNegOrInf (D r c) := mm_nni M hm (fun k => (q r k).2.1) (fun k => (q k c).2.1)
    -- each held entry is 0 or at least 1/2
    have big : ∀ r c, (E r c).val = 0 ∨ 1 / 2 ≤ (E r c).val := by
      intro r c
      have w := (q r c).2.2
      rw [abs_le] at w
      by_cases z : ((H side)⁻¹ • derivativeExact p) r c = 0
      · rw [z, mul_zero] at w
        exact Or.inl (by linarith [w.1, w.2])
      · have one := ((first_nonneg M facts side r c).2 z).1
        have h1 : 4 * u * ((H side)⁻¹ • derivativeExact p) r c
            ≤ 1 / 2 * ((H side)⁻¹ • derivativeExact p) r c :=
          mul_le_mul_of_nonneg_right (by linarith) (pos r c)
        exact Or.inr (by linarith [w.1])
    have quiet : ∀ k, (E r k).val * (E k c).val = 0 ∨
        (2 : ℝ) ^ (-1003 : ℤ) ≤ |(E r k).val * (E k c).val| := by
      intro k
      rcases big r k with a | a
      · exact Or.inl (by rw [a, zero_mul])
      rcases big k c with b | b
      · exact Or.inl (by rw [b, mul_zero])
      refine Or.inr (le_trans ?_ (le_abs_self _))
      have h1 := mul_le_mul a b (by norm_num) (le_trans (by norm_num) a)
      refine le_trans ?_ h1
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1003 : ℤ) ≤ -2)) (by norm_num)
    have two : (D r c).IsFin → (1 - 65 * u) * S ≤ (D r c).val ∧ (D r c).val ≤ (1 + 65 * u) * S := by
      intro fin
      have N : p + 2 ≤ 49 := by have := facts.p_hi; omega
      obtain ⟨lo, hi⟩ := mm_rel M hm N (fun k => val_nonneg (q r k).2.1) (fun k => val_nonneg (q k c).2.1)
        quiet fin
      have c4 : (0 : ℝ) ≤ 1 - 4 * u := by linarith
      have low : (1 - 4 * u) ^ 2 * S ≤ ∑ k, (E r k).val * (E k c).val := by
        rw [hS, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have a := (q r k).2.2
        have b := (q k c).2.2
        rw [abs_le] at a b
        have h1 := mul_le_mul (show (1 - 4 * u) * (((H side)⁻¹ • derivativeExact p) r k) ≤ (E r k).val by linarith only [a.1])
          (show (1 - 4 * u) * (((H side)⁻¹ • derivativeExact p) k c) ≤ (E k c).val by linarith only [b.1]) (mul_nonneg c4 (pos k c))
          (val_nonneg (q r k).2.1)
        refine le_trans (le_of_eq ?_) h1
        ring
      have high : ∑ k, (E r k).val * (E k c).val ≤ (1 + 4 * u) ^ 2 * S := by
        rw [hS, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have a := (q r k).2.2
        have b := (q k c).2.2
        rw [abs_le] at a b
        have h1 := mul_le_mul (show (E r k).val ≤ (1 + 4 * u) * (((H side)⁻¹ • derivativeExact p) r k) by linarith only [a.2])
          (show (E k c).val ≤ (1 + 4 * u) * (((H side)⁻¹ • derivativeExact p) k c) by linarith only [b.2]) (val_nonneg (q k c).2.1)
          (mul_nonneg (show (0 : ℝ) ≤ 1 + 4 * u by linarith) (pos r k))
        refine h1.trans (le_of_eq ?_)
        ring
      have n1 : 1 - 65 * u ≤ (1 - 491 / 10 * u) * (1 - 4 * u) ^ 2 := by unfold u; norm_num
      have n2 : (1 + 491 / 10 * u) * (1 + 4 * u) ^ 2 ≤ 1 + 65 * u := by unfold u; norm_num
      have c1 : (0 : ℝ) ≤ 1 - 491 / 10 * u := by linarith
      have c2 : (0 : ℝ) ≤ 1 + 491 / 10 * u := by linarith
      constructor
      · refine le_trans (mul_le_mul_of_nonneg_right n1 S0) (le_trans ?_ lo)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left low c1
      · refine hi.trans (le_trans ?_ (mul_le_mul_of_nonneg_right n2 S0))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left high c2
    refine ⟨nn, S0, fun fin => ?_, fun ne z => ne ?_⟩
    · obtain ⟨a, b⟩ := two fin
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · have fin := fin_of_val_ne ne
      have b := (two fin).2
      rw [z, mul_zero] at b
      exact le_antisymm b (val_nonneg nn)

end

end holds.enclosures.cellproof
