import Audit.adjoint.NormsCellSmall

/-!
# `cell_norms`, lines 227-228: the second line of the table

From the stored `sq` to the stored `zp`: the sum over the kinds of the squared sums of the roots.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root)
open adjoint.norms_stage (UP)
open adjoint.norms.NC

namespace adjoint.norms

namespace NC

lemma sup_bound (M : ArithModel) {K : ℕ} (K2000 : K ≤ 2000) {keys : Fin K → ℤ × ℤ} {sq : Fin K → Float64Val}
    {S : Fin K → ℝ} (sqnn : ∀ k, NonNegOrInf (sq k))
    (SQ : ∀ k, (sq k).IsFin → 0 ≤ (sq k).val ∧ S k ≤ (1 - 3 / 10 ^ 10) * (sq k).val + 1 / 10 ^ 250 / 10 ^ 7)
    {rg : Fin (kinds keys).card → Float64Val}
    (hrg : ∀ g, arith.fma_products.BoundP false 0 (fun k : Fin K => (M.sqrt_rn (sq k), float64Zero))
      (fun k => (lit M (toGroup keys k ((kinds keys).orderEmbOfFin rfl g) : ℝ), float64Zero)) (rg g))
    {zp : Float64Val}
    (hzp : zp ∈ Assume.torch.sum M fun g : Fin (kinds keys).card =>
      M.mul_rn (M.mul_rn (rg g) (rg g)) (lit M (groupMult ((kinds keys).orderEmbOfFin rfl g))))
    (f : zp.IsFin) :
    (∀ k, (sq k).IsFin) ∧ Real.sqrt (∑ m ∈ kinds keys, (groupMult m : ℝ) *
        (∑ k ∈ Finset.univ.filter (fun k => wave keys k = m),
          (if m = 0 ∧ keys k ≠ 0 then (2 : ℝ) else 1) * Real.sqrt (S k)) ^ 2) ≤
        Real.sqrt zp.val + 1 / 10 ^ 123 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 250 / 10 ^ 73 := eta_le
  let G := (kinds keys).card
  let kindAt : Fin G → ℤ := fun g => (kinds keys).orderEmbOfFin rfl g
  have G2000 : G ≤ 2000 := by
    refine le_trans Finset.card_image_le ?_
    rwa [Finset.card_univ, Fintype.card_fin]
  let tg : Fin K → Fin G → ℕ := fun k g => toGroup keys k (kindAt g)
  have tg2 : ∀ k g, tg k g ≤ 2 := fun k g => by
    simp only [tg, toGroup]; split_ifs <;> norm_num
  have tl : ∀ k g, (lit M (tg k g)).IsFin ∧ (lit M (tg k g)).val = tg k g := fun k g =>
    lit_nat M ((tg2 k g).trans (by norm_num))
  have gm2 : ∀ g, groupMult (kindAt g) ≤ 2 := fun g => by unfold groupMult; split_ifs <;> norm_num
  have gl : ∀ g, (lit M (groupMult (kindAt g))).IsFin ∧
      (lit M (groupMult (kindAt g))).val = groupMult (kindAt g) := fun g =>
    lit_nat M ((gm2 g).trans (by norm_num))
  let s : Fin K → Float64Val := fun k => M.sqrt_rn (sq k)
  have snn : ∀ k, NonNegOrInf (s k) := fun k => sqrt_nni M (sqnn k)
  have tn : ∀ k g, NonNegOrInf (lit M (tg k g)) := fun k g =>
    nonNegOrInf_of_fin (tl k g).1 (by rw [(tl k g).2]; exact Nat.cast_nonneg _)
  have RL := fun g => real_low K2000 (hrg g) snn (fun k => tn k g)
  have rnn : ∀ g, NonNegOrInf (rg g) := fun g => (RL g).1
  have qn : ∀ g, NonNegOrInf (M.mul_rn (M.mul_rn (rg g) (rg g)) (lit M (groupMult (kindAt g)))) :=
    fun g => nonNegOrInf_mul_rn M (sq_nni M _)
      (nonNegOrInf_of_fin (gl g).1 (by rw [(gl g).2]; exact Nat.cast_nonneg _))
  obtain ⟨fq, z0, up⟩ := sum_up M (show G ≤ 10000 by omega) (hzp) qn f
  have frr : ∀ g, (M.mul_rn (rg g) (rg g)).IsFin := fun g => (mul_rn_isFin_args M (fq g)).1
  have fr : ∀ g, (rg g).IsFin := fun g => (mul_rn_isFin_args M (frr g)).1
  have RG : ∀ g, (∀ k, (s k).IsFin) ∧ 0 ≤ (rg g).val ∧
      ∑ k, (s k).val * (tg k g : ℝ) ≤ (1 + 2 / 10 ^ 12) * (rg g).val + 5000 * etaMin := by
    intro g
    obtain ⟨fin, low⟩ := (RL g).2 (fr g)
    refine ⟨fun k => (fin k).1, (rnn g).2 (fr g), ?_⟩
    have e : ∑ k, (s k).val * (lit M (tg k g)).val = ∑ k, (s k).val * (tg k g : ℝ) :=
      Finset.sum_congr rfl fun k _ => by rw [(tl k g).2]
    rw [e] at low
    have Y0 : 0 ≤ ∑ k, (s k).val * (tg k g : ℝ) :=
      Finset.sum_nonneg fun k _ => mul_nonneg ((snn k).2 (fin k).1) (Nat.cast_nonneg _)
    have a := mul_le_mul_of_nonneg_left (show (1 - 1 / 10 ^ 12) * (∑ k, (s k).val * (tg k g : ℝ)) ≤
      (rg g).val + 4000 * etaMin by linarith) (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 12 by norm_num)
    have b : ∑ k, (s k).val * (tg k g : ℝ) ≤
        (1 + 2 / 10 ^ 12) * ((1 - 1 / 10 ^ 12) * ∑ k, (s k).val * (tg k g : ℝ)) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left Y0 (by norm_num)
    have c : (1 + 2 / 10 ^ 12) * (4000 * etaMin) ≤ 5000 * etaMin := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) e0
    linarith
  have gof : ∀ k, ∃ g, kindAt g = wave keys k := by
    intro k
    have m : wave keys k ∈ kinds keys := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (kinds keys) rfl] at m
    exact m
  have fsq : ∀ k, (sq k).IsFin := by
    intro k
    obtain ⟨g, -⟩ := gof k
    exact (sqrt_low M ((RG g).1 k)).1
  refine ⟨fsq, ?_⟩
  have fs : ∀ k, (s k).IsFin := by
    intro k
    obtain ⟨g, -⟩ := gof k
    exact (RG g).1 k
  let a : Fin K → ℝ := fun k => Real.sqrt (S k)
  have asm : ∀ k, a k ≤ (1 - 1 / 10 ^ 10) * (s k).val + 1 / 10 ^ 128 := by
    intro k
    obtain ⟨sq0, le'⟩ := SQ k (fsq k)
    obtain ⟨-, -, sl⟩ := sqrt_low M (fs k)
    have s0 : 0 ≤ (s k).val := (snn k).2 (fs k)
    set x := (sq k).val with hx
    have r0 := Real.sqrt_nonneg x
    have rs : Real.sqrt x ≤ (1 + 2 * u) * (s k).val := by
      have c : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; norm_num
      have d := mul_le_mul_of_nonneg_right c r0
      have g := mul_le_mul_of_nonneg_left sl (show 0 ≤ 1 + 2 * u by linarith)
      linarith
    have b : a k ≤ (1 - 15 / 10 ^ 11) * Real.sqrt x + 1 / 10 ^ 128 := by
      show Real.sqrt (S k) ≤ _
      rw [Real.sqrt_le_left (add_nonneg (mul_nonneg (by norm_num) r0) (by positivity))]
      refine le'.trans ?_
      rw [add_sq, mul_pow, Real.sq_sqrt sq0]
      have c : (1 - 3 / 10 ^ 10) * x ≤ (1 - 15 / 10 ^ 11) ^ 2 * x := mul_le_mul_of_nonneg_right (by norm_num) sq0
      have d : (1 / 10 ^ 250 / 10 ^ 7 : ℝ) ≤ (1 / 10 ^ 128) ^ 2 := by norm_num
      have g : 0 ≤ 2 * ((1 - 15 / 10 ^ 11) * Real.sqrt x) * (1 / 10 ^ 128 : ℝ) :=
        mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (by norm_num) r0)) (by positivity)
      linarith
    have c := mul_le_mul_of_nonneg_left rs (show (0 : ℝ) ≤ 1 - 15 / 10 ^ 11 by norm_num)
    have d : (1 - 15 / 10 ^ 11) * (1 + 2 * u) ≤ (1 - 1 / 10 ^ 10 : ℝ) := by rw [hu]; norm_num
    have g := mul_le_mul_of_nonneg_right d s0
    linarith
  let X : Fin G → ℝ := fun g => ∑ k, (tg k g : ℝ) * a k
  let e : Fin G → ℝ := fun g => 1 / 10 ^ 128 * (∑ k, (tg k g : ℝ)) + 6000 * etaMin
  have X0 : ∀ g, 0 ≤ X g := fun g => Finset.sum_nonneg fun k _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have e00 : ∀ g, 0 ≤ e g := fun g => add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => Nat.cast_nonneg _)) (by linarith)
  have r0 : ∀ g, 0 ≤ (rg g).val := fun g => (RG g).2.1
  have Xle : ∀ g, X g ≤ (1 - 4 / 10 ^ 11) * (rg g).val + e g := by
    intro g
    have one : ∀ k, (tg k g : ℝ) * a k ≤
        (1 - 1 / 10 ^ 10) * ((s k).val * (tg k g : ℝ)) + 1 / 10 ^ 128 * (tg k g : ℝ) := by
      intro k
      refine (mul_le_mul_of_nonneg_left (asm k) (Nat.cast_nonneg (tg k g))).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun k _ => one k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have b := mul_le_mul_of_nonneg_left (RG g).2.2 (show (0 : ℝ) ≤ 1 - 1 / 10 ^ 10 by norm_num)
    rw [mul_add] at b
    have c : (1 - 1 / 10 ^ 10) * ((1 + 2 / 10 ^ 12) * (rg g).val) ≤ (1 - 4 / 10 ^ 11) * (rg g).val := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (r0 g)
    have d : (1 - 1 / 10 ^ 10) * (5000 * etaMin) ≤ 5000 * etaMin :=
      mul_le_of_le_one_left (by linarith) (by norm_num)
    have t : e g = 1 / 10 ^ 128 * (∑ k, (tg k g : ℝ)) + 6000 * etaMin := rfl
    linarith
  -- the errors of all groups together
  have total : ∑ g, ∑ k, (tg k g : ℝ) ≤ 4000 := by
    rw [Finset.sum_comm]
    have one : ∀ k, ∑ g, (tg k g : ℝ) ≤ 2 := by
      intro k
      obtain ⟨g0, hg0⟩ := gof k
      rw [Finset.sum_eq_single g0]
      · exact_mod_cast tg2 k g0
      · intro g _ ne
        have : kindAt g ≠ wave keys k := fun c => ne
          (((kinds keys).orderEmbOfFin rfl).injective (c.trans hg0.symm))
        simp only [tg, toGroup, if_neg (Ne.symm this), Nat.cast_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    refine (Finset.sum_le_sum fun k _ => one k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (K : ℝ) ≤ 2000 := by exact_mod_cast K2000
    linarith
  have esum : ∑ g, e g ≤ 1 / 10 ^ 124 := by
    show ∑ g, (1 / 10 ^ 128 * (∑ k, (tg k g : ℝ)) + 6000 * etaMin) ≤ _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have a := mul_le_mul_of_nonneg_left total (show (0 : ℝ) ≤ 1 / 10 ^ 128 by positivity)
    have b : (G : ℝ) * (6000 * etaMin) ≤ 2000 * (6000 * etaMin) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast G2000) (by linarith)
    have c : (2000 : ℝ) * (6000 * etaMin) ≤ 1 / 10 ^ 128 := by
      have d := mul_le_mul_of_nonneg_left es (show (0 : ℝ) ≤ 12000000 by norm_num)
      have g : (12000000 : ℝ) * (1 / 10 ^ 250 / 10 ^ 73) ≤ 1 / 10 ^ 128 := by norm_num
      linarith
    have d : (1 / 10 ^ 128 : ℝ) * 4000 + 1 / 10 ^ 128 ≤ 1 / 10 ^ 124 := by norm_num
    linarith
  let m : Fin G → ℝ := fun g => (groupMult (kindAt g) : ℝ)
  have m0 : ∀ g, 0 ≤ m g := fun g => Nat.cast_nonneg _
  have mle : ∀ g, m g ≤ 2 := fun g => by
    show (groupMult (kindAt g) : ℝ) ≤ 2
    exact_mod_cast gm2 g
  have lhs : (∑ n ∈ kinds keys, (groupMult n : ℝ) *
      (∑ k ∈ Finset.univ.filter (fun k => wave keys k = n),
        (if n = 0 ∧ keys k ≠ 0 then (2 : ℝ) else 1) * Real.sqrt (S k)) ^ 2) = ∑ g, m g * X g ^ 2 := by
    rw [sum_kinds]
    refine Finset.sum_congr rfl fun g _ => ?_
    have inner : (∑ k ∈ Finset.univ.filter (fun k => wave keys k = kindAt g),
        (if kindAt g = 0 ∧ keys k ≠ 0 then (2 : ℝ) else 1) * Real.sqrt (S k)) = X g := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [tg, toGroup, a]
      by_cases c : wave keys k = kindAt g
      · rw [if_pos c, if_pos c, c]
        split_ifs <;> simp
      · rw [if_neg c, if_neg c, Nat.cast_zero, zero_mul]
    change (groupMult (kindAt g) : ℝ) * _ = _
    rw [← inner]
  rw [lhs]
  let B : Fin G → ℝ := fun g => (1 - 4 / 10 ^ 11) * (rg g).val
  have step1 : Real.sqrt (∑ g, m g * X g ^ 2) ≤ Real.sqrt (∑ g, m g * (B g + e g) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (X0 g) (Xle g) 2) (m0 g))
  have step2 := sqrt_weighted_add Finset.univ m B e (fun g _ => m0 g)
  have step3 : Real.sqrt (∑ g, m g * e g ^ 2) ≤ 2 * (1 / 10 ^ 124) := by
    rw [Real.sqrt_le_left (by positivity)]
    have a : ∑ g, m g * e g ^ 2 ≤ 2 * ∑ g, e g ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (mle g) (sq_nonneg _)
    have b := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := e) (fun g _ => e00 g)
    have c := pow_le_pow_left₀ (Finset.sum_nonneg fun g _ => e00 g) esum 2
    have d : 2 * (1 / 10 ^ 124 : ℝ) ^ 2 ≤ (2 * (1 / 10 ^ 124)) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    linarith
  have sq_r : ∑ g, m g * (rg g).val ^ 2 ≤ (1 + 3 / 10 ^ 12) * zp.val + 6000 * etaMin := by
    have one : ∀ g, m g * (rg g).val ^ 2 ≤
        (1 + 5 * u) * (M.mul_rn (M.mul_rn (rg g) (rg g)) (lit M (groupMult (kindAt g)))).val +
          3 * etaMin := by
      intro g
      have rr : (1 - u) * ((rg g).val * (rg g).val) - etaMin / 2 ≤
          (M.mul_rn (rg g) (rg g)).val := mul_low M (frr g) (r0 g) (r0 g) le_rfl le_rfl
      have rr0 : 0 ≤ (M.mul_rn (rg g) (rg g)).val := (sq_nni M _).2 (frr g)
      have ql : (1 - u) * ((M.mul_rn (rg g) (rg g)).val * m g) - etaMin / 2 ≤
          (M.mul_rn (M.mul_rn (rg g) (rg g)) (lit M (groupMult (kindAt g)))).val :=
        mul_low M (fq g) rr0 (m0 g) le_rfl (gl g).2.ge
      set v := (M.mul_rn (M.mul_rn (rg g) (rg g)) (lit M (groupMult (kindAt g)))).val with hv
      set w := (M.mul_rn (rg g) (rg g)).val with hw
      set r := (rg g).val with hr
      have v0 : 0 ≤ v := (qn g).2 (fq g)
      have inv : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; norm_num
      have a1 : r ^ 2 ≤ (1 + 2 * u) * (w + etaMin / 2) := by
        have g' := mul_le_mul_of_nonneg_right inv (mul_nonneg (r0 g) (r0 g))
        have i := mul_le_mul_of_nonneg_left (show (1 - u) * (r * r) ≤ w + etaMin / 2 by linarith)
          (show 0 ≤ 1 + 2 * u by linarith)
        rw [pow_two]; linarith
      have a2 : w * m g ≤ (1 + 2 * u) * (v + etaMin / 2) := by
        have g' := mul_le_mul_of_nonneg_right inv (mul_nonneg rr0 (m0 g))
        have i := mul_le_mul_of_nonneg_left (show (1 - u) * (w * m g) ≤ v + etaMin / 2 by linarith)
          (show 0 ≤ 1 + 2 * u by linarith)
        linarith
      have b := mul_le_mul_of_nonneg_left a1 (m0 g)
      have t : m g * ((1 + 2 * u) * (w + etaMin / 2)) = (1 + 2 * u) * (w * m g) + (1 + 2 * u) * m g * (etaMin / 2) := by
        ring
      have c := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 1 + 2 * u by linarith)
      have k1 : (1 + 2 * u) * (1 + 2 * u) ≤ 1 + 5 * u := by rw [hu]; norm_num
      have d := mul_le_mul_of_nonneg_right k1 (show 0 ≤ v + etaMin / 2 by linarith)
      have g' : (1 + 2 * u) * m g ≤ 3 := by
        have := mul_le_mul (show 1 + 2 * u ≤ 3 / 2 by rw [hu]; norm_num) (mle g) (m0 g) (by norm_num)
        linarith
      have i := mul_le_mul_of_nonneg_right g' (show 0 ≤ etaMin / 2 by linarith)
      have l : (1 + 5 * u) * (etaMin / 2) ≤ etaMin := by
        have := mul_le_mul_of_nonneg_right (show 1 + 5 * u ≤ 2 by rw [hu]; norm_num)
          (show 0 ≤ etaMin / 2 by linarith)
        linarith
      linarith
    refine (Finset.sum_le_sum fun g _ => one g).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have a := mul_le_mul_of_nonneg_left up (show 0 ≤ 1 + 5 * u by linarith)
    have b : (1 + 5 * u) * ((1 + 2 / 10 ^ 12) * zp.val) ≤ (1 + 3 / 10 ^ 12) * zp.val := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [hu]; norm_num) z0
    have c : (G : ℝ) * (3 * etaMin) ≤ 2000 * (3 * etaMin) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast G2000) (by linarith)
    linarith
  have step4 : Real.sqrt (∑ g, m g * B g ^ 2) ≤ Real.sqrt zp.val + 1 / 10 ^ 150 := by
    have e1 : ∑ g, m g * B g ^ 2 = (1 - 4 / 10 ^ 11) ^ 2 * ∑ g, m g * (rg g).val ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      show m g * ((1 - 4 / 10 ^ 11) * (rg g).val) ^ 2 = (1 - 4 / 10 ^ 11) ^ 2 * (m g * (rg g).val ^ 2)
      rw [mul_pow]
      exact mul_left_comm _ _ _
    rw [e1, Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (by positivity))]
    have a := mul_le_mul_of_nonneg_left sq_r (sq_nonneg (1 - 4 / 10 ^ 11 : ℝ))
    have b : (1 - 4 / 10 ^ 11) ^ 2 * ((1 + 3 / 10 ^ 12) * zp.val) ≤ zp.val := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left z0 (by norm_num)
    have c : (1 - 4 / 10 ^ 11) ^ 2 * (6000 * etaMin) ≤ 6000 * etaMin :=
      mul_le_of_le_one_left (by linarith) (by norm_num)
    have d : 6000 * etaMin ≤ (1 / 10 ^ 150 : ℝ) ^ 2 := by
      have g := mul_le_mul_of_nonneg_left es (show (0 : ℝ) ≤ 6000 by norm_num)
      refine g.trans ?_
      norm_num
    rw [add_sq, Real.sq_sqrt z0]
    have g : 0 ≤ 2 * Real.sqrt zp.val * (1 / 10 ^ 150 : ℝ) :=
      mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (by positivity)
    linarith
  have last : (1 / 10 ^ 150 : ℝ) + 2 * (1 / 10 ^ 124) ≤ 1 / 10 ^ 123 := by norm_num
  linarith

end NC

end adjoint.norms
