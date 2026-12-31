import Audit.models.CellModelsEncloseMajSum

/-!
# `models/cell_models.py`, `majorants` (lines 498-514): the model part, and the area

`maj_model_spec`, the difference of two finite numbers, and the area of the box.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

/-- A quotient of a number `≥ 0` or `+∞` by a finite number `> 0` is `≥ 0` or `+∞`. -/
lemma maj_nni_div (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : b.IsFin) (bp : 0 < b.val) :
    NonNegOrInf (M.div_rn a b) := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  have y0 : 0 < y := bp
  cases a with
  | finite x hx =>
    have x0 : 0 ≤ x := ha.2 trivial
    have q : 0 ≤ x / y := div_nonneg x0 y0.le
    rw [M.div_rn_fin x hx y hy y0.ne']
    unfold roundRNVal
    split_ifs with h1 h2
    · exact ⟨by simp, fun _ => rn_nonneg M q⟩
    · exact ⟨by simp, fun h => h.elim⟩
    · have z : x / y = 0 := le_antisymm (le_of_not_gt h2) q
      rw [z, rn_zero, abs_zero] at h1
      exact absurd omegaMax_nonneg h1
  | posInf =>
    rw [M.div_rn_posInf_fin_ne y hy y0.ne', if_pos y0]
    exact ⟨by simp, fun h => h.elim⟩
  | negInf => exact absurd rfl ha.1
  | nan =>
    rw [M.div_rn_nan_left]
    exact ⟨by simp, fun h => h.elim⟩

/-- The model part of one kept label and quantity, from below. -/
lemma maj_model_spec (M : ArithModel) {d m : ℕ} {N2 N3 root : Float64Val} {sq : Fin (d + 1) → Float64Val}
    {p : Fin m → Fin (d + 1) → Fin (d + 1) → ComplexF} {n : Fin 11 → ℝ} {area : ℝ}
    (f2 : N2.IsFin) (f3 : N3.IsFin) (n2 : n 2 = N2.val) (n3 : n 3 = N3.val) (h2 : 1 ≤ N2.val) (h3 : 1 ≤ N3.val)
    (d100 : d ≤ 100) (m9 : m ≤ 9) (rf : root.IsFin) (r0 : 0 < root.val) (rup : root.val ≤ (1 + 5 * u) * Real.sqrt area)
    (area0 : 0 < area) (area1 : area ≤ 10 ^ 25)
    (sqs : ∀ a, AtLeast (sq a) ((1 - u) * Real.sqrt (2 * a.val + 1)))
    {md : Float64Val} (hm : md ∈ maj_model M N2 N3 root sq p) :
    NonNegOrInf md ∧ (md.IsFin →
      (1 - 10300 * u) * maj_model_exact n area (fun c a b => kept (p c a b)) ≤ md.val ∧
      (maj_model_exact n area (fun c a b => kept (p c a b)) = 0 ∨
        1 / 10 ^ 290 ≤ maj_model_exact n area (fun c a b => kept (p c a b)))) := by
  simp only [maj_model, Prog.mem_bind, Prog.mem_each] at hm
  obtain ⟨pa, hpa, pb, hpb, mods, hmods, sums, hsums, hout⟩ := hm
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have q1 : 1 - u ≤ 1 := by linarith
  have pal : ∀ a : Fin (d + 1), AtLeast (pa a) ((1 - 26 / 5 * u) * N2.val ^ a.val) := fun a => torch_pow_low (hpa a) f2 h2
  have pbl : ∀ a : Fin (d + 1), AtLeast (pb a) ((1 - 26 / 5 * u) * N3.val ^ a.val) := fun a => torch_pow_low (hpb a) f3 h3
  -- the moduli
  have modl : ∀ c a b, AtLeast (mods c a b) ((1 - 6 * u) * kept (p c a b)) :=
    fun c a b => mod_abs_low M (hmods c a b)
  set S : Fin (d + 1) → Fin (d + 1) → ℝ := fun a b => ∑ c, kept (p c a b) with hS
  have S0 : ∀ a b, 0 ≤ S a b := fun a b => Finset.sum_nonneg fun c _ => kept_nonneg _
  have Sn : ∀ a b, S a b = 0 ∨ (1 : ℝ) / 10 ^ 272 ≤ S a b := by
    intro a b
    by_cases h : ∀ c, kept (p c a b) = 0
    · left; exact Finset.sum_eq_zero fun c _ => h c
    · right
      obtain ⟨c, hc⟩ := not_forall.1 h
      refine le_trans ?_ (Finset.single_le_sum (f := fun c => kept (p c a b)) (fun c _ => kept_nonneg _)
        (Finset.mem_univ c))
      unfold kept at hc ⊢
      split_ifs at hc ⊢ with h'
      · have h1' : (1 : ℝ) / 10 ^ 272 ≤ 2 ^ (-900 : ℤ) := by
          rw [show (-900 : ℤ) = -((900 : ℕ) : ℤ) by norm_num, two_neg]
          exact one_div_le_one_div_of_le (by positivity)
            (two_le_ten 9 63 19 (by norm_num) (by norm_num) (by norm_num))
        exact le_trans h1' h'
      · exact (hc rfl).elim
  have suml : ∀ a b, AtLeast (sums a b) ((1 - 14 * u) * S a b) :=
    fun a b => sum9_low M m9 (fun c => kept_nonneg _) (fun c => modl c a b) (hsums a b)
  -- the roots
  have s1 : ∀ a : Fin (d + 1), (1 : ℝ) ≤ Real.sqrt (2 * a.val + 1) := fun a => by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
    linarith
  have s15 : ∀ a : Fin (d + 1), Real.sqrt (2 * a.val + 1) ≤ 15 := fun a => by
    rw [Real.sqrt_le_left (by norm_num)]
    have : (a.val : ℝ) ≤ 100 := by
      have := a.isLt
      exact_mod_cast (show a.val ≤ 100 by omega)
    linarith
  have sA : Real.sqrt area ≤ 10 ^ 13 := by
    rw [Real.sqrt_le_left (by norm_num)]
    refine area1.trans (by norm_num)
  have sA0 : 0 < Real.sqrt area := Real.sqrt_pos.2 area0
  have half : (1 : ℝ) / 2 ≤ 1 - 40 * u := by linarith
  set fa : Fin ((d + 1) * (d + 1)) → Float64Val := fun k =>
    M.mul_rn (pa (finProdFinEquiv.symm k).1) (pb (finProdFinEquiv.symm k).2) with hfa
  set fb : Fin ((d + 1) * (d + 1)) → Float64Val := fun k =>
    M.div_rn (M.mul_rn (sums (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      (M.mul_rn (sq (finProdFinEquiv.symm k).1) (sq (finProdFinEquiv.symm k).2))) root with hfb
  set ex : Fin (d + 1) → Fin (d + 1) → ℝ := fun a b =>
    S a b * (Real.sqrt (2 * a.val + 1) * Real.sqrt (2 * b.val + 1) / Real.sqrt area) * n 2 ^ a.val * n 3 ^ b.val
    with hex
  have exn : maj_model_exact n area (fun c a b => kept (p c a b)) = ∑ a, ∑ b, ex a b := rfl
  -- the two factors are never below 0
  have ann : ∀ k, NonNegOrInf (fa k) := fun k => nonNegOrInf_mul_rn M (pal _).1 (pbl _).1
  have bnn : ∀ k, NonNegOrInf (fb k) := by
    intro k
    set a := (finProdFinEquiv.symm k).1 with ha
    set b := (finProdFinEquiv.symm k).2 with hb
    have e : fb k = M.div_rn (M.mul_rn (sums a b) (M.mul_rn (sq a) (sq b))) root := rfl
    rw [e]
    have sqn : NonNegOrInf (M.mul_rn (sq a) (sq b)) := nonNegOrInf_mul_rn M (sqs a).1 (sqs b).1
    have xn : NonNegOrInf (M.mul_rn (sums a b) (M.mul_rn (sq a) (sq b))) := nonNegOrInf_mul_rn M (suml a b).1 sqn
    have qn : NonNegOrInf (M.div_rn (M.mul_rn (sums a b) (M.mul_rn (sq a) (sq b))) root) :=
      maj_nni_div M xn rf r0
    exact qn
  have low := card_low M hout ann bnn
  refine ⟨low.1, fun f => ?_⟩
  obtain ⟨all, all2⟩ := low.2 f
  have entry : ∀ k, (1 - 40 * u) * ex (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 ≤ (fa k).val * (fb k).val ∧
      (ex (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 = 0 ∨
        1 / 10 ^ 290 ≤ ex (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
    intro k
    have af := (all k).1
    have bf := (all k).2
    have tn : 0 ≤ (fa k).val * (fb k).val := mul_nonneg ((ann k).2 af) ((bnn k).2 bf)
    set a := (finProdFinEquiv.symm k).1 with ha
    set b := (finProdFinEquiv.symm k).2 with hb
    have N2a : 1 ≤ N2.val ^ a.val := one_le_pow₀ h2
    have N3b : 1 ≤ N3.val ^ b.val := one_le_pow₀ h3
    have ee : ex a b = N2.val ^ a.val * N3.val ^ b.val *
        (S a b * (Real.sqrt (2 * a.val + 1) * Real.sqrt (2 * b.val + 1)) / Real.sqrt area) := by
      simp only [hex, n2, n3]; ring
    rcases Sn a b with S00 | Sbig
    · have : ex a b = 0 := by rw [ee, S00]; ring
      exact ⟨by rw [this, mul_zero]; exact tn, Or.inl this⟩
    have one := model_term M (pal a) (pbl b) N2a N3b (sqs a) (sqs b) (s1 a) (s1 b) (suml a b) Sbig rf r0 rup sA0 sA af bf
    rw [ee]
    exact ⟨one.1, Or.inr one.2⟩
  have reindex : ∑ k : Fin ((d + 1) * (d + 1)), ex (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      = ∑ a, ∑ b, ex a b := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  have ex0 : ∀ a b, 0 ≤ ex a b := by
    intro a b
    have n20 : 0 ≤ n 2 := by rw [n2]; linarith
    have n30 : 0 ≤ n 3 := by rw [n3]; linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (S0 a b) (div_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) sA0.le)) (pow_nonneg n20 _)) (pow_nonneg n30 _)
  have T0 : 0 ≤ ∑ a, ∑ b, ex a b := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ex0 a b
  have dich : (∑ a, ∑ b, ex a b) = 0 ∨ 1 / 10 ^ 290 ≤ ∑ a, ∑ b, ex a b := by
    by_cases h : ∀ a b, ex a b = 0
    · left
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => h a b
    · right
      obtain ⟨a, ha⟩ := not_forall.1 h
      obtain ⟨b, hb⟩ := not_forall.1 ha
      have k := (entry (finProdFinEquiv (a, b))).2
      simp only [Equiv.symm_apply_apply] at k
      have le : ex a b ≤ ∑ a, ∑ b, ex a b :=
        (Finset.single_le_sum (f := fun b => ex a b) (fun b _ => ex0 a b) (Finset.mem_univ b)).trans
          (Finset.single_le_sum (f := fun a => ∑ b, ex a b) (fun a _ => Finset.sum_nonneg fun b _ => ex0 a b)
            (Finset.mem_univ a))
      exact (k.resolve_left hb).trans le
  rw [exn]
  refine ⟨?_, dich⟩
  rcases dich with h0 | hbig
  · rw [h0, mul_zero]; exact low.1.2 f
  have h1' : (1 - 40 * u) * ∑ a, ∑ b, ex a b ≤ ∑ k, (fa k).val * (fb k).val := by
    rw [← reindex, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (entry k).1
  have K : (d + 1) * (d + 1) ≤ 10201 := by
    have := Nat.mul_le_mul (show d + 1 ≤ 101 by omega) (show d + 1 ≤ 101 by omega)
    omega
  have gr := growth_10201 K
  have etaMin0 := etaMin_pos.le
  set Sm := ∑ k, (fa k).val * (fb k).val with hSm
  set T := ∑ a, ∑ b, ex a b with hT
  have Sm0 : 0 ≤ Sm := Finset.sum_nonneg fun k _ => mul_nonneg ((ann k).2 (all k).1) ((bnn k).2 (all k).2)
  have e1 := mul_le_mul_of_nonneg_right (checked_10201 K) Sm0
  have e2 : (((d + 1) * (d + 1) : ℕ) : ℝ) * etaMin * (1 + u) ^ ((d + 1) * (d + 1)) ≤ 20402 * etaMin := by
    have n1 : (((d + 1) * (d + 1) : ℕ) : ℝ) ≤ 10201 := by exact_mod_cast K
    have h1' := mul_le_mul (mul_le_mul_of_nonneg_right n1 etaMin0) gr.2
      (pow_nonneg (by linarith) _) (mul_nonneg (by norm_num) etaMin0)
    linarith
  have q2 : (0 : ℝ) ≤ 1 - 102011 / 10 * u := by unfold u; norm_num
  have h3' : (1 - 102011 / 10 * u) * Sm - 20402 * etaMin ≤ md.val := by
    have e : (1 - 102011 / 10 * u) * Sm = Sm - 102011 / 10 * u * Sm := by ring
    linarith
  have h4' := mul_le_mul_of_nonneg_left h1' q2
  have h5' : 1 - 10250 * u ≤ (1 - 102011 / 10 * u) * (1 - 40 * u) := by unfold u; norm_num
  have h6' := mul_le_mul_of_nonneg_right h5' T0
  have tiny : 20402 * etaMin ≤ 50 * u * T := by
    have h2' : 20402 * etaMin ≤ 50 * u * (1 / 10 ^ 290) := by
      have h7' : (20402 : ℝ) * (1 / 10 ^ 320) ≤ 50 * u * (1 / 10 ^ 290) := by
        have k : (1 : ℝ) / 10 ^ 320 = (1 / 10 ^ 30) * (1 / 10 ^ 290) := by
          rw [one_div_mul_one_div, ← pow_add]
        rw [k, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by positivity)
      linarith [etaMin_small]
    exact h2'.trans (mul_le_mul_of_nonneg_left hbig (by linarith))
  have e3 : (1 - 10300 * u) * T = (1 - 10250 * u) * T - 50 * u * T := by ring
  have e4 : (1 - 102011 / 10 * u) * ((1 - 40 * u) * T) = (1 - 102011 / 10 * u) * (1 - 40 * u) * T := by ring
  linarith

/-! ### The phase (lines 498-514) -/

lemma sub_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : |a.val - b.val| ≤ 10 ^ 13) :
    (M.sub_rn a b).IsFin := by
  rw [sub_rn_finite M ha hb]
  exact (holds.fields.round_ok M (h.trans (le_trans (show (10 : ℝ) ^ 13 ≤ 2 ^ (44 : ℤ) by norm_num)
    (zpow_le_zpow_right₀ one_le_two (by norm_num))))).1

/-- The area of the box and its root, as held. -/
lemma maj_area_spec (M : ArithModel) {box : Cells.Box} (sr : Side box.r1 box.r2) (sz : Side box.z1 box.z2)
    {root : Float64Val}
    (h : root ∈ Lib.rel (M.mul_rn (M.sub_rn box.r2 box.r1) (M.sub_rn box.z2 box.z1)).IsFin (2 * u)
      (Real.sqrt (M.mul_rn (M.sub_rn box.r2 box.r1) (M.sub_rn box.z2 box.z1)).val)) :
    root.IsFin ∧ 0 < root.val ∧ root.val ≤ (1 + 5 * u) * Real.sqrt (box_area box) ∧ 0 < box_area box ∧
      box_area box ≤ 10 ^ 25 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have side : ∀ a b : Float64Val, Side a b → (M.sub_rn b a).IsFin ∧
      (1 - u) * (b.val - a.val) ≤ (M.sub_rn b a).val ∧ (M.sub_rn b a).val ≤ (1 + u) * (b.val - a.val) := by
    intro a b s
    have w0 : 0 ≤ b.val - a.val := le_trans (by norm_num) s.lo
    have f := sub_fin M s.b_fin s.a_fin (by
      rw [abs_of_nonneg w0]; exact s.hi.trans (by norm_num))
    have e := rn_rel_err_pos M (x := b.val - a.val)
      (le_trans (show (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 12 from
        normal_of_ge (ten_inv (show 12 ≤ 300 by norm_num))) s.lo)
    rw [← sub_rn_val M f] at e
    have k := abs_le.1 e
    refine ⟨f, ?_, ?_⟩
    · rw [show (1 - u) * (b.val - a.val) = (b.val - a.val) - u * (b.val - a.val) by ring]; linarith [k.1]
    · rw [show (1 + u) * (b.val - a.val) = (b.val - a.val) + u * (b.val - a.val) by ring]; linarith [k.2]
  have r := side _ _ sr
  have z := side _ _ sz
  set wr := box.r2.val - box.r1.val with hwr
  set wz := box.z2.val - box.z1.val with hwz
  have wr0 : 1 / 10 ^ 12 ≤ wr := sr.lo
  have wz0 : 1 / 10 ^ 12 ≤ wz := sz.lo
  have wr1 : wr ≤ 10 ^ 12 := sr.hi
  have wz1 : wz ≤ 10 ^ 12 := sz.hi
  have wrp : 0 ≤ wr := le_trans (by norm_num) wr0
  have wzp : 0 ≤ wz := le_trans (by norm_num) wz0
  set a := (M.sub_rn box.r2 box.r1).val with ha
  set b := (M.sub_rn box.z2 box.z1).val with hb
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have a0 : 0 ≤ a := le_trans (mul_nonneg q0 wrp) r.2.1
  have b0 : 0 ≤ b := le_trans (mul_nonneg q0 wzp) z.2.1
  have A0 : (1 : ℝ) / 10 ^ 24 ≤ wr * wz := by
    have := mul_le_mul wr0 wz0 (by norm_num) wrp
    exact le_trans (by norm_num) this
  have A1 : wr * wz ≤ 10 ^ 24 := by
    have := mul_le_mul wr1 wz1 wzp (by norm_num)
    exact this.trans (by norm_num)
  have Ap : 0 < wr * wz := lt_of_lt_of_le (by positivity) A0
  have ab_up : a * b ≤ (1 + 3 * u) * (wr * wz) := by
    have h1' := mul_le_mul r.2.2 z.2.2 b0 (mul_nonneg (by linarith) wrp)
    have h2' : (1 + u) * (1 + u) ≤ 1 + 3 * u := by
      have : u * u ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hu
      rw [show (1 + u) * (1 + u) = 1 + 2 * u + u * u by ring]; linarith
    have h3' := mul_le_mul_of_nonneg_right h2' Ap.le
    have e : (1 + u) * wr * ((1 + u) * wz) = (1 + u) * (1 + u) * (wr * wz) := by ring
    linarith
  have ab_lo : (1 - 3 * u) * (wr * wz) ≤ a * b := by
    have h1' := mul_le_mul r.2.1 z.2.1 (mul_nonneg q0 wzp) a0
    have h2' : 1 - 3 * u ≤ (1 - u) * (1 - u) := by
      rw [show (1 - u) * (1 - u) = 1 - 2 * u + u * u by ring]
      linarith [mul_nonneg hu hu]
    have h3' := mul_le_mul_of_nonneg_right h2' Ap.le
    have e : (1 - u) * wr * ((1 - u) * wz) = (1 - u) * (1 - u) * (wr * wz) := by ring
    linarith
  have ab25 : a * b ≤ 10 ^ 25 := by
    refine ab_up.trans ?_
    have := mul_le_mul (show 1 + 3 * u ≤ 2 by linarith) A1 Ap.le (by norm_num : (0 : ℝ) ≤ 2)
    exact this.trans (by norm_num)
  have ab0 := mul_nonneg a0 b0
  have big : (10 : ℝ) ^ 25 ≤ 2 ^ (1000 : ℤ) :=
    le_trans (show (10 : ℝ) ^ 25 ≤ 2 ^ (84 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have P := holds.fields.mul_ok M r.1 z.1 (show |a * b| ≤ 2 ^ (1000 : ℤ) by
    rw [abs_of_nonneg ab0]; exact ab25.trans big)
  set ar := (M.mul_rn (M.sub_rn box.r2 box.r1) (M.sub_rn box.z2 box.z1)).val with har
  have P2 := P.2
  rw [← ha, ← hb, abs_of_nonneg ab0] at P2
  have Pb := abs_le.1 P2
  have em := etaMin_small
  have tiny : etaMin ≤ u * (wr * wz) := by
    have h1' : (1 : ℝ) / 10 ^ 320 ≤ u * (1 / 10 ^ 24) :=
      (ten_inv (show 100 ≤ 320 by norm_num)).trans (by unfold u; norm_num)
    exact em.trans (h1'.trans (mul_le_mul_of_nonneg_left A0 hu))
  have ar_up : ar ≤ (1 + 5 * u) * (wr * wz) := by
    have h0' : a * b ≤ (1 + 5 / 2 * u) * (wr * wz) := by
      have h1' := mul_le_mul r.2.2 z.2.2 b0 (mul_nonneg (by linarith) wrp)
      have h2' : (1 + u) * (1 + u) ≤ 1 + 5 / 2 * u := by
        have : u * u ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hu
        rw [show (1 + u) * (1 + u) = 1 + 2 * u + u * u by ring]; linarith
      have h3' := mul_le_mul_of_nonneg_right h2' Ap.le
      have e : (1 + u) * wr * ((1 + u) * wz) = (1 + u) * (1 + u) * (wr * wz) := by ring
      linarith
    have h1' : u * (a * b) ≤ u * ((3 / 2) * (wr * wz)) :=
      mul_le_mul_of_nonneg_left (h0'.trans (mul_le_mul_of_nonneg_right (by linarith) Ap.le)) hu
    have e1 : u * ((3 / 2) * (wr * wz)) = 3 / 2 * (u * (wr * wz)) := by ring
    have e2 : (1 + 5 * u) * (wr * wz) = wr * wz + 5 * (u * (wr * wz)) := by ring
    have e3 : (1 + 5 / 2 * u) * (wr * wz) = wr * wz + 5 / 2 * (u * (wr * wz)) := by ring
    linarith [Pb.2]
  have ar_lo : (1 - 8 * u) * (wr * wz) ≤ ar := by
    have h1' : u * (a * b) ≤ u * ((1 + 3 * u) * (wr * wz)) := mul_le_mul_of_nonneg_left ab_up hu
    have h2' : u * ((1 + 3 * u) * (wr * wz)) ≤ u * (2 * (wr * wz)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) Ap.le) hu
    have e1 : u * (2 * (wr * wz)) = 2 * (u * (wr * wz)) := by ring
    have e2 : (1 - 8 * u) * (wr * wz) = (wr * wz) - 8 * (u * (wr * wz)) := by ring
    have e3 : (1 - 3 * u) * (wr * wz) = (wr * wz) - 3 * (u * (wr * wz)) := by ring
    linarith [Pb.1]
  have ar0 : (1 : ℝ) / 10 ^ 25 ≤ ar := by
    refine le_trans ?_ ar_lo
    have := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - 8 * u by linarith) A0 (by positivity) (by linarith)
    exact le_trans (by norm_num) this
  have arp : 0 < ar := lt_of_lt_of_le (by positivity) ar0
  have sar1 : Real.sqrt ar ≤ 10 ^ 13 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := mul_le_mul (show 1 + 5 * u ≤ 2 by linarith) A1 Ap.le (by norm_num : (0 : ℝ) ≤ 2)
    exact ar_up.trans (this.trans (by norm_num))
  have sar0 : (1 : ℝ) / 10 ^ 13 ≤ Real.sqrt ar := by
    rw [Real.le_sqrt (by norm_num) arp.le]
    exact le_trans (by norm_num) ar0
  have sarp : 0 < Real.sqrt ar := Real.sqrt_pos.2 arp
  have big2 : (10 : ℝ) ^ 13 ≤ omegaMax / 2 := by
    have h1' : (2 : ℝ) ^ (45 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
    have h2' : (10 : ℝ) ^ 13 * 2 ≤ 2 ^ (45 : ℤ) := by norm_num
    linarith
  have k := h P.1
    (Or.inr (by rw [abs_of_pos sarp]; exact normal_of_ge (le_trans (ten_inv (show 13 ≤ 300 by norm_num)) sar0)))
    (by rw [abs_of_pos sarp]; exact sar1.trans big2)
  rw [abs_of_pos sarp] at k
  have kb := abs_le.1 k.2
  have rlo : (1 - 2 * u) * Real.sqrt ar ≤ root.val := by
    rw [show (1 - 2 * u) * Real.sqrt ar = Real.sqrt ar - 2 * u * Real.sqrt ar by ring]; linarith [kb.1]
  have rhi : root.val ≤ (1 + 2 * u) * Real.sqrt ar := by
    rw [show (1 + 2 * u) * Real.sqrt ar = Real.sqrt ar + 2 * u * Real.sqrt ar by ring]; linarith [kb.2]
  have rp : 0 < root.val := lt_of_lt_of_le (mul_pos (by linarith) sarp) rlo
  have area_eq : box_area box = wr * wz := rfl
  refine ⟨k.1, rp, ?_, by rw [area_eq]; exact Ap, by rw [area_eq]; exact A1.trans (by norm_num)⟩
  rw [area_eq]
  have s_up : Real.sqrt ar ≤ (1 + u * (5 / 2)) * Real.sqrt (wr * wz) := by
    rw [Real.sqrt_le_left (mul_nonneg (by linarith) (Real.sqrt_nonneg _))]
    have e : ((1 + u * (5 / 2)) * Real.sqrt (wr * wz)) ^ 2 = (1 + u * (5 / 2)) ^ 2 * (wr * wz) := by
      rw [mul_pow, Real.sq_sqrt Ap.le]
    rw [e]
    refine ar_up.trans (mul_le_mul_of_nonneg_right ?_ Ap.le)
    rw [show (1 + u * (5 / 2)) ^ 2 = 1 + 5 * u + 25 / 4 * (u * u) by ring]
    linarith [mul_nonneg hu hu]
  refine rhi.trans ?_
  have h1' := mul_le_mul_of_nonneg_left s_up (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
  refine h1'.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  unfold u; norm_num

end models.cell_models
