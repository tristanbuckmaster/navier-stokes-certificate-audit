import Audit.models.CellModelsPrimDisc

/-!
# `models/cell_models.py`, `_primitive_bounds`: a table disc, and the angle of lines 421-425

`init_spec`: a disc that `Disc.__init__` makes from a table entry of moderate size. `angle_spec`: number 11 of
`PRIMITIVES`, half of the largest `|arg W|` over the disc of `W`. The geometric lemma is copied
here from a module that is not part of this repository.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

namespace prim

open holds.covers (Made Hands encloses_of_reserve)

/-- Geometric lemma: if `0 < c.re` and `‖q - c‖ ≤ r < c.re`, then
`|arg q - arg c| ≤ arcsin (r / ‖c‖)`. -/
lemma abs_arg_sub_le_arcsin {c q : ℂ} {r : ℝ}
    (hc : 0 < c.re) (hqr : ‖q - c‖ ≤ r) (hr : r < c.re) :
    |Complex.arg q - Complex.arg c| ≤ Real.arcsin (r / ‖c‖) := by
  have hc_ne : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hr_nn : 0 ≤ r := le_trans (norm_nonneg _) hqr
  have hrc_lt : r / ‖c‖ < 1 := (div_lt_one hc_pos).mpr (lt_of_lt_of_le hr (Complex.re_le_norm c))
  set w := q / c
  have hw_dist : ‖w - 1‖ ≤ r / ‖c‖ := by
    rw [show w - 1 = (q - c) / c by simp only [w]; field_simp [hc_ne], norm_div]
    exact div_le_div_of_nonneg_right hqr hc_pos.le
  have hw_re_pos : 0 < w.re := by
    have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
      simpa using Complex.abs_re_le_norm (w - 1)
    linarith only [(abs_le.mp h1).1, hw_dist, hrc_lt]
  have hw_ne : w ≠ 0 := by intro h; rw [h] at hw_re_pos; simp at hw_re_pos
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have harg_c_lt : |Complex.arg c| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hc)
  have harg_w_lt : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)
  have harg_sum : Complex.arg q = Complex.arg c + Complex.arg w := by
    have hmul : q = c * w := by simp only [w]; field_simp [hc_ne]
    rw [hmul]
    exact (Complex.arg_mul_eq_add_arg_iff hc_ne hw_ne).mpr
      ⟨by linarith only [(abs_lt.mp harg_c_lt).1, (abs_lt.mp harg_w_lt).1],
       by linarith only [(abs_lt.mp harg_c_lt).2, (abs_lt.mp harg_w_lt).2]⟩
  rw [harg_sum, add_sub_cancel_left]
  have hsin_eq : Real.sin |Complex.arg w| = |w.im| / ‖w‖ := by
    by_cases him : 0 ≤ w.im
    · rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr him), Complex.sin_arg, abs_of_nonneg him]
    · push Not at him
      have hneg : Complex.arg w < 0 := Complex.arg_neg_iff.mpr him
      rw [abs_of_neg hneg, Real.sin_neg, Complex.sin_arg, abs_of_neg him, neg_div]
  have hsin_le : Real.sin |Complex.arg w| ≤ r / ‖c‖ := by
    rw [hsin_eq]
    have hsq : (|w.im| / ‖w‖) ^ 2 ≤ ‖w - 1‖ ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hw_pos)]
      rw [sq_abs, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      have hid : ((w.re - 1) * (w.re - 1) + w.im * w.im) * (w.re * w.re + w.im * w.im) - w.im ^ 2 =
          (w.re * w.re + w.im * w.im - w.re) ^ 2 := by ring
      nlinarith only [hid, sq_nonneg (w.re * w.re + w.im * w.im - w.re)]
    exact le_trans (le_of_sq_le_sq hsq (norm_nonneg _)) hw_dist
  have hle_asin := Real.arcsin_le_arcsin hsin_le
  rwa [Real.arcsin_sin (by linarith only [abs_nonneg (Complex.arg w), Real.pi_pos])
    (le_of_lt harg_w_lt)] at hle_asin

/-- A result within a rounding of a number of size at most `X`. -/
lemma small_err {v x X : ℝ} (h : |v - x| ≤ u * |x| + etaMin) (hx : |x| ≤ X) : |v| ≤ (1 + 1 / 1000) * X + 1 / 1000 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have h1 := abs_sub_abs_le_abs_sub v x
  have h2 : u * |x| ≤ 1 / 1000 * X := mul_le_mul (le_trans hu1 (by norm_num)) hx (abs_nonneg _) (by norm_num)
  have h3 : etaMin ≤ 1 / 1000 := etaMin_small.trans ((ten_inv (show 3 ≤ 320 by norm_num)).trans (by norm_num))
  linarith

/-- **A table disc** (line 401): it is a disc that `param_map` takes (`Given`), and it holds with reserve every
point within the radius of the table. -/
lemma init_spec (M : ArithModel) {c : ComplexF} {r : Float64Val} (cf : ComplexF.IsFin c) (rf : r.IsFin)
    (r0 : 0 ≤ r.val) (r20 : r.val ≤ 20) (c20 : ‖ComplexF.val c‖ ≤ 20) {d : Disc}
    (mem : (d, false) ∈ holds.covers.Disc.__init__ M c r) :
    holds.covers.param_map.Given d ∧ d.1 = c ∧ ∀ x : ℂ, ‖x - ComplexF.val c‖ ≤ r.val → Hands d x := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have k := holds.covers.Disc.__init__.contract M (nonNegOrInf_of_fin rf r0) mem
  obtain ⟨dc, -, -, -, res, made⟩ := k
  have big : ∀ x : ℝ, |x| ≤ 1000 → |x| ≤ 2 ^ (1000 : ℤ) := fun x h =>
    h.trans (le_trans (show (1000 : ℝ) ≤ 2 ^ (10 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  have fin : d.2.IsFin ∧ d.2.val ≤ 100 := by
    obtain ⟨s, hs, e⟩ := Prog.mem_bind.1 mem
    have e' := Prod.ext_iff.1 (Prog.mem_pure.1 e)
    have ed : d.2 = M.add_rn (M.mul_rn (M.add_rn r (M.mul_rn (lit M (4 / 10 ^ 15)) s))
        (M.add_rn float64One (lit M (4 / 10 ^ 15)))) (lit M (1 / 10 ^ 140)) := by
      have := congrArg Prod.snd e'.1
      exact this
    obtain ⟨snn, sfin, sval⟩ := hs
    have c1000 : ‖ComplexF.val c‖ ≤ (2 : ℝ) ^ (1000 : ℤ) :=
      c20.trans (le_trans (show (20 : ℝ) ≤ 2 ^ (5 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num)))
    have sf : s.IsFin := sfin cf c1000
    have s0 : 0 ≤ s.val := snn.2 sf
    have s21 : s.val ≤ 21 := by
      obtain ⟨-, zero, rel, tiny⟩ := sval sf
      have small : (2 : ℝ) ^ (-300 : ℤ) ≤ 1 :=
        le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-300 : ℤ) ≤ 0)) (by norm_num)
      by_cases z : ComplexF.val c = 0
      · rw [zero z]; norm_num
      by_cases h : (2 : ℝ) ^ (-301 : ℤ) ≤ ‖ComplexF.val c‖
      · have h1 := (abs_le.1 (rel h)).2
        have h2 : 51 / 10 * u * ‖ComplexF.val c‖ ≤ 51 / 10 * (1 / 10 ^ 15) * 20 :=
          mul_le_mul (by linarith) c20 (norm_nonneg _) (by norm_num)
        linarith
      · have h1 := (tiny z (not_le.1 h)).2
        linarith
    have q := lit_dec M (x := 4 / 10 ^ 15) ((ten_pow_ge (show 15 ≤ 225 by norm_num)).trans (by norm_num))
      (by norm_num)
    have F := lit_dec M (x := 1 / 10 ^ 140) (ten_pow_ge (by norm_num)) (by norm_num)
    set qv := lit M (4 / 10 ^ 15) with hq
    set Fv := lit M (1 / 10 ^ 140) with hF
    have qa : |qv.val| ≤ 1 / 10 ^ 14 := by
      have q0 : 0 ≤ qv.val := le_trans (mul_nonneg one_sub_u_pos.le (by norm_num)) q.2.1
      rw [abs_of_nonneg q0]
      refine q.2.2.trans ?_
      have : (1 + u) * (4 / 10 ^ 15) ≤ (1 + 1 / 10 ^ 15) * (4 / 10 ^ 15) :=
        mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
      refine this.trans (by norm_num)
    have Fa : |Fv.val| ≤ 1 / 1000 := by
      have F0 : 0 ≤ Fv.val := le_trans (mul_nonneg one_sub_u_pos.le (by positivity)) F.2.1
      rw [abs_of_nonneg F0]
      refine F.2.2.trans ?_
      have h1 : (1 + u) * (1 / 10 ^ 140) ≤ 2 * (1 / 10 ^ 140) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      refine h1.trans ?_
      have h2 := ten_mul (c := 2) (a := 140) (b := 3) (d := 137) rfl (by norm_num)
      exact h2.trans (by norm_num)
    have sa : |s.val| ≤ 21 := by rw [abs_of_nonneg s0]; exact s21
    have ra : |r.val| ≤ 20 := by rw [abs_of_nonneg r0]; exact r20
    have qs : |qv.val * s.val| ≤ 1 / 1000 := by
      rw [abs_mul]
      exact (mul_le_mul qa sa (abs_nonneg _) (by positivity)).trans (by norm_num)
    have A := holds.fields.mul_ok M q.1 sf (big _ (qs.trans (by norm_num)))
    have Aa := small_err A.2 qs
    set Av := M.mul_rn qv s with hA
    have rA : |r.val + Av.val| ≤ 21 := (abs_add_le _ _).trans (by linarith)
    have B := holds.fields.add_ok M rf A.1 (big _ (rA.trans (by norm_num)))
    have Ba := small_err (B.2.trans (le_add_of_nonneg_right etaMin_pos.le)) rA
    set Bv := M.add_rn r Av with hB
    have oq : |float64One.val + qv.val| ≤ 2 := by
      rw [val_float64One]
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]
      have : (1 : ℝ) / 10 ^ 14 ≤ 1 := by norm_num
      linarith
    have C := holds.fields.add_ok M isFin_float64One q.1 (big _ (oq.trans (by norm_num)))
    have Ca := small_err (C.2.trans (le_add_of_nonneg_right etaMin_pos.le)) oq
    set Cv := M.add_rn float64One qv with hC
    have BC : |Bv.val * Cv.val| ≤ 50 := by
      rw [abs_mul]
      exact (mul_le_mul (Ba.trans (show (1 + 1 / 1000 : ℝ) * 21 + 1 / 1000 ≤ 22 by norm_num))
        (Ca.trans (show (1 + 1 / 1000 : ℝ) * 2 + 1 / 1000 ≤ 9 / 4 by norm_num)) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have D := holds.fields.mul_ok M B.1 C.1 (big _ (BC.trans (by norm_num)))
    have Da := small_err D.2 BC
    set Dv := M.mul_rn Bv Cv with hD
    have DF : |Dv.val + Fv.val| ≤ 52 := (abs_add_le _ _).trans (by linarith)
    have E := holds.fields.add_ok M D.1 F.1 (big _ (DF.trans (by norm_num)))
    have Ea := small_err (E.2.trans (le_add_of_nonneg_right etaMin_pos.le)) DF
    rw [ed]
    refine ⟨E.1, ?_⟩
    exact (le_abs_self _).trans (Ea.trans (by norm_num))
  refine ⟨⟨made, fin.1, fin.2, by rw [dc]; exact c20.trans (by norm_num)⟩, dc, fun x hx => ?_⟩
  have rv : MidRad.Reserve d x := by
    refine res (ComplexF.val c) x (fun _ => ?_) (fun _ => ?_)
    · rw [sub_self, norm_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu) (norm_nonneg _)) (zpow_nonneg zero_le_two _)
    · refine hx.trans (le_mul_of_one_le_right r0 ?_)
      linarith
  exact ⟨made, encloses_of_reserve rv, rv⟩

/-- **The angle of the disc of `W`** (lines 421-425). -/
lemma angle_spec (M : ArithModel) {w : Disc} {W : ℂ} (h : Hands w W)
    (big : w.2.IsFin → ‖ComplexF.val w.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) {m2 angle asn : Float64Val}
    (hm2 : m2 ∈ holds.covers.torch.cabs w.1)
    (hang : angle ∈ Lib.approx (ComplexF.IsFin w.1) (4000 * u) etaMin |Complex.arg (ComplexF.val w.1)|)
    (hasn : asn ∈ Lib.approx
      (clampHigh float64One (M.mul_rn (M.div_rn w.2 m2) (one_plus M (1 / 10 ^ 14)))).IsFin (4000 * u) etaMin
      (Real.arcsin (clampHigh float64One (M.mul_rn (M.div_rn w.2 m2) (one_plus M (1 / 10 ^ 14)))).val)) :
    NonNegOrInf (open Classical in if Float64Val.lt w.2 w.1.1 then
        M.mul_rn (M.mul_rn (lit M (1 / 2)) (M.add_rn angle asn)) (one_plus M (1 / 10 ^ 12)) else .posInf) ∧
      ((open Classical in if Float64Val.lt w.2 w.1.1 then
        M.mul_rn (M.mul_rn (lit M (1 / 2)) (M.add_rn angle asn)) (one_plus M (1 / 10 ^ 12)) else .posInf).IsFin →
        0 < W.re ∧ |W.arg| / 2 ≤ (open Classical in if Float64Val.lt w.2 w.1.1 then
          M.mul_rn (M.mul_rn (lit M (1 / 2)) (M.add_rn angle asn)) (one_plus M (1 / 10 ^ 12)) else .posInf).val) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  set half := M.mul_rn (M.mul_rn (lit M (1 / 2)) (M.add_rn angle asn)) (one_plus M (1 / 10 ^ 12)) with hhalf
  by_cases test : Float64Val.lt w.2 w.1.1
  swap
  · rw [if_neg test]
    exact ⟨⟨by simp, fun f => f.elim⟩, fun f => f.elim⟩
  rw [if_pos test]
  -- the radius and the centre are finite
  have enc := h.2.2
  have rnn : NonNegOrInf w.2 := enc.1
  have rf : w.2.IsFin := by
    cases e : w.2 with
    | finite v hv => trivial
    | posInf =>
      rw [e] at test
      cases e' : w.1.1 <;> rw [e'] at test <;> exact False.elim test
    | negInf => exact absurd e rnn.1
    | nan =>
      rw [e] at test
      cases e' : w.1.1 <;> rw [e'] at test <;> exact False.elim test
  obtain ⟨cf, dist⟩ := enc.2.2 rf
  replace cf : ComplexF.IsFin w.1 := cf
  set c := ComplexF.val w.1 with hc
  have cre : c.re = w.1.1.val := rfl
  have lt : w.2.val < c.re := by
    rw [cre]
    obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin rf
    obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin cf.1
    rw [ea, eb] at test ⊢
    exact test
  have r0 : 0 ≤ w.2.val := rnn.2 rf
  set r := w.2.val with hr
  have cre0 : 0 < c.re := lt_of_le_of_lt r0 lt
  have c0 : c ≠ 0 := by
    intro z
    rw [z] at cre0
    simp at cre0
  have nc0 : 0 < ‖c‖ := norm_pos_iff.2 c0
  set nc := ‖c‖ with hnc
  have low : (2 : ℝ) ^ (-301 : ℤ) ≤ nc := by
    obtain ⟨-, -, m⟩ := h.1 rf
    have m' := m.resolve_left c0
    refine le_trans ?_ m'
    have e : (2 : ℝ) ^ (-300 : ℤ) = 2 * 2 ^ (-301 : ℤ) := by
      rw [show (-300 : ℤ) = 1 + -301 by norm_num, zpow_add₀ (two_ne_zero), zpow_one]
    have h6 : (1 : ℝ) / 2 ≤ 1 - 6 * u := by linarith
    have := mul_le_mul_of_nonneg_left h6 (zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (-300))
    rw [e] at this ⊢
    linarith
  have dist' : ‖W - c‖ ≤ r - 10 * u * nc := dist
  have unc : 0 ≤ 10 * u * nc := mul_nonneg (mul_nonneg (by norm_num) hu) nc0.le
  have dr : ‖W - c‖ ≤ r := by linarith
  have res : 10 * u * nc ≤ r := by
    have := norm_nonneg (W - c)
    linarith
  have Wre : 0 < W.re := by
    have h1 : |(W - c).re| ≤ ‖W - c‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h1
    have := (abs_le.1 h1).1
    linarith
  set ρ := r / nc with hρ
  have rle : r < nc := lt.trans_le (Complex.re_le_norm c)
  have ρ1 : ρ < 1 := (div_lt_one nc0).2 rle
  have ρlo : 10 * u ≤ ρ := by rw [hρ, le_div_iff₀ nc0]; exact res
  have u0 : 0 < u := u_pos
  have ρ0 : 0 < ρ := lt_of_lt_of_le (by linarith) ρlo
  -- the modulus of the centre
  obtain ⟨-, mfin, mval⟩ := hm2
  have nc1000 : nc ≤ 2 ^ (1000 : ℤ) := big rf
  have mf : m2.IsFin := mfin cf nc1000
  have mrel : |m2.val - nc| ≤ 51 / 10 * u * nc := (mval mf).2.2.1 low
  set m := m2.val with hm
  have mrel' := abs_le.1 mrel
  have unc' : u * nc ≤ 1 / 10 ^ 15 * nc := mul_le_mul_of_nonneg_right hu1 nc0.le
  have m0 : 0 < m := by linarith
  -- the quotient
  have rm : ρ * (1 - 6 * u) ≤ r / m ∧ r / m ≤ 2 := by
    have e : r = ρ * nc := by rw [hρ]; field_simp
    constructor
    · rw [le_div_iff₀ m0, e]
      have h1 : m ≤ nc * (1 + 51 / 10 * u) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ρ0.le (show (0 : ℝ) ≤ 1 - 6 * u by linarith))
      refine h2.trans ?_
      have h3 : (1 - 6 * u) * (1 + 51 / 10 * u) ≤ 1 := by
        have := mul_nonneg hu hu
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg ρ0.le nc0.le)
      linarith
    · rw [div_le_iff₀ m0]
      have : r ≤ nc := rle.le
      linarith
  have rm0 : 0 ≤ r / m := div_nonneg r0 m0.le
  have big1000 : ∀ x : ℝ, |x| ≤ 100 → |x| ≤ 2 ^ (1000 : ℤ) := fun x hx =>
    hx.trans (le_trans (show (100 : ℝ) ≤ 2 ^ (7 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  have d := holds.fields.div_ok M rf mf (by rw [← hm]; exact m0.ne') (by
    rw [← hr, ← hm]
    exact big1000 _ (by rw [abs_of_nonneg rm0]; exact rm.2.trans (by norm_num)))
  rw [← hr, ← hm, abs_of_nonneg rm0] at d
  set dv := M.div_rn w.2 m2 with hdv
  have d' := abs_le.1 d.2
  have urm : u * (r / m) ≤ 1 / 10 ^ 15 * 2 := mul_le_mul hu1 rm.2 rm0 (by positivity)
  have eta0 := etaMin_pos
  have etau : etaMin ≤ u * ρ := by
    have h1 : etaMin ≤ u * (10 * u) := by
      have h2 : (1 : ℝ) / 10 ^ 320 ≤ u * (10 * u) :=
        (ten_inv (show 40 ≤ 320 by norm_num)).trans (by unfold u; norm_num)
      exact etaMin_small.trans h2
    exact h1.trans (mul_le_mul_of_nonneg_left ρlo hu)
  have dlow : ρ * (1 - 8 * u) ≤ dv.val := by
    have h1 : (1 - u) * (r / m) - etaMin ≤ dv.val := by linarith
    have h2 := mul_le_mul_of_nonneg_left rm.1 q0
    have h3 : 1 - 7 * u ≤ (1 - u) * (1 - 6 * u) := by
      have := mul_nonneg hu hu
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 ρ0.le
    linarith
  have d0 : 0 ≤ dv.val := le_trans (mul_nonneg ρ0.le (by linarith)) dlow
  have dup : dv.val ≤ 3 := by
    have h1 : etaMin ≤ 1 / 1000 := etaMin_small.trans ((ten_inv (show 3 ≤ 320 by norm_num)).trans (by norm_num))
    linarith [rm.2]
  -- the raise by `1 + 1e-14`
  have Fc := lit_dec M (x := 1 / 10 ^ 14) (ten_pow_ge (by norm_num)) (by norm_num)
  set wl := (lit M (1 / 10 ^ 14)).val with hwl
  have w89 : 89 * u ≤ wl := by
    refine le_trans ?_ Fc.2.1
    unfold u; norm_num
  have w1000 : wl ≤ 1 / 1000 := by
    refine Fc.2.2.trans ?_
    unfold u; norm_num
  have oneW : |float64One.val + (lit M (1 / 10 ^ 14)).val| ≤ 100 := by
    rw [val_float64One, ← hwl, abs_of_nonneg (by linarith)]
    linarith
  have Fa := holds.fields.add_ok M isFin_float64One Fc.1 (big1000 _ oneW)
  rw [val_float64One, ← hwl, abs_of_nonneg (show (0 : ℝ) ≤ 1 + wl by linarith)] at Fa
  set F := one_plus M (1 / 10 ^ 14) with hF
  have Fa' : F.IsFin ∧ |F.val - (1 + wl)| ≤ u * (1 + wl) := Fa
  have uw : u * (1 + wl) ≤ u * (1001 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
  have Flo : 1 + 87 * u ≤ F.val := by
    have := (abs_le.1 Fa'.2).1
    linarith
  have Fhi : F.val ≤ 2 := by
    have := (abs_le.1 Fa'.2).2
    linarith
  have F0 : 0 ≤ F.val := by linarith
  have dF : |dv.val * F.val| ≤ 6 := by
    rw [abs_of_nonneg (mul_nonneg d0 F0)]
    exact (mul_le_mul dup Fhi F0 (by norm_num)).trans (by norm_num)
  have X := holds.fields.mul_ok M d.1 Fa'.1 (big1000 _ (dF.trans (by norm_num)))
  rw [abs_of_nonneg (mul_nonneg d0 F0)] at X
  set x := M.mul_rn dv F with hx
  have xlow : ρ ≤ x.val := by
    have h1 : (1 - u) * (dv.val * F.val) - etaMin ≤ x.val := by
      have := (abs_le.1 X.2).1
      linarith
    have h2 : ρ * (1 - 8 * u) * (1 + 87 * u) ≤ dv.val * F.val :=
      mul_le_mul dlow Flo (by linarith) d0
    have h3 := mul_le_mul_of_nonneg_left h2 q0
    have h4 : 1 + 2 * u ≤ (1 - u) * ((1 - 8 * u) * (1 + 87 * u)) := by unfold u; norm_num
    have h5 := mul_le_mul_of_nonneg_left h4 ρ0.le
    have e : (1 - u) * (ρ * (1 - 8 * u) * (1 + 87 * u)) = ρ * ((1 - u) * ((1 - 8 * u) * (1 + 87 * u))) := by ring
    have uρ := mul_nonneg hu ρ0.le
    linarith
  set sp := clampHigh float64One x with hsp
  have spf : sp.IsFin ∧ ρ ≤ sp.val := by
    rw [hsp]
    unfold clampHigh
    split_ifs
    · exact ⟨isFin_float64One, by rw [val_float64One]; exact ρ1.le⟩
    · exact ⟨X.1, xlow⟩
  -- the two arc functions
  have om : (10 : ℝ) ≤ omegaMax / 2 := by
    have h1 : (20 : ℝ) ≤ omegaMax :=
      le_trans (show (20 : ℝ) ≤ 2 ^ (5 : ℤ) by norm_num) (two_zpow_le_omegaMax (by norm_num))
    linarith
  have pi4 : Real.pi ≤ 4 := Real.pi_le_four
  set A := |Complex.arg c| with hA
  have A0 : 0 ≤ A := abs_nonneg _
  have A4 : A ≤ 4 := (Complex.abs_arg_le_pi c).trans pi4
  set B := Real.arcsin sp.val with hB
  have Bρ : Real.arcsin ρ ≤ B := Real.monotone_arcsin spf.2
  have ρB : ρ ≤ B := by
    refine le_trans ?_ Bρ
    have h1 : Real.sin (Real.arcsin ρ) = ρ := Real.sin_arcsin (by linarith) ρ1.le
    have h2 := Real.sin_le (Real.arcsin_nonneg.2 ρ0.le)
    rwa [h1] at h2
  have B0 : 0 ≤ B := ρ0.le.trans ρB
  have B4 : B ≤ 4 := (Real.arcsin_le_pi_div_two _).trans (by linarith)
  have an := hang cf (by
    change |A| ≤ omegaMax / 2
    rw [abs_of_nonneg A0]; exact A4.trans (le_trans (by norm_num) om))
  have sn := hasn spf.1 (by
    change |B| ≤ omegaMax / 2
    rw [abs_of_nonneg B0]; exact B4.trans (le_trans (by norm_num) om))
  change asn.IsFin ∧ |asn.val - B| ≤ 4000 * u * |B| + etaMin at sn
  change angle.IsFin ∧ |angle.val - A| ≤ 4000 * u * |A| + etaMin at an
  rw [abs_of_nonneg A0] at an
  rw [abs_of_nonneg B0] at sn
  have an' := abs_le.1 an.2
  have sn' := abs_le.1 sn.2
  have AB0 : 0 ≤ A + B := add_nonneg A0 B0
  have uB : 10 * u * u ≤ u * B := by
    have := mul_le_mul_of_nonneg_left (ρlo.trans ρB) hu
    linarith
  have eta2 : 2 * etaMin ≤ u * B := by
    have h1 : 2 * etaMin ≤ 10 * u * u := by
      have h2 : (2 : ℝ) * (1 / 10 ^ 320) ≤ 10 * u * u := by
        have k1 := ten_inv (show 100 ≤ 320 by norm_num)
        have k2 : (2 : ℝ) * (1 / 10 ^ 100) ≤ 10 * u * u := by unfold u; norm_num
        linarith
      linarith [etaMin_small]
    exact h1.trans uB
  have uAB : u * (A + B) ≤ 1 / 10 ^ 15 * 8 := mul_le_mul hu1 (by linarith) AB0 (by positivity)
  set v := angle.val + asn.val with hv
  have vlow : (1 - 4001 * u) * (A + B) ≤ v := by
    have := mul_nonneg hu A0
    linarith
  have v0 : 0 ≤ v := le_trans (mul_nonneg (by unfold u; norm_num) AB0) vlow
  have vup : |v| ≤ 10 := by
    rw [abs_of_nonneg v0]
    have h1 : 4000 * u * A ≤ 1 / 1000 * 4 := mul_le_mul (by unfold u; norm_num) A4 A0 (by norm_num)
    have h2 : 4000 * u * B ≤ 1 / 1000 * 4 := mul_le_mul (by unfold u; norm_num) B4 B0 (by norm_num)
    have h3 : etaMin ≤ 1 / 1000 := etaMin_small.trans ((ten_inv (show 3 ≤ 320 by norm_num)).trans (by norm_num))
    linarith
  have S := holds.fields.add_ok M an.1 sn.1 (big1000 _ (vup.trans (by norm_num)))
  rw [← hv, abs_of_nonneg v0] at S
  set sv := M.add_rn angle asn with hsv
  have svlow : (1 - 4002 * u) * (A + B) ≤ sv.val := by
    have h1 : (1 - u) * v ≤ sv.val := by
      have := (abs_le.1 S.2).1
      linarith
    have h2 := mul_le_mul_of_nonneg_left vlow q0
    have h3 : 1 - 4002 * u ≤ (1 - u) * (1 - 4001 * u) := by
      have := mul_nonneg hu hu
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 AB0
    linarith
  have svup : sv.val ≤ 11 := by
    have h1 := (abs_le.1 S.2).2
    have h2 : u * v ≤ 1 / 10 ^ 15 * 10 := mul_le_mul hu1 (by rw [abs_of_nonneg v0] at vup; exact vup) v0 (by positivity)
    have h3 : v ≤ 10 := by rw [abs_of_nonneg v0] at vup; exact vup
    linarith
  have sv0 : 0 ≤ sv.val := le_trans (mul_nonneg (by unfold u; norm_num) AB0) svlow
  have Hc := lit_dec M (x := 1 / 2) ((ten_pow_ge (show 1 ≤ 225 by norm_num)).trans (by norm_num)) (by norm_num)
  set hl := lit M (1 / 2) with hhl
  have hllo : (1 - u) * (1 / 2) ≤ hl.val := Hc.2.1
  have hlhi : hl.val ≤ 1 := by
    refine Hc.2.2.trans ?_
    linarith
  have hl0 : 0 ≤ hl.val := le_trans (mul_nonneg q0 (by norm_num)) hllo
  have hs : |hl.val * sv.val| ≤ 11 := by
    rw [abs_of_nonneg (mul_nonneg hl0 sv0)]
    exact (mul_le_mul hlhi svup sv0 (by norm_num)).trans (by norm_num)
  have P := holds.fields.mul_ok M Hc.1 S.1 (big1000 _ (hs.trans (by norm_num)))
  rw [abs_of_nonneg (mul_nonneg hl0 sv0)] at P
  set pv := M.mul_rn hl sv with hpv
  have etaAB : etaMin ≤ u * (A + B) := by
    have h1 := mul_nonneg hu A0
    linarith
  have plow : (1 - 4010 * u) * ((A + B) / 2) ≤ pv.val := by
    have h1 : (1 - u) * (hl.val * sv.val) - etaMin ≤ pv.val := by
      have := (abs_le.1 P.2).1
      linarith
    have h2 : (1 - u) * (1 / 2) * ((1 - 4002 * u) * (A + B)) ≤ hl.val * sv.val :=
      mul_le_mul hllo svlow (mul_nonneg (by unfold u; norm_num) AB0) hl0
    have h3 := mul_le_mul_of_nonneg_left h2 q0
    have h4 : 1 - 4005 * u ≤ (1 - u) * ((1 - u) * (1 - 4002 * u)) := by unfold u; norm_num
    have h5 := mul_le_mul_of_nonneg_right h4 AB0
    have e : (1 - u) * ((1 - u) * (1 / 2) * ((1 - 4002 * u) * (A + B)))
        = (1 - u) * ((1 - u) * (1 - 4002 * u)) * (A + B) / 2 := by ring
    have uAB0 := mul_nonneg hu AB0
    linarith
  have p0 : 0 ≤ pv.val := le_trans (mul_nonneg (by unfold u; norm_num) (by linarith)) plow
  have pup : pv.val ≤ 12 := by
    have h1 := (abs_le.1 P.2).2
    have h2 : u * (hl.val * sv.val) ≤ 1 / 10 ^ 15 * 11 :=
      mul_le_mul hu1 (by rw [abs_of_nonneg (mul_nonneg hl0 sv0)] at hs; exact hs) (mul_nonneg hl0 sv0) (by positivity)
    have h3 : hl.val * sv.val ≤ 11 := by rw [abs_of_nonneg (mul_nonneg hl0 sv0)] at hs; exact hs
    have h4 : etaMin ≤ 1 / 1000 := etaMin_small.trans ((ten_inv (show 3 ≤ 320 by norm_num)).trans (by norm_num))
    linarith
  have G := one_plus_twelve M
  set G12 := one_plus M (1 / 10 ^ 12) with hG
  have G0 : 0 ≤ G12.val := by linarith [G.2.1]
  have pG : |pv.val * G12.val| ≤ 50 := by
    rw [abs_of_nonneg (mul_nonneg p0 G0)]
    refine (mul_le_mul pup (G.2.2.trans (show (1 : ℝ) + 2 / 10 ^ 12 ≤ 2 by norm_num)) G0 (by norm_num)).trans
      (by norm_num)
  have H := holds.fields.mul_ok M P.1 G.1 (big1000 _ (pG.trans (by norm_num)))
  rw [abs_of_nonneg (mul_nonneg p0 G0)] at H
  have hlow : (A + B) / 2 ≤ half.val := by
    have h1 : (1 - u) * (pv.val * G12.val) - etaMin ≤ half.val := by
      have := (abs_le.1 H.2).1
      rw [hhalf]
      linarith
    have h2 : (1 - 4010 * u) * ((A + B) / 2) * (1 + 9000 * u) ≤ pv.val * G12.val :=
      mul_le_mul plow G.2.1 (by unfold u; norm_num) p0
    have h3 := mul_le_mul_of_nonneg_left h2 q0
    have h4 : 1 + 4 * u ≤ (1 - u) * ((1 - 4010 * u) * (1 + 9000 * u)) := by unfold u; norm_num
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (A + B) / 2 by linarith)
    have e : (1 - u) * ((1 - 4010 * u) * ((A + B) / 2) * (1 + 9000 * u))
        = (1 - u) * ((1 - 4010 * u) * (1 + 9000 * u)) * ((A + B) / 2) := by ring
    have uAB0 := mul_nonneg hu AB0
    linarith
  have half0 : 0 ≤ half.val := le_trans (by linarith) hlow
  have geo := abs_arg_sub_le_arcsin cre0 dr lt
  rw [← hnc, ← hρ] at geo
  have arg : |W.arg| ≤ A + B := by
    have h1 := abs_sub_abs_le_abs_sub W.arg c.arg
    linarith
  exact ⟨nonNegOrInf_of_fin H.1 half0, fun _ => ⟨Wre, by linarith⟩⟩

end prim

end models.cell_models
