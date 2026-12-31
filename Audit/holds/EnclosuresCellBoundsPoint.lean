import Audit.holds.EnclosuresCellBoundsNear

/-!
# `holds/enclosures.py`, `HoldErrors._bounds`: one pair of discs (lines 462-478)

`point_spec`: with no event of the monitor, none of the twelve numbers of `disc_values` is below 0; if all of them are
finite, then at every point of the two discs the conclusion `BoundsAt` holds.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures.boundsproof

open holds.covers (Made Hands)
open holds.covers.param_map (vC rhoC zC RC Analytic Given)
open models.cell_models
open models.cell_models.prim

/-! ## The exact quantities -/

/-- The eleven functions of `BoundsAt`: the four variables of the ellipses, then `t`, `s`, `x`, `Q`, `1/R`, `chi`,
`1/w`. -/
noncomputable def exact (A : BoundsArgs) (x y : ℂ) : Fin 11 → ℂ :=
  let R := RC A.row A.u0 A.u1 x y
  let p := rhoC A.row A.u0 A.u1 x y
  let z := zC A.row A.u0 A.u1 x y
  let L := (A.G.L0.val : ℂ)
  let w := 1 + R ^ 2 / (A.G.r_c.val : ℂ) ^ 2
  let ti := (A.G.t_knots A.i.castSucc).val
  let h := ((A.G.t_knots A.i.succ).val - ti) / 2
  let xj := (A.G.x_knots A.j.castSucc).val
  let hx := ((A.G.x_knots A.j.succ).val - xj) / 2
  ![(R / (R + L) - ti) / h - 1, (z / R - xj) / hx - 1,
    (p - (A.box 0).val) * (2 / ((A.box 1).val - (A.box 0).val)) - 1,
    (z - (A.box 2).val) * (2 / ((A.box 3).val - (A.box 2).val)) - 1,
    R / (R + L), L / (R + L), z / R, p / R, 1 / R, 1 - 1 / w, 1 / w]

/-- The `w` of the page. -/
noncomputable def exactW (A : BoundsArgs) (x y : ℂ) : ℂ :=
  1 + RC A.row A.u0 A.u1 x y ^ 2 / (A.G.r_c.val : ℂ) ^ 2

/-- What makes the functions regular at one point, in the form of `models/cell_models.py`. -/
def Cond (A : BoundsArgs) (x y : ℂ) : Prop :=
  PCond A.G.r_c.val A.G.L0 A.row A.u0 A.u1 False x y

lemma prim_W_eq (A : BoundsArgs) (x y : ℂ) : prim_W A.G.r_c.val A.row A.u0 A.u1 x y = exactW A x y := by
  unfold prim_W exactW
  rw [div_eq_mul_inv]
  ring

lemma boundsAt_iff (A : BoundsArgs) (no_polar : A.row.kind ≠ 2) (b : Fin 12 → ℝ) (x y : ℂ) :
    BoundsAt A b x y ↔ Cond A x y ∧ (∀ i : Fin 11, i.val < 4 → EllipseAtMost (exact A x y i) (b i.castSucc)) ∧
      (∀ i : Fin 11, 4 ≤ i.val → ‖exact A x y i‖ ≤ b i.castSucc) ∧ |(exactW A x y).arg| / 2 ≤ b 11 := by
  unfold Cond PCond
  rw [prim_W_eq]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
    refine ⟨⟨a1, a2, fun _ => a3, a5, fun _ => a4, a6⟩, fun i hi => ?_, fun i hi => ?_, b11⟩
    · fin_cases i
      exacts [b0, b1, b2, b3, absurd hi (by decide), absurd hi (by decide), absurd hi (by decide),
        absurd hi (by decide), absurd hi (by decide), absurd hi (by decide), absurd hi (by decide)]
    · fin_cases i
      exacts [absurd hi (by decide), absurd hi (by decide), absurd hi (by decide), absurd hi (by decide),
        b4, b5, b6, b7, b8, b9, b10]
  · rintro ⟨⟨a1, a2, a3, a5, a4, a6⟩, h1, h2, h3⟩
    exact ⟨a1, a2, a3 no_polar, a4 not_false, a5, a6, h1 0 (by decide), h1 1 (by decide), h1 2 (by decide),
      h1 3 (by decide), h2 4 (by decide), h2 5 (by decide), h2 6 (by decide), h2 7 (by decide), h2 8 (by decide),
      h2 9 (by decide), h2 10 (by decide), h3⟩

/-- A number of `Disc.ellipse`, as `EllipseAtMost` wants it. -/
lemma atMost_of_halfAxes {z : ℂ} {q : ℝ} (h : halfAxes z ≤ q) : EllipseAtMost z q :=
  ellipsemax.half_sum_bound (ellipsemax.foc z) q (ellipsemax.two_le_foc z) h

/-! ## One pair of discs -/

/-- **One pair of discs** (lines 462-478), no event. -/
theorem point_spec (M : ArithModel) (A : BoundsArgs) (F : BoundsFacts A) (s1 s2 : Disc) (G1 : Given s1)
    (G2 : Given s2) {v : Fin 12 → Float64Val} (mem : (v, false) ∈ disc_values M A s1 s2) (x y : ℂ)
    (ex : MidRad.Encloses s1 x) (ey : MidRad.Encloses s2 y) :
    (∀ k, NonNegOrInf (v k)) ∧ ((∀ k, (v k).IsFin) → BoundsAt A (fun k => (v k).val) x y) := by
  simp only [disc_values, Prog.mem_bind, Prog.mem_pure] at mem
  obtain ⟨pm, hp, a, ha, inv, hq, s, hs, t, ht, ri, hri, xx, hx, Q, hQ, rr, hrr, rc2, hrc, w0, hw0, w, hw,
    wi, hwi, qt, hqt, a1, ha1, a2, ha2, xiA, hxa, qs, hqs, b1, hb1, b2, hb2, xiB, hxb, qx, hqx, e1, he1,
    e2, he2, eta, heta, size, hsize, asn, hasn, ang, hang, c1, hc1, c2, hc2, c3, hc3, d1, hd1, d2, hd2, d3, hd3,
    m1, hm1, m2, hm2, n0, hn0, n1, hn1, n2, hn2, n3, hn3, n4, hn4, n5, hn5, n6, hn6, n7, hn7, n8, hn8, n9, hn9,
    n10, hn10, out⟩ := mem
  have out' := Prod.ext_iff.1 out
  have ov : v = _ := out'.1
  have flags := out'.2
  replace flags := flags.symm
  simp only [Bool.or_eq_false_iff, and_assoc] at flags
  obtain ⟨fpm, fa, finv, fs, ft, fri, fx, fQ, frr, fw0, fw, fwi, fa1, fa2, fxa, fb1, fb2, fxb, fe1, fe2, feta,
    -, fc1, fc2, fc3, fd1, fd2, fd3, fm1, fm2⟩ := flags
  have q' : ∀ {α : Type} {P : Prog (α × Bool)} {z : α × Bool}, z ∈ P → z.2 = false → (z.1, false) ∈ P := by
    intro α P z hz hf
    have e : (z.1, false) = z := Prod.ext rfl hf.symm
    rw [e]; exact hz
  replace hp := q' hp fpm
  replace ha := q' ha fa
  replace hq := q' hq finv
  replace hs := q' hs fs
  replace ht := q' ht ft
  replace hri := q' hri fri
  replace hx := q' hx fx
  replace hQ := q' hQ fQ
  replace hrr := q' hrr frr
  replace hw0 := q' hw0 fw0
  replace hw := q' hw fw
  replace hwi := q' hwi fwi
  replace ha1 := q' ha1 fa1
  replace ha2 := q' ha2 fa2
  replace hxa := q' hxa fxa
  replace hb1 := q' hb1 fb1
  replace hb2 := q' hb2 fb2
  replace hxb := q' hxb fxb
  replace he1 := q' he1 fe1
  replace he2 := q' he2 fe2
  replace heta := q' heta feta
  replace hc1 := q' hc1 fc1
  replace hc2 := q' hc2 fc2
  replace hc3 := q' hc3 fc3
  replace hd1 := q' hd1 fd1
  replace hd2 := q' hd2 fd2
  replace hd3 := q' hd3 fd3
  replace hm1 := q' hm1 fm1
  replace hm2 := q' hm2 fm2
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have pm' := holds.covers.param_map.disc_contract M A.row A.u0 A.u1 s1 s2 F.sizes G1 G2 pm.1 hp x y ex ey
  obtain ⟨Hrho, Hz, HR, -, -, -, -, Hana, Hbig⟩ := pm'
  set R := RC A.row A.u0 A.u1 x y with hR
  set ρ := rhoC A.row A.u0 A.u1 x y with hρ
  set z := zC A.row A.u0 A.u1 x y with hz
  set L : ℂ := (A.G.L0.val : ℂ) with hL
  have L0f : A.G.L0.IsFin := F.L0.1
  have oneF : float64One.IsFin := isFin_float64One
  have oneV : float64One.val = 1 := val_float64One
  have p450 : (2 : ℝ) ^ (450 : ℤ) ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  -- `R + L0`, its inverse, `s`, `t`, `1 / R`, `x`, `Q`
  have Ha := add_num M HR L0f rfl ha
  have big_a : a.1.2.IsFin → ‖ComplexF.val a.1.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    intro f
    have c := (holds.covers.Disc.__add__.contract M HR.2.1).2 A.G.L0 a.1 A.G.L0.val
      (fun _ => by
        rw [sub_self, abs_zero]
        exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu) (abs_nonneg _)) (zpow_nonneg zero_le_two _))
      (fun _ h => absurd rfl h) ha
    obtain ⟨rf, -, b⟩ := c.2 f
    refine (b _ (Hbig rf)).trans ?_
    have L1 : |A.G.L0.val| ≤ (2 : ℝ) ^ (450 : ℤ) := by
      rw [abs_of_nonneg (le_trans (zpow_nonneg zero_le_two _) F.L0.2.1)]
      exact F.L0.2.2.trans (le_trans (show (10 : ℝ) ^ 8 ≤ 2 ^ (27 : ℤ) by norm_num)
        (zpow_le_zpow_right₀ one_le_two (by norm_num)))
    have e : (2 : ℝ) ^ (452 : ℤ) = 2 ^ (450 : ℤ) * 4 := by
      rw [show (452 : ℤ) = 450 + 2 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have p0 := zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) 450
    have h1 : (1 + 20 * u) * ((2 : ℝ) ^ (450 : ℤ) + |A.G.L0.val|) ≤ 2 * ((2 : ℝ) ^ (450 : ℤ) * 2) :=
      mul_le_mul (by linarith) (by linarith) (add_nonneg p0 (abs_nonneg _)) zero_le_two
    refine h1.trans (le_trans (le_of_eq ?_) (zpow_le_zpow_right₀ one_le_two (show (452 : ℤ) ≤ 1000 by norm_num)))
    rw [e]; ring
  have Hq := inv_disc M Ha.1 big_a hq
  have Hs := mul_num M Hq.1 (near_self L0f) hs
  have Ht := mul_discs M HR Hq.1 ht
  have big_r : pm.1.r.2.IsFin → ‖ComplexF.val pm.1.r.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ) := fun f => (Hbig f).trans p450
  have Hri := inv_disc M HR big_r hri
  have Hx := mul_discs M Hz Hri.1 hx
  have HQ := mul_discs M Hrho Hri.1 hQ
  have Hrr := mul_discs M HR HR hrr
  -- `1 / r_c^2`, `w`, `1 / w`
  have rc := near_inv_square M F.r_c.1 F.r_c.2.1 F.r_c.2.2 hrc
  have Hw0 := mul_num M Hrr.1 rc.1 hw0
  have Hw := add_num M Hw0.1 oneF oneV hw
  have big_w : w.1.2.IsFin → ‖ComplexF.val w.1.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    intro f
    have cw := (holds.covers.Disc.__add__.contract M Hw0.1.2.1).2 float64One w.1 float64One.val
      (fun _ => by
        rw [sub_self, abs_zero]
        exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu) (abs_nonneg _)) (zpow_nonneg zero_le_two _))
      (fun _ h => absurd rfl h) hw
    obtain ⟨w0f, -, bw⟩ := cw.2 f
    have c0 := (holds.covers.Disc.__mul__.contract M Hrr.1.1 Hrr.1.2.1).2 _ w0.1 _ (fun _ => Or.inl rc.1.2) hw0
    obtain ⟨rrf, -, b0⟩ := c0.2 w0f
    have cr := (holds.covers.Disc.__mul__.contract M HR.1 HR.2.1).1 _ rr.1 _ HR.1 HR.2.1 hrr
    obtain ⟨rf, -, br⟩ := cr.2 rrf
    have small : ‖ComplexF.val pm.1.r.1‖ ≤ (2 : ℝ) ^ (202 : ℤ) := inv_small M HR.1 rf (big_r rf) hri
    have two : (1 + 20 * u) ≤ 2 := by linarith
    have rr1 : ‖ComplexF.val rr.1.1‖ ≤ (2 : ℝ) ^ (405 : ℤ) := by
      refine (br _ _ small small).trans ?_
      have h1 := mul_le_mul_of_nonneg_right two
        (mul_nonneg (zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) 202) (zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) 202))
      refine h1.trans (le_of_eq ?_)
      rw [show (405 : ℤ) = 1 + (202 + 202) by norm_num, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_one]
    have w01 : ‖ComplexF.val w0.1.1‖ ≤ (2 : ℝ) ^ (607 : ℤ) := by
      refine (b0 _ rr1).trans ?_
      have h1 := mul_le_mul two (mul_le_mul_of_nonneg_left rc.2 (zpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) 405))
        (mul_nonneg (zpow_nonneg zero_le_two _) (abs_nonneg _)) zero_le_two
      refine h1.trans (le_of_eq ?_)
      rw [show (607 : ℤ) = 1 + (405 + 201) by norm_num, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_one]
    refine (bw _ w01).trans ?_
    have one : |float64One.val| ≤ (2 : ℝ) ^ (607 : ℤ) := by
      rw [oneV, abs_one]
      exact one_le_zpow₀ one_le_two (by norm_num)
    have h1 : (1 + 20 * u) * ((2 : ℝ) ^ (607 : ℤ) + |float64One.val|) ≤ 2 * ((2 : ℝ) ^ (607 : ℤ) * 2) :=
      mul_le_mul two (by linarith) (add_nonneg (zpow_nonneg zero_le_two _) (abs_nonneg _)) zero_le_two
    refine h1.trans (le_trans (le_of_eq ?_) (zpow_le_zpow_right₀ one_le_two (show (609 : ℤ) ≤ 1000 by norm_num)))
    rw [show (609 : ℤ) = 1 + (607 + 1) by norm_num, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_one]
  have Hwi := inv_disc M Hw.1 big_w hwi
  -- the half widths
  set t0 := (A.G.t_knots A.i.castSucc).val with ht0
  set t1 := (A.G.t_knots A.i.succ).val with ht1
  set x0 := (A.G.x_knots A.j.castSucc).val with hx0
  set x1 := (A.G.x_knots A.j.succ).val with hx1'
  set H := (t1 - t0) / 2 with hH
  set HX := (x1 - x0) / 2 with hHX
  have e101 : (2 : ℝ) ^ (-101 : ℤ) = 2 ^ (-100 : ℤ) / 2 := by
    rw [show (-100 : ℤ) = -101 + 1 by norm_num, zpow_add₀ two_ne_zero, zpow_one]; ring
  have Hlo : (2 : ℝ) ^ (-101 : ℤ) ≤ H := by
    have wd := F.wide.1
    rw [← ht0, ← ht1] at wd
    rw [e101, hH]; exact div_le_div_of_nonneg_right wd zero_le_two
  have Hhi : H ≤ 1 := by
    have h1 := F.t.2.2.1
    have h2 := F.t.2.2.2.2
    rw [hH]; linarith
  have Xlo : (2 : ℝ) ^ (-101 : ℤ) ≤ HX := by
    have wd := F.wide.2
    rw [← hx0, ← hx1'] at wd
    rw [e101, hHX]; exact div_le_div_of_nonneg_right wd zero_le_two
  have Xhi : HX ≤ 1 := by
    have h1 := F.x.2.2.1
    have h2 := F.x.2.2.2.2
    rw [hHX]; linarith
  have negF : (float64One.neg).IsFin := isFin_neg_iff.2 oneF
  have negV : (float64One.neg).val = -1 := by rw [val_neg, val_float64One]
  have nqt := near_half M oneF (by rw [oneV, abs_one]) F.half_t.1 Hlo Hhi F.half_t.2 hqt
  have nqs := near_half M negF (by rw [negV, abs_neg, abs_one]) F.half_t.1 Hlo Hhi F.half_t.2 hqs
  have nqx := near_half M oneF (by rw [oneV, abs_one]) F.half_x.1 Xlo Xhi F.half_x.2 hqx
  rw [oneV, one_div] at nqt nqx
  rw [negV, neg_div, one_div] at nqs
  -- `xi`, `eta`
  have Ha1 := sub_num M Ht.1 F.t.1 rfl ha1
  have Ha2 := mul_num M Ha1.1 nqt ha2
  have Hxa := sub_num M Ha2.1 oneF oneV hxa
  have He1 := sub_num M Hx.1 F.x.1 rfl he1
  have He2 := mul_num M He1.1 nqx he2
  have Heta := sub_num M He2.1 oneF oneV heta
  set Xi : ℂ := (R * (R + L)⁻¹ - (t0 : ℂ)) * ((H⁻¹ : ℝ) : ℂ) - ((1 : ℝ) : ℂ) with hXi
  have half_le : (lit M (1 / 2 : ℝ)).IsFin ∧ (lit M (1 / 2 : ℝ)).val = 1 / 2 := by
    have h := holds.covers.flit M (x := (1 / 2 : ℝ))
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact holds.covers.le_big (by norm_num))
    exact ⟨h.1, h.2.trans (rn_of_isFloat64 M isFloat64_half)⟩
  have Hxi : Hands (@ite _ (Float64Val.le (A.G.t_knots A.i.succ) (lit M (1 / 2))) (Classical.propDecidable _)
      xiA.1 xiB.1) Xi ∧ ((@ite _ (Float64Val.le (A.G.t_knots A.i.succ) (lit M (1 / 2))) (Classical.propDecidable _)
      xiA.1 xiB.1).2.IsFin → t.1.2.IsFin ∨ s.1.2.IsFin) := by
    have cmp : Float64Val.le (A.G.t_knots A.i.succ) (lit M (1 / 2)) ↔ t1 ≤ 1 / 2 := by
      obtain ⟨p, hp', ep⟩ := exists_finite_of_isFin F.t.2.1
      obtain ⟨r, hr', er⟩ := exists_finite_of_isFin half_le.1
      have h2 := half_le.2
      generalize lit M (1 / 2 : ℝ) = l at er h2 ⊢
      rw [ht1, ← h2, ep, er]
      exact Iff.rfl
    split_ifs with h
    · exact ⟨Hxa.1, fun f => Or.inl (Ha1.2 (Ha2.2 (Hxa.2 f)))⟩
    · have big : 1 / 2 < t1 := not_le.1 fun g => h (cmp.2 g)
      have S := F.s big
      have Hb1 := sub_num M Hs.1 S.1 S.2 hb1
      have Hb2 := mul_num M Hb1.1 nqs hb2
      have Hxb := add_num M Hb2.1 oneF oneV hxb
      have e : R + L ≠ 0 →
          ((R + L)⁻¹ * ((A.G.L0.val : ℝ) : ℂ) - ((1 - t1 : ℝ) : ℂ)) * ((-H⁻¹ : ℝ) : ℂ) + ((1 : ℝ) : ℂ) = Xi := by
        intro ne
        have Lne : (R + L)⁻¹ * L = 1 - R * (R + L)⁻¹ := by
          field_simp
          ring
        rw [hXi, ← hL, Lne]
        have Hne : (H : ℂ) ≠ 0 := by
          have : 0 < H := lt_of_lt_of_le (zpow_pos two_pos _) Hlo
          exact_mod_cast this.ne'
        have et : (t1 : ℂ) = t0 + 2 * H := by rw [hH]; push_cast; ring
        push_cast
        rw [et]
        field_simp
        ring
      have back : xiB.1.2.IsFin → s.1.2.IsFin := fun f => Hb1.2 (Hb2.2 (Hxb.2 f))
      have ne : xiB.1.2.IsFin → R + L ≠ 0 := fun f => (Hq.2 (Hs.2 (back f))).2
      refine ⟨?_, fun f => Or.inr (back f)⟩
      by_cases f : xiB.1.2.IsFin
      · rw [← e (ne f)]; exact Hxb.1
      · exact ⟨Hxb.1.1, ⟨Hxb.1.2.1.1, fun k => Kind.noConfusion k, fun g => absurd g f⟩,
          ⟨Hxb.1.2.2.1, fun k => Kind.noConfusion k, fun g => absurd g f⟩⟩
  -- the box
  have kr := near_two_over M (F.box.1 0).1 (F.box.1 1).1 (F.box.1 0).2 (F.box.1 1).2 F.box.2.1
  have kz := near_two_over M (F.box.1 2).1 (F.box.1 3).1 (F.box.1 2).2 (F.box.1 3).2 F.box.2.2
  have Hc1 := sub_num M Hrho (F.box.1 0).1 rfl hc1
  have Hc2 := mul_num M Hc1.1 kr hc2
  have Hc3 := sub_num M Hc2.1 oneF oneV hc3
  have Hd1 := sub_num M Hz (F.box.1 2).1 rfl hd1
  have Hd2 := mul_num M Hd1.1 kz hd2
  have Hd3 := sub_num M Hd2.1 oneF oneV hd3
  -- `chi`
  have Hm1 := mul_num M Hwi.1 (o := float64One.neg) (y := -1) (by
    refine ⟨negF, ?_⟩
    rw [negV, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hu) (abs_nonneg _)) hm1
  have Hm2 := add_num M Hm1.1 oneF oneV hm2
  -- the numbers
  have c0 := ellipse_disc M Hxi.1 hn0
  have c1' := ellipse_disc M Heta.1 hn1
  have c2' := ellipse_disc M Hc3.1 hn2
  have c3' := ellipse_disc M Hd3.1 hn3
  have c4 := upper_disc M Ht.1 hn4
  have c5 := upper_disc M Hs.1 hn5
  have c6 := upper_disc M Hx.1 hn6
  have c7 := upper_disc M HQ.1 hn7
  have c8 := upper_disc M Hri.1 hn8
  have c9 := upper_disc M Hm2.1 hn9
  have c10 := upper_disc M Hwi.1 hn10
  have ang' := angle_spec M Hw.1 big_w hsize hang hasn
  have val : ∀ k, v k = ![n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
      open Classical in if Float64Val.lt w.1.2 w.1.1.1 then
        M.mul_rn (M.mul_rn (lit M (1 / 2)) (M.add_rn ang.abs asn)) (M.add_rn float64One (lit M (1 / 10 ^ 12)))
        else .posInf] k := fun k => by rw [ov]
  refine ⟨fun k => ?_, fun fin => ?_⟩
  · rw [val k]
    fin_cases k
    exacts [c0.1, c1'.1, c2'.1, c3'.1, c4.1, c5.1, c6.1, c7.1, c8.1, c9.1, c10.1, ang'.1]
  have f : ∀ k : Fin 12, (![n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
      open Classical in if Float64Val.lt w.1.2 w.1.1.1 then
        M.mul_rn (M.mul_rn (lit M (1 / 2)) (M.add_rn ang.abs asn)) (M.add_rn float64One (lit M (1 / 10 ^ 12)))
        else .posInf] k).IsFin := fun k => by rw [← val k]; exact fin k
  have b0 := (c0.2 (f 0)).2.1
  have b1' := (c1'.2 (f 1)).2.1
  have b2' := (c2'.2 (f 2)).2.1
  have b3' := (c3'.2 (f 3)).2.1
  have b4 := c4.2 (f 4)
  have b5 := (c5.2 (f 5)).2.1
  have b6 := (c6.2 (f 6)).2.1
  have b7 := (c7.2 (f 7)).2.1
  have b8 := c8.2 (f 8)
  have b9 := (c9.2 (f 9)).2.1
  have b10 := (c10.2 (f 10)).2.1
  have b11 := ang'.2 (f 11)
  -- finite radii, back along the chain
  have tf := Ht.2 b4.1
  have af := Hq.2 tf.2
  have rif := Hri.2 b8.1
  have Rf := rif.1
  have ana := Hana Rf
  have eW : R * R * (((A.G.r_c.val ^ 2)⁻¹ : ℝ) : ℂ) + ((1 : ℝ) : ℂ) = exactW A x y := by
    unfold exactW
    rw [← hR]
    push_cast
    ring
  rw [eW] at b11 b9 b10
  rw [boundsAt_iff A F.no_polar]
  refine ⟨⟨ana.1, ana.2.1, ana.2.2, af.2, fun _ => rif.2, by rw [prim_W_eq]; exact b11.1⟩,
    fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [val]
    refine atMost_of_halfAxes ?_
    fin_cases i
    · have e : exact A x y 0 = Xi := by
        change (R / (R + L) - (t0 : ℂ)) / (((t1 - t0) / 2 : ℝ) : ℂ) - 1 = _
        rw [hXi, ← hH, Complex.ofReal_inv, Complex.ofReal_one, div_eq_mul_inv, div_eq_mul_inv]
      change halfAxes (exact A x y 0) ≤ _
      rw [e]; exact b0
    · have e : exact A x y 1 = (z * R⁻¹ - (x0 : ℂ)) * ((HX⁻¹ : ℝ) : ℂ) - ((1 : ℝ) : ℂ) := by
        change (z / R - (x0 : ℂ)) / (((x1 - x0) / 2 : ℝ) : ℂ) - 1 = _
        rw [← hHX, Complex.ofReal_inv, Complex.ofReal_one, div_eq_mul_inv, div_eq_mul_inv]
      change halfAxes (exact A x y 1) ≤ _
      rw [e]; exact b1'
    · have e : exact A x y 2 = (ρ - ((A.box 0).val : ℂ))
          * (((2 / ((A.box 1).val - (A.box 0).val)) : ℝ) : ℂ) - ((1 : ℝ) : ℂ) := by
        change (ρ - ((A.box 0).val : ℂ)) * (2 / (((A.box 1).val : ℂ) - ((A.box 0).val : ℂ))) - 1 = _
        push_cast; ring
      change halfAxes (exact A x y 2) ≤ _
      rw [e]; exact b2'
    · have e : exact A x y 3 = (z - ((A.box 2).val : ℂ))
          * (((2 / ((A.box 3).val - (A.box 2).val)) : ℝ) : ℂ) - ((1 : ℝ) : ℂ) := by
        change (z - ((A.box 2).val : ℂ)) * (2 / (((A.box 3).val : ℂ) - ((A.box 2).val : ℂ))) - 1 = _
        push_cast; ring
      change halfAxes (exact A x y 3) ≤ _
      rw [e]; exact b3'
    all_goals exact absurd hi (by decide)
  · rw [val]
    fin_cases i
    iterate 4 exact absurd hi (by decide)
    · change ‖R / (R + L)‖ ≤ _
      rw [div_eq_mul_inv]; exact b4.2.1
    · change ‖L / (R + L)‖ ≤ _
      rw [div_eq_mul_inv, mul_comm]; exact b5
    · change ‖z / R‖ ≤ _
      rw [div_eq_mul_inv]; exact b6
    · change ‖ρ / R‖ ≤ _
      rw [div_eq_mul_inv]; exact b7
    · change ‖1 / R‖ ≤ _
      rw [one_div]; exact b8.2.1
    · change ‖1 - 1 / exactW A x y‖ ≤ _
      have e : 1 - 1 / exactW A x y = (exactW A x y)⁻¹ * ((-1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) := by
        push_cast; rw [one_div]; ring
      rw [e]; exact b9
    · change ‖1 / exactW A x y‖ ≤ _
      rw [one_div]; exact b10
  · rw [val]
    exact b11.2

end holds.enclosures.boundsproof
