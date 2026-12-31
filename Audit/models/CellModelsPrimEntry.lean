import Audit.models.CellModelsPrimDisc
import Audit.models.CellModelsPrimAngle

/-!
# `models/cell_models.py`, `_primitive_bounds`: one pair of table discs (lines 401-437)

`entry_spec`: with no event of the monitor, each of the 11 numbers is never below 0; a finite one has its size;
and if all of them are finite (number 8 not asked for a piece at the origin), then at every point of the two
table discs the functions are regular (`PCond`) and within the numbers.
-/

open NSOrbit NSOrbit.KitFloat Common
open holds.covers (pieces.Row)

namespace models.cell_models

namespace prim

open holds.covers (Made Hands encloses_of_reserve)

/-- What makes the 11 functions regular at one point. `starts` is line 385. -/
def PCond (rc : ℝ) (L0 : Float64Val) (row : pieces.Row) (u0 u1 : Float64Val) (starts : Prop) (x y : ℂ) : Prop :=
  holds.covers.param_map.Analytic row.lo.1 row.lo.2.val (holds.covers.param_map.vC row x) ∧
  holds.covers.param_map.Analytic row.hi.1 row.hi.2.val (holds.covers.param_map.vC row x) ∧
  (row.kind ≠ 2 → 0 < (holds.covers.param_map.rhoC row u0 u1 x y ^ 2
    + holds.covers.param_map.zC row u0 u1 x y ^ 2).re) ∧
  holds.covers.param_map.RC row u0 u1 x y + (L0.val : ℂ) ≠ 0 ∧
  (¬starts → holds.covers.param_map.RC row u0 u1 x y ≠ 0) ∧
  0 < (prim_W rc row u0 u1 x y).re

/-- The bounds of the 11 functions by the numbers `N` at one point. -/
def PBound (f : Fin 11 → ℂ) (W : ℂ) (starts : Prop) (N : Fin 11 → Float64Val) : Prop :=
  (∀ i : Fin 11, i.val < 4 → halfAxes (f i) ≤ (N i).val) ∧
  (∀ i : Fin 11, 4 ≤ i.val → i.val < 10 → ¬(starts ∧ i = 7) → ‖f i‖ ≤ (N i).val) ∧
  |W.arg| / 2 ≤ (N 10).val

/-- The sizes of the finite numbers. -/
def PSize (N : Fin 11 → Float64Val) : Prop :=
  (∀ i, NonNegOrInf (N i)) ∧ (∀ i : Fin 11, i.val < 4 → (N i).IsFin → 1 ≤ (N i).val) ∧
  (∀ i : Fin 11, 4 ≤ i.val → i.val < 10 → (N i).IsFin → 1 / 10 ^ 300 ≤ (N i).val)

/-- **One table entry.** -/
theorem entry_spec (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (F : G.CellFacts i j) (rc : ℝ)
    (box : Cells.Box) (c : PrimConsts) (C : ConstOk G i j rc box c) (row : pieces.Row) (u0 u1 : Float64Val)
    (sizes : holds.covers.param_map.Sizes row u0 u1) (starts : Prop) (start2 : starts → row.kind = 2)
    (T : TableEntry) (ok : T.Ok) {v : Fin 11 → Float64Val}
    (mem : (v, false) ∈ prim_entry M c ((G.t_knots i.succ).val ≤ 1 / 2) row u0 u1 T) :
    PSize v ∧ ((∀ k : Fin 11, ¬(starts ∧ k = 7) → (v k).IsFin) → ∀ x y : ℂ,
      ‖x - ComplexF.val T.c1‖ ≤ T.r1.val → ‖y - ComplexF.val T.c2‖ ≤ T.r2.val →
      PCond rc G.L0 row u0 u1 starts x y ∧
      PBound (prim_exact G i j rc box row u0 u1 x y) (prim_W rc row u0 u1 x y) starts v) := by
  obtain ⟨c1f, r1f, r10, r120, c120, c2f, r2f, r20, r220, c220⟩ := ok
  simp only [prim_entry, Prog.mem_bind, Prog.mem_pure] at mem
  obtain ⟨d1, hd1, d2, hd2, vv, hv, eq⟩ := mem
  have eq' := Prod.ext_iff.1 eq
  have e1 : v = vv.1 := eq'.1
  have ev : (d1.2 || d2.2 || vv.2) = false := eq'.2.symm
  simp only [Bool.or_eq_false_iff] at ev
  obtain ⟨⟨f1, f2⟩, f3⟩ := ev
  have hd1' : (d1.1, false) ∈ holds.covers.Disc.__init__ M T.c1 T.r1 := by
    have e : (d1.1, false) = d1 := Prod.ext rfl f1.symm
    rw [e]; exact hd1
  have hd2' : (d2.1, false) ∈ holds.covers.Disc.__init__ M T.c2 T.r2 := by
    have e : (d2.1, false) = d2 := Prod.ext rfl f2.symm
    rw [e]; exact hd2
  have g1 := init_spec M c1f r1f r10 r120 c120 hd1'
  have g2 := init_spec M c2f r2f r20 r220 c220 hd2'
  have hv' : (v, false) ∈ prim_point M c ((G.t_knots i.succ).val ≤ 1 / 2) row u0 u1 d1.1 d2.1 := by
    have e : (v, false) = vv := Prod.ext e1 f3.symm
    rw [e]; exact hv
  clear hv eq eq' e1 f3 hd1 hd2 hd1' hd2'
  obtain ⟨G1, -, H1⟩ := g1
  obtain ⟨G2, -, H2⟩ := g2
  -- the chain of lines 401-437
  simp only [prim_point, Prog.mem_bind, Prog.mem_pure] at hv'
  obtain ⟨p, hp, a, ha, q, hq, s, hs, t, htt, ri, hri, zr, hzr, rr, hrr, sq, hsq, wa, hwa, w, hw, wi, hwi,
    b, hb, si, hsi, tm, htm, ti, hti, d1', hd1', d2', hd2', di, hdi, x1, hx1, x2, hx2, x3, hx3, y1, hy1, y2, hy2,
    y3, hy3, e1, he1, e2, he2, eta, heta, g1', hg1, g2', hg2, urho, hur, h1', hh1, h2', hh2, uz, huz, m1, hm1,
    m2, hm2, angle, hang, asn, hasn, v0, hv0, v1, hv1, v2, hv2, v3, hv3, v4, hv4, v5, hv5, v6, hv6, v7, hv7,
    v8, hv8, v9, hv9, out⟩ := hv'
  have out' := Prod.ext_iff.1 out
  have ov : v = _ := out'.1
  have flags := out'.2
  replace flags := flags.symm
  simp only [Bool.or_eq_false_iff, and_assoc] at flags
  obtain ⟨fp, fa, fq, fs, ft, fri, fzr, frr, fsq, fwa, fw, fwi, fb, fsi, ftm, fti, fd1, fd2, fdi, fx1, fx2, fx3,
    fy1, fy2, fy3, fe1, fe2, feta, fg1, fg2, furho, fh1, fh2, fuz, -⟩ := flags
  -- every disc operation was quiet
  have q' : ∀ {α : Type} {P : Prog (α × Bool)} {z : α × Bool}, z ∈ P → z.2 = false → (z.1, false) ∈ P := by
    intro α P z hz hf
    have e : (z.1, false) = z := Prod.ext rfl hf.symm
    rw [e]; exact hz
  replace hp := q' hp fp
  replace ha := q' ha fa
  replace hq := q' hq fq
  replace hs := q' hs fs
  replace htt := q' htt ft
  replace hri := q' hri fri
  replace hzr := q' hzr fzr
  replace hrr := q' hrr frr
  replace hsq := q' hsq fsq
  replace hwa := q' hwa fwa
  replace hw := q' hw fw
  replace hwi := q' hwi fwi
  replace hb := q' hb fb
  replace hsi := q' hsi fsi
  replace htm := q' htm ftm
  replace hti := q' hti fti
  replace hd1' := q' hd1' fd1
  replace hd2' := q' hd2' fd2
  replace hdi := q' hdi fdi
  replace hx1 := q' hx1 fx1
  replace hx2 := q' hx2 fx2
  replace hx3 := q' hx3 fx3
  replace hy1 := q' hy1 fy1
  replace hy2 := q' hy2 fy2
  replace hy3 := q' hy3 fy3
  replace he1 := q' he1 fe1
  replace he2 := q' he2 fe2
  replace heta := q' heta feta
  replace hg1 := q' hg1 fg1
  replace hg2 := q' hg2 fg2
  replace hur := q' hur furho
  replace hh1 := q' hh1 fh1
  replace hh2 := q' hh2 fh2
  replace huz := q' huz fuz
  -- the discs hold the exact values at every point of the two table discs
  have point : ∀ x y : ℂ, ‖x - ComplexF.val T.c1‖ ≤ T.r1.val → ‖y - ComplexF.val T.c2‖ ≤ T.r2.val →
      (∀ k : Fin 11, ¬(starts ∧ k = 7) → (v k).IsFin) →
      PCond rc G.L0 row u0 u1 starts x y ∧
      PBound (prim_exact G i j rc box row u0 u1 x y) (prim_W rc row u0 u1 x y) starts v := by
    intro x y hx hy fin
    have ex := (H1 x hx).2.1
    have ey := (H2 y hy).2.1
    have pm := holds.covers.param_map.disc_contract M row u0 u1 d1.1 d2.1 sizes G1 G2 p.1 hp x y ex ey
    obtain ⟨Hrho, Hz, HR, Hcos, Hsin, -, -, Hana, -⟩ := pm
    have L0v : |G.L0.val| ≤ 100 := by
      have := F.L0_lo
      rw [abs_of_nonneg (by linarith)]; exact F.L0_hi
    have inv := holds.covers.param_map.inverted_centres M row u0 u1 d1.1 d2.1 sizes G1 G2 p.1 hp ex ey
      (L0 := G.L0) (c := c.inv_rc2) L0v C.inv_rc2_le
    set R := holds.covers.param_map.RC row u0 u1 x y with hR
    set ρ := holds.covers.param_map.rhoC row u0 u1 x y with hρ
    set z := holds.covers.param_map.zC row u0 u1 x y with hz
    set vv' := holds.covers.param_map.vC row x with hvv
    set L0 : ℂ := (G.L0.val : ℂ) with hL0
    have L0f : G.L0.IsFin := F.L0_fin
    have oneF : float64One.IsFin := isFin_float64One
    have oneV : float64One.val = 1 := val_float64One
    rw [C.L0] at ha hs hb htm
    -- R + L0, its inverse, t and s
    have Ha := add_num M HR L0f rfl ha
    have Hq := inv_disc M Ha.1 (inv.2.1 a.1 ha) hq
    have Hs := mul_num M Hq.1 (o := G.L0) (y := G.L0.val) ⟨L0f, by
      rw [sub_self, abs_zero]; exact mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (abs_nonneg _)⟩ hs
    have Ht := mul_discs M HR Hq.1 htt
    have Hri := inv_disc M HR inv.1 hri
    have Hzr := mul_discs M Hz Hri.1 hzr
    have Hrr := mul_discs M Hrho Hri.1 hrr
    have Hsq := mul_discs M HR HR hsq
    have Hwa := mul_num M Hsq.1 C.inv_rc2 hwa
    have Hw := add_num M Hwa.1 oneF oneV hw
    have Hwi := inv_disc M Hw.1 (inv.2.2 sq.1 wa.1 w.1 hsq hwa hw) hwi
    have Hb := add_num M HR L0f rfl hb
    have Hsi := mul_num M Hb.1 C.inv_L0 hsi
    have Htm := mul_num M Hri.1 (o := G.L0) (y := G.L0.val) ⟨L0f, by
      rw [sub_self, abs_zero]; exact mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (abs_nonneg _)⟩ htm
    have Hti := add_num M Htm.1 oneF oneV hti
    have Hd1 := mul_discs M Hwi.1 Hsi.1 hd1'
    have Hd2 := mul_discs M Hd1.1 Hsi.1 hd2'
    have Hdi := mul_num M Hd2.1 C.inv_rc2 hdi
    -- line 418
    have Hx1 := sub_num M Ht.1 (o := c.t_lo) (y := (G.t_knots i.castSucc).val) (by rw [C.t_lo]; exact F.t0_fin)
      (by rw [C.t_lo]) hx1
    have Hx2 := mul_num M Hx1.1 C.inv_ht hx2
    have Hx3 := sub_num M Hx2.1 oneF oneV hx3
    have Hy1 := sub_num M Hs.1 (o := c.s_hi) (y := (G.s_knots i.succ).val) (by rw [C.s_hi]; exact F.s1_fin)
      (by rw [C.s_hi]) hy1
    have Hy2 := mul_num M Hy1.1 C.neg_inv_ht hy2
    have Hy3 := add_num M Hy2.1 oneF oneV hy3
    -- line 419
    have HX : Hands (if row.kind = 2 then p.1.sin else zr.1)
        (if row.kind = 2 then Complex.sin vv' else z * R⁻¹) := by
      split_ifs
      · exact Hsin
      · exact Hzr.1
    have HQ : Hands (if row.kind = 2 then p.1.cos else rr.1)
        (if row.kind = 2 then Complex.cos vv' else ρ * R⁻¹) := by
      split_ifs
      · exact Hcos
      · exact Hrr.1
    have He1 := sub_num M HX (o := c.x_lo) (y := (G.x_knots j.castSucc).val) (by rw [C.x_lo]; exact F.x0_fin)
      (by rw [C.x_lo]) he1
    have He2 := mul_num M He1.1 C.inv_hx he2
    have Heta := sub_num M He2.1 oneF oneV heta
    -- lines 426-427
    have Hg1 := sub_num M Hrho (o := c.r1) (y := box.r1.val) C.r1_fin (by rw [C.r1]) hg1
    have Hg2 := mul_num M Hg1.1 C.to_rho hg2
    have Hur := sub_num M Hg2.1 oneF oneV hur
    have Hh1 := sub_num M Hz (o := c.z1) (y := box.z1.val) C.z1_fin (by rw [C.z1]) hh1
    have Hh2 := mul_num M Hh1.1 C.to_z hh2
    have Huz := sub_num M Hh2.1 oneF oneV huz
    have Hxi : Hands (@ite _ ((G.t_knots i.succ).val ≤ 1 / 2) (Classical.propDecidable _) x3.1 y3.1)
        (if (G.t_knots i.succ).val ≤ 1 / 2 then
          (R * (R + L0)⁻¹ - ((G.t_knots i.castSucc).val : ℂ)) * (((G.Ht i)⁻¹ : ℝ) : ℂ) - ((1 : ℝ) : ℂ)
        else ((R + L0)⁻¹ * L0 - ((G.s_knots i.succ).val : ℂ)) * (((-(G.Ht i)⁻¹) : ℝ) : ℂ) + ((1 : ℝ) : ℂ)) := by
      split_ifs
      · exact Hx3.1
      · exact Hy3.1
    -- the numbers
    have val : ∀ k : Fin 11, v k = ![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9,
        open Classical in if Float64Val.lt w.1.2 w.1.1.1 then
          M.mul_rn (M.mul_rn (lit M (1 / 2)) (M.add_rn angle asn)) (one_plus M (1 / 10 ^ 12)) else .posInf] k :=
      fun k => congrFun ov k
    have ne7 : ∀ k : Fin 11, k ≠ 7 → ¬(starts ∧ k = 7) := fun k h ⟨_, e⟩ => h e
    have f0 : v0.IsFin := by have := fin 0 (ne7 0 (by decide)); rwa [val 0] at this
    have f1' : v1.IsFin := by have := fin 1 (ne7 1 (by decide)); rwa [val 1] at this
    have f2' : v2.IsFin := by have := fin 2 (ne7 2 (by decide)); rwa [val 2] at this
    have f3' : v3.IsFin := by have := fin 3 (ne7 3 (by decide)); rwa [val 3] at this
    have f4 : v4.IsFin := by have := fin 4 (ne7 4 (by decide)); rwa [val 4] at this
    have f5 : v5.IsFin := by have := fin 5 (ne7 5 (by decide)); rwa [val 5] at this
    have f6 : v6.IsFin := by have := fin 6 (ne7 6 (by decide)); rwa [val 6] at this
    have f8 : v8.IsFin := by have := fin 8 (ne7 8 (by decide)); rwa [val 8] at this
    have f9 : v9.IsFin := by have := fin 9 (ne7 9 (by decide)); rwa [val 9] at this
    have b0 := (ellipse_disc M Hxi hv0).2 f0
    have b1 := (ellipse_disc M Heta.1 hv1).2 f1'
    have b2 := (ellipse_disc M Hur.1 hv2).2 f2'
    have b3 := (ellipse_disc M Huz.1 hv3).2 f3'
    have b4 := (upper_disc M Ht.1 hv4).2 f4
    have b5 := (upper_disc M Hs.1 hv5).2 f5
    have b6 := (upper_disc M HQ hv6).2 f6
    have b8 := (upper_disc M Hsi.1 hv8).2 f8
    have b9 := (upper_disc M Hdi.1 hv9).2 f9
    -- finite radii, back along the chain
    have tf := Ht.2 b4.1
    have Rf := tf.1
    have af := (Hq.2 tf.2)
    have ana := Hana Rf
    -- the angle of `W`
    have f10 := fin 10 (ne7 10 (by decide))
    have ang := angle_spec M Hw.1 (inv.2.2 sq.1 wa.1 w.1 hsq hwa hw) (m2 := m2) (angle := angle) (asn := asn)
      hm2 hang hasn
    have v10 : v 10 = open Classical in if Float64Val.lt w.1.2 w.1.1.1 then
        M.mul_rn (M.mul_rn (lit M (1 / 2)) (M.add_rn angle asn)) (one_plus M (1 / 10 ^ 12)) else .posInf := by
      rw [val 10]; rfl
    rw [v10] at f10
    have W := ang.2 f10
    have eW : R * R * (((rc ^ 2)⁻¹ : ℝ) : ℂ) + ((1 : ℝ) : ℂ) = prim_W rc row u0 u1 x y := by
      unfold prim_W
      rw [← hR]
      push_cast
      try ring
    rw [eW] at W
    have Rne : ¬starts → R ≠ 0 := by
      intro ns
      have f7 : v7.IsFin := by have := fin 7 (fun h => ns h.1); rwa [val 7] at this
      have b7 := (upper_disc M Hti.1 hv7).2 f7
      have h1 := Hti.2 b7.1
      have h2 := Htm.2 h1
      exact (Hri.2 h2).2
    have Lne : R + L0 ≠ 0 := af.2
    refine ⟨⟨ana.1, ana.2.1, ana.2.2, Lne, Rne, W.1⟩, ?_⟩
    -- the exact functions
    have htHt : ((G.Ht i : ℝ) : ℂ)⁻¹ = (((G.Ht i)⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv]
    have hHx : ((G.Hx j : ℝ) : ℂ)⁻¹ = (((G.Hx j)⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv]
    refine ⟨fun k hk => ?_, fun k k4 k10 k7 => ?_, ?_⟩
    · rw [val k]
      fin_cases k
      · change halfAxes (prim_exact G i j rc box row u0 u1 x y 0) ≤ v0.val
        have e : prim_exact G i j rc box row u0 u1 x y 0 =
            (if (G.t_knots i.succ).val ≤ 1 / 2 then
              (R * (R + L0)⁻¹ - ((G.t_knots i.castSucc).val : ℂ)) * (((G.Ht i)⁻¹ : ℝ) : ℂ) - ((1 : ℝ) : ℂ)
            else ((R + L0)⁻¹ * L0 - ((G.s_knots i.succ).val : ℂ)) * (((-(G.Ht i)⁻¹) : ℝ) : ℂ) + ((1 : ℝ) : ℂ)) := by
          change (open Classical in if (G.t_knots i.succ).val ≤ 1 / 2 then
              (R * (R + L0)⁻¹ - ((G.t_knots i.castSucc).val : ℂ)) * ((G.Ht i : ℝ) : ℂ)⁻¹ - 1
            else ((R + L0)⁻¹ * L0 - (1 - ((G.t_knots i.succ).val : ℂ))) * (-((G.Ht i : ℝ) : ℂ)⁻¹) + 1) = _
          split_ifs with h
          · rw [htHt, Complex.ofReal_one]
          · have s1 := F.s1_exact (not_le.1 h)
            rw [s1, htHt]
            push_cast
            try ring
        rw [e]; exact b0.2.1
      · change halfAxes (prim_exact G i j rc box row u0 u1 x y 1) ≤ v1.val
        have e : prim_exact G i j rc box row u0 u1 x y 1 =
            ((if row.kind = 2 then Complex.sin vv' else z * R⁻¹) - ((G.x_knots j.castSucc).val : ℂ))
              * (((G.Hx j)⁻¹ : ℝ) : ℂ) - ((1 : ℝ) : ℂ) := by
          rw [← hHx, Complex.ofReal_one]; rfl
        rw [e]; exact b1.2.1
      · change halfAxes (prim_exact G i j rc box row u0 u1 x y 2) ≤ v2.val
        have e : prim_exact G i j rc box row u0 u1 x y 2 =
            (ρ - (box.r1.val : ℂ)) * (((2 / (box.r2.val - box.r1.val)) : ℝ) : ℂ) - ((1 : ℝ) : ℂ) := by
          change (ρ - (box.r1.val : ℂ)) * (2 / ((box.r2.val - box.r1.val : ℝ) : ℂ)) - 1 = _
          push_cast; try ring
        rw [e]; exact b2.2.1
      · change halfAxes (prim_exact G i j rc box row u0 u1 x y 3) ≤ v3.val
        have e : prim_exact G i j rc box row u0 u1 x y 3 =
            (z - (box.z1.val : ℂ)) * (((2 / (box.z2.val - box.z1.val)) : ℝ) : ℂ) - ((1 : ℝ) : ℂ) := by
          change (z - (box.z1.val : ℂ)) * (2 / ((box.z2.val - box.z1.val : ℝ) : ℂ)) - 1 = _
          push_cast; try ring
        rw [e]; exact b3.2.1
      all_goals exact absurd hk (by decide)
    · rw [val k]
      fin_cases k
      iterate 4 exact absurd k4 (by decide)
      · change ‖R * (R + L0)⁻¹‖ ≤ v4.val
        exact b4.2.1
      · change ‖(R + L0)⁻¹ * L0‖ ≤ v5.val
        exact b5.2.1
      · change ‖if row.kind = 2 then Complex.cos vv' else ρ * R⁻¹‖ ≤ v6.val
        exact b6.2.1
      · change ‖R⁻¹ * L0 + 1‖ ≤ v7.val
        have ns : ¬starts := fun h => k7 ⟨h, rfl⟩
        have f7 : v7.IsFin := by have := fin 7 (fun h => ns h.1); rwa [val 7] at this
        have b7 := (upper_disc M Hti.1 hv7).2 f7
        have h := b7.2.1
        simp only [Complex.ofReal_one] at h
        exact h
      · change ‖(R + L0) * L0⁻¹‖ ≤ v8.val
        have h := b8.2.1
        simp only [Complex.ofReal_inv] at h
        exact h
      · change ‖(prim_W rc row u0 u1 x y)⁻¹ * ((R + L0) * L0⁻¹) * ((R + L0) * L0⁻¹) * ((rc : ℂ) ^ 2)⁻¹‖ ≤ v9.val
        have h := b9.2.1
        rw [eW] at h
        simp only [Complex.ofReal_inv, Complex.ofReal_pow] at h
        exact h
      · exact absurd k10 (by decide)
    · rw [v10]; exact W.2
  refine ⟨?_, fun fin x y hx hy => point x y hx hy fin⟩
  -- the sizes: at the centres of the two table discs
  have x0 : ‖ComplexF.val T.c1 - ComplexF.val T.c1‖ ≤ T.r1.val := by rw [sub_self, norm_zero]; exact r10
  have y0 : ‖ComplexF.val T.c2 - ComplexF.val T.c2‖ ≤ T.r2.val := by rw [sub_self, norm_zero]; exact r20
  set x := ComplexF.val T.c1 with hxc
  set y := ComplexF.val T.c2 with hyc
  have ex := (H1 x x0).2.1
  have ey := (H2 y y0).2.1
  have pm := holds.covers.param_map.disc_contract M row u0 u1 d1.1 d2.1 sizes G1 G2 p.1 hp x y ex ey
  obtain ⟨Hrho, Hz, HR, Hcos, Hsin, -, -, -, -⟩ := pm
  have L0v : |G.L0.val| ≤ 100 := by
    have := F.L0_lo
    rw [abs_of_nonneg (by linarith)]; exact F.L0_hi
  have inv := holds.covers.param_map.inverted_centres M row u0 u1 d1.1 d2.1 sizes G1 G2 p.1 hp ex ey
    (L0 := G.L0) (c := c.inv_rc2) L0v C.inv_rc2_le
  have L0f : G.L0.IsFin := F.L0_fin
  have oneF : float64One.IsFin := isFin_float64One
  have oneV : float64One.val = 1 := val_float64One
  have L0near : NearC G.L0 G.L0.val := ⟨L0f, by
    rw [sub_self, abs_zero]; exact mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (abs_nonneg _)⟩
  rw [C.L0] at ha hs hb htm
  have Ha := add_num M HR L0f rfl ha
  have Hq := inv_disc M Ha.1 (inv.2.1 a.1 ha) hq
  have Hs := mul_num M Hq.1 L0near hs
  have Ht := mul_discs M HR Hq.1 htt
  have Hri := inv_disc M HR inv.1 hri
  have Hzr := mul_discs M Hz Hri.1 hzr
  have Hrr := mul_discs M Hrho Hri.1 hrr
  have Hsq := mul_discs M HR HR hsq
  have Hwa := mul_num M Hsq.1 C.inv_rc2 hwa
  have Hw := add_num M Hwa.1 oneF oneV hw
  have Hwi := inv_disc M Hw.1 (inv.2.2 sq.1 wa.1 w.1 hsq hwa hw) hwi
  have Hb := add_num M HR L0f rfl hb
  have Hsi := mul_num M Hb.1 C.inv_L0 hsi
  have Htm := mul_num M Hri.1 L0near htm
  have Hti := add_num M Htm.1 oneF oneV hti
  have Hd1 := mul_discs M Hwi.1 Hsi.1 hd1'
  have Hd2 := mul_discs M Hd1.1 Hsi.1 hd2'
  have Hdi := mul_num M Hd2.1 C.inv_rc2 hdi
  have Hx1 := sub_num M Ht.1 (o := c.t_lo) (y := (G.t_knots i.castSucc).val) (by rw [C.t_lo]; exact F.t0_fin)
    (by rw [C.t_lo]) hx1
  have Hx2 := mul_num M Hx1.1 C.inv_ht hx2
  have Hx3 := sub_num M Hx2.1 oneF oneV hx3
  have Hy1 := sub_num M Hs.1 (o := c.s_hi) (y := (G.s_knots i.succ).val) (by rw [C.s_hi]; exact F.s1_fin)
    (by rw [C.s_hi]) hy1
  have Hy2 := mul_num M Hy1.1 C.neg_inv_ht hy2
  have Hy3 := add_num M Hy2.1 oneF oneV hy3
  have HX : ∃ X : ℂ, Hands (if row.kind = 2 then p.1.sin else zr.1) X := by
    split_ifs
    · exact ⟨_, Hsin⟩
    · exact ⟨_, Hzr.1⟩
  have HQ : ∃ Q : ℂ, Hands (if row.kind = 2 then p.1.cos else rr.1) Q := by
    split_ifs
    · exact ⟨_, Hcos⟩
    · exact ⟨_, Hrr.1⟩
  obtain ⟨X, HX⟩ := HX
  obtain ⟨Q, HQ⟩ := HQ
  have He1 := sub_num M HX (o := c.x_lo) (y := (G.x_knots j.castSucc).val) (by rw [C.x_lo]; exact F.x0_fin)
    (by rw [C.x_lo]) he1
  have He2 := mul_num M He1.1 C.inv_hx he2
  have Heta := sub_num M He2.1 oneF oneV heta
  have Hg1 := sub_num M Hrho (o := c.r1) (y := box.r1.val) C.r1_fin (by rw [C.r1]) hg1
  have Hg2 := mul_num M Hg1.1 C.to_rho hg2
  have Hur := sub_num M Hg2.1 oneF oneV hur
  have Hh1 := sub_num M Hz (o := c.z1) (y := box.z1.val) C.z1_fin (by rw [C.z1]) hh1
  have Hh2 := mul_num M Hh1.1 C.to_z hh2
  have Huz := sub_num M Hh2.1 oneF oneV huz
  have Hxi : ∃ X : ℂ, Hands (@ite _ ((G.t_knots i.succ).val ≤ 1 / 2) (Classical.propDecidable _) x3.1 y3.1) X := by
    split_ifs
    · exact ⟨_, Hx3.1⟩
    · exact ⟨_, Hy3.1⟩
  obtain ⟨Xi, Hxi⟩ := Hxi
  have c0 := ellipse_disc M Hxi hv0
  have c1' := ellipse_disc M Heta.1 hv1
  have c2' := ellipse_disc M Hur.1 hv2
  have c3 := ellipse_disc M Huz.1 hv3
  have c4 := upper_disc M Ht.1 hv4
  have c5 := upper_disc M Hs.1 hv5
  have c6 := upper_disc M HQ hv6
  have c7 := upper_disc M Hti.1 hv7
  have c8 := upper_disc M Hsi.1 hv8
  have c9 := upper_disc M Hdi.1 hv9
  have ang := angle_spec M Hw.1 (inv.2.2 sq.1 wa.1 w.1 hsq hwa hw) (m2 := m2) (angle := angle) (asn := asn)
    hm2 hang hasn
  have val : ∀ k : Fin 11, v k = ![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9,
      open Classical in if Float64Val.lt w.1.2 w.1.1.1 then
        M.mul_rn (M.mul_rn (lit M (1 / 2)) (M.add_rn angle asn)) (one_plus M (1 / 10 ^ 12)) else .posInf] k :=
    fun k => congrFun ov k
  refine ⟨fun k => ?_, fun k hk f => ?_, fun k k4 k10 f => ?_⟩
  · rw [val k]
    fin_cases k
    exacts [c0.1, c1'.1, c2'.1, c3.1, c4.1, c5.1, c6.1, c7.1, c8.1, c9.1, ang.1]
  · rw [val k] at f ⊢
    fin_cases k
    exacts [(c0.2 f).2.2, (c1'.2 f).2.2, (c2'.2 f).2.2, (c3.2 f).2.2, absurd hk (by decide), absurd hk (by decide),
      absurd hk (by decide), absurd hk (by decide), absurd hk (by decide), absurd hk (by decide),
      absurd hk (by decide)]
  · rw [val k] at f ⊢
    fin_cases k
    exacts [absurd k4 (by decide), absurd k4 (by decide), absurd k4 (by decide), absurd k4 (by decide),
      (c4.2 f).2.2, (c5.2 f).2.2, (c6.2 f).2.2, (c7.2 f).2.2, (c8.2 f).2.2, (c9.2 f).2.2, absurd k10 (by decide)]

end prim

end models.cell_models
