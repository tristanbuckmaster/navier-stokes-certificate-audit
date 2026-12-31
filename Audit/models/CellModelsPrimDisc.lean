import Audit.models.CellModelsEncloseRound

/-!
# `models/cell_models.py`, `_primitive_bounds` (lines 372-444): one operation at a time

The constants of lines 376-398 (their errors), the disc operations of `holds/covers.py` in the form that the
chain of line 401-437 needs, the two bounds of a disc, a table disc, and the angle of lines 421-425.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

namespace prim

open holds.covers (Made Hands encloses_of_reserve)

/-! ### The constants -/

/-- A held constant: finite, and within 20 `u` of the exact number. -/
def NearC (o : Float64Val) (y : ℝ) : Prop := o.IsFin ∧ |o.val - y| ≤ 20 * u * |y|

lemma recip_near {a h H q : ℝ} (H0 : 0 < H) (hh : |h - H| ≤ 2 * u * H)
    (hq : |q - a / h| ≤ 3 * u * |a / h| + 2 * etaMin) (big : 1 / 10 ^ 20 ≤ |a / H|) :
    |q - a / H| ≤ 20 * u * |a / H| := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have uH : u * H ≤ 1 / 10 ^ 15 * H := mul_le_mul_of_nonneg_right hu1 H0.le
  have hl : H * (1 - 2 * u) ≤ h := by
    have := (abs_le.1 hh).1
    linarith
  have h0 : 0 < h := by
    refine lt_of_lt_of_le (mul_pos H0 ?_) hl
    linarith
  set p := a / H with hp
  set r := H / h with hr
  have e : a / h = p * r := by
    rw [hp, hr]; field_simp
  have r0 : 0 ≤ r := (div_pos H0 h0).le
  have r1 : r ≤ 1 + 1 / 1000 := by
    rw [hr, div_le_iff₀ h0]
    have h1 := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 1 + 1 / 1000 by norm_num)
    refine le_trans ?_ h1
    have h2 : (1 : ℝ) ≤ (1 + 1 / 1000) * (1 - 2 * u) := by
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 H0.le
    linarith
  have rm : |r - 1| ≤ 201 / 100 * u := by
    have e1 : r - 1 = (H - h) / h := by rw [hr]; field_simp
    rw [e1, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_sub_comm]
    refine hh.trans ?_
    have h2 : (2 : ℝ) ≤ 201 / 100 * (1 - 2 * u) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hu H0.le)
    have h4 := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 201 / 100 * u by positivity)
    linarith
  have P0 : 0 ≤ |p| := abs_nonneg p
  have apr : |p * r| = |p| * r := by rw [abs_mul, abs_of_nonneg r0]
  have h1 : |p * r - p| ≤ |p| * (201 / 100 * u) := by
    have e1 : p * r - p = p * (r - 1) := by ring
    rw [e1, abs_mul]
    exact mul_le_mul_of_nonneg_left rm P0
  have h2 : 3 * u * |a / h| ≤ 3 * u * (|p| * (1 + 1 / 1000)) := by
    rw [e, apr]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r1 P0) (by positivity)
  have h3 : 2 * etaMin ≤ u * |p| := by
    have : 2 * etaMin ≤ u * (1 / 10 ^ 20) := by
      have k : (2 : ℝ) * (1 / 10 ^ 320) ≤ u * (1 / 10 ^ 20) := by
        have k1 := ten_inv (show 100 ≤ 320 by norm_num)
        have k2 : (2 : ℝ) * (1 / 10 ^ 100) ≤ u * (1 / 10 ^ 20) := by unfold u; norm_num
        linarith
      linarith [etaMin_small]
    exact this.trans (mul_le_mul_of_nonneg_left big hu)
  have t := abs_sub_le q (p * r) p
  rw [← e] at t h1
  have uP := mul_nonneg hu P0
  linarith

/-- The constants of `prim_consts`, as they are held. -/
structure ConstOk (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (rc : ℝ) (box : Cells.Box) (c : PrimConsts) : Prop where
  L0 : c.L0 = G.L0
  inv_L0 : NearC c.inv_L0 (G.L0.val)⁻¹
  inv_rc2 : NearC c.inv_rc2 (rc ^ 2)⁻¹
  inv_rc2_le : |c.inv_rc2.val| ≤ 1
  r1 : c.r1 = box.r1
  r1_fin : c.r1.IsFin
  to_rho : NearC c.to_rho (2 / (box.r2.val - box.r1.val))
  z1 : c.z1 = box.z1
  z1_fin : c.z1.IsFin
  to_z : NearC c.to_z (2 / (box.z2.val - box.z1.val))
  t_lo : c.t_lo = G.t_knots i.castSucc
  s_hi : c.s_hi = G.s_knots i.succ
  inv_ht : NearC c.inv_ht (G.Ht i)⁻¹
  neg_inv_ht : NearC c.neg_inv_ht (-(G.Ht i)⁻¹)
  x_lo : c.x_lo = G.x_knots j.castSucc
  inv_hx : NearC c.inv_hx (G.Hx j)⁻¹

/-- `2 / (b - a)` as lines 391-392 make it. -/
lemma two_over (M : ArithModel) {a b : Float64Val} (s : Side a b) :
    NearC (M.div_rn float64Two (M.sub_rn b a)) (2 / (b.val - a.val)) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  set D := b.val - a.val with hD
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) s.lo
  have big : (10 ^ 14 : ℝ) ≤ 2 ^ (1000 : ℤ) :=
    le_trans (show (10 ^ 14 : ℝ) ≤ 2 ^ (47 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have d := holds.fields.sub_ok M s.b_fin s.a_fin (by
    rw [← hD, abs_of_pos D0]; exact s.hi.trans (le_trans (by norm_num) big))
  rw [← hD, abs_of_pos D0] at d
  set h := (M.sub_rn b a).val with hh
  have uD : u * D ≤ 1 / 10 ^ 15 * D := mul_le_mul_of_nonneg_right hu1 D0.le
  have hl : D * (1 - u) ≤ h := by
    have := (abs_le.1 d.2).1
    linarith
  have h0 : 0 < h := lt_of_lt_of_le (mul_pos D0 one_sub_u_pos) hl
  have hlo : 1 / 10 ^ 13 ≤ h := by
    have := (abs_le.1 d.2).1
    have lo : (1 : ℝ) / 10 ^ 12 ≤ D := s.lo
    linarith
  have q : |(2 : ℝ) / h| ≤ 2 ^ (1000 : ℤ) := by
    rw [abs_of_pos (div_pos two_pos h0), div_le_iff₀ h0]
    have h1 := mul_le_mul big hlo (by positivity) (zpow_nonneg zero_le_two _)
    refine le_trans ?_ h1
    norm_num
  have w := holds.fields.div_ok M isFin_float64Two d.1 (by rw [← hh]; exact h0.ne') (by
    rw [val_float64Two, ← hh]; exact q)
  rw [val_float64Two, ← hh] at w
  refine ⟨w.1, recip_near D0 (d.2.trans (by
    have := mul_nonneg hu D0.le
    linarith)) (w.2.trans ?_) ?_⟩
  · have a0 := mul_nonneg hu (abs_nonneg (2 / h))
    have := etaMin_pos
    linarith
  · rw [abs_of_pos (div_pos two_pos D0), le_div_iff₀ D0]
    have hi : D ≤ 10 ^ 12 := s.hi
    have h1 := mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ 1 / 10 ^ 20 by positivity)
    refine h1.trans ?_
    norm_num

/-- `torch_quotient` of `a = ±1` by a half width of the mesh. -/
lemma half_over (M : ArithModel) {a h q : Float64Val} {H : ℝ} (af : a.IsFin) (a1 : |a.val| = 1) (hf : h.IsFin)
    (Hlo : 4 / 10 ^ 13 ≤ H) (Hhi : H ≤ 1) (he : |h.val - H| ≤ u * H) (hq : q ∈ holds.fields.torch_quotient M a h) :
    NearC q (a.val / H) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have H0 : 0 < H := lt_of_lt_of_le (by positivity) Hlo
  have uH : u * H ≤ 1 / 10 ^ 15 * H := mul_le_mul_of_nonneg_right hu1 H0.le
  have he' := abs_le.1 he
  have hlo : 1 / 10 ^ 13 ≤ h.val := by linarith [he'.1]
  have h0 : 0 < h.val := lt_of_lt_of_le (by positivity) hlo
  have hhi : h.val ≤ 2 := by linarith [he'.2]
  have big : (10 ^ 13 : ℝ) ≤ 2 ^ (900 : ℤ) :=
    le_trans (show (10 ^ 13 : ℝ) ≤ 2 ^ (44 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have small : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 10 ^ 13 := by
    rw [zpow_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) big
  have q1 : |a.val / h.val| ≤ 2 ^ (998 : ℤ) := by
    rw [abs_div, a1, abs_of_pos h0, div_le_iff₀ h0]
    have b2 : (10 ^ 13 : ℝ) ≤ 2 ^ (998 : ℤ) := big.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
    have h1 := mul_le_mul b2 hlo (by positivity) (zpow_nonneg zero_le_two _)
    refine le_trans ?_ h1
    norm_num
  have w := holds.fields.quot_ok M af hf (by rw [abs_of_pos h0]; exact small.trans hlo)
    (by rw [abs_of_pos h0]; exact hhi.trans (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ))
      (zpow_le_zpow_right₀ one_le_two (by norm_num)))) q1 hq
  refine ⟨w.1, recip_near H0 (he.trans (by
    have := mul_nonneg hu H0.le
    linarith)) (w.2.trans ?_) ?_⟩
  · have u2 : u ^ 2 ≤ u := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) hu).trans (le_of_eq (mul_one u))
    have k : 2 * u + u ^ 2 ≤ 3 * u := by linarith
    have := mul_le_mul_of_nonneg_right k (abs_nonneg (a.val / h.val))
    linarith
  · rw [abs_div, a1, abs_of_pos H0, le_div_iff₀ H0]
    have h1 := mul_le_mul_of_nonneg_left Hhi (show (0 : ℝ) ≤ 1 / 10 ^ 20 by positivity)
    refine h1.trans ?_
    norm_num

lemma consts_spec (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) {rc : Float64Val} {box : Cells.Box}
    (F : G.CellFacts i j) (rcf : rc.IsFin) (rc10 : 10 ≤ rc.val) (rc200 : rc.val ≤ 200)
    (sr : Side box.r1 box.r2) (sz : Side box.z1 box.z2) {c : PrimConsts} (hc : c ∈ prim_consts M G i j rc box) :
    ConstOk G i j rc.val box c := by
  simp only [prim_consts, Prog.mem_bind, Prog.mem_pure] at hc
  obtain ⟨rc2, h2, iht, ht, niht, hn, ihx, hx, rfl⟩ := hc
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have L0lo := F.L0_lo
  have L0hi := F.L0_hi
  have L00 : 0 < G.L0.val := by linarith
  have one_le : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    exact le_trans (by norm_num : (1 : ℝ) ≤ 2 ^ (0 : ℤ)) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  -- `1 / L0`
  have invL : NearC (M.div_rn float64One G.L0) (G.L0.val)⁻¹ := by
    have q : |(1 : ℝ) / G.L0.val| ≤ 2 ^ (1000 : ℤ) := by
      rw [abs_of_pos (div_pos one_pos L00)]
      exact le_trans (by rw [div_le_one L00]; linarith) one_le
    have w := holds.fields.div_ok M isFin_float64One F.L0_fin L00.ne' (by rw [val_float64One]; exact q)
    rw [val_float64One] at w
    rw [inv_eq_one_div]
    refine ⟨w.1, recip_near L00 (by
      rw [sub_self, abs_zero]; positivity) (w.2.trans ?_) ?_⟩
    · have a0 := mul_nonneg hu (abs_nonneg (1 / G.L0.val))
      have := etaMin_pos
      linarith
    · rw [abs_of_pos (div_pos one_pos L00), le_div_iff₀ L00]
      have h1 := mul_le_mul_of_nonneg_left L0hi (show (0 : ℝ) ≤ 1 / 10 ^ 20 by positivity)
      refine h1.trans ?_
      norm_num
  -- `1 / rc^2`
  have R0 : 0 < rc.val := by linarith
  have P100 : 100 ≤ rc.val ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) rc10 2
    linarith
  have P4 : rc.val ^ 2 ≤ 40000 := by
    have := pow_le_pow_left₀ R0.le rc200 2
    linarith
  have P0 : 0 < rc.val ^ 2 := by linarith
  have om : (40000 : ℝ) ≤ omegaMax / 2 := by
    have h1 : (80000 : ℝ) ≤ omegaMax :=
      le_trans (show (80000 : ℝ) ≤ 2 ^ (20 : ℤ) by norm_num) (two_zpow_le_omegaMax (by norm_num))
    linarith
  have r2 := h2 trivial (Or.inr (by
      rw [abs_of_pos P0]
      refine le_trans ?_ P100
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ 0)) (by norm_num)))
    (by rw [abs_of_pos P0]; exact P4.trans om)
  rw [abs_of_pos P0] at r2
  set P := rc.val ^ 2 with hP
  have uP : u * P ≤ 1 / 10 ^ 15 * P := mul_le_mul_of_nonneg_right hu1 P0.le
  have h50 : 50 ≤ rc2.val := by
    have := (abs_le.1 r2.2).1
    linarith
  have h2p : 0 < rc2.val := by linarith
  have invR : NearC (M.div_rn float64One rc2) P⁻¹ := by
    have q : |(1 : ℝ) / rc2.val| ≤ 2 ^ (1000 : ℤ) := by
      rw [abs_of_pos (div_pos one_pos h2p)]
      exact le_trans (by rw [div_le_one h2p]; linarith) one_le
    have w := holds.fields.div_ok M isFin_float64One r2.1 h2p.ne' (by rw [val_float64One]; exact q)
    rw [val_float64One] at w
    rw [inv_eq_one_div]
    refine ⟨w.1, recip_near P0 r2.2 (w.2.trans ?_) ?_⟩
    · have a0 := mul_nonneg hu (abs_nonneg (1 / rc2.val))
      have := etaMin_pos
      linarith
    · rw [abs_of_pos (div_pos one_pos P0), le_div_iff₀ P0]
      have h1 := mul_le_mul_of_nonneg_left P4 (show (0 : ℝ) ≤ 1 / 10 ^ 20 by positivity)
      refine h1.trans ?_
      norm_num
  have invR1 : |(M.div_rn float64One rc2).val| ≤ 1 := by
    have h1 := abs_sub_abs_le_abs_sub (M.div_rn float64One rc2).val P⁻¹
    have pi : |P⁻¹| ≤ 1 / 100 := by
      rw [abs_of_pos (inv_pos.2 P0), inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) P100
    have h3 : 20 * u * |P⁻¹| ≤ 20 * (1 / 10 ^ 15) * (1 / 100) :=
      mul_le_mul (by linarith) pi (abs_nonneg _) (by positivity)
    have := invR.2
    linarith
  -- the half widths
  have tlo := F.t_width
  have xlo := F.x_width
  have Htlo : 4 / 10 ^ 13 ≤ G.Ht i := by
    unfold Mesh.Ht
    linarith
  have Hthi : G.Ht i ≤ 1 := by
    have h1 := F.t1_le
    have h2 := F.t0_nonneg
    unfold Mesh.Ht
    linarith
  have Hxlo : 4 / 10 ^ 13 ≤ G.Hx j := by
    unfold Mesh.Hx
    linarith
  have Hxhi : G.Hx j ≤ 1 := by
    have h1 := F.x1_le
    have h2 := F.x0_nonneg
    unfold Mesh.Hx
    linarith
  have m1 : (float64One.neg).IsFin := isFin_neg_iff.2 isFin_float64One
  have i1 := half_over M (a := float64One) isFin_float64One (by rw [val_float64One, abs_one]) F.ht_fin Htlo Hthi
    F.ht_err ht
  have i2 := half_over M (a := float64One.neg) m1 (by rw [val_neg, val_float64One, abs_neg, abs_one]) F.ht_fin Htlo Hthi
    F.ht_err hn
  have i3 := half_over M (a := float64One) isFin_float64One (by rw [val_float64One, abs_one]) F.hx_fin Hxlo Hxhi
    F.hx_err hx
  rw [val_float64One, one_div] at i1 i3
  rw [val_neg, val_float64One, neg_div, one_div] at i2
  exact ⟨rfl, invL, invR, invR1, rfl, sr.a_fin, two_over M sr, rfl, sz.a_fin, two_over M sz, rfl, rfl, i1, i2, rfl, i3⟩

/-! ### One disc operation, with no event -/

open holds.covers in
lemma add_num (M : ArithModel) {a out : Disc} {x : ℂ} {o : Float64Val} {y : ℝ} (ha : Hands a x) (of : o.IsFin)
    (oy : o.val = y) (mem : (out, false) ∈ holds.covers.Disc.__add__.number M a o) :
    Hands out (x + y) ∧ (out.2.IsFin → a.2.IsFin) := by
  have h := (holds.covers.Disc.__add__.contract M ha.2.1).2 o out y (fun _ => by
    rw [oy, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (abs_nonneg _)) (zpow_nonneg zero_le_two _))
    (fun _ _ => ha.2.2) mem
  exact ⟨h.1, fun f => (h.2 f).1⟩

lemma sub_num (M : ArithModel) {a out : Disc} {x : ℂ} {o : Float64Val} {y : ℝ} (ha : Hands a x) (of : o.IsFin)
    (oy : o.val = y) (mem : (out, false) ∈ holds.covers.Disc.__sub__.number M a o) :
    Hands out (x - y) ∧ (out.2.IsFin → a.2.IsFin) := by
  have h := (holds.covers.Disc.__sub__.contract M ha.2.1).2 o out y (fun _ => by
    rw [oy, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (abs_nonneg _)) (zpow_nonneg zero_le_two _))
    (fun _ _ => ha.2.2) mem
  exact ⟨h.1, fun f => (h.2 f).1⟩

lemma mul_num (M : ArithModel) {a out : Disc} {x : ℂ} {o : Float64Val} {y : ℝ} (ha : Hands a x) (near : NearC o y)
    (mem : (out, false) ∈ holds.covers.Disc.__mul__.number M a o) :
    Hands out (x * y) ∧ (out.2.IsFin → a.2.IsFin) := by
  have h := (holds.covers.Disc.__mul__.contract M ha.1 ha.2.1).2 o out y (fun _ => Or.inl near.2) mem
  exact ⟨h.1, fun f => (h.2 f).1⟩

lemma mul_discs (M : ArithModel) {a b out : Disc} {x y : ℂ} (ha : Hands a x) (hb : Hands b y)
    (mem : (out, false) ∈ holds.covers.Disc.__mul__ M a b) :
    Hands out (x * y) ∧ (out.2.IsFin → a.2.IsFin ∧ b.2.IsFin) := by
  have h := (holds.covers.Disc.__mul__.contract M ha.1 ha.2.1).1 b out y hb.1 hb.2.1 mem
  exact ⟨h.1, fun f => ⟨(h.2 f).1, (h.2 f).2.1⟩⟩

lemma inv_disc (M : ArithModel) {d out : Disc} {x : ℂ} (h : Hands d x)
    (big : d.2.IsFin → ‖ComplexF.val d.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ))
    (mem : (out, false) ∈ holds.covers.Disc.inv M d) : Hands out x⁻¹ ∧ (out.2.IsFin → d.2.IsFin ∧ x ≠ 0) := by
  have c := holds.covers.Disc.inv.contract M h.1 h.2.1 big mem
  have r : MidRad.Reserve out x⁻¹ := by
    by_cases f : out.2.IsFin
    · exact (c.2.2 f).2.2.2.2.2
    · rw [Disc.reserve_iff]
      exact ⟨c.1, fun g => absurd g f⟩
  exact ⟨⟨c.2.1, encloses_of_reserve r, r⟩, fun f => ⟨(c.2.2 f).1, (c.2.2 f).2.2.2.2.1⟩⟩

/-! ### The two bounds of a disc -/

lemma upper_disc (M : ArithModel) {d : Disc} {x : ℂ} (h : Hands d x) {q : Float64Val}
    (mem : q ∈ holds.covers.Disc.upper M d) :
    NonNegOrInf q ∧ (q.IsFin → d.2.IsFin ∧ ‖x‖ ≤ q.val ∧ 1 / 10 ^ 300 ≤ q.val) := by
  have c := holds.covers.Disc.upper.contract M h.1 h.2.1 mem
  refine ⟨c.1, fun f => ⟨(c.2 f).1, (c.2 f).2.2, ?_⟩⟩
  have df := (c.2 f).1
  have low := (h.1 df).2.1
  obtain ⟨s, hs, e⟩ := Prog.mem_bind.1 mem
  have eq : q = M.mul_rn (M.add_rn s d.2) (one_plus M (1 / 10 ^ 14)) := Prog.mem_pure.1 e
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have snn : NonNegOrInf s := hs.1
  have dnn : NonNegOrInf d.2 := h.2.1.1
  have Ann := nonNegOrInf_add_rn M snn dnn
  have Fnn : NonNegOrInf (one_plus M (1 / 10 ^ 14)) := one_plus_nni M (by norm_num)
  rw [eq] at f ⊢
  have m := mul_low M Ann Fnn f
  have a := add_low M snn dnn m.1
  have Ff := m.2.1
  have F1 : 1 ≤ (one_plus M (1 / 10 ^ 14)).val := by
    have args := add_rn_isFin_args M (show (M.add_rn float64One (lit M (1 / 10 ^ 14))).IsFin from Ff)
    have w0 : 0 ≤ (lit M (1 / 10 ^ 14)).val := (lit_nni M (show (0 : ℝ) ≤ 1 / 10 ^ 14 by positivity)).2 args.2
    unfold one_plus
    rw [add_rn_val M (show (M.add_rn float64One (lit M (1 / 10 ^ 14))).IsFin from Ff), val_float64One]
    exact le_rn_of_le M isFloat64Unbounded_one (by linarith)
  set A := (M.add_rn s d.2).val with hA
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have A1 : (1 : ℝ) / 10 ^ 141 ≤ A := by
    refine le_trans ?_ a.2.2.2.2
    have h1 : (1 : ℝ) / 10 ^ 140 * (1 - u) ≤ s.val + d.2.val := by
      have := a.2.2.1
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 q0)
    have h2 : (1 : ℝ) / 10 ^ 141 ≤ (1 - 1 / 10 ^ 15) * (1 / 10 ^ 140 * (1 - 1 / 10 ^ 15)) := by norm_num
    refine h2.trans (mul_le_mul (by linarith) ?_ (by norm_num) q0)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have A0 : 0 ≤ A := le_trans (by positivity) A1
  refine le_trans ?_ m.2.2.2.2
  have h1 : A ≤ A * (one_plus M (1 / 10 ^ 14)).val := le_mul_of_one_le_right A0 F1
  have h2 := mul_le_mul_of_nonneg_left (A1.trans h1) q0
  have h3 : (1 : ℝ) / 10 ^ 142 ≤ (1 - u) * (1 / 10 ^ 141) := by
    have h4 : (1 : ℝ) / 10 ^ 142 ≤ (1 - 1 / 10 ^ 15) * (1 / 10 ^ 141) := by norm_num
    exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h5 : eta ≤ 1 / 10 ^ 320 := eta_small
  have h6 : (1 : ℝ) / 10 ^ 300 + 1 / 10 ^ 320 ≤ 1 / 10 ^ 142 := by
    have k1 := ten_inv (show 300 ≤ 320 by norm_num)
    have k2 : (1 : ℝ) / 10 ^ 300 + 1 / 10 ^ 300 ≤ 1 / 10 ^ 142 := by
      have k3 := ten_mul (c := 2) (a := 300) (b := 142) (d := 158) rfl (by norm_num)
      linarith
    linarith
  linarith

lemma ellipse_disc (M : ArithModel) {d : Disc} {x : ℂ} (h : Hands d x) {q : Float64Val}
    (mem : q ∈ holds.covers.Disc.ellipse M d) :
    NonNegOrInf q ∧ (q.IsFin → d.2.IsFin ∧ halfAxes x ≤ q.val ∧ 1 ≤ q.val) := by
  have c := holds.covers.Disc.ellipse.contract M h.1 h.2.1 mem
  exact ⟨c.1, fun f => ⟨(c.2 f).1, (c.2 f).2.2.1, (c.2 f).2.2.2⟩⟩

end prim

end models.cell_models
