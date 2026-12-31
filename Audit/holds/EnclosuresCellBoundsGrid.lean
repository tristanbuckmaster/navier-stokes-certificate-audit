import Audit.holds.EnclosuresCellBoundsPoint

/-!
# `holds/enclosures.py`, `HoldErrors._bounds`: the table discs of `grids`

The discs of `ellipse_fill(rho, 10, 5)`, `ellipse_boundary(rho, 28)` and `segment(4)`, `segment(8)` are of moderate
size, so that a disc which `Disc.__init__` makes from one of them is one that `param_map` takes (`Given`). What these
discs cover is in `covers.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open private isFloat64_piDouble_363 from NSOrbit.Proofs.Rnd363Main

namespace holds.enclosures.boundsproof

open holds.covers (Hands flit fadd fsub fmul fdiv le_big halfAxisA halfAxisB)
open holds.covers.param_map (Given)
open models.cell_models.prim

/-- A table disc before line 453: finite, radius in `[0, 20]`, modulus of the centre at most 20. -/
def Small (d : Disc) : Prop :=
  ComplexF.IsFin d.1 ∧ d.2.IsFin ∧ 0 ≤ d.2.val ∧ d.2.val ≤ 20 ∧ ‖ComplexF.val d.1‖ ≤ 20

/-- **Line 453**: a small table disc becomes `Given`, and holds every point within its radius. -/
lemma given_of_small (M : ArithModel) {c d : Disc} (h : Small c)
    (mem : (d, false) ∈ holds.covers.Disc.__init__ M c.1 c.2) :
    Given d ∧ ∀ x : ℂ, MidRad.Encloses c x → MidRad.Encloses d x := by
  obtain ⟨cf, rf, r0, r20, c20⟩ := h
  obtain ⟨g, -, H⟩ := init_spec M cf rf r0 r20 c20 mem
  exact ⟨g, fun x e => (H x (e.2.2 rf).2).2.1⟩

/-! ## Rounded operations on moderate numbers -/

/-- Finite, with a value in `[lo, hi]`. -/
def In (o : Float64Val) (lo hi : ℝ) : Prop := o.IsFin ∧ lo ≤ o.val ∧ o.val ≤ hi

lemma rn_near (M : ArithModel) {x : ℝ} (h : |x| ≤ 1000) : |M.rn x - x| ≤ 1 / 1000 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have h1 := abs_rn_sub_le M x
  have h2 : u * |x| ≤ 1 / 10 ^ 15 * 1000 := mul_le_mul hu1 h (abs_nonneg _) (by norm_num)
  have h3 : etaMin ≤ 1 / 10 ^ 6 := by
    unfold etaMin
    exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1074 : ℤ) ≤ -20)) (by norm_num [zpow_neg])
  linarith

private lemma big {x : ℝ} (h : |x| ≤ 1000) : |x| ≤ (2 : ℝ) ^ (1000 : ℤ) := le_big (h.trans (by norm_num))

lemma in_of_rn (M : ArithModel) {o : Float64Val} {x lo hi : ℝ} (h : o.IsFin ∧ o.val = M.rn x) (hx : |x| ≤ 1000)
    (l : lo ≤ x - 1 / 1000) (r : x + 1 / 1000 ≤ hi) : In o lo hi := by
  have := abs_le.1 (rn_near M hx)
  exact ⟨h.1, by rw [h.2]; linarith, by rw [h.2]; linarith⟩

lemma in_lit (M : ArithModel) {x lo hi : ℝ} (hx : |x| ≤ 1000) (l : lo ≤ x - 1 / 1000) (r : x + 1 / 1000 ≤ hi) :
    In (lit M x) lo hi := in_of_rn M (flit M (big hx)) hx l r

lemma in_add (M : ArithModel) {a b : Float64Val} {a0 a1 b0 b1 lo hi : ℝ} (ha : In a a0 a1) (hb : In b b0 b1)
    (s0 : -1000 ≤ a0 + b0) (s1 : a1 + b1 ≤ 1000) (l : lo ≤ a0 + b0 - 1 / 1000) (r : a1 + b1 + 1 / 1000 ≤ hi) :
    In (M.add_rn a b) lo hi := by
  have h : |a.val + b.val| ≤ 1000 := by
    rw [abs_le]; constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  exact in_of_rn M (fadd M ha.1 hb.1 (big h)) h (by linarith [ha.2.1, hb.2.1]) (by linarith [ha.2.2, hb.2.2])

lemma in_sub (M : ArithModel) {a b : Float64Val} {a0 a1 b0 b1 lo hi : ℝ} (ha : In a a0 a1) (hb : In b b0 b1)
    (s0 : -1000 ≤ a0 - b1) (s1 : a1 - b0 ≤ 1000) (l : lo ≤ a0 - b1 - 1 / 1000) (r : a1 - b0 + 1 / 1000 ≤ hi) :
    In (M.sub_rn a b) lo hi := by
  have h : |a.val - b.val| ≤ 1000 := by
    rw [abs_le]; constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  exact in_of_rn M (fsub M ha.1 hb.1 (big h)) h (by linarith [ha.2.1, hb.2.2]) (by linarith [ha.2.2, hb.2.1])

lemma in_mul (M : ArithModel) {a b : Float64Val} {a0 a1 b0 b1 lo hi : ℝ} (ha : In a a0 a1) (hb : In b b0 b1)
    (a00 : 0 ≤ a0) (b00 : 0 ≤ b0) (s1 : a1 * b1 ≤ 1000) (l : lo ≤ a0 * b0 - 1 / 1000)
    (r : a1 * b1 + 1 / 1000 ≤ hi) : In (M.mul_rn a b) lo hi := by
  have h0 : a0 * b0 ≤ a.val * b.val := mul_le_mul ha.2.1 hb.2.1 b00 (a00.trans ha.2.1)
  have h1 : a.val * b.val ≤ a1 * b1 :=
    mul_le_mul ha.2.2 hb.2.2 (b00.trans hb.2.1) (a00.trans (ha.2.1.trans ha.2.2))
  have h : |a.val * b.val| ≤ 1000 := by
    rw [abs_of_nonneg ((mul_nonneg a00 b00).trans h0)]; exact h1.trans s1
  exact in_of_rn M (fmul M ha.1 hb.1 (big h)) h (by linarith) (by linarith)

lemma in_div (M : ArithModel) {a b : Float64Val} {a0 a1 b0 b1 lo hi : ℝ} (ha : In a a0 a1) (hb : In b b0 b1)
    (a00 : 0 ≤ a0) (b00 : 0 < b0) (s1 : a1 / b0 ≤ 1000) (l : lo ≤ a0 / b1 - 1 / 1000)
    (r : a1 / b0 + 1 / 1000 ≤ hi) : In (M.div_rn a b) lo hi := by
  have bpos : 0 < b.val := b00.trans_le hb.2.1
  have h0 : a0 / b1 ≤ a.val / b.val := div_le_div₀ (a00.trans ha.2.1) ha.2.1 bpos hb.2.2
  have h1 : a.val / b.val ≤ a1 / b0 := div_le_div₀ (a00.trans (ha.2.1.trans ha.2.2)) ha.2.2 b00 hb.2.1
  have h : |a.val / b.val| ≤ 1000 := by
    rw [abs_of_nonneg (div_nonneg (a00.trans ha.2.1) bpos.le)]; exact h1.trans s1
  exact in_of_rn M (fdiv M ha.1 hb.1 bpos.ne' (big h)) h (by linarith) (by linarith)

lemma in_one : In float64One 1 1 := ⟨isFin_float64One, by rw [val_float64One], by rw [val_float64One]⟩
lemma in_two : In float64Two 2 2 := ⟨isFin_float64Two, by rw [val_float64Two], by rw [val_float64Two]⟩

lemma norm_le20 {z : ComplexF} {a b : ℝ} (ha : |z.1.val| ≤ a) (hb : |z.2.val| ≤ b) (h : a ^ 2 + b ^ 2 ≤ 400) :
    ‖ComplexF.val z‖ ≤ 20 := by
  have a0 : 0 ≤ a := (abs_nonneg _).trans ha
  have b0 : 0 ≤ b := (abs_nonneg _).trans hb
  have h1 := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h1 h2
  have e : ‖ComplexF.val z‖ ^ 2 = z.1.val ^ 2 + z.2.val ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change z.1.val * z.1.val + z.2.val * z.2.val = _
    ring
  nlinarith [norm_nonneg (ComplexF.val z)]

/-! ## The three kinds of table discs -/

lemma segment_small (M : ArithModel) {n : ℕ} (hn : n = 4 ∨ n = 8) (k : Fin n) : Small (holds.covers.segment M n k) := by
  have nlo : (4 : ℝ) ≤ n := by rcases hn with rfl | rfl <;> norm_num
  have nhi : (n : ℝ) ≤ 8 := by rcases hn with rfl | rfl <;> norm_num
  have khi : ((k.val : ℕ) : ℝ) ≤ 7 := by
    have : k.val ≤ 7 := by
      have := k.isLt
      rcases hn with rfl | rfl <;> omega
    exact_mod_cast this
  have k0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
  have big1 : ∀ x : ℝ, 0 ≤ x → x ≤ 100 → |x| ≤ 1000 := fun x h0 h1 => by
    rw [abs_of_nonneg h0]; linarith
  have K : In (lit M (k.val : ℝ)) 0 8 := by
    have h := flit M (x := (k.val : ℝ)) (big (big1 _ k0 (by linarith)))
    have hk : M.rn (k.val : ℝ) = k.val :=
      rn_of_isFloat64 M (isFloat64_natCast (by have := k.isLt; rcases hn with rfl | rfl <;> omega))
    exact ⟨h.1, by rw [h.2, hk]; exact k0, by rw [h.2, hk]; linarith⟩
  have half : In (lit M (1 / 2)) (49 / 100) (51 / 100) :=
    in_lit M (big1 _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have N : In (lit M (n : ℝ)) (39 / 10) 9 :=
    in_lit M (big1 _ (Nat.cast_nonneg _) (by linarith)) (by linarith) (by linarith)
  have s1 : In (M.add_rn (lit M (k.val : ℝ)) (lit M (1 / 2))) 0 9 :=
    in_add M K half (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s2a := in_mul M s1 in_two (lo := -1) (hi := 19) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s2 : In (M.mul_rn (M.add_rn (lit M (k.val : ℝ)) (lit M (1 / 2))) float64Two) 0 19 := by
    refine ⟨s2a.1, ?_, s2a.2.2⟩
    have h := fmul M s1.1 in_two.1 (big (by
      rw [val_float64Two, abs_of_nonneg (mul_nonneg s1.2.1 zero_le_two)]; linarith [s1.2.2]))
    rw [h.2, val_float64Two]
    exact rn_nonneg M (mul_nonneg s1.2.1 zero_le_two)
  have s3 := in_div M s2 N (lo := -1) (hi := 5) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s4 := in_sub M s3 in_one (lo := -3) (hi := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : In (lit M (1 / 10 ^ 12)) (-1 / 100) (1 / 100) :=
    in_lit M (by rw [abs_of_nonneg (by positivity)]; norm_num) (by norm_num) (by norm_num)
  have e0 : 0 ≤ (lit M (1 / 10 ^ 12)).val := by
    rw [(flit M (x := 1 / 10 ^ 12) (big (by rw [abs_of_nonneg (by positivity)]; norm_num))).2]
    exact rn_nonneg M (by positivity)
  have r1 := in_add M in_one (b0 := 0) (b1 := 1 / 100) ⟨e.1, e0, e.2.2⟩ (lo := 9 / 10) (hi := 11 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r2 := in_div M r1 N (lo := 0) (hi := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨⟨s4.1, isFin_float64Zero⟩, r2.1, r2.2.1, r2.2.2.trans (by norm_num), ?_⟩
  refine norm_le20 (a := 6) (b := 0) (abs_le.2 ⟨le_trans (by norm_num) s4.2.1, s4.2.2⟩) ?_ (by norm_num)
  change |float64Zero.val| ≤ 0
  rw [val_float64Zero, abs_zero]

/-- The half axes as held, for the parameters of line 274. -/
lemma axes_in (M : ArithModel) {rho : Float64Val} (h : In rho (3 / 2) 15) :
    In (halfAxisA M rho) (3 / 5) (41 / 5) ∧ In (halfAxisB M rho) (3 / 10) 8 := by
  have q := in_div M in_one h (lo := 0) (hi := 7 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have s := in_add M h q (lo := 14 / 10) (hi := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := in_sub M h q (lo := 7 / 10) (hi := 151 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨in_div M s in_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    in_div M d in_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

lemma natIn (M : ArithModel) {n : ℕ} {m : ℕ} (hn : n ≤ m) (hm : m ≤ 100) :
    In (lit M (n : ℝ)) 0 m := by
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn
  have m100 : (m : ℝ) ≤ 100 := by exact_mod_cast hm
  have h := flit M (x := (n : ℝ)) (big (by rw [abs_of_nonneg n0]; linarith))
  have e : M.rn (n : ℝ) = n := rn_of_isFloat64 M (isFloat64_natCast (by omega))
  exact ⟨h.1, by rw [h.2, e]; exact n0, by rw [h.2, e]; exact hnm⟩

lemma fill_small (M : ArithModel) {rho : Float64Val} (h : In rho (3 / 2) 15) {out : List Disc}
    (mem : out ∈ holds.covers.ellipse_fill M rho 10 5) : ∀ d ∈ out, Small d := by
  intro d hd
  obtain ⟨A, B⟩ := axes_in M h
  have half : In (lit M (1 / 2)) (49 / 100) (51 / 100) :=
    in_lit M (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num) (by norm_num)
  have ten : In (lit M ((10 : ℕ) : ℝ)) (99 / 10) (101 / 10) :=
    in_lit M (by norm_num) (by norm_num) (by norm_num)
  have five : In (lit M ((5 : ℕ) : ℝ)) (49 / 10) (51 / 10) :=
    in_lit M (by norm_num) (by norm_num) (by norm_num)
  -- the radius
  have hx : In (holds.covers.ellipse_fill.half_x M rho 10) (1 / 20) (84 / 100) :=
    in_div M A ten (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hy1 := in_div M B five (lo := 1 / 20) (hi := 17 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hy : In (holds.covers.ellipse_fill.half_y M rho 5) (1 / 50) (86 / 100) :=
    in_div M hy1 in_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold holds.covers.ellipse_fill at mem
  obtain ⟨hh, hmem, e⟩ := Prog.mem_bind.1 mem
  rw [Prog.mem_pure] at e
  subst e
  obtain ⟨j, hj, hd'⟩ := List.mem_flatMap.1 hd
  obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 hd'
  rw [List.mem_range] at hi hj
  split_ifs at e
  have ed := (Option.some.inj e).symm
  subst ed
  have hH : In hh (1 / 30) (3 / 2) := by
    set X := (holds.covers.ellipse_fill.half_x M rho 10).val with hX
    set Y := (holds.covers.ellipse_fill.half_y M rho 5).val with hY
    set s := Real.sqrt (X ^ 2 + Y ^ 2) with hs
    have slo : (1 : ℝ) / 20 ≤ s := by
      refine Real.le_sqrt_of_sq_le ?_
      have := pow_le_pow_left₀ (by norm_num) hx.2.1 2
      nlinarith [sq_nonneg Y]
    have shi : s ≤ 13 / 10 := by
      rw [hs, Real.sqrt_le_left (by norm_num)]
      have h1 := pow_le_pow_left₀ (le_trans (by norm_num) hx.2.1) hx.2.2 2
      have h2 := pow_le_pow_left₀ (le_trans (by norm_num) hy.2.1) hy.2.2 2
      nlinarith
    have s0 : 0 ≤ s := Real.sqrt_nonneg _
    have r := hmem ⟨hx.1, hy.1⟩ (Or.inr (by
        rw [abs_of_nonneg s0]
        exact le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -10))
          (by norm_num [zpow_neg])) slo)) (by
        rw [abs_of_nonneg s0]
        have h1 : (4 : ℝ) ≤ omegaMax := le_trans (show (4 : ℝ) ≤ 2 ^ (2 : ℤ) by norm_num)
          (two_zpow_le_omegaMax (by norm_num))
        linarith)
    rw [abs_of_nonneg s0] at r
    have us : 2 * u * s ≤ 1 / 1000 * (13 / 10) :=
      mul_le_mul (by have : u ≤ 1 / 10 ^ 15 := u_le; linarith) shi s0 (by norm_num)
    have := abs_le.1 r.2
    exact ⟨r.1, by linarith, by linarith⟩
  have e12 : In (lit M (1 / 10 ^ 12)) (-1 / 100) (1 / 100) :=
    in_lit M (by rw [abs_of_nonneg (by positivity)]; norm_num) (by norm_num) (by norm_num)
  have k := in_add M in_one e12 (lo := 9 / 10) (hi := 11 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have R := in_mul M hH k (lo := 0) (hi := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- the centre
  have I := natIn M (n := i) (m := 9) (by omega) (by omega)
  have J := natIn M (n := j) (m := 4) (by omega) (by omega)
  have c1 := in_add M I half (lo := 0) (hi := 96 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2 := in_mul M c1 in_two (lo := -1 / 100) (hi := 193 / 10) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have c2' : In (M.mul_rn (M.add_rn (lit M (i : ℝ)) (lit M (1 / 2))) float64Two) 0 (193 / 10) := by
    refine ⟨c2.1, ?_, c2.2.2⟩
    have h := fmul M c1.1 in_two.1 (big (by
      rw [val_float64Two, abs_of_nonneg (mul_nonneg c1.2.1 zero_le_two)]; linarith [c1.2.2]))
    rw [h.2, val_float64Two]
    exact rn_nonneg M (mul_nonneg c1.2.1 zero_le_two)
  have c3 := in_mul M c2' A (lo := -1) (hi := 159) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c3' : In (M.mul_rn (M.mul_rn (M.add_rn (lit M (i : ℝ)) (lit M (1 / 2))) float64Two) (halfAxisA M rho))
      0 159 := by
    refine ⟨c3.1, ?_, c3.2.2⟩
    have A0 : 0 ≤ (halfAxisA M rho).val := le_trans (by norm_num) A.2.1
    have h := fmul M c2'.1 A.1 (big (by
      rw [abs_of_nonneg (mul_nonneg c2'.2.1 A0)]
      exact (mul_le_mul c2'.2.2 A.2.2 A0 (by norm_num)).trans (by norm_num)))
    rw [h.2]
    exact rn_nonneg M (mul_nonneg c2'.2.1 A0)
  have c4 := in_div M c3' ten (lo := -1) (hi := 161 / 10) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have c4' : In (M.div_rn (M.mul_rn (M.mul_rn (M.add_rn (lit M (i : ℝ)) (lit M (1 / 2))) float64Two)
      (halfAxisA M rho)) (lit M ((10 : ℕ) : ℝ))) 0 (161 / 10) := by
    refine ⟨c4.1, ?_, c4.2.2⟩
    have t0 : 0 < (lit M ((10 : ℕ) : ℝ)).val := lt_of_lt_of_le (by norm_num) ten.2.1
    have h := fdiv M c3'.1 ten.1 t0.ne' (big (by
      rw [abs_of_nonneg (div_nonneg c3'.2.1 t0.le)]
      exact (div_le_div₀ (by norm_num) c3'.2.2 (by norm_num) ten.2.1).trans (by norm_num)))
    rw [h.2]
    exact rn_nonneg M (div_nonneg c3'.2.1 t0.le)
  have re := in_sub M c4' A (lo := -163 / 10) (hi := 163 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have d1 := in_add M J half (lo := 0) (hi := 46 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d2 := in_mul M d1 B (lo := -1) (hi := 37) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d2' : In (M.mul_rn (M.add_rn (lit M (j : ℝ)) (lit M (1 / 2))) (halfAxisB M rho)) 0 37 := by
    refine ⟨d2.1, ?_, d2.2.2⟩
    have B0 : 0 ≤ (halfAxisB M rho).val := le_trans (by norm_num) B.2.1
    have h := fmul M d1.1 B.1 (big (by
      rw [abs_of_nonneg (mul_nonneg d1.2.1 B0)]
      exact (mul_le_mul d1.2.2 B.2.2 B0 (by norm_num)).trans (by norm_num)))
    rw [h.2]
    exact rn_nonneg M (mul_nonneg d1.2.1 B0)
  have im := in_div M d2' five (lo := -9) (hi := 9) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨re.1, im.1⟩, R.1, R.2.1, R.2.2.trans (by norm_num), ?_⟩
  refine norm_le20 (a := 163 / 10) (b := 9) (abs_le.2 ⟨le_trans (by norm_num) re.2.1, re.2.2⟩)
    (abs_le.2 ⟨im.2.1, im.2.2⟩) (by norm_num)

/-- A value of `np.cos` or `np.sin` at an angle in `[0, π]`. -/
lemma trig_in {f x : Float64Val} {y : ℝ} (mem : f ∈ Lib.approx (x.IsFin ∧ 0 ≤ x.val ∧ x.val ≤ Real.pi) u
    (4 / 10 ^ 6) y) (ok : x.IsFin ∧ 0 ≤ x.val ∧ x.val ≤ Real.pi) (hy : |y| ≤ 1) : In f (-11 / 10) (11 / 10) := by
  have om : (2 : ℝ) ≤ omegaMax := le_trans (show (2 : ℝ) ≤ 2 ^ (1 : ℤ) by norm_num)
    (two_zpow_le_omegaMax (by norm_num))
  have h := mem ok (by linarith)
  have h1 : u * |y| ≤ 1 / 1000 * 1 :=
    mul_le_mul (by have : u ≤ 1 / 10 ^ 15 := u_le; linarith) hy (abs_nonneg _) (by norm_num)
  have h2 := abs_le.1 h.2
  have h3 := abs_le.1 hy
  have e : (4 : ℝ) / 10 ^ 6 ≤ 1 / 1000 := by norm_num
  exact ⟨h.1, by linarith, by linarith⟩

lemma boundary_small (M : ArithModel) {rho : Float64Val} (h : In rho (3 / 2) 15) {out : Fin 28 → Disc}
    (mem : out ∈ holds.covers.ellipse_boundary M rho 28) : ∀ k, Small (out k) := by
  intro k
  obtain ⟨A, B⟩ := axes_in M h
  have hk := Prog.mem_each.1 mem k
  obtain ⟨c, hc, hk⟩ := Prog.mem_bind.1 hk
  obtain ⟨s, hs, hk⟩ := Prog.mem_bind.1 hk
  rw [Prog.mem_pure] at hk
  rw [hk]
  have pib : 314 / 100 ≤ NSOrbit.Rnd4c.piDouble ∧ NSOrbit.Rnd4c.piDouble ≤ 31416 / 10000 := by
    unfold NSOrbit.Rnd4c.piDouble; constructor <;> norm_num
  have pf : (lit M NSOrbit.Rnd4c.piDouble).IsFin ∧ (lit M NSOrbit.Rnd4c.piDouble).val = NSOrbit.Rnd4c.piDouble := by
    have h := flit M (x := NSOrbit.Rnd4c.piDouble) (big (by
      rw [abs_of_nonneg (le_trans (by norm_num) pib.1)]; exact le_trans pib.2 (by norm_num)))
    exact ⟨h.1, h.2.trans (rn_of_isFloat64 M isFloat64_piDouble_363)⟩
  have P : In (lit M NSOrbit.Rnd4c.piDouble) (314 / 100) (31416 / 10000) :=
    ⟨pf.1, by rw [pf.2]; exact pib.1, by rw [pf.2]; exact pib.2⟩
  have half : In (lit M (1 / 2)) (49 / 100) (51 / 100) :=
    in_lit M (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num) (by norm_num)
  have N : In (lit M ((28 : ℕ) : ℝ)) (279 / 10) (281 / 10) := in_lit M (by norm_num) (by norm_num) (by norm_num)
  -- the angle
  have th : (holds.covers.ellipse_boundary.theta M 28 k.val).IsFin ∧
      0 ≤ (holds.covers.ellipse_boundary.theta M 28 k.val).val ∧
      (holds.covers.ellipse_boundary.theta M 28 k.val).val ≤ Real.pi := by
    have I := natIn M (n := k.val) (m := 27) (by have := k.isLt; omega) (by omega)
    have t1 := in_add M I half (lo := 0) (hi := 28) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t2 := in_mul M t1 P (lo := -1) (hi := 89) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have P0 : 0 ≤ (lit M NSOrbit.Rnd4c.piDouble).val := le_trans (by norm_num) P.2.1
    have p0 : 0 ≤ (M.add_rn (lit M (k.val : ℝ)) (lit M (1 / 2))).val *
        (lit M NSOrbit.Rnd4c.piDouble).val := mul_nonneg t1.2.1 P0
    have e2 := fmul M t1.1 P.1 (big (by
      rw [abs_of_nonneg p0]
      exact (mul_le_mul t1.2.2 P.2.2 P0 (by norm_num)).trans (by norm_num)))
    have t2' : In (M.mul_rn (M.add_rn (lit M (k.val : ℝ)) (lit M (1 / 2))) (lit M NSOrbit.Rnd4c.piDouble))
        0 89 := ⟨t2.1, by rw [e2.2]; exact rn_nonneg M p0, t2.2.2⟩
    have N0 : 0 < (lit M ((28 : ℕ) : ℝ)).val := lt_of_lt_of_le (by norm_num) N.2.1
    have q0 := div_nonneg t2'.2.1 N0.le
    have qhi : (M.mul_rn (M.add_rn (lit M (k.val : ℝ)) (lit M (1 / 2))) (lit M NSOrbit.Rnd4c.piDouble)).val
        / (lit M ((28 : ℕ) : ℝ)).val ≤ 4 :=
      (div_le_div₀ (by norm_num) t2'.2.2 (by norm_num) N.2.1).trans (by norm_num)
    have e3 := fdiv M t2'.1 N.1 N0.ne' (big (by rw [abs_of_nonneg q0]; linarith))
    refine ⟨e3.1, by unfold holds.covers.ellipse_boundary.theta; rw [e3.2]; exact rn_nonneg M q0, ?_⟩
    have I2 : (lit M (k.val : ℝ)).val = k.val := by
      have h := flit M (x := (k.val : ℝ)) (big (by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        have : (k.val : ℝ) ≤ 28 := by exact_mod_cast k.isLt.le
        linarith))
      exact h.2.trans (rn_of_isFloat64 M (isFloat64_natCast (by have := k.isLt; omega)))
    have N2 : (lit M ((28 : ℕ) : ℝ)).val = 28 := by
      have h := flit M (x := ((28 : ℕ) : ℝ)) (big (by norm_num))
      exact (h.2.trans (rn_of_isFloat64 M (isFloat64_natCast (by norm_num)))).trans (by norm_num)
    have khi : (k.val : ℝ) ≤ 27 := by
      have : k.val ≤ 27 := by have := k.isLt; omega
      exact_mod_cast this
    have H2 : (lit M (1 / 2)).val = 1 / 2 := by
      have h := flit M (x := (1 / 2 : ℝ)) (big (by rw [abs_of_nonneg (by norm_num)]; norm_num))
      exact h.2.trans (rn_of_isFloat64 M isFloat64_half)
    have s1 := fadd M I.1 half.1 (big (by
      rw [I2, H2, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num))]; linarith))
    rw [I2, H2] at s1
    have s1v : (M.add_rn (lit M (k.val : ℝ)) (lit M (1 / 2))).val ≤ 2751 / 100 := by
      rw [s1.2]
      have h := abs_le.1 (rn_near M (x := (k.val : ℝ) + 1 / 2) (by
        rw [abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num))]; linarith))
      linarith
    have m2 : (M.mul_rn (M.add_rn (lit M (k.val : ℝ)) (lit M (1 / 2))) (lit M NSOrbit.Rnd4c.piDouble)).val
        ≤ 87 := by
      rw [e2.2]
      have h1 := mul_le_mul s1v P.2.2 P0 (by norm_num)
      have h := abs_le.1 (rn_near M (x := (M.add_rn (lit M (k.val : ℝ)) (lit M (1 / 2))).val *
        (lit M NSOrbit.Rnd4c.piDouble).val) (by rw [abs_of_nonneg p0]; exact h1.trans (by norm_num)))
      linarith
    unfold holds.covers.ellipse_boundary.theta
    rw [e3.2]
    have h1 : (M.mul_rn (M.add_rn (lit M (k.val : ℝ)) (lit M (1 / 2))) (lit M NSOrbit.Rnd4c.piDouble)).val
        / (lit M ((28 : ℕ) : ℝ)).val ≤ 87 / 28 := by
      rw [N2]; exact div_le_div_of_nonneg_right m2 (by norm_num)
    have h := abs_le.1 (rn_near M (x := (M.mul_rn (M.add_rn (lit M (k.val : ℝ)) (lit M (1 / 2)))
      (lit M NSOrbit.Rnd4c.piDouble)).val / (lit M ((28 : ℕ) : ℝ)).val) (by rw [abs_of_nonneg q0]; linarith))
    have pi3 : (314 : ℝ) / 100 ≤ Real.pi := by have := Real.pi_gt_d2; linarith
    linarith
  have C := trig_in hc th (Real.abs_cos_le_one _)
  have S := trig_in hs th (Real.abs_sin_le_one _)
  have Ab : |(halfAxisA M rho).val| ≤ 41 / 5 := abs_le.2 ⟨le_trans (by norm_num) A.2.1, A.2.2⟩
  have Bb : |(halfAxisB M rho).val| ≤ 8 := abs_le.2 ⟨le_trans (by norm_num) B.2.1, B.2.2⟩
  have prod : ∀ {a t : Float64Val} {K : ℝ}, a.IsFin → |a.val| ≤ K → K ≤ 41 / 5 → In t (-11 / 10) (11 / 10) →
      (M.mul_rn a t).IsFin ∧ |(M.mul_rn a t).val| ≤ K * (11 / 10) + 1 / 1000 := by
    intro a t K af ak K8 ht
    have tb : |t.val| ≤ 11 / 10 := abs_le.2 ⟨le_trans (by norm_num) ht.2.1, ht.2.2⟩
    have K0 : 0 ≤ K := (abs_nonneg _).trans ak
    have p : |a.val * t.val| ≤ K * (11 / 10) := by
      rw [abs_mul]; exact mul_le_mul ak tb (abs_nonneg _) K0
    have p' : |a.val * t.val| ≤ 1000 := p.trans (by linarith)
    have e := fmul M af ht.1 (big p')
    refine ⟨e.1, ?_⟩
    rw [e.2]
    have := rn_near M p'
    have := abs_sub_abs_le_abs_sub (M.rn (a.val * t.val)) (a.val * t.val)
    linarith
  have re := prod A.1 Ab le_rfl C
  have im := prod B.1 Bb (by norm_num) S
  -- the radius
  have A0 : In (halfAxisA M rho) (3 / 5) (41 / 5) := A
  have r1 := in_mul M A0 P (lo := 1) (hi := 26) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have r2 := in_div M r1 N (lo := 1 / 50) (hi := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have r3 := in_div M r2 in_two (lo := 1 / 200) (hi := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have e12 : In (lit M (1 / 10 ^ 12)) (-1 / 100) (1 / 100) :=
    in_lit M (by rw [abs_of_nonneg (by positivity)]; norm_num) (by norm_num) (by norm_num)
  have kk := in_add M in_one e12 (lo := 9 / 10) (hi := 11 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have R := in_mul M r3 kk (lo := 0) (hi := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨re.1, im.1⟩, R.1, R.2.1, R.2.2.trans (by norm_num), ?_⟩
  exact norm_le20 (a := 10) (b := 10) (re.2.trans (by norm_num)) (im.2.trans (by norm_num)) (by norm_num)

end holds.enclosures.boundsproof
