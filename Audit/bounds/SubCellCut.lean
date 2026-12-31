import Audit.bounds.SubCellDisp

/-!
# `_sub_cell_suprema`: the named hypotheses of a label, and step 2 (what a degree misses)

Page: `second_model_suprema.md`, section `_sub_cell_suprema`, step 2.

**Named parts that are not in Lean** (hypotheses of `label_bound`):
- `Step1`: the page's step 1. Where the stored majorant is finite, the exact amplitude is analytic on the ellipse and
  its modulus there is not above the majorant. Supplier: page, step 1 (`t_bounds`, `theta_bounds`, coefficient data).
- `Step4`: the page's (4.1). At the stored nodes, the error of the computed amplitudes plus `9000 u` times their size
  is at most `0.95` of the stored `rnd_h`. Supplier: page, step 4.
- `NoLoss`: no watched operation loses a result. Supplier: the range monitor, test `check_suprema` (`:840`).
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-- `g` is, on `[-1, 1]`, the restriction of a function analytic on the closed ellipse and `≤ B` on it. -/
def Extends (g : ℝ → ℂ) (ρ B : ℝ) : Prop :=
  ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ bernsteinRegion ρ ⊆ V ∧ AnalyticOnNhd ℂ F V ∧
    (∀ z ∈ bernsteinEllipse ρ, ‖F z‖ ≤ B) ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, F x = g x

/-- Step 1 of the page, in one variable. `a c x y` is the exact amplitude of component `c`, `x` the variable that is
extended. The bound is the modulus of the stored product: the page's exception (a component with `e < 0` in the cell at
the origin, where the amplitude is 0 and the stored majorant is below 0) must not contradict the hypothesis. -/
def Step1 (a : Fin 24 → ℝ → ℝ → ℂ) (maj : Fin 24 → Fin 7 → Float64Val) (seg : Fin 24 → Float64Val) : Prop :=
  ∀ c j, (maj c j).IsFin → (seg c).IsFin → ∀ η ∈ Set.Icc (-1 : ℝ) 1,
    Extends (fun x => a c x η) (lit M (ellipses j)).val |(maj c j).val * (seg c).val|

/-- (4.1) of the page at the nodes `(ξ r, η s)`. -/
def Step4 {m n : ℕ} (a : Fin 24 → ℝ → ℝ → ℂ) (L : Label m n) (ξ : Fin m → ℝ) (η : Fin n → ℝ) : Prop :=
  ∀ p : Fin 4, (L.rndH p).IsFin → ∀ r s,
    Real.sqrt (∑ i, ‖((L.amp (comp p i)).amp r s).val - a (comp p i) (ξ r) (η s)‖ ^ 2)
      + 9000 * u * Real.sqrt (∑ i, ‖((L.amp (comp p i)).amp r s).val‖ ^ 2)
      ≤ 95 / 100 * (L.rndH p).val

/-- No watched operation of this label loses a result. -/
structure NoLoss (zt zx : Float64Val) {m n : ℕ} (L : Label m n) : Prop where
  twoT : ∀ c j, Kept (2 * ((L.maj c).t j).val)
  twoX : ∀ c j, Kept (2 * ((L.maj c).x j).val)
  geoT : ∀ c j, Kept ((M.mul_rn (lit M 2) ((L.maj c).t j)).val * (L.gT j).val)
  geoX : ∀ c j, Kept ((M.mul_rn (lit M 2) ((L.maj c).x j)).val * (L.gX j).val)
  upT : ∀ c, Kept ((L.mT c).val * (ru1 M).val)
  upX : ∀ c, Kept ((L.mX c).val * (ru1 M).val)
  segT : ∀ c, Kept ((M.mul_rn (L.mT c) (ru1 M)).val * (L.maj c).fqSeg.val)
  segX : ∀ c, Kept ((M.mul_rn (L.mX c) (ru1 M)).val * (L.maj c).ftSeg.val)
  sqT : ∀ c, Kept ((L.restT c).val * (L.restT c).val)
  sqX : ∀ c, Kept ((L.restX c).val * (L.restX c).val)
  modulus : ∀ c r s, ‖((L.amp c).amp r s).val‖ = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖((L.amp c).amp r s).val‖
  sqMod : ∀ c k, Kept ((L.md c k).val * (L.md c k).val)
  ez1 : ∀ p, Kept (zx.val * (M.add_rn (M.add_rn (L.nodeH p) (L.rndH p)) (L.fXq p)).val)
  ez2 : ∀ p, Kept (zt.val * (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn (M.add_rn (L.nodeH p) (L.rndH p))
    (L.fXq p))) (L.fXq p)) (L.fTq p)).val)
  ez3 : ∀ p, Kept ((M.add_rn (M.mul_rn zt (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn (M.add_rn (L.nodeH p)
    (L.rndH p)) (L.fXq p))) (L.fXq p)) (L.fTq p))) (L.fTq p)).val * (ru1 M).val)

/-! ## `geo` -/

lemma rho_range (j : Fin 7) : 134 / 100 ≤ (lit M (ellipses j)).val ∧ (lit M (ellipses j)).val ≤ 15 ∧
    (lit M (ellipses j)).IsFin := by
  have e : 135 / 100 ≤ ellipses j ∧ ellipses j ≤ 14 := by
    fin_cases j <;> simp [ellipses] <;> norm_num
  obtain ⟨f, v⟩ := lit_small M (x := ellipses j) (by
    rw [abs_of_nonneg (le_trans (by norm_num) e.1)]; exact e.2.trans (by norm_num))
  have r := rn_two M (x := ellipses j) (tiny (le_trans (by norm_num) e.1))
  rw [← v] at r
  have u1 := u_small
  refine ⟨?_, ?_, f⟩
  · refine le_trans ?_ r.1
    have := mul_le_mul (show (1 : ℝ) - 1 / 10 ^ 15 ≤ 1 - u by linarith) e.1 (by norm_num) one_sub_u_nonneg
    refine le_trans (by norm_num) this
  · refine r.2.trans ?_
    have := mul_le_mul (show 1 + u ≤ (1 : ℝ) + 1 / 10 ^ 15 by linarith) e.2 (le_trans (by norm_num) e.1)
      (by norm_num)
    refine this.trans (by norm_num)

/-- The exact factor `1 / ((ρ-1) ρ^n)`. -/
noncomputable def cutG (ρ : ℝ) (n : ℕ) : ℝ := 1 / ((ρ - 1) * ρ ^ n)

lemma geo_low {n : ℕ} (n0 : 4 ≤ n) (n1 : n ≤ 64) (j : Fin 7) {g : Float64Val} (h : g ∈ geo M n j)
    (gf : g.IsFin) :
    1 / 10 ^ 80 ≤ cutG (lit M (ellipses j)).val n ∧
      (1 - 20 * u) * cutG (lit M (ellipses j)).val n ≤ g.val := by
  have u0 := u_pos
  have u1 := u_small
  obtain ⟨r0, r1, rf⟩ := rho_range M j
  unfold geo at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨p, hp, rfl⟩ := h
  set ρ := (lit M (ellipses j)).val with hρ
  have nr : (n : ℝ) ≤ 64 := by exact_mod_cast n1
  have nr0 : (4 : ℝ) ≤ n := by exact_mod_cast n0
  have en : (lit M (-(n : ℝ))).IsFin ∧ (lit M (-(n : ℝ))).val = -(n : ℝ) := by
    obtain ⟨f, v⟩ := lit_small M (x := -(n : ℝ)) (by
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact nr.trans (by norm_num))
    refine ⟨f, ?_⟩
    rw [v, rn_neg, rn_of_isFloat64 M (isFloat64_natCast (by omega))]
  have pf : p.IsFin := div_rn_isFin_left M gf
  obtain ⟨-, hp2⟩ := hp
  have hp3 := (hp2 en.1 (by rw [en.2]; exact neg_ne_zero.2 (by linarith : (0 : ℝ) < n).ne') pf).2
  have pw : ρ ^ (lit M (-(n : ℝ))).val = (ρ ^ n)⁻¹ := by
    rw [en.2, Real.rpow_neg (le_trans (by norm_num) r0), Real.rpow_natCast]
  rw [← hρ, pw] at hp3
  have ρn0 : 0 < ρ ^ n := pow_pos (lt_of_lt_of_le (by norm_num) r0) _
  have ρn1 : ρ ^ n ≤ 10 ^ 76 := by
    calc ρ ^ n ≤ 15 ^ n := pow_le_pow_left₀ (le_trans (by norm_num) r0) r1 _
      _ ≤ 15 ^ 64 := pow_le_pow_right₀ (by norm_num) n1
      _ ≤ 10 ^ 76 := by norm_num
  have inv_low : 1 / 10 ^ 76 ≤ (ρ ^ n)⁻¹ := by
    rw [← one_div]; exact one_div_le_one_div_of_le ρn0 ρn1
  have inv0 : 0 < (ρ ^ n)⁻¹ := inv_pos.2 ρn0
  have pv : (1 - 5 * u) * (ρ ^ n)⁻¹ ≤ p.val ∧ p.val ≤ (1 + 5 * u) * (ρ ^ n)⁻¹ := by
    have h := hp3 (Or.inr (by
      rw [abs_of_pos inv0]
      exact normal_of_ge (le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 76 ≤ 300))) inv_low)))
    rw [abs_of_pos inv0] at h
    have := abs_le.1 h
    constructor <;> linarith [this.1, this.2]
  have one : float64One.val = 1 := val_float64One
  have d1 : 33 / 100 ≤ ρ - 1 := by linarith
  have d2 : ρ - 1 ≤ 14 := by linarith
  obtain ⟨sf, sv⟩ := sub_ok M (a := lit M (ellipses j)) (b := float64One) rf trivial (by
    rw [one, ← hρ, abs_of_nonneg (le_trans (by norm_num) d1)]; exact d2.trans (by norm_num))
  rw [one, ← hρ] at sv
  have s := rn_two M (x := ρ - 1) (tiny (le_trans (by norm_num) d1))
  rw [← sv] at s
  set d := (M.sub_rn (lit M (ellipses j)) float64One).val with hd
  have dlo : 32 / 100 ≤ d := by
    refine le_trans ?_ s.1
    have := mul_le_mul (show (1 : ℝ) - 1 / 10 ^ 15 ≤ 1 - u by linarith) d1 (by norm_num) one_sub_u_nonneg
    refine le_trans (by norm_num) this
  have d0 : 0 < d := lt_of_lt_of_le (by norm_num) dlo
  have dhi : d ≤ 15 := by
    refine s.2.trans ?_
    have := mul_le_mul (show 1 + u ≤ (1 : ℝ) + 1 / 10 ^ 15 by linarith) d2 (le_trans (by norm_num) d1)
      (by norm_num)
    exact this.trans (by norm_num)
  have G0 : cutG ρ n = (ρ ^ n)⁻¹ / (ρ - 1) := by
    unfold cutG; field_simp
  have Glow : 1 / 10 ^ 80 ≤ cutG ρ n := by
    rw [G0, le_div_iff₀ (lt_of_lt_of_le (by norm_num) d1)]
    refine le_trans ?_ inv_low
    have := mul_le_mul_of_nonneg_left d2 (show (0 : ℝ) ≤ 1 / 10 ^ 80 by positivity)
    refine this.trans (by norm_num)
  have p0 : 0 ≤ p.val := le_trans (mul_nonneg (by norm_num at u1 ⊢; linarith) inv0.le) pv.1
  have dv := div_rn_val M pf sf gf
  rw [← hd] at dv
  have quo : (1 - 7 * u) * cutG ρ n ≤ p.val / d := by
    rw [le_div_iff₀ d0]
    refine le_trans ?_ pv.1
    have h1 : cutG ρ n * d ≤ (ρ ^ n)⁻¹ * (1 + u) := by
      rw [G0, div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) d1), mul_assoc]
      exact mul_le_mul_of_nonneg_left s.2 inv0.le
    have c : 0 ≤ 1 - 7 * u := by norm_num at u1 ⊢; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 c
    have h3 : (1 - 7 * u) * (1 + u) ≤ 1 - 5 * u := by
      have : 0 ≤ u * u := mul_nonneg u0.le u0.le
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 inv0.le
    rw [mul_assoc]
    exact h2.trans (le_trans (le_of_eq (by ring)) h4)
  have big : 1 / 10 ^ 300 ≤ p.val / d := by
    refine le_trans ?_ quo
    have c : (1 : ℝ) / 2 ≤ 1 - 7 * u := by norm_num at u1 ⊢; linarith
    have := mul_le_mul c Glow (by positivity) (le_trans (by norm_num) c)
    refine le_trans ?_ this
    have h5 : (10 : ℝ) ^ 81 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    refine le_trans (one_div_le_one_div_of_le (by positivity) h5) ?_
    norm_num
  have g1 := (rn_two M big).1
  rw [← dv] at g1
  refine ⟨Glow, le_trans ?_ g1⟩
  have h := mul_le_mul_of_nonneg_left quo one_sub_u_nonneg
  refine le_trans ?_ h
  have c : 1 - 20 * u ≤ (1 - u) * (1 - 7 * u) := by
    have : 0 ≤ u * u := mul_nonneg u0.le u0.le
    linarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right c (le_trans (by positivity) Glow)

/-! ## Step 2: one component -/

lemma chebCut_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {g g' : ℝ → E}
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g x = g' x) (n : ℕ) : ChebyshevCut.chebCut n g = ChebyshevCut.chebCut n g' := by
  have c : ∀ j, ChebyshevCut.chebCoef g j = ChebyshevCut.chebCoef g' j := by
    intro j
    unfold ChebyshevCut.chebCoef
    refine congrArg _ (intervalIntegral.integral_congr fun t _ => ?_)
    rw [h _ ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩]
  funext x
  unfold ChebyshevCut.chebCut
  simp only [c]

/-- The computed `rest` of one component is not below what the degree misses. -/
lemma rest_cut {n : ℕ} (n0 : 4 ≤ n) (n1 : n ≤ 64) {maj g : Fin 7 → Float64Val} {mm seg r : Float64Val}
    (hg : ∀ j, g j ∈ geo M n j) (hm : mm ∈ minTail M maj g)
    (hr : r = M.mul_rn (M.mul_rn mm (ru1 M)) seg) (rf : r.IsFin) {f : ℝ → ℝ → ℂ}
    (s1 : ∀ j, (maj j).IsFin → seg.IsFin → ∀ η ∈ Set.Icc (-1 : ℝ) 1,
      Extends (fun x => f x η) (lit M (ellipses j)).val |(maj j).val * seg.val|)
    (two : ∀ j, Kept (2 * (maj j).val)) (kg : ∀ j, Kept ((M.mul_rn (lit M 2) (maj j)).val * (g j).val))
    (kup : Kept (mm.val * (ru1 M).val)) (kseg : Kept ((M.mul_rn mm (ru1 M)).val * seg.val))
    {η : ℝ} (hη : η ∈ Set.Icc (-1 : ℝ) 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖f x η - ChebyshevCut.chebCut n (fun t => f t η) x‖ ≤ |r.val| := by
  have u0 := u_pos
  have u1 := u_small
  subst hr
  obtain ⟨h1f, segf⟩ := mul_rn_isFin_args M rf
  obtain ⟨mmf, ruf⟩ := mul_rn_isFin_args M h1f
  obtain ⟨⟨j, hj⟩, -⟩ := hm
  replace hj : mm = M.mul_rn (M.mul_rn (lit M 2) (maj j)) (g j) := hj
  have tf : (M.mul_rn (M.mul_rn (lit M 2) (maj j)) (g j)).IsFin := by rw [← hj]; exact mmf
  obtain ⟨t2f, gf⟩ := mul_rn_isFin_args M tf
  obtain ⟨-, majf⟩ := mul_rn_isFin_args M t2f
  obtain ⟨r0, -, -⟩ := rho_range M j
  set ρ := (lit M (ellipses j)).val with hρ
  obtain ⟨Glow, gl⟩ := geo_low M n0 n1 j (hg j) gf
  rw [← hρ] at Glow gl
  set G := cutG ρ n with hG
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) Glow
  obtain ⟨V, F, Vo, Vs, Fa, Fb, Fe⟩ := s1 j majf segf η hη
  rw [← hρ] at Vs Fb
  set B := |(maj j).val * seg.val| with hB
  have ρ1 : 1 < ρ := lt_of_lt_of_le (by norm_num) r0
  have B0 : 0 ≤ B := by
    have ρ0 : 0 < ρ := lt_trans one_pos ρ1
    have A0 : bernsteinA ρ ≠ 0 := by
      have : 0 < bernsteinA ρ := by unfold bernsteinA; have := inv_pos.2 ρ0; positivity
      exact this.ne'
    have mem : ((bernsteinA ρ : ℝ) : ℂ) ∈ bernsteinEllipse ρ := by
      show (((bernsteinA ρ : ℝ) : ℂ).re / bernsteinA ρ) ^ 2 + (((bernsteinA ρ : ℝ) : ℂ).im / bernsteinB ρ) ^ 2 = 1
      rw [Complex.ofReal_re, Complex.ofReal_im, div_self A0, zero_div]; norm_num
    exact le_trans (norm_nonneg _) (Fb _ mem)
  have cut := ChebyshevCut.cut_error ρ1 B0 Vo Vs Fa Fb n hx
  have same : ChebyshevCut.chebCut n (fun t : ℝ => F (t : ℂ)) = ChebyshevCut.chebCut n (fun t => f t η) :=
    chebCut_congr Fe n
  rw [same, Fe x hx] at cut
  have e2G : 2 * B / ((ρ - 1) * ρ ^ n) = 2 * B * G := by rw [hG]; unfold cutG; ring
  rw [e2G] at cut
  refine cut.trans ?_
  -- the rounded product
  obtain ⟨-, rlo, -⟩ := roundUp_ge M
  have ru0 : 0 ≤ (ru1 M).val := le_trans (by positivity) rlo
  obtain ⟨two_f, two_v⟩ := two_lit M
  have v2 : |(M.mul_rn (lit M 2) (maj j)).val| ≥ (1 - u) * (2 * |(maj j).val|) := by
    rw [mul_rn_val M t2f, two_v]
    have := abs_rn_ge M (two j)
    rwa [abs_mul, abs_two] at this
  have g0 : 0 ≤ (g j).val := le_trans (mul_nonneg (by norm_num at u1 ⊢; linarith) G0.le) gl
  have mmv : |mm.val| ≥ (1 - u) * (|(M.mul_rn (lit M 2) (maj j)).val| * (g j).val) := by
    rw [hj, mul_rn_val M tf]
    have := abs_rn_ge M (kg j)
    rwa [abs_mul, abs_of_nonneg g0] at this
  have h1v : |(M.mul_rn mm (ru1 M)).val| ≥ (1 - u) * (|mm.val| * (ru1 M).val) := by
    rw [mul_rn_val M h1f]
    have := abs_rn_ge M kup
    rwa [abs_mul, abs_of_nonneg ru0] at this
  have rv : |(M.mul_rn (M.mul_rn mm (ru1 M)) seg).val| ≥
      (1 - u) * (|(M.mul_rn mm (ru1 M)).val| * |seg.val|) := by
    rw [mul_rn_val M rf]
    have := abs_rn_ge M kseg
    rwa [abs_mul] at this
  have c0 := one_sub_u_nonneg
  have step : (1 - u) ^ 4 * (2 * (|(maj j).val| * |seg.val|) * ((g j).val * (ru1 M).val)) ≤
      |(M.mul_rn (M.mul_rn mm (ru1 M)) seg).val| := by
    refine le_trans ?_ rv
    have a1 : (1 - u) ^ 2 * (2 * |(maj j).val| * (g j).val) ≤ |mm.val| := by
      refine le_trans ?_ mmv
      rw [pow_two, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ c0
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right v2 g0
    have a2 : (1 - u) ^ 3 * (2 * |(maj j).val| * (g j).val * (ru1 M).val) ≤ |(M.mul_rn mm (ru1 M)).val| := by
      refine le_trans ?_ h1v
      rw [pow_succ', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ c0
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right a1 ru0
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right a2 (abs_nonneg seg.val)) c0)
  refine le_trans ?_ step
  have Ble : B ≤ |(maj j).val| * |seg.val| := by rw [hB, abs_mul]
  have gr : G * (1 + 8000 * u) ≤ (g j).val * (ru1 M).val := by
    have h := mul_le_mul gl rlo (by positivity) g0
    refine le_trans ?_ h
    have c : 1 + 8000 * u ≤ (1 - 20 * u) * (1 + 9000 * u) := by
      have uu : u * u ≤ u / 10 ^ 6 := by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 6 by norm_num at u1 ⊢; linarith) u0.le
        linarith
      nlinarith
    have := mul_le_mul_of_nonneg_left c G0.le
    exact this.trans (le_of_eq (by ring))
  have p4 : 1 - 4 * u ≤ (1 - u) ^ 4 := by
    have := bernoulli_one_sub_u 4
    push_cast at this; linarith
  have one : 1 ≤ (1 - u) ^ 4 * (1 + 8000 * u) := by
    have h := mul_le_mul_of_nonneg_right p4 (show 0 ≤ 1 + 8000 * u by positivity)
    refine le_trans ?_ h
    have uu : u * u ≤ u / 10 ^ 6 := by
      have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 6 by norm_num at u1 ⊢; linarith) u0.le
      linarith
    nlinarith
  have X0 : 0 ≤ 2 * (|(maj j).val| * |seg.val|) := by positivity
  calc 2 * B * G ≤ 2 * (|(maj j).val| * |seg.val|) * G := by
        exact mul_le_mul_of_nonneg_right (by linarith) G0.le
    _ ≤ 2 * (|(maj j).val| * |seg.val|) * G * ((1 - u) ^ 4 * (1 + 8000 * u)) :=
        le_mul_of_one_le_right (mul_nonneg X0 G0.le) one
    _ = (1 - u) ^ 4 * (2 * (|(maj j).val| * |seg.val|) * (G * (1 + 8000 * u))) := by ring
    _ ≤ (1 - u) ^ 4 * (2 * (|(maj j).val| * |seg.val|) * ((g j).val * (ru1 M).val)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gr X0) (one_sub_u_pow_nonneg 4)

end bounds.second_model_suprema.SubCell
