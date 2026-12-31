import Audit.bounds.SubCellSpeedCut

/-!
# `_sub_cell_suprema`, step 10: `w2`, `c_frame`, `tail_y1`, `tail_y2`

`w2` (line 677) is not below `t (1-t)²` on the sub-cell (`w2_low`). `tail_y2` is not below what the degree misses of the
frame (`tailY2_low` with `frame_cut` of the next file); `tail_y1` is only needed as a number `≥ 0`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-! ## `w2` -/

/-- `x ** 2` of a number of modulus at most 2, by Python or NumPy (`Assumptions.md`, L7 and L10): finite, and up to
`4 u`. -/
def pySquare (x : Float64Val) : Prog Float64Val := Prog.any fun r =>
  x.IsFin → |x.val| ≤ 2 → r.IsFin ∧ (Kept (x.val ^ 2) → |r.val - x.val ^ 2| ≤ 4 * u * x.val ^ 2)

/-- `t * (1 - t) ** 2`. -/
noncomputable def cubic (t : Float64Val) : Prog Float64Val := do
  let q ← pySquare (M.sub_rn float64One t)
  pure (M.mul_rn t q)

/-- `sub_max(lambda t: t * (1 - t) ** 2, 1 / 3.)`, lines 671-677, for one sub-cell. -/
noncomputable def w2 (ta tb : Float64Val) : Prog Float64Val := do
  let ga ← cubic M ta
  let gb ← cubic M tb
  let gc ← cubic M (lit M (1 / 3))
  pure (M.mul_rn (pyMax (pyMax ga gb)
    (open Classical in if ta.val < (lit M (1 / 3)).val ∧ (lit M (1 / 3)).val < tb.val then gc else float64Zero))
    (ru1 M))

lemma pyMax_spec {x y : Float64Val} (xf : x.IsFin) (yf : y.IsFin) :
    (pyMax x y).IsFin ∧ x.val ≤ (pyMax x y).val ∧ y.val ≤ (pyMax x y).val := by
  obtain ⟨p, hp, ex⟩ := exists_finite_of_isFin xf
  obtain ⟨q, hq, ey⟩ := exists_finite_of_isFin yf
  unfold pyMax
  split_ifs with h
  · refine ⟨yf, ?_, le_rfl⟩
    rw [ex, ey] at h ⊢
    exact le_of_lt h
  · refine ⟨xf, le_rfl, ?_⟩
    rw [ex, ey] at h ⊢
    exact not_lt.1 h

lemma kept_big {x : ℝ} (h : 1 / 10 ^ 300 ≤ x) : Kept x := Or.inr ((normal_of_ge h).trans (le_abs_self x))

lemma small300 {x : ℝ} {k : ℕ} (hk : k ≤ 300) (h : 1 / 10 ^ k ≤ x) : 1 / 10 ^ 300 ≤ x :=
  (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)).trans h

/-- One value of `cubic`. -/
private lemma cubic_low {t r : Float64Val} (h : r ∈ cubic M t) (tf : t.IsFin) (t0 : 0 ≤ t.val) (t1 : t.val ≤ 1) :
    r.IsFin ∧ (1 / 10 ^ 22 ≤ t.val * (1 - t.val) ^ 2 → (1 - 8 * u) * (t.val * (1 - t.val) ^ 2) ≤ r.val) := by
  have u0 := u_pos
  have u1 := u_le16
  have c0 := one_sub_u_nonneg
  unfold cubic at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨sf, sv⟩ := sub_ok M (a := float64One) (b := t) trivial tf (by
    rw [val_float64One, abs_of_nonneg (by linarith)]
    exact le_trans (by linarith : 1 - t.val ≤ 2) (by norm_num))
  rw [val_float64One] at sv
  have s0 : 0 ≤ (M.sub_rn float64One t).val := by rw [sv]; exact rn_nonneg M (by linarith)
  have s1 : (M.sub_rn float64One t).val ≤ 1 := by
    rw [sv]; exact rn_le_of_le M isFloat64Unbounded_one (by linarith)
  obtain ⟨qf, qv⟩ := hq sf (by rw [abs_of_nonneg s0]; linarith)
  have pf : (M.mul_rn t q).IsFin := by
    refine (mul_rn_isFin_iff M).2 ⟨tf, qf, abs_rn_le_omegaMax M ?_⟩
    rw [abs_mul, abs_of_nonneg t0]
    refine (mul_le_of_le_one_left (abs_nonneg _) t1).trans ?_
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin qf
    rw [ey]
    exact hy.2
  refine ⟨pf, fun big => ?_⟩
  have sl : (1 - u) * (1 - t.val) ≤ (M.sub_rn float64One t).val := by
    have h := rn_add_ge M (a := 1) (b := -t.val) isFloat64Unbounded_one (unbounded_neg (isFloat64Unbounded_val tf))
      (by linarith)
    rw [sv, sub_eq_add_neg]; exact h
  set s := (M.sub_rn float64One t).val
  set X := (1 - t.val) ^ 2 with hX
  have X0 : 0 ≤ X := sq_nonneg _
  have big1 : 1 / 10 ^ 22 ≤ X := big.trans (mul_le_of_le_one_left X0 t1)
  have s2 : (1 - u) ^ 2 * X ≤ s ^ 2 := by
    rw [hX, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg c0 (by linarith)) sl 2
  have half : (1 : ℝ) / 2 ≤ (1 - u) ^ 2 := by norm_num at u1; nlinarith
  have big2 : 1 / 10 ^ 23 ≤ s ^ 2 := by
    refine le_trans ?_ ((mul_le_mul half big1 (by positivity) (sq_nonneg _)).trans s2)
    norm_num
  have ql := (abs_le.1 (qv (kept_big (small300 (by norm_num) big2)))).1
  have q2 : (1 - 4 * u) * s ^ 2 ≤ q.val := by linarith
  have k4 : (0 : ℝ) ≤ 1 - 4 * u := by norm_num at u1 ⊢; linarith
  have q3 : (1 - 4 * u) * ((1 - u) ^ 2 * X) ≤ q.val := (mul_le_mul_of_nonneg_left s2 k4).trans q2
  have p1 := mul_le_mul_of_nonneg_left q3 t0
  have e : t.val * ((1 - 4 * u) * ((1 - u) ^ 2 * X)) = ((1 - 4 * u) * (1 - u) ^ 2) * (t.val * X) := by ring
  rw [e] at p1
  have half2 : (1 : ℝ) / 10 ≤ (1 - 4 * u) * (1 - u) ^ 2 := by
    refine le_trans (by norm_num) (mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - 4 * u by norm_num at u1 ⊢; linarith) half
      (by norm_num) k4)
  have big3 : 1 / 10 ^ 23 ≤ t.val * q.val := by
    refine le_trans ?_ ((mul_le_mul half2 big (by positivity) (mul_nonneg k4 (sq_nonneg _))).trans p1)
    norm_num
  rw [mul_rn_val M pf]
  refine le_trans ?_ (rn_ge_kept M (kept_big (small300 (by norm_num) big3)) (le_trans (by positivity) big3))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p1 c0)
  rw [← mul_assoc (1 - u)]
  refine mul_le_mul_of_nonneg_right ?_ (le_trans (by positivity) big)
  have h3 := bernoulli_one_sub_u 3
  push_cast at h3
  have h4 := mul_le_mul_of_nonneg_left h3 k4
  have e3 : (1 - u) * ((1 - 4 * u) * (1 - u) ^ 2) = (1 - 4 * u) * (1 - u) ^ 3 := by ring
  rw [e3]
  refine le_trans ?_ h4
  nlinarith

private lemma cubic_near {s t : ℝ} (hs : |s - 1 / 3| ≤ u) (t1 : t ≤ 1) :
    t * (1 - t) ^ 2 ≤ (1 + 20 * u) * (s * (1 - s) ^ 2) := by
  have u0 := u_pos
  have u1 := u_le16
  have h1 : t * (1 - t) ^ 2 ≤ 4 / 27 := by
    have : 0 ≤ (t - 1 / 3) ^ 2 * (4 / 3 - t) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  obtain ⟨a1, a2⟩ := abs_le.1 hs
  have h2 : (s - 1 / 3) ^ 2 * (4 / 3 - s) ≤ u * u * 2 := by
    refine mul_le_mul ?_ (by norm_num at u1; linarith) (by norm_num at u1; linarith) (by positivity)
    rw [← sq_abs, sq]; exact mul_le_mul hs hs (abs_nonneg _) u0.le
  have h3 : 4 / 27 - u * u * 2 ≤ s * (1 - s) ^ 2 := by nlinarith
  refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by linarith)))
  norm_num at u1
  nlinarith [mul_pos u0 u0, mul_nonneg u0.le (mul_nonneg u0.le u0.le)]

private lemma cubic_up {s t : ℝ} (h : t ≤ s) (s1 : s ≤ 1 / 3) : t * (1 - t) ^ 2 ≤ s * (1 - s) ^ 2 := by
  have a0 : 0 ≤ 1 / 3 - s := by linarith
  have b0 : 0 ≤ 1 / 3 - t := by linarith
  have k : 0 ≤ (s - t) * (((1 / 3 - s) + (1 / 3 - t)) + (1 / 3 - s) ^ 2 + (1 / 3 - s) * (1 / 3 - t)
      + (1 / 3 - t) ^ 2) := mul_nonneg (by linarith) (by positivity)
  have e : s * (1 - s) ^ 2 - t * (1 - t) ^ 2 = (s - t) * (((1 / 3 - s) + (1 / 3 - t)) + (1 / 3 - s) ^ 2
      + (1 / 3 - s) * (1 / 3 - t) + (1 / 3 - t) ^ 2) := by ring
  linarith

private lemma cubic_down {s t : ℝ} (h : s ≤ t) (s1 : 1 / 3 ≤ s) (t1 : t ≤ 1) :
    t * (1 - t) ^ 2 ≤ s * (1 - s) ^ 2 := by
  have p0 : 0 ≤ s - 1 / 3 := by linarith
  have q0 : 0 ≤ t - 1 / 3 := by linarith
  have h1 : (s - 1 / 3) ^ 2 ≤ 2 / 3 * (s - 1 / 3) := by nlinarith
  have h2 : (t - 1 / 3) ^ 2 ≤ 2 / 3 * (t - 1 / 3) := by nlinarith
  have h3 : (s - 1 / 3) * (t - 1 / 3) ≤ 1 / 3 * (s - 1 / 3) + 1 / 3 * (t - 1 / 3) := by
    nlinarith [mul_nonneg p0 (show 0 ≤ 1 - t by linarith), mul_nonneg q0 (show 0 ≤ 1 - s by linarith)]
  have k : 0 ≤ (t - s) * (((s - 1 / 3) + (t - 1 / 3)) - (s - 1 / 3) ^ 2 - (s - 1 / 3) * (t - 1 / 3)
      - (t - 1 / 3) ^ 2) := mul_nonneg (by linarith) (by linarith)
  have e : s * (1 - s) ^ 2 - t * (1 - t) ^ 2 = (t - s) * (((s - 1 / 3) + (t - 1 / 3)) - (s - 1 / 3) ^ 2
      - (s - 1 / 3) * (t - 1 / 3) - (t - 1 / 3) ^ 2) := by ring
  linarith

/-- **`w2`** is not below `t (1-t)²` on the sub-cell, with `8000 u` left. -/
lemma w2_low (ok : SubCellOk M D) {w : Float64Val} (hw : w ∈ w2 M D.ta D.tb) (wf : w.IsFin) :
    0 ≤ w.val ∧ ∀ t ∈ Set.Icc D.ta.val D.tb.val, (1 + 8000 * u) * (t * (1 - t) ^ 2) ≤ w.val := by
  have u0 := u_pos
  have u1 := u_le16
  obtain ⟨taf, tbf, -, -, -, -⟩ := ok.fin
  have ta0 := ok.ta0
  have tb1 := ok.tb1
  have wide := ok.wideT
  have tab : D.ta.val ≤ D.tb.val := by
    have : (0 : ℝ) ≤ 125 / 10 ^ 9 := by norm_num
    linarith
  unfold w2 at hw
  simp only [Prog.mem_bind, Prog.mem_pure] at hw
  obtain ⟨ga, hga, gb, hgb, gc, hgc, rfl⟩ := hw
  obtain ⟨cf, cv⟩ := lit_small M (x := 1 / 3) (by rw [abs_of_nonneg (by positivity)]; norm_num)
  have cr := rn_two M (x := 1 / 3) (tiny (by norm_num))
  rw [← cv] at cr
  have near : |(lit M (1 / 3)).val - 1 / 3| ≤ u := by
    rw [abs_le]; constructor <;> linarith [cr.1, cr.2]
  obtain ⟨n1, n2⟩ := abs_le.1 near
  obtain ⟨af, al⟩ := cubic_low M hga taf ta0 (tab.trans tb1)
  obtain ⟨bf, bl⟩ := cubic_low M hgb tbf (ta0.trans tab) tb1
  obtain ⟨gcf, cl⟩ := cubic_low M hgc cf (by norm_num at u1; linarith) (by norm_num at u1; linarith)
  classical
  set c := if D.ta.val < (lit M (1 / 3)).val ∧ (lit M (1 / 3)).val < D.tb.val then gc else float64Zero with hc
  have ccf : c.IsFin := by rw [hc]; split_ifs; exacts [gcf, trivial]
  obtain ⟨m1f, m1a, m1b⟩ := pyMax_spec af bf
  obtain ⟨-, m2a, m2b⟩ := pyMax_spec m1f ccf
  set m := pyMax (pyMax ga gb) c with hm
  -- the candidate
  have cand : ∃ s : ℝ, (∀ t ∈ Set.Icc D.ta.val D.tb.val, t * (1 - t) ^ 2 ≤ (1 + 20 * u) * (s * (1 - s) ^ 2)) ∧
      (1 / 10 ^ 22 ≤ s * (1 - s) ^ 2 → (1 - 8 * u) * (s * (1 - s) ^ 2) ≤ m.val) := by
    have one : ∀ {x : ℝ}, 0 ≤ x → x ≤ (1 + 20 * u) * x := fun h => le_mul_of_one_le_left h (by linarith)
    have g0 : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ x * (1 - x) ^ 2 := fun h => mul_nonneg h (sq_nonneg _)
    by_cases h1 : D.ta.val < (lit M (1 / 3)).val
    · by_cases h2 : (lit M (1 / 3)).val < D.tb.val
      · refine ⟨(lit M (1 / 3)).val, fun t ht => cubic_near near (ht.2.trans tb1), fun big => (cl big).trans ?_⟩
        have ec : c = gc := by rw [hc, if_pos ⟨h1, h2⟩]
        rw [← ec]; exact m2b
      · refine ⟨D.tb.val, fun t ht => ?_, fun big => (bl big).trans (m1b.trans m2a)⟩
        rw [not_lt] at h2
        rcases le_total D.tb.val (1 / 3) with h3 | h3
        · exact (cubic_up ht.2 h3).trans (one (g0 (ta0.trans tab)))
        · exact cubic_near (abs_le.2 ⟨by linarith, by linarith⟩) (ht.2.trans tb1)
    · rw [not_lt] at h1
      refine ⟨D.ta.val, fun t ht => ?_, fun big => (al big).trans (m1a.trans m2a)⟩
      rcases le_total (1 / 3) D.ta.val with h3 | h3
      · exact (cubic_down ht.1 h3 (ht.2.trans tb1)).trans (one (g0 ta0))
      · exact cubic_near (abs_le.2 ⟨by linarith, by linarith⟩) (ht.2.trans tb1)
  obtain ⟨s, sup, low⟩ := cand
  set X := s * (1 - s) ^ 2 with hX
  have big : 1 / 10 ^ 22 ≤ X := by
    have h1 := sup ((D.ta.val + D.tb.val) / 2) ⟨by linarith, by linarith⟩
    have a1 : 125 / 10 ^ 9 ≤ (D.ta.val + D.tb.val) / 2 := by linarith
    have a2 : 125 / 10 ^ 9 ≤ 1 - (D.ta.val + D.tb.val) / 2 := by linarith
    have a3 := mul_le_mul a1 (pow_le_pow_left₀ (by norm_num) a2 2) (by positivity) (le_trans (by norm_num) a1)
    have a4 := a3.trans h1
    norm_num at a4 u1 ⊢
    nlinarith
  have X0 : 0 ≤ X := le_trans (by positivity) big
  have ml := low big
  have m0 : 0 ≤ m.val := le_trans (mul_nonneg (by norm_num at u1 ⊢; linarith) X0) ml
  obtain ⟨-, rlo, -⟩ := roundUp_ge M
  have prod := mul_le_mul ml rlo (by positivity) m0
  have k1 : 1 + 8980 * u ≤ (1 - 8 * u) * (1 + 9000 * u) := by norm_num at u1; nlinarith
  have prod2 : (1 + 8980 * u) * X ≤ m.val * (ru1 M).val := by
    refine le_trans (mul_le_mul_of_nonneg_right k1 X0) (le_trans (le_of_eq (by ring)) prod)
  have big2 : 1 / 10 ^ 22 ≤ m.val * (ru1 M).val :=
    big.trans ((le_mul_of_one_le_left X0 (by linarith)).trans prod2)
  have r := rn_ge_kept M (kept_big (small300 (by norm_num) big2)) (le_trans (by positivity) big2)
  rw [← mul_rn_val M wf] at r
  have fin : (1 + 8970 * u) * X ≤ (M.mul_rn m (ru1 M)).val := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left prod2 one_sub_u_nonneg).trans r)
    rw [← mul_assoc (1 - u)]
    refine mul_le_mul_of_nonneg_right ?_ X0
    norm_num at u1; nlinarith
  refine ⟨(mul_nonneg (by positivity) X0).trans fin, fun t ht => le_trans ?_ fin⟩
  refine (mul_le_mul_of_nonneg_left (sup t ht) (by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ X0
  norm_num at u1; nlinarith

/-! ## `c_frame` -/

/-- `c_frame` is not below `√(1/2 + a²)`, up to a small factor. -/
lemma cFrame_low (f : (cFrame M D).IsFin) (a0 : 0 ≤ D.a.val) :
    99 / 100 * Real.sqrt (1 / 2 + D.a.val ^ 2) ≤ (cFrame M D).val := by
  have u0 := u_pos
  have u1 := u_le16
  have c0 := one_sub_u_nonneg
  unfold cFrame at f ⊢
  obtain ⟨rf, -⟩ := mul_rn_isFin_args M f
  obtain ⟨sf, -⟩ := sqrt_rn_isFin_args M rf
  obtain ⟨hf, af⟩ := add_rn_isFin_args M sf
  have hv : (lit M (1 / 2)).val = 1 / 2 := by
    obtain ⟨-, v⟩ := lit_small M (x := 1 / 2) (by rw [abs_of_nonneg (by positivity)]; norm_num)
    rw [v, rn_of_unbounded M]; exact ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
  set A := D.a.val
  have A2 : 0 ≤ A * A := mul_nonneg a0 a0
  have ae := abs_rn_sub_le M (A * A)
  rw [← mul_rn_val M af, abs_of_nonneg A2] at ae
  have ae1 := (abs_le.1 ae).1
  have p0 : 0 ≤ (M.mul_rn D.a D.a).val := by rw [mul_rn_val M af]; exact rn_nonneg M A2
  have eta : etaMin ≤ 1 / 1000 := eta_tiny.trans
    (one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
      (show 3 ≤ 300 by norm_num))))
  have s1 := rn_add_ge M (isFloat64Unbounded_val hf) (isFloat64Unbounded_val af) (by rw [hv]; linarith)
  rw [← add_rn_val M sf, hv] at s1
  set s := (M.add_rn (lit M (1 / 2)) (M.mul_rn D.a D.a)).val
  have uA : u * (A * A) ≤ 1 / 1000 * (A * A) := mul_le_mul_of_nonneg_right (u1.trans (by norm_num)) A2
  have up : u * (1 / 2 + (M.mul_rn D.a D.a).val) ≤ 1 / 1000 * (1 / 2 + (M.mul_rn D.a D.a).val) :=
    mul_le_mul_of_nonneg_right (u1.trans (by norm_num)) (by linarith)
  have s2 : (995 / 1000) ^ 2 * (1 / 2 + A ^ 2) ≤ s := by
    norm_num at uA up ⊢
    nlinarith
  have X0 : 0 ≤ Real.sqrt (1 / 2 + A ^ 2) := Real.sqrt_nonneg _
  have q1 : 995 / 1000 * Real.sqrt (1 / 2 + A ^ 2) ≤ Real.sqrt s := by
    refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt s2)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h2 : 1 / 2 ≤ Real.sqrt (1 / 2 + A ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_nonneg A
    norm_num; linarith
  have b1 : 1 / 10 ^ 1 ≤ Real.sqrt s := by refine le_trans ?_ q1; norm_num; linarith
  have r1 := (rn_two M (small300 (by norm_num) b1)).1
  rw [← sqrt_rn_val M rf] at r1
  set r := (M.sqrt_rn (M.add_rn (lit M (1 / 2)) (M.mul_rn D.a D.a))).val
  have r2 : 993 / 1000 * Real.sqrt (1 / 2 + A ^ 2) ≤ r := by
    have := mul_le_mul_of_nonneg_right (show (998 : ℝ) / 1000 ≤ 1 - u by norm_num at u1 ⊢; linarith)
      (Real.sqrt_nonneg s)
    linarith
  obtain ⟨-, rlo, -⟩ := roundUp_ge M
  have r0 : 0 ≤ r := by linarith
  have p1 : r ≤ r * (ru1 M).val := le_mul_of_one_le_right r0 (by linarith)
  have b2 : 1 / 10 ^ 1 ≤ r * (ru1 M).val := by refine le_trans ?_ p1; norm_num; linarith
  have r3 := (rn_two M (small300 (by norm_num) b2)).1
  rw [← mul_rn_val M f] at r3
  refine le_trans ?_ r3
  have := mul_le_mul (show (998 : ℝ) / 1000 ≤ 1 - u by norm_num at u1 ⊢; linarith) p1 r0 c0
  linarith

/-! ## The tails of the frame -/

lemma mul_fin_nonneg {x y : Float64Val} (f : (M.mul_rn x y).IsFin) (x0 : 0 ≤ x.val) (y0 : 0 ≤ y.val) :
    0 ≤ (M.mul_rn x y).val := by rw [mul_rn_val M f]; exact rn_nonneg M (mul_nonneg x0 y0)

lemma geo_nonneg {n : ℕ} (n0 : 4 ≤ n) (n1 : n ≤ 64) {j : Fin 7} {g : Float64Val} (hg : g ∈ geo M n j)
    (gf : g.IsFin) : 1 / 10 ^ 81 ≤ g.val := by
  obtain ⟨l1, l2⟩ := geo_low M n0 n1 j hg gf
  have u1 := u_le16
  refine le_trans ?_ l2
  refine le_trans ?_ (mul_le_mul (show (1 : ℝ) / 10 ≤ 1 - 20 * u by norm_num at u1 ⊢; linarith) l1 (by positivity)
    (by norm_num at u1 ⊢; linarith))
  rw [one_div_mul_one_div, ← pow_succ']

variable {T : Tables}

lemma tailY1_nonneg (H : TabOk M D T) (L0 : 0 ≤ D.L0.val) (a0 : 0 ≤ D.a.val) {n : ℕ} (n0 : 4 ≤ n) (n1 : n ≤ 64)
    {g : Fin 7 → Float64Val} (hg : ∀ j, g j ∈ geo M n j) {r : Float64Val} (hr : r ∈ tailY1 M D T g)
    (rf : r.IsFin) : 0 ≤ r.val := by
  unfold tailY1 at hr
  simp only [Prog.mem_bind, Prog.mem_pure] at hr
  obtain ⟨m, ⟨⟨j, hj⟩, -⟩, rfl⟩ := hr
  obtain ⟨mf, -⟩ := mul_rn_isFin_args M rf
  have u0 := u_pos
  refine mul_fin_nonneg M rf ?_ (le_trans (by positivity) (roundUp_ge M).2.1)
  rw [hj] at mf ⊢
  obtain ⟨f1, gf⟩ := mul_rn_isFin_args M mf
  obtain ⟨f2, cf⟩ := mul_rn_isFin_args M f1
  obtain ⟨f3, -⟩ := mul_rn_isFin_args M f2
  obtain ⟨z, hz⟩ := ellipse_nonempty (rho_one M j)
  have t0 := (up_nonneg (tab_t M D H j hz).1 (norm_nonneg _)).2
  exact mul_fin_nonneg M mf (mul_fin_nonneg M f1 (mul_fin_nonneg M f2 (mul_fin_nonneg M f3 (by rw [(two_lit M).2]; norm_num) L0) t0)
    ((mul_nonneg (by norm_num) (Real.sqrt_nonneg _)).trans (cFrame_low M D cf a0)))
    (le_trans (by positivity) (geo_nonneg M n0 n1 (hg j) gf))

/-- **`tail_y2`**: there is an ellipse with a bound `q` of the sine and the cosine, for which `tail_y2` is above what
the degree misses. -/
lemma tailY2_low (H : TabOk M D T) (ok : SubCellOk M D) (L1 : 10 ≤ D.L0.val) (a0 : 0 ≤ D.a.val) {n : ℕ}
    (n0 : 4 ≤ n) (n1 : n ≤ 64) {g : Fin 7 → Float64Val} (hg : ∀ j, g j ∈ geo M n j) {r : Float64Val}
    (hr : r ∈ tailY2 M D T g) (rf : r.IsFin) :
    ∃ (j : Fin 7) (q : ℝ), 0 ≤ q ∧ (∀ z ∈ bernsteinEllipse (lit M (ellipses j)).val,
        ‖Complex.sin (((D.ha.val + D.hb.val) / 2 : ℝ) + ((D.hb.val - D.ha.val) / 2 : ℝ) * z)‖ ≤ q ∧
        ‖Complex.cos (((D.ha.val + D.hb.val) / 2 : ℝ) + ((D.hb.val - D.ha.val) / 2 : ℝ) * z)‖ ≤ q) ∧
      11 / 10 * (2 * (D.L0.val * D.tb.val * Real.sqrt (1 / 2 + D.a.val ^ 2) * q)
        * cutG (lit M (ellipses j)).val n) ≤ r.val := by
  have u0 := u_pos
  have u1 := u_le16
  unfold tailY2 at hr
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at hr
  obtain ⟨q, hq, m, ⟨⟨j, hj⟩, -⟩, rfl⟩ := hr
  obtain ⟨f7, lf⟩ := mul_rn_isFin_args M rf
  obtain ⟨f6, -⟩ := mul_rn_isFin_args M f7
  obtain ⟨f5, tbf⟩ := mul_rn_isFin_args M f6
  subst hj
  obtain ⟨f4, gf⟩ := mul_rn_isFin_args M f5
  obtain ⟨f3, qf⟩ := mul_rn_isFin_args M f4
  obtain ⟨f2, cf⟩ := mul_rn_isFin_args M f3
  obtain ⟨-, L0f⟩ := mul_rn_isFin_args M f2
  obtain ⟨z0, hz0⟩ := ellipse_nonempty (rho_one M j)
  obtain ⟨hs0, hc0⟩ := tab_h M D H j hz0
  have nq := (up_nonneg hs0 (norm_nonneg _))
  have nx := (up_nonneg hc0 (norm_nonneg _))
  obtain ⟨-, -, b1, b2, -⟩ := maximum_spec (hq j) qf (nonNegOrInf_of_fin nq.1 nq.2).1 (nonNegOrInf_of_fin nx.1 nx.2).1
  -- the sizes
  have q1 : 1 / 2 ≤ (q j).val := by
    set w : ℂ := ((D.ha.val + D.hb.val) / 2 : ℝ) + ((D.hb.val - D.ha.val) / 2 : ℝ) * z0
    have e := Complex.sin_sq_add_cos_sq w
    have h1 : (1 : ℝ) ≤ ‖Complex.sin w‖ ^ 2 + ‖Complex.cos w‖ ^ 2 := by
      rw [← norm_pow, ← norm_pow]
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      rw [e, norm_one]
    have h2 : ‖Complex.sin w‖ ≤ (q j).val := hs0.2.trans b1
    have h3 : ‖Complex.cos w‖ ≤ (q j).val := hc0.2.trans b2
    by_contra hh
    rw [not_le] at hh
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (h2.trans hh.le) 2
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (h3.trans hh.le) 2
    norm_num at h4 h5
    linarith
  have G := geo_low M n0 n1 j (hg j) gf
  have G1 := geo_nonneg M n0 n1 (hg j) gf
  have tb1 : 1 / 10 ^ 7 ≤ D.tb.val := by
    have h1 := ok.wideT
    have h2 := ok.ta0
    norm_num at h1 ⊢; linarith
  have cl := cFrame_low M D cf a0
  set R := Real.sqrt (1 / 2 + D.a.val ^ 2) with hR
  have R1 : 1 / 2 ≤ R := by
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_nonneg D.a.val
    norm_num; linarith
  have c1 : 1 / 10 ≤ (cFrame M D).val := by refine le_trans ?_ cl; linarith
  obtain ⟨-, rlo, -⟩ := roundUp_ge M
  have two := (two_lit M).2
  obtain ⟨-, lv⟩ := lit_small M (x := 14143 / 10000) (by rw [abs_of_nonneg (by positivity)]; norm_num)
  have lr := (rn_two M (x := 14143 / 10000) (tiny (by norm_num))).1
  rw [← lv] at lr
  have l1 : 14 / 10 ≤ (lit M (14143 / 10000)).val := by
    refine le_trans ?_ lr
    norm_num at u1 ⊢; linarith
  -- one product of two numbers that are not tiny
  have step : ∀ {x y : Float64Val} {X Y : ℝ} {k l : ℕ}, (M.mul_rn x y).IsFin → X ≤ x.val → Y ≤ y.val →
      1 / 10 ^ k ≤ X → 1 / 10 ^ l ≤ Y → k + l ≤ 300 → 1 / 10 ^ (k + l) ≤ X * Y ∧
      99 / 100 * (X * Y) ≤ (M.mul_rn x y).val := by
    intro x y X Y k l f hx hy kx ly kl
    have X0 : 0 ≤ X := le_trans (by positivity) kx
    have Y0 : 0 ≤ Y := le_trans (by positivity) ly
    have p := mul_le_mul hx hy Y0 (X0.trans hx)
    have b : 1 / 10 ^ (k + l) ≤ X * Y := by
      rw [pow_add, ← one_div_mul_one_div]
      exact mul_le_mul kx ly (by positivity) X0
    refine ⟨b, ?_⟩
    have r := (rn_two M (small300 kl (b.trans p))).1
    rw [← mul_rn_val M f] at r
    refine le_trans ?_ r
    exact mul_le_mul (by norm_num at u1 ⊢; linarith) p (mul_nonneg X0 Y0) one_sub_u_nonneg
  have down : ∀ {x : ℝ} {k : ℕ}, 1 / 10 ^ k ≤ x → 1 / 10 ^ (k + 1) ≤ 99 / 100 * x := by
    intro x k h
    have p : (0 : ℝ) < 1 / 10 ^ k := by positivity
    have e : (1 : ℝ) / 10 ^ (k + 1) = 1 / 10 * (1 / 10 ^ k) := by rw [one_div_mul_one_div, pow_succ']
    rw [e]; linarith
  set L := D.L0.val with hL
  obtain ⟨s1, t1⟩ := step (X := 2) (Y := L) (k := 0) (l := 0) f2 two.ge le_rfl (by norm_num) (by norm_num; linarith)
    (by norm_num)
  obtain ⟨s2, t2⟩ := step (Y := 99 / 100 * R) (l := 1) f3 t1 cl (down s1) (by norm_num; linarith) (by norm_num)
  obtain ⟨s3, t3⟩ := step (Y := (q j).val) (l := 1) f4 t2 le_rfl (down s2) (by norm_num; linarith) (by norm_num)
  obtain ⟨s4, t4⟩ := step (Y := (g j).val) (l := 81) f5 t3 le_rfl (down s3) G1 (by norm_num)
  obtain ⟨s5, t5⟩ := step (Y := D.tb.val) (l := 7) f6 t4 le_rfl (down s4) tb1 (by norm_num)
  obtain ⟨s6, t6⟩ := step (Y := 1) (l := 0) f7 t5 (by linarith) (down s5) (by norm_num) (by norm_num)
  obtain ⟨-, t7⟩ := step (Y := 14 / 10) (l := 0) rf t6 l1 (down s6) (by norm_num) (by norm_num)
  refine ⟨j, (q j).val, le_trans (by norm_num) q1, fun z hz => ?_, le_trans ?_ t7⟩
  · obtain ⟨h1, h2⟩ := tab_h M D H j hz
    exact ⟨h1.2.trans b1, h2.2.trans b2⟩
  · set C := cutG (lit M (ellipses j)).val n
    have C0 : 0 ≤ C := le_trans (by positivity) G.1
    have g1 : 99 / 100 * C ≤ (g j).val :=
      (mul_le_mul_of_nonneg_right (by norm_num at u1 ⊢; linarith) C0).trans G.2
    have Z0 : 0 ≤ L * R * (q j).val * D.tb.val := by
      have h1 : 0 ≤ L := by linarith
      have h2 : 0 ≤ D.tb.val := le_trans (by positivity) tb1
      have h3 : 0 ≤ (q j).val := le_trans (by norm_num) q1
      have h4 : 0 ≤ R := by linarith
      positivity
    have h := mul_le_mul_of_nonneg_left g1 Z0
    have ZC := mul_nonneg Z0 C0
    norm_num
    nlinarith

end bounds.second_model_suprema.SubCell

#print axioms bounds.second_model_suprema.SubCell.w2_low
#print axioms bounds.second_model_suprema.SubCell.tailY1_nonneg
#print axioms bounds.second_model_suprema.SubCell.tailY2_low
