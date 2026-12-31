import Audit.adjoint.AdjointCellRemainderSteps

/-!
Lemmas for `AdjointCellRemainderProof.lean`: linearity, the weights of `H`, one sample of `a / R`, the constants.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra

namespace cell_bounds

/-- The coefficients are linear in the samples. -/
lemma coeff_sub {N1 N2 : ℕ} (a b : Fin N1 → Fin N2 → ℝ) (h k : ℤ) :
    TwoStep.coeff (fun n1 n2 => a n1 n2 - b n1 n2) h k = TwoStep.coeff a h k - TwoStep.coeff b h k := by
  unfold TwoStep.coeff TwoStep.part1
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n1 _ => ?_
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun n2 _ => ?_
  push_cast
  ring

/-- `modes_le` for keys that are numbered. -/
lemma modes_fin {N1 N2 J1 J2 K : ℕ} (hJ1 : 2 * J1 + 1 ≤ N1) (hJ2 : 2 * J2 + 1 ≤ N2) (d : Fin N1 → Fin N2 → ℝ)
    (D : ℝ) (D0 : 0 ≤ D) (hD : ∀ n1 n2, |d n1 n2| ≤ D) (keys : Fin K → ℤ × ℤ) (inj : Function.Injective keys)
    (box : ∀ k, |(keys k).1| ≤ (J1 : ℤ) ∧ |(keys k).2| ≤ (J2 : ℤ))
    (half : ∀ k, 0 < (keys k).1 + (keys k).2 ∨ ((keys k).1 + (keys k).2 = 0 ∧ 0 ≤ (keys k).1)) :
    Real.sqrt (∑ k, (if keys k = 0 then (1 : ℝ) else 2) * ‖TwoStep.coeff d (keys k).1 (keys k).2‖ ^ 2) ≤ D := by
  have h := ModeBounds.modes_le N1 N2 J1 J2 hJ1 hJ2 d D hD (Finset.univ.image keys)
    (fun a ha => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
      exact box k)
    (fun a ha => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
      exact half k)
  rw [Finset.sum_image fun a _ b _ e => inj e] at h
  refine (Real.sqrt_le_left D0).2 ?_
  exact h

/-- The exact combinations are linear: modes `g + e` with the parts `p` are those of `g` with `p`, plus those of `e`. -/
lemma Cart_add (x q : ℝ) (g e p : Fin 3 → ℂ) (c : Fin 3) :
    cell_bounds.Cart x q (fun i => g i + e i) p c =
      cell_bounds.Cart x q g p c + cell_bounds.Cart x q e 0 c := by
  match c with
  | 0 =>
    change g 0 + e 0 + (x : ℂ) * (g 1 + e 1) + Complex.I * (g 2 + e 2) + p 0 =
      (g 0 + (x : ℂ) * g 1 + Complex.I * g 2 + p 0) + (e 0 + (x : ℂ) * e 1 + Complex.I * e 2 + 0)
    ring
  | 1 =>
    change g 0 + e 0 + (x : ℂ) * (g 1 + e 1) - Complex.I * (g 2 + e 2) + p 1 =
      (g 0 + (x : ℂ) * g 1 - Complex.I * g 2 + p 1) + (e 0 + (x : ℂ) * e 1 - Complex.I * e 2 + 0)
    ring
  | 2 =>
    change (x : ℂ) * (g 0 + e 0) - (q : ℂ) * (g 1 + e 1) + p 2 =
      ((x : ℂ) * g 0 - (q : ℂ) * g 1 + p 2) + ((x : ℂ) * e 0 - (q : ℂ) * e 1 + 0)
    ring

lemma hExact_le {m : ℕ} (hm : 3 ≤ m) {h : ℤ × ℤ} (half : 0 < h.1 + h.2 ∨ (h.1 + h.2 = 0 ∧ 0 ≤ h.1)) :
    (∀ c, 0 ≤ cell_bounds.hExact m h c ∧ cell_bounds.hExact m h c ≤ 8) ∧
    cell_bounds.hExact m h 0 ≤ 4 / 9 * ((if h = 0 then (1 : ℝ) else 2) / 2) ∧
    cell_bounds.hExact m h 1 ≤ 4 / 9 * ((if h = 0 then (1 : ℝ) else 2) / 2) ∧
    cell_bounds.hExact m h 2 ≤ 4 * (if h = 0 then (1 : ℝ) else 2) := by
  set mult : ℝ := if h = 0 then 1 else 2 with hmult
  have mu : 0 ≤ mult ∧ mult ≤ 2 := by rw [hmult]; split_ifs <;> norm_num
  set o : ℤ := (m : ℤ) * (h.1 + h.2) with ho
  have far : o = 0 ∨ 3 ≤ o := by
    rcases half with hh | ⟨hh, -⟩
    · refine Or.inr ?_
      have a : (3 : ℤ) ≤ m := by exact_mod_cast hm
      have := mul_le_mul a (show 1 ≤ h.1 + h.2 by omega) (by norm_num) (by positivity)
      simpa [ho] using this
    · exact Or.inl (by rw [ho, hh, mul_zero])
  have pm : (3 : ℝ) / 2 ≤ |(o : ℝ) + 1| + 1 / 2 ∧ (3 : ℝ) / 2 ≤ |(o : ℝ) - 1| + 1 / 2 := by
    rcases far with f | f
    · rw [f]; norm_num
    · have f' : (3 : ℝ) ≤ o := by exact_mod_cast f
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ o + 1), abs_of_nonneg (by linarith : (0 : ℝ) ≤ o - 1)]
      constructor <;> linarith
  have half' : (1 : ℝ) / 2 ≤ |(o : ℝ)| + 1 / 2 := by
    have := abs_nonneg (o : ℝ); linarith
  have bound : ∀ (a d l : ℝ), 0 ≤ a → 0 < l → l ≤ d → a / d ^ 2 ≤ a / l ^ 2 := by
    intro a d l a0 l0 ld
    exact div_le_div_of_nonneg_left a0 (by positivity) (pow_le_pow_left₀ l0.le ld 2)
  have e0 : cell_bounds.hExact m h 0 = mult / 2 / (|(o : ℝ) + 1| + 1 / 2) ^ 2 := rfl
  have e1 : cell_bounds.hExact m h 1 = mult / 2 / (|(o : ℝ) - 1| + 1 / 2) ^ 2 := rfl
  have e2 : cell_bounds.hExact m h 2 = mult / (|(o : ℝ)| + 1 / 2) ^ 2 := rfl
  have b0 : cell_bounds.hExact m h 0 ≤ 4 / 9 * (mult / 2) := by
    rw [e0]
    exact (bound _ _ (3 / 2) (by linarith [mu.1]) (by norm_num) pm.1).trans (le_of_eq (by ring))
  have b1 : cell_bounds.hExact m h 1 ≤ 4 / 9 * (mult / 2) := by
    rw [e1]
    exact (bound _ _ (3 / 2) (by linarith [mu.1]) (by norm_num) pm.2).trans (le_of_eq (by ring))
  have b2 : cell_bounds.hExact m h 2 ≤ 4 * mult := by
    rw [e2]
    exact (bound _ _ (1 / 2) mu.1 (by norm_num) half').trans (le_of_eq (by ring))
  refine ⟨fun c => ?_, b0, b1, b2⟩
  match c with
  | 0 => exact ⟨by rw [e0]; exact div_nonneg (by linarith [mu.1]) (sq_nonneg _), b0.trans (by linarith [mu.2])⟩
  | 1 => exact ⟨by rw [e1]; exact div_nonneg (by linarith [mu.1]) (sq_nonneg _), b1.trans (by linarith [mu.2])⟩
  | 2 => exact ⟨by rw [e2]; exact div_nonneg mu.1 (sq_nonneg _), b2.trans (by linarith [mu.2])⟩

lemma div_fin_left (M : ArithModel) {a b : Float64Val} (bf : b.IsFin) (b0 : 0 < b.val) (f : (M.div_rn a b).IsFin) :
    a.IsFin := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin bf
  have y0 : 0 < y := b0
  cases a with
  | finite x hx => trivial
  | posInf => rw [M.div_rn_posInf_fin_ne y hy y0.ne', if_pos y0] at f; exact f.elim
  | negInf => rw [M.div_rn_negInf_fin_ne y hy y0.ne', if_pos y0] at f; exact f.elim
  | nan => rw [M.div_rn_nan_left] at f; exact f.elim

/-- One sample of `a_c / R`: the held number against the exact one. `E0` is the sum of the four products of a size and
an error, `AN` that of the two products of sizes. -/
lemma sample_err (M : ArithModel) {ah rh : Float64Val} {a R E0 AN : ℝ} (rf : rh.IsFin) (R4 : 1 / 10 ^ 4 ≤ R)
    (rr : |rh.val - R| ≤ 2 * u * R) (a1 : |a| ≤ AN) (E00 : 0 ≤ E0) (f : (M.div_rn ah rh).IsFin)
    (ae : ah.IsFin → |ah.val - a| ≤ E0 + 11 * u * AN + 8 * etaMin) :
    |(M.div_rn ah rh).val - a / R| ≤ ((1 + 4 * u) * E0 + 15 * u * AN) / R + 10 ^ 5 * etaMin ∧
    |(M.div_rn ah rh).val| ≤ ((1 + 4 * u) * E0 + (1 + 15 * u) * AN) / R + 10 ^ 5 * etaMin := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  have Rp : 0 < R := lt_of_lt_of_le (by norm_num) R4
  have AN0 : 0 ≤ AN := (abs_nonneg _).trans a1
  have r1 := abs_le.1 rr
  have uR : 2 * u * R ≤ 1 / 10 ^ 14 * R := by
    refine mul_le_mul_of_nonneg_right ?_ Rp.le
    have : (2 : ℝ) * (1 / 10 ^ 15) ≤ 1 / 10 ^ 14 := by norm_num
    linarith
  have rlow : R * (1 - 2 * u) ≤ rh.val := by linarith [r1.1]
  have rp : 0 < rh.val := by
    have : 0 < R * (1 - 2 * u) := mul_pos Rp (by
      have : u ≤ 1 / 10 := uu.trans (by norm_num)
      linarith)
    linarith
  have af : ah.IsFin := div_fin_left M rf rp f
  have ea := ae af
  have v : (M.div_rn ah rh).val = M.rn (ah.val / rh.val) := by
    rw [div_rn_finite M (a := ah) af rf rp.ne'] at f ⊢
    exact roundRNVal_val M f
  set E := E0 + 11 * u * AN + 8 * etaMin with hE
  have E0' : 0 ≤ E := by positivity
  have ha : |ah.val| ≤ AN + E := by
    have := abs_sub_abs_le_abs_sub ah.val a
    linarith
  -- the quotient by the held `R`
  set y := ah.val / rh.val with hy
  have y1 : |y - ah.val / R| ≤ 21 / 10 * u * (AN + E) / R := by
    have e : y - ah.val / R = ah.val * (R - rh.val) / (rh.val * R) := by
      rw [hy]; field_simp
    rw [e, abs_div, abs_mul, abs_of_pos (mul_pos rp Rp), div_le_div_iff₀ (mul_pos rp Rp) Rp]
    have d : |R - rh.val| ≤ 2 * u * R := by rw [abs_sub_comm]; exact rr
    have h1 := mul_le_mul ha d (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 Rp.le
    have h3 := mul_le_mul_of_nonneg_left rlow (show 0 ≤ 21 / 10 * u * (AN + E) * R by positivity)
    have h4 : (AN + E) * (2 * u * R) * R ≤ 21 / 10 * u * (AN + E) * R * (R * (1 - 2 * u)) := by
      have k : (2 : ℝ) ≤ 21 / 10 * (1 - 2 * u) := by
        have : u ≤ 1 / 100 := uu.trans (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left k (show 0 ≤ (AN + E) * u * R * R by positivity)
      linarith
    linarith
  have y2 : |y| ≤ (1 + 21 / 10 * u) * (AN + E) / R := by
    have a2 : |ah.val / R| ≤ (AN + E) / R := by
      rw [abs_div, abs_of_pos Rp]; exact div_le_div_of_nonneg_right ha Rp.le
    have := abs_sub_abs_le_abs_sub y (ah.val / R)
    have e : (1 + 21 / 10 * u) * (AN + E) / R = (AN + E) / R + 21 / 10 * u * (AN + E) / R := by ring
    linarith
  have y3 : |M.rn y - y| ≤ u * |y| + etaMin := (abs_rn_sub_le M y).trans (by linarith)
  have y4 : |(M.div_rn ah rh).val - ah.val / R| ≤ 31 / 10 * u * (AN + E) / R + etaMin + u * (21 / 10 * u) * (AN + E) / R := by
    rw [v]
    have t := abs_sub_le (M.rn y) y (ah.val / R)
    have h := mul_le_mul_of_nonneg_left y2 un
    have e : u * ((1 + 21 / 10 * u) * (AN + E) / R) + 21 / 10 * u * (AN + E) / R =
        31 / 10 * u * (AN + E) / R + u * (21 / 10 * u) * (AN + E) / R := by ring
    linarith
  have y5 : |(M.div_rn ah rh).val - ah.val / R| ≤ 32 / 10 * u * (AN + E) / R + etaMin := by
    refine y4.trans ?_
    have k : u * (21 / 10 * u) * (AN + E) / R ≤ 1 / 10 * u * (AN + E) / R := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) Rp.le
      have : 21 / 10 * u ≤ 1 / 10 := by linarith
      have := mul_le_mul_of_nonneg_left this un
      linarith
    have e : 31 / 10 * u * (AN + E) / R + 1 / 10 * u * (AN + E) / R = 32 / 10 * u * (AN + E) / R := by ring
    linarith
  have main : |(M.div_rn ah rh).val - a / R| ≤ ((1 + 4 * u) * E0 + 15 * u * AN) / R + 10 ^ 5 * etaMin := by
    have d : |ah.val / R - a / R| ≤ E / R := by
      rw [← sub_div, abs_div, abs_of_pos Rp]; exact div_le_div_of_nonneg_right ea Rp.le
    have t := abs_sub_le (M.div_rn ah rh).val (ah.val / R) (a / R)
    have sum : 32 / 10 * u * (AN + E) / R + E / R = (32 / 10 * u * (AN + E) + E) / R := by ring
    have num : 32 / 10 * u * (AN + E) + E ≤ (1 + 4 * u) * E0 + 15 * u * AN + 9 * etaMin := by
      rw [hE]
      have k1 : u * (u * AN) ≤ 1 / 100 * (u * AN) :=
        mul_le_mul_of_nonneg_right (uu.trans (by norm_num)) (mul_nonneg un AN0)
      have k2 : u * etaMin ≤ 1 / 100 * etaMin := mul_le_mul_of_nonneg_right (uu.trans (by norm_num)) eta
      have k3 : 0 ≤ u * E0 := mul_nonneg un E00
      have k4 : 0 ≤ u * AN := mul_nonneg un AN0
      nlinarith
    have q := div_le_div_of_nonneg_right num Rp.le
    have split : ((1 + 4 * u) * E0 + 15 * u * AN + 9 * etaMin) / R =
        ((1 + 4 * u) * E0 + 15 * u * AN) / R + 9 * etaMin / R := by ring
    have small : 9 * etaMin / R ≤ 90000 * etaMin := by
      rw [div_le_iff₀ Rp]
      have := mul_le_mul_of_nonneg_left R4 (show 0 ≤ 90000 * etaMin by positivity)
      linarith
    linarith
  refine ⟨main, ?_⟩
  have a2 : |a / R| ≤ AN / R := by
    rw [abs_div, abs_of_pos Rp]; exact div_le_div_of_nonneg_right a1 Rp.le
  have t := abs_sub_abs_le_abs_sub (M.div_rn ah rh).val (a / R)
  have e : ((1 + 4 * u) * E0 + (1 + 15 * u) * AN) / R = ((1 + 4 * u) * E0 + 15 * u * AN) / R + AN / R := by ring
  linarith

/-- The three components: errors of the modes below `eta'`. The exact part, the error of `analysis` and the part of
`add` that goes with the first mode. -/
lemma constants_rem {N1 N2 : ℕ} (N14 : N1 ≤ 403) (N24 : N2 ≤ 403) {E0 AN R g D Y : ℝ} (E00 : 0 ≤ E0) (AN0 : 0 ≤ AN)
    (Rp : 0 < R) (hg : cell_bounds.gA N1 N2 ≤ g)
    (hD : D = ((1 + 4 * u) * E0 + 15 * u * AN) / R + 10 ^ 5 * etaMin)
    (hY : Y = ((1 + 4 * u) * E0 + (1 + 15 * u) * AN) / R + 10 ^ 5 * etaMin) :
    D + ((cell_bounds.gA N1 N2 - 66 * u) * Y + 10 ^ 7 * etaMin) +
        4 * u * (Y + (cell_bounds.gA N1 N2 * Y + 10 ^ 7 * etaMin)) ≤
      (1 + 1 / 10 ^ 10) * (E0 + g * AN) / R + 3 * 10 ^ 7 * etaMin := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  set G := cell_bounds.gA N1 N2 with hG
  have s1 : Real.sqrt N1 ≤ 21 := (Real.sqrt_le_left (by norm_num)).2 (by
    have : (N1 : ℝ) ≤ 403 := by exact_mod_cast N14
    linarith)
  have s2 : Real.sqrt N2 ≤ 21 := (Real.sqrt_le_left (by norm_num)).2 (by
    have : (N2 : ℝ) ≤ 403 := by exact_mod_cast N24
    linarith)
  have n14 : (N1 : ℝ) ≤ 403 := by exact_mod_cast N14
  have n24 : (N2 : ℝ) ≤ 403 := by exact_mod_cast N24
  have a : ((N2 : ℝ) + 8) * Real.sqrt N2 ≤ 411 * 21 :=
    mul_le_mul (by linarith) s2 (Real.sqrt_nonneg _) (by norm_num)
  have b : (2 * (N1 : ℝ) + 8) * (2 * Real.sqrt N1) ≤ 814 * 42 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have G1 : G ≤ 48000 * u := by
    rw [hG]; unfold cell_bounds.gA
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add a b) (le_refl (60 : ℝ)))
      (show 0 ≤ 11 / 10 * u by positivity)
    linarith
  have G0 : 66 * u ≤ G := by
    rw [hG]; unfold cell_bounds.gA
    have p : 0 ≤ ((N2 : ℝ) + 8) * Real.sqrt N2 + (2 * (N1 : ℝ) + 8) * (2 * Real.sqrt N1) := by positivity
    have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left p (a := (60 : ℝ))) (show 0 ≤ 11 / 10 * u by positivity)
    linarith
  have G2 : G ≤ 1 / 10 ^ 10 := by
    refine G1.trans ?_
    have : (48000 : ℝ) * (1 / 10 ^ 15) ≤ 1 / 10 ^ 10 := by norm_num
    linarith
  have Gp : 0 ≤ G := le_trans (by positivity) G0
  -- the two factors
  set P := (1 + 4 * u) * E0 with hP
  set Q := (1 + 15 * u) * AN with hQ
  have P0 : 0 ≤ P := by positivity
  have Q0 : 0 ≤ Q := by positivity
  have uG : u * G ≤ 1 / 100 * u := by
    have := mul_le_mul_of_nonneg_left (G2.trans (by norm_num : (1 : ℝ) / 10 ^ 10 ≤ 1 / 100)) un
    linarith
  have coef : D + ((G - 66 * u) * Y + 10 ^ 7 * etaMin) + 4 * u * (Y + (G * Y + 10 ^ 7 * etaMin)) =
      D + (G - 62 * u + 4 * u * G) * Y + (1 + 4 * u) * (10 ^ 7 * etaMin) := by ring
  rw [coef]
  have c1 : G - 62 * u + 4 * u * G ≤ G - 61 * u := by linarith
  have c2 : 0 ≤ G - 61 * u := by linarith
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have step1 := mul_le_mul_of_nonneg_right c1 Y0
  have num : P + 15 * u * AN + (G - 61 * u) * (P + Q) ≤ (1 + 1 / 10 ^ 10) * (E0 + g * AN) := by
    have k1 : (1 + 4 * u) * (1 + G - 61 * u) ≤ 1 + 1 / 10 ^ 10 := by
      have h1 : (1 + 4 * u) * (1 + G - 61 * u) = 1 + G - 57 * u + 4 * u * G - 244 * u * u := by ring
      have := mul_nonneg un un
      linarith
    have k2 : 15 * u + (G - 61 * u) * (1 + 15 * u) ≤ G := by
      have h1 : 15 * u + (G - 61 * u) * (1 + 15 * u) = G - 46 * u + 15 * (u * G) - 915 * (u * u) := by ring
      have := mul_nonneg un un
      linarith
    have m1 := mul_le_mul_of_nonneg_right k1 E00
    have m2 := mul_le_mul_of_nonneg_right k2 AN0
    have m3 := mul_le_mul_of_nonneg_right hg AN0
    have e : P + 15 * u * AN + (G - 61 * u) * (P + Q) =
        (1 + 4 * u) * (1 + G - 61 * u) * E0 + (15 * u + (G - 61 * u) * (1 + 15 * u)) * AN := by
      rw [hP, hQ]; ring
    have m4 : 0 ≤ 1 / 10 ^ 10 * (g * AN) := by
      have : 0 ≤ g := Gp.trans hg
      positivity
    rw [e]; linarith
  have q := div_le_div_of_nonneg_right num Rp.le
  have split : D + (G - 61 * u) * Y =
      (P + 15 * u * AN + (G - 61 * u) * (P + Q)) / R + (1 + (G - 61 * u)) * (10 ^ 5 * etaMin) := by
    rw [hD, hY]; ring
  have t1 : (1 + (G - 61 * u)) * (10 ^ 5 * etaMin) ≤ 2 * (10 ^ 5 * etaMin) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have t2 : (1 + 4 * u) * (10 ^ 7 * etaMin) ≤ 2 * (10 ^ 7 * etaMin) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Minkowski over the nodes, and the very small numbers. -/
lemma sum_nodes {nn : ℕ} (hnn : nn ≤ 10 ^ 4) (W Re eta : Fin nn → ℝ) (W0 : ∀ n, 0 ≤ W n)
    (W1 : ∀ n, W n * Re n ^ 2 ≤ 102 / 100 * 10 ^ 88) (R0 : ∀ n, 0 ≤ Re n) (eta0 : ∀ n, 0 ≤ eta n) :
    Real.sqrt (∑ n, W n * Re n ^ 2 * (9 * ((1 + 1 / 10 ^ 10) * eta n / Re n + 3 * 10 ^ 7 * etaMin) ^ 2)) ≤
      Real.sqrt (∑ n, W n * (12 * eta n ^ 2)) + 1 / 10 ^ 110 ∨ (∃ n, Re n = 0) := by
  by_cases hz : ∃ n, Re n = 0
  · exact Or.inr hz
  refine Or.inl ?_
  push Not at hz
  have e0 := etaMin_nonneg
  set τ := 3 * 10 ^ 7 * etaMin with hτ
  have τ0 : 0 ≤ τ := by positivity
  set a : Fin nn → ℂ := fun n => (((1 + 1 / 10 ^ 10) * eta n : ℝ) : ℂ) with ha
  set b : Fin nn → ℂ := fun n => ((τ * Re n : ℝ) : ℂ) with hb
  set c : Fin nn → ℂ := fun n => (((1 + 1 / 10 ^ 10) * eta n + τ * Re n : ℝ) : ℂ) with hc
  have w9 : ∀ n, 0 ≤ 9 * W n := fun n => by have := W0 n; positivity
  have h := mink_norm (fun n => 9 * W n) a b c w9 (fun n => by
    have e : c n = a n + b n := by simp only [ha, hb, hc]; push_cast; ring
    rw [e]; exact norm_add_le _ _)
  have na : ∀ n, ‖a n‖ ^ 2 = ((1 + 1 / 10 ^ 10) * eta n) ^ 2 := fun n => by
    simp only [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have nb : ∀ n, ‖b n‖ ^ 2 = (τ * Re n) ^ 2 := fun n => by
    simp only [hb, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have nc : ∀ n, ‖c n‖ ^ 2 = ((1 + 1 / 10 ^ 10) * eta n + τ * Re n) ^ 2 := fun n => by
    simp only [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [na, nb, nc] at h
  have l : ∑ n, W n * Re n ^ 2 * (9 * ((1 + 1 / 10 ^ 10) * eta n / Re n + τ) ^ 2) =
      ∑ n, 9 * W n * ((1 + 1 / 10 ^ 10) * eta n + τ * Re n) ^ 2 :=
    Finset.sum_congr rfl fun n _ => by
      have := hz n
      field_simp
  rw [l]
  have t1 : Real.sqrt (∑ n, 9 * W n * ((1 + 1 / 10 ^ 10) * eta n) ^ 2) ≤
      Real.sqrt (∑ n, W n * (12 * eta n ^ 2)) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ => ?_)
    have k : 9 * (1 + 1 / 10 ^ 10) ^ 2 ≤ (12 : ℝ) := by norm_num
    have := mul_le_mul_of_nonneg_left k (mul_nonneg (W0 n) (sq_nonneg (eta n)))
    linarith
  have t2 : Real.sqrt (∑ n, 9 * W n * (τ * Re n) ^ 2) ≤ 1 / 10 ^ 110 := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have each : ∀ n ∈ Finset.univ, 9 * W n * (τ * Re n) ^ 2 ≤ 9 * (102 / 100 * 10 ^ 88) * τ ^ 2 := by
      intro n _
      have := mul_le_mul_of_nonneg_left (W1 n) (show 0 ≤ 9 * τ ^ 2 by positivity)
      linarith
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have n4 : (nn : ℝ) ≤ 10 ^ 4 := by exact_mod_cast hnn
    have m := mul_le_mul_of_nonneg_right n4 (show 0 ≤ 9 * (102 / 100 * 10 ^ 88) * τ ^ 2 by positivity)
    refine m.trans ?_
    have s : τ ≤ 3 * 10 ^ 7 * (1 / 10 ^ 200) := by
      rw [hτ]; exact mul_le_mul_of_nonneg_left eta_200 (by positivity)
    have s2 := pow_le_pow_left₀ τ0 s 2
    have s3 := mul_le_mul_of_nonneg_left s2 (show (0 : ℝ) ≤ 10 ^ 4 * (9 * (102 / 100 * 10 ^ 88)) by positivity)
    refine le_trans (le_of_eq (by ring)) (s3.trans ?_)
    norm_num
  linarith

end cell_bounds

end adjoint.adjoint_defect
