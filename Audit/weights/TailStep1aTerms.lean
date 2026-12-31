import Audit.weights.TailStep1aRows

/-!
# `weights/tail.py`: `tail_enclosures`, step 1a, and the contract of the page

Page: `tail.md`, `tail_enclosures`, proof, step 1a. A constant whose double `2 t` is `+∞` is `≥ 2^1022`, and the
terms with this divisor are held as 0. Their exact values are below `10^-30` because all rows of the entry `T` of the
class `L+1` of the same cell are finite:

* `s1 ε+ ≤ 2^513` from the square in the third term of row 1, `μ+ ≤ 2^513` from the square in row 3;
* every graded sum of the arrays `X` is at most `2^142`;
* for `t0` and `t2` the bracket of row 1 of `T` holds the product of `s1 ε+`, the constant and `|ω|` (or `|∇ω|`).

The page bounds the term with `t0` through `|ω| ≤ Σ|ω_β|`. `AtPoint` does not have this inequality; here the bound
comes from the bracket of row 1 of `T`, which gives the same.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common

namespace weights.tail

open private a1E a2E a3E b1E b2E th1E innerE c1E c2s c2E c3E c4E d1E d2E f1E f2E f3s f3E f4E f5E f6E thetaE AE TAE
  AAE TAAE BE TBE zeroE two four half areaF velF gradF scaledF sEps sUp2 Pq Gq g_x g_half g_one g_dbl g_sup g_sEps
  g_sUp2 g_area g_vel g_sq g_c1 g_c2 g_c3 g_c4 g_d2 g_f1 g_f2 g_f3 gd_grad gd_scaled g_zero term_nn nn_add nn_zero
  fadd fsub fmul fdiv sq_facts factor_float factor_nonneg row0_bound class_bounds row_of zero_val rowE_fin c_fin
  c_bound omega_bound flag_nonneg
  from Audit.weights.tail

namespace Step1a

variable {n : ℕ}

/-! ### A divisor that is `+∞` -/

/-- `v` if the double `2 t` is finite, else 0: the exact value of the held term. -/
noncomputable def keep (M : ArithModel) (t : Float64Val) (v : ℝ) : ℝ :=
  open Classical in if (M.mul_rn float64Two t).IsFin then v else 0

lemma keep_nonneg (M : ArithModel) {t : Float64Val} {v : ℝ} (h : 0 ≤ v) : 0 ≤ keep M t v := by
  unfold keep; split_ifs; exacts [h, le_rfl]

lemma keep_loss (M : ArithModel) {t : Float64Val} {v e : ℝ} (e0 : 0 ≤ e)
    (h : ¬(M.mul_rn float64Two t).IsFin → v ≤ e) : v - keep M t v ≤ e := by
  unfold keep; split_ifs with c
  · rw [sub_self]; exact e0
  · rw [sub_zero]; exact h c

lemma gd_keep (M : ArithModel) {k : ℕ} {X : ℝ} {num : FE} {t : Float64Val} (t0 : t.IsFin ∧ 0 < t.val)
    (fin : (M.mul_rn float64Two t).IsFin → Gd M k X (.div num (.mul (.f float64Two) (.f t)))) :
    Gd M k (keep M t X) (.div num (.mul (.f float64Two) (.f t))) := by
  unfold keep
  split_ifs with h
  · exact fin h
  refine ⟨le_rfl, fun _ f => ?_⟩
  have nf : (num.ev M).IsFin := div_rn_isFin_left M (a := num.ev M) (b := M.mul_rn float64Two t) f
  have top : M.mul_rn float64Two t = .posInf := by
    have two : float64Two.IsFin := trivial
    rw [mul_rn_finite M two t0.1] at h ⊢
    rw [roundRNVal_isFin_iff] at h
    unfold roundRNVal
    rw [dif_neg h, if_pos]
    rw [val_float64Two]; exact mul_pos two_pos t0.2
  have z : ((FE.div num (.mul (.f float64Two) (.f t))).ev M).val = 0 := by
    obtain ⟨a, ha, e⟩ := exists_finite_of_isFin nf
    change (M.div_rn (num.ev M) (M.mul_rn float64Two t)).val = 0
    rw [top, e, M.div_rn_fin_posInf]
    rfl
  rw [z]
  exact ⟨by rw [mul_zero], by rw [zero_mul]⟩

/-! ### The terms under `PageData` -/

section K
variable (M : ArithModel) {C : Cell n} (D : PageData M C) {h : Held} (R : Run M C h) (N : Nonneg h)
include D R N

lemma k_sup : Gd M 1 (S1 C) (.f h.s_up) := g_sup (C := unit C) (h := unitH h) M (data1 M D) (run1 M R)
lemma k_sq : Gd M 9 (C.L0.val ^ 2) (.f h.L0sq) := g_sq (C := unit C) (h := unitH h) M (data1 M D) (run1 M R)
lemma k_area (x : Float64Val) (hx : 0 ≤ x.val) : Gd M 5 (ax C x.val) (areaF h x) :=
  g_area (C := unit C) (h := unitH h) M (data1 M D) (run1 M R) x hx
lemma k_vel (x : Float64Val) (hx : 0 ≤ x.val) : Gd M 3 (C.t_up.val * S1 C * x.val) (velF h x) :=
  g_vel (C := unit C) (h := unitH h) M (data1 M D) (run1 M R) x hx
lemma k_sEps : Gd M 2 (sE C h) (sEps h) := g_sEps (C := unit C) (h := unitH h) M (data1 M D) (run1 M R) (nn1 N)
lemma k_sUp2 : Gd M 3 (S1 C * S1 C) (sUp2 h) := g_sUp2 (C := unit C) (h := unitH h) M (data1 M D) (run1 M R) (nn1 N)
lemma k_c1 : Gd M 3 (vc1 C h) (c1E h) := g_c1 (C := unit C) (h := unitH h) M (data1 M D) (run1 M R) (nn1 N)
lemma k_c2 : Gd M 15 (vc2 C h) (c2E M h) := g_c2 (C := unit C) (h := unitH h) M (data1 M D) (run1 M R) (nn1 N)
lemma k_c3 : Gd M 14 (vc3 C h) (c3E M h) := g_c3 (C := unit C) (h := unitH h) M (data1 M D) (run1 M R) (nn1 N)
lemma k_c4 : Gd M 28 (vc4 C h) (c4E M h) := g_c4 (C := unit C) (h := unitH h) M (data1 M D) (run1 M R) (nn1 N)
lemma k_d2 : Gd M 1 (vd2 C) (d2E h) := g_d2 (C := unit C) (h := unitH h) M (data1 M D) (run1 M R) (nn1 N)
lemma k_f1 (S2p : C.t_lo.val = 0 → 0 < S2 C) : Gd M 21 (vf1 C h) (f1E h) :=
  g_f1 (C := unit C) (h := unitH h) M (data1 M D) (run1 M R) (nn1 N) S2p
lemma k_f2 : Gd M 13 (vf2 C h (1 - C.c_mu.val)) (f2E h) := g_f2 (C := unit C) (h := unitH h) M (data1 M D) (run1 M R) (nn1 N)
lemma k_f3 : Gd M 13 (vf3 C h) (f3E M h) := g_f3 (C := unit C) (h := unitH h) M (data1 M D) (run1 M R) (nn1 N)
lemma k_grad {cube x : Float64Val} (hc : cube ∈ Lib.rel (sOf M C.t_lo).IsFin (8 * u) ((sOf M C.t_lo).val ^ 3))
    (x0 : 0 ≤ x.val) : Gd M 25 (Gq C x.val) (gradF h cube x) := gd_grad M (data1 M D) (run1 M R) hc x0
lemma k_scaled (S2p : C.t_lo.val = 0 → 0 < S2 C) {x : Float64Val} (x0 : 0 ≤ x.val) :
    Gd M 14 (Pq C x.val) (scaledF h x) := gd_scaled M (data1 M D) (run1 M R) S2p x0

/-! The seven terms with one of the six divisors. -/

lemma va1_nonneg : 0 ≤ va1 C h := div_nonneg ((k_sEps M D R N).mul (k_area M D R N _ N.gWf)).1
  (mul_pos two_pos D.t1.2).le
lemma va2_nonneg : 0 ≤ va2 C h := div_nonneg ((k_sEps M D R N).mul (k_area M D R N _ N.oWf)).1
  (mul_pos two_pos D.t3.2).le
lemma va3_nonneg : 0 ≤ va3 C h := div_nonneg
  (((k_sUp2 M D R N).mul (g_x M N.M)).mul (k_vel M D R N _ N.Wf)).1 (mul_pos two_pos D.t4.2).le
lemma vb1_nonneg (S2p : C.t_lo.val = 0 → 0 < S2 C) : 0 ≤ vb1 C h := div_nonneg
  (((k_sEps M D R N).mul (k_scaled M D R N S2p N.gGf)).mul (g_x M N.flagF)).1 (mul_pos two_pos D.t2.2).le
lemma vb2_nonneg : 0 ≤ vb2 C h := div_nonneg (((k_sUp2 M D R N).mul (g_x M N.gAll)).mul (g_x M N.gWf)).1
  (mul_pos two_pos D.eta.2).le
lemma vd1_nonneg : 0 ≤ vd1 C h := div_nonneg ((k_sEps M D R N).mul (k_area M D R N _ D.omega_sup.2)).1
  (mul_pos two_pos D.t0.2).le
lemma vf6_nonneg : 0 ≤ vf6 C h := div_nonneg
  ((k_sUp2 M D R N).mul ((g_x M N.gAll).mul (g_x M N.gAll))).1 (mul_pos two_pos D.eta.2).le

lemma k_a1 : Gd M 10 (keep M C.t1 (va1 C h)) (a1E h) := by
  have t : h.t1 = C.t1 := by rw [R.held]; rfl
  unfold a1E two; rw [t]
  refine gd_keep M D.t1 fun f => ?_
  exact (((k_sEps M D R N).mul (k_area M D R N _ N.gWf)).div (g_dbl M D.t1.2.le)
    (mul_pos two_pos D.t1.2) f).mono (by norm_num)
lemma k_a2 : Gd M 10 (keep M C.t3 (va2 C h)) (a2E h) := by
  have t : h.t3 = C.t3 := by rw [R.held]; rfl
  unfold a2E two; rw [t]
  refine gd_keep M D.t3 fun f => ?_
  exact (((k_sEps M D R N).mul (k_area M D R N _ N.oWf)).div (g_dbl M D.t3.2.le)
    (mul_pos two_pos D.t3.2) f).mono (by norm_num)
lemma k_a3 : Gd M 10 (keep M C.t4 (va3 C h)) (a3E h) := by
  have t : h.t4 = C.t4 := by rw [R.held]; rfl
  unfold a3E two; rw [t]
  refine gd_keep M D.t4 fun f => ?_
  exact ((((k_sUp2 M D R N).mul (g_x M N.M)).mul (k_vel M D R N _ N.Wf)).div (g_dbl M D.t4.2.le)
    (mul_pos two_pos D.t4.2) f).mono (by norm_num)
lemma k_b1 (S2p : C.t_lo.val = 0 → 0 < S2 C) : Gd M 20 (keep M C.t2 (vb1 C h)) (b1E h) := by
  have t : h.t2 = C.t2 := by rw [R.held]; rfl
  unfold b1E two; rw [t]
  refine gd_keep M D.t2 fun f => ?_
  exact ((((k_sEps M D R N).mul (k_scaled M D R N S2p N.gGf)).mul (g_x M N.flagF)).div (g_dbl M D.t2.2.le)
    (mul_pos two_pos D.t2.2) f).mono (by norm_num)
lemma k_b2 : Gd M 7 (keep M C.eta (vb2 C h)) (b2E h) := by
  have t : h.eta = C.eta := by rw [R.held]; rfl
  unfold b2E two; rw [t]
  refine gd_keep M D.eta fun f => ?_
  exact ((((k_sUp2 M D R N).mul (g_x M N.gAll)).mul (g_x M N.gWf)).div (g_dbl M D.eta.2.le)
    (mul_pos two_pos D.eta.2) f).mono (by norm_num)
lemma k_d1 : Gd M 10 (keep M C.t0 (vd1 C h)) (d1E h) := by
  have t : h.t0 = C.t0 := by rw [R.held]; rfl
  have o : h.omega_sup = C.omega_sup := by rw [R.held]; rfl
  unfold d1E two; rw [t, o]
  refine gd_keep M D.t0 fun f => ?_
  exact (((k_sEps M D R N).mul (k_area M D R N _ D.omega_sup.2)).div (g_dbl M D.t0.2.le)
    (mul_pos two_pos D.t0.2) f).mono (by norm_num)
lemma k_f6 : Gd M 7 (keep M C.eta (vf6 C h)) (f6E h) := by
  have t : h.eta = C.eta := by rw [R.held]; rfl
  unfold f6E two; rw [t]
  refine gd_keep M D.eta fun f => ?_
  exact (((k_sUp2 M D R N).mul ((g_x M N.gAll).mul (g_x M N.gAll))).div (g_dbl M D.eta.2.le)
    (mul_pos two_pos D.eta.2) f).mono (by norm_num)

lemma k_inner : Gd M 33 (vinner C h) (innerE M h) := by
  have e0 : h.t0 = C.t0 := by rw [R.held]; rfl
  have e1 : h.t1 = C.t1 := by rw [R.held]; rfl
  have e2 : h.t2 = C.t2 := by rw [R.held]; rfl
  have e3 : h.t3 = C.t3 := by rw [R.held]; rfl
  have eo : h.omega_sup = C.omega_sup := by rw [R.held]; rfl
  have hh := g_half M
  unfold innerE half vinner; rw [e0, e1, e2, e3, eo]
  have p0 := hh.mul ((g_one M).add (g_x M D.t0.2.le))
  have p1 := p0.mul (k_area M D R N _ D.omega_sup.2)
  have p2 := (hh.mul (g_x M D.t1.2.le)).mul (k_area M D R N _ N.gWb)
  have p3 := ((hh.mul (g_x M D.t2.2.le)).mul (k_grad M D R N R.cubeB N.gGb)).mul (g_x M N.flagB)
  have p4 := (hh.mul (g_x M D.t3.2.le)).mul (k_area M D R N _ N.oWb)
  exact ((k_sEps M D R N).mul ((((( g_x M N.aU).add p1).add p2).add p3).add p4)).mono (by norm_num)
lemma k_f4 : Gd M 17 (vf4 C h) (f4E M h) := by
  have t : h.t4 = C.t4 := by rw [R.held]; rfl
  unfold f4E half vf4; rw [t]
  exact (((k_sq M D R N).mul (g_x M N.M)).mul ((g_x M N.aU).add
    (((g_half M).mul (g_x M D.t4.2.le)).mul (k_vel M D R N _ N.Wb)))).mono (by norm_num)
lemma k_f5 : Gd M 17 (vf5 C h) (f5E M h) := by
  have t : h.eta = C.eta := by rw [R.held]; rfl
  unfold f5E half vf5; rw [t]
  exact (((((g_half M).mul (g_x M D.eta.2.le)).mul (k_sq M D R N)).mul (k_sUp2 M D R N)).mul
    ((g_x M N.M).mul (g_x M N.M))).mono (by norm_num)
end K

/-- The exact sum of the moduli of the held terms of row 3, without the terms that are held as 0. -/
noncomputable def moduli' (M : ArithModel) (C : Cell n) (h : Held) : ℝ :=
  0 + keep M C.t2 (vb1 C h) + keep M C.eta (vb2 C h) +
    (if C.member then vf1 C h + vf2 C h (1 - C.c_mu.val) + vf3 C h + vf4 C h + vf5 C h + keep M C.eta (vf6 C h)
     else 0)

section Rows
variable (M : ArithModel) {C : Cell n} (D : PageData M C) {h : Held} (R : Run M C h) (N : Nonneg h)
include D R N

lemma rowA_in' : ∃ Ts, RowIn M 37 (AE M h) (TAE M h)
    (if C.member then 0 - keep M C.t1 (va1 C h) + vc1 C h - vc2 C h - vc3 C h - vinner C h - vc4 C h else 0 - keep M C.t1 (va1 C h)) Ts := by
  have hm : h.member = C.member := by rw [R.held]; rfl
  have z := g_zero M
  have a1 := k_a1 M D R N
  unfold AE TAE
  rw [hm]
  by_cases m : C.member = true
  · simp only [m, if_true]
    have c1 := k_c1 M D R N
    have c2 := k_c2 M D R N
    have c3 := k_c3 M D R N
    have i := k_inner M D R N
    have c4 := k_c4 M D R N
    refine ⟨_, ⟨(((((((Sg.ofGd z).sub (Sg.ofGd a1)).add (Sg.ofGd c1)).sub (Sg.ofGd c2)).sub (Sg.ofGd c3)).sub
      (Sg.ofGd i)).sub (Sg.ofGd c4)).mono (by norm_num),
      ((((((z.add a1).add c1).add c2).add c3).add i).add c4).mono (by norm_num), fun k f => ?_⟩⟩
    obtain ⟨⟨⟨⟨⟨⟨-, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := k
    obtain ⟨f5, t6⟩ := fsub M f
    obtain ⟨f4, t5⟩ := fsub M f5
    obtain ⟨f3, t4⟩ := fsub M f4
    obtain ⟨f2, t3⟩ := fsub M f3
    obtain ⟨f1, t2⟩ := fadd M f2
    obtain ⟨-, t1⟩ := fsub M f1
    exact nn_add M (nn_add M (nn_add M (nn_add M (nn_add M (nn_add M (nn_zero M) (term_nn M a1 k1 t1))
      (term_nn M c1 k2 t2)) (term_nn M c2 k3 t3)) (term_nn M c3 k4 t4)) (term_nn M i k5 t5))
      (term_nn M c4 k6 t6)
  · simp only [m, if_false, Bool.false_eq_true]
    refine ⟨_, ⟨((Sg.ofGd z).sub (Sg.ofGd a1)).mono (by norm_num), (z.add a1).mono (by norm_num),
      fun k f => ?_⟩⟩
    obtain ⟨-, k1⟩ := k
    obtain ⟨-, t1⟩ := fsub M f
    exact nn_add M (nn_zero M) (term_nn M a1 k1 t1)

lemma rowAA_in' : ∃ Ts, RowIn M 14 (AAE h) (TAAE h)
    (if C.member then 0 - keep M C.t3 (va2 C h) - keep M C.t4 (va3 C h) - keep M C.t0 (vd1 C h) - vd2 C else 0 - keep M C.t3 (va2 C h) - keep M C.t4 (va3 C h)) Ts := by
  have hm : h.member = C.member := by rw [R.held]; rfl
  have z := g_zero M
  have a2 := k_a2 M D R N
  have a3 := k_a3 M D R N
  unfold AAE TAAE
  rw [hm]
  by_cases m : C.member = true
  · simp only [m, if_true]
    have d1 := k_d1 M D R N
    have d2 := k_d2 M D R N
    refine ⟨_, ⟨((((Sg.ofGd z).sub (Sg.ofGd a2)).sub (Sg.ofGd a3)).sub (Sg.ofGd d1)).sub (Sg.ofGd d2)
      |>.mono (by norm_num), ((((z.add a2).add a3).add d1).add d2).mono (by norm_num), fun k f => ?_⟩⟩
    obtain ⟨⟨⟨⟨-, k1⟩, k2⟩, k3⟩, k4⟩ := k
    obtain ⟨f3, t4⟩ := fsub M f
    obtain ⟨f2, t3⟩ := fsub M f3
    obtain ⟨f1, t2⟩ := fsub M f2
    obtain ⟨-, t1⟩ := fsub M f1
    exact nn_add M (nn_add M (nn_add M (nn_add M (nn_zero M) (term_nn M a2 k1 t1)) (term_nn M a3 k2 t2))
      (term_nn M d1 k3 t3)) (term_nn M d2 k4 t4)
  · simp only [m, if_false, Bool.false_eq_true]
    refine ⟨_, ⟨((Sg.ofGd z).sub (Sg.ofGd a2)).sub (Sg.ofGd a3) |>.mono (by norm_num),
      ((z.add a2).add a3).mono (by norm_num), fun k f => ?_⟩⟩
    obtain ⟨⟨-, k1⟩, k2⟩ := k
    obtain ⟨f1, t2⟩ := fsub M f
    obtain ⟨-, t1⟩ := fsub M f1
    exact nn_add M (nn_add M (nn_zero M) (term_nn M a2 k1 t1)) (term_nn M a3 k2 t2)

lemma rowB_in' (S2p : C.t_lo.val = 0 → 0 < S2 C) : RowIn M 28 (BE M h) (TBE M h)
    (if C.member then 0 - keep M C.t2 (vb1 C h) - keep M C.eta (vb2 C h) - vf1 C h + vf2 C h (1 - C.c_mu.val) - vf3 C h - vf4 C h - vf5 C h
      - keep M C.eta (vf6 C h) else 0 - keep M C.t2 (vb1 C h) - keep M C.eta (vb2 C h)) (moduli' M C h) := by
  have hm : h.member = C.member := by rw [R.held]; rfl
  have z := g_zero M
  have b1 := k_b1 M D R N S2p
  have b2 := k_b2 M D R N
  unfold BE TBE moduli'
  rw [hm]
  by_cases m : C.member = true
  · simp only [m, if_true]
    have e1 := k_f1 M D R N S2p
    have e2 := k_f2 M D R N
    have e3 := k_f3 M D R N
    have e4 := k_f4 M D R N
    have e5 := k_f5 M D R N
    have e6 := k_f6 M D R N
    have S := ((((((((Sg.ofGd z).sub (Sg.ofGd b1)).sub (Sg.ofGd b2)).sub (Sg.ofGd e1)).add (Sg.ofGd e2)).sub
      (Sg.ofGd e3)).sub (Sg.ofGd e4)).sub (Sg.ofGd e5)).sub (Sg.ofGd e6)
    have T := (((((((z.add b1).add b2).add e1).add e2).add e3).add e4).add e5).add e6
    have eq : 0 + keep M C.t2 (vb1 C h) + keep M C.eta (vb2 C h) + (vf1 C h + vf2 C h (1 - C.c_mu.val) + vf3 C h + vf4 C h + vf5 C h
        + keep M C.eta (vf6 C h)) = 0 + keep M C.t2 (vb1 C h) + keep M C.eta (vb2 C h) + vf1 C h + vf2 C h (1 - C.c_mu.val) + vf3 C h + vf4 C h + vf5 C h
        + keep M C.eta (vf6 C h) := by ring
    rw [eq]
    refine ⟨S.mono (by norm_num), T.mono (by norm_num), fun k f => ?_⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := k
    obtain ⟨f7, t8⟩ := fsub M f
    obtain ⟨f6, t7⟩ := fsub M f7
    obtain ⟨f5, t6⟩ := fsub M f6
    obtain ⟨f4, t5⟩ := fsub M f5
    obtain ⟨f3, t4⟩ := fadd M f4
    obtain ⟨f2, t3⟩ := fsub M f3
    obtain ⟨f1, t2⟩ := fsub M f2
    obtain ⟨-, t1⟩ := fsub M f1
    exact nn_add M (nn_add M (nn_add M (nn_add M (nn_add M (nn_add M (nn_add M (nn_add M (nn_zero M)
      (term_nn M b1 k1 t1)) (term_nn M b2 k2 t2)) (term_nn M e1 k3 t3)) (term_nn M e2 k4 t4))
      (term_nn M e3 k5 t5)) (term_nn M e4 k6 t6)) (term_nn M e5 k7 t7)) (term_nn M e6 k8 t8)
  · simp only [m, if_false, Bool.false_eq_true, add_zero]
    refine ⟨((Sg.ofGd z).sub (Sg.ofGd b1)).sub (Sg.ofGd b2) |>.mono (by norm_num),
      ((z.add b1).add b2).mono (by norm_num), fun k f => ?_⟩
    obtain ⟨⟨-, k1⟩, k2⟩ := k
    obtain ⟨f1, t2⟩ := fsub M f
    obtain ⟨-, t1⟩ := fsub M f1
    exact nn_add M (nn_add M (nn_zero M) (term_nn M b1 k1 t1)) (term_nn M b2 k2 t2)

end Rows

end Step1a

end weights.tail
