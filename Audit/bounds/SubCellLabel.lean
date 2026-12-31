import Audit.bounds.SubCellNodes

/-!
# `_sub_cell_suprema`: `cos`, the `kappa` of line 414

Page: `second_model_suprema.md`, section `_sub_cell_suprema`, step 3.

`mathCos_ok`: `math.cos` of the sampling angle. `kappa_low`: the computed `kappa` is not below
`72 u (n_t² max(1, 1/r_t) + n_x² max(1, 2/r_x))`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-! ## `cos`, `ez_t`, `ez_x` -/

lemma mathCos_ok {n m : ℕ} (hm : m = 8 * n + 1) (n1 : n ≤ 64) {cv : Float64Val} (h : cv ∈ mathCos M n m)
    (cf : cv.IsFin) :
    0 < cv.val ∧ cv.val ≤ Real.cos (Real.pi * (n : ℝ) / (2 * (m : ℝ))) * (1 + 10 * u) ∧
      98 / 100 ≤ Real.cos (Real.pi * (n : ℝ) / (2 * (m : ℝ))) := by
  have u0 := u_pos
  have u1 := u_small
  have pi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have pi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  set a := Real.pi * (n : ℝ) / (2 * (m : ℝ)) with ha
  have mr : (m : ℝ) = 8 * n + 1 := by rw [hm]; push_cast; ring
  have mp : (0 : ℝ) < m := by rw [mr]; positivity
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have a1 : a ≤ 1964 / 10000 := by
    rw [ha, div_le_iff₀ (by positivity), mr]
    have := mul_le_mul_of_nonneg_right pi4.le (by positivity : (0 : ℝ) ≤ (n : ℝ))
    norm_num at this ⊢; linarith
  have ca : 98 / 100 ≤ Real.cos a := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := a)
    have h2 := pow_le_pow_left₀ a0 a1 2
    norm_num at h2 ⊢; linarith
  unfold mathCos at h
  obtain ⟨thf, bound⟩ := h cf
  set th := M.div_rn (M.mul_rn (lit M Real.pi) (lit M n)) (lit M (((2 * m : ℕ)) : ℝ)) with hth
  obtain ⟨nf, nv⟩ := lit_nat M (k := n) (by omega)
  obtain ⟨mf, mv⟩ := lit_nat M (k := 2 * m) (by omega)
  obtain ⟨pf, pv⟩ := lit_small M (x := Real.pi) (by
    rw [abs_of_pos Real.pi_pos]; norm_num at pi4 ⊢; linarith)
  have mne : (lit M (((2 * m : ℕ)) : ℝ)).val ≠ 0 := by
    rw [mv]; push_cast; positivity
  have numf : (M.mul_rn (lit M Real.pi) (lit M n)).IsFin := by
    by_contra c
    have : th.IsFin → _ := div_rn_isFin_left M (a := M.mul_rn (lit M Real.pi) (lit M n))
      (b := lit M (((2 * m : ℕ)) : ℝ))
    exact c (this thf)
  have thv : th.val = M.rn (M.rn (M.rn Real.pi * n) / (2 * m : ℕ)) := by
    rw [hth, div_rn_val M numf mf thf, mul_rn_val M numf, pv, nv, mv]
  have pr := rn_two M (x := Real.pi) (tiny (by norm_num at pi3 ⊢; linarith))
  have close : |th.val - a| ≤ u := by
    rcases Nat.eq_zero_or_pos n with z | p
    · have a00 : a = 0 := by rw [ha, z]; simp
      rw [thv, z, a00]
      simp [rn_zero, u0.le]
    have nr : (1 : ℝ) ≤ n := by exact_mod_cast p
    have x1 : 1 / 10 ^ 300 ≤ M.rn Real.pi * n := by
      have h3 : (3 : ℝ) ≤ M.rn Real.pi := by
        refine le_trans ?_ pr.1
        have := mul_le_mul (show (1 : ℝ) - 1 / 10 ^ 15 ≤ 1 - u by linarith) pi3.le (by norm_num) one_sub_u_nonneg
        norm_num at this ⊢; linarith
      have := mul_le_mul h3 nr zero_le_one (le_trans (by norm_num) h3)
      exact tiny (le_trans (by norm_num) this)
    have r1 := rn_two M x1
    have m2 : (((2 * m : ℕ)) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    have y1 : 1 / 10 ^ 300 ≤ M.rn (M.rn Real.pi * n) / (2 * m : ℕ) := by
      have big : (2 : ℝ) ≤ M.rn (M.rn Real.pi * n) := by
        refine le_trans ?_ r1.1
        have h3 : (3 : ℝ) ≤ M.rn Real.pi * n := by
          have h4 : (3 : ℝ) ≤ M.rn Real.pi := by
            refine le_trans ?_ pr.1
            have := mul_le_mul (show (1 : ℝ) - 1 / 10 ^ 15 ≤ 1 - u by linarith) pi3.le (by norm_num)
              one_sub_u_nonneg
            norm_num at this ⊢; linarith
          have := mul_le_mul h4 nr zero_le_one (le_trans (by norm_num) h4)
          linarith
        have := mul_le_mul (show (1 : ℝ) - 1 / 10 ^ 15 ≤ 1 - u by linarith) h3 (by norm_num) one_sub_u_nonneg
        norm_num at this ⊢; linarith
      have mle : (((2 * m : ℕ)) : ℝ) ≤ 2000 := by
        have : 2 * m ≤ 2000 := by omega
        exact_mod_cast this
      rw [div_le_div_iff₀ (by positivity) (by rw [m2]; positivity)]
      have h5 : (10 : ℝ) ^ 4 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have h6 := mul_le_mul big h5 (by positivity) (le_trans (by norm_num) big)
      rw [one_mul]
      exact le_trans mle (le_trans (by norm_num) h6)
    have r2 := rn_two M y1
    rw [← thv, m2] at r2
    have qa : M.rn Real.pi * n / (2 * m) = a * (M.rn Real.pi / Real.pi) := by
      rw [ha]; have := Real.pi_pos.ne'; field_simp
    have mp2 : (0 : ℝ) < 2 * m := by positivity
    have hi : th.val ≤ a * (1 + u) ^ 3 := by
      refine r2.2.trans ?_
      have h1 : M.rn (M.rn Real.pi * n) / (2 * m) ≤ (1 + u) * (M.rn Real.pi * n) / (2 * m) :=
        div_le_div_of_nonneg_right r1.2 mp2.le
      have h2 : (1 + u) * (M.rn Real.pi * n) / (2 * m) ≤ (1 + u) * ((1 + u) * Real.pi * n) / (2 * m) := by
        refine div_le_div_of_nonneg_right ?_ mp2.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pr.2 (Nat.cast_nonneg _)) one_add_u_pos.le
      refine (mul_le_mul_of_nonneg_left (h1.trans h2) one_add_u_pos.le).trans (le_of_eq ?_)
      rw [ha]; ring
    have lo : a * (1 - u) ^ 3 ≤ th.val := by
      refine le_trans ?_ r2.1
      have h1 : (1 - u) * (M.rn Real.pi * n) / (2 * m) ≤ M.rn (M.rn Real.pi * n) / (2 * m) :=
        div_le_div_of_nonneg_right r1.1 mp2.le
      have h2 : (1 - u) * ((1 - u) * Real.pi * n) / (2 * m) ≤ (1 - u) * (M.rn Real.pi * n) / (2 * m) := by
        refine div_le_div_of_nonneg_right ?_ mp2.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pr.1 (Nat.cast_nonneg _)) one_sub_u_nonneg
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h2.trans h1) one_sub_u_nonneg)
      rw [ha]; ring
    have p3h : (1 + u) ^ 3 ≤ 1 + 4 * u := by
      have : u * u ≤ u / 10 ^ 6 := by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 6 by norm_num at u1 ⊢; linarith) u0.le
        linarith
      have : u * u * u ≤ u * u := mul_le_of_le_one_right (mul_nonneg u0.le u0.le) u_lt_one.le
      norm_num at *; nlinarith
    have p3l : 1 - 4 * u ≤ (1 - u) ^ 3 := by
      have := bernoulli_one_sub_u 3
      push_cast at this; linarith
    have hi' : th.val ≤ a * (1 + 4 * u) := hi.trans (mul_le_mul_of_nonneg_left p3h a0)
    have lo' : a * (1 - 4 * u) ≤ th.val := le_trans (mul_le_mul_of_nonneg_left p3l a0) lo
    have au : a * u ≤ 1964 / 10000 * u := mul_le_mul_of_nonneg_right a1 u0.le
    rw [abs_le]; constructor <;> linarith
  have lip : |Real.cos th.val - Real.cos a| ≤ |th.val - a| := by
    have := Real.lipschitzWith_cos.dist_le_mul th.val a
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this
  have cth := abs_le.1 (lip.trans close)
  have cl : 97 / 100 ≤ Real.cos th.val := by norm_num at ca u1 ⊢; linarith [cth.1]
  have cu : Real.cos th.val ≤ 1 := Real.cos_le_one _
  have err := bound (Or.inr (by
    rw [abs_of_nonneg (by linarith)]
    exact normal_of_ge (tiny (le_trans (by norm_num) cl))))
  rw [abs_of_nonneg (show 0 ≤ Real.cos th.val by linarith)] at err
  have e := abs_le.1 err
  have s : 4 * u * Real.cos th.val ≤ 4 * u := mul_le_of_le_one_right (by positivity) cu
  refine ⟨by norm_num at u1 cl ⊢; linarith [e.1], ?_, ca⟩
  have h1 : cv.val ≤ Real.cos a + 5 * u := by linarith [e.2, cth.2]
  have h2 : 5 * u ≤ Real.cos a * (10 * u) := by
    have := mul_le_mul_of_nonneg_right ca (show 0 ≤ 10 * u by positivity)
    linarith
  linarith

/-- The exact sampling factor of the zeros. -/
noncomputable def cosFactor (n : ℕ) : ℝ := 1 / Real.cos (Real.pi * (n : ℝ) / (2 * ((nodeCount n : ℕ) : ℝ)))

/-- `kappa` is at least `72 u (n_t^2 max(1, 1/h_t) + n_x^2 max(1, 2/h_x))`. -/
lemma kappa_low (ok : SubCellOk M D) {nt nx : ℕ} (t1 : nt ≤ 64) (x1 : nx ≤ 64) (kf : (kappa M D nt nx).IsFin)
    (t0 : 4 ≤ nt) :
    72 * u * ((nt : ℝ) ^ 2 * max 1 (1 / ((D.tb.val - D.ta.val) / 2))
      + (nx : ℝ) ^ 2 * max 1 (2 / ((D.hb.val - D.ha.val) / 2))) ≤ (kappa M D nt nx).val := by
  have u0 := u_pos
  have u1 := u_small
  obtain ⟨taf, tbf, haf, hbf, ltf, lxf⟩ := ok.fin
  have wT := ok.wideT
  have wX := ok.wideX
  have tab : D.ta.val ≤ D.tb.val := by
    have : (0 : ℝ) ≤ 125 / 10 ^ 9 := by norm_num
    linarith
  have hab : D.ha.val ≤ D.hb.val := by
    have : (0 : ℝ) ≤ 250 / 10 ^ 9 := by norm_num
    linarith
  have rt := centre_half M taf tbf ok.ta0 (ok.tb1.trans one_le_two) (le_trans (by norm_num) wT)
  have rx := centre_half M haf hbf ok.ha0 (ok.hb1.trans (by norm_num)) (le_trans (by norm_num) wX)
  set rT := (D.tb.val - D.ta.val) / 2 with hrT
  set rX := (D.hb.val - D.ha.val) / 2 with hrX
  have rT0 : 0 < rT := lt_of_lt_of_le (by norm_num) wT
  have rX0 : 0 < rX := lt_of_lt_of_le (by norm_num) wX
  -- one factor max(1, rn(num / least))
  have factor : ∀ (num least : Float64Val) (k r : ℝ), num.IsFin → num.val = k → 1 ≤ k → k ≤ 2 → least.IsFin →
      0 < least.val → least.val ≤ r * (1 + 3 * u) → 0 < r → r ≤ 1 → (max1 (M.div_rn num least)).IsFin →
      (1 - u) ^ 4 * max 1 (k / r) ≤ (max1 (M.div_rn num least)).val := by
    intro num least k r nf nv k1 k2 lf l0 lr r0 r1 mf
    have c1 : (1 - u) ^ 4 ≤ 1 := one_sub_u_pow_le_one 4
    have val1 : (1 : ℝ) ≤ (max1 (M.div_rn num least)).val ∧
        ((M.div_rn num least).IsFin → (M.div_rn num least).val ≤ (max1 (M.div_rn num least)).val) := by
      unfold max1 at mf ⊢
      split_ifs at mf ⊢ with h
      · have : 1 < (M.div_rn num least).val := by
          rcases e : M.div_rn num least with ⟨y, hy⟩ | _ | _ | _ <;> rw [e] at h mf
          · exact h
          all_goals exact absurd mf (by simp [Float64Val.IsFin])
        exact ⟨this.le, fun _ => le_rfl⟩
      · refine ⟨by simp [val_float64One], fun qf => ?_⟩
        rcases e : M.div_rn num least with ⟨y, hy⟩ | _ | _ | _ <;> rw [e] at h qf
        · rw [val_float64One]; exact not_lt.1 h
        all_goals exact absurd qf (by simp [Float64Val.IsFin])
    have qf : (M.div_rn num least).IsFin := by
      by_contra c
      -- the quotient is finite or above 1: it cannot be dropped
      have ne : least.val ≠ 0 := l0.ne'
      have e := div_rn_finite M nf lf ne
      rcases em (|M.rn (num.val / least.val)| ≤ omegaMax) with h | h
      · exact c (by rw [e, roundRNVal_isFin_iff]; exact h)
      have pos : 0 < num.val / least.val := div_pos (by rw [nv]; linarith) l0
      have inf : M.div_rn num least = .posInf := by
        rw [e]; unfold roundRNVal; rw [dif_neg h, if_pos pos]
      unfold max1 at mf
      rw [inf, if_pos (show Float64Val.lt float64One .posInf from trivial)] at mf
      exact mf
    have qv := div_rn_val M nf lf qf
    have q0 : 0 < k / least.val := div_pos (by linarith) l0
    have low : (1 - u) * max 1 (k / r) * (1 - u) ^ 3 ≤ (max1 (M.div_rn num least)).val := by
      rcases le_total (k / r) 1 with h | h
      · rw [max_eq_left h, mul_one]
        refine le_trans ?_ val1.1
        exact mul_le_one₀ one_sub_u_le_one (one_sub_u_pow_nonneg _) (one_sub_u_pow_le_one _)
      rw [max_eq_right h]
      have h1 : k / (r * (1 + 3 * u)) ≤ k / least.val :=
        div_le_div_of_nonneg_left (by linarith) l0 lr
      have h2 : (1 - u) ^ 3 * (k / r) ≤ k / (r * (1 + 3 * u)) := by
        have e : k / (r * (1 + 3 * u)) = k / r * (1 / (1 + 3 * u)) := by field_simp
        rw [e, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) r0.le)
        rw [le_div_iff₀ (by positivity)]
        have a : (1 - u) ^ 3 ≤ 1 - 3 * u + 3 * (u * u) := by
          have : 0 ≤ u * u * u := by positivity
          nlinarith
        have uu : u * u ≤ u / 10 ^ 6 := by
          have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 6 by norm_num at u1 ⊢; linarith) u0.le
          linarith
        have b := mul_le_mul_of_nonneg_right a (show 0 ≤ 1 + 3 * u by positivity)
        refine b.trans ?_
        have : 0 ≤ u * u * u := by positivity
        nlinarith
      have big : (1 : ℝ) / 10 ^ 300 ≤ num.val / least.val := by
        rw [nv]
        refine le_trans ?_ h1
        refine le_trans ?_ h2
        have p : (1 : ℝ) / 2 ≤ (1 - u) ^ 3 := by
          have := bernoulli_one_sub_u 3
          push_cast at this; norm_num at u1 ⊢; linarith
        have := mul_le_mul p h zero_le_one (one_sub_u_pow_nonneg 3)
        exact tiny (le_trans (by norm_num) this)
      have r2 := (rn_two M big).1
      rw [← qv] at r2
      refine le_trans ?_ (val1.2 qf)
      refine le_trans ?_ r2
      rw [nv]
      have := mul_le_mul_of_nonneg_left (h2.trans h1) one_sub_u_nonneg
      refine le_trans ?_ this
      have e : (1 - u) * (k / r) * (1 - u) ^ 3 = (1 - u) * ((1 - u) ^ 3 * (k / r)) := by ring
      rw [e]
    refine le_trans (le_of_eq ?_) low
    ring
  -- the pieces of kappa
  unfold kappa at kf ⊢
  set A := max1 (M.div_rn float64One D.leastT) with hA
  set B := max1 (M.div_rn (lit M 2) D.leastX) with hB
  set N := lit M ((((2 * nt) ^ 2 : ℕ)) : ℝ) with hN
  set K := lit M ((((2 * nx) ^ 2 : ℕ)) : ℝ) with hK
  obtain ⟨_, sumf⟩ := mul_rn_isFin_args M kf
  obtain ⟨p1f, p2f⟩ := add_rn_isFin_args M sumf
  obtain ⟨-, Af⟩ := mul_rn_isFin_args M p1f
  obtain ⟨-, Bf⟩ := mul_rn_isFin_args M p2f
  have sq : ∀ k : ℕ, k ≤ 64 → (2 * k) ^ 2 ≤ 100000 := by
    intro k hk
    have := Nat.pow_le_pow_left (show 2 * k ≤ 128 by omega) 2
    omega
  obtain ⟨Nf, Nv⟩ := lit_nat M (sq nt t1)
  obtain ⟨Kf, Kv⟩ := lit_nat M (sq nx x1)
  rw [← hN] at Nf Nv
  rw [← hK] at Kf Kv
  obtain ⟨two_f, two_v⟩ := two_lit M
  have leT : D.leastT.val ≤ rT * (1 + 3 * u) := by
    refine ok.leastT1.trans ?_
    have := (abs_le.1 rt.2.2.2).2
    linarith
  have leX : D.leastX.val ≤ rX * (1 + 3 * u) := by
    refine ok.leastX1.trans ?_
    have := (abs_le.1 rx.2.2.2).2
    linarith
  have rT1 : rT ≤ 1 := by rw [hrT]; linarith [ok.tb1, ok.ta0]
  have rX1 : rX ≤ 1 := by rw [hrX]; linarith [ok.hb1, ok.ha0]
  have fA := factor float64One D.leastT 1 rT trivial val_float64One le_rfl one_le_two ltf ok.leastT0 leT rT0 rT1 Af
  have fB := factor (lit M 2) D.leastX 2 rX two_f two_v one_le_two le_rfl lxf ok.leastX0 leX rX0 rX1 Bf
  rw [← hA] at fA
  rw [← hB] at fB
  set a := max 1 (1 / rT) with ha
  set b := max 1 (2 / rX) with hb
  have a1 : 1 ≤ a := le_max_left _ _
  have b1 : 1 ≤ b := le_max_left _ _
  have c4 : (1 : ℝ) / 2 ≤ (1 - u) ^ 4 := by
    have := bernoulli_one_sub_u 4
    push_cast at this; norm_num at u1 ⊢; linarith
  have A2 : 1 / 2 ≤ A.val := le_trans (by simpa using mul_le_mul c4 a1 zero_le_one (one_sub_u_pow_nonneg 4)) fA
  have B2 : 1 / 2 ≤ B.val := le_trans (by simpa using mul_le_mul c4 b1 zero_le_one (one_sub_u_pow_nonneg 4)) fB
  have ntr : (4 : ℝ) ≤ nt := by exact_mod_cast t0
  have Nbig : (64 : ℝ) ≤ N.val := by
    rw [Nv]; push_cast
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) (show (8 : ℝ) ≤ 2 * nt by linarith) 2
    norm_num at this ⊢; linarith
  have K0 : 0 ≤ K.val := by rw [Kv]; positivity
  have NA : 1 / 10 ^ 300 ≤ N.val * A.val := by
    have := mul_le_mul Nbig A2 (by norm_num) (le_trans (by norm_num) Nbig)
    exact tiny (le_trans (by norm_num) this)
  have p1 := (rn_two M NA).1
  rw [← mul_rn_val M p1f] at p1
  have p2 : (1 - u) * (K.val * B.val) ≤ (M.mul_rn K B).val := by
    rw [mul_rn_val M p2f]
    rcases K0.eq_or_lt with z | p
    · rw [← z]; simp [rn_zero]
    have Kbig : (1 : ℝ) ≤ K.val := by
      rw [Kv] at p ⊢
      have : 0 < (2 * nx) ^ 2 := by exact_mod_cast p
      exact_mod_cast this
    have KB : 1 / 10 ^ 300 ≤ K.val * B.val := by
      have := mul_le_mul Kbig B2 (by norm_num) (le_trans zero_le_one Kbig)
      exact tiny (le_trans (by norm_num) this)
    exact (rn_two M KB).1
  have KB0 : 0 ≤ K.val * B.val := mul_nonneg K0 (le_trans (by norm_num) B2)
  have p20 : 0 ≤ (M.mul_rn K B).val := le_trans (mul_nonneg one_sub_u_nonneg KB0) p2
  have p10 : 0 ≤ (M.mul_rn N A).val :=
    le_trans (mul_nonneg one_sub_u_nonneg (le_trans (by norm_num) NA)) p1
  have s := rn_add_ge M (isFloat64Unbounded_val p1f) (isFloat64Unbounded_val p2f) (add_nonneg p10 p20)
  rw [← add_rn_val M sumf] at s
  obtain ⟨cf', cv'⟩ := lit_small M (x := 2 / 10 ^ 15) (by rw [abs_of_nonneg (by positivity)]; norm_num)
  have c := (rn_two M (x := 2 / 10 ^ 15) (tiny (by norm_num))).1
  rw [← cv'] at c
  set c2 := lit M (2 / 10 ^ 15) with hc2
  set S := M.add_rn (M.mul_rn N A) (M.mul_rn K B) with hS
  have S32 : 32 ≤ S.val := by
    refine le_trans ?_ s
    have h1 : (33 : ℝ) ≤ N.val := le_trans (by norm_num) Nbig
    have h2 : (33 : ℝ) * (1 / 2) ≤ N.val * A.val := mul_le_mul h1 A2 (by norm_num) (le_trans (by norm_num) h1)
    have h3 : (1 - u) * (33 * (1 / 2)) ≤ (M.mul_rn N A).val :=
      le_trans (mul_le_mul_of_nonneg_left h2 one_sub_u_nonneg) p1
    have h4 : (33 : ℝ) / 2 - 1 / 10 ^ 10 ≤ (M.mul_rn N A).val := by
      refine le_trans ?_ h3; norm_num at u1 ⊢; linarith
    have Kbig : (33 : ℝ) - 1 / 10 ^ 10 ≤ (M.mul_rn N A).val + (M.mul_rn K B).val + 33 / 2 := by linarith
    have h5 : (33 : ℝ) ≤ N.val * A.val + 100 := by linarith
    have NA64 : (32 : ℝ) + 1 / 10 ≤ (M.mul_rn N A).val + (M.mul_rn K B).val := by
      -- `A.val ≥ 1`, so the first product is at least `64 (1 - u)`
      have A1 : 1 ≤ A.val := by
        rw [hA]; unfold max1
        split_ifs with h
        · have Af' : (M.div_rn float64One D.leastT).IsFin := by
            have := Af
            rw [hA] at this; unfold max1 at this; rwa [if_pos h] at this
          rcases e : M.div_rn float64One D.leastT with ⟨y, hy⟩ | _ | _ | _ <;> rw [e] at h Af'
          · exact le_of_lt h
          all_goals exact absurd Af' (by simp [Float64Val.IsFin])
        · simp [val_float64One]
      have h6 : (64 : ℝ) ≤ N.val * A.val := by
        have := mul_le_mul Nbig A1 zero_le_one (le_trans (by norm_num) Nbig)
        linarith
      have h7 : (1 - u) * 64 ≤ (M.mul_rn N A).val :=
        le_trans (mul_le_mul_of_nonneg_left h6 one_sub_u_nonneg) p1
      have : (32 : ℝ) + 1 / 10 ≤ (1 - u) * 64 := by norm_num at u1 ⊢; linarith
      linarith
    have := mul_le_mul_of_nonneg_left NA64 one_sub_u_nonneg
    refine le_trans ?_ this
    norm_num at u1 ⊢; linarith
  have c0 : 1 / 10 ^ 15 ≤ c2.val := by
    refine le_trans ?_ c; norm_num at u1 ⊢; linarith
  have cS : 1 / 10 ^ 300 ≤ c2.val * S.val := by
    have := mul_le_mul c0 S32 (by norm_num) (le_trans (by norm_num) c0)
    exact tiny (le_trans (by norm_num) this)
  have fin := (rn_two M cS).1
  rw [← mul_rn_val M kf] at fin
  refine le_trans ?_ fin
  -- collect
  have S1 : (1 - u) ^ 2 * (N.val * A.val + K.val * B.val) ≤ S.val := by
    refine le_trans ?_ s
    rw [pow_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg
    rw [mul_add]; exact add_le_add p1 p2
  have NAB : (1 - u) ^ 4 * (N.val * a + K.val * b) ≤ N.val * A.val + K.val * B.val := by
    rw [mul_add]
    have N0 : 0 ≤ N.val := le_trans (by norm_num) Nbig
    refine add_le_add (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left fA N0))
      (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left fB K0))
  have all : (1 - u) * ((1 - u) * (2 / 10 ^ 15) * ((1 - u) ^ 2 * ((1 - u) ^ 4 * (N.val * a + K.val * b)))) ≤
      (1 - u) * (c2.val * S.val) := by
    refine mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg
    refine mul_le_mul c (le_trans (mul_le_mul_of_nonneg_left NAB (one_sub_u_pow_nonneg 2)) S1) ?_
      (le_trans (by norm_num) c0)
    have : 0 ≤ N.val * a + K.val * b := add_nonneg
      (mul_nonneg (le_trans (by norm_num) Nbig) (le_trans zero_le_one a1))
      (mul_nonneg K0 (le_trans zero_le_one b1))
    exact mul_nonneg (one_sub_u_pow_nonneg 2) (mul_nonneg (one_sub_u_pow_nonneg 4) this)
  refine le_trans ?_ all
  have e : (1 - u) * ((1 - u) * (2 / 10 ^ 15) * ((1 - u) ^ 2 * ((1 - u) ^ 4 * (N.val * a + K.val * b)))) =
      (1 - u) ^ 8 * (8 / 10 ^ 15) * ((nt : ℝ) ^ 2 * a + (nx : ℝ) ^ 2 * b) := by
    rw [Nv, Kv]; push_cast; ring
  rw [e]
  have X0 : 0 ≤ (nt : ℝ) ^ 2 * a + (nx : ℝ) ^ 2 * b :=
    add_nonneg (mul_nonneg (sq_nonneg _) (le_trans zero_le_one a1))
      (mul_nonneg (sq_nonneg _) (le_trans zero_le_one b1))
  refine mul_le_mul_of_nonneg_right ?_ X0
  have p8 : 1 - 8 * u ≤ (1 - u) ^ 8 := by
    have := bernoulli_one_sub_u 8
    push_cast at this; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p8 (by positivity))
  rw [u_eq]; norm_num

end bounds.second_model_suprema.SubCell
