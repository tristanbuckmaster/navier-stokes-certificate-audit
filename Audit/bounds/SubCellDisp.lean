import Audit.bounds.SubCellLabel

/-!
# `_sub_cell_suprema`: where the stored nodes are

Page: `second_model_suprema.md`, step 3. The nodes that the program computes are within `dT`, `dX` of the Chebyshev
zeros (`displacement`, `node_t`, `node_h`) and inside `[-1, 1]`; the cut at `10^-300` does nothing.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-! ## Step 3 -/

/-- The displacements that step 3 allows. -/
structure Disp (nt nx : ℕ) (dT dX : ℝ) : Prop where
  t0 : 0 ≤ dT
  x0 : 0 ≤ dX
  t1 : dT ≤ 1 / 10 ^ 7
  x1 : dX ≤ 1 / 10 ^ 7
  product : 1 / ((1 - 2 * dT * (nt : ℝ) ^ 2) * (1 - 2 * dX * (nx : ℝ) ^ 2)) ≤ 1 + 4 * (kappa M D nt nx).val
  posT : 0 < 1 - 2 * dT * (nt : ℝ) ^ 2
  posX : 0 < 1 - 2 * dX * (nx : ℝ) ^ 2

lemma displacement (ok : SubCellOk M D) {nt nx : ℕ} (t0 : 4 ≤ nt) (t1 : nt ≤ 64) (x0 : 4 ≤ nx) (x1 : nx ≤ 64)
    (kf : (kappa M D nt nx).IsFin) (ks : (kappa M D nt nx).val ≤ 1000001 / 10 ^ 12) :
    Disp M D nt nx (115 * u * max 1 (1 / ((D.tb.val - D.ta.val) / 2)))
      (115 * u * max 1 (2 / ((D.hb.val - D.ha.val) / 2))) := by
  have u0 := u_pos
  have low := kappa_low M D ok t1 x1 kf t0
  set a := max 1 (1 / ((D.tb.val - D.ta.val) / 2)) with ha
  set b := max 1 (2 / ((D.hb.val - D.ha.val) / 2)) with hb
  have a1 : 1 ≤ a := le_max_left _ _
  have b1 : 1 ≤ b := le_max_left _ _
  have ntr : (16 : ℝ) ≤ (nt : ℝ) ^ 2 := by
    have : (4 : ℝ) ≤ nt := by exact_mod_cast t0
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) this 2
    norm_num at this ⊢; linarith
  have nxr : (16 : ℝ) ≤ (nx : ℝ) ^ 2 := by
    have : (4 : ℝ) ≤ nx := by exact_mod_cast x0
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) this 2
    norm_num at this ⊢; linarith
  set k := (kappa M D nt nx).val with hk
  set A := 115 * u * a * (nt : ℝ) ^ 2 with hA
  set B := 115 * u * b * (nx : ℝ) ^ 2 with hB
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := by positivity
  have sum2 : A + B ≤ 115 / 72 * k := by
    have e : A + B = 115 / 72 * (72 * u * ((nt : ℝ) ^ 2 * a + (nx : ℝ) ^ 2 * b)) := by rw [hA, hB]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left low (by norm_num)
  have sum : A + B ≤ 1600 / 1000 * k := by
    have k0 : 0 ≤ k := le_trans (by positivity) low
    linarith
  have small : 115 * u * a ≤ 1 / 10 ^ 7 := by
    have h1 : 115 * u * a * 16 ≤ A := by
      rw [hA]; exact mul_le_mul_of_nonneg_left ntr (by positivity)
    have h2 : A ≤ 115 / 72 * (1000001 / 10 ^ 12) := by
      have := mul_le_mul_of_nonneg_left ks (by norm_num : (0 : ℝ) ≤ 115 / 72)
      linarith
    norm_num at h2 ⊢; linarith
  have smallx : 115 * u * b ≤ 1 / 10 ^ 7 := by
    have h1 : 115 * u * b * 16 ≤ B := by
      rw [hB]; exact mul_le_mul_of_nonneg_left nxr (by positivity)
    have h2 : B ≤ 115 / 72 * (1000001 / 10 ^ 12) := by
      have := mul_le_mul_of_nonneg_left ks (by norm_num : (0 : ℝ) ≤ 115 / 72)
      linarith
    norm_num at h2 ⊢; linarith
  have eA : 2 * (115 * u * a) * (nt : ℝ) ^ 2 = 2 * A := by rw [hA]; ring
  have eB : 2 * (115 * u * b) * (nx : ℝ) ^ 2 = 2 * B := by rw [hB]; ring
  have k0 : 0 ≤ k := le_trans (by positivity) low
  have s : 2 * A + 2 * B ≤ 320 / 100 * k := by linarith
  have k314 : 320 / 100 * k ≤ 1 / 10 ^ 5 := by norm_num at ks ⊢; linarith
  have pA : 0 < 1 - 2 * A := by norm_num at k314 ⊢; linarith
  have pB : 0 < 1 - 2 * B := by norm_num at k314 ⊢; linarith
  refine ⟨by positivity, by positivity, small, smallx, ?_, by rwa [eA], by rwa [eB]⟩
  rw [eA, eB, div_le_iff₀ (mul_pos pA pB), ← hk]
  have h1 : 1 - (2 * A + 2 * B) ≤ (1 - 2 * A) * (1 - 2 * B) := by
    have := mul_nonneg A0 B0
    nlinarith
  have h2 : 1 - 320 / 100 * k ≤ (1 - 2 * A) * (1 - 2 * B) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + 4 * k by linarith)
  have h4 : 1 ≤ (1 + 4 * k) * (1 - 320 / 100 * k) := by
    have : k * k ≤ k / 10 ^ 4 := by
      have := mul_le_mul_of_nonneg_left (show k ≤ 1 / 10 ^ 4 by norm_num at ks ⊢; linarith) k0
      linarith
    nlinarith
  exact h4.trans h3

/-- The stored nodes in the local variable of the sub-cell. -/
noncomputable def yT {m : ℕ} (cz : Fin m → Float64Val) (i : Fin m) : ℝ :=
  ((tNodes M D cz i).val - (D.ta.val + D.tb.val) / 2) / ((D.tb.val - D.ta.val) / 2)

noncomputable def yH {m : ℕ} (hn : Fin m → Float64Val) (j : Fin m) : ℝ :=
  ((hn j).val - (D.ha.val + D.hb.val) / 2) / ((D.hb.val - D.ha.val) / 2)

/-- A Chebyshev zero is away from `±1`. -/
private lemma zero_inside {m i : ℕ} (i1 : i < m) (m1 : m ≤ 513) :
    |Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * m))| ≤ 1 - 1 / 10 ^ 6 := by
  have pi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have mp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set a := Real.pi / (2 * (m : ℝ)) with ha
  set x := (2 * (i : ℝ) + 1) * Real.pi / (2 * m) with hx
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have ax : a ≤ x := by
    rw [ha, hx, div_le_div_iff_of_pos_right (by positivity)]
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    nlinarith [Real.pi_pos]
  have xa : x ≤ Real.pi - a := by
    have h : (i : ℝ) + 1 ≤ m := by exact_mod_cast i1
    have e : Real.pi - a = (2 * (m : ℝ) - 1) * Real.pi / (2 * m) := by
      rw [ha]; field_simp <;> ring
    rw [e, hx, div_le_div_iff_of_pos_right (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
  have api : a ≤ Real.pi := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    rw [ha, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hi : Real.cos x ≤ Real.cos a := Real.cos_le_cos_of_nonneg_of_le_pi a0 (by linarith) ax
  have lo : -Real.cos a ≤ Real.cos x := by
    rw [← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) xa
  have ca : Real.cos a ≤ 1 - 1 / 10 ^ 6 := by
    have h := Real.cos_le_one_sub_mul_cos_sq (x := a) (by rw [abs_of_nonneg a0]; exact api)
    have e : 2 / Real.pi ^ 2 * a ^ 2 = 1 / (2 * (m : ℝ) ^ 2) := by
      rw [ha]; have := Real.pi_pos.ne'; field_simp <;> ring
    rw [e] at h
    have m2 : (m : ℝ) ^ 2 ≤ 513 ^ 2 := pow_le_pow_left₀ mp.le (by exact_mod_cast m1) 2
    have : 1 / 10 ^ 6 ≤ 1 / (2 * (m : ℝ) ^ 2) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      norm_num at m2 ⊢; linarith
    linarith
  rw [abs_le]; constructor <;> linarith

/-- The nodes in `t` are within `dT` of the zeros, and inside `[-1, 1]`. -/
lemma node_t (ok : SubCellOk M D) {m : ℕ} (m1 : m ≤ 513) {cz : Fin m → Float64Val}
    (hcz : cz ∈ chebyshev_zeros M m) (i : Fin m) :
    |yT M D cz i + Real.cos ((2 * ((i : ℕ) : ℝ) + 1) * Real.pi / (2 * m))|
        ≤ 115 * u * max 1 (1 / ((D.tb.val - D.ta.val) / 2)) ∧
      (115 * u * max 1 (1 / ((D.tb.val - D.ta.val) / 2)) ≤ 1 / 10 ^ 7 → |yT M D cz i| ≤ 1) := by
  have u0 := u_pos
  obtain ⟨taf, tbf, -, -, -, -⟩ := ok.fin
  have wT := ok.wideT
  have tab : D.ta.val ≤ D.tb.val := by
    have : (0 : ℝ) ≤ 125 / 10 ^ 9 := by norm_num
    linarith
  have rt := centre_half M taf tbf ok.ta0 (ok.tb1.trans one_le_two) (le_trans (by norm_num) wT)
  obtain ⟨zf, zn, zs⟩ := (chebyshev_zeros.contract M m1 hcz).1 i
  have zin := zero_inside i.isLt m1
  set z := Real.cos ((2 * ((i : ℕ) : ℝ) + 1) * Real.pi / (2 * m)) with hz
  set r := (D.tb.val - D.ta.val) / 2 with hr
  set c := (D.ta.val + D.tb.val) / 2 with hc
  have r0 : 0 < r := lt_of_lt_of_le (by norm_num) wT
  have c0 : 0 ≤ c := by rw [hc]; linarith [ok.ta0]
  have c1 : c ≤ 1 := by rw [hc]; linarith [ok.tb1]
  have r1 : r ≤ 1 := by rw [hr]; linarith [ok.tb1, ok.ta0]
  have z1 : |(-z)| ≤ 1 := by rw [abs_neg]; exact zin.trans (by norm_num)
  have cr : c + r ≤ 1 := by
    have e : c + r = D.tb.val := by rw [hc, hr]; ring
    rw [e]; exact ok.tb1
  have n := node_near M (c' := M.div_rn (M.add_rn D.ta D.tb) (lit M 2))
    (r' := M.div_rn (M.sub_rn D.tb D.ta) (lit M 2)) (y := cz i) rt.1 rt.2.1 zf (c := c) (r := r) (z := -z) (K := 1)
    rt.2.2.1 rt.2.2.2 (by rwa [sub_neg_eq_add]) zs.le z1 (le_trans (by norm_num) wT) c0
    (r1.trans one_le_two) (c1.trans one_le_two) cr le_rfl
  have val : |(tNodes M D cz i).val - (c + r * -z)| ≤ 4 * u * 1 + 110 * u * r := n.2
  have e : yT M D cz i + z = ((tNodes M D cz i).val - (c + r * -z)) / r := by
    unfold yT; rw [← hr, ← hc]; field_simp; ring
  have disp : |yT M D cz i + z| ≤ 115 * u * max 1 (1 / r) := by
    rw [e, abs_div, abs_of_pos r0, div_le_iff₀ r0]
    refine val.trans ?_
    have a1 : (1 : ℝ) ≤ max 1 (1 / r) := le_max_left _ _
    have a2 : 1 ≤ max 1 (1 / r) * r := by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 (1 / r)) r0.le
      rwa [div_mul_cancel₀ _ r0.ne'] at this
    have h1 : 4 * u * 1 ≤ 4 * u * (max 1 (1 / r) * r) := mul_le_mul_of_nonneg_left a2 (by positivity)
    have h2 : r ≤ max 1 (1 / r) * r := le_mul_of_one_le_left r0.le a1
    have h3 : 110 * u * r ≤ 109 * u * (max 1 (1 / r) * r) + u * r := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 109 * u by positivity)
      linarith
    have h4 : u * r ≤ u * (max 1 (1 / r) * r) := mul_le_mul_of_nonneg_left h2 u0.le
    linarith
  refine ⟨disp, fun sm => ?_⟩
  have := disp.trans sm
  have t := abs_le.1 this
  have zz := abs_le.1 zin
  rw [abs_le]
  constructor <;> norm_num at zz t ⊢ <;> linarith [t.1, t.2, zz.1, zz.2]

/-- The nodes in `θ` are within `dX` of the zeros, and inside `[-1, 1]`; the cut at `10^-300` does nothing. -/
lemma node_h (ok : SubCellOk M D) {m : ℕ} (m1 : m ≤ 513) {cz : Fin m → Float64Val}
    (hcz : cz ∈ chebyshev_zeros M m) {hn : Fin m → Float64Val} (hhn : hn ∈ hNodes M D cz) (j : Fin m) :
    |yH D hn j + Real.cos ((2 * ((j : ℕ) : ℝ) + 1) * Real.pi / (2 * m))|
        ≤ 115 * u * max 1 (2 / ((D.hb.val - D.ha.val) / 2)) ∧
      (115 * u * max 1 (2 / ((D.hb.val - D.ha.val) / 2)) ≤ 1 / 10 ^ 7 → |yH D hn j| ≤ 1) := by
  have u0 := u_pos
  have u1 := u_small
  obtain ⟨-, -, haf, hbf, -, -⟩ := ok.fin
  have wX := ok.wideX
  have hab : D.ha.val ≤ D.hb.val := by
    have : (0 : ℝ) ≤ 250 / 10 ^ 9 := by norm_num
    linarith
  have rt := centre_half M haf hbf ok.ha0 (ok.hb1.trans (by norm_num)) (le_trans (by norm_num) wX)
  obtain ⟨zf, zn, zs⟩ := (chebyshev_zeros.contract M m1 hcz).1 j
  have zin := zero_inside j.isLt m1
  set z := Real.cos ((2 * ((j : ℕ) : ℝ) + 1) * Real.pi / (2 * m)) with hz
  set r := (D.hb.val - D.ha.val) / 2 with hr
  set c := (D.ha.val + D.hb.val) / 2 with hc
  have r0 : 0 < r := lt_of_lt_of_le (by norm_num) wX
  have c0 : 0 ≤ c := by rw [hc]; linarith [ok.ha0]
  have c2 : c ≤ 16 / 10 := by rw [hc]; linarith [ok.hb1]
  have r2 : r ≤ 1 := by rw [hr]; linarith [ok.hb1, ok.ha0]
  have z1 : |(-z)| ≤ 1 := by rw [abs_neg]; exact zin.trans (by norm_num)
  have cr : c + r ≤ 16 / 10 := by
    have e : c + r = D.hb.val := by rw [hc, hr]; ring
    rw [e]; exact ok.hb1
  have n := node_near M (c' := M.div_rn (M.add_rn D.ha D.hb) (lit M 2))
    (r' := M.div_rn (M.sub_rn D.hb D.ha) (lit M 2)) (y := cz j) rt.1 rt.2.1 zf (c := c) (r := r) (z := -z)
    (K := 16 / 10) rt.2.2.1 rt.2.2.2 (by rwa [sub_neg_eq_add]) zs.le z1 (le_trans (by norm_num) wX) c0
    (r2.trans one_le_two) (c2.trans (by norm_num)) cr (by norm_num)
  set v := M.add_rn (M.div_rn (M.add_rn D.ha D.hb) (lit M 2))
    (M.mul_rn (M.div_rn (M.sub_rn D.hb D.ha) (lit M 2)) (cz j)) with hv
  have val : |v.val - (c + r * -z)| ≤ 4 * u * (16 / 10) + 110 * u * r := n.2
  -- the cut at 1e-300
  have cut : (hn j).val = v.val := by
    obtain ⟨⟨k, hk⟩, hmax⟩ := hhn j
    obtain ⟨lf, lv⟩ := lit_small M (x := 1 / 10 ^ 300) (by
      rw [abs_of_nonneg (by positivity)]
      exact (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num))).trans (by norm_num))
    have l2 := (rn_two M (x := 1 / 10 ^ 300) le_rfl).2
    rw [← lv] at l2
    have big : 1 / 10 ^ 14 ≤ v.val := by
      have h1 := (abs_le.1 val).1
      have h2 : 1 / 10 ^ 6 * r ≤ c + r * -z := by
        have zz := (abs_le.1 zin).2
        have h3 := mul_le_mul_of_nonneg_left zz r0.le
        have cr' : r ≤ c := by
          have e : c - r = D.ha.val := by rw [hc, hr]; ring
          linarith [ok.ha0]
        linarith
      have h4 : 4 * u * (16 / 10) + 110 * u * r ≤ 1 / 10 ^ 13 := by
        have us : u ≤ 2 / 10 ^ 16 := by rw [u_eq]; norm_num
        have h6 : u * r ≤ 2 / 10 ^ 16 := (mul_le_of_le_one_right u0.le r2).trans us
        norm_num at us h6 ⊢; linarith
      have h5 : (1 : ℝ) / 10 ^ 6 * (250 / 10 ^ 9) ≤ 1 / 10 ^ 6 * r := mul_le_mul_of_nonneg_left wX (by positivity)
      norm_num at h1 h2 h4 h5 ⊢; linarith
    have lsmall : (lit M (1 / 10 ^ 300)).val < v.val := by
      have h1 : (1 + u) * (1 / 10 ^ 300) ≤ 2 * (1 / 10 ^ 300) :=
        mul_le_mul_of_nonneg_right (by linarith [u_lt_one]) (by positivity)
      have h2 : (2 : ℝ) * (1 / 10 ^ 300) < 1 / 10 ^ 14 := by
        have : (10 : ℝ) ^ 15 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have := one_div_le_one_div_of_le (by positivity) this
        norm_num at this ⊢; linarith
      linarith
    have vf : v.IsFin := n.1
    fin_cases k
    · rw [hk]; rfl
    · exfalso
      have e : hn j = lit M (1 / 10 ^ 300) := by rw [hk]; rfl
      rcases hmax with h | h
      · rw [e] at h; rw [h] at lf; exact lf
      have := h 0
      simp only [Matrix.cons_val_zero] at this
      rw [e, ← hv] at this
      obtain ⟨p, hp, e1⟩ := exists_finite_of_isFin vf
      obtain ⟨q, hq, e2⟩ := exists_finite_of_isFin lf
      rw [e1, e2] at this
      have : p ≤ q := this
      have e3 : v.val = p := by rw [e1]; rfl
      have e4 : (lit M (1 / 10 ^ 300)).val = q := by rw [e2]; rfl
      linarith
  have e : yH D hn j + z = ((hn j).val - (c + r * -z)) / r := by
    unfold yH; rw [← hr, ← hc]; field_simp; ring
  have disp : |yH D hn j + z| ≤ 115 * u * max 1 (2 / r) := by
    rw [e, abs_div, abs_of_pos r0, div_le_iff₀ r0, cut]
    refine val.trans ?_
    have a1 : (1 : ℝ) ≤ max 1 (2 / r) := le_max_left _ _
    have a2 : 2 ≤ max 1 (2 / r) * r := by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 (2 / r)) r0.le
      rwa [div_mul_cancel₀ _ r0.ne'] at this
    have h1 : 4 * u * (16 / 10) ≤ 32 / 10 * u * (max 1 (2 / r) * r) := by
      have := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 32 / 10 * u by positivity)
      linarith
    have h2 : r ≤ max 1 (2 / r) * r := le_mul_of_one_le_left r0.le a1
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 109 * u by positivity)
    have h4 : u * r ≤ u * (max 1 (2 / r) * r) := mul_le_mul_of_nonneg_left h2 u0.le
    have h5 : 0 ≤ u * (max 1 (2 / r) * r) := le_trans (mul_nonneg u0.le r0.le) h4
    linarith
  refine ⟨disp, fun sm => ?_⟩
  have := disp.trans sm
  have t := abs_le.1 this
  have zz := abs_le.1 zin
  rw [abs_le]
  constructor <;> norm_num at zz t ⊢ <;> linarith [t.1, t.2, zz.1, zz.2]

end bounds.second_model_suprema.SubCell
