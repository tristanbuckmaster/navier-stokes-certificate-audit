import Audit.bounds.SubCellBound

/-!
# `_sub_cell_suprema`: definition of the angle factors and of the first bound of a field

Program lines 449-456, 624-625, 633-643; of the sampling lines 482-618 only the angles and `peak_rss`.

Outside the definition, named here:
- the values of the field at the samples `(a1, a2, node)` (the two matrix products and the sum over the labels,
  lines 483-491, 573-575) and the values minus their mean (lines 579-581, 585, 593): the arguments `V` and `dv` of
  `fieldFirst`; the contract theorem has to assume how good they are (page, step 6.2);
- the batches of angles (a maximum over batches is a maximum over all samples).
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-- `math.cos(math.pi * k / N)`. -/
noncomputable def cosP (k N : ℕ) : Prog Float64Val :=
  let th := M.div_rn (M.mul_rn (lit M Real.pi) (lit M k)) (lit M N)
  libf th.IsFin (4 * u) (Real.cos th.val)

/-- `n_a1 = max(24 j, 1)`, `n_a2 = max(10 l, 1)`. -/
def angleCount (f j : ℕ) : ℕ := max (f * j) 1

/-- `fac1`, `fac2` (lines 451-452). -/
noncomputable def angFac (j N : ℕ) : Prog Float64Val :=
  if j = 0 then pure float64One
  else do
    let cv ← cosP M j N
    pure (M.div_rn (ru1 M) cv)

/-- `weighted(v, grp)`: `(v[grp] * weight[grp]).sum(0)`, the sum in any order. -/
noncomputable def weighted (S : Finset (Fin nh)) (v : Fin nh → Float64Val) : Prog Float64Val :=
  Assume.torch.sum M fun k : Fin S.card => M.mul_rn (v (S.equivFin.symm k).1) (weight D (S.equivFin.symm k).1)

/-- `peak_rss(v)`: the root of the largest sum of squares over the samples. -/
noncomputable def peakRss {α : Type} [Fintype α] {k : ℕ} (V : α → Fin k → Float64Val) : Prog Float64Val := do
  let q ← Prog.each fun s : Fin (Fintype.card α) => Assume.torch.sum M fun i =>
    M.mul_rn (V ((Fintype.equivFin α).symm s) i) (V ((Fintype.equivFin α).symm s) i)
  let mx ← Assume.torch.max q
  pure (M.sqrt_rn mx)

/-- `err_a2` (line 633). -/
noncomputable def errA2 (fac2 a2 e0 : Float64Val) : Float64Val :=
  M.mul_rn (M.sub_rn fac2 float64One)
    (M.add_rn (M.mul_rn a2 (M.add_rn float64One (lit M (1 / 10 ^ 9)))) e0)

/-- The argument `fac1 * ((at_node + err_a2) * (1 + 1e-11) + e0)` of line 638. -/
noncomputable def sampledArg (fac1 fac2 an a2 e0 : Float64Val) : Float64Val :=
  M.mul_rn fac1 (M.add_rn (M.mul_rn (M.add_rn an (errA2 M fac2 a2 e0)) (M.add_rn float64One (lit M (1 / 10 ^ 11))))
    e0)

/-- `field_bound(k, p)` when `single` is false (lines 635-643): `sampled_bound + out_sum[p]`. -/
noncomputable def fieldFirst (zt zx fac1 fac2 an a2 e0 e1 e2 out : Float64Val) : Float64Val :=
  M.add_rn (ez M zt zx (sampledArg M fac1 fac2 an a2 e0) float64Zero e1 e2) out

/-! ## The angle factors are not below the exact ones -/

lemma cos_ok {k N : ℕ} (hk : 10 * k ≤ N) (N0 : 0 < N) (N1 : N ≤ 100000) {cv : Float64Val} (h : cv ∈ cosP M k N)
    (cf : cv.IsFin) :
    0 < cv.val ∧ cv.val ≤ Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) * (1 + 10 * u) ∧
      94 / 100 ≤ Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) := by
  have u0 := u_pos
  have u1 := u_small
  have pi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have pi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  set a := Real.pi * (k : ℝ) / (N : ℝ) with ha
  have Np : (0 : ℝ) < N := by exact_mod_cast N0
  have kN : 10 * (k : ℝ) ≤ N := by exact_mod_cast hk
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have a1 : a ≤ 315 / 1000 := by
    rw [ha, div_le_iff₀ Np]
    have := mul_le_mul_of_nonneg_right pi4.le (by positivity : (0 : ℝ) ≤ (k : ℝ))
    norm_num at this ⊢; linarith
  have ca : 95 / 100 ≤ Real.cos a := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := a)
    have h2 := pow_le_pow_left₀ a0 a1 2
    norm_num at h2 ⊢; linarith
  unfold cosP at h
  obtain ⟨thf, bound⟩ := h cf
  set th := M.div_rn (M.mul_rn (lit M Real.pi) (lit M k)) (lit M N) with hth
  obtain ⟨nf, nv⟩ := lit_nat M (k := k) (by omega)
  obtain ⟨mf, mv⟩ := lit_nat M (k := N) N1
  obtain ⟨pf, pv⟩ := lit_small M (x := Real.pi) (by
    rw [abs_of_pos Real.pi_pos]; norm_num at pi4 ⊢; linarith)
  have numf : (M.mul_rn (lit M Real.pi) (lit M k)).IsFin := by
    by_contra c
    exact c (div_rn_isFin_left M thf)
  have thv : th.val = M.rn (M.rn (M.rn Real.pi * k) / N) := by
    rw [hth, div_rn_val M numf mf thf, mul_rn_val M numf, pv, nv, mv]
  have pr := rn_two M (x := Real.pi) (tiny (by norm_num at pi3 ⊢; linarith))
  have h3 : (3 : ℝ) ≤ M.rn Real.pi := by
    refine le_trans ?_ pr.1
    have := mul_le_mul (show (1 : ℝ) - 1 / 10 ^ 15 ≤ 1 - u by linarith) pi3.le (by norm_num) one_sub_u_nonneg
    norm_num at this ⊢; linarith
  have close : |th.val - a| ≤ 2 * u := by
    rcases Nat.eq_zero_or_pos k with z | p
    · have a00 : a = 0 := by rw [ha, z]; simp
      rw [thv, z, a00]
      simp only [Nat.cast_zero, mul_zero, rn_zero, zero_div, sub_zero, abs_zero]
      linarith
    have nr : (1 : ℝ) ≤ k := by exact_mod_cast p
    have h4 : (3 : ℝ) ≤ M.rn Real.pi * k := by
      have := mul_le_mul h3 nr zero_le_one (le_trans (by norm_num) h3)
      linarith
    have x1 : 1 / 10 ^ 300 ≤ M.rn Real.pi * k := by
      refine le_trans ?_ h4
      exact ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))).trans (by norm_num)
    have r1 := rn_two M x1
    have y1 : 1 / 10 ^ 300 ≤ M.rn (M.rn Real.pi * k) / N := by
      have big : (2 : ℝ) ≤ M.rn (M.rn Real.pi * k) := by
        refine le_trans ?_ r1.1
        have := mul_le_mul (show (1 : ℝ) - 1 / 10 ^ 15 ≤ 1 - u by linarith) h4 (by norm_num) one_sub_u_nonneg
        norm_num at this ⊢; linarith
      have mle : (N : ℝ) ≤ 100000 := by exact_mod_cast N1
      rw [div_le_div_iff₀ (by positivity) Np]
      have h5 : (10 : ℝ) ^ 6 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have h6 := mul_le_mul big h5 (by positivity) (le_trans (by norm_num) big)
      rw [one_mul]
      exact le_trans mle (le_trans (by norm_num) h6)
    have r2 := rn_two M y1
    rw [← thv] at r2
    have hi : th.val ≤ a * (1 + u) ^ 3 := by
      refine r2.2.trans ?_
      have h1 : M.rn (M.rn Real.pi * k) / N ≤ (1 + u) * (M.rn Real.pi * k) / N :=
        div_le_div_of_nonneg_right r1.2 Np.le
      have h2 : (1 + u) * (M.rn Real.pi * k) / N ≤ (1 + u) * ((1 + u) * Real.pi * k) / N := by
        refine div_le_div_of_nonneg_right ?_ Np.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pr.2 (Nat.cast_nonneg _)) one_add_u_pos.le
      refine (mul_le_mul_of_nonneg_left (h1.trans h2) one_add_u_pos.le).trans (le_of_eq ?_)
      rw [ha]; ring
    have lo : a * (1 - u) ^ 3 ≤ th.val := by
      refine le_trans ?_ r2.1
      have h1 : (1 - u) * (M.rn Real.pi * k) / N ≤ M.rn (M.rn Real.pi * k) / N :=
        div_le_div_of_nonneg_right r1.1 Np.le
      have h2 : (1 - u) * ((1 - u) * Real.pi * k) / N ≤ (1 - u) * (M.rn Real.pi * k) / N := by
        refine div_le_div_of_nonneg_right ?_ Np.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pr.1 (Nat.cast_nonneg _)) one_sub_u_nonneg
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h2.trans h1) one_sub_u_nonneg)
      rw [ha]; ring
    have p3h : (1 + u) ^ 3 ≤ 1 + 4 * u := by
      have uu : u * u ≤ u / 10 ^ 6 := by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 6 by norm_num at u1 ⊢; linarith) u0.le
        linarith
      have : u * u * u ≤ u * u := mul_le_of_le_one_right (mul_nonneg u0.le u0.le) u_lt_one.le
      have e : (1 + u) ^ 3 = 1 + 3 * u + 3 * (u * u) + u * u * u := by ring
      rw [e]; linarith
    have p3l : 1 - 4 * u ≤ (1 - u) ^ 3 := by
      have := bernoulli_one_sub_u 3
      push_cast at this; linarith
    have hi' : th.val ≤ a * (1 + 4 * u) := hi.trans (mul_le_mul_of_nonneg_left p3h a0)
    have lo' : a * (1 - 4 * u) ≤ th.val := le_trans (mul_le_mul_of_nonneg_left p3l a0) lo
    have au : a * u ≤ 315 / 1000 * u := mul_le_mul_of_nonneg_right a1 u0.le
    rw [abs_le]; constructor <;> linarith
  have lip : |Real.cos th.val - Real.cos a| ≤ |th.val - a| := by
    have := Real.lipschitzWith_cos.dist_le_mul th.val a
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this
  have cth := abs_le.1 (lip.trans close)
  have cl : 94 / 100 ≤ Real.cos th.val := by norm_num at ca u1 ⊢; linarith [cth.1]
  have cu : Real.cos th.val ≤ 1 := Real.cos_le_one _
  have err := bound (Or.inr (by
    rw [abs_of_nonneg (by linarith)]
    exact normal_of_ge (tiny (le_trans (by norm_num) cl))))
  rw [abs_of_nonneg (show 0 ≤ Real.cos th.val by linarith)] at err
  have e := abs_le.1 err
  have s : 4 * u * Real.cos th.val ≤ 4 * u := mul_le_of_le_one_right (by positivity) cu
  refine ⟨by norm_num at u1 cl ⊢; linarith [e.1], ?_, le_trans (by norm_num) ca⟩
  have h1 : cv.val ≤ Real.cos a + 6 * u := by linarith [e.2, cth.2]
  have h2 : 6 * u ≤ Real.cos a * (10 * u) := by
    have := mul_le_mul_of_nonneg_right ca (show 0 ≤ 10 * u by positivity)
    linarith
  linarith

/-- A finite computed factor that is at least 1 is not below `1 / cos (π j / N)`. The test `1 <= fac < 2` of
line 456 supplies `one`. -/
lemma angFac_low {j N : ℕ} (hj : j = 0 ∨ 10 * j ≤ N) (N0 : 0 < N) (N1 : N ≤ 100000) {q : Float64Val}
    (h : q ∈ angFac M j N) (qf : q.IsFin) (one : 1 ≤ q.val) : angleFactor j N ≤ q.val := by
  have u0 := u_pos
  have u1 := u_small
  unfold angFac at h
  split_ifs at h with h0
  · rw [Prog.mem_pure] at h
    subst h
    rw [val_float64One, h0]
    unfold angleFactor; simp
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨cv, hcv, rfl⟩ := h
  obtain ⟨ruf, cvf⟩ := quot_fin M qf one
  obtain ⟨c0, c1, c2⟩ := cos_ok M (hj.resolve_left h0) N0 N1 hcv cvf
  set C := Real.cos (Real.pi * (j : ℝ) / (N : ℝ)) with hC
  have C0 : 0 < C := lt_of_lt_of_le (by norm_num) c2
  obtain ⟨-, rlo, -⟩ := roundUp_ge M
  have dv := div_rn_val M ruf cvf qf
  have quo : (1 + 8000 * u) / C ≤ (ru1 M).val / cv.val := by
    rw [div_le_div_iff₀ C0 c0]
    have h1 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ 1 + 8000 * u by positivity)
    have h2 : (1 + 8000 * u) * (1 + 10 * u) ≤ 1 + 9000 * u := by
      have uu : u * u ≤ u / 10 ^ 6 := by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 6 by norm_num at u1 ⊢; linarith) u0.le
        linarith
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right (h2.trans rlo) C0.le
    exact h1.trans (le_trans (le_of_eq (by ring)) h3)
  have C1 : C ≤ 1 := Real.cos_le_one _
  have big : (1 : ℝ) / 10 ^ 300 ≤ (ru1 M).val / cv.val := by
    refine le_trans ?_ quo
    have : 1 ≤ (1 + 8000 * u) / C := by
      rw [le_div_iff₀ C0]; linarith
    refine le_trans ?_ this
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have r := (rn_two M big).1
  rw [← dv] at r
  unfold angleFactor
  rw [← hC]
  refine le_trans ?_ r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left quo one_sub_u_nonneg)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ C0.le
  have uu : u * u ≤ u / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 6 by norm_num at u1 ⊢; linarith) u0.le
    linarith
  nlinarith

end bounds.second_model_suprema.SubCell
