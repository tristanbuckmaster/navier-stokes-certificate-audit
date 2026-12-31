import Audit.bounds.SubCellCut

/-!
# `_sub_cell_suprema`: the rounding of `ez_t`, `ez_x` and `ehlich_zeller`

Page: `second_model_suprema.md`, section `_sub_cell_suprema`, step 5.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-! ## The sampling factors -/

lemma quot_fin {a cv : Float64Val} (h : (M.div_rn a cv).IsFin) (one : 1 ≤ (M.div_rn a cv).val) :
    a.IsFin ∧ cv.IsFin := by
  have af := div_rn_isFin_left M h
  refine ⟨af, ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin af
  rcases cv with ⟨y, hy⟩ | _ | _ | _
  · trivial
  · rw [M.div_rn_fin_posInf] at one
    exact absurd one (by change ¬ (1 : ℝ) ≤ 0; norm_num)
  · rw [M.div_rn_fin_negInf] at one
    exact absurd one (by change ¬ (1 : ℝ) ≤ 0; norm_num)
  · rw [M.div_rn_nan_right] at h
    exact h.elim

lemma ezX_low {nx : ℕ} (n1 : nx ≤ 64) {zx : Float64Val} (h : zx ∈ ezX M nx) (zf : zx.IsFin) (one : 1 ≤ zx.val) :
    cosFactor nx ≤ zx.val ∧
      0 < Real.cos (Real.pi * (nx : ℝ) / (2 * ((nodeCount nx : ℕ) : ℝ))) := by
  have u0 := u_pos
  have u1 := u_small
  unfold ezX at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨cv, hcv, rfl⟩ := h
  obtain ⟨ruf, cvf⟩ := quot_fin M zf one
  obtain ⟨c0, c1, c2⟩ := mathCos_ok M (m := nodeCount nx) rfl n1 hcv cvf
  set C := Real.cos (Real.pi * (nx : ℝ) / (2 * ((nodeCount nx : ℕ) : ℝ))) with hC
  have C0 : 0 < C := lt_of_lt_of_le (by norm_num) c2
  refine ⟨?_, C0⟩
  obtain ⟨-, rlo, -⟩ := roundUp_ge M
  have dv := div_rn_val M ruf cvf zf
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
  unfold cosFactor
  rw [← hC]
  refine le_trans ?_ r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left quo one_sub_u_nonneg)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ C0.le
  have uu : u * u ≤ u / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 6 by norm_num at u1 ⊢; linarith) u0.le
    linarith
  nlinarith

lemma ezT_low {nt nx : ℕ} (n1 : nt ≤ 64) {zt : Float64Val} (h : zt ∈ ezT M D nt nx) (zf : zt.IsFin)
    (one : 1 ≤ zt.val)
    (kpos : (kappa M D nt nx).IsFin → 1 / 10 ^ 300 ≤ (kappa M D nt nx).val)
    (ksmall : (kappa M D nt nx).val ≤ 1000001 / 10 ^ 12) :
    (kappa M D nt nx).IsFin ∧ (1 + 4 * (kappa M D nt nx).val) * cosFactor nt ≤ zt.val := by
  have u0 := u_pos
  have u1 := u_small
  unfold ezT at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨cv, hcv, rfl⟩ := h
  obtain ⟨nf, cvf⟩ := quot_fin M zf one
  obtain ⟨c0, c1, c2⟩ := mathCos_ok M (m := nodeCount nt) rfl n1 hcv cvf
  set C := Real.cos (Real.pi * (nt : ℝ) / (2 * ((nodeCount nt : ℕ) : ℝ))) with hC
  have C0 : 0 < C := lt_of_lt_of_le (by norm_num) c2
  obtain ⟨ruf, addf⟩ := mul_rn_isFin_args M nf
  obtain ⟨-, mulf⟩ := add_rn_isFin_args M addf
  obtain ⟨four_f, kf⟩ := mul_rn_isFin_args M mulf
  refine ⟨kf, ?_⟩
  set κ := (kappa M D nt nx).val with hκ
  have κ1 := kpos kf
  have κ0 : 0 ≤ κ := le_trans (by positivity) κ1
  obtain ⟨four_f', four_v⟩ : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
    have h := lit_nat M (k := 4) (by norm_num)
    norm_num at h ⊢; exact h
  have m1 : (1 - u) * (4 * κ) ≤ (M.mul_rn (lit M 4) (kappa M D nt nx)).val := by
    rw [mul_rn_val M mulf, four_v, ← hκ]
    exact (rn_two M (by linarith : 1 / 10 ^ 300 ≤ 4 * κ)).1
  have m0 : 0 ≤ (M.mul_rn (lit M 4) (kappa M D nt nx)).val :=
    le_trans (mul_nonneg one_sub_u_nonneg (by positivity)) m1
  have s1 := rn_add_ge M (a := float64One.val) isFloat64Unbounded_one (isFloat64Unbounded_val mulf)
    (by rw [val_float64One]; positivity)
  rw [val_float64One] at s1
  have av : (M.add_rn float64One (M.mul_rn (lit M 4) (kappa M D nt nx))).val =
      M.rn (1 + (M.mul_rn (lit M 4) (kappa M D nt nx)).val) := by
    rw [add_rn_val M addf, val_float64One]
  rw [← av] at s1
  set A := (M.add_rn float64One (M.mul_rn (lit M 4) (kappa M D nt nx))).val with hA
  have A1 : (1 - u) ^ 2 * (1 + 4 * κ) ≤ A := by
    refine le_trans ?_ s1
    rw [pow_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg
    have c1' : 1 - u ≤ 1 := one_sub_u_le_one
    linarith [mul_le_mul_of_nonneg_right c1' (show (0 : ℝ) ≤ 1 by norm_num)]
  have p2 : (1 : ℝ) / 2 ≤ (1 - u) ^ 2 := by
    have := bernoulli_one_sub_u 2
    push_cast at this; norm_num at u1 ⊢; linarith
  have Ah : 1 / 2 ≤ A := by
    refine le_trans ?_ A1
    have := mul_le_mul p2 (show (1 : ℝ) ≤ 1 + 4 * κ by linarith) zero_le_one (one_sub_u_pow_nonneg 2)
    simpa using this
  obtain ⟨-, rlo, -⟩ := roundUp_ge M
  have ru1' : (1 : ℝ) ≤ (ru1 M).val := le_trans (by linarith) rlo
  have nv := mul_rn_val M nf
  rw [← hA] at nv
  have prod : 1 / 2 ≤ (ru1 M).val * A := by
    have := mul_le_mul ru1' Ah (by norm_num) (le_trans zero_le_one ru1')
    simpa using this
  have half300 : (1 : ℝ) / 10 ^ 300 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
    ((by norm_num : (2 : ℝ) ≤ 10 ^ 1).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have n1' := (rn_two M (half300.trans prod)).1
  rw [← nv] at n1'
  set N := (M.mul_rn (ru1 M) (M.add_rn float64One (M.mul_rn (lit M 4) (kappa M D nt nx)))).val with hN
  have Nlo : (1 - u) ^ 3 * ((1 + 9000 * u) * (1 + 4 * κ)) ≤ N := by
    refine le_trans ?_ n1'
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg
    have h := mul_le_mul rlo A1 (mul_nonneg (one_sub_u_pow_nonneg 2) (by positivity)) (le_trans zero_le_one ru1')
    exact le_trans (le_of_eq (by ring)) h
  have dv := div_rn_val M nf cvf zf
  rw [← hN] at dv
  have quo : (1 - u) ^ 3 * (1 + 8000 * u) * (1 + 4 * κ) / C ≤ N / cv.val := by
    rw [div_le_div_iff₀ C0 c0]
    have X0 : 0 ≤ (1 - u) ^ 3 * (1 + 4 * κ) := mul_nonneg (one_sub_u_pow_nonneg 3) (by positivity)
    have h2 : (1 + 8000 * u) * (1 + 10 * u) ≤ 1 + 9000 * u := by
      have uu : u * u ≤ u / 10 ^ 6 := by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 6 by norm_num at u1 ⊢; linarith) u0.le
        linarith
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ (1 - u) ^ 3 * (1 + 8000 * u) * (1 + 4 * κ) from
      mul_nonneg (mul_nonneg (one_sub_u_pow_nonneg 3) (by positivity)) (by positivity))
    have h3 : (1 - u) ^ 3 * (1 + 4 * κ) * ((1 + 8000 * u) * (1 + 10 * u)) * C ≤
        (1 - u) ^ 3 * (1 + 4 * κ) * (1 + 9000 * u) * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 X0) C0.le
    have h4 := mul_le_mul_of_nonneg_right Nlo C0.le
    refine h1.trans (le_trans (le_of_eq (by ring)) (h3.trans (le_trans (le_of_eq (by ring)) h4)))
  have p4 : 1 - 4 * u ≤ (1 - u) ^ 4 := by
    have := bernoulli_one_sub_u 4
    push_cast at this; linarith
  have one4 : 1 ≤ (1 - u) ^ 4 * (1 + 8000 * u) := by
    have h := mul_le_mul_of_nonneg_right p4 (show 0 ≤ 1 + 8000 * u by positivity)
    refine le_trans ?_ h
    have uu : u * u ≤ u / 10 ^ 6 := by
      have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 6 by norm_num at u1 ⊢; linarith) u0.le
      linarith
    nlinarith
  have C1 : C ≤ 1 := Real.cos_le_one _
  have big : (1 : ℝ) / 10 ^ 300 ≤ N / cv.val := by
    refine le_trans ?_ quo
    have p3 : (1 : ℝ) / 2 ≤ (1 - u) ^ 3 := by
      have := bernoulli_one_sub_u 3
      push_cast at this; norm_num at u1 ⊢; linarith
    have h1 : (1 : ℝ) / 2 ≤ (1 - u) ^ 3 * (1 + 8000 * u) * (1 + 4 * κ) := by
      have a : (1 : ℝ) / 2 * 1 ≤ (1 - u) ^ 3 * (1 + 8000 * u) :=
        mul_le_mul p3 (by linarith) zero_le_one (one_sub_u_pow_nonneg 3)
      have b := mul_le_mul a (show (1 : ℝ) ≤ 1 + 4 * κ by linarith) zero_le_one
        (mul_nonneg (one_sub_u_pow_nonneg 3) (by positivity))
      simpa using b
    refine half300.trans (h1.trans ?_)
    rw [le_div_iff₀ C0]
    exact mul_le_of_le_one_right (le_trans (by norm_num) h1) C1
  have r := (rn_two M big).1
  rw [← dv] at r
  refine le_trans ?_ r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left quo one_sub_u_nonneg)
  unfold cosFactor
  rw [← hC, mul_one_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ C0.le
  have X0 : 0 ≤ 1 + 4 * κ := by positivity
  calc 1 + 4 * κ ≤ (1 + 4 * κ) * ((1 - u) ^ 4 * (1 + 8000 * u)) := le_mul_of_one_le_right X0 one4
    _ = (1 - u) * ((1 - u) ^ 3 * (1 + 8000 * u) * (1 + 4 * κ)) := by ring

/-! ## `ehlich_zeller` -/

/-- A finite value of `ehlich_zeller` is above the exact expression by the raise of the program, less the roundings. -/
lemma ez_low {zt zx v rnd e1 e2 : Float64Val} (f : (ez M zt zx v rnd e1 e2).IsFin)
    (zt1 : 1 ≤ zt.val) (zx1 : 1 ≤ zx.val) (v0 : 0 ≤ v.val) (r0 : 0 ≤ rnd.val) (e10 : 0 ≤ e1.val)
    (e20 : 0 ≤ e2.val) (k1 : Kept (zx.val * (M.add_rn (M.add_rn v rnd) e2).val))
    (k2 : Kept (zt.val * (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn (M.add_rn v rnd) e2)) e2) e1).val))
    (k3 : Kept ((M.add_rn (M.mul_rn zt (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn (M.add_rn v rnd) e2)) e2) e1))
      e1).val * (ru1 M).val)) :
    (1 + 8900 * u) * ((zt.val * (zx.val * (v.val + rnd.val + e2.val) + e2.val + e1.val)) + e1.val)
      ≤ (ez M zt zx v rnd e1 e2).val := by
  have u0 := u_pos
  have u1 := u_small
  have c0 := one_sub_u_nonneg
  unfold ez at f ⊢
  set s0 := M.add_rn v rnd with hs0
  set s1 := M.add_rn s0 e2 with hs1
  set s2 := M.mul_rn zx s1 with hs2
  set s3 := M.add_rn s2 e2 with hs3
  set s4 := M.add_rn s3 e1 with hs4
  set s5 := M.mul_rn zt s4 with hs5
  set s6 := M.add_rn s5 e1 with hs6
  obtain ⟨f6, fru⟩ := mul_rn_isFin_args M f
  obtain ⟨f5, fe1⟩ := add_rn_isFin_args M f6
  obtain ⟨fzt, f4⟩ := mul_rn_isFin_args M f5
  obtain ⟨f3, -⟩ := add_rn_isFin_args M f4
  obtain ⟨f2, fe2⟩ := add_rn_isFin_args M f3
  obtain ⟨fzx, f1⟩ := mul_rn_isFin_args M f2
  obtain ⟨f0, -⟩ := add_rn_isFin_args M f1
  obtain ⟨fv, frnd⟩ := add_rn_isFin_args M f0
  have addlow : ∀ a b : Float64Val, a.IsFin → b.IsFin → (M.add_rn a b).IsFin → 0 ≤ a.val → 0 ≤ b.val →
      (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by
    intro a b af bf abf a0 b0
    rw [add_rn_val M abf]
    exact rn_add_ge M (isFloat64Unbounded_val af) (isFloat64Unbounded_val bf) (add_nonneg a0 b0)
  have mullow : ∀ a b : Float64Val, (M.mul_rn a b).IsFin → Kept (a.val * b.val) → 0 ≤ a.val → 0 ≤ b.val →
      (1 - u) * (a.val * b.val) ≤ (M.mul_rn a b).val := by
    intro a b abf k a0 b0
    rw [mul_rn_val M abf]
    exact rn_ge_kept M k (mul_nonneg a0 b0)
  have zt0 : 0 ≤ zt.val := le_trans zero_le_one zt1
  have zx0 : 0 ≤ zx.val := le_trans zero_le_one zx1
  have ru0 : 0 ≤ (ru1 M).val := le_trans (by positivity) (roundUp_ge M).2.1
  -- chain
  have t0 := addlow v rnd fv frnd f0 v0 r0
  rw [← hs0] at t0
  have n0 : 0 ≤ s0.val := le_trans (mul_nonneg c0 (add_nonneg v0 r0)) t0
  have t1 := addlow s0 e2 f0 fe2 f1 n0 e20
  rw [← hs1] at t1
  have n1 : 0 ≤ s1.val := le_trans (mul_nonneg c0 (add_nonneg n0 e20)) t1
  have t2 := mullow zx s1 f2 k1 zx0 n1
  rw [← hs2] at t2
  have n2 : 0 ≤ s2.val := le_trans (mul_nonneg c0 (mul_nonneg zx0 n1)) t2
  have t3 := addlow s2 e2 f2 fe2 f3 n2 e20
  rw [← hs3] at t3
  have n3 : 0 ≤ s3.val := le_trans (mul_nonneg c0 (add_nonneg n2 e20)) t3
  have t4 := addlow s3 e1 f3 fe1 f4 n3 e10
  rw [← hs4] at t4
  have n4 : 0 ≤ s4.val := le_trans (mul_nonneg c0 (add_nonneg n3 e10)) t4
  have t5 := mullow zt s4 f5 k2 zt0 n4
  rw [← hs5] at t5
  have n5 : 0 ≤ s5.val := le_trans (mul_nonneg c0 (mul_nonneg zt0 n4)) t5
  have t6 := addlow s5 e1 f5 fe1 f6 n5 e10
  rw [← hs6] at t6
  have n6 : 0 ≤ s6.val := le_trans (mul_nonneg c0 (add_nonneg n5 e10)) t6
  have t7 := mullow s6 (ru1 M) f k3 n6 ru0
  have c1 : 1 - u ≤ 1 := one_sub_u_le_one
  -- each step with a power of (1-u)
  have pw : ∀ k : ℕ, 0 ≤ (1 - u) ^ k := one_sub_u_pow_nonneg
  have keep : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → (1 - u) ^ k * x ≤ x := fun k x x0 =>
    mul_le_of_le_one_left x0 (one_sub_u_pow_le_one k)
  have down : ∀ (k : ℕ) (a b x y z : ℝ), 0 ≤ a → 0 ≤ b → (1 - u) ^ k * x ≤ y → (1 - u) * (y + b) ≤ z →
      b = a → (1 - u) ^ (k + 1) * (x + a) ≤ z := by
    intro k a b x y z a0 b0 h1 h2 e
    subst e
    refine le_trans ?_ h2
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0
    rw [mul_add]
    exact add_le_add h1 (keep k b a0)
  have times : ∀ (k : ℕ) (a x y z : ℝ), 0 ≤ a → (1 - u) ^ k * x ≤ y → (1 - u) * (a * y) ≤ z →
      (1 - u) ^ (k + 1) * (a * x) ≤ z := by
    intro k a x y z a0 h1 h2
    refine le_trans ?_ h2
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 a0
  have u1' : (1 - u) ^ 1 * (v.val + rnd.val) ≤ s0.val := by rwa [pow_one]
  have u2 := down 1 e2.val e2.val _ _ _ e20 e20 u1' t1 rfl
  have u3 := times 2 zx.val _ _ _ zx0 u2 t2
  have u4 := down 3 e2.val e2.val _ _ _ e20 e20 u3 t3 rfl
  have u5 := down 4 e1.val e1.val _ _ _ e10 e10 u4 t4 rfl
  have u6 := times 5 zt.val _ _ _ zt0 u5 t5
  have u7 := down 6 e1.val e1.val _ _ _ e10 e10 u6 t6 rfl
  have u8 : (1 - u) ^ 8 * ((zt.val * (zx.val * (v.val + rnd.val + e2.val) + e2.val + e1.val) + e1.val)
      * (ru1 M).val) ≤ (M.mul_rn s6 (ru1 M)).val := by
    refine le_trans ?_ t7
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right u7 ru0
  refine le_trans ?_ u8
  set X := zt.val * (zx.val * (v.val + rnd.val + e2.val) + e2.val + e1.val) + e1.val with hX
  have X0 : 0 ≤ X := by
    rw [hX]
    exact add_nonneg (mul_nonneg zt0 (add_nonneg (add_nonneg (mul_nonneg zx0
      (add_nonneg (add_nonneg v0 r0) e20)) e20) e10)) e10
  have p8 : 1 - 8 * u ≤ (1 - u) ^ 8 := by
    have := bernoulli_one_sub_u 8
    push_cast at this; linarith
  have c : 1 + 8900 * u ≤ (1 - u) ^ 8 * (1 + 9000 * u) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right p8 (by positivity))
    have uu : u * u ≤ u / 10 ^ 6 := by
      have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 6 by norm_num at u1 ⊢; linarith) u0.le
      linarith
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right c X0
  have h2 := mul_le_mul_of_nonneg_left (roundUp_ge M).2.1 (mul_nonneg (pw 8) X0)
  refine h1.trans (le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq ?_)))
  unfold ru1
  ring

end bounds.second_model_suprema.SubCell
