import Audit.bounds.SubCellLamRound

/-!
# `_sub_cell_suprema`, output (I): `lam` and `strain_opnorm` (step 9), for the sampled labels

`quadL x` is the quadratic form of the symmetric part of `∇W` on a unit vector `x`, a linear function of `∇W` of norm
at most 1. Hence steps 5 to 8 hold for it. At the samples it is known from `extreme_eigenvalues` (`eigPeak_low`).
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

/-! ## The quadratic form as a linear function -/

noncomputable def quadL (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin (partSize 2)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => quad w x
      map_add' := fun v w => by
        simp only [quad, PiLp.add_apply, Fin.sum_univ_three]; ring
      map_smul' := fun r w => by
        simp only [quad, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three, RingHom.id_apply]; ring }

lemma quadL_apply (x : Fin 3 → ℝ) (w : EuclideanSpace ℝ (Fin (partSize 2))) : quadL x w = quad w x := rfl

lemma quad_le {x : Fin 3 → ℝ} (hx : ∑ i, x i ^ 2 = 1) (w : EuclideanSpace ℝ (Fin (partSize 2))) :
    |quad w x| ≤ ‖w‖ := by
  have e : quad w x = ∑ p : Fin 3 × Fin 3, (x p.1 * x p.2) * w (idx p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      change x i * w (idx i j) * x j = _; ring
  have n : ‖w‖ ^ 2 = ∑ p : Fin 3 × Fin 3, w (idx p.1 p.2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Real.norm_eq_abs, sq_abs]
    change ∑ i : Fin 9, w i ^ 2 = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [add_assoc, add_zero]
    rfl
  have one : ∑ p : Fin 3 × Fin 3, (x p.1 * x p.2) ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [mul_pow, ← Finset.mul_sum, hx, mul_one]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin 3 × Fin 3 => x p.1 * x p.2)
    fun p => w (idx p.1 p.2)
  rw [← e, one, one_mul, ← n] at cs
  exact abs_le_of_sq_le_sq cs (norm_nonneg _)

/-! ## Peaks of the eigenvalues over the samples -/

variable (M : ArithModel)

/-- `at_node['lam_max']`, `at_node['lam_min']`: the largest `λ_max` and the largest `-λ_min`. -/
noncomputable def eigPeak {α : Type} [Fintype α] (V : α → Fin (partSize 2) → Float64Val) :
    Prog (Float64Val × Float64Val) := do
  let ev ← Prog.each fun s : Fin (Fintype.card α) => eigRow M (V ((Fintype.equivFin α).symm s))
  let la ← Assume.torch.max fun s => (ev s).1
  let mu ← Assume.torch.max fun s => (ev s).2.neg
  pure (la, mu)

/-- `at_dev['strain']`: the largest `max(λ_max, -λ_min)`. -/
noncomputable def strPeak {α : Type} [Fintype α] (V : α → Fin (partSize 2) → Float64Val) : Prog Float64Val := do
  let ev ← Prog.each fun s : Fin (Fintype.card α) => eigRow M (V ((Fintype.equivFin α).symm s))
  let mx ← Prog.each fun s => Assume.torch.maximum (ev s).1 (ev s).2.neg
  Assume.torch.max mx

lemma neg_isFin {x : Float64Val} (h : x.neg.IsFin) : x.IsFin ∧ x.neg.val = -x.val := by
  rcases x with ⟨y, hy⟩ | _ | _ | _
  · exact ⟨trivial, rfl⟩
  all_goals exact h.elim

lemma eigRow_notLow {w : Fin (partSize 2) → Float64Val} {out : Float64Val × Float64Val} (h : out ∈ eigRow M w) :
    out.1 ≠ .negInf ∧ out.2.neg ≠ .negInf := by
  obtain ⟨-, both, nf, -⟩ := extreme_eigenvalues.contract M h
  by_cases f : out.1.IsFin
  · have g := both.1 f
    refine ⟨fun e => by rw [e] at f; exact f, fun e => ?_⟩
    rcases ho : out.2 with ⟨y, hy⟩ | _ | _ | _ <;> rw [ho] at e g <;> simp [Float64Val.neg, Float64Val.IsFin] at e g
  · obtain ⟨h1, h2⟩ := nf f
    refine ⟨?_, ?_⟩
    · rcases h1 with e | e <;> rw [e] <;> simp
    · rcases h2 with e | e <;> rw [e] <;> simp [Float64Val.neg]

/-- What the two peaks say of every sample. -/
lemma eigPeak_low {α : Type} [Fintype α] {V : α → Fin (partSize 2) → Float64Val} {la mu : Float64Val}
    (h : (la, mu) ∈ eigPeak M V) :
    la ≠ .negInf ∧ mu ≠ .negInf ∧ (la.IsFin → mu.IsFin → ∀ s, ∀ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = 1 →
      quad (WithLp.toLp 2 fun i => (V s i).val) x ≤ la.val + 54 / 10 ^ 9 * max la.val mu.val + 1 / 10 ^ 138 ∧
      -quad (WithLp.toLp 2 fun i => (V s i).val) x ≤ mu.val + 54 / 10 ^ 9 * max la.val mu.val + 1 / 10 ^ 138) := by
  unfold eigPeak at h
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at h
  obtain ⟨ev, hev, l, hl, m, hm, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  refine ⟨?_, ?_, fun lf mf s x hx => ?_⟩
  · obtain ⟨⟨k, hk⟩, -⟩ := hl
    rw [hk]; exact (eigRow_notLow M (hev k)).1
  · obtain ⟨⟨k, hk⟩, -⟩ := hm
    rw [hk]; exact (eigRow_notLow M (hev k)).2
  · set k := Fintype.equivFin α s with hk
    have hr := hev k
    rw [hk, Equiv.symm_apply_apply, ← hk] at hr
    have a := max_spec hl lf (fun i => (eigRow_notLow M (hev i)).1) k
    have b := max_spec hm mf (fun i => (eigRow_notLow M (hev i)).2) k
    obtain ⟨-, bv⟩ := neg_isFin b.1
    rw [bv] at b
    obtain ⟨-, -, row⟩ := eig_row M hr a.1
    have r := row x hx
    have mm : max (ev k).1.val (-(ev k).2.val) ≤ max la.val mu.val := max_le_max a.2 b.2
    constructor <;> linarith [r.1, r.2, a.2, b.2]

/-- The same for `at_dev['strain']`. -/
lemma strPeak_low {α : Type} [Fintype α] {V : α → Fin (partSize 2) → Float64Val} {d : Float64Val}
    (h : d ∈ strPeak M V) :
    d ≠ .negInf ∧ (d.IsFin → -(1 / 10 ^ 138) ≤ d.val ∧ ∀ s, ∀ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = 1 →
      |quad (WithLp.toLp 2 fun i => (V s i).val) x| ≤ (1 + 54 / 10 ^ 9) * d.val + 1 / 10 ^ 138) := by
  unfold strPeak at h
  simp only [Prog.mem_bind, Prog.mem_each] at h
  obtain ⟨ev, hev, mx, hmx, hd⟩ := h
  have nl : ∀ k, mx k ≠ .negInf := by
    intro k
    obtain ⟨⟨i, hi⟩, -⟩ := hmx k
    rw [hi]
    fin_cases i
    · exact (eigRow_notLow M (hev k)).1
    · exact (eigRow_notLow M (hev k)).2
  have key : d.IsFin → ∀ k, (ev k).1.IsFin ∧ max (ev k).1.val (-(ev k).2.val) ≤ d.val := by
    intro df k
    have a := max_spec hd df nl k
    obtain ⟨b1, b2, b3, b4, -⟩ := maximum_spec (hmx k) a.1 (eigRow_notLow M (hev k)).1 (eigRow_notLow M (hev k)).2
    rw [(neg_isFin b2).2] at b4
    exact ⟨b1, max_le (b3.trans a.2) (b4.trans a.2)⟩
  refine ⟨?_, fun df => ⟨?_, fun s x hx => ?_⟩⟩
  · obtain ⟨⟨k, hk⟩, -⟩ := hd
    rw [hk]; exact nl k
  · obtain ⟨⟨k, -⟩, -⟩ := hd
    obtain ⟨f, le⟩ := key df k
    exact (eig_row M (hev k) f).2.1.trans le
  · set k := Fintype.equivFin α s with hk
    have hr := hev k
    rw [hk, Equiv.symm_apply_apply, ← hk] at hr
    obtain ⟨f, le⟩ := key df k
    obtain ⟨-, -, row⟩ := eig_row M hr f
    have r := row x hx
    have l1 := (le_max_left (ev k).1.val (-(ev k).2.val)).trans le
    have l2 := (le_max_right (ev k).1.val (-(ev k).2.val)).trans le
    rw [abs_le]
    constructor <;> linarith [r.1, r.2]

/-! ## Numbers that are never below 0 -/

lemma nn_tdiv {x : Float64Val} (h : NonNegOrInf x) : NonNegOrInf (tdivN M x (lit M 2)) :=
  nonNegOrInf_mul_rn M h (nonNegOrInf_of_fin (two_inv M).1 (by rw [(two_inv M).2]; norm_num))

lemma nn_onePlus {x : ℝ} (x0 : 1 / 10 ^ 11 ≤ x) (x1 : x ≤ 1 / 10 ^ 6) : NonNegOrInf (onePlus M x) := by
  obtain ⟨f, l, -⟩ := onePlus_ok M x0 x1
  have : 0 ≤ x := le_trans (by positivity) x0
  exact nonNegOrInf_of_fin f (le_trans (by linarith) l)

lemma nn_cut {x c : Float64Val} (h : c ∈ Assume.torch.maximum x float64Zero) : NonNegOrInf c := by
  have le : c = .nan ∨ float64Zero.le c := h.2.imp id fun g => g 1
  rcases c with ⟨y, hy⟩ | _ | _ | _
  · refine ⟨by simp, fun _ => ?_⟩
    rcases le with e | e
    · cases e
    · exact e
  · simp [NonNegOrInf, Float64Val.IsFin]
  · rcases le with e | e
    · cases e
    · exact e.elim
  · simp [NonNegOrInf, Float64Val.IsFin]

lemma nn_lamArg {la mu c extra : Float64Val} (hc : c ∈ Assume.torch.maximum (M.add_rn la mu) float64Zero)
    (ne : NonNegOrInf extra) : NonNegOrInf (lamArg M la mu c extra) :=
  nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M (nn_tdiv M (nn_cut hc))
    (nn_onePlus M le_rfl (by norm_num))) (nn_spread M la mu)) ne

lemma nn_ezF {zt zx fac1 v e1 e2 : Float64Val} (n1 : NonNegOrInf zt) (n2 : NonNegOrInf zx) (n3 : NonNegOrInf fac1)
    (n4 : NonNegOrInf v) (n5 : NonNegOrInf e1) (n6 : NonNegOrInf e2) : NonNegOrInf (ezF M zt zx fac1 v e1 e2) := by
  have u0 := u_pos
  have ru : NonNegOrInf (ru1 M) := nonNegOrInf_of_fin (roundUp_ge M).1 (le_trans (by linarith) (roundUp_ge M).2.1)
  unfold ezF ez
  exact nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M n1 (nonNegOrInf_add_rn M
    (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M n2 (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M
    (nonNegOrInf_mul_rn M n3 n4) nonNegOrInf_zero) n6)) n6) n5)) n5) ru

/-! ## The arguments of the norm -/

/-- `(max(la, mu) + a_gw) * (1 + 4e-7) + e_gw[0]`, line 661. -/
noncomputable def normArg (top a2 e0 : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn (M.add_rn top a2) (onePlus M (4 / 10 ^ 7))) e0

/-- `at_dev['strain'] * (1 + 4e-7) + e_gw[0] + err_ctr['gradW']`, line 665. -/
noncomputable def strArg (dev e0 ctr : Float64Val) : Float64Val :=
  M.add_rn (M.add_rn (M.mul_rn dev (onePlus M (4 / 10 ^ 7))) e0) ctr

/-- `max(la, mu) * (1 + 4e-7) + err_ctr['gradW']`, line 668. -/
noncomputable def normCtr (top ctr : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn top (onePlus M (4 / 10 ^ 7))) ctr

/-- Powers of ten that stand for "absolutely small". -/
private lemma tens : ∃ τ : ℝ, 0 < τ ∧ (1 : ℝ) / 10 ^ 138 = τ ∧ (1 : ℝ) / 10 ^ 137 = 10 * τ ∧ (1 : ℝ) / 10 ^ 200 ≤ τ ∧
    (10 ^ 20 : ℝ) * τ ≤ 1 / 10 ^ 112 ∧ (10 ^ 20 : ℝ) * τ ≤ 1 / 10 ^ 100 := by
  have e : (1 : ℝ) / 10 ^ 118 = 10 ^ 20 * (1 / 10 ^ 138) := by
    rw [show (10 : ℝ) ^ 138 = 10 ^ 20 * 10 ^ 118 by rw [← pow_add]]; field_simp
  refine ⟨1 / 10 ^ 138, by positivity, rfl, ?_, ?_, ?_, ?_⟩
  · rw [show (10 : ℝ) ^ 138 = 10 * 10 ^ 137 by ring]; field_simp
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · rw [← e]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · rw [← e]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

private lemma sum_ge {a b : Float64Val} (f : (M.add_rn a b).IsFin) (h : 0 ≤ a.val + b.val) :
    (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by
  have e := add_rn_rel_err M f
  rw [abs_of_nonneg h] at e
  linarith [(abs_le.1 e).1]

/-- The argument of `lam_bound`, first form, pays for the samples. -/
lemma lamFirst_ok {la mu c e0 R : Float64Val} (hc : c ∈ Assume.torch.maximum (M.add_rn la mu) float64Zero)
    (f : (lamArg M la mu c (M.add_rn e0 R)).IsFin) (big : 1 / 10 ^ 100 ≤ max la.val mu.val) (e00 : 0 ≤ e0.val)
    (R0 : 0 ≤ R.val) (pm : 0 ≤ la.val + mu.val + 2 * (54 / 10 ^ 9 * max la.val mu.val + 1 / 10 ^ 138)) :
    0 ≤ (lamArg M la mu c (M.add_rn e0 R)).val ∧
    ((la.val + mu.val) / 2 + 54 / 10 ^ 9 * max la.val mu.val + 1 / 10 ^ 138 + 96 / 100 * e0.val)
      + (1 + 50 * u) * R.val ≤ (1 + 1000 * u) * (lamArg M la mu c (M.add_rn e0 R)).val := by
  have xf := (add_rn_isFin_args M (show (M.add_rn _ _).IsFin from f)).2
  have x := sum_ge M xf (add_nonneg e00 R0)
  have x0 : 0 ≤ (M.add_rn e0 R).val := le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg e00 R0)) x
  obtain ⟨r0, r⟩ := lamArg_low M hc f x0
  refine ⟨r0, ?_⟩
  have u0 := u_pos
  have u1 : u ≤ 1 / 10 ^ 15 := u_le16.trans (by norm_num)
  obtain ⟨τ, τ0, t1, -, t3, -, t5⟩ := tens
  rw [t1] at pm ⊢
  have BA : max la.val mu.val ≤ |la.val| + |mu.val| :=
    max_le ((le_abs_self _).trans (by linarith [abs_nonneg mu.val]))
      ((le_abs_self _).trans (by linarith [abs_nonneg la.val]))
  set B := max la.val mu.val
  set A := |la.val| + |mu.val|
  set arg := (lamArg M la mu c (M.add_rn e0 R)).val
  set X := (M.add_rn e0 R).val
  have big' := t5.trans big
  have t3' := t3
  replace r := r.trans (add_le_add_right t3 _)
  set E := e0.val + R.val with hE
  have E0 : 0 ≤ E := add_nonneg e00 R0
  have uE : 0 ≤ u * E := mul_nonneg u0.le E0
  have uR : u * R.val ≤ u * E := mul_le_mul_of_nonneg_left (by linarith) u0.le
  have ue := mul_nonneg u0.le e00
  have E1 : E ≤ 2 * X := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - u by norm_num at u1 ⊢; linarith) E0
    linarith
  have ur : u * arg ≤ 1 / 100 * arg := mul_le_mul_of_nonneg_right (u1.trans (by norm_num)) r0
  have X1 : E ≤ 3 * arg + B + 10 * τ := by
    norm_num at r pm ⊢
    linarith only [E1, r, ur, pm, t3', BA, big', τ0, r0]
  have uX := mul_le_mul_of_nonneg_left X1 u0.le
  have ub : u * B ≤ 1 / 10 ^ 15 * B := mul_le_mul_of_nonneg_right u1 (by linarith)
  have uτ : u * τ ≤ τ := mul_le_of_le_one_left τ0.le u_lt_one.le
  have e10 : R.val = E - e0.val := by rw [hE]; ring
  norm_num at r pm ub big' ⊢
  linarith only [r, pm, ub, big', uX, uE, uR, ue, uτ, x, t3', BA, e10, τ0, e00, hE]

/-- The argument of the norm, first form. -/
lemma normArg_ok {B top a2 e0 : Float64Val} (ht : top.val = B.val) (f : (normArg M top a2 e0).IsFin)
    (big : 1 / 10 ^ 100 ≤ B.val) (e00 : 0 ≤ e0.val) (R0 : 0 ≤ a2.val) :
    0 ≤ (normArg M top a2 e0).val ∧
    ((1 + 54 / 10 ^ 9) * B.val + 1 / 10 ^ 138 + 96 / 100 * e0.val) + (1 + 50 * u) * a2.val
      ≤ (1 + 1000 * u) * (normArg M top a2 e0).val := by
  have f' := f
  unfold normArg at f' ⊢
  obtain ⟨tf, -⟩ := add_rn_isFin_args M f'
  obtain ⟨sf, -⟩ := mul_rn_isFin_args M tf
  have B0 : 0 ≤ B.val := le_trans (by positivity) big
  have s := sum_ge M sf (by rw [ht]; exact add_nonneg B0 R0)
  rw [ht] at s
  have s0 := le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg B0 R0)) s
  obtain ⟨t1, t2⟩ := up4_low M tf (le_trans (neg_nonpos.2 (by positivity)) s0)
  have t0 : 0 ≤ (M.mul_rn (M.add_rn top a2) (onePlus M (4 / 10 ^ 7))).val := by
    rw [mul_rn_val M tf]
    exact rn_nonneg M (mul_nonneg s0 (le_trans (by norm_num) (onePlus_ok M (x := 4 / 10 ^ 7) (by norm_num)
      (by norm_num)).2.1))
  have r := sum_ge M f' (add_nonneg t0 e00)
  have r0 := le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg t0 e00)) r
  refine ⟨r0, ?_⟩
  have u0 := u_pos
  have u1 : u ≤ 1 / 10 ^ 15 := u_le16.trans (by norm_num)
  obtain ⟨τ, τ0, q1, q2, -, -, q5⟩ := tens
  rw [q2] at t1
  rw [q1]
  have big' := q5.trans big
  set b := (M.add_rn top a2).val
  set t := (M.mul_rn (M.add_rn top a2) (onePlus M (4 / 10 ^ 7))).val
  set arg := (M.add_rn (M.mul_rn (M.add_rn top a2) (onePlus M (4 / 10 ^ 7))) e0).val
  have t00 : t + e0.val ≤ (1 + 2 * u) * arg := by
    have X0 : 0 ≤ t + e0.val := add_nonneg t0 e00
    have h5 := mul_le_mul_of_nonneg_left r (show 0 ≤ 1 + 2 * u by linarith)
    refine le_trans ?_ h5
    rw [← mul_assoc]
    refine le_mul_of_one_le_left X0 ?_
    nlinarith
  have uB := mul_le_mul_of_nonneg_right u1 B0
  have ua := mul_le_mul_of_nonneg_right u1 R0
  have uarg := mul_nonneg u0.le r0
  norm_num at t1 big' uB ua ⊢
  linarith only [t1, big', uB, ua, uarg, t00, s, τ0, e00, R0, B0]

/-- The argument of the difference in the second forms. -/
lemma strArg_ok {dev e0 ctr : Float64Val} (f : (strArg M dev e0 ctr).IsFin) (d0 : -(1 / 10 ^ 138) ≤ dev.val)
    (e00 : 0 ≤ e0.val) (c0 : 1 / 10 ^ 112 ≤ ctr.val) :
    0 ≤ (strArg M dev e0 ctr).val ∧
    (1 + 54 / 10 ^ 9) * dev.val + 1 / 10 ^ 138 + (96 / 100 * e0.val + 8 / 100 * ctr.val)
      ≤ (1 + 1000 * u) * (strArg M dev e0 ctr).val := by
  have f' := f
  unfold strArg at f' ⊢
  obtain ⟨sf, -⟩ := add_rn_isFin_args M f'
  obtain ⟨tf, -⟩ := add_rn_isFin_args M sf
  obtain ⟨t1, t2⟩ := up4_low M tf d0
  have e1 := (abs_le.1 (add_rn_rel_err M sf)).1
  have u0 := u_pos
  have u1 : u ≤ 1 / 10 ^ 15 := u_le16.trans (by norm_num)
  obtain ⟨τ, τ0, q1, q2, -, q4, -⟩ := tens
  rw [q2] at t1 t2
  rw [q1] at d0 ⊢
  have big' := q4.trans c0
  have c00 : 0 ≤ ctr.val := le_trans (by positivity) c0
  set t := (M.mul_rn dev (onePlus M (4 / 10 ^ 7))).val
  set s := (M.add_rn (M.mul_rn dev (onePlus M (4 / 10 ^ 7))) e0).val
  have s1 : t + e0.val - u * (t + e0.val) - 20 * τ ≤ s := by
    have h1 : |t + e0.val| ≤ t + e0.val + 20 * τ := by
      rw [abs_le]; constructor <;> linarith
    have h2 := mul_le_mul_of_nonneg_left h1 u0.le
    have h3 : u * (20 * τ) ≤ 1 * (20 * τ) := mul_le_mul_of_nonneg_right u_lt_one.le (by positivity)
    linarith
  have ut : u * (t + e0.val) ≤ 1 / 10 ^ 15 * (t + e0.val) + 10 * τ := by
    have h1 := mul_le_mul_of_nonneg_right u1 (show 0 ≤ t + e0.val + 10 * τ by linarith)
    have h3 : 0 ≤ u * (10 * τ) := by positivity
    norm_num at h1 ⊢
    linarith
  have s2 : 0 ≤ s + ctr.val := by
    norm_num at big' ut
    linarith only [s1, ut, big', t2, e00, τ0]
  have r := sum_ge M f' s2
  have r0 := le_trans (mul_nonneg one_sub_u_nonneg s2) r
  refine ⟨r0, ?_⟩
  set arg := (M.add_rn (M.add_rn (M.mul_rn dev (onePlus M (4 / 10 ^ 7))) e0) ctr).val
  have t00 : s + ctr.val ≤ (1 + 2 * u) * arg := by
    have h5 := mul_le_mul_of_nonneg_left r (show 0 ≤ 1 + 2 * u by linarith)
    refine le_trans ?_ h5
    rw [← mul_assoc]
    refine le_mul_of_one_le_left s2 ?_
    nlinarith
  have uarg := mul_nonneg u0.le r0
  norm_num at t1 big' ut d0 ⊢
  linarith only [t1, big', ut, uarg, t00, s1, τ0, e00, d0, t2]

/-- The argument of the norm of the constants. -/
lemma normCtr_ok {top ctr : Float64Val} (f : (normCtr M top ctr).IsFin) (d0 : -(1 / 10 ^ 137) ≤ top.val)
    (c0 : 1 / 10 ^ 112 ≤ ctr.val) :
    0 ≤ (normCtr M top ctr).val ∧
    (1 + 54 / 10 ^ 9) * top.val + 1 / 10 ^ 138 + 8 / 100 * ctr.val ≤ (1 - 8000 * u) * (normCtr M top ctr).val := by
  have f' := f
  unfold normCtr at f' ⊢
  obtain ⟨tf, -⟩ := add_rn_isFin_args M f'
  have u0 := u_pos
  have u1 : u ≤ 1 / 10 ^ 15 := u_le16.trans (by norm_num)
  obtain ⟨-, kl, k2⟩ := onePlus_ok M (x := 4 / 10 ^ 7) (by norm_num) (by norm_num)
  have e := mul_rn_abs_err M tf
  obtain ⟨τ, τ0, q1, q2, -, q4, -⟩ := tens
  have eta : etaMin ≤ τ := by
    rw [← q1]
    exact eta_tiny.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [q2] at d0
  rw [q1]
  have big' := q4.trans c0
  have c00 : 0 ≤ ctr.val := le_trans (by positivity) c0
  set k := (onePlus M (4 / 10 ^ 7)).val
  set t := (M.mul_rn top (onePlus M (4 / 10 ^ 7))).val
  have k0 : 0 ≤ k := le_trans (by norm_num) kl
  have t1 : (1 + 1 / 10 ^ 7) * top.val ≤ t + 100 * τ := by
    rcases le_total 0 top.val with h | h
    · have h1 := mul_le_mul_of_nonneg_left kl h
      have X0 : 0 ≤ top.val * k := mul_nonneg h k0
      rw [abs_of_nonneg X0] at e
      have h2 := mul_le_mul_of_nonneg_right u1 X0
      have h3 := mul_le_mul_of_nonneg_left k2 h
      have e1 := (abs_le.1 e).1
      norm_num at h1 h2 ⊢
      linarith only [h1, h2, h3, e1, eta, τ0, h]
    · have h1 : -(20 * τ) ≤ top.val * k := by nlinarith
      have h4 : top.val * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h k0
      have h5 : |top.val * k| ≤ 20 * τ := by rw [abs_of_nonpos h4]; linarith
      have h2 := mul_le_mul u_lt_one.le h5 (abs_nonneg _) zero_le_one
      have e1 := (abs_le.1 e).1
      norm_num
      linarith only [h1, h2, e1, eta, τ0, h]
  have s2 : 0 ≤ t + ctr.val := by
    have : (1 + 1 / 10 ^ 7) * top.val ≥ -(20 * τ) := by norm_num; linarith only [d0, τ0]
    norm_num at big'
    linarith only [this, t1, big', τ0]
  have r := sum_ge M f' s2
  have r0 := le_trans (mul_nonneg one_sub_u_nonneg s2) r
  refine ⟨r0, ?_⟩
  set arg := (M.add_rn (M.mul_rn top (onePlus M (4 / 10 ^ 7))) ctr).val
  have t00 : (1 - 8010 * u) * (t + ctr.val) ≤ (1 - 8000 * u) * arg := by
    have h5 := mul_le_mul_of_nonneg_left r (show 0 ≤ 1 - 8000 * u by norm_num at u1 ⊢; linarith)
    refine le_trans ?_ h5
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ s2
    nlinarith
  refine le_trans ?_ t00
  have h6 := mul_le_mul_of_nonneg_left (show (1 + 1 / 10 ^ 7) * top.val - 100 * τ + ctr.val ≤ t + ctr.val by linarith)
    (show 0 ≤ 1 - 8010 * u by norm_num at u1 ⊢; linarith)
  refine le_trans ?_ h6
  have h7 := mul_le_mul_of_nonneg_right u1 (show 0 ≤ top.val + 10 * τ by linarith)
  have h8 := mul_le_mul_of_nonneg_right u1 c00
  have h9 : 0 ≤ u * τ := mul_nonneg u0.le τ0.le
  norm_num at h7 h8 big' ⊢
  linarith only [h7, h8, h9, big', d0, τ0, c00]

/-- The argument of `lam_bound` for the constants. Half of `ctr` is left over. -/
lemma lamCtr_ok {la mu c ctr : Float64Val} (hc : c ∈ Assume.torch.maximum (M.add_rn la mu) float64Zero)
    (f : (lamArg M la mu c ctr).IsFin) (c0 : 1 / 10 ^ 112 ≤ ctr.val)
    (pm : 0 ≤ la.val + mu.val + 2 * (54 / 10 ^ 9 * max la.val mu.val + 1 / 10 ^ 138)) :
    0 ≤ (lamArg M la mu c ctr).val ∧
    ((la.val + mu.val) / 2 + 54 / 10 ^ 9 * max la.val mu.val + 1 / 10 ^ 138 + 8 / 100 * ctr.val) + ctr.val / 2
      ≤ (1 - 8000 * u) * (lamArg M la mu c ctr).val := by
  have c00 : 0 ≤ ctr.val := le_trans (by positivity) c0
  obtain ⟨r0, r⟩ := lamArg_low M hc f c00
  refine ⟨r0, ?_⟩
  have u0 := u_pos
  have u1 : u ≤ 1 / 10 ^ 15 := u_le16.trans (by norm_num)
  obtain ⟨τ, τ0, t1, -, t3, t4, -⟩ := tens
  rw [t1] at pm ⊢
  have BA : max la.val mu.val ≤ |la.val| + |mu.val| :=
    max_le ((le_abs_self _).trans (by linarith [abs_nonneg mu.val]))
      ((le_abs_self _).trans (by linarith [abs_nonneg la.val]))
  have lm : la.val + mu.val ≤ |la.val| + |mu.val| := add_le_add (le_abs_self _) (le_abs_self _)
  set B := max la.val mu.val
  set A := |la.val| + |mu.val| with hA
  have A0 : 0 ≤ A := by positivity
  set arg := (lamArg M la mu c ctr).val
  have big' := t4.trans c0
  set X := (la.val + mu.val) / 2 + 19 / 10 ^ 8 * A + ctr.val with hX
  have XA : X ≤ A + ctr.val := by rw [hX]; norm_num; linarith only [lm, A0]
  have h1 := mul_le_mul_of_nonneg_left r (show 0 ≤ 1 - 8020 * u by norm_num at u1 ⊢; linarith)
  have h2 : (1 - 8020 * u) * ((1 + 10 * u) * arg + 1 / 10 ^ 200) ≤ (1 - 8000 * u) * arg + τ := by
    have h3 : (1 - 8020 * u) * (1 + 10 * u) ≤ 1 - 8000 * u := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 r0
    have h5 : (1 - 8020 * u) * (1 / 10 ^ 200) ≤ 1 / 10 ^ 200 :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    linarith
  have uX := (mul_le_mul_of_nonneg_left XA u0.le).trans
    (mul_le_mul_of_nonneg_right u1 (add_nonneg A0 c00))
  norm_num at uX big' pm ⊢
  norm_num at hX
  linarith only [h1, h2, uX, big', BA, τ0, hX, A0, c00]

end bounds.second_model_suprema.SubCell
