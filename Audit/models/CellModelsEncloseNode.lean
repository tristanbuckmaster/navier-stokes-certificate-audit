import Audit.models.CellModelsEncloseRound

/-!
# `enclose`, lines 695-716: the norms, and a label that is not kept
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

/-! ### Lines 695-716 -/

/-- The root of a sum of squares of numbers that are never below 0. -/
lemma norm_sum (M : ArithModel) {n : ℕ} (hn : n ≤ 9) {a : Fin n → Float64Val} (ha : ∀ c, NonNegOrInf (a c))
    {s : Float64Val} (hs : s ∈ Assume.torch.sum M fun c => M.mul_rn (a c) (a c)) :
    NonNegOrInf (M.sqrt_rn s) ∧ ((M.sqrt_rn s).IsFin → (∀ c, (a c).IsFin) ∧ 0 ≤ (M.sqrt_rn s).val ∧
      Real.sqrt (∑ c, (a c).val ^ 2) ≤ (1 + 7 * u) * (M.sqrt_rn s).val + 1 / 10 ^ 160) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have low := Assume.torch.sum_lower M hs fun c => nonNegOrInf_mul_rn M (ha c) (ha c)
  have nn := sqrt_nni M low.1
  refine ⟨nn, fun hf => ?_⟩
  have args := sqrt_rn_isFin_args M hf
  have val := sqrt_rn_val M hf
  have all := low.2 args.1
  have afin : ∀ c, (a c).IsFin := fun c => (mul_rn_isFin_args M (all.1 c)).1
  have v0 := nn.2 hf
  refine ⟨afin, v0, ?_⟩
  set r := (M.sqrt_rn s).val with hr
  set A := ∑ c, (a c).val ^ 2 with hA
  have A0 : 0 ≤ A := Finset.sum_nonneg fun c _ => sq_nonneg _
  have eta0 := eta_nonneg
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have q1 : 1 - u ≤ 1 := by linarith
  have term : ∀ c, (1 - u) * (a c).val ^ 2 - eta ≤ (M.mul_rn (a c) (a c)).val := by
    intro c
    have := (mul_low M (ha c) (ha c) (all.1 c)).2.2.2.2
    rwa [← sq] at this
  have tsum : (1 - u) * A - 9 * eta ≤ ∑ c, (M.mul_rn (a c) (a c)).val := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun c _ => term c
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hA] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (n : ℝ) * eta ≤ 9 * eta := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) eta0
    linarith
  have t0 : 0 ≤ ∑ c, (M.mul_rn (a c) (a c)).val :=
    Finset.sum_nonneg fun c _ => (nonNegOrInf_mul_rn M (ha c) (ha c)).2 (all.1 c)
  have s9 : (1 - u) ^ 9 * A - 9 * eta ≤ s.val := by
    have h1 : (1 - u) ^ 8 ≤ (1 - u) ^ (n - 1) := pow_le_pow_of_le_one q0 q1 (by omega)
    have h2 := mul_le_mul h1 (le_refl (∑ c, (M.mul_rn (a c) (a c)).val)) t0 (pow_nonneg q0 _)
    have h3 := mul_le_mul_of_nonneg_left tsum (pow_nonneg q0 8)
    have h4 : (1 - u) ^ 8 * (9 * eta) ≤ 1 * (9 * eta) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ q0 q1) (by linarith)
    have e : (1 - u) ^ 8 * ((1 - u) * A - 9 * eta) = (1 - u) ^ 9 * A - (1 - u) ^ 8 * (9 * eta) := by ring
    linarith [all.2]
  have s0 : 0 ≤ s.val := args.2
  have key : (1 - u) ^ 5 * Real.sqrt A ≤ Real.sqrt s.val + 1 / 10 ^ 161 := by
    have h1 : (1 - u) ^ 10 * A ≤ s.val + 9 * eta := by
      have h2 : (1 - u) ^ 10 * A ≤ (1 - u) ^ 9 * A :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q0 q1 (by norm_num)) A0
      linarith
    have h3 : (1 - u) ^ 5 * Real.sqrt A = Real.sqrt ((1 - u) ^ 10 * A) := by
      rw [Real.sqrt_mul (pow_nonneg q0 10), show (1 - u) ^ 10 = ((1 - u) ^ 5) ^ 2 by ring,
        Real.sqrt_sq (pow_nonneg q0 5)]
    have h4 : Real.sqrt (s.val + 9 * eta) ≤ Real.sqrt s.val + 1 / 10 ^ 161 := by
      rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (by norm_num))]
      have h5 := Real.sq_sqrt s0
      have h6 : 9 * eta ≤ (1 / 10 ^ 161) ^ 2 := by
        have h7 : (9 : ℝ) * (1 / 10 ^ 323) ≤ (1 / 10 ^ 161) ^ 2 := by
          have e : ((1 : ℝ) / 10 ^ 161) ^ 2 = 1 / 10 ^ 322 := by rw [div_pow, one_pow, ← pow_mul]
          rw [e]
          exact ten_mul (d := 1) rfl (by norm_num)
        have h8 : eta ≤ 1 / 10 ^ 323 := eta_323
        linarith
      have h9 : 0 ≤ Real.sqrt s.val * (1 / 10 ^ 161) := mul_nonneg (Real.sqrt_nonneg _) (by norm_num)
      have e : (Real.sqrt s.val + 1 / 10 ^ 161) ^ 2
          = Real.sqrt s.val ^ 2 + 2 * (Real.sqrt s.val * (1 / 10 ^ 161)) + (1 / 10 ^ 161) ^ 2 := by ring
      linarith
    rw [h3]
    exact (Real.sqrt_le_sqrt h1).trans h4
  have rs : (1 - u) * Real.sqrt s.val - eta ≤ r := by rw [val]; exact rn_low M (Real.sqrt_nonneg _)
  have six : (1 - u) ^ 6 * Real.sqrt A ≤ r + 1 / 10 ^ 160 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left key q0
    have h2 : (1 - u) * (1 / 10 ^ 161) ≤ 1 * (1 / 10 ^ 161) := mul_le_mul_of_nonneg_right q1 (by norm_num)
    have h3 : eta + 1 / 10 ^ 161 ≤ 1 / 10 ^ 160 / 2 := by
      have := eta_small
      have h4 : (1 : ℝ) / 10 ^ 320 + 1 / 10 ^ 161 ≤ 1 / 10 ^ 160 / 2 := by
        have k1 := ten_inv (show 162 ≤ 320 by norm_num)
        have k2 : (1 : ℝ) / 10 ^ 162 + 1 / 10 ^ 161 ≤ 1 / 10 ^ 160 / 2 := by norm_num
        linarith
      linarith
    have e : (1 - u) ^ 6 * Real.sqrt A = (1 - u) * ((1 - u) ^ 5 * Real.sqrt A) := by ring
    rw [e]
    have e2 : (1 - u) * (Real.sqrt s.val + 1 / 10 ^ 161)
        = (1 - u) * Real.sqrt s.val + (1 - u) * (1 / 10 ^ 161) := by ring
    linarith
  have one : 1 ≤ (1 + 7 * u) * (1 - u) ^ 6 := by
    have h1 : 1 - 6 * u ≤ (1 - u) ^ 6 := by
      have := one_add_mul_le_pow (a := -u) (by linarith) 6
      rw [← sub_eq_add_neg] at this
      push_cast at this
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 7 * u by linarith)
    have : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hu
    have e : (1 + 7 * u) * (1 - 6 * u) = 1 + u - 42 * (u * u) := by ring
    linarith
  have h1 := le_mul_of_one_le_left (Real.sqrt_nonneg A) one
  have h2 := mul_le_mul_of_nonneg_left six (show (0 : ℝ) ≤ 1 + 7 * u by linarith)
  have h3 : (1 + 7 * u) * (1 / 10 ^ 160 / 2) ≤ 2 * (1 / 10 ^ 160 / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have e : (1 + 7 * u) * (1 - u) ^ 6 * Real.sqrt A = (1 + 7 * u) * ((1 - u) ^ 6 * Real.sqrt A) := by ring
  have e2 : (1 + 7 * u) * (r + 1 / 10 ^ 160 / 2) = (1 + 7 * u) * r + (1 + 7 * u) * (1 / 10 ^ 160 / 2) := by ring
  linarith

lemma l2_const_mul {ι : Type} [Fintype ι] {k : ℝ} (hk : 0 ≤ k) (g : ι → ℂ) :
    l2 (fun i => (k : ℂ) * g i) = k * l2 g := by
  unfold l2
  have e : ∑ i, ‖(k : ℂ) * g i‖ ^ 2 = k ^ 2 * ∑ i, ‖g i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk, mul_pow]
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk]

lemma l2_ofReal {ι : Type} [Fintype ι] (f : ι → ℝ) : l2 (fun i => (f i : ℂ)) = Real.sqrt (∑ i, f i ^ 2) := by
  unfold l2
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma l2_small {n : ℕ} (hn : n ≤ 9) {e : ℝ} (he : 0 ≤ e) (f : Fin n → ℂ) (h : ∀ i, ‖f i‖ ≤ e) : l2 f ≤ 3 * e := by
  unfold l2
  rw [Real.sqrt_le_left (by linarith)]
  have h1 : ∑ i, ‖f i‖ ^ 2 ≤ ∑ _i : Fin n, e ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : (n : ℝ) * e ^ 2 ≤ 9 * e ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (sq_nonneg _)
  have e2 : (3 * e) ^ 2 = 9 * e ^ 2 := by ring
  linarith

lemma card_norm_spec (M : ArithModel) {n : ℕ} (hn : n ≤ 9) {X : Fin n → ComplexF} {md : Float64Val}
    (h : md ∈ card_norm M X) : NonNegOrInf md ∧ (md.IsFin → (∀ c, (X c).IsFin) ∧ 0 ≤ md.val ∧
      l2 (fun c => (X c).val) ≤ (1 + 14 * u) * md.val + 1 / 10 ^ 158) := by
  simp only [card_norm, Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at h
  obtain ⟨m, hm, s, hs, rfl⟩ := h
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have mnn : ∀ c, NonNegOrInf (m c) := fun c => (hm c).1
  have k := norm_sum M hn mnn hs
  refine ⟨k.1, fun hf => ?_⟩
  obtain ⟨mf, v0, bound⟩ := k.2 hf
  have xf : ∀ c, (X c).IsFin := fun c => ((hm c).2 (mf c)).1
  refine ⟨xf, v0, ?_⟩
  set r := (M.sqrt_rn s).val with hr
  set e := (2 : ℝ) ^ (-999 : ℤ) with he
  have e0 : 0 ≤ e := by rw [he]; positivity
  have esmall : e ≤ 1 / 10 ^ 300 := two_pow_999
  have eta0 := eta_nonneg
  have entry : ∀ c, ‖(X c).val‖ ≤ (1 + 6 * u) * ((m c).val + e) := by
    intro c
    have a := ((hm c).2 (mf c)).2
    set z := ‖(X c).val‖ with hz
    have z0 : 0 ≤ z := norm_nonneg _
    have rz0 := rn_nonneg M z0
    have rz := rn_low M z0
    have b := (abs_le.1 a).1
    have h1 : (1 - 4 * u) * ((1 - u) * z - eta) ≤ (1 - 4 * u) * M.rn z :=
      mul_le_mul_of_nonneg_left rz (by linarith)
    have h2 : (1 - 5 * u) * z ≤ (1 - 4 * u) * ((1 - u) * z) := by
      have : (1 - 4 * u) * (1 - u) = 1 - 5 * u + 4 * (u * u) := by ring
      have h3 := mul_le_mul_of_nonneg_right (show 1 - 5 * u ≤ (1 - 4 * u) * (1 - u) by
        linarith [mul_nonneg hu hu]) z0
      rw [mul_assoc] at h3
      exact h3
    have h4 : (1 - 4 * u) * eta ≤ 1 * eta := mul_le_mul_of_nonneg_right (by linarith) eta0
    have h5 : (2 : ℝ) ^ (-1000 : ℤ) + eta ≤ e := by
      have h6 : e = 2 ^ (-1000 : ℤ) + 2 ^ (-1000 : ℤ) := by
        rw [he, show (-999 : ℤ) = -1000 + 1 by norm_num, zpow_add₀ (two_ne_zero), zpow_one]; ring
      have h7 : eta ≤ 2 ^ (-1000 : ℤ) := by
        have := eta_small
        have h8 : (1 : ℝ) / 10 ^ 320 ≤ 1 / 10 ^ 302 := ten_inv (by norm_num)
        linarith [two_pow_1000]
      linarith
    have low : (1 - 5 * u) * z ≤ (m c).val + e := by
      have e1 : (1 - 4 * u) * ((1 - u) * z - eta) = (1 - 4 * u) * ((1 - u) * z) - (1 - 4 * u) * eta := by ring
      have e2 : (1 - 4 * u) * M.rn z = M.rn z - 4 * u * M.rn z := by ring
      linarith
    have one : 1 ≤ (1 + 6 * u) * (1 - 5 * u) := by
      have : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hu
      rw [show (1 + 6 * u) * (1 - 5 * u) = 1 + u - 30 * (u * u) by ring]; linarith
    refine (le_mul_of_one_le_left z0 one).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left low (by linarith)
  have m0 : ∀ c, 0 ≤ (m c).val := fun c => (mnn c).2 (mf c)
  have h1 : l2 (fun c => (X c).val) ≤ l2 (fun c => ((1 + 6 * u : ℝ) : ℂ) * ((((m c).val : ℝ) : ℂ) + (e : ℂ))) := by
    refine l2_mono fun c => ?_
    rw [← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith) (add_nonneg (m0 c) e0))]
    exact entry c
  rw [l2_const_mul (by linarith)] at h1
  have h2 := l2_add_le (fun c => (((m c).val : ℝ) : ℂ)) (fun _ : Fin n => (e : ℂ))
  have h3 := l2_small hn e0 (fun _ : Fin n => (e : ℂ)) (fun _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg e0])
  rw [l2_ofReal (fun c => (m c).val)] at h2
  have h4 : l2 (fun c => (((m c).val : ℝ) : ℂ) + (e : ℂ)) ≤ (1 + 7 * u) * r + 1 / 10 ^ 160 + 3 * (1 / 10 ^ 300) := by
    linarith
  have h5 := h1.trans (mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 + 6 * u by linarith))
  refine h5.trans ?_
  have c1 : (1 + 6 * u) * (1 + 7 * u) ≤ 1 + 14 * u := by
    have : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hu
    rw [show (1 + 6 * u) * (1 + 7 * u) = 1 + 13 * u + 42 * (u * u) by ring]; linarith
  have c2 := mul_le_mul_of_nonneg_right c1 v0
  have c3 : (1 + 6 * u) * (1 / 10 ^ 160 + 3 * (1 / 10 ^ 300)) ≤ 1 / 10 ^ 158 := by
    have h6 : (1 + 6 * u) * (1 / 10 ^ 160 + 3 * (1 / 10 ^ 300)) ≤ 2 * (1 / 10 ^ 160 + 3 * (1 / 10 ^ 300)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h7 : (2 : ℝ) * (1 / 10 ^ 160 + 3 * (1 / 10 ^ 300)) ≤ 1 / 10 ^ 158 := by
      have k1 := ten_inv (show 162 ≤ 300 by norm_num)
      have k2 : (2 : ℝ) * (1 / 10 ^ 160 + 3 * (1 / 10 ^ 162)) ≤ 1 / 10 ^ 158 := by norm_num
      linarith
    linarith
  have e3 : (1 + 6 * u) * ((1 + 7 * u) * r + 1 / 10 ^ 160 + 3 * (1 / 10 ^ 300))
      = (1 + 6 * u) * (1 + 7 * u) * r + (1 + 6 * u) * (1 / 10 ^ 160 + 3 * (1 / 10 ^ 300)) := by ring
  linarith

lemma clampLow_spec {a x : Float64Val} (af : a.IsFin) (a0 : 0 ≤ a.val) (hx : NonNegOrInf x) :
    NonNegOrInf (clampLow a x) ∧ ((clampLow a x).IsFin →
      x.IsFin ∧ x.val ≤ (clampLow a x).val ∧ a.val ≤ (clampLow a x).val) := by
  unfold clampLow
  split_ifs with h
  · refine ⟨nonNegOrInf_of_fin af a0, fun _ => ?_⟩
    have xf : x.IsFin := by
      cases x with
      | finite v hv => trivial
      | posInf => cases a <;> simp_all [Float64Val.lt, Float64Val.IsFin]
      | negInf => exact absurd rfl hx.1
      | nan => cases a <;> simp_all [Float64Val.lt]
    refine ⟨xf, ?_, le_rfl⟩
    cases x <;> cases a <;> simp_all [Float64Val.lt, Float64Val.IsFin, Float64Val.val]
    exact h.le
  · refine ⟨hx, fun xf => ⟨xf, le_rfl, ?_⟩⟩
    cases x <;> cases a <;> simp_all [Float64Val.lt, Float64Val.IsFin, Float64Val.val]

/-- The floor `1e-140` as it is held. -/
lemma floor_spec (M : ArithModel) : (lit M (1 / 10 ^ 140)).IsFin ∧
    (1 - u) * (1 / 10 ^ 140) ≤ (lit M (1 / 10 ^ 140)).val := by
  have c := lit_dec M (x := 1 / 10 ^ 140) (ten_pow_ge (by norm_num)) (by norm_num)
  exact ⟨c.1, c.2.1⟩

lemma two_nni : NonNegOrInf float64Two := nonNegOrInf_of_fin trivial (by rw [val_float64Two]; norm_num)

lemma raised_nni (M : ArithModel) {size err : Float64Val} (hs : NonNegOrInf size) (he : NonNegOrInf err) :
    NonNegOrInf (raised M size err) :=
  nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M hs (one_plus_nni M (by norm_num)))
    (nonNegOrInf_mul_rn M two_nni he)

lemma raised_spec (M : ArithModel) {size err : Float64Val} (hs : NonNegOrInf size) (he : NonNegOrInf err)
    (h : (raised M size err).IsFin) :
    size.IsFin ∧ err.IsFin ∧ 0 ≤ size.val ∧ 0 ≤ err.val ∧
      size.val * (1 + 9000 * u) + 2 * ((1 + 7 * u) * err.val)
        ≤ (1 + 10 * u) * (raised M size err).val + 1 / 10 ^ 319 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have f := one_plus_twelve M
  have n1 : NonNegOrInf (M.mul_rn size (one_plus M (1 / 10 ^ 12))) :=
    nonNegOrInf_mul_rn M hs (one_plus_nni M (by norm_num))
  have n2 : NonNegOrInf (M.mul_rn float64Two err) := nonNegOrInf_mul_rn M two_nni he
  have a := add_low M n1 n2 h
  have m1 := mul_low M hs (one_plus_nni M (by norm_num)) a.1
  have m2 := mul_low M two_nni he a.2.1
  have s0 := m1.2.2.1
  have e0 := m2.2.2.2.1
  refine ⟨m1.1, m2.2.1, s0, e0, ?_⟩
  set F := (one_plus M (1 / 10 ^ 12)).val with hF
  set R := (raised M size err).val with hR
  have eta0 := eta_nonneg
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have p1 : (1 - u) * (size.val * (1 + 9000 * u)) - eta ≤ (M.mul_rn size (one_plus M (1 / 10 ^ 12))).val := by
    refine le_trans ?_ m1.2.2.2.2
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f.2.1 s0) q0
    linarith
  have p2 : (1 - u) * (2 * err.val) - eta ≤ (M.mul_rn float64Two err).val := by
    have := m2.2.2.2.2
    rwa [val_float64Two] at this
  have sum : (1 - u) * ((1 - u) * (size.val * (1 + 9000 * u)) - eta + ((1 - u) * (2 * err.val) - eta)) ≤ R := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add p1 p2) q0) ?_
    exact a.2.2.2.2
  have h10 := mul_le_mul_of_nonneg_left sum (show (0 : ℝ) ≤ 1 + 10 * u by linarith)
  set X := size.val * (1 + 9000 * u) with hX
  have X0 : 0 ≤ X := mul_nonneg s0 (by linarith)
  have uu : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
  have uuu : u * (u * u) ≤ u * u := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (mul_nonneg hu hu)
    rwa [one_mul] at this
  have uu0 := mul_nonneg hu hu
  have uuu0 := mul_nonneg hu uu0
  have c1 : 1 ≤ (1 + 10 * u) * ((1 - u) * (1 - u)) := by
    have e : (1 + 10 * u) * ((1 - u) * (1 - u)) = 1 + 8 * u - 19 * (u * u) + 10 * (u * (u * u)) := by ring
    linarith
  have c2 : 1 + 7 * u ≤ (1 + 10 * u) * ((1 - u) * (1 - u)) := by
    have e : (1 + 10 * u) * ((1 - u) * (1 - u)) = 1 + 8 * u - 19 * (u * u) + 10 * (u * (u * u)) := by ring
    linarith
  have k1 := le_mul_of_one_le_left X0 c1
  have k2 := mul_le_mul_of_nonneg_right c2 (show 0 ≤ 2 * err.val by linarith)
  have k3 : (1 + 10 * u) * ((1 - u) * (2 * eta)) ≤ 2 * (1 * (2 * eta)) := by
    have h1 : (1 - u) * (2 * eta) ≤ 1 * (2 * eta) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    exact mul_le_mul (by linarith) h1 (mul_nonneg q0 (by linarith)) (by norm_num)
  have k4 : 4 * eta ≤ 1 / 10 ^ 319 := by
    have := eta_small
    have h1 : (4 : ℝ) * (1 / 10 ^ 320) ≤ 1 / 10 ^ 319 := ten_mul (d := 1) rfl (by norm_num)
    linarith
  have e : (1 + 10 * u) * ((1 - u) * ((1 - u) * X - eta + ((1 - u) * (2 * err.val) - eta)))
      = (1 + 10 * u) * ((1 - u) * (1 - u)) * X + (1 + 10 * u) * ((1 - u) * (1 - u)) * (2 * err.val)
        - (1 + 10 * u) * ((1 - u) * (2 * eta)) := by ring
  linarith

/-- Line 697: `err = bound (1 + 1e-12)`. -/
lemma err_first (M : ArithModel) {bd : Float64Val} (hb : NonNegOrInf bd)
    (h : (M.mul_rn bd (one_plus M (1 / 10 ^ 12))).IsFin) :
    bd.IsFin ∧ 0 ≤ bd.val ∧ bd.val * (1 + 8000 * u) ≤ (M.mul_rn bd (one_plus M (1 / 10 ^ 12))).val + eta := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have f := one_plus_twelve M
  have m := mul_low M hb (one_plus_nni M (by norm_num)) h
  have b0 := m.2.2.1
  refine ⟨m.1, b0, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f.2.1 b0) one_sub_u_pos.le
  have h2 : 1 + 8000 * u ≤ (1 - u) * (1 + 9000 * u) := by
    have : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
    rw [show (1 - u) * (1 + 9000 * u) = 1 + 8999 * u - 9000 * (u * u) by ring]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 b0
  have e : bd.val * ((1 - u) * (1 + 9000 * u)) = (1 - u) * (bd.val * (1 + 9000 * u)) := by ring
  linarith [m.2.2.2.2]

theorem enclose.node_drop_proof : enclose.node_drop := by
  intro M n X allow A hn hallow near out hm
  simp only [enclose_node_drop, card_norm_real, Prog.mem_bind, Prog.mem_pure] at hm
  obtain ⟨md, hmd, bd, ⟨s, hs, rfl⟩, rfl⟩ := hm
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have cn := card_norm_spec M hn hmd
  have bn := norm_sum M hn hallow hs
  have fl := floor_spec M
  have fl0 : 0 ≤ (lit M (1 / 10 ^ 140)).val := le_trans (mul_nonneg one_sub_u_pos.le (by norm_num)) fl.2
  have cl := clampLow_spec fl.1 fl0 cn.1
  set size := clampLow (lit M (1 / 10 ^ 140)) md with hsize
  set err := M.mul_rn (M.sqrt_rn s) (one_plus M (1 / 10 ^ 12)) with herr
  have enn : NonNegOrInf err := nonNegOrInf_mul_rn M bn.1 (one_plus_nni M (by norm_num))
  refine ⟨raised_nni M cl.1 enn, rfl, fun hf => ?_⟩
  change l2 A ≤ (1 + 10 * u) * (raised M size err).val
  change (raised M size err).IsFin at hf
  obtain ⟨sf, ef, s0, e0, r⟩ := raised_spec M cl.1 enn hf
  obtain ⟨mdf, mds, mdfl⟩ := cl.2 sf
  obtain ⟨xf, md0, xl⟩ := cn.2 mdf
  obtain ⟨bdf, bd0, be⟩ := err_first M bn.1 ef
  obtain ⟨af, -, bl⟩ := bn.2 bdf
  have nr := near af xf
  set x := fun c => (X c).val with hx
  have tri : l2 A ≤ l2 x + l2 (fun c => x c - A c) := by
    have h1 := l2_add_le x (fun c => A c - x c)
    have h2 : (fun c => x c + (A c - x c)) = A := by funext c; ring
    rw [h2] at h1
    have h3 : l2 (fun c => A c - x c) = l2 (fun c => x c - A c) := by
      unfold l2; congr 1; exact Finset.sum_congr rfl fun c _ => by rw [norm_sub_rev]
    linarith
  set B := Real.sqrt (∑ c, (allow c).val ^ 2) with hB
  have B0 : 0 ≤ B := Real.sqrt_nonneg _
  have L0 : 0 ≤ l2 x := l2_nonneg _
  have h1 : l2 A ≤ (1 + u) * l2 x + 2 * B + 1 / 10 ^ 320 := by
    have e : (1 + u) * l2 x = l2 x + u * l2 x := by ring
    linarith
  have h2 : (1 + u) * l2 x ≤ (1 + 16 * u) * md.val + 2 * (1 / 10 ^ 158) := by
    have h3 := mul_le_mul_of_nonneg_left xl (show (0 : ℝ) ≤ 1 + u by linarith)
    have c1 : (1 + u) * (1 + 14 * u) ≤ 1 + 16 * u := by
      have : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hu
      rw [show (1 + u) * (1 + 14 * u) = 1 + 15 * u + 14 * (u * u) by ring]; linarith
    have c2 := mul_le_mul_of_nonneg_right c1 md0
    have c3 : (1 + u) * (1 / 10 ^ 158) ≤ 2 * (1 / 10 ^ 158) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have e : (1 + u) * ((1 + 14 * u) * md.val + 1 / 10 ^ 158)
        = (1 + u) * (1 + 14 * u) * md.val + (1 + u) * (1 / 10 ^ 158) := by ring
    linarith
  have h4 : 2 * B ≤ 2 * ((1 + 7 * u) * (M.sqrt_rn s).val) + 2 * (1 / 10 ^ 160) := by linarith
  have h5 : (1 + 7 * u) * ((M.sqrt_rn s).val * (1 + 8000 * u)) ≤ (1 + 7 * u) * (err.val + eta) :=
    mul_le_mul_of_nonneg_left be (by linarith)
  have h6 : (1 + 7 * u) * (M.sqrt_rn s).val ≤ (1 + 7 * u) * ((M.sqrt_rn s).val * (1 + 8000 * u)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right bd0 (by linarith)) (by linarith)
  have h7 : (1 + 7 * u) * eta ≤ 2 * (1 / 10 ^ 320) :=
    mul_le_mul (by linarith) eta_small eta_nonneg (by norm_num)
  have h8 : md.val * (1 + 9000 * u) ≤ size.val * (1 + 9000 * u) := mul_le_mul_of_nonneg_right mds (by linarith)
  -- the floor pays all the small terms
  have big : (1 : ℝ) / 10 ^ 154 ≤ 8000 * u * size.val := by
    have k1 : (1 : ℝ) / 10 ^ 154 ≤ 8000 * u * ((1 - u) * (1 / 10 ^ 140)) := by unfold u; norm_num
    exact k1.trans (mul_le_mul_of_nonneg_left (fl.2.trans mdfl) (by linarith))
  have small : (1 : ℝ) / 10 ^ 320 + 2 * (1 / 10 ^ 158) + 2 * (1 / 10 ^ 160) + 2 * (2 * (1 / 10 ^ 320))
      + 1 / 10 ^ 319 ≤ 1 / 10 ^ 154 := by
    have k1 := ten_inv (show 162 ≤ 320 by norm_num)
    have k2 := ten_inv (show 162 ≤ 319 by norm_num)
    have k : (1 : ℝ) / 10 ^ 162 + 2 * (1 / 10 ^ 158) + 2 * (1 / 10 ^ 160) + 2 * (2 * (1 / 10 ^ 162))
        + 1 / 10 ^ 162 ≤ 1 / 10 ^ 154 := by norm_num
    linarith
  have h9 : (1 + 16 * u) * md.val + 8000 * u * size.val ≤ size.val * (1 + 9000 * u) := by
    have k1 : (1 + 16 * u) * md.val ≤ (1 + 16 * u) * size.val := mul_le_mul_of_nonneg_left mds (by linarith)
    have k2 : 0 ≤ u * size.val := mul_nonneg hu s0
    have e1 : size.val * (1 + 9000 * u) = size.val + 9000 * (u * size.val) := by ring
    have e2 : (1 + 16 * u) * size.val = size.val + 16 * (u * size.val) := by ring
    have e3 : 8000 * u * size.val = 8000 * (u * size.val) := by ring
    linarith
  have e4 : (1 + 7 * u) * (err.val + eta) = (1 + 7 * u) * err.val + (1 + 7 * u) * eta := by ring
  linarith

end models.cell_models
