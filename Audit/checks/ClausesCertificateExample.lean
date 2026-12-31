import Audit.checks.ClausesCertificate

/-!
# Helper for `clauses.lean`: the assumptions of `certificate.contract` can hold together

An instance with one component and one block, on which the truth value of the model of `certificate` can be true.
-/

open NSOrbit NSOrbit.KitFloat Common final
open scoped Classical

namespace checks.clauses

/-! ### The assumptions can hold: an instance on which the truth value is true -/

/-- One component and one block; nearly all stored numbers are 0. -/
noncomputable def toy : last_inequalities.Input 1 1 where
  c := 1 / 4
  w0 := 39 / 50
  t := 1
  tau := 1 / 4
  c_mu := 1 / 2
  mu := 1
  sup_epsilon := 0
  sup_grad_epsilon := 0
  varkappa := 0
  beta_c := 348490964 / 10000000
  m := 1
  tl := fun _ => 1 / 4
  tau_rows_pi := fun _ => 1
  radius := fun _ => 1
  d_a := fun _ => 0
  s := fun _ => 1
  U := fun _ _ => 1
  couplings := fun _ _ => 0
  omega1_low := fun _ => 0
  omega1_high := fun _ => 100
  sobolev := none
  x_star := 0
  x_star_box := 0
  d_sup := 0
  eps_chi := 0
  gradW_lower := 1
  d_grad := 0
  d_0 := 0
  g3 := 0
  far_gradL3 := 0
  far_sup := 0
  gradWs_L3 := 0
  sup_S := 0
  tau_pi := 0
  x_pi := 0
  beta := 0
  gradU_L3 := fun _ => 0
  U_sup := fun _ => 0
  zeta_L2_sup := fun _ => 0
  zeta_L3_sup := fun _ => 0
  delta_adj := fun _ => 0
  c_norm := fun _ => 0
  e_row := fun _ => 0
  res := fun _ => 0
  m0 := fun _ => 0
  m1 := fun _ _ => 1
  m2 := fun _ _ _ => 0
  G := fun _ _ => 1
  E_T := 0
  round_Xi2 := 0
  round_Xh := 0

/-- The numbers of `toy` with any constant of Sobolev in `[0, 2]`. -/
structure ToyFacts (Y : last_inequalities.Input 1 1) : Prop where
  omega : last_inequalities.omega_c Y = 174245482 / 10000000
  domega : last_inequalities.d_omega Y = 0
  P_half : 0 < last_inequalities.P_half Y ∧ last_inequalities.P_half Y ≤ 181 / 1000
  P : last_inequalities.P Y = 2 * last_inequalities.P_half Y
  a : last_inequalities.a Y = 2 + FLOOR
  sc : √Y.c = 1 / 2
  K0u : last_inequalities.K_0_undivided Y = 4 + 2 * FLOOR
  Kpiu : 1 ≤ last_inequalities.K_pi_undivided Y ∧ last_inequalities.K_pi_undivided Y ≤ 2
  eps : last_inequalities.epsilon Y = FLOOR
  eps' : last_inequalities.epsilon_prime Y = FLOOR
  eta : last_inequalities.eta Y ≤ 1 / 2
  K0 : last_inequalities.K_0 Y ≤ 10
  KN : 5 ≤ last_inequalities.K_N Y ∧ last_inequalities.K_N Y ≤ 14
  N : last_inequalities.N_prime Y = 0
  rho : last_inequalities.rho Y = FLOOR
  rL : 0 ≤ last_inequalities.r_L Y ∧ last_inequalities.r_L Y ≤ 2 * FLOOR
  beta : last_inequalities.beta Y = FLOOR
  M : 0 ≤ last_inequalities.M_minus Y ∧ last_inequalities.M_minus Y ≤ 5 * FLOOR
  m : 0 ≤ last_inequalities.m_bound Y ∧ last_inequalities.m_bound Y ≤ 3
  bracket : 0 ≤ last_inequalities.bracket Y ∧ last_inequalities.bracket Y ≤ 4
  L1 : 0 ≤ last_inequalities.L1_w Y ∧ last_inequalities.L1_w Y ≤ 1 / 3
  sw : 88 / 100 ≤ √Y.w0
  ell : ∀ n, last_inequalities.ell Y n ≤ 1
  offset : ∀ n, last_inequalities.offset Y n = FLOOR
  entry : ∀ i j, last_inequalities.entry Y i j = 0

lemma toy_facts (v : Option ℝ) (s0 : 0 ≤ last_inequalities.S_3 { toy with sobolev := v })
    (s2 : last_inequalities.S_3 { toy with sobolev := v } ≤ 2) : ToyFacts { toy with sobolev := v } := by
  set Y : last_inequalities.Input 1 1 := { toy with sobolev := v } with hY
  set σ := last_inequalities.S_3 Y with hσ
  have F0 : (0 : ℝ) < FLOOR := by unfold FLOOR; norm_num
  have F1 : FLOOR ≤ 1 / 10 ^ 19 := by unfold FLOOR; norm_num
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_lt_d4
  have omega : last_inequalities.omega_c Y = 174245482 / 10000000 := by
    norm_num [last_inequalities.omega_c, hY, toy]
  have domega : last_inequalities.d_omega Y = 0 := by simp [last_inequalities.d_omega, hY, toy]
  have eh : last_inequalities.P_half Y = Real.pi / (174245482 / 10000000) := by
    unfold last_inequalities.P_half last_inequalities.P; rw [omega, domega, sub_zero]; ring
  have Ph : 0 < last_inequalities.P_half Y ∧ last_inequalities.P_half Y ≤ 181 / 1000 := by
    rw [eh]
    refine ⟨div_pos (by linarith) (by norm_num), ?_⟩
    rw [div_le_iff₀ (by norm_num)]; linarith
  have PP : last_inequalities.P Y = 2 * last_inequalities.P_half Y := by
    unfold last_inequalities.P_half; ring
  have s4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ea : last_inequalities.a Y = 2 + FLOOR := by
    have e : last_inequalities.a Y = √4 + FLOOR := by norm_num [last_inequalities.a, hY, toy]
    rw [e, s4]
  have sc : √Y.c = 1 / 2 := by
    change √((1 : ℝ) / 4) = 1 / 2
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have K0u : last_inequalities.K_0_undivided Y = 4 + 2 * FLOOR := by
    unfold last_inequalities.K_0_undivided; rw [ea, sc]; ring
  have kpe : last_inequalities.K_pi_undivided Y = √(1 + (1 / 2) ^ 18) := by
    unfold last_inequalities.K_pi_undivided
    congr 1
    change (1 / 4 : ℝ) * (1 + (1 / 2) ^ 18) / (1 / 4) = _
    ring
  have Kpiu : 1 ≤ last_inequalities.K_pi_undivided Y ∧ last_inequalities.K_pi_undivided Y ≤ 2 := by
    rw [kpe]
    refine ⟨Real.one_le_sqrt.2 (by norm_num), ?_⟩
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have eg3 : last_inequalities.g3 Y = 0 := by
    have h : last_inequalities.over_box Y Y.gradU_L3 Y.far_gradL3 = 0 := by
      simp [last_inequalities.over_box, hY, toy]
    unfold last_inequalities.g3
    rw [h]
    refine min_eq_right ?_
    change (0 : ℝ) ≤ 0 + FLOOR
    linarith
  have eb0 : last_inequalities.b0 Y = 0 := by simp [last_inequalities.b0, last_inequalities.over_box, hY, toy]
  have ebox : last_inequalities.e_box Y = 0 := by unfold last_inequalities.e_box; rw [eg3, eb0]; simp
  have eps : last_inequalities.epsilon Y = FLOOR := by
    unfold last_inequalities.epsilon; rw [ebox]; simp [hY, toy]
  have eps' : last_inequalities.epsilon_prime Y = FLOOR := by
    unfold last_inequalities.epsilon_prime; rw [ebox]; simp [hY, toy]
  have eta : last_inequalities.eta Y ≤ 1 / 2 := by
    unfold last_inequalities.eta
    rw [eps]
    have h := mul_le_mul_of_nonneg_right
      (show last_inequalities.K_0_undivided Y + last_inequalities.K_pi_undivided Y ≤ 7 by
        rw [K0u]; linarith [Kpiu.2]) F0.le
    linarith
  have gg : 1 ≤ last_inequalities.g Y ∧ last_inequalities.g Y ≤ 2 := by
    have e0 : 0 ≤ last_inequalities.eta Y := by
      unfold last_inequalities.eta
      rw [eps]
      exact mul_nonneg (by rw [K0u]; linarith [Kpiu.1]) F0.le
    unfold last_inequalities.g
    constructor
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [div_le_iff₀ (by linarith)]; linarith
  have K0b : 4 ≤ last_inequalities.K_0 Y ∧ last_inequalities.K_0 Y ≤ 10 := by
    unfold last_inequalities.K_0
    rw [K0u]
    have h1 := mul_le_mul (show (4 : ℝ) ≤ 4 + 2 * FLOOR by linarith) gg.1 zero_le_one (by linarith)
    have h2 := mul_le_mul (show 4 + 2 * FLOOR ≤ 5 by linarith) gg.2 (by linarith [gg.1]) (by norm_num)
    constructor <;> linarith
  have KN : 5 ≤ last_inequalities.K_N Y ∧ last_inequalities.K_N Y ≤ 14 := by
    have h1 := mul_le_mul Kpiu.1 gg.1 zero_le_one (by linarith [Kpiu.1])
    have h2 := mul_le_mul Kpiu.2 gg.2 (by linarith [gg.1]) (by norm_num)
    unfold last_inequalities.K_N last_inequalities.K_pi
    constructor <;> linarith [K0b.1, K0b.2]
  have N : last_inequalities.N_prime Y = 0 := by
    have x0 : Y.x_star = 0 := rfl
    have xb : Y.x_star_box = 0 := rfl
    unfold last_inequalities.N_prime
    rw [x0, xb, mul_zero, add_zero]
    refine min_eq_left (div_nonneg (mul_nonneg (mul_nonneg (by linarith [gg.1]) (Real.sqrt_nonneg _)) ?_)
      (Real.sqrt_nonneg _))
    change (0 : ℝ) ≤ 0 + FLOOR
    linarith
  have rho : last_inequalities.rho Y = FLOOR := by
    unfold last_inequalities.rho; rw [N]; simp [hY, toy]
  have erL : last_inequalities.r_L Y = σ * FLOOR := by
    unfold last_inequalities.r_L
    rw [← hσ]
    change σ * (0 + FLOOR) = σ * FLOOR
    rw [zero_add]
  have rL : 0 ≤ last_inequalities.r_L Y ∧ last_inequalities.r_L Y ≤ 2 * FLOOR := by
    rw [erL]; exact ⟨mul_nonneg s0 F0.le, mul_le_mul_of_nonneg_right s2 F0.le⟩
  have eb : last_inequalities.beta Y = FLOOR := by simp [last_inequalities.beta, hY, toy]
  have sw : 88 / 100 ≤ √Y.w0 := by
    refine (Real.le_sqrt (by norm_num) (by change (0 : ℝ) ≤ 39 / 50; norm_num)).2 ?_
    change (88 / 100 : ℝ) ^ 2 ≤ 39 / 50
    norm_num
  have sw0 : 0 < √Y.w0 := lt_of_lt_of_le (by norm_num) sw
  have M : 0 ≤ last_inequalities.M_minus Y ∧ last_inequalities.M_minus Y ≤ 5 * FLOOR := by
    have e : last_inequalities.M_minus Y = last_inequalities.r_L Y / (2 * √Y.w0) + FLOOR + FLOOR := by
      unfold last_inequalities.M_minus
      rw [eps']
      change (0 : ℝ) / (39 / 50) + _ + _ + _ = _
      rw [zero_div, zero_add]
    have q0 : 0 ≤ last_inequalities.r_L Y / (2 * √Y.w0) := div_nonneg rL.1 (by linarith)
    have q1 : last_inequalities.r_L Y / (2 * √Y.w0) ≤ 2 * FLOOR :=
      le_trans (div_le_self rL.1 (by linarith)) rL.2
    rw [e]; constructor <;> linarith
  have iw : 1 / Y.w0 = 50 / 39 := by
    change (1 : ℝ) / (39 / 50) = 50 / 39
    norm_num
  have PM : 0 ≤ last_inequalities.P_half Y * last_inequalities.M_minus Y ∧
      last_inequalities.P_half Y * last_inequalities.M_minus Y ≤ 5 * FLOOR := by
    refine ⟨mul_nonneg Ph.1.le M.1, ?_⟩
    have := mul_le_mul (show last_inequalities.P_half Y ≤ 1 by linarith [Ph.2]) M.2 M.1 zero_le_one
    linarith
  have m : 0 ≤ last_inequalities.m_bound Y ∧ last_inequalities.m_bound Y ≤ 3 := by
    unfold last_inequalities.m_bound
    rw [iw]
    constructor <;> linarith [PM.1, PM.2]
  have br : 0 ≤ last_inequalities.bracket Y ∧ last_inequalities.bracket Y ≤ 4 := by
    have h1 : 0 ≤ last_inequalities.P_half Y * FLOOR := mul_nonneg Ph.1.le F0.le
    have h2 : last_inequalities.P_half Y * FLOOR ≤ FLOOR :=
      mul_le_of_le_one_left F0.le (by linarith [Ph.2])
    have h3 : 0 ≤ 2 * last_inequalities.P_half Y / last_inequalities.K_N Y :=
      div_nonneg (by linarith [Ph.1]) (by linarith [KN.1])
    have h4 : 2 * last_inequalities.P_half Y / last_inequalities.K_N Y ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith [KN.1])]; linarith [Ph.2, KN.1]
    unfold last_inequalities.bracket
    rw [eb]
    constructor <;> linarith [m.1, m.2]
  have L1 : 0 ≤ last_inequalities.L1_w Y ∧ last_inequalities.L1_w Y ≤ 1 / 3 := by
    have e : last_inequalities.L1_w Y = (√(2 * Real.pi))⁻¹ * (√(2 * √Y.w0))⁻¹ := rfl
    have h1 : 5 / 2 ≤ √(2 * Real.pi) := by
      refine (Real.le_sqrt (by norm_num) (by linarith)).2 ?_
      linarith [show (5 / 2 : ℝ) ^ 2 ≤ 6 * 2 by norm_num, Real.pi_gt_d4]
    have h2 : 132 / 100 ≤ √(2 * √Y.w0) := by
      refine (Real.le_sqrt (by norm_num) (by linarith)).2 ?_
      linarith [show (132 / 100 : ℝ) ^ 2 ≤ 2 * (88 / 100) by norm_num]
    have i1 : (√(2 * Real.pi))⁻¹ ≤ (5 / 2)⁻¹ := inv_anti₀ (by norm_num) h1
    have i2 : (√(2 * √Y.w0))⁻¹ ≤ (132 / 100)⁻¹ := inv_anti₀ (by norm_num) h2
    have p1 : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have p2 : 0 ≤ (√(2 * √Y.w0))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    rw [e]
    exact ⟨mul_nonneg p1 p2, le_trans (mul_le_mul i1 i2 p2 (by norm_num)) (by norm_num)⟩
  have ell : ∀ n, last_inequalities.ell Y n ≤ 1 := by
    intro n
    refine (min_le_right _ _).trans ?_
    rw [← hσ]
    change σ * (0 + FLOOR) / (39 / 50) ≤ 1
    rw [zero_add, div_le_one (by norm_num)]
    have := mul_le_mul_of_nonneg_right s2 F0.le
    linarith
  have off : ∀ n, last_inequalities.offset Y n = FLOOR := by
    intro n
    rw [Subsingleton.elim n 0]
    simp [last_inequalities.offset, last_inequalities.linear_part, last_inequalities.quadratic_part, hY, toy]
  have ent : ∀ i j, last_inequalities.entry Y i j = 0 := by
    intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [last_inequalities.entry, hY, toy]
  exact ⟨omega, domega, Ph, PP, ea, sc, K0u, Kpiu, eps, eps', eta, K0b.2, KN, N, rho, rL, eb, M, m, br, L1, sw, ell,
    off, ent⟩

/-- The balls of `toy`: all of radius 0. -/
noncomputable def toyBalls : last_inequalities.Balls 1 :=
  ⟨⟨FLOOR, 0, le_rfl⟩, 1 / 100, 0, fun _ => ⟨0, 0, le_rfl⟩, fun _ => FLOOR⟩

lemma toy_requires {Y : last_inequalities.Input 1 1} (v : Option ℝ) (h : Y = { toy with sobolev := v })
    (f : ToyFacts Y) : last_inequalities.Requires Y := by
  have F0 : (0 : ℝ) < FLOOR := by unfold FLOOR; norm_num
  have tp : last_inequalities.tau_projected Y = 0 := by simp [last_inequalities.tau_projected, h, toy]
  have PP : 0 < last_inequalities.P Y := by rw [f.P]; linarith [f.P_half.1]
  have a0 : 0 ≤ last_inequalities.a Y := by rw [f.a]; linarith
  have fr : last_inequalities.d_omega Y < last_inequalities.omega_c Y := by rw [f.domega, f.omega]; norm_num
  have iv : ∀ i, Y.omega1_low i ≤ last_inequalities.omega_c Y - last_inequalities.d_omega Y ∧
      last_inequalities.omega_c Y + last_inequalities.d_omega Y ≤ Y.omega1_high i := by
    intro i
    rw [f.domega, f.omega]
    subst h
    constructor
    · change (0 : ℝ) ≤ _; norm_num
    · change _ ≤ (100 : ℝ); norm_num
  subst h
  exact
    { c_mu_pos := by norm_num [toy]
      c_mu_lt := by norm_num [toy]
      mu_pos := by norm_num [toy]
      c_pos := by norm_num [toy]
      w0_pos := by norm_num [toy]
      weights_nonneg := by norm_num [toy]
      frequency := fr
      intervals := iv
      c_lt := by norm_num [toy]
      tau_pos := by norm_num [toy]
      t_pos := by norm_num [toy]
      P_pos := PP
      a_nonneg := a0
      scalars := by norm_num [toy]
      lists := fun _ => by norm_num [toy]
      second := by norm_num [toy]
      g3_nonneg := by norm_num [toy]
      box := by norm_num [toy]
      projected := by rw [tp]; norm_num [toy]
      model := by norm_num [toy]
      scales := fun _ => by norm_num [toy]
      pins := fun _ => by norm_num [toy] }

lemma toy_call {Y : last_inequalities.Input 1 1} (v : Option ℝ) (h : Y = { toy with sobolev := v })
    (f : ToyFacts Y) : toyBalls ∈ last_inequalities Y := by
  have F0 : (0 : ℝ) < FLOOR := by unfold FLOOR; norm_num
  have req := toy_requires v h f
  have pin0 : (⟨0, 0, le_rfl⟩ : Arb) ∈
      pin_charge (Y.c_norm 0) Y.eps_chi Y.w0 Y.G (Y.couplings 0) Y.E_T Y.round_Xi2 Y.round_Xh := by
    have z : ∀ y : ℝ, y = 0 → (0 : ℝ) ∈ pin_charge.root y := fun y hy => ⟨0, hy.le, Real.sqrt_zero.symm⟩
    unfold pin_charge
    simp only [Prog.mem_bind, Prog.mem_require]
    refine ⟨(), req.pins 0, 0, z _ (by simp [gram_form, h, toy]), 0, z _ (by simp [h, toy]), 0,
      z _ (by simp [h, toy]), 0, z _ (by simp [h, toy]), ?_⟩
    have c0 : Y.c_norm 0 = 0 := by rw [h]; rfl
    have r0 : Y.round_Xh = 0 := by rw [h]; rfl
    change |_ - (0 : ℝ)| ≤ (0 : ℝ)
    simp [c0, r0]
  unfold final.last_inequalities
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure]
  refine ⟨(), req, toyBalls.rho, ?_, 1 / 100, ?_, fun _ _ => 0, ?_, 0, ?_, toyBalls.pin, ?_, toyBalls.root, ?_, rfl⟩
  · change |last_inequalities.rho Y - FLOOR| ≤ 0
    rw [f.rho, sub_self, abs_zero]
  · change (0 : ℝ) ≤ 1 / 100
    norm_num
  · intro i j
    change last_inequalities.entry Y i j ^ 2 ≤ 0
    rw [f.entry]; norm_num
  · change √(∑ _i : Fin 1, ∑ _j : Fin 1, (0 : ℝ)) ≤ 0
    simp
  · intro n
    rw [Subsingleton.elim n 0]
    exact pin0
  · intro n A hA
    have A0 : A = 0 := by
      have h1 : |A - 0| ≤ 0 := hA
      simpa using h1
    have d0 : Y.delta_adj n = 0 := by rw [h]; rfl
    have r0 : Y.e_row n = 0 := by rw [h]; rfl
    change √((Y.delta_adj n + FLOOR + A) ^ 2 + (Y.e_row n / Y.mu) ^ 2) ≤ FLOOR
    rw [A0, d0, r0, zero_add, add_zero, zero_div, zero_pow two_ne_zero, add_zero, Real.sqrt_sq F0.le]

/-- The fractions of the instance. -/
noncomputable def toyFrac : Frac 1 where
  a := 4
  ap := 2
  b := 2
  g := 1 / 10 ^ 19
  gp := 1 / 10 ^ 19
  th := 1 / 2
  M0 := 1
  M := 2
  Bf := 1 / 1000
  Xd := 0
  N := 0
  R := FLOOR
  r := 1 / 100
  P := 1
  z := fun _ => 1
  q := fun _ => 1
  o := fun _ => 1 / 10
  e := fun _ => 0
  D := fun _ => 1
  D0 := fun _ => 1

/-- **The assumptions can hold together**: on `toy` the truth value can be true, the stages of
`last_inequalities` are as assumed, and `d_sup = 0`. -/
theorem certificate.example_core :
    (∃ o, o ∈ certificate toy (fun _ => 0) 0 ∧ o.passed = true) ∧
    last_inequalities.Stages (sob toy) (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0) 0 ∧ toy.d_sup = 0 := by
  have F0 : (0 : ℝ) < FLOOR := by unfold FLOOR; norm_num
  have F1 : FLOOR = 1 / 10 ^ 20 := rfl
  have h30 : 0 < √(3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have h31 : 1 ≤ √(3 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
  have S2 : last_inequalities.S_3 (sob toy) = 2 / √3 := rfl
  have S20 : 0 ≤ last_inequalities.S_3 (sob toy) := by rw [S2]; positivity
  have S22 : last_inequalities.S_3 (sob toy) ≤ 2 := by rw [S2]; exact div_le_self (by norm_num) h31
  have f2 : ToyFacts (sob toy) := toy_facts (some (2 / √3)) S20 S22
  have s3 := sharp_le toy
  have f3 : ToyFacts (sharp toy) := toy_facts none s3.1 (le_trans s3.2.1 (by norm_num))
  have c2 : toyBalls ∈ last_inequalities (sob toy) := toy_call (some (2 / √3)) rfl f2
  have c3 : toyBalls ∈ last_inequalities (sharp toy) := toy_call none rfl f3
  have only : ∀ x, toyBalls.rho.Contains x → x = FLOOR := by
    intro x hx
    have h1 : |x - FLOOR| ≤ 0 := hx
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  have pin : ∀ n A, (toyBalls.pin n).Contains A → A = 0 := by
    intro n A hA
    have h1 : |A - 0| ≤ 0 := hA
    simpa using h1
  have up : toyBalls.rho.mid + toyBalls.rho.rad = FLOOR := by
    change FLOOR + 0 = FLOOR
    rw [add_zero]
  have z2 : ∀ n, (sob toy).zeta_L2_sup n = 0 := fun _ => rfl
  have e2 : ∀ n, (sob toy).e_row n = 0 := fun _ => rfl
  have d2 : ∀ n, (sob toy).delta_adj n = 0 := fun _ => rfl
  have s2 : ∀ n, (sob toy).s n = 1 := fun _ => rfl
  have r2 : ∀ n, (sob toy).radius n = 1 := fun _ => rfl
  have w2 : (sob toy).w0 = 39 / 50 := rfl
  have t2 : (sob toy).t = 1 := rfl
  have c2' : (sob toy).c = 1 / 4 := rfl
  have m2 : (sob toy).mu = 1 := rfl
  have b2 : (sob toy).beta = 0 := rfl
  have x2 : (sob toy).x_star = 0 := rfl
  have sS : (sob toy).sup_S = 0 := rfl
  have gW : (sob toy).gradW_lower = 1 := rfl
  have sw := f2.sw
  have sw0 : 0 < √(sob toy).w0 := lt_of_lt_of_le (by norm_num) sw
  have apv : √((sob toy).t / (sob toy).c) = 2 := by
    rw [t2, c2', show (1 : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have av : (last_inequalities.a (sob toy) - FLOOR) / √(sob toy).c = 4 := by
    rw [f2.a, f2.sc]; ring
  have TT : toyFrac.T = 12 := by
    unfold Frac.T toyFrac; norm_num
  have U : Upper (sob toy) (fun _ => 0) toyBalls toyBalls.pin toyFrac := by
    refine
      { a := ?_, ap := ?_, b := ?_, g := ?_, gp := ?_, th := f2.eta, M0 := ?_, M := ?_, Bf := ?_, Xd := ?_
        N := ?_, R := ?_, R_near := ?_, r := ?_, P := ?_, z := ?_, q := f2.ell, o := ?_, e := ?_, D := ?_, D0 := ?_ }
    · exact le_of_eq av
    · exact le_of_eq apv
    · exact f2.Kpiu.2
    · rw [f2.eps]; change FLOOR ≤ 1 / 10 ^ 19; rw [F1]; norm_num
    · rw [f2.eps']; change FLOOR ≤ 1 / 10 ^ 19; rw [F1]; norm_num
    · rw [sS, zero_div, zero_add]
      change _ ≤ (1 : ℝ)
      have := le_trans (div_le_self f2.rL.1 (show 1 ≤ 2 * √(sob toy).w0 by linarith)) f2.rL.2
      linarith
    · change _ ≤ (2 : ℝ)
      linarith [f2.M.2]
    · rw [b2]; change 0 + FLOOR ≤ 1 / 1000; rw [F1]; norm_num
    · rw [x2]; exact le_rfl
    · rw [f2.N, mul_zero]; exact le_rfl
    · exact le_of_eq up
    · rw [up]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (abs_nonneg _))
    · exact le_rfl
    · change _ ≤ (1 : ℝ)
      linarith [f2.P_half.2]
    · intro n; rw [z2, zero_add]; change FLOOR ≤ 1; rw [F1]; norm_num
    · intro n; rw [f2.offset]; change FLOOR ≤ 1 / 10; rw [F1]; norm_num
    · intro n; rw [e2]; exact le_rfl
    · intro n A hA; rw [pin n A hA]; change 0 + FLOOR + 0 ≤ 1; rw [F1]; norm_num
    · intro n A hA; rw [pin n A hA, d2]; change 0 + FLOOR + 0 ≤ 1; rw [F1]; norm_num
  have L1 := f2.L1
  have small : ∀ R r : ℝ, 0 ≤ R → R ≤ 59 / 250000 → 1 / 100 ≤ r → r ≤ 1137 / 100000 →
      Smalls (sob toy) toyFrac R r := by
    intro R r R0 R1 r0 r1
    have R2 : R ^ 2 ≤ (59 / 250000) ^ 2 := pow_le_pow_left₀ R0 R1 2
    have r2' : (1 / 100 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) r0 2
    have Lr : last_inequalities.L1_w (sob toy) * r ≤ 1 / 3 * (1137 / 100000) :=
      mul_le_mul L1.2 r1 (by linarith) (by norm_num)
    have Lr0 : 0 ≤ last_inequalities.L1_w (sob toy) * r := mul_nonneg L1.1 (by linarith)
    have P1 : toyFrac.P = 1 := rfl
    have M1 : toyFrac.M = 2 := rfl
    have B1 : toyFrac.Bf = 1 / 1000 := rfl
    have X1 : toyFrac.Xd = 0 := rfl
    unfold Smalls
    rw [TT, P1, M1, B1, X1, w2, m2]
    refine ⟨?_, ?_, ?_⟩
    · have e : 2 * 12 * last_inequalities.L1_w (sob toy) * r
          = 24 * (last_inequalities.L1_w (sob toy) * r) := by ring
      rw [e]; linarith
    · have h := mul_le_mul_of_nonneg_right R2 (show (0 : ℝ) ≤ 4 * ((1 / (39 / 50) + 1 * 2)
        + 1 * (1 / 1000 / 1) + 1 / 12) by norm_num)
      refine le_trans (le_of_eq (by ring)) (le_trans h (le_trans (by norm_num) r2'))
    · have RLr : last_inequalities.L1_w (sob toy) * R * r ≤ 1 / 3 * (1137 / 100000) * (59 / 250000) := by
        have := mul_le_mul Lr R1 R0 (by norm_num)
        linarith
      have inner : 0 + 2 * last_inequalities.L1_w (sob toy) * R * r + 2 * (1 / 1000 / 1) * R ≤ 1 / 100 := by
        linarith
      have inner0 : 0 ≤ 0 + 2 * last_inequalities.L1_w (sob toy) * R * r + 2 * (1 / 1000 / 1) * R := by
        have := mul_nonneg Lr0 R0
        linarith
      have h1 := mul_le_mul (show 2 * 1 * R ≤ 2 * (59 / 250000) by linarith) inner inner0 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left R2 (show (0 : ℝ) ≤ 4 * (1 / (39 / 50) + 1 * 2) by norm_num)
      refine le_trans (add_le_add h2 h1) (le_trans (by norm_num) r2')
  have incl : ∀ R : ℝ, 0 ≤ R → R ≤ 59 / 250000 → ∀ D : Fin 1 → ℝ, (∀ n, D n = 1) →
      Incl (sob toy) toyFrac D R := by
    intro R R0 R1 D hD n
    have q1 : toyFrac.q n = 1 := rfl
    have o1 : toyFrac.o n = 1 / 10 := rfl
    have e1 : toyFrac.e n = 0 := rfl
    rw [q1, o1, e1, hD, s2, r2, zero_div, zero_pow two_ne_zero, add_zero, one_pow, Real.sqrt_one, abs_one]
    have R2 : R ^ 2 ≤ (59 / 250000) ^ 2 := pow_le_pow_left₀ R0 R1 2
    have e : (2 * R) ^ 2 = 4 * R ^ 2 := by ring
    rw [e]
    linarith
  have FR : FLOOR ≤ 59 / 250000 := by rw [F1]; norm_num
  have C : Clauses (sob toy) toyBalls toyFrac 0 := by
    refine
      { radius_nonneg := fun i => by rw [r2]; exact zero_le_one
        stiffRadius_nonneg := le_rfl
        scale_ne_zero := fun n => by rw [s2]; exact one_ne_zero
        multiplierWeight_pos := by rw [m2]; exact one_pos
        nonneg := by unfold toyFrac; norm_num
        transfer_lt := by unfold toyFrac; norm_num
        coerciveTotal_ge := by rw [TT]; unfold toyFrac; norm_num
        coerciveTotal_pos := by rw [TT]; norm_num
        actuatorBound_nonneg := by unfold toyFrac; norm_num
        modelFormBound_nonneg := by unfold toyFrac; norm_num
        formBound_ge := by unfold toyFrac; norm_num
        sizeBound_nonneg := F0.le
        supBound_pos := by unfold toyFrac; norm_num
        period_le := ?_
        defect_nonneg := by unfold toyFrac; norm_num
        size := ?_
        small := small _ _ F0.le FR (le_refl (1 / 100 : ℝ)) (by change (1 / 100 : ℝ) ≤ _; norm_num)
        frame_unit := by change (0 : ℝ) < 1; exact one_pos
        fixed_supBound := by change (1 / 100 : ℝ) ≤ _; norm_num
        fixed_sizeBound := fun x hx => by rw [only x hx]; exact FR
        fixed_small := small _ _ (by norm_num) le_rfl (by norm_num) le_rfl
        fixed_adjoint_inclusion := incl _ (by norm_num) le_rfl _ (fun _ => rfl)
        adjoint_nonneg := fun _ => by unfold toyFrac; norm_num
        adjoint_inclusion := incl _ F0.le FR _ (fun _ => rfl)
        adjointPlainWeights_inclusion := incl _ F0.le FR _ (fun _ => rfl)
        weight_le_weightMax := w2
        coerciveL2_ge := le_of_eq av
        coercivePin_ge := le_of_eq apv
        transferLoss_ge := by unfold toyFrac; norm_num }
    · rw [f2.domega, f2.omega]
      refine ⟨by norm_num, ?_⟩
      change _ ≤ (1 : ℝ)
      rw [sub_zero, div_le_one (by norm_num)]
      linarith [Real.pi_lt_d4]
    · change (4 : ℝ) * 0 + 0 ≤ (1 - 1 / 2) * FLOOR
      linarith
  have T : last_inequalities.Tests (sob toy) toyBalls := by
    have eta1 : last_inequalities.eta (sob toy) < 1 := lt_of_le_of_lt f2.eta (by norm_num)
    refine { eta := eta1, i := ?_, ii := ?_, iii := ?_, U4 := zero_lt_one, inclusion := ?_, N5 := ?_ }
    · change 2 * last_inequalities.K_N (sob toy) * last_inequalities.L1_w (sob toy) * (1 / 100) < 1
      have := mul_le_mul f2.KN.2 L1.2 L1.1 (by norm_num)
      linarith
    · intro x hx
      rw [only x hx]
      change 4 * FLOOR * FLOOR * last_inequalities.bracket (sob toy) ≤ 1 / 100 * (1 / 100)
      have FF : FLOOR * FLOOR ≤ 1 / 10 ^ 20 := by rw [F1]; norm_num
      have := mul_le_mul FF f2.bracket.2 f2.bracket.1 (by norm_num)
      linarith
    · intro x hx
      rw [only x hx]
      change 4 * last_inequalities.m_bound (sob toy) * FLOOR * FLOOR
        + 4 * last_inequalities.P_half (sob toy) * FLOOR * ((sob toy).x_star
          + 2 * last_inequalities.L1_w (sob toy) * FLOOR * (1 / 100)
          + 2 * last_inequalities.beta (sob toy) * FLOOR) ≤ 1 / 100 * (1 / 100)
      rw [x2, f2.beta, zero_add]
      have FF : FLOOR * FLOOR ≤ 1 / 10 ^ 20 := by rw [F1]; norm_num
      have FF0 : 0 ≤ FLOOR * FLOOR := mul_nonneg F0.le F0.le
      have a1 := mul_le_mul_of_nonneg_right f2.m.2 FF0
      have a2 : 2 * last_inequalities.L1_w (sob toy) * FLOOR * (1 / 100) + 2 * FLOOR * FLOOR ≤ FLOOR := by
        have h1 := mul_le_mul_of_nonneg_right L1.2 F0.le
        have h2 := mul_le_mul_of_nonneg_right (show FLOOR ≤ 1 / 10 by rw [F1]; norm_num) F0.le
        linarith
      have a3 : 0 ≤ 2 * last_inequalities.L1_w (sob toy) * FLOOR * (1 / 100) + 2 * FLOOR * FLOOR :=
        add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two L1.1) F0.le) (by norm_num))
          (mul_nonneg (mul_nonneg zero_le_two F0.le) F0.le)
      have a4 := mul_le_mul (mul_le_mul_of_nonneg_right (show last_inequalities.P_half (sob toy) ≤ 1 by
        linarith [f2.P_half.2]) F0.le) a2 a3 (by linarith)
      linarith
    · intro n x hx
      rw [only x hx]
      change last_inequalities.offset (sob toy) n + last_inequalities.ell (sob toy) n * (2 * FLOOR) ^ 2
        + 2 * FLOOR * FLOOR ≤ |(sob toy).s n| * (sob toy).radius n
      rw [f2.offset, s2, r2, abs_one, mul_one]
      have a1 := mul_le_mul_of_nonneg_right (f2.ell n) (sq_nonneg (2 * FLOOR))
      have q : (2 * FLOOR) ^ 2 + 2 * FLOOR * FLOOR + FLOOR ≤ 1 := by rw [F1]; norm_num
      linarith
    · intro x hx
      rw [only x hx]
      change 2 * FLOOR / √(sob toy).w0 + FLOOR < 1
      have h1 : 2 * FLOOR / √(sob toy).w0 ≤ 4 * FLOOR := by
        rw [div_le_iff₀ sw0]
        have := mul_le_mul_of_nonneg_left sw (show 0 ≤ 4 * FLOOR by linarith)
        linarith
      have q : 5 * FLOOR < 1 := by rw [F1]; norm_num
      linarith
  have St : StatedBounds (sharp toy) toyBalls := by
    have s3' : ∀ n, (sharp toy).s n = 1 := fun _ => rfl
    have r3 : ∀ n, (sharp toy).radius n = 1 := fun _ => rfl
    have w3 : (sharp toy).w0 = 39 / 50 := rfl
    have x3 : (sharp toy).x_star = 0 := rfl
    have d3 : (sharp toy).d_sup = 0 := rfl
    have g3 : (sharp toy).gradW_lower = 1 := rfl
    have sw3 := f3.sw
    have sw30 : 0 < √(sharp toy).w0 := lt_of_lt_of_le (by norm_num) sw3
    have KN := f3.KN
    have Ph := f3.P_half
    have L3 := f3.L1
    have F19 : FLOOR ≤ 1 / 10 ^ 19 := by rw [F1]; norm_num
    have quot : 2 * last_inequalities.P_half (sharp toy) / last_inequalities.K_N (sharp toy) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by linarith [KN.1])]; linarith [Ph.2, KN.1]
    have PF : last_inequalities.P_half (sharp toy) * FLOOR ≤ FLOOR :=
      mul_le_of_le_one_left F0.le (by linarith [Ph.2])
    refine
      { omegaMinus := by rw [f3.omega, f3.domega]; norm_num
        omegaPlus := by rw [f3.omega, f3.domega]; norm_num
        defectMax := by rw [x3]; norm_num
        projectedDefect := by rw [f3.N, mul_zero]; norm_num
        formBound := le_trans f3.M.2 (le_trans (mul_le_mul_of_nonneg_left F19 (by norm_num)) (by norm_num))
        sizeBound := ?_
        transfer := lt_of_le_of_lt f3.eta (by norm_num)
        small_first := ?_
        small_second := ?_
        small_third := ?_
        gradient_lower := ?_
        inclusion := ?_ }
    · rw [f3.N, d3, mul_zero, add_zero, add_zero]
      linarith [f3.K0]
    · have := mul_le_mul KN.2 L3.2 L3.1 (by norm_num)
      linarith
    · rw [w3, f3.beta]
      have h : 1 / (39 / 50) + 2 * last_inequalities.P_half (sharp toy) * (6354 / 10)
          + 2 * last_inequalities.P_half (sharp toy) * FLOOR
          + 2 * last_inequalities.P_half (sharp toy) / last_inequalities.K_N (sharp toy) ≤ 2315 / 10 := by
        linarith [Ph.2]
      exact le_trans (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num)
    · rw [w3, f3.beta]
      have h1 : 4 * (1 / (39 / 50) + 2 * last_inequalities.P_half (sharp toy) * (6354 / 10))
          * (2321 / 10 ^ 7) ^ 2 ≤ 4 * (2314 / 10) * (2321 / 10 ^ 7) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        linarith [Ph.2]
      have inner : 6452 / 10 ^ 9 + 2 * last_inequalities.L1_w (sharp toy) * (2321 / 10 ^ 7) * (71 / 10 ^ 4)
          + 2 * FLOOR * (2321 / 10 ^ 7) ≤ 1 / 10 ^ 5 := by
        linarith [L3.2]
      have inner0 : 0 ≤ 6452 / 10 ^ 9 + 2 * last_inequalities.L1_w (sharp toy) * (2321 / 10 ^ 7) * (71 / 10 ^ 4)
          + 2 * FLOOR * (2321 / 10 ^ 7) := by
        linarith [L3.1]
      have h2 := mul_le_mul (show 4 * last_inequalities.P_half (sharp toy) * (2321 / 10 ^ 7)
        ≤ 4 * (181 / 1000) * (2321 / 10 ^ 7) by linarith [Ph.2]) inner inner0 (by norm_num)
      exact le_trans (add_le_add h1 h2) (by norm_num)
    · rw [g3]
      have h1 : 2 * (2321 / 10 ^ 7) / √(sharp toy).w0 ≤ 1 / 2 := by
        rw [div_le_iff₀ sw30]; linarith
      linarith
    · intro n
      rw [f3.offset, s3', r3, abs_one, mul_one]
      have a1 := mul_le_mul_of_nonneg_right (f3.ell n) (sq_nonneg (2 * (2321 / 10 ^ 7 : ℝ)))
      change _ + 2 * (2321 / 10 ^ 7) * FLOOR + FLOOR ≤ (1 : ℝ)
      linarith
  refine ⟨⟨⟨toyBalls, toyBalls.pin, toyFrac, toyBalls, true⟩, ?_, rfl⟩, ?_, rfl⟩
  · unfold certificate
    simp only [Prog.mem_bind, Prog.mem_pure]
    exact ⟨toyBalls, c2, toyBalls.pin, fun n => (li_pins (sob toy) toyBalls c2 n).1, toyFrac, U, toyBalls, c3, true,
      fun _ => ⟨T, C, St⟩, rfl⟩
  · exact
      { rows := fun _ => by
          change (0 : ℝ) < 1 / 4 ∧ (1 : ℝ) / 4 ≤ 1 / 4 * (1 + (1 / 2) ^ 19)
          norm_num
        rows_pi := fun _ => by change (0 : ℝ) < 1; exact one_pos
        w0_le := le_of_eq w2
        radius_nonneg := fun _ => zero_le_one
        m_nonneg := zero_le_one
        S_3_nonneg := S20
        pins := fun _ =>
          { w0_pos := by rw [w2]; norm_num
            eps_nonneg := le_rfl
            norm_bound := by simp [sob, toy]
            column := by simp [sob, toy]
            values := by simp [gram_form, sob, toy]
            exact_sym := fun _ _ => rfl
            exact_nonneg := fun x => by simpa [gram_form] using mul_self_nonneg (x 0)
            stored_sym := fun _ _ => rfl
            sum_error := fun x => by
              rw [sub_self, abs_zero]
              exact mul_nonneg (mul_nonneg (by norm_num) (by simp)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            printed := fun _ _ => by
              change |(1 : ℝ) - 1| ≤ _
              rw [sub_self, abs_zero]
              exact add_nonneg (mul_nonneg u_nonneg (abs_nonneg _)) (div_nonneg etaMin_nonneg zero_le_two)
            trace := by norm_num
            size := by norm_num } }

end checks.clauses

#print axioms checks.clauses.certificate.example_core
