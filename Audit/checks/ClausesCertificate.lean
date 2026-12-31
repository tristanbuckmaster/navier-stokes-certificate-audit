import Audit.final

/-!
# Helper for `clauses.lean`: `certificate` (lines 183-403), its definition and proof

Page: `clauses.md`. The theorem `certificate.contract` stands in `clauses.lean`; it is `certificate.core` here.

In Lean: lines 197-243 (upper ends), 245-338 (inequalities between them), 352-382 (stated values). Not in Lean: lines
185-195 (reading the summaries), 341-349 (instance values), 384-403 (writing the summary), `adjointNorms_agree`
(required, not part of the proof), and `adjoint_defects`, whose values for the azimuthal weights are the input `az`.
Also not in Lean: the clauses `twist_pos`, `twist_mem` (the twist is the constant 2) and `stiffNorm_nonneg`,
`stiff_norm`, `stiff_inclusion` (there are no stiff directions; norm and offset are the constant 0, so
`stiff_inclusion` says no more than `stiffRadius_nonneg`). Of the last sentence of conclusion 7 (the
fixed pair in place of `R`, `r`) only the inequalities `Clauses.fixed_*` are stated; (e3) with the fixed `R` would
need `R <= 59/250000`, which is no clause.

The model of a comparison of the program: it can be `True` only if the inequality holds for the exact numbers (a ball
contains them; fractions are exact). The model of `up`: any number that is not below the value; for `sizeBound` it is
also not above the upper end of the ball of `rho` times `1 + 2^-198` (the rounding to 200 bits).
-/

open NSOrbit NSOrbit.KitFloat Common final
open scoped Classical

namespace checks.clauses

/-- The inputs of the first call (line 199): the constant of Sobolev `2/√3`. -/
noncomputable def sob {k L : ℕ} (X : last_inequalities.Input k L) : last_inequalities.Input k L :=
  { X with sobolev := some (2 / √3) }

/-- The inputs of the second call (line 353): the sharp constant. -/
def sharp {k L : ℕ} (X : last_inequalities.Input k L) : last_inequalities.Input k L := { X with sobolev := none }

/-- The fractions of lines 210-243. -/
structure Frac (k : ℕ) where
  (a ap b g gp th M0 M Bf Xd N R r P : ℝ)
  (z q o e D D0 : Fin k → ℝ)

/-- `coerciveTotal`, line 215. -/
noncomputable def Frac.T {k : ℕ} (F : Frac k) : ℝ := (F.a + F.b) / (1 - F.th)

/-- Lines 210-243: each fraction is not below the value that it takes the place of. -/
structure Upper {k L : ℕ} (X : last_inequalities.Input k L) (az : Fin k → ℝ) (B : last_inequalities.Balls k)
    (pin : Fin k → Arb) (F : Frac k) : Prop where
  a : (last_inequalities.a X - FLOOR) / √X.c ≤ F.a
  ap : √(X.t / X.c) ≤ F.ap
  b : last_inequalities.K_pi_undivided X ≤ F.b
  g : last_inequalities.epsilon X ≤ F.g
  gp : last_inequalities.epsilon_prime X ≤ F.gp
  th : last_inequalities.eta X ≤ F.th
  M0 : X.sup_S / X.w0 + last_inequalities.r_L X / (2 * √X.w0) ≤ F.M0
  M : last_inequalities.M_minus X ≤ F.M
  Bf : X.beta + FLOOR ≤ F.Bf
  Xd : X.x_star ≤ F.Xd
  N : (1 - last_inequalities.eta X) * last_inequalities.N_prime X ≤ F.N
  R : B.rho.mid + B.rho.rad ≤ F.R
  R_near : F.R ≤ B.rho.mid + B.rho.rad + (1 / 2) ^ 198 * |B.rho.mid + B.rho.rad|
  r : B.r_inf ≤ F.r
  P : 2 * last_inequalities.P_half X ≤ F.P
  z : ∀ n, X.zeta_L2_sup n + FLOOR ≤ F.z n
  q : ∀ n, last_inequalities.ell X n ≤ F.q n
  o : ∀ n, last_inequalities.offset X n ≤ F.o n
  e : ∀ n, X.e_row n ≤ F.e n
  D : ∀ n A, (pin n).Contains A → az n + FLOOR + A ≤ F.D n
  D0 : ∀ n A, (B.pin n).Contains A → X.delta_adj n + FLOOR + A ≤ F.D0 n

/-- The three smallness inequalities with `R`, `r` (lines 281-295). -/
def Smalls {k L : ℕ} (X : last_inequalities.Input k L) (F : Frac k) (R r : ℝ) : Prop :=
  2 * F.T * last_inequalities.L1_w X * r < 1 ∧
  4 * R ^ 2 * ((1 / X.w0 + F.P * F.M) + F.P * (F.Bf / X.mu) + F.P / F.T) ≤ r ^ 2 ∧
  4 * (1 / X.w0 + F.P * F.M) * R ^ 2
    + 2 * F.P * R * (F.Xd + 2 * last_inequalities.L1_w X * R * r + 2 * (F.Bf / X.mu) * R) ≤ r ^ 2

/-- `inclusions`, lines 161-169. -/
def Incl {k L : ℕ} (X : last_inequalities.Input k L) (F : Frac k) (D : Fin k → ℝ) (R : ℝ) : Prop :=
  ∀ n, F.q n * (2 * R) ^ 2 + 2 * R * √(D n ^ 2 + (F.e n / X.mu) ^ 2) + F.o n ≤ |X.s n| * X.radius n

/-- The clauses of lines 245-338, as exact inequalities. `eps_s` is the stiff radius. -/
structure Clauses {k L : ℕ} (X : last_inequalities.Input k L) (B : last_inequalities.Balls k) (F : Frac k)
    (eps_s : ℝ) : Prop where
  radius_nonneg : ∀ i, 0 ≤ X.radius i
  stiffRadius_nonneg : 0 ≤ eps_s
  scale_ne_zero : ∀ n, X.s n ≠ 0
  multiplierWeight_pos : 0 < X.mu
  nonneg : 0 ≤ F.a ∧ 0 ≤ F.ap ∧ 0 ≤ F.b ∧ 0 ≤ F.g ∧ 0 ≤ F.gp
  transfer_lt : F.th < 1
  coerciveTotal_ge : F.a + F.b ≤ (1 - F.th) * F.T
  coerciveTotal_pos : 0 < F.T
  actuatorBound_nonneg : 0 ≤ F.Bf
  modelFormBound_nonneg : 0 ≤ F.M0
  formBound_ge : F.M0 + F.gp ≤ F.M
  sizeBound_nonneg : 0 ≤ F.R
  supBound_pos : 0 < F.r
  period_le : last_inequalities.d_omega X < last_inequalities.omega_c X ∧
    2 * Real.pi / (last_inequalities.omega_c X - last_inequalities.d_omega X) ≤ F.P
  defect_nonneg : 0 ≤ F.Xd ∧ 0 ≤ F.N
  size : F.a * F.Xd + F.N ≤ (1 - F.th) * F.R
  small : Smalls X F F.R F.r
  frame_unit : B.frob < 1
  fixed_supBound : B.r_inf ≤ 1137 / 100000
  fixed_sizeBound : ∀ x, B.rho.Contains x → x ≤ 59 / 250000
  fixed_small : Smalls X F (59 / 250000) (1137 / 100000)
  fixed_adjoint_inclusion : Incl X F F.D (59 / 250000)
  adjoint_nonneg : ∀ n, 0 ≤ F.z n ∧ 0 ≤ F.D n ∧ 0 ≤ F.q n
  adjoint_inclusion : Incl X F F.D F.R
  adjointPlainWeights_inclusion : Incl X F F.D0 F.R
  weight_le_weightMax : X.w0 = 39 / 50
  coerciveL2_ge : (last_inequalities.a X - FLOOR) / √X.c ≤ F.a
  coercivePin_ge : √(X.t / X.c) ≤ F.ap
  transferLoss_ge : (F.a + F.b) * F.g ≤ F.th

/-- The clauses of lines 355-382 for the stated numbers, with the second call. -/
structure StatedBounds {k L : ℕ} (X : last_inequalities.Input k L) (B : last_inequalities.Balls k) : Prop where
  omegaMinus : 174245481 / 10000000 ≤ last_inequalities.omega_c X - last_inequalities.d_omega X
  omegaPlus : last_inequalities.omega_c X + last_inequalities.d_omega X ≤ 174245483 / 10000000
  defectMax : X.x_star ≤ 6452 / 10 ^ 9
  projectedDefect : √X.c * (1 - last_inequalities.eta X) * last_inequalities.N_prime X ≤ 2473 / 10 ^ 8
  formBound : last_inequalities.M_minus X ≤ 6354 / 10
  sizeBound : last_inequalities.K_0 X * (6452 / 10 ^ 9) + last_inequalities.N_prime X
    + last_inequalities.K_2 X * X.d_sup + FLOOR ≤ 2321 / 10 ^ 7
  transfer : last_inequalities.eta X < 1
  small_first : 2 * last_inequalities.K_N X * last_inequalities.L1_w X * (71 / 10 ^ 4) < 1
  small_second : 4 * (2321 / 10 ^ 7) ^ 2 * (1 / X.w0 + 2 * last_inequalities.P_half X * (6354 / 10)
    + 2 * last_inequalities.P_half X * last_inequalities.beta X
    + 2 * last_inequalities.P_half X / last_inequalities.K_N X) ≤ (71 / 10 ^ 4) ^ 2
  small_third : 4 * (1 / X.w0 + 2 * last_inequalities.P_half X * (6354 / 10)) * (2321 / 10 ^ 7) ^ 2
    + 4 * last_inequalities.P_half X * (2321 / 10 ^ 7) * (6452 / 10 ^ 9
      + 2 * last_inequalities.L1_w X * (2321 / 10 ^ 7) * (71 / 10 ^ 4)
      + 2 * last_inequalities.beta X * (2321 / 10 ^ 7)) ≤ (71 / 10 ^ 4) ^ 2
  gradient_lower : 2 * (2321 / 10 ^ 7) / √X.w0 + FLOOR < X.gradW_lower
  inclusion : ∀ n, last_inequalities.ell X n * (2 * (2321 / 10 ^ 7)) ^ 2 + 2 * (2321 / 10 ^ 7) * B.root n
    + last_inequalities.offset X n ≤ |X.s n| * X.radius n

/-- What the certificate keeps. -/
structure Certificate (k : ℕ) where
  B : last_inequalities.Balls k
  pin : Fin k → Arb
  F : Frac k
  B3 : last_inequalities.Balls k
  passed : Bool

/-- `certificate`, lines 183-403: the two calls of `last_inequalities`, the upper ends, and the truth value. `pin` are
the balls of the further call of `pin_charge` at line 233, which go into the fractions `D`. -/
noncomputable def certificate {k L : ℕ} (X : last_inequalities.Input k L) (az : Fin k → ℝ) (eps_s : ℝ) :
    Prog (Certificate k) := do
  let B ← last_inequalities (sob X)
  let pin ← Prog.each fun n : Fin k =>
    pin_charge (X.c_norm n) X.eps_chi X.w0 X.G (X.couplings n) X.E_T X.round_Xi2 X.round_Xh
  let F ← Prog.any fun F => Upper (sob X) az B pin F
  let B3 ← last_inequalities (sharp X)
  let passed ← Prog.any fun p : Bool => p = true →
    last_inequalities.Tests (sob X) B ∧ Clauses (sob X) B F eps_s ∧ StatedBounds (sharp X) B3
  pure ⟨B, pin, F, B3, passed⟩

/-- (e1) to (e7) of `last_inequalities` with the fractions of the instance (page, conclusion 7). -/
structure Meaning {k L : ℕ} (X : last_inequalities.Input k L) (F : Frac k) : Prop where
  e1 : ∀ q : Fin k → ℝ, (∀ i, |q i| ≤ X.radius i) →
    ∀ (T : Type) [MeasurableSpace T] (μ : MeasureTheory.Measure T) (grad lap sup six e Xn dsup dgrad : T → ℝ),
      (∀ τ, last_inequalities.Slice X (grad τ) (lap τ) (sup τ) (six τ) (e τ) ∧
        last_inequalities.Rest X q (dsup τ) (dgrad τ) ∧ 0 ≤ Xn τ ∧
        Xn τ ≤ X.d_0 * grad τ + sup τ * X.d_grad + dsup τ * grad τ + six τ * dgrad τ) →
      MeasureTheory.Integrable e μ → MeasureTheory.Integrable (fun τ => Xn τ ^ 2) μ →
      √(∫ τ, Xn τ ^ 2 ∂μ) ≤ F.g * √(∫ τ, e τ ∂μ) ∧ (F.a + F.b) * F.g ≤ F.th ∧ F.th < 1
  e2 : ∀ q : Fin k → ℝ, (∀ i, |q i| ≤ X.radius i) → ∀ grad lap sup six e dsup dgrad Pd Ps W3 : ℝ,
    last_inequalities.Slice X grad lap sup six e → last_inequalities.Rest X q dsup dgrad →
    |Pd| ≤ (X.d_0 * grad + sup * X.d_grad + dsup * grad + six * dgrad) * lap →
    0 ≤ W3 → W3 ≤ X.gradWs_L3 + FLOOR → -(X.sup_S * grad ^ 2 + six * W3 * lap) ≤ Ps →
    -(F.M * e) ≤ Pd + Ps
  e3 : ∀ (ι : Type) [Fintype ι] (blk : ι → Fin L) (f wt pD pF pE : ι → ℝ) (ND NE : ℝ),
    (∀ i, 0 ≤ f i ∧ f i ≤ 1 ∧ 0 ≤ wt i ∧ wt i ≤ X.tl (blk i) * f i / X.c ∧
      0 ≤ pD i ∧ 0 ≤ pF i ∧ 0 ≤ pE i ∧ pD i ≤ pF i + pE i) →
    0 ≤ ND → ND ≤ X.x_star → 0 ≤ NE → NE ≤ X.x_star_box → ∑ i, pD i ^ 2 ≤ ND ^ 2 → ∑ i, pE i ^ 2 ≤ NE ^ 2 →
    ∑ i, X.tau_rows_pi (blk i) * f i * pF i ^ 2 ≤ (X.x_pi + FLOOR) ^ 2 →
    F.a * ND + √(∑ i, wt i * pD i ^ 2) ≤ F.a * F.Xd + F.N ∧ F.a * F.Xd + F.N ≤ (1 - F.th) * F.R ∧ ND ≤ F.Xd
  e4 : (∀ q : Fin k → ℝ, (∀ i, |q i| ≤ X.radius i) →
      0 < 2 * Real.pi / (last_inequalities.omega_c X + ∑ i, X.m * X.d_a i * q i) ∧
      2 * Real.pi / (last_inequalities.omega_c X + ∑ i, X.m * X.d_a i * q i) ≤ F.P) ∧
    (∀ Bsum : ℝ, Bsum ≤ X.beta + FLOOR → Bsum / X.mu ≤ F.Bf / X.mu)
  e6_form : ∀ (n : Fin k) (T : Type) [MeasurableSpace T] (μ : MeasureTheory.Measure T)
    (grad lap sup six e Pz Z2 Z3 : T → ℝ),
    (∀ τ, last_inequalities.Slice X (grad τ) (lap τ) (sup τ) (six τ) (e τ) ∧ 0 ≤ Z2 τ ∧
      Z2 τ ≤ X.zeta_L2_sup n + FLOOR ∧ 0 ≤ Z3 τ ∧ Z3 τ ≤ X.zeta_L3_sup n + FLOOR ∧
      |Pz τ| ≤ sup τ * grad τ * Z2 τ ∧ |Pz τ| ≤ six τ * grad τ * Z3 τ) →
    MeasureTheory.Integrable e μ → |∫ τ, Pz τ ∂μ| ≤ F.q n * ∫ τ, e τ ∂μ
  e6_row : ∀ (n : Fin k) (β κ : Fin k → ℝ), √(∑ l, β l ^ 2) ≤ X.e_row n →
    |∑ l, κ l * β l| ≤ F.e n * √(∑ l, κ l ^ 2)
  e6_offset : ∀ (n : Fin k) (q : Fin k → ℝ) (far : ℝ), (∀ i, |q i| ≤ X.radius i) → |far| ≤ X.res n →
    |X.m0 n + (∑ i, (X.m1 n i - (if i = n then X.s n else 0)) * q i)
        + (∑ i, ∑ l ∈ Finset.Ici i, X.m2 n i l * q i * q l) - far| ≤ F.o n
  e7 : ∀ NW : ℝ, X.gradW_lower ≤ NW → 2 * F.R / √X.w0 < NW

/-- Conclusions 4 and 5 (page), the part of the charge of the pins. `N_D n + |c_n| rho_star / √w0` is the charge of row
`n`. The fraction `D` is not below `az` (the bound of `adjoint_defects`), plus `FLOOR`, plus the charge; `D0` likewise
with `delta_adj`; and the inclusions for the stated numbers hold with such a defect. -/
structure Charged {k L : ℕ} (X : last_inequalities.Input k L) (az : Fin k → ℝ) (F : Frac k) (N_D : Fin k → ℝ)
    (rho_star : ℝ) : Prop where
  weighted : ∀ n, ∃ A, N_D n + √(∑ i, X.couplings n i ^ 2) * rho_star / √X.w0 ≤ A ∧ az n + FLOOR + A ≤ F.D n
  plain : ∀ n, ∃ A, N_D n + √(∑ i, X.couplings n i ^ 2) * rho_star / √X.w0 ≤ A ∧ X.delta_adj n + FLOOR + A ≤ F.D0 n
  stated : ∀ n, ∃ A, N_D n + √(∑ i, X.couplings n i ^ 2) * rho_star / √X.w0 ≤ A ∧
    last_inequalities.ell (sharp X) n * (2 * (2321 / 10 ^ 7)) ^ 2
      + 2 * (2321 / 10 ^ 7) * √((X.delta_adj n + FLOOR + A) ^ 2 + (X.e_row n / X.mu) ^ 2)
      + last_inequalities.offset (sharp X) n ≤ |X.s n| * X.radius n

/-- The ball of the charge in a call of `last_inequalities` that returns, and what its `root` is not below. -/
lemma li_pins {k L : ℕ} (Y : last_inequalities.Input k L) (B : last_inequalities.Balls k)
    (h : B ∈ last_inequalities Y) (n : Fin k) :
    B.pin n ∈ pin_charge (Y.c_norm n) Y.eps_chi Y.w0 Y.G (Y.couplings n) Y.E_T Y.round_Xi2 Y.round_Xh ∧
    ∀ A, (B.pin n).Contains A → √((Y.delta_adj n + FLOOR + A) ^ 2 + (Y.e_row n / Y.mu) ^ 2) ≤ B.root n := by
  unfold final.last_inequalities at h
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at h
  obtain ⟨_, req, rhoB, hrho, r, r0, sq, hsq, frob, hf, pin, hpin, root, hroot, rfl⟩ := h
  exact ⟨hpin n, hroot n⟩

/-- What a call of `last_inequalities` that returns has tested, and its ball of `rho`. -/
lemma li_facts {k L : ℕ} (Y : last_inequalities.Input k L) (B : last_inequalities.Balls k)
    (h : B ∈ last_inequalities Y) :
    last_inequalities.Requires Y ∧ B.rho.Contains (last_inequalities.rho Y) := by
  unfold final.last_inequalities at h
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at h
  obtain ⟨_, req, rhoB, hrho, r, r0, sq, hsq, frob, hf, pin, hpin, root, hroot, rfl⟩ := h
  exact ⟨req, hrho⟩

/-- `2/√3` is not below the sharp constant of Sobolev. -/
lemma sharp_le {k L : ℕ} (X : last_inequalities.Input k L) :
    0 ≤ last_inequalities.S_3 (sharp X) ∧ last_inequalities.S_3 (sharp X) ≤ 2 / 3 ∧
      last_inequalities.S_3 (sharp X) ≤ 2 / √3 := by
  have e : last_inequalities.S_3 (sharp X) = √((4 / √Real.pi) ^ ((2 : ℝ) / 3) / (3 * Real.pi)) := rfl
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_le_four
  have s1 : 1 ≤ √Real.pi := Real.one_le_sqrt.2 (by linarith)
  have s4 : √Real.pi ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have x1 : 1 ≤ 4 / √Real.pi := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have x4 : 4 / √Real.pi ≤ 4 := div_le_self (by norm_num) s1
  have p : (4 / √Real.pi) ^ ((2 : ℝ) / 3) ≤ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le x1 (show (2 : ℝ) / 3 ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    exact h.trans x4
  have le : last_inequalities.S_3 (sharp X) ≤ 2 / 3 := by
    rw [e, Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    linarith
  refine ⟨by rw [e]; exact Real.sqrt_nonneg _, le, le.trans ?_⟩
  have h3 : √3 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h0 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  exact div_le_div_of_nonneg_left (by norm_num) h0 h3

/-- **`certificate`** (page, conclusions 1-7). -/
theorem certificate.core {k L : ℕ} (X : last_inequalities.Input k L) (az : Fin k → ℝ) (eps_s : ℝ)
    (o : Certificate k) (out : o ∈ certificate X az eps_s) (passed : o.passed = true) :
    Upper (sob X) az o.B o.pin o.F ∧ Clauses (sob X) o.B o.F eps_s ∧ last_inequalities.Tests (sob X) o.B ∧
    StatedBounds (sharp X) o.B3 ∧ 2 * o.F.R / √X.w0 < X.gradW_lower ∧
    last_inequalities.rho (sob X) ≤ 59 / 250000 ∧ last_inequalities.S_3 (sharp X) ≤ 2 / √3 ∧
    ∀ (GH G0 : Fin k → Fin k → ℝ) (N_D : Fin k → ℝ) (rho_star : ℝ),
      last_inequalities.Stages (sob X) GH G0 N_D rho_star → X.d_sup = 0 →
      last_inequalities.Concludes (sob X) o.B N_D rho_star ∧ Meaning (sob X) o.F ∧ Charged X az o.F N_D rho_star := by
  unfold certificate at out
  simp only [Prog.mem_bind, Prog.mem_pure] at out
  obtain ⟨B, hB, pin, hpin, F, hF, B3, hB3, p, hp, rfl⟩ := out
  have U : Upper (sob X) az B pin F := hF
  obtain ⟨T, C, S⟩ := (show p = true → last_inequalities.Tests (sob X) B ∧ Clauses (sob X) B F eps_s ∧
    StatedBounds (sharp X) B3 from hp) passed
  change Upper (sob X) az B pin F ∧ Clauses (sob X) B F eps_s ∧ last_inequalities.Tests (sob X) B ∧
    StatedBounds (sharp X) B3 ∧ 2 * F.R / √X.w0 < X.gradW_lower ∧
    last_inequalities.rho (sob X) ≤ 59 / 250000 ∧ last_inequalities.S_3 (sharp X) ≤ 2 / √3 ∧
    ∀ (GH G0 : Fin k → Fin k → ℝ) (N_D : Fin k → ℝ) (rho_star : ℝ),
      last_inequalities.Stages (sob X) GH G0 N_D rho_star → X.d_sup = 0 →
      last_inequalities.Concludes (sob X) B N_D rho_star ∧ Meaning (sob X) F ∧ Charged X az F N_D rho_star
  obtain ⟨req, rin⟩ := li_facts (sob X) B hB
  have w : X.w0 = 39 / 50 := C.weight_le_weightMax
  have sw : 1 / 2 ≤ √X.w0 := by
    refine (Real.le_sqrt (by norm_num) (by rw [w]; norm_num)).2 ?_
    rw [w]; norm_num
  have sw0 : 0 < √X.w0 := lt_of_lt_of_le (by norm_num) sw
  have F0 : (0 : ℝ) < FLOOR := by unfold FLOOR; norm_num
  have rho_fixed : last_inequalities.rho (sob X) ≤ 59 / 250000 := C.fixed_sizeBound _ rin
  -- (N5) with the fraction `R`
  have N5 : 2 * F.R / √X.w0 < X.gradW_lower := by
    have up_in : B.rho.Contains (B.rho.mid + B.rho.rad) := by
      change |B.rho.mid + B.rho.rad - B.rho.mid| ≤ B.rho.rad
      rw [add_sub_cancel_left, abs_of_nonneg B.rho.rad_nonneg]
    have r59 := C.fixed_sizeBound _ up_in
    have test := T.N5 _ up_in
    change 2 * (B.rho.mid + B.rho.rad) / √X.w0 + FLOOR < X.gradW_lower at test
    have near := U.R_near
    have R0 := C.sizeBound_nonneg
    set r0 := B.rho.mid + B.rho.rad with hr0
    have h198 : (1 / 2 : ℝ) ^ 198 ≤ FLOOR / 8 := by unfold FLOOR; norm_num
    have h1 : (1 / 2 : ℝ) ^ 198 < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ 198 := by positivity
    have r00 : 0 ≤ r0 := by
      by_contra c
      rw [not_le] at c
      rw [abs_of_neg c] at near
      have := mul_pos (sub_pos.2 h1) (neg_pos.2 c)
      linarith
    rw [abs_of_nonneg r00] at near
    have small : (1 / 2 : ℝ) ^ 198 * r0 ≤ FLOOR / 8 := by
      have := mul_le_mul h198 (show r0 ≤ 1 by linarith) r00 (by linarith)
      linarith
    have : 2 * F.R / √X.w0 ≤ 2 * r0 / √X.w0 + FLOOR := by
      rw [div_add' _ _ _ sw0.ne', div_le_div_iff_of_pos_right sw0]
      have := mul_le_mul_of_nonneg_left sw F0.le
      linarith
    linarith
  refine ⟨U, C, T, S, N5, rho_fixed, (sharp_le X).2.2, fun GH G0 N_D rho_star st d0 => ?_⟩
  have con := (last_inequalities.contract (sob X) st B hB).2 T
  have charged : Charged X az F N_D rho_star := by
    refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
    · obtain ⟨-, A, inA, bound⟩ := pin_charge.contract (st.pins n) (pin n) (hpin n)
      exact ⟨A, bound, U.D n A inA⟩
    · obtain ⟨-, A, inA, bound⟩ := pin_charge.contract (st.pins n) (B.pin n) (li_pins (sob X) B hB n).1
      exact ⟨A, bound, U.D0 n A inA⟩
    · obtain ⟨-, A, inA, bound⟩ := pin_charge.contract (st.pins n) (B3.pin n) (li_pins (sharp X) B3 hB3 n).1
      refine ⟨A, bound, ?_⟩
      have incl : last_inequalities.ell (sharp X) n * (2 * (2321 / 10 ^ 7)) ^ 2 + 2 * (2321 / 10 ^ 7) * B3.root n
          + last_inequalities.offset (sharp X) n ≤ |X.s n| * X.radius n := S.inclusion n
      have le : √((X.delta_adj n + FLOOR + A) ^ 2 + (X.e_row n / X.mu) ^ 2) ≤ B3.root n :=
        (li_pins (sharp X) B3 hB3 n).2 A inA
      have := mul_le_mul_of_nonneg_left le (show (0 : ℝ) ≤ 2 * (2321 / 10 ^ 7) by norm_num)
      linarith only [incl, this]
  refine ⟨con, ?_, charged⟩
  have eta1 : last_inequalities.eta (sob X) < 1 := T.eta
  have w0 : 0 < (sob X).w0 := req.w0_pos
  have e_nonneg : ∀ grad lap sup six e : ℝ, last_inequalities.Slice (sob X) grad lap sup six e → 0 ≤ e := by
    intro grad lap sup six e h
    obtain ⟨-, -, -, -, -, -, h⟩ := h
    exact le_trans (add_nonneg (sq_nonneg _) (mul_nonneg w0.le (sq_nonneg _))) h
  refine
    { e1 := ?_, e2 := ?_, e3 := ?_, e4 := ?_, e6_form := ?_, e6_row := ?_, e6_offset := ?_, e7 := ?_ }
  · intro q hq T' _ μ grad lap sup six e Xn dsup dgrad hyp ie iX
    have h := (con.e1 q hq T' μ grad lap sup six e Xn dsup dgrad hyp ie iX).1
    exact ⟨h.trans (mul_le_mul_of_nonneg_right U.g (Real.sqrt_nonneg _)), C.transferLoss_ge, C.transfer_lt⟩
  · intro q hq grad lap sup six e dsup dgrad Pd Ps W3 sl rs hPd W0 W1 hPs
    have h := con.e2 q hq grad lap sup six e dsup dgrad Pd Ps W3 sl rs hPd W0 W1 hPs
    have := mul_le_mul_of_nonneg_right U.M (e_nonneg _ _ _ _ _ sl)
    linarith
  · intro ι _ blk f wt pD pF pE ND NE hyp N0 N1 E0 E1 sD sE sF
    have x0 : 0 ≤ (sob X).x_star := req.scalars.1
    have sD' : ∑ i, pD i ^ 2 ≤ (sob X).x_star ^ 2 := sD.trans (pow_le_pow_left₀ N0 N1 2)
    have dsup0 : (sob X).d_sup = 0 := d0
    have h := (con.e3 ι blk f wt pD pF pE (sob X).x_star NE 0 hyp x0 le_rfl E0 E1 sD' sE sF le_rfl
      (le_of_eq dsup0.symm)).1
    have g1 : (1 - last_inequalities.eta (sob X)) * last_inequalities.g (sob X) = 1 := by
      unfold last_inequalities.g
      rw [mul_one_div, div_self (by linarith : (0 : ℝ) < 1 - last_inequalities.eta (sob X)).ne']
    have e : (1 - last_inequalities.eta (sob X)) * (last_inequalities.rho (sob X) - FLOOR)
        = last_inequalities.K_0_undivided (sob X) * (sob X).x_star
          + (1 - last_inequalities.eta (sob X)) * last_inequalities.N_prime (sob X) := by
      unfold last_inequalities.rho last_inequalities.K_0
      rw [dsup0]
      linear_combination (last_inequalities.K_0_undivided (sob X) * (sob X).x_star) * g1
    rw [e, mul_zero, add_zero] at h
    have S' : √(∑ i, wt i * pD i ^ 2) ≤ F.N := by linarith [U.N]
    have h1 := mul_le_mul_of_nonneg_left (N1.trans U.Xd) C.nonneg.1
    exact ⟨by linarith, C.size, N1.trans U.Xd⟩
  · have hP : last_inequalities.P (sob X) ≤ F.P := by
      have : 2 * last_inequalities.P_half (sob X) = last_inequalities.P (sob X) := by
        unfold last_inequalities.P_half; ring
      rw [← this]; exact U.P
    refine ⟨fun q hq => ⟨(con.e4.1 q hq).1, (con.e4.1 q hq).2.trans hP⟩, fun Bsum h => ?_⟩
    exact div_le_div_of_nonneg_right (h.trans U.Bf) req.mu_pos.le
  · intro n T' _ μ grad lap sup six e Pz Z2 Z3 hyp ie
    have h := con.e6_form n T' μ grad lap sup six e Pz Z2 Z3 hyp ie
    have i0 : 0 ≤ ∫ τ, e τ ∂μ := MeasureTheory.integral_nonneg fun τ => e_nonneg _ _ _ _ _ (hyp τ).1
    exact h.trans (mul_le_mul_of_nonneg_right (U.q n) i0)
  · intro n β κ h
    exact (con.e6_row n β κ h).trans (mul_le_mul_of_nonneg_right (U.e n) (Real.sqrt_nonneg _))
  · intro n q far hq hfar
    exact (con.e6_offset n q far hq hfar).trans (U.o n)
  · intro NW h
    exact lt_of_lt_of_le N5 h

/-- A result exists if both calls pass their own tests: the fractions can be the values themselves. -/
theorem certificate.exists_core {k L : ℕ} (X : last_inequalities.Input k L) (az : Fin k → ℝ) (eps_s : ℝ)
    (h2 : last_inequalities.Requires (sob X)) (h3 : last_inequalities.Requires (sharp X)) :
    ∃ o, o ∈ certificate X az eps_s := by
  obtain ⟨B, hB⟩ := last_inequalities.exists_result (sob X) h2
  obtain ⟨B3, hB3⟩ := last_inequalities.exists_result (sharp X) h3
  have up : ∀ v : Fin k → ℝ, ∀ n A, (B.pin n).Contains A → v n + FLOOR + A
      ≤ v n + FLOOR + ((B.pin n).mid + (B.pin n).rad) := fun v n A hA => by
    have := hA.le_upper
    linarith
  have pins : ∀ n, B.pin n ∈
      pin_charge (X.c_norm n) X.eps_chi X.w0 X.G (X.couplings n) X.E_T X.round_Xi2 X.round_Xh :=
    fun n => (li_pins (sob X) B hB n).1
  set Y := sob X with hY
  set F : Frac k :=
    { a := (last_inequalities.a Y - FLOOR) / √Y.c
      ap := √(Y.t / Y.c)
      b := last_inequalities.K_pi_undivided Y
      g := last_inequalities.epsilon Y
      gp := last_inequalities.epsilon_prime Y
      th := last_inequalities.eta Y
      M0 := Y.sup_S / Y.w0 + last_inequalities.r_L Y / (2 * √Y.w0)
      M := last_inequalities.M_minus Y
      Bf := Y.beta + FLOOR
      Xd := Y.x_star
      N := (1 - last_inequalities.eta Y) * last_inequalities.N_prime Y
      R := B.rho.mid + B.rho.rad
      r := B.r_inf
      P := 2 * last_inequalities.P_half Y
      z := fun n => Y.zeta_L2_sup n + FLOOR
      q := fun n => last_inequalities.ell Y n
      o := fun n => last_inequalities.offset Y n
      e := fun n => Y.e_row n
      D := fun n => az n + FLOOR + ((B.pin n).mid + (B.pin n).rad)
      D0 := fun n => Y.delta_adj n + FLOOR + ((B.pin n).mid + (B.pin n).rad) } with hF
  have U : Upper Y az B B.pin F :=
    { a := le_rfl, ap := le_rfl, b := le_rfl, g := le_rfl, gp := le_rfl, th := le_rfl, M0 := le_rfl, M := le_rfl
      Bf := le_rfl, Xd := le_rfl, N := le_rfl, R := le_rfl
      R_near := le_add_of_nonneg_right (mul_nonneg (by positivity) (abs_nonneg _))
      r := le_rfl, P := le_rfl, z := fun _ => le_rfl, q := fun _ => le_rfl, o := fun _ => le_rfl
      e := fun _ => le_rfl, D := up az, D0 := up Y.delta_adj }
  refine ⟨⟨B, B.pin, F, B3, false⟩, ?_⟩
  unfold certificate
  simp only [Prog.mem_bind, Prog.mem_pure]
  exact ⟨B, hB, B.pin, pins, F, U, B3, hB3, false, fun c => absurd c Bool.false_ne_true, rfl⟩

end checks.clauses

#print axioms checks.clauses.certificate.core
