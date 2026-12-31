import Audit.Common.Lengths.Nodes

/-!
# The errors of the interpolated weights

Page: `Common/Lengths.md`, section 2, "The errors of the interpolated weights": `e_x = 0` and `e_t ≤ 7.2·10¹⁰`.

The statement is about the numbers that the program returns, `orbit.tables.radial_weights_on_cell` and
`orbit.tables.angular_weights_on_cell` with `signed = 1` (`orbit/box.py:690, 836, 1025`). The Lean definition of the
radial one lets every upper end of Arb be any number above the exact one, which is enough for an enclosure but gives no
upper bound. So `SignedError` picks the runs in which those upper ends are within a factor `1 + 10⁻⁴` (`Near`; L4 says
`1 + 2⁻⁵⁹`), and `float` of an Arb number is within two units (L3). Each such run is a run of the definition
(`signedError_is_run`), and there is one.

The degrees of the integrands (`p_t ≥ -2`, `p_s ≥ 4`, `p_y ≥ 0`, `p_v ≥ 0`, `p_d ≤ 4`) are hypotheses: the page finds
them by hand from the table of `orbit/defect_program.md`, and the formulas of the slots have no Lean.
-/

namespace Common.Lengths

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common
open orbit.tables bounds.arb_tables Polynomial

/-! ### The numbers of one run -/

/-- The bound of line 205 for the ellipse `ρ`. -/
noncomputable def boundAt (L0 rc : ℝ) (kt ks kd n : ℕ) (a b ρ : ℝ) : ℝ :=
  4 * radialMaj L0 rc kt ks kd ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2) /
    (ρ ^ n * (ρ - 1))

/-- The ellipse `ρ` is not skipped (lines 201-203). -/
def usableAt (L0 rc : ℝ) (kt ks kd : ℕ) (a b ρ : ℝ) : Prop :=
  RadialUsable L0 rc kt ks kd ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2)

/-- L4: `y` is the upper end that Arb gives for the exact number `x ≥ 0`. -/
def Near (x y : ℝ) : Prop := x ≤ y ∧ y ≤ (1 + 1 / 10 ^ 4) * x

/-- The second output of `radial_weights_on_cell` when signed, lines 275-283, with the numbers of the library near the
exact ones. `e` is the least upper end of line 206, `D` is `d_largest`, `z` the upper end of line 283, `f` its
`float`. If the three exponents are 0 there is no call and the number is `0`. -/
def SignedError (M : ArithModel) (a b : ℝ) (kt ks kd : ℕ) (L0 rc : ℝ) (n : ℕ) (E : Float64Val) : Prop :=
  if kt = 0 ∧ ks = 0 ∧ kd = 0 then E = float64Zero else
  ∃ e D z : ℝ, ∃ f : Float64Val,
    (∃ ρ ∈ ELLIPSES M, usableAt L0 rc kt ks kd a b ρ ∧ boundAt L0 rc kt ks kd n a b ρ ≤ e) ∧
    (∀ ρ ∈ ELLIPSES M, usableAt L0 rc kt ks kd a b ρ → e ≤ (1 + 1 / 10 ^ 4) * boundAt L0 rc kt ks kd n a b ρ) ∧
    Near (max (radialDen L0 rc a) (radialDen L0 rc b)) D ∧
    Near (e / (1 / (b ^ kt * (1 - a) ^ ks * D ^ kd))) z ∧
    f ∈ float_nonneg z ∧ f.IsFin ∧ (z = 0 → f = float64Zero) ∧
    E = M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))

/-- The first ellipse, the double `1.2`. -/
noncomputable def rho0 (M : ArithModel) : ℝ := (lit M 1.2).val

lemma rho0_mem (M : ArithModel) : rho0 M ∈ ELLIPSES M := List.mem_cons_self

lemma rho0_near (M : ArithModel) : 1.1999999 ≤ rho0 M ∧ rho0 M ≤ 1.2000001 := by
  have h : |(1.2 : ℝ)| ≤ omegaMax := le_trans (by norm_num) two_le_omegaMax
  have e : rho0 M = M.rn 1.2 := (Common.lit_val M h).2
  have r := abs_rn_sub_le M (1.2 : ℝ)
  have u1 : u * |(1.2 : ℝ)| + etaMin / 2 ≤ 1e-7 := by
    have h1 : u ≤ 1 / 10 ^ 8 := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
    have h2 : etaMin ≤ u := by
      have : etaMin ≤ (2 : ℝ) ^ (-53 : ℤ) := by
        unfold etaMin
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact this
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.2)]
    have : (0 : ℝ) ≤ u := u_nonneg
    linarith
  have := abs_le.1 (r.trans u1)
  rw [e]
  constructor <;> linarith [this.1, this.2]

private lemma ellipses_gt_one (M : ArithModel) {ρ : ℝ} (h : ρ ∈ ELLIPSES M) : 1 < ρ := by
  have first : 1 < (lit M 1.2).val := lt_of_lt_of_le (by norm_num) (rho0_near M).1
  simp only [ELLIPSES, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first
  all_goals norm_num

private lemma boundAt_nonneg {L0 rc a b ρ : ℝ} {kt ks kd n : ℕ} (ρ1 : 1 < ρ)
    (use : usableAt L0 rc kt ks kd a b ρ) : 0 ≤ boundAt L0 rc kt ks kd n a b ρ := by
  have D0 : 0 < ρ ^ n * (ρ - 1) := mul_pos (pow_pos (by linarith) _) (by linarith)
  refine div_nonneg (mul_nonneg (by norm_num) ?_) D0.le
  unfold radialMaj
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_
  · by_cases k : kt = 0
    · rw [k]; simp
    · exact div_nonneg zero_le_one (pow_nonneg (use.1 k).le _)
  · by_cases k : ks = 0
    · rw [k]; simp
    · exact div_nonneg zero_le_one (pow_nonneg (use.2.1 k).le _)
  · have g0 : ∀ μ A B : ℝ, 0 ≤ gapSq L0 rc μ A B := fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    exact div_nonneg zero_le_one (pow_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (g0 _ _ _)) _)

/-! ### The geometry of the first ellipse -/

/-- `Q ≤ 352`: on the cell, `d(t)` is at most `352 (L₀² + r_c²) g²`, where `g` is the distance of the complex zero
from the rectangle around the first ellipse. -/
private lemma den_le_gap {L0 rc a b ρ : ℝ} (L0lo : 10 ≤ L0) (L0hi : L0 ≤ 100) (rclo : 10 ≤ rc) (rchi : rc ≤ 200)
    (ab : a < b) (width : b - a ≤ 0.34) (ρlo : 1.1999999 ≤ ρ) (ρhi : ρ ≤ 1.2000001) :
    let g := gapSq L0 rc ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2)
    0 < g ∧ radialDen L0 rc a ≤ 352 * ((L0 ^ 2 + rc ^ 2) * g) ∧
      radialDen L0 rc b ≤ 352 * ((L0 ^ 2 + rc ^ 2) * g) := by
  intro g
  set S : ℝ := L0 ^ 2 + rc ^ 2 with hS
  have S0 : 0 < S := by
    have : 0 < L0 := by linarith
    positivity
  set re : ℝ := rc ^ 2 / S with hre
  set im : ℝ := L0 * rc / S with him
  set l : ℝ := (b - a) / 2 with hl
  set μ : ℝ := (a + b) / 2 with hμ
  set A : ℝ := l * (ρ + 1 / ρ) / 2 with hA
  set B : ℝ := l * (ρ - 1 / ρ) / 2 with hB
  have l0 : 0 < l := by rw [hl]; linarith
  have l17 : l ≤ 0.17 := by rw [hl]; linarith
  have ρ0 : 0 < ρ := by linarith
  have inv_hi : 1 / ρ ≤ 0.83334 := by rw [div_le_iff₀ ρ0]; linarith
  have inv_lo : 0.8333 ≤ 1 / ρ := by rw [le_div_iff₀ ρ0]; linarith
  have A1 : A ≤ 1.017 * l := by
    have := mul_le_mul_of_nonneg_left (show ρ + 1 / ρ ≤ 2.034 by linarith) l0.le
    rw [hA]; linarith
  have B1 : B ≤ 0.184 * l := by
    have := mul_le_mul_of_nonneg_left (show ρ - 1 / ρ ≤ 0.368 by linarith) l0.le
    rw [hB]; linarith
  -- the imaginary part of the zero
  have im_lo : 20 / 401 ≤ im := by
    rw [him, div_le_div_iff₀ (by norm_num) S0]
    have h1 : 0 ≤ 20 * L0 - rc := by linarith
    have h2 : 0 ≤ 20 * rc - L0 := by linarith
    have := mul_nonneg h1 h2
    rw [hS]; nlinarith
  have im_l : 0.293 * l ≤ im := by
    have : (0.293 : ℝ) * l ≤ 20 / 401 := le_trans (mul_le_mul_of_nonneg_left l17 (by norm_num)) (by norm_num)
    exact this.trans im_lo
  set e0 : ℝ := im - 0.184 * l with he0
  have e0l : 0.109 * l ≤ e0 := by rw [he0]; linarith
  have e00 : 0 < e0 := lt_of_lt_of_le (by positivity) e0l
  set y : ℝ := max (|re - μ| - A) 0 with hy
  have y0 : 0 ≤ y := le_max_right _ _
  have gdef : g = y ^ 2 + (max (im - B) 0) ^ 2 := rfl
  have G : y ^ 2 + e0 ^ 2 ≤ g := by
    have h1 : e0 ≤ max (im - B) 0 := le_trans (by rw [he0]; linarith) (le_max_left _ _)
    have := pow_le_pow_left₀ e00.le h1 2
    rw [gdef]; linarith
  have g0 : 0 < g := lt_of_lt_of_le (by positivity) G
  -- `d(t) = S |t - zero|²`
  have den : ∀ t : ℝ, radialDen L0 rc t = S * ((t - re) ^ 2 + im ^ 2) := by
    intro t
    have S' := S0.ne'
    unfold radialDen
    rw [hre, him]
    field_simp
    rw [hS]
    ring
  have far : ∀ t : ℝ, |t - μ| ≤ l → radialDen L0 rc t ≤ 352 * (S * g) := by
    intro t ht
    have h1 : |t - re| ≤ y + 2.017 * l := by
      have h2 : |t - re| ≤ |t - μ| + |re - μ| := by
        have := abs_sub_le t μ re
        rwa [abs_sub_comm μ re] at this
      have h3 : |re - μ| - A ≤ y := le_max_left _ _
      linarith
    have h2 : (t - re) ^ 2 ≤ (y + 2.017 * l) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    set k : ℝ := 2.017 * l / e0 with hk
    have ke : k * e0 = 2.017 * l := by rw [hk, div_mul_cancel₀ _ e00.ne']
    have k0 : 0 ≤ k := by rw [hk]; exact div_nonneg (by positivity) e00.le
    have k1 : k ≤ 18.51 := by
      rw [hk, div_le_iff₀ e00]; linarith
    have cs : (y + 2.017 * l) ^ 2 ≤ (y ^ 2 + e0 ^ 2) * (1 + k ^ 2) := by
      rw [← ke]
      nlinarith [sq_nonneg (y * k - e0)]
    have h3 : (y ^ 2 + e0 ^ 2) * (1 + k ^ 2) ≤ g * 343.7 := by
      have : k ^ 2 ≤ 18.51 ^ 2 := pow_le_pow_left₀ k0 k1 2
      exact mul_le_mul G (le_trans (add_le_add le_rfl this) (by norm_num)) (by positivity) g0.le
    have h4 : im ≤ 2.689 * e0 := by rw [he0]; linarith
    have h5 : im ^ 2 ≤ 7.24 * g := by
      have i0 : 0 ≤ im := le_trans (by norm_num) im_lo
      have := pow_le_pow_left₀ i0 h4 2
      have e0g : e0 ^ 2 ≤ g := le_trans (le_add_of_nonneg_left (sq_nonneg y)) G
      have : (2.689 * e0) ^ 2 ≤ 7.24 * g := by
        rw [mul_pow]
        exact mul_le_mul (by norm_num) e0g (sq_nonneg _) (by norm_num)
      linarith
    have total : (t - re) ^ 2 + im ^ 2 ≤ 352 * g := by linarith
    rw [den]
    calc S * ((t - re) ^ 2 + im ^ 2) ≤ S * (352 * g) := mul_le_mul_of_nonneg_left total S0.le
      _ = 352 * (S * g) := by ring
  refine ⟨g0, far a ?_, far b ?_⟩
  · rw [abs_le, hμ, hl]; constructor <;> linarith
  · rw [abs_le, hμ, hl]; constructor <;> linarith

/-- The exact number of line 283 before rounding, `error / om_least`, on a cell of half width at most `0.17` with only
the factor `d(t)^(-kd)`: at most `7.16·10¹⁰`. The first ellipse is usable. -/
private lemma key (M : ArithModel) {L0 rc a b : ℝ} {kd n : ℕ} (L0lo : 10 ≤ L0) (L0hi : L0 ≤ 100) (rclo : 10 ≤ rc)
    (rchi : rc ≤ 200) (ab : a < b) (width : b - a ≤ 0.34) (kd4 : kd ≤ 4) (n8 : 8 ≤ n) :
    usableAt L0 rc 0 0 kd a b (rho0 M) ∧ 0 ≤ boundAt L0 rc 0 0 kd n a b (rho0 M) ∧
      ∀ e D : ℝ, 0 ≤ e → e ≤ (1 + 1 / 10 ^ 4) * boundAt L0 rc 0 0 kd n a b (rho0 M) →
        Near (max (radialDen L0 rc a) (radialDen L0 rc b)) D →
        0 ≤ e / (1 / (b ^ 0 * (1 - a) ^ 0 * D ^ kd)) ∧ e / (1 / (b ^ 0 * (1 - a) ^ 0 * D ^ kd)) ≤ 7.16e10 := by
  obtain ⟨ρlo, ρhi⟩ := rho0_near M
  set ρ := rho0 M with hρ
  have geo := den_le_gap (ρ := ρ) L0lo L0hi rclo rchi ab width ρlo ρhi
  set g := gapSq L0 rc ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2) with hg
  obtain ⟨g0, da, db⟩ := geo
  have use : usableAt L0 rc 0 0 kd a b ρ := ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ => g0⟩
  have ρ1 : 1 < ρ := by linarith
  refine ⟨use, boundAt_nonneg ρ1 use, fun e D e0 eb near => ?_⟩
  set S : ℝ := L0 ^ 2 + rc ^ 2 with hS
  have S0 : 0 < S := by
    have : 0 < L0 := by linarith
    positivity
  have SG : 0 < S * g := mul_pos S0 g0
  set τ : ℝ := 1 + 1 / 10 ^ 4 with hτ
  have τ0 : 0 < τ := by rw [hτ]; norm_num
  have dmax : max (radialDen L0 rc a) (radialDen L0 rc b) ≤ 352 * (S * g) := max_le da db
  have dpos : 0 < radialDen L0 rc a := by
    have L00 : 0 < L0 := by linarith
    have rc0 : 0 < rc := by linarith
    unfold radialDen
    by_cases h : a = 0
    · rw [h]; simp; positivity
    · have h1 : 0 < L0 ^ 2 * a ^ 2 := mul_pos (pow_pos L00 2) (by positivity)
      have h2 : 0 ≤ rc ^ 2 * (1 - a) ^ 2 := by positivity
      linarith
  have D0 : 0 < D := lt_of_lt_of_le (lt_of_lt_of_le dpos (le_max_left _ _)) near.1
  have Dle : D ≤ τ * 352 * (S * g) := by
    have := mul_le_mul_of_nonneg_left dmax τ0.le
    have h2 := near.2
    rw [← hτ] at h2
    linarith
  have val : e / (1 / (b ^ 0 * (1 - a) ^ 0 * D ^ kd)) = e * D ^ kd := by
    rw [pow_zero, pow_zero, one_mul, one_mul, div_div_eq_mul_div, div_one]
  rw [val]
  refine ⟨mul_nonneg e0 (pow_nonneg D0.le _), ?_⟩
  set K : ℝ := 4 / (ρ ^ n * (ρ - 1)) with hK
  have den0 : 0 < ρ ^ n * (ρ - 1) := mul_pos (pow_pos (by linarith) _) (by linarith)
  have K0 : 0 ≤ K := div_nonneg (by norm_num) den0.le
  have K1 : K ≤ 4.652 := by
    rw [hK, div_le_iff₀ den0]
    have p1 : (1.1999999 : ℝ) ^ 8 ≤ ρ ^ n :=
      (pow_le_pow_left₀ (by norm_num) ρlo 8).trans (pow_le_pow_right₀ ρ1.le n8)
    have p2 : (1.1999999 : ℝ) ^ 8 * 0.1999999 ≤ ρ ^ n * (ρ - 1) :=
      mul_le_mul p1 (by linarith) (by norm_num) (pow_nonneg (by linarith) _)
    have : (4 : ℝ) ≤ 4.652 * ((1.1999999 : ℝ) ^ 8 * 0.1999999) := by norm_num
    linarith
  have bnd : boundAt L0 rc 0 0 kd n a b ρ = K * (1 / (S * g)) ^ kd := by
    unfold boundAt radialMaj
    rw [← hg, ← hS, hK]
    simp only [pow_zero, div_one, one_mul]
    ring
  rw [bnd] at eb
  have Dk : D ^ kd ≤ (τ * 352 * (S * g)) ^ kd := pow_le_pow_left₀ D0.le Dle _
  have SGk : (S * g) ^ kd ≠ 0 := pow_ne_zero _ SG.ne'
  calc e * D ^ kd ≤ (τ * (K * (1 / (S * g)) ^ kd)) * (τ * 352 * (S * g)) ^ kd :=
        mul_le_mul eb Dk (pow_nonneg D0.le _)
          (mul_nonneg τ0.le (mul_nonneg K0 (pow_nonneg (div_nonneg zero_le_one SG.le) _)))
    _ = τ * K * (τ * 352) ^ kd := by
        rw [mul_pow (τ * 352), div_pow, one_pow]
        field_simp
    _ ≤ τ * 4.652 * (τ * 352) ^ 4 := by
        have h1 : (τ * 352) ^ kd ≤ (τ * 352) ^ 4 := pow_le_pow_right₀ (by rw [hτ]; norm_num) kd4
        exact mul_le_mul (mul_le_mul_of_nonneg_left K1 τ0.le) h1 (pow_nonneg (by positivity) _)
          (mul_nonneg τ0.le (by norm_num))
    _ ≤ 7.16e10 := by rw [hτ]; norm_num

/-- `float(x) * (1 + 2.0**-50)` for `x ≤ 7.162·10¹⁰`. -/
private lemma rounded (M : ArithModel) {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 7.162e10) {f : Float64Val}
    (hf : f ∈ float_nonneg z) (fin : f.IsFin) :
    (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))).IsFin ∧ (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))).val ≤ 7.2e10 := by
  have u0 : 0 ≤ u := u_nonneg
  have usmall : u ≤ 1 / 10 ^ 8 := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  have eta1 : etaMin ≤ 1 := by
    unfold etaMin
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have f0 : 0 ≤ f.val := hf.1.2 fin
  have close := hf.2 fin
  have fz : f.val ≤ 7.163e10 := by
    have h1 : max (2 * u * z) etaMin ≤ 2000 := by
      refine max_le ?_ (eta1.trans (by norm_num))
      have : 2 * u * z ≤ 2 * (1 / 10 ^ 8) * 7.162e10 :=
        mul_le_mul (by linarith) z1 z0 (by norm_num)
      exact this.trans (by norm_num)
    have := (abs_le.1 (close.trans h1)).2
    linarith
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fin
  change 0 ≤ v at f0
  change v ≤ 7.163e10 at fz
  have p8 : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
  have p8eq : lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8 := roundRNVal_eq_self M p8
  have e8 : (1 : ℝ) + 2 ^ (-50 : ℤ) = 1 + 8 * u := by
    rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  rw [p8eq, bounds.arb_tables.mul_rn_fin M hv p8]
  set w : ℝ := v * (1 + 2 ^ (-50 : ℤ)) with hw
  have w0 : 0 ≤ w := mul_nonneg f0 (by positivity)
  have w1 : w ≤ 7.164e10 := by
    have : v * (1 + 2 ^ (-50 : ℤ)) ≤ 7.163e10 * (1 + 8 * (1 / 10 ^ 8)) := by
      rw [e8]; exact mul_le_mul fz (by linarith) (by linarith) (by norm_num)
    exact this.trans (by norm_num)
  have wom : |w| ≤ omegaMax := by
    rw [abs_of_nonneg w0]
    exact le_omegaMax_of_le_two_zpow (w1.trans (le_trans (show (7.164e10 : ℝ) ≤ 2 ^ (40 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  obtain ⟨wfin, wval⟩ := Common.lit_val M wom
  refine ⟨wfin, ?_⟩
  have r := (abs_le.1 (abs_rn_sub_le M w)).2
  rw [abs_of_nonneg w0] at r
  have : u * w ≤ (1 / 10 ^ 8) * 7.164e10 := mul_le_mul usmall w1 w0 (by norm_num)
  rw [wval]
  linarith

/-! ### Every such number is at most `7.2·10¹⁰`, is a run of the program, and there is one -/

/-- With only the factor `d(t)^(-kd)`, `kd ≤ 4`, on a cell of half width at most `0.17`. -/
theorem signedError_le (M : ArithModel) {L0 rc a b : ℝ} {kd n : ℕ} (L0lo : 10 ≤ L0) (L0hi : L0 ≤ 100)
    (rclo : 10 ≤ rc) (rchi : rc ≤ 200) (ab : a < b) (width : b - a ≤ 0.34) (kd4 : kd ≤ 4) (n8 : 8 ≤ n)
    {E : Float64Val} (h : SignedError M a b 0 0 kd L0 rc n E) : E.IsFin ∧ E.val ≤ 7.2e10 := by
  unfold SignedError at h
  by_cases z : (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ kd = 0
  · rw [if_pos z] at h
    subst h
    exact ⟨trivial, show (0 : ℝ) ≤ 7.2e10 by norm_num⟩
  rw [if_neg z] at h
  obtain ⟨e, D, x, f, ⟨ρ, ρm, use, low⟩, least, Dn, xn, hf, fin, -, rfl⟩ := h
  obtain ⟨use0, -, bound⟩ := key M L0lo L0hi rclo rchi ab width kd4 n8
  have e0 : 0 ≤ e := (boundAt_nonneg (ellipses_gt_one M ρm) use).trans low
  have X := bound e D e0 (least _ (rho0_mem M) use0) Dn
  have x0 : 0 ≤ x := X.1.trans xn.1
  have x1 : x ≤ 7.162e10 := by
    have := mul_le_mul_of_nonneg_left X.2 (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 4 * 0 + 1 / 10 ^ 4 by norm_num)
    have h2 := xn.2
    have h3 : (1 + 1 / 10 ^ 4) * (7.16e10 : ℝ) ≤ 7.162e10 := by norm_num
    have h4 : (1 + 1 / 10 ^ 4) * (e / (1 / (b ^ 0 * (1 - a) ^ 0 * D ^ kd))) ≤ (1 + 1 / 10 ^ 4) * 7.16e10 :=
      mul_le_mul_of_nonneg_left X.2 (by norm_num)
    linarith
  exact rounded M x0 x1 hf fin

/-- There is such a number (L4 and L3 can hold together with the program). -/
theorem signedError_exists (M : ArithModel) {L0 rc a b : ℝ} {kd n : ℕ} (L0lo : 10 ≤ L0) (L0hi : L0 ≤ 100)
    (rclo : 10 ≤ rc) (rchi : rc ≤ 200) (ab : a < b) (width : b - a ≤ 0.34) (kd4 : kd ≤ 4) (n8 : 8 ≤ n) :
    ∃ E, SignedError M a b 0 0 kd L0 rc n E := by
  classical
  by_cases z : (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ kd = 0
  · exact ⟨float64Zero, by unfold SignedError; rw [if_pos z]⟩
  obtain ⟨use0, b0, bound⟩ := key M L0lo L0hi rclo rchi ab width kd4 n8
  -- the least bound of the list
  set s := (ELLIPSES M).toFinset.filter fun ρ => usableAt L0 rc 0 0 kd a b ρ with hs
  have s0 : rho0 M ∈ s := Finset.mem_filter.2 ⟨List.mem_toFinset.2 (rho0_mem M), use0⟩
  obtain ⟨ρ, ρs, least⟩ := Finset.exists_min_image s (boundAt L0 rc 0 0 kd n a b) ⟨_, s0⟩
  have ρm := Finset.mem_filter.1 ρs
  have ρl : ρ ∈ ELLIPSES M := List.mem_toFinset.1 ρm.1
  set e := boundAt L0 rc 0 0 kd n a b ρ with he
  have e0 : 0 ≤ e := boundAt_nonneg (ellipses_gt_one M ρl) ρm.2
  have up : ∀ ρ' ∈ ELLIPSES M, usableAt L0 rc 0 0 kd a b ρ' →
      e ≤ (1 + 1 / 10 ^ 4) * boundAt L0 rc 0 0 kd n a b ρ' := by
    intro ρ' h' use'
    have h1 := least ρ' (Finset.mem_filter.2 ⟨List.mem_toFinset.2 h', use'⟩)
    have h2 := boundAt_nonneg (n := n) (ellipses_gt_one M h') use'
    linarith
  set D := max (radialDen L0 rc a) (radialDen L0 rc b) with hD
  have D0 : 0 ≤ D := le_trans (by unfold radialDen; positivity) (le_max_left _ _)
  have Dn : Near D D := ⟨le_rfl, by linarith⟩
  have X := bound e D e0 (up _ (rho0_mem M) use0) Dn
  set x := e / (1 / (b ^ 0 * (1 - a) ^ 0 * D ^ kd)) with hx
  have xn : Near x x := ⟨le_rfl, by linarith [X.1]⟩
  have xom : |x| ≤ omegaMax := by
    rw [abs_of_nonneg X.1]
    exact le_omegaMax_of_le_two_zpow (X.2.trans (le_trans (show (7.16e10 : ℝ) ≤ 2 ^ (40 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  refine ⟨M.mul_rn (lit M x) (lit M (1 + 2 ^ (-50 : ℤ))), ?_⟩
  unfold SignedError
  rw [if_neg z]
  refine ⟨e, D, x, lit M x, ⟨ρ, ρl, ρm.2, le_rfl⟩, up, Dn, xn, lit_mem_float_nonneg M X.1,
    (Common.lit_val M xom).1, fun h => ?_, rfl⟩
  rw [h]
  exact roundRNVal_eq_self M isFloat64_zero

/-- Each such number is the second output of a run of `orbit.tables.radial_weights_on_cell`. -/
theorem signedError_is_run (M : ArithModel) (a b : ℝ) {N : ℕ} (y c : Fin N → ℝ) (kt ks kd : ℕ) {L0 rc : ℝ} {n : ℕ}
    (test : (kt = 0 ∨ 0 < a) ∧ (ks = 0 ∨ b ≠ 1)) {E : Float64Val}
    (h : SignedError M a b kt ks kd L0 rc n E) :
    ∃ col, (col, E) ∈ radial_weights_on_cell M a b y c kt ks kd L0 rc n true := by
  classical
  have column_some : ∀ x : ℝ, ∃ r, r ∈ column M x := fun x =>
    Prog.exists_bind (Arb.exists_of x) fun v _ => arb_to_ball.exists_result M v
  rw [radial_weights_on_cell_def]
  -- the polynomial of the call and the number `e`, then the number `E`
  have main : ∃ q : ℝ[X] × ℝ, q ∈ (if kt = 0 ∧ ks = 0 ∧ kd = 0 then (pure (1, 0) : Prog (ℝ[X] × ℝ)) else
        majorant_call M (radialOm L0 rc kt ks kd) a b n (RadialUsable L0 rc kt ks kd) (radialMaj L0 rc kt ks kd)) ∧
      E ∈ ((Prog.any fun D => radialDen L0 rc a ≤ D ∧ radialDen L0 rc b ≤ D : Prog ℝ) >>= fun D =>
        up_error M (q.2 / (1 / (b ^ kt * (1 - a) ^ ks * D ^ kd)))) := by
    unfold SignedError at h
    by_cases z : kt = 0 ∧ ks = 0 ∧ kd = 0
    · rw [if_pos z] at h
      subst h
      refine ⟨(1, 0), by rw [if_pos z]; exact rfl, max (radialDen L0 rc a) (radialDen L0 rc b),
        ⟨le_max_left _ _, le_max_right _ _⟩, 0, ⟨by rw [zero_div], fun _ => rfl⟩, float64Zero, ⟨?_, fun _ => rfl⟩, ?_⟩
      · have : float64Zero = lit M 0 := (roundRNVal_eq_self M isFloat64_zero).symm
        rw [this]; exact lit_mem_float_nonneg M le_rfl
      · have p8 : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
        have p8eq : lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8 := roundRNVal_eq_self M p8
        have m := bounds.arb_tables.mul_rn_fin M isFloat64_zero p8
        rw [zero_mul, show lit M 0 = float64Zero from roundRNVal_eq_self M isFloat64_zero] at m
        rw [p8eq]
        exact m.symm
    rw [if_neg z] at h
    obtain ⟨e, D, x, f, call, -, Dn, xn, hf, -, f0, rfl⟩ := h
    have inj : Set.InjOn (Polynomial.Chebyshev.node n) (Finset.range (n + 1) : Set ℕ) :=
      (Polynomial.Chebyshev.strictAntiOn_node n).injOn
    set P := Lagrange.interpolate (Finset.range (n + 1)) (Polynomial.Chebyshev.node n)
      (fun k => radialOm L0 rc kt ks kd ((a + b) / 2 + (b - a) / 2 * Polynomial.Chebyshev.node n k)) with hP
    have deg : P.natDegree ≤ n := by
      have h := Lagrange.degree_interpolate_le (r := fun k => radialOm L0 rc kt ks kd
        ((a + b) / 2 + (b - a) / 2 * Polynomial.Chebyshev.node n k)) inj
      rw [Finset.card_range, Nat.add_sub_cancel] at h
      exact natDegree_le_of_degree_le h
    refine ⟨(P, e), ?_, D, ?_, x, ⟨xn.1, fun h0 => ?_⟩, f, ⟨hf, f0⟩, rfl⟩
    · rw [if_neg z]
      refine ⟨⟨deg, fun k hk => ?_⟩, call⟩
      exact Lagrange.eval_interpolate_at_node _ inj (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    · exact ⟨(le_max_left _ _).trans Dn.1, (le_max_right _ _).trans Dn.1⟩
    · refine le_antisymm ?_ (h0.ge.trans xn.1)
      have := xn.2
      change e / (1 / (b ^ kt * (1 - a) ^ ks * D ^ kd)) = 0 at h0
      rwa [h0, mul_zero] at this
  obtain ⟨q, hq, hE⟩ := main
  obtain ⟨col, hcol⟩ := Prog.exists_each (f := fun i => column M (exactWeight a b y c (radialVol L0)
    (radialOm L0 rc kt ks kd) (inT a b q.1) (if (true : Bool) then 0 else q.2) i)) fun i => column_some _
  exact ⟨col, (), test, q, hq, col, hcol, E, hE, rfl⟩

/-- In `x` nothing is interpolated: with both exponents 0 the error is the exact number 0. -/
theorem angular_error_zero (M : ArithModel) (a b : ℝ) {N : ℕ} (y c : Fin N → ℝ) (n : ℕ) (signed : Bool)
    (col : Fin N → RealBall) (E : Float64Val)
    (out : (col, E) ∈ angular_weights_on_cell M a b y c 0 0 n signed) : E = float64Zero := by
  rw [angular_weights_on_cell_def] at out
  obtain ⟨_, _, out⟩ := out
  rw [if_pos ⟨rfl, rfl⟩] at out
  obtain ⟨col', _, out⟩ := out
  exact (Prod.mk.inj (Prog.mem_pure.1 out)).2

/-- **Section 2, the errors of the interpolated weights.** On every cell of class 0 of a tested grid, for an integrand
with `p_t ≥ -2`, `p_s ≥ 4`, `p_y, p_v ≥ 0` and `p_d ≤ 4` (the products of a row with a test field), the exponents of
lines 263-268 are `(0, 0, p_d)` in `t` and `(0, 0)` in `x`, and:

1. `e_x`: the second output of `angular_weights_on_cell` is the number `0`.
2. `e_t`: every second output of `radial_weights_on_cell` (signed) with the library near the exact numbers is finite
   and at most `7.2·10¹⁰`, and it is a second output of the program.
3. There is such an output.

`n` is `self.nw`, which is 8 or 16 on a cell of class 0 (16 in the passes L and N, `defect/defect.py:39-41`). -/
theorem interpolated_weights (M : ArithModel) (m : Meshes) (h : Tested m) {a b c d : ℝ}
    (cell_t : IsCell m.grid_t a b) (inner : m.cls a b = 0) (cell_x : IsCell m.fields_x c d)
    {L0 rc : ℝ} (L0lo : 10 ≤ L0) (L0hi : L0 ≤ 100) (rclo : 10 ≤ rc) (rchi : rc ≤ 200)
    {pt ps py pv : ℤ} {pd : ℕ} (hpt : -2 ≤ pt) (hps : 4 ≤ ps) (hpy : 0 ≤ py) (hpv : 0 ≤ pv) (hpd : pd ≤ 4)
    {n : ℕ} (n8 : 8 ≤ n) {N K : ℕ} (yt ct : Fin N → ℝ) (yx cx : Fin K → ℝ) :
    let kt := (-(pt + 2)).toNat
    let ks := (-(ps - 4)).toNat
    let ky := (-py).toNat
    let kv := (-pv).toNat
    (∀ col E, (col, E) ∈ angular_weights_on_cell M c d yx cx ky kv n true → E = float64Zero) ∧
    (∀ E, SignedError M a b kt ks pd L0 rc n E →
      (E.IsFin ∧ E.val ≤ 7.2e10) ∧ ∃ col, (col, E) ∈ radial_weights_on_cell M a b yt ct kt ks pd L0 rc n true) ∧
    (∃ E, SignedError M a b kt ks pd L0 rc n E) := by
  intro kt ks ky kv
  have kt0 : kt = 0 := by simp only [kt]; omega
  have ks0 : ks = 0 := by simp only [ks]; omega
  have ky0 : ky = 0 := by simp only [ky]; omega
  have kv0 : kv = 0 := by simp only [kv]; omega
  rw [kt0, ks0, ky0, kv0]
  -- the half width of the cell, from `nodes`
  have width : b - a ≤ 0.34 :=
    (nodes m h cell_t inner cell_x (yt := fun _ : Fin 1 => 1 / 2) (ct := fun _ => 1) (yx := fun _ : Fin 1 => 1 / 2)
      (cx := fun _ => 1) gaussRule01_one gaussRule01_one (by norm_num) (by norm_num) L0lo L0hi).1.2.2.1
  have ab := cell_t.2.2.1
  have b1 : b ≠ 1 := fun e => by
    have := h.last_class a b cell_t e
    omega
  refine ⟨fun col E out => angular_error_zero M c d yx cx n true col E out, fun E hE => ?_,
    signedError_exists M L0lo L0hi rclo rchi ab width hpd n8⟩
  exact ⟨signedError_le M L0lo L0hi rclo rchi ab width hpd n8 hE,
    signedError_is_run M a b yt ct 0 0 pd ⟨Or.inl rfl, Or.inl rfl⟩ hE⟩

/-- The hypotheses of `interpolated_weights` can all hold. -/
example (M : ArithModel) : ∃ E, SignedError M 0 0.2929 (-(-2 + 2 : ℤ)).toNat (-(4 - 4 : ℤ)).toNat 4 50 50 8 E :=
  (interpolated_weights M exampleMeshes exampleMeshes_tested exampleMeshes_cell_t (by norm_num [exampleMeshes])
    exampleMeshes_cell_x (L0 := 50) (rc := 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pt := -2) (ps := 4) (py := 0) (pv := 0) (pd := 4) le_rfl le_rfl le_rfl le_rfl le_rfl (n := 8) le_rfl
    (fun _ : Fin 1 => 1 / 2) (fun _ => 1) (fun _ : Fin 1 => 1 / 2) (fun _ => 1)).2.2

end Common.Lengths
