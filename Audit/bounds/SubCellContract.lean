import Audit.bounds.SubCellFields
import Audit.bounds.SubCellWsup
import Audit.bounds.SubCellRest

/-!
# `bounds/second_model_suprema.py`, `_sub_cell_suprema`: the claims, and the case that is not `single`

Page: `second_model_suprema.md`, section `_sub_cell_suprema`, "Concludes". **The full contract is
`_sub_cell_suprema.contract` in `SubCellFull.lean`.** Here: the statements of all outputs (`Concludes`, `LamClaim`,
`StrainClaim`, `SpeedClaim`, `UnscaledClaim`, `Ok`); (II) for each label; `omega_sup`, `gradomega_sup`,
`gradomega_nonmean_sup`, `g0`, `W_sup` where `single` is false (`partial_contract`); `V_plus`, `V_minus` without labels
(`noLabel_speed`). The other cases and outputs are in `SubCellSup.lean` to `SubCellUnscaled.lean`.

`ξ, η ∈ [-1, 1]` are the local variables of the sub-cell, `α1, α2` the two angles, `a h c ξ η` the exact amplitude
of component `c` of label `h` there, and `field D S p` is the part `p` of `Σ c_h Re(a_h e^{i(j1 α1 + l α2)})` over
the labels in `S`.

Hypotheses that stand for parts of the proof of the page that are not in Lean, with their suppliers:
`Step1` (page, step 1), `Step4` (page, (4.1) in step 4), `good`, `goodD` (page, step 6.2), `NoLoss`, `NoLossF`, `Kept`
(range monitor, test `check_suprema`, `:840`). The tests of the program: `zt.val ≥ 1`, `zx.val ≥ 1`, `fac ≥ 1`
(`require`, `:456`), `kappa` (`:415`).
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-! ## Statements of outputs proved in later files -/

/-- The symmetric part of the nine numbers of `∇W`, as a quadratic form on the unit vector `x`. -/
noncomputable def quad (w : EuclideanSpace ℝ (Fin (partSize 2))) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, x i * w ⟨3 * i.val + j.val, by
    have := i.isLt
    have := j.isLt
    change 3 * i.val + j.val < 9
    omega⟩ * x j

/-- `lam`: `≥ 0` and `≥` every value of the quadratic form of the field of `∇W`. -/
def LamClaim (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (lam : Float64Val) : Prop :=
  0 ≤ lam.val ∧ ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ, ∀ x : Fin 3 → ℝ,
    ∑ i, x i ^ 2 = 1 → quad (field D Finset.univ 2 (fun h c => a h c ξ η) α1 α2) x ≤ lam.val

/-- `strain_opnorm`. -/
def StrainClaim (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (op : Float64Val) : Prop :=
  ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ, ∀ x : Fin 3 → ℝ,
    ∑ i, x i ^ 2 = 1 → |quad (field D Finset.univ 2 (fun h c => a h c ξ η) α1 α2) x| ≤ op.val

/-- `V_plus` (`σ = -1`) and `V_minus` (`σ = 1`). `a'` is the reserve. -/
def SpeedClaim (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (σ : ℝ) (v : Float64Val) : Prop :=
  ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ, ∀ a' : ℝ, |a' - D.a.val| ≤ 100 * u * D.a.val →
    let t := (D.ta.val + D.tb.val) / 2 + (D.tb.val - D.ta.val) / 2 * ξ
    let θ := (D.ha.val + D.hb.val) / 2 + (D.hb.val - D.ha.val) / 2 * η
    let w := field D Finset.univ 0 (fun h c => a h c ξ η) α1 α2
    let frame : Fin 3 → ℝ := ![Real.sin θ / 2, σ * a' * Real.sin θ, Real.cos θ / 2]
    Real.sqrt (∑ i : Fin 3, (t * (1 - t) ^ 2 * w i + D.L0.val * t * frame i) ^ 2) ≤ v.val

/-- `gradomega_unscaled`: for `t0 = 0` the sum over the labels of the amplitudes of `∇ω` without
powers. `b h c ξ η` is the exact amplitude times `s³ / (L0² t)`. -/
def UnscaledClaim (b : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (g : Float64Val) : Prop :=
  D.t0.val = 0 → ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
    ∑ h, (weight D h).val * Real.sqrt (∑ i, ‖b h (comp 3 i) ξ η‖ ^ 2) ≤ g.val

/-! ## The branch without labels -/

private lemma quarter_val : (lit M (1 / 4)).val = 1 / 4 := by
  obtain ⟨-, v⟩ := lit_small M (x := 1 / 4) (by rw [abs_of_nonneg (by positivity)]; norm_num)
  rw [v, rn_of_unbounded M]; exact ⟨1, -2, by norm_num, by norm_num, by norm_num⟩

private lemma big_of {x : ℝ} (h : 1 / 10 ^ 8 ≤ x) : 1 / 10 ^ 300 ≤ x := tiny (le_trans (by norm_num) h)

private lemma pow_u (k : ℕ) (hk : k ≤ 10) : 1 - 10 * u ≤ (1 - u) ^ k := by
  refine le_trans ?_ (one_sub_u_pow_anti hk)
  have := bernoulli_one_sub_u 10
  push_cast at this; linarith

private lemma half_pow (k : ℕ) (hk : k ≤ 10) : (1 : ℝ) / 2 ≤ (1 - u) ^ k := by
  have h : (1 : ℝ) / 2 ≤ 1 - 10 * u := by
    have := u_le16
    norm_num at this ⊢; linarith
  exact h.trans (pow_u k hk)

/-- The sum `1/4 + a²` as the program forms it. -/
private lemma frame_sum (a0 : 0 ≤ D.a.val) (a7 : D.a.val ≤ 7) (aaf : (M.mul_rn D.a D.a).IsFin)
    (qf : (lit M (1 / 4)).IsFin) (sf : (M.add_rn (lit M (1 / 4)) (M.mul_rn D.a D.a)).IsFin) :
    (1 - u) ^ 3 * (1 / 4 + D.a.val * D.a.val) ≤ (M.add_rn (lit M (1 / 4)) (M.mul_rn D.a D.a)).val := by
  have u0 := u_pos
  have c0 := one_sub_u_nonneg
  have quarter := quarter_val M
  have aav := mul_rn_val M aaf
  set A := D.a.val with hA
  have aae := abs_rn_sub_le M (A * A)
  rw [← aav] at aae
  have A2 : 0 ≤ A * A := mul_nonneg a0 a0
  have aa0 : 0 ≤ (M.mul_rn D.a D.a).val := by rw [aav]; exact rn_nonneg M A2
  have eta : etaMin ≤ u / 8 := by
    refine le_trans ?_ (div_le_div_of_nonneg_left u0.le (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) ≤ 10 ^ 10))
    rw [etaMin_eq, u_eq]
    rw [le_div_iff₀ (by positivity)]
    have h : (10 : ℝ) ^ 10 ≤ 2 ^ (40 : ℤ) := by norm_num
    refine (mul_le_mul_of_nonneg_left h (zpow_nonneg zero_le_two _)).trans ?_
    rw [← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have X0 : 0 ≤ 1 / 4 + A * A := by positivity
  have h := rn_add_ge M (isFloat64Unbounded_val qf) (isFloat64Unbounded_val aaf) (by rw [quarter]; linarith)
  rw [← add_rn_val M sf, quarter] at h
  refine le_trans ?_ h
  rw [pow_succ', mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ c0
  have t := (abs_le.1 aae).1
  rw [abs_of_nonneg A2] at t
  have A49 : A * A ≤ 49 := by
    have := mul_le_mul a7 a7 a0 (by norm_num); linarith
  have uu : u * u ≤ u / 10 ^ 7 := by
    have h : u ≤ 1 / 10 ^ 7 := u_le16.trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left h u0.le).trans (le_of_eq (by ring))
  have p2 : (1 - u) ^ 2 = 1 - 2 * u + u * u := by ring
  have h1 : (1 - u) ^ 2 ≤ 1 - u - u / 2 := by rw [p2]; linarith
  have h2 := mul_le_mul_of_nonneg_right h1 X0
  refine h2.trans ?_
  have uA : 0 ≤ u * (A * A) := mul_nonneg u0.le A2
  have e : (1 - u - u / 2) * (1 / 4 + A * A) = 1 / 4 + A * A - u * (A * A) - u / 8 * 3 - u / 2 * (A * A) := by
    ring
  rw [e]
  linarith

/-- The root of the sum. -/
private lemma frame_root {X : ℝ} (X14 : 1 / 4 ≤ X) {s : Float64Val} (sl : (1 - u) ^ 3 * X ≤ s.val)
    (rf : (M.sqrt_rn s).IsFin) : (1 - u) ^ 3 * Real.sqrt X ≤ (M.sqrt_rn s).val := by
  have c0 := one_sub_u_nonneg
  have X0 : 0 ≤ X := le_trans (by norm_num) X14
  have sq2 : (1 - u) ^ 2 * Real.sqrt X ≤ Real.sqrt s.val := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ sl)
    rw [mul_pow, Real.sq_sqrt X0, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (one_sub_u_pow_anti (by norm_num)) X0
  have half : 1 / 2 ≤ Real.sqrt X := by
    refine Real.le_sqrt_of_sq_le ?_
    norm_num; linarith
  have big : 1 / 10 ^ 300 ≤ Real.sqrt s.val := by
    refine big_of (le_trans ?_ sq2)
    have h := mul_le_mul (half_pow 2 (by norm_num)) half (by norm_num) (one_sub_u_pow_nonneg 2)
    exact le_trans (by norm_num) h
  have rl := (rn_two M big).1
  rw [← sqrt_rn_val M rf] at rl
  refine le_trans ?_ rl
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left sq2 c0

/-- The three products of line 279. -/
private lemma frame_products {L t q : ℝ} (L1 : 10 ≤ L) (t1 : 250 / 10 ^ 9 ≤ t) (q1 : 1 / 2 ≤ q)
    {l tb r : Float64Val} (hl : l.val = L) (htb : tb.val = t) (rl : (1 - u) ^ 3 * q ≤ r.val)
    (f1 : (M.mul_rn l tb).IsFin) (f2 : (M.mul_rn (M.mul_rn l tb) r).IsFin)
    (f3 : (M.mul_rn (M.mul_rn (M.mul_rn l tb) r) (ru1 M)).IsFin) :
    (1 + 8000 * u) * (L * t * q) ≤ (M.mul_rn (M.mul_rn (M.mul_rn l tb) r) (ru1 M)).val := by
  have u0 := u_pos
  have c0 := one_sub_u_nonneg
  have L0 : 0 ≤ L := le_trans (by norm_num) L1
  have t0 : 0 ≤ t := le_trans (by positivity) t1
  have q0 : 0 ≤ q := le_trans (by norm_num) q1
  have Lt : 10 * (250 / 10 ^ 9) ≤ L * t := mul_le_mul L1 t1 (by positivity) L0
  have prod : 1 / 10 ^ 300 ≤ L * t := big_of (le_trans (by norm_num) Lt)
  have m1l := (rn_two M prod).1
  rw [← hl, ← htb, ← mul_rn_val M f1, hl, htb] at m1l
  set m1 := M.mul_rn l tb with hm1
  have m10 : 0 ≤ m1.val := le_trans (mul_nonneg c0 (mul_nonneg L0 t0)) m1l
  have prod2 : (1 - u) ^ 4 * (L * t * q) ≤ m1.val * r.val := by
    have h := mul_le_mul m1l rl (mul_nonneg (one_sub_u_pow_nonneg 3) q0) m10
    exact le_trans (le_of_eq (by ring)) h
  set Y := L * t * q with hY
  have Y1 : 1 / 10 ^ 7 ≤ Y := by
    have h := mul_le_mul Lt q1 (by norm_num) (mul_nonneg L0 t0)
    exact le_trans (by norm_num) h
  have Y0 : 0 ≤ Y := le_trans (by positivity) Y1
  have big2 : 1 / 10 ^ 300 ≤ m1.val * r.val := by
    refine big_of (le_trans ?_ prod2)
    have h := mul_le_mul (half_pow 4 (by norm_num)) Y1 (by positivity) (one_sub_u_pow_nonneg 4)
    exact le_trans (by norm_num) h
  have m2l := (rn_two M big2).1
  rw [← mul_rn_val M f2] at m2l
  set m2 := M.mul_rn m1 r with hm2
  obtain ⟨-, rlo, -⟩ := roundUp_ge M
  have ru1' : 1 ≤ (ru1 M).val := le_trans (by linarith) rlo
  have m2Y : (1 - u) ^ 5 * Y ≤ m2.val := by
    refine le_trans ?_ m2l
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left prod2 c0
  have m20 : 0 ≤ m2.val := le_trans (mul_nonneg (one_sub_u_pow_nonneg 5) Y0) m2Y
  have big3 : 1 / 10 ^ 300 ≤ m2.val * (ru1 M).val := by
    refine big_of (le_trans ?_ (le_mul_of_one_le_right m20 ru1'))
    refine le_trans ?_ m2Y
    have h := mul_le_mul (half_pow 5 (by norm_num)) Y1 (by positivity) (one_sub_u_pow_nonneg 5)
    exact le_trans (by norm_num) h
  have m3l := (rn_two M big3).1
  rw [← mul_rn_val M f3] at m3l
  refine le_trans ?_ m3l
  have h := mul_le_mul m2Y rlo (by positivity) m20
  have h2 := mul_le_mul_of_nonneg_left h c0
  refine le_trans ?_ h2
  have e : (1 - u) * ((1 - u) ^ 5 * Y * (1 + 9000 * u)) = ((1 - u) ^ 6 * (1 + 9000 * u)) * Y := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ Y0
  have k : (0 : ℝ) ≤ 1 + 9000 * u := by linarith
  have h3 := mul_le_mul_of_nonneg_right (pow_u 6 (by norm_num)) k
  refine le_trans ?_ h3
  have uu : u * u ≤ u / 10 ^ 7 := by
    have h : u ≤ 1 / 10 ^ 7 := u_le16.trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left h u0.le).trans (le_of_eq (by ring))
  have e2 : (1 - 10 * u) * (1 + 9000 * u) = 1 + 8990 * u - 90000 * (u * u) := by ring
  rw [e2]; linarith

/-- The exact size of the frame, with the reserve in `a`. -/
private lemma frame_exact {A a' θ : ℝ} (A0 : 0 ≤ A) (ha' : |a' - A| ≤ 100 * u * A) :
    Real.sqrt ((Real.sin θ / 2) ^ 2 + (a' * Real.sin θ) ^ 2 + (Real.cos θ / 2) ^ 2)
      ≤ (1 + 100 * u) * Real.sqrt (1 / 4 + A * A) := by
  have u0 := u_pos
  have a'b : |a'| ≤ (1 + 100 * u) * A := by
    have h := abs_sub_abs_le_abs_sub a' A
    rw [abs_of_nonneg A0] at h
    linarith
  have k0 : (0 : ℝ) ≤ 1 + 100 * u := by linarith
  rw [← Real.sqrt_sq k0, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have e : (Real.sin θ / 2) ^ 2 + (a' * Real.sin θ) ^ 2 + (Real.cos θ / 2) ^ 2
      = 1 / 4 + a' ^ 2 * Real.sin θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    linear_combination (1 / 4 : ℝ) * this
  rw [e]
  have s1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have a2 : a' ^ 2 ≤ ((1 + 100 * u) * A) ^ 2 := by
    rw [← sq_abs a']; exact pow_le_pow_left₀ (abs_nonneg _) a'b 2
  have h1 : a' ^ 2 * Real.sin θ ^ 2 ≤ ((1 + 100 * u) * A) ^ 2 :=
    (mul_le_of_le_one_right (sq_nonneg _) s1).trans a2
  have one : (1 : ℝ) ≤ (1 + 100 * u) ^ 2 := one_le_pow₀ (by linarith)
  have q := le_mul_of_one_le_left (show (0 : ℝ) ≤ 1 / 4 by norm_num) one
  have e2 : (1 + 100 * u) ^ 2 * (1 / 4 + A * A) = (1 + 100 * u) ^ 2 * (1 / 4) + ((1 + 100 * u) * A) ^ 2 := by
    ring
  rw [e2]; linarith

/-- The frame alone, with the reserve of the page and `7000 u` left. -/
theorem frame_speed_low (ok : SubCellOk M D) (L0f : D.L0.IsFin) (L01 : 10 ≤ D.L0.val) (L02 : D.L0.val ≤ 100)
    (af : D.a.IsFin) (a0 : 0 ≤ D.a.val) (a7 : D.a.val ≤ 7) (fin : (frameSpeed M D).IsFin)
    (t : ℝ) (ht : t ∈ Set.Icc D.ta.val D.tb.val) (θ a' : ℝ) (ha' : |a' - D.a.val| ≤ 100 * u * D.a.val) :
    (1 + 7000 * u) * (D.L0.val * t * Real.sqrt ((Real.sin θ / 2) ^ 2 + (a' * Real.sin θ) ^ 2 + (Real.cos θ / 2) ^ 2))
      ≤ (frameSpeed M D).val := by
  have u0 := u_pos
  have tbl : 250 / 10 ^ 9 ≤ D.tb.val := by
    have h1 := ok.wideT
    have h2 := ok.ta0
    have e : (250 : ℝ) / 10 ^ 9 = 2 * (125 / 10 ^ 9) := by norm_num
    linarith
  unfold frameSpeed at fin ⊢
  obtain ⟨f2, -⟩ := mul_rn_isFin_args M fin
  obtain ⟨f1, rf⟩ := mul_rn_isFin_args M f2
  have sf := (sqrt_rn_isFin_args M rf).1
  obtain ⟨qf, aaf⟩ := add_rn_isFin_args M sf
  have sl := frame_sum M D a0 a7 aaf qf sf
  have A2 : 0 ≤ D.a.val * D.a.val := mul_nonneg a0 a0
  have X14 : 1 / 4 ≤ 1 / 4 + D.a.val * D.a.val := by linarith
  have rl := frame_root M X14 sl rf
  have half : 1 / 2 ≤ Real.sqrt (1 / 4 + D.a.val * D.a.val) := by
    refine Real.le_sqrt_of_sq_le ?_
    norm_num; linarith
  have total := frame_products M L01 tbl half (l := D.L0) (tb := D.tb) rfl rfl rl f1 f2 fin
  refine le_trans ?_ total
  have L00 : 0 ≤ D.L0.val := le_trans (by norm_num) L01
  have tb0 : 0 ≤ D.tb.val := le_trans (by positivity) tbl
  have h1 : D.L0.val * t * Real.sqrt ((Real.sin θ / 2) ^ 2 + (a' * Real.sin θ) ^ 2 + (Real.cos θ / 2) ^ 2)
      ≤ D.L0.val * D.tb.val * ((1 + 100 * u) * Real.sqrt (1 / 4 + D.a.val * D.a.val)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left ht.2 L00) (frame_exact a0 ha') (Real.sqrt_nonneg _) (mul_nonneg L00 tb0)
  have Y0 : 0 ≤ D.L0.val * D.tb.val * Real.sqrt (1 / 4 + D.a.val * D.a.val) :=
    mul_nonneg (mul_nonneg L00 tb0) (Real.sqrt_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right (show (1 + 7000 * u) * (1 + 100 * u) ≤ 1 + 8000 * u by
    have := u_le16
    norm_num at this; nlinarith) Y0
  exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (le_trans (le_of_eq (by ring)) h2)

/-- The speeds of the branch without labels (lines 275-280), with the reserve of the page. -/
theorem noLabel_speed (ok : SubCellOk M D) (L0f : D.L0.IsFin) (L01 : 10 ≤ D.L0.val) (L02 : D.L0.val ≤ 100)
    (af : D.a.IsFin) (a0 : 0 ≤ D.a.val) (a7 : D.a.val ≤ 7) (fin : (frameSpeed M D).IsFin)
    (t : ℝ) (ht : t ∈ Set.Icc D.ta.val D.tb.val) (θ a' : ℝ) (ha' : |a' - D.a.val| ≤ 100 * u * D.a.val) :
    D.L0.val * t * Real.sqrt ((Real.sin θ / 2) ^ 2 + (a' * Real.sin θ) ^ 2 + (Real.cos θ / 2) ^ 2)
      ≤ (frameSpeed M D).val := by
  refine le_trans (le_mul_of_one_le_left ?_ ?_) (frame_speed_low M D ok L0f L01 L02 af a0 a7 fin t ht θ a' ha')
  · exact mul_nonneg (mul_nonneg (by linarith) (ok.ta0.trans ht.1)) (Real.sqrt_nonneg _)
  · have := u_pos; linarith

/-! ## How a field number is computed -/

variable {P : Proposals nh} {T : Tables} {C : Coefs nh nct ncx} {zt zx : Float64Val}
  {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
  {hn : Fin (nodeCount P.nx) → Float64Val} {L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)}
  {a : Fin nh → Fin 24 → ℝ → ℝ → ℂ}

/-- `r` is `field_bound` of the part `p` where `single` is false, for the field of the labels with `keep`. `S` is the
set of sampled labels, `J`, `Lm` the largest `|j1|`, `|l|` over it (the program's `j1max`, `largest_level`).
The second half of the lines are what the proof assumes about the values at the samples and the range monitor. -/
def FirstRun (czT : Fin (nodeCount P.nt) → Float64Val) (hn : Fin (nodeCount P.nx) → Float64Val)
    (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)) (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ)
    (zt zx : Float64Val) (S : Finset (Fin nh)) (J Lm : ℕ) (p : Fin 4) (keep : Fin nh → Prop) [DecidablePred keep]
    (r : Float64Val) : Prop :=
  ∃ (fac1 fac2 an a2 e0 e1 e2 out : Float64Val)
    (V dv : Sample (angleCount 24 J) (angleCount 10 Lm) (nodeCount P.nt) (nodeCount P.nx) →
      Fin (partSize p) → Float64Val),
    fac1 ∈ angFac M J (angleCount 24 J) ∧ fac2 ∈ angFac M Lm (angleCount 10 Lm) ∧
    (fac1.IsFin ∧ 1 ≤ fac1.val) ∧ (fac2.IsFin ∧ 1 ≤ fac2.val) ∧
    an ∈ peakRss M V ∧ a2 ∈ peakRss M dv ∧
    e0 ∈ weighted M D S (fun h => (L h).rndH p) ∧
    e1 ∈ weighted M D S (fun h => (L h).fTq p) ∧ e2 ∈ weighted M D S (fun h => (L h).fXq p) ∧
    out ∈ weighted M D Sᶜ (fun h => (L h).boundH p) ∧
    r = fieldFirst M zt zx fac1 fac2 an a2 e0 e1 e2 out ∧
    (∀ s i, Kept ((V s i).val * (V s i).val)) ∧ (∀ s i, Kept ((dv s i).val * (dv s i).val)) ∧
    (e0.IsFin → ∀ s, ‖(WithLp.toLp 2 fun i => (V s i).val : EuclideanSpace ℝ (Fin (partSize p)))
        - field D (S.filter keep) p (fun h c => a h c (yT M D czT s.2.2.1) (yH D hn s.2.2.2)) (angle s.1)
          (angle s.2.1)‖ ≤ 96 / 100 * e0.val) ∧
    (∃ F0 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin (partSize p)), e0.IsFin → ∀ s,
      ‖(WithLp.toLp 2 fun i => (dv s i).val : EuclideanSpace ℝ (Fin (partSize p)))
        - (field D (S.filter keep) p (fun h c => a h c (yT M D czT s.2.2.1) (yH D hn s.2.2.2)) (angle s.1)
              (angle s.2.1)
            - F0 (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1))‖ ≤ 96 / 100 * e0.val) ∧
    NoLossF M zt zx fac1 fac2 an a2 e0 e1 e2

lemma first_run_bound (H : Run M D P T C zt zx czT czX hn L a) (many : nh ≤ 1200) {S : Finset (Fin nh)}
    {J Lm : ℕ} (J2 : J ≤ 200) (L2 : Lm ≤ 100)
    (hJ : ∀ h ∈ S, ((D.beta h).1 - (D.beta h).2).natAbs ≤ J) (hLm : ∀ h ∈ S, (D.beta h).2.natAbs ≤ Lm)
    {p : Fin 4} {keep : Fin nh → Prop} [DecidablePred keep] {r : Float64Val}
    (run : FirstRun M D czT hn L a zt zx S J Lm p keep r) (fin : r.IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 4000 * u) * ‖field D (Finset.univ.filter keep) p (fun h c => a h c ξ η) α1 α2‖ ≤ r.val := by
  obtain ⟨fac1, fac2, an, a2, e0, e1, e2, out, V, dv, m1, m2, t1, t2, han, ha2, -, h1, h2, hout, e, kV, kD, good,
    goodD, nl⟩ := run
  have N1a : 2 * J < angleCount 24 J := by unfold angleCount; omega
  have N2a : 2 * Lm < angleCount 10 Lm := by unfold angleCount; omega
  have f1 : angleFactor J (angleCount 24 J) ≤ fac1.val :=
    angFac_low M (by unfold angleCount; omega) (by unfold angleCount; omega) (by unfold angleCount; omega) m1
      t1.1 t1.2
  have f2 : angleFactor Lm (angleCount 10 Lm) ≤ fac2.val :=
    angFac_low M (by unfold angleCount; omega) (by unfold angleCount; omega) (by unfold angleCount; omega) m2
      t2.1 t2.2
  have union : S.filter keep ∪ Sᶜ.filter keep = Finset.univ.filter keep := by
    rw [← Finset.filter_union, Finset.union_compl]
  rw [e] at fin ⊢
  rw [← union]
  exact field_first M D H many p S (S.filter keep) Sᶜ (Sᶜ.filter keep) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (Finset.disjoint_filter_filter disjoint_compl_right) J Lm
    (fun h hh => hJ h (Finset.mem_of_mem_filter h hh)) (fun h hh => hLm h (Finset.mem_of_mem_filter h hh))
    N1a N2a f1 f2 V dv han ha2 kV kD h1 h2 hout good goodD nl fin

/-- A `weighted` sum over no label is 0. -/
lemma weighted_empty {v : Fin nh → Float64Val} {g : Float64Val} (g0 : g ∈ weighted M D ∅ v) : g.val = 0 := by
  rcases g0 with tree | ⟨-, e⟩
  · obtain ⟨t, perm, -⟩ := tree
    have len := perm.length_eq
    rw [List.length_ofFn, Finset.card_empty, List.length_eq_zero_iff] at len
    have : ∀ t : NSOrbit.OutsideFactsV2.SumTree, t.leafVals ≠ [] := by
      intro t
      induction t with
      | leaf x => simp [NSOrbit.OutsideFactsV2.SumTree.leafVals]
      | add s t hs _ => simp [NSOrbit.OutsideFactsV2.SumTree.leafVals, hs]
    exact absurd len (this t)
  · rw [e]; rfl

/-! ## The partial contract -/

/-- The conclusions that are proved. -/
structure Concludes (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (boundH : Fin nh → Fin 4 → Float64Val) (q : Pot) : Prop where
  omega : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
    ‖field D Finset.univ 1 (fun h c => a h c ξ η) α1 α2‖ ≤ q.omega_sup.val
  gradomega : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
    ‖field D Finset.univ 3 (fun h c => a h c ξ η) α1 α2‖ ≤ q.gradomega_sup.val
  nonmean : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
    ‖field D (Finset.univ.filter fun h => D.beta h ≠ (0, 0)) 3 (fun h c => a h c ξ η) α1 α2‖
      ≤ q.gradomega_nonmean_sup.val
  g0 : ∀ h, D.beta h = (0, 0) → ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
    Real.sqrt (∑ i, ‖a h (comp 3 i) ξ η‖ ^ 2) ≤ q.g0.val
  g0_zero : (∀ h, D.beta h ≠ (0, 0)) → q.g0.val = 0
  w : q.W_sup.IsFin → ∀ t ∈ Set.Icc D.ta.val D.tb.val, ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
    ∀ α1 α2 : ℝ, t * (1 - t) * ‖field D Finset.univ 0 (fun h c => a h c ξ η) α1 α2‖ ≤ q.W_sup.val
  two : ∀ h p, (boundH h p).IsFin → ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
    Real.sqrt (∑ i, ‖a h (comp p i) ξ η‖ ^ 2) ≤ (boundH h p).val

end bounds.second_model_suprema.SubCell

namespace bounds.second_model_suprema

open SubCell

/-- **Partial contract of `_sub_cell_suprema`** for a sub-cell where `single` is false: outputs (II), (III) and
five of the ten arrays of (I). See the header for what is missing.
The tables `T` and the data `C` are not tied to `tables` and `coefs` here: no step of this proof needs it. Who proves
`Step1` or `Step4` has to assume `T ∈ tables M D` and `C ∈ coefs M D`. `SubCellExampleRun.lean` meets all hypotheses. -/
theorem _sub_cell_suprema.partial_contract (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)
    {P : Proposals nh} {T : Tables} {C : Coefs nh nct ncx} {zt zx : Float64Val}
    {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
    {hn : Fin (nodeCount P.nx) → Float64Val} {L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)}
    {a : Fin nh → Fin 24 → ℝ → ℝ → ℂ}
    (H : Run M D P T C zt zx czT czX hn L a)
    -- at most 1200 labels (`checks/clauses.py:862`), all distinct (`weights/tail.py:87`)
    (many : nh ≤ 1200) (distinct : Function.Injective D.beta)
    -- the sampled labels; `(0,0)` is never dropped (lines 439-448)
    (S : Finset (Fin nh)) (zero : ∀ h, D.beta h = (0, 0) → h ∈ S)
    (J Lm : ℕ) (J2 : J ≤ 200) (L2 : Lm ≤ 100)
    (hJ : ∀ h ∈ S, ((D.beta h).1 - (D.beta h).2).natAbs ≤ J) (hLm : ∀ h ∈ S, (D.beta h).2.natAbs ≤ Lm)
    (q : Pot)
    (omega : FirstRun M D czT hn L a zt zx S J Lm 1 (fun _ => True) q.omega_sup)
    (grad : FirstRun M D czT hn L a zt zx S J Lm 3 (fun _ => True) q.gradomega_sup)
    (nonmean : FirstRun M D czT hn L a zt zx S J Lm 3 (fun h => D.beta h ≠ (0, 0)) q.gradomega_nonmean_sup)
    -- `mean_at`, line 649: the sampled labels that are `(0,0)`
    (g0 : q.g0 ∈ weighted M D (S.filter fun h => D.beta h = (0, 0)) (fun h => (L h).boundH 3))
    (wsup : ∃ fb, FirstRun M D czT hn L a zt zx S J Lm 0 (fun _ => True) fb ∧
      q.W_sup = M.mul_rn fb (w1 M D.ta D.tb) ∧ Kept (fb.val * (w1 M D.ta D.tb).val))
    (ok : Ok q) :
    Concludes D a (fun h p => (L h).boundH p) q := by
  have u0 := u_pos
  obtain ⟨-, o1, o2, o3, o4, -, -⟩ := ok
  have drop : ∀ {x y : ℝ}, 0 ≤ x → (1 + 4000 * u) * x ≤ y → x ≤ y := fun x0 h =>
    (le_mul_of_one_le_left x0 (by linarith)).trans h
  have univ : (Finset.univ.filter fun _ : Fin nh => True) = Finset.univ := Finset.filter_true _
  have sampled : (S.filter fun h => D.beta h = (0, 0)) = Finset.univ.filter fun h => D.beta h = (0, 0) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun x => x.2, fun x => ⟨zero h x, x⟩⟩
  rw [sampled] at g0
  refine ⟨fun ξ hξ η hη α1 α2 => ?_, fun ξ hξ η hη α1 α2 => ?_, fun ξ hξ η hη α1 α2 => ?_, ?_, ?_, ?_, ?_⟩
  · have h := first_run_bound M D H many J2 L2 hJ hLm omega o1 ξ hξ η hη α1 α2
    rw [univ] at h
    exact drop (norm_nonneg _) h
  · have h := first_run_bound M D H many J2 L2 hJ hLm grad o2 ξ hξ η hη α1 α2
    rw [univ] at h
    exact drop (norm_nonneg _) h
  · exact drop (norm_nonneg _) (first_run_bound M D H many J2 L2 hJ hLm nonmean o3 ξ hξ η hη α1 α2)
  · intro h0 b0 ξ hξ η hη
    have one : (Finset.univ.filter fun h => D.beta h = (0, 0)) = {h0} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun e => distinct (e.trans b0.symm), fun e => e ▸ b0⟩
    rw [one] at g0
    exact g0_low M D H many b0 g0 o4 ξ hξ η hη
  · intro none
    have empty : (Finset.univ.filter fun h => D.beta h = (0, 0)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun h _ => none h
    rw [empty] at g0
    exact weighted_empty M D g0
  · intro wf t ht ξ hξ η hη α1 α2
    obtain ⟨fb, run, e, kept⟩ := wsup
    rw [e] at wf ⊢
    refine w_sup M D H.ok (fb := fb) (N := fun _ => ‖field D Finset.univ 0 (fun h c => a h c ξ η) α1 α2‖)
      (fun _ => norm_nonneg _) (fun fbf s _ => ?_) kept wf t ht
    have h := first_run_bound M D H many J2 L2 hJ hLm run fbf ξ hξ η hη α1 α2
    rwa [univ] at h
  · intro h p fin ξ hξ η hη
    have lb := label_bound M D H.ok (h := h) H.nt0 H.nt1 H.nx0 H.nx1 H.hzt H.hzx H.testT H.testX H.testK H.hct
      H.hcx H.hhn (H.hL h) (a h) (H.step1t h) (H.step1x h) (H.step4 h) (H.noloss h) p fin ξ hξ η hη
    exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)).trans lb

#print axioms _sub_cell_suprema.partial_contract
#print axioms SubCell.noLabel_speed

end bounds.second_model_suprema
