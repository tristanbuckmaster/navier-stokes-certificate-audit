import Audit.holds.SplinesEntry

/-!
# `holds/splines.py`: the two products and the bound of their rounding

Page: `splines.md`. Function here: `HoldSplines.columns`, the steps of lines 412-414, 422-426, 428-444 and 453.
The definitions and the statement are in `SplinesDefs.lean`; the bound of one entry is in `SplinesEntry.lean`.
The theorem gives conclusions 3 and 4 of the page.

Outside Lean (exact steps of the same function): the test that the box is a dyadic square, the choice of the pieces and of the
tables (`pieces`, in fractions, then one rounding for each entry; this is the hypothesis `tables`), the dictionary that is
returned, the conjugate entry of the mode `(-n, -l)`, and conclusions 1, 2 and 5 of the page. That a finite 32-bit
coefficient is given (`check_structure`) and that the arrays have at most `2^40` entries (memory) are hypotheses.

FAULT OF THE PAGE (conclusion 3). Without a lower bound on `h` it is false: when `h / sqrt((2a+1)(2b+1))` is below the
normal range, the weight `w` has an absolute error `2^-1075`, multiplied by a number of size `Λ^2`, and the bound of the page
is only linear in `Λ`. The statement therefore asks `2^-1000 ≤ h`. The certified data has `h ≥ 5/4`. This is checked
for the data, not by a line of this function. The statement also asks `h ≤ r2` (the outer radius is the inner one plus `h`)
and that no array is empty. The example of the fault is by hand, not in Lean.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)

namespace holds.splines

/-! ### The factor of line 440 -/

/-- `x` is finite and near `v`: `k` rounded steps. -/
def Between (a : Float64Val) (x : ℝ) (k : ℕ) : Prop := a.IsFin ∧ (1 - u) ^ k * x ≤ a.val ∧ a.val ≤ (1 + u) ^ k * x

lemma between_lit (M : ArithModel) {x : ℝ} (x1 : 1 ≤ x) (x2 : x ≤ (2 : ℝ) ^ (40 : ℤ)) : Between (lit M x) x 1 := by
  have x0 : 0 ≤ x := zero_le_one.trans x1
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) x1
  have big : |x| ≤ omegaMax := by
    rw [abs_of_nonneg x0]
    exact le_omegaMax_of_le_two_zpow (x2.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  obtain ⟨f, v⟩ := lit_val M big
  refine ⟨f, ?_, ?_⟩
  · rw [pow_one, v]; exact rn_ge_of_normal M normal
  · rw [pow_one, v]; exact rn_le_of_normal M normal

lemma between_mul (M : ArithModel) {a b : Float64Val} {x y : ℝ} {j k : ℕ} (ha : Between a x j) (hb : Between b y k)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (jk : j + k ≤ 10) (lo : (2 : ℝ) ^ (-1021 : ℤ) ≤ x * y)
    (hi : x * y ≤ (2 : ℝ) ^ (39 : ℤ)) : Between (M.mul_rn a b) (x * y) (j + k + 1) := by
  have u0 := u_nonneg
  have um := one_sub_u_nonneg
  have xy : 0 ≤ x * y := mul_nonneg x0 y0
  have low : (1 - u) ^ (j + k) * (x * y) ≤ a.val * b.val := by
    have h := mul_le_mul ha.2.1 hb.2.1 (mul_nonneg (pow_nonneg um k) y0)
      (le_trans (mul_nonneg (pow_nonneg um j) x0) ha.2.1)
    refine le_trans (le_of_eq ?_) h
    rw [pow_add]; ring
  have a0 : 0 ≤ a.val := le_trans (mul_nonneg (pow_nonneg um j) x0) ha.2.1
  have b0 : 0 ≤ b.val := le_trans (mul_nonneg (pow_nonneg um k) y0) hb.2.1
  have high : a.val * b.val ≤ (1 + u) ^ (j + k) * (x * y) := by
    have h := mul_le_mul ha.2.2 hb.2.2 b0 (mul_nonneg (pow_nonneg (by linarith only [u0]) j) x0)
    refine h.trans (le_of_eq ?_)
    rw [pow_add]; ring
  have half : (1 : ℝ) / 2 ≤ (1 - u) ^ (j + k) := by
    refine le_trans ?_ (pow_le_pow_of_le_one um one_sub_u_le_one jk)
    rw [u_eq]; norm_num
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val * b.val := by
    refine le_trans ?_ low
    have h := mul_le_mul half lo (zpow_pos two_pos _).le (pow_nonneg um _)
    refine le_trans (le_of_eq ?_) h
    rw [show (-1022 : ℤ) = -1021 - 1 by norm_num, zpow_sub_one₀ two_ne_zero, one_div, mul_comm]
  have big : |a.val * b.val| ≤ omegaMax := by
    rw [abs_of_nonneg (mul_nonneg a0 b0)]
    refine le_omegaMax_of_le_two_zpow (high.trans ?_)
    have h := mul_le_mul (pow_small (show j + k ≤ 100 by omega)) hi xy (by norm_num : (0 : ℝ) ≤ 101 / 100)
    refine h.trans (le_trans ?_ (zpow_le_zpow_right₀ one_le_two (show (40 : ℤ) ≤ 1023 by norm_num)))
    rw [show (40 : ℤ) = 39 + 1 by norm_num, zpow_add_one₀ two_ne_zero, mul_comm ((2 : ℝ) ^ (39 : ℤ))]
    exact mul_le_mul_of_nonneg_right (by norm_num) (zpow_pos two_pos _).le
  have f : (M.mul_rn a b).IsFin := by
    rw [mul_rn_finite M ha.1 hb.1, roundRNVal_isFin_iff]; exact abs_rn_le_omegaMax M big
  refine ⟨f, ?_, ?_⟩
  · rw [mul_rn_val M f, pow_succ']
    refine le_trans ?_ (rn_ge_of_normal M normal)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left low um
  · rw [mul_rn_val M f, pow_succ']
    refine (rn_le_of_normal M normal).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left high (by linarith only [u0])

lemma factor_bounds (M : ArithModel) {r2 : Float64Val} (rf : r2.IsFin) (rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ r2.val)
    (r2000 : r2.val ≤ 2000) {μ : ℕ} (μ12 : μ = 1 ∨ μ = 2) :
    NonNegOrInf (factor M r2 μ) ∧ (factor M r2 μ).val ≤ (2 : ℝ) ^ (18 : ℤ) ∧
      4 * Real.pi * r2.val * μ ≤ (1 - u) ^ 2 * (factor M r2 μ).val := by
  have u0 := u_nonneg
  have um := one_sub_u_nonneg
  have r0 : 0 < r2.val := lt_of_lt_of_le (zpow_pos two_pos _) rlo
  have π1 : 3 ≤ pi_double := by unfold pi_double; norm_num
  have π2 : pi_double ≤ 315 / 100 := by unfold pi_double; norm_num
  have πd : (1 - u) * Real.pi ≤ pi_double := by
    have h1 := mul_le_mul_of_nonneg_left Real.pi_lt_d20.le um
    refine h1.trans ?_
    unfold pi_double; rw [u_eq]; norm_num
  have μ1 : (1 : ℝ) ≤ (μ : ℝ) := by
    rcases μ12 with h | h <;> rw [h] <;> norm_num
  have μ2 : (μ : ℝ) ≤ 2 := by
    rcases μ12 with h | h <;> rw [h] <;> norm_num
  have t40 : (2000 : ℝ) ≤ (2 : ℝ) ^ (40 : ℤ) := by norm_num
  have l4 : Between (lit M 4) 4 1 := between_lit M (by norm_num) (le_trans (by norm_num) t40)
  have lπ : Between (lit M pi_double) pi_double 1 :=
    between_lit M (le_trans (by norm_num) π1) (π2.trans (le_trans (by norm_num) t40))
  have lμ : Between (lit M μ) μ 1 := between_lit M μ1 (μ2.trans (le_trans (by norm_num) t40))
  have l1001 : Between (lit M (1001 / 1000)) (1001 / 1000) 1 :=
    between_lit M (by norm_num) (le_trans (by norm_num) t40)
  have lr : Between r2 r2.val 0 := ⟨rf, by simp, by simp⟩
  have small : ∀ x : ℝ, x ≤ 2 ^ 39 → x ≤ (2 : ℝ) ^ (39 : ℤ) := fun x h => by
    rw [zpow_ofNat]; exact h
  have tiny1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have tinyr : (2 : ℝ) ^ (-1021 : ℤ) ≤ r2.val := le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) rlo
  have c1 : 1 ≤ 4 * pi_double := by linarith only [π1]
  have p1 : Between (M.mul_rn (lit M 4) (lit M pi_double)) (4 * pi_double) 3 :=
    between_mul M l4 lπ (by norm_num) (le_trans (by norm_num) π1) (by norm_num) (tiny1.trans c1)
      (small _ (le_trans (show 4 * pi_double ≤ 4 * (315 / 100) by linarith only [π2]) (by norm_num)))
  have p10 : 0 ≤ 4 * pi_double := zero_le_one.trans c1
  have rr : r2.val ≤ 4 * pi_double * r2.val := le_mul_of_one_le_left r0.le c1
  have B2 : 4 * pi_double * r2.val ≤ 4 * (315 / 100) * 2000 :=
    mul_le_mul (by linarith only [π2]) r2000 r0.le (by norm_num)
  have p2 : Between (M.mul_rn (M.mul_rn (lit M 4) (lit M pi_double)) r2) (4 * pi_double * r2.val) 4 :=
    between_mul M p1 lr p10 r0.le (by norm_num) (tinyr.trans rr) (small _ (B2.trans (by norm_num)))
  have p20 : 0 ≤ 4 * pi_double * r2.val := mul_nonneg p10 r0.le
  have μ0 : (0 : ℝ) ≤ μ := zero_le_one.trans μ1
  have B3 : 4 * pi_double * r2.val * μ ≤ 4 * (315 / 100) * 2000 * 2 := mul_le_mul B2 μ2 μ0 (by norm_num)
  have rμ : r2.val ≤ 4 * pi_double * r2.val * μ := rr.trans (le_mul_of_one_le_right p20 μ1)
  have p3 : Between (M.mul_rn (M.mul_rn (M.mul_rn (lit M 4) (lit M pi_double)) r2) (lit M μ))
      (4 * pi_double * r2.val * μ) 6 :=
    between_mul M p2 lμ p20 μ0 (by norm_num) (tinyr.trans rμ) (small _ (B3.trans (by norm_num)))
  have p30 : 0 ≤ 4 * pi_double * r2.val * μ := mul_nonneg p20 μ0
  have p4 : Between (factor M r2 μ) (4 * pi_double * r2.val * μ * (1001 / 1000)) 8 :=
    between_mul M p3 l1001 p30 (by norm_num) (by norm_num)
      (tinyr.trans (rμ.trans (le_mul_of_one_le_right p30 (by norm_num))))
      (small _ ((mul_le_mul_of_nonneg_right B3 (by norm_num)).trans (by norm_num)))
  have p40 : 0 ≤ 4 * pi_double * r2.val * μ * (1001 / 1000) := mul_nonneg p30 (by norm_num)
  have f0 : 0 ≤ (factor M r2 μ).val := le_trans (mul_nonneg (pow_nonneg um 8) p40) p4.2.1
  refine ⟨nonNegOrInf_of_fin p4.1 f0, ?_, ?_⟩
  · refine p4.2.2.trans ?_
    have h := mul_le_mul (pow_small (show 8 ≤ 100 by norm_num))
      (mul_le_mul_of_nonneg_right B3 (show (0 : ℝ) ≤ 1001 / 1000 by norm_num)) p40 (by norm_num)
    exact h.trans (by norm_num)
  · have h1 := mul_le_mul_of_nonneg_left p4.2.1 (sq_nonneg (1 - u))
    refine le_trans ?_ h1
    have k : 1 ≤ (1 - u) ^ 11 * (1001 / 1000) := by rw [u_eq]; norm_num
    have e : (1 - u) ^ 2 * ((1 - u) ^ 8 * (4 * pi_double * r2.val * μ * (1001 / 1000)))
        = (1 - u) ^ 10 * (1001 / 1000) * (4 * r2.val * μ) * pi_double := by ring
    rw [e]
    have c0 : 0 ≤ (1 - u) ^ 10 * (1001 / 1000) * (4 * r2.val * μ) :=
      mul_nonneg (mul_nonneg (pow_nonneg um 10) (by norm_num)) (mul_nonneg (mul_nonneg (by norm_num) r0.le) μ0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left πd c0)
    have e2 : (1 - u) ^ 10 * (1001 / 1000) * (4 * r2.val * μ) * ((1 - u) * Real.pi)
        = (1 - u) ^ 11 * (1001 / 1000) * (4 * Real.pi * r2.val * μ) := by ring
    rw [e2]
    exact le_mul_of_one_le_left (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) r0.le) μ0) k

/-! ### Sums and norms -/

lemma foldl_add_lower (M : ArithModel) : ∀ (l : List Float64Val) (a : Float64Val), NonNegOrInf a →
    (∀ v ∈ l, NonNegOrInf v) → NonNegOrInf (l.foldl M.add_rn a) ∧ ((l.foldl M.add_rn a).IsFin →
      a.IsFin ∧ (∀ v ∈ l, v.IsFin) ∧
      (1 - u) ^ l.length * (a.val + (l.map Float64Val.val).sum) ≤ (l.foldl M.add_rn a).val) := by
  intro l
  induction l with
  | nil => intro a ha _; exact ⟨ha, fun f => ⟨f, by simp, by simp⟩⟩
  | cons v l ih =>
    intro a ha hl
    have hv : NonNegOrInf v := hl v (by simp)
    have hl' : ∀ w ∈ l, NonNegOrInf w := fun w hw => hl w (by simp [hw])
    have hb := nonNegOrInf_add_rn M ha hv
    obtain ⟨nn, fin⟩ := ih (M.add_rn a v) hb hl'
    refine ⟨nn, fun f => ?_⟩
    obtain ⟨bf, lf, le⟩ := fin f
    obtain ⟨af, vf⟩ := add_rn_isFin_args M bf
    refine ⟨af, fun w hw => ?_, ?_⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact vf
      · exact lf w hw
    have step := Common.one_sub_mul_le_add_rn M bf (add_nonneg (ha.2 af) (hv.2 vf))
    have S0 : 0 ≤ (l.map Float64Val.val).sum := by
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact (hl' w hw).2 (lf w hw)
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
    refine le_trans ?_ le
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg one_sub_u_nonneg _)
    have h1 : (1 - u) * (l.map Float64Val.val).sum ≤ (l.map Float64Val.val).sum :=
      mul_le_of_le_one_left S0 one_sub_u_le_one
    have e : (1 - u) * (a.val + (v.val + (l.map Float64Val.val).sum))
        = (1 - u) * (a.val + v.val) + (1 - u) * (l.map Float64Val.val).sum := by ring
    rw [e]
    exact add_le_add step h1

noncomputable def l2 {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ := Real.sqrt (∑ i, f i ^ 2)

lemma l2_add_le {ι : Type} [Fintype ι] (f g : ι → ℝ) : l2 (fun i => f i + g i) ≤ l2 f + l2 g := by
  have e : ∀ f : ι → ℝ, l2 f = ‖(WithLp.toLp 2 f : EuclideanSpace ℝ ι)‖ := by
    intro f
    rw [EuclideanSpace.norm_eq]
    simp [l2, sq_abs]
  rw [e, e, e]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℝ ι) (WithLp.toLp 2 g)

lemma l2_mono {ι : Type} [Fintype ι] {f g : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : l2 f ≤ l2 g :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (h0 i) (h i) 2)

lemma l2_smul {ι : Type} [Fintype ι] {α : ℝ} (α0 : 0 ≤ α) (f : ι → ℝ) : l2 (fun i => α * f i) = α * l2 f := by
  unfold l2
  simp only [mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq α0]

lemma sqrt_add_le' {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), add_sq, Real.sq_sqrt a0,
    Real.sq_sqrt b0]
  have h : 0 ≤ 2 * Real.sqrt a * Real.sqrt b :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  linarith only [h]

/-! ### Two powers of ten (no large power is ever evaluated) -/

lemma ten59 : (10 : ℝ) ^ 59 ≤ 2 ^ 196 := by norm_num

lemma ten266 : (10 : ℝ) ^ 266 ≤ 2 ^ 884 := by
  have b : (10 : ℝ) ^ 30 ≤ 2 ^ 100 := by norm_num
  have e1 : (10 : ℝ) ^ 266 = (10 ^ 59) ^ 4 * 10 ^ 30 := by
    rw [show (266 : ℕ) = 59 * 4 + 30 by norm_num, pow_add, pow_mul]
  have e2 : ((2 : ℝ) ^ 196) ^ 4 * 2 ^ 100 = 2 ^ 884 := by
    rw [show (884 : ℕ) = 196 * 4 + 100 by norm_num, pow_add, pow_mul]
  rw [e1, ← e2]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) ten59 4) b (by positivity) (by positivity)

lemma ten300 : (10 : ℝ) ^ 300 ≤ 2 ^ 1015 := by
  have b : (10 : ℝ) ^ 5 ≤ 2 ^ 17 := by norm_num
  have e1 : (10 : ℝ) ^ 300 = (10 ^ 59) ^ 5 * 10 ^ 5 := by
    rw [show (300 : ℕ) = 59 * 5 + 5 by norm_num, pow_add, pow_mul]
  have e2 : ((2 : ℝ) ^ 196) ^ 5 * 2 ^ 17 = 2 ^ 997 := by
    rw [show (997 : ℕ) = 196 * 5 + 17 by norm_num, pow_add, pow_mul]
  rw [e1]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) ten59 5) b (by positivity) (by positivity)).trans ?_
  rw [e2]
  exact pow_le_pow_right₀ one_le_two (by norm_num)

/-- The last line of the theorem. -/
lemma last_sum {X Y Z E a b : ℝ} (h1 : X ≤ 962 / 1000 * Y + Z) (h2 : Y ≤ 1001 / 1000 * E + a) (h3 : Z ≤ b)
    (E0 : 0 ≤ E) (a0 : 0 ≤ a) : X ≤ 97 / 100 * E + b + a := by
  linarith only [h1, h2, h3, E0, a0]

/-! ## The theorem -/

/-- A result exists, for every input with tables of at least one column. -/
theorem HoldSplines.columns.exists_result (M : ArithModel) {m P K : ℕ} {Q : Fin K → ℕ} (hm : 0 < m)
    (nm : Fin K → ℤ) (μ : Fin K → ℕ) (h r2 : Float64Val) (E : (k : Fin K) → Fin (Q k) → Entry m P) :
    ∃ out, out ∈ HoldSplines.columns M nm μ h r2 E := by
  have dotex : ∀ a b : Fin m → Float64Val, ∃ r, r ∈ dot M a b := fun a b =>
    ⟨(NSOrbit.OutsideFactsV3.leftDotTree hm a b).evalRN M, NSOrbit.OutsideFactsV3.leftDotTree hm a b,
      by rw [NSOrbit.OutsideFactsV3.leftDotTree_leafPairs], rfl⟩
  have sw : ∀ (l : Fin m → Float64Val) (X : Fin m → Fin m → Float64Val) (r : Fin m → Float64Val),
      ∃ v, v ∈ sandwich M l X r := fun l X r => by
    unfold sandwich
    exact Prog.exists_bind (Prog.exists_each fun j => dotex _ _) fun A _ => dotex _ _
  unfold HoldSplines.columns
  refine Prog.exists_bind (Prog.exists_each fun k => Prog.exists_each fun q => ?_) fun out _ => ?_
  · unfold entry
    dsimp only
    refine Prog.exists_bind (Prog.exists_each fun l => sw _ _ _) fun re _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun l => sw _ _ _) fun im _ => ?_
    exact Prog.exists_bind (Prog.exists_each fun l => sw _ _ _) fun maj _ => Prog.exists_pure _
  · exact Prog.exists_bind (Prog.exists_each fun k => Assume.torch.exists_sum M _) fun s _ => Prog.exists_pure _

theorem HoldSplines.columns.contract : HoldSplines.columns.Contract := by
  intro M m P K Q nm μ h r2 E Ls Rs Λ _hm6 hm hP hnm μ12 Q0 hQ hf h0 h2000 rf hr r2000 hab Λ1 tables coefs res hres
  have u0 := u_nonneg
  have um := one_sub_u_nonneg
  have eta0 := etaMin_nonneg
  have Λ0 : 0 ≤ Λ := zero_le_one.trans Λ1
  have rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ r2.val := h0.trans hr
  have r0 : 0 ≤ r2.val := le_trans (zpow_pos two_pos _).le rlo
  unfold HoldSplines.columns at hres
  obtain ⟨out, hout, hres⟩ := Prog.mem_bind.1 hres
  obtain ⟨s, hs, hres⟩ := Prog.mem_bind.1 hres
  rw [Prog.mem_pure] at hres
  subst hres
  dsimp only
  have γex : IsFloat64 ((2 * (m : ℝ) + 28) * u) := by
    have e : (2 * (m : ℝ) + 28) * u = ((2 * (m : ℤ) + 28 : ℤ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
      rw [u_eq]; norm_num
    rw [e]
    refine isFloat64_dyadic ?_ (by norm_num) (by norm_num)
    rw [abs_of_nonneg (show 0 ≤ 2 * (m : ℤ) + 28 by omega)]
    exact le_trans (show 2 * (m : ℤ) + 28 ≤ 52 by omega) (by norm_num)
  obtain ⟨γf, γv⟩ := lit_val M γex.2
  rw [rn_of_isFloat64 M γex] at γv
  have fac := fun k => factor_bounds M rf rlo r2000 (μ12 k)
  have ent := fun k q => entry_bound M hm hP (hnm k) hf h0 h2000 γf γv (fac k).1 (E k q) (Ls k q) (Rs k q) Λ1
    (hab k q).1 (hab k q).2 (tables k q) (coefs k q) (Prog.mem_each.1 (Prog.mem_each.1 hout k) q)
  have sk := fun k => Assume.torch.sum_lower M (Prog.mem_each.1 hs k) (fun q => (ent k q).1)
  obtain ⟨nn, fin⟩ := foldl_add_lower M (List.ofFn s) float64Zero nonNegOrInf_zero fun v hv => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv; exact (sk k).1
  refine ⟨nn, fun ofin efin => ?_⟩
  obtain ⟨-, sfin, total⟩ := fin efin
  rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn, val_float64Zero, zero_add] at total
  have sf : ∀ k, (s k).IsFin := fun k => sfin _ (List.mem_ofFn.2 ⟨k, rfl⟩)
  have e2fin : ∀ k q, (out k q).2.IsFin := fun k q => ((sk k).2 (sf k)).1 q
  -- the counts
  have μ1 : ∀ k, 1 ≤ μ k := fun k => by rcases μ12 k with h | h <;> omega
  have Qle : ∀ k, Q k ≤ μ k * Q k := fun k => Nat.le_mul_of_pos_left (Q k) (μ1 k)
  have NQ : ∑ k, Q k ≤ 2 ^ 40 := (Finset.sum_le_sum fun k _ => Qle k).trans hQ
  have KN : K ≤ 2 ^ 40 := by
    have h1 : ∑ _k : Fin K, 1 ≤ ∑ k, Q k := Finset.sum_le_sum fun k _ => Q0 k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    exact h1.trans NQ
  have Qk : ∀ k, Q k ≤ 2 ^ 40 := fun k =>
    (Finset.single_le_sum (f := Q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans NQ
  have e0 : ∀ k q, 0 ≤ (out k q).2.val := fun k q => (ent k q).1.2 (e2fin k q)
  -- the sum of the shares
  obtain ⟨Se, hSe⟩ : ∃ x : ℝ, x = ∑ k, ∑ q, (out k q).2.val := ⟨_, rfl⟩
  have Se0 : 0 ≤ Se := by
    rw [hSe]; exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun q _ => e0 k q
  have chain : (1 - 1 / 4096) * Se ≤ ((List.ofFn s).foldl M.add_rn float64Zero).val := by
    obtain ⟨Nb, hNb⟩ : ∃ n : ℕ, n = 2 ^ 41 := ⟨_, rfl⟩
    have two : 2 ^ 40 + 2 ^ 40 = Nb := by rw [hNb]; norm_num
    have each : ∀ k, (1 - u) ^ Nb * ∑ q, (out k q).2.val ≤ (1 - u) ^ K * (s k).val := by
      intro k
      have le : K + (Q k - 1) ≤ Nb := (Nat.add_le_add KN ((Nat.sub_le _ _).trans (Qk k))).trans two.le
      have h1 : (1 - u) ^ Nb ≤ (1 - u) ^ K * (1 - u) ^ (Q k - 1) := by
        rw [← pow_add]; exact pow_le_pow_of_le_one um one_sub_u_le_one le
      refine (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun q _ => e0 k q)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((sk k).2 (sf k)).2 (pow_nonneg um K)
    have all : (1 - u) ^ Nb * Se ≤ ((List.ofFn s).foldl M.add_rn float64Zero).val := by
      rw [hSe, Finset.mul_sum]
      refine (Finset.sum_le_sum fun k _ => each k).trans ?_
      rw [← Finset.mul_sum]
      exact total
    have bern : 1 + (Nb : ℝ) * (-u) ≤ (1 + -u) ^ Nb :=
      one_add_mul_le_pow (by have h := u_lt_one; linarith only [h]) _
    have Nu : (Nb : ℝ) * u = 1 / 4096 := by
      have c : (Nb : ℝ) = 2 ^ 41 := by rw [hNb]; norm_num
      rw [c, u_eq]; norm_num
    have low : 1 - 1 / 4096 ≤ (1 - u) ^ Nb := by
      rw [sub_eq_add_neg 1 u]
      refine le_trans (le_of_eq ?_) bern
      rw [mul_neg, Nu, ← sub_eq_add_neg]
    exact (mul_le_mul_of_nonneg_right low Se0).trans all
  obtain ⟨err, herr⟩ : ∃ x : ℝ, x = ((List.ofFn s).foldl M.add_rn float64Zero).val := ⟨_, rfl⟩
  rw [← herr] at chain ⊢
  have err0 : 0 ≤ err := herr ▸ nn.2 efin
  have rootSe : Real.sqrt Se ≤ 1001 / 1000 * Real.sqrt err := by
    rw [Real.sqrt_le_left (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)), mul_pow, Real.sq_sqrt err0]
    have h1 : Se ≤ (1001 / 1000) ^ 2 * ((1 - 1 / 4096) * Se) := by
      rw [← mul_assoc]; exact le_mul_of_one_le_left Se0 (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left chain (by norm_num))
  -- the entries
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (2 : ℝ) ^ (138 : ℤ) * etaMin * Λ := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; exact mul_nonneg (mul_nonneg (zpow_pos two_pos _).le eta0) Λ0
  have G : ∀ p : (k : Fin K) × Fin (Q k), ∃ g : ℝ,
      ‖(out p.1 p.2).1.val - exact_entry (nm p.1) h.val (Ls p.1 p.2) (Rs p.1 p.2) (E p.1 p.2)‖
        ≤ 962 / 1000 * g + 16000000 * T ∧
      4 * Real.pi * r2.val * μ p.1 * g ^ 2 ≤ (out p.1 p.2).2.val + etaMin * 2 ^ 19 := by
    rintro ⟨k, q⟩
    obtain ⟨g, g1, g2⟩ := (ent k q).2 (ofin k q) (e2fin k q)
    refine ⟨g, by rw [hT]; exact g1, ?_⟩
    have fb := (fac k).2
    have h1 := mul_le_mul_of_nonneg_right fb.2 (sq_nonneg g)
    have h2 : etaMin * ((factor M r2 (μ k)).val + 1) ≤ etaMin * 2 ^ 19 := by
      refine mul_le_mul_of_nonneg_left ?_ eta0
      have c : (2 : ℝ) ^ (18 : ℤ) + 1 ≤ 2 ^ 19 := by norm_num
      exact (add_le_add fb.1 le_rfl).trans c
    have id : (1 - u) ^ 2 * (factor M r2 (μ k)).val * g ^ 2 = (1 - u) ^ 2 * g ^ 2 * (factor M r2 (μ k)).val := by ring
    change 4 * Real.pi * r2.val * (μ k : ℝ) * g ^ 2 ≤ (out k q).2.val + etaMin * 2 ^ 19
    linarith only [h1, h2, g2, id]
  choose g g1 g2 using G
  obtain ⟨c, hc⟩ : ∃ c : ((k : Fin K) × Fin (Q k)) → ℝ, ∀ p, c p = 4 * Real.pi * r2.val * μ p.1 :=
    ⟨_, fun _ => rfl⟩
  have c0 : ∀ p, 0 ≤ c p := fun p => by
    rw [hc]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) r0) (Nat.cast_nonneg _)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ((k : Fin K) × Fin (Q k)) → ℝ, ∀ p,
      Δ p = ‖(out p.1 p.2).1.val - exact_entry (nm p.1) h.val (Ls p.1 p.2) (Rs p.1 p.2) (E p.1 p.2)‖ :=
    ⟨_, fun _ => rfl⟩
  have lhs : Real.sqrt (4 * Real.pi * r2.val * ∑ k, (μ k : ℝ) * ∑ q,
        ‖(out k q).1.val - exact_entry (nm k) h.val (Ls k q) (Rs k q) (E k q)‖ ^ 2)
      = l2 (fun p => Real.sqrt (c p) * Δ p) := by
    unfold l2
    congr 1
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [mul_pow, Real.sq_sqrt (c0 _)]
    rw [show c ⟨k, q⟩ = 4 * Real.pi * r2.val * μ k from hc _,
      show Δ ⟨k, q⟩ = ‖(out k q).1.val - exact_entry (nm k) h.val (Ls k q) (Rs k q) (E k q)‖ from hΔ _]
    ring
  refine lhs.trans_le ?_
  have spl : l2 (fun p => Real.sqrt (c p) * Δ p)
      ≤ 962 / 1000 * l2 (fun p => Real.sqrt (c p) * g p) + 16000000 * T * l2 (fun p => Real.sqrt (c p)) := by
    have k1 : (0 : ℝ) ≤ 962 / 1000 := by norm_num
    have k2 : 0 ≤ 16000000 * T := mul_nonneg (by norm_num) T0
    rw [← l2_smul k1, ← l2_smul k2]
    refine le_trans (l2_mono (fun p => ?_) fun p => ?_) (l2_add_le _ _)
    · show 0 ≤ Real.sqrt (c p) * Δ p
      rw [hΔ]; exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    · show Real.sqrt (c p) * Δ p ≤ 962 / 1000 * (Real.sqrt (c p) * g p) + 16000000 * T * Real.sqrt (c p)
      have h1 := mul_le_mul_of_nonneg_left (g1 p) (Real.sqrt_nonneg (c p))
      rw [hΔ]
      refine h1.trans (le_of_eq ?_)
      ring
  have card : Fintype.card ((k : Fin K) × Fin (Q k)) = ∑ k, Q k := by simp
  have cardR : (Fintype.card ((k : Fin K) × Fin (Q k)) : ℝ) ≤ 2 ^ 40 := by
    rw [card]
    exact_mod_cast NQ
  have sumc : ∑ p, c p ≤ (160 * 2 ^ 20) ^ 2 := by
    have e : ∑ p, c p = 4 * Real.pi * r2.val * ((∑ k, μ k * Q k : ℕ) : ℝ) := by
      rw [Fintype.sum_sigma, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [show ∀ q : Fin (Q k), c ⟨k, q⟩ = 4 * Real.pi * r2.val * μ k from fun q => hc _]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring
    have hQR : ((∑ k, μ k * Q k : ℕ) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hQ
    rw [e]
    have h1 : 4 * Real.pi * r2.val ≤ 4 * (315 / 100) * 2000 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.pi_lt_d2.le.trans (by norm_num)) (by norm_num)) r2000 r0 (by norm_num)
    have h2 := mul_le_mul h1 hQR (Nat.cast_nonneg _) (by norm_num)
    exact h2.trans (by norm_num)
  have rootc : l2 (fun p => Real.sqrt (c p)) ≤ 160 * 2 ^ 20 := by
    unfold l2
    rw [Real.sqrt_le_left (by positivity)]
    refine le_trans (le_of_eq ?_) sumc
    exact Finset.sum_congr rfl fun p _ => Real.sq_sqrt (c0 p)
  have tail1 : Real.sqrt (Fintype.card ((k : Fin K) × Fin (Q k)) * (etaMin * 2 ^ 19)) ≤ 1 / 10 ^ 150 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right cardR (show 0 ≤ etaMin * 2 ^ 19 from mul_nonneg eta0 (by positivity))
    refine h1.trans ?_
    have e1 : (2 : ℝ) ^ 40 * (etaMin * 2 ^ 19) = (2 : ℝ) ^ (-1015 : ℤ) := by
      have e0 : (2 : ℝ) ^ 40 * (etaMin * 2 ^ 19) = etaMin * 2 ^ (59 : ℕ) := by ring
      rw [e0, etaMin_eq, ← zpow_natCast (2 : ℝ) 59, ← zpow_add₀ two_ne_zero]
      exact congrArg (fun n : ℤ => (2 : ℝ) ^ n) (by norm_num)
    have e2 : ((1 : ℝ) / 10 ^ 150) ^ 2 = 1 / 10 ^ 300 := by
      rw [show (300 : ℕ) = 150 * 2 by norm_num, pow_mul, div_pow, one_pow]
    rw [e1, e2, zpow_neg, zpow_ofNat, inv_eq_one_div]
    exact one_div_le_one_div_of_le (pow_pos (by norm_num) _) ten300
  have tail2 : 16000000 * T * (160 * 2 ^ 20) ≤ Λ / 10 ^ 266 := by
    have h1 : 16000000 * T * (160 * 2 ^ 20) ≤ T * 2 ^ (52 : ℕ) := by
      have k : (16000000 : ℝ) * (160 * 2 ^ 20) ≤ 2 ^ (52 : ℕ) := by norm_num
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left k T0)
    have e1 : T * 2 ^ (52 : ℕ) = Λ * (2 : ℝ) ^ (-884 : ℤ) := by
      have e0 : (2 : ℝ) ^ (138 : ℤ) * etaMin * 2 ^ (52 : ℕ) = (2 : ℝ) ^ (-884 : ℤ) := by
        rw [etaMin_eq, ← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
        exact congrArg (fun n : ℤ => (2 : ℝ) ^ n) (by norm_num)
      rw [hT, ← e0]; ring
    have e2 : (2 : ℝ) ^ (-884 : ℤ) ≤ 1 / 10 ^ 266 := by
      rw [zpow_neg, zpow_ofNat, inv_eq_one_div]
      exact one_div_le_one_div_of_le (pow_pos (by norm_num) _) ten266
    rw [e1] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left e2 Λ0).trans (le_of_eq ?_))
    rw [mul_one_div]
  have main : l2 (fun p => Real.sqrt (c p) * g p)
      ≤ Real.sqrt Se + Real.sqrt (Fintype.card ((k : Fin K) × Fin (Q k)) * (etaMin * 2 ^ 19)) := by
    refine le_trans ?_ (sqrt_add_le' Se0 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg eta0 (by positivity))))
    unfold l2
    refine Real.sqrt_le_sqrt ?_
    have each : ∀ p, (Real.sqrt (c p) * g p) ^ 2 ≤ (out p.1 p.2).2.val + etaMin * 2 ^ 19 := by
      intro p
      rw [mul_pow, Real.sq_sqrt (c0 p), hc]
      exact g2 p
    refine (Finset.sum_le_sum fun p _ => each p).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hSe, Fintype.sum_sigma]
  have t2 : 16000000 * T * l2 (fun p => Real.sqrt (c p)) ≤ Λ / 10 ^ 266 :=
    (mul_le_mul_of_nonneg_left rootc (mul_nonneg (by norm_num) T0)).trans tail2
  have t1 := main.trans (add_le_add rootSe tail1)
  have re0 : 0 ≤ Real.sqrt err := Real.sqrt_nonneg _
  have te0 : (0 : ℝ) ≤ 1 / 10 ^ 150 := div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
  exact last_sum spl t1 t2 re0 te0

/-- The hypotheses of `HoldSplines.columns.contract` can hold: one contribution with one entry, `p = 5`, one level,
`h = r2 = 1`, tables and coefficients 0, `Λ = 1`. -/
example : ∃ (m P K : ℕ) (Q : Fin K → ℕ) (nm : Fin K → ℤ) (μ : Fin K → ℕ) (h r2 : Float64Val)
    (E : (k : Fin K) → Fin (Q k) → Entry m P) (Ls Rs : (k : Fin K) → Fin (Q k) → Fin P → Fin m → ℝ) (Λ : ℝ),
    6 ≤ m ∧ m ≤ 12 ∧ P ≤ 21 ∧ (∀ k, (nm k).natAbs ≤ 1023) ∧ (∀ k, μ k = 1 ∨ μ k = 2) ∧ (∀ k, 0 < Q k) ∧
    ∑ k, μ k * Q k ≤ 2 ^ 40 ∧ h.IsFin ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ h.val ∧ h.val ≤ 2000 ∧ r2.IsFin ∧
    h.val ≤ r2.val ∧ r2.val ≤ 2000 ∧ (∀ k q, (E k q).a ≤ m ∧ (E k q).b ≤ m) ∧ 1 ≤ Λ ∧
    (∀ k q l i,
      (((E k q).L l i).IsFin ∧ |((E k q).L l i).val - Ls k q l i| ≤ u * |Ls k q l i| + (2 : ℝ) ^ (-1075 : ℤ) ∧
        |Ls k q l i| ≤ Λ) ∧
      (((E k q).R l i).IsFin ∧ |((E k q).R l i).val - Rs k q l i| ≤ u * |Rs k q l i| + (2 : ℝ) ^ (-1075 : ℤ) ∧
        |Rs k q l i| ≤ Λ)) ∧
    (∀ k q l i j c,
      (((E k q).coef l i j c).1.IsFin ∧ IsFloat32Unbounded ((E k q).coef l i j c).1.val ∧
        |((E k q).coef l i j c).1.val| ≤ 2 ^ (128 : ℤ)) ∧
      (((E k q).coef l i j c).2.IsFin ∧ IsFloat32Unbounded ((E k q).coef l i j c).2.val ∧
        |((E k q).coef l i j c).2.val| ≤ 2 ^ (128 : ℤ))) := by
  have z : float64Zero.val = 0 := val_float64Zero
  have o : float64One.val = 1 := rfl
  have z32 : float64Zero.IsFin ∧ IsFloat32Unbounded float64Zero.val ∧ |float64Zero.val| ≤ 2 ^ (128 : ℤ) :=
    ⟨isFin_float64Zero, ⟨0, 0, by norm_num, by norm_num, by rw [z]; simp⟩,
      by rw [z, abs_zero]; exact (zpow_pos two_pos _).le⟩
  have tab : float64Zero.IsFin ∧ |float64Zero.val - 0| ≤ u * |(0 : ℝ)| + (2 : ℝ) ^ (-1075 : ℤ) ∧ |(0 : ℝ)| ≤ 1 :=
    ⟨isFin_float64Zero, by rw [z, sub_zero, abs_zero, mul_zero, zero_add]; exact (zpow_pos two_pos _).le,
      by rw [abs_zero]; exact zero_le_one⟩
  refine ⟨6, 1, 1, fun _ => 1, fun _ => 0, fun _ => 1, float64One, float64One,
    fun _ _ => ⟨fun _ _ => float64Zero, fun _ _ => float64Zero, fun _ _ _ _ => (float64Zero, float64Zero),
      .plain 0, 0, 0⟩, fun _ _ _ _ => 0, fun _ _ _ _ => 0, 1,
    le_rfl, by norm_num, by norm_num, fun _ => by simp, fun _ => Or.inl rfl, fun _ => Nat.one_pos,
    by norm_num, trivial, ?_, by rw [o]; norm_num, trivial, le_rfl, by rw [o]; norm_num,
    fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, le_rfl, fun _ _ _ _ => ⟨tab, tab⟩, fun _ _ _ _ _ _ => ⟨z32, z32⟩⟩
  rw [o]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)


end holds.splines

#print axioms holds.splines.HoldSplines.columns.contract
#print axioms holds.splines.HoldSplines.columns.exists_result
