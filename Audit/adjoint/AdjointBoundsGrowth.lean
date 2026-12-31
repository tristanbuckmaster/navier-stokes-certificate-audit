import Audit.adjoint.AdjointBoundsHardyProof

/-!
# `adjoint/adjoint_defect.py`: the column GROWTH of `cell_bounds` (lines 498-502)

Page: `adjoint_defect.md`, section `cell_bounds`, row GROWTH of the table, Why (g).

`cell_bounds.growth.contract`: from the balls of the amplitudes of an adjoint, the column GROWTH bounds the weighted
sum of the squares of the exact modes `w_h zeta_h`.

Model. As in `AdjointBoundsHardy.lean`. An entry of an array that no key is written to is 0.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts

/-! ### GROWTH -/

/-- Lines 498-502. `col` puts the adjoint keys among the rows; `w k = h_1 - h_2`, held exactly; `zm`, `zr` are the
slots 0, 3, 6 of the amplitudes of one adjoint. -/
noncomputable def cell_bounds.growth (M : ArithModel) {N Ka K : ℕ} (col : Fin Ka → Fin K) (w : Fin Ka → ℤ)
    (x q : Fin N → Float64Val) (zm : Fin 3 → Fin N → Fin Ka → ComplexF)
    (zr : Fin 3 → Fin N → Fin Ka → Float64Val) (hw : Fin 3 → Fin K → Float64Val) (weight : Fin N → Float64Val) :
    Prog Float64Val := do
  let mo ← Prog.each fun i => Prog.each fun n => Prog.each fun k => torch_modulus (zm i n k)
  let G := fun i n => Function.extend col (fun k => cell_bounds.rmul M (lit M (w k : ℝ)) (zm i n k))
    fun _ => (float64Zero, float64Zero)
  let R := fun i n => Function.extend col (fun k => M.mul_rn
    (M.add_rn (zr i n k) (M.mul_rn (lit M (2 * u)) (mo i n k))) (lit M (|w k| : ℤ))) fun _ => float64Zero
  let t ← cell_bounds.hardy M x q G R (fun _ => false) (fun _ _ _ => (float64Zero, float64Zero))
    (fun _ _ _ => float64Zero) hw weight
  pure (M.add_rn float64Zero t)

/-- With at most `10^4` nodes and 80401 rows, `|w| <= 400`, coordinates with error `2 u`, the exact amplitudes `z` in
the balls, and held mode weights and node weights as for `hardy`: the returned number bounds (`E ≲ S`) the sum over
nodes and adjoint keys of the weight times the form of the exact modes `w z`. -/
def cell_bounds.growth.Contract : Prop :=
  ∀ (M : ArithModel) (N Ka K : ℕ) (col : Fin Ka → Fin K) (w : Fin Ka → ℤ) (x q : Fin N → Float64Val)
    (zm : Fin 3 → Fin N → Fin Ka → ComplexF) (zr : Fin 3 → Fin N → Fin Ka → Float64Val)
    (hw : Fin 3 → Fin K → Float64Val) (weight : Fin N → Float64Val) (xe qe W : Fin N → ℝ)
    (z : Fin 3 → Fin N → Fin Ka → ℂ) (h : Fin 3 → Fin K → ℝ),
    N ≤ 10 ^ 4 → K ≤ 80401 → Function.Injective col → (∀ k, |w k| ≤ 400) →
    (∀ n, (x n).IsFin ∧ |xe n| ≤ 1 ∧ |(x n).val - xe n| ≤ 2 * u * |xe n|) →
    (∀ n, (q n).IsFin ∧ 0 ≤ qe n ∧ qe n ≤ 1 ∧ |(q n).val - qe n| ≤ 2 * u * qe n) →
    (∀ i n k, NonNegOrInf (zr i n k) ∧ ((zm i n k).IsFin → (zr i n k).IsFin →
      ‖z i n k - (zm i n k).val‖ ≤ (zr i n k).val)) →
    (∀ c r, NonNegOrInf (hw c r) ∧ 0 ≤ h c r ∧ h c r ≤ 8 ∧ ((hw c r).IsFin → (1 - u) * h c r ≤ (hw c r).val)) →
    (∀ n, 0 ≤ W n ∧ W n ≤ 102 / 100 * 10 ^ 88 ∧ NonNegOrInf (weight n) ∧
      ((weight n).IsFin → (1 - u) ^ 5 * W n ≤ (weight n).val)) →
    ∀ S ∈ cell_bounds.growth M col w x q zm zr hw weight,
      cell_bounds.Below (∑ n, W n * ∑ k, cell_bounds.form (qe n) (fun c => h c (col k))
        (cell_bounds.Cart (xe n) (qe n) (fun i => (w k : ℂ) * z i n k) 0)) S

namespace cell_bounds

/-- An integer of size at most 400 is held exactly. -/
lemma int_lit (M : ArithModel) {m : ℤ} (hm : |m| ≤ 400) : (lit M (m : ℝ)).IsFin ∧ (lit M (m : ℝ)).val = m := by
  unfold lit
  rw [roundRNVal_eq_self M (isFloat64_int (hm.trans (by norm_num)))]
  exact ⟨trivial, rfl⟩

lemma val_zero_pair : ComplexF.val (float64Zero, float64Zero) = 0 := Complex.ext rfl rfl

/-- The ball of one entry `w z` as the program builds it. -/
lemma scaled_ball (M : ArithModel) {w : ℤ} (hw : |w| ≤ 400) {zm : ComplexF} {zr mo : Float64Val} {z : ℂ}
    (hzr : NonNegOrInf zr) (ball : zm.IsFin → zr.IsFin → ‖z - zm.val‖ ≤ zr.val) (hmo : mo ∈ torch_modulus zm) :
    NonNegOrInf (M.mul_rn (M.add_rn zr (M.mul_rn (lit M (2 * u)) mo)) (lit M (|w| : ℤ))) ∧
    ((cell_bounds.rmul M (lit M (w : ℝ)) zm).IsFin →
      (M.mul_rn (M.add_rn zr (M.mul_rn (lit M (2 * u)) mo)) (lit M (|w| : ℤ))).IsFin →
      ‖(w : ℂ) * z - (cell_bounds.rmul M (lit M (w : ℝ)) zm).val‖ ≤
        (1 + 8 * u) * (M.mul_rn (M.add_rn zr (M.mul_rn (lit M (2 * u)) mo)) (lit M (|w| : ℤ))).val +
          1000 * etaMin) := by
  have un := u_nonneg
  have uu : u ≤ 1 / 1000 := u_le.trans (by norm_num)
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have eta := etaMin_nonneg
  have wv := int_lit M hw
  have aw : |(|w| : ℤ)| ≤ 400 := by rwa [abs_abs]
  have av := int_lit M aw
  have l2 := lit_small M (x := 2 * u) (by linarith only [un]) (by linarith only [uu])
  set a := lit M ((|w| : ℤ) : ℝ) with ha
  set two := lit M (2 * u) with htwo
  set p := M.mul_rn two mo with hp
  set s := M.add_rn zr p with hs
  set R := M.mul_rn s a with hR
  have A0 : (0 : ℝ) ≤ a.val := by rw [av.2]; exact_mod_cast abs_nonneg w
  have an : NonNegOrInf a := nonNegOrInf_of_fin av.1 A0
  have pn : NonNegOrInf p := nonNegOrInf_mul_rn M l2.2.2 hmo.1
  have sn : NonNegOrInf s := nonNegOrInf_add_rn M hzr pn
  have Rn : NonNegOrInf R := nonNegOrInf_mul_rn M sn an
  refine ⟨Rn, fun Gf Rf => ?_⟩
  obtain ⟨-, zf, ge⟩ := rmul_err M Gf
  obtain ⟨sf, -⟩ := mul_rn_isFin_args M Rf
  obtain ⟨zrf, pf⟩ := add_rn_isFin_args M sf
  obtain ⟨-, mof⟩ := mul_rn_isFin_args M pf
  obtain ⟨-, m0, hmod, -⟩ := modulus_facts hmo mof
  have zr0 : 0 ≤ zr.val := hzr.2 zrf
  have p0 : 0 ≤ p.val := pn.2 pf
  have s0 : 0 ≤ s.val := sn.2 sf
  set aa : ℝ := |(w : ℝ)| with haa
  have aa0 : 0 ≤ aa := abs_nonneg _
  have aa4 : aa ≤ 400 := by rw [haa]; exact_mod_cast hw
  have aval : a.val = aa := by rw [av.2, haa, Int.cast_abs]
  -- the error of the middle
  have nw : ∀ y : ℂ, ‖((w : ℝ) : ℂ) * y‖ = aa * ‖y‖ := fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, haa]
  have err : ‖(w : ℂ) * z - (cell_bounds.rmul M (lit M (w : ℝ)) zm).val‖ ≤
      aa * zr.val + u * (aa * ‖zm.val‖) + etaMin := by
    rw [wv.2] at ge
    have cast : (w : ℂ) = ((w : ℝ) : ℂ) := (Complex.ofReal_intCast w).symm
    rw [cast]
    have tri := norm_sub_le_norm_sub_add_norm_sub (((w : ℝ) : ℂ) * z) (((w : ℝ) : ℂ) * zm.val)
      (cell_bounds.rmul M (lit M (w : ℝ)) zm).val
    rw [← mul_sub, nw, norm_sub_rev (((w : ℝ) : ℂ) * zm.val)] at tri
    rw [nw] at ge
    have h1 := mul_le_mul_of_nonneg_left (ball zf zrf) aa0
    linarith only [tri, ge, h1]
  -- the radius
  have twolow : (1 - u) * (2 * u) ≤ two.val := by
    rw [l2.2.1]
    refine rn_ge_of_normal M (small_normal (le_trans (show (1 : ℝ) / 10 ^ 200 ≤ 2 * (1 / 10 ^ 18) by norm_num) ?_))
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    unfold u; norm_num
  have two0 : 0 ≤ two.val := le_trans (mul_nonneg c0 (by linarith only [un])) twolow
  have pv : p.val = M.rn (two.val * mo.val) := mul_rn_val M pf
  have plow := rn_ge M (mul_nonneg two0 m0)
  rw [← pv] at plow
  have slow : (1 - u) * (zr.val + p.val) ≤ s.val := one_sub_mul_le_add_rn M sf (add_nonneg zr0 p0)
  have Rv : R.val = M.rn (s.val * a.val) := mul_rn_val M Rf
  have Rlow := rn_ge M (mul_nonneg s0 A0)
  rw [← Rv, aval] at Rlow
  have low : (1 - u) ^ 4 * (aa * (zr.val + 2 * u * mo.val)) - aa * (etaMin / 2) - etaMin / 2 ≤ R.val := by
    have h1 := mul_le_mul_of_nonneg_right twolow m0
    have h2 := mul_le_mul_of_nonneg_left h1 c0
    have h3 : (1 - u) ^ 2 * (2 * u * mo.val) - etaMin / 2 ≤ p.val := by
      have e : (1 - u) * ((1 - u) * (2 * u) * mo.val) = (1 - u) ^ 2 * (2 * u * mo.val) := by ring
      linarith only [h2, e, plow]
    have h4 : (1 - u) ^ 3 * (zr.val + 2 * u * mo.val) - etaMin / 2 ≤ s.val := by
      have k := mul_le_mul_of_nonneg_left (show zr.val + ((1 - u) ^ 2 * (2 * u * mo.val) - etaMin / 2) ≤
        zr.val + p.val by linarith only [h3]) c0
      have k2 : (1 - u) ^ 3 * zr.val ≤ (1 - u) * zr.val :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one c0 c1 (by norm_num)) zr0
      have k3 : (1 - u) * (etaMin / 2) ≤ etaMin / 2 := mul_le_of_le_one_left (by linarith only [eta]) c1
      have e : (1 - u) * (zr.val + ((1 - u) ^ 2 * (2 * u * mo.val) - etaMin / 2)) =
          (1 - u) * zr.val + (1 - u) ^ 3 * (2 * u * mo.val) - (1 - u) * (etaMin / 2) := by ring
      have e2 : (1 - u) ^ 3 * (zr.val + 2 * u * mo.val) =
          (1 - u) ^ 3 * zr.val + (1 - u) ^ 3 * (2 * u * mo.val) := by ring
      linarith only [k, k2, k3, e, e2, slow]
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 aa0) c0
    have k4 : (1 - u) * (aa * (etaMin / 2)) ≤ aa * (etaMin / 2) :=
      mul_le_of_le_one_left (mul_nonneg aa0 (by linarith only [eta])) c1
    have e : (1 - u) * (((1 - u) ^ 3 * (zr.val + 2 * u * mo.val) - etaMin / 2) * aa) =
        (1 - u) ^ 4 * (aa * (zr.val + 2 * u * mo.val)) - (1 - u) * (aa * (etaMin / 2)) := by ring
    linarith only [h5, e, k4, Rlow]
  set Y := aa * (zr.val + 2 * u * mo.val) with hY
  have um : 0 ≤ 2 * u * mo.val := mul_nonneg (by linarith only [un]) m0
  have Y0 : 0 ≤ Y := mul_nonneg aa0 (add_nonneg zr0 um)
  have up : Y ≤ (1 + 8 * u) * ((1 - u) ^ 4 * Y) := by
    have b : 1 - 4 * u ≤ (1 - u) ^ 4 := by
      have := bernoulli_one_sub_u 4
      push_cast at this
      exact this
    have k : 1 ≤ (1 + 8 * u) * (1 - u) ^ 4 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 1 + 8 * u by linarith only [un]))
      have e : (1 + 8 * u) * (1 - 4 * u) = 1 + u * (4 - 32 * u) := by ring
      rw [e]
      exact le_add_of_nonneg_right (mul_nonneg un (by linarith only [uu]))
    have := le_mul_of_one_le_left Y0 k
    rwa [mul_assoc] at this
  -- together
  have need : aa * zr.val + u * (aa * ‖zm.val‖) + etaMin ≤ Y + 700 * etaMin := by
    have h1 := mul_le_mul_of_nonneg_left hmod (mul_nonneg un aa0)
    have k : u * (1 + 6 * u) ≤ 2 * u := by
      have := mul_le_mul_of_nonneg_left (show 1 + 6 * u ≤ 2 by linarith only [uu]) un
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_right k (mul_nonneg aa0 m0)
    have h3 : u * aa * (3 * etaMin) ≤ 600 * etaMin := by
      have h4 : u * aa ≤ 1 * 200 := by
        have := mul_le_mul uu aa4 aa0 (by norm_num)
        exact this.trans (by norm_num)
      have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 3 * etaMin by linarith only [eta])
      linarith only [this]
    have e1 : u * aa * ((1 + 6 * u) * mo.val + 3 * etaMin) =
        u * (1 + 6 * u) * (aa * mo.val) + u * aa * (3 * etaMin) := by ring
    have e2 : u * aa * ‖zm.val‖ = u * (aa * ‖zm.val‖) := by ring
    have e3 : Y = aa * zr.val + 2 * u * (aa * mo.val) := by rw [hY]; ring
    linarith only [h1, h2, h3, e1, e2, e3, eta]
  have fin : (1 + 8 * u) * ((1 - u) ^ 4 * Y) ≤ (1 + 8 * u) * R.val + 250 * etaMin := by
    have k : (0 : ℝ) ≤ 1 + 8 * u := by linarith only [un]
    have h1 := mul_le_mul_of_nonneg_left (show (1 - u) ^ 4 * Y ≤ R.val + (aa * (etaMin / 2) + etaMin / 2) by
      linarith only [low]) k
    have h2 : aa * (etaMin / 2) + etaMin / 2 ≤ 201 * etaMin := by
      have := mul_le_mul_of_nonneg_right aa4 (show 0 ≤ etaMin / 2 by linarith only [eta])
      linarith only [this, eta]
    have h3 := mul_le_mul (show 1 + 8 * u ≤ 1.2 by norm_num; linarith only [uu]) h2
      (add_nonneg (mul_nonneg aa0 (by linarith only [eta])) (by linarith only [eta])) (by norm_num)
    have e : (1 + 8 * u) * (R.val + (aa * (etaMin / 2) + etaMin / 2)) =
        (1 + 8 * u) * R.val + (1 + 8 * u) * (aa * (etaMin / 2) + etaMin / 2) := by ring
    have h4 : (1.2 : ℝ) * (201 * etaMin) ≤ 250 * etaMin := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) eta
    linarith only [h1, h3, e, h4]
  linarith only [err, need, up, fin, eta]

end cell_bounds

/-- The contract of the column GROWTH (statement: `cell_bounds.growth.Contract`). -/
theorem cell_bounds.growth.contract : cell_bounds.growth.Contract := by
  intro M N Ka K col w x q zm zr hw weight xe qe W z h hN hK hcol hwk hx hq hz hhw hW S hS
  unfold cell_bounds.growth at hS
  obtain ⟨mo, hmo, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨t, ht, hS⟩ := Prog.mem_bind.1 hS
  have eS := Prog.mem_pure.1 hS
  rw [eS]
  refine cell_bounds.below_add_zero M ?_
  set G : Fin 3 → Fin N → Fin K → ComplexF := fun i n => Function.extend col
    (fun k => cell_bounds.rmul M (lit M (w k : ℝ)) (zm i n k)) (fun _ => (float64Zero, float64Zero)) with hG
  set R : Fin 3 → Fin N → Fin K → Float64Val := fun i n => Function.extend col (fun k => M.mul_rn
    (M.add_rn (zr i n k) (M.mul_rn (lit M (2 * u)) (mo i n k))) (lit M (|w k| : ℤ))) (fun _ => float64Zero) with hR
  set g : Fin 3 → Fin N → Fin K → ℂ := fun i n => Function.extend col (fun k => (w k : ℂ) * z i n k) (fun _ => 0)
    with hg
  have balls : ∀ i n r, NonNegOrInf (R i n r) ∧ ((G i n r).IsFin → (R i n r).IsFin →
      ‖g i n r - (G i n r).val‖ ≤ (1 + 8 * u) * (R i n r).val + 1000 * etaMin) := by
    intro i n r
    by_cases hr : ∃ k, col k = r
    · obtain ⟨k, rfl⟩ := hr
      have eG : G i n (col k) = cell_bounds.rmul M (lit M (w k : ℝ)) (zm i n k) := by
        rw [hG]; exact hcol.extend_apply _ _ k
      have eR : R i n (col k) = M.mul_rn (M.add_rn (zr i n k) (M.mul_rn (lit M (2 * u)) (mo i n k)))
          (lit M (|w k| : ℤ)) := by rw [hR]; exact hcol.extend_apply _ _ k
      have eg : g i n (col k) = (w k : ℂ) * z i n k := by rw [hg]; exact hcol.extend_apply _ _ k
      rw [eG, eR, eg]
      exact cell_bounds.scaled_ball M (hwk k) (hz i n k).1 (hz i n k).2 (hmo i n k)
    · have eG : G i n r = (float64Zero, float64Zero) := by rw [hG]; exact Function.extend_apply' _ _ _ hr
      have eR : R i n r = float64Zero := by rw [hR]; exact Function.extend_apply' _ _ _ hr
      have eg : g i n r = 0 := by rw [hg]; exact Function.extend_apply' _ _ _ hr
      rw [eG, eR, eg]
      refine ⟨nonNegOrInf_zero, fun _ _ => ?_⟩
      rw [cell_bounds.val_zero_pair, sub_zero, norm_zero, val_float64Zero, mul_zero, zero_add]
      exact mul_nonneg (by norm_num) etaMin_nonneg
  have main := cell_bounds.hardy.contract M N K x q G R (fun _ => false) (fun _ _ _ => (float64Zero, float64Zero))
    (fun _ _ _ => float64Zero) hw weight xe qe W g (fun _ _ _ => 0) h hN hK hx hq balls
    (fun _ _ _ hp => absurd hp Bool.false_ne_true) hhw hW t ht
  have rows : ∀ n, (∑ r, cell_bounds.form (qe n) (fun c => h c r)
        (cell_bounds.Cart (xe n) (qe n) (fun i => g i n r)
          (fun _ => if false = true then (0 : ℂ) else 0))) =
      ∑ k, cell_bounds.form (qe n) (fun c => h c (col k))
        (cell_bounds.Cart (xe n) (qe n) (fun i => (w k : ℂ) * z i n k) 0) := by
    intro n
    have p0 : (fun _ : Fin 3 => if false = true then (0 : ℂ) else 0) = 0 := by
      funext c; simp
    rw [p0]
    refine (Fintype.sum_of_injective col hcol _ _ (fun r hr => ?_) (fun k => ?_)).symm
    · have eg : (fun i => g i n r) = fun _ => 0 := by
        funext i; rw [hg]; exact Function.extend_apply' _ _ _ hr
      rw [eg]
      have c0 : cell_bounds.Cart (xe n) (qe n) (fun _ => 0) 0 = 0 := by
        funext c
        match c with
        | 0 => simp [cell_bounds.Cart]
        | 1 => simp [cell_bounds.Cart]
        | 2 => simp [cell_bounds.Cart]
      rw [c0]
      simp [cell_bounds.form]
    · have eg : (fun i => g i n (col k)) = fun i => (w k : ℂ) * z i n k := by
        funext i; rw [hg]; exact hcol.extend_apply _ _ k
      rw [eg]
  have total : (∑ n, W n * ∑ r, cell_bounds.form (qe n) (fun c => h c r)
        (cell_bounds.Cart (xe n) (qe n) (fun i => g i n r)
          (fun _ => if false = true then (0 : ℂ) else 0))) =
      ∑ n, W n * ∑ k, cell_bounds.form (qe n) (fun c => h c (col k))
        (cell_bounds.Cart (xe n) (qe n) (fun i => (w k : ℂ) * z i n k) 0) :=
    Finset.sum_congr rfl fun n _ => by rw [rows n]
  rw [← total]
  exact main

/-- A result exists. -/
theorem cell_bounds.growth.exists_result (M : ArithModel) {N Ka K : ℕ} (col : Fin Ka → Fin K) (w : Fin Ka → ℤ)
    (x q : Fin N → Float64Val) (zm : Fin 3 → Fin N → Fin Ka → ComplexF) (zr : Fin 3 → Fin N → Fin Ka → Float64Val)
    (hw : Fin 3 → Fin K → Float64Val) (weight : Fin N → Float64Val) :
    ∃ S, S ∈ cell_bounds.growth M col w x q zm zr hw weight := by
  unfold cell_bounds.growth
  exact Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
      torch_modulus.exists_result _) fun _ _ =>
    Prog.exists_bind (cell_bounds.hardy.exists_result M _ _ _ _ _ _ _ _ _) fun _ _ => Prog.exists_pure _

/-- The hypotheses of the contract can hold together (one node, one key with `w = 2`, numbers 0). -/
example (M : ArithModel) : ∀ S ∈ cell_bounds.growth M (N := 1) (Ka := 1) (K := 1) id (fun _ => 2)
    (fun _ => float64Zero) (fun _ => float64Zero) (fun _ _ _ => (float64Zero, float64Zero))
    (fun _ _ _ => float64Zero) (fun _ _ => float64Zero) (fun _ => float64Zero),
    cell_bounds.Below (∑ n : Fin 1, (0 : ℝ) * ∑ k : Fin 1, cell_bounds.form 0 (fun _ => 0)
      (cell_bounds.Cart 0 0 (fun _ => ((2 : ℤ) : ℂ) * 0) 0)) S := by
  have zf : NonNegOrInf float64Zero := nonNegOrInf_zero
  exact cell_bounds.growth.contract M 1 1 1 id (fun _ => 2) _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ _ => 0) (fun _ _ => 0) (by norm_num) (by norm_num) Function.injective_id (fun _ => by norm_num)
    (fun _ => ⟨trivial, by simp, by simp [val_float64Zero]⟩)
    (fun _ => ⟨trivial, le_rfl, zero_le_one, by simp [val_float64Zero]⟩)
    (fun _ _ _ => ⟨zf, fun _ _ => by simp [cell_bounds.val_zero_pair, val_float64Zero]⟩)
    (fun _ _ => ⟨zf, le_rfl, by norm_num, fun _ => by simp [val_float64Zero]⟩)
    (fun _ => ⟨le_rfl, by norm_num, zf, fun _ => by simp [val_float64Zero]⟩)

#print axioms adjoint.adjoint_defect.cell_bounds.theta_phi_flux.contract
#print axioms adjoint.adjoint_defect.cell_bounds.hardy.contract
#print axioms adjoint.adjoint_defect.cell_bounds.growth.contract

end adjoint.adjoint_defect
