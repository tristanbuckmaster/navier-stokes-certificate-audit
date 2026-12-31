import Audit.adjoint.AdjointCellRemainder
import Audit.adjoint.AdjointCellBallMath
import Audit.adjoint.AdjointBounds

/-!
# `adjoint/adjoint_defect.py`: the ball of the pins (lines 478-481)

Page: `adjoint_defect.md`, section `cell_bounds`, Why (f), second half.

`cell_bounds.pins.contract`: with `Xm = einsum(c + 0j, mid)` and `Xr = einsum(|c|, rad + (2n+12) U |mid|) * UP`, the
exact pin term `-sum_l c_jl z_l` is within `10^11 eta` of a number that lies in the ball `(-Xm, Xr)` in the sense of
`cell_bounds.Encl`, which is what the second call of `add` in `cell_bounds.remainder_rounding.contract` takes. The small
rest comes from products below `2^-1022`; `cell_bounds.pins.sum_small` shows that over a cell it changes the norm of the
remainder by less than `10^-110`.

Assumed: the held couplings are the exact ones rounded (`data/read.py:772-780`), `|c_jl| <= 10^6`, at most 1000 pins,
the balls of the amplitudes (`amplitudes.contract`).

Model. The two `einsum` are `product` of `arith/fma_products.py` (`Assumptions.md`, section 8, L15), with the bound (P).
The entries of the columns are numbered by (slot, node, key).
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts arith.fma_products arith.kernels.fma_product

/-- Lines 478-481 for `n` pins and `N` entries `(slot, node, key)`: `Xm` and `Xr`. -/
noncomputable def cell_bounds.pins (M : ArithModel) (lastError : List Bool → Prog ℤ) {n N : ℕ}
    (c : Fin n → Fin n → Float64Val) (mid : Fin n → Fin N → ComplexF) (rad : Fin n → Fin N → Float64Val) :
    Prog ((Fin n → Fin N → ComplexF) × (Fin n → Fin N → Float64Val)) := do
  let Xm ← product M lastError (k := .complex) (rows := n) (inner := n) (cols := N)
    (fun j l => (c j l, float64Zero)) mid
  let mu ← Prog.each fun l => Prog.each fun t => torch_modulus (mid l t)
  let Y ← product M lastError (k := .real) (rows := n) (inner := n) (cols := N)
    (fun j l => (c j l).abs)
    (fun l t => M.add_rn (rad l t) (M.mul_rn (lit M (((2 * n + 12 : ℕ) : ℝ) * u)) (mu l t)))
  pure (Xm, fun j t => M.mul_rn (Y j t) (prepare.UP M))

def cell_bounds.pins.Contract : Prop :=
  ∀ (M : ArithModel) (lastError : List Bool → Prog ℤ) (n N : ℕ) (c : Fin n → Fin n → Float64Val)
    (ce : Fin n → Fin n → ℝ) (mid : Fin n → Fin N → ComplexF) (rad : Fin n → Fin N → Float64Val)
    (z : Fin n → Fin N → ℂ),
    n ≤ 1000 →
    (∀ j l, (c j l).IsFin ∧ |ce j l| ≤ 10 ^ 6 ∧ |(c j l).val - ce j l| ≤ u * |ce j l|) →
    (∀ l t, NonNegOrInf (rad l t) ∧ ((mid l t).IsFin → (rad l t).IsFin → ‖z l t - (mid l t).val‖ ≤ (rad l t).val)) →
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) → (∀ s, s ∈ lastError [false, true] → s ≠ 0) →
    ∀ X ∈ cell_bounds.pins M lastError c mid rad, ∀ j t,
      ∃ e : ℂ, ‖(-∑ l, (ce j l : ℂ) * z l t) - e‖ ≤ 10 ^ 11 * etaMin ∧
        cell_bounds.Encl e (some (cell_bounds.cneg (X.1 j t), X.2 j t))

namespace cell_bounds

/-- A number within `s` of a ball of radius `r` has a number of the ball within `s`. -/
lemma into_ball {e m : ℂ} {r s : ℝ} (r0 : 0 ≤ r) (s0 : 0 ≤ s) (h : ‖e - m‖ ≤ r + s) :
    ∃ e' : ℂ, ‖e - e'‖ ≤ s ∧ ‖e' - m‖ ≤ r := by
  by_cases inside : ‖e - m‖ ≤ r
  · exact ⟨e, by rw [sub_self, norm_zero]; exact s0, inside⟩
  have d0 : 0 < ‖e - m‖ := lt_of_le_of_lt r0 (not_le.1 inside)
  set k : ℝ := r / ‖e - m‖ with hk
  have k0 : 0 ≤ k := div_nonneg r0 d0.le
  have k1 : k ≤ 1 := by rw [hk, div_le_one d0]; exact (not_le.1 inside).le
  have kd : k * ‖e - m‖ = r := by rw [hk]; exact div_mul_cancel₀ r d0.ne'
  refine ⟨m + (k : ℂ) * (e - m), ?_, ?_⟩
  · have a : e - (m + (k : ℂ) * (e - m)) = ((1 - k : ℝ) : ℂ) * (e - m) := by push_cast; ring
    rw [a, norm_mul, Complex.norm_of_nonneg (by linarith), sub_mul, one_mul, kd]
    linarith
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg k0, kd]

/-- **The ball of the pins.** -/
theorem pins.contract : cell_bounds.pins.Contract := by
  intro M lastError n N c ce mid rad z hn hc hz rep kept X hX j t
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  unfold cell_bounds.pins at hX
  obtain ⟨Xm, hXm, hX⟩ := Prog.mem_bind.1 hX
  obtain ⟨mu, hmu, hX⟩ := Prog.mem_bind.1 hX
  obtain ⟨Y, hY, hX⟩ := Prog.mem_bind.1 hX
  have eX := Prog.mem_pure.1 hX
  subst eX
  dsimp only
  have mun : ∀ l t, mu l t ∈ torch_modulus (mid l t) := fun l t => Prog.mem_each.1 (Prog.mem_each.1 hmu l) t
  have short : n < 2 ^ 50 := lt_of_le_of_lt hn (by norm_num)
  have Pm := product.contract M lastError hXm short rep kept j t
  have Py := product.contract M lastError hY short rep kept j t 0 (by simp [width, is_complex_of])
  set k : Float64Val := lit M (((2 * n + 12 : ℕ) : ℝ) * u) with hk
  have kf : k.IsFin ∧ k.val = ((2 * n + 12 : ℕ) : ℝ) * u := by
    have f : IsFloat64Unbounded (((2 * n + 12 : ℕ) : ℝ) * u) := by
      refine ⟨((2 * n + 12 : ℕ) : ℤ), -53, ?_, by norm_num, ?_⟩
      · rw [abs_of_nonneg (by positivity)]
        exact le_trans (by exact_mod_cast (show 2 * n + 12 ≤ 2012 by omega) : ((2 * n + 12 : ℕ) : ℤ) ≤ 2012)
          (by norm_num)
      · unfold u; push_cast; norm_num [zpow_neg]
    have le : |((2 * n + 12 : ℕ) : ℝ) * u| ≤ omegaMax := by
      rw [abs_of_nonneg (by positivity)]
      have m : ((2 * n + 12 : ℕ) : ℝ) ≤ 2012 := by exact_mod_cast (show 2 * n + 12 ≤ 2012 by omega)
      have p := mul_le_mul m uu un (by norm_num)
      have : (1 : ℝ) ≤ omegaMax := one_le_omegaMax
      exact p.trans (le_trans (by norm_num) this)
    obtain ⟨g1, g2⟩ := lit_val M le
    exact ⟨g1, g2.trans (rn_of_unbounded M f)⟩
  have kn : NonNegOrInf k := nonNegOrInf_of_fin kf.1 (by rw [kf.2]; positivity)
  obtain ⟨upf, uplo, -⟩ := up_facts M
  have upn : NonNegOrInf (prepare.UP M) := nonNegOrInf_of_fin upf (le_trans (by norm_num) uplo)
  set b : Fin n → Float64Val := fun l => M.add_rn (rad l t) (M.mul_rn k (mu l t)) with hb
  have bn : ∀ l, NonNegOrInf (b l) := fun l =>
    nonNegOrInf_add_rn M (hz l t).1 (nonNegOrInf_mul_rn M kn (mun l t).1)
  have absc : ∀ l, ((c j l).abs).IsFin ∧ ((c j l).abs).val = |(c j l).val| := by
    intro l
    have h := (hc j l).1
    cases hcl : c j l with
    | finite v hv => exact ⟨trivial, rfl⟩
    | posInf => rw [hcl] at h; exact h.elim
    | negInf => rw [hcl] at h; exact h.elim
    | nan => rw [hcl] at h; exact h.elim
  have Ynn : NonNegOrInf (Y j t) := by
    have h := Py.sign (fun l s hs => ?_)
    · exact h
    · have s0 : s = 0 := by simp [width, is_complex_of] at hs; omega
      subst s0
      change FmaLemmas.ProductNonNeg (c j l).abs (b l)
      have ha : NonNegOrInf (c j l).abs :=
        nonNegOrInf_of_fin (absc l).1 (by rw [(absc l).2]; exact abs_nonneg _)
      have hb0 := bn l
      generalize (c j l).abs = a at ha ⊢
      generalize b l = d at hb0 ⊢
      rcases a with ⟨x, hx⟩ | _ | _ | _ <;> rcases d with ⟨y, hy⟩ | _ | _ | _ <;>
        first
        | exact absurd rfl ha.1
        | exact absurd rfl hb0.1
        | exact mul_nonneg (ha.2 trivial) (hb0.2 trivial)
        | (change NonNegOrInf (ieeeMul _ _ _)
           simp only [ieeeMul]
           first
           | exact ⟨by simp, fun h => h.elim⟩
           | (split_ifs with h0 h1
              · simp [NonNegOrInf, Float64Val.IsFin]
              · simp [NonNegOrInf, Float64Val.IsFin]
              · first
                | exact absurd (lt_of_le_of_ne (ha.2 trivial) (Ne.symm h0)) h1
                | exact absurd (lt_of_le_of_ne (hb0.2 trivial) (Ne.symm h0)) h1))
  have Xrn : NonNegOrInf (M.mul_rn (Y j t) (prepare.UP M)) := nonNegOrInf_mul_rn M Ynn upn
  have key : (cell_bounds.cneg (Xm j t)).IsFin → (M.mul_rn (Y j t) (prepare.UP M)).IsFin →
      ‖(-∑ l, (ce j l : ℂ) * z l t) - (cell_bounds.cneg (Xm j t)).val‖ ≤
        (M.mul_rn (Y j t) (prepare.UP M)).val + 10 ^ 11 * etaMin := by
    intro mf rf
    have Xf : (Xm j t).1.IsFin ∧ (Xm j t).2.IsFin := by
      have neg : ∀ v : Float64Val, v.neg.IsFin → v.IsFin := by
        intro v h; cases v <;> first | trivial | exact h.elim
      exact ⟨neg _ mf.1, neg _ mf.2⟩
    obtain ⟨Yf, -⟩ := mul_rn_isFin_args M rf
    have Yfin := Py.finite Yf
    have bf : ∀ l, (b l).IsFin := fun l => (Yfin l).2.1
    have parts : ∀ l, (rad l t).IsFin ∧ (mu l t).IsFin ∧ (M.mul_rn k (mu l t)).IsFin := by
      intro l
      obtain ⟨r, m⟩ := add_rn_isFin_args M (bf l)
      exact ⟨r, (mul_rn_isFin_args M m).2, m⟩
    have mods := fun l => cell_bounds.modulus_facts (mun l t) (parts l).2.1
    have midf : ∀ l, (mid l t).IsFin := fun l => (mods l).1
    -- the complex product
    have P0 := Pm 0 (by simp [width, is_complex_of])
    have P1 := Pm 1 (by simp [width, is_complex_of])
    have gam : 0 ≤ gamma (2 * n) ∧ gamma (2 * n) ≤ (2 * (n : ℝ) + 1) * u := by
      have n1 : ((2 * n : ℕ) : ℝ) ≤ 2000 := by exact_mod_cast (show 2 * n ≤ 2000 by omega)
      have n0 : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
      have nu := mul_le_mul n1 uu un (by norm_num)
      have den : (0 : ℝ) < 1 - ((2 * n : ℕ) : ℝ) * u := by
        have : (2000 : ℝ) * (1 / 10 ^ 15) < 1 := by norm_num
        linarith
      refine ⟨div_nonneg (mul_nonneg n0 un) den.le, ?_⟩
      unfold gamma
      rw [div_le_iff₀ den]
      have e : (2 * (n : ℝ) + 1) * u * (1 - ((2 * n : ℕ) : ℝ) * u) =
          ((2 * n : ℕ) : ℝ) * u + u * (1 - (2 * (n : ℝ) + 1) * (((2 * n : ℕ) : ℝ) * u)) := by push_cast; ring
      rw [e]
      have small : (2 * (n : ℝ) + 1) * (((2 * n : ℕ) : ℝ) * u) ≤ 1 := by
        have a : 2 * (n : ℝ) + 1 ≤ 2001 := by
          have : (n : ℝ) ≤ 1000 := by exact_mod_cast hn
          linarith
        have := mul_le_mul a nu (mul_nonneg n0 un) (by norm_num)
        exact this.trans (by norm_num)
      have := mul_nonneg un (sub_nonneg.2 small)
      linarith
    have four : 2 * ((2 * n : ℕ) : ℝ) * etaMin ≤ 4000 * etaMin :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * (2 * n) ≤ 4000 by omega)) eta
    have e0 := P0.error Xf.1
    have e1 := P1.error Xf.2
    have er : |(Xm j t).val.re - ∑ l, (c j l).val * (mid l t).val.re| ≤
        gamma (2 * n) * (∑ l, |(c j l).val| * |(mid l t).val.re|) + 4000 * etaMin := by
      have a : exact_sum true 0 (fun q => ((c j q, float64Zero) : ComplexF)) (fun q => mid q t) =
          ∑ l, (c j l).val * (mid l t).val.re := by
        rw [exact_sum_re]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [val_float64Zero, zero_mul, sub_zero]
        rfl
      have s : size_sum true 0 (fun q => ((c j q, float64Zero) : ComplexF)) (fun q => mid q t) =
          ∑ l, |(c j l).val| * |(mid l t).val.re| := by
        unfold size_sum
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [width, term, factors, val_neg, Finset.sum_range_succ, abs_mul, val_float64Zero, ComplexF.val]
      have h := e0
      change |(Xm j t).1.val - exact_sum true 0 (fun q => ((c j q, float64Zero) : ComplexF)) (fun q => mid q t)| ≤
        gamma (2 * n) * size_sum true 0 (fun q => ((c j q, float64Zero) : ComplexF)) (fun q => mid q t) +
          2 * ((2 * n : ℕ) : ℝ) * etaMin at h
      rw [a, s] at h
      exact h.trans (by linarith only [four])
    have ei : |(Xm j t).val.im - ∑ l, (c j l).val * (mid l t).val.im| ≤
        gamma (2 * n) * (∑ l, |(c j l).val| * |(mid l t).val.im|) + 4000 * etaMin := by
      have a : exact_sum true 1 (fun q => ((c j q, float64Zero) : ComplexF)) (fun q => mid q t) =
          ∑ l, (c j l).val * (mid l t).val.im := by
        rw [exact_sum_im]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [val_float64Zero, zero_mul, add_zero]
        rfl
      have s : size_sum true 1 (fun q => ((c j q, float64Zero) : ComplexF)) (fun q => mid q t) =
          ∑ l, |(c j l).val| * |(mid l t).val.im| := by
        unfold size_sum
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [width, term, factors, Finset.sum_range_succ, abs_mul, val_float64Zero, ComplexF.val]
      have h := e1
      change |(Xm j t).2.val - exact_sum true 1 (fun q => ((c j q, float64Zero) : ComplexF)) (fun q => mid q t)| ≤
        gamma (2 * n) * size_sum true 1 (fun q => ((c j q, float64Zero) : ComplexF)) (fun q => mid q t) +
          2 * ((2 * n : ℕ) : ℝ) * etaMin at h
      rw [a, s] at h
      exact h.trans (by linarith only [four])
    -- the real product
    have eY := Py.one_real (fun l => Or.inl (by
      change (float64Zero : Float64Val).val = 0
      exact val_float64Zero)) Yf
    have aY : exact_sum false 0 (fun q => as_complex (k := .real) ((c j q).abs))
        (fun q => as_complex (k := .real) (b q)) = ∑ l, |(c j l).val| * (b l).val := by
      rw [exact_sum_real]
      exact Finset.sum_congr rfl fun l _ => by
        change ((c j l).abs).val * (b l).val = _
        rw [(absc l).2]
    have b0 : ∀ l, 0 ≤ (b l).val := fun l => (bn l).2 (bf l)
    have sY : size_sum false 0 (fun q => as_complex (k := .real) ((c j q).abs))
        (fun q => as_complex (k := .real) (b q)) = ∑ l, |(c j l).val| * (b l).val := by
      unfold size_sum
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [width, Bool.false_eq_true, if_false, Finset.sum_range_one]
      change |((c j l).abs).val * (b l).val| = _
      rw [(absc l).2, abs_of_nonneg (mul_nonneg (abs_nonneg _) (b0 l))]
    set S := ∑ l, |(c j l).val| * (b l).val with hS
    have S0 : 0 ≤ S := Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (b0 l)
    have low : (1 - 1002 * u) * S - 2000 * etaMin ≤ Float64Val.val (Y j t) := by
      have h : |Float64Val.val (Y j t) - S| ≤ gamma n * S + 2 * (n : ℝ) * etaMin := by
        have h := eY
        change |Float64Val.val (Y j t) - exact_sum false 0 (fun q => as_complex (k := .real) ((c j q).abs))
          (fun q => as_complex (k := .real) (b q))| ≤ gamma n * size_sum false 0
          (fun q => as_complex (k := .real) ((c j q).abs)) (fun q => as_complex (k := .real) (b q)) +
          2 * (n : ℝ) * etaMin at h
        rwa [aY, sY] at h
      have gn : gamma n ≤ 1002 * u := by
        have n1 : (n : ℝ) ≤ 1000 := by exact_mod_cast hn
        have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have nu := mul_le_mul n1 uu un (by norm_num)
        have den : (0 : ℝ) < 1 - n * u := by
          have : (1000 : ℝ) * (1 / 10 ^ 15) < 1 := by norm_num
          linarith
        unfold gamma
        rw [div_le_iff₀ den]
        have small : 1002 * ((n : ℝ) * u) ≤ 2 := by
          have : (1000 : ℝ) * (1 / 10 ^ 15) ≤ 1 / 10 ^ 12 := by norm_num
          have t : (1002 : ℝ) * (1 / 10 ^ 12) ≤ 2 := by norm_num
          linarith
        have a := mul_le_mul_of_nonneg_right n1 un
        have b' := mul_le_mul_of_nonneg_left small un
        have e : 1002 * u * (1 - n * u) = 1002 * u - u * (1002 * (n * u)) := by ring
        linarith
      have g := mul_le_mul_of_nonneg_right gn S0
      have two : 2 * (n : ℝ) * etaMin ≤ 2000 * etaMin :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * n ≤ 2000 by omega)) eta
      have h' := (abs_le.1 h).1
      have e : (1 - 1002 * u) * S = S - 1002 * u * S := by ring
      linarith
    have hY' : (1 + 8 / 10 ^ 10) * S - 10 ^ 4 * etaMin ≤ (M.mul_rn (Y j t) (prepare.UP M)).val := by
      have Y0 : 0 ≤ Float64Val.val (Y j t) := Ynn.2 Yf
      have v := mul_rn_val M rf
      have l := rn_ge M (mul_nonneg Y0 (upn.2 upf))
      rw [← v] at l
      have h1 := mul_le_mul_of_nonneg_left uplo Y0
      have h2 := mul_le_mul_of_nonneg_right low (show (0 : ℝ) ≤ (1 - u) * (1 + 9 / 10 ^ 10) from
        mul_nonneg one_sub_u_nonneg (by norm_num))
      have h3 := mul_le_mul_of_nonneg_left h1 one_sub_u_nonneg
      have p : (1 + 8 / 10 ^ 10 : ℝ) ≤ (1 - 1002 * u) * ((1 - u) * (1 + 9 / 10 ^ 10)) := by
        have a := mul_le_mul (show 1 - 1002 * (1 / 10 ^ 15) ≤ 1 - 1002 * u by linarith)
          (mul_le_mul_of_nonneg_right (show 1 - 1 / 10 ^ 15 ≤ 1 - u by linarith)
            (show (0 : ℝ) ≤ 1 + 9 / 10 ^ 10 by norm_num))
          (by norm_num) (by
            have : 1002 * u ≤ 1 := by linarith
            linarith)
        have t : (1 + 8 / 10 ^ 10 : ℝ) ≤ (1 - 1002 * (1 / 10 ^ 15)) * ((1 - 1 / 10 ^ 15) * (1 + 9 / 10 ^ 10)) := by
          norm_num
        exact t.trans a
      have h4 := mul_le_mul_of_nonneg_right p S0
      have c1 : (1 - u) * (1 + 9 / 10 ^ 10) ≤ 2 :=
        (mul_le_mul_of_nonneg_right one_sub_u_le_one (by norm_num)).trans (by norm_num)
      have h5 := mul_le_mul_of_nonneg_right c1 (show 0 ≤ 2000 * etaMin by positivity)
      have q : ((1 - 1002 * u) * S - 2000 * etaMin) * ((1 - u) * (1 + 9 / 10 ^ 10)) =
          (1 - 1002 * u) * ((1 - u) * (1 + 9 / 10 ^ 10)) * S -
            (1 - u) * (1 + 9 / 10 ^ 10) * (2000 * etaMin) := by ring
      have q2 : (1 - u) * (Float64Val.val (Y j t) * (1 + 9 / 10 ^ 10)) = Float64Val.val (Y j t) * ((1 - u) * (1 + 9 / 10 ^ 10)) := by
        ring
      linarith
    have hb' : ∀ l, (1 - u) ^ 2 * ((rad l t).val + (1 - u) * ((2 * (n : ℝ) + 12) * u * (mu l t).val)) -
        3 * etaMin ≤ (b l).val := by
      intro l
      obtain ⟨rf', muf, mlf⟩ := parts l
      have m0 := (mods l).2.1
      have r0 : 0 ≤ (rad l t).val := (hz l t).1.2 rf'
      have v := mul_rn_val M mlf
      have kv : k.val = (2 * (n : ℝ) + 12) * u := by rw [kf.2]; push_cast; ring
      have k0 : 0 ≤ (2 * (n : ℝ) + 12) * u := by positivity
      have h1 := rn_ge M (mul_nonneg (show 0 ≤ k.val by rw [kv]; exact k0) m0)
      rw [← v, kv] at h1
      have p0 : 0 ≤ (M.mul_rn k (mu l t)).val := (nonNegOrInf_mul_rn M kn (mun l t).1).2 mlf
      have h2 := one_sub_mul_le_add_rn M (bf l) (add_nonneg r0 p0)
      have h3 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (rad l t).val) h1) one_sub_u_nonneg
      set T := (2 * (n : ℝ) + 12) * u * (mu l t).val with hT
      have T0 : 0 ≤ T := mul_nonneg k0 m0
      have c0 := one_sub_u_nonneg
      have c1 := one_sub_u_le_one
      have h4 : (1 - u) ^ 2 * ((rad l t).val + (1 - u) * T) ≤ (1 - u) * ((rad l t).val + (1 - u) * T) := by
        refine mul_le_mul_of_nonneg_right ?_ (add_nonneg r0 (mul_nonneg c0 T0))
        rw [pow_two]; exact mul_le_of_le_one_left c0 c1
      have h5 : (1 - u) * (etaMin / 2) ≤ etaMin := (mul_le_of_le_one_left (by positivity) c1).trans (by linarith)
      have q : (1 - u) * ((rad l t).val + ((1 - u) * T - etaMin / 2)) =
          (1 - u) * ((rad l t).val + (1 - u) * T) - (1 - u) * (etaMin / 2) := by ring
      change _ ≤ (M.add_rn (rad l t) (M.mul_rn k (mu l t))).val
      linarith
    have ball := CellMath.combined_ball u etaMin n (fun l => (c j l).val) (fun l => ce j l)
      (fun l => (rad l t).val) (fun l => (mu l t).val) (fun l => (b l).val) (fun l => z l t)
      (fun l => (mid l t).val) ((Xm j t).val) (gamma (2 * n)) (M.mul_rn (Y j t) (prepare.UP M)).val
      u_pos uu eta hn (fun l => (hc j l).2.1) (fun l => (hc j l).2.2)
      (fun l => (hz l t).1.2 (parts l).1) (fun l => (hz l t).2 (midf l) (parts l).1)
      gam.1 gam.2 er ei (fun l => (mods l).2.1) (fun l => (mods l).2.2.2) b0 hb' hY'
    have cv : (cell_bounds.cneg (Xm j t)).val = -(Xm j t).val := cneg_val _
    refine (le_of_eq ?_).trans ball
    calc _ = ‖(-∑ l, (ce j l : ℂ) * z l t) - -(Xm j t).val‖ := by
          exact congrArg (fun w : ℂ => ‖(-∑ l, (ce j l : ℂ) * z l t) - w‖) cv
      _ = _ := by rw [neg_sub_neg, norm_sub_rev]
  by_cases f : (cell_bounds.cneg (Xm j t)).IsFin ∧ (M.mul_rn (Y j t) (prepare.UP M)).IsFin
  · obtain ⟨e, e1, e2⟩ := into_ball (Xrn.2 f.2) (by positivity) (key f.1 f.2)
    exact ⟨e, e1, Xrn, fun _ _ => e2⟩
  · exact ⟨-∑ l, (ce j l : ℂ) * z l t, by rw [sub_self, norm_zero]; positivity, Xrn,
      fun f1 f2 => absurd ⟨f1, f2⟩ f⟩

/-- The rest of `10^11 eta` in every mode changes the norm over a cell by less than `10^-110`. -/
lemma pins.sum_small {ι : Type} [Fintype ι] (hι : Fintype.card ι ≤ 3 * 10 ^ 4 * 80401) (w : ι → ℝ) (d : ι → ℂ)
    (w1 : ∀ i, 0 ≤ w i ∧ w i ≤ 10 ^ 92) (hd : ∀ i, ‖d i‖ ≤ 10 ^ 12 * etaMin) :
    Real.sqrt (∑ i, w i * ‖d i‖ ^ 2) ≤ 1 / 10 ^ 110 := by
  have eta := etaMin_nonneg
  have e1 : etaMin ≤ 1 / 10 ^ 321 := eta_321
  have each : ∀ i ∈ Finset.univ, w i * ‖d i‖ ^ 2 ≤ 10 ^ 92 * (10 ^ 12 * (1 / 10 ^ 321)) ^ 2 := fun i _ => by
    refine mul_le_mul (w1 i).2 (pow_le_pow_left₀ (norm_nonneg _) ((hd i).trans ?_) 2) (sq_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left e1 (by positivity)
  have h := Finset.sum_le_sum each
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have n1 : (Fintype.card ι : ℝ) ≤ 10 ^ 10 := by
    have : Fintype.card ι ≤ 10 ^ 10 := hι.trans (by norm_num)
    exact_mod_cast this
  have h2 := h.trans (mul_le_mul_of_nonneg_right n1 (by positivity))
  refine (Real.sqrt_le_left (by positivity)).2 (h2.trans ?_)
  have a : (10 : ℝ) ^ 12 * (1 / 10 ^ 321) = 1 / 10 ^ 309 := by
    rw [show (321 : ℕ) = 12 + 309 by norm_num, pow_add, mul_one_div, div_mul_eq_div_div,
      div_self (by positivity)]
  have key : ∀ T : ℝ, T = 10 → T ^ 10 * (T ^ 92 * (1 / T ^ 309) ^ 2) ≤ (1 / T ^ 110) ^ 2 := by
    intro T hT
    have T0 : 0 < T := by rw [hT]; norm_num
    simp only [div_pow, one_pow, ← pow_mul, mul_one_div, mul_div_assoc', ← pow_add]
    rw [div_le_div_iff₀ (pow_pos T0 _) (pow_pos T0 _)]
    simp only [one_mul, mul_one, ← pow_add]
    exact pow_le_pow_right₀ (by rw [hT]; norm_num) (by norm_num)
  rw [a]
  exact key 10 rfl

/-- The hypotheses of `pins.contract` can hold together, with numbers that are not all zero: one pin, one entry,
coupling 1, amplitude 1 with radius 1. -/
example (M : ArithModel) :
    ∀ X ∈ cell_bounds.pins M (fun _ => pure 1) (n := 1) (N := 1) (fun _ _ => float64One)
        (fun _ _ => (float64One, float64Zero)) (fun _ _ => float64One), ∀ j t,
      ∃ e : ℂ, ‖(-∑ _l : Fin 1, ((1 : ℝ) : ℂ) * 1) - e‖ ≤ 10 ^ 11 * etaMin ∧
        cell_bounds.Encl e (some (cell_bounds.cneg (X.1 j t), X.2 j t)) := by
  have one : NonNegOrInf float64One := nonNegOrInf_of_fin isFin_float64One (by rw [val_float64One]; norm_num)
  have v1 : ComplexF.val (float64One, float64Zero) = 1 := by
    apply Complex.ext <;> simp [ComplexF.val, val_float64One, val_float64Zero]
  refine pins.contract M (fun _ => pure 1) 1 1 (fun _ _ => float64One) (fun _ _ => 1)
    (fun _ _ => (float64One, float64Zero)) (fun _ _ => float64One) (fun _ _ => 1) (by norm_num)
    (fun _ _ => ⟨isFin_float64One, by norm_num, by
      rw [val_float64One, sub_self, abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _)⟩)
    (fun _ _ => ⟨one, fun _ _ => by rw [v1, sub_self, norm_zero, val_float64One]; exact zero_le_one⟩)
    (fun _ s h => ?_) (fun s h => ?_)
  · rw [show s = 1 from h]; decide
  · rw [show s = 1 from h]; decide

#print axioms adjoint.adjoint_defect.cell_bounds.pins.contract

end cell_bounds

end adjoint.adjoint_defect
