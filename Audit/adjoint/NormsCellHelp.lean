import Audit.adjoint.NormsCellWeights

/-!
# `cell_norms`: terms, sums and cubes

One term `factor * (|m| * UP + rad)^2`, the sums over components and nodes, cubes and cube roots.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus)
open adjoint.norms_stage (UP)
open adjoint.norms.NC

namespace adjoint.norms

namespace NC

/-! ## One term `factor * (|m| * UP + rad)^2` -/

/-- `|m| * UP + rad` bounds the exact number, up to the loss of its own roundings. -/
lemma amp_low (M : ArithModel) {m : ComplexF} {μ rad : Float64Val} (hμ : μ ∈ torch_modulus m)
    (hr : NonNegOrInf rad) :
    NonNegOrInf (amp M μ rad) ∧ ((amp M μ rad).IsFin → rad.IsFin ∧ m.IsFin ∧
      ∀ z : ℂ, ‖z - m.val‖ ≤ rad.val + 2 ^ (-1070 : ℤ) →
        ‖z‖ ^ 2 ≤ (1 + 1 / 10 ^ 12) * (amp M μ rad).val ^ 2 + 1 / 10 ^ 250 / 10 ^ 250) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 250 / 10 ^ 73 := eta_le
  have nm : NonNegOrInf (M.mul_rn μ (UP M)) := nonNegOrInf_mul_rn M hμ.1 (UP_nni M)
  refine ⟨nonNegOrInf_add_rn M nm hr, fun f => ?_⟩
  obtain ⟨fm, fr, a0, r0, low⟩ := add_low M f nm hr
  obtain ⟨fμ, -⟩ := mul_rn_isFin_args M fm
  obtain ⟨zf, -, mbig, msmall⟩ := hμ.2 fμ
  refine ⟨fr, zf, fun z hz => ?_⟩
  set L := ‖m.val‖ with hL
  have L0 : 0 ≤ L := norm_nonneg _
  have μ0 : 0 ≤ μ.val := hμ.1.2 fμ
  have μlow : (1 - 5 * u) * L - 3 * etaMin ≤ μ.val := by
    rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) L with a | a
    · have := (abs_le.1 (mbig a)).1
      linarith
    · have b := (abs_le.1 (msmall a)).1
      have : 0 ≤ 5 * u * L := by positivity
      linarith
  obtain ⟨-, ulow⟩ := UP_low M
  have plow : (1 - u) * (μ.val * (1 + 9 / 10 ^ 10)) - etaMin / 2 ≤ (M.mul_rn μ (UP M)).val :=
    mul_low M fm μ0 (by norm_num) le_rfl ulow
  have p2 : (1 + 7 / 10 ^ 10) * L - 5 * etaMin ≤ (M.mul_rn μ (UP M)).val := by
    have k : (1 + 8 / 10 ^ 10 : ℝ) ≤ (1 - u) * (1 + 9 / 10 ^ 10) := by rw [hu]; norm_num
    have a := mul_le_mul_of_nonneg_right k μ0
    have b := mul_le_mul_of_nonneg_left μlow (show (0 : ℝ) ≤ 1 + 8 / 10 ^ 10 by norm_num)
    have c : (1 + 7 / 10 ^ 10 : ℝ) ≤ (1 + 8 / 10 ^ 10) * (1 - 5 * u) := by rw [hu]; norm_num
    have d := mul_le_mul_of_nonneg_right c L0
    have g : (1 + 8 / 10 ^ 10) * (3 * etaMin) ≤ 4 * etaMin := by
      have := mul_le_mul_of_nonneg_right (show (1 + 8 / 10 ^ 10 : ℝ) * 3 ≤ 4 by norm_num) e0
      linarith
    linarith
  set A := (amp M μ rad).val with hA
  have A0 : 0 ≤ A := (nonNegOrInf_add_rn M nm hr).2 f
  set Z := ‖z‖ with hZ
  have Z0 : 0 ≤ Z := norm_nonneg _
  have Zm : Z ≤ L + rad.val + 16 * etaMin := by
    have a := norm_le_norm_add_norm_sub' z m.val
    have b : (2 : ℝ) ^ (-1070 : ℤ) = 16 * etaMin := by
      rw [etaMin_eq, show (-1070 : ℤ) = 4 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]
      norm_num
    rw [b] at hz
    linarith
  have Alow : (1 - u) * Z - 25 * etaMin ≤ A := by
    have a : L + rad.val - 5 * etaMin ≤ (M.mul_rn μ (UP M)).val + rad.val := by
      have : 0 ≤ 7 / 10 ^ 10 * L := mul_nonneg (by norm_num) L0
      linarith
    have b := mul_le_mul_of_nonneg_left a one_sub_u_nonneg
    have c := mul_le_mul_of_nonneg_left (show Z - 16 * etaMin ≤ L + rad.val by linarith) one_sub_u_nonneg
    have d : (1 - u) * (5 * etaMin) ≤ 5 * etaMin := mul_le_of_le_one_left (by linarith) one_sub_u_le_one
    have g : (1 - u) * (16 * etaMin) ≤ 16 * etaMin := mul_le_of_le_one_left (by linarith) one_sub_u_le_one
    have low' : (1 - u) * ((M.mul_rn μ (UP M)).val + rad.val) ≤ A := low
    linarith
  have Zup : Z ≤ (1 + 2 * u) * (A + 25 * etaMin) := by
    have c : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; norm_num
    have d := mul_le_mul_of_nonneg_right c Z0
    have g := mul_le_mul_of_nonneg_left (show (1 - u) * Z ≤ A + 25 * etaMin by linarith)
      (show 0 ≤ 1 + 2 * u by linarith)
    linarith
  set d := 25 * etaMin with hd
  have d0 : 0 ≤ d := by rw [hd]; linarith
  have ds : d ≤ 1 / 10 ^ 250 / 10 ^ 71 := by
    have a := mul_le_mul_of_nonneg_left es (show (0 : ℝ) ≤ 25 by norm_num)
    refine a.trans ?_
    norm_num
  have sq : (A + d) ^ 2 ≤ (1 + 1 / 10 ^ 20) * A ^ 2 + 1 / 10 ^ 250 / 10 ^ 251 := by
    rcases le_total (1 / 10 ^ 200 : ℝ) A with big | small
    · have dA : d ≤ 1 / 10 ^ 30 * A := by
        have a := mul_le_mul_of_nonneg_left big (show (0 : ℝ) ≤ 1 / 10 ^ 30 by norm_num)
        refine ds.trans (le_trans ?_ a)
        norm_num
      have a := mul_le_mul_of_nonneg_left (add_le_add_left dA A) (add_nonneg A0 d0)
      have b : (A + d) ^ 2 ≤ (A + 1 / 10 ^ 30 * A) ^ 2 := pow_le_pow_left₀ (add_nonneg A0 d0) (by linarith) 2
      have c : (A + 1 / 10 ^ 30 * A) ^ 2 = (1 + 1 / 10 ^ 30) ^ 2 * A ^ 2 := by ring
      have e := mul_le_mul_of_nonneg_right (show ((1 : ℝ) + 1 / 10 ^ 30) ^ 2 ≤ 1 + 1 / 10 ^ 20 by norm_num)
        (sq_nonneg A)
      have g : (0 : ℝ) ≤ 1 / 10 ^ 250 / 10 ^ 251 := by positivity
      linarith
    · have b : (A + d) ^ 2 ≤ (1 / 10 ^ 200 + 1 / 10 ^ 200) ^ 2 := by
        refine pow_le_pow_left₀ (add_nonneg A0 d0) (add_le_add small (ds.trans ?_)) 2
        norm_num
      have c : A * d ≤ 1 / 10 ^ 200 * (1 / 10 ^ 250 / 10 ^ 71) := mul_le_mul small ds d0 (by positivity)
      have e : d * d ≤ (1 / 10 ^ 250 / 10 ^ 71) * (1 / 10 ^ 250 / 10 ^ 71) := mul_le_mul ds ds d0 (by positivity)
      have k : 2 * (1 / 10 ^ 200 * (1 / 10 ^ 250 / 10 ^ 71)) + (1 / 10 ^ 250 / 10 ^ 71) * (1 / 10 ^ 250 / 10 ^ 71) ≤
          (1 / 10 ^ 250 / 10 ^ 251 : ℝ) := by norm_num
      have m : A ^ 2 ≤ (1 + 1 / 10 ^ 20) * A ^ 2 := le_mul_of_one_le_left (sq_nonneg A) (by norm_num)
      have x : (A + d) ^ 2 = A ^ 2 + 2 * (A * d) + d * d := by ring
      linarith
  have a := pow_le_pow_left₀ Z0 Zup 2
  rw [mul_pow] at a
  have b := mul_le_mul_of_nonneg_left sq (sq_nonneg (1 + 2 * u))
  have k : (1 + 2 * u) ^ 2 * (1 + 1 / 10 ^ 20) ≤ 1 + 1 / 10 ^ 12 := by rw [hu]; norm_num
  have c := mul_le_mul_of_nonneg_right k (sq_nonneg A)
  have e : (1 + 2 * u) ^ 2 * (1 / 10 ^ 250 / 10 ^ 251) ≤ (1 / 10 ^ 250 / 10 ^ 250 : ℝ) := by rw [hu]; norm_num
  linarith

/-- One term: `c |z|^2` against the computed `factor * A * A`, for a factor at most `K`. -/
lemma term_low (M : ArithModel) {A cw : Float64Val} {c K Z : ℝ} (hA : NonNegOrInf A) (ok : FactorOK cw c K)
    (K1 : K ≤ 10 ^ 20) (Z0 : 0 ≤ Z) (hZ : A.IsFin → Z ^ 2 ≤ (1 + 1 / 10 ^ 12) * A.val ^ 2 + 1 / 10 ^ 250 / 10 ^ 250)
    (f : (sqterm M A cw).IsFin) :
    A.IsFin ∧ c * Z ^ 2 ≤ (1 - 6 / 10 ^ 10) * (sqterm M A cw).val + (K + 2) * etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  obtain ⟨fw, c0, low, up⟩ := ok
  obtain ⟨fB, -⟩ := mul_rn_isFin_args M f
  obtain ⟨fA, -⟩ := mul_rn_isFin_args M fB
  refine ⟨fA, ?_⟩
  have hz := hZ fA
  have A0 : 0 ≤ A.val := hA.2 fA
  have Blow : (1 - u) * (A.val * A.val) - etaMin / 2 ≤ (M.mul_rn A A).val := mul_low M fB A0 A0 le_rfl le_rfl
  have B0 : 0 ≤ (M.mul_rn A A).val := (sq_nni M A).2 fB
  have w0 : 0 ≤ cw.val := le_trans (mul_nonneg (by norm_num) c0) low
  have Tlow : (1 - u) * ((M.mul_rn A A).val * cw.val) - etaMin / 2 ≤ (sqterm M A cw).val :=
    mul_low M f B0 w0 le_rfl le_rfl
  have T0 : 0 ≤ (sqterm M A cw).val := by
    have : (sqterm M A cw).val = M.rn ((M.mul_rn A A).val * cw.val) := mul_rn_val M f
    rw [this]; exact rn_nonneg M (mul_nonneg B0 w0)
  set B := (M.mul_rn A A).val with hB
  set T := (sqterm M A cw).val with hT
  set w := cw.val with hw
  have inv : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; norm_num
  have p : 0 ≤ 1 + 2 * u := by linarith
  have A2 : A.val ^ 2 ≤ (1 + 2 * u) * (B + etaMin / 2) := by
    have d := mul_le_mul_of_nonneg_right inv (mul_nonneg A0 A0)
    have g := mul_le_mul_of_nonneg_left (show (1 - u) * (A.val * A.val) ≤ B + etaMin / 2 by linarith) p
    rw [sq]; linarith
  have Bw : B * w ≤ (1 + 2 * u) * (T + etaMin / 2) := by
    have d := mul_le_mul_of_nonneg_right inv (mul_nonneg B0 w0)
    have g := mul_le_mul_of_nonneg_left (show (1 - u) * (B * w) ≤ T + etaMin / 2 by linarith) p
    linarith
  have cw' : c ≤ (1 - 7 / 10 ^ 10) * w := by
    have k : (1 : ℝ) ≤ (1 - 7 / 10 ^ 10) * (1 + 8 / 10 ^ 10) := by norm_num
    have a := mul_le_mul_of_nonneg_right k c0
    have b := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ 1 - 7 / 10 ^ 10 by norm_num)
    linarith
  have cK : c ≤ K := by
    have : c ≤ (1 + 8 / 10 ^ 10) * c := le_mul_of_one_le_left c0 (by norm_num)
    linarith
  have K0 : 0 ≤ K := c0.trans cK
  set X := (1 + 1 / 10 ^ 12) * ((1 + 2 * u) * (B + etaMin / 2)) with hX
  have X0 : 0 ≤ X := mul_nonneg (by norm_num) (mul_nonneg p (by linarith))
  have s1 : c * Z ^ 2 ≤ c * X + K * (1 / 10 ^ 250 / 10 ^ 250) := by
    have a : Z ^ 2 ≤ X + 1 / 10 ^ 250 / 10 ^ 250 := by
      refine hz.trans (add_le_add (mul_le_mul_of_nonneg_left A2 (by norm_num)) le_rfl)
    have b := mul_le_mul_of_nonneg_left a c0
    have d := mul_le_mul_of_nonneg_right cK (show (0 : ℝ) ≤ 1 / 10 ^ 250 / 10 ^ 250 by positivity)
    linarith
  have s2 : c * X ≤ (1 - 7 / 10 ^ 10) * w * X := mul_le_mul_of_nonneg_right cw' X0
  set k : ℝ := (1 - 7 / 10 ^ 10) * ((1 + 1 / 10 ^ 12) * (1 + 2 * u)) with hk
  have k0 : 0 ≤ k := mul_nonneg (by norm_num) (mul_nonneg (by norm_num) p)
  have k1 : k ≤ 1 - 69 / 10 ^ 11 := by rw [hk, hu]; norm_num
  have s3 : (1 - 7 / 10 ^ 10) * w * X = k * (B * w + w * (etaMin / 2)) := by rw [hk, hX]; ring
  have s4 : k * (B * w + w * (etaMin / 2)) ≤ k * ((1 + 2 * u) * (T + etaMin / 2) + K * (etaMin / 2)) :=
    mul_le_mul_of_nonneg_left (add_le_add Bw (mul_le_mul_of_nonneg_right up (by linarith))) k0
  have s5 : k * ((1 + 2 * u) * (T + etaMin / 2)) ≤ (1 - 6 / 10 ^ 10) * (T + etaMin / 2) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    refine (mul_le_mul_of_nonneg_right k1 p).trans ?_
    rw [hu]; norm_num
  have s6 : k * (K * (etaMin / 2)) ≤ K * (etaMin / 2) :=
    mul_le_of_le_one_left (mul_nonneg K0 (by linarith)) (k1.trans (by norm_num))
  have s7 : K * (1 / 10 ^ 250 / 10 ^ 250) ≤ etaMin := by
    have a := mul_le_mul_of_nonneg_right K1 (show (0 : ℝ) ≤ 1 / 10 ^ 250 / 10 ^ 250 by positivity)
    refine a.trans (le_trans ?_ eta_big)
    norm_num
  have s8 : (1 - 6 / 10 ^ 10) * (etaMin / 2) ≤ etaMin / 2 := mul_le_of_le_one_left (by linarith) (by norm_num)
  have KE : 0 ≤ K * etaMin := mul_nonneg K0 e0
  have split1 : k * ((1 + 2 * u) * (T + etaMin / 2) + K * (etaMin / 2)) =
      k * ((1 + 2 * u) * (T + etaMin / 2)) + k * (K * (etaMin / 2)) := by ring
  linarith

/-- The sum over the `m` components. -/
lemma comp_low (M : ArithModel) {m : ℕ} (m9 : m ≤ 9) {T : Fin m → Float64Val} {X : Fin m → ℝ} {t : Float64Val}
    {τ : ℝ} (τ0 : 0 ≤ τ) (hT : ∀ c, NonNegOrInf (T c))
    (hX : ∀ c, (T c).IsFin → X c ≤ (1 - 6 / 10 ^ 10) * (T c).val + τ)
    (ht : t ∈ Assume.torch.sum M T) (f : t.IsFin) :
    (∀ c, (T c).IsFin) ∧ ∑ c, X c ≤ (1 - 4 / 10 ^ 10) * t.val + 9 * τ := by
  have u0 := u_nonneg
  have hu := u_val
  have S := Assume.torch.sum_lower M ht hT
  obtain ⟨fT, sl⟩ := S.2 f
  refine ⟨fT, ?_⟩
  have t0 : 0 ≤ t.val := S.1.2 f
  have sum0 : 0 ≤ ∑ c, (T c).val := Finset.sum_nonneg fun c _ => (hT c).2 (fT c)
  have k : (1 : ℝ) - 1 / 10 ^ 14 ≤ (1 - u) ^ (m - 1) := by
    refine le_trans ?_ (bernoulli_one_sub_u _)
    have : ((m - 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show m - 1 ≤ 9 by omega)
    have := mul_le_mul_of_nonneg_right this u0
    have e : (9 : ℝ) * u ≤ 1 / 10 ^ 14 := by rw [hu]; norm_num
    linarith
  have b := (mul_le_mul_of_nonneg_right k sum0).trans sl
  have a := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hX c (fT c)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at a
  have c : (m : ℝ) * τ ≤ 9 * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast m9) τ0
  have d : (1 - 6 / 10 ^ 10) * ∑ c, (T c).val ≤ (1 - 4 / 10 ^ 10) * t.val := by
    have e := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 1 - 4 / 10 ^ 10 by norm_num)
    have g : (1 - 6 / 10 ^ 10) * ∑ c, (T c).val ≤ (1 - 4 / 10 ^ 10) * ((1 - 1 / 10 ^ 14) * ∑ c, (T c).val) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) sum0
    linarith
  linarith

/-- A rounded sum of at most `10^4` numbers `≥ 0`: the exact sum is at most `(1 + 2 * 10^-12)` times the result. -/
lemma sum_up (M : ArithModel) {m : ℕ} (hm : m ≤ 10000) {x : Fin m → Float64Val} {r : Float64Val}
    (h : r ∈ Assume.torch.sum M x) (hx : ∀ i, NonNegOrInf (x i)) (f : r.IsFin) :
    (∀ i, (x i).IsFin) ∧ 0 ≤ r.val ∧ ∑ i, (x i).val ≤ (1 + 2 / 10 ^ 12) * r.val := by
  have u0 := u_nonneg
  have hu := u_val
  have S := Assume.torch.sum_lower M h hx
  obtain ⟨fx, sl⟩ := S.2 f
  have r0 : 0 ≤ r.val := S.1.2 f
  refine ⟨fx, r0, ?_⟩
  have sum0 : 0 ≤ ∑ i, (x i).val := Finset.sum_nonneg fun i _ => (hx i).2 (fx i)
  have k : (1 : ℝ) - 15 / 10 ^ 13 ≤ (1 - u) ^ (m - 1) := by
    refine le_trans ?_ (bernoulli_one_sub_u _)
    have : ((m - 1 : ℕ) : ℝ) ≤ 10000 := by exact_mod_cast (show m - 1 ≤ 10000 by omega)
    have := mul_le_mul_of_nonneg_right this u0
    have e : (10000 : ℝ) * u ≤ 15 / 10 ^ 13 := by rw [hu]; norm_num
    linarith
  have b := (mul_le_mul_of_nonneg_right k sum0).trans sl
  have c := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 12 by norm_num)
  have d : ∑ i, (x i).val ≤ (1 + 2 / 10 ^ 12) * ((1 - 15 / 10 ^ 13) * ∑ i, (x i).val) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left sum0 (by norm_num)
  linarith

/-! ## Cubes and cube roots -/

lemma cube_nni (M : ArithModel) {v : Float64Val} (hv : NonNegOrInf v) : NonNegOrInf (cube M v) :=
  nonNegOrInf_mul_rn M (sq_nni M v) hv

/-- `v <= cube^(1/3) (1 + 2u) + 10^-100`. -/
lemma cube_low (M : ArithModel) {v : Float64Val} (hv : NonNegOrInf v) (f : (cube M v).IsFin) :
    v.IsFin ∧ 0 ≤ v.val ∧ 0 ≤ (cube M v).val ∧
      v.val ≤ (cube M v).val ^ (1 / 3 : ℝ) * (1 + 2 * u) + 1 / 10 ^ 100 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 250 / 10 ^ 73 := eta_le
  obtain ⟨fs, fv⟩ := mul_rn_isFin_args M f
  have v0 : 0 ≤ v.val := hv.2 fv
  have q0 : 0 ≤ (cube M v).val := (cube_nni M hv).2 f
  refine ⟨fv, v0, q0, ?_⟩
  have a : (1 - u) * (v.val * v.val) - etaMin / 2 ≤ (M.mul_rn v v).val := mul_low M fs v0 v0 le_rfl le_rfl
  have s0 : 0 ≤ (M.mul_rn v v).val := (sq_nni M v).2 fs
  have b : (1 - u) * ((M.mul_rn v v).val * v.val) - etaMin / 2 ≤ (cube M v).val :=
    mul_low M f s0 v0 le_rfl le_rfl
  set x := v.val with hx
  set s := (M.mul_rn v v).val with hs
  set q := (cube M v).val with hq
  have low : (1 - 3 * u) * x ^ 3 - etaMin * (x + 1) ≤ q := by
    have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a v0) one_sub_u_nonneg
    have d : 1 - 3 * u ≤ (1 - u) * (1 - u) := by
      have : 0 ≤ u * u := mul_nonneg u0 u0
      linarith
    have g := mul_le_mul_of_nonneg_right d (pow_nonneg v0 3)
    have h : (1 - u) * (etaMin / 2 * x) ≤ etaMin * x := by
      have i := mul_le_of_le_one_left (mul_nonneg (show 0 ≤ etaMin / 2 by linarith) v0) one_sub_u_le_one
      have j := mul_le_mul_of_nonneg_right (show etaMin / 2 ≤ etaMin by linarith) v0
      linarith
    have i : (1 - u) * (((1 - u) * (x * x) - etaMin / 2) * x) =
        (1 - u) * (1 - u) * x ^ 3 - (1 - u) * (etaMin / 2 * x) := by ring
    linarith
  set t := q ^ (1 / 3 : ℝ) with ht
  have t0 : 0 ≤ t := Real.rpow_nonneg q0 _
  have t3 : t ^ 3 = q := by
    have := Real.rpow_inv_natCast_pow q0 (n := 3) (by norm_num)
    rw [ht, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact this
  set y := t * (1 + 2 * u) + 1 / 10 ^ 100 with hy
  have y0 : 0 ≤ y := add_nonneg (mul_nonneg t0 (by linarith)) (by positivity)
  by_contra hcon
  push Not at hcon
  have big : (1 / 10 ^ 100 : ℝ) ≤ x := by
    have : 0 ≤ t * (1 + 2 * u) := mul_nonneg t0 (by linarith)
    linarith
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) big
  -- the loss is small against `x^3`
  have loss : etaMin * (x + 1) ≤ u * x ^ 3 := by
    have x2 : (1 / 10 ^ 100 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) big 2
    have x3 : (1 / 10 ^ 100 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) big 3
    have a1 : etaMin * x ≤ u / 2 * x ^ 3 := by
      have c : etaMin ≤ u / 2 * (1 / 10 ^ 100) ^ 2 := es.trans (by rw [hu]; norm_num)
      have d := mul_le_mul_of_nonneg_left x2 (show 0 ≤ u / 2 by linarith)
      have g := mul_le_mul_of_nonneg_right (c.trans d) x0.le
      have i : u / 2 * x ^ 2 * x = u / 2 * x ^ 3 := by ring
      linarith
    have a2 : etaMin ≤ u / 2 * x ^ 3 := by
      have c : etaMin ≤ u / 2 * (1 / 10 ^ 100) ^ 3 := by
        refine es.trans ?_
        rw [hu]; norm_num
      exact c.trans (mul_le_mul_of_nonneg_left x3 (show 0 ≤ u / 2 by linarith))
    linarith
  have qx : (1 - 4 * u) * x ^ 3 ≤ q := by linarith
  have tx : t * (1 + 2 * u) ≤ x := by
    have : (0 : ℝ) ≤ 1 / 10 ^ 100 := by positivity
    linarith
  have cubed : x ^ 3 ≤ (t * (1 + 2 * u)) ^ 3 := by
    rw [mul_pow, t3]
    have k : 1 ≤ (1 + 2 * u) ^ 3 * (1 - 4 * u) := by rw [hu]; norm_num
    have a := mul_le_mul_of_nonneg_right k (pow_nonneg x0.le 3)
    have b := mul_le_mul_of_nonneg_left qx (pow_nonneg (show 0 ≤ 1 + 2 * u by linarith) 3)
    linarith
  have := (pow_le_pow_iff_left₀ x0.le (mul_nonneg t0 (by linarith)) (by norm_num : (3 : ℕ) ≠ 0)).1 cubed
  have : (0 : ℝ) < 1 / 10 ^ 100 := by positivity
  linarith

end NC

end adjoint.norms
