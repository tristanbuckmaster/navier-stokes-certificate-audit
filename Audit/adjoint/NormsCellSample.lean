import Audit.adjoint.NormsCellSteps

/-!
# `l3_bound` of `adjoint/norms.py`: one sample, one error, one modulus

Helpers for `l3_bound.contract` (`NormsCellBound.lean`).
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root rv cv)
open adjoint.norms_stage (UP)
open arith.fma_products
open adjoint.norms.NC

namespace adjoint.norms

namespace NC

/-- A sum over the rows of `coef` is a sum over the modes of the group. -/
lemma sum_extend {α β : Type*} [Fintype α] [AddCommMonoid β] {W : ℕ} {f : α → ℕ} (inj : Function.Injective f)
    (lt : ∀ a, f a < W) (v : α → ComplexF) (z : ComplexF) (F : Fin W → ComplexF → β) (F0 : ∀ j, F j z = 0) :
    ∑ j : Fin W, F j (Function.extend f v (fun _ => z) j.val) = ∑ a, F ⟨f a, lt a⟩ (v a) := by
  classical
  have inj' : Function.Injective fun a => (⟨f a, lt a⟩ : Fin W) := fun a b h => inj (Fin.mk.inj h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun a => (⟨f a, lt a⟩ : Fin W)))]
  · rw [Finset.sum_image fun a _ b _ h => inj' h]
    exact Finset.sum_congr rfl fun a _ => by rw [inj.extend_apply]
  · intro j _ hj
    rw [Function.extend_apply', F0]
    rintro ⟨a, ha⟩
    exact hj (Finset.mem_image.2 ⟨a, Finset.mem_univ _, Fin.ext ha⟩)

lemma stored_val {K : ℕ} (mid : Fin K → ComplexF) (z : Fin K → ℂ) (p : Fin K × Bool) :
    ‖(stored mid p).val‖ = ‖(mid p.1).val‖ ∧
    ‖(stored mid p).val - exactMode z p‖ = ‖(mid p.1).val - z p.1‖ := by
  unfold stored exactMode
  cases p.2
  · exact ⟨rfl, rfl⟩
  · have e : ComplexF.val ((mid p.1).1, (mid p.1).2.neg) = (starRingEnd ℂ) (mid p.1).val := by
      apply Complex.ext <;> simp [ComplexF.val, val_neg]
    simp only [if_true]
    rw [e, ← map_sub, Complex.norm_conj, Complex.norm_conj]
    exact ⟨rfl, rfl⟩

/-- The error of one entry of `f` against the exact sample: `rows`: `x j` the roots as stored, `rt p` the exact ones,
`y p` the stored values of the modes, `ex p` the exact ones, `e p` their radii. -/
lemma sample_error {α : Type} [Fintype α] {W : ℕ} (hα : Fintype.card α ≤ 201) {f : ℂ} {x : α → ℂ}
    {rt y ex : α → ℂ} {e : α → ℝ} {Sf : ℂ} (hS : Sf = ∑ a, x a * y a)
    (hf : ‖f - Sf‖ ≤ (4 * W + 1) * u * (∑ a, ‖y a‖) + 2000 * etaMin)
    (hx : ∀ a, ‖x a - rt a‖ ≤ 2 * u) (hr : ∀ a, ‖rt a‖ = 1)
    (hy : ∀ a, ‖y a - ex a‖ ≤ e a + 16 * etaMin) :
    ‖∑ a, rt a * ex a‖ ≤ ‖f‖ + (∑ a, (e a + (4 * W + 4) * u * ‖y a‖)) + 6000 * etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have one : ∀ a, ‖x a * y a - rt a * ex a‖ ≤ 2 * u * ‖y a‖ + (e a + 16 * etaMin) := by
    intro a
    have s : x a * y a - rt a * ex a = (x a - rt a) * y a + rt a * (y a - ex a) := by ring
    rw [s]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hx a) (norm_nonneg _)
    · rw [norm_mul, hr, one_mul]; exact hy a
  have d : ‖Sf - ∑ a, rt a * ex a‖ ≤ ∑ a, (2 * u * ‖y a‖ + (e a + 16 * etaMin)) := by
    rw [hS, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => one a)
  have t : ‖∑ a, rt a * ex a‖ ≤ ‖f‖ + ‖f - Sf‖ + ‖Sf - ∑ a, rt a * ex a‖ := by
    have a := norm_le_norm_add_norm_sub' (∑ a, rt a * ex a) Sf
    have b := norm_le_norm_add_norm_sub' Sf f
    rw [norm_sub_rev (∑ a, rt a * ex a) Sf] at a
    rw [norm_sub_rev Sf f] at b
    linarith
  have collect : (4 * W + 1) * u * (∑ a, ‖y a‖) + ∑ a, (2 * u * ‖y a‖ + (e a + 16 * etaMin)) ≤
      (∑ a, (e a + (4 * W + 4) * u * ‖y a‖)) + 16 * Fintype.card α * etaMin := by
    have c : (16 : ℝ) * Fintype.card α * etaMin = ∑ _a : α, 16 * etaMin := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [c, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have n := mul_nonneg u0 (norm_nonneg (y a))
    linarith
  have card : (16 : ℝ) * Fintype.card α * etaMin ≤ 4000 * etaMin :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 16 * Fintype.card α ≤ 4000 by omega)) e0
  linarith

/-- The charged error of the group from below: `lift`, its sum over the components, times the largest root of `cw`,
times `UP`. -/
lemma err_low (M : ArithModel) {C : ℕ} (hC : C ≤ 9) {lift : Fin C → Float64Val} {E : Fin C → ℝ}
    {slift cmax : Float64Val} {cm : ℝ} (E0 : ∀ c, 0 ≤ E c) (ln : ∀ c, NonNegOrInf (lift c))
    (low : ∀ c, (lift c).IsFin → (1 - 2 / 10 ^ 12) * E c - 6000 * etaMin ≤ (lift c).val)
    (hs : slift ∈ Assume.torch.sum M lift) (cn : NonNegOrInf cmax) (hcm : cmax.IsFin → cmax.val = cm)
    (cm1 : cmax.IsFin → cm ≤ 10 ^ 20)
    (fin : (M.mul_rn (M.mul_rn slift (M.sqrt_rn cmax)) (UP M)).IsFin) :
    slift.IsFin ∧ cmax.IsFin ∧ (∀ c, (lift c).IsFin) ∧
      Real.sqrt cm * (∑ c, E c) - 1 / 10 ^ 300 ≤ (M.mul_rn (M.mul_rn slift (M.sqrt_rn cmax)) (UP M)).val := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have es := eta_small
  have hu := u_val
  obtain ⟨fp, -⟩ := mul_rn_isFin_args M fin
  obtain ⟨fsl, fsq⟩ := mul_rn_isFin_args M fp
  obtain ⟨fcm, cm0, slow⟩ := sqrt_low M fsq
  have S := Assume.torch.sum_lower M hs ln
  obtain ⟨fl, sl⟩ := S.2 fsl
  refine ⟨fsl, fcm, fl, ?_⟩
  have ev := hcm fcm
  rw [ev] at cm0 slow
  have cm1' := cm1 fcm
  set s := (M.sqrt_rn cmax).val with hsd
  set L := slift.val with hL
  have L0 : 0 ≤ L := S.1.2 fsl
  have s0 : 0 ≤ s := (sqrt_nni M cn).2 fsq
  have q0 : 0 ≤ Real.sqrt cm := Real.sqrt_nonneg _
  have q1 : Real.sqrt cm ≤ 10 ^ 10 := by
    rw [Real.sqrt_le_left (by bnum)]
    exact cm1'.trans (by bnum)
  have s1 : s ≤ 2 * 10 ^ 10 := by
    have a : s = M.rn (Real.sqrt cm) := by rw [hsd, sqrt_rn_val M fsq, ev]
    have b := rn_le M q0
    have c : u * Real.sqrt cm ≤ 1 / 10 ^ 15 * 10 ^ 10 :=
      mul_le_mul (by rw [hu]; bnum) q1 q0 (by bnum)
    have d : (1 : ℝ) / 10 ^ 323 ≤ 1 := by bnum
    have k : (1 : ℝ) / 10 ^ 15 * 10 ^ 10 ≤ 1 := by bnum
    rw [a]
    have g : (10 : ℝ) ^ 10 + 2 ≤ 2 * 10 ^ 10 := by bnum
    linarith
  set SE := ∑ c, E c with hSE
  have SE0 : 0 ≤ SE := Finset.sum_nonneg fun c _ => E0 c
  -- the sum over the components
  have Lb : (1 - 3 / 10 ^ 12) * SE - 54000 * etaMin ≤ L := by
    have a : (1 - 2 / 10 ^ 12) * SE - 54000 * etaMin ≤ ∑ c, (lift c).val := by
      have b := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => low c (fl c)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at b
      have c : (C : ℝ) * (6000 * etaMin) ≤ 9 * (6000 * etaMin) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by linarith)
      linarith
    have k : (1 : ℝ) - 1 / 10 ^ 13 ≤ (1 - u) ^ (C - 1) := by
      refine le_trans ?_ (bernoulli_one_sub_u _)
      have : ((C - 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show C - 1 ≤ 9 by omega)
      have := mul_le_mul_of_nonneg_right this u0
      have e : (9 : ℝ) * u ≤ 1 / 10 ^ 13 := by rw [hu]; bnum
      linarith
    have sum0 : 0 ≤ ∑ c, (lift c).val := Finset.sum_nonneg fun c _ => (ln c).2 (fl c)
    have b := (mul_le_mul_of_nonneg_right k sum0).trans sl
    have c := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 1 - 1 / 10 ^ 13 by bnum)
    have d : (1 - 3 / 10 ^ 12) * SE ≤ (1 - 1 / 10 ^ 13) * ((1 - 2 / 10 ^ 12) * SE) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by bnum) SE0
    have g : (1 - 1 / 10 ^ 13) * (54000 * etaMin) ≤ 54000 * etaMin :=
      mul_le_of_le_one_left (by linarith) (by bnum)
    linarith
  obtain ⟨-, hU⟩ := UP_low M
  have p0 : 0 ≤ (M.mul_rn slift (M.sqrt_rn cmax)).val := by
    rw [mul_rn_val M fp]; exact rn_nonneg M (mul_nonneg L0 s0)
  have plow : (1 - u) * (L * s) - etaMin / 2 ≤ (M.mul_rn slift (M.sqrt_rn cmax)).val :=
    mul_low M fp L0 s0 le_rfl le_rfl
  set p := (M.mul_rn slift (M.sqrt_rn cmax)).val with hp
  have elow : (1 - u) * (p * (1 + 9 / 10 ^ 10)) - etaMin / 2 ≤
      (M.mul_rn (M.mul_rn slift (M.sqrt_rn cmax)) (UP M)).val :=
    mul_low M fin p0 (by bnum) le_rfl hU
  have e1 : (1 + 8 / 10 ^ 10) * p - etaMin / 2 ≤
      (M.mul_rn (M.mul_rn slift (M.sqrt_rn cmax)) (UP M)).val := by
    have k : (1 + 8 / 10 ^ 10 : ℝ) ≤ (1 - u) * (1 + 9 / 10 ^ 10) := by rw [hu]; bnum
    have := mul_le_mul_of_nonneg_right k p0
    linarith
  have e2 : (1 + 7 / 10 ^ 10) * (L * s) - 2 * etaMin ≤
      (M.mul_rn (M.mul_rn slift (M.sqrt_rn cmax)) (UP M)).val := by
    have k : (1 + 7 / 10 ^ 10 : ℝ) ≤ (1 + 8 / 10 ^ 10) * (1 - u) := by rw [hu]; bnum
    have a := mul_le_mul_of_nonneg_right k (mul_nonneg L0 s0)
    have b := mul_le_mul_of_nonneg_left plow (show (0 : ℝ) ≤ 1 + 8 / 10 ^ 10 by bnum)
    have c : (1 + 8 / 10 ^ 10) * (etaMin / 2) ≤ etaMin := by
      have : (1 + 8 / 10 ^ 10 : ℝ) * (etaMin / 2) ≤ 2 * (etaMin / 2) :=
        mul_le_mul_of_nonneg_right (by bnum) (by linarith)
      linarith
    linarith
  -- against the exact sum
  have a : ((1 - 3 / 10 ^ 12) * SE - 54000 * etaMin) * s ≤ L * s := mul_le_mul_of_nonneg_right Lb s0
  have b : (1 - 3 / 10 ^ 12) * SE * ((1 - u) * Real.sqrt cm) ≤ (1 - 3 / 10 ^ 12) * SE * s :=
    mul_le_mul_of_nonneg_left slow (mul_nonneg (by bnum) SE0)
  have c : 54000 * etaMin * s ≤ 54000 * etaMin * (2 * 10 ^ 10) :=
    mul_le_mul_of_nonneg_left s1 (by linarith)
  have d : Real.sqrt cm * SE ≤ (1 + 7 / 10 ^ 10) * ((1 - 3 / 10 ^ 12) * SE * ((1 - u) * Real.sqrt cm)) := by
    have k : (1 : ℝ) ≤ (1 + 7 / 10 ^ 10) * ((1 - 3 / 10 ^ 12) * (1 - u)) := by rw [hu]; bnum
    have := mul_le_mul_of_nonneg_right k (mul_nonneg q0 SE0)
    linarith
  have g := mul_le_mul_of_nonneg_left (show (1 - 3 / 10 ^ 12) * SE * ((1 - u) * Real.sqrt cm) -
    54000 * etaMin * (2 * 10 ^ 10) ≤ L * s by linarith) (show (0 : ℝ) ≤ 1 + 7 / 10 ^ 10 by bnum)
  have tiny : (1 + 7 / 10 ^ 10) * (54000 * etaMin * (2 * 10 ^ 10)) + 2 * etaMin ≤ (1 / 10 ^ 300 : ℝ) := by
    have a : (1 + 7 / 10 ^ 10) * (54000 * etaMin * (2 * 10 ^ 10)) + 2 * etaMin =
        ((1 + 7 / 10 ^ 10) * 54000 * (2 * 10 ^ 10) + 2) * etaMin := by ring
    rw [a]
    refine (mul_le_mul_of_nonneg_left es (by bnum)).trans ?_
    bnum
  linarith

/-- The computed modulus of the group at one sample, from below: `T = Σ_c cw_c |f_c|^2`. -/
lemma modulus_low (M : ArithModel) {C : ℕ} (hC : C ≤ 9) {re im cw : Fin C → Float64Val} {S : Float64Val}
    (cn : ∀ c, NonNegOrInf (cw c)) (c1 : ∀ c, (cw c).IsFin → (cw c).val ≤ 10 ^ 20)
    (hS : S ∈ Assume.torch.sum M fun c =>
      M.mul_rn (M.add_rn (M.mul_rn (re c) (re c)) (M.mul_rn (im c) (im c))) (cw c))
    (fin : (M.sqrt_rn S).IsFin) :
    S.IsFin ∧ (∀ c, (re c).IsFin ∧ (im c).IsFin ∧ (cw c).IsFin) ∧
      Real.sqrt (∑ c, (cw c).val * ((re c).val ^ 2 + (im c).val ^ 2)) ≤
        (1 + 1 / 10 ^ 12) * (M.sqrt_rn S).val + 1 / 10 ^ 150 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have es := eta_small
  have hu := u_val
  have Pn : ∀ c, NonNegOrInf (M.add_rn (M.mul_rn (re c) (re c)) (M.mul_rn (im c) (im c))) := fun c =>
    nonNegOrInf_add_rn M (sq_nni M _) (sq_nni M _)
  have Qn : ∀ c, NonNegOrInf (M.mul_rn (M.add_rn (M.mul_rn (re c) (re c)) (M.mul_rn (im c) (im c))) (cw c)) :=
    fun c => nonNegOrInf_mul_rn M (Pn c) (cn c)
  obtain ⟨fS, -, slow⟩ := sqrt_low M fin
  have T := Assume.torch.sum_lower M hS Qn
  obtain ⟨fQ, sl⟩ := T.2 fS
  have fP := fun c => mul_rn_isFin_args M (fQ c)
  have fsq := fun c => add_rn_isFin_args M (fP c).1
  have fre : ∀ c, (re c).IsFin := fun c => (mul_rn_isFin_args M (fsq c).1).1
  have fim : ∀ c, (im c).IsFin := fun c => (mul_rn_isFin_args M (fsq c).2).1
  refine ⟨fS, fun c => ⟨fre c, fim c, (fP c).2⟩, ?_⟩
  set R : Fin C → ℝ := fun c => (re c).val ^ 2 + (im c).val ^ 2 with hR
  have one : ∀ c, (1 - u) ^ 3 * ((cw c).val * R c) - (10 ^ 20 + 1) * etaMin ≤
      (M.mul_rn (M.add_rn (M.mul_rn (re c) (re c)) (M.mul_rn (im c) (im c))) (cw c)).val := by
    intro c
    have a : (1 - u) * ((re c).val * (re c).val) - etaMin / 2 ≤ (M.mul_rn (re c) (re c)).val := by
      rw [mul_rn_val M (fsq c).1]; exact rn_ge M (mul_self_nonneg _)
    have b : (1 - u) * ((im c).val * (im c).val) - etaMin / 2 ≤ (M.mul_rn (im c) (im c)).val := by
      rw [mul_rn_val M (fsq c).2]; exact rn_ge M (mul_self_nonneg _)
    obtain ⟨-, -, -, -, d⟩ := add_low M (fP c).1 (sq_nni M (re c)) (sq_nni M (im c))
    have P : (1 - u) ^ 2 * R c - etaMin ≤
        (M.add_rn (M.mul_rn (re c) (re c)) (M.mul_rn (im c) (im c))).val := by
      have g := mul_le_mul_of_nonneg_left (add_le_add a b) one_sub_u_nonneg
      have h : (1 - u) * etaMin ≤ etaMin := mul_le_of_le_one_left e0 one_sub_u_le_one
      have i : (1 - u) * ((1 - u) * ((re c).val * (re c).val) - etaMin / 2 +
          ((1 - u) * ((im c).val * (im c).val) - etaMin / 2)) = (1 - u) ^ 2 * R c - (1 - u) * etaMin := by
        simp only [hR]; ring
      linarith
    have w0 : 0 ≤ (cw c).val := (cn c).2 (fP c).2
    have P0 : 0 ≤ (M.add_rn (M.mul_rn (re c) (re c)) (M.mul_rn (im c) (im c))).val := (Pn c).2 (fP c).1
    have Q : (1 - u) * ((M.add_rn (M.mul_rn (re c) (re c)) (M.mul_rn (im c) (im c))).val * (cw c).val) -
        etaMin / 2 ≤ (M.mul_rn (M.add_rn (M.mul_rn (re c) (re c)) (M.mul_rn (im c) (im c))) (cw c)).val :=
      mul_low M (fQ c) P0 w0 le_rfl le_rfl
    have g := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right P w0) one_sub_u_nonneg
    have h : (1 - u) * (etaMin * (cw c).val) ≤ 10 ^ 20 * etaMin := by
      have a := mul_le_of_le_one_left (mul_nonneg e0 w0) one_sub_u_le_one
      have b := mul_le_mul_of_nonneg_left (c1 c (fP c).2) e0
      linarith
    have i : (1 - u) * (((1 - u) ^ 2 * R c - etaMin) * (cw c).val) =
        (1 - u) ^ 3 * ((cw c).val * R c) - (1 - u) * (etaMin * (cw c).val) := by ring
    linarith
  set Tx := ∑ c, (cw c).val * R c with hTx
  have Tx0 : 0 ≤ Tx := Finset.sum_nonneg fun c _ =>
    mul_nonneg ((cn c).2 (fP c).2) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have S0 : 0 ≤ S.val := T.1.2 fS
  have SQ : (1 - 1 / 10 ^ 13) * Tx - 1 / 10 ^ 302 ≤ S.val := by
    have a : (1 - u) ^ 3 * Tx - 9 * ((10 ^ 20 + 1) * etaMin) ≤ ∑ c,
        (M.mul_rn (M.add_rn (M.mul_rn (re c) (re c)) (M.mul_rn (im c) (im c))) (cw c)).val := by
      have b := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => one c
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at b
      have c : (C : ℝ) * ((10 ^ 20 + 1) * etaMin) ≤ 9 * ((10 ^ 20 + 1) * etaMin) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (mul_nonneg (by bnum) e0)
      linarith
    have k : (1 : ℝ) - 1 / 10 ^ 14 ≤ (1 - u) ^ (C - 1) := by
      refine le_trans ?_ (bernoulli_one_sub_u _)
      have : ((C - 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show C - 1 ≤ 9 by omega)
      have := mul_le_mul_of_nonneg_right this u0
      have e : (9 : ℝ) * u ≤ 1 / 10 ^ 14 := by rw [hu]; bnum
      linarith
    have sum0 : 0 ≤ ∑ c, (M.mul_rn (M.add_rn (M.mul_rn (re c) (re c)) (M.mul_rn (im c) (im c))) (cw c)).val :=
      Finset.sum_nonneg fun c _ => (Qn c).2 (fQ c)
    have b := (mul_le_mul_of_nonneg_right k sum0).trans sl
    have c := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 1 - 1 / 10 ^ 14 by bnum)
    have d : (1 - 1 / 10 ^ 13) * Tx ≤ (1 - 1 / 10 ^ 14) * ((1 - u) ^ 3 * Tx) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [hu]; bnum) Tx0
    have g : (1 - 1 / 10 ^ 14) * (9 * ((10 ^ 20 + 1) * etaMin)) ≤ 1 / 10 ^ 302 := by
      have a : (1 - 1 / 10 ^ 14) * (9 * ((10 ^ 20 + 1) * etaMin)) =
          ((1 - 1 / 10 ^ 14) * (9 * (10 ^ 20 + 1))) * etaMin := by ring
      rw [a]
      refine (mul_le_mul_of_nonneg_left es (by bnum)).trans ?_
      bnum
    linarith
  have up : Tx ≤ (1 + 2 / 10 ^ 13) * S.val + 1 / 10 ^ 301 := by
    have a := mul_le_mul_of_nonneg_left SQ (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 13 by bnum)
    have b : Tx ≤ (1 + 2 / 10 ^ 13) * ((1 - 1 / 10 ^ 13) * Tx) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left Tx0 (by bnum)
    have c : (1 + 2 / 10 ^ 13) * (1 / 10 ^ 302) ≤ (1 / 10 ^ 301 : ℝ) := by bnum
    linarith
  have root : Real.sqrt Tx ≤ (1 + 2 / 10 ^ 13) * Real.sqrt S.val + 1 / 10 ^ 150 := by
    rw [Real.sqrt_le_left (add_nonneg (mul_nonneg (by bnum) (Real.sqrt_nonneg _)) (by bnum))]
    refine up.trans ?_
    rw [add_sq, mul_pow, Real.sq_sqrt S0]
    have a : (1 + 2 / 10 ^ 13) * S.val ≤ (1 + 2 / 10 ^ 13) ^ 2 * S.val :=
      mul_le_mul_of_nonneg_right (by bnum) S0
    have b : (1 / 10 ^ 301 : ℝ) ≤ (1 / 10 ^ 150) ^ 2 := by bnum
    have c : 0 ≤ 2 * ((1 + 2 / 10 ^ 13) * Real.sqrt S.val) * (1 / 10 ^ 150 : ℝ) :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (by bnum) (Real.sqrt_nonneg _))) (by bnum)
    linarith
  refine root.trans (add_le_add ?_ le_rfl)
  have m0 : 0 ≤ (M.sqrt_rn S).val := le_trans (mul_nonneg one_sub_u_nonneg (Real.sqrt_nonneg _)) slow
  have a : Real.sqrt S.val ≤ (1 + 2 * u) * (M.sqrt_rn S).val := by
    have c : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; bnum
    have d := mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg S.val)
    have g := mul_le_mul_of_nonneg_left slow (show 0 ≤ 1 + 2 * u by linarith)
    linarith
  have b := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 13 by bnum)
  have k : (1 + 2 / 10 ^ 13) * (1 + 2 * u) ≤ 1 + 1 / 10 ^ 12 := by rw [hu]; bnum
  have c := mul_le_mul_of_nonneg_right k m0
  linarith

end NC
