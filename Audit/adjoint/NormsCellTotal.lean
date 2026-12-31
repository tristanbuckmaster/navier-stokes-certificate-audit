import Audit.adjoint.NormsCellSample

/-!
# `l3_bound`: the sum over the groups (lines 177-179)
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root rv cv)
open adjoint.norms_stage (UP)
open arith.fma_products
open adjoint.norms.NC

namespace adjoint.norms

namespace NC

/-- `X g` is the exact term of group `g`, `Y g` the exact sixth root of the two stored sums, `r g` the stored root,
`t g` the stored factor 1 or 2. -/
lemma total_bound (M : ArithModel) {G : ℕ} (G102 : G ≤ 102) {r t : Fin G → Float64Val} {tv X Y : Fin G → ℝ}
    (twl : ∀ g, (t g).IsFin ∧ (t g).val = tv g) (tv0 : ∀ g, 0 ≤ tv g ∧ tv g ≤ 2)
    (r_nn : ∀ g, NonNegOrInf (r g)) (gb : ∀ g, X g ≤ (1 + 75 / 10 ^ 11) * Y g + 1 / 10 ^ 32)
    (rr : ∀ g, (r g).IsFin → Y g ≤ (1 + 3 / 10 ^ 12) * (r g).val + 1 / 10 ^ 52)
    {total : Float64Val} (htot : total ∈ Assume.torch.sum M fun g => M.mul_rn (r g) (t g))
    (fin : (M.mul_rn total (UP M)).IsFin) :
    0 ≤ (M.mul_rn total (UP M)).val ∧ ∑ g, tv g * X g ≤ (M.mul_rn total (UP M)).val + 45 / 10 ^ 31 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have es := eta_small
  have hu := u_val
  have UPf := UP_low M
  have term_nn : ∀ g, NonNegOrInf (M.mul_rn (r g) (t g)) := fun g =>
    nonNegOrInf_mul_rn M (r_nn g) (nonNegOrInf_of_fin (twl g).1 (by rw [(twl g).2]; exact (tv0 g).1))
  obtain ⟨ftot, -⟩ := mul_rn_isFin_args M fin
  have T := Assume.torch.sum_lower M htot term_nn
  obtain ⟨fterm, tl⟩ := T.2 ftot
  have fr : ∀ g, (r g).IsFin := fun g => (mul_rn_isFin_args M (fterm g)).1
  have t0 : 0 ≤ total.val := T.1.2 ftot
  have r0 : ∀ g, 0 ≤ (r g).val := fun g => (r_nn g).2 (fr g)
  set sr := ∑ g, tv g * (r g).val with hsr
  have sr0 : 0 ≤ sr := Finset.sum_nonneg fun g _ => mul_nonneg (tv0 g).1 (r0 g)
  have group : ∀ g, tv g * X g ≤ (1 + 76 / 10 ^ 11) * (tv g * (r g).val) + 4 / 10 ^ 32 := by
    intro g
    have a := mul_le_mul_of_nonneg_left (rr g (fr g)) (show (0 : ℝ) ≤ 1 + 75 / 10 ^ 11 by bnum)
    have k : (1 + 75 / 10 ^ 11) * (1 + 3 / 10 ^ 12) ≤ (1 + 76 / 10 ^ 11 : ℝ) := by bnum
    have b := mul_le_mul_of_nonneg_right k (r0 g)
    have c : (1 + 75 / 10 ^ 11) * (1 / 10 ^ 52) + 1 / 10 ^ 32 ≤ (2 / 10 ^ 32 : ℝ) := by bnum
    have h := gb g
    have Xb : X g ≤ (1 + 76 / 10 ^ 11) * (r g).val + 2 / 10 ^ 32 := by linarith
    have d := mul_le_mul_of_nonneg_left Xb (tv0 g).1
    have e : tv g * (2 / 10 ^ 32) ≤ 2 * (2 / 10 ^ 32) := mul_le_mul_of_nonneg_right (tv0 g).2 (by bnum)
    linarith
  have vb : ∑ g, tv g * X g ≤ (1 + 76 / 10 ^ 11) * sr + 408 / 10 ^ 32 := by
    refine (Finset.sum_le_sum fun g _ => group g).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have a : (G : ℝ) * (4 / 10 ^ 32) ≤ 102 * (4 / 10 ^ 32) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast G102) (by bnum)
    have b : (102 : ℝ) * (4 / 10 ^ 32) = 408 / 10 ^ 32 := by ring
    linarith
  have term_low : ∀ g, (1 - u) * (tv g * (r g).val) - etaMin / 2 ≤ (M.mul_rn (r g) (t g)).val := by
    intro g
    have a := mul_low M (fterm g) (x := (r g).val) (y := tv g) (r0 g) (tv0 g).1 le_rfl (twl g).2.ge
    rwa [mul_comm (tv g)]
  have sum_low : (1 - u) * sr - 51 * etaMin ≤ ∑ g, (M.mul_rn (r g) (t g)).val := by
    have a := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => term_low g
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at a
    have b : (G : ℝ) * (etaMin / 2) ≤ 102 * (etaMin / 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast G102) (by linarith)
    linarith
  have total_low : (1 - 1 / 10 ^ 13) * sr - 52 * etaMin ≤ total.val := by
    have k : (1 : ℝ) - 2 / 10 ^ 14 ≤ (1 - u) ^ (G - 1) := by
      refine le_trans ?_ (bernoulli_one_sub_u _)
      have : ((G - 1 : ℕ) : ℝ) ≤ 101 := by exact_mod_cast (show G - 1 ≤ 101 by omega)
      have := mul_le_mul_of_nonneg_right this u0
      have e : (101 : ℝ) * u ≤ 2 / 10 ^ 14 := by rw [hu]; bnum
      linarith
    have s0' : 0 ≤ ∑ g, (M.mul_rn (r g) (t g)).val := Finset.sum_nonneg fun g _ => (term_nn g).2 (fterm g)
    have a := (mul_le_mul_of_nonneg_right k s0').trans tl
    have b := mul_le_mul_of_nonneg_left sum_low (show (0 : ℝ) ≤ 1 - 2 / 10 ^ 14 by bnum)
    have c : (1 - 1 / 10 ^ 13) * sr ≤ (1 - 2 / 10 ^ 14) * ((1 - u) * sr) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [hu]; bnum) sr0
    have d : (1 - 2 / 10 ^ 14) * (51 * etaMin) ≤ 51 * etaMin := mul_le_of_le_one_left (by linarith) (by bnum)
    linarith
  have out_low : (1 + 8 / 10 ^ 10) * sr - 100 * etaMin ≤ (M.mul_rn total (UP M)).val := by
    have a : (1 - u) * (total.val * (1 + 9 / 10 ^ 10)) - etaMin / 2 ≤ (M.mul_rn total (UP M)).val :=
      mul_low M fin t0 (by bnum) le_rfl UPf.2
    have k : (1 + 85 / 10 ^ 11 : ℝ) ≤ (1 - u) * (1 + 9 / 10 ^ 10) := by rw [hu]; bnum
    have b := mul_le_mul_of_nonneg_right k t0
    have c := mul_le_mul_of_nonneg_left total_low (show (0 : ℝ) ≤ 1 + 85 / 10 ^ 11 by bnum)
    have d : (1 + 8 / 10 ^ 10) * sr ≤ (1 + 85 / 10 ^ 11) * ((1 - 1 / 10 ^ 13) * sr) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by bnum) sr0
    have e : (1 + 85 / 10 ^ 11) * (52 * etaMin) ≤ 53 * etaMin := by
      have : (1 + 85 / 10 ^ 11 : ℝ) * (52 * etaMin) = ((1 + 85 / 10 ^ 11) * 52) * etaMin := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by bnum) e0
    linarith
  have last : (408 : ℝ) / 10 ^ 32 + 100 * etaMin ≤ 45 / 10 ^ 31 := by
    have a : (100 : ℝ) * (1 / 10 ^ 323) ≤ 1 / 10 ^ 32 := by bnum
    have b : (408 : ℝ) / 10 ^ 32 + 1 / 10 ^ 32 ≤ 45 / 10 ^ 31 := by bnum
    linarith
  have mono : (1 + 76 / 10 ^ 11) * sr ≤ (1 + 8 / 10 ^ 10) * sr := mul_le_mul_of_nonneg_right (by bnum) sr0
  have nn : 0 ≤ (M.mul_rn total (UP M)).val := by
    rw [mul_rn_val M fin]
    exact rn_nonneg M (mul_nonneg t0 (le_trans (by bnum) UPf.2))
  exact ⟨nn, by linarith⟩

end NC

end adjoint.norms
