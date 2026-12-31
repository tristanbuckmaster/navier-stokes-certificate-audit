import Mathlib
import NSOrbit.Statements.ChebyshevSeries
import NSOrbit.Proofs.Sup46aMain

open scoped BigOperators
open Polynomial

namespace NSOrbit.Sup46cMain

def aliasIdx (n k : ℕ) : ℕ :=
  let m := k % (2 * n)
  if m ≤ n then m else 2 * n - m

lemma aliasIdx_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : aliasIdx n k ≤ n := by
  unfold aliasIdx
  dsimp only
  split_ifs with h
  · exact h
  · have hlt : k % (2 * n) < 2 * n := Nat.mod_lt k (by omega)
    omega

lemma aliasIdx_eq_self {n k : ℕ} (hk : k ≤ n) : aliasIdx n k = k := by
  unfold aliasIdx
  dsimp only
  by_cases hn : n = 0
  · subst hn
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  · have hmod : k % (2 * n) = k := Nat.mod_eq_of_lt (by omega)
    rw [hmod, if_pos hk]

lemma cos_aliasIdx {n : ℕ} (hn : 1 ≤ n) (k j : ℕ) :
    Real.cos ((k : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ))) =
      Real.cos ((aliasIdx n k : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set m : ℕ := k % (2 * n)
  set q : ℕ := k / (2 * n)
  have hkq : k = 2 * n * q + m := (Nat.div_add_mod k (2 * n)).symm
  have h1 : Real.cos ((k : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ))) =
      Real.cos ((m : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ))) := by
    have heq : (k : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) =
        (m : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) + ((q * j : ℕ) : ℤ) * (2 * Real.pi) := by
      rw [hkq]
      push_cast
      field_simp [hn_ne]
      ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  rw [h1]
  unfold aliasIdx
  dsimp only
  change Real.cos ((m : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ))) =
    Real.cos (((if m ≤ n then m else 2 * n - m) : ℕ) * ((j : ℝ) * Real.pi / (n : ℝ)))
  split_ifs with h
  · rfl
  · have hle : m ≤ 2 * n := le_of_lt (Nat.mod_lt k (by omega))
    have heq : ((2 * n - m : ℕ) : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) =
        -((m : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ))) + ((j : ℕ) : ℤ) * (2 * Real.pi) := by
      rw [Nat.cast_sub hle]
      push_cast
      field_simp [hn_ne]
      ring
    rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_neg]

lemma eval_T_aliasIdx_node {n : ℕ} (hn : 1 ≤ n) (k j : ℕ) :
    (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (Polynomial.Chebyshev.node n j : ℂ) =
      (Polynomial.Chebyshev.T ℂ (aliasIdx n k : ℤ)).eval (Polynomial.Chebyshev.node n j : ℂ) := by
  rw [← Polynomial.Chebyshev.complex_ofReal_eval_T,
      ← Polynomial.Chebyshev.complex_ofReal_eval_T,
      Polynomial.Chebyshev.node,
      Polynomial.Chebyshev.T_real_cos,
      Polynomial.Chebyshev.T_real_cos]
  simp only [Int.cast_natCast]
  rw [cos_aliasIdx hn k j]

lemma norm_eval_T_le_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    ‖(Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ)‖ ≤ 1 := by
  rw [← Polynomial.Chebyshev.complex_ofReal_eval_T, Complex.norm_real]
  have hcos : x = Real.cos (Real.arccos x) := (Real.cos_arccos hx.1 hx.2).symm
  conv_lhs => rw [hcos]
  rw [Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

lemma evalPolyE_eq_of_eq_on_nodes {E : Type} [AddCommGroup E] [Module ℂ E]
    {n : ℕ} {c₁ c₂ : Fin (n + 1) → E}
    (h : ∀ j ≤ n,
      evalPolyE c₁ (Polynomial.Chebyshev.node n j : ℂ) =
        evalPolyE c₂ (Polynomial.Chebyshev.node n j : ℂ))
    (z : ℂ) : evalPolyE c₁ z = evalPolyE c₂ z := by
  let s : Finset (Fin (n + 1)) := Finset.univ
  let v : Fin (n + 1) → ℂ := fun i => (Polynomial.Chebyshev.node n i.val : ℂ)
  have hvs : Set.InjOn v s := by
    intro i _ j _ hij
    have hreal : Polynomial.Chebyshev.node n i.val = Polynomial.Chebyshev.node n j.val :=
      Complex.ofReal_injective hij
    have hinj := (Polynomial.Chebyshev.strictAntiOn_node n).injOn
    have hval : i.val = j.val := hinj
      (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt))
      hreal
    exact Fin.ext hval
  have expand : ∀ c : Fin (n + 1) → E,
      evalPolyE c z = ∑ j : Fin (n + 1), (Lagrange.basis s v j).eval z • evalPolyE c (v j) := by
    intro c
    have hpow : ∀ k : Fin (n + 1),
        z ^ k.val = ∑ j : Fin (n + 1), (v j) ^ k.val * (Lagrange.basis s v j).eval z := by
      intro k
      have hdeg : ((X : ℂ[X]) ^ k.val).degree < s.card := by
        rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast k.isLt
      have hinterp := Lagrange.eq_interpolate hvs hdeg
      have hev := congrArg (Polynomial.eval z) hinterp
      rw [Polynomial.eval_pow, Polynomial.eval_X, Lagrange.interpolate_apply,
          Polynomial.eval_finsetSum] at hev
      rw [hev]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simp only [evalPolyE]
    calc
      ∑ k : Fin (n + 1), z ^ k.val • c k
          = ∑ k : Fin (n + 1),
              (∑ j : Fin (n + 1), (v j) ^ k.val * (Lagrange.basis s v j).eval z) • c k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hpow k]
      _ = ∑ k : Fin (n + 1), ∑ j : Fin (n + 1),
              ((Lagrange.basis s v j).eval z * (v j) ^ k.val) • c k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_comm]
      _ = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
              (Lagrange.basis s v j).eval z • ((v j) ^ k.val • c k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => mul_smul _ _ _
      _ = ∑ j : Fin (n + 1), (Lagrange.basis s v j).eval z •
              ∑ k : Fin (n + 1), (v j) ^ k.val • c k := by
            refine Finset.sum_congr rfl fun j _ => (Finset.smul_sum).symm
  rw [expand c₁, expand c₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j.val (Nat.lt_succ_iff.mp j.isLt)]

lemma evalPolyE_coeff_smul {E : Type} [AddCommGroup E] [Module ℂ E]
    {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ n) (v : E) (z : ℂ) :
    evalPolyE (fun i : Fin (n + 1) => P.coeff i.val • v) z = P.eval z • v := by
  simp only [evalPolyE]
  calc
    ∑ i : Fin (n + 1), z ^ i.val • (P.coeff i.val • v)
        = ∑ i : Fin (n + 1), (P.coeff i.val * z ^ i.val) • v := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, mul_comm]
    _ = (∑ i : Fin (n + 1), P.coeff i.val * z ^ i.val) • v := (Finset.sum_smul).symm
    _ = (∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i) • v := by
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun i => P.coeff i * z ^ i) (n + 1)
    _ = P.eval z • v := by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]

lemma evalPolyE_chebCombo {E : Type} [AddCommGroup E] [Module ℂ E]
    {n : ℕ} (b : Fin (n + 1) → E) (z : ℂ) :
    evalPolyE
      (fun i : Fin (n + 1) => ∑ r : Fin (n + 1), (Polynomial.Chebyshev.T ℂ (r.val : ℤ)).coeff i.val • b r)
      z =
    ∑ r : Fin (n + 1), (Polynomial.Chebyshev.T ℂ (r.val : ℤ)).eval z • b r := by
  simp only [evalPolyE]
  calc
    ∑ i : Fin (n + 1), z ^ i.val •
        ∑ r : Fin (n + 1), (Polynomial.Chebyshev.T ℂ (r.val : ℤ)).coeff i.val • b r
        = ∑ i : Fin (n + 1), ∑ r : Fin (n + 1),
            z ^ i.val • ((Polynomial.Chebyshev.T ℂ (r.val : ℤ)).coeff i.val • b r) := by
          refine Finset.sum_congr rfl fun i _ => Finset.smul_sum
    _ = ∑ r : Fin (n + 1), ∑ i : Fin (n + 1),
            z ^ i.val • ((Polynomial.Chebyshev.T ℂ (r.val : ℤ)).coeff i.val • b r) :=
          Finset.sum_comm
    _ = ∑ r : Fin (n + 1), (Polynomial.Chebyshev.T ℂ (r.val : ℤ)).eval z • b r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hdeg : (Polynomial.Chebyshev.T ℂ (r.val : ℤ)).natDegree ≤ n := by
            rw [Polynomial.Chebyshev.natDegree_T]
            simpa using Nat.lt_succ_iff.mp r.isLt
          exact evalPolyE_coeff_smul hdeg (b r) z

lemma tsum_inv_pow_tail {ρ : ℝ} (hρ : 1 < ρ) (n : ℕ) :
    HasSum (fun j : ℕ => ρ ^ (-((j + (n + 1) : ℕ) : ℤ))) (ρ ^ (-(n : ℤ)) / (ρ - 1)) := by
  have hρ_pos : 0 < ρ := by linarith
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hsub_ne : ρ - 1 ≠ 0 := ne_of_gt (by linarith)
  have hinv_nonneg : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ_pos.le
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hgeom : HasSum (fun j : ℕ => (ρ⁻¹) ^ j) (1 - ρ⁻¹)⁻¹ :=
    hasSum_geometric_of_lt_one hinv_nonneg hinv_lt
  have hmul : HasSum (fun j : ℕ => (ρ⁻¹) ^ (n + 1) * (ρ⁻¹) ^ j)
      ((ρ⁻¹) ^ (n + 1) * (1 - ρ⁻¹)⁻¹) := hgeom.mul_left ((ρ⁻¹) ^ (n + 1))
  have hfn : (fun j : ℕ => (ρ⁻¹) ^ (n + 1) * (ρ⁻¹) ^ j) =
      (fun j : ℕ => ρ ^ (-((j + (n + 1) : ℕ) : ℤ))) := by
    funext j
    rw [← pow_add, add_comm (n + 1) j, zpow_neg, zpow_natCast, inv_pow]
  have hval : (ρ⁻¹) ^ (n + 1) * (1 - ρ⁻¹)⁻¹ = ρ ^ (-(n : ℤ)) / (ρ - 1) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
    field_simp [hρ_ne, hsub_ne]
    ring
  rw [hfn, hval] at hmul
  exact hmul

end NSOrbit.Sup46cMain

namespace NSOrbit

theorem sup_46c : SUP_46c := by
  intro E _ _ _ ρ M U f n hρ hM hn hU hsub hf hbound
  have ⟨hsum, _, ha0, hak⟩ := sup_46a E ρ M U f hρ hM hU hsub hf hbound
  let a : ℕ → E := chebCoeff ρ f
  have hρ_pos : 0 < ρ := by linarith
  have hinv_nonneg : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ_pos.le
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ

  have hsum_major : Summable (fun k : ℕ => 2 * M * (ρ⁻¹) ^ k) :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left (2 * M)
  have ha_norm_summable : Summable (fun k : ℕ => ‖a k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hsum_major
    intro k
    cases k with
    | zero =>
      simp only [pow_zero, mul_one]
      linarith
    | succ k =>
      have := hak (k + 1) (Nat.succ_pos k)
      rwa [zpow_neg, zpow_natCast, ← inv_pow] at this
  have ha_summable : Summable a := Summable.of_norm ha_norm_summable

  let b : Fin (n + 1) → E := fun r =>
    ∑' k : ℕ, if Sup46cMain.aliasIdx n k = r.val then a k else 0
  let cStar : Fin (n + 1) → E := fun i =>
    ∑ r : Fin (n + 1), (Polynomial.Chebyshev.T ℂ (r.val : ℤ)).coeff i.val • b r
  have hmask_summable : ∀ r : Fin (n + 1),
      Summable (fun k : ℕ => if Sup46cMain.aliasIdx n k = r.val then a k else 0) := by
    intro r
    refine Summable.of_norm_bounded ha_norm_summable fun k => ?_
    split_ifs <;> simp [norm_nonneg]

  have hcStar_eval : ∀ z : ℂ,
      evalPolyE cStar z =
        ∑' k : ℕ, (Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n k : ℤ)).eval z • a k := by
    intro z
    rw [Sup46cMain.evalPolyE_chebCombo b z]
    have hterm_hasSum : ∀ r : Fin (n + 1),
        HasSum
          (fun k : ℕ => (Polynomial.Chebyshev.T ℂ (r.val : ℤ)).eval z •
            (if Sup46cMain.aliasIdx n k = r.val then a k else 0))
          ((Polynomial.Chebyshev.T ℂ (r.val : ℤ)).eval z • b r) :=
      fun r => (hmask_summable r).hasSum.const_smul _
    have hall : HasSum
        (fun k : ℕ => ∑ r : Fin (n + 1), (Polynomial.Chebyshev.T ℂ (r.val : ℤ)).eval z •
          (if Sup46cMain.aliasIdx n k = r.val then a k else 0))
        (∑ r : Fin (n + 1), (Polynomial.Chebyshev.T ℂ (r.val : ℤ)).eval z • b r) :=
      hasSum_sum fun r _ => hterm_hasSum r
    rw [← hall.tsum_eq]
    refine tsum_congr fun k => ?_
    let rk : Fin (n + 1) := ⟨Sup46cMain.aliasIdx n k, Nat.lt_succ_of_le (Sup46cMain.aliasIdx_le hn k)⟩
    rw [Finset.sum_eq_single rk]
    · simp [rk]
    · intro r _ hr
      have hne : Sup46cMain.aliasIdx n k ≠ r.val := fun heq => hr (Fin.ext heq.symm)
      simp [hne]
    · simp

  have hcStar_interp : ∀ j ≤ n,
      evalPolyE cStar (Polynomial.Chebyshev.node n j : ℂ) =
        f (Polynomial.Chebyshev.node n j : ℂ) := by
    intro j _
    rw [hcStar_eval]
    have hcongr : (fun k : ℕ =>
        (Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n k : ℤ)).eval
          (Polynomial.Chebyshev.node n j : ℂ) • a k) =
      (fun k : ℕ =>
        (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval
          (Polynomial.Chebyshev.node n j : ℂ) • a k) := by
      funext k
      rw [← Sup46cMain.eval_T_aliasIdx_node hn k j]
    rw [hcongr]
    exact (hsum _ Polynomial.Chebyshev.node_mem_Icc).tsum_eq
  refine ⟨⟨cStar, hcStar_interp⟩, ?_⟩

  intro c hc x hx
  have heq_c : evalPolyE c (x : ℂ) = evalPolyE cStar (x : ℂ) := by
    refine Sup46cMain.evalPolyE_eq_of_eq_on_nodes ?_ (x : ℂ)
    intro j hj
    rw [hc j hj, hcStar_interp j hj]
  rw [heq_c, hcStar_eval]
  have hf_hasSum : HasSum
      (fun k : ℕ => (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) • a k) (f (x : ℂ)) :=
    hsum x hx
  have halias_norm_summable : Summable
      (fun k : ℕ => ‖(Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n k : ℤ)).eval (x : ℂ) • a k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ha_norm_summable
    intro k
    rw [norm_smul]
    calc
      ‖(Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n k : ℤ)).eval (x : ℂ)‖ * ‖a k‖
          ≤ 1 * ‖a k‖ := by
            gcongr
            exact Sup46cMain.norm_eval_T_le_one hx _
      _ = ‖a k‖ := one_mul _
  have halias_hasSum : HasSum
      (fun k : ℕ => (Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n k : ℤ)).eval (x : ℂ) • a k)
      (∑' k : ℕ, (Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n k : ℤ)).eval (x : ℂ) • a k) :=
    (Summable.of_norm halias_norm_summable).hasSum
  let diff : ℕ → E := fun k =>
    ((Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) -
      (Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n k : ℤ)).eval (x : ℂ)) • a k
  have hdiff_hasSum : HasSum diff
      (f (x : ℂ) - ∑' k : ℕ, (Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n k : ℤ)).eval (x : ℂ) • a k) := by
    have := hf_hasSum.sub halias_hasSum
    refine this.congr_fun fun k => ?_
    simp [diff, sub_smul]
  rw [← hdiff_hasSum.tsum_eq]
  have hdiff_zero : ∀ k ∈ Finset.range (n + 1), diff k = 0 := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [diff, Sup46cMain.aliasIdx_eq_self hk_le]
  have hdiff_norm_summable : Summable (fun k : ℕ => ‖diff k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (ha_norm_summable.mul_left 2)
    intro k
    rw [norm_smul]
    have hT1 : ‖(Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ)‖ ≤ 1 :=
      Sup46cMain.norm_eval_T_le_one hx k
    have hT2 : ‖(Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n k : ℤ)).eval (x : ℂ)‖ ≤ 1 :=
      Sup46cMain.norm_eval_T_le_one hx (Sup46cMain.aliasIdx n k)
    have hsub_le : ‖(Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) -
        (Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n k : ℤ)).eval (x : ℂ)‖ ≤ 2 := by
      calc
        _ ≤ ‖(Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ)‖ +
            ‖(Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n k : ℤ)).eval (x : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hT1 hT2
        _ = 2 := by norm_num
    exact mul_le_mul_of_nonneg_right hsub_le (norm_nonneg _)
  have hshift : (∑' k : ℕ, diff k) = ∑' j : ℕ, diff (j + (n + 1)) := by
    rw [← (Summable.of_norm hdiff_norm_summable).sum_add_tsum_nat_add (n + 1)]
    rw [Finset.sum_eq_zero hdiff_zero, zero_add]
  rw [hshift]
  have hshift_norm_summable : Summable (fun j : ℕ => ‖diff (j + (n + 1))‖) :=
    hdiff_norm_summable.comp_injective (add_left_injective (n + 1))
  have htail := (Sup46cMain.tsum_inv_pow_tail hρ n).mul_left (4 * M)
  have hbound_term : ∀ j : ℕ, ‖diff (j + (n + 1))‖ ≤
      4 * M * ρ ^ (-((j + (n + 1) : ℕ) : ℤ)) := by
    intro j
    rw [norm_smul]
    have hT1 : ‖(Polynomial.Chebyshev.T ℂ ((j + (n + 1) : ℕ) : ℤ)).eval (x : ℂ)‖ ≤ 1 :=
      Sup46cMain.norm_eval_T_le_one hx _
    have hT2 : ‖(Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n (j + (n + 1)) : ℤ)).eval (x : ℂ)‖ ≤ 1 :=
      Sup46cMain.norm_eval_T_le_one hx _
    have hsub_le : ‖(Polynomial.Chebyshev.T ℂ ((j + (n + 1) : ℕ) : ℤ)).eval (x : ℂ) -
        (Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n (j + (n + 1)) : ℤ)).eval (x : ℂ)‖ ≤ 2 := by
      calc
        _ ≤ ‖(Polynomial.Chebyshev.T ℂ ((j + (n + 1) : ℕ) : ℤ)).eval (x : ℂ)‖ +
            ‖(Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n (j + (n + 1)) : ℤ)).eval (x : ℂ)‖ :=
          norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hT1 hT2
        _ = 2 := by norm_num
    have ha_le : ‖a (j + (n + 1))‖ ≤ 2 * M * ρ ^ (-((j + (n + 1) : ℕ) : ℤ)) :=
      hak (j + (n + 1)) (by omega)
    calc
      ‖(Polynomial.Chebyshev.T ℂ ((j + (n + 1) : ℕ) : ℤ)).eval (x : ℂ) -
          (Polynomial.Chebyshev.T ℂ (Sup46cMain.aliasIdx n (j + (n + 1)) : ℤ)).eval (x : ℂ)‖ *
          ‖a (j + (n + 1))‖
          ≤ 2 * (2 * M * ρ ^ (-((j + (n + 1) : ℕ) : ℤ))) :=
            mul_le_mul hsub_le ha_le (norm_nonneg _) (by norm_num)
      _ = 4 * M * ρ ^ (-((j + (n + 1) : ℕ) : ℤ)) := by ring
  calc
    ‖∑' j : ℕ, diff (j + (n + 1))‖
        ≤ ∑' j : ℕ, ‖diff (j + (n + 1))‖ := norm_tsum_le_tsum_norm hshift_norm_summable
    _ ≤ ∑' j : ℕ, 4 * M * ρ ^ (-((j + (n + 1) : ℕ) : ℤ)) :=
          hshift_norm_summable.tsum_le_tsum hbound_term htail.summable
    _ = 4 * M * (ρ ^ (-(n : ℤ)) / (ρ - 1)) := htail.tsum_eq
    _ = 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by ring

end NSOrbit
