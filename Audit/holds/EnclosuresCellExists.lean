import Audit.holds.EnclosuresCellRun
import Audit.holds.EnclosuresCellTree
import Audit.holds.EnclosuresCellShort

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: a result exists, and no bound `B` is below 0

Helper file of `enclosures.lean`. The model of `cell` is made of relations, so it must be shown that each call has a
result.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.enclosures.celltree
open holds.fields (torch_quotient exists_torch_quotient)

namespace holds.enclosures

variable (M : ArithModel)

lemma matmul_real_exists {n : ℕ} (hn : 0 < n) (X Y : Fin n → Fin n → Float64Val) :
    ∃ Z, Z ∈ matmul_real M X Y :=
  ⟨fun r c => (mm_exists M hn (X r) (fun k => Y k c)).choose,
    fun r c => (mm_exists M hn (X r) (fun k => Y k c)).choose_spec⟩

lemma realComplexEntry_exists {n : ℕ} (x : Fin n → Float64Val) (y : Fin n → ComplexF) :
    ∃ z, RealComplexEntry x y z := by
  obtain ⟨M⟩ := arith_exists
  exact exists_checkedC M _ y

lemma matmul_rc_exists {n : ℕ} (X : Fin n → Fin n → Float64Val) (Y : Fin n → Fin n → ComplexF) :
    ∃ Z, Z ∈ matmul_rc X Y :=
  ⟨fun r c => (realComplexEntry_exists (X r) (fun k => Y k c)).choose,
    fun r c => (realComplexEntry_exists (X r) (fun k => Y k c)).choose_spec⟩

lemma matmul_cr_T_exists {n : ℕ} (X : Fin n → Fin n → ComplexF) (Y : Fin n → Fin n → Float64Val) :
    ∃ Z, Z ∈ matmul_cr_T X Y :=
  ⟨fun r c => (realComplexEntry_exists (Y c) (fun k => X r k)).choose,
    fun r c => (realComplexEntry_exists (Y c) (fun k => X r k)).choose_spec⟩

lemma scaled_exists {p K k : ℕ} (A : CellArgs p K k) (o side : Fin 2) : ∃ T, T ∈ scaled M A o side := by
  have h8 : u ≤ 8 * u := by linarith [u_nonneg]
  refine Prog.exists_bind (Prog.exists_each fun m => ?_) fun _ _ => Prog.exists_pure _
  split
  · exact Prog.exists_pure _
  · exact Prog.exists_pure _
  · exact Lib.exists_rel h8

theorem majorants_and_values_exists {p K k : ℕ} (A : CellArgs p K k) (f : Fin 2) (a : Fin K) :
    ∃ R, R ∈ majorants_and_values M A f a := by
  have n0 : 0 < p + 2 := Nat.succ_pos _
  unfold majorants_and_values
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => scaled_exists M A _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ =>
    Prog.exists_bind (raised_moduli.exists_result _ _) fun _ _ => Prog.exists_pure _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => matmul_real_exists M n0 _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => matmul_real_exists M n0 _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => matmul_rc_exists _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => matmul_cr_T_exists _ _) fun _ _ => ?_
  exact Prog.exists_pure _

lemma power_exists {p K k : ℕ} (A : CellArgs p K k) (side : Fin 2) (e : ℕ) : ∃ D, D ∈ power M A side e := by
  unfold power
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => exists_torch_quotient M _ _)
    fun _ _ => ?_
  split_ifs
  · exact Prog.exists_pure _
  · exact Prog.exists_pure _
  · exact matmul_real_exists M (Nat.succ_pos _) _ _

theorem derivatives_exists {p K k : ℕ} (A : CellArgs p K k) (R : CellRun p k) (jet : ℕ × ℕ) :
    ∃ out, out ∈ derivatives M A R jet := by
  have n0 : 0 < p + 2 := Nat.succ_pos _
  unfold derivatives
  refine Prog.exists_bind (Prog.exists_each fun _ => power_exists M A _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => matmul_rc_exists _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => matmul_cr_T_exists _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => power_exists M A _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => matmul_real_exists M n0 _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => matmul_real_exists M n0 _ _) fun _ _ => ?_
  refine Prog.exists_bind (raised_moduli.exists_result _ _) fun _ _ => ?_
  refine Prog.exists_bind (raised_moduli.exists_result _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => torch.exists_sum M _)
    fun _ _ => ?_
  exact Prog.exists_pure _

/-- No bound `B` of line 336 is below 0, and none is `-∞`. No assumption. `_majorants` takes this
(`MajorantFacts.A_nonneg`). -/
theorem derivatives_bounds_nonneg {p K k : ℕ} (A : CellArgs p K k) (R : CellRun p k) (jet : ℕ × ℕ) (out : CellOut p k)
    (h : out ∈ derivatives M A R jet) (m n : Fin (p + 2)) : NonNegOrInf (out.bounds m n) := by
  unfold derivatives at h
  obtain ⟨Dv, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨V1, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨V, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨De, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨E1, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨E2, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨r1, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨r2, h2, h⟩ := Prog.mem_bind.1 h
  obtain ⟨total, ht, h⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_pure] at h
  subst h
  have small : |(1 / 10 ^ 100 : ℝ)| ≤ omegaMax := by
    rw [abs_of_pos (by positivity)]
    exact le_trans (by norm_num) one_le_omegaMax
  obtain ⟨ff, fv⟩ := lit_val M small
  have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ (lit M (1 / 10 ^ 100)).val := by
    rw [fv]
    refine le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) ?_
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 ^ (-70 : ℤ)) ^ 5 := by
          rw [← zpow_natCast, ← zpow_mul]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      _ ≤ (1 / 10 ^ 20) ^ 5 := pow_le_pow_left₀ (zpow_nonneg zero_le_two _) (by norm_num) 5
      _ = 1 / 10 ^ 100 := by norm_num
  have nn2 := fun q => (raised_moduli.contract .real _ _ _ ff tiny r2 h2 q).1
  have nnt := (torch.sum_lower M (Prog.mem_each.1 (Prog.mem_each.1 ht m) n)
    (fun i => nonNegOrInf_mul_rn M (nn2 (i, m, n)) (nn2 (i, m, n)))).1
  exact nonNegOrInf_mul_rn M (celltree.sqrt_nni M nnt)
    (nonNegOrInf_add_rn M nonNegOrInf_one (models.cell_models.nonNegOrInf_round M (by positivity)))

end holds.enclosures
