import Audit.cells.CellGeometryEnergyModel

/-!
`CellGeometry._energies`: the model has a run without a report.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

noncomputable section
namespace cells.cell_geometry

/-- The model has a run without a report at the sizes `Q = 4`, `q = 2`, one column. The balls of the arguments are
arbitrary. `G_theta` is the zero matrix and `lambda_Q = mu_Q = 1`: `table` is known to have a result only for numbers
that are exact doubles. -/
theorem CellGeometry._energies.exists_result (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (k : ℤ) (hk : |((k : ℚ) : ℝ)| ≤ 2) (J : Fin 3 → Fin 3 → ℤ) (hJ : ∀ a b, |((J a b : ℚ) : ℝ)| ≤ 2)
    (Mb : BallMat .real ((4 + 1) * (4 + 1) + (1 * (2 + 1) + 1 * (2 + 1) + 2 * (2 + 1)))
      ((4 + 1) * (4 + 1) + (1 * (2 + 1) + 1 * (2 + 1) + 2 * (2 + 1))))
    (s : Fin 3 → Fin 3 → BallMat .complex ((4 + 1) * (4 + 1)) 1)
    (fs : Fin 4 → Fin 3 → Fin 3 → BallMat .complex (2 + 1) 1)
    (om : Fin 3 → BallMat .complex ((4 + 1) * (4 + 1)) 1) :
    ∃ out, out ∈ CellGeometry._energies M ar true 400000000 (Q := 4) (nq := 2 + 1) (w := 1)
      (show 1 ≤ 4 by norm_num) k J Mb (fun _ _ => (⟨0, 0, le_rfl⟩ : Arb)) 1 1 s fs om ∧ out.fault = false := by
  have fin : ∀ x : ℝ, |x| ≤ 2 → (lit M x).IsFin := fun x h => (lit_val M (h.trans two_le_omegaMax)).1
  have sc : ∀ {m n : ℕ} (f : ℚ) (A : BallMat .complex m n), |(f : ℝ)| ≤ 2 → ∃ P, P ∈ BallBackend.scale M f A :=
    fun f A h => arith.MatrixCalls.exists_scale M f A (fin _ h)
  have scC : ∀ {m n : ℕ} (A : BallMat .complex m n), ∃ P, P ∈ BallBackend.scaleC M 0 (k : ℚ) A :=
    fun A => arith.MatrixCalls.exists_scaleC M 0 (k : ℚ) A (fin _ (by norm_num)) (fin _ hk)
  have comb : ∀ {m n : ℕ} (c : Fin 3 → ℤ), (∀ a, |((c a : ℚ) : ℝ)| ≤ 2) → ∀ A : Fin 3 → BallMat .complex m n,
      ∃ P, P ∈ combine M c A := by
    intro m n c hc A
    choose t ht using fun a => sc (c a : ℚ) (A a) (hc a)
    unfold combine
    simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure]
    exact ⟨_, t, ht, rfl⟩
  have mshort : ∀ (m n p : ℕ), n ≤ 100 → arith.MatrixCalls.mm_short .real .complex true 400000000 m n p :=
    fun m n p h => Or.inl (by split_ifs <;> omega)
  have H : ∀ {m K n : ℕ} (A : BallMat .complex K m) (B : BallMat .complex K n), K < 2048 → K * m * n ≤ 400000000 →
      n ≤ 2000000 → ∃ P, (P, false) ∈ hmC M ar true 400000000 A B := by
    intro m K n A B h1 h2 h3
    have short : arith.MatrixCalls.hm_short true 400000000 K m n := by
      unfold arith.MatrixCalls.hm_short
      rw [if_pos rfl]
      exact Or.inr ⟨rfl, h1, h2⟩
    exact hm_exists M ar true 400000000 (k₁ := .complex) (k₂ := .complex) A B short h3
  have form : ∀ {p : ℕ}
      (parts : Fin p → BallMat .complex ((4 + 1) * (4 + 1) + (1 * (2 + 1) + 1 * (2 + 1) + 2 * (2 + 1))) 1)
      (theta : Fin p → BallMat .complex ((4 + 1) * (4 + 1)) 1), p ≤ 9 →
      ∃ P, (P, false) ∈ energyForm M ar true 400000000 Mb (fun _ _ => (⟨0, 0, le_rfl⟩ : Arb)) parts theta := by
    intro p parts theta hp
    choose Ma hMa using fun i => mm_real.exists_result M ar true 400000000 Mb (parts i)
      (mshort _ _ _ (by norm_num)) (fun h => absurd h (by omega))
    have th : ∀ i, ∃ P, (P, false) ∈ CellGeometry.on_r M ar true 400000000
        (fun (_ : Fin (4 + 1)) (_ : Fin (4 + 1)) => (⟨0, 0, le_rfl⟩ : Arb)) (theta i) := by
      intro i
      obtain ⟨⟨P, f⟩, h, h0⟩ := CellGeometry.on_r.exists_result M ar true 400000000
        (fun (_ : Fin (4 + 1)) (_ : Fin (4 + 1)) => (⟨0, 0, le_rfl⟩ : Arb)) (theta i)
        (BallBackend.table.exists_result M _ (fun _ _ => ⟨rfl, isFloat64_zero⟩))
        (mshort _ _ _ (by norm_num)) (fun h => absurd h (by omega))
      change f = false at h0
      subst h0
      exact ⟨P, h⟩
    choose Th hTh using th
    obtain ⟨H1, h1⟩ := H (stackRows parts) (stackRows Ma)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hp) (by norm_num))
      (by simp only [mul_one]; exact (Nat.mul_le_mul_right _ hp).trans (by norm_num)) (by norm_num)
    obtain ⟨H2, h2⟩ := H (stackRows theta) (stackRows Th)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hp) (by norm_num))
      (by simp only [mul_one]; exact (Nat.mul_le_mul_right _ hp).trans (by norm_num)) (by norm_num)
    refine ⟨addC M H1 H2, ?_⟩
    unfold energyForm
    simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure]
    exact ⟨fun i => (Ma i, false), hMa, fun i => (Th i, false), hTh, (H1, false), h1, (H2, false), h2, by simp⟩
  have PG : ∀ {m : ℕ} (T : BallMat .real m m) (B : BallMat .complex m 1), m ≤ 100 →
      ∃ P, (P, false) ∈ mm_real M ar true 400000000 T B ∧ ∃ G, (G, false) ∈ hmC M ar true 400000000 B P := by
    intro m T B hm
    obtain ⟨P, hP⟩ := mm_real.exists_result M ar true 400000000 T B (mshort _ _ _ hm) (fun h => absurd h (by omega))
    obtain ⟨G, hG⟩ := H B P (by omega) (by omega) (by norm_num)
    exact ⟨P, hP, G, hG⟩
  have Nb : ∀ ab : Fin (3 * 3), ∃ N, N ∈ Nball M k (J (finProdFinEquiv.symm ab).1) (J (finProdFinEquiv.symm ab).2)
      (s (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2) (fun c => s c (finProdFinEquiv.symm ab).2)
      (fun c => s (finProdFinEquiv.symm ab).1 c) := by
    intro ab
    obtain ⟨t, ht⟩ := scC (s (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)
    obtain ⟨u, hu⟩ := comb (J (finProdFinEquiv.symm ab).1) (hJ _) (fun c => s c (finProdFinEquiv.symm ab).2)
    obtain ⟨v, hv⟩ := comb (J (finProdFinEquiv.symm ab).2) (hJ _) (fun c => s (finProdFinEquiv.symm ab).1 c)
    unfold Nball
    simp only [Prog.mem_bind, Prog.mem_pure]
    exact ⟨_, t, ht, u, hu, v, hv, rfl⟩
  choose Ns hNs using Nb
  choose t ht using fun a => scC (om a)
  choose u hu using fun a => comb (J a) (hJ a) om
  obtain ⟨E, hE⟩ := form (fun ab : Fin (3 * 3) =>
      catB (s (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)
        (fs 0 (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)
        (fs 1 (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)
        (fs 2 (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)
        (fs 3 (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)) Ns (by norm_num)
  obtain ⟨Eo, hEo⟩ := form (fun a : Fin 3 => catB (om a) (curl_of M (fs 0) a) (curl_of M (fs 1) a)
      (curl_of M (fs 2) a) (curl_of M (fs 3) a)) (fun a => addC M (t a) (u a)) (by norm_num)
  have one : ∀ (n : ℕ) (i j : Fin n), ∃ z : ℤ, |z| ≤ 100 ∧ ((1 : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j = z := by
    intro n i j
    refine ⟨if i = j then 1 else 0, by split_ifs <;> norm_num, ?_⟩
    rw [inv_one, one_smul, Matrix.one_apply]
    split_ifs <;> simp
  obtain ⟨Tr, hTr⟩ := tableOf_exists M
    ((1 : ℝ)⁻¹ • (1 : Matrix (Fin (3 * (2 * (4 + 1)))) (Fin (3 * (2 * (4 + 1)))) ℝ)) (one _)
  obtain ⟨Tz, hTz⟩ := tableOf_exists M
    ((1 : ℝ)⁻¹ • (1 : Matrix (Fin (3 * (4 * 2))) (Fin (3 * (4 * 2))) ℝ)) (one _)
  -- lines 682-688 of the program, as in the model
  let tr : BallMat .complex (3 * (2 * (4 + 1))) 1 := stackRows fun a : Fin 3 => fun r j =>
    s a 0 (finProdFinEquiv (⟨4 - 1 + (finProdFinEquiv.symm r).1.val, by
      have := (finProdFinEquiv.symm r).1.isLt; omega⟩, (finProdFinEquiv.symm r).2)) j
  let tz : BallMat .complex (3 * (4 * 2)) 1 := stackRows fun a : Fin 3 => fun r j =>
    s a 2 (finProdFinEquiv ((finProdFinEquiv.symm r).1.castSucc, ⟨4 - 1 + (finProdFinEquiv.symm r).2.val, by
      have := (finProdFinEquiv.symm r).2.isLt; omega⟩)) j
  obtain ⟨Pr, hPr, Gr, hGr⟩ := PG Tr tr (by norm_num)
  obtain ⟨Pz, hPz, Gz, hGz⟩ := PG Tz tz (by norm_num)
  refine ⟨⟨E, Eo, addC M Gr Gz, false⟩, ?_, rfl⟩
  unfold CellGeometry._energies
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each]
  exact ⟨Ns, hNs, (E, false), hE, fun a => addC M (t a) (u a), fun a => ⟨t a, ht a, u a, hu a, rfl⟩,
    (Eo, false), hEo, Tr, hTr, Tz, hTz, (Pr, false), hPr, (Pz, false), hPz, (Gr, false), hGr,
    (Gz, false), hGz, rfl⟩

end cells.cell_geometry
end

#print axioms cells.cell_geometry.CellGeometry._energies.exists_result
