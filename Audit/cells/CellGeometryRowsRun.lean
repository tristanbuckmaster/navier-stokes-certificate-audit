import Audit.cells.CellGeometryRows

/-!
`CellGeometry._own_rows`: the model has a run without a report.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

noncomputable section
namespace cells.cell_geometry

/-! ### There is a run -/

/-- The model has a run without a report (shown on zero exact matrices: `table` is known to have a result only for
numbers that are exact doubles; the balls of the arguments are arbitrary). -/
theorem CellGeometry._own_rows.exists_result (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (phi0 : Fin 3 → BallMat .complex ((0 + 1) * (0 + 1)) 1) (V : Fin 3 → BallMat .complex (1 * 1) 1)
    (strain : Fin 3 → Fin 3 → BallMat .complex ((1 + 1) * (1 + 1)) 1)
    (face : Fin 4 → Fin 3 → Fin 3 → BallMat .complex (0 + 1) 1) (pres : Fin 4 → BallMat .complex 0 1) :
    ∃ out, out ∈ CellGeometry._own_rows M ar true 400000000 0 true ⟨0, 0, 0, 0, fun _ => 0, 0⟩ phi0 V strain face
      pres ∧ out.fault = false := by
  set d : RowData 1 0 := ⟨0, 0, 0, 0, fun _ => 0, 0⟩ with hd
  have arb : ∀ {m n : ℕ}, (fun _ _ => (⟨0, 0, le_rfl⟩ : Arb)) ∈
      (Prog.any fun X : Fin m → Fin n → Arb => ∀ i j, (X i j).Contains ((0 : Matrix (Fin m) (Fin n) ℝ) i j)) := by
    intro m n i j
    change |(0 : ℝ) - 0| ≤ 0
    simp
  have tab : ∀ {m n : ℕ}, ∃ T, T ∈ BallBackend.table M (fun (_ : Fin m) (_ : Fin n) => (⟨0, 0, le_rfl⟩ : Arb)) :=
    fun {m n} => BallBackend.table.exists_result M _ (fun _ _ => ⟨rfl, isFloat64_zero⟩)
  have short : ∀ (k : Kind) (m n p : ℕ), n ≤ 100 → arith.MatrixCalls.mm_short .real k true 400000000 m n p :=
    fun k m n p h => Or.inl (by split_ifs <;> omega)
  have R : ∀ {m n nz w : ℕ} (x : Matrix (Fin m) (Fin n) ℝ), (∀ i j, IsFloat64 (x i j)) → n ≤ 100 → nz * w ≤ 100 →
      ∀ B : BallMat .complex (n * nz) w, ∃ P, (P, false) ∈ onR M ar true 400000000 x B := by
    intro m n nz w x float hn hw B
    let X : Fin m → Fin n → Arb := fun i j => ⟨x i j, 0, le_rfl⟩
    have mem : X ∈ (Prog.any fun X : Fin m → Fin n → Arb => ∀ i j, (X i j).Contains (x i j)) := by
      intro i j
      change |x i j - x i j| ≤ (0 : ℝ)
      rw [sub_self, abs_zero]
    obtain ⟨⟨P, f⟩, h, h0⟩ := CellGeometry.on_r.exists_result M ar true 400000000 X B
      (BallBackend.table.exists_result M X (fun i j => ⟨rfl, float i j⟩)) (short _ _ _ _ hn)
      (fun h => absurd h (by omega))
    change f = false at h0
    subst h0
    exact ⟨P, by
      unfold onR
      simp only [Prog.mem_bind]
      exact ⟨X, mem, h⟩⟩
  have Z : ∀ {m n jn w : ℕ} (x : Matrix (Fin m) (Fin n) ℝ), (∀ i j, IsFloat64 (x i j)) → n ≤ 100 → jn * w ≤ 100 →
      ∀ B : BallMat .complex (jn * n) w, ∃ P, (P, false) ∈ onZ M ar true 400000000 x B := by
    intro m n jn w x float hn hw B
    let X : Fin m → Fin n → Arb := fun i j => ⟨x i j, 0, le_rfl⟩
    have mem : X ∈ (Prog.any fun X : Fin m → Fin n → Arb => ∀ i j, (X i j).Contains (x i j)) := by
      intro i j
      change |x i j - x i j| ≤ (0 : ℝ)
      rw [sub_self, abs_zero]
    obtain ⟨⟨P, f⟩, h, h0⟩ := CellGeometry.on_z.exists_result M ar true 400000000 X B
      (BallBackend.table.exists_result M X (fun i j => ⟨rfl, float i j⟩)) (short _ _ _ _ hn)
      (fun h => absurd h (by omega))
    change f = false at h0
    subst h0
    exact ⟨P, by
      unfold onZ
      simp only [Prog.mem_bind]
      exact ⟨X, mem, h⟩⟩
  have zf : ∀ {m n : ℕ} (i : Fin m) (j : Fin n), IsFloat64 ((0 : Matrix (Fin m) (Fin n) ℝ) i j) :=
    fun _ _ => isFloat64_zero
  have ef : ∀ (m n : ℕ) (i : Fin m) (j : Fin n), IsFloat64 (eye m n i j) := fun m n i j => by
    have e : eye m n i j = (((if i.val = j.val then 1 else 0 : ℤ)) : ℝ) := by
      unfold eye
      split_ifs <;> simp
    rw [e]
    exact isFloat64_int (by split_ifs <;> norm_num)
  have RS : ∀ {n1 n2 w : ℕ} (m1 m2 : ℕ), n1 ≤ 100 → n2 ≤ 100 → n2 * w ≤ 100 → m1 * w ≤ 100 →
      ∀ B : BallMat .complex (n1 * n2) w, ∃ P, (P, false) ∈ resizeP M ar true 400000000 m1 m2 B := by
    intro n1 n2 w m1 m2 h1 h2 h3 h4 B
    obtain ⟨P, hP⟩ := R (m := m1) (eye m1 n1) (ef m1 n1) h1 h3 B
    obtain ⟨S, hS⟩ := Z (m := m2) (eye m2 n2) (ef m2 n2) h2 h4 P
    refine ⟨S, ?_⟩
    unfold resizeP
    simp only [Prog.mem_bind, Prog.mem_pure]
    exact ⟨(P, false), hP, (S, false), hS, rfl⟩
  have H : ∀ {m K n : ℕ}, K ≤ 100 → m ≤ 100 → n ≤ 100 → ∀ (A : BallMat .complex K m) (B : BallMat .complex K n),
      ∃ P, (P, false) ∈ hmC M ar true 400000000 A B := by
    intro m K n hK hm hn A B
    have s : arith.MatrixCalls.hm_short true 400000000 K m n := by
      unfold arith.MatrixCalls.hm_short
      rw [if_pos rfl]
      exact Or.inl ⟨hK, (Nat.mul_le_mul hm hn).trans (by norm_num)⟩
    obtain ⟨P, hP⟩ := arith.MatrixCalls.exists_hm M true 400000000
      (BallBackend.product_nt M ar (BallBackend.adjoint A) (fun i j => B j i)) A B s
      (fun h => absurd h (by omega))
    exact ⟨P, hP⟩
  have Sc : ∀ {m n : ℕ} (f : ℚ) (A : BallMat .complex m n), |(f : ℝ)| ≤ 2 → ∃ P, P ∈ BallBackend.scale M f A :=
    fun f A h => arith.MatrixCalls.exists_scale M f A (lit_val M (h.trans two_le_omegaMax)).1
  -- the steps
  choose phi hphi using fun a => RS (1 + 1) (1 + 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (phi0 a)
  obtain ⟨P1, h1⟩ := R (m := 1 + 1) (n := 1 + 1) (0 : Matrix _ _ ℝ) zf (by norm_num) (by norm_num) (phi 1)
  obtain ⟨P0, h0⟩ := R (m := 1 + 1) (n := 1 + 1) (0 : Matrix _ _ ℝ) zf (by norm_num) (by norm_num) (phi 0)
  choose rp hrp using fun a => R (m := 1 + 1) (n := 1 + 1) (0 : Matrix _ _ ℝ) zf (by norm_num) (by norm_num) (phi a)
  choose rq hrq using fun a => RS 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (rp a)
  obtain ⟨yV, hyV⟩ := H (by norm_num) (by norm_num) (by norm_num) (stackRows rq) (stackRows V)
  obtain ⟨Hz, hHz⟩ := H (by norm_num) (by norm_num) (by norm_num) (stackRows rp) (stackRows fun a => strain a 2)
  obtain ⟨yZ, hyZ⟩ := Sc (1 / 2) Hz (by norm_num [abs_le])
  choose Dr hDr using fun a => R (m := 1 + 1) (n := 1 + 1) (0 : Matrix _ _ ℝ) zf (by norm_num) (by norm_num) (phi a)
  choose Dz hDz using fun a => Z (m := 1 + 1) (n := 1 + 1) (0 : Matrix _ _ ℝ) zf (by norm_num) (by norm_num) (rp a)
  obtain ⟨Y, hY⟩ := H (by norm_num) (by norm_num) (by norm_num)
    (stackRows fun ac : Fin (3 * 3) =>
      ![Dr (finProdFinEquiv.symm ac).1, ![negC P1, P0, zeroC _ _] (finProdFinEquiv.symm ac).1,
        Dz (finProdFinEquiv.symm ac).1] (finProdFinEquiv.symm ac).2)
    (stackRows fun ab : Fin (3 * 3) => strain (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)
  obtain ⟨half, hhalf⟩ := Sc (1 / 2) yV (by norm_num [abs_le])
  have tr : ∀ (f : Fin 4) (a : Fin 3), ∃ t, (t, false) ∈ traceB M ar true 400000000 d f (phi0 a) := by
    intro f a
    unfold traceB
    split_ifs
    · obtain ⟨t, ht⟩ := R (m := 1) (n := 0 + 1) (0 : Matrix _ _ ℝ) zf (by norm_num) (by norm_num) (phi0 a)
      refine ⟨castR (one_mul (0 + 1)) t, ?_⟩
      simp only [Prog.mem_bind, Prog.mem_pure]
      exact ⟨(t, false), ht, rfl⟩
    · obtain ⟨z, hz⟩ := Z (m := 1) (n := 0 + 1) (0 : Matrix _ _ ℝ) zf (by norm_num) (by norm_num) (phi0 a)
      obtain ⟨T, hT⟩ := tableOf_exists M d.C (fun _ _ => ⟨0, by norm_num, by simp [hd]⟩)
      obtain ⟨Pr, hP⟩ := mm_real.exists_result M ar true 400000000 T (castR (mul_one (0 + 1)) z)
        (short _ _ _ _ (by norm_num)) (fun h => absurd h (by omega))
      refine ⟨Pr, ?_⟩
      simp only [Prog.mem_bind, Prog.mem_pure]
      exact ⟨(z, false), hz, T, hT, (Pr, false), hP, rfl⟩
  have side : ∀ f, ∃ E, E ∈ sideB M ar true 400000000 d f phi0 face pres ∧ E.fault = false := by
    intro f
    choose t ht using tr f
    obtain ⟨H1, k1⟩ := H (by norm_num) (by norm_num) (by norm_num) (stackRows t)
      (stackRows fun a => face f a (sideC f))
    obtain ⟨H2, k2⟩ := H (K := 0) (by norm_num) (by norm_num) (by norm_num)
      (fun i j => t (sideC f) i.castSucc j) (pres f)
    have sg : |((sideSign f : ℚ) : ℝ)| ≤ 2 := by
      unfold sideSign
      split_ifs <;> norm_num
    obtain ⟨t1, s1⟩ := Sc (sideSign f) H1 sg
    obtain ⟨t2, s2⟩ := Sc (sideSign f) H2 sg
    refine ⟨⟨t1, t2, false⟩, ?_, rfl⟩
    unfold sideB
    simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each]
    exact ⟨fun a => (t a, false), ht, (H1, false), k1, (H2, false), k2, t1, s1, t2, s2, by simp⟩
  choose E hE E0 using side
  obtain ⟨G, hG⟩ := H (by norm_num) (by norm_num) (by norm_num) (stackRows phi) (stackRows rp)
  have hN : (![negC P1, P0, zeroC _ _], false) ∈ nphiB M ar true 400000000 0 true d phi := by
    unfold nphiB
    simp only [Prog.mem_bind, Prog.mem_pure, eq_self_iff_true, if_true]
    exact ⟨(P1, false), h1, (P0, false), h0, rfl⟩
  unfold CellGeometry._own_rows
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each]
  refine ⟨_, ⟨fun a => (phi a, false), hphi, (![negC P1, P0, zeroC _ _], false), hN, fun a => (rp a, false),
    hrp, fun a => (rq a, false), hrq, (yV, false), hyV, (Hz, false), hHz, yZ, hyZ, fun a => (Dr a, false), hDr, fun a => (Dz a, false), hDz,
    (Y, false), hY, half, hhalf, E, hE, (G, false), hG, rfl⟩, ?_⟩
  simp [E0]

end cells.cell_geometry
end

#print axioms cells.cell_geometry.CellGeometry._own_rows.exists_result
