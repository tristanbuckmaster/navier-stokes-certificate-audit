import Audit.cells.CellGeometryTensor

/-!
# `CellGeometry._scalar_forms`: sums of balls, the model, the arithmetic part
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

namespace cells.cell_geometry

/-! ### Sums of balls, casts, the corner of `add_into` -/

/-- The sum of two complex ball arrays, entry by entry (`ball_add`). -/
noncomputable def addC (M : ArithModel) {m n : ℕ} (A B : BallMat .complex m n) : BallMat .complex m n :=
  fun i j => BallOf.add M (k₁ := .complex) (k₂ := .complex) (A i j) (B i j)

lemma addC_encloses (M : ArithModel) {m n : ℕ} {A B : BallMat .complex m n} {X Y : Matrix (Fin m) (Fin n) ℂ}
    (hA : EnclosesMat A X) (hB : EnclosesMat B Y) : EnclosesMat (addC M A B) (X + Y) :=
  fun i j => BallOf.add_encloses M (k₁ := .complex) (k₂ := .complex) (hA i j) (hB i j)

/-- The sum of two real ball arrays. -/
noncomputable def addR (M : ArithModel) {m n : ℕ} (A B : BallMat .real m n) : BallMat .real m n :=
  fun i j => BallOf.add M (k₁ := .real) (k₂ := .real) (A i j) (B i j)

lemma addR_encloses (M : ArithModel) {m n : ℕ} {A B : BallMat .real m n} {X Y : Matrix (Fin m) (Fin n) ℝ}
    (hA : EnclosesMat A (cx X)) (hB : EnclosesMat B (cx Y)) : EnclosesMat (addR M A B) (cx (X + Y)) := by
  intro i j
  rw [cx_add]
  exact BallOf.add_encloses M (k₁ := .real) (k₂ := .real) (hA i j) (hB i j)

/-- A change of the name of the number of columns. -/
def castC {k : Kind} {m n n' : ℕ} (h : n = n') (A : BallMat k m n) : BallMat k m n' :=
  fun i j => A i (Fin.cast h.symm j)

def castM {m n n' : ℕ} (h : n = n') (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n') ℝ :=
  A.submatrix id (Fin.cast h.symm)

lemma cast_encloses {m n n' : ℕ} (h : n = n') {A : BallMat .real m n} {X : Matrix (Fin m) (Fin n) ℝ}
    (e : EnclosesMat A (cx X)) : EnclosesMat (castC h A) (cx (castM h X)) := fun _ _ => e _ _

/-- The corner `G` in a square zero matrix (`add_into`, line 605). -/
noncomputable def embedB {n e : ℕ} (G : BallMat .real n n) : BallMat .real (n + e) (n + e) := fun i j =>
  Fin.addCases (motive := fun _ => BallOf .real)
    (fun a => Fin.addCases (motive := fun _ => BallOf .real) (fun b => G a b)
      (fun _ => BallOf.point (k := .real) float64Zero) j)
    (fun _ => BallOf.point (k := .real) float64Zero) i

/-- The matrix that takes the first `n` of `n + e` places. -/
def selM (n e : ℕ) : Matrix (Fin n) (Fin (n + e)) ℝ := Matrix.of fun i j => if j = Fin.castAdd e i then 1 else 0

def embedM {n e : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + e)) (Fin (n + e)) ℝ :=
  (selM n e)ᵀ * G * selM n e

lemma embed_encloses {n e : ℕ} {G : BallMat .real n n} {X : Matrix (Fin n) (Fin n) ℝ} (h : EnclosesMat G (cx X)) :
    EnclosesMat (embedB (e := e) G) (cx (embedM X)) := by
  have z : ∀ t : ℝ, t = 0 → BallOf.Encloses (k := .real) (BallOf.point (k := .real) float64Zero) (t : ℂ) := by
    intro t ht
    have h := BallOf.point_encloses (k := .real) float64Zero
    have v : NumOf.val (k := .real) float64Zero = (t : ℂ) := by
      simp [NumOf.val, float64Zero, Float64Val.val, ht]
    rw [v] at h
    exact h
  have val : ∀ i j, embedM (e := e) X i j = ∑ b, (∑ a, selM n e a i * X a b) * selM n e b j := fun i j => by
    simp [embedM, Matrix.mul_apply]
  have no : ∀ (a : Fin e) (b : Fin n), Fin.natAdd n a ≠ Fin.castAdd e b := fun a b h => by
    have := congrArg Fin.val h
    simp at this
    omega
  intro i j
  refine Fin.addCases (motive := fun i => (embedB (e := e) G i j).Encloses (cx (embedM X) i j))
    (fun a => ?_) (fun a => ?_) i
  · refine Fin.addCases (motive := fun j => (embedB (e := e) G (Fin.castAdd e a) j).Encloses
      (cx (embedM X) (Fin.castAdd e a) j)) (fun b => ?_) (fun b => ?_) j
    · have v : embedM (e := e) X (Fin.castAdd e a) (Fin.castAdd e b) = X a b := by
        rw [val]
        simp [selM, Fin.castAdd_inj]
      have eG : embedB (e := e) G (Fin.castAdd e a) (Fin.castAdd e b) = G a b := by simp [embedB]
      rw [eG, cx_apply, v]
      exact h a b
    · have v : embedM (e := e) X (Fin.castAdd e a) (Fin.natAdd n b) = 0 := by
        rw [val]
        simp [selM, no]
      have eG : embedB (e := e) G (Fin.castAdd e a) (Fin.natAdd n b) = BallOf.point (k := .real) float64Zero := by
        simp [embedB]
      rw [eG, cx_apply]
      exact z _ v
  · have v : embedM (e := e) X (Fin.natAdd n a) j = 0 := by
      rw [val]
      simp [selM, no]
    have eG : embedB (e := e) G (Fin.natAdd n a) j = BallOf.point (k := .real) float64Zero := by simp [embedB]
    rw [eG, cx_apply]
    exact z _ v

/-! ### `CellGeometry._scalar_forms`, lines 569-640: the model -/

/-- `tr(b) * A.solve(b)`, line 578. -/
noncomputable def quadM {m n : ℕ} (b : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := bᵀ * A⁻¹ * b

/-- The exact matrices that Arb computes in `_scalar_forms`. `n = Q + 1`, `p = Q`, `p' = Q - 1`, `nq = q + 1`. -/
structure ScalarData (n p p' nq : ℕ) where
  /-- `lam_r`, `lam_z`: the diagonals of lines 591-592. -/
  lr : Fin n → ℝ
  lz : Fin n → ℝ
  /-- Lines 596-598: the matrix and the Gram matrix of the form (b). -/
  b1 : Matrix (Fin p') (Fin n) ℝ
  A1 : Matrix (Fin p') (Fin p') ℝ
  /-- Lines 599-601: the two forms of (c). -/
  b2 : Matrix (Fin p) (Fin n) ℝ
  A2 : Matrix (Fin p) (Fin p) ℝ
  b3 : Matrix (Fin p) (Fin n) ℝ
  A3 : Matrix (Fin p) (Fin p) ℝ
  /-- Lines 609-622: `b`, `end_lo`, `end_hi`, `M_r`, `P_q`. -/
  b : Matrix (Fin p) (Fin n) ℝ
  lo : Matrix (Fin p) (Fin 1) ℝ
  hi : Matrix (Fin p) (Fin 1) ℝ
  Mr : Matrix (Fin p) (Fin p) ℝ
  Pq : Matrix (Fin nq) (Fin n) ℝ
  /-- Lines 624-628: `tr(block(rho, ..))`, `tr(block(ZB.D * ZB.X, ..))`, `C_z`, the values at the ends. -/
  rho : Matrix (Fin nq) (Fin n) ℝ
  DX : Matrix (Fin n) (Fin n) ℝ
  Cz : Matrix (Fin nq) (Fin nq) ℝ
  zlo : Matrix (Fin n) (Fin 1) ℝ
  zhi : Matrix (Fin n) (Fin 1) ℝ
  /-- `block(rho, qn, qn)`. -/
  rhoq : Matrix (Fin nq) (Fin nq) ℝ
  /-- Lines 635-639: `b`, `tr(block(W, Qn, Q))`, `block(R * W, Q, Q)`, and on an axis cell `block(R * R, Qn, Qn)`. -/
  gR2 : ℝ
  gW : Matrix (Fin p) (Fin n) ℝ
  gA : Matrix (Fin p) (Fin p) ℝ
  gRsq : Matrix (Fin n) (Fin n) ℝ

/-- The number of columns of `M`: `Q'² + 4 q'`, written as the program joins the pieces. -/
abbrev width (n nq : ℕ) : ℕ := n * n + 1 * nq + 1 * nq + 2 * nq

lemma widthz (n nq : ℕ) : n * n + 2 * nq + nq * 1 + nq * 1 = width n nq := by
  unfold width; omega

lemma size_eq (n nq : ℕ) : n * n + (1 * nq + 1 * nq + 2 * nq) = width n nq := by unfold width; omega

/-- The exact `G` off the axis: `(1 / b) (I + W* (R W)⁻¹ W)`, `b = r_2`. -/
noncomputable def Gtheta {m n : ℕ} (r2 : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := r2⁻¹ • (1 + quadM W A)

/-- The exact matrix `G_theta`, lines 635-639. -/
noncomputable def GthetaM {n p p' nq : ℕ} (d : ScalarData n p p' nq) (axis : Bool) : Matrix (Fin n) (Fin n) ℝ :=
  if axis then d.gRsq⁻¹ else Gtheta d.gR2 d.gW d.gA

/-- `hm` of two real arrays. -/
noncomputable def hmR (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {m K n : ℕ} (A : BallMat .real K m) (B : BallMat .real K n) : Prog (BallMat .real m n × Bool) :=
  BallBackend.hm M ar dispatch smw (k₁ := .real) (k₂ := .real) A B

/-- **`_scalar_forms`**, lines 570-640: the matrix `M`, the Arb matrix `G_theta` and the mark of the fault word. The
pieces are joined in the order of the program. -/
noncomputable def CellGeometry._scalar_forms (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (dispatch : Bool) (smw : ℕ) {n p p' nq : ℕ} (d : ScalarData n p p' nq) (axis : Bool) :
    Prog (BallMat .real (n * n + (1 * nq + 1 * nq + 2 * nq)) (n * n + (1 * nq + 1 * nq + 2 * nq)) ×
      (Fin n → Fin n → Arb) × Bool) := do
  let G1 ← kronT M (Matrix.diagonal d.lr) (1 : Matrix (Fin n) (Fin n) ℝ)
  let G2 ← kronT M (1 : Matrix (Fin n) (Fin n) ℝ) (Matrix.diagonal d.lz)
  let G3 ← kronT M (quadM d.b1 d.A1) (1 : Matrix (Fin n) (Fin n) ℝ)
  let G4 ← kronT M (quadM d.b2 d.A2) (quadM d.b3 d.A3)
  let G := if axis then addR M G1 G2 else addR M (addR M (addR M G1 G2) G3) G4
  -- 620-623
  let B1 ← kronT M (-d.b) d.Pq
  let B2 ← kronT M d.lo (1 : Matrix (Fin nq) (Fin nq) ℝ)
  let B3 ← kronT M d.hi (1 : Matrix (Fin nq) (Fin nq) ℝ)
  let by_r := hcat (hcat (hcat B1 B2) B3) (zeroB (p * nq) (2 * nq))
  -- 626-629
  let C1 ← kronT M (-d.rho) d.DX
  let C3 ← kronT M d.Cz d.zlo
  let C4 ← kronT M d.Cz d.zhi
  let by_z := castC (widthz n nq) (hcat (hcat (hcat C1 (zeroB (nq * n) (2 * nq))) C3) C4)
  -- 631-633
  let Kr ← kronT M d.Mr⁻¹ (1 : Matrix (Fin nq) (Fin nq) ℝ)
  let Kz ← kronT M d.rhoq⁻¹ (1 : Matrix (Fin n) (Fin n) ℝ)
  let Pr ← mm_real M ar dispatch smw Kr by_r
  let Pz ← mm_real M ar dispatch smw Kz by_z
  let Hr ← hmR M ar dispatch smw by_r Pr.1
  let Hz ← hmR M ar dispatch smw by_z Pz.1
  let cast2 : BallMat .real (width n nq) (width n nq) → BallMat .real (n * n + (1 * nq + 1 * nq + 2 * nq))
      (n * n + (1 * nq + 1 * nq + 2 * nq)) :=
    fun A i j => A (Fin.cast (size_eq n nq) i) (Fin.cast (size_eq n nq) j)
  -- 635-639
  let Gt ← Prog.any fun Gt : Fin n → Fin n → Arb => ∀ i j, (Gt i j).Contains (GthetaM d axis i j)
  -- 604: `add_into` adds `G` to the zeros in balls
  pure (addR M (addR M (embedB (addR M (zeroB (n * n) (n * n)) G)) (cast2 Hr.1)) (cast2 Hz.1), Gt,
    Pr.2 || Pz.2 || Hr.2 || Hz.2)

/-! #### The exact matrix -/

noncomputable def Gmat {n p p' nq : ℕ} (d : ScalarData n p p' nq) (axis : Bool) :
    Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  let G1 := kronE (Matrix.diagonal d.lr) (1 : Matrix (Fin n) (Fin n) ℝ)
  let G2 := kronE (1 : Matrix (Fin n) (Fin n) ℝ) (Matrix.diagonal d.lz)
  if axis then G1 + G2
  else G1 + G2 + kronE (quadM d.b1 d.A1) (1 : Matrix (Fin n) (Fin n) ℝ) + kronE (quadM d.b2 d.A2) (quadM d.b3 d.A3)

noncomputable def byR {n p p' nq : ℕ} (d : ScalarData n p p' nq) : Matrix (Fin (p * nq)) (Fin (width n nq)) ℝ :=
  hcatR (hcatR (hcatR (kronE (-d.b) d.Pq) (kronE d.lo (1 : Matrix (Fin nq) (Fin nq) ℝ)))
    (kronE d.hi (1 : Matrix (Fin nq) (Fin nq) ℝ))) (0 : Matrix (Fin (p * nq)) (Fin (2 * nq)) ℝ)

noncomputable def byZ {n p p' nq : ℕ} (d : ScalarData n p p' nq) : Matrix (Fin (nq * n)) (Fin (width n nq)) ℝ :=
  castM (widthz n nq) (hcatR (hcatR (hcatR (kronE (-d.rho) d.DX) (0 : Matrix (Fin (nq * n)) (Fin (2 * nq)) ℝ))
    (kronE d.Cz d.zlo)) (kronE d.Cz d.zhi))

/-- The exact matrix `M`. -/
noncomputable def Mmat {n p p' nq : ℕ} (d : ScalarData n p p' nq) (axis : Bool) :
    Matrix (Fin (n * n + (1 * nq + 1 * nq + 2 * nq))) (Fin (n * n + (1 * nq + 1 * nq + 2 * nq))) ℝ :=
  embedM (Gmat d axis) +
  ((byR d)ᵀ * (kronE d.Mr⁻¹ (1 : Matrix (Fin nq) (Fin nq) ℝ) * byR d)).submatrix (Fin.cast (size_eq n nq))
    (Fin.cast (size_eq n nq)) +
  ((byZ d)ᵀ * (kronE d.rhoq⁻¹ (1 : Matrix (Fin n) (Fin n) ℝ) * byZ d)).submatrix (Fin.cast (size_eq n nq))
    (Fin.cast (size_eq n nq))

lemma kronE_posSemidef {m p : ℕ} {x : Matrix (Fin m) (Fin m) ℝ} {y : Matrix (Fin p) (Fin p) ℝ}
    (hx : x.PosSemidef) (hy : y.PosSemidef) : (kronE x y).PosSemidef := by
  have e : kronE x y = (x ⊗ₖ y).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := rfl
  rw [e]
  exact (hx.kronecker hy).submatrix _

lemma quadM_posSemidef {m n : ℕ} (b : Matrix (Fin m) (Fin n) ℝ) {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    (quadM b A).PosSemidef := by
  unfold quadM
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.inv.posSemidef.conjTranspose_mul_mul_same _

/-- The hypotheses of the arithmetic part. `scalarData` of bases meets them (`scalarData_good`). -/
structure ScalarData.Good {n p p' nq : ℕ} (d : ScalarData n p p' nq) (axis : Bool) : Prop where
  lr : 0 ≤ d.lr
  lz : 0 ≤ d.lz
  A1 : axis = false → d.A1.PosDef
  A2 : axis = false → d.A2.PosDef
  A3 : axis = false → d.A3.PosDef
  Mr : d.Mr.PosDef
  rhoq : d.rhoq.PosDef

lemma Mmat_posSemidef {n p p' nq : ℕ} (d : ScalarData n p p' nq) (axis : Bool) (good : d.Good axis) :
    (Mmat d axis).PosSemidef := by
  have one : ∀ k : ℕ, (1 : Matrix (Fin k) (Fin k) ℝ).PosSemidef := fun _ => Matrix.PosSemidef.one
  have gram : ∀ {a b : ℕ} (B : Matrix (Fin a) (Fin b) ℝ) {K : Matrix (Fin a) (Fin a) ℝ}, K.PosSemidef →
      (Bᵀ * (K * B)).PosSemidef := by
    intro a b B K hK
    rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hK.conjTranspose_mul_mul_same _
  have base : (kronE (Matrix.diagonal d.lr) (1 : Matrix (Fin n) (Fin n) ℝ) +
      kronE (1 : Matrix (Fin n) (Fin n) ℝ) (Matrix.diagonal d.lz)).PosSemidef :=
    (kronE_posSemidef (Matrix.PosSemidef.diagonal good.lr) (one _)).add
      (kronE_posSemidef (one _) (Matrix.PosSemidef.diagonal good.lz))
  have G : (Gmat d axis).PosSemidef := by
    unfold Gmat
    have h1 := good.A1
    have h2 := good.A2
    have h3 := good.A3
    cases axis
    · exact (base.add (kronE_posSemidef (quadM_posSemidef _ (h1 rfl)) (one _))).add
        (kronE_posSemidef (quadM_posSemidef _ (h2 rfl)) (quadM_posSemidef _ (h3 rfl)))
    · exact base
  refine (Matrix.PosSemidef.add ?_ ?_).add ?_
  · unfold embedM
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact G.conjTranspose_mul_mul_same _
  · exact (gram _ (kronE_posSemidef good.Mr.inv.posSemidef (one _))).submatrix _
  · exact (gram _ (kronE_posSemidef good.rhoq.inv.posSemidef (one _))).submatrix _

/-- The arithmetic part: without a report the matrix encloses `Mmat` and the Arb matrix contains `G_theta`. -/
theorem CellGeometry._scalar_forms.arithmetic (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {n p p' nq : ℕ}
    (d : ScalarData n p p' nq) (axis : Bool)
    {out : BallMat .real (n * n + (1 * nq + 1 * nq + 2 * nq)) (n * n + (1 * nq + 1 * nq + 2 * nq)) ×
      (Fin n → Fin n → Arb) × Bool}
    (returned : out ∈ CellGeometry._scalar_forms M ar dispatch smw d axis) (no_report : out.2.2 = false) :
    EnclosesMat out.1 (cx (Mmat d axis)) ∧ ∀ i j, (out.2.1 i j).Contains (GthetaM d axis i j) := by
  unfold CellGeometry._scalar_forms at returned
  simp only [Prog.mem_bind, Prog.mem_pure] at returned
  obtain ⟨G1, h1, G2, h2, G3, h3, G4, h4, B1, b1, B2, b2, B3, b3, C1, c1, C3, c3, C4, c4, Kr, kr, Kz, kz,
    Pr, pr, Pz, pz, Hr, hr, Hz, hz, Gt, gt, rfl⟩ := returned
  refine ⟨?_, gt⟩
  simp only [Bool.or_eq_false_iff] at no_report
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := no_report
  have e1 := kronT_encloses M h1
  have e2 := kronT_encloses M h2
  have eG : EnclosesMat (if axis then addR M G1 G2 else addR M (addR M (addR M G1 G2) G3) G4)
      (cx (Gmat d axis)) := by
    unfold Gmat
    cases axis
    · exact addR_encloses M (addR_encloses M (addR_encloses M e1 e2) (kronT_encloses M h3)) (kronT_encloses M h4)
    · exact addR_encloses M e1 e2
  have eR : EnclosesMat (hcat (hcat (hcat B1 B2) B3) (zeroB (p * nq) (2 * nq))) (cx (byR d)) :=
    hcat_encloses (hcat_encloses (hcat_encloses (kronT_encloses M b1) (kronT_encloses M b2))
      (kronT_encloses M b3)) (zeroB_encloses _ _)
  have eZ : EnclosesMat (castC (widthz n nq) (hcat (hcat (hcat C1 (zeroB (nq * n) (2 * nq))) C3) C4))
      (cx (byZ d)) :=
    cast_encloses _ (hcat_encloses (hcat_encloses (hcat_encloses (kronT_encloses M c1) (zeroB_encloses _ _))
      (kronT_encloses M c3)) (kronT_encloses M c4))
  have pR := mm_real.encloses M ar fits dispatch smw pr n1 (kronT_encloses M kr) eR
  have pZ := mm_real.encloses M ar fits dispatch smw pz n2 (kronT_encloses M kz) eZ
  have hR := (BallBackend.hm.contract M ar fits dispatch smw (k₁ := .real) (k₂ := .real) _ _ hr n3 _ _ eR pR).1
  have hZ := (BallBackend.hm.contract M ar fits dispatch smw (k₁ := .real) (k₂ := .real) _ _ hz n4 _ _ eZ pZ).1
  rw [← cx_transpose, ← cx_mul, ← cx_mul] at hR hZ
  unfold Mmat
  have eG0 : EnclosesMat (addR M (zeroB (n * n) (n * n))
      (if axis then addR M G1 G2 else addR M (addR M (addR M G1 G2) G3) G4)) (cx (Gmat d axis)) := by
    simpa only [zero_add] using addR_encloses M (zeroB_encloses (n * n) (n * n)) eG
  refine addR_encloses M (addR_encloses M (embed_encloses eG0) fun i j => ?_) fun i j => ?_
  · exact hR _ _
  · exact hZ _ _

end cells.cell_geometry
