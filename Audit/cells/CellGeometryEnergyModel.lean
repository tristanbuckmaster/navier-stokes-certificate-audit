import Audit.cells.CellGeometryMoments

/-!
# `CellGeometry._energies`: the model and the arithmetic part

Page: `cell_geometry.md`, lines 648-691. The contract is in `CellGeometryForms`.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

namespace cells.cell_geometry

/-! ### Stacks -/

/-- `cat` of `p` arrays of the same shape along the rows. -/
def stackRows {k : Kind} {p m w : ℕ} (P : Fin p → BallMat k m w) : BallMat k (p * m) w :=
  fun i j => P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 j

/-- The same for exact matrices. -/
def stackM {p m w : ℕ} (P : Fin p → Matrix (Fin m) (Fin w) ℂ) : Matrix (Fin (p * m)) (Fin w) ℂ :=
  Matrix.of fun i j => P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 j

lemma stack_encloses {k : Kind} {p m w : ℕ} {P : Fin p → BallMat k m w} {X : Fin p → Matrix (Fin m) (Fin w) ℂ}
    (h : ∀ i, EnclosesMat (P i) (X i)) : EnclosesMat (stackRows P) (stackM X) := fun _ _ => h _ _ _

lemma stack_gram {p m w w' : ℕ} (X : Fin p → Matrix (Fin m) (Fin w) ℂ) (Y : Fin p → Matrix (Fin m) (Fin w') ℂ) :
    (stackM X)ᴴ * stackM Y = ∑ i, (X i)ᴴ * Y i := by
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply, sum_fpe]
  simp only [stackM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.symm_apply_apply]

/-! ### `cat([s, fs L, fs R, fs B, fs T])` -/

lemma xw_rel {α β : Type*} (R : α → β → Prop) {n nq : ℕ} {co : Fin (n * n) → α} {co' : Fin (n * n) → β}
    {FL FR FB FT : Fin nq → α} {FL' FR' FB' FT' : Fin nq → β} (h0 : ∀ i, R (co i) (co' i))
    (h1 : ∀ i, R (FL i) (FL' i)) (h2 : ∀ i, R (FR i) (FR' i)) (h3 : ∀ i, R (FB i) (FB' i))
    (h4 : ∀ i, R (FT i) (FT' i)) (k : Fin (width n nq)) : R (xw co FL FR FB FT k) (xw co' FL' FR' FB' FT' k) := by
  unfold xw
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [Fin.addCases_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.addCases_left]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [Fin.addCases_left]
        exact h0 _
      · simp only [Fin.addCases_right]
        exact h1 _
    · simp only [Fin.addCases_right]
      exact h2 _
  · simp only [Fin.addCases_right]
    refine Fin.addCases (motive := fun k => R (Fin.addCases FB FT k) (Fin.addCases FB' FT' k)) (fun k => ?_)
      (fun k => ?_) (Fin.cast (two_mul nq) k)
    · simp only [Fin.addCases_left]
      exact h3 _
    · simp only [Fin.addCases_right]
      exact h4 _

lemma xw_comp {α β : Type*} (g : α → β) {n nq : ℕ} (co : Fin (n * n) → α) (FL FR FB FT : Fin nq → α)
    (k : Fin (width n nq)) :
    g (xw co FL FR FB FT k) = xw (g ∘ co) (g ∘ FL) (g ∘ FR) (g ∘ FB) (g ∘ FT) k :=
  xw_rel (fun a b => g a = b) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) k

/-- The rows of the block `F_L`. -/
lemma xw_off {α : Type*} {n nq : ℕ} (co : Fin (n * n) → α) (FL FL' FR FB FT : Fin nq → α) (k : Fin (width n nq))
    (h : ¬(n * n ≤ k.val ∧ k.val < n * n + nq)) : xw co FL FR FB FT k = xw co FL' FR FB FT k := by
  revert h
  unfold xw
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [Fin.addCases_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.addCases_left]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [Fin.addCases_left, implies_true]
      · intro h
        have := k.isLt
        refine absurd ⟨?_, ?_⟩ h
        · simp
        · simp
          omega
    · simp only [Fin.addCases_right, implies_true]
  · simp only [Fin.addCases_right, implies_true]

def catB {k : Kind} {n nq w : ℕ} (s : BallMat k (n * n) w) (fl fr fb ft : BallMat k nq w) :
    BallMat k (n * n + (1 * nq + 1 * nq + 2 * nq)) w :=
  fun i => xw (fun r => s r) (fun l => fl l) (fun l => fr l) (fun l => fb l) (fun l => ft l)
    (Fin.cast (size_eq n nq) i)

def catM {n nq w : ℕ} (S : Matrix (Fin (n * n)) (Fin w) ℂ) (FL FR FB FT : Matrix (Fin nq) (Fin w) ℂ) :
    Matrix (Fin (n * n + (1 * nq + 1 * nq + 2 * nq))) (Fin w) ℂ :=
  Matrix.of fun i => xw (fun r => S r) (fun l => FL l) (fun l => FR l) (fun l => FB l) (fun l => FT l)
    (Fin.cast (size_eq n nq) i)

lemma cat_encloses {k : Kind} {n nq w : ℕ} {s : BallMat k (n * n) w} {fl fr fb ft : BallMat k nq w}
    {S : Matrix (Fin (n * n)) (Fin w) ℂ} {FL FR FB FT : Matrix (Fin nq) (Fin w) ℂ} (h0 : EnclosesMat s S)
    (h1 : EnclosesMat fl FL) (h2 : EnclosesMat fr FR) (h3 : EnclosesMat fb FB) (h4 : EnclosesMat ft FT) :
    EnclosesMat (catB s fl fr fb ft) (catM S FL FR FB FT) := fun i j =>
  xw_rel (fun (a : Fin w → BallOf k) (b : Fin w → ℂ) => ∀ j, (a j).Encloses (b j)) (fun r => h0 r)
    (fun l => h1 l) (fun l => h2 l) (fun l => h3 l) (fun l => h4 l) (Fin.cast (size_eq n nq) i) j

lemma cat_mulVec {n nq w : ℕ} (S : Matrix (Fin (n * n)) (Fin w) ℂ) (FL FR FB FT : Matrix (Fin nq) (Fin w) ℂ)
    (v : Fin w → ℂ) : catM S FL FR FB FT *ᵥ v =
      fun i => xw (S *ᵥ v) (FL *ᵥ v) (FR *ᵥ v) (FB *ᵥ v) (FT *ᵥ v) (Fin.cast (size_eq n nq) i) := by
  funext i
  exact xw_comp (fun row : Fin w → ℂ => row ⬝ᵥ v) _ _ _ _ _ _

/-! ### `combine` and `N_k`, lines 660-672 -/

/-- `ar.zeros` of complex numbers. -/
noncomputable def zeroC (m n : ℕ) : BallMat .complex m n :=
  fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero)

lemma zeroC_encloses (m n : ℕ) : EnclosesMat (zeroC m n) 0 := by
  intro i j
  have h := BallOf.point_encloses (k := .complex) (float64Zero, float64Zero)
  have v : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := by
    apply Complex.ext <;> simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val]
  rw [v] at h
  exact h

/-- `combine`, lines 660-666: the sum of `c_a w_a` over the `a` with `c_a != 0`; zeros if there is none. -/
noncomputable def combine (M : ArithModel) {m w : ℕ} (c : Fin 3 → ℤ) (A : Fin 3 → BallMat .complex m w) :
    Prog (BallMat .complex m w) := do
  let t ← Prog.each fun a => BallBackend.scale M (c a : ℚ) (A a)
  pure (match ((List.finRange 3).filter fun a => decide (c a ≠ 0)).map t with
    | [] => zeroC m w
    | x :: xs => xs.foldl (addC M) x)

lemma foldl_encloses (M : ArithModel) {m w : ℕ} (t : Fin 3 → BallMat .complex m w)
    (Y : Fin 3 → Matrix (Fin m) (Fin w) ℂ) (h : ∀ a, EnclosesMat (t a) (Y a)) :
    ∀ (l : List (Fin 3)) (x : BallMat .complex m w) (X : Matrix (Fin m) (Fin w) ℂ), EnclosesMat x X →
      EnclosesMat ((l.map t).foldl (addC M) x) (X + (l.map Y).sum) := by
  intro l
  induction l with
  | nil => intro x X hx; simpa using hx
  | cons a l ih =>
    intro x X hx
    simp only [List.map_cons, List.foldl_cons, List.sum_cons, ← add_assoc]
    exact ih _ _ (addC_encloses M hx (h a))

lemma sum_filter_map {β : Type*} [AddCommMonoid β] (p : Fin 3 → Bool) (f : Fin 3 → β)
    (h : ∀ a, p a = false → f a = 0) : ∀ l : List (Fin 3), ((l.filter p).map f).sum = (l.map f).sum := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : p a
    · simp [e, h a e, ih]
    · simp [e, ih]

lemma combine_encloses (M : ArithModel) {m w : ℕ} {c : Fin 3 → ℤ} {A : Fin 3 → BallMat .complex m w}
    {X : Fin 3 → Matrix (Fin m) (Fin w) ℂ} (hA : ∀ a, EnclosesMat (A a) (X a)) {out : BallMat .complex m w}
    (returned : out ∈ combine M c A) : EnclosesMat out (∑ a, (c a : ℂ) • X a) := by
  unfold combine at returned
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at returned
  obtain ⟨t, ht, rfl⟩ := returned
  have et : ∀ a, EnclosesMat (t a) ((c a : ℂ) • X a) := fun a => by
    have h := (BallBackend.scale.contract M (A a)).1 (c a : ℚ) (t a) (ht a) (X a) (hA a)
    simpa using h
  have all : (∑ a, (c a : ℂ) • X a) =
      (((List.finRange 3).filter fun a => decide (c a ≠ 0)).map fun a => (c a : ℂ) • X a).sum := by
    rw [sum_filter_map _ _ (fun a ha => by
      have : c a = 0 := by simpa using ha
      rw [this, Int.cast_zero, zero_smul])]
    exact Fin.sum_univ_def _
  rw [all]
  generalize (List.finRange 3).filter (fun a => decide (c a ≠ 0)) = l
  cases l with
  | nil => simpa using zeroC_encloses m w
  | cons a l =>
    simp only [List.map_cons, List.sum_cons]
    exact foldl_encloses M t _ et l _ _ (et a)

/-- Lines 668-672 for one component: `ik s0 + combine(J_a, A) + combine(J_b, B)`. -/
noncomputable def Nball (M : ArithModel) (k : ℤ) {m w : ℕ} (Ja Jb : Fin 3 → ℤ) (s0 : BallMat .complex m w)
    (A B : Fin 3 → BallMat .complex m w) : Prog (BallMat .complex m w) := do
  let t ← BallBackend.scaleC M 0 (k : ℚ) s0
  let u ← combine M Ja A
  let v ← combine M Jb B
  pure (addC M (addC M t u) v)

/-- `ik`, line 653. -/
noncomputable def ik (k : ℤ) : ℂ := Complex.I * k

lemma scale_ik (M : ArithModel) (k : ℤ) {m w : ℕ} {A : BallMat .complex m w} {X : Matrix (Fin m) (Fin w) ℂ}
    (hA : EnclosesMat A X) {out : BallMat .complex m w} (returned : out ∈ BallBackend.scaleC M 0 (k : ℚ) A) :
    EnclosesMat out (ik k • X) := by
  have h := (BallBackend.scale.contract M A).2 0 (k : ℚ) out returned X hA
  have e : (⟨((0 : ℚ) : ℝ), ((k : ℚ) : ℝ)⟩ : ℂ) = ik k := by
    apply Complex.ext <;> simp [ik]
  rwa [e] at h

/-! ### `CellGeometry._energies`, lines 648-691: the model -/

/-- `hm` of two complex arrays. -/
noncomputable def hmC (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {m K n : ℕ} (A : BallMat .complex K m) (B : BallMat .complex K n) : Prog (BallMat .complex m n × Bool) :=
  BallBackend.hm M ar dispatch smw (k₁ := .complex) (k₂ := .complex) A B

lemma hmC_encloses (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {m K n : ℕ}
    {A : BallMat .complex K m} {B : BallMat .complex K n} {out : BallMat .complex m n × Bool}
    (returned : out ∈ hmC M ar dispatch smw A B) (no_report : out.2 = false) {X : Matrix (Fin K) (Fin m) ℂ}
    {Y : Matrix (Fin K) (Fin n) ℂ} (hX : EnclosesMat A X) (hY : EnclosesMat B Y) : EnclosesMat out.1 (Xᴴ * Y) :=
  (BallBackend.hm.contract M ar fits dispatch smw (k₁ := .complex) (k₂ := .complex) A B returned no_report
    X Y hX hY).1

/-- One `form` of lines 655-658: `parts i` is a field with its four side moments, `theta i` the field that goes with
`G_theta`. -/
noncomputable def energyForm (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {p n1 m w : ℕ} (Mb : BallMat .real m m) (Gt : Fin n1 → Fin n1 → Arb)
    (parts : Fin p → BallMat .complex m w) (theta : Fin p → BallMat .complex (n1 * n1) w) :
    Prog (BallMat .complex w w × Bool) := do
  let Ma ← Prog.each fun i => mm_real M ar dispatch smw Mb (parts i)
  let Th ← Prog.each fun i => CellGeometry.on_r M ar dispatch smw Gt (theta i)
  let H1 ← hmC M ar dispatch smw (stackRows parts) (stackRows fun i => (Ma i).1)
  let H2 ← hmC M ar dispatch smw (stackRows theta) (stackRows fun i => (Th i).1)
  pure (addC M H1.1 H2.1,
    decide (∃ i, (Ma i).2 = true ∨ (Th i).2 = true) || H1.2 || H2.2)

/-- The three matrices and the mark of the fault word. -/
structure Energies (w : ℕ) where
  E : BallMat .complex w w
  E_omega : BallMat .complex w w
  top : BallMat .complex w w
  fault : Bool

open Classical in
/-- **`_energies`**, lines 649-691. `Q' = Q + 1`, `nq = q + 1`, `J` is `J_ROT`. `lamQ`, `muQ` are the exact
`lambda_Q`, `mu_Q`. `s a b`, `fs f a b`, `om a` are `strain`, `face_strain` (sides L, R, B, T) and `omega`. `Mb`, `Gt`
are the two results of `_scalar_forms`. -/
noncomputable def CellGeometry._energies (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool)
    (smw : ℕ) {Q nq w : ℕ} (hQ : 1 ≤ Q) (k : ℤ) (J : Fin 3 → Fin 3 → ℤ)
    (Mb : BallMat .real ((Q + 1) * (Q + 1) + (1 * nq + 1 * nq + 2 * nq))
      ((Q + 1) * (Q + 1) + (1 * nq + 1 * nq + 2 * nq)))
    (Gt : Fin (Q + 1) → Fin (Q + 1) → Arb) (lamQ muQ : ℝ)
    (s : Fin 3 → Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) w) (fs : Fin 4 → Fin 3 → Fin 3 → BallMat .complex nq w)
    (om : Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) w) : Prog (Energies w) := do
  -- 669-672: `N_k s`
  let Ns ← Prog.each fun ab : Fin (3 * 3) =>
    let a := (finProdFinEquiv.symm ab).1
    let b := (finProdFinEquiv.symm ab).2
    Nball M k (J a) (J b) (s a b) (fun c => s c b) (fun c => s a c)
  -- 673-674
  let E ← energyForm M ar dispatch smw Mb Gt
    (fun ab : Fin (3 * 3) =>
      let a := (finProdFinEquiv.symm ab).1
      let b := (finProdFinEquiv.symm ab).2
      catB (s a b) (fs 0 a b) (fs 1 a b) (fs 2 a b) (fs 3 a b)) Ns
  -- 676-679
  let No ← Prog.each fun a : Fin 3 => do
    let t ← BallBackend.scaleC M 0 (k : ℚ) (om a)
    let u ← combine M (J a) om
    pure (addC M t u)
  let Eo ← energyForm M ar dispatch smw Mb Gt
    (fun a : Fin 3 => catB (om a) (curl_of M (fs 0) a) (curl_of M (fs 1) a) (curl_of M (fs 2) a)
      (curl_of M (fs 3) a)) No
  -- 682-691: `top`
  let tr : BallMat .complex (3 * (2 * (Q + 1))) w := stackRows fun a : Fin 3 => fun r j =>
    s a 0 (finProdFinEquiv (⟨Q - 1 + (finProdFinEquiv.symm r).1.val, by
      have := (finProdFinEquiv.symm r).1.isLt; omega⟩, (finProdFinEquiv.symm r).2)) j
  let tz : BallMat .complex (3 * (Q * 2)) w := stackRows fun a : Fin 3 => fun r j =>
    s a 2 (finProdFinEquiv ((finProdFinEquiv.symm r).1.castSucc, ⟨Q - 1 + (finProdFinEquiv.symm r).2.val, by
      have := (finProdFinEquiv.symm r).2.isLt; omega⟩)) j
  let Tr ← tableOf M (lamQ⁻¹ • (1 : Matrix (Fin (3 * (2 * (Q + 1)))) (Fin (3 * (2 * (Q + 1)))) ℝ))
  let Tz ← tableOf M (muQ⁻¹ • (1 : Matrix (Fin (3 * (Q * 2))) (Fin (3 * (Q * 2))) ℝ))
  let Pr ← mm_real M ar dispatch smw Tr tr
  let Pz ← mm_real M ar dispatch smw Tz tz
  let Gr ← hmC M ar dispatch smw tr Pr.1
  let Gz ← hmC M ar dispatch smw tz Pz.1
  pure ⟨E.1, Eo.1, addC M Gr.1 Gz.1, E.2 || Eo.2 || Pr.2 || Pz.2 || Gr.2 || Gz.2⟩

/-! ### The exact matrices -/

/-- `N_k s` for the component `(a, b)`. -/
noncomputable def Nten {m w : ℕ} (k : ℤ) (J : Fin 3 → Fin 3 → ℤ) (S : Fin 3 → Fin 3 → Matrix (Fin m) (Fin w) ℂ)
    (a b : Fin 3) : Matrix (Fin m) (Fin w) ℂ :=
  ik k • S a b + (∑ c, (J a c : ℂ) • S c b) + ∑ c, (J b c : ℂ) • S a c

/-- `N_k v` for vectors. -/
noncomputable def Nvec {m w : ℕ} (k : ℤ) (J : Fin 3 → Fin 3 → ℤ) (O : Fin 3 → Matrix (Fin m) (Fin w) ℂ)
    (a : Fin 3) : Matrix (Fin m) (Fin w) ℂ :=
  ik k • O a + ∑ c, (J a c : ℂ) • O c

/-- The rows `(j, l)` of `Y` with the second index `l`. -/
def sliceL {n nz w : ℕ} (l : Fin nz) (Y : Matrix (Fin (n * nz)) (Fin w) ℂ) : Matrix (Fin n) (Fin w) ℂ :=
  Y.submatrix (fun j => finProdFinEquiv (j, l)) id

lemma actR_gram {n nz w : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin (n * nz)) (Fin w) ℂ) :
    Yᴴ * actR x Y = ∑ l : Fin nz, (sliceL l Y)ᴴ * cx x * sliceL l Y := by
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply, sum_fpe, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sliceL, Matrix.submatrix_apply, id_eq, actR, cx_apply,
    Equiv.symm_apply_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The exact matrix of one `form`. -/
noncomputable def formM {p n1 m w : ℕ} (Mx : Matrix (Fin m) (Fin m) ℝ) (Gx : Matrix (Fin n1) (Fin n1) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin w) ℂ) (Y : Fin p → Matrix (Fin (n1 * n1)) (Fin w) ℂ) :
    Matrix (Fin w) (Fin w) ℂ :=
  (∑ i, (X i)ᴴ * cx Mx * X i) + ∑ i, ∑ l : Fin n1, (sliceL l (Y i))ᴴ * cx Gx * sliceL l (Y i)

lemma formM_posSemidef {p n1 m w : ℕ} {Mx : Matrix (Fin m) (Fin m) ℝ} {Gx : Matrix (Fin n1) (Fin n1) ℝ}
    (hM : (cx Mx).PosSemidef) (hG : (cx Gx).PosSemidef) (X : Fin p → Matrix (Fin m) (Fin w) ℂ)
    (Y : Fin p → Matrix (Fin (n1 * n1)) (Fin w) ℂ) : (formM Mx Gx X Y).PosSemidef :=
  (Matrix.posSemidef_sum _ fun _ _ => hM.conjTranspose_mul_mul_same _).add
    (Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_sum _ fun _ _ => hG.conjTranspose_mul_mul_same _)

/-- The form of `formM` is the sum of the forms of the components. -/
lemma formM_qf {p n1 m w : ℕ} (Mx : Matrix (Fin m) (Fin m) ℝ) (Gx : Matrix (Fin n1) (Fin n1) ℝ)
    (X : Fin p → Matrix (Fin m) (Fin w) ℂ) (Y : Fin p → Matrix (Fin (n1 * n1)) (Fin w) ℂ) (v : Fin w → ℂ) :
    Cells.qf (formM Mx Gx X Y) v = ∑ i, (Cells.qf (cx Mx) (X i *ᵥ v) +
      ∑ l : Fin n1, Cells.qf (cx Gx) (fun j => (Y i *ᵥ v) (finProdFinEquiv (j, l)))) := by
  unfold formM
  rw [qf_add, qf_sum, qf_sum, Finset.sum_add_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => qf_pull _ _ _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [qf_sum]
  exact Finset.sum_congr rfl fun l _ => qf_pull _ _ _

lemma energyForm_encloses (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {p n1 m w : ℕ}
    {Mb : BallMat .real m m} {Mx : Matrix (Fin m) (Fin m) ℝ} (hM : EnclosesMat Mb (cx Mx))
    {Gt : Fin n1 → Fin n1 → Arb} {Gx : Matrix (Fin n1) (Fin n1) ℝ} (hG : ∀ i j, (Gt i j).Contains (Gx i j))
    {parts : Fin p → BallMat .complex m w} {theta : Fin p → BallMat .complex (n1 * n1) w}
    {X : Fin p → Matrix (Fin m) (Fin w) ℂ} {Y : Fin p → Matrix (Fin (n1 * n1)) (Fin w) ℂ}
    (hX : ∀ i, EnclosesMat (parts i) (X i)) (hY : ∀ i, EnclosesMat (theta i) (Y i))
    {out : BallMat .complex w w × Bool} (returned : out ∈ energyForm M ar dispatch smw Mb Gt parts theta)
    (no_report : out.2 = false) : EnclosesMat out.1 (formM Mx Gx X Y) := by
  unfold energyForm at returned
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at returned
  obtain ⟨Ma, hMa, Th, hTh, H1, h1, H2, h2, rfl⟩ := returned
  simp only [Bool.or_eq_false_iff] at no_report
  obtain ⟨⟨n0, n1'⟩, n2⟩ := no_report
  have marks : ∀ i, (Ma i).2 = false ∧ (Th i).2 = false := fun i => by
    have no := of_decide_eq_false n0
    exact ⟨Bool.eq_false_iff.2 fun h => no ⟨i, Or.inl h⟩, Bool.eq_false_iff.2 fun h => no ⟨i, Or.inr h⟩⟩
  have eMa : ∀ i, EnclosesMat (Ma i).1 (cx Mx * X i) := fun i =>
    mm_real.encloses M ar fits dispatch smw (hMa i) (marks i).1 hM (hX i)
  have eTh : ∀ i, EnclosesMat (Th i).1 (actR Gx (Y i)) := fun i =>
    CellGeometry.on_r.contract M ar fits dispatch smw hG (hY i) (hTh i) (marks i).2
  have a := hmC_encloses M ar fits dispatch smw h1 n1' (stack_encloses hX) (stack_encloses eMa)
  have b := hmC_encloses M ar fits dispatch smw h2 n2 (stack_encloses hY) (stack_encloses eTh)
  have e : (stackM X)ᴴ * stackM (fun i => cx Mx * X i) + (stackM Y)ᴴ * stackM (fun i => actR Gx (Y i)) =
      formM Mx Gx X Y := by
    rw [stack_gram, stack_gram]
    unfold formM
    simp only [actR_gram, Matrix.mul_assoc]
  rw [← e]
  exact addC_encloses M a b

/-- `x_ab`: the coefficients of `s_ab` and after them its side moments. -/
def Xab {n nq w : ℕ} (S : Fin 3 → Fin 3 → Matrix (Fin (n * n)) (Fin w) ℂ)
    (FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin nq) (Fin w) ℂ) (ab : Fin (3 * 3)) :
    Matrix (Fin (n * n + (1 * nq + 1 * nq + 2 * nq))) (Fin w) ℂ :=
  let a := (finProdFinEquiv.symm ab).1
  let b := (finProdFinEquiv.symm ab).2
  catM (S a b) (FS 0 a b) (FS 1 a b) (FS 2 a b) (FS 3 a b)

/-- The curl of the side moments. -/
def curlFS {nq w : ℕ} (FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin nq) (Fin w) ℂ) (f : Fin 4) (a : Fin 3) :
    Matrix (Fin nq) (Fin w) ℂ :=
  FS f (a + 2) (a + 1) - FS f (a + 1) (a + 2)

def Xo {n nq w : ℕ} (Om : Fin 3 → Matrix (Fin (n * n)) (Fin w) ℂ)
    (FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin nq) (Fin w) ℂ) (a : Fin 3) :
    Matrix (Fin (n * n + (1 * nq + 1 * nq + 2 * nq))) (Fin w) ℂ :=
  catM (Om a) (curlFS FS 0 a) (curlFS FS 1 a) (curlFS FS 2 a) (curlFS FS 3 a)

/-- The rows `j = Q - 1, Q` of the `s_a0`. -/
def topR {Q w : ℕ} (hQ : 1 ≤ Q) (S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) (a : Fin 3) :
    Matrix (Fin (2 * (Q + 1))) (Fin w) ℂ :=
  Matrix.of fun r j => S a 0 (finProdFinEquiv (⟨Q - 1 + (finProdFinEquiv.symm r).1.val, by
    have := (finProdFinEquiv.symm r).1.isLt; omega⟩, (finProdFinEquiv.symm r).2)) j

/-- The rows `j < Q`, `l = Q - 1, Q` of the `s_a2`. -/
def topZ {Q w : ℕ} (hQ : 1 ≤ Q) (S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) (a : Fin 3) :
    Matrix (Fin (Q * 2)) (Fin w) ℂ :=
  Matrix.of fun r j => S a 2 (finProdFinEquiv ((finProdFinEquiv.symm r).1.castSucc,
    ⟨Q - 1 + (finProdFinEquiv.symm r).2.val, by have := (finProdFinEquiv.symm r).2.isLt; omega⟩)) j

/-- `T`. -/
noncomputable def topM {Q w : ℕ} (hQ : 1 ≤ Q) (lamQ muQ : ℝ)
    (S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) : Matrix (Fin w) (Fin w) ℂ :=
  ((lamQ⁻¹ : ℝ) : ℂ) • (∑ a, (topR hQ S a)ᴴ * topR hQ S a) +
  ((muQ⁻¹ : ℝ) : ℂ) • (∑ a, (topZ hQ S a)ᴴ * topZ hQ S a)

lemma cx_smul_one (t : ℝ) (n : ℕ) : cx (t • (1 : Matrix (Fin n) (Fin n) ℝ)) = (t : ℂ) • 1 := by
  ext i j
  by_cases h : i = j <;> simp [cx, h]

lemma qf_gram {m w : ℕ} (Z : Matrix (Fin m) (Fin w) ℂ) (v : Fin w → ℂ) :
    Cells.qf (Zᴴ * Z) v = ∑ i, ‖(Z *ᵥ v) i‖ ^ 2 := by
  have h : star v ⬝ᵥ ((Zᴴ * Z) *ᵥ v) = star (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  unfold Cells.qf
  rw [h, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, ← starRingEnd_apply, Complex.conj_mul']
  norm_cast

lemma topM_qf {Q w : ℕ} (hQ : 1 ≤ Q) (lamQ muQ : ℝ)
    (S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) (v : Fin w → ℂ) :
    Cells.qf (topM hQ lamQ muQ S) v = lamQ⁻¹ * (∑ a, ∑ r, ‖(topR hQ S a *ᵥ v) r‖ ^ 2) +
      muQ⁻¹ * (∑ a, ∑ r, ‖(topZ hQ S a *ᵥ v) r‖ ^ 2) := by
  have smul : ∀ (c : ℝ) (A : Matrix (Fin w) (Fin w) ℂ), Cells.qf ((c : ℂ) • A) v = c * Cells.qf A v :=
    fun c A => by simp [Cells.qf, Matrix.smul_mulVec, dotProduct_smul]
  simp only [topM, qf_add, smul, qf_sum, qf_gram]

/-- **`_energies`, the arithmetic part.** `Mx` is the matrix of `_scalar_forms` and `Gx` its `G`, both `>= 0`; `S`,
`FS`, `Om` are the exact matrices of the fields. Without a report the three results enclose `E`, `E_omega`, `T`, and
these are Hermitian and `>= 0`. -/
theorem CellGeometry._energies.arithmetic (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {Q nq w : ℕ} (hQ : 1 ≤ Q) (k : ℤ)
    (J : Fin 3 → Fin 3 → ℤ)
    {Mb : BallMat .real ((Q + 1) * (Q + 1) + (1 * nq + 1 * nq + 2 * nq))
      ((Q + 1) * (Q + 1) + (1 * nq + 1 * nq + 2 * nq))}
    {Mx : Matrix (Fin ((Q + 1) * (Q + 1) + (1 * nq + 1 * nq + 2 * nq)))
      (Fin ((Q + 1) * (Q + 1) + (1 * nq + 1 * nq + 2 * nq))) ℝ}
    (eM : EnclosesMat Mb (cx Mx)) (pM : (cx Mx).PosSemidef) {Gt : Fin (Q + 1) → Fin (Q + 1) → Arb}
    {Gx : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ} (cG : ∀ i j, (Gt i j).Contains (Gx i j)) (pG : (cx Gx).PosSemidef)
    {lamQ muQ : ℝ} (lam_pos : 0 < lamQ) (mu_pos : 0 < muQ)
    {s : Fin 3 → Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) w}
    {S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ} (eS : ∀ a b, EnclosesMat (s a b) (S a b))
    {fs : Fin 4 → Fin 3 → Fin 3 → BallMat .complex nq w} {FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin nq) (Fin w) ℂ}
    (eF : ∀ f a b, EnclosesMat (fs f a b) (FS f a b)) {om : Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) w}
    {Om : Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ} (eO : ∀ a, EnclosesMat (om a) (Om a))
    {out : Energies w} (returned : out ∈ CellGeometry._energies M ar dispatch smw hQ k J Mb Gt lamQ muQ s fs om)
    (no_report : out.fault = false) :
    let Ns : Fin (3 * 3) → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ :=
      fun ab => Nten k J S (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2
    let E := formM Mx Gx (Xab S FS) Ns
    let Eo := formM Mx Gx (Xo Om FS) (Nvec k J Om)
    let T := topM hQ lamQ muQ S
    EnclosesMat out.E E ∧ EnclosesMat out.E_omega Eo ∧ EnclosesMat out.top T ∧
    E.PosSemidef ∧ Eo.PosSemidef ∧ T.PosSemidef := by
  intro Ns E Eo T
  unfold CellGeometry._energies at returned
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at returned
  obtain ⟨Nsb, hNs, E1, hE, No, hNo, E2, hEo, Tr, hTr, Tz, hTz, Pr, hPr, Pz, hPz, Gr, hGr, Gz, hGz, rfl⟩ := returned
  simp only [Bool.or_eq_false_iff] at no_report
  obtain ⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩ := no_report
  have eNs : ∀ ab, EnclosesMat (Nsb ab) (Ns ab) := fun ab => by
    have h := hNs ab
    simp only [Nball, Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨t, ht, u, hu, v, hv, e⟩ := h
    rw [e]
    exact addC_encloses M (addC_encloses M (scale_ik M k (eS _ _) ht)
      (combine_encloses M (fun c => eS _ _) hu)) (combine_encloses M (fun c => eS _ _) hv)
  have eNo : ∀ a, EnclosesMat (No a) (Nvec k J Om a) := fun a => by
    obtain ⟨t, ht, u, hu, e⟩ := hNo a
    rw [e]
    exact addC_encloses M (scale_ik M k (eO a) ht) (combine_encloses M eO hu)
  have aE := energyForm_encloses M ar fits dispatch smw eM cG (X := Xab S FS)
    (fun ab => cat_encloses (eS _ _) (eF 0 _ _) (eF 1 _ _) (eF 2 _ _) (eF 3 _ _)) eNs hE n1
  have eCurl : ∀ f a, EnclosesMat (curl_of M (fs f) a) (curlFS FS f a) := fun f a i j =>
    ballSub_encloses M (eF f _ _ i j) (eF f _ _ i j)
  have aEo := energyForm_encloses M ar fits dispatch smw eM cG (X := Xo Om FS)
    (fun a => cat_encloses (eO a) (eCurl 0 a) (eCurl 1 a) (eCurl 2 a) (eCurl 3 a)) eNo hEo n2
  have etr : EnclosesMat (stackRows fun a : Fin 3 => fun (r : Fin (2 * (Q + 1))) j =>
      s a 0 (finProdFinEquiv (⟨Q - 1 + (finProdFinEquiv.symm r).1.val, by
        have := (finProdFinEquiv.symm r).1.isLt; omega⟩, (finProdFinEquiv.symm r).2)) j)
      (stackM (topR hQ S)) := stack_encloses fun a _ _ => eS _ _ _ _
  have etz : EnclosesMat (stackRows fun a : Fin 3 => fun (r : Fin (Q * 2)) j =>
      s a 2 (finProdFinEquiv ((finProdFinEquiv.symm r).1.castSucc, ⟨Q - 1 + (finProdFinEquiv.symm r).2.val, by
        have := (finProdFinEquiv.symm r).2.isLt; omega⟩)) j) (stackM (topZ hQ S)) :=
    stack_encloses fun a _ _ => eS _ _ _ _
  have table : ∀ {n : ℕ} {t : ℝ} {P : BallMat .real n n},
      P ∈ tableOf M (t • (1 : Matrix (Fin n) (Fin n) ℝ)) → EnclosesMat P ((t : ℂ) • 1) := by
    intro n t P hP
    have h := tableOf_encloses M hP
    rwa [cx_smul_one] at h
  have pr := mm_real.encloses M ar fits dispatch smw hPr n3 (table hTr) etr
  have pz := mm_real.encloses M ar fits dispatch smw hPz n4 (table hTz) etz
  have gr := hmC_encloses M ar fits dispatch smw hGr n5 etr pr
  have gz := hmC_encloses M ar fits dispatch smw hGz n6 etz pz
  have aT : EnclosesMat (addC M Gr.1 Gz.1) T := by
    have h := addC_encloses M gr gz
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, stack_gram] at h
    exact h
  have inv_nn : ∀ t : ℝ, 0 < t → (0 : ℂ) ≤ ((t⁻¹ : ℝ) : ℂ) := fun t ht =>
    Complex.zero_le_real.2 (inv_nonneg.2 ht.le)
  refine ⟨aE, aEo, aT, formM_posSemidef pM pG _ _, formM_posSemidef pM pG _ _, ?_⟩
  exact ((Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_conjTranspose_mul_self _).smul
    (inv_nn _ lam_pos)).add
    ((Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_conjTranspose_mul_self _).smul (inv_nn _ mu_pos))

end cells.cell_geometry
