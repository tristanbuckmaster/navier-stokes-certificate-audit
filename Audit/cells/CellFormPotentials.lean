import Audit.cells.CellFormFrame
import Audit.cells.CellFormInto
import Audit.cells.CellFormOwn
import Audit.cells.CellFormRows

/-!
# `cells/cell_form.py`: helpers for the potentials, the port columns, the hold columns and the tail terms

Page: `cell_form.md`. The frame is in `CellFormFrame.lean`, the four functions and their contracts are in
`cell_form.lean`.

`_own_and_cross_potentials` in Lean is one round of the loop for one own mode. The coupling between own modes (lines
596-641) is taken one ordered pair at a time: the stacking of the pieces, the packets and the store are not modelled
(a block of a ball product of a stack is a ball product of the block, in the sense of `calls.mm`). That the sum
of the shorter matrices `B'` is that of `B` is `.coupling_sum`. Which modes are in the lists is not modelled.

`_hold_columns.contract` starts from the doubles after the halving of line 1078. The factor 1/2 and the page's integral
form are in `_hold_columns.value_as_integrals` (added by the second reader, read since by a further one).
-/

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends
open scoped Matrix

namespace cells.cell_form

/- The calls into `arith/` and `band_closing.py`: see the head of `CellFormFrame.lean`. -/
variable [CellCalls]

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends

open scoped Matrix

variable {n J m p q : ℕ} {d : Fin J → ℕ} {k k₁ k₂ : Kind}

/-! ## Facts on matrices and forms -/

theorem qf_minus (A : Matrix (Fin p) (Fin p) ℂ) (x : Fin p → ℂ) : qf (-A) x = -qf A x := by
  simp [qf, Matrix.neg_mulVec]

/-- The left vector in two parts. -/
theorem dot_append_left {a b c : ℕ} (Y : Matrix (Fin (a + b)) (Fin c) ℂ) (s : Fin a → ℂ) (t : Fin b → ℂ)
    (w : Fin c → ℂ) : star (Fin.append s t) ⬝ᵥ (Y *ᵥ w) =
      star s ⬝ᵥ (Y.submatrix (Fin.castAdd b) id *ᵥ w) + star t ⬝ᵥ (Y.submatrix (Fin.natAdd a) id *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_add, Pi.star_apply, Fin.append_left, Fin.append_right,
    Matrix.submatrix_apply, id]

/-- A Hermitian form in two parts. -/
theorem qf_append {a b : ℕ} {W : Matrix (Fin (a + b)) (Fin (a + b)) ℂ} (hW : W.IsHermitian) (y : Fin a → ℂ)
    (z : Fin b → ℂ) : qf W (Fin.append y z) =
      qf (W.submatrix (Fin.castAdd b) (Fin.castAdd b)) y +
      2 * (star y ⬝ᵥ (W.submatrix (Fin.castAdd b) (Fin.natAdd a) *ᵥ z)).re +
      qf (W.submatrix (Fin.natAdd a) (Fin.natAdd a)) z := by
  have e : W.submatrix (Fin.natAdd a) (Fin.castAdd b) = (W.submatrix (Fin.castAdd b) (Fin.natAdd a))ᴴ := by
    rw [Matrix.conjTranspose_submatrix, hW.eq]
  unfold qf
  rw [dot_append, e, dot_conjTranspose]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

theorem qf_sub_vec {Y : Matrix (Fin p) (Fin p) ℂ} (hY : Y.IsHermitian) (T u : Fin p → ℂ) :
    qf Y (T - u) = qf Y T - 2 * (star T ⬝ᵥ (Y *ᵥ u)).re + qf Y u := by
  have e : star u ⬝ᵥ (Y *ᵥ T) = star (star T ⬝ᵥ (Y *ᵥ u)) := by
    have h := dot_conjTranspose Y u T
    rwa [hY.eq] at h
  unfold qf
  rw [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, e]
  simp only [Complex.sub_re, Complex.star_def, Complex.conj_re]
  ring

theorem scatter_add (a : Fin p → Fin m) (b : Fin q → Fin n) (X Y : Matrix (Fin p) (Fin q) ℂ) :
    scatter a b (X + Y) = scatter a b X + scatter a b Y := by
  simp [scatter, Matrix.mul_add, Matrix.add_mul]

theorem scatter_smul (a : Fin p → Fin m) (b : Fin q → Fin n) (c : ℂ) (X : Matrix (Fin p) (Fin q) ℂ) :
    scatter a b (c • X) = c • scatter a b X := by
  simp [scatter]

theorem onlyF_add (A B : Matrix (Fin n) (Fin n) ℂ) :
    (Form.onlyF (A + B) : Form n J d) = Form.onlyF A + Form.onlyF B :=
  form_ext rfl (funext fun _ => (add_zero _).symm) (funext fun _ => (add_zero _).symm)

theorem onFy_add (j : Fin J) (A B : Matrix (Fin (d j)) (Fin n) ℂ) : onFy j (A + B) = onFy j A + onFy j B := by
  refine form_ext (add_zero _).symm (funext fun i => ?_) (funext fun _ => (add_zero _).symm)
  change Pi.single (M := fun i => Matrix (Fin (d i)) (Fin n) ℂ) j (A + B) i = _
  rw [Pi.single_add]; rfl

theorem onH_add (j : Fin J) (A B : Matrix (Fin (d j)) (Fin (d j)) ℂ) :
    (onH j (A + B) : Form n J d) = onH j A + onH j B := by
  refine form_ext (add_zero _).symm (funext fun _ => (add_zero _).symm) (funext fun i => ?_)
  change Pi.single (M := fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ) j (A + B) i = _
  rw [Pi.single_add]; rfl

theorem fTerm_add (a : Fin p → Fin n) (b : Fin q → Fin n) (f : ℚ) (X Y : Matrix (Fin p) (Fin q) ℂ) :
    (fTerm a b f (X + Y) : Form n J d) = fTerm a b f X + fTerm a b f Y := by
  rw [fTerm, scatter_add, smul_add, onlyF_add]; rfl

theorem fTerm_zero (a : Fin p → Fin n) (b : Fin q → Fin n) (f : ℚ) : (fTerm a b f 0 : Form n J d) = 0 := by
  have z : scatter a b (0 : Matrix (Fin p) (Fin q) ℂ) = 0 := by simp [scatter]
  rw [fTerm, z, smul_zero]; rfl

theorem fTerm_neg (a : Fin p → Fin n) (b : Fin q → Fin n) (f : ℚ) (X : Matrix (Fin p) (Fin q) ℂ) :
    (fTerm a b f (-X) : Form n J d) = fTerm a b (-f) X := by
  have e : (f : ℂ) • scatter a b (-X) = ((-f : ℚ) : ℂ) • scatter a b X := by
    rw [← neg_one_smul ℂ X, scatter_smul, smul_smul]; push_cast; ring_nf
  rw [fTerm, fTerm, e]

theorem fTerm_smul (a : Fin p → Fin n) (b : Fin q → Fin n) (f g : ℚ) (X : Matrix (Fin p) (Fin q) ℂ) :
    (fTerm a b f ((g : ℂ) • X) : Form n J d) = fTerm a b (f * g) X := by
  rw [fTerm, fTerm, scatter_smul, smul_smul, Rat.cast_mul]

theorem fyTerm_add (j : Fin J) (a : Fin q → Fin n) (f : ℚ) (X Y : Matrix (Fin (d j)) (Fin q) ℂ) :
    fyTerm j a f (X + Y) = fyTerm j a f X + fyTerm j a f Y := by
  rw [fyTerm, scatter_add, smul_add, onFy_add]; rfl

theorem symTerm_smul (a : Fin p → Fin n) (b : Fin q → Fin n) (f : ℚ) (X : Matrix (Fin p) (Fin q) ℂ) :
    (symTerm a b 1 ((f : ℂ) • X) : Form n J d) = symTerm a b f X := by
  rw [symTerm, symTerm, scatter_smul, Rat.cast_one, one_smul]

theorem value_list_sum (l : List (Form n J d)) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    l.sum.value v y = (l.map fun E => E.value v y).sum := by
  induction l with
  | nil => simp [Form.value_zero]
  | cons a l ih => simp [value_add, ih]

theorem herm_list_sum (l : List (Form n J d)) (h : ∀ E ∈ l, Herm E) : Herm l.sum := by
  induction l with
  | nil => simpa using Herm.zero
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (by simp)).add (ih fun E hE => h E (by simp [hE]))

/-! ## A loop of steps that add to the form -/

theorem stepLoop_spec {α : Type} {g : BallForm n J d → α → Prog (BallForm n J d × Bool)} (Δ : α → Form n J d)
    (Inv : BallForm n J d → BallForm n J d → Prop) (Q : α → BallForm n J d → Prop)
    (refl : ∀ S, Inv S S) (trans : ∀ a b c, Inv a b → Inv b c → Inv a c) (mono : ∀ x a b, Q x a → Inv a b → Q x b)
    (l : List α) (step : ∀ x ∈ l, ∀ S out, out ∈ g S x → out.2 = false → Adds S out.1 (Δ x) ∧ Inv S out.1 ∧ Q x out.1) :
    ∀ s out, out ∈ loopM g l s → out.2 = false →
      s.2 = false ∧ Adds s.1 out.1 (l.map Δ).sum ∧ Inv s.1 out.1 ∧ ∀ x ∈ l, Q x out.1 := by
  induction l with
  | nil =>
    intro s out h fault
    have e : out = s := h
    subst e
    exact ⟨fault, by simpa using Adds.refl out.1, refl _, by simp⟩
  | cons x l ih =>
    intro s out h fault
    simp only [loopM, List.foldlM_cons, Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨t, ⟨r, hr, rfl⟩, rest⟩ := h
    obtain ⟨f0, A, I, Qs⟩ := ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) _ out rest fault
    simp only [Bool.or_eq_false_iff] at f0
    obtain ⟨A1, I1, Q1⟩ := step x (by simp) s.1 r hr f0.2
    refine ⟨f0.1, ?_, trans _ _ _ I1 I, fun y hy => ?_⟩
    · rw [List.map_cons, List.sum_cons]; exact A1.trans A
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact mono _ _ _ Q1 I
      · exact Qs y hy

/-! ## `add_col` inside its callers (lines 209-214) -/

/-- `add_sym` with the rows of `(ξ, x)`, then the rows of `y` into `F i`. -/
noncomputable def addColStep (P : Places n J) (S : BallForm n J d) (i : Fin J) {c : ℕ} (cols : Fin c → Fin n)
    (X : BallMat .complex (d i + P.z i) c) : Prog (BallForm n J d × Bool) := do
  let s1 ← symStep S (P.x i) cols (pick X (Fin.natAdd (d i)) id) 1
  let s2 ← fyStep s1.1 i cols (pick X (Fin.castAdd (P.z i)) id) 1
  pure (s2.1, s1.2 || s2.2)

/-- The term of `add_col`. -/
noncomputable def colTerm (P : Places n J) (i : Fin J) {c : ℕ} (cols : Fin c → Fin n)
    (Y : Matrix (Fin (d i + P.z i)) (Fin c) ℂ) : Form n J d :=
  symTerm (P.x i) cols 1 (Y.submatrix (Fin.natAdd (d i)) id) +
  fyTerm i cols 1 (Y.submatrix (Fin.castAdd (P.z i)) id)

theorem herm_colTerm (P : Places n J) (i : Fin J) {c : ℕ} (cols : Fin c → Fin n)
    (Y : Matrix (Fin (d i + P.z i)) (Fin c) ℂ) : Herm (colTerm P i cols Y : Form n J d) :=
  (herm_symTerm _ _ _ _).add (herm_fyTerm _ _ _ _)

/-- `2 Re T_i* Y v[cols]`, completely. -/
theorem value_colTerm (P : Places n J) (i : Fin J) {c : ℕ} (cols : Fin c → Fin n)
    (Y : Matrix (Fin (d i + P.z i)) (Fin c) ℂ) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (colTerm P i cols Y).value v y = 2 * (star (modeVec P v y i) ⬝ᵥ (Y *ᵥ (v ∘ cols))).re := by
  rw [colTerm, value_add, value_symTerm, value_fyTerm, modeVec, dot_append_left, Complex.add_re]
  push_cast; ring

theorem addColStep_spec {P : Places n J} {S : BallForm n J d} {i : Fin J} {c : ℕ} {cols : Fin c → Fin n}
    {X : BallMat .complex (d i + P.z i) c} (hi : Function.Injective (P.x i)) (hc : Function.Injective cols)
    {out : BallForm n J d × Bool} (h : out ∈ addColStep P S i cols X) (fault : out.2 = false)
    {Y : Matrix (Fin (d i + P.z i)) (Fin c) ℂ} (hX : EnclosesMat X Y) :
    Adds S out.1 (colTerm P i cols Y) ∧ out.1.H = S.H ∧ out.1.touched = S.touched ∧
      ∀ always, (∀ a, cols a ∈ always) → S.Clean always → out.1.Clean always := by
  simp only [addColStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨s1, h1, s2, h2, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨a1, y1, k1, t1⟩ := symStep_spec hi hc h1 fault.1
  obtain ⟨a2, -, k2, t2, c2⟩ := fyStep_spec hc h2 fault.2
  refine ⟨(a1 _ (pick_encloses hX _ _)).trans (a2 _ (pick_encloses hX _ _)), k2.trans k1, t2.trans t1,
    fun always cin hcl => ?_⟩
  refine clean_of hcl (fun l => ?_) (fun l a _ ha r => ?_)
  · change S.touched l ⊆ s2.1.touched l
    rw [t2, t1]
  · change s2.1.Fy l r a = S.Fy l r a
    rw [c2 l a ?_ r, y1]
    rintro - ⟨b, rfl⟩
    exact ha (cin b)

theorem addColStep.exists_result [CellCalls.Total] (P : Places n J) (S : BallForm n J d) (i : Fin J) {c : ℕ} (cols : Fin c → Fin n)
    (X : BallMat .complex (d i + P.z i) c) : ∃ out, out ∈ addColStep P S i cols X ∧ out.2 = false := by
  obtain ⟨s1, h1⟩ := symStep.exists_result S (P.x i) cols (pick X (Fin.natAdd (d i)) id) 1
  obtain ⟨s2, h2⟩ := fyStep.exists_result s1 i cols (pick X (Fin.castAdd (P.z i)) id) 1
  exact ⟨_, ⟨_, h1, _, h2, rfl⟩, rfl⟩

/-! ## `_CellFormPart3._own_and_cross_potentials` (lines 505-647) -/

/-- What `_own_terms` and the geometry give for the own mode (lines 543-593). `a = len y`, `b = len T`. `yg`, `xpot`
may be "none". -/
structure OwnBalls (a b : ℕ) where
  energy : BallMat .complex b b
  pot : BallMat .complex b b
  yg : Option (BallMat .complex b b)
  xpot : Option (BallMat .complex b b)
  yyOm : BallMat .complex a a
  yyS : BallMat .complex a a
  yyV : BallMat .complex a a

/-- The exact matrices: `E` the energy, `Pt` the potential, `Yg` and `Xp` (0 if "none"), and the three Gram matrices
of the `y`-columns. -/
structure OwnExact (a b : ℕ) where
  E : Matrix (Fin b) (Fin b) ℂ
  Pt : Matrix (Fin b) (Fin b) ℂ
  Yg : Matrix (Fin b) (Fin b) ℂ
  Xp : Matrix (Fin b) (Fin b) ℂ
  Nom : Matrix (Fin a) (Fin a) ℂ
  Ns : Matrix (Fin a) (Fin a) ℂ
  Nv : Matrix (Fin a) (Fin a) ℂ

structure OwnBalls.Encloses {a b : ℕ} (B : OwnBalls a b) (E : OwnExact a b) : Prop where
  energy : EnclosesMat B.energy E.E
  pot : EnclosesMat B.pot E.Pt
  yg : ∀ A, B.yg = some A → EnclosesMat A E.Yg
  no_yg : B.yg = none → E.Yg = 0
  xpot : ∀ A, B.xpot = some A → EnclosesMat A E.Xp
  no_xpot : B.xpot = none → E.Xp = 0
  om : EnclosesMat B.yyOm E.Nom
  s : EnclosesMat B.yyS E.Ns
  v : EnclosesMat B.yyV E.Nv

/-- All seven are Hermitian (`_own_terms`: `P* (sum of Hermitian matrices) P`; `geometry`: Gram matrices). -/
structure OwnExact.Herm {a b : ℕ} (X : OwnExact a b) : Prop where
  E : X.E.IsHermitian
  Pt : X.Pt.IsHermitian
  Yg : X.Yg.IsHermitian
  Xp : X.Xp.IsHermitian
  Nom : X.Nom.IsHermitian
  Ns : X.Ns.IsHermitian
  Nv : X.Nv.IsHermitian

section own

variable (P : Places n J) (i : Fin J)

/-- The exact term of the own form of mode `i`, the same in part B and in part AB. -/
noncomputable def ownTerm (E : OwnExact (d i) (d i + P.z i)) (Aom As Av : ℚ) : Form n J d :=
  fTerm (P.x i) (P.x i) 1 (E.E.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i)) +
      E.Pt.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i)) + -(E.Yg.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i)))) +
  fyTerm i (P.x i) 1 (E.E.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i)) +
      E.Pt.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i)) + -(E.Yg.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i)))) +
  fTerm (P.x i) (P.x i) (-1) (E.Xp.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i))) +
  onH i (E.E.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i)) + -((Aom : ℂ) • E.Nom) + -((As : ℂ) • E.Ns) +
      -((Av : ℂ) • E.Nv) + -(((2 : ℚ) : ℂ) • E.Yg.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i))))

/-- Item 1 of the page. With `T = T_i`, `y = y_i`, `z = (ξ_i, x_i)`:
`q_E(T) + (q_pot(T) - y* pot_yy y) - y* (A_om N_om + A_s N_s + A_v N_v) y - (q_yg(T) + y* yg_yy y) - z* xpot_zz z`. -/
noncomputable def ownValue (E : OwnExact (d i) (d i + P.z i)) (Aom As Av : ℚ) (v : Fin n → ℂ)
    (y : ∀ j, Fin (d j) → ℂ) : ℝ :=
  qf E.E (modeVec P v y i) +
  (qf E.Pt (modeVec P v y i) - qf (E.Pt.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i))) (y i)) -
  ((Aom : ℝ) * qf E.Nom (y i) + (As : ℝ) * qf E.Ns (y i) + (Av : ℝ) * qf E.Nv (y i)) -
  (qf E.Yg (modeVec P v y i) + qf (E.Yg.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i))) (y i)) -
  qf (E.Xp.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i))) (v ∘ P.x i)

theorem herm_ownTerm {E : OwnExact (d i) (d i + P.z i)} (h : E.Herm) (Aom As Av : ℚ) :
    Herm (ownTerm P i E Aom As Av) := by
  refine (((herm_fTerm _ _ ?_).add (herm_fyTerm _ _ _ _)).add (herm_fTerm _ _ (h.Xp.submatrix _))).add
    (Herm.onH i ?_)
  · exact ((h.E.submatrix _).add (h.Pt.submatrix _)).add (h.Yg.submatrix _).neg
  · exact ((((h.E.submatrix _).add (herm_smul h.Nom (star_ratCast _)).neg).add
      (herm_smul h.Ns (star_ratCast _)).neg).add (herm_smul h.Nv (star_ratCast _)).neg).add
      (herm_smul (h.Yg.submatrix _) (star_ratCast _)).neg

theorem value_ownTerm {E : OwnExact (d i) (d i + P.z i)} (h : E.Herm) (Aom As Av : ℚ) (v : Fin n → ℂ)
    (y : ∀ j, Fin (d j) → ℂ) : (ownTerm P i E Aom As Av).value v y = ownValue P i E Aom As Av v y := by
  have hW : (E.E + E.Pt + -E.Yg).IsHermitian := (h.E.add h.Pt).add h.Yg.neg
  have W := qf_append hW (y i) (v ∘ P.x i)
  have ef : ∀ (f : ℚ) (X : Matrix (Fin (P.z i)) (Fin (P.z i)) ℂ),
      (fTerm (P.x i) (P.x i) f X : Form n J d).value v y = f * qf X (v ∘ P.x i) := fun f X => by
    rw [value_fTerm]; rfl
  simp only [ownTerm, value_add, ef, value_fyTerm, value_onH]
  simp only [Matrix.submatrix_add, Matrix.submatrix_neg, Pi.add_apply, Pi.neg_apply, qf_add', qf_minus, qf_smul] at W ⊢
  unfold ownValue modeVec
  push_cast
  linarith

/-- The `xpot` step (lines 560-561, 589-590). -/
noncomputable def subOpt (S : BallForm n J d) {z b : ℕ} (a : Fin z → Fin n) (sel : Fin z → Fin b)
    (X : Option (BallMat .complex b b)) : Prog (BallForm n J d × Bool) :=
  match X with
  | none => pure (S, false)
  | some A => fStep S a a (pick A sel sel) (-1)

theorem subOpt_spec {S : BallForm n J d} {z b : ℕ} {a : Fin z → Fin n} {sel : Fin z → Fin b}
    {X : Option (BallMat .complex b b)} (ha : Function.Injective a) {out : BallForm n J d × Bool}
    (h : out ∈ subOpt S a sel X) (fault : out.2 = false) {Y : Matrix (Fin b) (Fin b) ℂ}
    (some_ : ∀ A, X = some A → EnclosesMat A Y) (none_ : X = none → Y = 0) :
    Adds S out.1 (fTerm a a (-1) (Y.submatrix sel sel)) ∧ out.1.Fy = S.Fy ∧ out.1.H = S.H ∧
      out.1.touched = S.touched := by
  cases hX : X with
  | none =>
    rw [hX] at h
    have e : out = (S, false) := h
    have zs : (0 : Matrix (Fin b) (Fin b) ℂ).submatrix sel sel = 0 := rfl
    rw [e, none_ hX, zs, fTerm_zero]
    exact ⟨Adds.refl _, rfl, rfl, rfl⟩
  | some A =>
    rw [hX] at h
    obtain ⟨a1, y1, k1, t1⟩ := fStep_spec ha ha h fault
    exact ⟨a1 _ (pick_encloses (some_ A hX) _ _), y1, k1, t1⟩

theorem subOpt.exists_result [CellCalls.Total] (S : BallForm n J d) {z b : ℕ} (a : Fin z → Fin n) (sel : Fin z → Fin b)
    (X : Option (BallMat .complex b b)) : ∃ out, out ∈ subOpt S a sel X ∧ out.2 = false := by
  cases X with
  | none => exact ⟨(S, false), rfl, rfl⟩
  | some A =>
    obtain ⟨s, hs⟩ := fStep.exists_result S a a (pick A sel sel) (-1)
    exact ⟨_, hs, rfl⟩

/-- Lines 554-556: `whole` and `H`, with `yg` if there is one. -/
noncomputable def ownYg {a b : ℕ} (M : ArithModel) (yg : Option (BallMat .complex b b)) (sel : Fin a → Fin b)
    (whole : BallMat .complex b b) (H : BallMat .complex a a) :
    Prog (BallMat .complex b b × BallMat .complex a a) :=
  match yg with
  | none => pure (whole, H)
  | some Yg => do
    let two ← calls.scale 2 (pick Yg sel sel)
    pure (addC M whole (negM Yg), addC M H (negM two))

/-- Lines 546-561, part B. `H i` is set, `F` gets `whole_zz` and `-xpot_zz`, `F i` gets `whole_yz`. -/
noncomputable def ownStepB (M : ArithModel) (S : BallForm n J d) (B : OwnBalls (d i) (d i + P.z i)) (Aom As Av : ℚ) :
    Prog (BallForm n J d × Bool) := do
  let o1 ← calls.scale Aom B.yyOm
  let o2 ← calls.scale As B.yyS
  let o3 ← calls.scale Av B.yyV
  let whole0 := addC M B.energy B.pot
  let H0 := addC M (addC M (addC M (pick B.energy (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i))) (negM o1)) (negM o2))
    (negM o3)
  let g ← ownYg M B.yg (Fin.castAdd (P.z i)) whole0 H0
  let s2 ← fStep { S with H := Function.update S.H i g.2 } (P.x i) (P.x i)
    (pick g.1 (Fin.natAdd (d i)) (Fin.natAdd (d i))) 1
  let s3 ← fyStep s2.1 i (P.x i) (pick g.1 (Fin.castAdd (P.z i)) (Fin.natAdd (d i))) 1
  let s5 ← subOpt { s3.1 with touched := addList s3.1.touched i (P.xs i) } (P.x i) (Fin.natAdd (d i)) B.xpot
  pure (s5.1, s2.2 || s3.2 || s5.2)

/-- `pair_products` of one mode with itself: for a Hermitian `Y`, `add_pair(i, i, Y, .5)` adds `Y_zz` to `F` and
`Y_yz` to `F i`. -/
theorem pairTerm_half {Y : Matrix (Fin (d i + P.z i)) (Fin (d i + P.z i)) ℂ} (hY : Y.IsHermitian) :
    (pairTerm P i i (1 / 2) Y : Form n J d) =
      fTerm (P.x i) (P.x i) 1 (Y.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i))) +
      fyTerm i (P.x i) 1 (Y.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i))) := by
  have e : (Y.submatrix (Fin.natAdd (d i)) (Fin.castAdd (P.z i)))ᴴ =
      Y.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i)) := by
    rw [Matrix.conjTranspose_submatrix, hY.eq]
  have half : (((1 / 2 : ℚ)) : ℂ) + (((1 / 2 : ℚ)) : ℂ) = ((1 : ℚ) : ℂ) := by push_cast; ring
  have s : (symTerm (P.x i) (P.x i) (1 / 2) (Y.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i))) : Form n J d) =
      fTerm (P.x i) (P.x i) 1 (Y.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i))) := by
    rw [symTerm, fTerm, Matrix.conjTranspose_smul, star_ratCast, scatter_adjoint, (hY.submatrix _).eq,
      ← add_smul, half]
  have f : fyTerm i (P.x i) (1 / 2) (Y.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i))) +
      fyTerm i (P.x i) (1 / 2) (Y.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i))) =
      fyTerm i (P.x i) 1 (Y.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i))) := by
    rw [fyTerm, fyTerm, ← onFy_add, ← add_smul, half]
  rw [pairTerm, e, add_assoc, f, s]

/-- `.5 (Y_yy + Y_yy*)` is `Y_yy` for a Hermitian `Y`. -/
theorem blockTerm_half {Y : Matrix (Fin (d i)) (Fin (d i)) ℂ} (hY : Y.IsHermitian) :
    blockTerm (1 / 2) rfl Y = Y := by
  have e : blockTerm (1 / 2) rfl Y = (((1 / 2 : ℚ)) : ℂ) • Y + (((1 / 2 : ℚ)) : ℂ) • Yᴴ := rfl
  have half : (((1 / 2 : ℚ)) : ℂ) + (((1 / 2 : ℚ)) : ℂ) = 1 := by push_cast; ring
  rw [e, hY.eq, ← add_smul, half, one_smul]

theorem addList_twice (t : Fin J → Finset (Fin n)) (j : Fin J) (s : Finset (Fin n)) :
    addList (addList t j s) j s = addList t j s := by
  unfold addList
  rw [Function.update_self, Function.update_idem, Finset.union_assoc, Finset.union_self]

/-- A step that only changes `H`. -/
theorem clean_setH {S : BallForm n J d} {always : Finset (Fin n)} (h : S.Clean always)
    (H : ∀ j, BallMat .complex (d j) (d j)) : ({ S with H := H } : BallForm n J d).Clean always := h

theorem ownStepB_spec {M : ArithModel} {S : BallForm n J d} {B : OwnBalls (d i) (d i + P.z i)} {Aom As Av : ℚ}
    (hi : Function.Injective (P.x i))
    (zero : S.H i = fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero))
    {E : OwnExact (d i) (d i + P.z i)} (hB : B.Encloses E) {out : BallForm n J d × Bool}
    (h : out ∈ ownStepB P i M S B Aom As Av) (fault : out.2 = false) :
    Adds S out.1 (ownTerm P i E Aom As Av) ∧ out.1.touched = addList S.touched i (P.xs i) ∧
      ∀ always, S.Clean always → out.1.Clean always := by
  simp only [ownStepB, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨o1, h1, o2, h2, o3, h3, g, hg, s2, k2, s3, k3, s5, k5, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨f2, f3⟩, f5⟩ := fault
  have e1 := negM_encloses (h1 _ hB.om)
  have e2 := negM_encloses (h2 _ hB.s)
  have e3 := negM_encloses (h3 _ hB.v)
  unfold ownYg at hg
  have gs : EnclosesMat g.1 (E.E + E.Pt + -E.Yg) ∧ EnclosesMat g.2
      (E.E.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i)) + -((Aom : ℂ) • E.Nom) + -((As : ℂ) • E.Ns) +
      -((Av : ℂ) • E.Nv) + -(((2 : ℚ) : ℂ) • E.Yg.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i)))) := by
    have w0 := addC_encloses M hB.energy hB.pot
    have h0 := addC_encloses M (addC_encloses M (addC_encloses M
      (pick_encloses hB.energy (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i))) e1) e2) e3
    cases hY : B.yg with
    | none =>
      rw [hY] at hg
      have e : g = (_, _) := hg
      rw [e, hB.no_yg hY]
      refine ⟨by rw [neg_zero, add_zero]; exact w0, ?_⟩
      have z : (((2 : ℚ) : ℂ) • (0 : Matrix (Fin (d i + P.z i)) (Fin (d i + P.z i)) ℂ).submatrix
          (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i))) = 0 := by
        rw [Matrix.submatrix_zero]; exact smul_zero _
      rw [z, neg_zero, add_zero]; exact h0
    | some Yg =>
      rw [hY] at hg
      obtain ⟨two, ht, e⟩ := Prog.mem_bind.1 hg
      rw [Prog.mem_pure.1 e]
      exact ⟨addC_encloses M w0 (negM_encloses (hB.yg _ hY)),
        addC_encloses M h0 (negM_encloses (ht _ (pick_encloses (hB.yg _ hY) _ _)))⟩
  have aH := adds_setH (S := S) (j := i) zero gs.2
  obtain ⟨a2, y2, -, t2⟩ := fStep_spec hi hi k2 f2
  obtain ⟨a3, -, -, t3, c3⟩ := fyStep_spec hi k3 f3
  obtain ⟨a5, y5, -, t5⟩ := subOpt_spec hi k5 f5 hB.xpot hB.no_xpot
  have touched : s5.1.touched = addList S.touched i (P.xs i) := by
    rw [t5]; change addList s3.1.touched i (P.xs i) = _
    rw [t3, t2]
  refine ⟨?_, touched, fun always hc => ?_⟩
  · have A := (aH.trans (a2 _ (pick_encloses gs.1 _ _))).trans (a3 _ (pick_encloses gs.1 _ _))
    have A' : Adds S { s3.1 with touched := addList s3.1.touched i (P.xs i) } _ := fun E' hE' => A E' hE'
    have T := A'.trans a5
    have eq : ownTerm P i E Aom As Av = onH i (E.E.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i)) +
          -((Aom : ℂ) • E.Nom) + -((As : ℂ) • E.Ns) + -((Av : ℂ) • E.Nv) +
          -(((2 : ℚ) : ℂ) • E.Yg.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i)))) +
        fTerm (P.x i) (P.x i) 1 ((E.E + E.Pt + -E.Yg).submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i))) +
        fyTerm i (P.x i) 1 ((E.E + E.Pt + -E.Yg).submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i))) +
        fTerm (P.x i) (P.x i) (-1) (E.Xp.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i))) := by
      have s1 : ∀ (r : Fin (P.z i) → Fin (d i + P.z i)), (E.E + E.Pt + -E.Yg).submatrix r (Fin.natAdd (d i)) =
          E.E.submatrix r (Fin.natAdd (d i)) + E.Pt.submatrix r (Fin.natAdd (d i)) +
          -(E.Yg.submatrix r (Fin.natAdd (d i))) := fun _ => rfl
      have s2' : (E.E + E.Pt + -E.Yg).submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i)) =
          E.E.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i)) +
          E.Pt.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i)) +
          -(E.Yg.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i))) := rfl
      rw [ownTerm, s1, s2']
      abel
    rw [eq]; exact T
  · refine clean_of hc (fun l => ?_) (fun l c hcl _ r => ?_)
    · change S.touched l ⊆ s5.1.touched l
      rw [touched]; exact subset_addList _ _ _ _
    · change c ∉ s5.1.touched l at hcl
      rw [touched] at hcl
      change s5.1.Fy l r c = S.Fy l r c
      rw [y5]; change s3.1.Fy l r c = S.Fy l r c
      rw [c3 l c ?_ r, y2]
      rintro rfl ⟨x, rfl⟩
      exact hcl (mem_addList_self _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))

theorem ownStepB.exists_result [CellCalls.Total] (M : ArithModel) (S : BallForm n J d) (B : OwnBalls (d i) (d i + P.z i))
    (Aom As Av : ℚ) : ∃ out, out ∈ ownStepB P i M S B Aom As Av ∧ out.2 = false := by
  obtain ⟨o1, h1⟩ := calls.scale.exists_result Aom B.yyOm
  obtain ⟨o2, h2⟩ := calls.scale.exists_result As B.yyS
  obtain ⟨o3, h3⟩ := calls.scale.exists_result Av B.yyV
  have yg : ∀ (w : BallMat .complex (d i + P.z i) (d i + P.z i)) (H : BallMat .complex (d i) (d i)),
      ∃ g, g ∈ ownYg M B.yg (Fin.castAdd (P.z i)) w H := by
    intro w H
    unfold ownYg
    cases B.yg with
    | none => exact Prog.exists_pure _
    | some Yg => exact Prog.exists_bind (calls.scale.exists_result _ _) fun _ _ => Prog.exists_pure _
  obtain ⟨g, hg⟩ := yg (addC M B.energy B.pot) (addC M (addC M (addC M
    (pick B.energy (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i))) (negM o1)) (negM o2)) (negM o3))
  obtain ⟨s2, k2⟩ := fStep.exists_result { S with H := Function.update S.H i g.2 } (P.x i) (P.x i)
    (pick g.1 (Fin.natAdd (d i)) (Fin.natAdd (d i))) 1
  obtain ⟨s3, k3⟩ := fyStep.exists_result s2 i (P.x i) (pick g.1 (Fin.castAdd (P.z i)) (Fin.natAdd (d i))) 1
  obtain ⟨s5, k5, f5⟩ := subOpt.exists_result { s3 with touched := addList s3.touched i (P.xs i) } (P.x i)
    (Fin.natAdd (d i)) B.xpot
  refine ⟨(s5.1, false || false || s5.2), ?_, by simp [f5]⟩
  unfold ownStepB
  exact Prog.mem_bind.2 ⟨o1, h1, Prog.mem_bind.2 ⟨o2, h2, Prog.mem_bind.2 ⟨o3, h3, Prog.mem_bind.2 ⟨g, hg,
    Prog.mem_bind.2 ⟨_, k2, Prog.mem_bind.2 ⟨_, k3, Prog.mem_bind.2 ⟨s5, k5, rfl⟩⟩⟩⟩⟩⟩⟩

end own

/-! ### Ports: a neighbour's port matrix and the own port matrix -/

/-- The tables `S`, `Om`, `V` of one mode. -/
structure ModeBalls (r1 r2 r3 b : ℕ) where
  S : BallMat .complex r1 b
  Om : BallMat .complex r2 b
  V : BallMat .complex r3 b

structure ModeExact (r1 r2 r3 b : ℕ) where
  S : Matrix (Fin r1) (Fin b) ℂ
  Om : Matrix (Fin r2) (Fin b) ℂ
  V : Matrix (Fin r3) (Fin b) ℂ

structure ModeBalls.Encloses {r1 r2 r3 b : ℕ} (g : ModeBalls r1 r2 r3 b) (G : ModeExact r1 r2 r3 b) : Prop where
  S : EnclosesMat g.S G.S
  Om : EnclosesMat g.Om G.Om
  V : EnclosesMat g.V G.V

/-- A mode `j` of another block that sees the mode through the harmonic `a`: the tables `LG_low[a]`, `S_mult[a]`,
the tables of `j`, its port matrix with `c` columns. -/
structure Nbr (n r1 r2 r3 c : ℕ) where
  e : ℕ
  cols : Fin c → Fin n
  lg : BallMat .complex r1 r3
  sm : BallMat .complex r2 r2
  mode : ModeBalls r1 r2 r3 e
  w : BallMat .complex e c

structure NbrExact (r1 r2 r3 e c : ℕ) where
  L : Matrix (Fin r1) (Fin r3) ℂ
  Sg : Matrix (Fin r2) (Fin r2) ℂ
  mode : ModeExact r1 r2 r3 e
  W : Matrix (Fin e) (Fin c) ℂ

structure Nbr.Encloses {n r1 r2 r3 c : ℕ} (N : Nbr n r1 r2 r3 c) (E : NbrExact r1 r2 r3 N.e c) : Prop where
  L : EnclosesMat N.lg E.L
  Sg : EnclosesMat N.sm E.Sg
  mode : N.mode.Encloses E.mode
  W : EnclosesMat N.w E.W

/-- `B_ij` of `_curl_pairing`, for the mode `i` with `G` and the neighbour `E`. -/
noncomputable def NbrExact.B {r1 r2 r3 e c b : ℕ} (E : NbrExact r1 r2 r3 e c) (G : ModeExact r1 r2 r3 b) :
    Matrix (Fin b) (Fin e) ℂ := curlPair E.L E.Sg G.S G.Om G.V E.mode.S E.mode.V E.mode.Om

theorem curlPair_mul {r1 r2 r3 ci cj cw : ℕ} (L : Matrix (Fin r1) (Fin r3) ℂ) (Sg : Matrix (Fin r2) (Fin r2) ℂ)
    (Si : Matrix (Fin r1) (Fin ci) ℂ) (Oi : Matrix (Fin r2) (Fin ci) ℂ) (Vi : Matrix (Fin r3) (Fin ci) ℂ)
    (Sj : Matrix (Fin r1) (Fin cj) ℂ) (Vj : Matrix (Fin r3) (Fin cj) ℂ) (Oj : Matrix (Fin r2) (Fin cj) ℂ)
    (W : Matrix (Fin cj) (Fin cw) ℂ) :
    curlPair L Sg Si Oi Vi (Sj * W) (Vj * W) (Oj * W) = curlPair L Sg Si Oi Vi Sj Vj Oj * W := by
  simp only [curlPair, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Lines 613-616: `-1/2 w_i* x` at (ports of `i`, the columns), and its adjoint, both by `add_into`. -/
noncomputable def portPairStep (S : BallForm n J d) {b c : ℕ} (o : Option (PortBalls n b)) (cols : Fin c → Fin n)
    (x : BallMat .complex b c) : Prog (BallForm n J d × Bool) :=
  match o with
  | none => pure (S, false)
  | some o => do
    let h ← calls.hm o.w x
    let u ← calls.scale (-(1 / 2)) h.1
    let r ← symIntoStep S o.cols cols u
    pure (r.1, h.2 || r.2)

/-- The term of the port-port part, if the mode has a port matrix. -/
noncomputable def portTerm {b c : ℕ} (Wex : ∀ o : PortBalls n b, Matrix (Fin b) (Fin o.c) ℂ)
    (o : Option (PortBalls n b)) (cols : Fin c → Fin n) (X : Matrix (Fin b) (Fin c) ℂ) : Form n J d :=
  o.elim 0 fun o => symTerm o.cols cols (-(1 / 2)) ((Wex o)ᴴ * X)

theorem herm_portTerm {b c : ℕ} (Wex : ∀ o : PortBalls n b, Matrix (Fin b) (Fin o.c) ℂ)
    (o : Option (PortBalls n b)) (cols : Fin c → Fin n) (X : Matrix (Fin b) (Fin c) ℂ) :
    Herm (portTerm Wex o cols X : Form n J d) := by
  cases o with
  | none => exact Herm.zero
  | some o => exact herm_symTerm _ _ _ _

/-- `-Re (W_i eta_i)* X eta`. -/
theorem value_portTerm {b c : ℕ} (Wex : ∀ o : PortBalls n b, Matrix (Fin b) (Fin o.c) ℂ)
    (o : Option (PortBalls n b)) (cols : Fin c → Fin n) (X : Matrix (Fin b) (Fin c) ℂ) (v : Fin n → ℂ)
    (y : ∀ j, Fin (d j) → ℂ) : (portTerm Wex o cols X : Form n J d).value v y =
      o.elim 0 fun o => -(star (Wex o *ᵥ (v ∘ o.cols)) ⬝ᵥ (X *ᵥ (v ∘ cols))).re := by
  cases o with
  | none => exact Form.value_zero v y
  | some o =>
    change (symTerm o.cols cols (-(1 / 2)) ((Wex o)ᴴ * X) : Form n J d).value v y = _
    rw [value_symTerm, dot_gram]
    change _ = -(star (Wex o *ᵥ (v ∘ o.cols)) ⬝ᵥ (X *ᵥ (v ∘ cols))).re
    push_cast; ring

theorem portPairStep_spec {S : BallForm n J d} {b c : ℕ} {o : Option (PortBalls n b)} {cols : Fin c → Fin n}
    {x : BallMat .complex b c} {Wex : ∀ o : PortBalls n b, Matrix (Fin b) (Fin o.c) ℂ}
    (ho : ∀ o', o = some o' → Function.Injective o'.cols ∧ EnclosesMat o'.w (Wex o'))
    (hc : Function.Injective cols) {out : BallForm n J d × Bool} (h : out ∈ portPairStep S o cols x)
    (fault : out.2 = false) {X : Matrix (Fin b) (Fin c) ℂ} (hX : EnclosesMat x X) :
    Adds S out.1 (portTerm Wex o cols X) ∧ out.1.Fy = S.Fy ∧ out.1.H = S.H ∧ out.1.touched = S.touched := by
  cases o with
  | none =>
    have e : out = (S, false) := h
    rw [e]; exact ⟨Adds.refl _, rfl, rfl, rfl⟩
  | some o =>
    simp only [portPairStep, Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨g, hg, u, hu, r, hr, rfl⟩ := h
    simp only [Bool.or_eq_false_iff] at fault
    obtain ⟨hi, hw⟩ := ho o rfl
    obtain ⟨a, y1, k1, t1⟩ := symIntoStep_spec hi hc hr fault.2
    refine ⟨?_, y1, k1, t1⟩
    have A := a _ (hu _ (hg fault.1 _ _ hw hX))
    rwa [symTerm_smul] at A

theorem portPairStep.exists_result [CellCalls.Total] (S : BallForm n J d) {b c : ℕ} (o : Option (PortBalls n b))
    (cols : Fin c → Fin n) (x : BallMat .complex b c) : ∃ out, out ∈ portPairStep S o cols x ∧ out.2 = false := by
  cases o with
  | none => exact ⟨(S, false), rfl, rfl⟩
  | some o =>
    obtain ⟨g, hg⟩ := calls.hm.exists_result o.w x
    obtain ⟨u, hu⟩ := calls.scale.exists_result (-(1 / 2)) g
    obtain ⟨r, hr⟩ := symIntoStep.exists_result S o.cols cols u
    exact ⟨_, ⟨_, hg, _, hu, _, hr, rfl⟩, rfl⟩

/-- `2 Re T_i* B_ij w_j eta_j`, and `-Re (w_i eta_i)* B_ij w_j eta_j` if `i` has ports. -/
noncomputable def nbrTerm (P : Places n J) (i : Fin J) {r1 r2 r3 e c : ℕ} (G : ModeExact r1 r2 r3 (d i + P.z i))
    (E : NbrExact r1 r2 r3 e c) (cols : Fin c → Fin n)
    (Wex : ∀ o : PortBalls n (d i + P.z i), Matrix (Fin (d i + P.z i)) (Fin o.c) ℂ)
    (o : Option (PortBalls n (d i + P.z i))) : Form n J d :=
  colTerm P i cols (E.B G * E.W) + portTerm Wex o cols (E.B G * E.W)

/-- Line 578 (part B: `accumulate` of `w* x` with the factor -1) and line 646 (part AB: `add_into` of the negative of
`w* x`). -/
noncomputable def ownPortsF (partB : Bool) (S : BallForm n J d) {c : ℕ} (cols : Fin c → Fin n)
    (h : BallMat .complex c c) : Prog (BallForm n J d × Bool) :=
  if partB then fStep S cols cols h (-1) else intoStep S cols cols (negM h)

/-- Lines 574-578 (part B) and 643-647 (part AB): the own ports, with the potential `Mb` (`yg` or `yg_port`). -/
noncomputable def ownPortsStep (partB : Bool) (P : Places n J) (S : BallForm n J d) (i : Fin J)
    (o : PortBalls n (d i + P.z i)) (Mb : BallMat .complex (d i + P.z i) (d i + P.z i)) :
    Prog (BallForm n J d × Bool) := do
  let x ← calls.mm Mb o.w
  let s1 ← addColStep P S i o.cols x.1
  let h ← calls.hm o.w x.1
  let s2 ← ownPortsF partB s1.1 o.cols h.1
  pure (s2.1, x.2 || s1.2 || h.2 || s2.2)

/-- `2 Re T* Y (w eta) - (w eta)* Y (w eta)`. -/
noncomputable def ownPortTerm (P : Places n J) (i : Fin J) {c : ℕ} (cols : Fin c → Fin n)
    (Y : Matrix (Fin (d i + P.z i)) (Fin (d i + P.z i)) ℂ) (W : Matrix (Fin (d i + P.z i)) (Fin c) ℂ) :
    Form n J d := colTerm P i cols (Y * W) + fTerm cols cols (-1) (Wᴴ * (Y * W))

theorem herm_ownPortTerm (P : Places n J) (i : Fin J) {c : ℕ} (cols : Fin c → Fin n)
    {Y : Matrix (Fin (d i + P.z i)) (Fin (d i + P.z i)) ℂ} (hY : Y.IsHermitian)
    (W : Matrix (Fin (d i + P.z i)) (Fin c) ℂ) : Herm (ownPortTerm P i cols Y W : Form n J d) := by
  refine (herm_colTerm _ _ _ _).add (herm_fTerm _ _ ?_)
  rw [← Matrix.mul_assoc]
  exact Matrix.isHermitian_conjTranspose_mul_mul W hY

/-- Item 4 of the page. It is also `q_Y(T) - q_Y(T - w eta)`. -/
theorem value_ownPortTerm (P : Places n J) (i : Fin J) {c : ℕ} (cols : Fin c → Fin n)
    {Y : Matrix (Fin (d i + P.z i)) (Fin (d i + P.z i)) ℂ} (hY : Y.IsHermitian)
    (W : Matrix (Fin (d i + P.z i)) (Fin c) ℂ) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (ownPortTerm P i cols Y W : Form n J d).value v y =
      2 * (star (modeVec P v y i) ⬝ᵥ (Y *ᵥ (W *ᵥ (v ∘ cols)))).re - qf Y (W *ᵥ (v ∘ cols)) ∧
    (ownPortTerm P i cols Y W : Form n J d).value v y =
      qf Y (modeVec P v y i) - qf Y (modeVec P v y i - W *ᵥ (v ∘ cols)) := by
  have a : (ownPortTerm P i cols Y W : Form n J d).value v y =
      2 * (star (modeVec P v y i) ⬝ᵥ (Y *ᵥ (W *ᵥ (v ∘ cols)))).re - qf Y (W *ᵥ (v ∘ cols)) := by
    have e : (fTerm cols cols (-1) (Wᴴ * (Y * W)) : Form n J d).value v y = -qf Y (W *ᵥ (v ∘ cols)) := by
      rw [value_fTerm, dot_gram, ← Matrix.mulVec_mulVec]
      unfold qf; push_cast; ring
    rw [ownPortTerm, value_add, value_colTerm, e, ← Matrix.mulVec_mulVec]
    ring
  refine ⟨a, ?_⟩
  rw [a, qf_sub_vec hY]; ring

theorem ownPortsStep_spec {partB : Bool} {P : Places n J} {S : BallForm n J d} {i : Fin J}
    {o : PortBalls n (d i + P.z i)} {Mb : BallMat .complex (d i + P.z i) (d i + P.z i)}
    {Y : Matrix (Fin (d i + P.z i)) (Fin (d i + P.z i)) ℂ} {W : Matrix (Fin (d i + P.z i)) (Fin o.c) ℂ}
    (hM : EnclosesMat Mb Y) (hW : EnclosesMat o.w W) (hi : Function.Injective (P.x i))
    (hc : Function.Injective o.cols) {out : BallForm n J d × Bool}
    (h : out ∈ ownPortsStep partB P S i o Mb) (fault : out.2 = false) :
    Adds S out.1 (ownPortTerm P i o.cols Y W) ∧ out.1.H = S.H ∧ out.1.touched = S.touched ∧
      ∀ always, (∀ a, o.cols a ∈ always) → S.Clean always → out.1.Clean always := by
  simp only [ownPortsStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨x, hx, s1, h1, g, hg, s2, h2, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := fault
  have X : EnclosesMat x.1 (Y * W) := hx f1 _ _ hM hW
  have G : EnclosesMat g.1 (Wᴴ * (Y * W)) := hg f3 _ _ hW X
  obtain ⟨a1, k1, t1, c1⟩ := addColStep_spec hi hc h1 f2 X
  have two : Adds s1.1 s2.1 (fTerm o.cols o.cols (-1) (Wᴴ * (Y * W))) ∧ s2.1.Fy = s1.1.Fy ∧ s2.1.H = s1.1.H ∧
      s2.1.touched = s1.1.touched := by
    unfold ownPortsF at h2
    cases partB with
    | true =>
      obtain ⟨a, b, c, e⟩ := fStep_spec hc hc (show s2 ∈ fStep s1.1 o.cols o.cols g.1 (-1) from h2) f4
      exact ⟨a _ G, b, c, e⟩
    | false =>
      obtain ⟨a, b, c, e⟩ := intoStep_spec hc hc (show s2 ∈ intoStep s1.1 o.cols o.cols (negM g.1) from h2) f4
      have A := a _ (negM_encloses G)
      rw [fTerm_neg] at A
      exact ⟨A, b, c, e⟩
  obtain ⟨a2, y2, k2, t2⟩ := two
  refine ⟨a1.trans a2, k2.trans k1, t2.trans t1, fun always cin hcl => ?_⟩
  refine clean_of (c1 always cin hcl) (fun l => ?_) (fun l a _ _ r => ?_)
  · change s1.1.touched l ⊆ s2.1.touched l
    rw [t2]
  · change s2.1.Fy l r a = s1.1.Fy l r a
    rw [y2]

theorem ownPortsStep.exists_result [CellCalls.Total] (partB : Bool) (P : Places n J) (S : BallForm n J d) (i : Fin J)
    (o : PortBalls n (d i + P.z i)) (Mb : BallMat .complex (d i + P.z i) (d i + P.z i)) :
    ∃ out, out ∈ ownPortsStep partB P S i o Mb ∧ out.2 = false := by
  obtain ⟨x, hx⟩ := calls.mm.exists_result Mb o.w
  obtain ⟨s1, h1, f1⟩ := addColStep.exists_result P S i o.cols x
  obtain ⟨g, hg⟩ := calls.hm.exists_result o.w x
  have h2 : ∃ s2, s2 ∈ ownPortsF partB s1.1 o.cols g ∧ s2.2 = false := by
    unfold ownPortsF
    cases partB with
    | true =>
      obtain ⟨r, hr⟩ := fStep.exists_result s1.1 o.cols o.cols g (-1)
      exact ⟨(r, false), hr, rfl⟩
    | false =>
      obtain ⟨r, hr⟩ := intoStep.exists_result s1.1 o.cols o.cols (negM g)
      exact ⟨(r, false), hr, rfl⟩
  obtain ⟨s2, h2, f2⟩ := h2
  exact ⟨_, ⟨_, hx, s1, h1, _, hg, s2, h2, rfl⟩, by simp [f1, f2]⟩

noncomputable def ownPortsOpt (partB : Bool) (P : Places n J) (S : BallForm n J d) (i : Fin J)
    (ports : Option (PortBalls n (d i + P.z i) × BallMat .complex (d i + P.z i) (d i + P.z i))) :
    Prog (BallForm n J d × Bool) :=
  match ports with
  | none => pure (S, false)
  | some o => ownPortsStep partB P S i o.1 o.2

/-! ### The coupling between own modes (lines 596-641) -/

/-- The shorter matrix `B' = S_i* L V_j - Om_i* S Om_j`. -/
noncomputable def shortPair {r1 r2 r3 ci cj : ℕ} (L : Matrix (Fin r1) (Fin r3) ℂ) (Sg : Matrix (Fin r2) (Fin r2) ℂ)
    (Si : Matrix (Fin r1) (Fin ci) ℂ) (Oi : Matrix (Fin r2) (Fin ci) ℂ) (Vj : Matrix (Fin r3) (Fin cj) ℂ)
    (Oj : Matrix (Fin r2) (Fin cj) ℂ) : Matrix (Fin ci) (Fin cj) ℂ := Siᴴ * L * Vj - Oiᴴ * Sg * Oj

/-- The term of one pair `(i, j)` swapped: `Re T_i* V_i* L^T S_j T_j = Re T_j* S_j* (conj L) V_i T_i`. -/
private lemma swap_re {r1 r3 ci cj : ℕ} (L : Matrix (Fin r1) (Fin r3) ℂ) (Vi : Matrix (Fin r3) (Fin ci) ℂ)
    (Sj : Matrix (Fin r1) (Fin cj) ℂ) (a : Fin ci → ℂ) (b : Fin cj → ℂ) :
    (star a ⬝ᵥ ((Viᴴ * Lᵀ * Sj) *ᵥ b)).re = (star b ⬝ᵥ ((Sjᴴ * L.map star * Vi) *ᵥ a)).re := by
  have l : (Lᵀ)ᴴ = L.map star := rfl
  have e : (Viᴴ * Lᵀ * Sj)ᴴ = Sjᴴ * L.map star * Vi := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, l, Matrix.mul_assoc]
  rw [← e, dot_conjTranspose, Complex.star_def, Complex.conj_re]

/-- **The symmetrization of item 2.** `pairs` is closed under the swap, and the table of the swapped pair is the
conjugate (the fields for `-a` are the conjugates). Then the sum over all pairs of `Re T_i* B' T_j` is that of
`Re T_i* B T_j`, `B` of `_curl_pairing`, for all vectors `T`. -/
theorem curlPair_sum {ι : Type} [DecidableEq ι] {r1 r2 r3 : ℕ} {len : ι → ℕ} (pairs : Finset (ι × ι))
    (swap : ∀ q ∈ pairs, q.swap ∈ pairs) (Si : ∀ i, Matrix (Fin r1) (Fin (len i)) ℂ)
    (Om : ∀ i, Matrix (Fin r2) (Fin (len i)) ℂ) (V : ∀ i, Matrix (Fin r3) (Fin (len i)) ℂ)
    (L : ι → ι → Matrix (Fin r1) (Fin r3) ℂ) (Sg : ι → ι → Matrix (Fin r2) (Fin r2) ℂ)
    (conjL : ∀ q ∈ pairs, L q.2 q.1 = (L q.1 q.2).map star) (T : ∀ i, Fin (len i) → ℂ) :
    ∑ q ∈ pairs, (star (T q.1) ⬝ᵥ (shortPair (L q.1 q.2) (Sg q.1 q.2) (Si q.1) (Om q.1) (V q.2) (Om q.2) *ᵥ
      T q.2)).re =
    ∑ q ∈ pairs, (star (T q.1) ⬝ᵥ (curlPair (L q.1 q.2) (Sg q.1 q.2) (Si q.1) (Om q.1) (V q.1) (Si q.2) (V q.2)
      (Om q.2) *ᵥ T q.2)).re := by
  set g : ι × ι → ℝ := fun q => (star (T q.1) ⬝ᵥ (((Si q.1)ᴴ * L q.1 q.2 * V q.2) *ᵥ T q.2)).re / 2 with hg
  have one : ∀ q ∈ pairs,
      (star (T q.1) ⬝ᵥ (shortPair (L q.1 q.2) (Sg q.1 q.2) (Si q.1) (Om q.1) (V q.2) (Om q.2) *ᵥ T q.2)).re =
      (star (T q.1) ⬝ᵥ (curlPair (L q.1 q.2) (Sg q.1 q.2) (Si q.1) (Om q.1) (V q.1) (Si q.2) (V q.2)
        (Om q.2) *ᵥ T q.2)).re + (g q - g q.swap) := by
    intro q hq
    have sw := swap_re (L q.1 q.2) (V q.1) (Si q.2) (T q.1) (T q.2)
    rw [← conjL q hq] at sw
    have half : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = z.re / 2 := fun z => by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]; ring
    simp only [shortPair, curlPair, hg, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.sub_re, half, Prod.fst_swap,
      Prod.snd_swap]
    rw [sw]; ring
  have zero : ∑ q ∈ pairs, (g q - g q.swap) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Finset.sum_nbij' Prod.swap Prod.swap swap swap (fun q _ => q.swap_swap) (fun q _ => q.swap_swap)
      (fun q _ => by rw [Prod.swap_swap])
  rw [Finset.sum_congr rfl one, Finset.sum_add_distrib, zero, add_zero]

/-- **Item 2 of the page.** The terms of the program (`B'`) sum to `Re T_i* B T_j` without the y-y part, over all
ordered pairs of own modes that a harmonic joins. -/
theorem _CellFormPart3._own_and_cross_potentials.coupling_sum (P : Places n J) {r1 r2 r3 : ℕ}
    (pairs : Finset (Fin J × Fin J)) (swap : ∀ q ∈ pairs, q.swap ∈ pairs)
    (Si : ∀ i, Matrix (Fin r1) (Fin (d i + P.z i)) ℂ) (Om : ∀ i, Matrix (Fin r2) (Fin (d i + P.z i)) ℂ)
    (V : ∀ i, Matrix (Fin r3) (Fin (d i + P.z i)) ℂ) (L : Fin J → Fin J → Matrix (Fin r1) (Fin r3) ℂ)
    (Sg : Fin J → Fin J → Matrix (Fin r2) (Fin r2) ℂ) (conjL : ∀ q ∈ pairs, L q.2 q.1 = (L q.1 q.2).map star)
    (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    let B := fun q : Fin J × Fin J =>
      curlPair (L q.1 q.2) (Sg q.1 q.2) (Si q.1) (Om q.1) (V q.1) (Si q.2) (V q.2) (Om q.2)
    ∑ q ∈ pairs, (pairTerm P q.1 q.2 (1 / 2)
        (shortPair (L q.1 q.2) (Sg q.1 q.2) (Si q.1) (Om q.1) (V q.2) (Om q.2)) : Form n J d).value v y =
      ∑ q ∈ pairs, ((star (modeVec P v y q.1) ⬝ᵥ (B q *ᵥ modeVec P v y q.2)).re -
        (star (y q.1) ⬝ᵥ ((B q).submatrix (Fin.castAdd (P.z q.1)) (Fin.castAdd (P.z q.2)) *ᵥ y q.2)).re) := by
  intro B
  have yy : ∀ (q : Fin J × Fin J) (X : Matrix (Fin (d q.1 + P.z q.1)) (Fin (d q.2 + P.z q.2)) ℂ),
      star (y q.1) ⬝ᵥ (X.submatrix (Fin.castAdd (P.z q.1)) (Fin.castAdd (P.z q.2)) *ᵥ y q.2) =
      star (Fin.append (y q.1) (0 : Fin (P.z q.1) → ℂ)) ⬝ᵥ (X *ᵥ Fin.append (y q.2) (0 : Fin (P.z q.2) → ℂ)) := by
    intro q X
    rw [dot_append]
    simp
  have e : ∀ q : Fin J × Fin J, (pairTerm P q.1 q.2 (1 / 2)
      (shortPair (L q.1 q.2) (Sg q.1 q.2) (Si q.1) (Om q.1) (V q.2) (Om q.2)) : Form n J d).value v y =
      (star (modeVec P v y q.1) ⬝ᵥ (shortPair (L q.1 q.2) (Sg q.1 q.2) (Si q.1) (Om q.1) (V q.2) (Om q.2) *ᵥ
        modeVec P v y q.2)).re -
      (star (Fin.append (y q.1) (0 : Fin (P.z q.1) → ℂ)) ⬝ᵥ
        (shortPair (L q.1 q.2) (Sg q.1 q.2) (Si q.1) (Om q.1) (V q.2) (Om q.2) *ᵥ
          Fin.append (y q.2) (0 : Fin (P.z q.2) → ℂ))).re := by
    intro q
    rw [value_pairTerm, yy]
    push_cast; ring
  rw [Finset.sum_congr rfl fun q _ => e q, Finset.sum_sub_distrib,
    curlPair_sum (len := fun i => d i + P.z i) pairs swap Si Om V L Sg conjL (fun i => modeVec P v y i),
    curlPair_sum (len := fun i => d i + P.z i) pairs swap Si Om V L Sg conjL
      (fun i => Fin.append (y i) (0 : Fin (P.z i) → ℂ)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [yy q (B q)]

/-! ### One round of the loop -/

/-- An own mode `j` that the own mode `i` sees through the harmonic `a`: `LG_low[a]`, `S_mult[a]`, and `Om_j`, `V_j`. -/
structure OwnNbr (P : Places n J) (d : Fin J → ℕ) (r1 r2 r3 : ℕ) where
  j : Fin J
  lg : BallMat .complex r1 r3
  sm : BallMat .complex r2 r2
  Om : BallMat .complex r2 (d j + P.z j)
  V : BallMat .complex r3 (d j + P.z j)

structure OwnNbrExact (P : Places n J) (d : Fin J → ℕ) (r1 r2 r3 : ℕ) (j : Fin J) where
  L : Matrix (Fin r1) (Fin r3) ℂ
  Sg : Matrix (Fin r2) (Fin r2) ℂ
  Om : Matrix (Fin r2) (Fin (d j + P.z j)) ℂ
  V : Matrix (Fin r3) (Fin (d j + P.z j)) ℂ

structure OwnNbr.Encloses {P : Places n J} {r1 r2 r3 : ℕ} (c : OwnNbr P d r1 r2 r3)
    (E : OwnNbrExact P d r1 r2 r3 c.j) : Prop where
  L : EnclosesMat c.lg E.L
  Sg : EnclosesMat c.sm E.Sg
  Om : EnclosesMat c.Om E.Om
  V : EnclosesMat c.V E.V

/-- What one round adds. -/
noncomputable def ownAndCrossTerm (P : Places n J) (i : Fin J) (part : Part) (E : OwnExact (d i) (d i + P.z i))
    (Aom As Av : ℚ) (Δxk : Form n J d) {r1 r2 r3 : ℕ} (G : ModeExact r1 r2 r3 (d i + P.z i))
    (nbrs : List (Σ c, Nbr n r1 r2 r3 c)) (ex : ∀ N : Σ c, Nbr n r1 r2 r3 c, NbrExact r1 r2 r3 N.2.e N.1)
    (owns : List (OwnNbr P d r1 r2 r3)) (oex : ∀ c : OwnNbr P d r1 r2 r3, OwnNbrExact P d r1 r2 r3 c.j)
    (ports : Option (PortBalls n (d i + P.z i) × BallMat .complex (d i + P.z i) (d i + P.z i)))
    (Wex : ∀ o : PortBalls n (d i + P.z i), Matrix (Fin (d i + P.z i)) (Fin o.c) ℂ)
    (Yp : Matrix (Fin (d i + P.z i)) (Fin (d i + P.z i)) ℂ) : Form n J d :=
  (if part = .A then 0 else ownTerm P i E Aom As Av) + (if part = .B then Δxk else 0) +
  ((if part = .B then [] else nbrs).map fun N => nbrTerm P i G (ex N) N.2.cols Wex (ports.map Prod.fst)).sum +
  ((if part = .B then [] else owns).map fun c =>
    pairTerm P i c.j (1 / 2) (shortPair (oex c).L (oex c).Sg G.S G.Om (oex c).V (oex c).Om)).sum +
  ports.elim 0 fun o => ownPortTerm P i o.1.cols Yp (Wex o.1)

/-! ## `_CellFormPart3._cross_port_columns` (lines 649-690) -/

/-- Several ball matrices side by side. -/
def hcatAll {kk : Kind} {K a : ℕ} {g : Fin K → ℕ} (A : ∀ k, BallMat kk a (g k)) : BallMat kk a (∑ k, g k) :=
  fun r => joined fun k c => A k r c

/-- Several ball matrices one above the other. -/
def vcatAll {kk : Kind} {K b : ℕ} {g : Fin K → ℕ} (B : ∀ k, BallMat kk (g k) b) : BallMat kk (∑ k, g k) b :=
  fun i c => joined (fun k r => B k r c) i

def hcatAllM {K a : ℕ} {g : Fin K → ℕ} (A : ∀ k, Matrix (Fin a) (Fin (g k)) ℂ) :
    Matrix (Fin a) (Fin (∑ k, g k)) ℂ := Matrix.of fun r => joined fun k c => A k r c

def vcatAllM {K b : ℕ} {g : Fin K → ℕ} (B : ∀ k, Matrix (Fin (g k)) (Fin b) ℂ) :
    Matrix (Fin (∑ k, g k)) (Fin b) ℂ := Matrix.of fun i c => joined (fun k r => B k r c) i

theorem hcatAll_encloses {kk : Kind} {K a : ℕ} {g : Fin K → ℕ} {A : ∀ k, BallMat kk a (g k)}
    {X : ∀ k, Matrix (Fin a) (Fin (g k)) ℂ} (h : ∀ k, EnclosesMat (A k) (X k)) :
    EnclosesMat (hcatAll A) (hcatAllM X) := fun r _ => h _ r _

theorem vcatAll_encloses {kk : Kind} {K b : ℕ} {g : Fin K → ℕ} {B : ∀ k, BallMat kk (g k) b}
    {X : ∀ k, Matrix (Fin (g k)) (Fin b) ℂ} (h : ∀ k, EnclosesMat (B k) (X k)) :
    EnclosesMat (vcatAll B) (vcatAllM X) := fun _ c => h _ _ c

theorem hcatAll_mul_vcatAll {K a b : ℕ} {g : Fin K → ℕ} (A : ∀ k, Matrix (Fin a) (Fin (g k)) ℂ)
    (B : ∀ k, Matrix (Fin (g k)) (Fin b) ℂ) : hcatAllM A * vcatAllM B = ∑ k, A k * B k := by
  ext r c
  rw [Matrix.mul_apply, Matrix.sum_apply]
  exact sum_joined (fun k s => A k r s * B k s c)

/-- Which way the sum `x` is formed: from the three sums (lines 673-685), or by the matrices side by side (668-671),
made now or out of the store. -/
inductive Way (b w : ℕ)
  | sums
  | made
  | stored (B : BallMat .complex b w)

section cross

variable {r1 r2 r3 b C c K : ℕ}

/-- `X = Σ_k B_ik W_k`, all columns. -/
noncomputable def crossSum (G : ModeExact r1 r2 r3 b) (ps : Fin K → Nbr n r1 r2 r3 C)
    (ex : ∀ k, NbrExact r1 r2 r3 (ps k).e C) : Matrix (Fin b) (Fin C) ℂ := ∑ k, (ex k).B G * (ex k).W

lemma no_mark {K : ℕ} {β : Fin K → Type} {B : ∀ k, β k × Bool} (h : decide (∃ k, (B k).2 = true) = false)
    (k : Fin K) : (B k).2 = false := by
  simp only [decide_eq_false_iff_not, not_exists, Bool.not_eq_true] at h
  exact h k

/-- Lines 686-689: `add_sym` of `w_i* x` with the factor -1/2, if `i` has ports. -/
noncomputable def crossPortStep {b c' : ℕ} (S : BallForm n J d) (o : Option (PortBalls n b)) (cols : Fin c' → Fin n)
    (x : BallMat .complex b c') : Prog (BallForm n J d × Bool) :=
  match o with
  | none => pure (S, false)
  | some o => do
    let h ← calls.hm o.w x
    let r ← symStep S o.cols cols h.1 (-(1 / 2))
    pure (r.1, h.2 || r.2)

/-- The term of one piece. -/
noncomputable def pieceTerm (P : Places n J) (i : Fin J) (cols : Fin C → Fin n) (e : Fin c → Fin C)
    (X : Matrix (Fin (d i + P.z i)) (Fin C) ℂ) (o : Option (PortBalls n (d i + P.z i)))
    (Wex : ∀ o : PortBalls n (d i + P.z i), Matrix (Fin (d i + P.z i)) (Fin o.c) ℂ) : Form n J d :=
  colTerm P i (cols ∘ e) (X.submatrix id e) + portTerm Wex o (cols ∘ e) (X.submatrix id e)

end cross

/-- The pieces `[f, f + step)`, `f = 0, step, ...`, cut the columns without gap and without overlap. -/
theorem sum_strips {β : Type} [AddCommMonoid β] (N step count : ℕ) (cover : N ≤ count * step) (f : Fin N → β) :
    ∑ t ∈ Finset.range count, ∑ c, f (stripMap N step (t * step) c) = ∑ x, f x := by
  set F : ℕ → β := fun x => if h : x < N then f ⟨x, h⟩ else 0 with hF
  have inner : ∀ t, ∑ c, f (stripMap N step (t * step) c) =
      ∑ x ∈ Finset.Ico (min (t * step) N) (min ((t + 1) * step) N), F x := by
    intro t
    have e : ∀ c : Fin (min step (N - t * step)), f (stripMap N step (t * step) c) = F (t * step + c.1) := by
      intro c
      have : t * step + c.1 < N := by have := c.2; omega
      simp only [hF, dif_pos this, stripMap]
    rw [Finset.sum_congr rfl fun c _ => e c, Fin.sum_univ_eq_sum_range fun c => F (t * step + c),
      Finset.sum_Ico_eq_sum_range]
    have next : (t + 1) * step = t * step + step := by ring
    by_cases h : t * step < N
    · rw [min_eq_left h.le, next]
      congr 2
      omega
    · have a : min (t * step) N = N := min_eq_right (by omega)
      have b : min ((t + 1) * step) N = N := min_eq_right (by omega)
      have c : min step (N - t * step) = 0 := by omega
      rw [a, b, c, Nat.sub_self]
      simp
  have all : ∀ count, ∑ t ∈ Finset.range count, ∑ x ∈ Finset.Ico (min (t * step) N) (min ((t + 1) * step) N), F x =
      ∑ x ∈ Finset.range (min (count * step) N), F x := by
    intro count
    induction count with
    | zero => simp
    | succ count ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_add_sum_Ico]
      exact min_le_min (Nat.mul_le_mul_right _ (Nat.le_succ _)) le_rfl
  rw [Finset.sum_congr rfl fun t _ => inner t, all, min_eq_right cover, ← Fin.sum_univ_eq_sum_range F]
  exact Finset.sum_congr rfl fun x _ => by simp only [hF, dif_pos x.2, Fin.eta]

/-! ## Rows of low and of high degree -/

/-- The rows that `lo` does not pick. -/
def hiSet {p : ℕ} (lo : Fin p → Fin m) : Finset (Fin m) := Finset.univ.filter fun r => ∀ x, lo x ≠ r

/-- They, in rising order. -/
noncomputable def hiRows {p : ℕ} (lo : Fin p → Fin m) : Fin (hiSet lo).card → Fin m := (hiSet lo).orderEmbOfFin rfl

theorem sum_split {β : Type} [AddCommMonoid β] {p : ℕ} (lo : Fin p → Fin m) (hlo : Function.Injective lo)
    (f : Fin m → β) : ∑ r, f r = ∑ x, f (lo x) + ∑ x, f (hiRows lo x) := by
  have a : ∑ x, f (lo x) = ∑ r ∈ Finset.univ.image lo, f r := (Finset.sum_image fun _ _ _ _ h => hlo h).symm
  have b : ∑ x, f (hiRows lo x) = ∑ r ∈ hiSet lo, f r := by
    have e : Finset.univ.image (hiRows lo) = hiSet lo := Finset.image_orderEmbOfFin_univ _ _
    have g : ∑ r ∈ Finset.univ.image (hiRows lo), f r = ∑ x, f (hiRows lo x) :=
      Finset.sum_image fun _ _ _ _ h => ((hiSet lo).orderEmbOfFin rfl).injective h
    exact g.symm.trans (Finset.sum_congr e fun _ _ => rfl)
  have c : hiSet lo = (Finset.univ.image lo)ᶜ := by
    ext r; simp [hiSet]
  rw [a, b, c, Finset.sum_add_sum_compl]

/-- The low and the high rows are all rows, each once. -/
theorem sq_split {p : ℕ} (lo : Fin p → Fin m) (hlo : Function.Injective lo) (z : Fin m → ℂ) :
    sq z = sq (z ∘ lo) + sq (z ∘ hiRows lo) := sum_split lo hlo _

section hold

variable {re δ ze nb nf Q1 : ℕ}

/-! ## `_CellFormPart4._hold_columns` (lines 1037-1103) -/

/-- The data of one column, 0 beyond the degree `δ` in `z` (line 1071). -/
def zfill (vals : Fin nf → Fin nb → Fin (δ + 1) → Fin (δ + 1) → ComplexF) (f : Fin nf) (c : Fin nb)
    (a : Fin (δ + 1)) (l : ℕ) : ComplexF :=
  if h : l < δ + 1 then vals f c a ⟨l, h⟩ else (float64Zero, float64Zero)

/-- Lines 1069-1074: the coefficients of `p_a(r) p_l(z)`, filled up with zeros to `ze` degrees in `z`, times the table
`rhat` in `r`, sorted to rows (component, degree in `r`, degree in `z`). -/
noncomputable def _CellFormPart4._hold_columns.rhat_coefficients (rhat : BallMat .real re (δ + 1))
    (vals : Fin nf → Fin nb → Fin (δ + 1) → Fin (δ + 1) → ComplexF) :
    Prog (BallMat .complex (nb * (re * ze)) nf × Bool) := do
  let data : Arr .complex (δ + 1) (nb * (ze * nf)) := fun a col =>
    zfill vals (finProdFinEquiv.symm (finProdFinEquiv.symm col).2).2 (finProdFinEquiv.symm col).1 a
      (finProdFinEquiv.symm (finProdFinEquiv.symm col).2).1.val
  let P ← calls.mm rhat (BallBackend.data data)
  pure (fun row f => P.1 (finProdFinEquiv.symm (finProdFinEquiv.symm row).2).1
    (finProdFinEquiv ((finProdFinEquiv.symm row).1,
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm row).2).2, f))), P.2)

/-- The exact coefficients: at (component `c`, `i`, `l`) and column `f`, `Σ_a t_ia V_f,c,a,l`, and 0 for `l > δ`. -/
noncomputable def coefM (t : Fin re → Fin (δ + 1) → ℝ)
    (V : Fin nf → Fin nb → Fin (δ + 1) → Fin (δ + 1) → ℂ) : Matrix (Fin (nb * (re * ze))) (Fin nf) ℂ :=
  Matrix.of fun row f => ∑ a, (t (finProdFinEquiv.symm (finProdFinEquiv.symm row).2).1 a : ℂ) *
    (if h : (finProdFinEquiv.symm (finProdFinEquiv.symm row).2).2.val < δ + 1 then
      V f (finProdFinEquiv.symm row).1 a ⟨(finProdFinEquiv.symm (finProdFinEquiv.symm row).2).2.val, h⟩ else 0)

theorem rhat_coefficients_encloses {rhat : BallMat .real re (δ + 1)} {t : Fin re → Fin (δ + 1) → ℝ}
    (ht : EnclosesMat rhat (Matrix.of fun i a => (t i a : ℂ)))
    {vals : Fin nf → Fin nb → Fin (δ + 1) → Fin (δ + 1) → ComplexF}
    {out : BallMat .complex (nb * (re * ze)) nf × Bool}
    (h : out ∈ _CellFormPart4._hold_columns.rhat_coefficients rhat vals) (fault : out.2 = false) :
    EnclosesMat out.1 (coefM t fun f c a l => NumOf.val (k := .complex) (vals f c a l)) := by
  simp only [_CellFormPart4._hold_columns.rhat_coefficients, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨P, hP, rfl⟩ := h
  intro row f
  have a := hP fault _ _ ht (BallBackend.data.contract _).2.1
    (finProdFinEquiv.symm (finProdFinEquiv.symm row).2).1
    (finProdFinEquiv ((finProdFinEquiv.symm row).1,
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm row).2).2, f)))
  have z : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := by
    simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val, Complex.ext_iff]
  refine Eq.subst (motive := fun w => (P.1 (finProdFinEquiv.symm (finProdFinEquiv.symm row).2).1
    (finProdFinEquiv ((finProdFinEquiv.symm row).1,
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm row).2).2, f)))).Encloses w) ?_ a
  rw [Matrix.mul_apply]
  unfold coefM
  rw [Matrix.of_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.of_apply, Arr.exact, Equiv.symm_apply_apply, zfill]
  split_ifs
  · rfl
  · exact congrArg _ z

theorem rhat_coefficients.exists_result [CellCalls.Total] (rhat : BallMat .real re (δ + 1))
    (vals : Fin nf → Fin nb → Fin (δ + 1) → Fin (δ + 1) → ComplexF) :
    ∃ out, out ∈ _CellFormPart4._hold_columns.rhat_coefficients (ze := ze) rhat vals ∧ out.2 = false := by
  unfold _CellFormPart4._hold_columns.rhat_coefficients
  exact ⟨_, Prog.mem_bind.2 ⟨_, (calls.mm.exists_result _ _).choose_spec, rfl⟩, rfl⟩

/-- With the columns of `½ Xl` first and `Xh` after them: `coefM` times `(κ, ζ)` are the coefficients of `r̂ Z`,
`Z = Σ_m (½ κ_m Xl_m + ζ_m Xh_m)`. -/
theorem coefM_mulVec {kh : ℕ} (t : Fin re → Fin (δ + 1) → ℝ)
    (Xl Xh : Fin kh → Fin nb → Fin (δ + 1) → Fin (δ + 1) → ℂ) (κ ζ : Fin kh → ℂ) (c : Fin nb) (i : Fin re)
    (l : Fin ze) :
    ((coefM t (Fin.append (fun m c a b => (1 / 2 : ℂ) * Xl m c a b) Xh) : Matrix (Fin (nb * (re * ze))) _ ℂ) *ᵥ
        Fin.append κ ζ) (finProdFinEquiv (c, finProdFinEquiv (i, l))) =
      ∑ a, (t i a : ℂ) * (if h : l.val < δ + 1 then
        ∑ m, ((1 / 2 : ℂ) * κ m * Xl m c a ⟨l.val, h⟩ + ζ m * Xh m c a ⟨l.val, h⟩) else 0) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  simp only [coefM, Matrix.of_apply, Equiv.symm_apply_apply, Fin.append_left, Fin.append_right]
  by_cases h : l.val < δ + 1
  · simp only [dif_pos h, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun (m : Fin kh) (a : Fin (δ + 1)) =>
      (t i a : ℂ) * Xh m c a ⟨l.val, h⟩ * ζ m), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  · simp only [dif_neg h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- The rows with both degrees `< Q1`, in the order (component, degree in `r`, degree in `z`). -/
def lowRows (nb : ℕ) (hre : Q1 ≤ re) (hze : Q1 ≤ ze) : Fin (nb * (Q1 * Q1)) → Fin (nb * (re * ze)) := fun x =>
  finProdFinEquiv ((finProdFinEquiv.symm x).1,
    finProdFinEquiv (Fin.castLE hre (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1,
      Fin.castLE hze (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2))

theorem lowRows_apply (hre : Q1 ≤ re) (hze : Q1 ≤ ze) (c : Fin nb) (i j : Fin Q1) :
    lowRows nb hre hze (finProdFinEquiv (c, finProdFinEquiv (i, j))) =
      finProdFinEquiv (c, finProdFinEquiv (Fin.castLE hre i, Fin.castLE hze j)) := by
  simp only [lowRows, Equiv.symm_apply_apply]

theorem lowRows_injective (nb : ℕ) (hre : Q1 ≤ re) (hze : Q1 ≤ ze) : Function.Injective (lowRows nb hre hze) := by
  intro a b h
  have h1 := Prod.mk.inj (finProdFinEquiv.injective h)
  have h2 := Prod.mk.inj (finProdFinEquiv.injective h1.2)
  apply finProdFinEquiv.symm.injective
  refine Prod.ext h1.1 (finProdFinEquiv.symm.injective (Prod.ext ?_ ?_))
  · exact Fin.castLE_injective _ h2.1
  · exact Fin.castLE_injective _ h2.2

variable {kh : ℕ} (P : Places n J) (j : Fin J) (hold : Fin (kh + kh) → Fin n)

/-- Lines 1093-1097: the loss, if there are rows of higher degree. -/
noncomputable def holdLossStep {kh : ℕ} (hold : Fin (kh + kh) → Fin n) (S : BallForm n J d) {a p : ℕ}
    (X : BallMat .complex a (kh + kh)) (lo : Fin p → Fin a) (γ : ℚ) : Prog (BallForm n J d × Bool) :=
  if (hiSet lo).card = 0 then pure (S, false) else do
    let G ← calls.hm (pick X (hiRows lo) id) (pick X (hiRows lo) id)
    let u ← calls.scale (-1 / γ) G.1
    let r ← intoStep S hold hold u
    pure (r.1, G.2 || r.2)

/-- Lines 1085-1097 for the own mode `j`: the pairing with the strain and, if there are rows of higher degree, the
loss `-1/γ`. -/
noncomputable def holdXStep (S : BallForm n J d) {a p : ℕ} (X : BallMat .complex a (kh + kh)) (lo : Fin p → Fin a)
    (gS : BallMat .complex p (d j + P.z j)) (γ : ℚ) : Prog (BallForm n J d × Bool) := do
  let B ← calls.hm (pick X lo id) gS
  let s1 ← symIntoStep S hold (P.x j) (pick B.1 id (Fin.natAdd (d j)))
  let s2 ← fyIntoStep s1.1 j hold (BallBackend.adjoint (pick B.1 id (Fin.castAdd (P.z j))))
  let s3 ← holdLossStep hold s2.1 X lo γ
  pure (s3.1, B.2 || s1.2 || s2.2 || s3.2)

/-- `X` has the columns of the holds, `Sj` is the strain table of the mode. -/
noncomputable def holdXTerm {a p : ℕ} (X : Matrix (Fin a) (Fin (kh + kh)) ℂ) (lo : Fin p → Fin a)
    (Sj : Matrix (Fin p) (Fin (d j + P.z j)) ℂ) (γ : ℚ) : Form n J d :=
  symTerm hold (P.x j) 1 (((X.submatrix lo id)ᴴ * Sj).submatrix id (Fin.natAdd (d j))) +
  fyTerm j hold 1 (((X.submatrix lo id)ᴴ * Sj).submatrix id (Fin.castAdd (P.z j)))ᴴ +
  gramTerm hold (1 / γ) (X.submatrix (hiRows lo) id)

theorem herm_holdXTerm {a p : ℕ} (X : Matrix (Fin a) (Fin (kh + kh)) ℂ) (lo : Fin p → Fin a)
    (Sj : Matrix (Fin p) (Fin (d j + P.z j)) ℂ) (γ : ℚ) : Herm (holdXTerm P j hold X lo Sj γ : Form n J d) :=
  ((herm_symTerm _ _ _ _).add (herm_fyTerm _ _ _ _)).add (herm_gramTerm _ _ _)

/-- `2 Re (X_low (κ, ζ))* (Sj T_j) - (1/γ) |X_high (κ, ζ)|²`. -/
theorem value_holdXTerm {a p : ℕ} (X : Matrix (Fin a) (Fin (kh + kh)) ℂ) (lo : Fin p → Fin a)
    (Sj : Matrix (Fin p) (Fin (d j + P.z j)) ℂ) (γ : ℚ) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (holdXTerm P j hold X lo Sj γ : Form n J d).value v y =
      2 * (star (X.submatrix lo id *ᵥ (v ∘ hold)) ⬝ᵥ (Sj *ᵥ modeVec P v y j)).re -
      (1 / (γ : ℝ)) * sq (X.submatrix (hiRows lo) id *ᵥ (v ∘ hold)) := by
  set B := (X.submatrix lo id)ᴴ * Sj with hB
  have pairing : (star (v ∘ hold) ⬝ᵥ (B *ᵥ modeVec P v y j)).re =
      (star (X.submatrix lo id *ᵥ (v ∘ hold)) ⬝ᵥ (Sj *ᵥ modeVec P v y j)).re := by rw [hB, dot_gram]
  have split : star (v ∘ hold) ⬝ᵥ (B *ᵥ modeVec P v y j) =
      star (v ∘ hold) ⬝ᵥ (B.submatrix id (Fin.castAdd (P.z j)) *ᵥ y j) +
      star (v ∘ hold) ⬝ᵥ (B.submatrix id (Fin.natAdd (d j)) *ᵥ (v ∘ P.x j)) := by
    simp only [modeVec, dotProduct, Matrix.mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Matrix.submatrix_apply, id, mul_add, Finset.sum_add_distrib]
  have adj : (star (y j) ⬝ᵥ ((B.submatrix id (Fin.castAdd (P.z j)))ᴴ *ᵥ (v ∘ hold))).re =
      (star (v ∘ hold) ⬝ᵥ (B.submatrix id (Fin.castAdd (P.z j)) *ᵥ y j)).re := by
    rw [dot_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [holdXTerm, ← hB, value_add, value_add, value_symTerm, value_fyTerm, value_gramTerm, adj, ← pairing, split,
    Complex.add_re]
  push_cast; ring

theorem holdXStep_spec {S : BallForm n J d} {a p : ℕ} {X : BallMat .complex a (kh + kh)} {lo : Fin p → Fin a}
    {gS : BallMat .complex p (d j + P.z j)} {γ : ℚ} (hj : Function.Injective (P.x j)) (hh : Function.Injective hold)
    {Xx : Matrix (Fin a) (Fin (kh + kh)) ℂ} (hX : EnclosesMat X Xx) {Sj : Matrix (Fin p) (Fin (d j + P.z j)) ℂ}
    (hS : EnclosesMat gS Sj) {out : BallForm n J d × Bool} (h : out ∈ holdXStep P j hold S X lo gS γ)
    (fault : out.2 = false) :
    Adds S out.1 (holdXTerm P j hold Xx lo Sj γ) ∧ out.1.H = S.H ∧ out.1.touched = S.touched ∧
      ∀ always, (∀ a, hold a ∈ always) → S.Clean always → out.1.Clean always := by
  simp only [holdXStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨B, hB, s1, h1, s2, h2, s3, h3, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨⟨f0, f1⟩, f2⟩, f3⟩ := fault
  have EB : EnclosesMat B.1 ((Xx.submatrix lo id)ᴴ * Sj) := hB f0 _ _ (pick_encloses hX lo id) hS
  obtain ⟨a1, y1, k1, t1⟩ := symIntoStep_spec hh hj h1 f1
  obtain ⟨a2, -, k2, t2, c2⟩ := fyIntoStep_spec hh h2 f2
  have three : Adds s2.1 s3.1 (gramTerm hold (1 / γ) (Xx.submatrix (hiRows lo) id)) ∧ s3.1.Fy = s2.1.Fy ∧
      s3.1.H = s2.1.H ∧ s3.1.touched = s2.1.touched := by
    unfold holdLossStep at h3
    split_ifs at h3 with empty
    · have e : s3 = (s2.1, false) := h3
      rw [e]
      have z : (gramTerm hold (1 / γ) (Xx.submatrix (hiRows lo) id) : Form n J d) = 0 := by
        have : (Xx.submatrix (hiRows lo) id)ᴴ * Xx.submatrix (hiRows lo) id = 0 := by
          ext r c
          have : IsEmpty (Fin (hiSet lo).card) := by rw [empty]; infer_instance
          simp [Matrix.mul_apply]
        have s0 : scatter hold hold (0 : Matrix (Fin (kh + kh)) (Fin (kh + kh)) ℂ) = 0 := by simp [scatter]
        rw [gramTerm, this, s0, smul_zero]; rfl
      rw [z]
      exact ⟨Adds.refl _, rfl, rfl, rfl⟩
    · simp only [Prog.mem_bind, Prog.mem_pure] at h3
      obtain ⟨G, hG, u, hu, r, hr, rfl⟩ := h3
      simp only [Bool.or_eq_false_iff] at f3
      have EG := hG f3.1 _ _ (pick_encloses hX (hiRows lo) id) (pick_encloses hX (hiRows lo) id)
      obtain ⟨a, y, k, t⟩ := intoStep_spec hh hh hr f3.2
      refine ⟨?_, y, k, t⟩
      have A := a _ (hu _ EG)
      have e : (-1 / γ : ℚ) = -(1 / γ) := by ring
      rw [fTerm_smul, one_mul, e] at A
      exact A
  obtain ⟨a3, y3, k3, t3⟩ := three
  refine ⟨?_, (k3.trans k2).trans k1, (t3.trans t2).trans t1, fun always cin hcl => ?_⟩
  · exact (((a1 _ (pick_encloses EB _ _)).trans
      (a2 _ ((BallBackend.adjoint.contract _).1 _ (pick_encloses EB _ _)))).trans a3)
  · refine clean_of hcl (fun l => ?_) (fun l c _ hc r => ?_)
    · change S.touched l ⊆ s3.1.touched l
      rw [t3, t2, t1]
    · change s3.1.Fy l r c = S.Fy l r c
      rw [y3, c2 l c ?_ r, y1]
      rintro - ⟨x, rfl⟩
      exact hc (cin x)

theorem holdXStep.exists_result [CellCalls.Total] (S : BallForm n J d) {a p : ℕ} (X : BallMat .complex a (kh + kh))
    (lo : Fin p → Fin a) (gS : BallMat .complex p (d j + P.z j)) (γ : ℚ) :
    ∃ out, out ∈ holdXStep P j hold S X lo gS γ ∧ out.2 = false := by
  obtain ⟨B, hB⟩ := calls.hm.exists_result (pick X lo id) gS
  obtain ⟨s1, h1⟩ := symIntoStep.exists_result S hold (P.x j) (pick B id (Fin.natAdd (d j)))
  obtain ⟨s2, h2⟩ := fyIntoStep.exists_result s1 j hold (BallBackend.adjoint (pick B id (Fin.castAdd (P.z j))))
  have h3 : ∃ s3, s3 ∈ holdLossStep hold s2 X lo γ ∧ s3.2 = false := by
    unfold holdLossStep
    split_ifs
    · exact ⟨(s2, false), rfl, rfl⟩
    · obtain ⟨G, hG⟩ := calls.hm.exists_result (pick X (hiRows lo) id) (pick X (hiRows lo) id)
      obtain ⟨u, hu⟩ := calls.scale.exists_result (-1 / γ) G
      obtain ⟨r, hr⟩ := intoStep.exists_result s2 hold hold u
      exact ⟨(r, false || false), Prog.mem_bind.2 ⟨(G, false), hG, Prog.mem_bind.2 ⟨u, hu,
        Prog.mem_bind.2 ⟨(r, false), hr, rfl⟩⟩⟩, rfl⟩
  obtain ⟨s3, h3, f3⟩ := h3
  exact ⟨_, ⟨_, hB, _, h1, _, h2, s3, h3, rfl⟩, by simp [f3]⟩

/-- Lines 1099-1103: `ψ* P_Q (r̂ b)` into the rows of mode `j` and the first `kh` hold columns, and its adjoint. -/
noncomputable def holdBStep (S : BallForm n J d) {a p : ℕ} (Y : BallMat .complex a kh) (lo : Fin p → Fin a)
    (phi : BallMat .complex p (P.r j)) : Prog (BallForm n J d × Bool) := do
  let B ← calls.hm phi (pick Y lo id)
  let r ← symIntoStep S (P.u j) (hold ∘ Fin.castAdd kh) B.1
  pure (r.1, B.2 || r.2)

noncomputable def holdBTerm {a p : ℕ} (Y : Matrix (Fin a) (Fin kh) ℂ) (lo : Fin p → Fin a)
    (Φ : Matrix (Fin p) (Fin (P.r j)) ℂ) : Form n J d :=
  symTerm (P.u j) (hold ∘ Fin.castAdd kh) 1 (Φᴴ * Y.submatrix lo id)

/-- `2 Re (ψ u_j)* (Y_low κ)`. -/
theorem value_holdBTerm {a p : ℕ} (Y : Matrix (Fin a) (Fin kh) ℂ) (lo : Fin p → Fin a)
    (Φ : Matrix (Fin p) (Fin (P.r j)) ℂ) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (holdBTerm P j hold Y lo Φ : Form n J d).value v y =
      2 * (star (Φ *ᵥ (v ∘ P.u j)) ⬝ᵥ (Y.submatrix lo id *ᵥ (v ∘ (hold ∘ Fin.castAdd kh)))).re := by
  rw [holdBTerm, value_symTerm, dot_gram]
  push_cast; ring

theorem holdBStep_spec {S : BallForm n J d} {a p : ℕ} {Y : BallMat .complex a kh} {lo : Fin p → Fin a}
    {phi : BallMat .complex p (P.r j)} (hu : Function.Injective (P.u j)) (hh : Function.Injective hold)
    {Yx : Matrix (Fin a) (Fin kh) ℂ} (hY : EnclosesMat Y Yx) {Φ : Matrix (Fin p) (Fin (P.r j)) ℂ}
    (hΦ : EnclosesMat phi Φ) {out : BallForm n J d × Bool} (h : out ∈ holdBStep P j hold S Y lo phi)
    (fault : out.2 = false) :
    Adds S out.1 (holdBTerm P j hold Yx lo Φ) ∧ out.1.H = S.H ∧ out.1.touched = S.touched ∧
      ∀ always, S.Clean always → out.1.Clean always := by
  simp only [holdBStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨B, hB, r, hr, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  have EB := hB fault.1 _ _ hΦ (pick_encloses hY lo id)
  obtain ⟨a1, y1, k1, t1⟩ := symIntoStep_spec hu (hh.comp (Fin.castAdd_injective kh kh)) hr fault.2
  refine ⟨a1 _ EB, k1, t1, fun always hc => clean_of hc (fun l => ?_) (fun l c _ _ x => ?_)⟩
  · change S.touched l ⊆ r.1.touched l
    rw [t1]
  · change r.1.Fy l x c = S.Fy l x c
    rw [y1]

theorem holdBStep.exists_result [CellCalls.Total] (S : BallForm n J d) {a p : ℕ} (Y : BallMat .complex a kh) (lo : Fin p → Fin a)
    (phi : BallMat .complex p (P.r j)) : ∃ out, out ∈ holdBStep P j hold S Y lo phi ∧ out.2 = false := by
  obtain ⟨B, hB⟩ := calls.hm.exists_result phi (pick Y lo id)
  obtain ⟨r, hr⟩ := symIntoStep.exists_result S (P.u j) (hold ∘ Fin.castAdd kh) B
  exact ⟨_, ⟨_, hB, _, hr, rfl⟩, rfl⟩

noncomputable def holdXOpt {kh re δ ze Q1 : ℕ} (P : Places n J) (j : Fin J) (hold : Fin (kh + kh) → Fin n)
    (S : BallForm n J d) (rhat : BallMat .real re (δ + 1)) (hre : Q1 ≤ re) (hze : Q1 ≤ ze)
    (Xvals : Option (Fin (kh + kh) → Fin 9 → Fin (δ + 1) → Fin (δ + 1) → ComplexF))
    (gS : BallMat .complex (9 * (Q1 * Q1)) (d j + P.z j)) (γ : ℚ) : Prog (BallForm n J d × Bool) :=
  match Xvals with
  | none => pure (S, false)
  | some vals => do
    let X ← _CellFormPart4._hold_columns.rhat_coefficients (ze := ze) rhat vals
    let r ← holdXStep P j hold S X.1 (lowRows 9 hre hze) gS γ
    pure (r.1, X.2 || r.2)

noncomputable def holdBOpt {kh re δ ze Q1 : ℕ} (P : Places n J) (j : Fin J) (hold : Fin (kh + kh) → Fin n)
    (S : BallForm n J d) (rhat : BallMat .real re (δ + 1)) (hre : Q1 ≤ re) (hze : Q1 ≤ ze)
    (bvals : Option (Fin kh → Fin 3 → Fin (δ + 1) → Fin (δ + 1) → ComplexF))
    (phi : BallMat .complex (3 * (Q1 * Q1)) (P.r j)) : Prog (BallForm n J d × Bool) :=
  match bvals with
  | none => pure (S, false)
  | some vals => do
    let Y ← _CellFormPart4._hold_columns.rhat_coefficients (ze := ze) rhat vals
    let r ← holdBStep P j hold S Y.1 (lowRows 3 hre hze) phi
    pure (r.1, Y.2 || r.2)

/-- The exact term. `t_ia` is the coefficient of `r̂ p_a` at `b_i`. -/
noncomputable def holdTerm (t : Fin re → Fin (δ + 1) → ℝ) (hre : Q1 ≤ re) (hze : Q1 ≤ ze)
    (Xvals : Option (Fin (kh + kh) → Fin 9 → Fin (δ + 1) → Fin (δ + 1) → ComplexF))
    (bvals : Option (Fin kh → Fin 3 → Fin (δ + 1) → Fin (δ + 1) → ComplexF))
    (Sj : Matrix (Fin (9 * (Q1 * Q1))) (Fin (d j + P.z j)) ℂ) (Φ : Matrix (Fin (3 * (Q1 * Q1))) (Fin (P.r j)) ℂ)
    (γ : ℚ) : Form n J d :=
  (Xvals.elim 0 fun vals => holdXTerm P j hold
    (coefM (ze := ze) t fun f c a l => NumOf.val (k := .complex) (vals f c a l)) (lowRows 9 hre hze) Sj γ) +
  (bvals.elim 0 fun vals => holdBTerm P j hold
    (coefM (ze := ze) t fun f c a l => NumOf.val (k := .complex) (vals f c a l)) (lowRows 3 hre hze) Φ)

end hold

/-! ### The coefficients as polynomials and integrals (geometry) -/

/-- If `r̂ p_a = Σ_i t_ia b_i`, then `r̂ Σ z_al p_a(r) c_l(z) = Σ_il (Σ_a t_ia z_al) b_i(r) c_l(z)`: nothing of
`r̂ Z` is cut off. `c` is the basis in `z` in which the data are written. -/
theorem rhat_expansion {re δ ze : ℕ} (hze : δ + 1 ≤ ze) (rhat : ℝ → ℝ) (leg : Fin (δ + 1) → ℝ → ℝ)
    (b c : ℕ → ℝ → ℝ) (t : Fin re → Fin (δ + 1) → ℝ) (expand : ∀ a r, rhat r * leg a r = ∑ i : Fin re, t i a * b i r)
    (z : Fin (δ + 1) → Fin (δ + 1) → ℂ) (r y : ℝ) :
    (rhat r : ℂ) * ∑ a : Fin (δ + 1), ∑ l : Fin (δ + 1), z a l * ((leg a r * c l y : ℝ) : ℂ) =
      ∑ i : Fin re, ∑ l : Fin ze, (∑ a, (t i a : ℂ) * (if h : l.val < δ + 1 then z a ⟨l.val, h⟩ else 0)) *
        ((b i r * c l y : ℝ) : ℂ) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hze
  have cut : ∀ i : Fin re, (∑ l : Fin (δ + 1 + x),
      (∑ a, (t i a : ℂ) * (if h : l.val < δ + 1 then z a ⟨l.val, h⟩ else 0)) * ((b i r * c l y : ℝ) : ℂ)) =
      ∑ l : Fin (δ + 1), (∑ a, (t i a : ℂ) * z a l) * ((b i r * c l y : ℝ) : ℂ) := by
    intro i
    rw [Fin.sum_univ_add]
    have zero : ∀ l : Fin x, ¬ (Fin.natAdd (δ + 1) l).val < δ + 1 := fun l => by
      simp only [Fin.val_natAdd]; omega
    simp only [dif_neg (zero _), mul_zero, Finset.sum_const_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    have low : (Fin.castAdd x l).val < δ + 1 := l.2
    simp only [dif_pos low]
    rfl
  have left : ∀ a l, (rhat r : ℂ) * (z a l * ((leg a r * c l y : ℝ) : ℂ)) =
      ∑ i : Fin re, (t i a : ℂ) * z a l * ((b i r * c l y : ℝ) : ℂ) := by
    intro a l
    have e : ((rhat r : ℂ)) * ((leg a r : ℝ) : ℂ) = ∑ i : Fin re, (t i a : ℂ) * ((b i r : ℝ) : ℂ) := by
      exact_mod_cast expand a r
    push_cast
    calc (rhat r : ℂ) * (z a l * ((leg a r : ℂ) * (c l y : ℂ)))
        = ((rhat r : ℂ) * (leg a r : ℂ)) * (z a l * (c l y : ℂ)) := by ring
      _ = _ := by
        rw [e, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => cut i]
  simp only [Finset.mul_sum, left, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The polynomial with the coefficients `α` in the basis `b_i(r) c_l(z)`. -/
noncomputable def poly2 {nr nz : ℕ} (b c : ℕ → ℝ → ℝ) (α : Fin nr → Fin nz → ℂ) (r z : ℝ) : ℂ :=
  ∑ i : Fin nr, ∑ l : Fin nz, α i l * ((b i r * c l z : ℝ) : ℂ)

/-- The polynomial of the coefficients `coefM t V η`, component `h`, is `r̂ Z_h`, `Z_h = Σ_f η_f g_f`, where
`g_f = Σ_al V_f,h,a,l p_a(r) c_l(z)` are the data. -/
theorem _CellFormPart4._hold_columns.is_rhat_Z {re δ ze nb nf : ℕ} (hze : δ + 1 ≤ ze) (rhat : ℝ → ℝ)
    (leg : Fin (δ + 1) → ℝ → ℝ) (b c : ℕ → ℝ → ℝ) (t : Fin re → Fin (δ + 1) → ℝ)
    (expand : ∀ a r, rhat r * leg a r = ∑ i : Fin re, t i a * b i r)
    (V : Fin nf → Fin nb → Fin (δ + 1) → Fin (δ + 1) → ℂ) (η : Fin nf → ℂ) (h : Fin nb) (r y : ℝ) :
    poly2 b c (fun (i : Fin re) (l : Fin ze) => ((coefM t V : Matrix (Fin (nb * (re * ze))) _ ℂ) *ᵥ η)
        (finProdFinEquiv (h, finProdFinEquiv (i, l)))) r y =
      (rhat r : ℂ) * ∑ a : Fin (δ + 1), ∑ l : Fin (δ + 1), (∑ f, η f * V f h a l) * ((leg a r * c l y : ℝ) : ℂ) := by
  rw [rhat_expansion hze rhat leg b c t expand]
  unfold poly2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp only [Matrix.mulVec, dotProduct, coefM, Matrix.of_apply, Equiv.symm_apply_apply]
  by_cases hl : l.val < δ + 1
  · simp only [dif_pos hl, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => by ring
  · simp only [dif_neg hl, mul_zero, zero_mul, Finset.sum_const_zero]

/-- Parseval on the cell: `b` orthonormal for the weight `L`, `c` for the weight 1. -/
theorem parseval2 {nr nz : ℕ} (b c : ℕ → ℝ → ℝ) (L : ℝ → ℝ) (r1 r2 z1 z2 : ℝ) (cb : ∀ i, Continuous (b i))
    (cc : ∀ l, Continuous (c l)) (cL : Continuous L)
    (orth_r : ∀ i j : Fin nr, ∫ r in r1..r2, L r * b i r * b j r = if i = j then 1 else 0)
    (orth_z : ∀ l m : Fin nz, ∫ z in z1..z2, c l z * c m z = if l = m then 1 else 0)
    (α β : Fin nr → Fin nz → ℂ) :
    ∫ r in r1..r2, ∫ z in z1..z2, (L r : ℂ) * (star (poly2 b c α r z) * poly2 b c β r z) =
      ∑ i, ∑ l, star (α i l) * β i l := by
  have flat : ∀ (γ : Fin nr → Fin nz → ℂ) r z, poly2 b c γ r z =
      ∑ p : Fin nr × Fin nz, γ p.1 p.2 * ((b p.1 r : ℂ) * (c p.2 z : ℂ)) := by
    intro γ r z
    rw [Fintype.sum_prod_type, poly2]
    push_cast; rfl
  have square : ∀ r z, (L r : ℂ) * (star (poly2 b c α r z) * poly2 b c β r z) =
      ∑ p : Fin nr × Fin nz, ∑ q : Fin nr × Fin nz, (star (α p.1 p.2) * β q.1 q.2 *
        ((L r * b p.1 r * b q.1 r : ℝ) : ℂ)) * ((c p.2 z * c q.2 z : ℝ) : ℂ) := by
    intro r z
    rw [flat, flat, star_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have inner : ∀ r, ∫ z in z1..z2, (L r : ℂ) * (star (poly2 b c α r z) * poly2 b c β r z) =
      ∑ p : Fin nr × Fin nz, ∑ q : Fin nr × Fin nz, (star (α p.1 p.2) * β q.1 q.2 *
        ((L r * b p.1 r * b q.1 r : ℝ) : ℂ)) * (if p.2 = q.2 then 1 else 0) := by
    intro r
    simp_rw [square]
    have int : ∀ (K : ℂ) (l m : Fin nz), IntervalIntegrable (fun z => K * ((c l z * c m z : ℝ) : ℂ))
        MeasureTheory.volume z1 z2 := fun K l m => by
      have := cc l
      have := cc m
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum fun p _ => ?_]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [intervalIntegral.integral_finsetSum fun q _ => int _ _ _]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, orth_z]
      split_ifs <;> simp
    · have := IntervalIntegrable.sum Finset.univ fun q (_ : q ∈ (Finset.univ : Finset (Fin nr × Fin nz))) =>
        int (star (α p.1 p.2) * β q.1 q.2 * ((L r * b p.1 r * b q.1 r : ℝ) : ℂ)) p.2 q.2
      simpa only [Finset.sum_fn] using this
  have int_r : ∀ (K e : ℂ) (i j : Fin nr), IntervalIntegrable
      (fun r => (K * ((L r * b i r * b j r : ℝ) : ℂ)) * e) MeasureTheory.volume r1 r2 := fun K e i j => by
    have := cb i
    have := cb j
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have pair : ∀ p q : Fin nr × Fin nz,
      (∫ r in r1..r2, (star (α p.1 p.2) * β q.1 q.2 * ((L r * b p.1 r * b q.1 r : ℝ) : ℂ)) *
        (if p.2 = q.2 then 1 else 0)) = if p = q then star (α p.1 p.2) * β p.1 p.2 else 0 := by
    intro p q
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, orth_r]
    rcases eq_or_ne p q with rfl | h
    · simp
    · rw [if_neg h]
      rcases eq_or_ne p.1 q.1 with h1 | h1
      · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
  simp_rw [inner]
  rw [intervalIntegral.integral_finsetSum fun p _ => ?_]
  · rw [← Fintype.sum_prod_type' fun i l => star (α i l) * β i l]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_finsetSum fun q _ => int_r _ _ _ _,
      Finset.sum_congr rfl fun q _ => pair p q]
    simp
  · have := IntervalIntegrable.sum Finset.univ fun q (_ : q ∈ (Finset.univ : Finset (Fin nr × Fin nz))) =>
      int_r (star (α p.1 p.2) * β q.1 q.2) (if p.2 = q.2 then 1 else 0) p.1 q.1
    simpa only [Finset.sum_fn] using this

/-- **The pairing and the loss of `_hold_columns` as integrals** over the cell. `α c` are the coefficients of the
component `c` of `r̂ Z`, `β c` those of the strain `S_j T_j` (degrees `< Q1`). With `L = r / r̂` the first is
`∫ r ⟨Z, s⟩`, and the second is `‖r̂ Z‖² - ‖P_Q r̂ Z‖²`, the square of the part beyond. -/
theorem _CellFormPart4._hold_columns.as_integrals {re ze Q1 nb c : ℕ} (hre : Q1 ≤ re) (hze : Q1 ≤ ze)
    (b cz : ℕ → ℝ → ℝ) (L : ℝ → ℝ) (r1 r2 z1 z2 : ℝ) (cb : ∀ i, Continuous (b i)) (cc : ∀ l, Continuous (cz l))
    (cL : Continuous L)
    (orth_r : ∀ i j : ℕ, i < re → j < re → ∫ r in r1..r2, L r * b i r * b j r = if i = j then 1 else 0)
    (orth_z : ∀ l m : ℕ, l < ze → m < ze → ∫ z in z1..z2, cz l z * cz m z = if l = m then 1 else 0)
    (X : Matrix (Fin (nb * (re * ze))) (Fin c) ℂ) (η : Fin c → ℂ) (s : Fin (nb * (Q1 * Q1)) → ℂ) :
    let α : Fin nb → Fin re → Fin ze → ℂ := fun h i l => (X *ᵥ η) (finProdFinEquiv (h, finProdFinEquiv (i, l)))
    let β : Fin nb → Fin Q1 → Fin Q1 → ℂ := fun h i l => s (finProdFinEquiv (h, finProdFinEquiv (i, l)))
    let αlow : Fin nb → Fin Q1 → Fin Q1 → ℂ := fun h i l => α h (Fin.castLE hre i) (Fin.castLE hze l)
    star (X.submatrix (lowRows nb hre hze) id *ᵥ η) ⬝ᵥ s =
      ∑ h, ∫ r in r1..r2, ∫ z in z1..z2, (L r : ℂ) * (star (poly2 b cz (α h) r z) * poly2 b cz (β h) r z) ∧
    ((sq (X.submatrix (hiRows (lowRows nb hre hze)) id *ᵥ η) : ℝ) : ℂ) =
      ∑ h, ((∫ r in r1..r2, ∫ z in z1..z2, (L r : ℂ) * (star (poly2 b cz (α h) r z) * poly2 b cz (α h) r z)) -
        ∫ r in r1..r2, ∫ z in z1..z2, (L r : ℂ) * (star (poly2 b cz (αlow h) r z) * poly2 b cz (αlow h) r z)) := by
  intro α β αlow
  have or : ∀ {a : ℕ}, a ≤ re → ∀ i j : Fin a, ∫ r in r1..r2, L r * b i r * b j r = if i = j then 1 else 0 := by
    intro a ha i j
    rw [orth_r _ _ (lt_of_lt_of_le i.2 ha) (lt_of_lt_of_le j.2 ha)]
    simp only [Fin.val_inj]
  have oz : ∀ {a : ℕ}, a ≤ ze → ∀ i j : Fin a, ∫ z in z1..z2, cz i z * cz j z = if i = j then 1 else 0 := by
    intro a ha i j
    rw [orth_z _ _ (lt_of_lt_of_le i.2 ha) (lt_of_lt_of_le j.2 ha)]
    simp only [Fin.val_inj]
  have three : ∀ {a a' : ℕ} (f : Fin (nb * (a * a')) → ℂ),
      ∑ x, f x = ∑ h : Fin nb, ∑ i : Fin a, ∑ l : Fin a', f (finProdFinEquiv (h, finProdFinEquiv (i, l))) := by
    intro a a' f
    rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Equiv.sum_comp finProdFinEquiv fun y => f (finProdFinEquiv (h, y)), Fintype.sum_prod_type]
  have low : ∀ h i l, (X.submatrix (lowRows nb hre hze) id *ᵥ η) (finProdFinEquiv (h, finProdFinEquiv (i, l))) =
      αlow h i l := by
    intro h i l
    change (X *ᵥ η) (lowRows nb hre hze (finProdFinEquiv (h, finProdFinEquiv (i, l)))) = _
    rw [lowRows_apply]
  refine ⟨?_, ?_⟩
  · have ext0 : ∀ h, ∫ r in r1..r2, ∫ z in z1..z2,
        (L r : ℂ) * (star (poly2 b cz (αlow h) r z) * poly2 b cz (β h) r z) =
        ∫ r in r1..r2, ∫ z in z1..z2, (L r : ℂ) * (star (poly2 b cz (α h) r z) * poly2 b cz (β h) r z) := by
      intro h
      obtain ⟨x, ex⟩ := Nat.exists_eq_add_of_le hre
      obtain ⟨w, ew⟩ := Nat.exists_eq_add_of_le hze
      subst ex ew
      set βe : Fin (Q1 + x) → Fin (Q1 + w) → ℂ := fun i l =>
        Fin.addCases (motive := fun _ => ℂ) (fun i' => Fin.addCases (motive := fun _ => ℂ) (fun l' => β h i' l')
          (fun _ => 0) l) (fun _ => 0) i with hβ
      have same : ∀ r z, poly2 b cz βe r z = poly2 b cz (β h) r z := by
        intro r z
        simp only [poly2, hβ, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, zero_mul,
          Finset.sum_const_zero, add_zero]
        rfl
      have e1 : (∫ r in r1..r2, ∫ z in z1..z2,
            (L r : ℂ) * (star (poly2 b cz (α h) r z) * poly2 b cz (β h) r z)) =
          ∫ r in r1..r2, ∫ z in z1..z2, (L r : ℂ) * (star (poly2 b cz (α h) r z) * poly2 b cz βe r z) := by
        simp only [same]
      rw [e1, parseval2 b cz L r1 r2 z1 z2 cb cc cL (or (Nat.le_add_right _ _)) (oz (Nat.le_add_right _ _))
          (αlow h) (β h),
        parseval2 b cz L r1 r2 z1 z2 cb cc cL (or le_rfl) (oz le_rfl) (α h) βe]
      simp only [hβ, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero,
        add_zero]
      rfl
    simp_rw [← ext0]
    rw [dotProduct, three]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [parseval2 b cz L r1 r2 z1 z2 cb cc cL (or hre) (oz hze)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [Pi.star_apply, low]
  · have all := sq_split (lowRows nb hre hze) (lowRows_injective nb hre hze) (X *ᵥ η)
    have hi : X.submatrix (hiRows (lowRows nb hre hze)) id *ᵥ η = (X *ᵥ η) ∘ hiRows (lowRows nb hre hze) := rfl
    have lo : X.submatrix (lowRows nb hre hze) id *ᵥ η = (X *ᵥ η) ∘ lowRows nb hre hze := rfl
    have e : sq (X.submatrix (hiRows (lowRows nb hre hze)) id *ᵥ η) =
        sq (X *ᵥ η) - sq (X.submatrix (lowRows nb hre hze) id *ᵥ η) := by rw [hi, lo, all]; ring
    have norm : ∀ {a : ℕ} (z : Fin a → ℂ), ((sq z : ℝ) : ℂ) = ∑ x, star (z x) * z x := by
      intro a z
      unfold sq
      push_cast
      exact Finset.sum_congr rfl fun x _ => by rw [Complex.normSq_eq_conj_mul_self]; rfl
    rw [e, Complex.ofReal_sub, norm, norm, three, three, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun h _ => by
        rw [parseval2 b cz L r1 r2 z1 z2 cb cc cL (or le_rfl) (oz le_rfl)]
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [parseval2 b cz L r1 r2 z1 z2 cb cc cL (or hre) (oz hze)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [low]

/-- **The pairing and the loss in the formula of the page**, with the factor 1/2 of line 1078 and the weight `r`
(added by the second reader, read since by a further one). `Hl` are the doubles after the halving: each has half the value of
the entry of `Xl` (32-bit data, so the halving is exact; page). `(κ, ζ) = v[hold]`, `κ` first.
`Z_h = Σ_m (1/2 κ_m Xl_m + ζ_m Xh_m)` and `s_h` is the strain `S_j T_j`, component `h`. The first term is
`2 Re ∫ r <Z, s>`. The second is `(1/γ) (|r̂ Z|² - |P_Q r̂ Z|²)` in the weight `L = r / r̂`. -/
theorem _CellFormPart4._hold_columns.value_as_integrals {re δ ze Q1 kh : ℕ} (P : Places n J) (j : Fin J)
    (hold : Fin (kh + kh) → Fin n) (hre : Q1 ≤ re) (hze : Q1 ≤ ze) (hδ : δ + 1 ≤ ze) (rhat L : ℝ → ℝ)
    (leg : Fin (δ + 1) → ℝ → ℝ) (b cz : ℕ → ℝ → ℝ) (r1 r2 z1 z2 : ℝ) (cb : ∀ i, Continuous (b i))
    (cc : ∀ l, Continuous (cz l)) (cL : Continuous L)
    (orth_r : ∀ i k : ℕ, i < re → k < re → ∫ r in r1..r2, L r * b i r * b k r = if i = k then 1 else 0)
    (orth_z : ∀ l m : ℕ, l < ze → m < ze → ∫ z in z1..z2, cz l z * cz m z = if l = m then 1 else 0)
    (weight : ∀ r, L r * rhat r = r) (t : Fin re → Fin (δ + 1) → ℝ)
    (expand : ∀ a r, rhat r * leg a r = ∑ i : Fin re, t i a * b i r)
    (Xl Xh Hl : Fin kh → Fin 9 → Fin (δ + 1) → Fin (δ + 1) → ComplexF)
    (half : ∀ m h a l, NumOf.val (k := .complex) (Hl m h a l) = (1 / 2 : ℂ) * NumOf.val (k := .complex) (Xl m h a l))
    (Sj : Matrix (Fin (9 * (Q1 * Q1))) (Fin (d j + P.z j)) ℂ) (γ : ℚ) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    let X := coefM (ze := ze) t fun f c a l => NumOf.val (k := .complex) (Fin.append Hl Xh f c a l)
    let Z : Fin 9 → ℝ → ℝ → ℂ := fun h r z => ∑ a : Fin (δ + 1), ∑ l : Fin (δ + 1),
      (∑ m : Fin kh, ((1 / 2 : ℂ) * v (hold (Fin.castAdd kh m)) * NumOf.val (k := .complex) (Xl m h a l) +
        v (hold (Fin.natAdd kh m)) * NumOf.val (k := .complex) (Xh m h a l))) * ((leg a r * cz l z : ℝ) : ℂ)
    let s : Fin 9 → ℝ → ℝ → ℂ := fun h => poly2 b cz fun (i l : Fin Q1) =>
      (Sj *ᵥ modeVec P v y j) (finProdFinEquiv (h, finProdFinEquiv (i, l)))
    let low : Fin 9 → ℝ → ℝ → ℂ := fun h => poly2 b cz fun (i l : Fin Q1) =>
      (X *ᵥ (v ∘ hold)) (finProdFinEquiv (h, finProdFinEquiv (Fin.castLE hre i, Fin.castLE hze l)))
    (holdXTerm P j hold X (lowRows 9 hre hze) Sj γ : Form n J d).value v y =
      2 * (∑ h, ∫ r in r1..r2, ∫ z in z1..z2, (r : ℂ) * (star (Z h r z) * s h r z)).re -
      (1 / (γ : ℝ)) * (∑ h, ((∫ r in r1..r2, ∫ z in z1..z2,
          (L r : ℂ) * (star ((rhat r : ℂ) * Z h r z) * ((rhat r : ℂ) * Z h r z))) -
        ∫ r in r1..r2, ∫ z in z1..z2, (L r : ℂ) * (star (low h r z) * low h r z))).re := by
  intro X Z s low
  have A := _CellFormPart4._hold_columns.as_integrals (nb := 9) hre hze b cz L r1 r2 z1 z2 cb cc cL orth_r orth_z
    X (v ∘ hold) (Sj *ᵥ modeVec P v y j)
  dsimp only at A
  obtain ⟨A1, A2⟩ := A
  have isZ : ∀ h r z, poly2 b cz (fun (i : Fin re) (l : Fin ze) =>
      (X *ᵥ (v ∘ hold)) (finProdFinEquiv (h, finProdFinEquiv (i, l)))) r z = (rhat r : ℂ) * Z h r z := by
    intro h r z
    have e := _CellFormPart4._hold_columns.is_rhat_Z (ze := ze) hδ rhat leg b cz t expand
      (fun f c a l => NumOf.val (k := .complex) (Fin.append Hl Xh f c a l)) (v ∘ hold) h r z
    refine e.trans (congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_))
    congr 1
    rw [Fin.sum_univ_add, Finset.sum_add_distrib]
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply, half]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  have pairing : ∀ h, (∫ r in r1..r2, ∫ z in z1..z2, (L r : ℂ) * (star (poly2 b cz (fun (i : Fin re) (l : Fin ze) =>
        (X *ᵥ (v ∘ hold)) (finProdFinEquiv (h, finProdFinEquiv (i, l)))) r z) * s h r z)) =
      ∫ r in r1..r2, ∫ z in z1..z2, (r : ℂ) * (star (Z h r z) * s h r z) := by
    intro h
    refine intervalIntegral.integral_congr fun r _ => intervalIntegral.integral_congr fun z _ => ?_
    have w : (L r : ℂ) * (rhat r : ℂ) = (r : ℂ) := by exact_mod_cast weight r
    simp only [isZ, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← w]; ring
  have loss := congrArg Complex.re A2
  rw [Complex.ofReal_re] at loss
  simp only [isZ] at loss
  rw [value_holdXTerm, A1, loss]
  congr 2
  exact congrArg Complex.re (Finset.sum_congr rfl fun h _ => pairing h)

/-- The hypotheses of `.value_as_integrals` can hold together, with functions that are not 0: the axis (`r̂ = 1`,
`L = r`) on `[0, 1] x [0, 1]`, one degree, `b = leg = √2`, `c = 1`, `t = 1`, data 0. -/
example : ∃ (rhat L : ℝ → ℝ) (leg : Fin (0 + 1) → ℝ → ℝ) (b cz : ℕ → ℝ → ℝ) (t : Fin 1 → Fin (0 + 1) → ℝ)
    (X H : ComplexF),
    (∀ i, Continuous (b i)) ∧ (∀ l, Continuous (cz l)) ∧ Continuous L ∧
    (∀ i k : ℕ, i < 1 → k < 1 → ∫ r in (0:ℝ)..1, L r * b i r * b k r = if i = k then 1 else 0) ∧
    (∀ l m : ℕ, l < 1 → m < 1 → ∫ z in (0:ℝ)..1, cz l z * cz m z = if l = m then 1 else 0) ∧
    (∀ r, L r * rhat r = r) ∧ (∀ a r, rhat r * leg a r = ∑ i : Fin 1, t i a * b i r) ∧
    NumOf.val (k := .complex) H = (1 / 2 : ℂ) * NumOf.val (k := .complex) X := by
  have z : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := by
    simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val, Complex.ext_iff]
  refine ⟨fun _ => 1, fun r => r, fun _ _ => Real.sqrt 2, fun _ _ => Real.sqrt 2, fun _ _ => 1, fun _ _ => 1,
    (float64Zero, float64Zero), (float64Zero, float64Zero), fun _ => continuous_const, fun _ => continuous_const,
    continuous_id, fun i k hi hk => ?_, fun l m hl hm => ?_, fun r => mul_one r, fun a r => by simp,
    by rw [z, mul_zero]⟩
  · obtain rfl : i = 0 := by omega
    obtain rfl : k = 0 := by omega
    have e : ∀ r : ℝ, r * Real.sqrt 2 * Real.sqrt 2 = 2 * r := fun r => by
      rw [mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring
    have h : ∫ r in (0:ℝ)..1, 2 * r = 1 := by
      rw [intervalIntegral.integral_const_mul 2 fun r : ℝ => r, integral_id]; norm_num
    simpa only [e, if_pos] using h
  · obtain rfl : l = 0 := by omega
    obtain rfl : m = 0 := by omega
    simp

/-! ## `_CellFormPart4.tail_terms` (lines 1000-1035) -/

/-! ### The call `need` for the pairs `(i, s)` of the seers (line 1012) -/

/-- The exact matrix of `row_W` of one pair, from the exact `W_rows` and test functions (`need.contract`). -/
def needW {nj q1 Q1 nt : ℕ} (hq : q1 ≤ Q1) (Wx : Matrix (Fin (2 * (3 * nj))) (Fin (q1 * q1)) ℂ)
    (Φ : Fin 3 → Matrix (Fin (Q1 * Q1)) (Fin nt) ℂ) : Matrix (Fin (3 * nj)) (Fin nt) ℂ :=
  rowsCrossMat (halfBlock Wx 0) fun c => (Φ c).submatrix (lowQ hq) id

/-- The exact matrix of `row_O` of one pair: the vector product has the other sign. -/
def needO {nj q1 Q1 nt : ℕ} (hq : q1 ≤ Q1) (Wx : Matrix (Fin (2 * (3 * nj))) (Fin (q1 * q1)) ℂ)
    (Φ : Fin 3 → Matrix (Fin (Q1 * Q1)) (Fin nt) ℂ) : Matrix (Fin (3 * nj)) (Fin nt) ℂ :=
  -rowsCrossMat (halfBlock Wx 1) fun c => (Φ c).submatrix (lowQ hq) id

section tail

variable (P : Places n J)

/-- The own mode `s`, if it is one: `j`, the balls of `[Om_s; V_s]` (`OmV`), and the matrix of `tail_rows` out of the
store, if it is there. -/
structure TailTarget (P : Places n J) (d : Fin J → ℕ) (rO rV w : ℕ) where
  j : Fin J
  OmV : BallMat .complex (rO + rV) (d j + P.z j)
  stored : Option (BallMat .complex w (d j + P.z j))

variable {m R rO rV : ℕ}

/-- The matrix of `tail_rows`: out of the store, or `[row_W; row_O]_low* [Om_s; V_s]`. -/
noncomputable def tailBStep {w q : ℕ} (stored : Option (BallMat .complex w q))
    (A : BallMat .complex (rO + rV) w) (B : BallMat .complex (rO + rV) q) : Prog (BallMat .complex w q × Bool) :=
  match stored with
  | some C => pure (C, false)
  | none => calls.hm A B

/-- Lines 1018-1028: the low degrees, if `s` is own: one `add_row_pair` for each seer. -/
noncomputable def tailLowStep (S : BallForm n J d) (seers : Fin m → Fin J) (loO : Fin rO → Fin R)
    (loV : Fin rV → Fin R) (rowW rowO : ∀ a, BallMat .complex R (P.r (seers a)))
    (target : Option (TailTarget P d rO rV (∑ a, P.r (seers a)))) : Prog (BallForm n J d × Bool) :=
  match target with
  | none => pure (S, false)
  | some T => do
    let B ← tailBStep T.stored (vcat (pick (hcatAll rowW) loO id) (pick (hcatAll rowO) loV id)) T.OmV
    loopM (fun U a => addRowStep P U (seers a) T.j (pick B.1 (fun x => finSigmaFinEquiv ⟨a, x⟩) id))
      (List.finRange m) (S, B.2)

/-- `R_is = (P_Q W_is)* Om_s + (P_(Q-1) O_is)* V_s`. -/
noncomputable def rowR {i j : Fin J} (loO : Fin rO → Fin R) (loV : Fin rV → Fin R)
    (W O : Matrix (Fin R) (Fin (P.r i)) ℂ) (Om : Matrix (Fin rO) (Fin (d j + P.z j)) ℂ)
    (V : Matrix (Fin rV) (Fin (d j + P.z j)) ℂ) : Matrix (Fin (P.r i)) (Fin (d j + P.z j)) ℂ :=
  (W.submatrix loO id)ᴴ * Om + (O.submatrix loV id)ᴴ * V

/-- The two squares of high degree, in `F`. -/
noncomputable def tailLoss (seers : Fin m → Fin J) (loO : Fin rO → Fin R) (loV : Fin rV → Fin R)
    (W O : ∀ a, Matrix (Fin R) (Fin (P.r (seers a))) ℂ) (lamS lamV share : ℚ) : Form n J d :=
  gramTerm (joined fun a => P.u (seers a)) (2 / (lamS * share)) ((hcatAllM W).submatrix (hiRows loO) id) +
  gramTerm (joined fun a => P.u (seers a)) (1 / (lamV * share)) ((hcatAllM O).submatrix (hiRows loV) id)

theorem hcatAllM_mulVec {a : ℕ} {g : Fin m → ℕ} (A : ∀ k, Matrix (Fin a) (Fin (g k)) ℂ) (w : ∀ k, Fin (g k) → Fin n)
    (v : Fin n → ℂ) : hcatAllM A *ᵥ (v ∘ joined w) = ∑ k, A k *ᵥ (v ∘ w k) := by
  funext r
  rw [Finset.sum_apply]
  exact sum_joined (fun k b => A k r b * v (w k b))

theorem value_tailLoss (seers : Fin m → Fin J) (loO : Fin rO → Fin R) (loV : Fin rV → Fin R)
    (W O : ∀ a, Matrix (Fin R) (Fin (P.r (seers a))) ℂ) (lamS lamV share : ℚ) (v : Fin n → ℂ)
    (y : ∀ j, Fin (d j) → ℂ) : (tailLoss P seers loO loV W O lamS lamV share : Form n J d).value v y =
      -(2 / ((lamS : ℝ) * share)) * sq (∑ a, (W a).submatrix (hiRows loO) id *ᵥ (v ∘ P.u (seers a))) -
      (1 / ((lamV : ℝ) * share)) * sq (∑ a, (O a).submatrix (hiRows loV) id *ᵥ (v ∘ P.u (seers a))) := by
  have e : ∀ {p : ℕ} (lo : Fin p → Fin R) (A : ∀ a, Matrix (Fin R) (Fin (P.r (seers a))) ℂ),
      (hcatAllM A).submatrix (hiRows lo) id *ᵥ (v ∘ joined fun a => P.u (seers a)) =
        ∑ a, (A a).submatrix (hiRows lo) id *ᵥ (v ∘ P.u (seers a)) := by
    intro p lo A
    have h : (hcatAllM A).submatrix (hiRows lo) id = hcatAllM fun a => (A a).submatrix (hiRows lo) id := rfl
    rw [h, hcatAllM_mulVec]
  rw [tailLoss, value_add, value_gramTerm, value_gramTerm, e, e]
  push_cast; ring

/-- The exact term of the function: the low degrees against `[Om_s; V_s]` if `s` is own, and the two losses. -/
noncomputable def tailTerm (seers : Fin m → Fin J) (loO : Fin rO → Fin R) (loV : Fin rV → Fin R)
    (W O : ∀ a, Matrix (Fin R) (Fin (P.r (seers a))) ℂ)
    (target : Option (TailTarget P d rO rV (∑ a, P.r (seers a))))
    (Om : ∀ j, Matrix (Fin rO) (Fin (d j + P.z j)) ℂ) (V : ∀ j, Matrix (Fin rV) (Fin (d j + P.z j)) ℂ)
    (lamS lamV share : ℚ) : Form n J d :=
  (target.elim 0 fun T => ∑ a, rowPairTerm P (seers a) T.j (rowR P loO loV (W a) (O a) (Om T.j) (V T.j))) +
  tailLoss P seers loO loV W O lamS lamV share

/-- The exact matrix of `tail_rows`: the rows `R_is` of the seers one above the other. -/
noncomputable def tailB (seers : Fin m → Fin J) (loO : Fin rO → Fin R) (loV : Fin rV → Fin R)
    (W O : ∀ a, Matrix (Fin R) (Fin (P.r (seers a))) ℂ) {j : Fin J} (Om : Matrix (Fin rO) (Fin (d j + P.z j)) ℂ)
    (V : Matrix (Fin rV) (Fin (d j + P.z j)) ℂ) : Matrix (Fin (∑ a, P.r (seers a))) (Fin (d j + P.z j)) ℂ :=
  vcatAllM fun a => rowR P loO loV (W a) (O a) Om V

/-- The `tail_rows` product of the program is that matrix. -/
theorem tailB_eq (seers : Fin m → Fin J) (loO : Fin rO → Fin R) (loV : Fin rV → Fin R)
    (W O : ∀ a, Matrix (Fin R) (Fin (P.r (seers a))) ℂ) {j : Fin J} (Om : Matrix (Fin rO) (Fin (d j + P.z j)) ℂ)
    (V : Matrix (Fin rV) (Fin (d j + P.z j)) ℂ) :
    (vcatM ((hcatAllM W).submatrix loO id) ((hcatAllM O).submatrix loV id))ᴴ * vcatM Om V =
      tailB P seers loO loV W O Om V := by
  ext x c
  obtain ⟨⟨a, b⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  have right : tailB P seers loO loV W O Om V (finSigmaFinEquiv ⟨a, b⟩) c =
      rowR P loO loV (W a) (O a) Om V b c := by
    change joined (fun k r => rowR P loO loV (W k) (O k) Om V r c) (finSigmaFinEquiv ⟨a, b⟩) = _
    rw [joined_apply]
  rw [right]
  have entry : ∀ (A : ∀ k, Matrix (Fin R) (Fin (P.r (seers k))) ℂ) (r : Fin R),
      hcatAllM A r (finSigmaFinEquiv ⟨a, b⟩) = A a r b := by
    intro A r
    change joined (fun k c => A k r c) (finSigmaFinEquiv ⟨a, b⟩) = _
    rw [joined_apply]
  simp only [rowR, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, vcatM_castAdd, vcatM_natAdd,
    Fin.sum_univ_add, Matrix.submatrix_apply, id, entry]

/-- `0 ≤ |h|²/c + 2 Re h* a + c |a|²` for `c > 0`. -/
theorem young {p : ℕ} (c : ℝ) (hc : 0 < c) (h a : Fin p → ℂ) :
    0 ≤ sq h / c + 2 * (star h ⬝ᵥ a).re + c * sq a := by
  have nonneg : 0 ≤ sq (h + (c : ℂ) • a) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have s : sq ((c : ℂ) • a) = c ^ 2 * sq a := by
    unfold sq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]; ring
  rw [sq_add, s, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at nonneg
  have key : sq h / c + 2 * (star h ⬝ᵥ a).re + c * sq a =
      (sq h + c ^ 2 * sq a + 2 * (c * (star h ⬝ᵥ a).re)) / c := by
    field_simp
    ring
  rw [key]
  exact div_nonneg nonneg hc.le

/-- **The tail inequality.** For `λ_s, λ_v, α > 0` the two losses are at most what they stand for: with any vectors
`a`, `b` in the rows of high degree (the parts of `ω_s`, `v_s` there),
`Δ ≤ Σ 2 Re u* R T + 2 Re (W_high u)* a + 2 Re (O_high u)* b + (λ_s α / 2) |a|² + λ_v α |b|²`.
The first three terms are the pairing of the rows with `ω_s` and `v_s` in all degrees. -/
theorem _CellFormPart4.tail_terms.tail_inequality (seers : Fin m → Fin J) (loO : Fin rO → Fin R)
    (loV : Fin rV → Fin R) (W O : ∀ a, Matrix (Fin R) (Fin (P.r (seers a))) ℂ) (lamS lamV share : ℚ)
    (hS : 0 < lamS) (hV : 0 < lamV) (hα : 0 < share) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ)
    (a : Fin (hiSet loO).card → ℂ) (b : Fin (hiSet loV).card → ℂ) :
    (tailLoss P seers loO loV W O lamS lamV share : Form n J d).value v y ≤
      2 * (star (∑ s, (W s).submatrix (hiRows loO) id *ᵥ (v ∘ P.u (seers s))) ⬝ᵥ a).re +
      2 * (star (∑ s, (O s).submatrix (hiRows loV) id *ᵥ (v ∘ P.u (seers s))) ⬝ᵥ b).re +
      ((lamS : ℝ) * share / 2) * sq a + ((lamV : ℝ) * share) * sq b := by
  have hS' : (0 : ℝ) < lamS := by exact_mod_cast hS
  have hV' : (0 : ℝ) < lamV := by exact_mod_cast hV
  have hα' : (0 : ℝ) < share := by exact_mod_cast hα
  rw [value_tailLoss]
  set h := ∑ s, (W s).submatrix (hiRows loO) id *ᵥ (v ∘ P.u (seers s))
  set g := ∑ s, (O s).submatrix (hiRows loV) id *ᵥ (v ∘ P.u (seers s))
  have one := young ((lamS : ℝ) * share / 2) (by positivity) h a
  have two := young ((lamV : ℝ) * share) (by positivity) g b
  have e : sq h / ((lamS : ℝ) * share / 2) = 2 / ((lamS : ℝ) * share) * sq h := by field_simp
  have f : sq g / ((lamV : ℝ) * share) = 1 / ((lamV : ℝ) * share) * sq g := by ring
  rw [e] at one
  rw [f] at two
  linarith

end tail

end cells.cell_form
