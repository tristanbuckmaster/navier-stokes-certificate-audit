import Audit.cells.elimination
import Audit.Common.BallExpr
import Audit.Common.MatrixCallsBatch
import Audit.arith.front

/-!
# The calls of `cells/elimination.py`, `FrequencyForm`, lines 452-552

Models of the formulas that `evaluate` computes, of `row_norms`, of `to_integers` with `quantise` and of
`add_to_diagonal`, each with what `blocks` and `block` use of it. `short_product_batch` is in
`Common/MatrixCallsBatch.lean`.

A formula is a tree of `BallExpr`, in the order of the source; `a - b` is `a + (-b)` (`Ball.__sub__`). The kernel that
`arith/balls.py` generates may write the two operands of a sum or product in the other order (line 562), so the last
bits of a result can differ from those of the model. The theorems rest on `BallExpr.eval_encloses`, which holds for
every order.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls arith.kernels.residue_product arith.residue_product
open scoped Matrix

namespace cells.elimination.FrequencyForm.calls

/-! ### `Denotes`, operation by operation -/

section

variable {ι : Type} {k₁ k₂ k : Kind} {a : BallExpr ι k₁} {b : BallExpr ι k₂} {e : BallExpr ι k} {X Y : ι → ℂ}

private lemma d_leaf {l : BallArr k ι} (h : ∀ i, (l i).Encloses (X i)) : (BallExpr.leaf l).Denotes X := h

private lemma d_add (ha : a.Denotes X) (hb : b.Denotes Y) : (BallExpr.add a b).Denotes fun i => X i + Y i :=
  ⟨X, Y, ha, hb, fun _ => rfl⟩

private lemma d_mul (ha : a.Denotes X) (hb : b.Denotes Y) : (BallExpr.mul a b).Denotes fun i => X i * Y i :=
  ⟨X, Y, ha, hb, fun _ => rfl⟩

private lemma d_neg (h : e.Denotes X) : (BallExpr.neg e).Denotes fun i => -X i := ⟨X, h, fun _ => rfl⟩

/-- A value of the formula `e` is enclosed by its ball. -/
private lemma value (M : ArithModel) (proper : e.Proper) (h : e.Denotes X) (p : ι) {z : ℂ} (eq : X p = z) :
    (e.eval M false p).Encloses z := eq ▸ BallExpr.eval_encloses M false e proper h p

end

local macro "proper" : term => `(by repeat' (first | trivial | constructor))

/-! ### The formulas -/

/-- `r r C2 - D0 - r (Cu + CuH)` for one member, line 508. -/
noncomputable def evaluate_D (M : ArithModel) {nu : ℕ} (o : RealBall) (C2 D0 Cu CuH : BallMat .complex nu nu) :
    Prog (BallMat .complex nu nu) :=
  let r : BallExpr (Fin nu × Fin nu) .real := .leaf (k := .real) fun _ => o
  let e : BallExpr (Fin nu × Fin nu) .complex :=
    .add (.add (.mul (.mul r r) (.leaf (k := .complex) fun p => C2 p.1 p.2))
      (.neg (.leaf (k := .complex) fun p => D0 p.1 p.2)))
      (.neg (.mul r (.add (.leaf (k := .complex) fun p => Cu p.1 p.2) (.leaf (k := .complex) fun p => CuH p.1 p.2))))
  pure fun i j => e.eval M false (i, j)

theorem evaluate_D.contract (M : ArithModel) {nu : ℕ} {o : RealBall} {C2 D0 Cu CuH D : BallMat .complex nu nu}
    (h : D ∈ evaluate_D M o C2 D0 Cu CuH) (w : ℂ) (X2 X0 Xu Xh : Matrix (Fin nu) (Fin nu) ℂ)
    (ho : BallOf.Encloses (k := .real) o w) (h2 : EnclosesMat (k := .complex) C2 X2)
    (h0 : EnclosesMat (k := .complex) D0 X0) (hu : EnclosesMat (k := .complex) Cu Xu)
    (hh : EnclosesMat (k := .complex) CuH Xh) : EnclosesMat (k := .complex) D (w ^ 2 • X2 - X0 - w • (Xu + Xh)) := by
  unfold evaluate_D at h
  rw [Prog.mem_pure] at h
  subst h
  intro i j
  refine value M proper (d_add (d_add (d_mul (d_mul (d_leaf fun _ => ho) (d_leaf fun _ => ho))
      (d_leaf fun p => h2 p.1 p.2)) (d_neg (d_leaf fun p => h0 p.1 p.2)))
    (d_neg (d_mul (d_leaf fun _ => ho) (d_add (d_leaf fun p => hu p.1 p.2) (d_leaf fun p => hh p.1 p.2))))) (i, j) ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- `U + r Cx` for one member, line 510. -/
noncomputable def evaluate_Bu (M : ArithModel) {nu n : ℕ} (o : RealBall) (U Cx : BallMat .complex nu n) :
    Prog (BallMat .complex nu n) :=
  let e : BallExpr (Fin nu × Fin n) .complex :=
    .add (.leaf (k := .complex) fun p => U p.1 p.2)
      (.mul (.leaf (k := .real) fun _ => o) (.leaf (k := .complex) fun p => Cx p.1 p.2))
  pure fun i j => e.eval M false (i, j)

theorem evaluate_Bu.contract (M : ArithModel) {nu n : ℕ} {o : RealBall} {U Cx B : BallMat .complex nu n}
    (h : B ∈ evaluate_Bu M o U Cx) (w : ℂ) (XU XC : Matrix (Fin nu) (Fin n) ℂ)
    (ho : BallOf.Encloses (k := .real) o w) (hU : EnclosesMat (k := .complex) U XU)
    (hC : EnclosesMat (k := .complex) Cx XC) : EnclosesMat (k := .complex) B (XU + w • XC) := by
  unfold evaluate_Bu at h
  rw [Prog.mem_pure] at h
  subst h
  intro i j
  refine value M proper (d_add (d_leaf fun p => hU p.1 p.2) (d_mul (d_leaf fun _ => ho) (d_leaf fun p => hC p.1 p.2)))
    (i, j) ?_
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]

/-- `Bx + Z - col(eps) Z`, line 519. -/
noncomputable def evaluate_S_first (M : ArithModel) {n : ℕ} (A Z : BallMat .complex n n) (eps : RealBall) :
    Prog (BallMat .complex n n) :=
  let z : BallExpr (Fin n × Fin n) .complex := .leaf (k := .complex) fun p => Z p.1 p.2
  let e : BallExpr (Fin n × Fin n) .complex :=
    .add (.add (.leaf (k := .complex) fun p => A p.1 p.2) z) (.neg (.mul (.leaf (k := .real) fun _ => eps) z))
  pure fun i j => e.eval M false (i, j)

theorem evaluate_S_first.contract (M : ArithModel) {n : ℕ} {A Z S : BallMat .complex n n} {eps : RealBall}
    (h : S ∈ evaluate_S_first M A Z eps) (c : ℂ) (XA XZ : Matrix (Fin n) (Fin n) ℂ)
    (he : BallOf.Encloses (k := .real) eps c) (hA : EnclosesMat (k := .complex) A XA)
    (hZ : EnclosesMat (k := .complex) Z XZ) : EnclosesMat (k := .complex) S (XA + XZ - c • XZ) := by
  unfold evaluate_S_first at h
  rw [Prog.mem_pure] at h
  subst h
  intro i j
  refine value M proper (d_add (d_add (d_leaf fun p => hA p.1 p.2) (d_leaf fun p => hZ p.1 p.2))
    (d_neg (d_mul (d_leaf fun _ => he) (d_leaf fun p => hZ p.1 p.2)))) (i, j) ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- `S - Z - col(2 eps) Z`, line 526. -/
noncomputable def evaluate_S_second (M : ArithModel) {n : ℕ} (A Z : BallMat .complex n n) (eps : RealBall) :
    Prog (BallMat .complex n n) :=
  let z : BallExpr (Fin n × Fin n) .complex := .leaf (k := .complex) fun p => Z p.1 p.2
  let e : BallExpr (Fin n × Fin n) .complex :=
    .add (.add (.leaf (k := .complex) fun p => A p.1 p.2) (.neg z))
      (.neg (.mul (.leaf (k := .real) fun _ => eps) z))
  pure fun i j => e.eval M false (i, j)

theorem evaluate_S_second.contract (M : ArithModel) {n : ℕ} {A Z S : BallMat .complex n n} {eps : RealBall}
    (h : S ∈ evaluate_S_second M A Z eps) (c : ℂ) (XA XZ : Matrix (Fin n) (Fin n) ℂ)
    (he : BallOf.Encloses (k := .real) eps c) (hA : EnclosesMat (k := .complex) A XA)
    (hZ : EnclosesMat (k := .complex) Z XZ) : EnclosesMat (k := .complex) S (XA - XZ - c • XZ) := by
  unfold evaluate_S_second at h
  rw [Prog.mem_pure] at h
  subst h
  intro i j
  refine value M proper (d_add (d_add (d_leaf fun p => hA p.1 p.2) (d_neg (d_leaf fun p => hZ p.1 p.2)))
    (d_neg (d_mul (d_leaf fun _ => he) (d_leaf fun p => hZ p.1 p.2)))) (i, j) ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `(r r C2 - D0 - r Cu - CuH c) wl[:, None] wl[None, :]`, line 452, with `r = o[:, None]` and `c = o[None, :]`. The
weights are exact. -/
noncomputable def evaluate_WDW (M : ArithModel) {nu : ℕ} (o : Fin nu → RealBall) (w : Fin nu → Float64Val)
    (D0 Cu CuH C2 : BallMat .complex nu nu) : Prog (BallMat .complex nu nu) :=
  let r : BallExpr (Fin nu × Fin nu) .real := .leaf (k := .real) fun p => o p.1
  let c : BallExpr (Fin nu × Fin nu) .real := .leaf (k := .real) fun p => o p.2
  let e : BallExpr (Fin nu × Fin nu) .complex :=
    .mul (.mul
      (.add (.add (.add (.mul (.mul r r) (.leaf (k := .complex) fun p => C2 p.1 p.2))
        (.neg (.leaf (k := .complex) fun p => D0 p.1 p.2)))
        (.neg (.mul r (.leaf (k := .complex) fun p => Cu p.1 p.2))))
        (.neg (.mul (.leaf (k := .complex) fun p => CuH p.1 p.2) c)))
      (.leaf (k := .real) fun p => BallOf.point (k := .real) (w p.1)))
      (.leaf (k := .real) fun p => BallOf.point (k := .real) (w p.2))
  pure fun i j => e.eval M false (i, j)

theorem evaluate_WDW.contract (M : ArithModel) {nu : ℕ} {o : Fin nu → RealBall} {w : Fin nu → Float64Val}
    {D0 Cu CuH C2 D : BallMat .complex nu nu} (h : D ∈ evaluate_WDW M o w D0 Cu CuH C2) (s : Fin nu → ℂ)
    (X0 Xu Xh X2 : Matrix (Fin nu) (Fin nu) ℂ)
    (ho : ∀ i, BallOf.Encloses (k := .real) (o i) (s i)) (h0 : EnclosesMat (k := .complex) D0 X0)
    (hu : EnclosesMat (k := .complex) Cu Xu) (hh : EnclosesMat (k := .complex) CuH Xh)
    (h2 : EnclosesMat (k := .complex) C2 X2) : EnclosesMat (k := .complex) D (Matrix.of fun i j =>
      (s i * s i * X2 i j - X0 i j - s i * Xu i j - Xh i j * s j) * ((w i).val : ℂ) * ((w j).val : ℂ)) := by
  unfold evaluate_WDW at h
  rw [Prog.mem_pure] at h
  subst h
  have pt : ∀ i, BallOf.Encloses (k := .real) (BallOf.point (k := .real) (w i)) ((w i).val : ℂ) :=
    fun i => BallOf.point_encloses (k := .real) (w i)
  intro i j
  refine value M proper (d_mul (d_mul (d_add (d_add (d_add
      (d_mul (d_mul (d_leaf fun p => ho p.1) (d_leaf fun p => ho p.1)) (d_leaf fun p => h2 p.1 p.2))
      (d_neg (d_leaf fun p => h0 p.1 p.2)))
      (d_neg (d_mul (d_leaf fun p => ho p.1) (d_leaf fun p => hu p.1 p.2))))
      (d_neg (d_mul (d_leaf fun p => hh p.1 p.2) (d_leaf fun p => ho p.2))))
    (d_leaf fun p => pt p.1)) (d_leaf fun p => pt p.2)) (i, j) ?_
  simp only [Matrix.of_apply]
  ring

/-- `(Ut + Cxt c) wl[None, :] t` with the exact number `t`, line 478. -/
noncomputable def evaluate_Bt (M : ArithModel) {n nu : ℕ} (o : Fin nu → RealBall) (w : Fin nu → Float64Val) (t : ℚ)
    (Ut Cxt : BallMat .complex n nu) : Prog (BallMat .complex n nu) := do
  let tb ← arith.balls.rational_to_ball M t
  let e : BallExpr (Fin n × Fin nu) .complex :=
    .mul (.mul (.add (.leaf (k := .complex) fun p => Ut p.1 p.2)
      (.mul (.leaf (k := .complex) fun p => Cxt p.1 p.2) (.leaf (k := .real) fun p => o p.2)))
      (.leaf (k := .real) fun p => BallOf.point (k := .real) (w p.2))) (.leaf (k := .real) fun _ => tb)
  pure fun i j => e.eval M false (i, j)

theorem evaluate_Bt.contract (M : ArithModel) {n nu : ℕ} {o : Fin nu → RealBall} {w : Fin nu → Float64Val} {t : ℚ}
    {Ut Cxt B : BallMat .complex n nu} (h : B ∈ evaluate_Bt M o w t Ut Cxt) (s : Fin nu → ℂ)
    (XU XC : Matrix (Fin n) (Fin nu) ℂ)
    (ho : ∀ j, BallOf.Encloses (k := .real) (o j) (s j)) (hU : EnclosesMat (k := .complex) Ut XU)
    (hC : EnclosesMat (k := .complex) Cxt XC) : EnclosesMat (k := .complex) B (Matrix.of fun a j =>
      (XU a j + XC a j * s j) * ((w j).val : ℂ) * ((t : ℝ) : ℂ)) := by
  unfold evaluate_Bt at h
  obtain ⟨tb, htb, h⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_pure] at h
  subst h
  have et : BallOf.Encloses (k := .real) tb ((t : ℝ) : ℂ) :=
    ⟨by simpa using (arith.balls.rational_to_ball.contract M t htb).2.2.2.2.2.2.1, by simp⟩
  have pt : ∀ i, BallOf.Encloses (k := .real) (BallOf.point (k := .real) (w i)) ((w i).val : ℂ) :=
    fun i => BallOf.point_encloses (k := .real) (w i)
  intro a j
  refine value M proper (d_mul (d_mul (d_add (d_leaf fun p => hU p.1 p.2)
      (d_mul (d_leaf fun p => hC p.1 p.2) (d_leaf fun p => ho p.2))) (d_leaf fun p => pt p.2))
    (d_leaf fun _ => et)) (a, j) ?_
  simp only [Matrix.of_apply]

end cells.elimination.FrequencyForm.calls

#print axioms cells.elimination.FrequencyForm.calls.evaluate_WDW.contract
#print axioms cells.elimination.FrequencyForm.calls.evaluate_Bt.contract
