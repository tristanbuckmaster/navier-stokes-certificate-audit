import Audit.cells.CellGeometryThetaStatement

/-!
# `CellGeometry._construct_theta`: the contract from its parts

Page: `cell_geometry.md`, lines 204-268. Proved here: the enclosures (conclusion 2), conclusion 4
(`ThetaIdentities`), and that
`CellGeometry._construct_theta.Contract` follows from `ThetaAlgebra`, `ThetaFree`
and `ThetaAnalysis`. These three are hypotheses here.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open MeasureTheory
open scoped Matrix

noncomputable section
namespace cells.cell_geometry

/-- **Conclusion 2**: a run without a report encloses the exact matrices. For all tables `d`. -/
theorem CellGeometry._construct_theta.arithmetic (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {Q : ℕ} (d : ThetaData Q) (q xq : ℕ)
    (axis : Bool) (k : ℤ) {out : ThetaOut Q q (Theta.wd Q q xq axis k)}
    (returned : out ∈ CellGeometry._construct_theta M ar dispatch smw d q xq axis k) (no_report : out.fault = false) :
    (∀ a b, EnclosesMat (out.strain a b) (thetaS d q xq axis k a b)) ∧
    (∀ a, EnclosesMat (out.vel a) (thetaV d q xq axis k a)) ∧
    (∀ a, EnclosesMat (out.omega a) (thetaOm d q xq axis k a)) ∧
    (∀ f a b, EnclosesMat (out.face_strain f a b) (thetaFS d q xq axis k f a b)) ∧
    (∀ f, EnclosesMat (out.pres_cols f) (thetaP Q q xq axis k f)) ∧
    EnclosesMat out.S (stackM fun ab : Fin (3 * 3) =>
      thetaS d q xq axis k (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2) ∧
    EnclosesMat out.V (stackM (thetaV d q xq axis k)) ∧ EnclosesMat out.Omega (stackM (thetaOm d q xq axis k)) := by
  unfold CellGeometry._construct_theta at returned
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at returned
  obtain ⟨v, hv, s, hs, fs, hfs, pr, hpr, rfl⟩ := returned
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, Bool.not_eq_true] at no_report
  obtain ⟨⟨⟨nv, ns⟩, nf⟩, np⟩ := no_report
  have eV : ∀ a, EnclosesMat (v a).1 (thetaV d q xq axis k a) := fun a =>
    MExp.run_encloses M ar fits dispatch smw _ _ (hv a) (nv a)
  have eS : ∀ a b, EnclosesMat (s a b).1 (thetaS d q xq axis k a b) := fun a b =>
    MExp.run_encloses M ar fits dispatch smw _ _ (hs a b) (ns a b)
  have eF : ∀ f a b, EnclosesMat (fs f a b).1 (thetaFS d q xq axis k f a b) := fun f a b =>
    MExp.run_encloses M ar fits dispatch smw _ _ (hfs f a b) (nf f a b)
  have eP : ∀ f, EnclosesMat (pr f).1 (thetaP Q q xq axis k f) := fun f =>
    MExp.run_encloses M ar fits dispatch smw _ _ (hpr f) (np f)
  have eO : ∀ c, EnclosesMat (curl_of M (fun a b => (s a b).1) c) (thetaOm d q xq axis k c) := fun c i j =>
    ballSub_encloses M (eS _ _ i j) (eS _ _ i j)
  exact ⟨eS, eV, eO, eF, eP, stack_encloses fun _ => eS _ _, stack_encloses eV, stack_encloses eO⟩

section Trace

variable {w m : ℕ} {e0 e1 e2 : MExp w m}

private lemma tr0 (h : e0 = .sub (.neg e1) e2) : e0.exact + e1.exact + e2.exact = 0 := by
  rw [h]
  change -e1.exact - e2.exact + e1.exact + e2.exact = 0
  abel

private lemma tr1 (h : e1 = .sub (.neg e0) e2) : e0.exact + e1.exact + e2.exact = 0 := by
  rw [h]
  change e0.exact + (-e0.exact - e2.exact) + e2.exact = 0
  abel

private lemma tr2 (h : e2 = .sub (.neg e0) e1) : e0.exact + e1.exact + e2.exact = 0 := by
  rw [h]
  change e0.exact + e1.exact + (-e0.exact - e1.exact) = 0
  abel

private lemma exact_zero : (MExp.zero m : MExp w m).exact = 0 := by
  ext r c
  simp [MExp.exact, MExp.zero, selE]

end Trace

/-- **Conclusion 4.** -/
theorem thetaIdentities : ThetaIdentities := by
  intro Q q xq axis k d
  have sideR : ∀ i : Fin 2, (Theta.sideR' d q xq axis k i 0 0).exact + (Theta.sideR' d q xq axis k i 1 1).exact +
      (Theta.sideR' d q xq axis k i 2 2).exact = 0 := by
    intro i
    unfold Theta.sideR'
    split_ifs
    · simp only [exact_zero, add_zero]
    · exact tr0 rfl
  have sideZ : ∀ j : Fin 2, (Theta.sideZ' d q xq axis k j 0 0).exact + (Theta.sideZ' d q xq axis k j 1 1).exact +
      (Theta.sideZ' d q xq axis k j 2 2).exact = 0 := fun j => tr2 rfl
  refine ⟨?_, fun hk => ?_, fun f => ?_, fun ha a b => ?_⟩
  · unfold thetaS Theta.fields
    split_ifs
    · exact tr2 rfl
    · exact tr1 rfl
  · unfold thetaS Theta.fields
    rw [if_pos hk]
    exact exact_zero
  · fin_cases f
    · exact sideR 0
    · exact sideR 1
    · exact sideZ 0
    · exact sideZ 1
  · change (Theta.sideR' d q xq axis k 0 a b).exact = 0
    unfold Theta.sideR'
    rw [if_pos ⟨ha, rfl⟩]
    exact exact_zero

/-- `N_k` and the curl may be exchanged, since `J_ROT` is antisymmetric. -/
lemma Nvfun_curl (k : ℤ) (F : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (a : Fin 3) (p : ℝ × ℝ) :
    Nvfun k Jrot (curlF F) a p = Nfun k Jrot F (a + 2) (a + 1) p - Nfun k Jrot F (a + 1) (a + 2) p := by
  fin_cases a <;> simp [Nvfun, Nfun, curlF, Jrot, Fin.sum_univ_three] <;> ring

lemma ModeFields.finite_omega {r1 r2 z1 z2 : ℝ} {k : ℤ} {U : Fin 3 → ℝ × ℝ → ℂ}
    {s sr sz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ} (h : ModeFields r1 r2 z1 z2 k U s sr sz) (a : Fin 3) :
    MemLp (fun p => Nvfun k Jrot (curlF s) a p / ((Real.sqrt p.1 : ℝ) : ℂ)) 2 (mu2 r1 r2 z1 z2) := by
  have e : (fun p : ℝ × ℝ => Nvfun k Jrot (curlF s) a p / ((Real.sqrt p.1 : ℝ) : ℂ)) =
      (fun p => Nfun k Jrot s (a + 2) (a + 1) p / ((Real.sqrt p.1 : ℝ) : ℂ)) -
        fun p => Nfun k Jrot s (a + 1) (a + 2) p / ((Real.sqrt p.1 : ℝ) : ℂ) := by
    funext p
    rw [Pi.sub_apply, Nvfun_curl, sub_div]
  rw [e]
  exact (h.finite _ _).sub (h.finite _ _)

lemma coefM_sub {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {f g : ℝ × ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (j l : ℕ) : coefM B (fun p => f p - g p) j l = coefM B f j l - coefM B g j l := by
  unfold coefM
  have cg : Continuous fun p => (-1 : ℂ) * g p := continuous_const.mul hg
  have h := mom_add (r1 := r1) (r2 := r2) (z1 := z1) (z2 := z2) (lw axis * B.b j) (B.c l)
    (f := f) (g := fun p => (-1 : ℂ) * g p) hf cg
  rw [mom_const_mul] at h
  have e : (fun p => f p - g p) = fun p => f p + (-1 : ℂ) * g p := by
    funext p
    ring
  rw [e, h]
  ring

/-- **The contract from its parts.** -/
theorem CellGeometry._construct_theta.contract_of (algebra : ThetaAlgebra) (free : ThetaFree)
    (analysis : ThetaAnalysis) :
    CellGeometry._construct_theta.Contract := by
  intro M ar fits dispatch smw r1 r2 z1 z2 axis B same Q q xq k sz hk d V S Om FS P
  obtain ⟨good, rel⟩ := analysis r1 r2 z1 z2 axis B same Q q k sz hk
  refine ⟨good, fun out returned no => CellGeometry._construct_theta.arithmetic M ar fits dispatch smw d q xq axis k
    returned no, fun U s sr szz pr ψ hm hψ x hx => ?_⟩
  obtain ⟨yxi, fr⟩ := free Q q xq axis k (modeNumbers B U s pr ψ) x
  have hx' : xPart (Q := Q) (xq := xq) (Fin.append yxi x) = x := by
    funext i
    exact Fin.append_right yxi x i
  obtain ⟨sides, interior⟩ := algebra Q q xq axis k sz hk d good _ (rel U s sr szz pr ψ hm hψ) (Fin.append yxi x)
    (by rw [hx']; exact hx)
  have tv := interior fr
  refine ⟨yxi, ?_⟩
  intro w
  have coef : ∀ a b, S a b *ᵥ w = coefV B (s a b) (Q + 1) := fun a b => by
    funext r
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective r
    rw [coefV_apply]
    exact tv.strain a b j l
  refine ⟨fr, ⟨hm.grad, hm.finite, hm.finite_omega, coef, fun h a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_,
    fun a => ?_⟩, fun a => ?_, fun h => ?_, ?_, ?_, ?_⟩
  · funext l
    exact sides.sideR 0 (fun h' => by rw [h] at h'; cases h') a b l
  · funext l
    exact sides.sideR 1 (fun _ => rfl) a b l
  · funext l
    exact sides.sideZ 0 a b l
  · funext l
    exact sides.sideZ 1 a b l
  · change (S (a + 2) (a + 1) - S (a + 1) (a + 2)) *ᵥ w = _
    rw [Matrix.sub_mulVec, coef, coef]
    funext r
    exact (coefM_sub B (hm.grad _ _).cf (hm.grad _ _).cf _ _).symm
  · funext r
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective r
    rw [coefV_apply]
    exact tv.vel a j l
  · funext l
    exact sides.pres 0 (fun h' => by rw [h] at h'; cases h') l
  · funext l
    exact sides.pres 1 (fun _ => by decide) l
  · funext l
    exact sides.pres 2 (fun _ => by decide) l
  · funext l
    exact sides.pres 3 (fun _ => by decide) l

end cells.cell_geometry
end

#print axioms cells.cell_geometry.CellGeometry._construct_theta.arithmetic
#print axioms cells.cell_geometry.thetaIdentities
#print axioms cells.cell_geometry.CellGeometry._construct_theta.contract_of
