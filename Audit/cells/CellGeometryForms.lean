import Audit.cells.CellGeometryBessel
import Audit.cells.CellGeometryFormsScalar

/-!
# `CellGeometry._energies`: model, the three conclusions, contract

Page: `cell_geometry.md`, lines 648-691. The theorem is `CellGeometry._energies.contract`; it composes
`_scalar_forms` with `_energies` as the program does (:653).

The page's assumption "the contract of `_construct_theta`" enters as `Mode` (conclusions 3 and 5 of that function:
the exact matrices give the coefficients and the side moments of the fields of a mode). `_construct_theta` itself is
NOT proved.

The same restriction as for `_scalar_forms`: the fields `s` have continuous first derivatives.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker
noncomputable section
namespace cells.cell_geometry

/-! ### Fields of a mode -/

lemma mom_const_mul {r1 r2 z1 z2 : ℝ} (P Q : ℝ[X]) (c : ℂ) (f : ℝ × ℝ → ℂ) :
    mom r1 r2 z1 z2 P Q (fun p => c * f p) = c * mom r1 r2 z1 z2 P Q f := by
  unfold mom
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

lemma mom_add {r1 r2 z1 z2 : ℝ} (P Q : ℝ[X]) {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    mom r1 r2 z1 z2 P Q (fun p => f p + g p) = mom r1 r2 z1 z2 P Q f + mom r1 r2 z1 z2 P Q g := by
  unfold mom
  rw [← integral_add (mom_int P Q (memLp_rect hf)) (mom_int P Q (memLp_rect hg))]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

lemma mom_finsum {r1 r2 z1 z2 : ℝ} (P Q : ℝ[X]) {f : Fin 3 → ℝ × ℝ → ℂ} (hf : ∀ i, Continuous (f i)) :
    mom r1 r2 z1 z2 P Q (fun p => ∑ i, f i p) = ∑ i, mom r1 r2 z1 z2 P Q (f i) := by
  unfold mom
  rw [← integral_finsetSum _ fun i _ => mom_int P Q (memLp_rect (hf i))]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [Finset.mul_sum])

/-- `N_k s` of the fields, component `(a, b)`. -/
noncomputable def Nfun (k : ℤ) (J : Fin 3 → Fin 3 → ℤ) (F : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (a b : Fin 3) :
    ℝ × ℝ → ℂ :=
  fun p => ik k * F a b p + (∑ c, (J a c : ℂ) * F c b p) + ∑ c, (J b c : ℂ) * F a c p

noncomputable def Nvfun (k : ℤ) (J : Fin 3 → Fin 3 → ℤ) (Fo : Fin 3 → ℝ × ℝ → ℂ) (a : Fin 3) : ℝ × ℝ → ℂ :=
  fun p => ik k * Fo a p + ∑ c, (J a c : ℂ) * Fo c p

/-- The curl of the fields `s`. -/
def curlF (F : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (a : Fin 3) : ℝ × ℝ → ℂ :=
  fun p => F (a + 2) (a + 1) p - F (a + 1) (a + 2) p

lemma coefM_Nfun {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (k : ℤ) (J : Fin 3 → Fin 3 → ℤ)
    {F : Fin 3 → Fin 3 → ℝ × ℝ → ℂ} (cF : ∀ a b, Continuous (F a b)) (a b : Fin 3) (j l : ℕ) :
    coefM B (Nfun k J F a b) j l = ik k * coefM B (F a b) j l +
      (∑ c, (J a c : ℂ) * coefM B (F c b) j l) + ∑ c, (J b c : ℂ) * coefM B (F a c) j l := by
  unfold coefM Nfun
  have c0 : Continuous fun p => ik k * F a b p := continuous_const.mul (cF a b)
  have c1 : ∀ c, Continuous fun p => (J a c : ℂ) * F c b p := fun c => continuous_const.mul (cF c b)
  have c2 : ∀ c, Continuous fun p => (J b c : ℂ) * F a c p := fun c => continuous_const.mul (cF a c)
  have s1 : Continuous fun p => ∑ c, (J a c : ℂ) * F c b p := continuous_finsetSum _ fun c _ => c1 c
  have s2 : Continuous fun p => ∑ c, (J b c : ℂ) * F a c p := continuous_finsetSum _ fun c _ => c2 c
  have c01 : Continuous fun p => ik k * F a b p + ∑ c, (J a c : ℂ) * F c b p := c0.add s1
  rw [mom_add _ _ c01 s2, mom_add _ _ c0 s1, mom_const_mul, mom_finsum _ _ c1, mom_finsum _ _ c2]
  simp only [mom_const_mul]

lemma coefM_Nvfun {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (k : ℤ) (J : Fin 3 → Fin 3 → ℤ)
    {Fo : Fin 3 → ℝ × ℝ → ℂ} (cF : ∀ a, Continuous (Fo a)) (a : Fin 3) (j l : ℕ) :
    coefM B (Nvfun k J Fo a) j l = ik k * coefM B (Fo a) j l + ∑ c, (J a c : ℂ) * coefM B (Fo c) j l := by
  unfold coefM Nvfun
  have c0 : Continuous fun p => ik k * Fo a p := continuous_const.mul (cF a)
  have c1 : ∀ c, Continuous fun p => (J a c : ℂ) * Fo c p := fun c => continuous_const.mul (cF c)
  have s1 : Continuous fun p => ∑ c, (J a c : ℂ) * Fo c p := continuous_finsetSum _ fun c _ => c1 c
  rw [mom_add _ _ c0 s1, mom_const_mul, mom_finsum _ _ c1]
  simp only [mom_const_mul]

lemma C1Field.sub {f fr fz g gr gz : ℝ × ℝ → ℂ} (h : C1Field f fr fz) (h' : C1Field g gr gz) :
    C1Field (fun p => f p - g p) (fun p => fr p - gr p) (fun p => fz p - gz p) :=
  ⟨h.cf.sub h'.cf, h.cr.sub h'.cr, h.cz.sub h'.cz, fun x y => (h.dr x y).sub (h'.dr x y),
    fun x y => (h.dz x y).sub (h'.dz x y)⟩

/-- **What `_construct_theta`, conclusions 3 and 5, says of one mode** with the numbers `v`: the fields `s_ab`
(continuous first derivatives, `∫∫ |N_k s|^2 / r` finite) and the exact matrices `S`, `FS`, `Om` that give their
coefficients, their side moments (on an axis cell nothing is asked of the side `r = 0`) and the coefficients of the
curl. -/
structure Mode {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (Q q : ℕ) (k : ℤ)
    (J : Fin 3 → Fin 3 → ℤ) {w : ℕ} (S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ)
    (FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin (q + 1)) (Fin w) ℂ)
    (Om : Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) (v : Fin w → ℂ)
    (F Fr Fz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) : Prop where
  smooth : ∀ a b, C1Field (F a b) (Fr a b) (Fz a b)
  finite : ∀ a b, MemLp (fun p => Nfun k J F a b p / ((Real.sqrt p.1 : ℝ) : ℂ)) 2 (mu2 r1 r2 z1 z2)
  finite_omega : ∀ a, MemLp (fun p => Nvfun k J (curlF F) a p / ((Real.sqrt p.1 : ℝ) : ℂ)) 2 (mu2 r1 r2 z1 z2)
  coef : ∀ a b, S a b *ᵥ v = coefV B (F a b) (Q + 1)
  left : axis = false → ∀ a b, FS 0 a b *ᵥ v = fun l : Fin (q + 1) => sideR B (F a b) r1 l
  right : ∀ a b, FS 1 a b *ᵥ v = fun l : Fin (q + 1) => sideR B (F a b) r2 l
  bottom : ∀ a b, FS 2 a b *ᵥ v = fun j : Fin (q + 1) => sideZ B (F a b) z1 j
  top : ∀ a b, FS 3 a b *ᵥ v = fun j : Fin (q + 1) => sideZ B (F a b) z2 j
  omega : ∀ a, Om a *ᵥ v = coefV B (curlF F a) (Q + 1)

lemma qf_zero_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ)
    (h : ∀ k, x k = y k ∨ ∀ k', A k k' = 0 ∧ A k' k = 0) : Cells.qf A x = Cells.qf A y := by
  unfold Cells.qf dotProduct Matrix.mulVec dotProduct
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases h i with hi | hi
  · rcases h j with hj | hj
    · simp only [Pi.star_apply, hi, hj]
    · simp [(hj i).2]
  · simp [(hi j).1]

/-- The form of `M` on the numbers of one component is its form on `x_f`. -/
lemma qf_cat {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {Q q w : ℕ} (sz : Sizes Q q)
    (S : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) (FL FR FB FT : Matrix (Fin (q + 1)) (Fin w) ℂ)
    (v : Fin w → ℂ) (f : ℝ × ℝ → ℂ) (coef : S *ᵥ v = coefV B f (Q + 1))
    (left : axis = false → FL *ᵥ v = fun l : Fin (q + 1) => sideR B f r1 l) (right : FR *ᵥ v = fun l : Fin (q + 1) => sideR B f r2 l)
    (bottom : FB *ᵥ v = fun j : Fin (q + 1) => sideZ B f z1 j) (top : FT *ᵥ v = fun j : Fin (q + 1) => sideZ B f z2 j) :
    Cells.qf (cx (Mmat (scalarData B Q q) axis)) (catM S FL FR FB FT *ᵥ v) =
      Cells.qf (cx (Mmat (scalarData B Q q) axis)) (xf B f Q q) := by
  refine qf_zero_rows _ _ _ fun i => ?_
  rw [cat_mulVec, coef, right, bottom, top]
  cases axis with
  | false =>
    left
    rw [left rfl]
    try rfl
  | true =>
    by_cases c : (Q + 1) * (Q + 1) ≤ i.val ∧ i.val < (Q + 1) * (Q + 1) + (q + 1)
    · right
      intro k'
      have z := Mmat_axis_rows B Q q sz i c.1 c.2 k'
      simp only [cx_apply, z.1, z.2, Complex.ofReal_zero, and_self]
    · left
      exact xw_off _ _ _ _ _ _ (Fin.cast (size_eq (Q + 1) (q + 1)) i) c

/-- Both inequalities of `_scalar_forms` for one field `f` with its partner `g`. -/
lemma one_component {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {Q q w : ℕ} (sz : Sizes Q q)
    (S : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) (FL FR FB FT : Matrix (Fin (q + 1)) (Fin w) ℂ)
    (Y : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) (v : Fin w → ℂ) (f fr fz g : ℝ × ℝ → ℂ)
    (smooth : C1Field f fr fz)
    (finite : MemLp (fun p => g p / ((Real.sqrt p.1 : ℝ) : ℂ)) 2 (mu2 r1 r2 z1 z2))
    (coef : S *ᵥ v = coefV B f (Q + 1)) (left : axis = false → FL *ᵥ v = fun l : Fin (q + 1) => sideR B f r1 l)
    (right : FR *ᵥ v = fun l : Fin (q + 1) => sideR B f r2 l) (bottom : FB *ᵥ v = fun j : Fin (q + 1) => sideZ B f z1 j)
    (top : FT *ᵥ v = fun j : Fin (q + 1) => sideZ B f z2 j) (partner : Y *ᵥ v = coefV B g (Q + 1)) (N : ℕ) (hN : Q + 1 ≤ N) :
    Cells.qf (cx (Mmat (scalarData B Q q) axis)) (catM S FL FR FB FT *ᵥ v) +
      (∑ l : Fin (Q + 1), Cells.qf (cx (GthetaM (scalarData B Q q) axis))
        (fun j => (Y *ᵥ v) (finProdFinEquiv (j, l)))) +
      (rlow axis r1 * tailSum N Q (fun j l =>
          (lamv axis (kof r1 r2) j + lamv false (kof z1 z2) l) * ‖coefM B f j l‖ ^ 2) +
        (if axis then 0 else r2⁻¹ * tailSum N Q (fun j l => ‖coefM B g j l‖ ^ 2))) ≤
    en r1 r2 z1 z2 Polynomial.X 1 fr + en r1 r2 z1 z2 Polynomial.X 1 fz +
      ∫ p, ‖g p‖ ^ 2 / p.1 ∂mu2 r1 r2 z1 z2 := by
  have a := B.inequality_f sz smooth N hN
  have b := B.inequality_g sz g finite N hN
  have G : ∀ l : Fin (Q + 1), (fun j => (Y *ᵥ v) (finProdFinEquiv (j, l))) = fun j : Fin (Q + 1) => coefM B g j l := by
    intro l
    funext j
    rw [partner, coefV_apply]
  have e : (∑ l : Fin (Q + 1), Cells.qf (cx (GthetaM (scalarData B Q q) axis))
        (fun j => (Y *ᵥ v) (finProdFinEquiv (j, l)))) =
      ∑ l : Fin (Q + 1), Cells.qf (cx (GthetaM (scalarData B Q q) axis)) (fun j => coefM B g j l) :=
    Finset.sum_congr rfl fun l _ => by rw [G l]
  rw [e, qf_cat B sz S FL FR FB FT v f coef left right bottom top]
  linarith

/-! ### The contract -/

/-- **Contract of `CellGeometry._energies`**, composed with `_scalar_forms` (:653). -/
theorem CellGeometry._energies.contract (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {r1 r2 z1 z2 : ℝ} {axis : Bool}
    (B : Bases r1 r2 z1 z2 axis) {Q q w : ℕ} (sz : Sizes Q q) (hQ : 1 ≤ Q) (k : ℤ) (J : Fin 3 → Fin 3 → ℤ)
    {s : Fin 3 → Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) w}
    {S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ} (eS : ∀ a b, EnclosesMat (s a b) (S a b))
    {fs : Fin 4 → Fin 3 → Fin 3 → BallMat .complex (q + 1) w}
    {FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin (q + 1)) (Fin w) ℂ} (eF : ∀ f a b, EnclosesMat (fs f a b) (FS f a b))
    {om : Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) w}
    {Om : Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ} (eO : ∀ a, EnclosesMat (om a) (Om a))
    {forms : BallMat .real ((Q + 1) * (Q + 1) + (1 * (q + 1) + 1 * (q + 1) + 2 * (q + 1)))
        ((Q + 1) * (Q + 1) + (1 * (q + 1) + 1 * (q + 1) + 2 * (q + 1))) ×
      (Fin (Q + 1) → Fin (Q + 1) → Arb) × Bool}
    (scalar : forms ∈ CellGeometry._scalar_forms M ar dispatch smw (scalarData B Q q) axis)
    (scalar_ok : forms.2.2 = false)
    {out : Energies w} (returned : out ∈ CellGeometry._energies M ar dispatch smw hQ k J forms.1 forms.2.1
      (lamv axis (kof r1 r2) Q) (lamv false (kof z1 z2) Q) s fs om)
    (no_report : out.fault = false) :
    let Mx := Mmat (scalarData B Q q) axis
    let Gx := GthetaM (scalarData B Q q) axis
    let E := formM Mx Gx (Xab S FS) (fun ab => Nten k J S (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)
    let Eo := formM Mx Gx (Xo Om FS) (Nvec k J Om)
    let T := topM hQ (lamv axis (kof r1 r2) Q) (lamv false (kof z1 z2) Q) S
    (EnclosesMat out.E E ∧ EnclosesMat out.E_omega Eo ∧ EnclosesMat out.top T ∧
      E.PosSemidef ∧ Eo.PosSemidef ∧ T.PosSemidef) ∧
    ∀ (v : Fin w → ℂ) (F Fr Fz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ), Mode B Q q k J S FS Om v F Fr Fz →
      ∀ N, Q + 1 ≤ N →
      -- 1.
      (Cells.qf E v + ∑ ab : Fin (3 * 3),
          (rlow axis r1 * tailSum N Q (fun j l => (lamv axis (kof r1 r2) j + lamv false (kof z1 z2) l) *
              ‖coefM B (F (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2) j l‖ ^ 2) +
            (if axis then 0 else r2⁻¹ * tailSum N Q (fun j l =>
              ‖coefM B (Nfun k J F (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2) j l‖ ^ 2))) ≤
        ∑ ab : Fin (3 * 3),
          (en r1 r2 z1 z2 Polynomial.X 1 (Fr (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2) +
            en r1 r2 z1 z2 Polynomial.X 1 (Fz (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2) +
            ∫ p, ‖Nfun k J F (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2 p‖ ^ 2 / p.1
              ∂mu2 r1 r2 z1 z2)) ∧
      -- 2.
      (Cells.qf Eo v + ∑ a : Fin 3,
          (rlow axis r1 * tailSum N Q (fun j l => (lamv axis (kof r1 r2) j + lamv false (kof z1 z2) l) *
              ‖coefM B (curlF F a) j l‖ ^ 2) +
            (if axis then 0 else r2⁻¹ * tailSum N Q (fun j l => ‖coefM B (Nvfun k J (curlF F) a) j l‖ ^ 2))) ≤
        ∑ a : Fin 3,
          (en r1 r2 z1 z2 Polynomial.X 1 (fun p => Fr (a + 2) (a + 1) p - Fr (a + 1) (a + 2) p) +
            en r1 r2 z1 z2 Polynomial.X 1 (fun p => Fz (a + 2) (a + 1) p - Fz (a + 1) (a + 2) p) +
            ∫ p, ‖Nvfun k J (curlF F) a p‖ ^ 2 / p.1 ∂mu2 r1 r2 z1 z2)) ∧
      -- 3.
      ∀ U : Fin 3 → ℝ × ℝ → ℂ, (∀ a, C1Field (U a) (F a 0) (F a 2)) →
        ∑ a : Fin 3, ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => Q ≤ p.1 ∨ Q ≤ p.2),
            ‖coefM B (U a) p.1 p.2‖ ^ 2 ≤
          Cells.qf T v + (min (lamv axis (kof r1 r2) Q) (lamv false (kof z1 z2) Q))⁻¹ *
            ∑ a : Fin 3, ∑ b : Fin 3, tailSum (N + 1) Q (fun j l => ‖coefM B (F a b) j l‖ ^ 2) := by
  intro Mx Gx E Eo T
  have lam_pos : 0 < lamv axis (kof r1 r2) Q ∧ 0 < lamv false (kof z1 z2) Q := by
    have q0 : (0 : ℝ) < Q := by exact_mod_cast hQ
    have pos : ∀ (ax : Bool) (c : ℝ), c ≠ 0 → 0 < lamv ax c Q := by
      intro ax c c0
      have e : (0 : ℝ) ≤ if ax = true then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have : 0 < c ^ 2 := by positivity
      unfold lamv
      exact mul_pos (mul_pos q0 (by linarith)) this
    exact ⟨pos _ _ (kof_ne B.hb.lt), pos _ _ (kof_ne B.hc.lt)⟩
  obtain ⟨eM, cG⟩ := CellGeometry._scalar_forms.arithmetic M ar fits dispatch smw _ axis scalar scalar_ok
  have pM : (cx Mx).PosSemidef := cx_posSemidef (Mmat_posSemidef _ _ (B.good sz))
  have pG : (cx Gx).PosSemidef := cx_posSemidef (B.Gtheta_pos (Q := Q) (q := q)).posSemidef
  refine ⟨CellGeometry._energies.arithmetic M ar fits dispatch smw hQ k J eM pM cG pG lam_pos.1 lam_pos.2 eS eF
    eO returned no_report, fun v F Fr Fz mode N hN => ⟨?_, ?_, ?_⟩⟩
  · rw [show Cells.qf E v = _ from formM_qf _ _ _ _ v, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ab _ => ?_
    set a := (finProdFinEquiv.symm ab).1 with ha
    set b := (finProdFinEquiv.symm ab).2 with hb
    have partner : Nten k J S a b *ᵥ v = coefV B (Nfun k J F a b) (Q + 1) := by
      funext i
      have c : ∀ a' b', (S a' b' *ᵥ v) i = coefM B (F a' b') (finProdFinEquiv.symm i).1.val
          (finProdFinEquiv.symm i).2.val := fun a' b' => by
        rw [mode.coef]
        try rfl
      unfold Nten coefV
      try dsimp only
      rw [coefM_Nfun B k J (fun a b => (mode.smooth a b).cf)]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, c]
    have h := one_component B sz (S a b) (FS 0 a b) (FS 1 a b) (FS 2 a b) (FS 3 a b) (Nten k J S a b) v (F a b)
      (Fr a b) (Fz a b) (Nfun k J F a b) (mode.smooth a b) (mode.finite a b) (mode.coef a b)
      (fun off => mode.left off a b) (mode.right a b) (mode.bottom a b) (mode.top a b) partner N hN
    exact h
  · rw [show Cells.qf Eo v = _ from formM_qf _ _ _ _ v, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have cF : ∀ a, Continuous (curlF F a) := fun a =>
      (mode.smooth (a + 2) (a + 1)).cf.sub (mode.smooth (a + 1) (a + 2)).cf
    have partner : Nvec k J Om a *ᵥ v = coefV B (Nvfun k J (curlF F) a) (Q + 1) := by
      funext i
      have c : ∀ a', (Om a' *ᵥ v) i = coefM B (curlF F a') (finProdFinEquiv.symm i).1.val
          (finProdFinEquiv.symm i).2.val := fun a' => by
        rw [mode.omega]
        try rfl
      unfold Nvec coefV
      try dsimp only
      rw [coefM_Nvfun B k J cF]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, c]
    have sideR_sub : ∀ (r : ℝ) (l : ℕ), sideR B (F (a + 2) (a + 1)) r l - sideR B (F (a + 1) (a + 2)) r l =
        sideR B (curlF F a) r l := by
      intro r l
      have int : ∀ a' b', Integrable (fun y => (((B.c l).eval y : ℝ) : ℂ) * F a' b' (r, y)) (mu1 z1 z2) :=
        fun a' b' => Continuous.integrableOn_Icc ((Complex.continuous_ofReal.comp (B.c l).continuous).mul
          ((mode.smooth a' b').cf.comp (continuous_const.prodMk continuous_id)))
      unfold sideR
      simp only [curlF]
      rw [← integral_sub (int _ _) (int _ _)]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)
    have sideZ_sub : ∀ (z : ℝ) (j : ℕ), sideZ B (F (a + 2) (a + 1)) z j - sideZ B (F (a + 1) (a + 2)) z j =
        sideZ B (curlF F a) z j := by
      intro z j
      have int : ∀ a' b', Integrable (fun x => (((Polynomial.X * B.W j).eval x : ℝ) : ℂ) * F a' b' (x, z))
          (mu1 r1 r2) := fun a' b' =>
        Continuous.integrableOn_Icc ((Complex.continuous_ofReal.comp (Polynomial.X * B.W j).continuous).mul
          ((mode.smooth a' b').cf.comp (continuous_id.prodMk continuous_const)))
      unfold sideZ
      simp only [curlF]
      rw [← integral_sub (int _ _) (int _ _)]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have h := one_component B sz (Om a) (curlFS FS 0 a) (curlFS FS 1 a) (curlFS FS 2 a) (curlFS FS 3 a)
      (Nvec k J Om a) v (curlF F a) (fun p => Fr (a + 2) (a + 1) p - Fr (a + 1) (a + 2) p)
      (fun p => Fz (a + 2) (a + 1) p - Fz (a + 1) (a + 2) p) (Nvfun k J (curlF F) a)
      ((mode.smooth (a + 2) (a + 1)).sub (mode.smooth (a + 1) (a + 2))) (mode.finite_omega a) (mode.omega a)
      (fun off => by
        funext l
        rw [curlFS, Matrix.sub_mulVec, Pi.sub_apply, mode.left off, mode.left off]
        exact sideR_sub r1 l)
      (by
        funext l
        rw [curlFS, Matrix.sub_mulVec, Pi.sub_apply, mode.right, mode.right]
        exact sideR_sub r2 l)
      (by
        funext j
        rw [curlFS, Matrix.sub_mulVec, Pi.sub_apply, mode.bottom, mode.bottom]
        exact sideZ_sub z1 j)
      (by
        funext j
        rw [curlFS, Matrix.sub_mulVec, Pi.sub_apply, mode.top, mode.top]
        exact sideZ_sub z2 j)
      partner N hN
    exact h
  · intro U hU
    set lamQ := lamv axis (kof r1 r2) Q with hlam
    set muQ := lamv false (kof z1 z2) Q with hmu
    set m := min lamQ muQ with hm
    have m0 : 0 < m := lt_min lam_pos.1 lam_pos.2
    have il : lamQ⁻¹ ≤ m⁻¹ := inv_anti₀ m0 (min_le_left _ _)
    have iz : muQ⁻¹ ≤ m⁻¹ := inv_anti₀ m0 (min_le_right _ _)
    set tail : Fin 3 → Fin 3 → ℝ := fun a b => tailSum (N + 1) Q (fun j l => ‖coefM B (F a b) j l‖ ^ 2) with htail
    have tail0 : ∀ a b, 0 ≤ tail a b := fun a b => Finset.sum_nonneg fun _ _ => sq_nonneg _
    set top0 : Fin 3 → ℝ := fun a => ∑ r, ‖(topR hQ S a *ᵥ v) r‖ ^ 2 with htop0
    set top2 : Fin 3 → ℝ := fun a => ∑ r, ‖(topZ hQ S a *ᵥ v) r‖ ^ 2 with htop2
    have each : ∀ a : Fin 3,
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => Q ≤ p.1 ∨ Q ≤ p.2),
          ‖coefM B (U a) p.1 p.2‖ ^ 2 ≤
        (lamQ⁻¹ * top0 a + muQ⁻¹ * top2 a) + m⁻¹ * ∑ b : Fin 3, tail a b := by
      intro a
      have h := B.velocity hQ (hU a) N hN
      rw [← topR_sum B hQ S v F mode.coef a, ← topZ_sum B hQ S v F mode.coef a] at h
      have t1 : lamQ⁻¹ * tail a 0 ≤ m⁻¹ * tail a 0 := mul_le_mul_of_nonneg_right il (tail0 _ _)
      have t2 : muQ⁻¹ * tail a 2 ≤ m⁻¹ * tail a 2 := mul_le_mul_of_nonneg_right iz (tail0 _ _)
      have t3 : 0 ≤ m⁻¹ * tail a 1 := mul_nonneg (inv_nonneg.2 m0.le) (tail0 _ _)
      rw [Fin.sum_univ_three]
      simp only [htail, htop0, htop2, hlam, hmu] at t1 t2 t3 ⊢
      linarith
    refine (Finset.sum_le_sum fun a _ => each a).trans (le_of_eq ?_)
    rw [show Cells.qf T v = _ from topM_qf hQ lamQ muQ S v]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, htail, htop0, htop2]

/-! ### The hypotheses can hold together -/

/-- A mode exists: the zero mode, for every cell and every list of matrices. -/
lemma mode_zero {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (Q q : ℕ) (k : ℤ)
    (J : Fin 3 → Fin 3 → ℤ) {w : ℕ} (S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ)
    (FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin (q + 1)) (Fin w) ℂ)
    (Om : Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) :
    Mode B Q q k J S FS Om 0 (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  have c : ∀ n : ℕ, coefV B (fun _ => (0 : ℂ)) n = 0 := fun n => by
    funext i
    simp [coefV, coefM, mom]
  have curl : ∀ a, curlF (fun _ _ _ => (0 : ℂ)) a = fun _ => 0 := fun a => by
    funext p
    simp [curlF]
  have N0 : ∀ a b, Nfun k J (fun _ _ _ => (0 : ℂ)) a b = fun _ => 0 := fun a b => by
    funext p
    simp [Nfun]
  have V0 : ∀ a, Nvfun k J (curlF fun _ _ _ => (0 : ℂ)) a = fun _ => 0 := fun a => by
    funext p
    simp [Nvfun, curlF]
  have zero : MemLp (fun _ : ℝ × ℝ => (0 : ℂ)) 2 (mu2 r1 r2 z1 z2) := MemLp.zero'
  exact
    { smooth := fun _ _ => ⟨continuous_const, continuous_const, continuous_const,
        fun _ _ => hasDerivAt_const _ _, fun _ _ => hasDerivAt_const _ _⟩
      finite := fun a b => by
        rw [N0]
        simpa only [zero_div] using zero
      finite_omega := fun a => by
        rw [V0]
        simpa only [zero_div] using zero
      coef := fun _ _ => by
        rw [Matrix.mulVec_zero]
        exact (c _).symm
      left := fun _ _ _ => by
        funext l
        simp [sideR]
      right := fun _ _ => by
        funext l
        simp [sideR]
      bottom := fun _ _ => by
        funext l
        simp [sideZ]
      top := fun _ _ => by
        funext l
        simp [sideZ]
      omega := fun a => by rw [Matrix.mulVec_zero, curl, c] }

theorem CellGeometry._energies.exists_example :
    ∃ (B : Bases 0 1 0 1 true) (_ : Sizes 4 2) (ar : arith.MatrixCallsLong.Backend)
      (_ : arith.MatrixCallsLong.BackendFits ar) (A : BallMat .complex ((4 + 1) * (4 + 1)) 1),
      EnclosesMat A 0 ∧
      Mode B 4 2 0 0 (w := 1) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ => 0) 0 (fun _ _ _ => 0) (fun _ _ _ => 0)
        (fun _ _ _ => 0) := by
  obtain ⟨B⟩ := Bases.exists_ (r1 := 0) (r2 := 1) (z1 := 0) (z2 := 1) (axis := true) one_pos one_pos
    (fun _ => rfl) (fun h => by cases h)
  obtain ⟨ar, -, fits⟩ := arith.MatrixCallsLong.BackendFits.exists_backend true
  exact ⟨B, ⟨le_rfl, le_rfl⟩, ar, fits, fun _ _ => BallOf.unknown .complex,
    fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h), mode_zero B 4 2 0 0 _ _ _⟩

end cells.cell_geometry
end

#print axioms cells.cell_geometry.CellGeometry._energies.contract
#print axioms cells.cell_geometry.CellGeometry._energies.exists_example
