import Audit.cells.CellGeometryRowsY0
import Audit.cells.CellGeometryGreen

/-!
`CellGeometry._own_rows` (`cell_geometry.md`, lines 746-798): conclusion 5, the statement
`CellGeometry._own_rows.Contract` of `CellGeometryRowsInt.lean`. The integration by parts on the rectangle is
`RectGreen.sum_green`.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

namespace cells.cell_geometry

/-! ### Conclusion 5 -/

/-- **Conclusion 5 of `_own_rows`**: the statement `CellGeometry._own_rows.Contract`. -/
theorem CellGeometry._own_rows.pairing_y0 : CellGeometry._own_rows.Contract := by
  intro r1 r2 z1 z2 axis B Q q m w k sizes hk F hdiv haxis h0 h2 U s sr sz pr prr prz hU hs hp V S FS P x
    hV hS hF0 hF1 hF2 hF3 hP0 hP1 hP2 hP3 i
  have gap := sizes.gap
  have two := sizes.two
  have hr := B.hb.lt
  have hz := B.hc.lt
  set d := rowData B Q q with hd
  have hrho : d.rho = rhoM B Q := rfl
  have hdr : ∀ (J j : Fin (Q + 1)), d.dr J j = ip r1 r2 Polynomial.X (B.b J)
      (derivative (B.b j) + (1 / 2 : ℝ) • (Polynomial.X * B.b j)) := fun _ _ => rfl
  have hdz : ∀ (L l : Fin (Q + 1)), d.dz L l = ip z1 z2 1 (B.c L)
      (derivative (B.c l) + (1 / 2 : ℝ) • ((Polynomial.X - C z1) * B.c l)) := fun _ _ => rfl
  have hC : ∀ J j : Fin (q + 1), d.C J j = ip r1 r2 1 (B.W J) (B.b j) := fun _ _ => rfl
  have e0 : ∀ j : Fin (q + 1), d.e 0 j 0 = r1 * (B.b j).eval r1 := fun _ => rfl
  have e1 : ∀ j : Fin (q + 1), d.e 1 j 0 = r2 * (B.b j).eval r2 := fun _ => rfl
  have e2 : ∀ j : Fin (q + 1), d.e 2 j 0 = (B.c j).eval z1 := fun _ => rfl
  have e3 : ∀ j : Fin (q + 1), d.e 3 j 0 = (B.c j).eval z2 := fun _ => rfl
  -- the fields
  set f : Fin 3 → ℝ × ℝ → ℂ := fun a => phiF B (F a) i with hf
  set fx : Fin 3 → ℝ × ℝ → ℂ := fun a => tpF (F a) i (fun j => derivative (B.b j)) B.c with hfx
  set fy : Fin 3 → ℝ × ℝ → ℂ := fun a => tpF (F a) i B.b (fun l => derivative (B.c l)) with hfy
  have sm : ∀ a, RectGreen.Smooth (f a) (fx a) (fy a) := fun a => tpF_smooth B (F a) i
  set N : Fin 3 → ℝ × ℝ → ℂ := fun a p =>
    ![ik k * f 0 p - f 1 p, ik k * f 1 p + f 0 p, ik k * f 2 p] a with hN
  have cN : ∀ a, Continuous (N a) := by
    intro a
    have c0 := (sm 0).cf
    have c1 := (sm 1).cf
    have c2 := (sm 2).cf
    fin_cases a
    · exact (continuous_const.mul c0).sub c1
    · exact (continuous_const.mul c1).add c0
    · exact continuous_const.mul c2
  have cU : ∀ a, Continuous (U a) := fun a => (hU a).cf
  have cs : ∀ a b, Continuous (s a b) := fun a b => (hs a b).cf
  have cpr : Continuous pr := hp.cf
  -- the blocks of the inner part
  have synN : ∀ (a : Fin 3) (p : ℝ × ℝ),
      synF B (fun J L => nphiE (Q := Q) k axis d F a (finProdFinEquiv (J, L)) i) p = N a p := by
    intro a p
    have sub : ∀ (c c' : ℂ) (X Y : Fin (Q + 1) → Fin (Q + 1) → ℂ),
        synF B (fun J L => c * X J L + c' * Y J L) p = c * synF B X p + c' * synF B Y p := by
      intro c c' X Y
      unfold synF
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => by ring
    by_cases ax : axis = false
    · have l1 : lw axis = 1 := by rw [ax]; rfl
      have phi : ∀ b, synF B (fun J L => phiE (Q := Q) F b (finProdFinEquiv (J, L)) i) p = f b p := by
        intro b
        rw [syn_phi B sizes, l1, Polynomial.eval_one, Complex.ofReal_one, one_mul]
      have two' : ∀ (c c' : ℂ) (b b' : Fin 3), synF B (fun J L =>
          c * phiE (Q := Q) F b (finProdFinEquiv (J, L)) i +
          c' * phiE (Q := Q) F b' (finProdFinEquiv (J, L)) i) p = c * f b p + c' * f b' p := by
        intro c c' b b'
        rw [sub, phi, phi]
      have en : nphiE (Q := Q) k axis d F =
          ![ik k • phiE F 0 - phiE F 1, ik k • phiE F 1 + phiE F 0, ik k • phiE F 2] := by
        unfold nphiE
        rw [if_neg (by rw [ax]; decide)]
      rw [en]
      fin_cases a
      · have h := two' (ik k) (-1) 0 1
        simp only [neg_one_mul, ← sub_eq_add_neg] at h
        exact h
      · have h := two' (ik k) 1 1 0
        simp only [one_mul] at h
        exact h
      · have h := two' (ik k) 0 2 2
        simp only [zero_mul, add_zero] at h
        exact h
    · replace ax : axis = true := by simpa using ax
      have k0 : ik k = 0 := by
        rw [hk ax]
        simp [ik]
      have quo : ∀ b : Fin 3, b ≠ 2 → synF B (fun J L => actR d.Rproj (phiE (Q := Q) F b)
          (finProdFinEquiv (J, L)) i) p = f b p := by
        intro b hb
        obtain ⟨g, hg⟩ := haxis ax b hb i
        exact syn_axis B ax sizes F b i g hg p
      have en : nphiE (Q := Q) k axis d F = ![-actR d.Rproj (phiE F 1), actR d.Rproj (phiE F 0), 0] := by
        unfold nphiE
        rw [if_pos ax]
      rw [en]
      fin_cases a
      · have h := sub (-1) 0 (fun J L => actR d.Rproj (phiE (Q := Q) F 1) (finProdFinEquiv (J, L)) i)
          (fun _ _ => 0)
        simp only [neg_one_mul, zero_mul, add_zero] at h
        change synF B (fun J L => -actR d.Rproj (phiE (Q := Q) F 1) (finProdFinEquiv (J, L)) i) p =
          ik k * f 0 p - f 1 p
        rw [h, quo 1 (by decide), k0, zero_mul, zero_sub]
      · change synF B (fun J L => actR d.Rproj (phiE (Q := Q) F 0) (finProdFinEquiv (J, L)) i) p =
          ik k * f 1 p + f 0 p
        rw [quo 0 (by decide), k0, zero_mul, zero_add]
      · change synF B (fun _ _ => 0) p = ik k * f 2 p
        rw [k0, zero_mul]
        simp [synF]
  have block : ∀ (Y : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin m) ℂ) (a b : Fin 3) (G : ℝ × ℝ → ℂ),
      (∀ p, synF B (fun J L => Y (finProdFinEquiv (J, L)) i) p = G p) →
      ((Yᴴ * S a b) *ᵥ x) i = ∫ p, conj (G p) * s a b p ∂mu2 r1 r2 z1 z2 := by
    intro Y a b G hG
    rw [block_pair B Y (S a b) x (memLp_rect (cs a b)) (hS a b)]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only [hG])
  set G0 : Fin 3 → ℝ × ℝ → ℂ := fun a p => (p.1 : ℂ) * (fx a p + (p.1 : ℂ) / 2 * f a p) with hG0
  set G2 : Fin 3 → ℝ × ℝ → ℂ := fun a p => (p.1 : ℂ) * (fy a p + ((p.2 - z1 : ℝ) : ℂ) / 2 * f a p) with hG2
  have main : (((stackM fun ac : Fin (3 * 3) =>
        ![actR d.dr (phiE F (finProdFinEquiv.symm ac).1), nphiE k axis d F (finProdFinEquiv.symm ac).1,
          actZ d.dz (rphiE d F (finProdFinEquiv.symm ac).1)] (finProdFinEquiv.symm ac).2)ᴴ *
        stackM (fun ab : Fin (3 * 3) => S (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)) *ᵥ x) i =
      ∑ a : Fin 3, ((∫ p, conj (G0 a p) * s a 0 p ∂mu2 r1 r2 z1 z2) +
        (∫ p, conj (N a p) * s a 1 p ∂mu2 r1 r2 z1 z2) +
        (∫ p, conj (G2 a p) * s a 2 p ∂mu2 r1 r2 z1 z2)) := by
    rw [stack_gram, Matrix.sum_mulVec, Finset.sum_apply, sum_fpe]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.symm_apply_apply]
    rw [Fin.sum_univ_three]
    congr 1
    congr 1
    · exact block _ a 0 (G0 a) fun p => syn_dr B sizes d hdr F a i p
    · exact block _ a 1 (N a) fun p => synN a p
    · exact block _ a 2 (G2 a) fun p => syn_dz B sizes d hrho hdz F a i p
  -- the velocity
  have vel : (yVE d F V *ᵥ x) i = ∑ a, ∫ p, (p.1 : ℂ) * conj (f a p) * U a p ∂mu2 r1 r2 z1 z2 := by
    unfold yVE
    rw [stack_gram, Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = ∫ p, (p.1 : ℂ) * conj (phiF B (F a) i p) * U a p ∂mu2 r1 r2 z1 z2
    rw [← pairing B d hrho sizes F a i (n := Q) (by omega) (Nat.le_succ Q) (memLp_rect (cU a)),
      ← Matrix.mulVec_mulVec, hV a]
    change ∑ r, (resizeM (m1 := Q) (m2 := Q) (rphiE d F a))ᴴ i r * coefV B (U a) Q r = _
    rw [sum_fpe]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => ?_
    have row : resizeM (m1 := Q) (m2 := Q) (rphiE d F a) (finProdFinEquiv (J, L)) i =
        rphiE d F a (finProdFinEquiv (Fin.castLE (Nat.le_succ Q) J, Fin.castLE (Nat.le_succ Q) L)) i := by
      have c : J.val < Q + 1 ∧ L.val < Q + 1 := ⟨by omega, by omega⟩
      unfold resizeM
      simp only [Equiv.symm_apply_apply]
      rw [dif_pos c]
      rfl
    rw [Matrix.conjTranspose_apply, row, coefV_apply, starRingEnd_apply]
  -- the sides
  have i1 : ∀ (g : ℝ → ℂ), Continuous g → ∀ a b : ℝ, Integrable g (mu1 a b) :=
    fun g hg a b => hg.integrableOn_Icc
  have st : ∀ (g : ℝ × ℝ → ℂ), Continuous g → ∀ r : ℝ, Continuous fun y => g (r, y) :=
    fun g hg r => hg.comp (continuous_const.prodMk continuous_id)
  have sb : ∀ (g : ℝ × ℝ → ℂ), Continuous g → ∀ z : ℝ, Continuous fun t => g (t, z) :=
    fun g hg z => hg.comp (continuous_id.prodMk continuous_const)
  have kc : ∀ P : ℝ[X], Continuous fun y : ℝ => ((P.eval y : ℝ) : ℂ) :=
    fun P => Complex.continuous_ofReal.comp P.continuous
  have m1 : ∀ (g : Fin 4) (a b : Fin 3) (T : Matrix (Fin (q + 1)) (Fin m) ℂ),
      ((Tᴴ * FS g a b) *ᵥ x) i = ∑ l, conj (T l i) * (FS g a b *ᵥ x) l := by
    intro g a b T
    rw [← Matrix.mulVec_mulVec]
    change ∑ l, Tᴴ i l * (FS g a b *ᵥ x) l = _
    exact Finset.sum_congr rfl fun l _ => by rw [Matrix.conjTranspose_apply, starRingEnd_apply]
  have s1 : ∀ (g : Fin 4), (side1E d F g FS *ᵥ x) i =
      (sideSign g : ℂ) * ∑ a, (((traceE d g (F a))ᴴ * FS g a (sideC g)) *ᵥ x) i := by
    intro g
    unfold side1E
    rw [stack_gram, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.sum_mulVec, Finset.sum_apply]
  have s1r : ∀ (g : Fin 4) (_ : g.val < 2) (r : ℝ) (_ : ∀ j : Fin (q + 1), d.e g j 0 = r * (B.b j).eval r)
      (_ : ∀ a b, FS g a b *ᵥ x = fun l : Fin (q + 1) => sideR B (s a b) r l),
      (side1E d F g FS *ᵥ x) i = (sideSign g : ℂ) * ∑ a, ∫ y, (r : ℂ) * conj (f a (r, y)) * s a 0 (r, y) ∂mu1 z1 z2 := by
    intro g hg r he hFS
    have c0 : sideC g = 0 := by unfold sideC; rw [if_pos hg]
    rw [s1, c0]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [m1, hFS]
    have h := moment_pair (μ := mu1 z1 z2) (fun l => traceE d g (F a) l i) (fun l y => (B.c l).eval y)
      (fun y => s a 0 (r, y)) (fun y => (r : ℂ) * f a (r, y))
      (fun l => i1 _ ((kc _).mul (st _ (cs a 0) r)) _ _) (fun y => side_r B hg d r he (F a) i y)
    refine h.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    simp only [map_mul, Complex.conj_ofReal]
  have s1z : ∀ (g : Fin 4) (_ : ¬ g.val < 2) (z : ℝ) (_ : ∀ l : Fin (q + 1), d.e g l 0 = (B.c l).eval z)
      (_ : ∀ a b, FS g a b *ᵥ x = fun j : Fin (q + 1) => sideZ B (s a b) z j),
      (side1E d F g FS *ᵥ x) i = (sideSign g : ℂ) * ∑ a, ∫ t, (t : ℂ) * conj (f a (t, z)) * s a 2 (t, z) ∂mu1 r1 r2 := by
    intro g hg z he hFS
    have c2 : sideC g = 2 := by unfold sideC; rw [if_neg hg]
    rw [s1, c2]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [m1, hFS]
    have h := moment_pair (μ := mu1 r1 r2) (fun j => traceE d g (F a) j i)
      (fun j t => (Polynomial.X * B.W j).eval t) (fun t => s a 2 (t, z)) (fun t => (t : ℂ) * f a (t, z))
      (fun l => i1 _ ((kc _).mul (sb _ (cs a 2) z)) _ _) (fun t => side_z B hg d z he hC (F a) i t)
    refine h.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    simp only [map_mul, Complex.conj_ofReal]
  have s2 : ∀ (g : Fin 4), (side2E d F g P *ᵥ x) i = (sideSign g : ℂ) *
      ∑ l : Fin q, conj (traceE d g (F (sideC g)) l.castSucc i) * (P g *ᵥ x) l := by
    intro g
    unfold side2E
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    congr 1
  have s2r : ∀ (g : Fin 4) (_ : g.val < 2) (r : ℝ) (_ : ∀ j : Fin (q + 1), d.e g j 0 = r * (B.b j).eval r)
      (_ : P g *ᵥ x = fun l : Fin q => sideR B pr r l),
      (side2E d F g P *ᵥ x) i = (sideSign g : ℂ) * ∫ y, (r : ℂ) * conj (f 0 (r, y)) * pr (r, y) ∂mu1 z1 z2 := by
    intro g hg r he hP
    have c0 : sideC g = 0 := by unfold sideC; rw [if_pos hg]
    have last : traceE d g (F 0) (Fin.last q) i = 0 := by
      rw [traceE_r hg]
      exact Finset.sum_eq_zero fun j _ => by rw [h0, mul_zero]
    rw [s2, c0, hP]
    congr 1
    have h := moment_pair (μ := mu1 z1 z2) (fun l : Fin q => traceE d g (F 0) l.castSucc i)
      (fun l y => (B.c l).eval y) (fun y => pr (r, y)) (fun y => (r : ℂ) * f 0 (r, y))
      (fun l => i1 _ ((kc _).mul (st _ cpr r)) _ _) (fun y => by
        have h := side_r B hg d r he (F 0) i y
        rw [Fin.sum_univ_castSucc, last, zero_mul, add_zero] at h
        exact h)
    refine h.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    simp only [map_mul, Complex.conj_ofReal]
  have s2z : ∀ (g : Fin 4) (_ : ¬ g.val < 2) (z : ℝ) (_ : ∀ l : Fin (q + 1), d.e g l 0 = (B.c l).eval z)
      (_ : P g *ᵥ x = fun j : Fin q => sideZ B pr z j),
      (side2E d F g P *ᵥ x) i = (sideSign g : ℂ) * ∫ t, (t : ℂ) * conj (f 2 (t, z)) * pr (t, z) ∂mu1 r1 r2 := by
    intro g hg z he hP
    have c2 : sideC g = 2 := by unfold sideC; rw [if_neg hg]
    have last : traceE d g (F 2) (Fin.last q) i = 0 := by
      rw [traceE_z hg]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = Fin.last q
      · rw [Finset.sum_eq_zero fun l _ => by rw [hj, h2, mul_zero], mul_zero]
      · have lt : j.val < q := by
          have := j.isLt
          have : j.val ≠ q := fun e => hj (Fin.ext e)
          omega
        have z0 : d.C (Fin.last q) j = 0 := by
          rw [hC]
          exact ip_low B.hW (by rw [B.hb.natDeg]; exact lt)
        rw [z0, Complex.ofReal_zero, zero_mul]
    rw [s2, c2, hP]
    congr 1
    have h := moment_pair (μ := mu1 r1 r2) (fun j : Fin q => traceE d g (F 2) j.castSucc i)
      (fun j t => (Polynomial.X * B.W j).eval t) (fun t => pr (t, z)) (fun t => (t : ℂ) * f 2 (t, z))
      (fun l => i1 _ ((kc _).mul (sb _ cpr z)) _ _) (fun t => by
        have h := side_z B hg d z he hC (F 2) i t
        rw [Fin.sum_univ_castSucc, last, zero_mul, add_zero] at h
        exact h)
    refine h.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    simp only [map_mul, Complex.conj_ofReal]
  -- integration by parts
  have green := RectGreen.sum_green r1 r2 z1 z2 hr.le hz.le (ik k) (by simp [ik]) f fx fy sm
    (fun p h1 h2' => by
      have h := hdiv i p h1 h2'
      have d1 : deriv (fun t : ℝ => (t : ℂ) * phiF B (F 0) i (t, p.2)) p.1 = f 0 p + (p.1 : ℂ) * fx 0 p := by
        have h := ((hasDerivAt_id p.1).ofReal_comp.mul ((sm 0).dx p.1 p.2)).deriv
        refine h.trans ?_
        simp [f]
      have d2 : deriv (fun t : ℝ => phiF B (F 2) i (p.1, t)) p.2 = fy 2 p := ((sm 2).dy p.1 p.2).deriv
      rw [d1, d2] at h
      exact h)
    (fun a => s a 0) (fun a => sr a 0) (fun a => sz a 0) (fun a => s a 2) (fun a => sr a 2) (fun a => sz a 2)
    (fun a => ⟨(hs a 0).cf, (hs a 0).cr, (hs a 0).cz, (hs a 0).dr, (hs a 0).dz⟩)
    (fun a => ⟨(hs a 2).cf, (hs a 2).cr, (hs a 2).cz, (hs a 2).dr, (hs a 2).dz⟩)
    (fun a => s a 1) (fun a => cs a 1) pr prr prz ⟨hp.cf, hp.cr, hp.cz, hp.dr, hp.dz⟩
  -- integrability
  have i2 : ∀ g : ℝ × ℝ → ℂ, Continuous g → Integrable g (mu2 r1 r2 z1 z2) :=
    fun g hg => integrable_rect hg
  have cr : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) := Complex.continuous_ofReal.comp continuous_fst
  have cz : Continuous fun p : ℝ × ℝ => ((p.2 - z1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)
  have cc : ∀ g : ℝ × ℝ → ℂ, Continuous g → Continuous fun p => conj (g p) :=
    fun g hg => Complex.continuous_conj.comp hg
  have cfa : ∀ a, Continuous (f a) := fun a => (sm a).cf
  have cfx : ∀ a, Continuous (fx a) := fun a => (sm a).cx
  have cfy : ∀ a, Continuous (fy a) := fun a => (sm a).cy
  have csr : Continuous (sr 0 0) := (hs 0 0).cr
  set low : Fin 3 → ℝ × ℝ → ℂ := fun a p => conj (f a p) *
    ((p.1 : ℂ) * (1 / 2 * U a p + 1 / 2 * ((p.1 : ℂ) * s a 0 p + ((p.2 - z1 : ℝ) : ℂ) * s a 2 p))) with hlow
  set mainT : Fin 3 → ℝ × ℝ → ℂ := fun a p => conj (f a p) *
    (-(s a 0 p + (p.1 : ℂ) * sr a 0 p)
      - (![ik k * s 0 1 p - s 1 1 p, ik k * s 1 1 p + s 0 1 p, ik k * s 2 1 p] a)
      - (p.1 : ℂ) * sz a 2 p
      + (![(p.1 : ℂ) * prr p, ik k * pr p, (p.1 : ℂ) * prz p] a)) with hmainT
  set R : Fin 3 → ℝ × ℝ → ℂ := fun a p => (p.1 : ℂ) * conj (fx a p) * s a 0 p + conj (N a p) * s a 1 p
    + (p.1 : ℂ) * conj (fy a p) * s a 2 p with hR
  have clow : ∀ a, Continuous (low a) := fun a =>
    (cc _ (cfa a)).mul (cr.mul ((continuous_const.mul (cU a)).add
      (continuous_const.mul ((cr.mul (cs a 0)).add (cz.mul (cs a 2))))))
  have cmainT : ∀ a, Continuous (mainT a) := by
    intro a
    have v1 : Continuous fun p => ![ik k * s 0 1 p - s 1 1 p, ik k * s 1 1 p + s 0 1 p, ik k * s 2 1 p] a := by
      fin_cases a
      · exact (continuous_const.mul (cs 0 1)).sub (cs 1 1)
      · exact (continuous_const.mul (cs 1 1)).add (cs 0 1)
      · exact continuous_const.mul (cs 2 1)
    have v2 : Continuous fun p : ℝ × ℝ => ![(p.1 : ℂ) * prr p, ik k * pr p, (p.1 : ℂ) * prz p] a := by
      fin_cases a
      · exact cr.mul hp.cr
      · exact continuous_const.mul hp.cf
      · exact cr.mul hp.cz
    exact (cc _ (cfa a)).mul
      ((((((cs a 0).add (cr.mul (hs a 0).cr)).neg).sub v1).sub (cr.mul (hs a 2).cz)).add v2)
  have cR : ∀ a, Continuous (R a) := fun a =>
    (((cr.mul (cc _ (cfx a))).mul (cs a 0)).add ((cc _ (cN a)).mul (cs a 1))).add
      ((cr.mul (cc _ (cfy a))).mul (cs a 2))
  have rhs : (∑ a : Fin 3, ∫ p, conj (phiF B (F a) i p) *
      (-(s a 0 p + (p.1 : ℂ) * sr a 0 p) -
        (![ik k * s 0 1 p - s 1 1 p, ik k * s 1 1 p + s 0 1 p, ik k * s 2 1 p] a) -
        (p.1 : ℂ) * sz a 2 p +
        (p.1 : ℂ) * (1 / 2 * U a p + 1 / 2 * ((p.1 : ℂ) * s a 0 p + ((p.2 - z1 : ℝ) : ℂ) * s a 2 p)) +
        ![(p.1 : ℂ) * prr p, ik k * pr p, (p.1 : ℂ) * prz p] a) ∂mu2 r1 r2 z1 z2) =
      (∫ p, ∑ a, mainT a p ∂mu2 r1 r2 z1 z2) + ∑ a, ∫ p, low a p ∂mu2 r1 r2 z1 z2 := by
    rw [integral_finsetSum _ fun a _ => i2 _ (cmainT a), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_add (i2 _ (cmainT a)) (i2 _ (clow a))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hmainT, hlow, f]
    ring
  have lhs : ∀ a, (∫ p, conj (G0 a p) * s a 0 p ∂mu2 r1 r2 z1 z2) +
      (∫ p, conj (N a p) * s a 1 p ∂mu2 r1 r2 z1 z2) + (∫ p, conj (G2 a p) * s a 2 p ∂mu2 r1 r2 z1 z2) +
      1 / 2 * (∫ p, (p.1 : ℂ) * conj (f a p) * U a p ∂mu2 r1 r2 z1 z2) =
      (∫ p, R a p ∂mu2 r1 r2 z1 z2) + ∫ p, low a p ∂mu2 r1 r2 z1 z2 := by
    intro a
    have c0 : Continuous fun p => conj (G0 a p) * s a 0 p :=
      (cc _ (cr.mul ((cfx a).add ((cr.div_const 2).mul (cfa a))))).mul (cs a 0)
    have c1 : Continuous fun p => conj (N a p) * s a 1 p := (cc _ (cN a)).mul (cs a 1)
    have c2 : Continuous fun p => conj (G2 a p) * s a 2 p :=
      (cc _ (cr.mul ((cfy a).add ((cz.div_const 2).mul (cfa a))))).mul (cs a 2)
    have c3 : Continuous fun p => (p.1 : ℂ) * conj (f a p) * U a p := (cr.mul (cc _ (cfa a))).mul (cU a)
    have i0 := i2 _ c0
    have i1' := i2 _ c1
    have i2' := i2 _ c2
    have i3 := (i2 _ c3).const_mul (1 / 2)
    have i01 : Integrable (fun p => conj (G0 a p) * s a 0 p + conj (N a p) * s a 1 p) (mu2 r1 r2 z1 z2) :=
      i0.add i1'
    have i012 : Integrable (fun p => conj (G0 a p) * s a 0 p + conj (N a p) * s a 1 p +
        conj (G2 a p) * s a 2 p) (mu2 r1 r2 z1 z2) := i01.add i2'
    rw [← integral_const_mul, ← integral_add i0 i1', ← integral_add i01 i2', ← integral_add i012 i3,
      ← integral_add (i2 _ (cR a)) (i2 _ (clow a))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hG0, hG2, hR, hlow, map_mul, map_add, map_div₀, Complex.conj_ofReal, map_ofNat]
    ring
  have inner : (∫ p, ∑ a, R a p ∂mu2 r1 r2 z1 z2) = ∑ a, ∫ p, R a p ∂mu2 r1 r2 z1 z2 :=
    integral_finsetSum _ fun a _ => i2 _ (cR a)
  have split_r : ∀ r : ℝ, (∫ y, ∑ a, (r : ℂ) * conj (f a (r, y)) * s a 0 (r, y) ∂mu1 z1 z2) =
      ∑ a, ∫ y, (r : ℂ) * conj (f a (r, y)) * s a 0 (r, y) ∂mu1 z1 z2 := fun r =>
    integral_finsetSum _ fun a _ => i1 _ ((continuous_const.mul
      (Complex.continuous_conj.comp (st _ (cfa a) r))).mul (st _ (cs a 0) r)) _ _
  have split_z : ∀ z : ℝ, (∫ t, ∑ a, (t : ℂ) * conj (f a (t, z)) * s a 2 (t, z) ∂mu1 r1 r2) =
      ∑ a, ∫ t, (t : ℂ) * conj (f a (t, z)) * s a 2 (t, z) ∂mu1 r1 r2 := fun z =>
    integral_finsetSum _ fun a _ => i1 _ ((Complex.continuous_ofReal.mul
      (Complex.continuous_conj.comp (sb _ (cfa a) z))).mul (sb _ (cs a 2) z)) _ _
  change (∫ p, ∑ a, mainT a p ∂mu2 r1 r2 z1 z2) = (∫ p, ∑ a, R a p ∂mu2 r1 r2 z1 z2)
      - (∫ y, ∑ a, (r2 : ℂ) * conj (f a (r2, y)) * s a 0 (r2, y) ∂mu1 z1 z2)
      + (∫ y, ∑ a, (r1 : ℂ) * conj (f a (r1, y)) * s a 0 (r1, y) ∂mu1 z1 z2)
      - (∫ t, ∑ a, (t : ℂ) * conj (f a (t, z2)) * s a 2 (t, z2) ∂mu1 r1 r2)
      + (∫ t, ∑ a, (t : ℂ) * conj (f a (t, z1)) * s a 2 (t, z1) ∂mu1 r1 r2)
      + (∫ y, (r2 : ℂ) * conj (f 0 (r2, y)) * pr (r2, y) ∂mu1 z1 z2)
      - (∫ y, (r1 : ℂ) * conj (f 0 (r1, y)) * pr (r1, y) ∂mu1 z1 z2)
      + (∫ t, (t : ℂ) * conj (f 2 (t, z2)) * pr (t, z2) ∂mu1 r1 r2)
      - (∫ t, (t : ℂ) * conj (f 2 (t, z1)) * pr (t, z1) ∂mu1 r1 r2) at green
  rw [inner, split_r, split_r, split_z, split_z] at green
  have total := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => lhs a
  -- the sides of the program
  have sg0 : (sideSign 0 : ℂ) = -1 := by
    rw [show sideSign 0 = -1 by decide]; simp
  have sg1 : (sideSign 1 : ℂ) = 1 := by
    rw [show sideSign 1 = 1 by decide]; simp
  have sg2 : (sideSign 2 : ℂ) = -1 := by
    rw [show sideSign 2 = -1 by decide]; simp
  have sg3 : (sideSign 3 : ℂ) = 1 := by
    rw [show sideSign 3 = 1 by decide]; simp
  have a1 := s1r 1 (by decide) r2 e1 hF1
  have b1 := s2r 1 (by decide) r2 e1 hP1
  have a2 := s1z 2 (by decide) z1 e2 hF2
  have b2 := s2z 2 (by decide) z1 e2 hP2
  have a3 := s1z 3 (by decide) z2 e3 hF3
  have b3 := s2z 3 (by decide) z2 e3 hP3
  rw [sg1, one_mul] at a1 b1
  rw [sg2, neg_one_mul] at a2 b2
  rw [sg3, one_mul] at a3 b3
  rw [rhs, green]
  unfold y0E
  by_cases ax : axis = false
  · have a0 := s1r 0 (by decide) r1 e0 (hF0 ax)
    have b0 := s2r 0 (by decide) r1 e0 (hP0 ax)
    rw [sg0, neg_one_mul] at a0 b0
    have sd : sides axis = [0, 1, 2, 3] := by rw [ax]; rfl
    rw [sd]
    simp only [List.foldl, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [a0, b0, a1, b1, a2, b2, a3, b3, main, vel]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total ⊢
    linear_combination total
  · replace ax : axis = true := by simpa using ax
    have r10 : r1 = 0 := B.on_axis ax
    have z0 : (∑ a, ∫ y, (r1 : ℂ) * conj (f a (r1, y)) * s a 0 (r1, y) ∂mu1 z1 z2) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [r10]
    have z0' : (∫ y, (r1 : ℂ) * conj (f 0 (r1, y)) * pr (r1, y) ∂mu1 z1 z2) = 0 := by simp [r10]
    have sd : sides axis = [1, 2, 3] := by rw [ax]; rfl
    rw [sd]
    simp only [List.foldl, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [a1, b1, a2, b2, a3, b3, main, vel, z0, z0']
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total ⊢
    linear_combination total

/-- The hypotheses on the test fields can hold together: one test field, `φ_2` constant. -/
example : ∃ (B : Bases 0 1 0 1 true) (F : Fin 3 → Matrix (Fin ((2 + 1) * (2 + 1))) (Fin 1) ℂ),
    Sizes 4 2 ∧ F 2 ≠ 0 ∧ (∀ j i, F 0 (finProdFinEquiv (j, Fin.last 2)) i = 0) ∧
      (∀ l i, F 2 (finProdFinEquiv (Fin.last 2, l)) i = 0) := by
  obtain ⟨B⟩ := Bases.exists_ (r1 := 0) (r2 := 1) (z1 := 0) (z2 := 1) (axis := true) one_pos one_pos
    (fun _ => rfl) (fun h => by cases h)
  refine ⟨B, ![0, 0, Matrix.of fun r _ => if r = finProdFinEquiv (0, 0) then 1 else 0], ⟨le_rfl, le_rfl⟩,
    fun h => ?_, fun j i => by simp, fun l i => ?_⟩
  · have := congrFun (congrFun h (finProdFinEquiv (0, 0))) 0
    simp at this
  · change (if finProdFinEquiv (Fin.last 2, l) = finProdFinEquiv (0, 0) then (1 : ℂ) else 0) = 0
    rw [if_neg]
    intro h
    have e : (Fin.last 2 : Fin (2 + 1)) = 0 := congrArg Prod.fst (finProdFinEquiv.injective h)
    exact absurd e (by decide)

end cells.cell_geometry

#print axioms cells.cell_geometry.CellGeometry._own_rows.pairing_y0
