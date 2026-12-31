import Audit.Common.CellForm.ProofModelErrorsAux

/-!
# Step 11 of `Common/CellForm.md`: the true profile in place of its model (`model_errors`)

The two differences `δ = d¹ + d²` of (H4) are treated one after the other.

* `d¹` (short part): the inequality holds at each point; then Parseval.
* `d²` (long part, harmonics `|n′| > 2N`): Parseval on the pairing of `d²·X` with the other factor. No projection
  of the field is built: the sum over the labels is cut at `|n| ≤ N`.
-/

namespace Common.CellForm.ModelErr

open MeasureTheory Set Matrix Finset UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

/-! ## The potential with one difference -/

lemma L1_bound {S : Mat} {e : ℝ} (h : opNorm S ≤ e) (v : Vec) : ‖Matrix.toEuclideanLin S v‖ ≤ e * ‖v‖ :=
  (norm_mulVec_le S v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma two_kappa : 3 / √2 = 2 * κ9 := by
  have h : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h2 : √2 ≠ 0 := by positivity
  rw [κ9, h]
  field_simp

lemma L2_bound {G : Mat} {e : ℝ} (h : opNorm G ≤ e) (v : Vec) : ‖Lpot G v‖ ≤ 2 * κ9 * e * ‖v‖ := by
  refine (norm_Lpot_le G v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [two_kappa]
  exact mul_le_mul_of_nonneg_left h (by unfold κ9; positivity)

lemma L3_bound {G : Mat} {e : ℝ} (h : opNorm G ≤ e) (s : Fam) : ‖LpotTL G s‖ ≤ 2 * κ9 * e * ‖s‖ := by
  refine (norm_LpotT_le G s).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [two_kappa]
  exact mul_le_mul_of_nonneg_left h (by unfold κ9; positivity)

lemma potDens_rep (S G : Mat) (sA : Fam) (vA : Vec) (sB : Fam) (vB : Vec) :
    potDens S G sA vA sB vB
      = -⟪LinearMap.adjoint (Matrix.toEuclideanLin S) (curl sA), curl sB⟫_ℂ
        + (1 / 2 : ℂ) * ⟪LinearMap.adjoint (Lpot G) sA, vB⟫_ℂ
        + (1 / 2 : ℂ) * ⟪LinearMap.adjoint (LpotTL G) vA, sB⟫_ℂ := by
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
  rfl

lemma potDens_add (S S' G G' : Mat) (sA : Fam) (vA : Vec) (sB : Fam) (vB : Vec) :
    potDens (S + S') (G + G') sA vA sB vB = potDens S G sA vA sB vB + potDens S' G' sA vA sB vB := by
  have h : LpotT (G + G') sB = LpotT G sB + LpotT G' sB := by
    show LpotTL (G + G') sB = LpotTL G sB + LpotTL G' sB
    rw [map_add, LinearMap.add_apply]
  unfold potDens
  rw [h, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, inner_add_right, inner_add_right,
    inner_add_right]
  ring

section Field

variable {A : Set Pos}

/-- `(L D)* f` is square-integrable if `L D` is bounded. -/
lemma adj_memLp {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (L : Mat →ₗ[ℂ] V →ₗ[ℂ] W)
    {D : Pos × Ang → Mat} (hD : AEStronglyMeasurable D (muT A)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ᵐ p ∂muT A, ∀ v, ‖L (D p) v‖ ≤ K * ‖v‖) {f : Pos × Ang → W} (hf : MemLp f 2 (muT A)) :
    MemLp (fun p => LinearMap.adjoint (L (D p)) (f p)) 2 (muT A) ∧
      ∫ p, ‖LinearMap.adjoint (L (D p)) (f p)‖ ^ 2 ∂muT A ≤ K ^ 2 * ∫ p, ‖f p‖ ^ 2 ∂muT A := by
  have hm : AEStronglyMeasurable (fun p => LinearMap.adjoint (L (D p)) (f p)) (muT A) := by
    have h := (continuous_adjoint_apply L).comp_aestronglyMeasurable (hD.prodMk hf.1)
    exact h
  have h : ∀ᵐ p ∂muT A, ‖LinearMap.adjoint (L (D p)) (f p)‖ ≤ K * ‖f p‖ :=
    hb.mono fun p hp => norm_adjoint_le _ hK hp _
  have m := MemLp.of_le_mul hf hm h
  refine ⟨m, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae (Pars.integrable_normSq m) ((Pars.integrable_normSq hf).const_mul _) ?_
  filter_upwards [h] with p hp
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hp 2

variable {DS DG : Pos × Ang → Mat} {eS eG : ℝ} {sA sB : Pos × Ang → Fam} {vA vB : Pos × Ang → Vec}

/-- The integral of the potential with bounded `S`, `G`: it exists, and it is three pairings. -/
lemma pot_rep (hS : AEStronglyMeasurable DS (muT A)) (hG : AEStronglyMeasurable DG (muT A)) (heS : 0 ≤ eS)
    (heG : 0 ≤ eG) (bS : ∀ᵐ p ∂muT A, opNorm (DS p) ≤ eS) (bG : ∀ᵐ p ∂muT A, opNorm (DG p) ≤ eG)
    (h1 : MemLp sA 2 (muT A)) (h2 : MemLp vA 2 (muT A)) (h3 : MemLp sB 2 (muT A)) (h4 : MemLp vB 2 (muT A)) :
    Integrable (fun p => potDens (DS p) (DG p) (sA p) (vA p) (sB p) (vB p)) (muT A) ∧
      ∫ p, (potDens (DS p) (DG p) (sA p) (vA p) (sB p) (vB p)).re ∂muT A
        = -(∫ p, ⟪LinearMap.adjoint (Matrix.toEuclideanLin (DS p)) (curl (sA p)), curl (sB p)⟫_ℂ ∂muT A).re
          + 1 / 2 * (∫ p, ⟪LinearMap.adjoint (Lpot (DG p)) (sA p), vB p⟫_ℂ ∂muT A).re
          + 1 / 2 * (∫ p, ⟪LinearMap.adjoint (LpotTL (DG p)) (vA p), sB p⟫_ℂ ∂muT A).re := by
  have hk : 0 ≤ 2 * κ9 * eG := by unfold κ9; positivity
  have m1 := (adj_memLp (A := A) (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin 3) (n := Fin 3)).toLinearMap hS heS
    (bS.mono fun p hp v => L1_bound hp v) (Pars.memLp_lin curl h1)).1
  have m2 := (adj_memLp (A := A) Lpot hG hk (bG.mono fun p hp v => L2_bound hp v) h1).1
  have m3 := (adj_memLp (A := A) LpotTL hG hk (bG.mono fun p hp v => L3_bound hp v) h2).1
  simp only [LinearEquiv.coe_coe] at m1
  have i1 := Proj.integrable_inner m1 (Pars.memLp_lin curl h3)
  have i2 := Proj.integrable_inner m2 h4
  have i3 := Proj.integrable_inner m3 h3
  have j1 : Integrable (fun p => -⟪LinearMap.adjoint (Matrix.toEuclideanLin (DS p)) (curl (sA p)),
      curl (sB p)⟫_ℂ) (muT A) := i1.neg
  have j2 : Integrable (fun p => (1 / 2 : ℂ) * ⟪LinearMap.adjoint (Lpot (DG p)) (sA p), vB p⟫_ℂ) (muT A) :=
    i2.const_mul _
  have j3 : Integrable (fun p => (1 / 2 : ℂ) * ⟪LinearMap.adjoint (LpotTL (DG p)) (vA p), sB p⟫_ℂ) (muT A) :=
    i3.const_mul _
  have j12 : Integrable (fun p => -⟪LinearMap.adjoint (Matrix.toEuclideanLin (DS p)) (curl (sA p)),
      curl (sB p)⟫_ℂ + (1 / 2 : ℂ) * ⟪LinearMap.adjoint (Lpot (DG p)) (sA p), vB p⟫_ℂ) (muT A) := j1.add j2
  have e : (fun p => potDens (DS p) (DG p) (sA p) (vA p) (sB p) (vB p))
      = fun p => -⟪LinearMap.adjoint (Matrix.toEuclideanLin (DS p)) (curl (sA p)), curl (sB p)⟫_ℂ
          + (1 / 2 : ℂ) * ⟪LinearMap.adjoint (Lpot (DG p)) (sA p), vB p⟫_ℂ
          + (1 / 2 : ℂ) * ⟪LinearMap.adjoint (LpotTL (DG p)) (vA p), sB p⟫_ℂ :=
    funext fun p => potDens_rep _ _ _ _ _ _
  have j : Integrable (fun p => potDens (DS p) (DG p) (sA p) (vA p) (sB p) (vB p)) (muT A) := by
    rw [e]; exact j12.add j3
  refine ⟨j, ?_⟩
  have r : ∫ p, (potDens (DS p) (DG p) (sA p) (vA p) (sB p) (vB p)).re ∂muT A
      = (∫ p, potDens (DS p) (DG p) (sA p) (vA p) (sB p) (vB p) ∂muT A).re := integral_re j
  have h12 : ∀ a : ℂ, ((1 / 2 : ℂ) * a).re = 1 / 2 * a.re := fun a => by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [r, e, integral_add j12 j3, integral_add j1 j2, integral_neg, integral_const_mul, integral_const_mul,
    Complex.add_re, Complex.add_re, Complex.neg_re, h12, h12]

omit A in
/-- The size of the potential at one point. -/
lemma potDens_re_ge {S G : Mat} {eS eG : ℝ} (heS : 0 ≤ eS) (heG : 0 ≤ eG) (hS : opNorm S ≤ eS)
    (hG : opNorm G ≤ eG) (sA : Fam) (vA : Vec) (sB : Fam) (vB : Vec) :
    -(eS * (‖curl sA‖ * ‖curl sB‖) + κ9 * eG * (‖sA‖ * ‖vB‖ + ‖vA‖ * ‖sB‖))
      ≤ (potDens S G sA vA sB vB).re := by
  have hk : 0 ≤ 2 * κ9 * eG := by unfold κ9; positivity
  have b1 := norm_adjoint_le (Matrix.toEuclideanLin S) heS (L1_bound hS) (curl sA)
  have b2 := norm_adjoint_le (Lpot G) hk (L2_bound hG) sA
  have b3 := norm_adjoint_le (LpotTL G) hk (L3_bound hG) vA
  have c : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) (M : ℝ), ‖x‖ ≤ M →
      |(⟪x, y⟫_ℂ).re| ≤ M * ‖y‖ := fun x y M h =>
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  have c1 := (abs_le.1 (c _ (curl sB) _ b1)).2
  have c2 := (abs_le.1 (c _ vB _ b2)).1
  have c3 := (abs_le.1 (c _ sB _ b3)).1
  have h12 : ∀ a : ℂ, ((1 / 2 : ℂ) * a).re = 1 / 2 * a.re := fun a => by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [potDens_rep, Complex.add_re, Complex.add_re, Complex.neg_re, h12, h12]
  nlinarith [c1, c2, c3]

end Field

/-! ## Young at one point -/

lemma young_g {g t : ℝ} (hg : 0 ≤ g) (ht : g ≠ 0 → 0 < t) (a b : ℝ) :
    g * (2 * (a * b)) ≤ g * (t * a ^ 2 + b ^ 2 / t) := by
  rcases eq_or_ne g 0 with h | h
  · simp [h]
  have tp := ht h
  refine mul_le_mul_of_nonneg_left ?_ hg
  have e : t * a ^ 2 + b ^ 2 / t - 2 * (a * b) = (t * a - b) ^ 2 / t := by
    field_simp
    ring
  have : 0 ≤ (t * a - b) ^ 2 / t := by positivity
  linarith

lemma short_point {eS g L ℓ x y s s' v v' : ℝ} (heS : 0 ≤ eS) (hg : 0 ≤ g) (hL : g ≠ 0 → 0 < L)
    (hℓ : 0 < ℓ) :
    (eS * (x * x) + g * (s * v + v * s)) + 2 * (eS * (x * y) + g * (s * v' + v * s'))
      ≤ eS * (2 * x ^ 2 + y ^ 2) + g * ((L + ℓ) * s ^ 2 + 2 / L * v ^ 2 + L * s' ^ 2 + 1 / ℓ * v' ^ 2) := by
  have h1 := young_g hg hL s v
  have h2 := young_g hg (fun _ => hℓ) s v'
  have h3 := young_g hg hL s' v
  have h4 : eS * (2 * (x * y)) ≤ eS * (x ^ 2 + y ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x - y)]) heS
  have e : g * ((L + ℓ) * s ^ 2 + 2 / L * v ^ 2 + L * s' ^ 2 + 1 / ℓ * v' ^ 2)
      = g * (L * s ^ 2 + v ^ 2 / L) + g * (ℓ * s ^ 2 + v' ^ 2 / ℓ) + g * (L * s' ^ 2 + v ^ 2 / L) := by
    ring
  rw [e]
  nlinarith

/-! ## The rows -/

lemma row_point {f w v W O : Vec} {eW eO t : ℝ} (hW : ‖W‖ ≤ eW) (hO : ‖O‖ ≤ eO) (ht0 : 0 ≤ t)
    (ht : eW ≠ 0 ∨ eO ≠ 0 → 0 < t) :
    |2 * (⟪f, vcross w W + vcross O v⟫_ℂ).re|
      ≤ 1 / t * ‖f‖ ^ 2 + 2 * t * (eW ^ 2 * ‖w‖ ^ 2 + eO ^ 2 * ‖v‖ ^ 2) := by
  have hb : ‖vcross w W + vcross O v‖ ≤ eW * ‖w‖ + eO * ‖v‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [mul_comm eW]
      exact (norm_vcross_le _ _).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _))
    · exact (norm_vcross_le _ _).trans (mul_le_mul_of_nonneg_right hO (norm_nonneg _))
  have h1 : |2 * (⟪f, vcross w W + vcross O v⟫_ℂ).re| ≤ 2 * (‖f‖ * (eW * ‖w‖ + eO * ‖v‖)) := by
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))) zero_le_two
  refine h1.trans ?_
  by_cases h : eW = 0 ∧ eO = 0
  · rw [h.1, h.2]
    have : (0 : ℝ) ≤ 1 / t * ‖f‖ ^ 2 := by positivity
    simpa using this
  have tp : 0 < t := ht (not_and_or.1 h)
  have y := young_g (g := 1) (t := 1 / t) zero_le_one (fun _ => by positivity) ‖f‖ (eW * ‖w‖ + eO * ‖v‖)
  have e : (eW * ‖w‖ + eO * ‖v‖) ^ 2 / (1 / t) = t * (eW * ‖w‖ + eO * ‖v‖) ^ 2 := by
    field_simp
  rw [one_mul, one_mul, e] at y
  have z : (eW * ‖w‖ + eO * ‖v‖) ^ 2 ≤ 2 * (eW ^ 2 * ‖w‖ ^ 2 + eO ^ 2 * ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg (eW * ‖w‖ - eO * ‖v‖)]
  nlinarith [mul_le_mul_of_nonneg_left z tp.le]

section Rows

variable {A : Set Pos} {W O : Pos × Ang → Vec} {Φ w v : Pos × Ang → Vec} {eW eO : ℝ}

lemma cross_memLp (hW : AEStronglyMeasurable W (muT A)) (hO : AEStronglyMeasurable O (muT A))
    (bW : ∀ᵐ p ∂muT A, ‖W p‖ ≤ eW) (bO : ∀ᵐ p ∂muT A, ‖O p‖ ≤ eO) (hw : MemLp w 2 (muT A))
    (hv : MemLp v 2 (muT A)) :
    MemLp (fun p => vcross (w p) (W p)) 2 (muT A) ∧ MemLp (fun p => vcross (O p) (v p)) 2 (muT A) := by
  constructor
  · have hm : AEStronglyMeasurable (fun p => vcross (w p) (W p)) (muT A) := by
      have h := continuous_vcross.comp_aestronglyMeasurable (hw.1.prodMk hW)
      exact h
    refine MemLp.of_le_mul (c := eW) hw hm ?_
    filter_upwards [bW] with p hp
    rw [mul_comm eW]
    exact (norm_vcross_le _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  · have hm : AEStronglyMeasurable (fun p => vcross (O p) (v p)) (muT A) := by
      have h := continuous_vcross.comp_aestronglyMeasurable (hO.prodMk hv.1)
      exact h
    refine MemLp.of_le_mul (c := eO) hv hm ?_
    filter_upwards [bO] with p hp
    exact (norm_vcross_le _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

/-- The rows against a bounded difference, at each point. -/
lemma rows_short (hW : AEStronglyMeasurable W (muT A)) (hO : AEStronglyMeasurable O (muT A))
    (bW : ∀ᵐ p ∂muT A, ‖W p‖ ≤ eW) (bO : ∀ᵐ p ∂muT A, ‖O p‖ ≤ eO) (hΦ : MemLp Φ 2 (muT A))
    (hw : MemLp w 2 (muT A)) (hv : MemLp v 2 (muT A)) {t : ℝ} (ht0 : 0 ≤ t) (ht : eW ≠ 0 ∨ eO ≠ 0 → 0 < t) :
    -(1 / t * (∫ p, ‖Φ p‖ ^ 2 ∂muT A)
        + 2 * t * (eW ^ 2 * (∫ p, ‖w p‖ ^ 2 ∂muT A) + eO ^ 2 * (∫ p, ‖v p‖ ^ 2 ∂muT A)))
      ≤ 2 * (∫ p, ⟪Φ p, vcross (w p) (W p) + vcross (O p) (v p)⟫_ℂ ∂muT A).re := by
  obtain ⟨m1, m2⟩ := cross_memLp hW hO bW bO hw hv
  have i : Integrable (fun p => ⟪Φ p, vcross (w p) (W p) + vcross (O p) (v p)⟫_ℂ) (muT A) :=
    Proj.integrable_inner hΦ (m1.add m2)
  have r : ∫ p, (⟪Φ p, vcross (w p) (W p) + vcross (O p) (v p)⟫_ℂ).re ∂muT A
      = (∫ p, ⟪Φ p, vcross (w p) (W p) + vcross (O p) (v p)⟫_ℂ ∂muT A).re := integral_re i
  rw [← r, ← integral_const_mul (2 : ℝ)]
  have iΦ := (Pars.integrable_normSq hΦ).const_mul (1 / t)
  have iw := (Pars.integrable_normSq hw).const_mul (eW ^ 2)
  have iv := (Pars.integrable_normSq hv).const_mul (eO ^ 2)
  have iwv : Integrable (fun p => eW ^ 2 * ‖w p‖ ^ 2 + eO ^ 2 * ‖v p‖ ^ 2) (muT A) := iw.add iv
  have iwv' := iwv.const_mul (2 * t)
  have iall : Integrable (fun p => 1 / t * ‖Φ p‖ ^ 2 + 2 * t * (eW ^ 2 * ‖w p‖ ^ 2 + eO ^ 2 * ‖v p‖ ^ 2))
      (muT A) := iΦ.add iwv'
  have e : ∫ p, (1 / t * ‖Φ p‖ ^ 2 + 2 * t * (eW ^ 2 * ‖w p‖ ^ 2 + eO ^ 2 * ‖v p‖ ^ 2)) ∂muT A
      = 1 / t * (∫ p, ‖Φ p‖ ^ 2 ∂muT A)
        + 2 * t * (eW ^ 2 * (∫ p, ‖w p‖ ^ 2 ∂muT A) + eO ^ 2 * (∫ p, ‖v p‖ ^ 2 ∂muT A)) := by
    rw [integral_add iΦ iwv', integral_const_mul, integral_const_mul, integral_add iw iv, integral_const_mul,
      integral_const_mul]
  rw [← e, ← integral_neg]
  have ire : Integrable (fun p => (⟪Φ p, vcross (w p) (W p) + vcross (O p) (v p)⟫_ℂ).re) (muT A) := i.re
  have ineg : Integrable (fun p => -(1 / t * ‖Φ p‖ ^ 2
      + 2 * t * (eW ^ 2 * ‖w p‖ ^ 2 + eO ^ 2 * ‖v p‖ ^ 2))) (muT A) := iall.neg
  refine integral_mono_ae ineg (ire.const_mul 2) ?_
  filter_upwards [bW, bO] with p hp hq
  exact (abs_le.1 (row_point hp hq ht0 ht)).1

end Rows

/-! ## The long part of the potential -/

section Long

variable {A : Set Pos} [IsFiniteMeasure (muT A)]

/-- `∫_A |ω_ι|²`. -/
def qω (A : Set Pos) (s : Pos × Ang → Fam) (ι : Label) : ℝ := ∫ x, ‖curl (hat s ι x)‖ ^ 2 ∂muA A

omit [IsFiniteMeasure (muT A)] in
lemma qq_curl {s : Pos × Ang → Fam} (hs : MemLp s 2 (muT A)) (ι : Label) :
    qq A (fun p => curl (s p)) ι = qω A s ι := by
  refine integral_congr_ae ?_
  filter_upwards [Pars.ae_hat_lin curl hs] with x hx
  rw [hx]

omit [IsFiniteMeasure (muT A)] in
lemma normSq_trig {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (s : Finset Label) (b : Label → Pos → E) (hb : ∀ j ∈ s, MemLp (b j) 2 (muA A)) :
    ∫ p, ‖trig s b p‖ ^ 2 ∂muT A = ∑ j ∈ s, ∫ x, ‖b j x‖ ^ 2 ∂muA A := by
  have h := Pars.integral_weight_normSq_trig (Pars.BddFun.const (A := A) 1) s b hb
  simpa only [one_mul] using h

omit [IsFiniteMeasure (muT A)] in
lemma normSq_curl_trig (s : Finset Label) (a : Label → Pos → Fam) (ha : ∀ j ∈ s, MemLp (a j) 2 (muA A)) :
    ∫ p, ‖curl (trig s a p)‖ ^ 2 ∂muT A = ∑ j ∈ s, ∫ x, ‖curl (a j x)‖ ^ 2 ∂muA A := by
  have h := normSq_trig (A := A) s (fun j x => curl (a j x)) fun j hj => Pars.memLp_lin curl (ha j hj)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) h
  show ‖curl (trig s a p)‖ ^ 2 = _
  rw [Pars.lin_trig]

omit [IsFiniteMeasure (muT A)] in
lemma trig_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset Label) (n : ℕ)
    (b : Label → Pos → E) (p : Pos × Ang) :
    trig s b p = trig (s.filter fun j => |j.1| ≤ (n : ℤ)) b p + trig (s.filter fun j => ¬|j.1| ≤ (n : ℤ)) b p :=
  (Finset.sum_filter_add_sum_filter_not s _ _).symm

/-- The two parts of `Σ_j fl j · q j`. -/
lemma sum_split (s : Finset Label) (n : ℕ) (β : ℝ) (fl q : Label → ℝ)
    (hfl : ∀ ι, fl ι = if (n : ℤ) < |ι.1| then 1 + 1 / β else β) :
    β * (∑ j ∈ s.filter (fun j => |j.1| ≤ (n : ℤ)), q j)
      + (1 + 1 / β) * (∑ j ∈ s.filter (fun j => ¬|j.1| ≤ (n : ℤ)), q j) = ∑ j ∈ s, fl j * q j := by
  rw [Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not s (fun j => |j.1| ≤ (n : ℤ)) (fun j => fl j * q j)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [hfl, if_neg (not_lt.2 (Finset.mem_filter.1 hj).2)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [hfl, if_pos (not_le.1 (Finset.mem_filter.1 hj).2)]

/-- One of the three pairings of the long part: `h = (L D)*(family)`. -/
lemma long_term {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (L : Mat →ₗ[ℂ] V →ₗ[ℂ] W)
    {D : Pos × Ang → Mat} (hD : AEStronglyMeasurable D (muT A))
    (hDe : ∀ i k, MemLp (fun p => D p i k) 2 (muT A)) (n : ℕ)
    (hsup : ∀ a : Label, |a.1| ≤ 2 * (n : ℤ) → ∀ᵐ x ∂muA A, ∀ i k, hat (fun p => D p i k) a x = 0)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᵐ p ∂muT A, ∀ v, ‖L (D p) v‖ ≤ K * ‖v‖)
    (s0 : Finset Label) (b : Label → Pos → W) (hbm : ∀ j ∈ s0, MemLp (b j) 2 (muA A))
    {r : Pos × Ang → V} (hr : MemLp r 2 (muT A))
    {β s : ℝ} (hβ0 : 0 ≤ β) (hβ : K ≠ 0 → 0 < β) (hs : K ≠ 0 → 0 < s)
    (fl : Label → ℝ) (hfl : ∀ ι, fl ι = if (n : ℤ) < |ι.1| then 1 + 1 / β else β) :
    |(∫ p, ⟪LinearMap.adjoint (L (D p)) (trig s0 b p), r p⟫_ℂ ∂muT A).re|
      ≤ K / 2 * (s * (∑ j ∈ s0, fl j * ∫ x, ‖b j x‖ ^ 2 ∂muA A) + 1 / s * ∑' ι, fl ι * qq A r ι) := by
  set s1 := s0.filter fun j => |j.1| ≤ (n : ℤ) with hs1
  set s2 := s0.filter fun j => ¬|j.1| ≤ (n : ℤ) with hs2
  have b1 : ∀ j ∈ s1, MemLp (b j) 2 (muA A) := fun j hj => hbm j (Finset.mem_filter.1 hj).1
  have b2 : ∀ j ∈ s2, MemLp (b j) 2 (muA A) := fun j hj => hbm j (Finset.mem_filter.1 hj).1
  obtain ⟨m1, n1⟩ := adj_memLp L hD hK hb (Pars.memLp_trig s1 b b1)
  obtain ⟨m2, n2⟩ := adj_memLp L hD hK hb (Pars.memLp_trig s2 b b2)
  rw [normSq_trig s1 b b1] at n1
  rw [normSq_trig s2 b b2] at n2
  have h0 : ∀ ι : Label, |ι.1| ≤ (n : ℤ) →
      hat (fun p => LinearMap.adjoint (L (D p)) (trig s1 b p)) ι =ᵐ[muA A] 0 := by
    intro ι hι
    have : CompleteSpace V := FiniteDimensional.complete ℂ V
    have e : (fun p => LinearMap.adjoint (L (D p)) (trig s1 b p))
        = fun p => ∑ i : Fin 3 × Fin 3, conj (D p i.1 i.2)
            • LinearMap.adjoint (L (Matrix.single i.1 i.2 1)) (trig s1 b p) :=
      funext fun p => adjoint_expand L (D p) _
    rw [e]
    refine hat_zero_of_far (fun (i : Fin 3 × Fin 3) p => D p i.1 i.2) (fun i => hDe i.1 i.2) n ?_
      (fun i => LinearMap.adjoint (L (Matrix.single i.1 i.2 1))) s1
      (fun j hj => (Finset.mem_filter.1 hj).2) b ι hι
    intro a ha
    exact (hsup a ha).mono fun x hx i => hx i.1 i.2
  have e : (∫ p, ⟪LinearMap.adjoint (L (D p)) (trig s0 b p), r p⟫_ℂ ∂muT A).re
      = (∫ p, ⟪LinearMap.adjoint (L (D p)) (trig s1 b p), r p⟫_ℂ ∂muT A).re
        + (∫ p, ⟪LinearMap.adjoint (L (D p)) (trig s2 b p), r p⟫_ℂ ∂muT A).re := by
    rw [← Complex.add_re, ← integral_add (Proj.integrable_inner m1 hr) (Proj.integrable_inner m2 hr)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show ⟪LinearMap.adjoint (L (D p)) (trig s0 b p), r p⟫_ℂ = _
    rw [trig_split s0 n b p, map_add, inner_add_left]
  rw [e]
  refine (long_pair m1 m2 hr n h0 hK hβ0 hβ hs n1 n2 fl hfl).trans (le_of_eq ?_)
  rw [sum_split s0 n β fl _ hfl]

end Long

end

end Common.CellForm.ModelErr
