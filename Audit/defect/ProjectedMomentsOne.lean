import Audit.defect.ProjectedMomentsTable

/-!
# `defect/projected.py`, `piece_moments`: one node of the rule

Page: `projected.md`, `piece_moments`, *Why*, steps 1 to 7. The last lemma, `node_step`, is the whole error of one node.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd4a Common Real

namespace defect.projected

open Pieces Bound

namespace piece_moments

/-- The bound of the real factor at one node, without `sin θ`. -/
noncomputable def BY {Dt Dx q} (I : Input Dt Dx q) (G : Frame) (T ℓ : ℝ) (a b : ℕ) (ωu ωv : ℝ) : ℝ :=
  (√(2 * a + 1) * (10067 / 10000)) * (√(2 * b + 1) * (10067 / 10000)) *
    (I.L0.val * I.L0.val * ((1 + 2 / 10 ^ 5) * T) *
      ((1 + 51 / 10 ^ 5) * ℓ / 2 * ((I.θ1.val - I.θ0.val) / 2) * ωv) * ωu / √((G.ρ1 - G.ρ0) * (G.z1 - G.z0)))

lemma far_size {Dt Dx q W Nu Nv : ℕ} {I : Input Dt Dx q} {G : Frame} {Rb : Float64Val} (H : Held I G Rb W Nu Nv) :
    1 ≤ G.far ∧ G.far ≤ 84853 ∧ (G.ρ1 - G.ρ0) / 2 ≤ G.far / 2 ∧ (G.z1 - G.z0) / 2 ≤ G.far / 2 ∧
      (G.ρ0 + G.ρ1) / 2 ≤ G.far ∧ (G.z0 + G.z1) / 2 ≤ G.far := by
  have r0 := H.base.ρ0_nonneg
  have z0 := H.base.z0_nonneg
  have r1 := H.base.ρ1_le
  have z1 := H.base.z1_le
  obtain ⟨s1, s2⟩ := H.sides
  have a : G.ρ1 ≤ G.far := by
    unfold Frame.far rpbFar
    exact le_sqrt_of_sq_le (by linarith [sq_nonneg G.z1])
  have b : G.z1 ≤ G.far := by
    unfold Frame.far rpbFar
    exact le_sqrt_of_sq_le (by linarith [sq_nonneg G.ρ1])
  have c : G.far ≤ 84853 := by
    unfold Frame.far rpbFar
    refine (sqrt_le_left (by norm_num)).2 ?_
    have := pow_le_pow_left₀ (by linarith) r1 2
    have := pow_le_pow_left₀ (by linarith) z1 2
    linarith
  exact ⟨by linarith, c, by linarith, by linarith, by linarith, by linarith⟩

/-- Line 694: the stored angle of a node. -/
noncomputable def angle (M : ArithModel) {Dt Dx q} (I : Input Dt Dx q) (xv : Float64Val) : Float64Val :=
  M.add_rn (centre_half M I.θ0 I.θ1).1 (M.mul_rn (centre_half M I.θ0 I.θ1).2 xv)

/-- What *Step 1* gives. -/
structure AngleOut (M : ArithModel) {Dt Dx q} (I : Input Dt Dx q) (xv sn cs : Float64Val) (θ : ℝ) : Prop where
  half : (centre_half M I.θ0 I.θ1).2.IsFin ∧
    |(centre_half M I.θ0 I.θ1).2.val - (I.θ1.val - I.θ0.val) / 2| ≤ u * ((I.θ1.val - I.θ0.val) / 2)
  err : |(angle M I xv).val - θ| ≤ 63 / 10 * u
  lo : I.θ0.val ≤ θ
  hi : θ ≤ I.θ1.val
  pos : 0 ≤ I.θ0.val
  top : I.θ1.val < π / 2
  s0 : 0 ≤ sin θ
  c0 : 0 ≤ cos θ
  snf : sn.IsFin
  csf : cs.IsFin
  sne : |sn.val - sin (angle M I xv).val| ≤ 5 * u * |sin (angle M I xv).val| + etaMin
  cse : |cs.val - cos (angle M I xv).val| ≤ 5 * u * |cos (angle M I xv).val| + etaMin
  esn : |sn.val - sin θ| ≤ 1131 / 100 * u
  ecs : |cs.val - cos θ| ≤ 1131 / 100 * u
  sn2 : |sn.val| ≤ 1001 / 1000
  cs2 : |cs.val| ≤ 1001 / 1000

lemma node_angle (M : ArithModel) {Dt Dx q W Nu Nv : ℕ} {I : Input Dt Dx q} {G : Frame} {Rb : Float64Val}
    (H : Held I G Rb W Nu Nv) {xv wv : Float64Val} {η ωv : ℝ} (V : Stored xv wv η ωv) {sn cs : Float64Val}
    (hsn : sn ∈ Lib.approx True (5 * u) etaMin (sin (angle M I xv).val))
    (hcs : cs ∈ Lib.approx True (5 * u) etaMin (cos (angle M I xv).val)) : AngleOut M I xv sn cs (angleX I η) := by
  have us : u ≤ 1112 / 10 ^ 19 := u_hi
  have lt : I.θ0.val < I.θ1.val := by have := H.base.θ_order; linarith [show (0 : ℝ) < 1 / 10 ^ 13 by positivity]
  have θ1le : I.θ1.val ≤ 15708 / 10000 := H.base.θ1_le.trans (by norm_num)
  obtain ⟨⟨hhf, hhe⟩, θf, θe⟩ := angle_step M H.base.θ0_fin H.base.θ1_fin lt H.θ0 θ1le H.θ1 V.xf V.ξ1 V.hx V.x1
  change |(angle M I xv).val - angleX I η| ≤ _ at θe
  set θ := angleX I η with hθ
  have θ0n : 0 ≤ I.θ0.val := by
    rcases H.θ0 with h | h
    · exact h.ge
    · exact le_trans (by positivity) h
  have ηb := abs_le.1 V.ξ1
  have θlo : I.θ0.val ≤ θ := by
    rw [hθ]; unfold angleX
    have := mul_le_mul_of_nonneg_left ηb.1 (show 0 ≤ (I.θ1.val - I.θ0.val) / 2 by linarith)
    linarith
  have θhi : θ ≤ I.θ1.val := by
    rw [hθ]; unfold angleX
    have := mul_le_mul_of_nonneg_left ηb.2 (show 0 ≤ (I.θ1.val - I.θ0.val) / 2 by linarith)
    linarith
  have t1pi : I.θ1.val < π / 2 := by
    refine lt_of_le_of_lt H.base.θ1_le ?_
    have := pi_gt_d20
    norm_num at this ⊢
    linarith
  have pi3 := pi_gt_three
  have s0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c0 : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have s1 := sin_le_one θ
  have c1 := cos_le_one θ
  have om1 : ∀ x : ℝ, |x| ≤ 1 → |x| ≤ omegaMax / 2 := fun x h => h.trans
    ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans Rel.big_le)
  obtain ⟨snf, sne⟩ := hsn trivial (om1 _ (abs_sin_le_one _))
  obtain ⟨csf, cse⟩ := hcs trivial (om1 _ (abs_cos_le_one _))
  have sne' : |sn.val - sin θ| ≤ 1131 / 100 * u := trig_step abs_sin_le_one
    (fun x y => by have := Real.abs_sin_sub_sin_le x y; exact this) sne θe
  have cse' : |cs.val - cos θ| ≤ 1131 / 100 * u := trig_step abs_cos_le_one
    (fun x y => by have := Real.abs_cos_sub_cos_le x y; exact this) cse θe
  have sn2 : |sn.val| ≤ 1001 / 1000 := by
    have := abs_sub_abs_le_abs_sub sn.val (sin θ)
    rw [abs_of_nonneg s0] at this; linarith
  have cs2 : |cs.val| ≤ 1001 / 1000 := by
    have := abs_sub_abs_le_abs_sub cs.val (cos θ)
    rw [abs_of_nonneg c0] at this; linarith
  exact ⟨⟨hhf, hhe⟩, θe, θlo, θhi, θ0n, t1pi, s0, c0, snf, csf, sne, cse, sne', cse', sn2, cs2⟩

/-- The bound of the error of the radius. -/
noncomputable def DR (τ F : ℝ) : ℝ := (2521 / 100 * τ - 139 / 10) * (u * F)

/-- What *Steps 2 and 3* give. `wd` is the width, `r` the radius, `t` the first argument of the fit. -/
structure RadiusOut (wd r t : Float64Val) (x R tx τ F μ : ℝ) : Prop where
  wf : wd.IsFin
  ew : |wd.val - x| ≤ 5042 / 100 * (τ * (u * F))
  rf : r.IsFin
  er : |r.val - R| ≤ DR τ F
  D0 : 0 ≤ DR τ F
  D1 : DR τ F ≤ 1 / 10 ^ 6
  R0 : 0 ≤ R
  R1 : R ≤ 100001 / 100000 * F
  rb : |r.val| ≤ 10001 / 10000 * F
  tf : t.IsFin
  et : |t.val - tx| ≤ (2522 / 100 * τ * μ + 201 / 100) * u
  t0 : 0 ≤ tx

lemma node_radius (M : ArithModel) {Dt Dx q W Nu Nv : ℕ} {I : Input Dt Dx q} {G : Frame} {Rb : Float64Val}
    (H : Held I G Rb W Nu Nv) {T ℓ : ℝ} {xu wu xv sn cs : Float64Val} {ξ ωu η : ℝ} (U : Stored xu wu ξ ωu)
    (P : Geometry I G Rb.val T ℓ ξ η) (A : AngleOut M I xv sn cs (angleX I η)) :
    let low := side_at M I.lo sn cs
    let wd := M.sub_rn (side_at M I.hi sn cs) low
    let r := M.add_rn low (M.div_rn (M.mul_rn wd (M.add_rn float64One xu)) float64Two)
    RadiusOut wd r (M.div_rn r (M.add_rn r I.L0)) (sv I.hi (angleX I η) - sv I.lo (angleX I η)) (radiusX I ξ η)
      (tX I.L0.val (radiusX I ξ η)) (tilt I) G.far (G.far * I.L0.val / (rpbRn Rb.val G.ρ0 G.z0 + I.L0.val) ^ 2) := by
  intro low wd r
  have hu := u_nonneg
  have us : u ≤ 1112 / 10 ^ 19 := u_hi
  obtain ⟨F1, F2, -, -, -, -⟩ := far_size H
  have T1 := tilt_one I
  have T2 := H.tilt
  have L1 := H.base.L0_size.1
  have rn0 : 0 ≤ rpbRn Rb.val G.ρ0 G.z0 := mul_nonneg (by norm_num) (le_max_of_le_right (sqrt_nonneg _))
  obtain ⟨lof, loe⟩ := side_held M H (Or.inl rfl) A.lo A.hi A.err A.snf A.csf A.sne A.cse F1 (by linarith) P.lo.2
  obtain ⟨hif, hie⟩ := side_held M H (Or.inr rfl) A.lo A.hi A.err A.snf A.csf A.sne A.cse F1 (by linarith) P.hi.2
  set τ := tilt I with hτ
  set F := G.far with hF
  have F0 : 0 < F := by linarith
  have uF : 0 ≤ u * F := mul_nonneg hu F0.le
  have uF1 : u * F ≤ 1112 / 10 ^ 19 * 84853 := mul_le_mul us F2 F0.le (by norm_num)
  have τuF1 : τ * (u * F) ≤ (1000 + 1 / 1000) * (1112 / 10 ^ 19 * 84853) := mul_le_mul T2 uF1 uF (by norm_num)
  have τuF : u * F ≤ τ * (u * F) := le_mul_of_one_le_left uF T1
  obtain ⟨⟨wdf, wde⟩, rf, re⟩ := radius_step M lof hif U.xf F1 (by linarith) loe hie (by linarith) P.lo.1 P.hi.1 P.lo.2 P.hi.2
    U.ξ1 U.hx
  change |r.val - radiusX I ξ η| ≤ _ at re
  set R := radiusX I ξ η with hR
  obtain ⟨D, hD⟩ : ∃ y, y = DR τ F := ⟨_, rfl⟩
  have hD' : D = (2521 / 100 * τ - 139 / 10) * (u * F) := hD
  have re' : |r.val - R| ≤ D := re.trans (by rw [hD']; linarith)
  have D0 : 0 ≤ D := (abs_nonneg _).trans re'
  have D1 : D ≤ 1 / 10 ^ 6 := by rw [hD']; linarith
  have ξb := abs_le.1 U.ξ1
  have Req : R = sv I.lo (angleX I η) * ((1 - ξ) / 2) + sv I.hi (angleX I η) * ((1 + ξ) / 2) := by rw [hR]; unfold radiusX; ring
  have R0 : 0 ≤ R := by
    rw [Req]; exact add_nonneg (mul_nonneg P.lo.1 (by linarith)) (mul_nonneg P.hi.1 (by linarith))
  have R1 : R ≤ 100001 / 100000 * F := by
    have a1 := mul_le_mul_of_nonneg_right P.lo.2 (show 0 ≤ (1 - ξ) / 2 by linarith)
    have a2 := mul_le_mul_of_nonneg_right P.hi.2 (show 0 ≤ (1 + ξ) / 2 by linarith)
    rw [Req]; linarith
  have rb : |r.val| ≤ 10001 / 10000 * F := by
    have := abs_sub_abs_le_abs_sub r.val R
    rw [abs_of_nonneg R0] at this; linarith
  obtain ⟨tf, te⟩ := t_step M rf H.base.L0_fin L1 H.L0 R0 (by linarith) re' D1
    (show 10 ≤ rpbRn Rb.val G.ρ0 G.z0 + I.L0.val by linarith) P.radius
  set μ := F * I.L0.val / (rpbRn Rb.val G.ρ0 G.z0 + I.L0.val) ^ 2 with hμ
  have μ0 : 0 ≤ μ := div_nonneg (mul_nonneg F0.le (by linarith)) (sq_nonneg _)
  have te' : |(M.div_rn r (M.add_rn r I.L0)).val - tX I.L0.val R| ≤ (2522 / 100 * τ * μ + 201 / 100) * u := by
    refine te.trans ?_
    have e : D * I.L0.val / (rpbRn Rb.val G.ρ0 G.z0 + I.L0.val) ^ 2 = (2521 / 100 * τ - 139 / 10) * u * μ := by
      rw [hD', hμ]; ring
    rw [e]
    have a1 : 0 ≤ u * μ := mul_nonneg hu μ0
    have a2 : 0 ≤ τ * (u * μ) := mul_nonneg (by linarith) a1
    linarith
  exact ⟨wdf, wde.trans (by linarith), rf, by rw [← hD]; exact re', by rw [← hD]; exact D0, by rw [← hD]; exact D1, R0, R1, rb, tf, te',
    div_nonneg R0 (by linarith)⟩

/-- *Step 4*, one family of Legendre polynomials: an argument that errs by `e`. -/
lemma leg_step (M : ArithModel) {n : ℕ} (n1 : 1 ≤ n) (n60 : n ≤ 60) {v m h : Float64Val} {v0 m0 h0 g e δ : ℝ} (vf : v.IsFin)
    (mf : m.IsFin) (hf : h.IsFin) (lo : 1 / 10 ^ 10 ≤ h0) (hi : h0 ≤ 10 ^ 20) (hh : |h.val - h0| ≤ u * h0)
    (hg : |v.val - v0| + |m.val - m0| ≤ g) (gs : g ≤ 1 / 10 ^ 6 * h0) (δ0 : 0 ≤ δ) (δ1 : (n : ℝ) ^ 2 * δ ≤ 115 / 10 ^ 7)
    (ins : |(v0 - m0) / h0| ≤ 1 + δ) (he : 100001 / 100000 * (g / h0) + 31 / 10 * u ≤ e) (ne : (n : ℝ) ^ 2 * e ≤ 5 / 10 ^ 7)
    {out : Unit → Fin (n + 1) → Float64Val} (hout : out ∈ legendre M (fun _ : Unit => M.div_rn (M.sub_rn v m) h) n)
    (k : Fin (n + 1)) :
    (out () k).IsFin ∧ |legendreExact ((v0 - m0) / h0) k| ≤ 10067 / 10000 ∧
      |(out () k).val - legendreExact ((v0 - m0) / h0) k| ≤ legE n e := by
  have h00 : 0 < h0 := lt_of_lt_of_le (by positivity) lo
  have nr : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have δs : δ ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ nr (n := 2)) δ0
    linarith
  have ins' : |v0 - m0| ≤ 1001 / 1000 * h0 := by
    have h2 := ins
    rw [abs_div, abs_of_pos h00, div_le_iff₀ h00] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) h00.le)
  obtain ⟨af, ae⟩ := argument M vf mf hf (le_trans (one_div_le_one_div_of_le (by positivity) (by norm_num)) lo) hi hh hg gs ins'
  exact legendre_held M n1 n60 hout () af δ0 (by rw [mul_add]; linarith) ins (ae.trans he) k

/-- *Step 4* for the test functions, one side of the cell: `m'` and `h'` its exact middle and half width. -/
lemma cell_step (M : ArithModel) {q : ℕ} (q1 : 1 ≤ q) (q10 : q ≤ 10) {r tr m h : Float64Val} {R tr0 m' h' δ τ F X D : ℝ}
    (T1 : 1 ≤ τ) (F1 : 1 ≤ F) (F2 : F ≤ 84853) (hD : D = DR τ F) (X0 : 0 ≤ X)
    (hp : (q : ℝ) * (q + 1) * (66 * (τ * u * X)) ≤ 4001 / 10 ^ 11)
    (rf : r.IsFin) (rb : |r.val| ≤ 10001 / 10000 * F) (re : |r.val - R| ≤ D)
    (trf : tr.IsFin) (tr1 : |tr.val| ≤ 1001 / 1000) (tre : |tr.val - tr0| ≤ 1131 / 100 * u) (tr01 : |tr0| ≤ 1)
    (mf : m.IsFin) (hf : h.IsFin) (me : |m.val - m'| ≤ u * m') (m1 : m' ≤ F) (h58 : 5 / 8 ≤ h') (hF2 : h' ≤ F / 2)
    (hX : F / h' ≤ X) (he : |h.val - h'| ≤ u * h') (δ0 : 0 ≤ δ) (δ1 : (q : ℝ) ^ 2 * δ ≤ 115 / 10 ^ 7)
    (ins : |(R * tr0 - m') / h'| ≤ 1 + δ) {out : Unit → Fin (q + 1) → Float64Val}
    (hout : out ∈ legendre M (fun _ : Unit => M.div_rn (M.sub_rn (M.mul_rn r tr) m) h) q) (k : Fin (q + 1)) :
    Ap (out () k) (legendreExact ((R * tr0 - m') / h') k) (10067 / 10000) (legE q (278 / 10 * (τ * u * X))) := by
  have hu := u_nonneg
  have us : u ≤ 1112 / 10 ^ 19 := u_hi
  have qr : (1 : ℝ) ≤ q := by exact_mod_cast q1
  have uX : 0 ≤ τ * u * X := mul_nonneg (mul_nonneg (by linarith) hu) X0
  have uF : 0 ≤ u * F := mul_nonneg hu (by linarith)
  have hD' : D = (2521 / 100 * τ - 139 / 10) * (u * F) := hD
  have sp : 66 * (τ * u * X) ≤ 2001 / 10 ^ 11 := by
    have a1 : (2 : ℝ) ≤ q * (q + 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right a1 (show 0 ≤ 66 * (τ * u * X) by positivity)
    linarith
  have h0 : 0 < h' := by linarith
  have pd : |r.val * tr.val - R * tr0| ≤ 10001 / 10000 * F * (1131 / 100 * u) + D := by
    rw [show r.val * tr.val - R * tr0 = r.val * (tr.val - tr0) + (r.val - R) * tr0 by ring]
    refine (abs_add_le _ _).trans (add_le_add (amul rb tre) ?_)
    have := amul re tr01
    linarith
  have ps : |r.val * tr.val| ≤ 1002 / 1000 * F := by
    have := amul rb tr1
    linarith
  obtain ⟨pf, pe⟩ := rnd M ps (le_trans (show (1 : ℝ) / 10 ^ 30 ≤ 1 by norm_num) (by linarith))
    (le_trans (show 1002 / 1000 * F ≤ 10 ^ 6 by linarith) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [← mul_lit M rf trf] at pf pe
  have um : u * m' ≤ u * F := mul_le_mul_of_nonneg_left m1 hu
  have g1 : |(M.mul_rn r tr).val - R * tr0| + |m.val - m'| ≤ 2622 / 100 * (τ * (u * F)) := by
    have := abs_sub_le (M.mul_rn r tr).val (r.val * tr.val) (R * tr0)
    have t1' := mul_le_mul_of_nonneg_right T1 uF
    rw [hD'] at pd
    linarith
  have FX : u * F / h' ≤ u * X := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hX hu
  have g2 : 2622 / 100 * (τ * (u * F)) / h' ≤ 2622 / 100 * (τ * u * X) := by
    rw [show 2622 / 100 * (τ * (u * F)) / h' = 2622 / 100 * (τ * (u * F / h')) by ring]
    have := mul_le_mul_of_nonneg_left FX (show 0 ≤ τ by linarith)
    linarith
  have uh : 2 * u ≤ τ * u * X := by
    have a1 : 2 * u ≤ u * F / h' := by
      rw [le_div_iff₀ h0]; have := mul_le_mul_of_nonneg_left hF2 hu; linarith
    have a2 := mul_le_mul_of_nonneg_right T1 (mul_nonneg hu X0)
    linarith
  have q2 : (q : ℝ) ^ 2 * (278 / 10 * (τ * u * X)) ≤ 5 / 10 ^ 7 := by
    have h2 : (q : ℝ) ^ 2 * (τ * u * X) ≤ (q * (q + 1)) * (τ * u * X) := mul_le_mul_of_nonneg_right (by nlinarith) uX
    linarith
  have l := leg_step M q1 (q10.trans (by norm_num)) pf mf hf (le_trans (by norm_num) h58)
    (show h' ≤ 10 ^ 20 from le_trans (show h' ≤ 10 ^ 6 by linarith) (by norm_num)) he g1
    (by rw [← div_le_iff₀ h0]; linarith) δ0 δ1 ins (by linarith) q2 hout k
  have p0 : 0 ≤ legE q (278 / 10 * (τ * u * X)) := by
    unfold legE
    have : 0 ≤ (q : ℝ) * (q - 1) := mul_nonneg (by linarith) (by linarith)
    positivity
  refine Ap.of_err l.1 l.2.1 (l.2.2.trans ?_) p0
  linarith

/-- *Step 5*: a number of modulus 1 that is the exact phase, or that stands before a component that is 0. -/
lemma phase_part {p : CF} {φ w : Float64Val} {W : ℕ} {β rc R τ F N Lf Z : ℝ} {g0 : ℂ} (τ1 : 1 ≤ τ) (β0 : 0 ≤ β) (F0 : 0 ≤ F)
    (N0 : 0 < N) (Lf0 : 0 ≤ Lf) (wW : |w.val| ≤ W ∨ Z = 0) (hZ : Z = 0 → g0 = 0)
    (hφ : |φ.val - w.val * Phi β rc R| ≤ |w.val| * β * (1015 / 1000 * (DR τ F / N) + 1707 / 100 * u * Lf) + 1 / 10 ^ 50)
    (pe : ‖cv p - Complex.exp (Complex.I * φ.val)‖ ≤ 16 * u) :
    ∃ ph : ℂ, ‖ph‖ = 1 ∧ ‖cv p - ph‖ ≤ 256 / 10 * ((W * β) * u * (τ * (F / N))) + 1707 / 100 * ((W * β) * u * Lf) + 17 * u ∧
      g0 * Complex.exp (Complex.I * ((w.val * Phi β rc R : ℝ) : ℂ)) = g0 * ph := by
  have hu := u_nonneg
  have ν0 : 0 ≤ F / N := div_nonneg F0 N0.le
  have W0 : 0 ≤ (W : ℝ) * β := mul_nonneg (Nat.cast_nonneg _) β0
  have a1 : 0 ≤ (W * β) * u * (τ * (F / N)) := mul_nonneg (mul_nonneg W0 hu) (mul_nonneg (by linarith) ν0)
  have a2 : 0 ≤ (W * β) * u * Lf := mul_nonneg (mul_nonneg W0 hu) Lf0
  rcases wW with wW | z
  · refine ⟨_, cis_one (w.val * Phi β rc R), ?_, rfl⟩
    have t := norm_sub_le_norm_sub_add_norm_sub (cv p) (Complex.exp (Complex.I * φ.val))
      (Complex.exp (Complex.I * ((w.val * Phi β rc R : ℝ) : ℂ)))
    have t2 := phase_near (a := φ.val) (b := w.val * Phi β rc R)
    have e : DR τ F / N = (2521 / 100 * τ - 139 / 10) * u * (F / N) := by unfold DR; ring
    rw [e] at hφ
    have w1 := mul_le_mul_of_nonneg_right wW β0
    have uν := mul_nonneg hu ν0
    have uL := mul_nonneg hu Lf0
    have τν := mul_nonneg (show 0 ≤ τ by linarith) uν
    have c1' : 1015 / 1000 * ((2521 / 100 * τ - 139 / 10) * u * (F / N)) + 1707 / 100 * u * Lf ≤
        256 / 10 * (τ * (u * (F / N))) + 1707 / 100 * (u * Lf) := by linarith
    have c0' : 0 ≤ 256 / 10 * (τ * (u * (F / N))) + 1707 / 100 * (u * Lf) := by linarith
    have h1 := mul_le_mul_of_nonneg_left c1' (mul_nonneg (abs_nonneg w.val) β0)
    have h2 := mul_le_mul_of_nonneg_right w1 c0'
    have h3 : (1 : ℝ) / 10 ^ 50 ≤ u := by unfold u; norm_num
    linarith
  · refine ⟨_, cis_one φ.val, pe.trans (by linarith), ?_⟩
    rw [hZ z, zero_mul, zero_mul]

/-- *Steps 6 and 7*, the complex factor. -/
lemma complex_part (M : ArithModel) {sn cs : Float64Val} {s c : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (snf : sn.IsFin) (sne : |sn.val - s| ≤ 1131 / 100 * u) (cse : |cs.val - c| ≤ 1131 / 100 * u) {A f FF : Fin 3 → CF} {p : CF}
    {a : Fin 3 → ℂ} {AS Ef eφ : ℝ} {ph : ℂ} (ha : ∀ j, ‖a j‖ ≤ AS) (Ef0 : 0 ≤ Ef) (Ef1 : Ef ≤ 1 / 10 ^ 6)
    (hA : ∀ j, CFin (A j) → ‖cv (A j) - a j‖ ≤ Ef * AS + 20000 * etaMin) {i : Fin 3} (hf : f i ∈ component M sn cs A i)
    (hF : FF i ∈ product (f i) p) (fin : CFin (FF i)) (ph1 : ‖ph‖ = 1) (phe : ‖cv p - ph‖ ≤ eφ) (eφ1 : eφ ≤ 1 / 10 ^ 6) :
    ‖cv (FF i) - g s c a i * ph‖ ≤ gam s c i * (100001 / 100000 * (Ef + eφ)) * AS + 240 * u * AS + 50000 * etaMin := by
  have hu := u_nonneg
  have us : u ≤ 1112 / 10 ^ 19 := u_hi
  have η0 := etaMin_nonneg
  have AS0 : 0 ≤ AS := (norm_nonneg _).trans (ha 0)
  have φ0 : 0 ≤ eφ := (norm_nonneg _).trans phe
  obtain ⟨⟨ff, -⟩, Fe⟩ := hF fin
  have ce := component_step M snf s0 s1 c0 c1 sne cse ha hA hf ff
  have gs := g_size s0 c0 ha i
  obtain ⟨γ0, γ2⟩ := gam_two s0 s1 c0 c1 i
  set γ := gam s c i
  set g0 := g s c a i
  have uAS := mul_nonneg hu AS0
  have uη := mul_le_mul_of_nonneg_right (us.trans (by norm_num : (1112 / 10 ^ 19 : ℝ) ≤ 1 / 10 ^ 10)) η0
  have EA := mul_nonneg Ef0 AS0
  have γEA := mul_nonneg γ0 EA
  have γA := mul_le_mul_of_nonneg_right γ2 AS0
  have γA0 := mul_nonneg γ0 AS0
  have γη := mul_le_mul_of_nonneg_right γ2 η0
  have uEA : u * (Ef * AS) ≤ 1 / 10 ^ 6 * (u * AS) := by
    have := mul_le_mul_of_nonneg_right Ef1 uAS
    linarith
  have ce' : ‖cv (f i) - g0‖ ≤ γ * (Ef * AS) + 2001 / 10 * (u * AS) + 40100 * etaMin := by
    refine ce.trans ?_
    linarith
  have γEA2 : γ * (Ef * AS) ≤ 2 / 10 ^ 6 * AS := by
    have := mul_le_mul_of_nonneg_right γ2 EA
    have := mul_le_mul_of_nonneg_right Ef1 AS0
    linarith
  have uAS2 : u * AS ≤ 1 / 10 ^ 10 * AS := mul_le_mul_of_nonneg_right (us.trans (by norm_num)) AS0
  have fs : ‖cv (f i)‖ ≤ 2001 / 1000 * AS + 40100 * etaMin := by
    have := norm_sub_norm_le (cv (f i)) g0
    linarith
  have ps : ‖cv p‖ ≤ 100001 / 100000 := by
    have := norm_sub_norm_le (cv p) ph
    rw [ph1] at this; linarith
  have t := norm_sub_le_norm_sub_add_norm_sub (cv (FF i)) (cv (f i) * cv p) (g0 * ph)
  have e : cv (f i) * cv p - g0 * ph = (cv (f i) - g0) * cv p + g0 * (cv p - ph) := by ring
  have t2 := norm_add_le ((cv (f i) - g0) * cv p) (g0 * (cv p - ph))
  rw [← e, norm_mul, norm_mul] at t2
  have h1 := mul_le_mul ce' ps (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul gs phe (norm_nonneg _) γA0
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul fs ps (norm_nonneg _) (by positivity)) (show 0 ≤ 16 * u by linarith)
  have h4 := mul_nonneg γA0 φ0
  linarith

/-- *Step 7*, the real factor. `Y` is the exact one without the sine. -/
lemma real_part (M : ArithModel) {L0 t sn wd half wu wv ρh zh pa na pb nb : Float64Val}
    {tx T' εt x ℓ' εw h ωu ωv a1 b1 ya yb ra rb el : ℝ}
    (Lf : L0.IsFin) (L1 : 10 ≤ L0.val) (L2 : L0.val ≤ 100) (ht : Ap t tx T' εt) (sf : sn.IsFin) (s1 : |sn.val| ≤ 1001 / 1000)
    (hw : Ap wd x ℓ' εw) (hf : half.IsFin) (hh : |half.val - h| ≤ u * h) (wuf : wu.IsFin) (hu : |wu.val - ωu| ≤ 2 * u * ωu)
    (wvf : wv.IsFin) (hv : |wv.val - ωv| ≤ 2 * u * ωv) (ρf : ρh.IsFin ∧ |ρh.val - a1 / 2| ≤ u * (a1 / 2))
    (zf : zh.IsFin ∧ |zh.val - b1 / 2| ≤ u * (b1 / 2)) (ρs : 5 / 8 ≤ a1 / 2 ∧ a1 / 2 ≤ 10 ^ 5 / 2)
    (zs : 5 / 8 ≤ b1 / 2 ∧ b1 / 2 ≤ 10 ^ 5 / 2)
    (sT : Rel.Sz T' 30) (sℓ : Rel.Sz ℓ' 9) (sh : Rel.Sz h 14) (su : Rel.Sz ωu 10) (sv' : Rel.Sz ωv 10)
    (hpa : Ap pa ya (10067 / 10000) el) (hpb : Ap pb yb (10067 / 10000) el) (hna : Ap na ra ra (2 * u)) (hnb : Ap nb rb rb (2 * u))
    (sa : Rel.Sz ra 1) (sb : Rel.Sz rb 1) (small : εt + εw + 2 * el ≤ 1 / 100) :
    |(M.mul_rn (M.mul_rn (M.mul_rn pa na) (M.mul_rn pb nb)) (jacobian M L0 t sn wd half wu wv ρh zh)).val -
        sn.val * ((ra * ya) * (rb * yb) * (L0.val * L0.val * tx * (x / 2 * h * ωv) * ωu / √(a1 * b1)))| ≤
        (exp (εt + εw + 2 * el + 34 * u) - 1) * ((|sn.val| + 1 / 10 ^ 100) *
          ((ra * (10067 / 10000)) * (rb * (10067 / 10000)) * (L0.val * L0.val * T' * (ℓ' / 2 * h * ωv) * ωu / √(a1 * b1)))) ∧
      |(ra * ya) * (rb * yb) * (L0.val * L0.val * tx * (x / 2 * h * ωv) * ωu / √(a1 * b1))| ≤
        (ra * (10067 / 10000)) * (rb * (10067 / 10000)) * (L0.val * L0.val * T' * (ℓ' / 2 * h * ωv) * ωu / √(a1 * b1)) := by
  have u0 := u_nonneg
  have us : u ≤ 1112 / 10 ^ 19 := u_hi
  have et0 := ht.ε0
  have ew0 := hw.ε0
  have el0 := hpa.ε0
  have J := jac_step M Lf L1 L2 ht sf (s1.trans (by norm_num)) hw hf hh wuf hu wvf hv ρf zf ⟨ρs.1, by linarith⟩ ⟨zs.1, by linarith⟩
    sT sℓ sh su sv' (by linarith)
  have root : 2 * √(a1 / 2 * (b1 / 2)) = √(a1 * b1) := by
    symm
    rw [show a1 * b1 = 2 ^ 2 * (a1 / 2 * (b1 / 2)) by ring, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), sqrt_sq (by norm_num)]
  rw [root] at J
  set jac := jacobian M L0 t sn wd half wu wv ρh zh
  set Q := √(a1 * b1) with hQ
  have SQ : Rel.Sz Q 6 := by
    have p1 : 5 / 4 * (5 / 4) ≤ a1 * b1 := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have p2 : a1 * b1 ≤ 10 ^ 5 * 10 ^ 5 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    exact Rel.Sz.one_le (le_sqrt_of_sq_le (by linarith)) ((sqrt_le_left (by norm_num)).2 (p2.trans (by norm_num)))
  have S67 : Rel.Sz (10067 / 10000) 1 := Rel.Sz.one_le (by norm_num) (by norm_num)
  have S2 : Rel.Sz 2 1 := Rel.Sz.one_le (by norm_num) (by norm_num)
  have lohi : ∀ {B : ℝ} {k : ℕ}, Rel.Sz B k → k ≤ 200 → 1 / 10 ^ 200 ≤ B ∧ B ≤ 10 ^ 200 := fun h hk => h.mid hk
  have Ss : Rel.Sz (|sn.val| + 1 / 10 ^ 100) 100 := by
    refine Rel.Sz.of_bounds (by linarith [abs_nonneg sn.val]) ?_
    have a1 : (1 : ℝ) / 10 ^ 100 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    have b1 : (3 : ℝ) ≤ 10 ^ 100 := le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact le_trans (by linarith) b1
  have SL : Rel.Sz (L0.val * L0.val) 4 := Rel.Sz.one_le (by nlinarith) (by nlinarith)
  have m1 := Ap.mul M hpa hna (by linarith) (lohi (S67.mul sa) (by norm_num)).1 (lohi (S67.mul sa) (by norm_num)).2
  have m2 := Ap.mul M hpb hnb (by linarith) (lohi (S67.mul sb) (by norm_num)).1 (lohi (S67.mul sb) (by norm_num)).2
  have S4 := (S67.mul sa).mul (S67.mul sb)
  have m3 := Ap.mul M m1 m2 (by linarith) (lohi S4 (by norm_num)).1 (lohi S4 (by norm_num)).2
  have SJ := ((((SL.mul sT).mul (((((Ss.mul sℓ).div S2)).mul sh).mul sv')).mul su).div SQ)
  have m4 := Ap.mul M m3 J (by linarith) (lohi (S4.mul SJ) (by norm_num)).1 (lohi (S4.mul SJ) (by norm_num)).2
  have err := (m4.mono (show _ ≤ εt + εw + 2 * el + 34 * u by linarith)).err
  constructor
  · convert err using 2
    · congr 1; ring
    · ring
  · have self : ∀ {y : ℝ}, 0 ≤ y → |y| ≤ y := fun h => (abs_of_nonneg h).le
    have q1 : |x / 2 * h * ωv| ≤ ℓ' / 2 * h * ωv :=
      amul (amul (by rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right hw.size two_pos.le) (self sh.pos.le)) (self sv'.pos.le)
    have q2 : |L0.val * L0.val * tx * (x / 2 * h * ωv) * ωu / Q| ≤ L0.val * L0.val * T' * (ℓ' / 2 * h * ωv) * ωu / Q := by
      rw [abs_div, abs_of_pos SQ.pos]
      exact div_le_div_of_nonneg_right (amul (amul (amul (self SL.pos.le) ht.size) q1) (self su.pos.le)) SQ.pos.le
    exact amul (amul (amul (self sa.pos.le) hpa.size) (amul (self sb.pos.le) hpb.size)) q2

lemma node_args (M : ArithModel) {Dt Dx q W Nu Nv K : ℕ} {I : Input Dt Dx q} {G : Frame} {Rb : Float64Val}
    (H : Held I G Rb W Nu Nv) {T ℓ : ℝ} {xv sn cs wd r t : Float64Val} {ξ η w0 τ μ ν Lf Wβ κ X : ℝ}
    (P : Geometry I G Rb.val T ℓ ξ η) (N : Needs Dt Dx q K τ μ ν Lf G.Th G.Xh X Wβ κ) (κ1 : κ ≤ 4001 / 10 ^ 11) (T1 : 1 ≤ τ)
    (μ0 : 0 ≤ μ) (X0 : 0 ≤ X) (hX : X = G.far / min ((G.ρ1 - G.ρ0) / 2) ((G.z1 - G.z0) / 2))
    (An : AngleOut M I xv sn cs (angleX I η))
    (Ra : RadiusOut wd r t w0 (radiusX I ξ η) (tX I.L0.val (radiusX I ξ η)) τ G.far μ)
    {px : Unit → Fin (Dx + 1) → Float64Val} (hpx : px ∈ legendre M (fun _ : Unit => M.div_rn (M.sub_rn cs I.xm) I.xh) Dx)
    {pt : Unit → Fin (Dt + 1) → Float64Val} (hpt : pt ∈ legendre M (fun _ : Unit => M.div_rn (M.sub_rn t I.tm) I.th) Dt)
    {pr : Unit → Fin (q + 1) → Float64Val}
    (hpr : pr ∈ legendre M (fun _ : Unit => M.div_rn (M.sub_rn (M.mul_rn r sn) I.ρm) I.ρh) q)
    {pz : Unit → Fin (q + 1) → Float64Val}
    (hpz : pz ∈ legendre M (fun _ : Unit => M.div_rn (M.sub_rn (M.mul_rn r cs) I.zm) I.zh) q) :
    (∀ k, |legendreExact ((cos (angleX I η) - G.xm) / G.Xh) k.val| ≤ 10067 / 10000 ∧
      |(px () k).val - legendreExact ((cos (angleX I η) - G.xm) / G.Xh) k.val| ≤ legE Dx (1387 / 100 * u / G.Xh)) ∧
    (∀ k, |legendreExact ((tX I.L0.val (radiusX I ξ η) - G.tm) / G.Th) k.val| ≤ 10067 / 10000 ∧
      |(pt () k).val - legendreExact ((tX I.L0.val (radiusX I ξ η) - G.tm) / G.Th) k.val| ≤
        legE Dt ((2523 / 100 * τ * μ + 457 / 100) * u / G.Th)) ∧
    (∀ k, Ap (pr () k) (legendreExact ((radiusX I ξ η * sin (angleX I η) - (G.ρ0 + G.ρ1) / 2) / ((G.ρ1 - G.ρ0) / 2)) k)
      (10067 / 10000) (legE q (278 / 10 * (τ * u * X)))) ∧
    (∀ k, Ap (pz () k) (legendreExact ((radiusX I ξ η * cos (angleX I η) - (G.z0 + G.z1) / 2) / ((G.z1 - G.z0) / 2)) k)
      (10067 / 10000) (legE q (278 / 10 * (τ * u * X)))) ∧ 1 / 10 ^ 10 ≤ G.Th := by
  have hu := u_nonneg
  obtain ⟨F1, F2, Fρ, Fz, Fρm, Fzm⟩ := far_size H
  have F0 : 0 < G.far := by linarith only [F1]
  have Th0 : 0 < G.Th := lt_of_lt_of_le (by positivity) H.base.Th_size.1
  have Xh0 : 0 < G.Xh := lt_of_lt_of_le (by positivity) H.base.Xh_size.1
  -- small numbers from the table
  have DD2 : (2 : ℝ) ≤ Dt * (Dt + 1) := by nlinarith [N.Dt1]
  have Tμ : 0 ≤ τ * μ * u / G.Th := by positivity
  have uTh : 0 ≤ u / G.Th := by positivity
  have uXh : 0 ≤ u / G.Xh := by positivity
  have uX : 0 ≤ τ * u * X := by positivity
  have st : 64 * (τ * μ * u / G.Th) + 64 / 10 * (u / G.Th) ≤ 2001 / 10 ^ 11 := by
    have := mul_le_mul_of_nonneg_right DD2 (show 0 ≤ 64 * (τ * μ * u / G.Th) + 64 / 10 * (u / G.Th) by positivity)
    linarith [N.t]
  have sx : 16 * (u / G.Xh) ≤ 4001 / 10 ^ 11 := by
    have a1 : (1 : ℝ) ≤ (Dx : ℝ) * Dx := by nlinarith [N.Dx1]
    have := mul_le_mul_of_nonneg_right a1 (show 0 ≤ 16 * (u / G.Xh) by positivity)
    linarith [N.x]
  have uTh2 : 2 * u ≤ u / G.Th := by
    rw [le_div_iff₀ Th0]; have := mul_le_mul_of_nonneg_left H.Th_half hu; linarith
  have uXh2 : 2 * u ≤ u / G.Xh := by
    rw [le_div_iff₀ Xh0]; have := mul_le_mul_of_nonneg_left H.Xh_half hu; linarith
  -- step 4: `x`
  obtain ⟨δx, δx0, δx1, xin⟩ := P.x_in
  obtain ⟨δt, δt0, δt1, tin⟩ := P.t_in
  obtain ⟨δρ, δρ0, δρ1, ρin⟩ := P.ρ_in
  obtain ⟨δz, δz0, δz1, zin⟩ := P.z_in
  have a3 : (1 : ℝ) / 10 ^ 16 ≤ u := by unfold u; norm_num
  have uX' : u = (u / G.Xh) * G.Xh := by rw [div_mul_cancel₀ _ Xh0.ne']
  have uT' : u = (u / G.Th) * G.Th := by rw [div_mul_cancel₀ _ Th0.ne']
  have sXh := mul_le_mul_of_nonneg_right (show u / G.Xh ≤ 2501 / 10 ^ 12 by linarith only [sx]) Xh0.le
  have sTh := mul_le_mul_of_nonneg_right (show u / G.Th ≤ 4 / 10 ^ 9 by linarith only [st, Tμ]) Th0.le
  have lx := leg_step M H.base.D_x_size.1 H.Dx60 (g := 1231 / 100 * u) (e := 1387 / 100 * u / G.Xh) An.csf H.xm.1 H.base.xh_held.1
    (by linarith only [a3, uX', sXh]) (H.Xh_half.trans (by norm_num)) H.base.xh_held.2 (by linarith only [H.xm.2, An.ecs])
    (by linarith only [uX', sXh, Xh0]) δx0 δx1 xin
    (by rw [show 1231 / 100 * u / G.Xh = 1231 / 100 * (u / G.Xh) by ring, show 1387 / 100 * u / G.Xh = 1387 / 100 * (u / G.Xh) by ring]
        linarith only [uXh2, uXh])
    (by rw [show (Dx : ℝ) ^ 2 * (1387 / 100 * u / G.Xh) = 1387 / 1600 * ((Dx : ℝ) * Dx * (16 * (u / G.Xh))) by ring]
        linarith only [N.x, κ1]) hpx
  -- `t`
  have ltt := leg_step M H.base.D_t_size.1 H.Dt60 (g := (2522 / 100 * τ * μ + 301 / 100) * u)
    (e := (2523 / 100 * τ * μ + 457 / 100) * u / G.Th) Ra.tf H.tm.1 H.base.th_held.1
    (by linarith only [a3, uT', sTh]) (H.Th_half.trans (by norm_num)) H.base.th_held.2 (by linarith only [H.tm.2, Ra.et])
    (by have a1 : (2522 / 100 * τ * μ + 301 / 100) * u = (2522 / 100 * (τ * μ * u / G.Th) + 301 / 100 * (u / G.Th)) * G.Th := by
          field_simp
        rw [a1]
        exact mul_le_mul_of_nonneg_right (by linarith only [st, Tμ, uTh]) Th0.le) δt0 δt1 tin
    (by rw [show (2522 / 100 * τ * μ + 301 / 100) * u / G.Th = 2522 / 100 * (τ * μ * u / G.Th) + 301 / 100 * (u / G.Th) by ring,
          show (2523 / 100 * τ * μ + 457 / 100) * u / G.Th = 2523 / 100 * (τ * μ * u / G.Th) + 457 / 100 * (u / G.Th) by ring]
        linarith only [uTh2, uTh, Tμ])
    (by have h2 : (Dt : ℝ) ^ 2 * (2523 / 100 * (τ * μ * u / G.Th) + 457 / 100 * (u / G.Th)) ≤
            (Dt * (Dt + 1)) * (2523 / 100 * (τ * μ * u / G.Th) + 457 / 100 * (u / G.Th)) :=
          mul_le_mul_of_nonneg_right (by have := N.Dt1; linarith only [sq (Dt : ℝ), this]) (by positivity)
        have h3 : (Dt * (Dt + 1)) * (2523 / 100 * (τ * μ * u / G.Th) + 457 / 100 * (u / G.Th)) ≤
            (Dt * (Dt + 1)) * (64 * (τ * μ * u / G.Th) + 64 / 10 * (u / G.Th)) :=
          mul_le_mul_of_nonneg_left (by linarith only [uTh, Tμ]) (by positivity)
        rw [show (Dt : ℝ) ^ 2 * ((2523 / 100 * τ * μ + 457 / 100) * u / G.Th) =
          (Dt : ℝ) ^ 2 * (2523 / 100 * (τ * μ * u / G.Th) + 457 / 100 * (u / G.Th)) by ring]
        linarith only [N.t, h2, h3, κ1]) hpt
  -- `ρ` and `z`
  have hr0 : 0 < (G.ρ1 - G.ρ0) / 2 := by linarith only [H.sides.1]
  have hz0 : 0 < (G.z1 - G.z0) / 2 := by linarith only [H.sides.2]
  have hp' : (q : ℝ) * (q + 1) * (66 * (τ * u * X)) ≤ 4001 / 10 ^ 11 := N.p.trans κ1
  have Pρ := cell_step M H.base.q_pos H.q10 T1 F1 F2 rfl X0 hp' Ra.rf Ra.rb Ra.er An.snf An.sn2 An.esn (abs_sin_le_one _)
    H.base.ρm_held.1 H.base.ρh_held.1 H.base.ρm_held.2 Fρm H.sides.1 Fρ
    (hX.symm ▸ div_le_div_of_nonneg_left F0.le (lt_min hr0 hz0) (min_le_left _ _)) H.base.ρh_held.2 δρ0 δρ1 ρin hpr
  have Pz := cell_step M H.base.q_pos H.q10 T1 F1 F2 rfl X0 hp' Ra.rf Ra.rb Ra.er An.csf An.cs2 An.ecs (abs_cos_le_one _)
    H.base.zm_held.1 H.base.zh_held.1 H.base.zm_held.2 Fzm H.sides.2 Fz
    (hX.symm ▸ div_le_div_of_nonneg_left F0.le (lt_min hr0 hz0) (min_le_right _ _)) H.base.zh_held.2 δz0 δz1 zin hpz
  exact ⟨fun k => (lx k).2, fun k => (ltt k).2, Pρ, Pz, by linarith only [a3, uT', sTh]⟩

/-- *Step 4*, the fit. -/
lemma fit_part {Dt Dx q W Nu Nv : ℕ} {I : Input Dt Dx q} {G : Frame} {Rb : Float64Val} (H : Held I G Rb W Nu Nv) {tx c S εt εx : ℝ}
    {pt : Fin (Dt + 1) → Float64Val} {px : Fin (Dx + 1) → Float64Val} {A : Fin 3 → CF} (S0 : 0 ≤ S)
    (hS : ∀ i, ∑ a, ∑ b, ‖cv (I.C i a b)‖ ≤ S)
    (ht : ∀ k, |legendreExact ((tx - G.tm) / G.Th) k.val| ≤ 10067 / 10000 ∧
      |(pt k).val - legendreExact ((tx - G.tm) / G.Th) k.val| ≤ εt)
    (hx : ∀ k, |legendreExact ((c - G.xm) / G.Xh) k.val| ≤ 10067 / 10000 ∧
      |(px k).val - legendreExact ((c - G.xm) / G.Xh) k.val| ≤ εx)
    (lt0 : 0 ≤ εt) (lx0 : 0 ≤ εx) (lt1 : εt ≤ 1 / 10 ^ 5) (lx1 : εx ≤ 1 / 10 ^ 5) (hA : ∀ i, A i ∈ fit pt px (I.C i)) :
    (∀ j, ‖fitX I G tx c j‖ ≤ (10067 / 10000) ^ 2 * S) ∧ ∀ j, CFin (A j) → ‖cv (A j) - fitX I G tx c j‖ ≤
      (εt + εx + 103 / 100 * (((Dt + 1 : ℕ) : ℝ) + ((Dx + 1 : ℕ) : ℝ)) * u) * ((10067 / 10000) ^ 2 * S) + 20000 * etaMin := by
  have hu := u_nonneg
  constructor
  · intro j
    unfold fitX
    have : ∀ k : Fin (Dt + 1), ‖∑ l, cv (I.C j k l) * (legendreExact ((tx - G.tm) / G.Th) k.val : ℂ) *
        (legendreExact ((c - G.xm) / G.Xh) l.val : ℂ)‖ ≤ (10067 / 10000) ^ 2 * ∑ l, ‖cv (I.C j k l)‖ := by
      intro k
      rw [Finset.mul_sum]
      refine norm_sum_le_of_le _ fun l _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs]
      have h1 := mul_le_mul (ht k).1 (hx l).1 (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (cv (I.C j k l)))
      linarith only [h2]
    refine (norm_sum_le_of_le _ fun k _ => this k).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hS j) (by positivity)
  · intro j fj
    refine (fit_step (by have := H.Dt60; omega) (by have := H.Dx60; omega) (fun k => (ht k).1)
      (fun k => (hx k).1) (fun k => (ht k).2) (fun k => (hx k).2) lt0 lx0 lt1 lx1 (hS j) (hA j) fj).trans ?_
    have := mul_nonneg (show 0 ≤ εt + εx + 103 / 100 * (((Dt + 1 : ℕ) : ℝ) + ((Dx + 1 : ℕ) : ℝ)) * u by positivity) S0
    linarith only [this]

set_option maxHeartbeats 1000000 in
/-- *Steps 1 to 7* for one node. `c` of the last line is `κ` and the width; the sum over the nodes is paid already. -/
lemma node_step (M : ArithModel) {Dt Dx q W Nu Nv : ℕ} {I : Input Dt Dx q} {G : Frame} {Rb : Float64Val}
    (H : Held I G Rb W Nu Nv) {T ℓ S : ℝ} (Le : Lengths G T ℓ) (wf : I.w.IsFin) (w12 : |I.w.val| ≤ 10 ^ 12)
    (wW : |I.w.val| ≤ W ∨ S = 0) (hS : ∀ i, ∑ a, ∑ b, ‖cv (I.C i a b)‖ ≤ S) {xu wu xv wv : Float64Val}
    {ξ ωu η ωv : ℝ} (U : Stored xu wu ξ ωu) (V : Stored xv wv η ωv) (P : Geometry I G Rb.val T ℓ ξ η)
    {o : (Fin (q + 1) → Fin (q + 1) → Float64Val) × (Fin 3 → CF)} (ho : o ∈ node M I xu wu xv wv) (a b : Fin (q + 1))
    (i : Fin 3) (fin : CFin (o.2 i)) :
    ‖((o.1 a b).val : ℂ) * cv (o.2 i) - nodeX I G a b i ξ ωu η ωv‖ ≤ BY I G T ℓ a b ωu ωv *
        ((10067 / 10000) ^ 2 * S * (12455 / 10000 * kappa I G Rb.val W Nu Nv + 6033 / 100 * (tilt I * u * (G.far / ℓ)) -
          1212 / 1000 * (((Nv * Nu : ℕ) : ℝ) * u)) + 11 / 10 * (50000 * etaMin)) ∧
      |(o.1 a b).val| * ‖cv (o.2 i)‖ ≤ BY I G T ℓ a b ωu ωv *
        (12 / 10 * ((10067 / 10000) ^ 2 * S) + 2 * (50000 * etaMin)) := by
  have hu := u_nonneg
  have us : u ≤ 1112 / 10 ^ 19 := u_hi
  have η0 := etaMin_nonneg
  obtain ⟨F1, F2, Fρ, Fz, Fρm, Fzm⟩ := far_size H
  have T1 := tilt_one I
  have T2 := H.tilt
  set τ := tilt I with hτ
  set F := G.far with hF
  have F0 : 0 < F := by linarith
  have S0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hS 0)
  have uF : 0 ≤ u * F := mul_nonneg hu F0.le
  have uF1 : u * F ≤ 1112 / 10 ^ 19 * 84853 := mul_le_mul us F2 F0.le (by norm_num)
  have τuF : 0 ≤ τ * (u * F) := mul_nonneg (by linarith) uF
  have τuF1 : τ * (u * F) ≤ (1000 + 1 / 1000) * (1112 / 10 ^ 19 * 84853) := mul_le_mul T2 uF1 uF (by norm_num)
  have Th0 : 0 < G.Th := lt_of_lt_of_le (by positivity) H.base.Th_size.1
  have Xh0 : 0 < G.Xh := lt_of_lt_of_le (by positivity) H.base.Xh_size.1
  have ℓ0 : 0 < ℓ := by have := Le.thin; linarith
  have L1 := H.base.L0_size.1
  have rn0 : 0 ≤ rpbRn Rb.val G.ρ0 G.z0 := mul_nonneg (by norm_num) (le_max_of_le_right (sqrt_nonneg _))
  set Rn := rpbRn Rb.val G.ρ0 G.z0 with hRn
  have rc1 := H.base.rc_size.1
  have N0 : 0 < max Rn (2 * I.rc.val) := lt_max_of_lt_right (by linarith)
  have hm0 : 5 / 8 ≤ min ((G.ρ1 - G.ρ0) / 2) ((G.z1 - G.z0) / 2) := le_min H.sides.1 H.sides.2
  -- the table
  have N := needs (lines H) H.base.D_t_size.1 H.base.D_x_size.1 H.base.q_pos T1 Th0
    (log_nonneg (by linarith [div_nonneg F0.le (show 0 ≤ I.rc.val by linarith)])) H.β.1
  rw [← hτ, ← hF, ← hRn] at N
  set κ := kappa I G Rb.val W Nu Nv with hκ
  set μ := F * I.L0.val / (Rn + I.L0.val) ^ 2 with hμ
  set ν := F / max Rn (2 * I.rc.val) with hν
  set Lf := log (1 + F / I.rc.val) with hLf
  set X := F / min ((G.ρ1 - G.ρ0) / 2) ((G.z1 - G.z0) / 2) with hX
  have μ0 : 0 ≤ μ := by positivity
  have ν0 : 0 ≤ ν := by positivity
  have Lf0 : 0 ≤ Lf := log_nonneg (by linarith [div_nonneg F0.le (show 0 ≤ I.rc.val by linarith)])
  have X0 : 0 ≤ X := by positivity
  have W0 : 0 ≤ (W : ℝ) * I.β.val := mul_nonneg (Nat.cast_nonneg _) H.β.1
  have T'l : 199 / 100 * G.Th ≤ (1 + 2 / 10 ^ 5) * T := by have := Le.T_low; linarith
  obtain ⟨Fl, hFl⟩ : ∃ y, y = τ * u * (F / ℓ) := ⟨_, rfl⟩
  have Fℓ : F / ℓ ≤ 25 * 10 ^ 7 := by rw [div_le_iff₀ ℓ0]; exact Le.thin
  have Fl0 : 0 ≤ Fl := by rw [hFl]; positivity
  have Fl1 : Fl ≤ 2781 / 10 ^ 8 := by
    rw [hFl]
    have a1 : τ * u ≤ (1000 + 1 / 1000) * (1112 / 10 ^ 19) := mul_le_mul T2 us hu (by norm_num)
    exact (mul_le_mul a1 Fℓ (by positivity) (by norm_num)).trans (by norm_num)
  obtain ⟨eφ, heφ⟩ : ∃ y, y = 256 / 10 * ((W * I.β.val) * u * (τ * ν)) + 1707 / 100 * ((W * I.β.val) * u * Lf) + 17 * u :=
    ⟨_, rfl⟩
  have φ0 : 0 ≤ eφ := by rw [heφ]; positivity
  obtain ⟨⟨t0, t1⟩, ⟨p0, p1⟩, ⟨lt0, lt1⟩, ⟨lx0, lx1⟩, ε1, E0, E1, final⟩ := table N H.kappa T1 μ0 ν0 Lf0 Th0 Xh0 X0 W0
    (by exact_mod_cast H.q10) T'l Fl0 Fl1 heφ.le φ0
  -- the run
  obtain ⟨sn, hsn, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨cs, hcs, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨px, hpx, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨pt, hpt, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨A, hA, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨φ, hφ, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨p, hp, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨f, hf, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨FF, hFF, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨pr, hpr, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨pz, hpz, ho⟩ := Prog.mem_bind.1 ho
  have ho := Prog.mem_pure.1 ho
  subst ho
  -- steps 1 to 3
  have An := node_angle M H V hsn hcs
  have s0 := An.s0
  have c0 := An.c0
  have s1 := sin_le_one (angleX I η)
  have c1 := cos_le_one (angleX I η)
  have Ra := node_radius M H U P An
  set θ := angleX I η with hθ
  set R := radiusX I ξ η with hR
  set low := side_at M I.lo sn cs
  set wd := M.sub_rn (side_at M I.hi sn cs) low
  set r := M.add_rn low (M.div_rn (M.mul_rn wd (M.add_rn float64One xu)) float64Two)
  set t := M.div_rn r (M.add_rn r I.L0)
  set tx := tX I.L0.val R with htx
  rw [← hτ, ← hF, ← hRn, ← hμ] at Ra
  have κ1 := H.kappa
  rw [← hκ] at κ1
  -- step 4: the polynomials
  obtain ⟨lx, ltt, Pρ, Pz, Th1⟩ := node_args M H P N κ1 T1 μ0 X0 hX An Ra hpx hpt hpr hpz
  -- step 5: the phase, or no coefficient at all
  have near : Rn - 1 / 10 ^ 6 * (Rn + 100) ≤ R := by
    have h1 := P.radius
    rw [← hR, ← hRn] at h1
    linarith only [h1, H.L0]
  obtain ⟨φf, φe⟩ := phase_step M Ra.rf H.base.rc_fin H.β_fin hφ rc1 H.rc H.β.1 H.β.2 w12 Ra.R0 Ra.er Ra.D1 rn0 near
    (by linarith only [F2]) Ra.rb
  obtain ⟨pf, pe⟩ := hp φf
  -- step 4: the fit
  obtain ⟨fitS, fitE⟩ := fit_part H S0 hS ltt lx lt0 lx0 lt1 lx1 hA
  obtain ⟨AS, hAS⟩ : ∃ y, y = (10067 / 10000 : ℝ) ^ 2 * S := ⟨_, rfl⟩
  have AS0 : 0 ≤ AS := by rw [hAS]; positivity
  obtain ⟨Ef, hEf⟩ : ∃ y, y = legE Dt ((2523 / 100 * τ * μ + 457 / 100) * u / G.Th) + legE Dx (1387 / 100 * u / G.Xh) +
    103 / 100 * (((Dt + 1 : ℕ) : ℝ) + ((Dx + 1 : ℕ) : ℝ)) * u := ⟨_, rfl⟩
  have Ef0 : 0 ≤ Ef := by
    rw [hEf]; exact add_nonneg (add_nonneg lt0 lx0) (mul_nonneg (by positivity) hu)
  rw [← hEf, ← hAS] at fitE
  -- the exact phase
  have fitS' : ∀ j, ‖fitX I G tx (cos θ) j‖ ≤ AS := fun j => (fitS j).trans hAS.ge
  obtain ⟨ph, ph1, phe, phx⟩ := phase_part (Z := S) (g0 := g (sin θ) (cos θ) (fitX I G tx (cos θ)) i) T1 H.β.1 F0.le N0 Lf0 wW (by
    intro z
    have h1 := g_size s0 c0 fitS i
    rw [z, mul_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1) φe pe
  rw [← hν, ← heφ] at phe
  -- steps 6 and 7
  have hE2 : 100001 / 100000 * (Ef + eφ) ≤ 1 / 10 ^ 6 := by rw [hEf]; exact E1
  have eφ1 : eφ ≤ 1 / 10 ^ 6 := by linarith only [hE2, Ef0, φ0]
  have Ef1 : Ef ≤ 1 / 10 ^ 6 := by linarith only [hE2, Ef0, φ0]
  have gs := g_size s0 c0 fitS' i
  obtain ⟨γ0, γ2⟩ := gam_two s0 s1 c0 c1 i
  have sγ := gam_size s0 c0 (sin_sq_add_cos_sq θ) i
  have Gh := complex_part M s0 s1 c0 c1 An.snf An.esn An.ecs fitS' Ef0 Ef1 fitE (hf i) (hFF i) fin ph1 phe eφ1
  -- the real factor
  have hΔ : 1 / 10 ^ 14 ≤ (I.θ1.val - I.θ0.val) / 2 := by
    have a1 := H.base.θ_order
    have a2 : (1 : ℝ) / 10 ^ 14 ≤ 1 / 10 ^ 13 / 2 := by norm_num
    linarith only [a1, a2]
  have hΔ1 : (I.θ1.val - I.θ0.val) / 2 ≤ 1 := by
    have a1 := An.pos
    have a2 := An.top
    have a3 := pi_le_four
    linarith only [a1, a2, a3]
  have T'0 : 0 < (1 + 2 / 10 ^ 5) * T := by linarith only [T'l, Th0]
  have At : Ap t tx ((1 + 2 / 10 ^ 5) * T) ((2522 / 100 * τ * μ + 201 / 100) * u / ((1 + 2 / 10 ^ 5) * T)) :=
    Ap.of_err Ra.tf (by rw [abs_of_nonneg Ra.t0]; exact P.t_le) (by rw [div_mul_cancel₀ _ T'0.ne']; exact Ra.et) t0
  have ℓ'0 : 0 < (1 + 51 / 10 ^ 5) * ℓ := by positivity
  have Aw : Ap wd (sv I.hi θ - sv I.lo θ) ((1 + 51 / 10 ^ 5) * ℓ) (5042 / 100 / (1 + 51 / 10 ^ 5) * Fl) :=
    Ap.of_err Ra.wf P.width (by
      have e : 5042 / 100 / (1 + 51 / 10 ^ 5) * Fl * ((1 + 51 / 10 ^ 5) * ℓ) = 5042 / 100 * (τ * (u * F)) := by
        rw [hFl]; field_simp
      rw [e]; exact Ra.ew) (by positivity)
  have Tb := Le.T_high
  have ST : Rel.Sz ((1 + 2 / 10 ^ 5) * T) 30 := by
    refine Rel.Sz.of_bounds ?_ ((show (1 + 2 / 10 ^ 5) * T ≤ 2 by linarith only [Tb]).trans (by norm_num))
    have h2 : (1 : ℝ) / 10 ^ 30 ≤ 1 / 10 ^ 10 := by norm_num
    linarith only [Th1, h2, T'l, Th0]
  have Sℓ : Rel.Sz ((1 + 51 / 10 ^ 5) * ℓ) 9 := by
    have h1 := Le.thin
    have h2 := Le.short
    rw [← hF] at h1 h2
    exact Rel.Sz.of_bounds (by linarith only [h1, F1, ℓ0]) (by linarith only [h2, F2])
  have SΔ : Rel.Sz ((I.θ1.val - I.θ0.val) / 2) 14 := Rel.Sz.of_bounds hΔ (hΔ1.trans (by norm_num))
  have Su : Rel.Sz ωu 10 := Rel.Sz.of_bounds U.low (U.high.trans (by norm_num))
  have Sv : Rel.Sz ωv 10 := Rel.Sz.of_bounds V.low (V.high.trans (by norm_num))
  have nrm : ∀ k : Fin (q + 1), Ap (I.norm k) (√(2 * (k.val : ℝ) + 1)) (√(2 * (k.val : ℝ) + 1)) (2 * u) ∧
      Rel.Sz (√(2 * (k.val : ℝ) + 1)) 1 := by
    intro k
    have k0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have k1 : (k.val : ℝ) ≤ 10 := by
      have h1 := k.isLt
      have h2 := H.q10
      exact_mod_cast (show k.val ≤ 10 by omega)
    refine ⟨Ap.of_err (H.norm k).1 (abs_of_nonneg (sqrt_nonneg _)).le (H.norm k).2 (mul_nonneg two_pos.le hu), ?_⟩
    exact Rel.Sz.one_le (le_sqrt_of_sq_le (by linarith only [k0])) ((sqrt_le_left (by norm_num)).2 (by norm_num; linarith only [k1]))
  obtain ⟨err, hY⟩ := real_part M H.base.L0_fin L1 H.L0 At An.snf An.sn2 Aw An.half.1 An.half.2 U.wf U.hw V.wf V.hw H.base.ρh_held
    H.base.zh_held ⟨H.sides.1, by linarith only [Fρ, F2]⟩ ⟨H.sides.2, by linarith only [Fz, F2]⟩ ST Sℓ SΔ Su Sv (Pρ a) (Pz b) (nrm a).1 (nrm b).1
    (nrm a).2 (nrm b).2 (by linarith only [ε1, hu])
  obtain ⟨εs, hεs⟩ : ∃ y, y = (2522 / 100 * τ * μ + 201 / 100) * u / ((1 + 2 / 10 ^ 5) * T) + 5042 / 100 / (1 + 51 / 10 ^ 5) * Fl +
      2 * legE q (278 / 10 * (τ * u * X)) + 34 * u := ⟨_, rfl⟩
  rw [← hεs] at err
  have εs0 : 0 ≤ εs := by
    rw [hεs]
    have h1 : 0 ≤ 5042 / 100 / (1 + 51 / 10 ^ 5) * Fl := by positivity
    linarith only [h1, t0, p0, hu]
  have G0s : ‖g (sin θ) (cos θ) (fitX I G tx (cos θ)) i * ph‖ ≤ gam (sin θ) (cos θ) i * AS := by rw [norm_mul, ph1, mul_one]; exact gs
  obtain ⟨c1n, c2n⟩ := node_combine err hY An.esn s0 s1 γ0 γ2 sγ AS0 εs0 (by rw [hεs]; exact ε1)
    (show 0 ≤ 100001 / 100000 * (Ef + eφ) by positivity) hE2 (show 0 ≤ 50000 * etaMin by positivity) G0s Gh
  have BY0 : 0 ≤ BY I G T ℓ a b ωu ωv := (abs_nonneg _).trans hY
  constructor
  · unfold nodeX
    simp only [← hθ, ← hR, ← htx]
    rw [phx]
    refine c1n.trans (mul_le_mul_of_nonneg_left ?_ BY0)
    rw [← hAS, ← hFl]
    have fin' : 118522 / 100000 * (1002 / 1000 * εs + 100001 / 100000 * (Ef + eφ)) + 263 * u ≤
        12455 / 10000 * κ + 6033 / 100 * Fl - 1212 / 1000 * (((Nv * Nu : ℕ) : ℝ) * u) := by
      rw [hεs, hEf]; linarith only [final]
    have := mul_le_mul_of_nonneg_left fin' AS0
    linarith only [this]
  · rw [← hAS]
    exact c2n

end piece_moments

end defect.projected
