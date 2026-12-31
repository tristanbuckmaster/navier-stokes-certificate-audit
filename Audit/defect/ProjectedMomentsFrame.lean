import Audit.defect.ProjectedMomentsBounds
import Audit.defect.ProjectedDefectContract

/-!
# `defect/projected.py`, `piece_moments`: the program, the exact integrand, the hypotheses

Page: `projected.md`, `piece_moments`. The contract is in `ProjectedMomentsContract.lean`. `defect.projected.piece_moments` is lines 685-744 for one piece and one label: the
stored moments `m̂` for all components and all `(a, b)`. `piece_moments.contract`: `m̂` is near the exact product Gauss
rule for the exact integrand,
`‖m̂ - m*‖ ≤ B (0.64 κ + 31 u T₁ far/ℓ) + 1e-290 max(1, S)`, and `‖m̂‖ ≤ 0.62 B + 1e-290 max(1, S)`,
if `m̂` is finite. These are the fields `sum` and `size` of `projected_defect.PieceGood`.

`κ` is `rpbKappa` and `T₁` is `rpbTilt`, the exact numbers of the contract of `rounding_per_bound`.
All roundings, the losses near 0 and the values that are not finite are in it.

By hand (hypotheses `Geometry`): what the exact points of the rule satisfy, by the contract of `ring_pieces` and the
limits (L) (page, *Why*, step 4 *Outside*, step 6 *t above t_max* and *2e/ℓ is small*). Not here: the order of the arrays
(step 9) and the additions into `m` and `em` (lines 745-748; they are in `projected_defect`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd4a Common Real

namespace defect.projected

open Pieces Bound

namespace piece_moments

/-- What the function gets for one piece and one label. -/
structure Input (Dt Dx q : ℕ) where
  (θ0 θ1 tm th xm xh ρm ρh zm zh L0 rc β w : Float64Val)
  (lo hi : Side)
  C : Fin 3 → Fin (Dt + 1) → Fin (Dx + 1) → CF
  norm : Fin (q + 1) → Float64Val

/-- Lines 699-703. For kind 0 the program takes `value + 0 * sn`, which is `value`. -/
noncomputable def side_at (M : ArithModel) (s : Side) (sn cs : Float64Val) : Float64Val :=
  match s.kind with
  | .const => s.v
  | .rho => M.div_rn s.v sn
  | .zed => M.div_rn s.v cs

/-- Lines 735-737: `jac` at one node. -/
noncomputable def jacobian (M : ArithModel) (L0 t sn w half wu wv ρh zh : Float64Val) : Float64Val :=
  M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn L0 L0) t)
      (M.mul_rn (M.mul_rn (M.div_rn (M.mul_rn sn w) float64Two) half) wv)) wu)
    (M.mul_rn float64Two (M.sqrt_rn (M.mul_rn ρh zh)))

/-- Lines 694-742 at one node of the rule: the test functions with the weight, and the three components of the fit. -/
noncomputable def node (M : ArithModel) {Dt Dx q : ℕ} (I : Input Dt Dx q) (xu wu xv wv : Float64Val) :
    Prog ((Fin (q + 1) → Fin (q + 1) → Float64Val) × (Fin 3 → CF)) := do
  let half := (centre_half M I.θ0 I.θ1).2
  let θ := M.add_rn (centre_half M I.θ0 I.θ1).1 (M.mul_rn half xv)
  let sn ← Lib.approx True (5 * u) etaMin (sin θ.val)
  let cs ← Lib.approx True (5 * u) etaMin (cos θ.val)
  let low := side_at M I.lo sn cs
  let w := M.sub_rn (side_at M I.hi sn cs) low
  let r := M.add_rn low (M.div_rn (M.mul_rn w (M.add_rn float64One xu)) float64Two)
  let t := M.div_rn r (M.add_rn r I.L0)
  let px ← legendre M (fun _ : Unit => M.div_rn (M.sub_rn cs I.xm) I.xh) Dx
  let pt ← legendre M (fun _ : Unit => M.div_rn (M.sub_rn t I.tm) I.th) Dt
  let a ← Prog.each fun i => fit (pt ()) (px ()) (I.C i)
  let φ ← phase_angle M r I.rc I.β I.w
  let p ← cis φ
  let f ← Prog.each fun i => component M sn cs a i
  let F ← Prog.each fun i => product (f i) p
  let pr ← legendre M (fun _ : Unit => M.div_rn (M.sub_rn (M.mul_rn r sn) I.ρm) I.ρh) q
  let pz ← legendre M (fun _ : Unit => M.div_rn (M.sub_rn (M.mul_rn r cs) I.zm) I.zh) q
  pure (fun a b => M.mul_rn (M.mul_rn (M.mul_rn (pr () a) (I.norm a)) (M.mul_rn (pz () b) (I.norm b)))
    (jacobian M I.L0 t sn w half wu wv I.ρh I.zh), F)

end piece_moments

open piece_moments in
/-- `piece_moments`, lines 685-744, for one piece and one label; the last line is the product of matrices of line 743. -/
noncomputable def piece_moments (M : ArithModel) {Dt Dx q Nu Nv : ℕ} (I : Input Dt Dx q) (xu wu : Fin Nu → Float64Val)
    (xv wv : Fin Nv → Float64Val) : Prog (Fin (q + 1) → Fin (q + 1) → Fin 3 → CF) := do
  let V ← Prog.each fun k : Fin Nv × Fin Nu => node M I (xu k.2) (wu k.2) (xv k.1) (wv k.1)
  Prog.each fun a => Prog.each fun b => Prog.each fun i =>
    npRow (((Nv * Nu : ℕ) : ℝ) * u / (1 - ((Nv * Nu : ℕ) : ℝ) * u)) (4 * ((Nv * Nu : ℕ) : ℝ) * etaMin)
      (fun k => (V k).1 a b) (fun k => (V k).2 i)

namespace piece_moments

/-! ### The exact integrand -/

/-- The exact middles and half widths of the cells of a piece. -/
structure Frame where
  (tm Th xm Xh ρ0 ρ1 z0 z1 : ℝ)

noncomputable def Frame.far (G : Frame) : ℝ := rpbFar G.ρ1 G.z1

/-- The exact angle of a node. -/
noncomputable def angleX {Dt Dx q} (I : Input Dt Dx q) (η : ℝ) : ℝ :=
  (I.θ0.val + I.θ1.val) / 2 + (I.θ1.val - I.θ0.val) / 2 * η

/-- The exact radius of a node. -/
noncomputable def radiusX {Dt Dx q} (I : Input Dt Dx q) (ξ η : ℝ) : ℝ :=
  sv I.lo (angleX I η) + (sv I.hi (angleX I η) - sv I.lo (angleX I η)) * ((1 + ξ) / 2)

noncomputable def tX (L0 R : ℝ) : ℝ := R / (R + L0)

/-- The three fitted polynomials at `(t, x)`. -/
noncomputable def fitX {Dt Dx q} (I : Input Dt Dx q) (G : Frame) (t x : ℝ) (i : Fin 3) : ℂ :=
  ∑ a, ∑ b, cv (I.C i a b) * (legendreExact ((t - G.tm) / G.Th) a.val : ℂ) * (legendreExact ((x - G.xm) / G.Xh) b.val : ℂ)

/-- The real factor of the integrand with the weights of the rule, without `sin θ`. -/
noncomputable def realX {Dt Dx q} (I : Input Dt Dx q) (G : Frame) (a b : ℕ) (ξ ωu η ωv : ℝ) : ℝ :=
  let θ := angleX I η
  let R := radiusX I ξ η
  (√(2 * a + 1) * legendreExact ((R * sin θ - (G.ρ0 + G.ρ1) / 2) / ((G.ρ1 - G.ρ0) / 2)) a) *
    (√(2 * b + 1) * legendreExact ((R * cos θ - (G.z0 + G.z1) / 2) / ((G.z1 - G.z0) / 2)) b) *
    (I.L0.val * I.L0.val * tX I.L0.val R * ((sv I.hi θ - sv I.lo θ) / 2 * ((I.θ1.val - I.θ0.val) / 2) * ωv) * ωu /
      √((G.ρ1 - G.ρ0) * (G.z1 - G.z0)))

/-- The integrand of the moment times the weights, at one node of the exact rule. -/
noncomputable def nodeX {Dt Dx q} (I : Input Dt Dx q) (G : Frame) (a b : ℕ) (i : Fin 3) (ξ ωu η ωv : ℝ) : ℂ :=
  ((sin (angleX I η) * realX I G a b ξ ωu η ωv : ℝ) : ℂ) *
    (g (sin (angleX I η)) (cos (angleX I η)) (fitX I G (tX I.L0.val (radiusX I ξ η)) (cos (angleX I η))) i *
      Complex.exp (Complex.I * ((I.w.val * Phi I.β.val I.rc.val (radiusX I ξ η) : ℝ) : ℂ)))

/-- `kind` as the number of the program. -/
def kindN (s : Side) : ℕ := match s.kind with | .const => 0 | .rho => 1 | .zed => 2

noncomputable def tilt {Dt Dx q} (I : Input Dt Dx q) : ℝ := rpbTilt (kindN I.lo) (kindN I.hi) I.θ0.val I.θ1.val

noncomputable def kappa {Dt Dx q} (I : Input Dt Dx q) (G : Frame) (Rb : ℝ) (W Nu Nv : ℕ) : ℝ :=
  rpbKappa (tilt I) G.ρ0 G.ρ1 G.z0 G.z1 G.Th G.Xh Rb I.L0.val I.rc.val I.β.val Dt Dx q W Nu Nv

/-! ### What is assumed -/

/-- The held numbers of the piece, and the limits (L). -/
structure Held {Dt Dx q : ℕ} (I : Input Dt Dx q) (G : Frame) (Rb : Float64Val) (W Nu Nv : ℕ) : Prop where
  base : RpbBase I.θ0 I.θ1 I.th I.xh I.ρm I.ρh I.zm I.zh Rb I.L0 I.rc Dt Dx q W Nu Nv G.ρ0 G.ρ1 G.z0 G.z1 G.Th G.Xh
  tm : I.tm.IsFin ∧ |I.tm.val - G.tm| ≤ u
  xm : I.xm.IsFin ∧ |I.xm.val - G.xm| ≤ u
  Th_half : G.Th ≤ 1 / 2
  Xh_half : G.Xh ≤ 1 / 2
  sides : 5 / 8 ≤ (G.ρ1 - G.ρ0) / 2 ∧ 5 / 8 ≤ (G.z1 - G.z0) / 2
  L0 : I.L0.val ≤ 100
  rc : I.rc.val ≤ 200
  β_fin : I.β.IsFin
  β : 0 ≤ I.β.val ∧ I.β.val ≤ 40
  Dt60 : Dt ≤ 60
  Dx60 : Dx ≤ 60
  q10 : q ≤ 10
  θ0 : I.θ0.val = 0 ∨ 1 / 10 ^ 12 ≤ I.θ0.val
  θ1 : 1 / 10 ^ 12 ≤ I.θ1.val
  norm : ∀ a, (I.norm a).IsFin ∧ |(I.norm a).val - √(2 * (a.val : ℝ) + 1)| ≤ 2 * u * √(2 * (a.val : ℝ) + 1)
  nodes : Nv * Nu ≤ 40000
  /-- `T₁ ≤ 10³`. The program tests the held number, wrong by at most `10⁻¹¹` of itself, hence the small excess. -/
  tilt : tilt I ≤ 1000 + 1 / 1000
  /-- `κ ≤ 4·10⁻⁸`, with a small excess for the same reason. -/
  kappa : kappa I G Rb.val W Nu Nv ≤ 4001 / 10 ^ 11
  v_fin : I.lo.v.IsFin ∧ I.hi.v.IsFin
  v_nonneg : 0 ≤ I.lo.v.val ∧ 0 ≤ I.hi.v.val
  /-- a side of kind 1 only where `θ₀ > 0`, one of kind 2 only where `θ₁ < π/2` -/
  low_angle : I.lo.kind = .rho ∨ I.hi.kind = .rho → 0 < I.θ0.val

/-- The exact point of the rule lies in the ring and in the cell, up to very little. `T` is `t_max`, `ℓ` the length. -/
structure Geometry {Dt Dx q : ℕ} (I : Input Dt Dx q) (G : Frame) (Rb T ℓ ξ η : ℝ) : Prop where
  lo : 0 ≤ sv I.lo (angleX I η) ∧ sv I.lo (angleX I η) ≤ 100001 / 100000 * G.far
  hi : 0 ≤ sv I.hi (angleX I η) ∧ sv I.hi (angleX I η) ≤ 100001 / 100000 * G.far
  width : |sv I.hi (angleX I η) - sv I.lo (angleX I η)| ≤ (1 + 51 / 10 ^ 5) * ℓ
  radius : (1 - 1 / 10 ^ 6) * (rpbRn Rb G.ρ0 G.z0 + I.L0.val) ≤ radiusX I ξ η + I.L0.val
  t_le : tX I.L0.val (radiusX I ξ η) ≤ (1 + 2 / 10 ^ 5) * T
  t_in : ∃ δ, 0 ≤ δ ∧ (Dt : ℝ) ^ 2 * δ ≤ 115 / 10 ^ 7 ∧ |(tX I.L0.val (radiusX I ξ η) - G.tm) / G.Th| ≤ 1 + δ
  x_in : ∃ δ, 0 ≤ δ ∧ (Dx : ℝ) ^ 2 * δ ≤ 115 / 10 ^ 7 ∧ |(cos (angleX I η) - G.xm) / G.Xh| ≤ 1 + δ
  ρ_in : ∃ δ, 0 ≤ δ ∧ (q : ℝ) ^ 2 * δ ≤ 115 / 10 ^ 7 ∧
    |(radiusX I ξ η * sin (angleX I η) - (G.ρ0 + G.ρ1) / 2) / ((G.ρ1 - G.ρ0) / 2)| ≤ 1 + δ
  z_in : ∃ δ, 0 ≤ δ ∧ (q : ℝ) ^ 2 * δ ≤ 115 / 10 ^ 7 ∧
    |(radiusX I ξ η * cos (angleX I η) - (G.z0 + G.z1) / 2) / ((G.z1 - G.z0) / 2)| ≤ 1 + δ

/-- `T` and `ℓ` of a piece. -/
structure Lengths (G : Frame) (T ℓ : ℝ) : Prop where
  T_low : 199 / 100 * G.Th ≤ T
  T_high : T ≤ 1
  thin : G.far ≤ 25 * 10 ^ 7 * ℓ
  short : ℓ ≤ 2 * G.far

/-! ### Small consequences of `κ ≤ 4·10⁻⁸` -/

/-- The five lines of the table, as numbers. -/
structure Lines (Dt Dx q W Nu Nv : ℕ) (T1 μ ν Lf Th Xh X β κ : ℝ) : Prop where
  t : T1 * (Dt * (Dt + 1)) * (64 * u) * (μ + 1 / 10) / Th ≤ κ
  x : (Dx : ℝ) * Dx * (16 * u) / Xh ≤ κ
  p : T1 * (q * (q + 1)) * (66 * u) * X ≤ κ
  ph : T1 * W * β * (64 * u) * (ν + 1 + Lf) ≤ κ
  c : (4 * ((Nv * Nu : ℕ) : ℝ) + 16 * ((Dt : ℝ) * Dt + Dx * Dx) + 1600) * u ≤ κ
  sum : T1 * (Dt * (Dt + 1)) * (64 * u) * (μ + 1 / 10) / Th + (Dx : ℝ) * Dx * (16 * u) / Xh +
    T1 * (q * (q + 1)) * (66 * u) * X + T1 * W * β * (64 * u) * (ν + 1 + Lf) +
    (4 * ((Nv * Nu : ℕ) : ℝ) + 16 * ((Dt : ℝ) * Dt + Dx * Dx) + 1600) * u = κ

lemma tilt_one {Dt Dx q} (I : Input Dt Dx q) : 1 ≤ tilt I := by
  unfold tilt rpbTilt
  have a : 0 ≤ (if kindN I.lo = 2 ∨ kindN I.hi = 2 then |tan I.θ1.val| / 4 else 0) := by split_ifs <;> positivity
  have b : 0 ≤ (if kindN I.lo = 1 ∨ kindN I.hi = 1 then (1 / |tan I.θ0.val|) / 4 else 0) := by split_ifs <;> positivity
  linarith

lemma lines {Dt Dx q W Nu Nv : ℕ} {I : Input Dt Dx q} {G : Frame} {Rb : Float64Val} (H : Held I G Rb W Nu Nv) :
    Lines Dt Dx q W Nu Nv (tilt I) (G.far * I.L0.val / (rpbRn Rb.val G.ρ0 G.z0 + I.L0.val) ^ 2)
      (G.far / max (rpbRn Rb.val G.ρ0 G.z0) (2 * I.rc.val)) (log (1 + G.far / I.rc.val)) G.Th G.Xh
      (G.far / min ((G.ρ1 - G.ρ0) / 2) ((G.z1 - G.z0) / 2)) I.β.val (kappa I G Rb.val W Nu Nv) := by
  have hu := u_nonneg
  have T0 : 0 ≤ tilt I := zero_le_one.trans (tilt_one I)
  have F0 : 0 ≤ G.far := sqrt_nonneg _
  have rn0 : 0 ≤ rpbRn Rb.val G.ρ0 G.z0 := mul_nonneg (by norm_num) (le_max_of_le_right (sqrt_nonneg _))
  have rc0 : 0 < I.rc.val := by linarith [H.base.rc_size.1]
  have L0 : 0 ≤ I.L0.val := by linarith [H.base.L0_size.1]
  have Th0 : 0 < G.Th := lt_of_lt_of_le (by positivity) H.base.Th_size.1
  have Xh0 : 0 < G.Xh := lt_of_lt_of_le (by positivity) H.base.Xh_size.1
  have m0 : 0 < min ((G.ρ1 - G.ρ0) / 2) ((G.z1 - G.z0) / 2) := lt_min (by linarith [H.sides.1]) (by linarith [H.sides.2])
  have l0 : 0 ≤ log (1 + G.far / I.rc.val) := log_nonneg (by linarith [div_nonneg F0 rc0.le])
  have M0 : 0 < max (rpbRn Rb.val G.ρ0 G.z0) (2 * I.rc.val) := lt_max_of_lt_right (by linarith)
  have b0 := H.β.1
  have e : kappa I G Rb.val W Nu Nv = tilt I * (Dt * (Dt + 1)) * (64 * u) *
        (G.far * I.L0.val / (rpbRn Rb.val G.ρ0 G.z0 + I.L0.val) ^ 2 + 1 / 10) / G.Th + (Dx : ℝ) * Dx * (16 * u) / G.Xh +
      tilt I * (q * (q + 1)) * (66 * u) * (G.far / min ((G.ρ1 - G.ρ0) / 2) ((G.z1 - G.z0) / 2)) +
      tilt I * W * I.β.val * (64 * u) * (G.far / max (rpbRn Rb.val G.ρ0 G.z0) (2 * I.rc.val) + 1 + log (1 + G.far / I.rc.val)) +
      (4 * ((Nv * Nu : ℕ) : ℝ) + 16 * ((Dt : ℝ) * Dt + Dx * Dx) + 1600) * u := by
    unfold kappa rpbKappa Frame.far
    push_cast
    ring
  have t1 : 0 ≤ tilt I * (Dt * (Dt + 1)) * (64 * u) *
        (G.far * I.L0.val / (rpbRn Rb.val G.ρ0 G.z0 + I.L0.val) ^ 2 + 1 / 10) / G.Th := by positivity
  have t2 : 0 ≤ (Dx : ℝ) * Dx * (16 * u) / G.Xh := by positivity
  have t3 : 0 ≤ tilt I * (q * (q + 1)) * (66 * u) * (G.far / min ((G.ρ1 - G.ρ0) / 2) ((G.z1 - G.z0) / 2)) := by positivity
  have t4 : 0 ≤ tilt I * W * I.β.val * (64 * u) *
      (G.far / max (rpbRn Rb.val G.ρ0 G.z0) (2 * I.rc.val) + 1 + log (1 + G.far / I.rc.val)) := by positivity
  have t5 : 0 ≤ (4 * ((Nv * Nu : ℕ) : ℝ) + 16 * ((Dt : ℝ) * Dt + Dx * Dx) + 1600) * u := by positivity
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, e.symm⟩

/-! ### The sides -/

lemma tilt_rho {Dt Dx q} {I : Input Dt Dx q} (h : I.lo.kind = .rho ∨ I.hi.kind = .rho) :
    1 / |tan I.θ0.val| ≤ 4 * (tilt I - 1) := by
  have k : kindN I.lo = 1 ∨ kindN I.hi = 1 := h.imp (fun h => by simp [kindN, h]) (fun h => by simp [kindN, h])
  unfold tilt rpbTilt
  rw [if_pos k]
  have a : 0 ≤ (if kindN I.lo = 2 ∨ kindN I.hi = 2 then |tan I.θ1.val| / 4 else 0) := by split_ifs <;> positivity
  linarith

lemma tilt_zed {Dt Dx q} {I : Input Dt Dx q} (h : I.lo.kind = .zed ∨ I.hi.kind = .zed) :
    |tan I.θ1.val| ≤ 4 * (tilt I - 1) := by
  have k : kindN I.lo = 2 ∨ kindN I.hi = 2 := h.imp (fun h => by simp [kindN, h]) (fun h => by simp [kindN, h])
  unfold tilt rpbTilt
  rw [if_pos k]
  have b : 0 ≤ (if kindN I.lo = 1 ∨ kindN I.hi = 1 then (1 / |tan I.θ0.val|) / 4 else 0) := by split_ifs <;> positivity
  linarith

lemma not_small {s c K : ℝ} (s0 : 0 ≤ s) (c0 : 0 ≤ c) (h : s ^ 2 + c ^ 2 = 1) (hc : c ≤ K * s) (hK : K ≤ 4000) :
    1 / 10 ^ 4 ≤ s := by
  by_contra n
  rw [not_le] at n
  have a : c ≤ 4 / 10 := by
    have := mul_le_mul_of_nonneg_right hK s0
    linarith
  nlinarith

/-- *Step 2* for one side of the piece. -/
lemma side_held (M : ArithModel) {Dt Dx q W Nu Nv : ℕ} {I : Input Dt Dx q} {G : Frame} {Rb : Float64Val}
    (H : Held I G Rb W Nu Nv) {s : Side} (hs : s = I.lo ∨ s = I.hi) {θ θ' : ℝ} (h0 : I.θ0.val ≤ θ) (h1 : θ ≤ I.θ1.val)
    (hθ : |θ' - θ| ≤ 63 / 10 * u) {sn cs : Float64Val} (snf : sn.IsFin) (csf : cs.IsFin)
    (hsn : |sn.val - sin θ'| ≤ 5 * u * |sin θ'| + etaMin) (hcs : |cs.val - cos θ'| ≤ 5 * u * |cos θ'| + etaMin)
    (F1 : 1 ≤ G.far) (F2 : G.far ≤ 10 ^ 5) (top : sv s θ ≤ 100001 / 100000 * G.far) :
    (side_at M s sn cs).IsFin ∧ |(side_at M s sn cs).val - sv s θ| ≤ (2521 / 100 * tilt I - 19) * u * G.far := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have T1 := tilt_one I
  have T2 := H.tilt
  have t00 : 0 ≤ I.θ0.val := by
    rcases H.θ0 with h | h
    · exact h.ge
    · exact le_trans (by positivity) h
  have t1pi : I.θ1.val < π / 2 := by
    refine lt_of_le_of_lt H.base.θ1_le ?_
    have := pi_gt_d20
    norm_num at this ⊢
    linarith
  have pi3 := pi_gt_three
  have s0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c0 : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have sq1 := sin_sq_add_cos_sq θ
  have vf : s.v.IsFin := by rcases hs with rfl | rfl; exacts [H.v_fin.1, H.v_fin.2]
  have v0 : 0 ≤ s.v.val := by rcases hs with rfl | rfl; exacts [H.v_nonneg.1, H.v_nonneg.2]
  have e12 : 63 / 10 * u ≤ 1 / 10 ^ 12 := by linarith
  have fin : ∀ K : ℝ, K ≤ 4 * (tilt I - 1) →
      (6301 / 1000 * K + 61 / 10) * u * G.far ≤ (2521 / 100 * tilt I - 19) * u * G.far := by
    intro K hK
    have uF := mul_nonneg hu (show 0 ≤ G.far by linarith)
    have := mul_le_mul_of_nonneg_right (show 6301 / 1000 * K + 61 / 10 ≤ 2521 / 100 * tilt I - 19 by linarith) uF
    linarith
  unfold side_at sv at *
  cases hk : s.kind with
  | const =>
    simp only [hk] at top ⊢
    refine ⟨vf, ?_⟩
    rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by linarith) hu) (by linarith)
  | rho =>
    simp only [hk] at top ⊢
    have kr : I.lo.kind = .rho ∨ I.hi.kind = .rho := by rcases hs with rfl | rfl; exacts [Or.inl hk, Or.inr hk]
    have p0 := H.low_angle kr
    have s00 : 0 < sin I.θ0.val := sin_pos_of_pos_of_lt_pi p0 (by linarith)
    have c00 : 0 < cos I.θ0.val := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have tl := tilt_rho kr
    rw [abs_of_pos (tan_pos_of_pos_of_lt_pi_div_two p0 (by linarith)), tan_eq_sin_div_cos, one_div_div] at tl
    set K := cos I.θ0.val / sin I.θ0.val with hK
    have K0 : 0 ≤ K := div_nonneg c00.le s00.le
    have cot : cos θ ≤ K * sin θ := by
      have h := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ - I.θ0.val by linarith) (by linarith)
      rw [sin_sub] at h
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ s00]
      linarith
    have ch := sin_change (K := K) (θ := θ) (δ := θ' - θ) (by rwa [abs_of_nonneg c0]) s0 hθ e12
    rw [show θ + (θ' - θ) = θ' by ring] at ch
    have r := side_step M vf snf v0 K0 (by linarith) (not_small s0 c0 sq1 cot (by linarith)) ch hsn F1 (by linarith) top
    exact ⟨r.1, r.2.trans (fin K tl)⟩
  | zed =>
    simp only [hk] at top ⊢
    have kr : I.lo.kind = .zed ∨ I.hi.kind = .zed := by rcases hs with rfl | rfl; exacts [Or.inl hk, Or.inr hk]
    have p0 : 0 < I.θ1.val := lt_of_lt_of_le (by positivity) H.θ1
    have s00 : 0 < sin I.θ1.val := sin_pos_of_pos_of_lt_pi p0 (by linarith)
    have c00 : 0 < cos I.θ1.val := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have tl := tilt_zed kr
    rw [abs_of_pos (tan_pos_of_pos_of_lt_pi_div_two p0 t1pi), tan_eq_sin_div_cos] at tl
    set K := sin I.θ1.val / cos I.θ1.val with hK
    have K0 : 0 ≤ K := div_nonneg s00.le c00.le
    have cot : sin θ ≤ K * cos θ := by
      have h := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ I.θ1.val - θ by linarith) (by linarith)
      rw [sin_sub] at h
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ c00]
      linarith
    have ch := sin_change (K := K) (θ := π / 2 - θ) (δ := -(θ' - θ)) (by rwa [cos_pi_div_two_sub, sin_pi_div_two_sub, abs_of_nonneg s0])
      (by rwa [sin_pi_div_two_sub]) (by rwa [abs_neg]) e12
    rw [show π / 2 - θ + -(θ' - θ) = π / 2 - θ' by ring, sin_pi_div_two_sub, sin_pi_div_two_sub] at ch
    have r := side_step M vf csf v0 K0 (by linarith) (not_small c0 s0 (by linarith) cot (by linarith)) ch hcs F1 (by linarith) top
    exact ⟨r.1, r.2.trans (fin K tl)⟩

end piece_moments

end defect.projected
