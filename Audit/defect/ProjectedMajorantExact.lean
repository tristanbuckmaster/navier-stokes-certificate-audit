import Audit.defect.projected
import Audit.defect.ProjectedPiecesMajorant
import Audit.defect.ProjectedPiecesBase
import Audit.bounds.second_model_suprema_ellipse
import Audit.models.CellModelsEncloseBound
import Audit.holds.fields

/-!
# `defect/projected.py`, `log_majorant`: the whole bound in exact arithmetic

Page: `projected.md`, `log_majorant`. **`log_majorant` here is lines 174-225 in exact arithmetic**, for one piece and any
number of pairs of discs. `log_majorant.contract`: if the result is a number `M`, then for complex `θ`, `λ` in a pair of
discs no denominator of `J` vanishes, `Re R > -L₀/2`, the points `R` stay off the cuts of `Φ`, and `|J(θ, λ)| ≤ exp M`.
This is steps 1 to 9 of *Why* with all rounding errors 0.

**By hand** (page): that the held numbers lose at most 0.06 against this (steps 2 to 10: the claims about `σ - N u |ŝ|`, the
reserve `10⁻⁹` of the discs, the limits (L)), and that "not a number" gives `+∞` (step 11).
The term `1e-6` of line 224 is left out: it only makes the program's `M` larger.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd4a Common Real
open defect.projected.Pieces (Side Kind)
open models.cell_models (legendreC halfAxes legendre_bound_ellipse)

namespace defect.projected

namespace log_majorant

/-! ### The program without rounding -/

/-- One pair: `(a, α)` and `(l, l_r)`. -/
structure Pair where
  (a l : ℂ)
  (α lr : ℝ)

/-- The numbers of one piece. -/
structure Box where
  (lo hi : Side)
  (tm th xm xh ρm ρh zm zh L0 rc β W : ℝ)
  (Dt Dx q : ℕ)

/-- `spread`, line 180. -/
noncomputable def spread (p : Pair) : ℝ := p.α * cosh (|p.a.im| + p.α)

/-- `side`, lines 184-188: centre. -/
noncomputable def centre (s : Side) (p : Pair) : ℂ :=
  match s.kind with
  | .const => s.v.val
  | .rho => s.v.val * (1 / Complex.sin p.a)
  | .zed => s.v.val * (1 / Complex.cos p.a)

/-- The radius of `reciprocal`, line 159. -/
noncomputable def recip_err (z : ℂ) (r : ℝ) : ℝ := r / (‖z‖ * (‖z‖ - r))

/-- `side`: radius. -/
noncomputable def side_err (s : Side) (p : Pair) : ℝ :=
  match s.kind with
  | .const => 0
  | .rho => s.v.val * recip_err (Complex.sin p.a) (spread p)
  | .zed => s.v.val * recip_err (Complex.cos p.a) (spread p)

/-- `side`: the flag. -/
def side_pole (s : Side) (p : Pair) : Prop :=
  match s.kind with
  | .const => False
  | .rho => ‖Complex.sin p.a‖ - spread p ≤ 0
  | .zed => ‖Complex.cos p.a‖ - spread p ≤ 0

variable (G : Box) (p : Pair)

noncomputable def width : ℂ := centre G.hi p - centre G.lo p
noncomputable def width_err : ℝ := side_err G.lo p + side_err G.hi p
noncomputable def r : ℂ := centre G.lo p + width G p * p.l
noncomputable def r_err : ℝ := side_err G.lo p + width_err G p * (‖p.l‖ + p.lr) + ‖width G p‖ * p.lr

/-- The flags of lines 198-203 that belong to one pair. -/
def bad : Prop :=
  side_pole G.lo p ∨ side_pole G.hi p ∨ ¬ (r G p).re - r_err G p > -G.L0 / 2 ∨
    ¬ (‖r G p - Complex.I * G.rc‖ > r_err G p ∧ ‖r G p + Complex.I * G.rc‖ > r_err G p) ∨
      ‖r G p + G.L0‖ - r_err G p ≤ 0

noncomputable def t : ℂ := 1 - G.L0 * (1 / (r G p + G.L0))
noncomputable def t_err : ℝ := G.L0 * recip_err (r G p + G.L0) (r_err G p)

/-- `bernstein_log`. -/
noncomputable def bern (z : ℂ) (e : ℝ) : ℝ := log (base (max ((‖z - 1‖ + ‖z + 1‖) / 2 + e) 1))

/-- The radius of `disc_product`. -/
noncomputable def prod_err (x : ℂ) (ex : ℝ) (y : ℂ) (ey : ℝ) : ℝ := ‖x‖ * ey + ‖y‖ * ex + ex * ey

/-- Lines 213-214. -/
noncomputable def turn : ℝ :=
  |(1 + Complex.I * (r G p) / G.rc).arg + (1 - Complex.I * (r G p) / G.rc).arg| * G.β / 2 +
    r_err G p * G.β * (‖r G p‖ + r_err G p) /
      ((‖r G p - Complex.I * G.rc‖ - r_err G p) * (‖r G p + Complex.I * G.rc‖ - r_err G p))

noncomputable def trig : ℝ := max (max (‖Complex.sin p.a‖ + spread p) (‖Complex.cos p.a‖ + spread p)) 1

/-- Line 223. -/
noncomputable def size : ℝ :=
  (‖t G p‖ + t_err G p) * 2 * trig p * trig p * (‖Complex.sin p.a‖ + spread p) * (‖width G p‖ + width_err G p) / 2

/-- Lines 217-222 without the size. -/
noncomputable def degrees : ℝ :=
  G.Dt * bern ((t G p - G.tm) / G.th) (t_err G p / G.th) + G.Dx * bern ((Complex.cos p.a - G.xm) / G.xh) (spread p / G.xh) +
    G.q * (bern ((r G p * Complex.sin p.a - G.ρm) / G.ρh) (prod_err (r G p) (r_err G p) (Complex.sin p.a) (spread p) / G.ρh) +
      bern ((r G p * Complex.cos p.a - G.zm) / G.zh) (prod_err (r G p) (r_err G p) (Complex.cos p.a) (spread p) / G.zh)) +
    G.W * turn G p

end log_majorant

open log_majorant in
open Classical in
/-- **`log_majorant`** in exact arithmetic, without the `1e-6`: the largest of the sums, or `+∞` if a flag is set or a size is
0.
The source takes the maximum over 192 pairs; for no pair at all the definition gives `-∞`. -/
noncomputable def log_majorant (G : Box) {n : ℕ} (P : Fin n → Pair) : EReal :=
  Finset.univ.sup fun k => if bad G (P k) ∨ size G (P k) ≤ 0 ∨
      ((∃ j, ¬ |(r G (P j)).im| + r_err G (P j) < G.rc * (9 / 10)) ∧ ∃ j, ¬ (r G (P j)).re - r_err G (P j) > 0)
    then (⊤ : EReal) else ((degrees G (P k) + log (size G (P k)) : ℝ) : EReal)

namespace log_majorant

/-! ### The integrand -/

/-- A side at a complex angle. -/
noncomputable def sideC (s : Side) (θ : ℂ) : ℂ :=
  match s.kind with
  | .const => s.v.val
  | .rho => s.v.val / Complex.sin θ
  | .zed => s.v.val / Complex.cos θ

noncomputable def RC (G : Box) (θ l : ℂ) : ℂ := sideC G.lo θ + (sideC G.hi θ - sideC G.lo θ) * l

noncomputable def tC (G : Box) (R : ℂ) : ℂ := 1 - G.L0 / (R + G.L0)

/-- `Φ`, on the branch that is real for real `R`. -/
noncomputable def PhiC (β rc : ℝ) (R : ℂ) : ℂ :=
  β / 2 * (Complex.log (1 + Complex.I * R / rc) + Complex.log (1 - Complex.I * R / rc))

/-- A fitted polynomial. -/
noncomputable def fitC (G : Box) (C : Fin (G.Dt + 1) → Fin (G.Dx + 1) → ℂ) (t x : ℂ) : ℂ :=
  ∑ a, ∑ b, C a b * legendreC a ((t - G.tm) / G.th) * legendreC b ((x - G.xm) / G.xh)

/-- The three components without the factor `sin θ` of the area. -/
noncomputable def gC (s c : ℂ) (a : Fin 3 → ℂ) : Fin 3 → ℂ
  | 0 => s * (a 0 + a 1 * c)
  | 1 => s * a 2
  | 2 => a 0 * c - a 1 * s ^ 2

/-- `J(θ, λ)`. -/
noncomputable def J (G : Box) (C : Fin 3 → Fin (G.Dt + 1) → Fin (G.Dx + 1) → ℂ) (w : ℝ) (k k' : ℕ) (i : Fin 3) (θ l : ℂ) : ℂ :=
  tC G (RC G θ l) * Complex.sin θ * ((sideC G.hi θ - sideC G.lo θ) / 2) *
    gC (Complex.sin θ) (Complex.cos θ) (fun j => fitC G (C j) (tC G (RC G θ l)) (Complex.cos θ)) i *
    legendreC k ((RC G θ l * Complex.sin θ - G.ρm) / G.ρh) * legendreC k' ((RC G θ l * Complex.cos θ - G.zm) / G.zh) *
    Complex.exp (Complex.I * w * PhiC G.β G.rc (RC G θ l))

/-- For real arguments the polynomials are those of `legendre`. -/
lemma legendreC_real (x : ℝ) : ∀ n : ℕ, legendreC n (x : ℂ) = (legendreExact x n : ℂ) := by
  have r : ∀ n : ℕ, legendreC n (x : ℂ) = ((Cells.legendre n x : ℝ) : ℂ) := by
    intro n
    unfold legendreC Cells.legendre
    have : ((1 - (x : ℂ)) / 2) = algebraMap ℝ ℂ ((1 - x) / 2) := by simp
    rw [this, Polynomial.aeval_algebraMap_apply]
    rfl
  have two : ∀ n : ℕ, Cells.legendre n x = legendreExact x n ∧ Cells.legendre (n + 1) x = legendreExact x (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [legendreExact], by rw [Cells.legendre_one]; simp [legendreExact]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := holds.fields.legendre_rec n x
      rw [ih.1, ih.2] at h
      have n0 : (n : ℝ) + 2 ≠ 0 := by positivity
      simp only [legendreExact]
      field_simp
      push_cast
      linarith
  intro n
  rw [r n, (two n).1]

/-! ### The discs -/

/-- Sine and cosine on a disc, line 180. -/
lemma trig_disc {p : Pair} (α0 : 0 ≤ p.α) {θ : ℂ} (h : ‖θ - p.a‖ ≤ p.α) :
    ‖Complex.sin θ - Complex.sin p.a‖ ≤ spread p ∧ ‖Complex.cos θ - Complex.cos p.a‖ ≤ spread p := by
  have im : ∀ z ∈ Metric.closedBall p.a p.α, cosh z.im ≤ cosh (|p.a.im| + p.α) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Real.cosh_le_cosh, abs_of_nonneg (show 0 ≤ |p.a.im| + p.α by positivity)]
    have a := Complex.abs_im_le_norm (z - p.a)
    rw [Complex.sub_im] at a
    have b := abs_sub_abs_le_abs_sub z.im p.a.im
    linarith
  have m1 : p.a ∈ Metric.closedBall p.a p.α := Metric.mem_closedBall_self α0
  have m2 : θ ∈ Metric.closedBall p.a p.α := by rwa [Metric.mem_closedBall, dist_eq_norm]
  have c0 := cosh_pos (|p.a.im| + p.α)
  have fin : cosh (|p.a.im| + p.α) * ‖θ - p.a‖ ≤ spread p := by
    unfold spread; rw [mul_comm]; exact mul_le_mul_of_nonneg_right h c0.le
  constructor
  · refine ((convex_closedBall p.a p.α).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.sin) (f' := Complex.cos)
      (fun z _ => (Complex.hasDerivAt_sin z).hasDerivWithinAt) (fun z hz => ?_) m1 m2).trans fin
    exact (bounds.second_model_suprema.ellipse.norm_cos_le z).trans (im z hz)
  · refine ((convex_closedBall p.a p.α).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.cos)
      (f' := fun z => -Complex.sin z)
      (fun z _ => (Complex.hasDerivAt_cos z).hasDerivWithinAt) (fun z hz => ?_) m1 m2).trans fin
    rw [norm_neg]
    exact (bounds.second_model_suprema.ellipse.norm_sin_le z).trans (im z hz)

lemma spread_nonneg {p : Pair} (α0 : 0 ≤ p.α) : 0 ≤ spread p := mul_nonneg α0 (cosh_pos _).le

/-- *Step 2*: a side. -/
lemma side_disc {s : Side} (v0 : 0 ≤ s.v.val) {p : Pair} (α0 : 0 ≤ p.α) {θ : ℂ} (h : ‖θ - p.a‖ ≤ p.α) (np : ¬ side_pole s p) :
    ‖sideC s θ - centre s p‖ ≤ side_err s p ∧ 0 ≤ side_err s p ∧ (s.kind = .rho → Complex.sin θ ≠ 0) ∧
      (s.kind = .zed → Complex.cos θ ≠ 0) := by
  obtain ⟨hs, hc⟩ := trig_disc α0 h
  have σ0 := spread_nonneg α0
  have nv : ‖(s.v.val : ℂ)‖ = s.v.val := by rw [Complex.norm_real, norm_eq_abs, abs_of_nonneg v0]
  unfold side_pole at np
  unfold sideC centre side_err recip_err
  cases hk : s.kind with
  | const => simp
  | rho =>
    simp only [hk, not_le] at np ⊢
    obtain ⟨n0, e⟩ := recip_disc (v := s.v.val) hs np
    rw [nv] at e
    refine ⟨by rw [mul_one_div]; exact e, ?_, fun _ => n0, fun h => by simp at h⟩
    exact mul_nonneg v0 (div_nonneg σ0 (mul_nonneg (norm_nonneg _) np.le))
  | zed =>
    simp only [hk, not_le] at np ⊢
    obtain ⟨n0, e⟩ := recip_disc (v := s.v.val) hc np
    rw [nv] at e
    refine ⟨by rw [mul_one_div]; exact e, ?_, fun h => by simp at h, fun _ => n0⟩
    exact mul_nonneg v0 (div_nonneg σ0 (mul_nonneg (norm_nonneg _) np.le))

/-- *Step 3*: the radius. -/
lemma line_disc {c₁ c₂ x₁ x₂ l l' : ℂ} {e₁ e₂ lr : ℝ} (h1 : ‖x₁ - c₁‖ ≤ e₁) (h2 : ‖x₂ - c₂‖ ≤ e₂) (hl : ‖l' - l‖ ≤ lr) :
    ‖(x₁ + (x₂ - x₁) * l') - (c₁ + (c₂ - c₁) * l)‖ ≤ e₁ + (e₁ + e₂) * (‖l‖ + lr) + ‖c₂ - c₁‖ * lr ∧
      ‖(x₂ - x₁) - (c₂ - c₁)‖ ≤ e₁ + e₂ := by
  have w : ‖(x₂ - x₁) - (c₂ - c₁)‖ ≤ e₁ + e₂ := by
    rw [show (x₂ - x₁) - (c₂ - c₁) = (x₂ - c₂) - (x₁ - c₁) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨?_, w⟩
  have e : (x₁ + (x₂ - x₁) * l') - (c₁ + (c₂ - c₁) * l) = (x₁ - c₁) + ((x₂ - x₁) - (c₂ - c₁)) * l' + (c₂ - c₁) * (l' - l) := by ring
  have nl : ‖l'‖ ≤ ‖l‖ + lr := by have := norm_sub_norm_le l' l; linarith
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 ?_)) ?_)
  · rw [norm_mul]; exact mul_le_mul w nl (norm_nonneg _) ((norm_nonneg _).trans w)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)

/-! ### One polynomial -/

lemma base_one {A : ℝ} (h : 1 ≤ A) : 1 ≤ base A := by
  unfold base; linarith [sqrt_nonneg (A * A - 1)]

lemma bern_nonneg (z : ℂ) (e : ℝ) : 0 ≤ bern z e := log_nonneg (base_one (le_max_right _ _))

/-- *Step 1*: `|P_d| ≤ exp(D·bern)` on a disc, for `d ≤ D`. -/
lemma poly_disc {y c : ℂ} {m h e : ℝ} (h0 : 0 < h) (hy : ‖y - c‖ ≤ e) {d D : ℕ} (hd : d ≤ D) :
    ‖legendreC d ((y - m) / h)‖ ≤ exp (D * bern ((c - m) / h) (e / h)) := by
  have near : ‖(y - m) / h - (c - m) / h‖ ≤ e / h := by
    rw [← sub_div, norm_div, Complex.norm_real, norm_eq_abs, abs_of_pos h0, show y - (m : ℂ) - (c - m) = y - c by ring]
    exact div_le_div_of_nonneg_right hy h0.le
  set ξ := (y - m) / (h : ℂ)
  set ξ₀ := (c - m) / (h : ℂ)
  have moved : (‖ξ - 1‖ + ‖ξ + 1‖) / 2 ≤ (‖ξ₀ - 1‖ + ‖ξ₀ + 1‖) / 2 + e / h := by
    have a := norm_add_le (ξ₀ - 1) (ξ - ξ₀)
    have b := norm_add_le (ξ₀ + 1) (ξ - ξ₀)
    rw [show ξ₀ - 1 + (ξ - ξ₀) = ξ - 1 by ring] at a
    rw [show ξ₀ + 1 + (ξ - ξ₀) = ξ + 1 by ring] at b
    linarith
  have one : 1 ≤ (‖ξ - 1‖ + ‖ξ + 1‖) / 2 := by
    have a := norm_sub_le (ξ + 1) (ξ - 1)
    rw [show ξ + 1 - (ξ - 1) = 2 by ring, Complex.norm_two] at a
    linarith
  have ax : halfAxes ξ ≤ base (max ((‖ξ₀ - 1‖ + ‖ξ₀ + 1‖) / 2 + e / h) 1) := by
    have e : halfAxes ξ = base ((‖ξ - 1‖ + ‖ξ + 1‖) / 2) := by unfold halfAxes base; rw [sq]
    rw [e]
    exact base_mono one (moved.trans (le_max_left _ _))
  have b1 := base_one (le_max_right ((‖ξ₀ - 1‖ + ‖ξ₀ + 1‖) / 2 + e / h) 1)
  refine (legendre_bound_ellipse d ξ).trans ((pow_le_pow_left₀ (models.cell_models.halfAxes_nonneg ξ) ax d).trans
    ((pow_le_pow_right₀ b1 hd).trans (le_of_eq ?_)))
  unfold bern
  rw [exp_nat_mul, exp_log (by linarith)]

/-- The three components: `|s| + |s||c| ≤ 2m²` and `|c| + |s|² ≤ 2m²`. -/
lemma comp_size {s c : ℂ} {m A : ℝ} (m1 : 1 ≤ m) (hs : ‖s‖ ≤ m) (hc : ‖c‖ ≤ m) {a : Fin 3 → ℂ} (ha : ∀ j, ‖a j‖ ≤ A) (i : Fin 3) :
    ‖gC s c a i‖ ≤ 2 * m * m * A := by
  have A0 : 0 ≤ A := (norm_nonneg _).trans (ha 0)
  have mm : m ≤ m * m := by nlinarith
  have sm : ‖s‖ ≤ m * m := hs.trans mm
  have cm : ‖c‖ ≤ m * m := hc.trans mm
  have sc : ‖s‖ * ‖c‖ ≤ m * m := mul_le_mul hs hc (norm_nonneg _) (by linarith)
  have ss : ‖s‖ * ‖s‖ ≤ m * m := mul_le_mul hs hs (norm_nonneg _) (by linarith)
  have M0 : 0 ≤ m * m * A := mul_nonneg (by nlinarith) A0
  have t : ∀ {x : ℝ} (j : Fin 3), 0 ≤ x → x ≤ m * m → x * ‖a j‖ ≤ m * m * A := fun j h0 h =>
    mul_le_mul h (ha j) (norm_nonneg _) (h0.trans h)
  fin_cases i
  · change ‖s * (a 0 + a 1 * c)‖ ≤ _
    rw [show s * (a 0 + a 1 * c) = s * a 0 + s * c * a 1 by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    have h1 := t 0 (norm_nonneg s) sm
    have h2 := t 1 (mul_nonneg (norm_nonneg s) (norm_nonneg c)) sc
    linarith
  · change ‖s * a 2‖ ≤ _
    rw [norm_mul]
    have h1 := t 2 (norm_nonneg s) sm
    linarith
  · change ‖a 0 * c - a 1 * s ^ 2‖ ≤ _
    rw [show a 0 * c - a 1 * s ^ 2 = c * a 0 - s * s * a 1 by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    have h1 := t 0 (norm_nonneg c) cm
    have h2 := t 1 (mul_nonneg (norm_nonneg s) (norm_nonneg s)) ss
    linarith

/-! ### The phase -/

/-- *Step 8*: on a disc that stays off the cuts, `|Im Φ| ≤ turn`. -/
lemma phase_disc {β rc e : ℝ} {R r : ℂ} (rc0 : 0 < rc) (β0 : 0 ≤ β) (h : ‖R - r‖ ≤ e)
    (off : ∀ z : ℂ, ‖z - r‖ ≤ e → |z.im| < rc ∨ 0 < z.re) (p1 : e < ‖r - Complex.I * rc‖) (p2 : e < ‖r + Complex.I * rc‖) :
    |(PhiC β rc R).im| ≤ |(1 + Complex.I * r / rc).arg + (1 - Complex.I * r / rc).arg| * β / 2 +
      e * β * (‖r‖ + e) / ((‖r - Complex.I * rc‖ - e) * (‖r + Complex.I * rc‖ - e)) := by
  have e0 : 0 ≤ e := (norm_nonneg _).trans h
  have rcne : (rc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 rc0.ne'
  have G1 : 0 < ‖r - Complex.I * rc‖ - e := by linarith
  have G2 : 0 < ‖r + Complex.I * rc‖ - e := by linarith
  have re1 : ∀ z : ℂ, (Complex.I * z / rc).re = -z.im / rc ∧ (Complex.I * z / rc).im = z.re / rc := by
    intro z
    rw [Complex.div_ofReal_re, Complex.div_ofReal_im]
    simp
  have slit : ∀ z : ℂ, ‖z - r‖ ≤ e → 1 + Complex.I * z / rc ∈ Complex.slitPlane ∧ 1 - Complex.I * z / rc ∈ Complex.slitPlane := by
    intro z hz
    obtain ⟨a, b⟩ := re1 z
    rcases off z hz with q | q
    · obtain ⟨q1, q2⟩ := abs_lt.1 q
      have h1 : z.im / rc < 1 := (div_lt_one rc0).2 q2
      have h2 : -1 < z.im / rc := by rw [lt_div_iff₀ rc0]; linarith
      constructor
      · left; rw [Complex.add_re, a, Complex.one_re, neg_div]; linarith
      · left; rw [Complex.sub_re, a, Complex.one_re, neg_div]; linarith
    · have h1 : 0 < z.re / rc := div_pos q rc0
      constructor
      · right; rw [Complex.add_im, b, Complex.one_im]; linarith
      · right; rw [Complex.sub_im, b, Complex.one_im]; linarith
  have der : ∀ z ∈ Metric.closedBall r e, HasDerivWithinAt (PhiC β rc)
      (β / 2 * (Complex.I / rc / (1 + Complex.I * z / rc) + -(Complex.I / rc) / (1 - Complex.I * z / rc))) (Metric.closedBall r e) z := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    obtain ⟨s1, s2⟩ := slit z hz
    have d0 : HasDerivAt (fun z : ℂ => Complex.I * z / rc) (Complex.I / rc) z := by
      simpa using ((hasDerivAt_id z).const_mul Complex.I).div_const (rc : ℂ)
    have d1 := (d0.const_add 1).clog s1
    have d2 := (d0.const_sub 1).clog s2
    exact ((d1.add d2).const_mul ((β : ℂ) / 2)).hasDerivWithinAt
  have bd : ∀ z ∈ Metric.closedBall r e,
      ‖(β : ℂ) / 2 * (Complex.I / rc / (1 + Complex.I * z / rc) + -(Complex.I / rc) / (1 - Complex.I * z / rc))‖ ≤
        β * (‖r‖ + e) / ((‖r - Complex.I * rc‖ - e) * (‖r + Complex.I * rc‖ - e)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    obtain ⟨s1, s2⟩ := slit z hz
    have n1 := Complex.slitPlane_ne_zero s1
    have n2 := Complex.slitPlane_ne_zero s2
    have l1 : ‖r - Complex.I * rc‖ - e ≤ ‖z - Complex.I * rc‖ := by
      have := norm_sub_norm_le (r - Complex.I * rc) (z - Complex.I * rc)
      rw [show r - Complex.I * rc - (z - Complex.I * rc) = -(z - r) by ring, norm_neg] at this
      linarith
    have l2 : ‖r + Complex.I * rc‖ - e ≤ ‖z + Complex.I * rc‖ := by
      have := norm_sub_norm_le (r + Complex.I * rc) (z + Complex.I * rc)
      rw [show r + Complex.I * rc - (z + Complex.I * rc) = -(z - r) by ring, norm_neg] at this
      linarith
    have z1 : z - Complex.I * rc ≠ 0 := norm_pos_iff.1 (G1.trans_le l1)
    have z2 : z + Complex.I * rc ≠ 0 := norm_pos_iff.1 (G2.trans_le l2)
    have qq : (rc : ℂ) * (rc : ℂ)⁻¹ = 1 := mul_inv_cancel₀ rcne
    have f1 : 1 + Complex.I * z / rc = Complex.I / rc * (z - Complex.I * rc) := by
      linear_combination Complex.I_sq + Complex.I ^ 2 * qq
    have f2 : 1 - Complex.I * z / rc = -(Complex.I / rc) * (z + Complex.I * rc) := by
      linear_combination Complex.I_sq + Complex.I ^ 2 * qq
    have eq : (β : ℂ) / 2 * (Complex.I / rc / (1 + Complex.I * z / rc) + -(Complex.I / rc) / (1 - Complex.I * z / rc)) =
        β * z / ((z - Complex.I * rc) * (z + Complex.I * rc)) := by
      have i0 : Complex.I / rc ≠ 0 := div_ne_zero Complex.I_ne_zero rcne
      rw [f1, f2, div_mul_cancel_left₀ i0, div_mul_cancel_left₀ (neg_ne_zero.2 i0)]
      field_simp
      ring
    rw [eq, norm_div, norm_mul, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg β0]
    have nz : ‖z‖ ≤ ‖r‖ + e := by have := norm_sub_norm_le z r; linarith
    exact div_le_div₀ (mul_nonneg β0 (by positivity)) (mul_le_mul_of_nonneg_left nz β0) (mul_pos G1 G2)
      (mul_le_mul l1 l2 G2.le (norm_nonneg _))
  have mv := (convex_closedBall r e).norm_image_sub_le_of_norm_hasDerivWithin_le der bd (Metric.mem_closedBall_self e0)
    (show R ∈ Metric.closedBall r e by rwa [Metric.mem_closedBall, dist_eq_norm])
  have K0 : 0 ≤ β * (‖r‖ + e) / ((‖r - Complex.I * rc‖ - e) * (‖r + Complex.I * rc‖ - e)) :=
    div_nonneg (mul_nonneg β0 (by positivity)) (mul_pos G1 G2).le
  have mv2 := mv.trans (mul_le_mul_of_nonneg_left h K0)
  have im0 : (PhiC β rc r).im = β / 2 * ((1 + Complex.I * r / rc).arg + (1 - Complex.I * r / rc).arg) := by
    unfold PhiC
    rw [show (β : ℂ) / 2 = ((β / 2 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul, Complex.add_im, Complex.log_im, Complex.log_im]
  have t1 := Complex.abs_im_le_norm (PhiC β rc R - PhiC β rc r)
  rw [Complex.sub_im] at t1
  have t2 := abs_sub_abs_le_abs_sub (PhiC β rc R).im (PhiC β rc r).im
  have t3 : |(PhiC β rc r).im| = |(1 + Complex.I * r / rc).arg + (1 - Complex.I * r / rc).arg| * β / 2 := by
    rw [im0, abs_mul, abs_of_nonneg (by linarith : 0 ≤ β / 2)]; ring
  have t4 : β * (‖r‖ + e) / ((‖r - Complex.I * rc‖ - e) * (‖r + Complex.I * rc‖ - e)) * e =
      e * β * (‖r‖ + e) / ((‖r - Complex.I * rc‖ - e) * (‖r + Complex.I * rc‖ - e)) := by ring
  rw [t4] at mv2
  rw [t3] at t2
  linarith

/-! ### The contract in exact arithmetic -/

/-- What the caller gives. -/
structure Good (G : Box) : Prop where
  lo : 0 ≤ G.lo.v.val
  hi : 0 ≤ G.hi.v.val
  th : 0 < G.th
  xh : 0 < G.xh
  ρh : 0 < G.ρh
  zh : 0 < G.zh
  L0 : 0 < G.L0
  rc : 0 < G.rc
  β : 0 ≤ G.β
  W : 0 ≤ G.W

/-- **The conclusion of `log_majorant` with all rounding errors 0.** `M` is the result, `θ` and `l` lie in the `k`-th pair of
discs, the three coefficient arrays have `Σ|C_ab| ≤ 1`, and `|w| ≤ W`. -/
theorem contract {G : Box} (ok : Good G) {n : ℕ} {P : Fin n → Pair} {M : ℝ} (out : defect.projected.log_majorant G P = (M : EReal))
    (α0 : ∀ k, 0 ≤ (P k).α) (k : Fin n) {θ l : ℂ} (hθ : ‖θ - (P k).a‖ ≤ (P k).α) (hl : ‖l - (P k).l‖ ≤ (P k).lr) :
    ((G.lo.kind = .rho ∨ G.hi.kind = .rho → Complex.sin θ ≠ 0) ∧ (G.lo.kind = .zed ∨ G.hi.kind = .zed → Complex.cos θ ≠ 0) ∧
      RC G θ l + G.L0 ≠ 0 ∧ -G.L0 / 2 < (RC G θ l).re ∧ (|(RC G θ l).im| < G.rc * (9 / 10) ∨ 0 < (RC G θ l).re)) ∧
    ∀ (C : Fin 3 → Fin (G.Dt + 1) → Fin (G.Dx + 1) → ℂ), (∀ i, ∑ a, ∑ b, ‖C i a b‖ ≤ 1) → ∀ w : ℝ, |w| ≤ G.W →
      ∀ d ≤ G.q, ∀ d' ≤ G.q, ∀ i, ‖J G C w d d' i θ l‖ ≤ exp M := by
  classical
  -- no flag is set, and `M` is at least the sum of this pair
  have le : (if bad G (P k) ∨ size G (P k) ≤ 0 ∨
      ((∃ j, ¬ |(r G (P j)).im| + r_err G (P j) < G.rc * (9 / 10)) ∧ ∃ j, ¬ (r G (P j)).re - r_err G (P j) > 0)
      then (⊤ : EReal) else ((degrees G (P k) + log (size G (P k)) : ℝ) : EReal)) ≤ (M : EReal) := by
    rw [← out]
    unfold defect.projected.log_majorant
    exact Finset.le_sup (f := fun k => if bad G (P k) ∨ size G (P k) ≤ 0 ∨
      ((∃ j, ¬ |(r G (P j)).im| + r_err G (P j) < G.rc * (9 / 10)) ∧ ∃ j, ¬ (r G (P j)).re - r_err G (P j) > 0)
      then (⊤ : EReal) else ((degrees G (P k) + log (size G (P k)) : ℝ) : EReal)) (Finset.mem_univ k)
  split_ifs at le with flag
  · exact absurd le (by simp)
  rw [EReal.coe_le_coe_iff] at le
  push Not at flag
  obtain ⟨nb, sz, strip⟩ := flag
  unfold bad at nb
  push Not at nb
  obtain ⟨np1, np2, half, ⟨pole1, pole2⟩, shift⟩ := nb
  set p := P k with hp
  have σ0 := spread_nonneg (α0 k)
  rw [← hp] at σ0
  obtain ⟨hs, hc⟩ := trig_disc (α0 k) hθ
  rw [← hp] at hs hc
  obtain ⟨a1, a2, a3, a4⟩ := side_disc ok.lo (α0 k) hθ np1
  obtain ⟨b1, b2, b3, b4⟩ := side_disc ok.hi (α0 k) hθ np2
  obtain ⟨hR, hw⟩ := line_disc a1 b1 hl
  change ‖RC G θ l - r G p‖ ≤ r_err G p at hR
  change ‖sideC G.hi θ - sideC G.lo θ - width G p‖ ≤ width_err G p at hw
  set R := RC G θ l with hRdef
  set e := r_err G p with he
  have e0 : 0 ≤ e := (norm_nonneg _).trans hR
  have rez : ∀ z : ℂ, ‖z - r G p‖ ≤ e → (r G p).re - e ≤ z.re ∧ |z.im| ≤ |(r G p).im| + e := by
    intro z hz
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm (z - r G p)).trans hz)).1
    have h2 := (Complex.abs_im_le_norm (z - r G p)).trans hz
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    have h3 := abs_sub_abs_le_abs_sub z.im (r G p).im
    exact ⟨by linarith, by linarith⟩
  have off : ∀ z : ℂ, ‖z - r G p‖ ≤ e → |z.im| < G.rc * (9 / 10) ∨ 0 < z.re := by
    intro z hz
    obtain ⟨h1, h2⟩ := rez z hz
    by_cases c : |(r G p).im| + e < G.rc * (9 / 10)
    · exact Or.inl (by linarith)
    · have := strip ⟨k, not_lt.1 c⟩ k
      exact Or.inr (by rw [← hp, ← he] at this; linarith)
  have dR : ‖R + G.L0 - (r G p + G.L0)‖ ≤ e := by rw [add_sub_add_right_eq_sub]; exact hR
  obtain ⟨ne, dt⟩ := recip_disc (v := (G.L0 : ℂ)) dR shift
  refine ⟨⟨fun h => h.elim a3 b3, fun h => h.elim a4 b4, ne, by have := (rez R hR).1; linarith, off R hR⟩, ?_⟩
  intro C hC w hW d hd d' hd' i
  -- the discs of `t`, `ρ`, `z`
  have ht : ‖tC G R - t G p‖ ≤ t_err G p := by
    unfold tC t t_err recip_err
    rw [show (1 : ℂ) - G.L0 / (R + G.L0) - (1 - G.L0 * (1 / (r G p + G.L0))) =
      -(G.L0 / (R + G.L0) - G.L0 / (r G p + G.L0)) by ring, norm_neg]
    rwa [Complex.norm_real, norm_eq_abs, abs_of_pos ok.L0] at dt
  have hρ := product_disc hR hs
  have hz := product_disc hR hc
  have P1 := poly_disc (m := G.ρm) ok.ρh hρ hd
  have P2 := poly_disc (m := G.zm) ok.zh hz hd'
  -- the fit
  have fits : ∀ j, ‖fitC G (C j) (tC G R) (Complex.cos θ)‖ ≤
      exp (G.Dt * bern ((t G p - G.tm) / G.th) (t_err G p / G.th)) * exp (G.Dx * bern ((Complex.cos p.a - G.xm) / G.xh) (spread p / G.xh)) := by
    intro j
    unfold fitC
    set A := exp (G.Dt * bern ((t G p - G.tm) / G.th) (t_err G p / G.th))
    set B := exp (G.Dx * bern ((Complex.cos p.a - G.xm) / G.xh) (spread p / G.xh))
    have each : ∀ a b, ‖C j a b * legendreC a ((tC G R - G.tm) / G.th) * legendreC b ((Complex.cos θ - G.xm) / G.xh)‖ ≤
        ‖C j a b‖ * (A * B) := by
      intro a b
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (poly_disc ok.th ht (Nat.lt_succ_iff.1 a.isLt))
        (poly_disc ok.xh hc (Nat.lt_succ_iff.1 b.isLt)) (norm_nonneg _) (exp_pos _).le) (norm_nonneg _)
    refine (norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => each a b).trans ?_
    rw [show ∑ a, ∑ b, ‖C j a b‖ * (A * B) = (∑ a, ∑ b, ‖C j a b‖) * (A * B) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm]
    exact mul_le_of_le_one_left (mul_pos (exp_pos _) (exp_pos _)).le (hC j)
  -- the sizes
  have ns : ‖Complex.sin θ‖ ≤ ‖Complex.sin p.a‖ + spread p := by have := norm_sub_norm_le (Complex.sin θ) (Complex.sin p.a); linarith
  have nc : ‖Complex.cos θ‖ ≤ ‖Complex.cos p.a‖ + spread p := by have := norm_sub_norm_le (Complex.cos θ) (Complex.cos p.a); linarith
  have nt : ‖tC G R‖ ≤ ‖t G p‖ + t_err G p := by have := norm_sub_norm_le (tC G R) (t G p); linarith
  have nw : ‖(sideC G.hi θ - sideC G.lo θ) / 2‖ ≤ (‖width G p‖ + width_err G p) / 2 := by
    rw [norm_div, Complex.norm_two]
    have := norm_sub_norm_le (sideC G.hi θ - sideC G.lo θ) (width G p)
    linarith
  have m1 : 1 ≤ trig p := le_max_right _ _
  have gs := comp_size m1 (ns.trans ((le_max_left _ _).trans (le_max_left _ _))) (nc.trans ((le_max_right _ _).trans (le_max_left _ _))) fits i
  -- the phase
  have ph : ‖Complex.exp (Complex.I * w * PhiC G.β G.rc R)‖ ≤ exp (G.W * turn G p) := by
    have im := phase_disc ok.rc ok.β hR (fun z hz => (off z hz).imp (fun h => h.trans (by linarith [ok.rc])) id) pole1 pole2
    change _ ≤ turn G p at im
    rw [Complex.norm_exp, show Complex.I * w * PhiC G.β G.rc R = Complex.I * ((w : ℂ) * PhiC G.β G.rc R) by ring, Complex.I_mul_re,
      Complex.im_ofReal_mul]
    refine exp_le_exp.2 ((neg_le_abs _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul hW im (abs_nonneg _) ok.W
  -- together
  have key : ‖J G C w d d' i θ l‖ ≤ size G p * exp (degrees G p) := by
    unfold J
    rw [← hRdef]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    have t0 := (norm_nonneg _).trans nt
    have s0 := (norm_nonneg _).trans ns
    have w0 := (norm_nonneg _).trans nw
    have g0 := (norm_nonneg _).trans gs
    refine (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul nt ns (norm_nonneg _) t0) nw (norm_nonneg _)
      (mul_nonneg t0 s0)) gs (norm_nonneg _) (mul_nonneg (mul_nonneg t0 s0) w0)) P1 (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg t0 s0) w0) g0)) P2 (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg t0 s0) w0) g0) (exp_pos _).le)) ph (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg t0 s0) w0) g0) (exp_pos _).le) (exp_pos _).le)).trans (le_of_eq ?_)
    unfold size degrees
    rw [exp_add, exp_add, exp_add, mul_add (G.q : ℝ), exp_add]
    unfold prod_err
    ring
  refine key.trans ?_
  rw [← exp_log sz, ← exp_add]
  exact exp_le_exp.2 (by linarith)

end log_majorant

end defect.projected

#print axioms defect.projected.log_majorant.contract
