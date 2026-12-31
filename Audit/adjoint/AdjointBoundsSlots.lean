import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# `adjoint/adjoint_defect.py`: `AdjointFormulas.slots`

Page: `adjoint_defect.md`, lines 45-125 of the program. These are exact formulas; there is no rounding. The program
evaluates them with balls. That the balls enclose the formulas is not in Lean (`arith/balls.md`).

The variables are `t = ln R` (so `D = R d/dR = d/dt`), `x = cos θ` and the azimuth. A mode depends on the azimuth
by `e^{i o φ}`, so `d/dφ` is the factor `i o`. `s = sin θ`, `q = s^2`, `d/dθ = -s d/dx`.

The operators `Spherical.curl`, `lap`, `divR`, `grad` below are the textbook formulas in spherical coordinates.
They are taken as the meaning of curl, Laplacian, divergence and gradient; that they agree with the Cartesian ones
is not in Lean.
-/

namespace adjoint.adjoint_defect

open Complex

/-! ## The operators -/

namespace Spherical

/-- `s = sin θ` as a function of `x = cos θ`. -/
noncomputable def s (x : ℝ) : ℂ := (Real.sqrt (1 - x ^ 2) : ℂ)

/-- `d/dθ = -s d/dx`. -/
noncomputable def dθ (f : ℝ → ℂ) (x : ℝ) : ℂ := -(s x) * deriv f x

/-- `curl (v1, v2, v3)` in the directions `e_R, e_θ, e_φ`. -/
noncomputable def curl (o : ℝ) (v1 v2 v3 : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ × ℂ × ℂ :=
  ((Real.exp (-t) : ℂ) * ((dθ (fun y => s y * v3 t y) x - I * o * v2 t x) / s x),
   (Real.exp (-t) : ℂ) * (I * o * v1 t x / s x - (v3 t x + deriv (fun τ => v3 τ x) t)),
   (Real.exp (-t) : ℂ) * ((v2 t x + deriv (fun τ => v2 τ x) t) - dθ (v1 t) x))

/-- The Laplacian of one Cartesian part. -/
noncomputable def lap (o : ℝ) (f : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  (Real.exp (-t) : ℂ) ^ 2 * (deriv (fun τ => deriv (fun σ => f σ x) τ) t + deriv (fun τ => f τ x) t +
    dθ (fun y => s y * dθ (f t) y) x / s x - (o : ℂ) ^ 2 / s x ^ 2 * f t x)

/-- The divergence of `(v1, v2, 0)`. -/
noncomputable def divR (v1 v2 : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  (Real.exp (-t) : ℂ) * (2 * v1 t x + deriv (fun τ => v1 τ x) t + dθ (fun y => s y * v2 t y) x / s x)

/-- The gradient of a scalar. -/
noncomputable def grad (o : ℝ) (p : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ × ℂ × ℂ :=
  ((Real.exp (-t) : ℂ) * deriv (fun τ => p τ x) t,
   (Real.exp (-t) : ℂ) * dθ (p t) x,
   (Real.exp (-t) : ℂ) * (I * o * p t x / s x))

end Spherical

/-- A scalar with all its derivatives: `f a b` is `D^a d_x^b` of it. -/
structure Jets where
  f : ℕ → ℕ → ℝ → ℝ → ℂ
  dt : ∀ a b t x, HasDerivAt (fun τ => f a b τ x) (f (a + 1) b t x) t
  dx : ∀ a b t x, HasDerivAt (fun y => f a b t y) (f a (b + 1) t x) x

/-- The values of the jets at one point. -/
def Jets.at (j : Jets) (t x : ℝ) : ℕ → ℕ → ℂ := fun a b => j.f a b t x

/-! ## The formulas of the program -/

/-- The kind of the slots. `U w0` is "U" followed by `w0`. -/
inductive SlotKind | W | AL | X | U (w0 : ℚ)

/-- What `slots` reads, at one point. `vel` is: some field of the call is not a pressure. `o` is the order of the key
for the velocity kinds (`ik = i o`), `kk` the integer order of the key for "U". `dlam` is the time and transport
term from `spherical`. -/
structure SlotData where
  x : ℂ
  r_inv : ℂ
  o : ℂ
  kk : ℂ
  vel : Bool
  a : ℕ → ℕ → ℂ
  b : ℕ → ℕ → ℂ
  c : ℕ → ℕ → ℂ
  dlam : Fin 3 → ℂ
  pr : ℕ → ℕ → ℂ
  theta : Fin 3 → ℕ → ℕ → ℂ
  phi : Fin 3 → ℕ → ℕ → ℂ
  flr : Fin 3 → ℕ → ℕ → ℂ
  flt : Fin 3 → ℕ → ℕ → ℂ

namespace AdjointFormulas.slots

variable (d : SlotData)

def q : ℂ := 1 - d.x ^ 2
noncomputable def q_inv : ℂ := (q d)⁻¹
noncomputable def ik : ℂ := I * d.o

/-- `dx_q(F, a, b)`: the `b`-th derivative in `x` of `q F`, by Leibniz. -/
def dx_q (F : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  q d * F a b - (if b = 0 then 0 else 2 * b * d.x * F a (b - 1)) -
    (if b ≤ 1 then 0 else b * (b - 1) * F a (b - 2))

noncomputable def w1 : ℂ := -dx_q d d.c 0 1 - ik d * d.b 0 0
noncomputable def w2 : ℂ := ik d * (q_inv d * d.a 0 0) - d.c 1 0 - d.c 0 0
def w3 : ℂ := d.b 1 0 + d.b 0 0 + d.a 0 1

/-- Lines 99-109: `r2` times the second curl. -/
noncomputable def second (i : Fin 3) : ℂ :=
  let w1_x := -dx_q d d.c 0 2 - ik d * d.b 0 1
  let Dw2 := ik d * (q_inv d * d.a 1 0) - d.c 2 0 - d.c 1 0
  let Dw3 := d.b 2 0 + d.b 1 0 + d.a 1 1
  let w3_x := d.b 1 1 + d.b 0 1 + d.a 0 2
  (d.r_inv * d.r_inv) *
    ![-(q d * w3_x - (2 * d.x) * w3 d) - ik d * w2 d, ik d * (q_inv d * w1 d) - Dw3, Dw2 + w1_x] i

/-- Lines 116-118. -/
noncomputable def grad_p (i : Fin 3) : ℂ := ![d.pr 1 0, -d.pr 0 1, ik d * (q_inv d * d.pr 0 0)] i

/-- Lines 82-120: the slots 12-14 of the kinds "AL" and "X". -/
noncomputable def curl_curl (kind : SlotKind) (i : Fin 3) : ℂ :=
  match kind with
  | .AL => (if d.vel then second d i - d.dlam i - (![d.a, d.b, d.c] i) 0 0 * (1 / 2) else 0) +
      d.r_inv * grad_p d i
  | _ => if d.vel then second d i else 0

def lateral (c : Fin 3) : Bool := decide (c.val < 2)
def order (c : Fin 3) : ℂ := d.kk + ![1, -1, 0] c
def m2 (c : Fin 3) : ℂ := if lateral c then 1 - order d c * order d c else -(order d c * order d c)

/-- Lines 63-70. -/
noncomputable def laplacian (c : Fin 3) (f : ℕ → ℕ → ℂ) : ℂ :=
  (d.r_inv * d.r_inv) * (f 2 0 + f 1 0 + q d * f 0 2 - (if lateral c then 4 else 2) * (d.x * f 0 1) -
    (if lateral c then 2 * f 0 0 else 0) + m2 d c * (q_inv d * f 0 0))

def div (c : Fin 3) : ℂ :=
  d.flr c 1 0 + 2 * d.flr c 0 0 - q d * d.flt c 0 1 + (if lateral c then 3 else 2) * (d.x * d.flt c 0 0)

/-- Lines 49-81: the slot `3 g + c` of "U". -/
noncomputable def potential (w0 : ℚ) (g : ℕ) (c : Fin 3) : ℂ :=
  match g with
  | 0 => laplacian d c (d.theta c) + (w0 : ℂ) * laplacian d c (d.phi c) - d.r_inv * div d c
  | 1 => d.theta c 0 0
  | 2 => d.phi c 1 0
  | 3 => if lateral c then q d * d.phi c 0 1 - d.x * d.phi c 0 0 else d.phi c 0 1
  | 4 => if lateral c then order d c * d.phi c 0 0 else order d c * (q_inv d * d.phi c 0 0)
  | 5 => d.flr c 0 0
  | 6 => d.flt c 0 0
  | _ => 0

end AdjointFormulas.slots

open AdjointFormulas.slots in
/-- The formula of slot number `slot`; 0 if there is none. -/
noncomputable def AdjointFormulas.slots (kind : SlotKind) (d : SlotData) (slot : ℕ) : ℂ :=
  let c : Fin 3 := ⟨slot % 3, Nat.mod_lt _ (by norm_num)⟩
  let f := ![d.a, d.b, d.c]
  match kind with
  | .U w0 => potential d w0 (slot / 3) c
  | _ =>
    match slot / 3, kind with
    | 4, .W => ![w1 d, w2 d, w3 d] c * (if d.vel then 1 else 0)
    | 4, _ => curl_curl d kind c
    | 5, .W => if slot = 15 ∧ d.vel then ik d * (q_inv d * d.a 0 0) else 0
    | _, .X => 0
    | 0, _ => if d.vel then ![d.a 0 0, d.a 1 0, d.a 0 1] c else 0
    | 1, _ => if d.vel then ![d.b 0 0, d.b 1 0, d.b 0 1] c else 0
    | 2, _ => if d.vel then ![d.c 0 0, d.c 1 0, d.c 0 1] c else 0
    | 3, _ => if d.vel then ik d * f c 0 0 else 0
    | _, _ => 0

/-! ## Statement -/

/-- The point data of the program for the jets at `(t, x)`. -/
noncomputable def atPoint (t x o kk : ℝ) (vel : Bool) (A B C P : Jets) (dlam : Fin 3 → ℂ)
    (Th Ph Fr Ft : Fin 3 → Jets) : SlotData where
  x := x
  r_inv := Real.exp (-t)
  o := o
  kk := kk
  vel := vel
  a := A.at t x
  b := B.at t x
  c := C.at t x
  dlam := dlam
  pr := P.at t x
  theta := fun c => (Th c).at t x
  phi := fun c => (Ph c).at t x
  flr := fun c => (Fr c).at t x
  flt := fun c => (Ft c).at t x

/-- The order of the parts `+`, `-`, `z` of a potential. -/
def partOrder (kk : ℝ) : Fin 3 → ℝ := ![kk + 1, kk - 1, kk]

/-- The vector `(A, s B, s C)`. -/
noncomputable def vec (A B C : Jets) : (ℝ → ℝ → ℂ) × (ℝ → ℝ → ℂ) × (ℝ → ℝ → ℂ) :=
  (A.f 0 0, fun t x => Spherical.s x * B.f 0 0 t x, fun t x => Spherical.s x * C.f 0 0 t x)

/-- `curl` of a triple. -/
noncomputable def curlV (o : ℝ) (v : (ℝ → ℝ → ℂ) × (ℝ → ℝ → ℂ) × (ℝ → ℝ → ℂ)) :
    (ℝ → ℝ → ℂ) × (ℝ → ℝ → ℂ) × (ℝ → ℝ → ℂ) :=
  (fun t x => (Spherical.curl o v.1 v.2.1 v.2.2 t x).1, fun t x => (Spherical.curl o v.1 v.2.1 v.2.2 t x).2.1,
    fun t x => (Spherical.curl o v.1 v.2.1 v.2.2 t x).2.2)

open Spherical in
/-- Off the axis, for every point:
* "W": slots 12-14 are `R curl V`, the second and third part divided by `s`, for `V = (A, sB, sC)`; slot 15 is
  `i o A / q`;
* "X": slots 12-14 are `curl curl V`, divided in the same way;
* "AL": slots 12-14 are `curl curl V - Λ - V/2 + grad π`; with no field but pressures they are `grad π`;
* "U": slots 0-2 are `Δθ + w0 Δφ - div f`; for the parts `+` and `-` a factor `s` is taken out.
The other slots are single jets, as the definition shows. -/
def AdjointFormulas.slots.Contract : Prop :=
  ∀ (t x o kk : ℝ), |x| < 1 → ∀ (A B C P : Jets) (dlam : Fin 3 → ℂ) (Th Ph Fr Ft : Fin 3 → Jets),
    let d := fun vel => atPoint t x o kk vel A B C P dlam Th Ph Fr Ft
    let R : ℂ := Real.exp t
    let w := curlV o (vec A B C)
    let cc := curlV o w
    let g := grad o (P.f 0 0) t x
    (R * w.1 t x = AdjointFormulas.slots .W (d true) 12 ∧
      R * w.2.1 t x = s x * AdjointFormulas.slots .W (d true) 13 ∧
      R * w.2.2 t x = s x * AdjointFormulas.slots .W (d true) 14 ∧
      AdjointFormulas.slots .W (d true) 15 = I * o * A.f 0 0 t x / s x ^ 2) ∧
    (cc.1 t x = AdjointFormulas.slots .X (d true) 12 ∧
      cc.2.1 t x = s x * AdjointFormulas.slots .X (d true) 13 ∧
      cc.2.2 t x = s x * AdjointFormulas.slots .X (d true) 14) ∧
    (cc.1 t x - dlam 0 - A.f 0 0 t x / 2 + g.1 = AdjointFormulas.slots .AL (d true) 12 ∧
      cc.2.1 t x - s x * (dlam 1 + B.f 0 0 t x / 2) + g.2.1 = s x * AdjointFormulas.slots .AL (d true) 13 ∧
      cc.2.2 t x - s x * (dlam 2 + C.f 0 0 t x / 2) + g.2.2 = s x * AdjointFormulas.slots .AL (d true) 14) ∧
    (g.1 = AdjointFormulas.slots .AL (d false) 12 ∧ g.2.1 = s x * AdjointFormulas.slots .AL (d false) 13 ∧
      g.2.2 = s x * AdjointFormulas.slots .AL (d false) 14) ∧
    (∀ (w0 : ℚ),
      (∀ c : Fin 3, c.val < 2 →
        lap (partOrder kk c) (fun t x => s x * (Th c).f 0 0 t x) t x +
            w0 * lap (partOrder kk c) (fun t x => s x * (Ph c).f 0 0 t x) t x -
            divR (fun t x => s x * (Fr c).f 0 0 t x) (fun t x => s x ^ 2 * (Ft c).f 0 0 t x) t x
          = s x * AdjointFormulas.slots (.U w0) (d true) c.val) ∧
      lap (partOrder kk 2) ((Th 2).f 0 0) t x + w0 * lap (partOrder kk 2) ((Ph 2).f 0 0) t x -
          divR ((Fr 2).f 0 0) (fun t x => s x * (Ft 2).f 0 0 t x) t x
        = AdjointFormulas.slots (.U w0) (d true) 2)

/-! ## Proof -/

section
open Spherical Filter Topology

variable {x : ℝ}

private lemma q_pos (h : |x| < 1) : 0 < 1 - x ^ 2 := by
  have := pow_lt_one₀ (abs_nonneg x) h (two_ne_zero)
  rw [sq_abs] at this
  linarith

private lemma s_ne (h : |x| < 1) : s x ≠ 0 := by
  unfold s
  exact_mod_cast (Real.sqrt_pos.2 (q_pos h)).ne'

private lemma s_sq (h : |x| < 1) : s x ^ 2 = 1 - (x : ℂ) ^ 2 := by
  unfold s
  rw [← ofReal_pow, Real.sq_sqrt (q_pos h).le]
  push_cast
  ring

private lemma s_deriv (h : |x| < 1) : HasDerivAt s (-(x : ℂ) / s x) x := by
  have inner : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_sub 1
    simpa using this
  have := (inner.sqrt (q_pos h).ne').ofReal_comp
  refine this.congr_deriv ?_
  unfold s
  push_cast
  field_simp

private lemma near (h : |x| < 1) : ∀ᶠ y in 𝓝 x, |y| < 1 :=
  (isOpen_lt continuous_abs continuous_const).mem_nhds h

/-- The first curl of `(A, s B, s C)` needs only the first derivatives at the point. -/
private lemma curl_of (o t : ℝ) (h : |x| < 1) {A B C : ℝ → ℝ → ℂ} {Ax Bt Ct Cx : ℂ}
    (hA : HasDerivAt (A t) Ax x) (hB : HasDerivAt (fun τ => B τ x) Bt t)
    (hC : HasDerivAt (fun τ => C τ x) Ct t) (hCx : HasDerivAt (C t) Cx x) :
    curl o A (fun t x => s x * B t x) (fun t x => s x * C t x) t x =
      ((Real.exp (-t) : ℂ) * (-((1 - (x : ℂ) ^ 2) * Cx - 2 * x * C t x) - I * o * B t x),
       (Real.exp (-t) : ℂ) * (s x * (I * o * A t x / (1 - (x : ℂ) ^ 2) - C t x - Ct)),
       (Real.exp (-t) : ℂ) * (s x * (B t x + Bt + Ax))) := by
  have sne := s_ne h
  have sq := s_sq h
  have d3 : deriv (fun y => s y * (s y * C t y)) x = (1 - (x : ℂ) ^ 2) * Cx - 2 * x * C t x := by
    have := (s_deriv h).mul ((s_deriv h).mul hCx)
    refine this.deriv.trans ?_
    simp only [Pi.mul_apply]
    rw [← sq]
    field_simp
    ring
  unfold curl dθ
  dsimp only
  rw [d3, (hC.const_mul (s x)).deriv, (hB.const_mul (s x)).deriv, hA.deriv, ← sq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    field_simp
    try ring
  · dsimp only
    field_simp
    try ring
  · dsimp only
    try ring

/-- Curls of fields that agree off the axis agree off the axis. -/
private lemma curl_congr (o t : ℝ) (h : |x| < 1) {a b c a' b' c' : ℝ → ℝ → ℂ}
    (ha : ∀ t y, |y| < 1 → a t y = a' t y) (hb : ∀ t y, |y| < 1 → b t y = b' t y)
    (hc : ∀ t y, |y| < 1 → c t y = c' t y) : curl o a b c t x = curl o a' b' c' t x := by
  have e3 : deriv (fun y => s y * c t y) x = deriv (fun y => s y * c' t y) x :=
    EventuallyEq.deriv_eq ((near h).mono fun y hy => by simp only [hc t y hy])
  have e1 : deriv (a t) x = deriv (a' t) x := EventuallyEq.deriv_eq ((near h).mono fun y hy => ha t y hy)
  have fb : (fun τ => b τ x) = fun τ => b' τ x := funext fun τ => hb τ x h
  have fc : (fun τ => c τ x) = fun τ => c' τ x := funext fun τ => hc τ x h
  unfold curl dθ
  rw [e3, e1, fb, fc, ha t x h, hb t x h, hc t x h]

private lemma exp_neg_deriv (t : ℝ) : HasDerivAt (fun τ => (Real.exp (-τ) : ℂ)) (-(Real.exp (-t) : ℂ)) t := by
  have := ((hasDerivAt_neg t).exp).ofReal_comp
  refine this.congr_deriv ?_
  push_cast
  ring

/-- The second curl of `(A, s B, s C)`. -/
private lemma curl_curl_of (o t : ℝ) (h : |x| < 1) (A B C : Jets) :
    let cc := curlV o (curlV o (vec A B C))
    let r : ℂ := Real.exp (-t)
    let q : ℂ := 1 - (x : ℂ) ^ 2
    let W1 : ℂ := -(q * C.f 0 1 t x - 2 * x * C.f 0 0 t x) - I * o * B.f 0 0 t x
    let W2 : ℂ := I * o * A.f 0 0 t x / q - C.f 0 0 t x - C.f 1 0 t x
    let W3 : ℂ := B.f 0 0 t x + B.f 1 0 t x + A.f 0 1 t x
    cc.1 t x = r ^ 2 * (-(q * (B.f 0 1 t x + B.f 1 1 t x + A.f 0 2 t x) - 2 * x * W3) - I * o * W2) ∧
    cc.2.1 t x = s x * (r ^ 2 * (I * o * W1 / q - (B.f 1 0 t x + B.f 2 0 t x + A.f 1 1 t x))) ∧
    cc.2.2 t x = s x * (r ^ 2 * ((I * o * A.f 1 0 t x / q - C.f 1 0 t x - C.f 2 0 t x) +
      (-(q * C.f 0 2 t x - 4 * x * C.f 0 1 t x - 2 * C.f 0 0 t x) - I * o * B.f 0 1 t x))) := by
  intro cc r q W1 W2 W3
  -- the first curl is `(e^-t w1, s e^-t w2, s e^-t w3)` off the axis
  set V1 : ℝ → ℝ → ℂ := fun t y => (Real.exp (-t) : ℂ) *
    (-((1 - (y : ℂ) ^ 2) * C.f 0 1 t y - 2 * y * C.f 0 0 t y) - I * o * B.f 0 0 t y) with hV1
  set V2 : ℝ → ℝ → ℂ := fun t y => (Real.exp (-t) : ℂ) *
    (I * o * A.f 0 0 t y / (1 - (y : ℂ) ^ 2) - C.f 0 0 t y - C.f 1 0 t y) with hV2
  set V3 : ℝ → ℝ → ℂ := fun t y => (Real.exp (-t) : ℂ) * (B.f 0 0 t y + B.f 1 0 t y + A.f 0 1 t y) with hV3
  have first : ∀ t y : ℝ, |y| < 1 → curl o (vec A B C).1 (vec A B C).2.1 (vec A B C).2.2 t y =
      (V1 t y, s y * V2 t y, s y * V3 t y) := by
    intro t y hy
    unfold vec
    rw [curl_of o t hy (A.dx 0 0 t y) (B.dt 0 0 t y) (C.dt 0 0 t y) (C.dx 0 0 t y)]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [hV2, hV3] <;> ring
  have second : curl o (curlV o (vec A B C)).1 (curlV o (vec A B C)).2.1 (curlV o (vec A B C)).2.2 t x =
      curl o V1 (fun t y => s y * V2 t y) (fun t y => s y * V3 t y) t x := by
    refine curl_congr o t h (fun t y hy => ?_) (fun t y hy => ?_) (fun t y hy => ?_) <;>
      simp only [curlV, first t y hy]
  have qne : q ≠ 0 := by
    have := pow_ne_zero 2 (s_ne h)
    rwa [s_sq h] at this
  have yd : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have qd : HasDerivAt (fun y : ℝ => 1 - (y : ℂ) ^ 2) (-(2 * (x : ℂ))) x := by
    have := (yd.pow 2).const_sub 1
    refine this.congr_deriv ?_
    simp
  have d1 : HasDerivAt (V1 t) (r * (-(q * C.f 0 2 t x - 4 * x * C.f 0 1 t x - 2 * C.f 0 0 t x) -
      I * o * B.f 0 1 t x)) x := by
    have p := ((qd.mul (C.dx 0 1 t x)).sub ((yd.const_mul 2).mul (C.dx 0 0 t x))).neg.sub
      ((B.dx 0 0 t x).const_mul (I * o))
    refine (p.const_mul r).congr_deriv ?_
    simp only [q]
    ring
  have d3 : HasDerivAt (fun τ => V3 τ x) (r * (B.f 1 0 t x + B.f 2 0 t x + A.f 1 1 t x - W3)) t := by
    have p := (exp_neg_deriv t).mul (((B.dt 0 0 t x).add (B.dt 1 0 t x)).add (A.dt 0 1 t x))
    refine p.congr_deriv ?_
    simp only [r, W3, Pi.add_apply]
    ring
  have d3x : HasDerivAt (V3 t) (r * (B.f 0 1 t x + B.f 1 1 t x + A.f 0 2 t x)) x :=
    ((((B.dx 0 0 t x).add (B.dx 1 0 t x)).add (A.dx 0 1 t x)).const_mul r)
  have d2 : HasDerivAt (fun τ => V2 τ x)
      (r * (I * o * A.f 1 0 t x / q - C.f 1 0 t x - C.f 2 0 t x - W2)) t := by
    have p := (exp_neg_deriv t).mul
      (((((A.dt 0 0 t x).const_mul (I * o)).div_const q).sub (C.dt 0 0 t x)).sub (C.dt 1 0 t x))
    refine p.congr_deriv ?_
    simp only [r, W2, Pi.sub_apply]
    ring
  have key := curl_of o t h (A := V1) (B := V2) (C := V3) d1 d2 d3 d3x
  rw [← second] at key
  have e1 := congrArg Prod.fst key
  have e2 := congrArg (fun p => p.2.1) key
  have e3 := congrArg (fun p => p.2.2) key
  dsimp only at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · refine e1.trans ?_
    simp only [hV2, hV3, r, q, W2, W3]
    ring
  · refine e2.trans ?_
    simp only [hV1, hV3, r, q, W1, W3]
    ring
  · refine e3.trans ?_
    simp only [hV2, r, q, W2]
    ring

private lemma grad_of (o t : ℝ) (P : Jets) :
    grad o (P.f 0 0) t x = ((Real.exp (-t) : ℂ) * P.f 1 0 t x, (Real.exp (-t) : ℂ) * (-(s x) * P.f 0 1 t x),
      (Real.exp (-t) : ℂ) * (I * o * P.f 0 0 t x / s x)) := by
  unfold grad dθ
  rw [(P.dt 0 0 t x).deriv, (P.dx 0 0 t x).deriv]

private lemma lap_z (o t : ℝ) (h : |x| < 1) (g : Jets) :
    lap o (g.f 0 0) t x = (Real.exp (-t) : ℂ) ^ 2 * (g.f 2 0 t x + g.f 1 0 t x +
      (1 - (x : ℂ) ^ 2) * g.f 0 2 t x - 2 * x * g.f 0 1 t x - (o : ℂ) ^ 2 * g.f 0 0 t x / (1 - (x : ℂ) ^ 2)) := by
  have sne := s_ne h
  have sq := s_sq h
  have dd : deriv (fun τ => deriv (fun σ => g.f 0 0 σ x) τ) t = g.f 2 0 t x := by
    have e : (fun τ => deriv (fun σ => g.f 0 0 σ x) τ) = fun τ => g.f 1 0 τ x :=
      funext fun τ => (g.dt 0 0 τ x).deriv
    rw [e, (g.dt 1 0 t x).deriv]
  have ex : (fun y => s y * dθ (g.f 0 0 t) y) = fun y => -(s y * (s y * g.f 0 1 t y)) := by
    funext y
    unfold dθ
    rw [(g.dx 0 0 t y).deriv]
    ring
  have dx := (((s_deriv h).mul ((s_deriv h).mul (g.dx 0 1 t x))).neg).deriv
  have dx' : deriv (fun y => -(s y * (s y * g.f 0 1 t y))) x =
      -((1 - (x : ℂ) ^ 2) * g.f 0 2 t x - 2 * x * g.f 0 1 t x) := by
    refine dx.trans ?_
    simp only [Pi.mul_apply]
    rw [← sq]
    field_simp
    ring
  unfold lap
  rw [dd, (g.dt 0 0 t x).deriv, ex]
  unfold dθ
  rw [dx', ← sq]
  field_simp
  ring

private lemma lap_s (o t : ℝ) (h : |x| < 1) (g : Jets) :
    lap o (fun t x => s x * g.f 0 0 t x) t x = s x * ((Real.exp (-t) : ℂ) ^ 2 * (g.f 2 0 t x + g.f 1 0 t x +
      (1 - (x : ℂ) ^ 2) * g.f 0 2 t x - 4 * x * g.f 0 1 t x - 2 * g.f 0 0 t x +
      (1 - (o : ℂ) ^ 2) * g.f 0 0 t x / (1 - (x : ℂ) ^ 2))) := by
  have sne := s_ne h
  have sq := s_sq h
  have d1 : ∀ τ, deriv (fun σ => s x * g.f 0 0 σ x) τ = s x * g.f 1 0 τ x :=
    fun τ => ((g.dt 0 0 τ x).const_mul (s x)).deriv
  have dd : deriv (fun τ => deriv (fun σ => s x * g.f 0 0 σ x) τ) t = s x * g.f 2 0 t x := by
    have e : (fun τ => deriv (fun σ => s x * g.f 0 0 σ x) τ) = fun τ => s x * g.f 1 0 τ x := funext d1
    rw [e, ((g.dt 1 0 t x).const_mul (s x)).deriv]
  -- `s dθ(s g) = s (y g - q g_y)` off the axis
  have ex : deriv (fun y => s y * dθ (fun y => s y * g.f 0 0 t y) y) x =
      deriv (fun y => s y * ((y : ℂ) * g.f 0 0 t y - (1 - (y : ℂ) ^ 2) * g.f 0 1 t y)) x := by
    refine EventuallyEq.deriv_eq ((near h).mono fun y hy => ?_)
    have sy := s_ne hy
    have sqy := s_sq hy
    have p := ((s_deriv hy).mul (g.dx 0 0 t y)).deriv
    have p' : deriv (fun y => s y * g.f 0 0 t y) y = -(y : ℂ) / s y * g.f 0 0 t y + s y * g.f 0 1 t y := p
    simp only [dθ]
    rw [p', ← sqy]
    field_simp
    ring
  have yd : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have qd : HasDerivAt (fun y : ℝ => 1 - (y : ℂ) ^ 2) (-(2 * (x : ℂ))) x := by
    have := (yd.pow 2).const_sub 1
    refine this.congr_deriv ?_
    simp
  have inner : HasDerivAt (fun y : ℝ => (y : ℂ) * g.f 0 0 t y - (1 - (y : ℂ) ^ 2) * g.f 0 1 t y)
      (g.f 0 0 t x + 3 * x * g.f 0 1 t x - (1 - (x : ℂ) ^ 2) * g.f 0 2 t x) x := by
    have p := (yd.mul (g.dx 0 0 t x)).sub (qd.mul (g.dx 0 1 t x))
    refine p.congr_deriv ?_
    ring
  have dx := ((s_deriv h).mul inner).deriv
  have dx' : deriv (fun y => s y * ((y : ℂ) * g.f 0 0 t y - (1 - (y : ℂ) ^ 2) * g.f 0 1 t y)) x =
      -(x : ℂ) / s x * ((x : ℂ) * g.f 0 0 t x - (1 - (x : ℂ) ^ 2) * g.f 0 1 t x) +
        s x * (g.f 0 0 t x + 3 * x * g.f 0 1 t x - (1 - (x : ℂ) ^ 2) * g.f 0 2 t x) := dx
  unfold lap
  rw [dd, d1]
  unfold dθ at ex ⊢
  rw [ex, dx', ← sq]
  have x2 : (x : ℂ) ^ 2 = 1 - s x ^ 2 := by rw [sq]; ring
  field_simp
  linear_combination (g.f 0 0 t x) * x2

private lemma divR_of (t : ℝ) (h : |x| < 1) (a v2 : ℝ → ℝ → ℂ) {at_ : ℂ} (ha : HasDerivAt (fun τ => a τ x) at_ t)
    {m : ℂ} (hv : deriv (fun y => s y * v2 t y) x = m) :
    divR a v2 t x = (Real.exp (-t) : ℂ) * (2 * a t x + at_ - m) := by
  have sne := s_ne h
  unfold divR dθ
  rw [ha.deriv, hv]
  field_simp
  ring

private lemma divR_lateral (t : ℝ) (h : |x| < 1) (a b : Jets) :
    divR (fun t x => s x * a.f 0 0 t x) (fun t x => s x ^ 2 * b.f 0 0 t x) t x =
      s x * ((Real.exp (-t) : ℂ) * (a.f 1 0 t x + 2 * a.f 0 0 t x - (1 - (x : ℂ) ^ 2) * b.f 0 1 t x +
        3 * (x * b.f 0 0 t x))) := by
  have sne := s_ne h
  have sq := s_sq h
  have d : deriv (fun y => s y * (s y ^ 2 * b.f 0 0 t y)) x =
      s x * ((1 - (x : ℂ) ^ 2) * b.f 0 1 t x - 3 * (x * b.f 0 0 t x)) := by
    have e : (fun y => s y * (s y ^ 2 * b.f 0 0 t y)) = fun y => s y * (s y * (s y * b.f 0 0 t y)) := by
      funext y; ring
    rw [e]
    have p := ((s_deriv h).mul ((s_deriv h).mul ((s_deriv h).mul (b.dx 0 0 t x)))).deriv
    refine p.trans ?_
    simp only [Pi.mul_apply]
    rw [← sq]
    field_simp
    ring
  rw [divR_of t h (fun t x => s x * a.f 0 0 t x) _ ((a.dt 0 0 t x).const_mul (s x)) d]
  ring

private lemma divR_z (t : ℝ) (h : |x| < 1) (a b : Jets) :
    divR (a.f 0 0) (fun t x => s x * b.f 0 0 t x) t x =
      (Real.exp (-t) : ℂ) * (a.f 1 0 t x + 2 * a.f 0 0 t x - (1 - (x : ℂ) ^ 2) * b.f 0 1 t x +
        2 * (x * b.f 0 0 t x)) := by
  have sne := s_ne h
  have sq := s_sq h
  have d : deriv (fun y => s y * (s y * b.f 0 0 t y)) x =
      (1 - (x : ℂ) ^ 2) * b.f 0 1 t x - 2 * (x * b.f 0 0 t x) := by
    have p := ((s_deriv h).mul ((s_deriv h).mul (b.dx 0 0 t x))).deriv
    refine p.trans ?_
    simp only [Pi.mul_apply]
    rw [← sq]
    field_simp
    ring
  rw [divR_of t h (a.f 0 0) _ (a.dt 0 0 t x) d]
  ring

end

open Spherical AdjointFormulas.slots in
theorem AdjointFormulas.slots.contract : AdjointFormulas.slots.Contract := by
  intro t x o kk h A B C P dlam Th Ph Fr Ft d R w cc g
  have sne := s_ne h
  have sq := s_sq h
  have qne : (1 : ℂ) - (x : ℂ) ^ 2 ≠ 0 := sq ▸ pow_ne_zero 2 sne
  have Rr : R * (Real.exp (-t) : ℂ) = 1 := by
    simp only [R]
    rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
  have first := curl_of o t h (A := A.f 0 0) (B := B.f 0 0) (C := C.f 0 0) (A.dx 0 0 t x) (B.dt 0 0 t x)
    (C.dt 0 0 t x) (C.dx 0 0 t x)
  have w1e : w.1 t x = (Real.exp (-t) : ℂ) * (-((1 - (x : ℂ) ^ 2) * C.f 0 1 t x - 2 * x * C.f 0 0 t x) -
      I * o * B.f 0 0 t x) := congrArg Prod.fst first
  have w2e : w.2.1 t x = (Real.exp (-t) : ℂ) *
      (s x * (I * o * A.f 0 0 t x / (1 - (x : ℂ) ^ 2) - C.f 0 0 t x - C.f 1 0 t x)) :=
    congrArg (fun p => p.2.1) first
  have w3e : w.2.2 t x = (Real.exp (-t) : ℂ) * (s x * (B.f 0 0 t x + B.f 1 0 t x + A.f 0 1 t x)) :=
    congrArg (fun p => p.2.2) first
  obtain ⟨c1, c2, c3⟩ := curl_curl_of o t h A B C
  have c1' : cc.1 t x = second (d true) 0 := by
    refine c1.trans ?_
    simp [AdjointFormulas.slots.second, d, atPoint, Jets.at, AdjointFormulas.slots.q,
      AdjointFormulas.slots.q_inv, ik, w3, w2]
    ring
  have c2' : cc.2.1 t x = s x * second (d true) 1 := by
    refine c2.trans ?_
    simp [AdjointFormulas.slots.second, d, atPoint, Jets.at, AdjointFormulas.slots.q,
      AdjointFormulas.slots.q_inv, ik, w1, dx_q]
    first | exact Or.inl trivial | exact Or.inl (by ring) | ring
  have c3' : cc.2.2 t x = s x * second (d true) 2 := by
    refine c3.trans ?_
    simp [AdjointFormulas.slots.second, d, atPoint, Jets.at, AdjointFormulas.slots.q,
      AdjointFormulas.slots.q_inv, ik, dx_q]
    first | exact Or.inl trivial | exact Or.inl (by ring) | ring
  have gr := grad_of (x := x) o t P
  have g1 : g.1 = (d true).r_inv * grad_p (d true) 0 := by
    simp [g, gr, grad_p, d, atPoint, Jets.at]
  have g2 : g.2.1 = s x * ((d true).r_inv * grad_p (d true) 1) := by
    simp [g, gr, grad_p, d, atPoint, Jets.at]
    ring
  have g3 : g.2.2 = s x * ((d true).r_inv * grad_p (d true) 2) := by
    simp [g, gr, grad_p, d, atPoint, Jets.at, ik, AdjointFormulas.slots.q_inv, AdjointFormulas.slots.q]
    rw [← sq]
    field_simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun w0 => ⟨fun c hc => ?_, ?_⟩⟩
  · rw [w1e, ← mul_assoc, Rr, one_mul]
    simp [AdjointFormulas.slots, w1, dx_q, d, atPoint, Jets.at, ik, AdjointFormulas.slots.q]
  · rw [w2e, ← mul_assoc, Rr, one_mul]
    simp [AdjointFormulas.slots, w2, d, atPoint, Jets.at, ik, AdjointFormulas.slots.q,
      AdjointFormulas.slots.q_inv]
    exact Or.inl (by ring)
  · rw [w3e, ← mul_assoc, Rr, one_mul]
    simp [AdjointFormulas.slots, w3, d, atPoint, Jets.at]
    exact Or.inl (by ring)
  · simp [AdjointFormulas.slots, d, atPoint, Jets.at, ik, AdjointFormulas.slots.q,
      AdjointFormulas.slots.q_inv, sq]
    ring
  · rw [c1']; simp [AdjointFormulas.slots, curl_curl, d, atPoint]
  · rw [c2']; simp [AdjointFormulas.slots, curl_curl, d, atPoint]
  · rw [c3']; simp [AdjointFormulas.slots, curl_curl, d, atPoint]
  · have e : AdjointFormulas.slots .AL (d true) 12 = second (d true) 0 - dlam 0 - A.f 0 0 t x * (1 / 2) +
        (d true).r_inv * grad_p (d true) 0 := by
      simp [AdjointFormulas.slots, curl_curl, d, atPoint, Jets.at]
    rw [e, c1', g1]; ring
  · have e : AdjointFormulas.slots .AL (d true) 13 = second (d true) 1 - dlam 1 - B.f 0 0 t x * (1 / 2) +
        (d true).r_inv * grad_p (d true) 1 := by
      simp [AdjointFormulas.slots, curl_curl, d, atPoint, Jets.at]
    rw [e, c2', g2]; ring
  · have e : AdjointFormulas.slots .AL (d true) 14 = second (d true) 2 - dlam 2 - C.f 0 0 t x * (1 / 2) +
        (d true).r_inv * grad_p (d true) 2 := by
      simp [AdjointFormulas.slots, curl_curl, d, atPoint, Jets.at]
    rw [e, c3', g3]; ring
  · have e : AdjointFormulas.slots .AL (d false) 12 = (d true).r_inv * grad_p (d true) 0 := by
      simp [AdjointFormulas.slots, curl_curl, d, atPoint, grad_p, ik, AdjointFormulas.slots.q_inv,
        AdjointFormulas.slots.q]
    rw [e, g1]
  · have e : AdjointFormulas.slots .AL (d false) 13 = (d true).r_inv * grad_p (d true) 1 := by
      simp [AdjointFormulas.slots, curl_curl, d, atPoint, grad_p, ik, AdjointFormulas.slots.q_inv,
        AdjointFormulas.slots.q]
    rw [e, g2]
  · have e : AdjointFormulas.slots .AL (d false) 14 = (d true).r_inv * grad_p (d true) 2 := by
      simp [AdjointFormulas.slots, curl_curl, d, atPoint, grad_p, ik, AdjointFormulas.slots.q_inv,
        AdjointFormulas.slots.q]
    rw [e, g3]
  · have key : ∀ c : Fin 3, c.val < 2 →
        AdjointFormulas.slots (.U w0) (d true) c.val = potential (d true) w0 0 c ∧ lateral c = true := by
      intro c hc
      refine ⟨?_, decide_eq_true hc⟩
      have h3 : c.val / 3 = 0 := Nat.div_eq_of_lt c.isLt
      have h4 : c.val % 3 = c.val := Nat.mod_eq_of_lt c.isLt
      simp [AdjointFormulas.slots, h3, h4]
    obtain ⟨e, lat⟩ := key c hc
    have po : (partOrder kk c : ℂ) = AdjointFormulas.slots.order (d true) c := by
      revert hc
      fin_cases c <;> simp [partOrder, AdjointFormulas.slots.order, d, atPoint] <;> ring
    rw [e, lap_s _ t h, lap_s _ t h, divR_lateral t h, po]
    simp only [potential, AdjointFormulas.slots.laplacian, AdjointFormulas.slots.div, m2, lat, if_true]
    simp only [d, atPoint, Jets.at, AdjointFormulas.slots.q, AdjointFormulas.slots.q_inv]
    ring
  · have e : AdjointFormulas.slots (.U w0) (d true) 2 = potential (d true) w0 0 2 := by
      simp [AdjointFormulas.slots]
    have lat : lateral (2 : Fin 3) = false := by decide
    have po : (partOrder kk 2 : ℂ) = AdjointFormulas.slots.order (d true) 2 := by
      simp [partOrder, AdjointFormulas.slots.order, d, atPoint]
    rw [e, lap_z _ t h, lap_z _ t h, divR_z t h, po]
    simp only [potential, AdjointFormulas.slots.laplacian, AdjointFormulas.slots.div, m2, lat,
      Bool.false_eq_true, if_false]
    simp only [d, atPoint, Jets.at, AdjointFormulas.slots.q, AdjointFormulas.slots.q_inv]
    ring

/-- The assumptions can hold: a point off the axis, and jets (all zero). -/
example : ∃ (x : ℝ) (_ : Jets), |x| < 1 :=
  ⟨0, ⟨fun _ _ _ _ => 0, fun _ _ t _ => hasDerivAt_const t 0, fun _ _ _ x => hasDerivAt_const x 0⟩, by simp⟩

end adjoint.adjoint_defect

#print axioms adjoint.adjoint_defect.AdjointFormulas.slots.contract
