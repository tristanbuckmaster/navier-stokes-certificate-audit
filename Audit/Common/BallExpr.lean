import Audit.arith.kernels.balls
import Audit.Common.Tensor

/-!
# Formulas in balls: the operations for both kinds, and trees of operations

A class `Ball` of `arith/balls.py` is a formula: its leaves are arrays of balls, its nodes are the operations of
`balls.cuh`. The generated kernel computes the formula at each index, one rounded ball operation for each node.
Here: the operations for every pair of kinds (`BallOf.add`, ...), the formula as a tree (`BallExpr`), what the
kernel computes (`BallExpr.eval`), the exact numbers that the tree stands for (`BallExpr.Denotes`), and the theorem
that the computed balls enclose them (`BallExpr.eval_encloses`). Broadcasting is composition of a leaf with a map of
indices.

`widen` is no node: `ball_product` applies `ball_widen` itself, and its result enters a formula as a leaf.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls

/-! ### The operations for every kind -/

namespace BallOf

/-- `ball_add`: the four cases of the kinds. -/
noncomputable def add (M : ArithModel) : {k₁ k₂ : Kind} → BallOf k₁ → BallOf k₂ → BallOf (Kind.join k₁ k₂)
  | .real, .real, a, b => ball_add_RR M a b
  | .real, .complex, a, b => ball_add_RC M a b
  | .complex, .real, a, b => ball_add_CR M a b
  | .complex, .complex, a, b => ball_add_CC M a b

/-- `ball_mul`: the four cases of the kinds. -/
noncomputable def mul (M : ArithModel) : {k₁ k₂ : Kind} → BallOf k₁ → BallOf k₂ → BallOf (Kind.join k₁ k₂)
  | .real, .real, a, b => ball_mul_RR M a b
  | .real, .complex, a, b => ball_mul_RC M a b
  | .complex, .real, a, b => ball_mul_CR M a b
  | .complex, .complex, a, b => ball_mul_CC M a b

/-- `ball_neg`. -/
noncomputable def neg : {k : Kind} → BallOf k → BallOf k
  | .real, a => ball_neg_R a
  | .complex, a => ball_neg_C a

/-- `ball_re`. -/
noncomputable def re : {k : Kind} → BallOf k → BallOf .real
  | .real, a => ball_re_R a
  | .complex, a => ball_re_C a

/-- `ball_times_i`. -/
noncomputable def timesI : {k : Kind} → BallOf k → BallOf .complex
  | .real, a => ball_times_i_R a
  | .complex, a => ball_times_i_C a

/-- `ball_to_complex`. -/
noncomputable def toComplex : {k : Kind} → BallOf k → BallOf .complex
  | .real, a => ball_to_complex_R a
  | .complex, a => ball_to_complex_C a

/-- `ball_scale2`: the product with a power of two `f`. -/
noncomputable def scale2 (M : ArithModel) (keepLow : Bool) (f : Float64Val) : {k : Kind} → BallOf k → BallOf k
  | .real, a => ball_scale2_R M keepLow a f
  | .complex, a => ball_scale2_C M keepLow a f

/-! Each operation keeps the enclosure. For the conjugate this is `BallOf.conj_encloses`. -/

theorem ofReal_of_im {z : ℂ} (h : z.im = 0) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext (by simp) (by simp [h])

theorem add_encloses (M : ArithModel) : {k₁ k₂ : Kind} → {a : BallOf k₁} → {b : BallOf k₂} → {x y : ℂ} →
    a.Encloses x → b.Encloses y → (add M a b).Encloses (x + y)
  | .real, .real, a, b, x, y, ha, hb =>
    ⟨(ball_add_RR.contract M a b).1 x.re y.re ha.1 hb.1, by simp [ha.2, hb.2]⟩
  | .real, .complex, a, b, x, y, ha, hb => by
    have := (ball_add_RC.contract M a b).2 x.re y ha.1 hb
    rwa [ofReal_of_im ha.2] at this
  | .complex, .real, a, b, x, y, ha, hb => by
    have := (ball_add_CR.contract M a b).1 x y.re ha hb.1
    rwa [ofReal_of_im hb.2] at this
  | .complex, .complex, a, b, x, y, ha, hb =>
    (ball_add_CC.contract M a b).1 x y (enclosesLow_of_encloses ha) (enclosesLow_of_encloses hb)

theorem mul_encloses (M : ArithModel) : {k₁ k₂ : Kind} → {a : BallOf k₁} → {b : BallOf k₂} → {x y : ℂ} →
    a.Encloses x → b.Encloses y → (mul M a b).Encloses (x * y)
  | .real, .real, a, b, x, y, ha, hb => by
    have e : (x * y).re = x.re * y.re := by simp [ha.2, hb.2]
    exact ⟨e ▸ (ball_mul_RR.contract M a b).1 x.re y.re ha.1 hb.1, by simp [ha.2, hb.2]⟩
  | .real, .complex, a, b, x, y, ha, hb => by
    have := (ball_mul_RC.contract M a b).2 x.re y ha.1 hb
    rwa [ofReal_of_im ha.2] at this
  | .complex, .real, a, b, x, y, ha, hb => by
    have := (ball_mul_CR.contract M a b).1 x y.re ha hb.1
    rwa [ofReal_of_im hb.2] at this
  | .complex, .complex, a, b, x, y, ha, hb => (ball_mul_CC.contract M a b).1 x y ha hb

theorem neg_encloses : {k : Kind} → {a : BallOf k} → {x : ℂ} → a.Encloses x → (neg a).Encloses (-x)
  | .real, a, x, h => ⟨(ball_neg_R.contract a).2 x.re h.1, by simp [h.2]⟩
  | .complex, a, x, h => (ball_neg_C.contract a).2 x h

theorem re_encloses : {k : Kind} → {a : BallOf k} → {x : ℂ} → a.Encloses x → (re a).Encloses x.re
  | .real, a, x, h => by
    have e : ball_re_R (show RealBall from a) = a := ball_re_R.contract _
    exact ⟨(e.symm ▸ h.1 : _root_.Encloses (ball_re_R (show RealBall from a)) x.re), by simp⟩
  | .complex, a, x, h => ⟨(ball_re_C.contract a).2 x h, by simp⟩

theorem im_encloses {a : BallOf .complex} {x : ℂ} (h : a.Encloses x) :
    BallOf.Encloses (k := .real) (ball_im a) x.im :=
  ⟨(ball_im.contract a).2 x h, by simp⟩

theorem inv_encloses (M : ArithModel) {a : BallOf .real} {x : ℂ} (h : a.Encloses x) :
    BallOf.Encloses (k := .real) (ball_inv M a) x⁻¹ := by
  have hx : ((x.re : ℝ) : ℂ) = x := ofReal_of_im h.2
  have e : x⁻¹ = (((1 / x.re : ℝ)) : ℂ) := by rw [← hx]; push_cast; simp
  rw [e]
  refine ⟨?_, by simp⟩
  rw [Complex.ofReal_re]
  exact (ball_inv.contract M h.1).1

theorem timesI_encloses : {k : Kind} → {a : BallOf k} → {x : ℂ} → a.Encloses x → (timesI a).Encloses (Complex.I * x)
  | .real, a, x, h => by
    have := (ball_times_i_R.contract a).2 x.re h.1
    rwa [ofReal_of_im h.2] at this
  | .complex, a, x, h => (ball_times_i_C.contract a).2 x h

theorem toComplex_encloses : {k : Kind} → {a : BallOf k} → {x : ℂ} → a.Encloses x → (toComplex a).Encloses x
  | .real, a, x, h => by
    have := (ball_to_complex_R.contract a).2 x.re h.1
    rwa [ofReal_of_im h.2] at this
  | .complex, a, x, h => by
    have e : ball_to_complex_C (show ComplexBall from a) = a := ball_to_complex_C.contract _
    exact (e.symm ▸ h : EnclosesC (ball_to_complex_C (show ComplexBall from a)) x)

theorem scale2_encloses (M : ArithModel) (keepLow : Bool) {f : Float64Val} (hf : IsPow2Float64 f) :
    {k : Kind} → {a : BallOf k} → {x : ℂ} → a.Encloses x → (scale2 M keepLow f a).Encloses (f.val * x)
  | .real, a, x, h => by
    have e : ((f.val : ℂ) * x).re = f.val * x.re := by simp [h.2]
    exact ⟨e ▸ (ball_scale2_R.contract M keepLow a hf).1 x.re h.1, by simp [h.2]⟩
  | .complex, a, x, h => (ball_scale2_C.contract M keepLow a hf).1 x h

end BallOf

/-! ### Trees of operations -/

/-- A formula of the class `Ball`: the leaves are tensors of balls, the nodes are operations of `balls.cuh`. -/
inductive BallExpr (ι : Type) : Kind → Type
  | leaf {k : Kind} (a : BallArr k ι) : BallExpr ι k
  | add {k₁ k₂ : Kind} (a : BallExpr ι k₁) (b : BallExpr ι k₂) : BallExpr ι (Kind.join k₁ k₂)
  | mul {k₁ k₂ : Kind} (a : BallExpr ι k₁) (b : BallExpr ι k₂) : BallExpr ι (Kind.join k₁ k₂)
  | neg {k : Kind} (a : BallExpr ι k) : BallExpr ι k
  | conj {k : Kind} (a : BallExpr ι k) : BallExpr ι k
  | re {k : Kind} (a : BallExpr ι k) : BallExpr ι .real
  | im (a : BallExpr ι .complex) : BallExpr ι .real
  | inv (a : BallExpr ι .real) : BallExpr ι .real
  | timesI {k : Kind} (a : BallExpr ι k) : BallExpr ι .complex
  | toComplex {k : Kind} (a : BallExpr ι k) : BallExpr ι .complex
  | scale2 {k : Kind} (f : Float64Val) (a : BallExpr ι k) : BallExpr ι k

namespace BallExpr

variable {ι : Type}

/-- What the generated kernel computes at one index. -/
noncomputable def eval (M : ArithModel) (keepLow : Bool) : {k : Kind} → BallExpr ι k → BallArr k ι
  | _, .leaf a => a
  | _, .add a b => fun i => BallOf.add M (a.eval M keepLow i) (b.eval M keepLow i)
  | _, .mul a b => fun i => BallOf.mul M (a.eval M keepLow i) (b.eval M keepLow i)
  | _, .neg a => fun i => BallOf.neg (a.eval M keepLow i)
  | _, .conj a => fun i => (a.eval M keepLow i).conj
  | _, .re a => fun i => BallOf.re (a.eval M keepLow i)
  | _, .im a => fun i => ball_im (a.eval M keepLow i)
  | _, .inv a => fun i => ball_inv M (a.eval M keepLow i)
  | _, .timesI a => fun i => BallOf.timesI (a.eval M keepLow i)
  | _, .toComplex a => fun i => BallOf.toComplex (a.eval M keepLow i)
  | _, .scale2 f a => fun i => BallOf.scale2 M keepLow f (a.eval M keepLow i)

/-- Every factor of a scaling is a power of two, up to its sign. -/
def Proper : {k : Kind} → BallExpr ι k → Prop
  | _, .leaf _ => True
  | _, .add a b => a.Proper ∧ b.Proper
  | _, .mul a b => a.Proper ∧ b.Proper
  | _, .neg a => a.Proper
  | _, .conj a => a.Proper
  | _, .re a => a.Proper
  | _, .im a => a.Proper
  | _, .inv a => a.Proper
  | _, .timesI a => a.Proper
  | _, .toComplex a => a.Proper
  | _, .scale2 f a => IsPow2Float64 f ∧ a.Proper

/-- `X` is the exact value of the formula for numbers at the leaves that their balls enclose. -/
def Denotes : {k : Kind} → BallExpr ι k → (ι → ℂ) → Prop
  | _, .leaf a, X => a.Encloses X
  | _, .add a b, X => ∃ Y Z, a.Denotes Y ∧ b.Denotes Z ∧ ∀ i, X i = Y i + Z i
  | _, .mul a b, X => ∃ Y Z, a.Denotes Y ∧ b.Denotes Z ∧ ∀ i, X i = Y i * Z i
  | _, .neg a, X => ∃ Y, a.Denotes Y ∧ ∀ i, X i = -Y i
  | _, .conj a, X => ∃ Y, a.Denotes Y ∧ ∀ i, X i = star (Y i)
  | _, .re a, X => ∃ Y, a.Denotes Y ∧ ∀ i, X i = (Y i).re
  | _, .im a, X => ∃ Y, a.Denotes Y ∧ ∀ i, X i = (Y i).im
  | _, .inv a, X => ∃ Y, a.Denotes Y ∧ ∀ i, X i = (Y i)⁻¹
  | _, .timesI a, X => ∃ Y, a.Denotes Y ∧ ∀ i, X i = Complex.I * Y i
  | _, .toComplex a, X => a.Denotes X
  | _, .scale2 f a, X => ∃ Y, a.Denotes Y ∧ ∀ i, X i = (f.val : ℂ) * Y i

/-- The computed balls enclose the exact values of the formula. -/
theorem eval_encloses (M : ArithModel) (keepLow : Bool) {k : Kind} (e : BallExpr ι k) {X : ι → ℂ}
    (proper : e.Proper) (h : e.Denotes X) : (e.eval M keepLow).Encloses X := by
  induction e generalizing X with
  | leaf a => exact h
  | add a b iha ihb =>
    obtain ⟨Y, Z, ha, hb, hX⟩ := h
    intro i; rw [hX i]; exact BallOf.add_encloses M (iha proper.1 ha i) (ihb proper.2 hb i)
  | mul a b iha ihb =>
    obtain ⟨Y, Z, ha, hb, hX⟩ := h
    intro i; rw [hX i]; exact BallOf.mul_encloses M (iha proper.1 ha i) (ihb proper.2 hb i)
  | neg a ih =>
    obtain ⟨Y, ha, hX⟩ := h
    intro i; rw [hX i]; exact BallOf.neg_encloses (ih proper ha i)
  | conj a ih =>
    obtain ⟨Y, ha, hX⟩ := h
    intro i; rw [hX i]; exact BallOf.conj_encloses (ih proper ha i)
  | re a ih =>
    obtain ⟨Y, ha, hX⟩ := h
    intro i; rw [hX i]; exact BallOf.re_encloses (ih proper ha i)
  | im a ih =>
    obtain ⟨Y, ha, hX⟩ := h
    intro i; rw [hX i]; exact BallOf.im_encloses (ih proper ha i)
  | inv a ih =>
    obtain ⟨Y, ha, hX⟩ := h
    intro i; rw [hX i]; exact BallOf.inv_encloses M (ih proper ha i)
  | timesI a ih =>
    obtain ⟨Y, ha, hX⟩ := h
    intro i; rw [hX i]; exact BallOf.timesI_encloses (ih proper ha i)
  | toComplex a ih => exact fun i => BallOf.toComplex_encloses (ih (X := X) proper h i)
  | scale2 f a ih =>
    obtain ⟨Y, ha, hX⟩ := h
    intro i; rw [hX i]; exact BallOf.scale2_encloses M keepLow proper.1 (ih proper.2 ha i)

/-- Small case: the square of the absolute value of one array, `conj(a) a`, as the kernel computes it. -/
example (M : ArithModel) (keepLow : Bool) (a : BallArr .complex ι) (X : ι → ℂ) (h : a.Encloses X) :
    ((BallExpr.mul (.conj (.leaf a)) (.leaf a)).eval M keepLow).Encloses fun i => star (X i) * X i :=
  eval_encloses M keepLow _ ⟨trivial, trivial⟩ ⟨_, _, ⟨X, h, fun _ => rfl⟩, h, fun _ => rfl⟩

end BallExpr
