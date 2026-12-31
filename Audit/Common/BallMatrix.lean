import Audit.Common.Assumptions
import Audit.Common.Ball

/-!
# Arrays of stored numbers and of balls, real or complex

An array of the program has entries of one type, real or complex. Here the type is the parameter `k : Kind`.
`Arr k m n` is an array of numbers, `BallMat k m n` an array of balls. The exact matrices behind them are always
complex matrices of Mathlib; a real ball encloses only numbers with imaginary part 0.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Matrix

/-- The type of the entries of an array. -/
inductive Kind | real | complex

/-- A stored number. -/
def NumOf : Kind → Type
  | .real => Float64Val
  | .complex => ComplexF

/-- A stored ball. -/
def BallOf : Kind → Type
  | .real => RealBall
  | .complex => ComplexBall

namespace NumOf

/-- All parts are finite. -/
def IsFin : {k : Kind} → NumOf k → Prop
  | .real, x => Float64Val.IsFin x
  | .complex, z => ComplexF.IsFin z

/-- The exact value; a part that is not finite counts as 0. -/
noncomputable def val : {k : Kind} → NumOf k → ℂ
  | .real, x => ((Float64Val.val x : ℝ) : ℂ)
  | .complex, z => ComplexF.val z

/-- The exact number `|Re z| + |Im z|`, or `|x|` for a real number. -/
noncomputable def size : {k : Kind} → NumOf k → ℝ
  | .real, x => |Float64Val.val x|
  | .complex, z => |z.1.val| + |z.2.val|

theorem size_nonneg : {k : Kind} → (x : NumOf k) → 0 ≤ x.size
  | .real, _ => abs_nonneg _
  | .complex, _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

end NumOf

namespace BallOf

variable {k : Kind}

/-- The high word, or the two high words. -/
def hi : {k : Kind} → BallOf k → NumOf k
  | .real, a => RealBall.hi a
  | .complex, a => (ComplexBall.hi a, ComplexBall.ihi a)

/-- The low word, or the two low words. -/
def lo : {k : Kind} → BallOf k → NumOf k
  | .real, a => RealBall.lo a
  | .complex, a => (ComplexBall.lo a, ComplexBall.ilo a)

/-- The radius. -/
def rad : {k : Kind} → BallOf k → Float64Val
  | .real, a => RealBall.rad a
  | .complex, a => ComplexBall.rad a

/-- The ball encloses the number `z`. -/
def Encloses : {k : Kind} → BallOf k → ℂ → Prop
  | .real, a, z => _root_.Encloses a z.re ∧ z.im = 0
  | .complex, a, z => EnclosesC a z

theorem Encloses.rad_nonneg : {k : Kind} → {a : BallOf k} → {z : ℂ} → a.Encloses z → NonNegOrInf a.rad
  | .real, _, _, h => h.1.1
  | .complex, _, _, h => h.1

/-- Finite high word and radius: then the low word is finite as well. -/
theorem Encloses.lo_isFin : {k : Kind} → {a : BallOf k} → {z : ℂ} → a.Encloses z →
    a.hi.IsFin → a.rad.IsFin → a.lo.IsFin
  | .real, _, _, h, h1, h2 => (h.1.finite h2 h1).1
  | .complex, _, _, h, h1, h2 => ⟨(h.finite h2 h1.1 h1.2).1, (h.finite h2 h1.1 h1.2).2.1⟩

private lemma lo_eq_zero {h l : Float64Val} (hl : l.IsFin) (low : |l.val| ≤ 2 * u * |h.val|)
    (small : |h.val| < 2 ^ (-1022 : ℤ)) : l.val = 0 := by
  obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val hl)
  have lt : |l.val| < etaMin := by
    refine lt_of_le_of_lt low ?_
    calc 2 * u * |h.val| < 2 * u * 2 ^ (-1022 : ℤ) := mul_lt_mul_of_pos_left small (by linarith [u_pos])
      _ = etaMin := by linarith [etaMin_half_eq_u_mul]
  rw [hn, abs_mul, abs_of_pos etaMin_pos] at lt
  have h1 : |(n : ℝ)| < 1 := by
    by_contra hge
    exact absurd lt (not_lt.2 (le_mul_of_one_le_left etaMin_nonneg (not_lt.1 hge)))
  have h2 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hn, h2]; simp

/-- A bound of the enclosed number from the high words and the radius, when they are finite. The low words cost the
factor `1 + 2 u`; if the high words are below `2^-1022`, the low words are 0. -/
theorem Encloses.norm_le : {k : Kind} → {a : BallOf k} → {z : ℂ} → a.Encloses z → a.hi.IsFin → a.rad.IsFin →
    ‖z‖ ≤ (1 + 2 * u) * a.hi.size + a.rad.val ∧ (a.hi.size < 2 ^ (-1022 : ℤ) → ‖z‖ ≤ a.hi.size + a.rad.val)
  | .real, a, z, h, h1, h2 => by
    obtain ⟨fl, low, err⟩ := h.1.finite h2 h1
    have hz : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h.2])
    have e : ‖z‖ ≤ |(RealBall.hi a).val| + |(RealBall.lo a).val| + (RealBall.rad a).val := by
      rw [hz, Complex.norm_real, Real.norm_eq_abs]
      have t1 := abs_add_le (z.re - ((RealBall.hi a).val + (RealBall.lo a).val)) ((RealBall.hi a).val + (RealBall.lo a).val)
      have t2 := abs_add_le (RealBall.hi a).val (RealBall.lo a).val
      rw [sub_add_cancel] at t1
      linarith
    simp only [BallOf.hi, BallOf.rad, NumOf.size]
    refine ⟨by linarith, fun small => ?_⟩
    rw [lo_eq_zero fl low small, abs_zero] at e
    linarith
  | .complex, a, z, h, h1, h2 => by
    obtain ⟨f1, f2, low1, low2, err⟩ := h.finite h2 h1.1 h1.2
    have e : ‖z‖ ≤ |(ComplexBall.hi a).val| + |(ComplexBall.lo a).val| + (|(ComplexBall.ihi a).val| +
        |(ComplexBall.ilo a).val|) + (ComplexBall.rad a).val := by
      have t1 := norm_add_le (z - ⟨(ComplexBall.hi a).val + (ComplexBall.lo a).val,
        (ComplexBall.ihi a).val + (ComplexBall.ilo a).val⟩) ⟨(ComplexBall.hi a).val + (ComplexBall.lo a).val,
        (ComplexBall.ihi a).val + (ComplexBall.ilo a).val⟩
      rw [sub_add_cancel] at t1
      have t2 := Complex.norm_le_abs_re_add_abs_im ⟨(ComplexBall.hi a).val + (ComplexBall.lo a).val,
        (ComplexBall.ihi a).val + (ComplexBall.ilo a).val⟩
      have t3 := abs_add_le (ComplexBall.hi a).val (ComplexBall.lo a).val
      have t4 := abs_add_le (ComplexBall.ihi a).val (ComplexBall.ilo a).val
      dsimp only at t2
      linarith
    simp only [BallOf.hi, BallOf.rad, NumOf.size]
    refine ⟨by linarith, fun small => ?_⟩
    have p1 := abs_nonneg (ComplexBall.hi a).val
    have p2 := abs_nonneg (ComplexBall.ihi a).val
    rw [lo_eq_zero f1 low1 (by linarith), lo_eq_zero f2 low2 (by linarith), abs_zero] at e
    linarith

/-- A stored number as a ball: low word 0, radius 0. -/
noncomputable def point : {k : Kind} → NumOf k → BallOf k
  | .real, x => (⟨x, float64Zero, float64Zero⟩ : RealBall)
  | .complex, z => (⟨z.1, float64Zero, z.2, float64Zero, float64Zero⟩ : ComplexBall)

private lemma part_point (x : Float64Val) :
    ValidPart x float64Zero 0 x.val ∧ partErrSq x float64Zero x.val = 0 := by
  cases x with
  | finite v hv =>
    refine ⟨⟨hv, isFloat64_zero, isFloat64_zero, le_rfl, Or.inl ?_⟩, ?_⟩
    · simpa using mul_nonneg u_nonneg (abs_nonneg v)
    · simp [partErrSq, float64Zero, Float64Val.val]
  | posInf => simp [ValidPart, partErrSq, float64Zero, Float64Val.val]
  | negInf => simp [ValidPart, partErrSq, float64Zero, Float64Val.val]
  | nan => simp [ValidPart, partErrSq]

/-- A point encloses its exact value (also with a part that is not finite, which counts as 0). -/
theorem point_encloses : {k : Kind} → (x : NumOf k) → (point x).Encloses x.val
  | .real, x => by
    refine ⟨⟨nonNegOrInf_zero, NSOrbit.Rnd1b.wideValidReal_of_valid ?_⟩, by simp [NumOf.val]⟩
    change ValidRealBall ⟨x, float64Zero, float64Zero⟩ (((Float64Val.val x : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    rcases x with ⟨v, hv⟩ | _ | _ | _
    · exact ⟨le_rfl, ⟨hv, isFloat64_zero, isFloat64_zero, le_rfl, Or.inl
        (by simpa using mul_nonneg u_nonneg (abs_nonneg v))⟩, by simp [Float64Val.val]⟩
    all_goals simp [ValidRealBall, float64Zero, Float64Val.val]
  | .complex, z => by
    refine ⟨nonNegOrInf_zero, NSOrbit.Rnd1b.wideValidComplex_of_valid
      ⟨le_rfl, (part_point z.1).1, (part_point z.2).1, ?_⟩⟩
    change partErrSq z.1 float64Zero z.1.val + partErrSq z.2 float64Zero z.2.val ≤ (0 : ℝ) ^ 2
    rw [(part_point z.1).2, (part_point z.2).2]; norm_num

/-- A finite point encloses nothing but its value. -/
theorem eq_of_point_encloses : {k : Kind} → {x : NumOf k} → {z : ℂ} → (point x).Encloses z → x.IsFin → z = x.val
  | .real, x, z, h, hx => by
    have e := (h.1.finite trivial hx).2.2
    change |z.re - (Float64Val.val x + 0)| ≤ 0 at e
    have e' := abs_eq_zero.1 (le_antisymm e (abs_nonneg _))
    refine Complex.ext ?_ (by rw [h.2]; simp [NumOf.val])
    simp only [NumOf.val, Complex.ofReal_re]; linarith
  | .complex, x, z, h, hx => by
    have e := (h.finite trivial hx.1 hx.2).2.2.2.2
    change ‖z - ⟨x.1.val + 0, x.2.val + 0⟩‖ ≤ 0 at e
    have e' := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm e (norm_nonneg _)))
    rw [e']; simp [NumOf.val, ComplexF.val]

@[simp] theorem hi_point : {k : Kind} → (x : NumOf k) → (point x).hi = x
  | .real, _ => rfl
  | .complex, _ => rfl

/-- `ball_conj` (`arith/kernels/balls.cuh:59-60`), and in the same way the lazy conjugate of PyTorch: only the signs of
the imaginary words change. -/
def conj : {k : Kind} → BallOf k → BallOf k
  | .real, a => a
  | .complex, a => (⟨ComplexBall.hi a, ComplexBall.lo a, (ComplexBall.ihi a).neg, (ComplexBall.ilo a).neg,
      ComplexBall.rad a⟩ : ComplexBall)

theorem conj_encloses : {k : Kind} → {a : BallOf k} → {z : ℂ} → a.Encloses z → a.conj.Encloses (star z)
  | .real, _, _, h => ⟨h.1, by simp [h.2]⟩
  | .complex, a, z, h => ⟨h.1, (NSOrbit.Rnd39Aux1.wide_rnd_14.2 a z h.2).2.1⟩

@[simp] theorem rad_conj : {k : Kind} → (a : BallOf k) → a.conj.rad = a.rad
  | .real, _ => rfl
  | .complex, _ => rfl

/-- A real ball encloses only real numbers. -/
theorem Encloses.im_eq_zero {a : BallOf k} {z : ℂ} (h : a.Encloses z) (hk : k = .real) : z.im = 0 := by
  subst hk; exact h.2

/-- A ball with radius `+∞`. It encloses every number of its type; it shows that a contract on enclosures can be met. -/
noncomputable def unknown : (k : Kind) → BallOf k
  | .real => (⟨float64Zero, float64Zero, .posInf⟩ : RealBall)
  | .complex => (⟨float64Zero, float64Zero, float64Zero, float64Zero, .posInf⟩ : ComplexBall)

theorem unknown_encloses (k : Kind) {z : ℂ} (h : k = .real → z.im = 0) : (unknown k).Encloses z := by
  have inf : NonNegOrInf .posInf := ⟨by simp, fun h => h.elim⟩
  cases k with
  | real => exact ⟨⟨inf, trivial⟩, h rfl⟩
  | complex => exact ⟨inf, trivial⟩

theorem not_isFin_unknown : (k : Kind) → ¬ (unknown k).rad.IsFin
  | .real => id
  | .complex => id

end BallOf

/-- An array of stored numbers with `m` rows and `n` columns. -/
abbrev Arr (k : Kind) (m n : ℕ) := Fin m → Fin n → NumOf k

/-- A ball matrix as the program stores it. -/
abbrev BallMat (k : Kind) (m n : ℕ) := Fin m → Fin n → BallOf k

/-- The exact matrix of the stored numbers. -/
noncomputable def Arr.exact {k : Kind} {m n : ℕ} (a : Arr k m n) : Matrix (Fin m) (Fin n) ℂ := fun i j => (a i j).val

/-- The ball matrix `A` encloses the matrix `X`: every entry encloses its entry. -/
def EnclosesMat {k : Kind} {m n : ℕ} (A : BallMat k m n) (X : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∀ i j, (A i j).Encloses (X i j)

/-- The unit matrix, `torch.eye` with real entries. -/
noncomputable def eye (n : ℕ) : Arr .real n n := fun i j => if i = j then float64One else float64Zero

theorem eye_exact (n : ℕ) : (eye n).exact = 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [Arr.exact, eye, NumOf.val, float64One, Float64Val.val]
  · simp [Arr.exact, eye, NumOf.val, h, float64Zero, Float64Val.val]
