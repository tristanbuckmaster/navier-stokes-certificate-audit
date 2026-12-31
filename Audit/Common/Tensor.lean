import Audit.Common.BallMatrix

/-!
# Arrays over any index type, and pairs of a high and a low word

Shared by the files of `arith/`, `cells/`, `elimination/`, `orbit/`, `bounds/`, `adjoint/`, `defect/`, `holds/` and
`models/`. A matrix of balls stays `BallMat` (`Common/BallMatrix.lean`); a stack of matrices is `β → BallMat k m n`.
-/

open NSOrbit NSOrbit.KitFloat Common

/-! ### Kinds -/

/-- The kind of a sum or product of two numbers: complex if one of them is complex. -/
def Kind.join : Kind → Kind → Kind
  | .real, .real => .real
  | _, _ => .complex

theorem Kind.join_eq_real {k₁ k₂ : Kind} : Kind.join k₁ k₂ = .real ↔ k₁ = .real ∧ k₂ = .real := by
  cases k₁ <;> cases k₂ <;> simp [Kind.join]

/-! ### Tensors -/

/-- A tensor of balls: one ball for each index. -/
abbrev BallArr (k : Kind) (ι : Type) := ι → BallOf k

/-- A tensor of stored numbers: one number for each index. -/
abbrev NumArr (k : Kind) (ι : Type) := ι → NumOf k

namespace BallArr

variable {k : Kind} {ι : Type}

/-- Every ball encloses its number. -/
def Encloses (A : BallArr k ι) (X : ι → ℂ) : Prop := ∀ i, (A i).Encloses (X i)

/-- Balls that enclose a function of a parameter `κ` for every `|κ| ≤ b` (slot values, amplitudes). -/
def EnclosesFor (A : BallArr k ι) (b : ℝ) (X : ℝ → ι → ℂ) : Prop := ∀ κ, |κ| ≤ b → A.Encloses (X κ)

theorem exists_encloses (X : ι → ℂ) (h : k = .real → ∀ i, (X i).im = 0) : ∃ A : BallArr k ι, A.Encloses X :=
  ⟨fun _ => BallOf.unknown k, fun i => BallOf.unknown_encloses k (fun hk => h hk i)⟩

/-- A ball matrix is a tensor over the pairs (row, column). -/
theorem enclosesMat_iff {m n : ℕ} (A : BallMat k m n) (X : Matrix (Fin m) (Fin n) ℂ) :
    EnclosesMat A X ↔ Encloses (fun p : Fin m × Fin n => A p.1 p.2) (fun p => X p.1 p.2) :=
  ⟨fun h p => h p.1 p.2, fun h i j => h (i, j)⟩

end BallArr

namespace NumArr

variable {k : Kind} {ι : Type}

/-- All words are finite. -/
def AllFin (A : NumArr k ι) : Prop := ∀ i, (A i).IsFin

/-- The exact numbers; a word that is not finite counts as 0. -/
noncomputable def exact (A : NumArr k ι) : ι → ℂ := fun i => (A i).val

/-- Stored numbers, taken as balls with radius 0, enclose their values. -/
theorem point_encloses (A : NumArr k ι) : BallArr.Encloses (fun i => BallOf.point (A i)) A.exact :=
  fun i => BallOf.point_encloses (A i)

end NumArr

/-! ### Pairs high + low without a radius -/

/-- The low word `l` is at most `c` times the high word `h`: if `h` is finite, then so is `l`. -/
def LowWord (c : ℝ) (h l : Float64Val) : Prop := h.IsFin → l.IsFin ∧ |l.val| ≤ c * |h.val|

/-- `SmallLow` of `Common/Ball.lean` is the case `c = 2 u`. -/
theorem smallLow_iff (h l : Float64Val) : SmallLow h l ↔ LowWord (2 * u) h l := Iff.rfl

theorem LowWord.mono {c c' : ℝ} {h l : Float64Val} (hc : c ≤ c') (hl : LowWord c h l) : LowWord c' h l :=
  fun hf => ⟨(hl hf).1, (hl hf).2.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))⟩

/-- A stored pair of a high and a low word, without a radius. It stands for the exact number `hi + lo`. -/
structure PairOf (k : Kind) where
  hi : NumOf k
  lo : NumOf k

/-- A matrix of pairs, as `arith/front.py`, the products and the elimination keep it. -/
abbrev PairMat (k : Kind) (m n : ℕ) := Fin m → Fin n → PairOf k

namespace PairOf

variable {k : Kind}

/-- The exact number `hi + lo`. It means something only if the pair is finite. -/
noncomputable def val (p : PairOf k) : ℂ := p.hi.val + p.lo.val

/-- All words are finite. -/
def IsFin (p : PairOf k) : Prop := p.hi.IsFin ∧ p.lo.IsFin

/-- Each low word is at most `c` times its high word, part by part; where the high word is finite, so is the low one. -/
def Low (c : ℝ) : {k : Kind} → PairOf k → Prop
  | .real, ⟨h, l⟩ => LowWord c h l
  | .complex, ⟨h, l⟩ => LowWord c h.1 l.1 ∧ LowWord c h.2 l.2

/-- The high and low words of a ball, without its radius. -/
def ofBall (b : BallOf k) : PairOf k := ⟨b.hi, b.lo⟩

/-- Finite pairs with small low words exist, for both kinds. -/
theorem exists_low (k : Kind) (c : ℝ) : ∃ p : PairOf k, p.IsFin ∧ p.Low c := by
  have h0 : LowWord c float64Zero float64Zero := fun _ => ⟨trivial, by
    simp [float64Zero, Float64Val.val]⟩
  cases k with
  | real => exact ⟨⟨float64Zero, float64Zero⟩, ⟨trivial, trivial⟩, h0⟩
  | complex => exact ⟨⟨(float64Zero, float64Zero), (float64Zero, float64Zero)⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
      h0, h0⟩

end PairOf

namespace PairMat

variable {k : Kind} {m n : ℕ}

/-- The exact matrix `hi + lo`. -/
noncomputable def exact (a : PairMat k m n) : Matrix (Fin m) (Fin n) ℂ := fun i j => (a i j).val

/-- All words are finite. -/
def AllFin (a : PairMat k m n) : Prop := ∀ i j, (a i j).IsFin

/-- All words of the lower triangle are finite. -/
def LowerFin (a : PairMat k n n) : Prop := ∀ i j, j ≤ i → (a i j).IsFin

/-- Each low word is at most `c` times its high word. -/
def Low (c : ℝ) (a : PairMat k m n) : Prop := ∀ i j, (a i j).Low c

theorem exists_low (k : Kind) (m n : ℕ) (c : ℝ) : ∃ a : PairMat k m n, a.AllFin ∧ a.Low c := by
  obtain ⟨p, hp, hl⟩ := PairOf.exists_low k c
  exact ⟨fun _ _ => p, fun _ _ => hp, fun _ _ => hl⟩

end PairMat
