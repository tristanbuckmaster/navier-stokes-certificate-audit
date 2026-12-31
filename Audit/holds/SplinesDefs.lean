import Audit.Common.Assumptions
import Audit.Common.Library
import NSOrbit.Statements.OutsideFactsV3

/-!
# `holds/splines.py`, `HoldSplines.columns`: definitions and statement

Page: `splines.md`. The steps of lines 412-414, 422-426, 428-444 and 453, and the statement
`HoldSplines.columns.Contract`. The theorem is in `splines.lean`.
`M` is the rounded arithmetic of IEEE 754.

A matrix product of NumPy is, for each entry, a sum of rounded products in some order, fused or not
(`Assumptions.md`, section 5): `IsMatmulRealResult`. Underflow is allowed everywhere; it is carried in the conclusion.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)

namespace holds.splines

/-! ## The steps -/

/-- One entry of a product of two real matrices of NumPy. -/
def dot (M : ArithModel) {n : ℕ} (a b : Fin n → Float64Val) : Prog Float64Val :=
  Prog.any fun r => IsMatmulRealResult M a b r

/-- One entry of `left @ X @ right.T`: `l` is the row of `left`, `r` the row of `right`. First `left @ X`, then `@ right.T`. -/
noncomputable def sandwich (M : ArithModel) {m : ℕ} (l : Fin m → Float64Val) (X : Fin m → Fin m → Float64Val)
    (r : Fin m → Float64Val) : Prog Float64Val := do
  let A ← Prog.each fun j => dot M l (fun i => X i j)
  dot M A r

/-- `V = 0`, then `V += ...` once for each level. -/
def add_up (M : ArithModel) {P : ℕ} (v : Fin P → Float64Val) : Float64Val := (List.ofFn v).foldl M.add_rn float64Zero

/-- Lines 422-425. `c` holds the coefficients of the components `r, φ, z`, `nm = n m`. The product `1j n m c` has one
rounded product in each part; then `-c_φ` is added to the component `r` and `c_r` to the component `φ`. -/
noncomputable def turned (M : ArithModel) (nm : ℤ) (c : Fin 3 → ComplexF) : Fin 3 → ComplexF :=
  let t : Fin 3 → ComplexF := fun i => (M.mul_rn (lit M (-nm)) (c i).2, M.mul_rn (lit M nm) (c i).1)
  ![(M.sub_rn (t 0).1 (c 1).1, M.sub_rn (t 0).2 (c 1).2),
    (M.add_rn (t 1).1 (c 0).1, M.add_rn (t 1).2 (c 0).2),
    t 2]

/-- The exact middle matrix of the direction `φ`. -/
noncomputable def turned_exact (nm : ℤ) (c : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![Complex.I * nm * c 0 - c 1, Complex.I * nm * c 1 + c 0, Complex.I * nm * c 2]

/-- Which middle matrix an entry uses: the coefficients themselves (the value and the directions `r`, `z`), or
`turned` (the direction `φ`), and the component. -/
inductive Mid
  | plain (i : Fin 3)
  | turn (i : Fin 3)

noncomputable def Mid.of (M : ArithModel) (nm : ℤ) (c : Fin 3 → ComplexF) : Mid → ComplexF
  | .plain i => c i
  | .turn i => turned M nm c i

noncomputable def Mid.exact (nm : ℤ) (c : Fin 3 → ℂ) : Mid → ℂ
  | .plain i => c i
  | .turn i => turned_exact nm c i

/-- What one entry `(a, b)` of one array reads: for each of the `P` levels the row `a` of the left table, the row `b` of
the right table, and the coefficients (places `i, j`, components `r, φ, z`). -/
structure Entry (m P : ℕ) where
  L : Fin P → Fin m → Float64Val
  R : Fin P → Fin m → Float64Val
  coef : Fin P → Fin m → Fin m → Fin 3 → ComplexF
  mid : Mid
  a : ℕ
  b : ℕ

/-- Lines 428-440 for one entry. `h` is `float(h)`, `γ` is `gamma`, `f` the factor of line 440. Returns the coefficient
and its share `e2` of the error. -/
noncomputable def entry (M : ArithModel) {m P : ℕ} (nm : ℤ) (h γ f : Float64Val) (E : Entry m P) :
    Prog (ComplexF × Float64Val) := do
  let X := fun l i j => E.mid.of M nm (E.coef l i j)
  let re ← Prog.each fun l => sandwich M (E.L l) (fun i j => (X l i j).1) (E.R l)
  let im ← Prog.each fun l => sandwich M (E.L l) (fun i j => (X l i j).2) (E.R l)
  let maj ← Prog.each fun l => sandwich M (fun i => (E.L l i).abs)
    (fun i j => M.add_rn (X l i j).1.abs (X l i j).2.abs) (fun j => (E.R l j).abs)
  let w := M.div_rn h (M.sqrt_rn (lit M ((2 * E.a + 1) * (2 * E.b + 1))))
  let g := M.mul_rn (M.mul_rn γ (add_up M maj)) w
  pure ((M.mul_rn (add_up M re) w, M.mul_rn (add_up M im) w), M.mul_rn (M.mul_rn g g) f)

/-- `np.pi`. -/
noncomputable def pi_double : ℝ := 884279719003555 / 2 ^ 48

/-- `4 * np.pi * float(r2) * (1 + (mode != (0, 0))) * 1.001`; `μ` is 1 or 2. -/
noncomputable def factor (M : ArithModel) (r2 : Float64Val) (μ : ℕ) : Float64Val :=
  M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (lit M 4) (lit M pi_double)) r2) (lit M μ)) (lit M (1001 / 1000))

/-- `HoldSplines.columns`, one name. `k` counts the contributions (a mode and a family) to this name, `q` the entries of
the array of `k`. `m = p + 1`; `gamma = (2 p + 30) 2^-53 = (2 m + 28) u`. Returns the arrays and `err2[name]`. -/
noncomputable def HoldSplines.columns (M : ArithModel) {m P K : ℕ} {Q : Fin K → ℕ} (nm : Fin K → ℤ) (μ : Fin K → ℕ)
    (h r2 : Float64Val) (E : (k : Fin K) → Fin (Q k) → Entry m P) :
    Prog (((k : Fin K) → Fin (Q k) → ComplexF) × Float64Val) := do
  let out ← Prog.each fun k => Prog.each fun q =>
    entry M (nm k) h (lit M ((2 * m + 28) * u)) (factor M r2 (μ k)) (E k q)
  let s ← Prog.each fun k => Assume.torch.sum M fun q => (out k q).2
  pure (fun k q => (out k q).1, (List.ofFn s).foldl M.add_rn float64Zero)

/-- The exact orthonormal coefficient of an entry, without the phase. `Ls`, `Rs` are the exact rows of the tables. -/
noncomputable def exact_entry {m P : ℕ} (nm : ℤ) (h : ℝ) (Ls Rs : Fin P → Fin m → ℝ) (E : Entry m P) : ℂ :=
  (∑ l, ∑ i, ∑ j, (Ls l i : ℂ) * E.mid.exact nm (fun c => (E.coef l i j c).val) * (Rs l j : ℂ))
    * ((h / Real.sqrt ((2 * E.a + 1) * (2 * E.b + 1)) : ℝ) : ℂ)

/-- The statement: conclusions 3 and 4 of the page. `tables` is what `pieces` concludes (exact algebra, then one
conversion of a fraction for each entry); `coefficients` is conclusion 6 of `check_structure`. `Λ` is any bound `≥ 1` of
the exact entries. -/
def HoldSplines.columns.Contract : Prop :=
  ∀ (M : ArithModel) (m P K : ℕ) (Q : Fin K → ℕ) (nm : Fin K → ℤ) (μ : Fin K → ℕ) (h r2 : Float64Val)
    (E : (k : Fin K) → Fin (Q k) → Entry m P) (Ls Rs : (k : Fin K) → Fin (Q k) → Fin P → Fin m → ℝ) (Λ : ℝ),
    6 ≤ m → m ≤ 12 → P ≤ 21 → (∀ k, (nm k).natAbs ≤ 1023) → (∀ k, μ k = 1 ∨ μ k = 2) →
    (∀ k, 0 < Q k) → ∑ k, μ k * Q k ≤ 2 ^ 40 →
    h.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ h.val → h.val ≤ 2000 → r2.IsFin → h.val ≤ r2.val → r2.val ≤ 2000 →
    (∀ k q, (E k q).a ≤ m ∧ (E k q).b ≤ m) → 1 ≤ Λ →
    (tables : ∀ k q l i,
      (((E k q).L l i).IsFin ∧ |((E k q).L l i).val - Ls k q l i| ≤ u * |Ls k q l i| + (2 : ℝ) ^ (-1075 : ℤ) ∧
        |Ls k q l i| ≤ Λ) ∧
      (((E k q).R l i).IsFin ∧ |((E k q).R l i).val - Rs k q l i| ≤ u * |Rs k q l i| + (2 : ℝ) ^ (-1075 : ℤ) ∧
        |Rs k q l i| ≤ Λ)) →
    (coefficients : ∀ k q l i j c,
      (((E k q).coef l i j c).1.IsFin ∧ IsFloat32Unbounded ((E k q).coef l i j c).1.val ∧
        |((E k q).coef l i j c).1.val| ≤ 2 ^ (128 : ℤ)) ∧
      (((E k q).coef l i j c).2.IsFin ∧ IsFloat32Unbounded ((E k q).coef l i j c).2.val ∧
        |((E k q).coef l i j c).2.val| ≤ 2 ^ (128 : ℤ))) →
    ∀ out, out ∈ HoldSplines.columns M nm μ h r2 E →
      NonNegOrInf out.2 ∧ ((∀ k q, (out.1 k q).IsFin) → out.2.IsFin →
        Real.sqrt (4 * Real.pi * r2.val * ∑ k, (μ k : ℝ) * ∑ q,
            ‖(out.1 k q).val - exact_entry (nm k) h.val (Ls k q) (Rs k q) (E k q)‖ ^ 2)
          ≤ 97 / 100 * Real.sqrt out.2.val + Λ / 10 ^ 266 + 1 / 10 ^ 150)

end holds.splines
