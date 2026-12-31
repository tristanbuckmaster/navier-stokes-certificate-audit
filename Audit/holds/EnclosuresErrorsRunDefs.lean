import Audit.holds.EnclosuresErrorsDefs
import Audit.holds.EnclosuresErrorsTail

/-!
# `holds/enclosures.py`: `HoldErrors._quadrature` as one function

Page: `enclosures.md`, `HoldErrors._quadrature`. The function is lines 645-754: the lines of `weights_of_pieces`, the
weights `jac`, the Gauss sums, `tail`, `gram` and the two results. The statement is `run.Contract`, the proof is in
`EnclosuresErrorsRun.lean`.

Inputs of the definition, which the program computes in lines 648-743 and which stay outside Lean: the samples `Dh`
(`D` at the nodes, with `form`, the frame and the phase), the split into blocks `bl` of one mesh cell, the
broadcasting of the arrays.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

namespace HoldErrors._quadrature

open HoldErrors.cell_errors (Piece Good)

/-- Real part (`0`) or imaginary part (`1`). -/
def part (z : ComplexF) (r : Fin 2) : Float64Val := if r = 0 then z.1 else z.2

/-- A column of `Y` without its piece: node, mode, field and component, real or imaginary part. -/
abbrev Rest (nm K : ℕ) {nq : ℕ} (mc : Fin nq → ℕ) := Fin (K * K) × Fin nm × (Σ κ : Fin nq, Fin (mc κ)) × Fin 2

section

variable {n nm nq H K : ℕ} {mc : Fin nq → ℕ}

/-- The samples: piece, mode, field, node, component, hold. -/
abbrev Samples (n nm H K : ℕ) {nq : ℕ} (mc : Fin nq → ℕ) :=
  Fin n → Fin nm → (κ : Fin nq) → Fin (K * K) → Fin (mc κ) → Fin H → ComplexF

/-- Lines 666-670 for all pieces and nodes. -/
noncomputable def weightAt (M : ArithModel) (lin : Fin n → Float64Val × Float64Val × Float64Val) (P : Fin n → Piece)
    (s wts : Fin K → Float64Val) : Fin n → Fin (K * K) → Float64Val := fun p v =>
  jac M (lin p) (P p) (s (finProdFinEquiv.symm v).1) (wts (finProdFinEquiv.symm v).1) (wts (finProdFinEquiv.symm v).2)

/-- The held root of line 739. -/
noncomputable def omega (M : ArithModel) (J : Fin n → Fin (K * K) → Float64Val) (mu : Fin nm → Float64Val) (p : Fin n)
    (v : Fin (K * K)) (a : Fin nm) : Float64Val :=
  M.sqrt_rn (M.mul_rn (J p v) (mu a))

/-- Line 739: an entry of `Y`. -/
noncomputable def held (M : ArithModel) (Dh : Samples n nm H K mc) (J : Fin n → Fin (K * K) → Float64Val)
    (mu : Fin nm → Float64Val) (p : Fin n) (h : Fin H) (r : Rest nm K mc) : Float64Val :=
  gram_part M (part (Dh p r.2.1 r.2.2.1.1 r.1 r.2.2.1.2 h) r.2.2.2) (J p r.1) (mu r.2.1)

/-- The exact product of the held sample and the held root (`Y_h` of the page). -/
noncomputable def exactY (M : ArithModel) (Dh : Samples n nm H K mc) (J : Fin n → Fin (K * K) → Float64Val)
    (mu : Fin nm → Float64Val) (p : Fin n) (h : Fin H) (r : Rest nm K mc) : ℝ :=
  (part (Dh p r.2.1 r.2.2.1.1 r.1 r.2.2.1.2 h) r.2.2.2).val * (omega M J mu p r.1 r.2.1).val

/-- The columns of one block `b` of pieces, as `reshape` lays them out (the order does not matter: the matrix product
adds in any order). -/
noncomputable def block (M : ArithModel) (Dh : Samples n nm H K mc) (J : Fin n → Fin (K * K) → Float64Val)
    (mu : Fin nm → Float64Val) (b : List (Fin n)) : (N : ℕ) × (Fin H → Fin N → Float64Val) :=
  ⟨Fintype.card (Fin b.length × Rest nm K mc), fun h col =>
    let c := (Fintype.equivFin (Fin b.length × Rest nm K mc)).symm col
    held M Dh J mu (b.get c.1) h c.2⟩

/-- `G` of the page: the exact Gram matrix of the exact products. -/
noncomputable def gramExact (M : ArithModel) (Dh : Samples n nm H K mc) (J : Fin n → Fin (K * K) → Float64Val)
    (mu : Fin nm → Float64Val) (bl : List (List (Fin n))) : Fin H → Fin H → ℝ := fun i j =>
  (bl.map fun b => ∑ c : Fin b.length × Rest nm K mc,
    exactY M Dh J mu (b.get c.1) i c.2 * exactY M Dh J mu (b.get c.1) j c.2).sum

/-- `T` of the page for one field: the exact value of the tail sum with the held `rem`, `mu_a`, `J`. -/
noncomputable def tailExact (J : Fin n → Fin (K * K) → Float64Val) (rem : Fin n → Fin nm → Fin nq → Float64Val)
    (mu : Fin nm → Float64Val) (κ : Fin nq) : ℝ :=
  ∑ p, ∑ a, (rem p a κ).val ^ 2 * (∑ v, (J p v).val) * (mu a).val

end

/-- The results of `_quadrature`, and `W = jac.sum(1)` of line 752. -/
structure Result (n nm nq H : ℕ) where
  e2 : Fin nm → Fin nq → Float64Val
  gauss : Fin nm → Fin nq → Float64Val
  count : ℕ
  err2 : Float64Val
  W : Fin n → Float64Val
  tail : Fin nq → Float64Val
  gram : Fin H → Fin H → Float64Val

section

variable {n nm nq H K : ℕ} {mc : Fin nq → ℕ}

/-- Lines 655-754 after `weights_of_pieces`. `X` says that the family is `X`. -/
noncomputable def runAt (M : ArithModel) (X : Bool) (P : Fin n → Piece) (s wts : Fin K → Float64Val)
    (Dh : Samples n nm H K mc) (rem : Fin n → Fin nm → Fin nq → Float64Val) (mu : Fin nm → Float64Val)
    (err2 : Float64Val) (tail0 : Fin nq → Float64Val) (gram0 : Fin H → Fin H → Float64Val) (bl : List (List (Fin n)))
    (lin : Fin n → Float64Val × Float64Val × Float64Val) : Prog (Result n nm nq H) := do
  let J := weightAt M lin P s wts
  let res ← Prog.each fun a : Fin nm => Prog.each fun κ : Fin nq => Prog.each fun p : Fin n =>
    piece_sum M (Dh p a κ) (J p) (rem p a κ)
  let bnd ← Prog.each fun a : Fin nm => Prog.each fun κ : Fin nq => _quadrature.e2 M (fun p => (res a κ p).2.2)
  let gs ← Prog.each fun a : Fin nm => Prog.each fun κ : Fin nq => torch.sum M (fun p => (res a κ p).1)
  let W ← Prog.each fun p : Fin n => torch.sum M (J p)
  let tl ← Prog.each fun κ : Fin nq => _quadrature.tail M (tail0 κ) (fun p a => rem p a κ) W mu
  let g ← (if X then _quadrature.gram M gram0 (bl.map (block M Dh J mu)) else pure gram0)
  pure ⟨bnd, gs, n, err2, W, tl, g⟩

/-- `HoldErrors._quadrature`, lines 645-754. -/
noncomputable def run (M : ArithModel) (X : Bool) (P : Fin n → Piece) (s wts : Fin K → Float64Val)
    (Dh : Samples n nm H K mc) (rem : Fin n → Fin nm → Fin nq → Float64Val) (mu : Fin nm → Float64Val)
    (err2 : Float64Val) (tail0 : Fin nq → Float64Val) (gram0 : Fin H → Fin H → Float64Val)
    (bl : List (List (Fin n))) : Prog (Result n nm nq H) := do
  let lin ← HoldErrors.weights_of_pieces M (fun p => (P p).row)
  runAt M X P s wts Dh rem mu err2 tail0 gram0 bl lin

end

/-! ## The exact objects of the statement -/

/-- What is classical of the Gauss rule with 20 nodes and is used: exact up to degree 39, the nodes are at most
`0.99313` in modulus, the weights lie between `0.0176` and `0.16`. That the rule which FLINT encloses
(`gauss_rule`) has these numbers is not proved in Lean. -/
structure GaussFacts {K : ℕ} (x w : Fin K → ℝ) : Prop where
  rule : Rule x w
  node : ∀ a, |x a| ≤ 99313 / 100000
  low : ∀ a, 176 / 10000 ≤ w a
  high : ∀ a, w a ≤ 16 / 100

/-- The coefficients of the exact weight `J*(s) = (A + B s) rho(s) (b - a) (d - c) / 4` of the page, item 1. -/
noncomputable def coef (line : Float64Val × Float64Val × Float64Val) (q : Piece) : Fin 3 → ℝ :=
  let A := line.1.val
  let B := line.2.1.val
  let h := (q.row.b.val - q.row.a.val) * (q.d.val - q.c.val) / 4
  let m := (q.row.a.val + q.row.b.val) / 2
  let e := (q.row.b.val - q.row.a.val) / 2
  if q.row.kind = 1 then ![A * m * h, (A * e + B * m) * h, B * e * h]
  else ![A * line.2.2.val * h, B * line.2.2.val * h, 0]

/-- The combination of the holds with the coefficients `c`, component by component. -/
noncomputable def comb {mc H : ℕ} (c : Fin H → ℝ) :
    EuclideanSpace ℂ (Fin mc × Fin H) →ₗ[ℝ] EuclideanSpace ℂ (Fin mc) where
  toFun v := WithLp.toLp 2 fun i => ∑ h, c h • v (i, h)
  map_add' v w := by
    ext i
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    ext i
    simp [Finset.smul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring

section

variable {n nm nq H K : ℕ} {mc : Fin nq → ℕ}

/-- What the statement assumes of the inputs. Who supplies it: the sizes are the page's "Assumes"; `piece`:
`covers.pieces` and `cell_errors.loop.Contract` (the inner interval starts as `[0, 1]`); `node`, `weight`:
`gauss_rule.contract`; `mu_spec`, `mult`: `__init__.contract`; `cont`, `cut`, `sample`, `rem_spec`, `zero`: the page of
`cell_errors` (the rounding of the samples is not in Lean). -/
structure Assumed (P : Fin n → Piece) (x w : Fin K → ℝ) (s wts : Fin K → Float64Val) (m : Fin nm → ℕ)
    (mu : Fin nm → Float64Val) (Dh : Samples n nm H K mc) (rem : Fin n → Fin nm → Fin nq → Float64Val)
    (D : Fin n → Fin nm → (κ : Fin nq) → ℝ → ℝ → EuclideanSpace ℂ (Fin (mc κ) × Fin H))
    (cf : Fin n → Fin nm → (κ : Fin nq) → Fin 19 → Fin 19 → EuclideanSpace ℂ (Fin (mc κ) × Fin H))
    (eps sig : Fin n → Fin nm → Fin nq → ℝ) : Prop where
  n_le : n ≤ 10 ^ 10
  nm_le : nm ≤ 180
  H_le : H ≤ 1000
  K_le : K ≤ 40
  mc_le : ∀ κ, mc κ ≤ 9
  piece : ∀ p, Good (P p) ∧ PieceOk (P p).row ∧ 0 ≤ (P p).c.val ∧ (P p).d.val ≤ 1
  gauss : GaussFacts x w
  node : ∀ a, (s a).IsFin ∧ |(s a).val - x a| ≤ 21 / 10 ^ 16
  weight : ∀ a, (wts a).IsFin ∧ |(wts a).val - w a| ≤ 21 / 10 ^ 16
  mult : ∀ a, 1 ≤ m a ∧ m a ≤ 2
  mu_spec : ∀ a, (mu a).IsFin ∧ 4 * Real.pi * m a ≤ (mu a).val ∧ (mu a).val ≤ 4 * Real.pi * m a * (1 + 2 / 10 ^ 15)
  cont : ∀ p a κ, Continuous (fun y : ℝ × ℝ => D p a κ y.1 y.2)
  eps0 : ∀ p a κ, 0 ≤ eps p a κ
  sig0 : ∀ p a κ, 0 ≤ sig p a κ
  cut : ∀ p a κ s t, -1 ≤ s → s ≤ 1 → -1 ≤ t → t ≤ 1 → ‖D p a κ s t - poly (cf p a κ) s t‖ ≤ eps p a κ
  sample : ∀ p a κ v, ‖vec (Dh p a κ v) - D p a κ (x (finProdFinEquiv.symm v).1) (x (finProdFinEquiv.symm v).2)‖
    ≤ sig p a κ
  rem_spec : ∀ p a κ, (rem p a κ).IsFin ∧ 0 ≤ (rem p a κ).val ∧ 2 * eps p a κ + sig p a κ ≤ (rem p a κ).val
  zero : ∀ p a κ, (rem p a κ).val = 0 → ∀ s t, -1 ≤ s → s ≤ 1 → -1 ≤ t → t ≤ 1 → D p a κ s t = 0

/-- (M) of the page: no range event at the products of lines 666-670 and 752. -/
structure NoEvents (M : ArithModel) (P : Fin n → Piece) (s wts : Fin K → Float64Val) (mu : Fin nm → Float64Val)
    (rem : Fin n → Fin nm → Fin nq → Float64Val) (lin : Fin n → Float64Val × Float64Val × Float64Val)
    (W : Fin n → Float64Val) : Prop where
  weights : ∀ p v, ∀ o ∈ jac_ops M (lin p) (P p) (s (finProdFinEquiv.symm v).1) (wts (finProdFinEquiv.symm v).1)
    (wts (finProdFinEquiv.symm v).2), Monitor.small o.1 o.2 = false
  tail : ∀ p a κ,
    Monitor.small ((rem p a κ).val * (rem p a κ).val) (M.mul_rn (rem p a κ) (rem p a κ)) = false ∧
    Monitor.small ((M.mul_rn (rem p a κ) (rem p a κ)).val * (W p).val)
      (M.mul_rn (M.mul_rn (rem p a κ) (rem p a κ)) (W p)) = false ∧
    Monitor.small ((M.mul_rn (M.mul_rn (rem p a κ) (rem p a κ)) (W p)).val * (mu a).val)
      (tail_term M (rem p a κ) (W p) (mu a)) = false

end

/-- The three lines of the page on `gram` (conclusions of `gram.Contract`). -/
def GramLines {H : ℕ} (n1 n2 : ℕ) (G : Fin H → Fin H → ℝ) (out : Fin H → Fin H → Float64Val) : Prop :=
  let trG := ∑ i, G i i
  (∀ y : Fin H → ℝ, 0 ≤ ∑ i, ∑ j, y i * y j * G i j) ∧ (∀ i, 0 ≤ (out i i).val) ∧
  (∀ i j, |(out i j).val - G i j| ≤ ((n1 : ℝ) + n2 + 61 / 10) * u * (Real.sqrt (G i i) * Real.sqrt (G j j))
    + 1 / 10 ^ 314 * (Real.sqrt (G i i) + Real.sqrt (G j j)) + 1 / 10 ^ 300) ∧
  (∀ y : Fin H → ℝ, |∑ i, ∑ j, y i * y j * (G i j - (out i j).val)| ≤ ∑ i, ∑ j, |y i| * |y j| * |G i j - (out i j).val|) ∧
  (∀ y : Fin H → ℝ, ∑ i, ∑ j, |y i| * |y j| * |G i j - (out i j).val|
    ≤ (((n1 : ℝ) + n2 + 8) * u * trG + 1 / 10 ^ 290) * ∑ i, y i ^ 2) ∧
  (∀ y : Fin H → ℝ, ∑ i, ∑ j, |y i| * |y j| * |(out i j).val| ≤ (1001 / 1000 * trG + 1 / 10 ^ 290) * ∑ i, y i ^ 2)

/-- **The function.** For every run with 0 range events: the weight that is bounded dominates the true weight; the
held weights; conclusion 1 (`e2`); the number of pieces and `err2`; `tail`; the sum over a combination of the holds
with `G` and `T`; and `gram`. -/
def run.Contract : Prop :=
  ∀ (M : ArithModel) (X : Bool) (n nm nq H K : ℕ) (mc : Fin nq → ℕ) (P : Fin n → Piece) (s wts : Fin K → Float64Val)
    (Dh : Samples n nm H K mc) (rem : Fin n → Fin nm → Fin nq → Float64Val) (mu : Fin nm → Float64Val)
    (err2 : Float64Val) (tail0 : Fin nq → Float64Val) (gram0 : Fin H → Fin H → Float64Val) (bl : List (List (Fin n)))
    (x w : Fin K → ℝ) (m : Fin nm → ℕ)
    (D : Fin n → Fin nm → (κ : Fin nq) → ℝ → ℝ → EuclideanSpace ℂ (Fin (mc κ) × Fin H))
    (cf : Fin n → Fin nm → (κ : Fin nq) → Fin 19 → Fin 19 → EuclideanSpace ℂ (Fin (mc κ) × Fin H))
    (eps sig : Fin n → Fin nm → Fin nq → ℝ),
    Assumed P x w s wts m mu Dh rem D cf eps sig → (∀ κ, NonNegOrInf (tail0 κ)) → bl.flatten.Perm (List.finRange n) →
    ∀ lin ∈ HoldErrors.weights_of_pieces M (fun p => (P p).row),
    ∀ out ∈ runAt M X P s wts Dh rem mu err2 tail0 gram0 bl lin, NoEvents M P s wts mu rem lin out.W →
      let J := weightAt M lin P s wts
      -- item 1: `J*` is at least the true weight `r |hi - lo| (b - a) (d - c) / 4`
      (∀ p (s' : ℝ), -1 ≤ s' → s' ≤ 1 →
        let v := ((P p).row.a.val + (P p).row.b.val) / 2 + ((P p).row.b.val - (P p).row.a.val) / 2 * s'
        0 ≤ quadratic (coef (lin p) (P p)) s' ∧
        ∀ y ∈ Set.uIcc (side (P p).row.lo v) (side (P p).row.hi v),
          (if (P p).row.kind = 1 then v else y) * max (side (P p).row.hi v - side (P p).row.lo v) 0
            * (((P p).row.b.val - (P p).row.a.val) * ((P p).d.val - (P p).c.val) / 4)
            ≤ quadratic (coef (lin p) (P p)) s') ∧
      -- item 3: the held weights
      (∀ p v, (J p v).IsFin ∧
        (1 + 98 / 10 ^ 12) * (quadratic (coef (lin p) (P p)) (x (finProdFinEquiv.symm v).1)
          * w (finProdFinEquiv.symm v).1 * w (finProdFinEquiv.symm v).2) ≤ (J p v).val ∧ (J p v).val ≤ 10 ^ 12) ∧
      -- conclusion 1
      (∀ a κ, (out.e2 a κ).IsFin →
        ∑ p, ∫ s' in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, quadratic (coef (lin p) (P p)) s' * ‖D p a κ s' t‖ ^ 2
          ≤ (out.e2 a κ).val) ∧
      -- conclusions 3, 4
      (out.count = n ∧ out.err2 = err2) ∧
      -- `tail`
      (∀ κ, (out.tail κ).IsFin → (tail0 κ).IsFin ∧
        (1 - u) * (tail0 κ).val + (1 - u) ^ (n * nm + 5 + K * K) * tailExact J rem mu κ ≤ (out.tail κ).val ∧
        (ZeroOrBig (tail0 κ) → ZeroOrBig (out.tail κ))) ∧
      -- the combination of the holds
      (∀ c : Fin H → ℝ,
        Real.sqrt (4 * Real.pi * ∑ p, ∑ a, ∑ κ, (m a : ℝ) *
            ∫ s' in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1,
              quadratic (coef (lin p) (P p)) s' * ‖comb c (D p a κ s' t)‖ ^ 2) ≤
          Real.sqrt (∑ i, ∑ j, c i * c j * gramExact M Dh J mu bl i j)
          + Real.sqrt (∑ h, c h ^ 2) * Real.sqrt (∑ κ, tailExact J rem mu κ)) ∧
      -- `gram`
      (X = false → out.gram = gram0) ∧
      (X = true → gram0 = (fun _ _ => float64Zero) → (∀ i j, (out.gram i j).IsFin) →
        ∀ n1 n2 : ℕ, bl.length ≤ n2 → (∀ b ∈ bl, Fintype.card (Fin b.length × Rest nm K mc) ≤ n1) →
          ((n1 : ℝ) + n2) * u ≤ 1 / 10 ^ 9 → GramLines n1 n2 (gramExact M Dh J mu bl) out.gram)

end HoldErrors._quadrature

end holds.enclosures
