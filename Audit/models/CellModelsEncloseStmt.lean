import Audit.models.cell_models
import Audit.Common.CheckedProduct
import Audit.holds.covers

/-!
# `models/cell_models.py`: `_primitive_bounds`, `majorants`, `enclose`. Definitions and statements

Page: `cell_models.md`. This file holds the definitions and the statements (each a `Prop`, not a theorem).
Proofs stand in `CellModelsEnclose*.lean`.

`enclose` gets Lean for one step only (`LEAN_SCOPE.md`): lines 618-619, 664, 695-716, 723-725 and 729-731.
-/

open NSOrbit NSOrbit.KitFloat Common Polynomial
open holds.covers (pieces.Row)

namespace models.cell_models

/-! ## `_primitive_bounds` (lines 372-444) -/

/-- Half the sum of the axes of the ellipse with foci `±1` through `x` ("sum of half axes"). -/
noncomputable def halfAxes (x : ℂ) : ℝ :=
  (‖x - 1‖ + ‖x + 1‖) / 2 + Real.sqrt (((‖x - 1‖ + ‖x + 1‖) / 2) ^ 2 - 1)

/-- The numbers of one row that lines 376-398 make, as held. -/
structure PrimConsts where
  L0 : Float64Val
  inv_L0 : Float64Val
  inv_rc2 : Float64Val
  r1 : Float64Val
  to_rho : Float64Val
  z1 : Float64Val
  to_z : Float64Val
  t_lo : Float64Val
  s_hi : Float64Val
  inv_ht : Float64Val
  neg_inv_ht : Float64Val
  x_lo : Float64Val
  inv_hx : Float64Val

/-- The constants for a piece in the mesh cell `(i, j)`. `rc ** 2` is a power of the C library (1 ulp). -/
noncomputable def prim_consts (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (rc : Float64Val)
    (box : Cells.Box) : Prog PrimConsts := do
  let rc2 ← Lib.rel True (2 * u) (rc.val ^ 2)
  let iht ← holds.fields.torch_quotient M float64One (G.half_t i)
  let niht ← holds.fields.torch_quotient M float64One.neg (G.half_t i)
  let ihx ← holds.fields.torch_quotient M float64One (G.half_x j)
  pure { L0 := G.L0, inv_L0 := M.div_rn float64One G.L0, inv_rc2 := M.div_rn float64One rc2,
         r1 := box.r1, to_rho := M.div_rn float64Two (M.sub_rn box.r2 box.r1),
         z1 := box.z1, to_z := M.div_rn float64Two (M.sub_rn box.z2 box.z1),
         t_lo := G.t_knots i.castSucc, s_hi := G.s_knots i.succ, inv_ht := iht, neg_inv_ht := niht,
         x_lo := G.x_knots j.castSucc, inv_hx := ihx }

/-- One entry of the tables of `grids`: centre and radius for `s1`, then for `s2`. -/
structure TableEntry where
  c1 : ComplexF
  r1 : Float64Val
  c2 : ComplexF
  r2 : Float64Val

/-- Lines 402-437 for one piece and one pair of table discs: the 11 numbers of `PRIMITIVES` on this pair, and
whether the monitor `disc` counted an event. `low` is the test `t_hi <= .5` of line 418. -/
noncomputable def prim_point (M : ArithModel) (c : PrimConsts) (low : Prop) (row : pieces.Row) (u0 u1 : Float64Val)
    (s1 s2 : Disc) : Prog ((Fin 11 → Float64Val) × Bool) := do
  let p ← holds.covers.param_map M row u0 u1 s1 s2
  let R := p.1.r
  let a ← holds.covers.Disc.__add__.number M R c.L0
  let q ← holds.covers.Disc.inv M a.1
  let s ← holds.covers.Disc.__mul__.number M q.1 c.L0
  let t ← holds.covers.Disc.__mul__ M R q.1
  let ri ← holds.covers.Disc.inv M R
  let zr ← holds.covers.Disc.__mul__ M p.1.z ri.1
  let rr ← holds.covers.Disc.__mul__ M p.1.rho ri.1
  let X := if row.kind = 2 then p.1.sin else zr.1
  let Q := if row.kind = 2 then p.1.cos else rr.1
  let sq ← holds.covers.Disc.__mul__ M R R
  let wa ← holds.covers.Disc.__mul__.number M sq.1 c.inv_rc2
  let w ← holds.covers.Disc.__add__.number M wa.1 float64One
  let wi ← holds.covers.Disc.inv M w.1
  let b ← holds.covers.Disc.__add__.number M R c.L0
  let si ← holds.covers.Disc.__mul__.number M b.1 c.inv_L0
  let tm ← holds.covers.Disc.__mul__.number M ri.1 c.L0
  let ti ← holds.covers.Disc.__add__.number M tm.1 float64One
  let d1 ← holds.covers.Disc.__mul__ M wi.1 si.1
  let d2 ← holds.covers.Disc.__mul__ M d1.1 si.1
  let di ← holds.covers.Disc.__mul__.number M d2.1 c.inv_rc2
  -- line 418, both branches
  let x1 ← holds.covers.Disc.__sub__.number M t.1 c.t_lo
  let x2 ← holds.covers.Disc.__mul__.number M x1.1 c.inv_ht
  let x3 ← holds.covers.Disc.__sub__.number M x2.1 float64One
  let y1 ← holds.covers.Disc.__sub__.number M s.1 c.s_hi
  let y2 ← holds.covers.Disc.__mul__.number M y1.1 c.neg_inv_ht
  let y3 ← holds.covers.Disc.__add__.number M y2.1 float64One
  let xi := open Classical in if low then x3.1 else y3.1
  -- line 419
  let e1 ← holds.covers.Disc.__sub__.number M X c.x_lo
  let e2 ← holds.covers.Disc.__mul__.number M e1.1 c.inv_hx
  let eta ← holds.covers.Disc.__sub__.number M e2.1 float64One
  -- lines 426-427
  let g1 ← holds.covers.Disc.__sub__.number M p.1.rho c.r1
  let g2 ← holds.covers.Disc.__mul__.number M g1.1 c.to_rho
  let urho ← holds.covers.Disc.__sub__.number M g2.1 float64One
  let h1 ← holds.covers.Disc.__sub__.number M p.1.z c.z1
  let h2 ← holds.covers.Disc.__mul__.number M h1.1 c.to_z
  let uz ← holds.covers.Disc.__sub__.number M h2.1 float64One
  -- lines 421-425: the angle of the disc of `w`
  let m1 ← holds.covers.torch.cabs w.1.1
  let m2 ← holds.covers.torch.cabs w.1.1
  let angle ← Lib.approx (ComplexF.IsFin w.1.1) (4000 * u) etaMin |Complex.arg (ComplexF.val w.1.1)|
  let spread := clampHigh float64One (M.mul_rn (M.div_rn w.1.2 m2) (one_plus M (1 / 10 ^ 14)))
  let asn ← Lib.approx spread.IsFin (4000 * u) etaMin (Real.arcsin spread.val)
  let half := M.mul_rn (M.mul_rn (lit M (1 / 2)) (M.add_rn angle asn)) (one_plus M (1 / 10 ^ 12))
  -- lines 428-430
  let v0 ← holds.covers.Disc.ellipse M xi
  let v1 ← holds.covers.Disc.ellipse M eta.1
  let v2 ← holds.covers.Disc.ellipse M urho.1
  let v3 ← holds.covers.Disc.ellipse M uz.1
  let v4 ← holds.covers.Disc.upper M t.1
  let v5 ← holds.covers.Disc.upper M s.1
  let v6 ← holds.covers.Disc.upper M Q
  let v7 ← holds.covers.Disc.upper M ti.1
  let v8 ← holds.covers.Disc.upper M si.1
  let v9 ← holds.covers.Disc.upper M di.1
  let v10 := open Classical in if Float64Val.lt w.1.2 w.1.1.1 then half else .posInf
  pure (![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10],
    p.2 || a.2 || q.2 || s.2 || t.2 || ri.2 || zr.2 || rr.2 || sq.2 || wa.2 || w.2 || wi.2 || b.2 || si.2 ||
    tm.2 || ti.2 || d1.2 || d2.2 || di.2 || x1.2 || x2.2 || x3.2 || y1.2 || y2.2 || y3.2 || e1.2 || e2.2 ||
    eta.2 || g1.2 || g2.2 || urho.2 || h1.2 || h2.2 || uz.2 || holds.covers.disc_event_div m1)

/-- Lines 401-437 for one table entry: the two discs are made (line 401), then `prim_point`. -/
noncomputable def prim_entry (M : ArithModel) (c : PrimConsts) (low : Prop) (row : pieces.Row) (u0 u1 : Float64Val)
    (T : TableEntry) : Prog ((Fin 11 → Float64Val) × Bool) := do
  let d1 ← holds.covers.Disc.__init__ M T.c1 T.r1
  let d2 ← holds.covers.Disc.__init__ M T.c2 T.r2
  let v ← prim_point M c low row u0 u1 d1.1 d2.1
  pure (v.1, d1.2 || d2.2 || v.2)

/-- Lines 401-442 for one variable, one ellipse and one piece. `T1` is the table that covers (`check = 1`), `T0`
the table of the boundary (`check = 0`). `starts` says that the piece starts at the origin (line 385); then
number 7 is replaced by 0 (line 432). -/
noncomputable def prim_row (M : ArithModel) (c : PrimConsts) (low : Prop) (row : pieces.Row) (u0 u1 : Float64Val)
    (starts : Prop) {n1 n0 : ℕ} (T1 : Fin n1 → TableEntry) (T0 : Fin n0 → TableEntry) :
    Prog ((Fin 11 → Float64Val) × Bool) := do
  let cov ← Prog.each fun k : Fin n1 => prim_entry M c low row u0 u1 (T1 k)
  let bnd ← Prog.each fun k : Fin n0 => prim_entry M c low row u0 u1 (T0 k)
  let value : ((Fin 11 → Float64Val) × Bool) → Fin 11 → Float64Val := fun v i =>
    open Classical in if starts ∧ i = 7 then float64Zero else v.1 i
  let sup ← Prog.each fun i : Fin 11 => Assume.torch.max fun k => value (bnd k) i
  pure (open Classical in
    (if (∀ k i, (value (cov k) i).IsFin) ∧ (∀ i, (sup i).IsFin) then sup else fun _ => Float64Val.posInf,
     decide ((∃ k, (cov k).2 = true) ∨ (∃ k, (bnd k).2 = true))))

/-- A piece: its row of numbers, `u0` and `u1`, and its mesh cell. -/
structure Piece (G : Mesh) where
  i : Fin G.nt
  j : Fin G.nx
  row : pieces.Row
  u0 : Float64Val
  u1 : Float64Val

/-- Line 385. -/
def Piece.starts {G : Mesh} (p : Piece G) : Prop := p.row.kind = 2 ∧ p.u0.val = 0

open Classical in
noncomputable instance {G : Mesh} (p : Piece G) : Decidable p.starts := inferInstanceAs (Decidable (_ ∧ _))

/-- The tables that `grids` gives: for a variable (0 = `s1`, 1 = `s2`), an ellipse, and `starts`. -/
structure Tables where
  n : Fin 2 → Fin 6 → Bool → ℕ
  t : (a : Fin 2) → (e : Fin 6) → (b : Bool) → Fin (n a e b) → TableEntry

/-- **`_primitive_bounds`** (lines 372-444): an array [2 variables, 6 ellipses, pieces, 11 numbers]. -/
noncomputable def _primitive_bounds (M : ArithModel) (G : Mesh) (rc : Float64Val) (box : Cells.Box) {π : Type}
    (P : π → Piece G) (T1 T0 : Tables) : Prog (Fin 2 → Fin 6 → π → (Fin 11 → Float64Val) × Bool) :=
  Prog.each fun a => Prog.each fun e => Prog.each fun p => do
    let c ← prim_consts M G (P p).i (P p).j rc box
    prim_row M c ((G.t_knots (P p).i.succ).val ≤ 1 / 2) (P p).row (P p).u0 (P p).u1 (P p).starts
      (T1.t a e (decide (P p).starts)) (T0.t a e (decide (P p).starts))

/-! ### The exact functions -/

/-- The exact constants of a row. `W = 1 + R^2 / rc^2`. -/
noncomputable def prim_W (rc : ℝ) (row : pieces.Row) (u0 u1 : Float64Val) (x y : ℂ) : ℂ :=
  holds.covers.param_map.RC row u0 u1 x y * holds.covers.param_map.RC row u0 u1 x y * ((rc : ℂ) ^ 2)⁻¹ + 1

/-- The 11 functions of the page at `s1 = x`, `s2 = y`: `ξ, η, u_ρ, u_z, t, s, Q, 1/t, 1/s, 1/d, log (1+R^2/rc^2)`.
`Ht`, `Hx` are the exact half widths of the mesh cell. -/
noncomputable def prim_exact (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (rc : ℝ) (box : Cells.Box) (row : pieces.Row)
    (u0 u1 : Float64Val) (x y : ℂ) : Fin 11 → ℂ :=
  let R := holds.covers.param_map.RC row u0 u1 x y
  let ρ := holds.covers.param_map.rhoC row u0 u1 x y
  let z := holds.covers.param_map.zC row u0 u1 x y
  let v := holds.covers.param_map.vC row x
  let L0 : ℂ := G.L0.val
  let t := R * (R + L0)⁻¹
  let s := (R + L0)⁻¹ * L0
  let X := if row.kind = 2 then Complex.sin v else z * R⁻¹
  let Q := if row.kind = 2 then Complex.cos v else ρ * R⁻¹
  let W := prim_W rc row u0 u1 x y
  let sinv := (R + L0) * L0⁻¹
  let tinv := R⁻¹ * L0 + 1
  let dinv := W⁻¹ * sinv * sinv * ((rc : ℂ) ^ 2)⁻¹
  let xi := open Classical in
    if (G.t_knots i.succ).val ≤ 1 / 2 then (t - (G.t_knots i.castSucc).val) * ((G.Ht i : ℝ) : ℂ)⁻¹ - 1
    else (s - (1 - ((G.t_knots i.succ).val : ℂ))) * (-((G.Ht i : ℝ) : ℂ)⁻¹) + 1
  let eta := (X - (G.x_knots j.castSucc).val) * ((G.Hx j : ℝ) : ℂ)⁻¹ - 1
  let urho := (ρ - box.r1.val) * (2 / ((box.r2.val - box.r1.val : ℝ) : ℂ)) - 1
  let uz := (z - box.z1.val) * (2 / ((box.z2.val - box.z1.val : ℝ) : ℂ)) - 1
  ![xi, eta, urho, uz, t, s, Q, tinv, sinv, dinv, Complex.log W]

/-- The point of the two variables: the variable `a` is `σ`, the other one is the real number `o`. -/
noncomputable def at_var (a : Fin 2) (σ o : ℂ) : ℂ × ℂ := if a = 0 then (σ, o) else (o, σ)

/-- `[-1, 1]` in the complex plane. -/
def segmentC : Set ℂ := {z | z.im = 0 ∧ |z.re| ≤ 1}

/-- An entry of a table is finite and of moderate size. -/
def TableEntry.Ok (T : TableEntry) : Prop :=
  ComplexF.IsFin T.c1 ∧ T.r1.IsFin ∧ 0 ≤ T.r1.val ∧ T.r1.val ≤ 20 ∧ ‖ComplexF.val T.c1‖ ≤ 20 ∧
  ComplexF.IsFin T.c2 ∧ T.r2.IsFin ∧ 0 ≤ T.r2.val ∧ T.r2.val ≤ 20 ∧ ‖ComplexF.val T.c2‖ ≤ 20

/-- The discs of a table cover all pairs `(σ, o)` with `σ` in the upper half of `S` and `o` in `O`, where `σ` is the
variable `a`. This is what `models/exact_checks.py:178-201` tests with exact numbers. -/
def Covered (a : Fin 2) {n : ℕ} (T : Fin n → TableEntry) (S O : Set ℂ) : Prop :=
  ∀ σ ∈ S, 0 ≤ σ.im → ∀ o ∈ O, ∃ k, ‖(at_var a σ o).1 - ComplexF.val (T k).c1‖ ≤ (T k).r1.val ∧
    ‖(at_var a σ o).2 - ComplexF.val (T k).c2‖ ≤ (T k).r2.val

/-- What the tables must cover. `κ` is the sum of half axes of the ellipse, `κP` the number `POLAR_RHO` = 2.2 for
the second variable of a piece that starts at the origin, when the first variable is the one on the ellipse. -/
def TablesOk (T1 T0 : Tables) (κ : Fin 6 → ℝ) (κP : ℝ) : Prop :=
  (∀ a e b k, (T1.t a e b k).Ok) ∧ (∀ a e b k, (T0.t a e b k).Ok) ∧ (∀ a e b, 0 < T0.n a e b) ∧
  (∀ a e b, Covered a (T1.t a e b) (bernsteinRegion (κ e))
    (if b = true ∧ a = 0 then bernsteinRegion κP else segmentC)) ∧
  (∀ a e b, Covered a (T0.t a e b) (bernsteinEllipse (κ e))
    (if b = true ∧ a = 0 then bernsteinEllipse κP else segmentC))

/-- The conclusions of the page for one variable, one ellipse and one piece with the 11 numbers `N`. -/
def PrimConclusion (G : Mesh) (rc : ℝ) (box : Cells.Box) (p : Piece G) (a : Fin 2) (κ : ℝ)
    (N : Fin 11 → Float64Val) : Prop :=
  let f := fun (σ o : ℂ) =>
    prim_exact G p.i p.j rc box p.row p.u0 p.u1 (at_var a σ o).1 (at_var a σ o).2
  (∀ i, N i = .posInf) ∨
    ((∀ i, (N i).IsFin) ∧
     -- 1. analytic in a neighbourhood of the closed ellipse
     (∀ o ∈ segmentC, ∃ U : Set ℂ, IsOpen U ∧ bernsteinRegion κ ⊆ U ∧
       ∀ i : Fin 11, ¬(p.starts ∧ i = 7) → AnalyticOnNhd ℂ (fun σ => f σ o i) U) ∧
     -- 2. the bounds on the closed ellipse
     (∀ o ∈ segmentC, ∀ σ ∈ bernsteinRegion κ,
       (∀ i : Fin 11, i.val < 4 → halfAxes (f σ o i) ≤ (N i).val) ∧
       (∀ i : Fin 11, 4 ≤ i.val → i.val < 10 → ¬(p.starts ∧ i = 7) → ‖f σ o i‖ ≤ (N i).val) ∧
       0 < (prim_W rc p.row p.u0 p.u1 (at_var a σ o).1 (at_var a σ o).2).re ∧
       |(prim_W rc p.row p.u0 p.u1 (at_var a σ o).1 (at_var a σ o).2).arg| / 2 ≤ (N 10).val) ∧
     -- the sizes that `majorants` needs for its logarithms
     (∀ i : Fin 11, i.val < 4 → 1 ≤ (N i).val) ∧
     (∀ i : Fin 11, 4 ≤ i.val → i.val < 10 → ¬(p.starts ∧ i = 7) → 1 / 10 ^ 300 ≤ (N i).val) ∧
     -- number 8 of the page for a piece that starts at the origin (line 432)
     (p.starts → N 7 = float64Zero) ∧
     0 ≤ (N 10).val)

/-- **Statement for `_primitive_bounds`.** The mesh facts, the box and the rows are what the page takes from its
suppliers; the tables cover (test `models/exact_checks.py:178-201`); no event of the monitor `disc` (test
`models/stage.py:201`). -/
def _primitive_bounds.Contract : Prop :=
  ∀ (M : ArithModel) (G : Mesh) (rc : Float64Val) (box : Cells.Box) (π : Type) (P : π → Piece G) (T1 T0 : Tables)
    (κ : Fin 6 → ℝ) (κP : ℝ),
    rc.IsFin → 10 ≤ rc.val → rc.val ≤ 200 →
    (∀ p, G.CellFacts (P p).i (P p).j) →
    Side box.r1 box.r2 → Side box.z1 box.z2 → 0 ≤ box.r1.val → 0 ≤ box.z1.val →
    box.r2.val ≤ 10 ^ 12 → box.z2.val ≤ 10 ^ 12 →
    (∀ p, holds.covers.param_map.Sizes (P p).row (P p).u0 (P p).u1) →
    (∀ e, 1 < κ e ∧ κ e ≤ 15) → 1 < κP → κP ≤ 15 →
    TablesOk T1 T0 κ κP →
    ∀ out ∈ _primitive_bounds M G rc box P T1 T0, (∀ a e p, (out a e p).2 = false) →
      ∀ a e p, PrimConclusion G rc.val box (P p) a (κ e) (out a e p).1

/-! ## `majorants` (lines 455-516) -/

/-- `torch` power of a number `>= 0` with a whole exponent (L5): relative error `5.1 u` (2 ulp), and `2^-1000` for a
result that is too small. -/
def torch_pow (x : Float64Val) (k : ℕ) : Prog Float64Val := Prog.any fun r =>
  x.IsFin → NonNegOrInf r ∧ (r.IsFin → |r.val - x.val ^ k| ≤ 51 / 10 * u * |x.val ^ k| + 2 ^ (-1000 : ℤ))

/-- `torch.exp` (N11): 1 ulp; `+∞` and "not a number" are handed on. -/
def torch_exp (x : Float64Val) : Prog Float64Val := Prog.any fun r =>
  (x.IsFin → NonNegOrInf r ∧ (r.IsFin → |r.val - Real.exp x.val| ≤ 4 * u * Real.exp x.val + 2 ^ (-1000 : ℤ))) ∧
    (x = .posInf → r = .posInf) ∧ (x = .nan → r = .nan)

/-- The prepared mesh cell that `majorants` reads (`_prepare`): `h` labels with their numbers `idx`, the exponents
as held (`p_t, p_s, p_d, p_q`), the numbers `A` of each label, component and pair of degrees; the errors `e` are 0. -/
structure MajCell (H : ℕ) where
  h : ℕ
  nt : ℕ
  nx : ℕ
  idx : Fin h → Fin H
  ex : Fin h → Fin 24 → Fin 4 → Float64Val
  A : Fin h → Fin 24 → Fin nt → Fin nx → Float64Val

/-- The size and the first place of the quantities W, O, S (from the gradient D), G among the 24 components. -/
def qsize : Fin 4 → ℕ := ![3, 3, 9, 9]

def qoff : Fin 4 → ℕ := ![0, 3, 6, 15]

lemma qoff_lt (q : Fin 4) (c : Fin (qsize q)) : qoff q + c.val < 24 := by
  have h := c.isLt
  fin_cases q <;> simp [qsize, qoff] at h ⊢ <;> omega

/-- The component number `c` of the quantity `q`. -/
def qcomp (q : Fin 4) (c : Fin (qsize q)) : Fin 24 := ⟨qoff q + c.val, qoff_lt q c⟩

/-- One number of a real matrix product of cuBLAS (`@`, `einsum`; lines 488, 514, 723, 724, 729). cuBLAS is closed:
only `CheckedSigned` is assumed of the number (`Common/CheckedProduct.lean`; `Assumptions.md`, section 5, row "Matrix
products"; for the certified run it is tested number by number (`CUDA.md`, section (d)); no loss is allowed on these lines). A sum of rounded products in any
order is one possible result. -/
def card_dot (M : ArithModel) {n : ℕ} (a b : Fin n → Float64Val) : Prog Float64Val :=
  Prog.any fun r => CheckedSigned a b r

/-- Lines 484-495 for one label and component: the bound `sup_X`. `L` holds the logarithms
`t, s, q, sinv, dinv, tinv`. -/
noncomputable def maj_entry (M : ArithModel) (N0 N1 : Float64Val) (L : Fin 6 → Float64Val) {nt nx : ℕ}
    (ex : Fin 4 → Float64Val) (A : Fin nt → Fin nx → Float64Val) : Prog Float64Val := do
  let pk ← Prog.each fun k : Fin nt => torch_pow N0 k.val
  let pl ← Prog.each fun l : Fin nx => torch_pow N1 l.val
  -- `mono @ coeffs` (line 482)
  let supR ← card_dot M
    (fun n : Fin (nt * nx) => M.mul_rn (pk (finProdFinEquiv.symm n).1) (pl (finProdFinEquiv.symm n).2))
    (fun n => A (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2)
  let ck ← torch_pow N0 (nt - 1)
  let cl ← torch_pow N1 (nx - 1)
  let supR' := M.add_rn supR (M.mul_rn float64Zero (M.mul_rn ck cl))
  -- `_log_power_bound` (lines 450-452)
  let power : Float64Val → Float64Val → Float64Val → Float64Val := fun p up down =>
    open Classical in if Float64Val.lt p float64Zero then M.mul_rn p.neg down else M.mul_rn p up
  let expo := M.add_rn (M.add_rn (M.add_rn (power (ex 0) (L 0) (L 5)) (power (ex 1) (L 1) (L 3)))
    (M.mul_rn (ex 2) (L 4))) (M.mul_rn (M.mul_rn float64Two (ex 3)) (L 2))
  let g ← torch_exp (clampLow (lit M 230).neg expo)
  pure (M.mul_rn (clampLow (lit M (1 / 10 ^ 140)) (M.mul_rn (clampLow (lit M (1 / 10 ^ 150)) supR') g))
    (one_plus M (1 / 10 ^ 10)))

/-- The kept labels, their `w`, `beta`, and the models. -/
structure MajKept (H d : ℕ) where
  m : ℕ
  lab : Fin m → Fin H
  wt : Fin H → Float64Val
  beta : Float64Val
  models : (q : Fin 4) → Fin m → Fin (qsize q) → Fin (d + 1) → Fin (d + 1) → ComplexF

/-- Lines 506-514 for one kept label and quantity: the model part `ell @ amp.T`. `sq a` is the root of `2a+1`,
`root` the root of the area, `N2`, `N3` the sums of half axes for `u_ρ`, `u_z`. -/
noncomputable def maj_model (M : ArithModel) {d n : ℕ} (N2 N3 root : Float64Val) (sq : Fin (d + 1) → Float64Val)
    (p : Fin n → Fin (d + 1) → Fin (d + 1) → ComplexF) : Prog Float64Val := do
  let pa ← Prog.each fun a : Fin (d + 1) => torch_pow N2 a.val
  let pb ← Prog.each fun b : Fin (d + 1) => torch_pow N3 b.val
  let mods ← Prog.each fun c => Prog.each fun a => Prog.each fun b => Assume.cuda.abs M (p c a b)
  let sums ← Prog.each fun a => Prog.each fun b => Assume.torch.sum M fun c => mods c a b
  -- `ell @ amp.flatten(1).T` (line 514)
  card_dot M
    (fun k : Fin ((d + 1) * (d + 1)) => M.mul_rn (pa (finProdFinEquiv.symm k).1) (pb (finProdFinEquiv.symm k).2))
    (fun k =>
      let a := (finProdFinEquiv.symm k).1
      let b := (finProdFinEquiv.symm k).2
      M.div_rn (M.mul_rn (sums a b) (M.mul_rn (sq a) (sq b))) root)

/-- All finite (line 460). -/
def all_fin (N : Fin 11 → Float64Val) : Prop := ∀ i, (N i).IsFin

/-- Lines 475-497: the amplitude of the label `h` and the quantity `q`; 0 if the cell or the label is not stored. -/
noncomputable def maj_amp (M : ArithModel) {H : ℕ} (flat : Fin 11 → Float64Val) (L : Fin 6 → Float64Val)
    (cell : Option (MajCell H)) (h : Fin H) (q : Fin 4) : Prog Float64Val :=
  match cell with
  | none => pure float64Zero
  | some c =>
    open Classical in
    if stored : ∃ k, c.idx k = h then
      (Prog.each fun n : Fin (qsize q) =>
        maj_entry M (flat 0) (flat 1) L (c.ex stored.choose (qcomp q n)) (c.A stored.choose (qcomp q n))) >>=
        fun v => _frobenius_along M v
    else pure float64Zero

/-- Lines 498-514 for the kept label number `j`: the phase factor on `M0`, then the model. -/
noncomputable def maj_phase (M : ArithModel) {H d : ℕ} (flat : Fin 11 → Float64Val) (K : MajKept H d)
    (box : Cells.Box) (j : Fin K.m) (q : Fin 4) (M0 : Float64Val) : Prog Float64Val := do
  let growth := M.mul_rn (M.mul_rn (M.mul_rn (K.wt (K.lab j)).abs K.beta.abs) (flat 10))
    (one_plus M (1 / 10 ^ 14))
  let g ← torch_exp (clampHigh (lit M 600) growth)
  let factor := open Classical in
    if Float64Val.le growth (lit M 600) then M.mul_rn g (one_plus M (1 / 10 ^ 14)) else .posInf
  let Min := open Classical in if M0.IsFin ∧ M0.val = 0 then float64Zero else M.mul_rn M0 factor
  let sq : Fin (d + 1) → Float64Val := fun a => M.sqrt_rn (lit M ((2 * a.val + 1 : ℕ) : ℝ))
  let area := M.mul_rn (M.sub_rn box.r2 box.r1) (M.sub_rn box.z2 box.z1)
  let root ← Lib.rel area.IsFin (2 * u) (Real.sqrt area.val)
  let md ← maj_model M (flat 2) (flat 3) root sq (K.models q j)
  pure (M.add_rn Min md)

/-- **`majorants`** (lines 455-516) for one variable, ellipse and piece: the entry of one label `h` and quantity
`q`. `N` are the 11 numbers of `_primitive_bounds`; `cell = none` if the mesh cell is not stored. -/
noncomputable def majorants_entry (M : ArithModel) {H d : ℕ} (N : Fin 11 → Float64Val) (cell : Option (MajCell H))
    (K : MajKept H d) (box : Cells.Box) (h : Fin H) (q : Fin 4) : Prog Float64Val := do
  let flat : Fin 11 → Float64Val := fun i => open Classical in if all_fin N then N i else float64One
  let lt ← torch_log (flat 4)
  let ls ← torch_log (flat 5)
  let lq ← torch_log (flat 6)
  let lsi ← torch_log (flat 8)
  let ldi ← torch_log (flat 9)
  let lti ← torch_log (clampLow (lit M (1 / 10 ^ 300)) (flat 7))
  let M0 ← maj_amp M flat ![lt, ls, lq, lsi, ldi, lti] cell h q
  let M1 ← (open Classical in
    if kept : ∃ j, K.lab j = h then maj_phase M flat K box kept.choose q M0 else pure M0)
  -- lines 515-516
  pure (open Classical in if all_fin N then M.mul_rn M1 (one_plus M (1 / 10 ^ 10)) else .posInf)

/-- **`majorants`**: the array [2 variables, 6 ellipses, pieces, H labels, 4 quantities]. `B` is the output of
`_primitive_bounds`, `cell p` the prepared mesh cell of the piece `p`. -/
noncomputable def majorants (M : ArithModel) {H d : ℕ} {π : Type} (B : Fin 2 → Fin 6 → π → Fin 11 → Float64Val)
    (cell : π → Option (MajCell H)) (K : MajKept H d) (box : Cells.Box) :
    Prog (Fin 2 → Fin 6 → π → Fin H → Fin 4 → Float64Val) :=
  Prog.each fun a => Prog.each fun e => Prog.each fun p => Prog.each fun h => Prog.each fun q =>
    majorants_entry M (B a e p) (cell p) K box h q

/-! ### The exact majorant -/

/-- A power with a whole exponent that may be negative: `up^p` or `down^(-p)`. -/
noncomputable def tpow (up down : ℝ) (p : ℤ) : ℝ := if 0 ≤ p then up ^ p.toNat else down ^ (-p).toNat

/-- `P̄ · (powers)` of step 1 to 3 of "Computes", exactly, for one label and component: `n` are the 11 numbers,
`A` the numbers of the label, `pt, ps` the exponents, `pd` and `nq = 2 p_q`. -/
noncomputable def maj_comp (n : Fin 11 → ℝ) {nt nx : ℕ} (A : Fin nt → Fin nx → ℝ) (pt ps : ℤ) (pd nq : ℕ) : ℝ :=
  (∑ k : Fin nt, ∑ l : Fin nx, n 0 ^ k.val * n 1 ^ l.val * A k l)
    * (tpow (n 4) (n 7) pt * tpow (n 5) (n 8) ps * n 9 ^ pd * n 6 ^ nq)

/-- The model part of step 6 of "Computes", exactly. -/
noncomputable def maj_model_exact (n : Fin 11 → ℝ) {d m : ℕ} (area : ℝ)
    (p : Fin m → Fin (d + 1) → Fin (d + 1) → ℝ) : ℝ :=
  ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (∑ c, p c a b)
    * (Real.sqrt (2 * a.val + 1) * Real.sqrt (2 * b.val + 1) / Real.sqrt area) * n 2 ^ a.val * n 3 ^ b.val

/-- The exponents of one stored label are the whole numbers `pt, ps, pd, nq/2`, with the test of line 150. -/
def ExOk (ex : Fin 4 → Float64Val) (pt ps : ℤ) (pd nq : ℕ) : Prop :=
  (∀ m, (ex m).IsFin) ∧ (ex 0).val = pt ∧ (ex 1).val = ps ∧ (ex 2).val = pd ∧ (ex 3).val = (nq : ℝ) / 2 ∧
    |(pt : ℝ)| + |(ps : ℝ)| + pd + nq ≤ 147

/-- What `majorants` needs of the 11 numbers: the last three conclusions of `PrimConclusion`. -/
def NumbersOk (starts : Prop) (N : Fin 11 → Float64Val) : Prop :=
  (∀ i, NonNegOrInf (N i)) ∧ (all_fin N →
    (∀ i : Fin 11, i.val < 4 → 1 ≤ (N i).val) ∧
    (∀ i : Fin 11, 4 ≤ i.val → i.val < 10 → ¬(starts ∧ i = 7) → 1 / 10 ^ 300 ≤ (N i).val) ∧
    0 ≤ (N 10).val)

/-- The exact area of the box. -/
noncomputable def box_area (box : Cells.Box) : ℝ := (box.r2.val - box.r1.val) * (box.z2.val - box.z1.val)

/-- **Statement for the rounded entry of `majorants`.** The result is never `-∞`; if one of the 11 numbers is not
finite it is `+∞`. A finite result is at least the exact majorant: the amplitude part (times the phase factor for a
kept label) plus the model part. In the model part the modulus of an entry below `2^-900` counts as 0 (`kept` of
`cell_models.lean`): the shared model of the card's modulus allows an absolute error `2^-1000`, and a large power
`κ^a` can make much of it. So for such entries the page is not reached (the same gap as for `_model_rounding`).
A label that is neither stored nor kept gives 0. -/
def majorants.rounding : Prop :=
  ∀ (M : ArithModel) (H d : ℕ) (starts : Prop) (N : Fin 11 → Float64Val) (cell : Option (MajCell H))
    (K : MajKept H d) (box : Cells.Box) (h : Fin H) (q : Fin 4),
    NumbersOk starts N →
    (∀ c, cell = some c → Function.Injective c.idx ∧ c.nt ≤ 100 ∧ c.nx ≤ 100 ∧ 1 ≤ c.nt ∧ 1 ≤ c.nx ∧
      c.nt * c.nx ≤ 2500 ∧ ∀ k n k' l, NonNegOrInf (c.A k n k' l)) →
    d ≤ 100 → Function.Injective K.lab → Side box.r1 box.r2 → Side box.z1 box.z2 →
    (∀ j, (K.wt (K.lab j)).IsFin) → K.beta.IsFin →
    ∀ (pt ps : Fin 24 → ℤ) (pd nq : Fin 24 → ℕ),
    (∀ c k, cell = some c → c.idx k = h → ∀ n, ExOk (c.ex k n) (pt n) (ps n) (pd n) (nq n)) →
    ∀ out ∈ majorants_entry M N cell K box h q,
      (out = .nan ∨ NonNegOrInf out) ∧ (¬all_fin N → out = .posInf) ∧
      (out.IsFin → all_fin N ∧ 0 ≤ out.val ∧
        (∀ c k, cell = some c → c.idx k = h →
          let amp := Real.sqrt (∑ n : Fin (qsize q), maj_comp (fun i => (N i).val)
            (fun k' l => (c.A k (qcomp q n) k' l).val) (pt (qcomp q n)) (ps (qcomp q n)) (pd (qcomp q n))
            (nq (qcomp q n)) ^ 2)
          (∀ j, K.lab j = h →
            amp * Real.exp (|(K.wt h).val| * |K.beta.val| * (N 10).val)
              + maj_model_exact (fun i => (N i).val) (box_area box) (fun n a b => models.cell_models.kept (K.models q j n a b))
              ≤ out.val) ∧
          ((¬∃ j, K.lab j = h) → amp ≤ out.val)) ∧
        ((∀ c, cell = some c → ¬∃ k, c.idx k = h) →
          (∀ j, K.lab j = h →
            maj_model_exact (fun i => (N i).val) (box_area box) (fun n a b => models.cell_models.kept (K.models q j n a b))
              ≤ out.val) ∧
          ((¬∃ j, K.lab j = h) → out.val = 0)))

/-- Legendre polynomial `P_a` at a complex number. -/
noncomputable def legendreC (a : ℕ) (z : ℂ) : ℂ := aeval ((1 - z) / 2) (shiftedLegendre a)

/-- An exact amplitude: `t^pt s^ps (1/d)^pd Q^nq Σ_kl c_kl T_k(ξ) T_l(η)`. -/
noncomputable def amp_fun {nt nx : ℕ} (coef : Fin nt → Fin nx → ℂ) (pt ps : ℤ) (pd nq : ℕ)
    (ξ η t s Q dinv : ℂ) : ℂ :=
  t ^ pt * s ^ ps * dinv ^ pd * Q ^ nq
    * ∑ k : Fin nt, ∑ l : Fin nx, coef k l * ((Chebyshev.T ℂ (k.val : ℤ)).eval ξ * (Chebyshev.T ℂ (l.val : ℤ)).eval η)

/-- The polynomial of a model, `ν1`, `ν2` the norming factors of the two sides. -/
noncomputable def model_fun {d : ℕ} (p : Fin (d + 1) → Fin (d + 1) → ℂ) (ν1 ν2 : Fin (d + 1) → ℝ)
    (urho uz : ℂ) : ℂ :=
  ∑ a, ∑ b, p a b * ((ν1 a : ℂ) * (ν2 b : ℂ)) * (legendreC a.val urho * legendreC b.val uz)

/-- **Statement for the mathematics of `majorants`** (step 1 of "Why"). At one point where the 11 functions are
within the 11 numbers, the deviation `A exp(i w β/2 log W) - p`, over `m` components, is within the exact majorant,
and `A` alone is within its first part. -/
def majorants.bound : Prop :=
  ∀ (m nt nx d : ℕ) (coef : Fin m → Fin nt → Fin nx → ℂ) (A : Fin m → Fin nt → Fin nx → ℝ)
    (pt ps : Fin m → ℤ) (pd nq : Fin m → ℕ) (p : Fin m → Fin (d + 1) → Fin (d + 1) → ℂ)
    (ν1 ν2 : Fin (d + 1) → ℝ) (n : Fin 11 → ℝ) (w β : ℝ) (ξ η urho uz t s Q dinv logW : ℂ),
    (∀ c k l, ‖coef c k l‖ ≤ A c k l) → (∀ a, 0 ≤ ν1 a) → (∀ b, 0 ≤ ν2 b) →
    halfAxes ξ ≤ n 0 → halfAxes η ≤ n 1 → halfAxes urho ≤ n 2 → halfAxes uz ≤ n 3 →
    ‖t‖ ≤ n 4 → ‖s‖ ≤ n 5 → ‖Q‖ ≤ n 6 → (∀ c, pt c < 0 → ‖t⁻¹‖ ≤ n 7) → ‖s⁻¹‖ ≤ n 8 → ‖dinv‖ ≤ n 9 →
    |logW.im| / 2 ≤ n 10 →
    let amp := Real.sqrt (∑ c, maj_comp n (A c) (pt c) (ps c) (pd c) (nq c) ^ 2)
    let Amp := fun c => amp_fun (coef c) (pt c) (ps c) (pd c) (nq c) ξ η t s Q dinv
    let phase := Complex.exp (Complex.I * ((w * (β / 2) : ℝ) : ℂ) * logW)
    l2 (fun c => Amp c * phase - model_fun (p c) ν1 ν2 urho uz)
        ≤ amp * Real.exp (|w| * |β| * n 10)
          + (∑ a, ∑ b, (∑ c, ‖p c a b‖) * (ν1 a * ν2 b) * n 2 ^ a.val * n 3 ^ b.val) ∧
    l2 Amp ≤ amp

/-- **Statement for `majorants`**: the rounded entry and the mathematics. -/
def majorants.Contract : Prop := majorants.rounding ∧ majorants.bound

/-! ## `enclose` (lines 590-745): the one step -/

/-- Lines 618-619: `lam = 4 + 4 / pi**2 * log(n1 + 1)` and `(e0 + lam e1) (1 + 1e-12)`. `pi**2` is a power and
`math.log` a logarithm of the C library. -/
noncomputable def enclose_tail (M : ArithModel) (n1 : ℕ) (e0 e1 : Float64Val) : Prog Float64Val := do
  let pi2 ← Lib.rel True (2 * u) ((lit M Real.pi).val ^ 2)
  let lg ← Lib.rel True (2 * u) (Real.log ((n1 : ℝ) + 1))
  let lam := M.add_rn (lit M 4) (M.mul_rn (M.div_rn (lit M 4) pi2) lg)
  pure (M.mul_rn (M.add_rn e0 (M.mul_rn lam e1)) (one_plus M (1 / 10 ^ 12)))

/-- `_half_angle_cos` (line 530): `math.cos(math.pi * n / (2 * m))` (L10: 3 u). -/
noncomputable def _half_angle_cos (M : ArithModel) (n m : ℕ) : Prog Float64Val :=
  Lib.rel True (6 * u)
    (Real.cos (M.div_rn (M.mul_rn (lit M Real.pi) (lit M (n : ℝ))) (lit M ((2 * m : ℕ) : ℝ))).val)

/-- Line 664. -/
noncomputable def enclose_factor (M : ArithModel) (n1 m1 n2 m2 : ℕ) : Prog Float64Val := do
  let c1 ← _half_angle_cos M n1 m1
  let c2 ← _half_angle_cos M n2 m2
  pure (M.div_rn (one_plus M (1 / 10 ^ 10)) (M.mul_rn c1 c2))

/-- `torch`: the Euclidean norm of complex entries, `abs().pow(2).sum().sqrt()` (lines 698, 713). -/
noncomputable def card_norm (M : ArithModel) {n : ℕ} (X : Fin n → ComplexF) : Prog Float64Val := do
  let m ← Prog.each fun c => Assume.cuda.abs M (X c)
  let s ← Assume.torch.sum M fun c => M.mul_rn (m c) (m c)
  pure (M.sqrt_rn s)

/-- The same for real entries (line 699). -/
noncomputable def card_norm_real (M : ArithModel) {n : ℕ} (b : Fin n → Float64Val) : Prog Float64Val := do
  let s ← Assume.torch.sum M fun c => M.mul_rn (b c) (b c)
  pure (M.sqrt_rn s)

/-- `exp(i θ)` on the card (L1): absolute error `16 u`. -/
def card_expi (θ : Float64Val) : Prog ComplexF := Prog.any fun w =>
  θ.IsFin → ComplexF.IsFin w ∧ ‖ComplexF.val w - Complex.exp ((θ.val : ℂ) * Complex.I)‖ ≤ 16 * u

/-- A complex product on the card (L1): relative error `16 u`, and a loss for very small numbers. -/
def card_cmul (a b : ComplexF) : Prog ComplexF := Prog.any fun w =>
  ComplexF.IsFin a → ComplexF.IsFin b → ComplexF.IsFin w →
    ‖ComplexF.val w - ComplexF.val a * ComplexF.val b‖ ≤
      16 * u * ‖ComplexF.val a * ComplexF.val b‖ + 2 ^ (-1000 : ℤ)

/-- The numbers of one label and quantity at one node: `upper` and `free`. -/
structure NodeOut where
  upper : Float64Val
  free : Float64Val

/-- Line 716 (and 710): `size (1 + 1e-12) + 2 err`. -/
noncomputable def raised (M : ArithModel) (size err : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn size (one_plus M (1 / 10 ^ 12))) (M.mul_rn float64Two err)

/-- Lines 695-716 for one node, one quantity and one label that is not kept. `X` are the entries of the amplitude,
`allow` the allowances of `amplitudes` for them. -/
noncomputable def enclose_node_drop (M : ArithModel) {n : ℕ} (X : Fin n → ComplexF) (allow : Fin n → Float64Val) :
    Prog NodeOut := do
  let md ← card_norm M X
  let bd ← card_norm_real M allow
  let size := clampLow (lit M (1 / 10 ^ 140)) md
  let err := M.mul_rn bd (one_plus M (1 / 10 ^ 12))
  pure ⟨raised M size err, raised M size err⟩

/-- Lines 695-716 for one node, one quantity and one kept label. `V` is the output of `_model_values`, `w` and
`phi` the numbers of the phase, `r` the entry of `_model_rounding`. -/
noncomputable def enclose_node_kept (M : ArithModel) {n : ℕ} (X V : Fin n → ComplexF) (allow : Fin n → Float64Val)
    (w phi r : Float64Val) : Prog NodeOut := do
  let md ← card_norm M X
  let bd ← card_norm_real M allow
  let size := clampLow (lit M (1 / 10 ^ 140)) md
  let err := M.mul_rn bd (one_plus M (1 / 10 ^ 12))
  let e ← card_expi (M.mul_rn w phi)
  let prod ← Prog.each fun c => card_cmul (X c) e
  let dev : Fin n → ComplexF := fun c => (M.add_rn (V c).1 (prod c).1, M.add_rn (V c).2 (prod c).2)
  let err1 := M.add_rn err (M.mul_rn (lit M (1 / 10 ^ 10)) size)
  let free := raised M size err1
  let mk ← card_norm M dev
  let size1 := clampLow (lit M (1 / 10 ^ 140)) mk
  let err2 := M.add_rn err1 (M.add_rn r (lit M (1 / 10 ^ 140)))
  pure ⟨raised M size1 err2, free⟩

/-- Lines 695-716 for one node, one quantity and one kept label that is not stored in the mesh cell: `size_at` and
`err_at` stay 0 up to line 711, so only the model value `V` and `_model_rounding` enter, and `free` is 0. (A label
that is neither stored nor kept keeps `upper = free = 0`, and its amplitude is 0: nothing to prove.) -/
noncomputable def enclose_node_model (M : ArithModel) {n : ℕ} (V : Fin n → ComplexF) (r : Float64Val) :
    Prog NodeOut := do
  let mk ← card_norm M V
  let size1 := clampLow (lit M (1 / 10 ^ 140)) mk
  let err2 := M.add_rn float64Zero (M.add_rn r (lit M (1 / 10 ^ 140)))
  pure ⟨raised M size1 err2, float64Zero⟩

/-- Lines 723-725 (also 729-730): the two weighted sums over the labels and their sum, raised. The einsum is a matrix
product of cuBLAS (`card_dot`). -/
noncomputable def enclose_sums (M : ArithModel) {H : ℕ} (x y w1 w2 : Fin H → Float64Val) :
    Prog (Fin 3 → Float64Val) := do
  let s1 ← card_dot M x w1
  let s2 ← card_dot M y w2
  pure fun k => M.mul_rn (![s1, s2, M.add_rn s1 s2] k) (one_plus M (1 / 10 ^ 12))

/-- Lines 729-731 for one piece: `prev` is the entry of `per_list` before, `V` the held sums at the nodes, `T` the
held tail sum, `F` the factor of line 664. -/
noncomputable def enclose_piece (M : ArithModel) {n : ℕ} (prev F T : Float64Val) (V : Fin n → Float64Val) :
    Prog Float64Val := do
  let top ← Assume.torch.max V
  Assume.torch.maximum prev
    (M.mul_rn (M.add_rn (M.mul_rn F (M.add_rn top T)) T) (one_plus M (1 / 10 ^ 12)))

/-! ### The statements of the step -/

/-- Lines 618-619. The held tail is at least `e0 + λ e1` with the exact `λ = 4 + (4/π²) log (n1 + 1)`. That `λ`
bounds the norm of the Chebyshev truncation is step 1 of "Why" and stays outside Lean. -/
def enclose.tail : Prop :=
  ∀ (M : ArithModel) (n1 : ℕ) (e0 e1 : Float64Val), n1 ≤ 48 → NonNegOrInf e0 → NonNegOrInf e1 →
    ∀ out ∈ enclose_tail M n1 e0 e1, NonNegOrInf out ∧ (out.IsFin → e0.IsFin ∧ e1.IsFin ∧
      e0.val + (4 + 4 / Real.pi ^ 2 * Real.log ((n1 : ℝ) + 1)) * e1.val ≤ out.val + 2 ^ (-1000 : ℤ))

/-- Line 664, with the test of line 662 (`m > n`) as the program chooses `m` (`_grid`). -/
def enclose.factor : Prop :=
  ∀ (M : ArithModel) (n1 n2 : ℕ), 2 ≤ n1 → n1 ≤ 48 → 2 ≤ n2 → n2 ≤ 48 →
    ∀ out ∈ enclose_factor M n1 (3 * n1 + 2) n2 (3 * n2 + 3), out.IsFin ∧
      (1 + 99 / 10 ^ 12) / (Real.cos (Real.pi * n1 / (2 * (3 * n1 + 2 : ℕ)))
        * Real.cos (Real.pi * n2 / (2 * (3 * n2 + 3 : ℕ)))) ≤ out.val ∧ out.val ≤ 132 / 100

/-- Lines 695-716, a label that is not kept. `A` is the exact amplitude (its entries of one quantity); what
`amplitudes` and `quantities` conclude is the hypothesis `near`. -/
def enclose.node_drop : Prop :=
  ∀ (M : ArithModel) (n : ℕ) (X : Fin n → ComplexF) (allow : Fin n → Float64Val) (A : Fin n → ℂ),
    n ≤ 9 → (∀ c, NonNegOrInf (allow c)) →
    ((∀ c, (allow c).IsFin) → (∀ c, (X c).IsFin) → l2 (fun c => (X c).val - A c)
      ≤ 2 * Real.sqrt (∑ c, (allow c).val ^ 2) + u * l2 (fun c => (X c).val) + 1 / 10 ^ 320) →
    ∀ out ∈ enclose_node_drop M X allow,
      NonNegOrInf out.upper ∧ out.free = out.upper ∧ (out.upper.IsFin → l2 A ≤ (1 + 10 * u) * out.upper.val)

/-- Lines 695-716, a kept label. `P` is the exact model at the point, `θ = w φ` the exact angle, `m` the reserve of
`_model_rounding` (0 for kinds 0 and 1, `7700 u Σ ω` for kind 2). The hypotheses `near`, `model`, `angle` are the
conclusions of `amplitudes` with `quantities`, of `_model_rounding.contract_sum`, and of `radial_phase`. -/
def enclose.node_kept : Prop :=
  ∀ (M : ArithModel) (n : ℕ) (X V : Fin n → ComplexF) (allow : Fin n → Float64Val) (w phi r : Float64Val)
    (A P : Fin n → ℂ) (φ m : ℝ),
    n ≤ 9 → (∀ c, NonNegOrInf (allow c)) → NonNegOrInf r →
    ((∀ c, (allow c).IsFin) → (∀ c, (X c).IsFin) → l2 (fun c => (X c).val - A c)
      ≤ 2 * Real.sqrt (∑ c, (allow c).val ^ 2) + u * l2 (fun c => (X c).val) + 1 / 10 ^ 320) →
    (r.IsFin → (∀ c, ComplexF.IsFin (V c)) →
      l2 (fun c => (V c).val + P c) ≤ 2 * r.val - m + 1 / 10 ^ 140) →
    0 ≤ m →
    w.IsFin → |w.val| ≤ 200 → phi.IsFin → |phi.val| ≤ 400 → |phi.val - φ| ≤ 4000 * u →
    ∀ out ∈ enclose_node_kept M X V allow w phi r,
      NonNegOrInf out.upper ∧ NonNegOrInf out.free ∧
      (out.upper.IsFin → l2 (fun c => A c * Complex.exp (((w.val * φ : ℝ) : ℂ) * Complex.I) - P c)
        ≤ (1 + 10 * u) * out.upper.val - m) ∧
      (out.free.IsFin → l2 A ≤ (1 + 10 * u) * out.free.val)

/-- Lines 695-716, a kept label that is not stored in the mesh cell (step 9 of "Why": "only the model part
remains"). The amplitude is 0, so only the deviation of the upper bound is claimed. -/
def enclose.node_model : Prop :=
  ∀ (M : ArithModel) (n : ℕ) (V : Fin n → ComplexF) (r : Float64Val) (P : Fin n → ℂ) (m : ℝ),
    n ≤ 9 → NonNegOrInf r →
    (r.IsFin → (∀ c, ComplexF.IsFin (V c)) → l2 (fun c => (V c).val + P c) ≤ 2 * r.val - m + 1 / 10 ^ 140) →
    0 ≤ m →
    ∀ out ∈ enclose_node_model M V r,
      NonNegOrInf out.upper ∧ (out.upper.IsFin → l2 P ≤ (1 + 10 * u) * out.upper.val - m)

/-- Lines 723-725: each of the three sums is at least the exact one, up to `2^-1000` (this also covers very small
products). The weights are 0, 1 or 2. -/
def enclose.sums : Prop :=
  ∀ (M : ArithModel) (H : ℕ) (x y w1 w2 : Fin H → Float64Val), H ≤ 4000 →
    (∀ h, NonNegOrInf (x h)) → (∀ h, NonNegOrInf (y h)) →
    (∀ h, (w1 h).IsFin ∧ ((w1 h).val = 0 ∨ (w1 h).val = 1 ∨ (w1 h).val = 2)) →
    (∀ h, (w2 h).IsFin ∧ ((w2 h).val = 0 ∨ (w2 h).val = 1 ∨ (w2 h).val = 2)) →
    ∀ out ∈ enclose_sums M x y w1 w2, (∀ k, NonNegOrInf (out k)) ∧
      ((out 0).IsFin → ∑ h, (w1 h).val * (x h).val ≤ (out 0).val + 2 ^ (-1000 : ℤ)) ∧
      ((out 1).IsFin → ∑ h, (w2 h).val * (y h).val ≤ (out 1).val + 2 ^ (-1000 : ℤ)) ∧
      ((out 2).IsFin → ∑ h, (w1 h).val * (x h).val + ∑ h, (w2 h).val * (y h).val ≤ (out 2).val + 2 ^ (-1000 : ℤ))

/-- Lines 729-731: the new entry is not below the old one, and not below `F (V + T) + T` for the sum `V` at any
node, up to `2^-1000`: for very small numbers a product can round down (`V` the smallest double, `F = 1.3`,
`T = 0` gives the smallest double). So `tot` is the bound of step 7 of "Computes". -/
def enclose.piece : Prop :=
  ∀ (M : ArithModel) (n : ℕ) (prev F T : Float64Val) (V : Fin n → Float64Val), NonNegOrInf prev →
    NonNegOrInf F → (F.IsFin → 1 ≤ F.val) → NonNegOrInf T → (∀ k, NonNegOrInf (V k)) →
    ∀ out ∈ enclose_piece M prev F T V, (out = .nan ∨ NonNegOrInf out) ∧
      (out.IsFin → prev.IsFin ∧ prev.val ≤ out.val ∧ F.IsFin ∧ T.IsFin ∧
        ∀ k, (V k).IsFin ∧ F.val * ((V k).val + T.val) + T.val ≤ out.val + 2 ^ (-1000 : ℤ))

/-- **Statement for the one step of `enclose`.** -/
def enclose.Contract : Prop :=
  enclose.tail ∧ enclose.factor ∧ enclose.node_drop ∧ enclose.node_kept ∧ enclose.node_model ∧ enclose.sums ∧
    enclose.piece

end models.cell_models
