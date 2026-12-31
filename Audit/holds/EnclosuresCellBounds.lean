import Audit.holds.EnclosuresCell
import Audit.holds.covers

/-!
# `holds/enclosures.py`: `HoldErrors._bounds` (definitions and statement) and the parts of `_majorants`

Page: `enclosures.md`. Helper file of `enclosures.lean`. `HoldErrors._bounds.Contract` is proved in
`EnclosuresCellBoundsProof.lean`. `_majorants` is stated and proved in `EnclosuresCellMaj.lean` and `EnclosuresCellMajProof.lean`.

The discs, `param_map` and the grids are those of `covers.lean`. Both functions work entry by entry; the definitions
here are for one piece.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
-- Discs are `MidRad .complex` of `Audit/Common/Fields.lean`; their operations are those of `covers.lean`.

namespace holds.enclosures

/-! ## `_bounds`: one pair of discs, lines 462-478 -/

/-- PyTorch's arc sine of a real number (N11: `5.1 u`). -/
def torch_asin (x : Float64Val) : Prog Float64Val :=
  Lib.approx (x.IsFin ∧ -1 ≤ x.val ∧ x.val ≤ 1) (51 / 10 * u) ((2 : ℝ) ^ (-1000 : ℤ)) (Real.arcsin x.val)

/-- PyTorch's angle of a complex double (L1: `5.1 u`). -/
def torch_angle (z : ComplexF) : Prog Float64Val :=
  Lib.approx (ComplexF.IsFin z) (51 / 10 * u) ((2 : ℝ) ^ (-1000 : ℤ)) (ComplexF.val z).arg

open Classical in
/-- `clamp(max=1)`. -/
noncomputable def clamp_max_one (x : Float64Val) : Float64Val :=
  if Float64Val.lt float64One x then float64One else x

/-- The arguments of `_bounds` for one piece: the row of `P` (with its mesh cell) and the box. `u0`, `u1` are the
columns 9 and 10. -/
structure BoundsArgs where
  G : Mesh
  i : Fin G.nt
  j : Fin G.nx
  row : holds.covers.pieces.Row
  u0 : Float64Val
  u1 : Float64Val
  box : Fin 4 → Float64Val

open Classical in
/-- Lines 462-478 for one pair of discs: the twelve numbers, and whether the monitor counted an event. `1 / r_c ** 2`
is a power of Python (C library) and one quotient. -/
noncomputable def disc_values (M : ArithModel) (A : BoundsArgs) (s1 s2 : Disc) :
    Prog ((Fin 12 → Float64Val) × Bool) := do
  let pm ← holds.covers.param_map M A.row A.u0 A.u1 s1 s2
  let r := pm.1.r
  let a ← holds.covers.Disc.__add__.number M r A.G.L0
  let inv ← holds.covers.Disc.inv M a.1
  let s ← holds.covers.Disc.__mul__.number M inv.1 A.G.L0
  let t ← holds.covers.Disc.__mul__ M r inv.1
  let ri ← holds.covers.Disc.inv M r
  let x ← holds.covers.Disc.__mul__ M pm.1.z ri.1
  let Q ← holds.covers.Disc.__mul__ M pm.1.rho ri.1
  let rr ← holds.covers.Disc.__mul__ M r r
  let rc2 ← Lib.rel A.G.r_c.IsFin (8 * u) (A.G.r_c.val ^ 2)
  let w0 ← holds.covers.Disc.__mul__.number M rr.1 (M.div_rn float64One rc2)
  let w ← holds.covers.Disc.__add__.number M w0.1 float64One
  let wi ← holds.covers.Disc.inv M w.1
  let qt ← holds.fields.torch_quotient M float64One (A.G.half_t A.i)
  let a1 ← holds.covers.Disc.__sub__.number M t.1 (A.G.t_knots A.i.castSucc)
  let a2 ← holds.covers.Disc.__mul__.number M a1.1 qt
  let xiA ← holds.covers.Disc.__sub__.number M a2.1 float64One
  let qs ← holds.fields.torch_quotient M float64One.neg (A.G.half_t A.i)
  let b1 ← holds.covers.Disc.__sub__.number M s.1 (A.G.s_knots A.i.succ)
  let b2 ← holds.covers.Disc.__mul__.number M b1.1 qs
  let xiB ← holds.covers.Disc.__add__.number M b2.1 float64One
  let xi : Disc := if Float64Val.le (A.G.t_knots A.i.succ) (lit M (1 / 2)) then xiA.1 else xiB.1
  let qx ← holds.fields.torch_quotient M float64One (A.G.half_x A.j)
  let e1 ← holds.covers.Disc.__sub__.number M x.1 (A.G.x_knots A.j.castSucc)
  let e2 ← holds.covers.Disc.__mul__.number M e1.1 qx
  let eta ← holds.covers.Disc.__sub__.number M e2.1 float64One
  let size ← holds.covers.torch.cabs w.1.1
  let asn ← torch_asin (clamp_max_one (M.mul_rn (M.div_rn w.1.2 size)
    (M.add_rn float64One (lit M (1 / 10 ^ 14)))))
  let ang ← torch_angle w.1.1
  let argw := M.mul_rn (M.mul_rn (lit M (1 / 2)) (M.add_rn ang.abs asn))
    (M.add_rn float64One (lit M (1 / 10 ^ 12)))
  let arg_bound := if Float64Val.lt w.1.2 w.1.1.1 then argw else .posInf
  let kr := M.div_rn float64Two (M.sub_rn (A.box 1) (A.box 0))
  let c1 ← holds.covers.Disc.__sub__.number M pm.1.rho (A.box 0)
  let c2 ← holds.covers.Disc.__mul__.number M c1.1 kr
  let c3 ← holds.covers.Disc.__sub__.number M c2.1 float64One
  let kz := M.div_rn float64Two (M.sub_rn (A.box 3) (A.box 2))
  let d1 ← holds.covers.Disc.__sub__.number M pm.1.z (A.box 2)
  let d2 ← holds.covers.Disc.__mul__.number M d1.1 kz
  let d3 ← holds.covers.Disc.__sub__.number M d2.1 float64One
  let m1 ← holds.covers.Disc.__mul__.number M wi.1 float64One.neg
  let m2 ← holds.covers.Disc.__add__.number M m1.1 float64One
  let n0 ← holds.covers.Disc.ellipse M xi
  let n1 ← holds.covers.Disc.ellipse M eta.1
  let n2 ← holds.covers.Disc.ellipse M c3.1
  let n3 ← holds.covers.Disc.ellipse M d3.1
  let n4 ← holds.covers.Disc.upper M t.1
  let n5 ← holds.covers.Disc.upper M s.1
  let n6 ← holds.covers.Disc.upper M x.1
  let n7 ← holds.covers.Disc.upper M Q.1
  let n8 ← holds.covers.Disc.upper M ri.1
  let n9 ← holds.covers.Disc.upper M m2.1
  let n10 ← holds.covers.Disc.upper M wi.1
  pure (![n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, arg_bound],
    pm.2 || a.2 || inv.2 || s.2 || t.2 || ri.2 || x.2 || Q.2 || rr.2 || w0.2 || w.2 || wi.2 || a1.2 || a2.2 ||
      xiA.2 || b1.2 || b2.2 || xiB.2 || e1.2 || e2.2 || eta.2 || holds.covers.disc_event_div size || c1.2 || c2.2 ||
      c3.2 || d1.2 || d2.2 || d3.2 || m1.2 || m2.2)

open Classical in
/-- `_bounds`, lines 449-483, for one piece, one axis and one `rho`: `grids` (two passes of `covers.py`, `CHECK_FILL`
= (10, 5) with 4 segments, then 28 boundary discs with 8 segments), the two calls of `Disc` of line 453 on the table
discs (they enlarge the radii and are watched), then the maxima and the two lines that put `+infinity`. -/
noncomputable def HoldErrors._bounds (M : ArithModel) (A : BoundsArgs) (axis : Fin 2) (rho : ℝ) :
    Prog ((Fin 12 → Float64Val) × Bool) := do
  let fill ← holds.covers.ellipse_fill M (lit M rho) 10 5
  let arc ← holds.covers.ellipse_boundary M (lit M rho) 28
  let pair : Disc → Disc → Prog ((Fin 12 → Float64Val) × Bool) := fun e s => do
    let e' ← holds.covers.Disc.__init__ M e.1 e.2
    let s' ← holds.covers.Disc.__init__ M s.1 s.2
    let v ← if axis = 0 then disc_values M A e'.1 s'.1 else disc_values M A s'.1 e'.1
    pure (v.1, e'.2 || s'.2 || v.2)
  let probe ← Prog.each fun p : Fin fill.length × Fin 4 => pair (fill.get p.1) (holds.covers.segment M 4 p.2)
  let bound ← Prog.each fun p : Fin 28 × Fin 8 => pair (arc p.1) (holds.covers.segment M 8 p.2)
  let top ← Prog.each fun q : Fin 12 =>
    torch.max fun k : Fin (28 * 8) => (bound (finProdFinEquiv.symm k)).1 q
  pure (if (∀ p q, ((probe p).1 q).IsFin) ∧ (∀ q, (top q).IsFin) then top else fun _ => .posInf,
    decide ((∃ p, (probe p).2 = true) ∨ ∃ p, (bound p).2 = true))

/-! ## The statement of `_bounds` -/

/-- The closed ellipse with foci `-1`, `1` and sum of half axes `rho`, filled. -/
def ellipseSet (rho : ℝ) : Set ℂ := {z | ‖z - 1‖ + ‖z + 1‖ ≤ rho + 1 / rho}

/-- "The sum of half axes of the ellipse with foci `-1`, `1` through `z` is at most `b`." -/
def EllipseAtMost (z : ℂ) (b : ℝ) : Prop := 1 ≤ b ∧ ‖z - 1‖ + ‖z + 1‖ ≤ b + 1 / b

open holds.covers.param_map in
/-- What holds at the point `(x, y)` of the parameters if `b` are the twelve numbers: the map is analytic there, and
`b` bounds the twelve exact quantities. `h`, `hx` are the exact half widths. -/
def BoundsAt (A : BoundsArgs) (b : Fin 12 → ℝ) (x y : ℂ) : Prop :=
  let G := A.G
  let R := RC A.row A.u0 A.u1 x y
  let p := rhoC A.row A.u0 A.u1 x y
  let z := zC A.row A.u0 A.u1 x y
  let L := (G.L0.val : ℂ)
  let w := 1 + R ^ 2 / (G.r_c.val : ℂ) ^ 2
  let ti := (G.t_knots A.i.castSucc).val
  let h := ((G.t_knots A.i.succ).val - ti) / 2
  let xj := (G.x_knots A.j.castSucc).val
  let hx := ((G.x_knots A.j.succ).val - xj) / 2
  Analytic A.row.lo.1 A.row.lo.2.val (vC A.row x) ∧ Analytic A.row.hi.1 A.row.hi.2.val (vC A.row x) ∧
  0 < (p ^ 2 + z ^ 2).re ∧ R ≠ 0 ∧ R + L ≠ 0 ∧ 0 < w.re ∧
  EllipseAtMost ((R / (R + L) - ti) / h - 1) (b 0) ∧
  EllipseAtMost ((z / R - xj) / hx - 1) (b 1) ∧
  EllipseAtMost ((p - (A.box 0).val) * (2 / ((A.box 1).val - (A.box 0).val)) - 1) (b 2) ∧
  EllipseAtMost ((z - (A.box 2).val) * (2 / ((A.box 3).val - (A.box 2).val)) - 1) (b 3) ∧
  ‖R / (R + L)‖ ≤ b 4 ∧ ‖L / (R + L)‖ ≤ b 5 ∧ ‖z / R‖ ≤ b 6 ∧ ‖p / R‖ ≤ b 7 ∧ ‖1 / R‖ ≤ b 8 ∧
  ‖1 - 1 / w‖ ≤ b 9 ∧ ‖1 / w‖ ≤ b 10 ∧ |w.arg| / 2 ≤ b 11

/-- The assumptions of `_bounds` for one piece. The ranges of `L0`, `r_c`, the box and the lower limits of the half
widths are NOT on the page (it asks only that they are positive); they keep the unwatched numbers away from
underflow and overflow. -/
structure BoundsFacts (A : BoundsArgs) : Prop where
  sizes : holds.covers.param_map.Sizes A.row A.u0 A.u1
  no_polar : A.row.kind ≠ 2
  L0 : A.G.L0.IsFin ∧ (2 : ℝ) ^ (-100 : ℤ) ≤ A.G.L0.val ∧ A.G.L0.val ≤ 10 ^ 8
  r_c : A.G.r_c.IsFin ∧ (2 : ℝ) ^ (-100 : ℤ) ≤ A.G.r_c.val ∧ A.G.r_c.val ≤ 2 ^ (100 : ℤ)
  box : (∀ k, (A.box k).IsFin ∧ |(A.box k).val| ≤ 10 ^ 8) ∧
    (2 : ℝ) ^ (-100 : ℤ) ≤ (A.box 1).val - (A.box 0).val ∧ (2 : ℝ) ^ (-100 : ℤ) ≤ (A.box 3).val - (A.box 2).val
  wide : (2 : ℝ) ^ (-100 : ℤ) ≤ (A.G.t_knots A.i.succ).val - (A.G.t_knots A.i.castSucc).val ∧
    (2 : ℝ) ^ (-100 : ℤ) ≤ (A.G.x_knots A.j.succ).val - (A.G.x_knots A.j.castSucc).val
  t : (A.G.t_knots A.i.castSucc).IsFin ∧ (A.G.t_knots A.i.succ).IsFin ∧ 0 ≤ (A.G.t_knots A.i.castSucc).val ∧
    (A.G.t_knots A.i.castSucc).val < (A.G.t_knots A.i.succ).val ∧ (A.G.t_knots A.i.succ).val ≤ 1
  s : 1 / 2 < (A.G.t_knots A.i.succ).val →
    (A.G.s_knots A.i.succ).IsFin ∧ (A.G.s_knots A.i.succ).val = 1 - (A.G.t_knots A.i.succ).val
  half_t : (A.G.half_t A.i).IsFin ∧
    |(A.G.half_t A.i).val - ((A.G.t_knots A.i.succ).val - (A.G.t_knots A.i.castSucc).val) / 2|
      ≤ u * (((A.G.t_knots A.i.succ).val - (A.G.t_knots A.i.castSucc).val) / 2)
  x : (A.G.x_knots A.j.castSucc).IsFin ∧ (A.G.x_knots A.j.succ).IsFin ∧ 0 ≤ (A.G.x_knots A.j.castSucc).val ∧
    (A.G.x_knots A.j.castSucc).val < (A.G.x_knots A.j.succ).val ∧ (A.G.x_knots A.j.succ).val ≤ 1
  half_x : (A.G.half_x A.j).IsFin ∧
    |(A.G.half_x A.j).val - ((A.G.x_knots A.j.succ).val - (A.G.x_knots A.j.castSucc).val) / 2|
      ≤ u * (((A.G.x_knots A.j.succ).val - (A.G.x_knots A.j.castSucc).val) / 2)

/-- **`HoldErrors._bounds`**, the conclusions of the page for one piece, one axis, one `rho`. No number is below 0
(what `_majorants` takes; also in a row of `+infinity`). If one of the twelve
numbers is finite, all are; and then on an open set around the filled ellipse of the variable of the axis (the other
variable real in `[-1, 1]`) the map is analytic (so holomorphic: roots of numbers with positive real part, divisors
not 0, `Re w > 0`), and on the filled ellipse the twelve numbers are upper bounds. -/
def HoldErrors._bounds.Contract : Prop :=
  ∀ (M : ArithModel) (A : BoundsArgs), BoundsFacts A → ∀ (axis : Fin 2), ∀ rho ∈ [(16 : ℝ) / 10, 22 / 10,
    32 / 10, 5, 8, 14], ∀ (b : Fin 12 → Float64Val), (b, false) ∈ HoldErrors._bounds M A axis rho →
    (∀ q, NonNegOrInf (b q)) ∧
    ((∃ q, (b q).IsFin) → (∀ q, (b q).IsFin) ∧
      ∀ other : ℝ, -1 ≤ other → other ≤ 1 →
        ∃ U : Set ℂ, IsOpen U ∧ ellipseSet rho ⊆ U ∧
          (∀ v ∈ U, ∃ b' : Fin 12 → ℝ, if axis = 0 then BoundsAt A b' v other else BoundsAt A b' other v) ∧
          ∀ v ∈ ellipseSet rho,
            if axis = 0 then BoundsAt A (fun q => (b q).val) v other
            else BoundsAt A (fun q => (b q).val) other v)

/-! ## `_majorants`, one piece, ellipse, mode -/

/-- A power of a real array with a whole exponent (L5: at most `5.1 u`). The relative bound is asked for bases `>= 1`
only, as the page wants: a power of a smaller base can be stored as a subnormal number or as 0. -/
def torch_pow (x : Float64Val) (e : ℕ) : Prog Float64Val := Prog.any fun f =>
  NonNegOrInf x → NonNegOrInf f ∧ (f.IsFin → (e ≠ 0 → x.IsFin) ∧
    (1 ≤ x.val → |f.val - x.val ^ e| ≤ 51 / 10 * u * x.val ^ e))

/-- `exp` of a real array (N11: `3.1 u`). -/
def torch_exp (x : Float64Val) : Prog Float64Val := Prog.any fun f =>
  NonNegOrInf x → NonNegOrInf f ∧ (f.IsFin → x.IsFin ∧ |f.val - Real.exp x.val| ≤ 31 / 10 * u * Real.exp x.val)

/-- The last argument of `majorantExact` (it says at which arguments its two functions are read). -/
structure FormArgs (J : ℕ) where
  jet : Fin J → Fin 2 → Float64Val
  point : Fin 7 → Float64Val
  k_theta : Float64Val
  w_phase : Float64Val
  mean : Bool

/-- The arguments of `_majorants` for one piece, ellipse and mode. `B` is the row of `bounds`; `Sa c` the column of the
kind `c` (0 the vector, 1 the gradient), indexed by the two degrees up to `d`; `A` the bounds of `cell` for this mode;
`true_field` is false for a ring `i >= last` or a mode that is not active. -/
structure MajorantArgs (d p J : ℕ) where
  B : Fin 12 → Float64Val
  Sa : Fin 2 → Fin ((d + 1) * (d + 1)) → Float64Val
  A : Fin J → Fin 2 → Fin ((p + 2) * (p + 2)) → Float64Val
  true_field : Bool
  mean : Bool
  k_theta : Float64Val
  w_phase : Float64Val
  beta : Float64Val

/-- The column (the degree) and the row of an index of a flattened square. -/
def flat_left {n : ℕ} (k : Fin (n * n)) : ℕ := (finProdFinEquiv.symm k).1.val
def flat_right {n : ℕ} (k : Fin (n * n)) : ℕ := (finProdFinEquiv.symm k).2.val

/-- `sum(a * a for a in U)`: from 0, one rounded addition after the other; then the root. -/
noncomputable def root_of_squares (M : ArithModel) {n : ℕ} (x : Fin n → Float64Val) : Float64Val :=
  M.sqrt_rn (List.foldl (fun s c => M.add_rn s (M.mul_rn (x c) (x c))) float64Zero (List.finRange n))

/-- The entries of one row of `mono` (lines 494, 507): the two powers and their product. -/
noncomputable def monomials (M : ArithModel) (n : ℕ) (a b : Float64Val) : Prog (Fin (n * n) → Float64Val) :=
  Prog.each fun k => do
    let p ← torch_pow a (flat_left k)
    let q ← torch_pow b (flat_right k)
    pure (M.mul_rn p q)

/-! ## The exact numbers of `_majorants`

The function, its statement and its proof: `EnclosuresCellMaj.lean`, `EnclosuresCellMajProof.lean`. -/

/-- The exact jets of the majorant: the bounds of the derivatives of the two scalars on the ellipse. -/
noncomputable def jetsExact {d p J : ℕ} (A : MajorantArgs d p J) (n : Fin J) (f : Fin 2) : ℝ :=
  ∑ k, (A.B 0).val ^ flat_left k * (A.B 1).val ^ flat_right k * (A.A n f k).val

/-- The exact spline part `sum A_r^i A_z^j Sa_ij`. -/
noncomputable def splineExact {d p J : ℕ} (A : MajorantArgs d p J) (c : Fin 2) : ℝ :=
  ∑ k, (A.B 2).val ^ flat_left k * (A.B 3).val ^ flat_right k * (A.Sa c k).val

/-- The exact number `M°` of the page. `G = max(1, |x| + |Q|)` with the degree 1 for the vector and 2 for the
gradient; the phase factor is `exp(|omega| |beta| phase)`. -/
noncomputable def majorantExact {d p J nD : ℕ} (A : MajorantArgs d p J) (FU : FormArgs J → Fin 3 → ℝ)
    (FD : FormArgs J → Fin nD → ℝ) (x : FormArgs J) (c : Fin 2) : ℝ :=
  splineExact A c + if A.true_field then
    (if c = 0 then Real.sqrt (∑ k, FU x k ^ 2) * max 1 ((A.B 6).val + (A.B 7).val)
      else Real.sqrt (∑ k, FD x k ^ 2) * max 1 ((A.B 6).val + (A.B 7).val) ^ 2) *
      Real.exp (|A.w_phase.val| * |A.beta.val| * (A.B 11).val)
  else 0

end holds.enclosures
