import Audit.adjoint.NormsCellBound

/-!
# `adjoint/norms.py`, `cell_norms` (lines 194-257), real run

Page: `norms.md`, `cell_norms`. The dry run only notes which tables are needed and is not here.

**The definition** is in three parts, as the program: `cell_tests` (lines 219-235), `cell_tangents` (237-249),
`cell_centre` (251-255); `weight`, `cw3`, `cw9` are lines 204-211. `cell_norms` runs the three.

Outside Lean: the plan, the blocks of fields (`memory`), the arrays `S` as objects. Every entry of `S` gets at most one
addition to the 0 of the caller (`with_memory_retry`), which is exact; the model returns what is added. `x**2`, `x**3`
are products (the way PyTorch computes these powers on the card). The product `torch.sqrt(sq) @ to_group` is a matrix
product of two float64 arrays on the card, so it goes to `product` of `arith/fma_products.py` (the stage installs it,
`driver/stages.py:75`), as the two products of `l3_bound`. The table of roots `tw N` of `twiddle(N, ...)` depends on the
number of samples `N`, which the test keys and the tangent keys give separately.

**Calls.** `amplitudes`, `centre_amplitudes`: their results are inputs (`mid`, `rad`). `gradient_frame`: the argument
`gf`; what is used of it is `FrameContract`, which is the statement of `gradient_frame.contract` of `norms.lean`
(proved for it in `NormsCellFrame.lean`). `l3_bound`: `NormsCell.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root rv cv)
open adjoint.norms_stage (UP)
open arith.fma_products
open adjoint.norms.NC

namespace adjoint.norms

/-! ## Weights and factors, lines 204-211 -/

/-- The modulus of a float: only the sign changes. -/
noncomputable def fabs (a : Float64Val) : Float64Val :=
  open Classical in
  match a with
  | .negInf => .posInf
  | _ => if a.val < 0 then a.neg else a

/-- The ball of a weight at the nodes: `w.args`. -/
structure Ball (n : ℕ) where
  hi : Fin n → Float64Val
  lo : Fin n → Float64Val
  rad : Fin n → Float64Val

/-- Line 205. -/
noncomputable def weight (M : ArithModel) {n : ℕ} (b : Ball n) (nd : Fin n) : Float64Val :=
  M.mul_rn (M.add_rn (M.add_rn (b.hi nd) (fabs (b.lo nd))) (b.rad nd)) (UP M)

/-- What the data check on the factor balls (`defect/ranges.py:230-244`, sizes (Z)) gives for the product ball: page
`defect/ranges.md`, `check_factor_sizes`, conclusions 4 and 5. `floor` speaks of the number that line 205 holds, not of
the ball: the exact lower end `h - |l| - r` of the product ball is not tested by any line. -/
structure Ball.Data (M : ArithModel) {n : ℕ} (b : Ball n) : Prop where
  fin : ∀ nd, (b.hi nd).IsFin ∧ (b.lo nd).IsFin ∧ (b.rad nd).IsFin
  hi0 : ∀ nd, 0 ≤ (b.hi nd).val
  rad0 : ∀ nd, 0 ≤ (b.rad nd).val
  floor : ∀ nd, 1 / 10 ^ 30 ≤ (weight M b nd).val
  up : ∀ nd, (b.hi nd).val + |(b.lo nd).val| + (b.rad nd).val ≤ 10 ^ 60

/-- Exact weights that the balls enclose, and their floor: an exact weight is the product of a radial and an angular
weight, and `weight_floor` (`NormsCellWeights.lean`) gets `10⁻³²` from the data check on the two factor balls. -/
def Ball.Encl {n : ℕ} (b : Ball n) (W : Fin n → ℝ) : Prop :=
  ∀ nd, (b.hi nd).val + (b.lo nd).val - (b.rad nd).val ≤ W nd ∧
    W nd ≤ (b.hi nd).val + (b.lo nd).val + (b.rad nd).val ∧ 1 / 10 ^ 32 ≤ W nd

/-- Line 210. -/
noncomputable def cw3 (M : ArithModel) {n : ℕ} (q : Fin n → Float64Val) (c : Fin 3) (nd : Fin n) : Float64Val :=
  M.mul_rn (if c = 0 then lit M (1 : ℕ) else q nd) (UP M)

/-- Line 211. -/
noncomputable def cw9 (M : ArithModel) {n : ℕ} (q r : Fin n → Float64Val) (c : Fin 9) (nd : Fin n) : Float64Val :=
  M.mul_rn (M.div_rn (if c.val = 0 ∨ 5 ≤ c.val then lit M (1 : ℕ) else q nd) (M.mul_rn (r nd) (r nd))) (UP M)

/-- The exact factors. -/
def c3 {n : ℕ} (q : Fin n → ℝ) (c : Fin 3) (nd : Fin n) : ℝ := if c = 0 then 1 else q nd

noncomputable def c9 {n : ℕ} (q R : Fin n → ℝ) (c : Fin 9) (nd : Fin n) : ℝ :=
  (if c.val = 0 ∨ 5 ≤ c.val then 1 else q nd) / R nd ^ 2

/-! ## `A = |m| * UP + rad` and its square times a factor (lines 224, 254) -/

noncomputable def amp (M : ArithModel) (μ rad : Float64Val) : Float64Val := M.add_rn (M.mul_rn μ (UP M)) rad

noncomputable def sqterm (M : ArithModel) (A cw : Float64Val) : Float64Val := M.mul_rn (M.mul_rn A A) cw

/-! ## Test fields, lines 219-235 -/

section Tests

variable {K : ℕ} (keys : Fin K → ℤ × ℤ)

/-- `k₁ + k₂`. -/
def wave (k : Fin K) : ℤ := (keys k).1 + (keys k).2

/-- Line 220: `kinds`. -/
def kinds : Finset ℤ := Finset.univ.image (wave keys)

/-- Line 222: the multiplicity of a key. -/
def pairOf (k : Fin K) : ℕ := if keys k = 0 then 1 else 2

/-- Line 221: the entry of `to_group`. -/
def toGroup (k : Fin K) (m : ℤ) : ℕ := if wave keys k = m then (if wave keys k = 0 ∧ keys k ≠ 0 then 2 else 1) else 0

/-- `group_mult`. -/
def groupMult (m : ℤ) : ℕ := if 0 < m then 2 else 1

/-- `to_group` as an array of floats, one column for each kind. -/
noncomputable def toGroupOf (M : ArithModel) : Arr .real K (kinds keys).card := fun k g =>
  lit M (toGroup keys k ((kinds keys).orderEmbOfFin rfl g) : ℝ)

structure TestsOut (J na : ℕ) where
  zeta_sq : Fin J → Float64Val
  zeta_sup_sq : Fin J → Float64Val
  zeta_cube : Fin na → Float64Val

/-- Lines 219-235. `J` test fields, the first `na` of them are adjoints (`D['n_adjoints']`). -/
noncomputable def cell_tests (M : ArithModel) (lastError : List Bool → Prog ℤ) (tw : ℤ → ℤ → ComplexF)
    {n J na : ℕ} (le : na ≤ J) (q : Fin n → Float64Val) (w_sq w_fourth : Ball n)
    (mid : Fin J → Fin 3 → Fin n → Fin K → ComplexF) (rad : Fin J → Fin 3 → Fin n → Fin K → Float64Val) :
    Prog (TestsOut J na) := do
  -- line 224
  let μ ← Prog.each fun r : Fin J × Fin 3 × Fin n × Fin K => torch_modulus (mid r.1 r.2.1 r.2.2.1 r.2.2.2)
  let t ← Prog.each fun r : Fin J × Fin n × Fin K =>
    Assume.torch.sum M fun c : Fin 3 =>
      sqterm M (amp M (μ (r.1, c, r.2.1, r.2.2)) (rad r.1 c r.2.1 r.2.2)) (cw3 M q c r.2.1)
  let sq ← Prog.each fun r : Fin J × Fin K =>
    Assume.torch.sum M fun nd : Fin n => M.mul_rn (t (r.1, nd, r.2)) (weight M w_sq nd)
  -- line 226
  let zs ← Prog.each fun j : Fin J =>
    Assume.torch.sum M fun k : Fin K => M.mul_rn (sq (j, k)) (lit M (pairOf keys k))
  -- line 227
  let rg ← product M lastError (k := .real)
    (fun j k => M.sqrt_rn (sq (j, k)) : Arr .real J K) (toGroupOf keys M)
  let zp ← Prog.each fun j : Fin J =>
    Assume.torch.sum M fun g : Fin (kinds keys).card =>
      M.mul_rn (M.mul_rn (rg j g) (rg j g)) (lit M (groupMult ((kinds keys).orderEmbOfFin rfl g)))
  -- lines 229-235
  let zc ← Prog.each fun j : Fin na =>
    Prog.any fun z =>
      ((∃ k, ¬ ((sq (Fin.castLE le j, k)).IsFin ∧ (sq (Fin.castLE le j, k)).val = 0)) →
        ∃ v ∈ l3_bound keys M lastError tw (mid (Fin.castLE le j)) (rad (Fin.castLE le j)) (cw3 M q)
          (weight M w_sq) (weight M w_fourth), z = M.mul_rn (M.mul_rn v v) v) ∧
      ((¬ ∃ k, ¬ ((sq (Fin.castLE le j, k)).IsFin ∧ (sq (Fin.castLE le j, k)).val = 0)) → z = float64Zero)
  pure ⟨zs, zp, zc⟩

end Tests

/-! ## Tangents and centre, lines 237-255 -/

/-- What `gradient_frame` is. -/
abbrev Frame := (Fin 16 → ComplexF) → (Fin 16 → Float64Val) → Float64Val → Float64Val →
  Prog ((Fin 9 → ComplexF) × (Fin 9 → Float64Val))

/-- The contract of `gradient_frame` (`norms.lean`), with the exact nine sums `fx` and the entering slots `ent`. -/
def FrameContract (M : ArithModel) (gf : Frame) (fx : (Fin 16 → ℂ) → ℝ → ℝ → Fin 9 → ℂ)
    (ent : Fin 9 → List (Fin 16)) : Prop :=
  ∀ {mid : Fin 16 → ComplexF} {rad : Fin 16 → Float64Val} {xh qh : Float64Val} {z : Fin 16 → ℂ} {x q : ℝ},
    0 ≤ x → x ≤ 1 → q = 1 - x ^ 2 → |xh.val - x| ≤ 101 / 100 * u * x → |qh.val - q| ≤ 101 / 100 * u * q →
    (∀ s, NonNegOrInf (rad s)) →
    (∀ s, (mid s).IsFin → (rad s).IsFin → ‖z s - (mid s).val‖ ≤ (rad s).val + 2 ^ (-1072 : ℤ)) →
    ∀ {frame : Fin 9 → ComplexF} {radii : Fin 9 → Float64Val}, (frame, radii) ∈ gf mid rad xh qh →
    (∀ c, NonNegOrInf (radii c)) ∧
    (∀ c, (frame c).IsFin → (radii c).IsFin →
      (∀ s ∈ ent c, (mid s).IsFin ∧ (rad s).IsFin) ∧ ‖fx z x q c - (frame c).val‖ ≤ (radii c).val + 2 ^ (-1070 : ℤ))

structure TangentsOut (I : ℕ) where
  row : Fin I → Float64Val
  grad_cube : Fin I → Float64Val
  box_cube : Float64Val

/-- Lines 247 and 249: `total`. -/
noncomputable def box_total (M : ArithModel) {I : ℕ} (r : Fin I → ℚ) (v : Fin I → Float64Val) : Float64Val :=
  (List.finRange I).foldl (fun t i => M.add_rn t (M.mul_rn (M.mul_rn (lit M (r i : ℝ)) (UP M)) (v i))) float64Zero

noncomputable def cube (M : ArithModel) (v : Float64Val) : Float64Val := M.mul_rn (M.mul_rn v v) v

/-- Lines 237-249. `I` directions with radii `r i`. -/
noncomputable def cell_tangents (M : ArithModel) (lastError : List Bool → Prog ℤ) (tw : ℤ → ℤ → ComplexF) (gf : Frame)
    {n I K : ℕ} (keys : Fin K → ℤ × ℤ) (x q R : Fin n → Float64Val) (w_sq w_fourth : Ball n) (r : Fin I → ℚ)
    (mid : Fin I → Fin 16 → Fin n → Fin K → ComplexF) (rad : Fin I → Fin 16 → Fin n → Fin K → Float64Val) :
    Prog (TangentsOut I) := do
  let v ← Prog.each fun i : Fin I => do
    -- line 242
    let fr ← Prog.each fun p : Fin n × Fin K =>
      gf (fun s => mid i s p.1 p.2) (fun s => rad i s p.1 p.2) (x p.1) (q p.1)
    -- line 243
    l3_bound keys M lastError tw (fun c nd k => (fr (nd, k)).1 c) (fun c nd k => (fr (nd, k)).2 c) (cw9 M q R)
      (weight M w_sq) (weight M w_fourth)
  pure ⟨v, fun i => cube M (v i), cube M (box_total M r v)⟩

/-- Lines 251-255: `centre_fourth`, for the keys of the base state. -/
noncomputable def cell_centre (M : ArithModel) (gf : Frame) {n K : ℕ} (x q R : Fin n → Float64Val) (w : Ball n)
    (mid : Fin 16 → Fin n → Fin K → ComplexF) (rad : Fin 16 → Fin n → Fin K → Float64Val) :
    Prog (Fin K → Float64Val) := do
  let fr ← Prog.each fun p : Fin n × Fin K => gf (fun s => mid s p.1 p.2) (fun s => rad s p.1 p.2) (x p.1) (q p.1)
  -- line 254
  let μ ← Prog.each fun p : Fin 9 × Fin n × Fin K => torch_modulus ((fr (p.2.1, p.2.2)).1 p.1)
  let f ← Prog.each fun p : Fin n × Fin K =>
    Assume.torch.sum M fun c : Fin 9 => sqterm M (amp M (μ (c, p.1, p.2)) ((fr (p.1, p.2)).2 c)) (cw9 M q R c p.1)
  -- line 255
  Prog.each fun k : Fin K => Assume.torch.sum M fun nd : Fin n =>
    M.mul_rn (M.mul_rn (f (nd, k)) (f (nd, k))) (M.mul_rn (M.mul_rn (R nd) (R nd)) (weight M w nd))

/-- `cell_norms`, the real run: the three parts. A part that is not planned has no fields. -/
noncomputable def cell_norms (M : ArithModel) (lastError : List Bool → Prog ℤ) (tw : ℕ → ℤ → ℤ → ComplexF) (gf : Frame)
    {n J na I K Kt K0 : ℕ} (le : na ≤ J) (keys : Fin K → ℤ × ℤ) (tkeys : Fin Kt → ℤ × ℤ) (x q R : Fin n → Float64Val)
    (w_val w_val4 w_grad w_grad4 w_centre : Ball n) (r : Fin I → ℚ)
    (mid : Fin J → Fin 3 → Fin n → Fin K → ComplexF) (rad : Fin J → Fin 3 → Fin n → Fin K → Float64Val)
    (tmid : Fin I → Fin 16 → Fin n → Fin Kt → ComplexF) (trad : Fin I → Fin 16 → Fin n → Fin Kt → Float64Val)
    (cmid : Fin 16 → Fin n → Fin K0 → ComplexF) (crad : Fin 16 → Fin n → Fin K0 → Float64Val) :
    Prog (TestsOut J na × TangentsOut I × (Fin K0 → Float64Val)) := do
  let a ← cell_tests keys M lastError (tw (2 * gwidth keys - 1)) le q w_val w_val4 mid rad
  let b ← cell_tangents M lastError (tw (2 * gwidth tkeys - 1)) gf tkeys x q R w_grad w_grad4 r tmid trad
  let c ← cell_centre M gf x q R w_centre cmid crad
  pure (a, b, c)

end adjoint.norms
