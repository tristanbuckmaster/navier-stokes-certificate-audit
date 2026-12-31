import Audit.adjoint.AdjointCellAnalysis
import Audit.adjoint.AdjointCellModes
import Audit.adjoint.AdjointBoundsRounding
import Audit.adjoint.field_algebra

/-!
# `adjoint/adjoint_defect.py`: the columns REMAINDER and ROUNDING of `cell_bounds` (lines 528-547)

Page: `adjoint_defect.md`, section `cell_bounds`, the row REMAINDER and ROUNDING of the table, and Why (f), (i).

`cell_bounds.remainder_rounding.contract`: both columns are `>= 0` or `+inf`. Take the exact modes `gex` of `Rem_j`
(the exact Fourier coefficients of `a_c / R` at the node, `a = advection_pair` of the exact slots of `W_0` and `zeta_j`,
plus the exact parts that `add` puts in) and the exact parts `p` of the potentials, and let `I` be the sum over the nodes
of `W R^2 H(gex, p)`. If both columns are finite there are `E' , E'' >= 0` (the squared lengths of the two vectors of the
page) with `I^(1/2) <= E'^(1/2) + E''^(1/2)`, `E'^(1/2) <= ((1+10^-9) REMAINDER)^(1/2) + 10^-110` and
`E''^(1/2) <= ((1+10^-9) ROUNDING)^(1/2) + 2 10^-110`: each column has the form that `dual_norm_bounds.Contract`
assumes. `cell_bounds.remainder_rounding.total` is the sum of the two, with the loss `3 10^-110`.

This is one run of the loop on all the nodes of a cell. That the sums over the pieces of nodes are such a run is shown
for `hardy` and ROUNDING in `AdjointCellChunks.lean`; `analysis` is applied to the nodes of each piece by itself.

Assumed here, and supplied by other theorems of the page: the balls of the samples (`synthesis.contract`), of the
amplitudes and potentials that are added (`amplitudes.contract`), the node coordinates. The tables are those of
`AdjointCellTables.lean`, the ball of the pin term is that of `AdjointCellPins.lean`.
NOT proved anywhere in Lean, and assumed here:
* that the held number `g`, which is the held `g_A + 40 u` (a host expression with the powers `N ** 0.5`), is not below
  the exact `g_A`. (This is not said of the held `g_A` itself, and would be false for it.)
* that the Fourier coefficients of the exact samples of `a_c / R` are the modes of the product (Why (a)), and that the
  weighted sum over the nodes is the integral (upper weights, Why (b)).
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra

/-- Lines 539-541 at one row: the mode `m` with radius `rr` is added; `8 u |m|` goes to the radius. A row that gets
nothing keeps its two numbers. -/
noncomputable def cell_bounds.add (M : ArithModel) (s : ComplexF × Float64Val) :
    Option (ComplexF × Float64Val) → Prog (ComplexF × Float64Val)
  | none => pure s
  | some (m, rr) => do
    let mm ← torch_modulus m
    pure (cell_bounds.cadd M s.1 m, M.add_rn s.2 (M.add_rn rr (M.mul_rn (lit M (8 * u)) mm)))

/-- Line 528: the samples of the slot `c` of `advection_pair(...) / ra`. -/
noncomputable def cell_bounds.remSample (M : ArithModel) {N1 nn N2 : ℕ}
    (fw smp : Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val) (q r : Fin nn → Float64Val) (c : Fin 3) :
    Fin N1 → Fin nn → Fin N2 → Float64Val :=
  fun n1 nd n2 => M.div_rn (advection_pair M (fun s => fw s n1 nd n2) (fun s => smp s n1 nd n2) (q nd) c) (r nd)

/-- Lines 528-547 for one adjoint: `analysis`, the three calls of `add` (`a1`: the adjoint, `a2`: minus the pins,
`a3`: the pressure), and `hardy` with the potentials. The numbers that REMAINDER gets. -/
noncomputable def cell_bounds.remainder (M : ArithModel) (lastError : List Bool → Prog ℤ) {N1 nn N2 J1 J2 K : ℕ}
    (fw smp : Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val) (x q r : Fin nn → Float64Val)
    (back2 : Fin N2 → Fin (J2 + 1) → Fin 2 → Float64Val) (back1 : Fin (2 * J1 + 1) → Fin N1 → ComplexF)
    (src : Fin K → Fin (2 * J1 + 1) × Fin (J2 + 1)) (neg : Fin K → Bool)
    (a1 a2 a3 : Fin 3 → Fin nn → Fin K → Option (ComplexF × Float64Val)) (pot : Fin K → Bool)
    (P : Fin 3 → Fin nn → Fin K → ComplexF) (Pr : Fin 3 → Fin nn → Fin K → Float64Val)
    (hw : Fin 3 → Fin K → Float64Val) (weight : Fin nn → Float64Val) : Prog Float64Val := do
  let G ← Prog.each fun c => cell_bounds.analysis M lastError (cell_bounds.remSample M fw smp q r c) back2 back1
    src neg
  let t ← Prog.each fun c => Prog.each fun nd => Prog.each fun k => do
    let s1 ← cell_bounds.add M (G c nd k, float64Zero) (a1 c nd k)
    let s2 ← cell_bounds.add M s1 (a2 c nd k)
    cell_bounds.add M s2 (a3 c nd k)
  cell_bounds.hardy M x q (fun c nd k => (t c nd k).1) (fun c nd k => (t c nd k).2) pot P Pr hw weight

/-- What is added at one row is enclosed: nothing is added and the exact part is 0, or the exact part lies in the ball
`(m, rr)`. -/
def cell_bounds.Encl (e : ℂ) : Option (ComplexF × Float64Val) → Prop
  | none => e = 0
  | some (m, rr) => NonNegOrInf rr ∧ (m.IsFin → rr.IsFin → ‖e - m.val‖ ≤ rr.val)

/-- The exact weights of the modes of `H`: `mult/2 / (|o+1|+1/2)^2`, `mult/2 / (|o-1|+1/2)^2`,
`mult / (|o|+1/2)^2`, `o = m (h1 + h2)`. -/
noncomputable def cell_bounds.hExact (m : ℕ) (h : ℤ × ℤ) : Fin 3 → ℝ :=
  let mult : ℝ := if h = 0 then 1 else 2
  let o : ℤ := (m : ℤ) * (h.1 + h.2)
  ![mult / 2 / (|(o : ℝ) + 1| + 1 / 2) ^ 2, mult / 2 / (|(o : ℝ) - 1| + 1 / 2) ^ 2, mult / (|(o : ℝ)| + 1 / 2) ^ 2]

/-- The larger weights `1/(o^2 + 1/4)` in place of `1/(|o| + 1/2)^2` (page, `cell_bounds`; `checks/clauses.py:231`). -/
noncomputable def cell_bounds.hLarge (m : ℕ) (h : ℤ × ℤ) : Fin 3 → ℝ :=
  let mult : ℝ := if h = 0 then 1 else 2
  let o : ℤ := (m : ℤ) * (h.1 + h.2)
  ![mult / 2 / (((o : ℝ) + 1) ^ 2 + 1 / 4), mult / 2 / (((o : ℝ) - 1) ^ 2 + 1 / 4), mult / ((o : ℝ) ^ 2 + 1 / 4)]

/-- The exact modes of `Rem_j` without the potentials, at the node `nd`. -/
noncomputable def cell_bounds.gexact {N1 nn N2 K : ℕ} (w z : Fin 16 → Fin N1 → Fin nn → Fin N2 → ℝ)
    (qe Re : Fin nn → ℝ) (keys : Fin K → ℤ × ℤ) (e1 e2 e3 : Fin 3 → Fin nn → Fin K → ℂ) (c : Fin 3) (nd : Fin nn)
    (k : Fin K) : ℂ :=
  TwoStep.coeff (fun n1 n2 => advection_exact (fun s => w s n1 nd n2) (fun s => z s n1 nd n2) (qe nd) c / Re nd)
    (keys k).1 (keys k).2 + e1 c nd k + e2 c nd k + e3 c nd k

/-- The samples of one field: `A`, `e` bound the exact samples `w` and the errors of the held ones `fw`
(`synthesis.contract`). -/
def cell_bounds.Sampled {S N1 nn N2 : ℕ} (fw : Fin S → Fin N1 → Fin nn → Fin N2 → Float64Val)
    (w : Fin S → Fin N1 → Fin nn → Fin N2 → ℝ) (A e : Fin S → Fin nn → Float64Val) : Prop :=
  (∀ s nd, NonNegOrInf (A s nd) ∧ NonNegOrInf (e s nd)) ∧
  ∀ s nd, (A s nd).IsFin → (e s nd).IsFin → ∀ n1 n2, |w s n1 nd n2| ≤ (A s nd).val ∧
    |(fw s n1 nd n2).val| ≤ (A s nd).val ∧
    ((fw s n1 nd n2).IsFin → |(fw s n1 nd n2).val - w s n1 nd n2| ≤ (e s nd).val)

/-- The slots that exist, and 0 for the others of the 16. -/
def cell_bounds.pad {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) : Fin 16 → α :=
  fun i => if h : i.val < n then v ⟨i.val, h⟩ else 0

/-- What `analysis` gives at each node, for the samples `F`: the conclusion of `cell_bounds.analysis.contract`. It is
a statement node by node, so it holds for the concatenation of the pieces of nodes. -/
def cell_bounds.Analysed {N1 nn N2 K : ℕ} (F : Fin N1 → Fin nn → Fin N2 → Float64Val) (keys : Fin K → ℤ × ℤ)
    (G : Fin nn → Fin K → ComplexF) : Prop :=
  ∀ (nd : Fin nn) (Y : ℝ), 0 ≤ Y → (∀ n1 n2, |(F n1 nd n2).val| ≤ Y) → (∀ k, (G nd k).IsFin) →
    (Nonempty (Fin K) → ∀ n1 n2, (F n1 nd n2).IsFin) ∧
    Real.sqrt (∑ k, (if keys k = 0 then (1 : ℝ) else 2) *
        ‖(G nd k).val - TwoStep.coeff (fun n1 n2 => (F n1 nd n2).val) (keys k).1 (keys k).2‖ ^ 2) ≤
      (cell_bounds.gA N1 N2 - 66 * u) * Y + 10 ^ 7 * etaMin

/-- Lines 539-546: the three calls of `add` and `hardy`, on modes `G` that `analysis` has given. -/
noncomputable def cell_bounds.remainderFrom (M : ArithModel) {nn K : ℕ} (G : Fin 3 → Fin nn → Fin K → ComplexF)
    (x q : Fin nn → Float64Val) (a1 a2 a3 : Fin 3 → Fin nn → Fin K → Option (ComplexF × Float64Val))
    (pot : Fin K → Bool) (P : Fin 3 → Fin nn → Fin K → ComplexF) (Pr : Fin 3 → Fin nn → Fin K → Float64Val)
    (hw : Fin 3 → Fin K → Float64Val) (weight : Fin nn → Float64Val) : Prog Float64Val := do
  let t ← Prog.each fun c => Prog.each fun nd => Prog.each fun k => do
    let s1 ← cell_bounds.add M (G c nd k, float64Zero) (a1 c nd k)
    let s2 ← cell_bounds.add M s1 (a2 c nd k)
    cell_bounds.add M s2 (a3 c nd k)
  cell_bounds.hardy M x q (fun c nd k => (t c nd k).1) (fun c nd k => (t c nd k).2) pot P Pr hw weight

/-- `remainder` is `analysis` followed by `remainderFrom`. -/
lemma cell_bounds.remainder_eq (M : ArithModel) (lastError : List Bool → Prog ℤ) {N1 nn N2 J1 J2 K : ℕ}
    (fw smp : Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val) (x q r : Fin nn → Float64Val)
    (back2 : Fin N2 → Fin (J2 + 1) → Fin 2 → Float64Val) (back1 : Fin (2 * J1 + 1) → Fin N1 → ComplexF)
    (src : Fin K → Fin (2 * J1 + 1) × Fin (J2 + 1)) (neg : Fin K → Bool)
    (a1 a2 a3 : Fin 3 → Fin nn → Fin K → Option (ComplexF × Float64Val)) (pot : Fin K → Bool)
    (P : Fin 3 → Fin nn → Fin K → ComplexF) (Pr : Fin 3 → Fin nn → Fin K → Float64Val)
    (hw : Fin 3 → Fin K → Float64Val) (weight : Fin nn → Float64Val) :
    cell_bounds.remainder M lastError fw smp x q r back2 back1 src neg a1 a2 a3 pot P Pr hw weight =
      (Prog.each fun c => cell_bounds.analysis M lastError (cell_bounds.remSample M fw smp q r c) back2 back1
        src neg) >>= fun G => cell_bounds.remainderFrom M G x q a1 a2 a3 pot P Pr hw weight := rfl

/-- The same conclusion for modes `G` that are analysed node by node. -/
def cell_bounds.remainderFrom_rounding.Contract : Prop :=
  ∀ (M : ArithModel) (lastError : List Bool → Prog ℤ) (N1 nn N2 J1 J2 K m : ℕ)
    (fw smp : Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val) (x q r : Fin nn → Float64Val)
    (back2 : Fin N2 → Fin (J2 + 1) → Fin 2 → Float64Val) (back1 : Fin (2 * J1 + 1) → Fin N1 → ComplexF)
    (src : Fin K → Fin (2 * J1 + 1) × Fin (J2 + 1)) (neg : Fin K → Bool) (keys : Fin K → ℤ × ℤ)
    (a1 a2 a3 : Fin 3 → Fin nn → Fin K → Option (ComplexF × Float64Val)) (e1 e2 e3 : Fin 3 → Fin nn → Fin K → ℂ)
    (pot : Fin K → Bool) (P : Fin 3 → Fin nn → Fin K → ComplexF) (Pr : Fin 3 → Fin nn → Fin K → Float64Val)
    (p : Fin 3 → Fin nn → Fin K → ℂ) (hw : Fin 3 → Fin K → Float64Val) (weight wt : Fin nn → Float64Val)
    (w z : Fin 16 → Fin N1 → Fin nn → Fin N2 → ℝ) (A eA : Fin 12 → Fin nn → Float64Val)
    (Aw ew : Fin 15 → Fin nn → Float64Val) (g : Float64Val) (xe qe Re W : Fin nn → ℝ),
    -- sizes, `defect/ranges.py`; `N_i >= 2 J_i + 1`, `plan_cell`
    nn ≤ 10 ^ 4 → K ≤ 80401 → N1 ≤ 403 → N2 ≤ 403 → 2 * J1 + 1 ≤ N1 → 2 * J2 + 1 ≤ N2 → 3 ≤ m →
    -- the keys of the half torus and lines 383-385
    Function.Injective keys →
    (∀ k, 0 < (keys k).1 + (keys k).2 ∨ ((keys k).1 + (keys k).2 = 0 ∧ 0 ≤ (keys k).1)) →
    (∀ k, neg k = decide ((keys k).2 < 0)) →
    (∀ k, (((src k).1 : ℕ) : ℤ) - (J1 : ℤ) = (if (keys k).2 < 0 then -(keys k).1 else (keys k).1) ∧
      (((src k).2 : ℕ) : ℤ) = |(keys k).2|) →
    -- the tables
    (∀ n k, (back2 n k 0).IsFin ∧ (back2 n k 1).IsFin ∧
      ‖(⟨(back2 n k 0).val, (back2 n k 1).val⟩ : ℂ) -
          TwoStep.rt N2 (-(((k : ℕ) : ℤ) * ((n : ℕ) : ℤ))) / (N2 : ℂ)‖ ≤ 40001 / 10000 * u / N2) →
    (∀ i n, (back1 i n).IsFin ∧
      ‖(back1 i n).val - TwoStep.rt N1 (-((((i : ℕ) : ℤ) - (J1 : ℤ)) * ((n : ℕ) : ℤ))) / (N1 : ℂ)‖ ≤
        40001 / 10000 * u / N1) →
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) → (∀ s, s ∈ lastError [false, true] → s ≠ 0) →
    -- the node coordinates
    (∀ n, (x n).IsFin ∧ |xe n| ≤ 1 ∧ |(x n).val - xe n| ≤ 2 * u * |xe n|) →
    (∀ n, (q n).IsFin ∧ 0 < qe n ∧ qe n = 1 - xe n ^ 2 ∧ |(q n).val - qe n| ≤ 2 * u * qe n) →
    (∀ n, (r n).IsFin ∧ 1 / 10 ^ 4 ≤ Re n ∧ Re n ≤ 10 ^ 14 ∧ |(r n).val - Re n| ≤ 2 * u * Re n) →
    -- the samples of `W_0` (15 slots) and of `zeta_j` (12 slots)
    (∀ s : Fin 16, 15 ≤ s.val → ∀ n1 nd n2, fw s n1 nd n2 = float64Zero ∧ w s n1 nd n2 = 0) →
    (∀ s : Fin 16, 12 ≤ s.val → ∀ n1 nd n2, smp s n1 nd n2 = float64Zero ∧ z s n1 nd n2 = 0) →
    cell_bounds.Sampled (fun s : Fin 15 => fw (Fin.castLE (by norm_num) s))
      (fun s : Fin 15 => w (Fin.castLE (by norm_num) s)) Aw ew →
    cell_bounds.Sampled (fun s : Fin 12 => smp (Fin.castLE (by norm_num) s))
      (fun s : Fin 12 => z (Fin.castLE (by norm_num) s)) A eA →
    -- the identities (F1) of the slots 12, 13, 14 of `W_0` (`field_algebra.md`)
    (∀ n1 nd n2, w 12 n1 nd n2 = 2 * xe nd * w 6 n1 nd n2 - qe nd * w 8 n1 nd n2 - w 10 n1 nd n2 ∧
      w 13 n1 nd n2 = w 9 n1 nd n2 / qe nd - w 6 n1 nd n2 - w 7 n1 nd n2 ∧
      w 14 n1 nd n2 = w 4 n1 nd n2 + w 2 n1 nd n2 + w 3 n1 nd n2) →
    -- what `add` gets, and the potentials
    (∀ c nd k, cell_bounds.Encl (e1 c nd k) (a1 c nd k) ∧ cell_bounds.Encl (e2 c nd k) (a2 c nd k) ∧
      cell_bounds.Encl (e3 c nd k) (a3 c nd k)) →
    (∀ c n k, pot k = true → NonNegOrInf (Pr c n k) ∧ ((P c n k).IsFin → (Pr c n k).IsFin →
      ‖p c n k - (P c n k).val‖ ≤ (Pr c n k).val)) →
    -- the weights of the modes and of the nodes; the held `g_A + 40 u`
    (∀ c k, NonNegOrInf (hw c k) ∧ ((hw c k).IsFin → (1 - u) * cell_bounds.hExact m (keys k) c ≤ (hw c k).val)) →
    (∀ n, 0 ≤ W n ∧ W n ≤ 10 ^ 88 ∧ W n * Re n ^ 2 ≤ 102 / 100 * 10 ^ 88 ∧ NonNegOrInf (weight n) ∧
      ((weight n).IsFin → (1 - u) ^ 5 * (W n * Re n ^ 2) ≤ (weight n).val) ∧ NonNegOrInf (wt n) ∧
      ((wt n).IsFin → W n ≤ (wt n).val)) →
    NonNegOrInf g → (g.IsFin → cell_bounds.gA N1 N2 ≤ g.val ∧ g.val ≤ 1) →
    ∀ G : Fin 3 → Fin nn → Fin K → ComplexF,
    (∀ c, cell_bounds.Analysed (cell_bounds.remSample M fw smp q r c) keys (G c)) →
    ∀ Srem ∈ cell_bounds.remainderFrom M G x q a1 a2 a3 pot P Pr hw weight,
    ∀ Srnd ∈ cell_bounds.rounding M A eA Aw ew g wt,
      NonNegOrInf Srem ∧ NonNegOrInf Srnd ∧ (Srem.IsFin → Srnd.IsFin → ∃ E' E'' : ℝ, 0 ≤ E' ∧ 0 ≤ E'' ∧
        Real.sqrt (∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hExact m (keys k))
            (cell_bounds.Cart (xe n) (qe n) (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c n k)
              (fun c => if pot k then p c n k else 0))) ≤ Real.sqrt E' + Real.sqrt E'' ∧
        Real.sqrt E' ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * Srem.val) + 1 / 10 ^ 110 ∧
        Real.sqrt E'' ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * Srnd.val) + 2 / 10 ^ 110 ∧
        -- the second vector `ε`, and that it is also bounded with the larger weights
        ∃ ε : Fin 3 → Fin nn → Fin K → ℂ,
          E' = (∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hExact m (keys k))
            (cell_bounds.Cart (xe n) (qe n) (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c n k - ε c n k)
              (fun c => if pot k then p c n k else 0))) ∧
          E'' = (∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hExact m (keys k))
            (cell_bounds.Cart (xe n) (qe n) (fun c => ε c n k) 0)) ∧
          Real.sqrt (∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hLarge m (keys k))
            (cell_bounds.Cart (xe n) (qe n) (fun c => ε c n k) 0)) ≤
            Real.sqrt ((1 + 1 / 10 ^ 9) * Srnd.val) + 2 / 10 ^ 110)

/-- **The columns REMAINDER and ROUNDING.** -/
def cell_bounds.remainder_rounding.Contract : Prop :=
  ∀ (M : ArithModel) (lastError : List Bool → Prog ℤ) (N1 nn N2 J1 J2 K m : ℕ)
    (fw smp : Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val) (x q r : Fin nn → Float64Val)
    (back2 : Fin N2 → Fin (J2 + 1) → Fin 2 → Float64Val) (back1 : Fin (2 * J1 + 1) → Fin N1 → ComplexF)
    (src : Fin K → Fin (2 * J1 + 1) × Fin (J2 + 1)) (neg : Fin K → Bool) (keys : Fin K → ℤ × ℤ)
    (a1 a2 a3 : Fin 3 → Fin nn → Fin K → Option (ComplexF × Float64Val)) (e1 e2 e3 : Fin 3 → Fin nn → Fin K → ℂ)
    (pot : Fin K → Bool) (P : Fin 3 → Fin nn → Fin K → ComplexF) (Pr : Fin 3 → Fin nn → Fin K → Float64Val)
    (p : Fin 3 → Fin nn → Fin K → ℂ) (hw : Fin 3 → Fin K → Float64Val) (weight wt : Fin nn → Float64Val)
    (w z : Fin 16 → Fin N1 → Fin nn → Fin N2 → ℝ) (A eA : Fin 12 → Fin nn → Float64Val)
    (Aw ew : Fin 15 → Fin nn → Float64Val) (g : Float64Val) (xe qe Re W : Fin nn → ℝ),
    -- sizes, `defect/ranges.py`; `N_i >= 2 J_i + 1`, `plan_cell`
    nn ≤ 10 ^ 4 → K ≤ 80401 → N1 ≤ 403 → N2 ≤ 403 → 2 * J1 + 1 ≤ N1 → 2 * J2 + 1 ≤ N2 → 3 ≤ m →
    -- the keys of the half torus and lines 383-385
    Function.Injective keys →
    (∀ k, 0 < (keys k).1 + (keys k).2 ∨ ((keys k).1 + (keys k).2 = 0 ∧ 0 ≤ (keys k).1)) →
    (∀ k, neg k = decide ((keys k).2 < 0)) →
    (∀ k, (((src k).1 : ℕ) : ℤ) - (J1 : ℤ) = (if (keys k).2 < 0 then -(keys k).1 else (keys k).1) ∧
      (((src k).2 : ℕ) : ℤ) = |(keys k).2|) →
    -- the tables
    (∀ n k, (back2 n k 0).IsFin ∧ (back2 n k 1).IsFin ∧
      ‖(⟨(back2 n k 0).val, (back2 n k 1).val⟩ : ℂ) -
          TwoStep.rt N2 (-(((k : ℕ) : ℤ) * ((n : ℕ) : ℤ))) / (N2 : ℂ)‖ ≤ 40001 / 10000 * u / N2) →
    (∀ i n, (back1 i n).IsFin ∧
      ‖(back1 i n).val - TwoStep.rt N1 (-((((i : ℕ) : ℤ) - (J1 : ℤ)) * ((n : ℕ) : ℤ))) / (N1 : ℂ)‖ ≤
        40001 / 10000 * u / N1) →
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) → (∀ s, s ∈ lastError [false, true] → s ≠ 0) →
    -- the node coordinates
    (∀ n, (x n).IsFin ∧ |xe n| ≤ 1 ∧ |(x n).val - xe n| ≤ 2 * u * |xe n|) →
    (∀ n, (q n).IsFin ∧ 0 < qe n ∧ qe n = 1 - xe n ^ 2 ∧ |(q n).val - qe n| ≤ 2 * u * qe n) →
    (∀ n, (r n).IsFin ∧ 1 / 10 ^ 4 ≤ Re n ∧ Re n ≤ 10 ^ 14 ∧ |(r n).val - Re n| ≤ 2 * u * Re n) →
    -- the samples of `W_0` (15 slots) and of `zeta_j` (12 slots)
    (∀ s : Fin 16, 15 ≤ s.val → ∀ n1 nd n2, fw s n1 nd n2 = float64Zero ∧ w s n1 nd n2 = 0) →
    (∀ s : Fin 16, 12 ≤ s.val → ∀ n1 nd n2, smp s n1 nd n2 = float64Zero ∧ z s n1 nd n2 = 0) →
    cell_bounds.Sampled (fun s : Fin 15 => fw (Fin.castLE (by norm_num) s))
      (fun s : Fin 15 => w (Fin.castLE (by norm_num) s)) Aw ew →
    cell_bounds.Sampled (fun s : Fin 12 => smp (Fin.castLE (by norm_num) s))
      (fun s : Fin 12 => z (Fin.castLE (by norm_num) s)) A eA →
    -- the identities (F1) of the slots 12, 13, 14 of `W_0` (`field_algebra.md`)
    (∀ n1 nd n2, w 12 n1 nd n2 = 2 * xe nd * w 6 n1 nd n2 - qe nd * w 8 n1 nd n2 - w 10 n1 nd n2 ∧
      w 13 n1 nd n2 = w 9 n1 nd n2 / qe nd - w 6 n1 nd n2 - w 7 n1 nd n2 ∧
      w 14 n1 nd n2 = w 4 n1 nd n2 + w 2 n1 nd n2 + w 3 n1 nd n2) →
    -- what `add` gets, and the potentials
    (∀ c nd k, cell_bounds.Encl (e1 c nd k) (a1 c nd k) ∧ cell_bounds.Encl (e2 c nd k) (a2 c nd k) ∧
      cell_bounds.Encl (e3 c nd k) (a3 c nd k)) →
    (∀ c n k, pot k = true → NonNegOrInf (Pr c n k) ∧ ((P c n k).IsFin → (Pr c n k).IsFin →
      ‖p c n k - (P c n k).val‖ ≤ (Pr c n k).val)) →
    -- the weights of the modes and of the nodes; the held `g_A + 40 u`
    (∀ c k, NonNegOrInf (hw c k) ∧ ((hw c k).IsFin → (1 - u) * cell_bounds.hExact m (keys k) c ≤ (hw c k).val)) →
    (∀ n, 0 ≤ W n ∧ W n ≤ 10 ^ 88 ∧ W n * Re n ^ 2 ≤ 102 / 100 * 10 ^ 88 ∧ NonNegOrInf (weight n) ∧
      ((weight n).IsFin → (1 - u) ^ 5 * (W n * Re n ^ 2) ≤ (weight n).val) ∧ NonNegOrInf (wt n) ∧
      ((wt n).IsFin → W n ≤ (wt n).val)) →
    NonNegOrInf g → (g.IsFin → cell_bounds.gA N1 N2 ≤ g.val ∧ g.val ≤ 1) →
    ∀ Srem ∈ cell_bounds.remainder M lastError fw smp x q r back2 back1 src neg a1 a2 a3 pot P Pr hw weight,
    ∀ Srnd ∈ cell_bounds.rounding M A eA Aw ew g wt,
      NonNegOrInf Srem ∧ NonNegOrInf Srnd ∧ (Srem.IsFin → Srnd.IsFin → ∃ E' E'' : ℝ, 0 ≤ E' ∧ 0 ≤ E'' ∧
        Real.sqrt (∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hExact m (keys k))
            (cell_bounds.Cart (xe n) (qe n) (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c n k)
              (fun c => if pot k then p c n k else 0))) ≤ Real.sqrt E' + Real.sqrt E'' ∧
        Real.sqrt E' ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * Srem.val) + 1 / 10 ^ 110 ∧
        Real.sqrt E'' ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * Srnd.val) + 2 / 10 ^ 110 ∧
        -- the second vector `ε`, and that it is also bounded with the larger weights
        ∃ ε : Fin 3 → Fin nn → Fin K → ℂ,
          E' = (∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hExact m (keys k))
            (cell_bounds.Cart (xe n) (qe n) (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c n k - ε c n k)
              (fun c => if pot k then p c n k else 0))) ∧
          E'' = (∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hExact m (keys k))
            (cell_bounds.Cart (xe n) (qe n) (fun c => ε c n k) 0)) ∧
          Real.sqrt (∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hLarge m (keys k))
            (cell_bounds.Cart (xe n) (qe n) (fun c => ε c n k) 0)) ≤
            Real.sqrt ((1 + 1 / 10 ^ 9) * Srnd.val) + 2 / 10 ^ 110)

end adjoint.adjoint_defect
