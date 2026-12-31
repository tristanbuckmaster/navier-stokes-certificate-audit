import Audit.defect.defect

/-!
# `defect/defect.py`: `_sweep_part` (one step) and `norms_bounds`

Page: `defect.md`. Each statement stands first as a `Prop`.

`_sweep_part.contract` proves the step. `norms_bounds.contract` proves `norms_bounds.Contract`.

`_sweep_part`: only lines 399-402, the double for `kappa`. The rest of the function chooses the pass, starts the sweep
and stores; it stays outside Lean.

`norms_bounds`: what it reads from the joined passes are variables. The conclusions of `_sweep_part`, joined by
`merge`, stand in each conclusion as assumptions on the exact numbers. Arb computations are sets of results: every
ball that contains the exact value. The caches (`by_ring`), the lists and dictionary keys, and the tests on keys and
shapes are glue and stay outside Lean. The premises of the pairings are conclusion 4 of `_sweep_part` with the loss
of very small numbers already paid (by hand, `Common/Lengths.md`). `gradW_lower` is stated for the norms over the
inner rings; `N(grad W) = N(curl W) >= N_inner(curl W)` (no divergence, decay) is mathematics and not in Lean.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Classical

namespace defect.defect

/-! ### `_sweep_part`, lines 399-402 -/

/-- `math.nextafter(f, math.inf)` for a finite `f`: the least double above `f`. All doubles above `f` are at least
`f + η`, so this is the upward rounding of `f + η/2`. -/
noncomputable def next_above (M : ArithModel) (f : Float64Val) : Float64Val :=
  roundRUVal M.ru M.ru_mem (f.val + etaMin / 2)

/-- Lines 399-402. `float(Fraction)` gives the nearest double; if it is too large the call raises (no result). -/
noncomputable def _sweep_part (M : ArithModel) (K_exact : ℚ) : Prog Float64Val := do
  Prog.require (lit M (K_exact : ℝ)).IsFin
  pure (if (lit M (K_exact : ℝ)).val < (K_exact : ℝ) then next_above M (lit M (K_exact : ℝ))
    else lit M (K_exact : ℝ))

/-- The double for `kappa` on the card is `+∞` or a finite number not below the exact bound. -/
def _sweep_part.Contract : Prop :=
  ∀ (M : ArithModel) (K_exact : ℚ) (k : Float64Val), k ∈ _sweep_part M K_exact →
    (k = .posInf ∨ (k.IsFin ∧ (K_exact : ℝ) ≤ k.val))

/-! ### `norms_bounds` -/

/-- What `norms_bounds` reads. `ρ` numbers the rings, `k` the tangents, `nf` the forces, `na` the adjoints, `cS` the
cells of pass S, `nH` those of pass H, `cF` those of pass F. A pair `(M, R)` is a midpoint and a radius.

`dlo`, `dhi` are the sums `M - R`, `M + R` of pass D for `curl W_0` (index 0) and `curl W_i`. `sF0 … sz` are the
numbers `M + R` that `zone_norm` adds: `F_0` (pass C), `F_i` and `A_i^(1)` (pass T), `b_l` and `ζ_j` (pass N).
`pC … pQ` are the tables of pairings; `pQ i l c` is the entry `[i][l p + c]`. `rows` is `adjoint_rows`.
`d_beta = none` is the empty dictionary. `farS1 g` is the array of the key `(g, (), 1)`, `farS g a` that of
`(g, (-1)^(a+1), 0)`; a key that is missing is an array of zeros. -/
structure NormData (k nf na : ℕ) (ρ cS cF : Type) (nH : ℕ) where
  inner : Finset ρ
  far : Finset ρ
  every : Finset ρ
  E_D : ℝ
  E_C : ℝ
  E_T : ℝ
  E_L : ℝ
  E_Q : ℝ
  r : Fin k → ℝ
  d_beta : Option (Fin k → ℚ)
  K : ℝ
  dlo : Fin (k + 1) → ρ → ℚ
  dhi : Fin (k + 1) → ρ → ℚ
  sF0 : ρ → ℚ
  sF : Fin k → ρ → ℚ
  sA1 : Fin k → ρ → ℚ
  sb : Fin nf → ρ → ℚ
  sz : Fin na → ρ → ℚ
  pC : Fin na → ℚ × ℚ
  pT : Fin k → Fin na → ℚ × ℚ
  pLb : Fin nf → Fin na → ℚ × ℚ
  pLk : Fin k → Fin na → ℚ × ℚ
  pQ : Fin k → Fin k → ℕ → ℚ × ℚ
  rows : List (Fin na)
  by_ring : ρ → Option (Fin k → Fin k → Float64Val)
  four_pi : Arb
  x_far : ℚ
  supS : cS → Fin k → Float64Val
  supH : Fin nH → Fin k → Float64Val
  farS1 : Bool → cF → Float64Val
  farS : Bool → Fin 3 → cF → Float64Val
  farCell : cF → Prop
  L0 : ℚ
  t_m : ℚ

/-- What `norms_bounds` returns. `none` is the text `inf` or `nan`, which claims nothing. -/
structure NormBounds (k nf na : ℕ) where
  gradW_lower : Option ℚ
  U_sup : Fin k → Option ℚ
  gradU_L3 : Fin k → Option ℚ
  far_sup : Option ℚ
  far_gradL3 : Option ℚ
  pair_F0 : Fin na → ℚ × Option ℚ
  pair_Fe : Fin na → Fin k → ℚ × Option ℚ
  pair_b : Fin na → Fin nf → ℚ × Option ℚ
  m2 : Fin na → Fin k → Fin k → ℚ × Option ℚ
  res : Fin na → Option ℚ

/-- `np.max` of doubles. If the result is finite, no entry is `+∞` or not a number, and no finite entry is above it. -/
def np_max {ι : Type} (x : ι → Float64Val) : Prog Float64Val :=
  Prog.any fun m => m.IsFin → ∀ c, x c ≠ .nan ∧ x c ≠ .posInf ∧ ((x c).IsFin → (x c).val ≤ m.val)

/-- `ball.lower()`: the lower end of the ball, rounded downwards at 300 bits. -/
def lower_end (a : Arb) : Prog ℝ :=
  Prog.any fun y => y ≤ a.mid - a.rad ∧ a.mid - a.rad - (2 : ℝ) ^ (-299 : ℤ) * |a.mid - a.rad| ≤ y

namespace norms_bounds

variable {k nf na nH : ℕ} {ρ cS cF : Type} (D : NormData k nf na ρ cS cF nH)

/-- The exact number of lines 192-197: the lower bound for the norm of `curl W^q` on the inner rings. -/
noncomputable def Y : ℝ :=
  Real.sqrt (4 * Real.pi * max (∑ n ∈ D.inner, (D.dlo 0 n : ℝ)) 0) / Real.sqrt (1 + D.E_D) -
    ∑ i, D.r i * (Real.sqrt (4 * Real.pi * max (∑ n ∈ D.inner, (D.dhi i.succ n : ℝ)) 0) / Real.sqrt (1 - D.E_D))

/-- `R_m`, the left end of the first far ring. -/
noncomputable def R_m : ℝ := (D.L0 : ℝ) * (D.t_m : ℝ) / (1 - (D.t_m : ℝ))

/-- `d_beta.get(i, 0)`. -/
def dbeta (i : Fin k) : ℚ := (D.d_beta.map fun d => d i).getD 0

/-- Lines 196-198. -/
noncomputable def gradW (M : ArithModel) : Prog (Option ℚ) := do
  Prog.require (D.E_D < 1 / 2)
  let w ← Arb.of (Y D)
  let y ← lower_end w
  let f ← float_of y
  format17e (M.mul_rn f (M.sub_rn float64One (lit M (1 / 10 ^ 14))))

/-- Line 220, one tangent. -/
noncomputable def U_sup (M : ArithModel) (i : Fin k) : Prog (Option ℚ) := do
  let m ← np_max fun c => D.supS c i
  Prog.require m.IsFin
  upper_decimal M ⟨m.val, 0, le_rfl⟩

/-- Lines 221-222, one tangent. `np.sum` is a sum in some order. -/
noncomputable def gradU_L3 (M : ArithModel) (i : Fin k) : Prog (Option ℚ) := do
  let s ← Assume.torch.sum M fun c => D.supH c i
  let v := M.mul_rn s (M.add_rn float64One (lit M (1 / 10 ^ 8)))
  Prog.require v.IsFin
  let w ← Arb.of ((4 * Real.pi * v.val) ^ (1 / 3 : ℝ))
  upper_decimal M w

/-- Lines 200-224 for one of the two bounds beyond `R_m`: `α κ V_1 + β Σ κ^a V^(a)`. The tests of lines 204-207
(every far cell has a supremum `> 0`) are kept for the two keys with the frequency. -/
noncomputable def far_bound (M : ArithModel) (g : Bool) (α β : ℝ) : Prog (Option ℚ) := do
  Prog.require (∀ c, D.farCell c → 0 < (D.farS1 g c).val)
  let m1 ← np_max (D.farS1 g)
  let m ← Prog.each fun a => np_max (D.farS g a)
  Prog.require (m1.IsFin ∧ ∀ a, (m a).IsFin)
  let w ← Arb.of (α * D.K * m1.val + β * ∑ a : Fin 3, D.K ^ (a.val + 1) * (m a).val)
  upper_decimal M w

/-- Line 223. -/
noncomputable def far_sup (M : ArithModel) : Prog (Option ℚ) :=
  far_bound D M false (1 / (Real.exp 1 * R_m D)) (1 / R_m D)

/-- Line 224. -/
noncomputable def far_gradL3 (M : ArithModel) : Prog (Option ℚ) :=
  far_bound D M true ((4 * Real.pi) ^ (1 / 3 : ℝ) / R_m D * (6 / 81) ^ (1 / 3 : ℝ))
    ((4 * Real.pi) ^ (1 / 3 : ℝ) / R_m D * (1 / 3) ^ (1 / 3 : ℝ))

/-- Lines 229-232 with `midpoint_and_radius`: the ball for one pairing. `nF`, `nz` are the two norms. -/
noncomputable def pairing (M : ArithModel) (P : ℚ × ℚ) (E nF nz : ℝ) : Prog (ℚ × Option ℚ) := do
  let value ← Arb.of (4 * Real.pi * (P.1 : ℝ))
  let extra ← Arb.of (4 * Real.pi * (P.2 : ℝ) + E * nF * nz)
  midpoint_and_radius M value extra

/-- Lines 234-237. -/
noncomputable def kappa_gradient (l : Fin k) (j : Fin na) : ℝ × ℝ :=
  match D.d_beta with
  | none => (0, 0)
  | some _ => (4 * Real.pi * ((D.pLk l j).1 : ℝ),
      4 * Real.pi * ((D.pLk l j).2 : ℝ) + D.E_L * norm_value (D.sA1 l) D.inner * norm_value (D.sz j) D.inner)

/-- Lines 244-252: the two numbers `a` of the quadratic term, `q` the upper end of the ball of `quadratic`. -/
noncomputable def quad_part (j : Fin na) (i l : Fin k) (q : ℝ) : ℝ × ℝ :=
  if j ∈ D.rows then
    let c := D.rows.idxOf j
    (4 * Real.pi * (((D.pQ i l c).1 : ℝ) + if i < l then ((D.pQ l i c).1 : ℝ) else 0),
      4 * Real.pi * (((D.pQ i l c).2 : ℝ) + if i < l then ((D.pQ l i c).2 : ℝ) else 0)
        + D.E_Q * q * norm_value (D.sz j) D.inner)
  else (0, q * norm_value (D.sz j) D.inner)

/-- Lines 242-259, `second_order(j, i, l)`. The rounded sum over the rings depends on their order. The order is left
open here (any list of the rings of `inner`), so the run of the program, in increasing order, is one of the runs. -/
noncomputable def second_order (M : ArithModel) (j : Fin na) (i l : Fin k) : Prog (ℚ × Option ℚ) := do
  let zone ← (Prog.any fun z : List ρ => z.Perm D.inner.toList : Prog (List ρ))
  let r ← _quadratic_factory M D.by_ring D.four_pi i l zone
  Prog.require r.isSome
  let q := r.getD ⟨0, 0, le_rfl⟩
  let a := quad_part D j i l (q.mid + q.rad)
  let value ← Arb.of (-a.1 - ((dbeta D i : ℝ) * (kappa_gradient D l j).1
    + if i < l then (dbeta D l : ℝ) * (kappa_gradient D i j).1 else 0))
  let extra ← Arb.of (a.2 + (|(dbeta D i : ℝ)| * (kappa_gradient D l j).2
    + if i < l then |(dbeta D l : ℝ)| * (kappa_gradient D i j).2 else 0))
  midpoint_and_radius M value extra

/-- Line 275, one adjoint. -/
noncomputable def res (M : ArithModel) (j : Fin na) : Prog (Option ℚ) := do
  let w ← Arb.of ((D.x_far : ℝ) * norm_value (D.sz j) D.far)
  upper_decimal M w

end norms_bounds

open norms_bounds in
/-- Lines 178-276. -/
noncomputable def norms_bounds {k nf na nH : ℕ} {ρ cS cF : Type} (M : ArithModel)
    (D : NormData k nf na ρ cS cF nH) : Prog (NormBounds k nf na) := do
  let g ← gradW D M
  let U ← Prog.each (U_sup D M)
  let G ← Prog.each (gradU_L3 D M)
  let fs ← far_sup D M
  let fg ← far_gradL3 D M
  let F0 ← Prog.each fun j => pairing M (D.pC j) D.E_C (norm_value D.sF0 D.inner) (norm_value (D.sz j) D.inner)
  let Fe ← Prog.each fun j => Prog.each fun i =>
    pairing M (D.pT i j) D.E_T (norm_value (D.sF i) D.inner) (norm_value (D.sz j) D.inner)
  let b ← Prog.each fun j => Prog.each fun l =>
    pairing M (D.pLb l j) D.E_L (norm_value (D.sb l) D.every) (norm_value (D.sz j) D.inner)
  let m2 ← Prog.each fun j => Prog.each fun i => Prog.each fun l => second_order D M j i l
  let rs ← Prog.each (res D M)
  pure ⟨g, U, G, fs, fg, F0, Fe, b, m2, rs⟩

/-- Conclusions of the page for `norms_bounds`. The order is that of the page. -/
def norms_bounds.Contract : Prop :=
  ∀ (k nf na nH : ℕ) (ρ cS cF : Type) (M : ArithModel) (D : NormData k nf na ρ cS cF nH) (B : NormBounds k nf na),
    B ∈ defect.defect.norms_bounds M D →
  -- `gradW_lower`. `I 0`, `I (i+1)` are the exact integrals of `|curl W_0|^2`, `|curl W_i|^2` over the inner rings,
  -- divided by `4 π`; `f 0`, `f (i+1)` are the fields. The last conclusion is the one of the page.
  (0 ≤ D.E_D → (∀ i, 0 ≤ D.r i) → ∀ t, B.gradW_lower = some t → (2 : ℝ) ^ (-1020 : ℤ) < t →
    ∀ I : Fin (k + 1) → ℝ, (∀ n, 0 ≤ I n) → (∑ n ∈ D.inner, (D.dlo 0 n : ℝ)) ≤ (1 + D.E_D) * I 0 →
      (∀ i : Fin k, (1 - D.E_D) * I i.succ ≤ ∑ n ∈ D.inner, (D.dhi i.succ n : ℝ)) →
      (t : ℝ) ≤ Real.sqrt (4 * Real.pi * I 0) - ∑ i, D.r i * Real.sqrt (4 * Real.pi * I i.succ) ∧
      ∀ (V : Type) [SeminormedAddCommGroup V] [NormedSpace ℝ V] (f : Fin (k + 1) → V),
        (∀ n, ‖f n‖ = Real.sqrt (4 * Real.pi * I n)) → ∀ q : Fin k → ℝ, (∀ i, |q i| ≤ D.r i) →
        (t : ℝ) ≤ ‖f 0 + ∑ i, q i • f i.succ‖) ∧
  -- `U_sup`: `w` is a value that is not above a stored supremum
  (∀ i d, B.U_sup i = some d → ∀ c, D.supS c i ≠ .nan ∧ D.supS c i ≠ .posInf ∧
    ((D.supS c i).IsFin → ∀ w : ℝ, w ≤ (D.supS c i).val → w ≤ d)) ∧
  -- `gradU_L3`: `T c` is the integral of `|grad W_i|^3` over the cell `c`
  (nH < 4 * 10 ^ 7 → (∀ c i, NonNegOrInf (D.supH c i)) → ∀ i d, B.gradU_L3 i = some d →
    ∀ T : Fin nH → ℝ, (∀ c, 0 ≤ T c) → (∀ c, (D.supH c i).IsFin → T c ≤ 4 * Real.pi * (D.supH c i).val) →
      (∑ c, T c) ^ (1 / 3 : ℝ) ≤ d) ∧
  -- `far_sup`, `far_gradL3`. `v1`, `v` are the exact sums that the stored suprema bound, up to the loss `1e-130`
  -- and with an unused factor (`orbit/suprema.py:119`), of which `1 + 5e-10` is asked here: the node conclusion of
  -- `cell_suprema.contract` has this factor. `later` is the test `defect/ranges.py:151-158`.
  (0 ≤ D.K → D.K ≤ 1 → 1 / 100 ≤ R_m D →
    (∀ g a c, D.farCell c → (D.farS g a c).IsFin ∧ 0 ≤ (D.farS g a c).val) →
    ∀ (v1 : Bool → cF → ℝ) (v : Bool → Fin 3 → cF → ℝ),
      (∀ g c, D.farCell c → 0 ≤ v1 g c ∧ (1 + 5 / 10 ^ 10) * v1 g c ≤ (D.farS1 g c).val + 1 / 10 ^ 130) →
      (∀ g a c, D.farCell c → 0 ≤ v g a c ∧ (1 + 5 / 10 ^ 10) * v g a c ≤ (D.farS g a c).val + 1 / 10 ^ 130) →
    (∀ d, B.far_sup = some d → (d = 0 ∨ 1 / 10 ^ 100 ≤ (d : ℝ)) →
      ∀ c, D.farCell c → ∀ R κ x : ℝ, 1 ≤ R → |κ| ≤ D.K →
        x ≤ ((∑ a : Fin 3, |κ| ^ (a.val + 1) * v false a c) + |κ| * v1 false c * Real.log R) / (R * R_m D) →
        x ≤ d) ∧
    -- the integral over `x > R_m` of line 224 (Minkowski in `L^3`) is mathematics and is not in Lean: the
    -- conclusion is that the number is not below the formula of the page. The integral runs over all far cells, so it
    -- needs each of the four suprema over all of them: each may come from its own cell (`c1`, `ca a`)
    (∀ d, B.far_gradL3 = some d → (d = 0 ∨ 1 / 10 ^ 100 ≤ (d : ℝ)) → ∀ (c1 : cF) (ca : Fin 3 → cF), D.farCell c1 →
      (∀ a, D.farCell (ca a)) →
      (4 * Real.pi) ^ (1 / 3 : ℝ) / R_m D * (D.K * v1 true c1 * (6 / 81) ^ (1 / 3 : ℝ)
        + (∑ a : Fin 3, D.K ^ (a.val + 1) * v true a (ca a)) * (1 / 3) ^ (1 / 3 : ℝ)) ≤ d)) ∧
  -- the pairings. `P` is the exact pairing, `nF`, `nz` the exact norms
  ((0 ≤ D.E_C → ∀ j d, (B.pair_F0 j).2 = some d → ∀ P nF nz : ℝ, 0 ≤ nF → nF ≤ norm_value D.sF0 D.inner →
      0 ≤ nz → nz ≤ norm_value (D.sz j) D.inner →
      |P - 4 * Real.pi * (D.pC j).1| ≤ 4 * Real.pi * (D.pC j).2 + D.E_C * nF * nz →
      |P - (B.pair_F0 j).1| ≤ d) ∧
    (0 ≤ D.E_T → ∀ j i d, (B.pair_Fe j i).2 = some d → ∀ P nF nz : ℝ, 0 ≤ nF →
      nF ≤ norm_value (D.sF i) D.inner → 0 ≤ nz → nz ≤ norm_value (D.sz j) D.inner →
      |P - 4 * Real.pi * (D.pT i j).1| ≤ 4 * Real.pi * (D.pT i j).2 + D.E_T * nF * nz →
      |P - (B.pair_Fe j i).1| ≤ d) ∧
    (0 ≤ D.E_L → ∀ j l d, (B.pair_b j l).2 = some d → ∀ P nF nz : ℝ, 0 ≤ nF →
      nF ≤ norm_value (D.sb l) D.every → 0 ≤ nz → nz ≤ norm_value (D.sz j) D.inner →
      |P - 4 * Real.pi * (D.pLb l j).1| ≤ 4 * Real.pi * (D.pLb l j).2 + D.E_L * nF * nz →
      |P - (B.pair_b j l).1| ≤ d)) ∧
  -- `m2`. `I n i l` as in `_quadratic_factory.contract`. `P` is `<A_il, ζ_j>`, `G l` is `<A_l^(1), ζ_j>`,
  -- `N` is `N(|ω_i||W_l|) (+ N(|ω_l||W_i|))`
  (0 ≤ D.E_Q → 0 ≤ D.E_L → D.four_pi.Contains (4 * Real.pi) → D.inner.card < 400000 →
    ∀ I : ρ → Fin k → Fin k → ℝ,
    (∀ n ∈ D.inner, ∀ Bn, D.by_ring n = some Bn → ∀ i l, (Bn i l).IsFin ∧ 0 ≤ (Bn i l).val) →
    (∀ n ∈ D.inner, ∀ Bn, D.by_ring n = some Bn → ∀ i l,
      (1 - 7 * 10 ^ 7 * u) * I n i l - 1 / 10 ^ 290 ≤ (Bn i l).val) →
    ∀ j i l d, (B.m2 j i l).2 = some d → ∀ (P nz N : ℝ) (G : Fin k → ℝ), 0 ≤ nz → nz ≤ norm_value (D.sz j) D.inner →
      0 ≤ N → N ≤ quadratic_bound I D.inner.toList i l →
      (j ∈ D.rows → |P - (quad_part D j i l 0).1| ≤
        4 * Real.pi * (((D.pQ i l (D.rows.idxOf j)).2 : ℝ)
          + if i < l then ((D.pQ l i (D.rows.idxOf j)).2 : ℝ) else 0) + D.E_Q * N * nz) →
      (j ∉ D.rows → |P| ≤ N * nz) →
      (D.d_beta ≠ none → ∀ l', ∃ nA : ℝ, 0 ≤ nA ∧ nA ≤ norm_value (D.sA1 l') D.inner ∧
        |G l' - 4 * Real.pi * (D.pLk l' j).1| ≤ 4 * Real.pi * (D.pLk l' j).2 + D.E_L * nA * nz) →
      |(-P - (dbeta D i : ℝ) * G l - if i < l then (dbeta D l : ℝ) * G i else 0) - (B.m2 j i l).1| ≤ d) ∧
  -- `res`: `nD`, `nz` the exact far norms
  (∀ j d, B.res j = some d → ∀ P nD nz : ℝ, 0 ≤ nD → nD ≤ D.x_far → 0 ≤ nz → nz ≤ norm_value (D.sz j) D.far →
    |P| ≤ nD * nz → |P| ≤ d)

/-! ### Proofs -/

theorem _sweep_part.contract : _sweep_part.Contract := by
  intro M K k hk
  obtain ⟨_, hf, hk⟩ := Prog.mem_bind.1 hk
  rw [Prog.mem_require] at hf
  rw [Prog.mem_pure] at hk
  have fv : (lit M (K : ℝ)).val = M.rn (K : ℝ) := roundRNVal_val M hf
  by_cases c : (lit M (K : ℝ)).val < (K : ℝ)
  swap
  · rw [if_neg c] at hk; subst hk; exact Or.inr ⟨hf, not_lt.1 c⟩
  rw [if_pos c] at hk
  have eta := etaMin_pos
  have up : (K : ℝ) ≤ M.ru ((lit M (K : ℝ)).val + etaMin / 2) := by
    by_contra h
    rw [not_le] at h
    have h1 := M.ru_ge ((lit M (K : ℝ)).val + etaMin / 2)
    have h2 := M.rn_nearest (K : ℝ) (M.ru ((lit M (K : ℝ)).val + etaMin / 2)) (M.ru_mem _)
    rw [← fv, abs_of_neg (by linarith), abs_of_neg (by linarith)] at h2
    linarith
  unfold next_above roundRUVal at hk
  split_ifs at hk with h1 h2
  · subst hk; exact Or.inr ⟨trivial, up⟩
  · exact Or.inl hk
  · refine absurd ?_ h1
    have lo : -omegaMax ≤ (lit M (K : ℝ)).val := (abs_le.1 (abs_val_le_omegaMax hf)).1
    have le : M.ru ((lit M (K : ℝ)).val + etaMin / 2) ≤ omegaMax :=
      M.ru_least _ _ isFloat64Unbounded_omegaMax (not_lt.1 h2)
    have ge := M.ru_ge ((lit M (K : ℝ)).val + etaMin / 2)
    rw [abs_le]
    exact ⟨by linarith, le⟩

/-- A result exists if the bound is within the range of the doubles. -/
theorem _sweep_part.exists_result (M : ArithModel) (K : ℚ) (h : |(K : ℝ)| ≤ omegaMax) :
    ∃ k, k ∈ _sweep_part M K :=
  Prog.exists_bind (Prog.exists_require (lit_val M h).1) fun _ _ => Prog.exists_pure _

namespace norms_bounds

/-- A written number of `upper_decimal` is not below an exact value of the ball. -/
private lemma upper_ge (M : ArithModel) (a : Arb) (d : ℚ) (h : some d ∈ upper_decimal M a) (x : ℝ)
    (hx : a.Contains x) : x ≤ (d : ℝ) :=
  ((upper_decimal.contract M a _ h).2 d rfl).2.2.1 x hx

private lemma contains_self (x : ℝ) : (⟨x, 0, le_rfl⟩ : Arb).Contains x := by
  change |x - x| ≤ (0 : ℝ); simp

/-- The factor `1 - 1e-14` of line 198. -/
private lemma down_factor (M : ArithModel) :
    (M.sub_rn float64One (lit M (1 / 10 ^ 14))).IsFin →
      0 ≤ (M.sub_rn float64One (lit M (1 / 10 ^ 14))).val ∧
      (M.sub_rn float64One (lit M (1 / 10 ^ 14))).val ≤ 1 - 89 * u := by
  intro h
  have eu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have b : |(1 : ℝ) / 10 ^ 14| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax
  obtain ⟨cf, cv⟩ := lit_val M b
  have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 14 :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -50 by norm_num)) (by norm_num)
  have c1 := rn_ge_of_normal M n
  have c2 := rn_le_of_normal M n
  rw [← cv] at c1 c2
  have d1 : 90 * u ≤ (lit M (1 / 10 ^ 14)).val := le_trans (by rw [eu]; norm_num) c1
  have d2 : (lit M (1 / 10 ^ 14)).val ≤ 91 * u := le_trans c2 (by rw [eu]; norm_num)
  rw [sub_rn_val M h, val_float64One]
  have x0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 - (lit M (1 / 10 ^ 14)).val := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 :=
      le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -1 by norm_num)) (by norm_num)
    have h2 : 91 * u ≤ 1 / 2 := by rw [eu]; norm_num
    linarith
  have x1 : 0 ≤ 1 - (lit M (1 / 10 ^ 14)).val := le_trans (by positivity) x0
  refine ⟨rn_nonneg M x1, (rn_le_of_normal M x0).trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (show 1 - (lit M (1 / 10 ^ 14)).val ≤ 1 - 90 * u by linarith)
    (show (0 : ℝ) ≤ 1 + u by linarith [u_nonneg])
  refine h1.trans ?_
  rw [eu]; norm_num

/-- Lines 197-198: a written `D` above `2^-1020` is not above the exact number. -/
private lemma gradW_le {k nf na nH : ℕ} {ρ cS cF : Type} (D : NormData k nf na ρ cS cF nH) (M : ArithModel) (t : ℚ)
    (h : some t ∈ gradW D M) (big : (2 : ℝ) ^ (-1020 : ℤ) < t) : (t : ℝ) ≤ Y D := by
  obtain ⟨_, _, h⟩ := Prog.mem_bind.1 h
  obtain ⟨w, hw, h⟩ := Prog.mem_bind.1 h
  obtain ⟨y, hy, h⟩ := Prog.mem_bind.1 h
  obtain ⟨f, hf, h⟩ := Prog.mem_bind.1 h
  have eu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hu0 := u_nonneg
  have hyY : y ≤ Y D := le_trans hy.1 (Arb.Contains.lower_le hw)
  set F := M.sub_rn float64One (lit M (1 / 10 ^ 14)) with hF
  set p := M.mul_rn f F with hp
  by_cases pf : p.IsFin
  swap
  · exact absurd (h.2 pf) (by simp)
  obtain ⟨Dv, e, hD⟩ := h.1 pf
  obtain rfl : t = Dv := Option.some.inj e
  have args := mul_rn_isFin_args M pf
  obtain ⟨F0, F1⟩ := down_factor M args.2
  rw [← hF] at F0 F1
  have big0 : (0 : ℝ) < t := lt_trans (by positivity) big
  have hD' := abs_le.1 hD
  have p0 : 0 < p.val := by
    by_contra c
    rw [not_lt] at c
    rw [abs_of_nonpos c] at hD'
    linarith [hD'.2]
  rw [abs_of_pos p0] at hD'
  have tp : (t : ℝ) ≤ (1 + 5 / 10 ^ 18) * p.val := by linarith [hD'.2]
  have half : (2 : ℝ) ^ (-1021 : ℤ) ≤ p.val := by
    have e1 : (2 : ℝ) ^ (-1020 : ℤ) = 2 * (2 : ℝ) ^ (-1021 : ℤ) := by
      rw [show (-1020 : ℤ) = -1021 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have h2 : (t : ℝ) ≤ 2 * p.val := tp.trans (mul_le_mul_of_nonneg_right (by norm_num) p0.le)
    linarith
  have pv : p.val = M.rn (f.val * F.val) := mul_rn_val M pf
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ f.val * F.val := by
    by_contra c
    rw [not_le] at c
    have h1 := rn_le_of_le M (isFloat64Unbounded_zpow (e := -1022) (by norm_num)) c.le
    rw [← pv] at h1
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (-1021 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  have pup : p.val ≤ (1 + u) * (f.val * F.val) := by rw [pv]; exact rn_le_of_normal M normal
  have z0 : (0 : ℝ) < (2 : ℝ) ^ (-1022 : ℤ) := by positivity
  have F1' : F.val ≤ 1 := by linarith
  have f0 : 0 < f.val := by
    by_contra c
    rw [not_lt] at c
    have := mul_nonpos_of_nonpos_of_nonneg c F0
    linarith
  have fbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ f.val := normal.trans (mul_le_of_le_one_right f0.le F1')
  have etasmall : etaMin < (2 : ℝ) ^ (-1022 : ℤ) := by
    unfold etaMin; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have eta0 := etaMin_pos
  have fy := (abs_le.1 (hf args.1).1).2
  have y0 : 0 < y := by
    by_contra c
    rw [not_lt] at c
    rw [abs_of_nonpos c] at fy
    have : max (2 * u * -y) etaMin ≤ -y + etaMin := by
      refine max_le ?_ (by linarith)
      have h1 := mul_le_mul_of_nonneg_right (show 2 * u ≤ 1 by rw [eu]; norm_num) (show 0 ≤ -y by linarith)
      linarith
    linarith
  rw [abs_of_pos y0] at fy
  have ylow : (2 : ℝ) ^ (-1023 : ℤ) ≤ y := by
    have e1 : (2 : ℝ) ^ (-1022 : ℤ) = 2 * (2 : ℝ) ^ (-1023 : ℤ) := by
      rw [show (-1022 : ℤ) = -1023 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have h0 := mul_le_mul_of_nonneg_right (show 2 * u ≤ 1 / 2 by rw [eu]; norm_num) y0.le
    have h1 : max (2 * u * y) etaMin ≤ 1 / 2 * y + etaMin :=
      max_le (by linarith) (by linarith)
    have h2 : etaMin ≤ 1 / 2 * (2 : ℝ) ^ (-1023 : ℤ) := by
      have e2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-1023 : ℤ) = (2 : ℝ) ^ (-1024 : ℤ) := by
        rw [show (-1023 : ℤ) = -1024 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      rw [e2]; unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  have etay : etaMin ≤ 4 * u * y := by
    have h1 : etaMin = 4 * u * (2 : ℝ) ^ (-1023 : ℤ) := by
      unfold etaMin u
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_left ylow (mul_nonneg (by norm_num) hu0)
  have fup : f.val ≤ (1 + 4 * u) * y := by
    have : max (2 * u * y) etaMin ≤ 4 * u * y :=
      max_le (mul_le_mul_of_nonneg_right (by linarith) y0.le) etay
    linarith
  have h1 : f.val * F.val ≤ (1 + 4 * u) * y * (1 - 89 * u) :=
    mul_le_mul fup F1 F0 (mul_nonneg (by linarith) y0.le)
  have h2 := pup.trans (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + u by linarith))
  have h3 := tp.trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 + 5 / 10 ^ 18))
  have h4 : (1 + 5 / 10 ^ 18) * ((1 + u) * ((1 + 4 * u) * y * (1 - 89 * u))) ≤ y := by
    have c : (1 + 5 / 10 ^ 18) * ((1 + u) * ((1 + 4 * u) * (1 - 89 * u))) ≤ (1 : ℝ) := by rw [eu]; norm_num
    have := mul_le_mul_of_nonneg_right c y0.le
    linarith
  exact (h3.trans h4).trans hyY

/-- The exact number of line 196 is not above the two norms of the exact integrals. -/
private lemma Y_le {k nf na nH : ℕ} {ρ cS cF : Type} (D : NormData k nf na ρ cS cF nH) (E0 : 0 ≤ D.E_D)
    (E1 : D.E_D < 1 / 2) (r0 : ∀ i, 0 ≤ D.r i) (I : Fin (k + 1) → ℝ) (I0 : ∀ n, 0 ≤ I n)
    (h0 : (∑ n ∈ D.inner, (D.dlo 0 n : ℝ)) ≤ (1 + D.E_D) * I 0)
    (hi : ∀ i : Fin k, (1 - D.E_D) * I i.succ ≤ ∑ n ∈ D.inner, (D.dhi i.succ n : ℝ)) :
    Y D ≤ Real.sqrt (4 * Real.pi * I 0) - ∑ i, D.r i * Real.sqrt (4 * Real.pi * I i.succ) := by
  have pi0 : (0 : ℝ) ≤ 4 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  have p1 : (0 : ℝ) < 1 + D.E_D := by linarith
  have m1 : (0 : ℝ) < 1 - D.E_D := by linarith
  unfold Y
  refine sub_le_sub ?_ (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (r0 i))
  · rw [div_le_iff₀ (Real.sqrt_pos.2 p1), ← Real.sqrt_mul (mul_nonneg pi0 (I0 0))]
    refine Real.sqrt_le_sqrt ?_
    have h := mul_le_mul_of_nonneg_left (max_le h0 (mul_nonneg p1.le (I0 0))) pi0
    linarith
  · rw [le_div_iff₀ (Real.sqrt_pos.2 m1), ← Real.sqrt_mul (mul_nonneg pi0 (I0 _))]
    refine Real.sqrt_le_sqrt ?_
    have h := mul_le_mul_of_nonneg_left ((hi i).trans (le_max_left _ 0)) pi0
    linarith

/-- Lines 221-222: the written number is not below the `L^3` norm. -/
private lemma gradU_ge {k nf na nH : ℕ} {ρ cS cF : Type} (D : NormData k nf na ρ cS cF nH) (M : ArithModel)
    (i : Fin k) (d : ℚ) (h : some d ∈ gradU_L3 D M i) (few : nH < 4 * 10 ^ 7) (nn : ∀ c i, NonNegOrInf (D.supH c i))
    (T : Fin nH → ℝ) (T0 : ∀ c, 0 ≤ T c) (hT : ∀ c, (D.supH c i).IsFin → T c ≤ 4 * Real.pi * (D.supH c i).val) :
    (∑ c, T c) ^ (1 / 3 : ℝ) ≤ d := by
  obtain ⟨s, hs, h⟩ := Prog.mem_bind.1 h
  obtain ⟨_, vf, h⟩ := Prog.mem_bind.1 h
  obtain ⟨w, hw, h⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_require] at vf
  have upper := upper_ge M w d h _ hw
  refine le_trans ?_ upper
  set F := M.add_rn float64One (lit M (1 / 10 ^ 8)) with hF
  set v := M.mul_rn s F with hv
  have eu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hu0 := u_nonneg
  have args := mul_rn_isFin_args M vf
  have sl := Assume.torch.sum_lower M hs (fun c => nn c i)
  obtain ⟨fin, low⟩ := sl.2 args.1
  have s0 : 0 ≤ s.val := sl.1.2 args.1
  have o0 : ∀ c, 0 ≤ (D.supH c i).val := fun c => (nn c i).2 (fin c)
  set S := ∑ c, (D.supH c i).val with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun c _ => o0 c
  have Flo : 1 + 9 * 10 ^ 7 * u ≤ F.val := by
    have b : |(1 : ℝ) / 10 ^ 8| ≤ omegaMax := by
      rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax
    obtain ⟨cf, cv⟩ := lit_val M b
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 8 :=
      le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -30 by norm_num)) (by norm_num)
    have c1 := rn_ge_of_normal M n
    rw [← cv] at c1
    have c0 : 0 ≤ (lit M (1 / 10 ^ 8)).val := le_trans (by rw [eu]; norm_num) c1
    rw [hF, add_rn_val M args.2, val_float64One]
    have x1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 :=
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-1022 : ℤ) ≤ 0 by norm_num)).trans
        (le_of_eq (zpow_zero _))
    have x0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 + (lit M (1 / 10 ^ 8)).val := x1.trans (by linarith)
    refine le_trans ?_ (rn_ge_of_normal M x0)
    have h1 := mul_le_mul_of_nonneg_left
      (show 1 + (1 - u) * (1 / 10 ^ 8) ≤ 1 + (lit M (1 / 10 ^ 8)).val by linarith)
      (show 0 ≤ 1 - u by rw [eu]; norm_num)
    refine le_trans ?_ h1
    rw [eu]; norm_num
  have F1 : 1 ≤ F.val := le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hu0)) Flo
  have vv : v.val = M.rn (s.val * F.val) := mul_rn_val M vf
  have key : S ≤ v.val := by
    rcases lt_or_ge s.val ((2 : ℝ) ^ (-1022 : ℤ)) with small | big
    · have ex : S = s.val := Assume.torch.sum_small M hs (fun c => nn c i) args.1 small
      rw [ex, vv]
      exact le_rn_of_le M (isFloat64Unbounded_val args.1) (le_mul_of_one_le_right s0 F1)
    · have big' : (2 : ℝ) ^ (-1022 : ℤ) ≤ s.val * F.val := big.trans (le_mul_of_one_le_right s0 F1)
      rw [vv]
      refine le_trans ?_ (rn_ge_of_normal M big')
      have q : 1 - 4 * 10 ^ 7 * u ≤ (1 - u) ^ (nH - 1) := by
        have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by rw [eu]; norm_num) (nH - 1)
        have e : (1 : ℝ) + -u = 1 - u := by ring
        rw [e] at h1
        have h2 : ((nH - 1 : ℕ) : ℝ) ≤ 4 * 10 ^ 7 := by
          have : nH - 1 ≤ 4 * 10 ^ 7 := by omega
          exact_mod_cast this
        have h3 := mul_le_mul_of_nonneg_right h2 hu0
        linarith
      have s1 : (1 - 4 * 10 ^ 7 * u) * S ≤ s.val := (mul_le_mul_of_nonneg_right q S0).trans low
      have c0 : (0 : ℝ) ≤ 1 - 4 * 10 ^ 7 * u := by rw [eu]; norm_num
      have h1 := mul_le_mul s1 Flo (show (0 : ℝ) ≤ 1 + 9 * 10 ^ 7 * u by rw [eu]; norm_num) s0
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by rw [eu]; norm_num)
      refine le_trans ?_ h2
      have c1 : (1 : ℝ) ≤ (1 - u) * ((1 - 4 * 10 ^ 7 * u) * (1 + 9 * 10 ^ 7 * u)) := by rw [eu]; norm_num
      have := mul_le_mul_of_nonneg_right c1 S0
      linarith
  have pi0 : (0 : ℝ) ≤ 4 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun c _ => T0 c) ?_ (by norm_num)
  refine le_trans (Finset.sum_le_sum fun c _ => hT c (fin c)) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left key pi0

private lemma isFin_of_pos {x : Float64Val} (h : 0 < x.val) : x.IsFin := by
  cases x with
  | finite v hv => trivial
  | posInf => exact absurd h (lt_irrefl _)
  | negInf => exact absurd h (lt_irrefl _)
  | nan => exact absurd h (lt_irrefl _)

/-- Lines 200-224: the written number is not below the formula with the exact suprema,
each from any far cell. -/
private lemma far_ge {k nf na nH : ℕ} {ρ cS cF : Type} (D : NormData k nf na ρ cS cF nH) (M : ArithModel)
    (g : Bool) (α β : ℝ) (d : ℚ) (h : some d ∈ far_bound D M g α β) (α0 : 0 < α) (α1 : α ≤ 300) (β0 : 0 ≤ β)
    (β1 : β ≤ 300) (K0 : 0 ≤ D.K) (K1 : D.K ≤ 1) (c : cF) (far : D.farCell c) (ca : Fin 3 → cF)
    (nn : ∀ a, (D.farS g a (ca a)).IsFin ∧ 0 ≤ (D.farS g a (ca a)).val) (v1 : ℝ) (v : Fin 3 → ℝ)
    (h1 : 0 ≤ v1 ∧ (1 + 5 / 10 ^ 10) * v1 ≤ (D.farS1 g c).val + 1 / 10 ^ 130)
    (hv : ∀ a, 0 ≤ v a ∧ (1 + 5 / 10 ^ 10) * v a ≤ (D.farS g a (ca a)).val + 1 / 10 ^ 130)
    (later : d = 0 ∨ 1 / 10 ^ 100 ≤ (d : ℝ)) :
    α * D.K * v1 + β * ∑ a : Fin 3, D.K ^ (a.val + 1) * v a ≤ d := by
  obtain ⟨_, pos, h⟩ := Prog.mem_bind.1 h
  obtain ⟨m1, hm1, h⟩ := Prog.mem_bind.1 h
  obtain ⟨m, hm, h⟩ := Prog.mem_bind.1 h
  obtain ⟨_, fin, h⟩ := Prog.mem_bind.1 h
  obtain ⟨w, hw, h⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_require] at pos fin
  have vle : α * D.K * m1.val + β * ∑ a : Fin 3, D.K ^ (a.val + 1) * (m a).val ≤ d := upper_ge M w d h _ hw
  have s1pos := pos c far
  have s1m : (D.farS1 g c).val ≤ m1.val := (hm1 fin.1 c).2.2 (isFin_of_pos s1pos)
  have sm : ∀ a, (D.farS g a (ca a)).val ≤ (m a).val := fun a =>
    ((Prog.mem_each.1 hm a) (fin.2 a) (ca a)).2.2 (nn a).1
  have m10 : 0 < m1.val := lt_of_lt_of_le s1pos s1m
  have ma0 : ∀ a, 0 ≤ (m a).val := fun a => (nn a).2.trans (sm a)
  have KK : ∀ a : Fin 3, 0 ≤ D.K ^ (a.val + 1) := fun a => pow_nonneg K0 _
  have KK1 : ∀ a : Fin 3, D.K ^ (a.val + 1) ≤ 1 := fun a => pow_le_one₀ K0 K1
  have sum0 : 0 ≤ ∑ a : Fin 3, D.K ^ (a.val + 1) * (m a).val :=
    Finset.sum_nonneg fun a _ => mul_nonneg (KK a) (ma0 a)
  rcases eq_or_lt_of_le K0 with K00 | Kpos
  · simp only [← K00, zero_pow (Nat.add_one_ne_zero _), zero_mul, Finset.sum_const_zero, mul_zero,
      add_zero] at vle ⊢
    exact vle
  have dpos : (0 : ℝ) < d := by
    have h2 : 0 < α * D.K * m1.val := mul_pos (mul_pos α0 Kpos) m10
    have h3 := mul_nonneg β0 sum0
    linarith
  have dbig : 1 / 10 ^ 100 ≤ (d : ℝ) := by
    rcases later with z | b
    · rw [z, Rat.cast_zero] at dpos; exact absurd dpos (lt_irrefl _)
    · exact b
  have aK : 0 ≤ α * D.K := mul_nonneg α0.le K0
  have t1 : (1 + 5 / 10 ^ 10) * (α * D.K * v1) ≤ α * D.K * m1.val + 300 / 10 ^ 130 := by
    have h2 : (1 + 5 / 10 ^ 10) * v1 ≤ m1.val + 1 / 10 ^ 130 := by linarith [h1.2]
    have h3 := mul_le_mul_of_nonneg_left h2 aK
    have h4 : α * D.K ≤ 300 := (mul_le_of_le_one_right α0.le K1).trans α1
    have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 1 / 10 ^ 130 by positivity)
    linarith
  have t2 : (1 + 5 / 10 ^ 10) * (∑ a : Fin 3, D.K ^ (a.val + 1) * v a)
      ≤ (∑ a : Fin 3, D.K ^ (a.val + 1) * (m a).val) + 3 / 10 ^ 130 := by
    have each : ∀ a : Fin 3, (1 + 5 / 10 ^ 10) * (D.K ^ (a.val + 1) * v a)
        ≤ D.K ^ (a.val + 1) * (m a).val + 1 / 10 ^ 130 := by
      intro a
      have h2 : (1 + 5 / 10 ^ 10) * v a ≤ (m a).val + 1 / 10 ^ 130 := by linarith [(hv a).2, sm a]
      have h3 := mul_le_mul_of_nonneg_left h2 (KK a)
      have h5 := mul_le_mul_of_nonneg_right (KK1 a) (show (0 : ℝ) ≤ 1 / 10 ^ 130 by positivity)
      linarith
    have := Finset.sum_le_sum (s := Finset.univ) fun a _ => each a
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    refine this.trans (le_of_eq ?_)
    norm_num
  have t3 := mul_le_mul_of_nonneg_left t2 β0
  have t4 : β * (3 / 10 ^ 130) ≤ 900 / 10 ^ 130 :=
    (mul_le_mul_of_nonneg_right β1 (by positivity)).trans (le_of_eq (by ring))
  have loss : (300 : ℝ) / 10 ^ 130 + 900 / 10 ^ 130 ≤ 5 / 10 ^ 10 * (d : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left dbig (by positivity : (0 : ℝ) ≤ 5 / 10 ^ 10))
    norm_num
  have all : (1 + 5 / 10 ^ 10) * (α * D.K * v1 + β * ∑ a : Fin 3, D.K ^ (a.val + 1) * v a)
      ≤ (1 + 5 / 10 ^ 10) * (d : ℝ) := by linarith
  exact le_of_mul_le_mul_left all (by positivity)

/-- One pairing: the written ball contains the exact pairing. -/
private lemma pairing_ball (M : ArithModel) (P : ℚ × ℚ) (E nF nz : ℝ) (m d : ℚ)
    (h : (m, some d) ∈ pairing M P E nF nz) (E0 : 0 ≤ E) (x nF' nz' : ℝ) (F0 : 0 ≤ nF') (F1 : nF' ≤ nF)
    (z0 : 0 ≤ nz') (z1 : nz' ≤ nz) (hx : |x - 4 * Real.pi * P.1| ≤ 4 * Real.pi * P.2 + E * nF' * nz') :
    |x - m| ≤ d := by
  obtain ⟨value, hv, h⟩ := Prog.mem_bind.1 h
  obtain ⟨extra, he, h⟩ := Prog.mem_bind.1 h
  refine midpoint_and_radius.contract M value extra m d h x _ _ hv he (hx.trans (add_le_add le_rfl ?_))
  exact mul_le_mul (mul_le_mul_of_nonneg_left F1 E0) z1 z0 (mul_nonneg E0 (F0.trans F1))

/-- Lines 242-259: the written ball for the quadratic term. -/
private lemma second_ball {k nf na nH : ℕ} {ρ cS cF : Type} (D : NormData k nf na ρ cS cF nH) (M : ArithModel)
    (E0 : 0 ≤ D.E_Q) (L0' : 0 ≤ D.E_L) (fp : D.four_pi.Contains (4 * Real.pi)) (few : D.inner.card < 400000)
    (I : ρ → Fin k → Fin k → ℝ)
    (matrices : ∀ n ∈ D.inner, ∀ Bn, D.by_ring n = some Bn → ∀ i l, (Bn i l).IsFin ∧ 0 ≤ (Bn i l).val)
    (covers : ∀ n ∈ D.inner, ∀ Bn, D.by_ring n = some Bn → ∀ i l,
      (1 - 7 * 10 ^ 7 * u) * I n i l - 1 / 10 ^ 290 ≤ (Bn i l).val)
    (j : Fin na) (i l : Fin k) (m d : ℚ) (h : (m, some d) ∈ second_order D M j i l)
    (P nz N : ℝ) (G : Fin k → ℝ) (z0 : 0 ≤ nz) (z1 : nz ≤ norm_value (D.sz j) D.inner) (N0 : 0 ≤ N)
    (N1 : N ≤ quadratic_bound I D.inner.toList i l)
    (inrows : j ∈ D.rows → |P - (quad_part D j i l 0).1| ≤
        4 * Real.pi * (((D.pQ i l (D.rows.idxOf j)).2 : ℝ)
          + if i < l then ((D.pQ l i (D.rows.idxOf j)).2 : ℝ) else 0) + D.E_Q * N * nz)
    (outrows : j ∉ D.rows → |P| ≤ N * nz)
    (lin : D.d_beta ≠ none → ∀ l', ∃ nA : ℝ, 0 ≤ nA ∧ nA ≤ norm_value (D.sA1 l') D.inner ∧
        |G l' - 4 * Real.pi * (D.pLk l' j).1| ≤ 4 * Real.pi * (D.pLk l' j).2 + D.E_L * nA * nz) :
    |(-P - (dbeta D i : ℝ) * G l - if i < l then (dbeta D l : ℝ) * G i else 0) - m| ≤ d := by
  obtain ⟨zone, hz, h0⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_any] at hz
  obtain ⟨r, hr, h1⟩ := Prog.mem_bind.1 h0
  obtain ⟨_, rs, h2⟩ := Prog.mem_bind.1 h1
  rw [Prog.mem_require] at rs
  obtain ⟨value, hv, h3⟩ := Prog.mem_bind.1 h2
  obtain ⟨extra, he, h4⟩ := Prog.mem_bind.1 h3
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 rs
  simp only [Option.getD_some] at hv he
  have qc0 := (_quadratic_factory.contract M D.by_ring D.four_pi fp I zone
    (by rw [hz.length_eq, Finset.length_toList]; exact few)
    (fun n hn => matrices n (Finset.mem_toList.1 (hz.mem_iff.1 hn)))
    (fun n hn => covers n (Finset.mem_toList.1 (hz.mem_iff.1 hn)))
    i l _ hr q rfl).1
  have eq_order : quadratic_bound I zone i l = quadratic_bound I D.inner.toList i l := by
    simp only [quadratic_bound, (hz.map fun n => I n i l).sum_eq, (hz.map fun n => I n l i).sum_eq]
  have qc := eq_order.symm.le.trans qc0
  set qv := q.mid + q.rad with hqv
  have Nq : N ≤ qv := N1.trans qc
  have quad : |P - (quad_part D j i l qv).1| ≤ (quad_part D j i l qv).2 := by
    have nq : N * nz ≤ qv * norm_value (D.sz j) D.inner := mul_le_mul Nq z1 z0 (N0.trans Nq)
    by_cases c : j ∈ D.rows
    · have e1 : (quad_part D j i l qv).1 = (quad_part D j i l 0).1 := by simp only [quad_part, if_pos c]
      have e2 : (quad_part D j i l qv).2 = 4 * Real.pi * (((D.pQ i l (D.rows.idxOf j)).2 : ℝ)
          + if i < l then ((D.pQ l i (D.rows.idxOf j)).2 : ℝ) else 0) + D.E_Q * qv * norm_value (D.sz j) D.inner := by
        simp only [quad_part, if_pos c]
      rw [e1, e2]
      refine (inrows c).trans (add_le_add le_rfl ?_)
      have h2 := mul_le_mul_of_nonneg_left nq E0
      linarith
    · have e : quad_part D j i l qv = (0, qv * norm_value (D.sz j) D.inner) := by simp only [quad_part, if_neg c]
      rw [e]
      simpa using (outrows c).trans nq
  have linb : ∀ i' l' : Fin k, |(dbeta D i' : ℝ) * G l' - (dbeta D i' : ℝ) * (kappa_gradient D l' j).1|
      ≤ |(dbeta D i' : ℝ)| * (kappa_gradient D l' j).2 := by
    intro i' l'
    rw [← mul_sub, abs_mul]
    by_cases c : D.d_beta = none
    · have z : (dbeta D i' : ℝ) = 0 := by simp [dbeta, c]
      rw [z, abs_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    obtain ⟨nA, A0, A1, hA⟩ := lin c l'
    obtain ⟨db, hdb⟩ := Option.ne_none_iff_exists'.1 c
    unfold kappa_gradient
    rw [hdb]
    refine hA.trans (add_le_add le_rfl ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left A1 L0') z1 z0 (mul_nonneg L0' (A0.trans A1))
  refine midpoint_and_radius.contract M value extra m d h4 _ _ _ hv he ?_
  have l1 := linb i l
  have l2 : |(if i < l then (dbeta D l : ℝ) * G i else 0)
        - (if i < l then (dbeta D l : ℝ) * (kappa_gradient D i j).1 else 0)|
      ≤ if i < l then |(dbeta D l : ℝ)| * (kappa_gradient D i j).2 else 0 := by
    split_ifs
    · exact linb l i
    · simp
  have a1 := abs_le.1 quad
  have a2 := abs_le.1 l1
  have a3 := abs_le.1 l2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end norms_bounds

open norms_bounds in
theorem norms_bounds.contract : norms_bounds.Contract := by
  intro k nf na nH ρ cS cF M D B hB
  unfold defect.defect.norms_bounds at hB
  obtain ⟨g, hg, hB⟩ := Prog.mem_bind.1 hB
  obtain ⟨U, hU, hB⟩ := Prog.mem_bind.1 hB
  obtain ⟨G, hG, hB⟩ := Prog.mem_bind.1 hB
  obtain ⟨fs, hfs, hB⟩ := Prog.mem_bind.1 hB
  obtain ⟨fg, hfg, hB⟩ := Prog.mem_bind.1 hB
  obtain ⟨F0, hF0, hB⟩ := Prog.mem_bind.1 hB
  obtain ⟨Fe, hFe, hB⟩ := Prog.mem_bind.1 hB
  obtain ⟨b, hb, hB⟩ := Prog.mem_bind.1 hB
  obtain ⟨m2, hm2, hB⟩ := Prog.mem_bind.1 hB
  obtain ⟨rs, hrs, hB⟩ := Prog.mem_bind.1 hB
  rw [Prog.mem_pure] at hB
  subst hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E0 r0 t ht big I I0 h0 hi
    have ht' : g = some t := ht
    subst ht'
    have E1 : D.E_D < 1 / 2 := by
      obtain ⟨_, E1, _⟩ := Prog.mem_bind.1 hg
      exact E1
    have le := (gradW_le D M t hg big).trans (Y_le D E0 E1 r0 I I0 h0 hi)
    refine ⟨le, fun V _ _ f hf q hq => le.trans ?_⟩
    have s : ‖∑ i, q i • f i.succ‖ ≤ ∑ i, D.r i * Real.sqrt (4 * Real.pi * I i.succ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, hf]
      exact mul_le_mul_of_nonneg_right (hq i) (Real.sqrt_nonneg _)
    have t := norm_sub_norm_le (f 0) (-(∑ i, q i • f i.succ))
    rw [norm_neg, sub_neg_eq_add, hf 0] at t
    linarith
  · intro i d hd c
    have h := Prog.mem_each.1 hU i
    obtain ⟨m, hm, h⟩ := Prog.mem_bind.1 h
    obtain ⟨_, mf, h⟩ := Prog.mem_bind.1 h
    rw [Prog.mem_require] at mf
    have hd' : U i = some d := hd
    rw [hd'] at h
    have md : m.val ≤ (d : ℝ) := upper_ge M _ d h _ (contains_self _)
    obtain ⟨a1, a2, a3⟩ := hm mf c
    exact ⟨a1, a2, fun f w hw => hw.trans ((a3 f).trans md)⟩
  · intro few nn i d hd T T0 hT
    have h := Prog.mem_each.1 hG i
    have hd' : G i = some d := hd
    rw [hd'] at h
    exact gradU_ge D M i d h few nn T T0 hT
  · intro K0 K1 Rm nn v1 v h1 hv
    have R0 : 0 < R_m D := lt_of_lt_of_le (by norm_num) Rm
    have inv : 1 / R_m D ≤ 100 := by rw [div_le_iff₀ R0]; linarith
    have inv0 : 0 < 1 / R_m D := one_div_pos.2 R0
    have e1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    refine ⟨fun d hd later c far R κ x R1 hκ hx => ?_, fun d hd later c ca far fara => ?_⟩
    · have hd' : fs = some d := hd
      rw [hd'] at hfs
      have α0 : 0 < 1 / (Real.exp 1 * R_m D) := one_div_pos.2 (mul_pos (Real.exp_pos 1) R0)
      have α1 : 1 / (Real.exp 1 * R_m D) ≤ 300 := by
        have h2 : 1 / (Real.exp 1 * R_m D) ≤ 1 / R_m D :=
          one_div_le_one_div_of_le R0 (le_mul_of_one_le_left R0.le e1)
        linarith
      have main := far_ge D M false _ _ d hfs α0 α1 inv0.le (inv.trans (by norm_num)) K0 K1 c far (fun _ => c)
        (fun a => nn false a c far) (v1 false c) (fun a => v false a c) (h1 false c far) (fun a => hv false a c far)
        later
      refine hx.trans (le_trans ?_ main)
      set S := ∑ a : Fin 3, D.K ^ (a.val + 1) * v false a c with hS
      have Rpos : 0 < R := lt_of_lt_of_le one_pos R1
      have v10 := (h1 false c far).1
      have sumle : (∑ a : Fin 3, |κ| ^ (a.val + 1) * v false a c) ≤ S :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hκ _) (hv false a c far).1
      have S0 : 0 ≤ S := Finset.sum_nonneg fun a _ => mul_nonneg (pow_nonneg K0 _) (hv false a c far).1
      have lg : Real.log R ≤ R / Real.exp 1 := by
        have h2 := Real.log_le_sub_one_of_pos (div_pos Rpos (Real.exp_pos 1))
        rw [Real.log_div Rpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h2
        linarith
      have lg0 : 0 ≤ Real.log R := Real.log_nonneg R1
      have t2 : |κ| * v1 false c * Real.log R ≤ D.K * v1 false c * (R / Real.exp 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hκ v10) lg lg0 (mul_nonneg K0 v10)
      have t1 : (∑ a : Fin 3, |κ| ^ (a.val + 1) * v false a c) ≤ S * R := sumle.trans (le_mul_of_one_le_right S0 R1)
      rw [div_le_iff₀ (mul_pos Rpos R0)]
      refine (add_le_add t1 t2).trans (le_of_eq ?_)
      field_simp
      ring
    · have hd' : fg = some d := hd
      rw [hd'] at hfg
      have p0 : 0 < (4 * Real.pi) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _
      have p3 : (4 * Real.pi) ^ (1 / 3 : ℝ) ≤ 3 := by
        have h2 : (4 * Real.pi) ^ (1 / 3 : ℝ) ≤ (27 : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg (by norm_num) Real.pi_pos.le) (by linarith [Real.pi_le_four])
            (by norm_num)
        have h3 : (27 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
          rw [show (27 : ℝ) = 3 ^ ((3 : ℕ) : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        rw [h3] at h2; exact h2
      have c1 : 0 < (6 / 81 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      have c11 : (6 / 81 : ℝ) ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
      have c2 : 0 < (1 / 3 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      have c21 : (1 / 3 : ℝ) ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
      set p := (4 * Real.pi) ^ (1 / 3 : ℝ) with hp
      have q0 : 0 < p / R_m D := div_pos p0 R0
      have q1 : p / R_m D ≤ 300 := by rw [div_le_iff₀ R0]; linarith
      have main := far_ge D M true _ _ d hfg (mul_pos q0 c1)
        ((mul_le_of_le_one_right q0.le c11).trans q1) (mul_nonneg q0.le c2.le)
        ((mul_le_of_le_one_right q0.le c21).trans q1) K0 K1 c far ca (fun a => nn true a (ca a) (fara a))
        (v1 true c) (fun a => v true a (ca a)) (h1 true c far) (fun a => hv true a (ca a) (fara a)) later
      refine le_trans (le_of_eq ?_) main
      ring
  · refine ⟨fun E0 j d hd P nF nz a1 a2 a3 a4 a5 => ?_, fun E0 j i d hd P nF nz a1 a2 a3 a4 a5 => ?_,
      fun E0 j l d hd P nF nz a1 a2 a3 a4 a5 => ?_⟩
    · have h := Prog.mem_each.1 hF0 j
      have e : F0 j = ((F0 j).1, some d) := Prod.ext rfl hd
      rw [e] at h
      exact pairing_ball M _ _ _ _ _ _ h E0 P nF nz a1 a2 a3 a4 a5
    · have h := Prog.mem_each.1 (Prog.mem_each.1 hFe j) i
      have e : Fe j i = ((Fe j i).1, some d) := Prod.ext rfl hd
      rw [e] at h
      exact pairing_ball M _ _ _ _ _ _ h E0 P nF nz a1 a2 a3 a4 a5
    · have h := Prog.mem_each.1 (Prog.mem_each.1 hb j) l
      have e : b j l = ((b j l).1, some d) := Prod.ext rfl hd
      rw [e] at h
      exact pairing_ball M _ _ _ _ _ _ h E0 P nF nz a1 a2 a3 a4 a5
  · intro E0 EL fp few I matrices covers j i l d hd P nz N G z0 z1 N0 N1 inrows outrows lin
    have h := Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 hm2 j) i) l
    have e : m2 j i l = ((m2 j i l).1, some d) := Prod.ext rfl hd
    rw [e] at h
    exact second_ball D M E0 EL fp few I matrices covers j i l _ d h P nz N G z0 z1 N0 N1 inrows outrows lin
  · intro j d hd P nD nz a1 a2 a3 a4 a5
    have h := Prog.mem_each.1 hrs j
    obtain ⟨w, hw, h⟩ := Prog.mem_bind.1 h
    have hd' : rs j = some d := hd
    rw [hd'] at h
    refine a5.trans (le_trans ?_ (upper_ge M w d h _ hw))
    exact mul_le_mul a2 a4 a3 (a1.trans a2)

/-! ### A result exists -/

/-- Data without tangents, forces, cells and rings, with one adjoint whose numbers are all zero. -/
noncomputable def trivialData : NormData 0 0 1 Empty Empty Empty 0 where
  inner := ∅
  far := ∅
  every := ∅
  E_D := 0
  E_C := 0
  E_T := 0
  E_L := 0
  E_Q := 0
  r := fun i => i.elim0
  d_beta := none
  K := 0
  dlo := fun _ n => n.elim
  dhi := fun _ n => n.elim
  sF0 := fun n => n.elim
  sF := fun i => i.elim0
  sA1 := fun i => i.elim0
  sb := fun i => i.elim0
  sz := fun _ n => n.elim
  pC := fun _ => (0, 0)
  pT := fun i => i.elim0
  pLb := fun i => i.elim0
  pLk := fun i => i.elim0
  pQ := fun i => i.elim0
  rows := []
  by_ring := fun n => n.elim
  four_pi := ⟨0, 0, le_rfl⟩
  x_far := 0
  supS := fun c => c.elim
  supH := fun c => c.elim0
  farS1 := fun _ c => c.elim
  farS := fun _ _ c => c.elim
  farCell := fun c => c.elim
  L0 := 1
  t_m := 1 / 2

open norms_bounds in
/-- The model of `norms_bounds` has a result for `trivialData`. For general data no existence is proved. -/
theorem norms_bounds.exists_result_trivial (M : ArithModel) :
    ∃ B, B ∈ defect.defect.norms_bounds M trivialData := by
  have ball : ∀ x : ℝ, ∃ w, w ∈ Arb.of x := fun x => ⟨⟨x, 0, le_rfl⟩, contains_self x⟩
  have ud : ∀ x : ℝ, 0 ≤ x → ∃ r, r ∈ (Arb.of x >>= fun w => upper_decimal M w) := fun x hx =>
    Prog.exists_bind (ball x) fun w hw =>
      upper_decimal.exists_result M w (hx.trans (Arb.Contains.le_upper (a := w) (x := x) hw))
  have pair : ∀ (P : ℚ × ℚ) (E nF nz : ℝ), 0 ≤ 4 * Real.pi * (P.2 : ℝ) + E * nF * nz →
      ∃ r, r ∈ pairing M P E nF nz := by
    intro P E nF nz h
    unfold pairing
    refine Prog.exists_bind (ball _) fun value _ => Prog.exists_bind (ball _) fun extra he => ?_
    have hc : extra.Contains (4 * Real.pi * (P.2 : ℝ) + E * nF * nz) := he
    exact midpoint_and_radius.exists_result M value extra (h.trans hc.le_upper)
  have gw : ∃ r, r ∈ gradW trivialData M := by
    unfold gradW
    refine Prog.exists_bind (Prog.exists_require (show (0 : ℝ) < 1 / 2 by norm_num)) fun _ _ => ?_
    refine Prog.exists_bind (ball _) fun w _ => ?_
    have low : ∃ y, y ∈ lower_end w := by
      refine ⟨w.mid - w.rad, ?_⟩
      unfold lower_end
      exact Prog.mem_any.2 ⟨le_rfl, sub_le_self _ (mul_nonneg (zpow_nonneg zero_le_two _) (abs_nonneg _))⟩
    exact Prog.exists_bind low fun y _ =>
      Prog.exists_bind (float_of.exists_result y) fun f _ => format17e.exists_result _
  have far : ∀ (g : Bool) (α β : ℝ), ∃ r, r ∈ far_bound trivialData M g α β := by
    intro g α β
    have mz : ∀ x : Empty → Float64Val, float64Zero ∈ np_max x := fun x => by
      unfold np_max
      exact Prog.mem_any.2 fun _ c => c.elim
    obtain ⟨r, hr⟩ := ud (α * trivialData.K * float64Zero.val
        + β * ∑ a : Fin 3, trivialData.K ^ (a.val + 1) * float64Zero.val)
      (by simp [trivialData, float64Zero, Float64Val.val])
    refine ⟨r, ?_⟩
    unfold far_bound
    refine Prog.mem_bind.2 ⟨(), Prog.mem_require.2 (fun c => c.elim), ?_⟩
    refine Prog.mem_bind.2 ⟨float64Zero, mz _, ?_⟩
    refine Prog.mem_bind.2 ⟨fun _ => float64Zero, Prog.mem_each.2 (fun _ => mz _), ?_⟩
    exact Prog.mem_bind.2 ⟨(), Prog.mem_require.2 ⟨trivial, fun _ => trivial⟩, hr⟩
  unfold defect.defect.norms_bounds
  refine Prog.exists_bind gw fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun i => i.elim0) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun i => i.elim0) fun _ _ => ?_
  refine Prog.exists_bind (far false _ _) fun _ _ => ?_
  refine Prog.exists_bind (far true _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun j => pair _ _ _ _ (by simp [trivialData])) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun j => Prog.exists_each fun i => i.elim0) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun j => Prog.exists_each fun i => i.elim0) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun j => Prog.exists_each fun i => i.elim0) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun j => ?_) fun _ _ => Prog.exists_pure _
  unfold res
  exact ud _ (by simp [trivialData])

end defect.defect
