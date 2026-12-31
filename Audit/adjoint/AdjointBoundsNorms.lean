import Audit.adjoint.AdjointBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# `adjoint/adjoint_defect.py`: `dual_norm_bounds`

Page: `adjoint_defect.md`, lines 662-685, conclusions 1 and 2 of the section. Conclusion 3 (what `Delta_j` bounds)
is mathematics without rounding and has no Lean. A helper file beside `adjoint_defect.lean`.

This file: the program and the statement `dual_norm_bounds.Contract`. The proof is the theorem
`dual_norm_bounds.contract` in `AdjointBoundsNormsProof.lean`; its steps are in `AdjointBoundsNormsSteps.lean` and
`AdjointBoundsNormsParts.lean`.

Not in Lean: the test `cover` (line 664). Here the cells of the 16 parts are just indexed by (part, cell), which is
what `cover` gives.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open scoped Classical

/-! ## `dual_norm_bounds`, lines 662-685 -/

/-- Python's `sum` of doubles `>= 0` (`Assumptions.md`, section 8, L10): relative error at most `u + n^2 u^2`. -/
def python_sum {n : ℕ} (x : Fin n → Float64Val) : Prog Float64Val := Prog.any fun r => NonNegOrInf r ∧
  (r.IsFin → (∀ i, (x i).IsFin) ∧ |r.val - ∑ i, (x i).val| ≤ (u + (n : ℝ) ^ 2 * u ^ 2) * ∑ i, (x i).val)

/-- `math.hypot` (`Assumptions.md`, section 8, L10): below 1 ulp, so at most `2 u`, and at most `eta` below the
normal range. -/
def math_hypot (a b : Float64Val) : Prog Float64Val := Prog.any fun r => NonNegOrInf r ∧
  (r.IsFin → a.IsFin ∧ b.IsFin ∧
    |r.val - Real.sqrt (a.val ^ 2 + b.val ^ 2)| ≤ 2 * u * Real.sqrt (a.val ^ 2 + b.val ^ 2) + etaMin)

private lemma posInf_nonneg : NonNegOrInf (.posInf : Float64Val) := ⟨by simp, fun h => h.elim⟩

theorem python_sum.exists_result {n : ℕ} (x : Fin n → Float64Val) : ∃ r, r ∈ python_sum x :=
  ⟨.posInf, posInf_nonneg, fun h => h.elim⟩

theorem math_hypot.exists_result (a b : Float64Val) : ∃ r, r ∈ math_hypot a b :=
  ⟨.posInf, posInf_nonneg, fun h => h.elim⟩

namespace dual_norm_bounds

/-- Line 669, the sum `S` of the arrays of all parts: rounded additions from 0 in the order of the parts. -/
noncomputable def total (M : ArithModel) {k : ℕ} (parts : List (Fin k → Fin 10 → Float64Val)) (j : Fin k)
    (col : Fin 10) : Float64Val :=
  parts.foldl (fun t P => M.add_rn t (P j col)) float64Zero

/-- Line 671: `N = sqrt(4 pi S (1 + 1e-6))`. -/
noncomputable def norm (M : ArithModel) (S : Float64Val) : Float64Val :=
  M.sqrt_rn (M.mul_rn (M.mul_rn (M.mul_rn (lit M 4) (lit M Real.pi)) S)
    (M.add_rn (lit M 1) (lit M (1 / 10 ^ 6))))

/-- Lines 674-675. `w` is `float(w0)`. The columns: THETA 0, PHI 1, FLUX 2, REMAINDER 3, ROUNDING 4. -/
noncomputable def base (M : ArithModel) (w : Float64Val) (N : Fin 10 → Float64Val) : Float64Val :=
  let lin := M.add_rn (M.add_rn (M.add_rn (M.mul_rn w (N 1)) (N 2)) (N 3)) (N 4)
  M.mul_rn (M.sqrt_rn (M.add_rn (M.mul_rn (N 0) (N 0)) (M.div_rn (M.mul_rn lin lin) w))) (prepare.UP M)

/-- Line 683. GROWTH 5, VALUE 6. -/
noncomputable def box (M : ArithModel) (w spread shift grad : Float64Val) (N : Fin 10 → Float64Val) : Float64Val :=
  M.div_rn (M.add_rn (M.mul_rn spread (M.add_rn (N 6) grad)) (M.mul_rn shift (N 5))) (M.sqrt_rn w)

/-- What the function returns: for each adjoint `delta`, `base_state`, `box`, and the array `N`. -/
structure Out (k : ℕ) where
  delta : Fin k → Float64Val
  base_state : Fin k → Float64Val
  box : Fin k → Float64Val
  N : Fin k → Fin 10 → Float64Val

end dual_norm_bounds

open dual_norm_bounds in
/-- Lines 664-685 after the test `cover`. `parts` are the arrays `S` of the parts; `w0`, `radius`, `rho`, `dbeta`
are the exact fractions of `D`, `m` is `D['m']`, `nsharp` is `n_sharp`. GRADIENT 7, SHARP 8, SHARP_ROUNDING 9.
`min(a, b)` of Python is `b` if `b < a` and `a` otherwise. -/
noncomputable def dual_norm_bounds (M : ArithModel) {k d : ℕ} (parts : List (Fin k → Fin 10 → Float64Val))
    (w0 m : ℝ) (nsharp : ℕ) (radius rho dbeta : Fin d → ℝ) : Prog (dual_norm_bounds.Out k) := do
  Prog.require (∀ P ∈ parts, ∀ j col, (P j col).IsFin ∧ 0 ≤ (P j col).val)
  let N := fun j col => norm M (total M parts j col)
  Prog.require (|M.rn w0| ≤ omegaMax)
  let w := lit M w0
  Prog.require (∀ i, |M.rn (radius i ^ 2 / rho i)| ≤ omegaMax)
  let s ← python_sum fun i => lit M (radius i ^ 2 / rho i)
  let spread := M.sqrt_rn s
  Prog.require (∀ i, |M.rn (dbeta i * radius i)| ≤ omegaMax)
  let t ← python_sum fun i => (lit M (dbeta i * radius i)).abs
  let shift := M.div_rn t float64Two
  let grad ← Prog.each fun j : Fin k =>
    let g0 := M.mul_rn float64Two (N j 7)
    (if j.val < nsharp then do
      let h ← math_hypot (M.add_rn (N j 8) (N j 9)) (M.div_rn (N j 7) (lit M (m - 1 / 2)))
      pure (if Float64Val.lt h g0 then h else g0)
    else pure g0 : Prog Float64Val)
  pure
    { delta := fun j => M.mul_rn (M.add_rn (base M w (N j)) (box M w spread shift (grad j) (N j))) (prepare.UP M)
      base_state := fun j => base M w (N j)
      box := fun j => box M w spread shift (grad j) (N j)
      N := N }

/-- A call that passes its tests has a result. -/
theorem dual_norm_bounds.exists_result (M : ArithModel) {k d : ℕ} {parts : List (Fin k → Fin 10 → Float64Val)}
    {w0 m : ℝ} {nsharp : ℕ} {radius rho dbeta : Fin d → ℝ}
    (finite : ∀ P ∈ parts, ∀ j col, (P j col).IsFin ∧ 0 ≤ (P j col).val) (hw : |M.rn w0| ≤ omegaMax)
    (hr : ∀ i, |M.rn (radius i ^ 2 / rho i)| ≤ omegaMax) (hb : ∀ i, |M.rn (dbeta i * radius i)| ≤ omegaMax) :
    ∃ out, out ∈ dual_norm_bounds M parts w0 m nsharp radius rho dbeta := by
  unfold dual_norm_bounds
  refine Prog.exists_bind (Prog.exists_require finite) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_require hw) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_require hr) fun _ _ => ?_
  refine Prog.exists_bind (python_sum.exists_result _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_require hb) fun _ _ => ?_
  refine Prog.exists_bind (python_sum.exists_result _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun j => ?_) fun _ _ => Prog.exists_pure _
  split_ifs
  · exact Prog.exists_bind (math_hypot.exists_result _ _) fun _ _ => Prog.exists_pure _
  · exact Prog.exists_pure _

/-! ### The exact quantities -/

/-- The arrays `S` of the 16 parts, made by `evaluate` from what `cell_bounds` gave for the cells of the part. -/
noncomputable def partSums (M : ArithModel) {k : ℕ} (n : Fin 16 → ℕ)
    (S1 : (p : Fin 16) → Fin (n p) → Fin k → Fin 10 → Float64Val) : List (Fin k → Fin 10 → Float64Val) :=
  List.ofFn fun p j col =>
    evaluate M (List.ofFn fun c => fun x : Fin k × Fin 10 => S1 p c x.1 x.2) (j, col)

/-- `(4 pi E)^(1/2)` for the sum `E` over all cells of the grid. -/
noncomputable def exactNorm {k : ℕ} (n : Fin 16 → ℕ) (E : (p : Fin 16) → Fin (n p) → Fin k → Fin 10 → ℝ)
    (j : Fin k) (col : Fin 10) : ℝ := Real.sqrt (4 * Real.pi * ∑ p, ∑ c, E p c j col)

/-- The third number of `Delta_j`: `g = 2 G`, and for `j < n_sharp` the smaller of this and
`(S_j^2 + G^2/(m - 1/2)^2)^(1/2)`. -/
noncomputable def gExact (sharp : Prop) [Decidable sharp] (G S m : ℝ) : ℝ :=
  if sharp then min (2 * G) (Real.sqrt (S ^ 2 + (G / (m - 1 / 2)) ^ 2)) else 2 * G

/-- `Delta_j` of the page. `Q`, `S` are the sums of the two parts (REMAINDER and ROUNDING; SHARP and
SHARP_ROUNDING), `rs` is `(sum r_i^2 / rho_i)^(1/2)`, `Z` is `sum |dbeta_i| r_i`. -/
noncomputable def Delta (w0 T P F Q Gam V g rs Z : ℝ) : ℝ :=
  Real.sqrt (T ^ 2 + (w0 * P + F + Q) ^ 2 / w0) + (rs * (V + g) + Z / 2 * Gam) / Real.sqrt w0

/-- Assumed: the numbers `S1` of `cell_bounds` bound the exact quantities `E` of its cells (its "E ≲ S"); at most
`10^5` cells.
1. Each `N` is a number `>= 0` or `+inf`. Each finite `N` is not below `(4 pi E)^(1/2) - 1.2e-35`.
The page's conclusion 2 also says what `base_state`, `box` and the array `base` are: the computed first and second
term. Here they are so by definition (`Out`), and nothing is proved about them alone.
2. With the sizes of the data: each finite `delta` is not below `Delta_j - 1e-31`.
The limits `1e-12 <= r_i` and `rho_i <= 1` are the data check `defect/ranges.py:255-257` (`check_adjoint_parameters`).
Without a lower limit for `r_i^2 / rho_i` part 2 is false: `float(r_i^2 / rho_i)` can round to 0.
Not in Lean: for the columns REMAINDER, ROUNDING and SHARP, SHARP_ROUNDING, `E` stands for the squared lengths of the
two vectors of the page. That the sum of the two norms bounds `Q` (and `S_j`), by Minkowski over nodes and cells, is
mathematics. `Delta` grows with `Q` and `S_j`, so part 2 then holds with the exact `Q` and `S_j`. -/
def dual_norm_bounds.Contract : Prop :=
  ∀ (M : ArithModel) (k d : ℕ) (n : Fin 16 → ℕ)
    (S1 : (p : Fin 16) → Fin (n p) → Fin k → Fin 10 → Float64Val)
    (E : (p : Fin 16) → Fin (n p) → Fin k → Fin 10 → ℝ) (w0 m : ℝ) (nsharp : ℕ) (radius rho dbeta : Fin d → ℝ),
    (∀ p c j col, 0 ≤ E p c j col) →
    (∀ p c j col, NonNegOrInf (S1 p c j col) ∧ ((S1 p c j col).IsFin →
      Real.sqrt (E p c j col) ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * (S1 p c j col).val) + 1 / 10 ^ 38)) →
    ∑ p, n p ≤ 10 ^ 5 →
    ∀ out ∈ dual_norm_bounds M (partSums M n S1) w0 m nsharp radius rho dbeta,
      (∀ j col, NonNegOrInf (out.N j col) ∧ out.N j col ≠ .nan) ∧
      (∀ j col, (out.N j col).IsFin → exactNorm n E j col ≤ (out.N j col).val + 12 / 10 ^ 36) ∧
      (w0 = 39 / 50 → 3 ≤ m → m ≤ 10 ^ 6 → d ≤ 1000 → (∀ i, 0 < rho i ∧ rho i ≤ 1) →
        (∀ i, 1 / 10 ^ 12 ≤ radius i) → (∀ i, radius i ^ 2 ≤ 1000 * rho i) → ∑ i, |dbeta i * radius i| ≤ 49 →
        ∀ j, (out.delta j).IsFin →
          Delta w0 (exactNorm n E j 0) (exactNorm n E j 1) (exactNorm n E j 2)
              (exactNorm n E j 3 + exactNorm n E j 4) (exactNorm n E j 5) (exactNorm n E j 6)
              (gExact (j.val < nsharp) (exactNorm n E j 7) (exactNorm n E j 8 + exactNorm n E j 9) m)
              (Real.sqrt (∑ i, radius i ^ 2 / rho i)) (∑ i, |dbeta i * radius i|)
            ≤ (out.delta j).val + 1 / 10 ^ 31)

/-- The hypotheses can hold together: no cell value, one direction with `r = rho = 1`, `m = 3`; and the call has a
result. -/
example (M : ArithModel) :
    (∀ (p : Fin 16) (c : Fin 1) (j : Fin 1) (col : Fin 10), NonNegOrInf float64Zero ∧ (float64Zero.IsFin →
      Real.sqrt 0 ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * float64Zero.val) + 1 / 10 ^ 38)) ∧
    (∑ _p : Fin 16, 1) ≤ 10 ^ 5 ∧ (∑ _i : Fin 1, |(0 : ℝ) * 1|) ≤ 49 ∧
    ((0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) / 10 ^ 12 ≤ 1 ∧ (1 : ℝ) ^ 2 ≤ 1000 * 1) ∧
    ∃ out, out ∈ dual_norm_bounds M (partSums M (fun _ => 1) fun _ _ (_ : Fin 1) _ => float64Zero) (39 / 50) 3 0
      (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => 0) := by
  refine ⟨fun _ _ _ _ => ⟨nonNegOrInf_zero, fun _ => ?_⟩, by simp, by simp, by norm_num, ?_⟩
  · rw [Real.sqrt_zero]; positivity
  · have z : M.add_rn float64Zero float64Zero = float64Zero := add_rn_zero_zero M
    have zeros : ∀ l : List Float64Val, (∀ x ∈ l, x = float64Zero) →
        l.foldl (fun t x => M.add_rn t x) float64Zero = float64Zero := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons y l ih =>
        intro h
        rw [List.foldl_cons, h y List.mem_cons_self, z]
        exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have le1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |M.rn x| ≤ omegaMax := fun x h0 h1 => by
      rw [abs_of_nonneg (rn_nonneg M h0)]
      exact (rn_le_of_le M isFloat64Unbounded_one h1).trans one_le_omegaMax
    refine dual_norm_bounds.exists_result M (fun P hP j col => ?_) (le1 _ (by norm_num) (by norm_num))
      (fun _ => le1 _ (by norm_num) (by norm_num)) (fun _ => le1 _ (by norm_num) (by norm_num))
    obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hP
    have e : evaluate M (List.ofFn fun _ : Fin 1 => fun _ : Fin 1 × Fin 10 => float64Zero) (j, col) =
        float64Zero := by
      simp only [List.ofFn_succ, List.ofFn_zero, evaluate, List.foldl_cons, List.foldl_nil, z]
    dsimp only
    rw [e]
    exact ⟨isFin_float64Zero, val_float64Zero.ge⟩

end adjoint.adjoint_defect

