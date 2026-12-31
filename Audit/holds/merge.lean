import Audit.Common.Assumptions
import NSOrbit.Proofs.Rnd405Main
import Mathlib.Analysis.Normed.Module.Basic

/-!
# `holds/merge.py`: the fraction of a double, and the merge of the six parts

Page: `merge.md`, sections `_exact` and `merge_parts`. Supporting theorem used: `NSOrbit.rnd_405` (part 2), for the sizes in
the normal range.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)

namespace holds.merge

/-- `_exact`, lines 37-39: the shortest decimal text of the double, read as a fraction. `x` is the double of the
argument. Python raises an error if `x` is infinite or not a number. The model of the text is any fraction `q` that is
read back as `x` (rounded to nearest, it gives `x`); the shortest text of zero is `0.0`, so then `q = 0`. -/
noncomputable irreducible_def _exact (M : ArithModel) (x : Float64Val) : Prog ℚ := do
  Prog.require x.IsFin
  Prog.any fun q => M.rn (q : ℝ) = x.val ∧ (x.val = 0 → q = 0)

/-- A finite number has a result: its own value is a fraction and is read back. -/
theorem _exact.exists_result (M : ArithModel) {x : Float64Val} (hx : x.IsFin) : ∃ q, q ∈ _exact M x := by
  rw [_exact_def]
  refine Prog.exists_bind (Prog.exists_require hx) fun _ _ => ?_
  have hf := isFloat64Unbounded_val hx
  obtain ⟨n, hn⟩ := exists_int_mul_etaMin hf
  have hq : ((((n : ℚ) * (2 : ℚ) ^ (-1074 : ℤ)) : ℚ) : ℝ) = x.val := by
    rw [hn]; unfold etaMin; push_cast; rfl
  refine ⟨(n : ℚ) * (2 : ℚ) ^ (-1074 : ℤ), Prog.mem_any.2 ⟨by rw [hq]; exact rn_of_unbounded M hf, fun h => ?_⟩⟩
  rw [h] at hq
  exact_mod_cast hq

/-- Below the normal range the numbers next to `x` are `x - η` and `x + η`, so a fraction that is rounded to `x` is
within `η / 2`. -/
private lemma subnormal_error (M : ArithModel) {x q : ℝ} (hx : IsFloat64Unbounded x)
    (hs : |x| < (2 : ℝ) ^ (-1022 : ℤ)) (hq : M.rn q = x) : |q - x| ≤ (2 : ℝ) ^ (-1075 : ℤ) := by
  obtain ⟨n, hn⟩ := exists_int_mul_etaMin hx
  have eta_pos : 0 < etaMin := etaMin_pos
  have h52 : (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (52 : ℕ) * etaMin := by
    unfold etaMin
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl
  have hn52 : |n| < (2 : ℤ) ^ 52 := by
    have h : |(n : ℝ)| < (2 : ℝ) ^ (52 : ℕ) := by
      refine lt_of_mul_lt_mul_right ?_ eta_pos.le
      rw [← h52]
      rwa [hn, abs_mul, abs_of_pos eta_pos] at hs
    exact_mod_cast h
  have neighbour : ∀ k : ℤ, |k| ≤ 1 → |x - q| ≤ |x + (k : ℝ) * etaMin - q| := by
    intro k hk
    have hf : IsFloat64Unbounded (x + (k : ℝ) * etaMin) := by
      refine ⟨n + k, -1074, ?_, le_rfl, by rw [hn]; unfold etaMin; push_cast; ring⟩
      have h1 := abs_add_le n k
      have h2 : (2 : ℤ) ^ 52 + 1 ≤ 2 ^ 53 - 1 := by norm_num
      omega
    have h := M.rn_nearest q _ hf
    rwa [hq] at h
  have h1 := neighbour 1 (by norm_num)
  have h2 := neighbour (-1) (by norm_num)
  have half : (2 : ℝ) ^ (-1075 : ℤ) = etaMin / 2 := by
    unfold etaMin
    rw [show (-1075 : ℤ) = -1074 - 1 by norm_num, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [half]
  push_cast at h1 h2
  have e1 := (sq_le_sq.2 h1)
  have e2 := (sq_le_sq.2 h2)
  rw [abs_le]
  constructor <;> nlinarith

/-- **`_exact`** (lines 37-39). If `x` is infinite or not a number there is no result. Otherwise the fraction is
within `u |x|` of `x`, or within `2^-1075` if `x` is below the normal range; for `x = 0` it is `0`.
The fraction may be smaller than `x`; the callers pay this (`merge.md`, table). -/
theorem _exact.contract (M : ArithModel) (x : Float64Val) (q : ℚ) (hr : q ∈ _exact M x) :
    x.IsFin ∧ M.rn (q : ℝ) = x.val ∧
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ |x.val| → |(q : ℝ) - x.val| ≤ u * |x.val|) ∧
    (|x.val| < (2 : ℝ) ^ (-1022 : ℤ) → |(q : ℝ) - x.val| ≤ (2 : ℝ) ^ (-1075 : ℤ)) ∧
    (x.val = 0 → q = 0) := by
  classical
  rw [_exact_def] at hr
  obtain ⟨_, hfin, hq⟩ := Prog.mem_bind.1 hr
  rw [Prog.mem_require] at hfin
  rw [Prog.mem_any] at hq
  obtain ⟨hq, h0⟩ := hq
  refine ⟨hfin, hq, fun hn => ?_, fun hs => subnormal_error M (isFloat64Unbounded_val hfin) hs hq, h0⟩
  set dec : Float64Val → ℝ := fun y => if y.val = x.val then (q : ℝ) else y.val with hdec
  have round_trip : NSOrbit.Rnd5a.ReprRoundTrip M dec := by
    intro y hy
    simp only [hdec]
    split_ifs with h
    · rw [h]; exact hq
    · exact rn_of_unbounded M (isFloat64Unbounded_val hy)
  have h := NSOrbit.rnd_405.2 M dec x round_trip hfin hn
  simpa [hdec] using h


/-! ## `merge_parts`: definitions

Only the lines that `LEAN_SCOPE.md` names: the errors of a cell (93-95), the Gram sum and the eigenvalue bound (98-124),
the norms from the sums (112-137). The checks of `_stack`, the list of values above the budget and the other entries
of the summary are glue and stay outside Lean. -/

/-- `UP = 1 + 1e-12`. -/
noncomputable def UP (M : ArithModel) : Float64Val := M.add_rn float64One (lit M (1 / 10 ^ 12))

/-- `@` of NumPy for two vectors: the products are added in some order. -/
def dot (M : ArithModel) {N : ℕ} (a b : Fin N → Float64Val) : Prog Float64Val :=
  Prog.any fun r => IsMatmulRealResult M a b r ∨ (N = 0 ∧ r = float64Zero)

/-- Python's `sum` of `n` doubles (L10): a relative error `(n + 10) u` for numbers that are not negative. -/
def python_sum {n : ℕ} (x : Fin n → Float64Val) : Prog Float64Val :=
  Prog.any fun r => r.IsFin → (∀ i, (x i).IsFin) ∧
    ((∀ i, 0 ≤ (x i).val) → |r.val - ∑ i, (x i).val| ≤ ((n : ℝ) + 10) * u * ∑ i, (x i).val)

/-- `x ** .5` of Python (C library, L10: `3 u`). A finite result needs a finite argument that is not negative. -/
def pow_half (x : Float64Val) : Prog Float64Val :=
  Prog.any fun r => r.IsFin → x.IsFin ∧ 0 ≤ x.val ∧ |r.val - Real.sqrt x.val| ≤ 3 * u * Real.sqrt x.val

open Classical in
/-- Python's `min(a, b)`. -/
noncomputable def py_min (a b : Float64Val) : Float64Val := if Float64Val.lt b a then b else a

/-- `both_signs`, line 86. A mode is `(n, l)`. -/
def both_signs {nm : ℕ} (mode : Fin nm → ℤ × ℤ) (a : Fin nm) : Float64Val :=
  if mode a = (0, 0) then float64One else float64Two

/-- `far`, line 91: `abs(n) > J'`, as a number. -/
def far {nm : ℕ} (mode : Fin nm → ℤ × ℤ) (J : ℤ) (a : Fin nm) : Float64Val :=
  if J < |(mode a).1| then float64One else float64Zero

/-- Lines 91-95 for one cell: `eb`, `eX`, `xD`. `e a 0`, `e a 1` are the two kinds of the mode `a`. -/
noncomputable def merge_parts.errors (M : ArithModel) {nm : ℕ} (mode : Fin nm → ℤ × ℤ)
    (e : Fin nm → Fin 2 → Float64Val) (J : ℤ) : Prog (Float64Val × Float64Val × Float64Val) := do
  let eb ← dot M (fun a => e a 0) (both_signs mode)
  let eX ← dot M (fun a => e a 1) (both_signs mode)
  let xD ← dot M (fun a => M.mul_rn (e a 1) (far mode J a)) (both_signs mode)
  pure (M.mul_rn eb (UP M), M.mul_rn eX (UP M), M.mul_rn xD (UP M))

/-- Line 98: `sum` of the three matrices, from the whole number 0. -/
noncomputable def merge_parts.gram_sum (M : ArithModel) {k : ℕ} (g : Fin 3 → Fin k → Fin k → Float64Val)
    (i j : Fin k) : Float64Val :=
  M.add_rn (M.add_rn (M.add_rn float64Zero (g 0 i j)) (g 1 i j)) (g 2 i j)

/-- Line 108: `GH = (GH + GH.T) / 2`. -/
noncomputable def merge_parts.GH (M : ArithModel) {k : ℕ} (g : Fin 3 → Fin k → Fin k → Float64Val)
    (i j : Fin k) : Float64Val :=
  M.div_rn (M.add_rn (merge_parts.gram_sum M g i j) (merge_parts.gram_sum M g j i)) float64Two

/-- The exact elimination of `positive_definite` (lines 68-77): every pivot is positive. The program computes the
pivots in Arb balls, which contain these numbers, and passes only if each ball is above 0. -/
def positive_definite.Pivots : (n : ℕ) → (Fin n → Fin n → ℝ) → Prop
  | 0, _ => True
  | n + 1, A => 0 < A 0 0 ∧
      positive_definite.Pivots n fun i j => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ

/-- Lines 112-115: the exact matrix `lam I - GH` as it is handed to `positive_definite`. -/
noncomputable def merge_parts.shifted (M : ArithModel) {k : ℕ} (lam : Float64Val)
    (GH : Fin k → Fin k → Float64Val) (i j : Fin k) : ℝ :=
  if i = j then lam.val - (GH i i).val else (M.sub_rn (M.mul_rn lam float64Zero) (GH i j)).val

/-- What the step returns. -/
structure MergeOut (k nc : ℕ) where
  errors : Fin nc → Float64Val × Float64Val × Float64Val
  GH : Fin k → Fin k → Float64Val
  eps_b : ℚ
  eps_l : ℚ
  eps_Xi : ℚ
  round_Xh : ℚ
  eps_chi : ℚ
  ET : ℚ
  round_Xi2 : ℚ

/-- `merge_parts`, the named lines. `eb2`, `eX2`: the arrays `e2` of the two families (the generators have one kind),
over `nc` and `ncX` cells: each family lists the cells within its own radius (`_stack`).
`g`, `n1`, `n2`, `tl`, `r2`: the three Gram matrices of the parts of the family `X`, the largest `gram_length`, the
number `sum of gram_additions + 3`, the first entries of `tail` and of `rounding2`. `rX` is `rounding["Xc"]`. The
eigenvalue routine of NumPy is only a proposal: any number `z`. -/
noncomputable irreducible_def merge_parts (M : ArithModel) {k nm nc ncX : ℕ} (mode : Fin nm → ℤ × ℤ)
    (eb2 : Fin nc → Fin nm → Fin 2 → Float64Val) (eX2 : Fin ncX → Fin nm → Float64Val) (J : Fin nc → ℤ)
    (g : Fin 3 → Fin k → Fin k → Float64Val) (n1 n2 : ℕ) (tl r2 : Fin 3 → Float64Val) (rX : Float64Val) (w0 : ℚ) :
    Prog (MergeOut k nc) := do
  let errors ← Prog.each fun q => merge_parts.errors M mode (eb2 q) (J q)
  Prog.require (((n1 : ℝ) + n2) * u < 1 / 10 ^ 9)
  let tail ← python_sum tl
  let xi2 ← python_sum r2
  let GH := merge_parts.GH M g
  let z ← Prog.any fun _ : Float64Val => True
  let lam := M.mul_rn z (lit M (1001 / 1000))
  Prog.require (lam.IsFin ∧ (∀ i j, (GH i j).IsFin) ∧ positive_definite.Pivots k (merge_parts.shifted M lam GH))
  let dots ← Prog.each fun q => dot M (eX2 q) (both_signs mode)
  let s ← torch.sum M dots
  let rootF ← pow_half (M.mul_rn (M.mul_rn (M.mul_rn s (lit M 4)) (lit M Real.pi)) (UP M))
  let rootXi2 ← pow_half xi2
  let frobenius := M.add_rn rootF rootXi2
  let tr ← torch.sum M fun i => GH i i
  let rootL ← pow_half (M.add_rn lam (M.mul_rn (lit M (1 / 10 ^ 9)) tr))
  let rootT ← pow_half tail
  let operator := M.add_rn (M.mul_rn (lit M (1001 / 1000)) (M.add_rn rootL rootT)) rootXi2
  let xi := M.mul_rn (py_min frobenius operator) (UP M)
  let rootW ← pow_half (lit M (w0 : ℝ))
  let chi := M.mul_rn (M.add_rn (M.mul_rn (M.mul_rn rootW (UP M)) xi) rX) (UP M)
  let sum_eb ← python_sum fun q => (errors q).1
  let sum_eX ← python_sum fun q => (errors q).2.1
  let rootB ← pow_half (M.mul_rn (M.mul_rn sum_eb (lit M 4)) (lit M Real.pi))
  let rootEl ← pow_half (M.mul_rn (M.mul_rn sum_eX (lit M 4)) (lit M Real.pi))
  let q_b ← _exact M (M.mul_rn rootB (UP M))
  let q_l ← _exact M (M.mul_rn rootEl (UP M))
  let q_Xi ← _exact M xi
  let q_Xh ← _exact M rX
  let q_chi ← _exact M chi
  let q_ET ← _exact M tail
  let q_R2 ← _exact M xi2
  pure ⟨errors, GH, q_b, q_l, q_Xi, q_Xh, q_chi, q_ET, q_R2⟩

/-! ## `merge_parts`: statements -/

/-- `mult(a)` as a real number. -/
noncomputable def mult_of (a : ℤ × ℤ) : ℝ := if a = (0, 0) then 1 else 2

/-- The errors of the cells: each number bounds the sum over the modes of the integrals `I`. The entries of `e2` are
finite, and 0 or above `1e-201` (`cell_errors`, conclusion 1). -/
def merge_parts.errors.Contract : Prop :=
  ∀ (M : ArithModel) (nm : ℕ) (mode : Fin nm → ℤ × ℤ) (e : Fin nm → Fin 2 → Float64Val) (J : ℤ)
    (I : Fin nm → Fin 2 → ℝ), nm ≤ 3752 →
    (∀ a κ, (e a κ).IsFin ∧ 0 ≤ I a κ ∧ I a κ ≤ (e a κ).val ∧ ((e a κ).val = 0 ∨ 1 / 10 ^ 201 ≤ (e a κ).val)) →
    ∀ out ∈ merge_parts.errors M mode e J,
      (out.1.IsFin → ∑ a, mult_of (mode a) * I a 0 ≤ out.1.val) ∧
      (out.2.1.IsFin → ∑ a, mult_of (mode a) * I a 1 ≤ out.2.1.val) ∧
      (out.2.2.IsFin → ∑ a, (if J < |(mode a).1| then mult_of (mode a) * I a 1 else 0) ≤ out.2.2.val)

/-- What the contract of `_quadrature` gives for one part: the lines on `gram`. -/
structure PartGram (k : ℕ) (g : Fin k → Fin k → Float64Val) (G : Fin k → Fin k → ℝ) (n1 n2 : ℕ) : Prop where
  fin : ∀ i j, (g i j).IsFin
  diag : ∀ i, 0 ≤ G i i
  /-- The exact matrix is a Gram matrix: its form is not negative. -/
  psd : ∀ y : Fin k → ℝ, 0 ≤ ∑ i, ∑ j, y i * y j * G i j
  /-- The computed diagonal is not negative. -/
  gnn : ∀ i, NonNegOrInf (g i i)
  diff : ∀ y : Fin k → ℝ, ∑ i, ∑ j, |y i| * |y j| * |G i j - (g i j).val|
    ≤ (((n1 : ℝ) + n2 + 8) * u * (∑ i, G i i) + 1 / 10 ^ 290) * ∑ i, y i ^ 2
  size : ∀ y : Fin k → ℝ, ∑ i, ∑ j, |y i| * |y j| * |(g i j).val|
    ≤ (1001 / 1000 * (∑ i, G i i) + 1 / 10 ^ 290) * ∑ i, y i ^ 2

/-- Conclusion 2: `GH` is symmetric and close to the exact Gram matrix `G = sum of the parts`. `k <= 1000` and the
last two hypotheses are later tests (`checks/clauses.py:937-943`, `defect/ranges.py:260`). -/
def merge_parts.GH.Contract : Prop :=
  ∀ (M : ArithModel) (k : ℕ) (g : Fin 3 → Fin k → Fin k → Float64Val) (G : Fin 3 → Fin k → Fin k → ℝ)
    (n1 n2 : ℕ) (n1p n2p : Fin 3 → ℕ),
    (∀ p, PartGram k (g p) (G p) (n1p p) (n2p p)) → (∀ p, n1p p ≤ n1) → (∑ p, n2p p) + 3 ≤ n2 →
    k ≤ 1000 → ((n1 : ℝ) + n2 + 1) * u ≤ 52 / 10 ^ 12 → (∀ i j, (merge_parts.GH M g i j).IsFin) →
    18 / 10 ^ 5 < ∑ i, (merge_parts.GH M g i i).val →
    (∀ i j, merge_parts.GH M g i j = merge_parts.GH M g j i) ∧
    (∀ y : Fin k → ℝ, |∑ i, ∑ j, y i * y j * ((∑ p, G p i j) - (merge_parts.GH M g i j).val)|
      ≤ (((n1 : ℝ) + n2 + 9) * u * (∑ i, ∑ p, G p i i) + 1 / 10 ^ 289) * ∑ i, y i ^ 2) ∧
    (∀ y : Fin k → ℝ, |∑ i, ∑ j, y i * y j * ((∑ p, G p i j) - (merge_parts.GH M g i j).val)|
      ≤ 53 / 10 ^ 12 * (∑ i, (merge_parts.GH M g i i).val) * ∑ i, y i ^ 2)

/-- If the pivots of the exact elimination of a symmetric matrix are positive, its quadratic form is positive
(`positive_definite`, lines 68-77). -/
def positive_definite.Contract : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ), (∀ i j, A i j = A j i) → positive_definite.Pivots n A →
    ∀ y : Fin n → ℝ, y ≠ 0 → 0 < ∑ i, ∑ j, y i * A i j * y j

/-- The fields of the generators, in any seminormed space `E` whose norm is `N`: `D h = g_h - S_h`,
`P h = S_h - X_h`. Each field is what the contract of another function gives, in the words of its page. -/
structure Fields (E : Type) [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k nm nc nK : ℕ}
    (mode : Fin nm → ℤ × ℤ) (IX : Fin nc → Fin nm → ℝ) (G : Fin 3 → Fin k → Fin k → ℝ)
    (tl r2 : Fin 3 → Float64Val) (D P : Fin k → E) where
  /-- The norm of the combination on the cells of one part. -/
  Np : Fin 3 → (Fin k → ℝ) → ℝ
  /-- The exact tail sum of one part. -/
  T : Fin 3 → ℝ
  /-- `err2` of the columns of one cell, the part of the cell, the norm of `S - X` on the cell. -/
  errK : Fin nK → ℝ
  partK : Fin nK → Fin 3
  sK : Fin nK → ℝ
  /-- The largest entry of the spline tables. -/
  Lam : ℝ
  parts : ∀ y, ‖∑ h, y h • D h‖ ^ 2 ≤ ∑ p, Np p y ^ 2
  /-- `_quadrature`, the first line. -/
  Np_le : ∀ p y, 0 ≤ Np p y ∧
    Np p y ≤ Real.sqrt (∑ i, ∑ j, y i * y j * G p i j) + Real.sqrt (∑ i, y i ^ 2) * Real.sqrt (T p)
  /-- `_quadrature`, the last line, and the range monitor. -/
  T_nonneg : ∀ p, 0 ≤ T p
  tl_ge : ∀ p, (tl p).IsFin ∧ (1 - 1 / 10 ^ 3) * T p ≤ (tl p).val ∧
    ((tl p).val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ (tl p).val)
  /-- `D_h` vanishes outside the cells of the list. -/
  D_le : ∑ h, ‖D h‖ ^ 2 ≤ 4 * Real.pi * ∑ q, ∑ a, mult_of (mode a) * IX q a
  /-- `HoldSplines.columns`, conclusion 3, and `family_part`. -/
  nK_le : nK ≤ 8000
  errK_nonneg : ∀ K, 0 ≤ errK K
  sK_le : ∀ K, 0 ≤ sK K ∧ sK K ≤ 97 / 100 * Real.sqrt (errK K) + (Lam / 10 ^ 266 + 1 / 10 ^ 150)
  P_le : ∑ h, ‖P h‖ ^ 2 ≤ ∑ K, sK K ^ 2
  r2_ge : ∀ p, (r2 p).IsFin ∧ 0 ≤ (r2 p).val ∧
    ∑ K, (if partK K = p then errK K else 0) ≤ (1 + 1 / 10 ^ 11) * (r2 p).val
  /-- No line tests this; the data of the run keep it. -/
  Lam_nonneg : 0 ≤ Lam
  Lam_le : Lam ≤ 10 ^ 233

open Classical in
/-- Conclusions 3 and 4 of the page for the whole step. `rho` is `rho*`, the bound of the rounding of the stored
gradients (`rounding_of_columns`). Two cases: some cell has columns, then `rX >= (1 + 9e-10)(rho + 0.98e-30)`; or no
cell has columns, then `nK = 0`, `rX = 0`, `r2 = 0` and `delta = 0`. About `gram_length` only this is assumed: if some
stored `gram` is not zero, a block was added, and then `2400 nm <= n1` (the counter of `_quadrature`, line 740; the
counter is not modelled). That some `gram` is not zero follows from `tr GH > 1.8e-4` (page, step 1) and is proved.
`1e-100 <= w0`: the page takes `w0 = 39/50` from a later clause; without a lower bound the rounding of `sqrt w0` is
not covered. -/
def merge_parts.Contract : Prop :=
  ∀ (M : ArithModel) (k nm nc ncX nK : ℕ) (mode : Fin nm → ℤ × ℤ)
    (eb2 : Fin nc → Fin nm → Fin 2 → Float64Val) (eX2 : Fin ncX → Fin nm → Float64Val) (J : Fin nc → ℤ)
    (g : Fin 3 → Fin k → Fin k → Float64Val) (n1 n2 : ℕ) (tl r2 : Fin 3 → Float64Val) (rX : Float64Val) (w0 : ℚ)
    (Ib : Fin nc → Fin nm → Fin 2 → ℝ) (IX : Fin ncX → Fin nm → ℝ) (G : Fin 3 → Fin k → Fin k → ℝ)
    (n1p n2p : Fin 3 → ℕ) (rho : ℝ) (E : Type) [SeminormedAddCommGroup E] [NormedSpace ℝ E] (D P : Fin k → E)
    (F : Fields E (nK := nK) mode IX G tl r2 D P),
    nc ≤ 8000 → ncX ≤ 8000 → k ≤ 1000 → ((∃ p i j, (g p i j).val ≠ 0) → 2400 * nm ≤ n1) →
    (∀ q a κ, (eb2 q a κ).IsFin ∧ 0 ≤ Ib q a κ ∧ Ib q a κ ≤ (eb2 q a κ).val ∧
      ((eb2 q a κ).val = 0 ∨ 1 / 10 ^ 201 ≤ (eb2 q a κ).val)) →
    (∀ q a, (eX2 q a).IsFin ∧ 0 ≤ IX q a ∧ IX q a ≤ (eX2 q a).val ∧
      ((eX2 q a).val = 0 ∨ 1 / 10 ^ 201 ≤ (eX2 q a).val)) →
    (∀ p, PartGram k (g p) (G p) (n1p p) (n2p p)) → (∀ p, n1p p ≤ n1) → (∑ p, n2p p) + 3 ≤ n2 →
    ((n1 : ℝ) + n2 + 1) * u ≤ 52 / 10 ^ 12 → 18 / 10 ^ 5 < ∑ i, (merge_parts.GH M g i i).val →
    (0 ≤ rho ∧ (1 + 9 / 10 ^ 10) * (rho + 98 / 100 / 10 ^ 30) ≤ rX.val) ∨
      (nK = 0 ∧ rX.val = 0 ∧ ∀ p, (r2 p).val = 0) →
    1 / 10 ^ 100 ≤ w0 → w0 ≤ 39 / 50 →
    ∀ out ∈ merge_parts M mode eb2 eX2 J g n1 n2 tl r2 rX w0,
      (∀ q, (out.errors q).1.IsFin → ∑ a, mult_of (mode a) * Ib q a 0 ≤ (out.errors q).1.val) ∧
      (∀ q, (out.errors q).2.1.IsFin → ∑ a, mult_of (mode a) * Ib q a 1 ≤ (out.errors q).2.1.val) ∧
      (∀ q, (out.errors q).2.2.IsFin →
        ∑ a, (if J q < |(mode a).1| then mult_of (mode a) * Ib q a 1 else 0) ≤ (out.errors q).2.2.val) ∧
      out.GH = merge_parts.GH M g ∧
      (let delta := if rX.val = 0 then 0 else 90 * (F.Lam / 10 ^ 266 + 1 / 10 ^ 150)
       delta ≤ 1 / 10 ^ 31 ∧
       (∀ y : Fin k → ℝ, ‖∑ h, y h • (D h + P h)‖ ≤ Real.sqrt (∑ i, y i ^ 2) * ((out.eps_Xi : ℝ) + delta)) ∧
       (∀ y : Fin k → ℝ, ‖∑ h, y h • (D h + P h)‖ ≤
          1001 / 1000 * (Real.sqrt (∑ i, ∑ j, y i * y j * ∑ p, G p i j)
              + Real.sqrt (∑ i, y i ^ 2) * Real.sqrt (out.ET : ℝ))
            + Real.sqrt (∑ i, y i ^ 2) * Real.sqrt (out.round_Xi2 : ℝ) + Real.sqrt (∑ i, y i ^ 2) * delta) ∧
       (rX.val ≠ 0 → rho + 97 / 100 / 10 ^ 30 ≤ (out.round_Xh : ℝ)) ∧ (rX.val = 0 → out.round_Xh = 0) ∧
       Real.sqrt (w0 : ℝ) * (out.eps_Xi : ℝ) + (out.round_Xh : ℝ) ≤ (out.eps_chi : ℝ)) ∧
      Real.sqrt (4 * Real.pi * ∑ q, ∑ a, mult_of (mode a) * Ib q a 0) ≤ (out.eps_b : ℝ) ∧
      Real.sqrt (4 * Real.pi * ∑ q, ∑ a, mult_of (mode a) * Ib q a 1) ≤ (out.eps_l : ℝ)

/-! ## `merge_parts`: proofs -/

private lemma eta_tiny : etaMin ≤ 1 / 10 ^ 323 := by
  have h : (10 : ℝ) ^ 323 ≤ 2 ^ 1074 := by
    -- `norm_num` does not evaluate exponents above 256, so the powers are split
    have a : (10 : ℝ) ^ 323 = (10 ^ 59) ^ 5 * 10 ^ 28 := by rw [← pow_mul, ← pow_add]
    have b : (2 : ℝ) ^ 1074 = (2 ^ 196) ^ 5 * 2 ^ 94 := by rw [← pow_mul, ← pow_add]
    rw [a, b]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) 5) (by norm_num) (by positivity)
      (by positivity)
  unfold etaMin
  rw [zpow_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast h

private lemma rn_low (M : ArithModel) {x : ℝ} (h : 0 ≤ x) : (1 - u) * x - etaMin / 2 ≤ M.rn x := rn_ge M h

private lemma mul_low (M : ArithModel) {a b : Float64Val} (h : (M.mul_rn a b).IsFin) (h0 : 0 ≤ a.val * b.val) :
    (1 - u) * (a.val * b.val) - etaMin / 2 ≤ (M.mul_rn a b).val ∧ 0 ≤ (M.mul_rn a b).val := by
  rw [mul_rn_val M h]
  exact ⟨rn_low M h0, rn_nonneg M h0⟩

private lemma add_low (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin) (h0 : 0 ≤ a.val + b.val) :
    (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val ∧ 0 ≤ (M.add_rn a b).val := by
  have f := add_rn_isFin_args M h
  rw [add_rn_val M h]
  exact ⟨rn_add_ge M (isFloat64Unbounded_val f.1) (isFloat64Unbounded_val f.2) h0, rn_nonneg M h0⟩

private lemma small_omega {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 10) : |x| ≤ omegaMax := by
  rw [abs_of_nonneg h0]
  refine h.trans (le_trans ?_ (two_zpow_le_omegaMax (e := 4) (by norm_num)))
  norm_num

private lemma lit_ge (M : ArithModel) {x : ℝ} (h0 : 1 / 10 ^ 100 ≤ x) (h : x ≤ 10) :
    (lit M x).IsFin ∧ (lit M x).val = M.rn x ∧ (1 - u) * x ≤ (lit M x).val := by
  have x0 : 0 ≤ x := le_trans (by positivity) h0
  have l := lit_val M (small_omega x0 h)
  refine ⟨l.1, l.2, ?_⟩
  rw [l.2]
  refine rn_ge_of_normal M (le_trans ?_ h0)
  have h1 : (10 : ℝ) ^ 100 ≤ 2 ^ 1022 := by
    refine (pow_le_pow_left₀ (by positivity) (show (10 : ℝ) ≤ 2 ^ 4 by norm_num) 100).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [zpow_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast h1

/-- A tree of rounded products and sums of numbers that are not negative, without underflow. -/
private lemma tree_low (M : ArithModel) : ∀ t : DotTree,
    (∀ x ∈ leafPairs t, x.1.IsFin ∧ x.2.IsFin ∧
      (x.1.val * x.2.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x.1.val * x.2.val)) →
    (t.evalRN M).IsFin →
    1 ≤ (leafPairs t).length ∧
    (1 - u) ^ (leafPairs t).length * ((leafPairs t).map fun x => x.1.val * x.2.val).sum ≤ (t.evalRN M).val ∧
    ((((leafPairs t).map fun x => x.1.val * x.2.val).sum = 0 ∧ (t.evalRN M).val = 0) ∨
      (2 : ℝ) ^ (-1022 : ℤ) ≤ (t.evalRN M).val) := by
  have hu0 := one_sub_u_nonneg
  have hu1 := one_sub_u_le_one
  have mu : IsFloat64Unbounded ((2 : ℝ) ^ (-1022 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
  have mpos : (0 : ℝ) < (2 : ℝ) ^ (-1022 : ℤ) := zpow_pos (by norm_num) _
  intro t
  induction t with
  | prod a b =>
    intro h hf
    obtain ⟨_, _, hz⟩ := h (a, b) (by simp [leafPairs])
    simp only [DotTree.evalRN] at hf ⊢
    simp only [leafPairs, List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_one]
    rw [mul_rn_val M hf]
    refine ⟨le_rfl, ?_, ?_⟩
    · rcases hz with hz | hz
      · simp only at hz; rw [hz, mul_zero, rn_zero]
      · exact rn_ge_of_normal M hz
    · rcases hz with hz | hz
      · simp only at hz; exact Or.inl ⟨hz, by rw [hz, rn_zero]⟩
      · exact Or.inr (le_rn_of_le M mu hz)
  | add t1 t2 i1 i2 =>
    intro h hf
    simp only [DotTree.evalRN] at hf ⊢
    have args := add_rn_isFin_args M hf
    obtain ⟨n1, l1, c1⟩ := i1 (fun x hx => h x (by simp [leafPairs, hx])) args.1
    obtain ⟨n2, l2, c2⟩ := i2 (fun x hx => h x (by simp [leafPairs, hx])) args.2
    have v1 : 0 ≤ (t1.evalRN M).val := by rcases c1 with c | c; exacts [c.2.ge, mpos.le.trans c]
    have v2 : 0 ≤ (t2.evalRN M).val := by rcases c2 with c | c; exacts [c.2.ge, mpos.le.trans c]
    have s := (add_low M hf (add_nonneg v1 v2)).1
    have nn : ∀ t : DotTree, (∀ x ∈ leafPairs t, x.1.IsFin ∧ x.2.IsFin ∧
        (x.1.val * x.2.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x.1.val * x.2.val)) →
        0 ≤ ((leafPairs t).map fun x => x.1.val * x.2.val).sum := by
      intro t ht
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rcases (ht x hx).2.2 with c | c
      exacts [c.ge, mpos.le.trans c]
    have S1 := nn t1 fun x hx => h x (by simp [leafPairs, hx])
    have S2 := nn t2 fun x hx => h x (by simp [leafPairs, hx])
    simp only [leafPairs, List.length_append, List.map_append, List.sum_append]
    refine ⟨by omega, ?_, ?_⟩
    · refine le_trans ?_ s
      have p1 : (1 - u) ^ ((leafPairs t1).length + (leafPairs t2).length)
          ≤ (1 - u) * (1 - u) ^ (leafPairs t1).length := by
        rw [← pow_succ']; exact pow_le_pow_of_le_one hu0 hu1 (by omega)
      have p2 : (1 - u) ^ ((leafPairs t1).length + (leafPairs t2).length)
          ≤ (1 - u) * (1 - u) ^ (leafPairs t2).length := by
        rw [← pow_succ']; exact pow_le_pow_of_le_one hu0 hu1 (by omega)
      rw [mul_add, mul_add]
      refine add_le_add ((mul_le_mul_of_nonneg_right p1 S1).trans ?_) ((mul_le_mul_of_nonneg_right p2 S2).trans ?_)
      · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left l1 hu0
      · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left l2 hu0
    · rw [add_rn_val M hf]
      rcases c1 with c1 | c1
      · rcases c2 with c2 | c2
        · exact Or.inl ⟨by rw [c1.1, c2.1, add_zero], by rw [c1.2, c2.2, add_zero, rn_zero]⟩
        · exact Or.inr (le_rn_of_le M mu (by linarith))
      · exact Or.inr (le_rn_of_le M mu (by linarith))
  | fma a b t ih =>
    intro h hf
    simp only [DotTree.evalRN] at hf ⊢
    obtain ⟨_, _, hz⟩ := h (a, b) (by simp [leafPairs])
    have args := fma_rn_isFin_args M hf
    obtain ⟨n1, l1, c1⟩ := ih (fun x hx => h x (by simp [leafPairs, hx])) args.2.2
    have v1 : 0 ≤ (t.evalRN M).val := by rcases c1 with c | c; exacts [c.2.ge, mpos.le.trans c]
    have S1 : 0 ≤ ((leafPairs t).map fun x => x.1.val * x.2.val).sum := by
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rcases (h x (by simp [leafPairs, hx])).2.2 with c | c
      exacts [c.ge, mpos.le.trans c]
    simp only [leafPairs, List.length_cons, List.map_cons, List.sum_cons]
    rw [fma_rn_val M hf]
    simp only at hz
    have pl : (1 - u) ^ ((leafPairs t).length + 1) ≤ (1 - u) ^ (leafPairs t).length :=
      pow_le_pow_of_le_one hu0 hu1 (by omega)
    rcases hz with hz | hz
    · rw [hz, zero_add, zero_add, rn_of_unbounded M (isFloat64Unbounded_val args.2.2)]
      exact ⟨by omega, (mul_le_mul_of_nonneg_right pl S1).trans l1, c1⟩
    · have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val * b.val + (t.evalRN M).val := by linarith
      refine ⟨by omega, ?_, Or.inr (le_rn_of_le M mu big)⟩
      refine le_trans ?_ (rn_ge_of_normal M big)
      rw [pow_succ', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hu0
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left (mpos.le.trans hz) (pow_le_one₀ hu0 hu1)) l1

private lemma dot_low (M : ArithModel) {N : ℕ} {a b : Fin N → Float64Val} {r : Float64Val} (h : r ∈ dot M a b)
    (rf : r.IsFin) (hx : ∀ i, (a i).IsFin ∧ (b i).IsFin ∧
      ((a i).val * (b i).val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ (a i).val * (b i).val)) :
    (1 - u) ^ N * ∑ i, (a i).val * (b i).val ≤ r.val ∧ (r.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ r.val) := by
  change IsMatmulRealResult M a b r ∨ (N = 0 ∧ r = float64Zero) at h
  rcases h with ⟨t, perm, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · simp [val_float64Zero]
  have len : (leafPairs t).length = N := by rw [perm.length_eq, List.length_ofFn]
  have sum : ((leafPairs t).map fun x => x.1.val * x.2.val).sum = ∑ i, (a i).val * (b i).val := by
    rw [(perm.map _).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
  have low := tree_low M t (fun x hx' => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hx')
    exact hx i) rf
  rw [len, sum] at low
  refine ⟨low.2.1, ?_⟩
  rcases low.2.2 with c | c
  exacts [Or.inl c.2, Or.inr c]

private lemma both_signs_spec {nm : ℕ} (mode : Fin nm → ℤ × ℤ) (a : Fin nm) :
    (both_signs mode a).IsFin ∧ (both_signs mode a).val = mult_of (mode a) ∧ 1 ≤ mult_of (mode a) := by
  unfold both_signs mult_of
  split_ifs
  · exact ⟨isFin_float64One, val_float64One, le_rfl⟩
  · exact ⟨isFin_float64Two, val_float64Two, by norm_num⟩

private lemma tiny201 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 201 := by
  have h : (10 : ℝ) ^ 201 ≤ 2 ^ 1022 := by
    refine (pow_le_pow_left₀ (by positivity) (show (10 : ℝ) ≤ 2 ^ 4 by norm_num) 201).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [zpow_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast h

/-- `mul(e, far)` is `e` or `0`. -/
private lemma far_spec (M : ArithModel) {nm : ℕ} (mode : Fin nm → ℤ × ℤ) (J : ℤ) (a : Fin nm) (x : Float64Val)
    (hx : x.IsFin) : (M.mul_rn x (far mode J a)).IsFin ∧
      (M.mul_rn x (far mode J a)).val = if J < |(mode a).1| then x.val else 0 := by
  have key : ∀ (y : Float64Val) (z : ℝ), y.IsFin → IsFloat64Unbounded z → |z| ≤ omegaMax → x.val * y.val = z →
      (M.mul_rn x y).IsFin ∧ (M.mul_rn x y).val = z := by
    intro y z hy hz hz' e
    have f : (M.mul_rn x y).IsFin := (mul_rn_isFin_iff M).2 ⟨hx, hy, by rw [e, rn_of_unbounded M hz]; exact hz'⟩
    exact ⟨f, by rw [mul_rn_val M f, e, rn_of_unbounded M hz]⟩
  unfold far
  split_ifs
  · refine key float64One x.val isFin_float64One (isFloat64Unbounded_val hx) ?_ (by rw [val_float64One, mul_one])
    exact abs_val_le_omegaMax hx
  · refine key float64Zero 0 isFin_float64Zero ⟨0, -1074, by norm_num, le_rfl, by simp⟩ ?_
      (by rw [val_float64Zero, mul_zero])
    rw [abs_zero]; exact omegaMax_nonneg

/-- The hypotheses of the statement on the errors can hold together. -/
example : ∃ (e : Fin 1 → Fin 2 → Float64Val) (I : Fin 1 → Fin 2 → ℝ), 1 ≤ 3752 ∧
    ∀ a κ, (e a κ).IsFin ∧ 0 ≤ I a κ ∧ I a κ ≤ (e a κ).val ∧ ((e a κ).val = 0 ∨ 1 / 10 ^ 201 ≤ (e a κ).val) :=
  ⟨fun _ _ => float64Zero, fun _ _ => 0, by norm_num, fun _ _ =>
    ⟨isFin_float64Zero, le_rfl, by rw [val_float64Zero], Or.inl val_float64Zero⟩⟩

/-! ### The Gram sum -/

/-- Half of a double: the error is at most half of the smallest double. -/
private lemma half_err (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) :
    |M.rn (x / 2) - x / 2| ≤ etaMin / 2 := by
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  obtain ⟨n, e, hn, he, hx'⟩ := hx
  rcases eq_or_lt_of_le he with h | h
  swap
  · have f : IsFloat64Unbounded (x / 2) := by
      refine ⟨n, e - 1, hn, by omega, ?_⟩
      rw [hx', zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rw [rn_of_unbounded M f, sub_self, abs_zero]; linarith
  have f : IsFloat64Unbounded (((n / 2 : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := by
    refine ⟨n / 2, -1074, ?_, le_rfl, rfl⟩
    have a := abs_le.1 hn
    rw [abs_le]; omega
  have near := M.rn_nearest (x / 2) _ f
  refine near.trans ?_
  have d : ((n / 2 : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) - x / 2 = -(((n % 2 : ℤ) : ℝ) * (etaMin / 2)) := by
    have h2 : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) + ((n % 2 : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod n 2).symm
    rw [hx', ← h]
    unfold etaMin
    generalize (2 : ℝ) ^ (-1074 : ℤ) = E
    linear_combination (-(E / 2)) * h2
  rw [d, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ etaMin / 2 by linarith)]
  refine mul_le_of_le_one_left (by linarith) ?_
  have : |n % 2| ≤ 1 := by rw [abs_le]; omega
  exact_mod_cast this

/-- One entry of `GH`. -/
private lemma GH_entry (M : ArithModel) {k : ℕ} (g : Fin 3 → Fin k → Fin k → Float64Val)
    (hg : ∀ p i j, (g p i j).IsFin) (i j : Fin k) (hf : (merge_parts.GH M g i j).IsFin) :
    (merge_parts.gram_sum M g i j).IsFin ∧ (merge_parts.gram_sum M g j i).IsFin ∧
    (M.add_rn (merge_parts.gram_sum M g i j) (merge_parts.gram_sum M g j i)).IsFin ∧
    |(merge_parts.GH M g i j).val - ((∑ p, (g p i j).val) + ∑ p, (g p j i).val) / 2|
      ≤ ((1 + u) ^ 3 - 1) * (((∑ p, |(g p i j).val|) + ∑ p, |(g p j i).val|) / 2) + etaMin / 2 := by
  have u0 := u_nonneg
  have two0 : float64Two.val ≠ 0 := by rw [val_float64Two]; norm_num
  have af := div_rn_isFin_left M (show (M.div_rn (M.add_rn (merge_parts.gram_sum M g i j)
    (merge_parts.gram_sum M g j i)) float64Two).IsFin from hf)
  have sf := add_rn_isFin_args M af
  refine ⟨sf.1, sf.2, af, ?_⟩
  have sum : ∀ a b : Fin k, (merge_parts.gram_sum M g a b).IsFin →
      |(merge_parts.gram_sum M g a b).val - ∑ p, (g p a b).val| ≤ ((1 + u) ^ 2 - 1) * ∑ p, |(g p a b).val| := by
    intro a b f
    unfold merge_parts.gram_sum at f ⊢
    have f2 := add_rn_isFin_args M f
    have f1 := add_rn_isFin_args M f2.1
    have e0 : (M.add_rn float64Zero (g 0 a b)).val = (g 0 a b).val := by
      rw [add_rn_val M f1.1, val_float64Zero, zero_add, rn_of_unbounded M (isFloat64Unbounded_val (hg 0 a b))]
    have r1 := rn_add_err M (isFloat64Unbounded_val f1.1) (isFloat64Unbounded_val (hg 1 a b))
    rw [← add_rn_val M f2.1, e0] at r1
    have r2 := rn_add_err M (isFloat64Unbounded_val f2.1) (isFloat64Unbounded_val (hg 2 a b))
    rw [← add_rn_val M f] at r2
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    set x := (g 0 a b).val
    set y := (g 1 a b).val
    set z := (g 2 a b).val
    set s1 := (M.add_rn (M.add_rn float64Zero (g 0 a b)) (g 1 a b)).val
    set s2 := (M.add_rn (M.add_rn (M.add_rn float64Zero (g 0 a b)) (g 1 a b)) (g 2 a b)).val
    have h1 : |s1 - (x + y)| ≤ u * (|x| + |y|) := r1.trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) u0)
    have s1b : |s1| ≤ (1 + u) * (|x| + |y|) := by
      have := abs_sub_abs_le_abs_sub s1 (x + y)
      have := abs_add_le x y
      linarith
    have h2 : |s2 - (s1 + z)| ≤ u * ((1 + u) * (|x| + |y|) + |z|) :=
      r2.trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add s1b le_rfl)) u0)
    have t := abs_sub_le s2 (s1 + z) (x + y + z)
    have e : s1 + z - (x + y + z) = s1 - (x + y) := by ring
    rw [e] at t
    have : 0 ≤ u * |z| := mul_nonneg u0 (abs_nonneg _)
    have : 0 ≤ u ^ 2 * |z| := mul_nonneg (sq_nonneg _) (abs_nonneg _)
    have ee : ((1 + u) ^ 2 - 1) * (|x| + |y| + |z|)
        = (u * ((1 + u) * (|x| + |y|) + |z|) + u * (|x| + |y|)) + (u * |z| + u ^ 2 * |z|) := by ring
    linarith
  have a1 := sum i j sf.1
  have a2 := sum j i sf.2
  set S := (merge_parts.gram_sum M g i j).val with hS
  set S' := (merge_parts.gram_sum M g j i).val with hS'
  set A := (M.add_rn (merge_parts.gram_sum M g i j) (merge_parts.gram_sum M g j i)).val with hA
  have v : (merge_parts.GH M g i j).val = M.rn (A / 2) := by
    unfold merge_parts.GH
    rw [div_rn_val M af isFin_float64Two (show (M.div_rn _ float64Two).IsFin from hf), val_float64Two]
  have r := rn_add_err M (isFloat64Unbounded_val sf.1) (isFloat64Unbounded_val sf.2)
  rw [← add_rn_val M af, ← hS, ← hS', ← hA] at r
  have h := half_err M (x := A) (by rw [hA]; exact isFloat64Unbounded_val af)
  set T := ∑ p, |(g p i j).val| with hT
  set T' := ∑ p, |(g p j i).val| with hT'
  set X := ∑ p, (g p i j).val with hX
  set X' := ∑ p, (g p j i).val with hX'
  have XT : |X| ≤ T := Finset.abs_sum_le_sum_abs _ _
  have XT' : |X'| ≤ T' := Finset.abs_sum_le_sum_abs _ _
  have Sb : ∀ s x t : ℝ, |s - x| ≤ ((1 + u) ^ 2 - 1) * t → |x| ≤ t → |s| ≤ (1 + u) ^ 2 * t := by
    intro s x t h1 h2
    have := abs_sub_abs_le_abs_sub s x
    have e : (1 + u) ^ 2 * t = ((1 + u) ^ 2 - 1) * t + t := by ring
    rw [e]; linarith
  have sb := Sb S X T a1 XT
  have sb' := Sb S' X' T' a2 XT'
  have r' : |A - (S + S')| ≤ u * ((1 + u) ^ 2 * T + (1 + u) ^ 2 * T') :=
    r.trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add sb sb')) u0)
  rw [v]
  have t := abs_sub_le (M.rn (A / 2)) (A / 2) ((X + X') / 2)
  have h3 : |A / 2 - (X + X') / 2|
      ≤ (u * ((1 + u) ^ 2 * T + (1 + u) ^ 2 * T') + ((1 + u) ^ 2 - 1) * T + ((1 + u) ^ 2 - 1) * T') / 2 := by
    rw [← sub_div, abs_div, abs_two]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have e : A - (X + X') = (A - (S + S')) + ((S - X) + (S' - X')) := by ring
    rw [e, add_assoc]
    exact (abs_add_le _ _).trans (add_le_add r' ((abs_add_le _ _).trans (add_le_add a1 a2)))
  have e : ((1 + u) ^ 3 - 1) * ((T + T') / 2)
      = (u * ((1 + u) ^ 2 * T + (1 + u) ^ 2 * T') + ((1 + u) ^ 2 - 1) * T + ((1 + u) ^ 2 - 1) * T') / 2 := by ring
  rw [e]
  linarith

private lemma swap_sum {k : ℕ} (y z : Fin k → ℝ) (f : Fin k → Fin k → ℝ) (h : ∀ i j, y i * z j = y j * z i) :
    ∑ i, ∑ j, y i * z j * ((f i j + f j i) / 2) = ∑ i, ∑ j, y i * z j * f i j := by
  have c : ∑ i, ∑ j, y i * z j * f j i = ∑ i, ∑ j, y i * z j * f i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h j i]
  have e : ∀ i j, y i * z j * ((f i j + f j i) / 2) = (y i * z j * f i j) / 2 + (y i * z j * f j i) / 2 :=
    fun i j => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [c]; ring

private lemma single_sum {k : ℕ} (f : Fin k → Fin k → ℝ) (i : Fin k) :
    ∑ a, ∑ b, (Pi.single i (1 : ℝ) : Fin k → ℝ) a * (Pi.single i (1 : ℝ) : Fin k → ℝ) b * f a b = f i i := by
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp
  · intro b _ h; simp [h]
  · simp
  · intro a _ h; simp [h]
  · simp

private lemma single_sq {k : ℕ} (i : Fin k) : ∑ a, (Pi.single i (1 : ℝ) : Fin k → ℝ) a ^ 2 = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ h; simp [h]
  · simp

private lemma card_sq {k : ℕ} (hk : k ≤ 1000) (y : Fin k → ℝ) :
    ∑ i, ∑ j, |y i| * |y j| ≤ 1000 * ∑ i, y i ^ 2 := by
  rw [← Finset.sum_mul_sum, ← sq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1 : ℝ)) fun i => |y i|
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (Finset.sum_nonneg fun i _ => sq_nonneg _))

theorem merge_parts.GH.contract : merge_parts.GH.Contract := by
  intro M k g G n1 n2 n1p n2p hP hn1 hn2 hk hN hf htr
  have u0 := u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have fin := fun p => (hP p).fin
  have ent := fun i j => GH_entry M g fin i j (hf i j)
  have sym : ∀ i j, merge_parts.GH M g i j = merge_parts.GH M g j i := by
    intro i j
    have h1 := (ent i j).2.2.1
    have h2 := (ent j i).2.2.1
    have e : M.add_rn (merge_parts.gram_sum M g i j) (merge_parts.gram_sum M g j i)
        = M.add_rn (merge_parts.gram_sum M g j i) (merge_parts.gram_sum M g i j) := by
      rw [add_rn_finite M (ent i j).1 (ent i j).2.1, add_rn_finite M (ent i j).2.1 (ent i j).1, add_comm]
    unfold merge_parts.GH
    rw [e]
  set trG := ∑ i, ∑ p, G p i i with htrG
  have trG0 : 0 ≤ trG := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => (hP p).diag i
  have n20 : (3 : ℝ) ≤ n2 := by exact_mod_cast le_trans (Nat.le_add_left 3 _) hn2
  have k9 : ((n1 : ℝ) + n2 + 9) * u ≤ 52001 / 10 ^ 15 := by
    have e : ((n1 : ℝ) + n2 + 9) * u = (n1 + n2 + 1) * u + 8 * u := by ring
    have c : 8 * u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
    linarith
  have main : ∀ y : Fin k → ℝ, |∑ i, ∑ j, y i * y j * ((∑ p, G p i j) - (merge_parts.GH M g i j).val)|
      ≤ (((n1 : ℝ) + n2 + 9) * u * trG + 1 / 10 ^ 289) * ∑ i, y i ^ 2 := by
    intro y
    set Y2 := ∑ i, y i ^ 2 with hY2
    have Y20 : 0 ≤ Y2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    set X : Fin k → Fin k → ℝ := fun i j => ∑ p, (g p i j).val with hX
    set T : Fin k → Fin k → ℝ := fun i j => ∑ p, |(g p i j).val| with hT
    set c3 := (1 + u) ^ 3 - 1 with hc3
    have c30 : 0 ≤ c3 := by
      have := one_le_pow₀ (show (1 : ℝ) ≤ 1 + u by linarith) (n := 3)
      linarith
    have c3u : c3 * (1001 / 1000) ≤ 3004 / 1000 * u := by rw [hc3]; unfold u; norm_num
    -- the parts
    have part : |∑ i, ∑ j, y i * y j * ((∑ p, G p i j) - X i j)|
        ≤ (((n1 : ℝ) + n2 + 5) * u * trG + 3 / 10 ^ 290) * Y2 := by
      have e : ∑ i, ∑ j, y i * y j * ((∑ p, G p i j) - X i j)
          = ∑ p, ∑ i, ∑ j, y i * y j * (G p i j - (g p i j).val) := by
        simp only [hX, ← Finset.sum_sub_distrib, Finset.mul_sum]
        symm
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [e]
      have each : ∀ p, |∑ i, ∑ j, y i * y j * (G p i j - (g p i j).val)|
          ≤ (((n1 : ℝ) + n2 + 5) * u * (∑ i, G p i i) + 1 / 10 ^ 290) * Y2 := by
        intro p
        refine le_trans ?_ (((hP p).diff y).trans (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) Y20))
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
          rw [abs_mul, abs_mul]
        · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ u0)
            (Finset.sum_nonneg fun i _ => (hP p).diag i)
          have a : n2p p + 3 ≤ n2 := le_trans (Nat.add_le_add_right
            (Finset.single_le_sum (fun q _ => Nat.zero_le (n2p q)) (Finset.mem_univ p)) 3) hn2
          have b := hn1 p
          have : n1p p + n2p p + 8 ≤ n1 + n2 + 5 := by omega
          exact_mod_cast this
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => each p).trans (le_of_eq ?_))
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, ← htrG, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    -- the roundings
    have size : ∑ i, ∑ j, |y i| * |y j| * T i j ≤ (1001 / 1000 * trG + 3 / 10 ^ 290) * Y2 := by
      have e : ∑ i, ∑ j, |y i| * |y j| * T i j = ∑ p, ∑ i, ∑ j, |y i| * |y j| * |(g p i j).val| := by
        simp only [hT, Finset.mul_sum]
        symm
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [e]
      refine (Finset.sum_le_sum fun p _ => (hP p).size y).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, ← htrG, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have round : |∑ i, ∑ j, y i * y j * ((X i j + X j i) / 2 - (merge_parts.GH M g i j).val)|
        ≤ c3 * (∑ i, ∑ j, |y i| * |y j| * T i j) + etaMin / 2 * (1000 * Y2) := by
      have h1 : |∑ i, ∑ j, y i * y j * ((X i j + X j i) / 2 - (merge_parts.GH M g i j).val)|
          ≤ ∑ i, ∑ j, |y i| * |y j| * (c3 * ((T i j + T j i) / 2) + etaMin / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (ent i j).2.2.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have e : ∑ i, ∑ j, |y i| * |y j| * (c3 * ((T i j + T j i) / 2) + etaMin / 2)
          = c3 * (∑ i, ∑ j, |y i| * |y j| * ((T i j + T j i) / 2))
            + etaMin / 2 * ∑ i, ∑ j, |y i| * |y j| := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e, swap_sum (fun i => |y i|) (fun i => |y i|) T (fun i j => mul_comm _ _)] at h1
      exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (card_sq hk y) (by linarith)))
    have split : ∑ i, ∑ j, y i * y j * ((∑ p, G p i j) - (merge_parts.GH M g i j).val)
        = (∑ i, ∑ j, y i * y j * ((∑ p, G p i j) - X i j))
          + ∑ i, ∑ j, y i * y j * ((X i j + X j i) / 2 - (merge_parts.GH M g i j).val) := by
      have s := swap_sum y y X (fun i j => mul_comm _ _)
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [s]; ring
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add part (round.trans
      (add_le_add (mul_le_mul_of_nonneg_left size c30) le_rfl))))  |>.trans ?_
    have h2 := mul_le_mul_of_nonneg_right c3u (mul_nonneg trG0 Y20)
    have c31 : c3 ≤ 1 := by rw [hc3]; unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_right c31 (mul_nonneg (show (0 : ℝ) ≤ 3 / 10 ^ 290 by positivity) Y20)
    have h4 : etaMin / 2 * 1000 ≤ 1 / 10 ^ 290 := by
      have h5 : (1 : ℝ) / 10 ^ 323 * 1000 ≤ 1 / 10 ^ 290 := by
        rw [show (323 : ℕ) = 290 + 33 from rfl, pow_add]
        have e : (1 : ℝ) / (10 ^ 290 * 10 ^ 33) * 1000 = (1000 / 10 ^ 33) * (1 / 10 ^ 290) := by
          generalize (10 : ℝ) ^ 290 = B
          ring
        rw [e]
        exact mul_le_of_le_one_left (by positivity) (by norm_num)
      have := eta_tiny
      linarith
    have h6 := mul_le_mul_of_nonneg_right h4 Y20
    have z : (1 : ℝ) / 10 ^ 289 = 10 * (1 / 10 ^ 290) := by
      have h : (10 : ℝ) ^ 290 = 10 ^ 289 * 10 := pow_succ 10 289
      rw [h]
      generalize (10 : ℝ) ^ 289 = B
      ring
    have h7 : (3004 / 1000 * u + ((n1 : ℝ) + n2 + 5) * u) * (trG * Y2) ≤ ((n1 : ℝ) + n2 + 9) * u * (trG * Y2) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg trG0 Y20)
      have e : 3004 / 1000 * u + ((n1 : ℝ) + n2 + 5) * u = ((n1 : ℝ) + n2 + 8004 / 1000) * u := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) u0
    have e1 : (((n1 : ℝ) + n2 + 9) * u * trG + 1 / 10 ^ 289) * Y2
        = ((n1 : ℝ) + n2 + 9) * u * (trG * Y2) + 10 * (1 / 10 ^ 290 * Y2) := by rw [z]; ring
    have e2 : c3 * ((1001 / 1000 * trG + 3 / 10 ^ 290) * Y2)
        = c3 * (1001 / 1000) * (trG * Y2) + c3 * (3 / 10 ^ 290 * Y2) := by ring
    have e3 : (((n1 : ℝ) + n2 + 5) * u * trG + 3 / 10 ^ 290) * Y2
        = ((n1 : ℝ) + n2 + 5) * u * (trG * Y2) + 3 * (1 / 10 ^ 290 * Y2) := by ring
    have e4 : (3 : ℝ) / 10 ^ 290 * Y2 = 3 * (1 / 10 ^ 290 * Y2) := by ring
    have P0 : 0 ≤ 1 / 10 ^ 290 * Y2 := mul_nonneg (by positivity) Y20
    rw [e1, e2, e3]
    have e5 : etaMin / 2 * (1000 * Y2) = etaMin / 2 * 1000 * Y2 := by ring
    linarith
  refine ⟨sym, main, fun y => (main y).trans ?_⟩
  have Y20 : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ Y20
  set trH := ∑ i, (merge_parts.GH M g i i).val with htrH
  -- the trace of `G` is close to the trace of `GH`
  have diag : ∀ i, (∑ p, G p i i) - (merge_parts.GH M g i i).val
      ≤ ((n1 : ℝ) + n2 + 9) * u * trG + 1 / 10 ^ 289 := by
    intro i
    have h := main (Pi.single i 1)
    rw [single_sum (fun a b => (∑ p, G p a b) - (merge_parts.GH M g a b).val) i, single_sq, mul_one] at h
    exact (le_abs_self _).trans h
  have tr : trG - trH ≤ 1000 * (52001 / 10 ^ 15 * trG + 1 / 10 ^ 289) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => diag i
    rw [Finset.sum_sub_distrib, ← htrG, ← htrH, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    refine h.trans (mul_le_mul (by exact_mod_cast hk) (add_le_add (mul_le_mul_of_nonneg_right k9 trG0) le_rfl)
      (add_nonneg (mul_nonneg (mul_nonneg (by positivity) u0) trG0) (by positivity)) (by norm_num))
  have small : (1 : ℝ) / 10 ^ 289 ≤ 1 / 10 ^ 30 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h1 : trG ≤ (1 + 1 / 10 ^ 7) * trH + 1 / 10 ^ 26 := by linarith
  have h2 := mul_le_mul_of_nonneg_right k9 trG0
  have h3 : 52001 / 10 ^ 15 * trG ≤ 52001 / 10 ^ 15 * ((1 + 1 / 10 ^ 7) * trH + 1 / 10 ^ 26) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  linarith

/-! ### `positive_definite` -/

theorem positive_definite.contract : positive_definite.Contract := by
  intro n
  induction n with
  | zero =>
    intro A _ _ y hy
    exact absurd (funext fun i => i.elim0) hy
  | succ n ih =>
    intro A hs hp y hy
    obtain ⟨a0, hp⟩ := hp
    set a := A 0 0 with ha
    set z : Fin n → ℝ := fun i => y i.succ with hz
    set r : ℝ := ∑ j, A 0 j.succ * z j with hr
    set B : Fin n → Fin n → ℝ := fun i j => A i.succ j.succ - A i.succ 0 / a * A 0 j.succ with hB
    have Bs : ∀ i j, B i j = B j i := fun i j => by
      simp only [hB, hs i.succ j.succ, hs i.succ 0, hs j.succ 0]; ring
    have r2 : ∑ i, ∑ j, z i * (A i.succ 0 / a * A 0 j.succ) * z j = r ^ 2 / a := by
      have e : ∀ i j, z i * (A i.succ 0 / a * A 0 j.succ) * z j
          = (A 0 i.succ * z i) * (A 0 j.succ * z j) / a := fun i j => by rw [hs i.succ 0]; ring
      simp only [e, ← Finset.sum_div, ← Finset.sum_mul_sum, ← hr, sq]
    have form : ∑ i, ∑ j, y i * A i j * y j
        = a * (y 0 + r / a) ^ 2 + ∑ i, ∑ j, z i * B i j * z j := by
      have row : ∑ j : Fin n, y 0 * A 0 j.succ * y j.succ = y 0 * r := by
        rw [hr, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [hz]; ring
      have col : ∑ i : Fin n, y i.succ * A i.succ 0 * y 0 = y 0 * r := by
        rw [hr, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hs j.succ 0]; simp only [hz]; ring
      have rest : ∑ i, ∑ j, z i * B i j * z j
          = (∑ i : Fin n, ∑ j : Fin n, y i.succ * A i.succ j.succ * y j.succ) - r ^ 2 / a := by
        rw [← r2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [hB, hz]; ring
      rw [rest, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [fun i : Fin n => Fin.sum_univ_succ fun j => y i.succ * A i.succ j * y j]
      rw [Finset.sum_add_distrib, row, col, ← ha]
      have : a ≠ 0 := a0.ne'
      field_simp
      ring
    rw [form]
    have sq0 : 0 ≤ a * (y 0 + r / a) ^ 2 := mul_nonneg a0.le (sq_nonneg _)
    by_cases zz : z = 0
    · have r0 : r = 0 := by simp [hr, zz]
      have y0 : y 0 ≠ 0 := by
        intro h
        refine hy (funext fun i => ?_)
        refine Fin.cases h (fun j => ?_) i
        exact congrFun zz j
      have B0 : ∑ i, ∑ j, z i * B i j * z j = 0 := by simp [zz]
      rw [r0, B0, zero_div, add_zero, add_zero]
      exact mul_pos a0 (by positivity)
    · exact add_pos_of_nonneg_of_pos sq0 (ih B Bs hp z zz)

/-! ### The step -/

private lemma exact_bounds (M : ArithModel) {x : Float64Val} {q : ℚ} (h : q ∈ _exact M x) (h0 : x.IsFin → 0 ≤ x.val) :
    x.IsFin ∧ 0 ≤ x.val ∧ 0 ≤ (q : ℝ) ∧ (1 - u) * x.val - etaMin / 2 ≤ (q : ℝ) ∧
      (q : ℝ) ≤ (1 + u) * x.val + etaMin / 2 := by
  have u0 := u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  obtain ⟨hf, hq, hn, hs, hz⟩ := _exact.contract M x q h
  have x0 := h0 hf
  have half : (2 : ℝ) ^ (-1075 : ℤ) = etaMin / 2 := by
    unfold etaMin
    rw [show (-1075 : ℤ) = -1074 - 1 by norm_num, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have err : |(q : ℝ) - x.val| ≤ u * x.val + etaMin / 2 := by
    have ux : 0 ≤ u * x.val := mul_nonneg u0 x0
    rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) |x.val| with c | c
    · have := hn c
      rw [abs_of_nonneg x0] at this
      linarith
    · have := hs c
      rw [half] at this
      linarith
  have e := abs_le.1 err
  refine ⟨hf, x0, ?_, by linarith [e.1], by linarith [e.2]⟩
  rcases eq_or_lt_of_le x0 with c | c
  · rw [hz c.symm]; simp
  by_contra neg
  have : M.rn (q : ℝ) ≤ 0 := by
    have := rn_mono M (le_of_lt (not_le.1 neg))
    rwa [rn_zero] at this
  rw [hq] at this
  linarith

private lemma sqrt_sub (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a - b) := by
  rw [sub_le_iff_le_add]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rcases le_total b a with h | h
  · rw [add_sq, Real.sq_sqrt (sub_nonneg.2 h), Real.sq_sqrt hb]
    have := mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (a - b))) (Real.sqrt_nonneg b)
    linarith
  · rw [Real.sqrt_eq_zero'.2 (sub_nonpos.2 h), zero_add, Real.sq_sqrt hb]; exact h

private lemma pow_half_low {x r : Float64Val} (h : r ∈ pow_half x) (rf : r.IsFin) :
    x.IsFin ∧ 0 ≤ x.val ∧ (1 - 3 * u) * Real.sqrt x.val ≤ r.val ∧ 0 ≤ r.val := by
  obtain ⟨xf, x0, e⟩ := h rf
  have e' := (abs_le.1 e).1
  have c : (0 : ℝ) ≤ 1 - 3 * u := by unfold u; norm_num
  have l : (1 - 3 * u) * Real.sqrt x.val ≤ r.val := by linarith
  exact ⟨xf, x0, l, le_trans (mul_nonneg c (Real.sqrt_nonneg _)) l⟩

/-- A square root of a number that is at least `y` less a few smallest doubles. -/
private lemma pow_half_of {x r : Float64Val} (h : r ∈ pow_half x) (rf : r.IsFin) {y : ℝ}
    (hy : x.IsFin → 0 ≤ x.val → y - 8 * etaMin ≤ x.val) :
    (1 - 3 * u) * Real.sqrt y - 1 / 10 ^ 160 ≤ r.val ∧ 0 ≤ r.val := by
  obtain ⟨xf, x0, l, r0⟩ := pow_half_low h rf
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have c : (0 : ℝ) ≤ 1 - 3 * u := by unfold u; norm_num
  have c1 : 1 - 3 * u ≤ 1 := by have := u_nonneg; linarith
  have tau : Real.sqrt (8 * etaMin) ≤ 1 / 10 ^ 160 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : 8 * (1 / 10 ^ 323 : ℝ) ≤ (1 / 10 ^ 160) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul, show (323 : ℕ) = 160 * 2 + 3 from rfl, pow_add]
      have e : (8 : ℝ) * (1 / (10 ^ (160 * 2) * 10 ^ 3)) = (8 / 10 ^ 3) * (1 / 10 ^ (160 * 2)) := by
        generalize (10 : ℝ) ^ (160 * 2) = B
        ring
      rw [e]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    have := eta_tiny
    linarith
  refine ⟨le_trans ?_ l, r0⟩
  have s1 := sqrt_sub y (show 0 ≤ 8 * etaMin by linarith)
  have s2 := Real.sqrt_le_sqrt (hy xf x0)
  have s3 : Real.sqrt y - 1 / 10 ^ 160 ≤ Real.sqrt x.val := by linarith
  have h2 := mul_le_mul_of_nonneg_left s3 c
  have h3 : (1 - 3 * u) * (1 / 10 ^ 160) ≤ 1 / 10 ^ 160 := mul_le_of_le_one_left (by positivity) c1
  linarith

private lemma python_low {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : r ∈ python_sum x) (rf : r.IsFin)
    (h0 : (∀ i, (x i).IsFin) → ∀ i, 0 ≤ (x i).val) (hn : (n : ℝ) + 10 ≤ 10000) :
    (∀ i, (x i).IsFin) ∧ (1 - ((n : ℝ) + 10) * u) * ∑ i, (x i).val ≤ r.val ∧ 0 ≤ r.val := by
  obtain ⟨xf, e⟩ := h rf
  have e' := (abs_le.1 (e (h0 xf))).1
  have S0 : 0 ≤ ∑ i, (x i).val := Finset.sum_nonneg fun i _ => h0 xf i
  have c : 0 ≤ 1 - ((n : ℝ) + 10) * u := by
    have h1 := mul_le_mul_of_nonneg_right hn u_nonneg
    have h2 : 10000 * u ≤ 1 := by unfold u; norm_num
    linarith
  have l : (1 - ((n : ℝ) + 10) * u) * ∑ i, (x i).val ≤ r.val := by linarith
  exact ⟨xf, l, le_trans (mul_nonneg c S0) l⟩

/-- Minkowski for two vectors of numbers that are not negative. -/
private lemma minkowski {ι : Type} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have A0 : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have B0 : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have cs := Real.sum_mul_le_sqrt_mul_sqrt s a b
  have e : ∑ i ∈ s, (a i + b i) ^ 2 = (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + ∑ i ∈ s, b i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, add_sq, Real.sq_sqrt A0, Real.sq_sqrt B0]
  linarith

/-- A combination of vectors. -/
private lemma comb_le {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (y : Fin k → ℝ) (D : Fin k → E)
    {S : ℝ} (h : ∑ h, ‖D h‖ ^ 2 ≤ S) : ‖∑ h, y h • D h‖ ≤ Real.sqrt (∑ i, y i ^ 2) * Real.sqrt S := by
  refine (norm_sum_le _ _).trans ?_
  have e : ∀ i, ‖y i • D i‖ = |y i| * ‖D i‖ := fun i => by rw [norm_smul, Real.norm_eq_abs]
  simp only [e]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |y i|) fun i => ‖D i‖
  simp only [sq_abs] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _))

/-- The hypotheses of the statement on the step can hold together: one hold, no cell, `G = 1`. The data serve both
cases: with the `rX` found here, and with `rX = 0` (no columns). -/
example (M : ArithModel) : ∃ (g : Fin 3 → Fin 1 → Fin 1 → Float64Val) (G : Fin 3 → Fin 1 → Fin 1 → ℝ)
    (tl r2 : Fin 3 → Float64Val) (rX : Float64Val)
    (_ : Fields ℝ (nc := 0) (nm := 0) (nK := 0) (fun a => a.elim0) (fun q => q.elim0) G tl r2 (fun _ => 0)
      (fun _ => 0)),
    (∀ p, PartGram 1 (g p) (G p) 0 0) ∧ (((0 : ℕ) : ℝ) + (3 : ℕ) + 1) * u ≤ 52 / 10 ^ 12 ∧
    18 / 10 ^ 5 < ∑ i, (merge_parts.GH M g i i).val ∧
    (1 + 9 / 10 ^ 10) * ((0 : ℝ) + 98 / 100 / 10 ^ 30) ≤ rX.val ∧
    (float64Zero.val = 0 ∧ ∀ p, (r2 p).val = 0) ∧ (1 : ℚ) / 10 ^ 100 ≤ 39 / 50 := by
  have zf := isFin_float64Zero
  have of' := isFin_float64One
  have one_le : (1 : ℝ) ≤ omegaMax := le_trans (by norm_num) (two_zpow_le_omegaMax (e := 0) (by norm_num))
  have two_le : (2 : ℝ) ≤ omegaMax := le_trans (by norm_num) (two_zpow_le_omegaMax (e := 1) (by norm_num))
  have f2 : IsFloat64Unbounded 2 := by simpa using isFloat64Unbounded_zpow (e := 1) (by norm_num)
  set g : Fin 3 → Fin 1 → Fin 1 → Float64Val := fun p _ _ => if p = 0 then float64One else float64Zero with hg
  set G : Fin 3 → Fin 1 → Fin 1 → ℝ := fun p _ _ => if p = 0 then 1 else 0 with hG
  have gv : ∀ p i j, (g p i j).IsFin ∧ (g p i j).val = G p i j ∧ 0 ≤ G p i j := by
    intro p i j
    simp only [hg, hG]
    split
    exacts [⟨of', val_float64One, zero_le_one⟩, ⟨zf, val_float64Zero, le_rfl⟩]
  have addz : ∀ a b : Float64Val, a.IsFin → b.IsFin → ∀ z : ℝ, a.val + b.val = z → IsFloat64Unbounded z →
      |z| ≤ omegaMax → (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = z := by
    intro a b ha hb z e hz hz'
    have f : (M.add_rn a b).IsFin := (add_rn_isFin_iff M).2 ⟨ha, hb, by rw [e, rn_of_unbounded M hz]; exact hz'⟩
    exact ⟨f, by rw [add_rn_val M f, e, rn_of_unbounded M hz]⟩
  have u1 : IsFloat64Unbounded 1 := by simpa using isFloat64Unbounded_zpow (e := 0) (by norm_num)
  have a1 : |(1 : ℝ)| ≤ omegaMax := by rw [abs_one]; exact one_le
  have a2 : |(2 : ℝ)| ≤ omegaMax := by rw [abs_two]; exact two_le
  have S : (merge_parts.gram_sum M g 0 0).IsFin ∧ (merge_parts.gram_sum M g 0 0).val = 1 := by
    have h0 : g 0 0 0 = float64One := rfl
    have h1 : g 1 0 0 = float64Zero := rfl
    have h2 : g 2 0 0 = float64Zero := rfl
    unfold merge_parts.gram_sum
    rw [h0, h1, h2]
    have s1 := addz float64Zero float64One zf of' 1 (by rw [val_float64Zero, val_float64One, zero_add]) u1 a1
    have s2 := addz _ float64Zero s1.1 zf 1 (by rw [s1.2, val_float64Zero, add_zero]) u1 a1
    exact addz _ float64Zero s2.1 zf 1 (by rw [s2.2, val_float64Zero, add_zero]) u1 a1
  have GH1 : (merge_parts.GH M g 0 0).val = 1 := by
    have s := addz _ _ S.1 S.1 2 (by rw [S.2]; norm_num) f2 a2
    have two0 : float64Two.val ≠ 0 := by rw [val_float64Two]; norm_num
    have q : (M.add_rn (merge_parts.gram_sum M g 0 0) (merge_parts.gram_sum M g 0 0)).val / float64Two.val = 1 := by
      rw [s.2, val_float64Two]; norm_num
    have f : (M.div_rn (M.add_rn (merge_parts.gram_sum M g 0 0) (merge_parts.gram_sum M g 0 0)) float64Two).IsFin := by
      rw [div_rn_finite M s.1 isFin_float64Two two0, roundRNVal_isFin_iff, q, rn_one]
      exact a1
    unfold merge_parts.GH
    rw [div_rn_val M s.1 isFin_float64Two f, q, rn_one]
  have rx := lit_ge M (x := 1 / 10 ^ 29) (by norm_num) (by norm_num)
  let F : Fields ℝ (nc := 0) (nm := 0) (nK := 0) (fun a => a.elim0) (fun q => q.elim0) G (fun _ => float64Zero)
      (fun _ => float64Zero) (fun _ => 0) (fun _ => 0) :=
    { Np := fun p y => if p = 0 then |y 0| else 0
      T := fun _ => 0
      errK := fun K => K.elim0
      partK := fun K => K.elim0
      sK := fun K => K.elim0
      Lam := 0
      parts := fun y => by
        simp only [smul_zero, Finset.sum_const_zero, norm_zero]
        rw [zero_pow (by norm_num)]
        exact Finset.sum_nonneg fun p _ => sq_nonneg _
      Np_le := fun p y => by
        simp only [hG, Real.sqrt_zero, mul_zero, add_zero]
        split
        · refine ⟨abs_nonneg _, ?_⟩
          simp only [Fin.sum_univ_one, mul_one]
          rw [Real.sqrt_mul_self_eq_abs]
        · exact ⟨le_rfl, Real.sqrt_nonneg _⟩
      T_nonneg := fun _ => le_rfl
      tl_ge := fun _ => ⟨zf, by rw [val_float64Zero, mul_zero], Or.inl val_float64Zero⟩
      D_le := by simp
      nK_le := by norm_num
      errK_nonneg := fun K => K.elim0
      sK_le := fun K => K.elim0
      P_le := by simp
      r2_ge := fun _ => ⟨zf, by rw [val_float64Zero], by simp [val_float64Zero]⟩
      Lam_nonneg := le_rfl
      Lam_le := by positivity }
  refine ⟨g, G, fun _ => float64Zero, fun _ => float64Zero, lit M (1 / 10 ^ 29), F, fun p => ?_,
    by unfold u; norm_num, ?_, ?_, ⟨val_float64Zero, fun _ => val_float64Zero⟩, by norm_num⟩
  · have G0 := fun i j => (gv p i j).2.2
    refine ⟨fun i j => (gv p i j).1, fun i => G0 i i, fun y => ?_,
      fun i => nonNegOrInf_of_fin (gv p i i).1 (by rw [(gv p i i).2.1]; exact G0 i i), fun y => ?_, fun y => ?_⟩
    · simp only [Fin.sum_univ_one]
      exact mul_nonneg (mul_self_nonneg _) (G0 0 0)
    · simp only [(gv p _ _).2.1, sub_self, abs_zero, mul_zero, Finset.sum_const_zero]
      refine mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) u_nonneg)
        (Finset.sum_nonneg fun i _ => G0 i i)) (by positivity)) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    · simp only [Fin.sum_univ_one, (gv p _ _).2.1, abs_of_nonneg (G0 0 0)]
      rw [← sq, sq_abs]
      have h1 : G p 0 0 ≤ 1001 / 1000 * G p 0 0 + 1 / 10 ^ 290 := by
        have := G0 0 0
        have : (0 : ℝ) ≤ 1 / 10 ^ 290 := by positivity
        linarith
      rw [mul_comm (1001 / 1000 * G p 0 0 + 1 / 10 ^ 290)]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  · rw [Fin.sum_univ_one, GH1]; norm_num
  · rw [rx.2.1, zero_add]
    have h : (1 - u) * (1 / 10 ^ 29) ≤ M.rn (1 / 10 ^ 29) := by rw [← rx.2.1]; exact rx.2.2
    refine le_trans ?_ h
    unfold u; norm_num

/-! `merge_parts.errors.contract` is proved in `MergeErrorsProofs.lean`, `merge_parts.contract` in `MergeProofs.lean`,
the results that exist and the two joined inequalities in `MergeExists.lean`. -/

end holds.merge

#print axioms holds.merge._exact.exists_result
#print axioms holds.merge._exact.contract
#print axioms holds.merge.merge_parts.GH.contract
#print axioms holds.merge.positive_definite.contract
