import Audit.Common.Assumptions
import Audit.Common.Float
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# `adjoint/adjoint_defect.py`: `prepare` (one step), `evaluate` (one step)

Page: `adjoint_defect.md`. A helper file beside `adjoint_defect.lean`, which has `amplitudes` and `synthesis`.
`dual_norm_bounds` is in `AdjointBoundsNorms.lean`, `AdjointFormulas.slots` in `AdjointBoundsSlots.lean`.
Each statement stands first as `<Function>.Contract`.

* `prepare`: lines 592-596, `kappa_bound = float(bound) * UP`.
* `evaluate`: line 639 in the loop 629-639, `S += S1`, the rounded sum over the cells.

Not in Lean: the grid, the plans, the dry run, the second calculation of lines 640-652, `with_memory_retry`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

/-! ## `prepare`, lines 592-596 -/

/-- `UP = 1 + 1e-9` (line 26), in doubles. -/
noncomputable def prepare.UP (M : ArithModel) : Float64Val := M.add_rn (lit M 1) (lit M (1 / 10 ^ 9))

/-- Lines 592-596. `bound` is the exact number `kappa_bound` of `D`, or the exact sum of `|dbeta_i| r_i`.
`float(bound)` is the nearest double; it raises if the number is too large. The result is `grid.kappa_bound`. -/
noncomputable def prepare (M : ArithModel) (bound : ℝ) : Prog Float64Val := do
  Prog.require (|M.rn bound| ≤ omegaMax)
  pure (M.mul_rn (lit M bound) (prepare.UP M))

/-- The stored `kappa_bound` is not below the exact bound, up to `eta = 2^-1074` for a bound below `2^-1022`; and
it is 0 if the bound is 0. -/
def prepare.Contract : Prop :=
  ∀ (M : ArithModel) (bound : ℝ), 0 ≤ bound → ∀ K ∈ prepare M bound,
    NonNegOrInf K ∧ (K.IsFin → bound - etaMin ≤ K.val ∧ ((2 : ℝ) ^ (-1022 : ℤ) ≤ bound → bound ≤ K.val) ∧
      (bound = 0 → K.val = 0))

lemma ten_two : (10 : ℝ) ^ 200 ≤ 2 ^ 800 := by
  have : (10 : ℝ) ^ 200 ≤ (2 ^ 4) ^ 200 := pow_le_pow_left₀ (by norm_num) (by norm_num) 200
  rwa [← pow_mul] at this

lemma two_neg_le {n : ℕ} (hn : 800 ≤ n) : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 / 10 ^ 200 := by
  rw [zpow_neg, zpow_natCast, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) (ten_two.trans (pow_le_pow_right₀ one_le_two hn))

lemma small_normal {x : ℝ} (h : (1 : ℝ) / 10 ^ 200 ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x :=
  (two_neg_le (n := 1022) (by norm_num)).trans h

lemma up_facts (M : ArithModel) : (prepare.UP M).IsFin ∧ 1 + 9 / 10 ^ 10 ≤ (prepare.UP M).val ∧
    (prepare.UP M).val ≤ 1 + 11 / 10 ^ 10 := by
  have one : lit M 1 = float64One := roundRNVal_eq_self M isFloat64_one
  have small : |(1 : ℝ) / 10 ^ 9| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]
    exact le_trans (by norm_num) one_le_omegaMax
  obtain ⟨ef, ev⟩ := lit_val M small
  have nine : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 9 := small_normal (by norm_num)
  have e1 := rn_ge_of_normal M nine
  have e2 := rn_le_of_normal M nine
  rw [← ev] at e1 e2
  set e := (lit M (1 / 10 ^ 9)).val with he
  have ul := u_le
  have un := u_nonneg
  have eLow : 99 / 10 ^ 11 ≤ e := by
    have : u ≤ 1 / 100 := ul.trans (by norm_num)
    nlinarith
  have eHigh : e ≤ 101 / 10 ^ 11 := by
    have : u ≤ 1 / 100 := ul.trans (by norm_num)
    nlinarith
  have sumle : |1 + e| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [eLow, eHigh]
  have finite : (prepare.UP M).IsFin := by
    unfold prepare.UP
    rw [one, add_rn_finite M isFin_float64One ef, roundRNVal_isFin_iff, val_float64One, ← he]
    exact (abs_rn_le_of_abs_le M isFloat64_two.1 sumle).trans two_le_omegaMax
  have val : (prepare.UP M).val = M.rn (1 + e) := by
    unfold prepare.UP at finite ⊢
    rw [add_rn_val M finite, one, val_float64One]
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 + e := small_normal (x := 1 + e) (le_trans (show (1 : ℝ) / 10 ^ 200 ≤ 1 by norm_num) (by linarith [eLow]))
  have l := rn_ge_of_normal M normal
  have h := rn_le_of_normal M normal
  refine ⟨finite, ?_, ?_⟩
  · rw [val]
    have : u * (1 + e) ≤ 1 / 10 ^ 15 * 2 := mul_le_mul ul (by linarith) (by linarith) (by norm_num)
    have e3 : 1 / 10 ^ 9 - 1 / 10 ^ 20 ≤ e := by
      have : u * (1 / 10 ^ 9) ≤ 1 / 10 ^ 15 * (1 / 10 ^ 9) := mul_le_mul_of_nonneg_right ul (by norm_num)
      linarith
    linarith
  · rw [val]
    have : u * (1 + e) ≤ 1 / 10 ^ 15 * 2 := mul_le_mul ul (by linarith) (by linarith) (by norm_num)
    have e3 : e ≤ 1 / 10 ^ 9 + 1 / 10 ^ 20 := by
      have : u * (1 / 10 ^ 9) ≤ 1 / 10 ^ 15 * (1 / 10 ^ 9) := mul_le_mul_of_nonneg_right ul (by norm_num)
      linarith
    linarith

theorem prepare.exists_result (M : ArithModel) {bound : ℝ} (h : |M.rn bound| ≤ omegaMax) :
    ∃ K, K ∈ prepare M bound :=
  Prog.exists_bind (Prog.exists_require h) fun _ _ => Prog.exists_pure _

theorem prepare.contract : prepare.Contract := by
  intro M bound b0 K call
  unfold prepare at call
  obtain ⟨_, fits, call⟩ := Prog.mem_bind.1 call
  obtain rfl := Prog.mem_pure.1 call
  have ff : (lit M bound).IsFin := (roundRNVal_isFin_iff M).2 fits
  have fv : (lit M bound).val = M.rn bound := roundRNVal_val M ff
  have f0 : 0 ≤ (lit M bound).val := fv ▸ rn_nonneg M b0
  obtain ⟨uf, ulow, uhigh⟩ := up_facts M
  have u0 : (0 : ℝ) ≤ (prepare.UP M).val := le_trans (by norm_num) ulow
  refine ⟨nonNegOrInf_mul_rn M (nonNegOrInf_of_fin ff f0) (nonNegOrInf_of_fin uf u0), fun fin => ?_⟩
  have kv : (M.mul_rn (lit M bound) (prepare.UP M)).val = M.rn ((lit M bound).val * (prepare.UP M).val) :=
    mul_rn_val M fin
  have ge : (lit M bound).val ≤ (M.mul_rn (lit M bound) (prepare.UP M)).val := by
    rw [kv]
    exact le_rn_of_le M (isFloat64Unbounded_val ff)
      (le_mul_of_one_le_right f0 (le_trans (by norm_num) ulow))
  have ul := u_le
  have un := u_nonneg
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ bound → bound ≤ (M.mul_rn (lit M bound) (prepare.UP M)).val := by
    intro normal
    have f1 := rn_ge_of_normal M normal
    rw [← fv] at f1
    have factor : 1 ≤ (1 - u) * (1 - u) * (1 + 9 / 10 ^ 10) := by
      have h : 1 - 2 / 10 ^ 15 ≤ (1 - u) * (1 - u) := by nlinarith
      have := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 1 + 9 / 10 ^ 10 by norm_num)
      exact le_trans (by norm_num) this
    have prod : (1 - u) * bound * (1 + 9 / 10 ^ 10) ≤ (lit M bound).val * (prepare.UP M).val :=
      mul_le_mul f1 ulow (by norm_num) f0
    have one : 1 ≤ (1 - u) * (1 + 9 / 10 ^ 10) := by
      have h : (1 - u) * (1 - u) ≤ 1 - u := by nlinarith [one_sub_u_nonneg]
      exact factor.trans (mul_le_mul_of_nonneg_right h (by norm_num))
    have ge_bound : bound ≤ (lit M bound).val * (prepare.UP M).val := by
      have := mul_le_mul_of_nonneg_left one b0
      nlinarith [prod]
    have r := rn_ge_of_normal M (normal.trans ge_bound)
    rw [kv]
    refine le_trans ?_ r
    have h1 := mul_le_mul_of_nonneg_left factor b0
    have h2 := mul_le_mul_of_nonneg_left prod one_sub_u_nonneg
    nlinarith [h1, h2]
  refine ⟨?_, big, fun z => ?_⟩
  · rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) bound with h | h
    · linarith [big h, etaMin_nonneg]
    · have e := (abs_le.1 (abs_rn_sub_le_of_nonneg M b0)).1
      have s : u * bound ≤ etaMin / 2 := by
        rw [etaMin_half_eq_u_mul]; exact mul_le_mul_of_nonneg_left h.le un
      rw [← fv] at e
      linarith
  · rw [kv, fv, z, rn_zero, zero_mul, rn_zero]

/-- The assumptions can hold: the bound 1. -/
example (M : ArithModel) : (0 : ℝ) ≤ 1 ∧ ∃ K, K ∈ prepare M 1 :=
  ⟨zero_le_one, prepare.exists_result M (by rw [rn_one, abs_one]; exact one_le_omegaMax)⟩

/-! ## `evaluate`, line 639 -/

/-- Lines 627 and 629-639: `S` starts with zeros and takes `S += S1` for each busy cell. `ι` stands for the entries
(potential, column). `S1` is the list of the arrays that `cell_bounds` gave. -/
noncomputable def evaluate (M : ArithModel) {ι : Type} (S1 : List (ι → Float64Val)) : ι → Float64Val :=
  S1.foldl (fun S s i => M.add_rn (S i) (s i)) (fun _ => float64Zero)

/-- A sum of arrays without negative entries is not negative; if an entry is finite, then all its terms are, and it
is at least `(1-u)^n` times their exact sum. -/
def evaluate.Contract : Prop :=
  ∀ (M : ArithModel) (ι : Type) (S1 : List (ι → Float64Val)), (∀ s ∈ S1, ∀ i, NonNegOrInf (s i)) → ∀ i,
    NonNegOrInf (evaluate M S1 i) ∧ ((evaluate M S1 i).IsFin → (∀ s ∈ S1, (s i).IsFin) ∧
      (1 - u) ^ S1.length * (S1.map fun s => (s i).val).sum ≤ (evaluate M S1 i).val)

lemma val_nonneg {x : Float64Val} (h : NonNegOrInf x) : 0 ≤ x.val := by
  by_cases f : x.IsFin
  · exact h.2 f
  · cases x with
    | finite v hv => exact absurd trivial f
    | posInf => exact le_rfl
    | negInf => exact le_rfl
    | nan => exact le_rfl

private lemma foldl_nonneg (M : ArithModel) (l : List Float64Val) (init : Float64Val) (hi : NonNegOrInf init)
    (h : ∀ x ∈ l, NonNegOrInf x) : NonNegOrInf (l.foldl (fun s x => M.add_rn s x) init) := by
  induction l generalizing init with
  | nil => exact hi
  | cons y l ih =>
    exact ih _ (nonNegOrInf_add_rn M hi (h y List.mem_cons_self)) fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- One entry of a sum of arrays is the sum of the entries. -/
private lemma foldl_apply (M : ArithModel) {α ι : Type} (l : List α) (f : α → ι → Float64Val)
    (init : ι → Float64Val) (i : ι) :
    l.foldl (fun S s j => M.add_rn (S j) (f s j)) init i = l.foldl (fun t s => M.add_rn t (f s i)) (init i) := by
  induction l generalizing init with
  | nil => rfl
  | cons y l ih => rw [List.foldl_cons, List.foldl_cons, ih]

/-- A finite rounded sum of numbers without sign loses at most `1-u` for each term. -/
lemma sum_facts (M : ArithModel) {α : Type} (l : List α) (f : α → Float64Val)
    (h : ∀ x ∈ l, NonNegOrInf (f x)) :
    NonNegOrInf (l.foldl (fun t s => M.add_rn t (f s)) float64Zero) ∧
    ((l.foldl (fun t s => M.add_rn t (f s)) float64Zero).IsFin → (∀ s ∈ l, (f s).IsFin) ∧
      (1 - u) ^ l.length * (l.map fun s => (f s).val).sum ≤
        (l.foldl (fun t s => M.add_rn t (f s)) float64Zero).val) := by
  constructor
  · have := foldl_nonneg M (l.map f) float64Zero nonNegOrInf_zero (fun x hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact h s hs)
    rwa [List.foldl_map] at this
  · intro fin
    refine ⟨(foldl_add_rn_isFin_args M l f _ fin).2, ?_⟩
    have b := (foldl_add_rn_bounds M l f float64Zero fin val_float64Zero.ge
      (fun x hx => val_nonneg (h x hx))).1
    rwa [val_float64Zero, zero_add] at b

theorem evaluate.contract : evaluate.Contract := by
  intro M ι S1 h i
  have e : evaluate M S1 i = S1.foldl (fun t s => M.add_rn t (s i)) float64Zero :=
    foldl_apply M S1 (fun s => s) _ i
  rw [e]
  exact sum_facts M S1 (fun s => s i) fun s hs => h s hs i

end adjoint.adjoint_defect

#print axioms adjoint.adjoint_defect.prepare.contract
#print axioms adjoint.adjoint_defect.evaluate.contract
