import NSOrbit.Statements.OutsideFactsV3
import Audit.Common.Float

/-!
# One number of a matrix product of cuBLAS: what the theorems assume of it

cuBLAS is closed: no order of its sums is known. The theorems that use this file assume of a number `r` of such a
product only `Checked lossy x y r`. Supplier: `Assumptions.md`, section 5, row "Matrix products". For the certified run
the statement (B) was checked for every number of these products (`checks/cublas/`: script, proof by hand, result:
passed). For another run it is assumed; own rounded products in some order imply it (`Common.Checked.of_matmul`,
`Common.CheckedSigned.of_matmul`, `Common.CheckedC.of_matmul` below). (B) is `CheckPassed lossy x y r`, with
`J` real products `x k * y k`, their exact sum `Σ` and the sum `S` of their moduli. `Checked` is weaker than (B):

* `r` finite: all factors are finite, `|r - Σ| <= (J + 1/20) u S + loss`, and `r = 0` if `S = 0`;
* `r = -∞`: some product is below 0 by the signs of its factors;
* `r` not finite: some factor is not finite, or `S >= (1 - 2^-28) 2^1022`.

`loss = (1 + u)^J J eta / 2` if `lossy`, else 0. The check has `J eta / 2`; the factor `(1 + u)^J` lets a tree of
rounded products be `Checked` too, so the products of NumPy and the examples can use the same lemmas.

`CheckedSigned x y r` is `Checked true x y r` with one more fact: if no product is below 0, then `r` is not below 0.
(B) gives it on the lines without allowed loss (there `CheckPassed false`); it has the loss of a tree, so a result
exists for all factors. On a line with allowed loss (B) does **not** give this fact. One proof assumes it all the same,
for the diagonal of line 741 (`holds/enclosures.md`, `gram`, by hand). The check script tests this sign, and it passed
on every such number of the certified run; for another run it follows from `CheckedSigned.of_matmul` and `holds.enclosures.SquareSum.nonneg` in `Audit/holds/SquareSumSign.lean`.

For `J = 0` the structures say `r = 0`. The check skips empty products, so it does not show this value.
-/

open NSOrbit NSOrbit.KitFloat
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult IsMatmulComplexResult leftDotTree leftDotTree_leafPairs)

namespace Common

/-! ## The definitions -/

/-- The product of `a` and `b` is below 0 by the signs of its factors (a factor may be infinite). -/
def NegProduct (a b : Float64Val) : Prop :=
  (a.lt float64Zero ∧ float64Zero.lt b) ∨ (float64Zero.lt a ∧ b.lt float64Zero)

/-- The loss by very small products that a number of `J` products may have; 0 if `lossy` is false. -/
noncomputable def productLoss (lossy : Bool) (J : ℕ) : ℝ :=
  if lossy then (1 + u) ^ J * J * (etaMin / 2) else 0

/-- One real number `r` of a matrix product of cuBLAS with the factors `x k`, `y k`. -/
structure Checked (lossy : Bool) {J : ℕ} (x y : Fin J → Float64Val) (r : Float64Val) : Prop where
  finite : r.IsFin → ∀ k, (x k).IsFin ∧ (y k).IsFin
  error : r.IsFin → |r.val - ∑ k, (x k).val * (y k).val|
    ≤ ((J : ℝ) + 1 / 20) * u * (∑ k, |(x k).val * (y k).val|) + productLoss lossy J
  zero : r.IsFin → ∑ k, |(x k).val * (y k).val| = 0 → r.val = 0
  sign : r = .negInf → ∃ k, NegProduct (x k) (y k)
  size : ¬ r.IsFin → (∃ k, ¬ (x k).IsFin ∨ ¬ (y k).IsFin) ∨
    (1 - (2 : ℝ) ^ (-28 : ℤ)) * 2 ^ (1022 : ℤ) ≤ ∑ k, |(x k).val * (y k).val|

/-- (B), as the check is to show it: `J + 1/20`, and the loss `J eta / 2` on the lines with allowed loss. -/
structure CheckPassed (lossy : Bool) {J : ℕ} (x y : Fin J → Float64Val) (r : Float64Val) : Prop where
  finite : r.IsFin → ∀ k, (x k).IsFin ∧ (y k).IsFin
  error : r.IsFin → |r.val - ∑ k, (x k).val * (y k).val|
    ≤ ((J : ℝ) + 1 / 20) * u * (∑ k, |(x k).val * (y k).val|) + (if lossy then (J : ℝ) * (etaMin / 2) else 0)
  zero : r.IsFin → ∑ k, |(x k).val * (y k).val| = 0 → r.val = 0
  sign : r = .negInf → ∃ k, NegProduct (x k) (y k)
  size : ¬ r.IsFin → (∃ k, ¬ (x k).IsFin ∨ ¬ (y k).IsFin) ∨
    (1 - (2 : ℝ) ^ (-28 : ℤ)) * 2 ^ (1022 : ℤ) ≤ ∑ k, |(x k).val * (y k).val|

/-- `Checked` with the loss of a tree, and: if no product is below 0, then the result is not below 0. -/
structure CheckedSigned {J : ℕ} (x y : Fin J → Float64Val) (r : Float64Val) : Prop where
  checked : Checked true x y r
  nonneg : (∀ k, ¬ NegProduct (x k) (y k)) → NonNegOrInf r

/-! #### A complex number: each part is a real number with `J + J` products, in the order of the check -/

/-- The left factors of the real part: `Re x`, then `-Im x`. -/
def reLeft {J : ℕ} (x : Fin J → Float64Val × Float64Val) : Fin (J + J) → Float64Val :=
  Fin.append (fun k => (x k).1) (fun k => (x k).2.neg)

/-- The right factors of the real part: `Re y`, then `Im y`. -/
def reRight {J : ℕ} (y : Fin J → Float64Val × Float64Val) : Fin (J + J) → Float64Val :=
  Fin.append (fun k => (y k).1) (fun k => (y k).2)

/-- The left factors of the imaginary part: `Re x`, then `Im x`. -/
def imLeft {J : ℕ} (x : Fin J → Float64Val × Float64Val) : Fin (J + J) → Float64Val :=
  Fin.append (fun k => (x k).1) (fun k => (x k).2)

/-- The right factors of the imaginary part: `Im y`, then `Re y`. -/
def imRight {J : ℕ} (y : Fin J → Float64Val × Float64Val) : Fin (J + J) → Float64Val :=
  Fin.append (fun k => (y k).2) (fun k => (y k).1)

/-- One complex number `z` of a matrix product of cuBLAS with `J` complex products. -/
structure CheckedC (lossy : Bool) {J : ℕ} (x y : Fin J → Float64Val × Float64Val) (z : Float64Val × Float64Val) :
    Prop where
  re : Checked lossy (reLeft x) (reRight y) z.1
  im : Checked lossy (imLeft x) (imRight y) z.2

/-! ## Signs -/

lemma negProduct_iff {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : NegProduct a b ↔ a.val * b.val < 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  change (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0) ↔ x * y < 0
  rw [mul_neg_iff]; exact or_comm

lemma not_negProduct_of_nonNegOrInf {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b) :
    ¬ NegProduct a b := by
  have key : ∀ c : Float64Val, NonNegOrInf c → ¬ c.lt float64Zero := by
    intro c hc h
    cases c with
    | finite v hv => exact absurd (show v < 0 from h) (not_lt.2 (hc.2 trivial))
    | posInf => exact h
    | negInf => exact hc.1 rfl
    | nan => exact h
  rintro (⟨h, _⟩ | ⟨_, h⟩)
  exacts [key a ha h, key b hb h]

private lemma round_nni (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (roundRNVal M.rn M.rn_mem x) := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => rn_nonneg M hx⟩
  · exact ⟨by simp, fun h => h.elim⟩
  · have h0 : x = 0 := le_antisymm (le_of_not_gt h2) hx
    rw [h0, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

private lemma mul_nni (M : ArithModel) {a b : Float64Val} (h : ¬ NegProduct a b) : NonNegOrInf (M.mul_rn a b) := by
  by_cases f : a.IsFin ∧ b.IsFin
  · rw [mul_rn_finite M f.1 f.2]
    exact round_nni M (not_lt.1 fun c => h ((negProduct_iff f.1 f.2).2 c))
  rw [M.mul_rn_eq]
  cases a <;> cases b <;> simp [NegProduct, Float64Val.lt, float64Zero, Float64Val.IsFin] at h f <;>
    simp only [ieeeMul] <;> (try split_ifs) <;> simp [NonNegOrInf, Float64Val.IsFin] <;> grind

private lemma fma_nni (M : ArithModel) {a b c : Float64Val} (h : ¬ NegProduct a b) (hc : NonNegOrInf c) :
    NonNegOrInf (M.fma_rn a b c) := by
  have m := mul_nni M h
  by_cases f : a.IsFin ∧ b.IsFin ∧ c.IsFin
  · rw [fma_rn_finite M f.1 f.2.1 f.2.2]
    exact round_nni M (add_nonneg (not_lt.1 fun d => h ((negProduct_iff f.1 f.2.1).2 d)) (hc.2 f.2.2))
  have s := nonNegOrInf_add_rn M m hc
  rw [M.add_rn_eq, M.mul_rn_eq] at s
  rw [M.fma_rn_eq]
  cases a <;> cases b <;> cases c <;>
    first
    | (exfalso; apply f; simp [Float64Val.IsFin]; done)
    | exact s
    | exact absurd rfl hc.1
    | simp [ieeeFma, NonNegOrInf, Float64Val.IsFin]

/-! ## Trees of rounded products -/

private noncomputable def listSum (l : List (Float64Val × Float64Val)) : ℝ := (l.map fun p => p.1.val * p.2.val).sum

private noncomputable def listAbs (l : List (Float64Val × Float64Val)) : ℝ := (l.map fun p => |p.1.val * p.2.val|).sum

private lemma listSum_le : ∀ l, |listSum l| ≤ listAbs l
  | [] => by simp [listSum, listAbs]
  | p :: l => by
    have := listSum_le l
    simp only [listSum, listAbs, List.map_cons, List.sum_cons] at this ⊢
    exact (abs_add_le _ _).trans (add_le_add le_rfl this)

private lemma len_pos : ∀ t : DotTree, 1 ≤ (leafPairs t).length
  | .prod _ _ => by simp [leafPairs]
  | .add a b => by
    have := len_pos a
    simp only [leafPairs, List.length_append]; omega
  | .fma _ _ t => by simp [leafPairs]

private lemma tree_factors (M : ArithModel) : ∀ t : DotTree, (t.evalRN M).IsFin →
    ∀ p ∈ leafPairs t, p.1.IsFin ∧ p.2.IsFin := by
  intro t
  induction t with
  | prod a b =>
    intro h p hp
    simp only [leafPairs, List.mem_singleton] at hp
    subst hp
    exact mul_rn_isFin_args M h
  | add s t ih₁ ih₂ =>
    intro h p hp
    have args := add_rn_isFin_args M h
    simp only [leafPairs] at hp
    rcases List.mem_append.1 hp with m | m
    exacts [ih₁ args.1 p m, ih₂ args.2 p m]
  | fma a b t ih =>
    intro h p hp
    have args := fma_rn_isFin_args M h
    simp only [leafPairs] at hp
    rcases List.mem_cons.1 hp with e | m
    · subst e; exact ⟨args.1, args.2.1⟩
    · exact ih args.2.2 p m

private lemma tree_nni (M : ArithModel) : ∀ t : DotTree, (∀ p ∈ leafPairs t, ¬ NegProduct p.1 p.2) →
    NonNegOrInf (t.evalRN M) := by
  intro t
  induction t with
  | prod a b => intro h; exact mul_nni M (h (a, b) (by simp [leafPairs]))
  | add s t ih₁ ih₂ =>
    intro h
    simp only [leafPairs] at h
    exact nonNegOrInf_add_rn M (ih₁ fun p m => h p (List.mem_append_left _ m))
      (ih₂ fun p m => h p (List.mem_append_right _ m))
  | fma a b t ih =>
    intro h
    simp only [leafPairs] at h
    exact fma_nni M (h (a, b) List.mem_cons_self) (ih fun p m => h p (List.mem_cons_of_mem _ m))

/-- The rounding of the product of `a` and `b`, alone or fused, loses at most `L` beside its relative error. -/
private def LeafLoss (M : ArithModel) (L a b : ℝ) : Prop :=
  |M.rn (a * b) - a * b| ≤ u * |a * b| + L ∧
  ∀ v, IsFloat64Unbounded v → |M.rn (a * b + v) - (a * b + v)| ≤ u * |a * b + v| + L

private lemma leafLoss_half (M : ArithModel) (a b : ℝ) : LeafLoss M (etaMin / 2) a b :=
  ⟨abs_rn_sub_le M _, fun _ _ => abs_rn_sub_le M _⟩

/-- A product that is 0 or not tiny loses nothing: it is a multiple of `eta`. -/
private lemma leafLoss_zero (M : ArithModel) {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (h : a * b = 0 ∨ (2 : ℝ) ^ (-968 : ℤ) ≤ |a * b|) : LeafLoss M 0 a b := by
  unfold LeafLoss
  simp only [add_zero]
  rcases h with h | h
  · rw [h]
    refine ⟨by simp [rn_zero], fun v hv => ?_⟩
    rw [zero_add, rn_of_unbounded M hv, sub_self, abs_zero]
    exact mul_nonneg u_nonneg (abs_nonneg _)
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-968 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  refine ⟨rn_rel_err_of_ge M (normal.trans h), fun v hv => ?_⟩
  by_cases big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a * b + v|
  · exact rn_rel_err_of_ge M big
  have multiple : ∃ N : ℤ, a * b = (N : ℝ) * etaMin := by
    obtain ⟨m1, e1, h1, _, ea⟩ := ha
    obtain ⟨m2, e2, h2, _, eb⟩ := hb
    have prod : a * b = ((m1 * m2 : ℤ) : ℝ) * 2 ^ (e1 + e2) := by
      rw [ea, eb, zpow_add₀ two_ne_zero]; push_cast; ring
    have low : -1074 ≤ e1 + e2 := by
      by_contra c
      have m : |((m1 * m2 : ℤ) : ℝ)| ≤ 2 ^ (106 : ℤ) := by
        have h12 : |m1 * m2| ≤ 2 ^ 106 := by
          rw [abs_mul, show (2 : ℤ) ^ 106 = 2 ^ 53 * 2 ^ 53 by norm_num]
          exact mul_le_mul (h1.trans (by norm_num)) (h2.trans (by norm_num)) (abs_nonneg _) (by norm_num)
        rw [← Int.cast_abs]
        exact_mod_cast h12
      have q : (2 : ℝ) ^ (e1 + e2) ≤ 2 ^ (-1075 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      have up : |a * b| ≤ 2 ^ (106 : ℤ) * 2 ^ (-1075 : ℤ) := by
        rw [prod, abs_mul, abs_of_nonneg (zpow_nonneg (zero_le_two (α := ℝ)) (e1 + e2))]
        exact mul_le_mul m q (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _)
      rw [← zpow_add₀ two_ne_zero] at up
      have lt : (2 : ℝ) ^ ((106 : ℤ) + -1075) < 2 ^ (-968 : ℤ) := zpow_lt_zpow_right₀ one_lt_two (by norm_num)
      exact absurd (h.trans up) (not_le.2 lt)
    obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_zpow low)
    exact ⟨m1 * m2 * n, by rw [prod, hn]; push_cast; ring⟩
  obtain ⟨N, hN⟩ := multiple
  obtain ⟨n, hn⟩ := exists_int_mul_etaMin hv
  have sum : a * b + v = ((N + n : ℤ) : ℝ) * etaMin := by rw [hN, hn]; push_cast; ring
  have exact_sum : IsFloat64Unbounded (a * b + v) := by
    have lt : |((N + n : ℤ) : ℝ)| < 2 ^ 52 := by
      have e : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 52 * etaMin := by
        unfold etaMin
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
      have s := not_le.1 big
      rw [sum, abs_mul, abs_of_pos etaMin_pos, e] at s
      exact lt_of_mul_lt_mul_right s etaMin_nonneg
    have ltz : |N + n| < 2 ^ 52 := by rw [← Int.cast_abs] at lt; exact_mod_cast lt
    refine ⟨N + n, -1074, by omega, le_rfl, ?_⟩
    rw [sum]; rfl
  rw [rn_of_unbounded M exact_sum, sub_self, abs_zero]
  exact mul_nonneg u_nonneg (abs_nonneg _)

private lemma round_fin (M : ArithModel) {z : ℝ} (hz : |z| ≤ omegaMax) :
    (roundRNVal M.rn M.rn_mem z).IsFin :=
  (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M hz)

/-- The error of a tree. The tree is finite if it is so already, or if its sum of moduli is small enough. -/
private lemma tree_bound (M : ArithModel) {L : ℝ} (L0 : 0 ≤ L) : ∀ t : DotTree,
    (∀ p ∈ leafPairs t, p.1.IsFin ∧ p.2.IsFin ∧ LeafLoss M L p.1.val p.2.val) →
    ((t.evalRN M).IsFin ∨
      (1 + u) ^ (leafPairs t).length * (listAbs (leafPairs t) + (leafPairs t).length * L) ≤ omegaMax) →
    (t.evalRN M).IsFin ∧ |(t.evalRN M).val - listSum (leafPairs t)| ≤
      ((1 + u) ^ (leafPairs t).length - 1) * listAbs (leafPairs t)
        + (leafPairs t).length * L * (1 + u) ^ (leafPairs t).length := by
  have hu := u_nonneg
  have one : (1 : ℝ) ≤ 1 + u := by linarith
  have A0 : ∀ l, 0 ≤ listAbs l := fun l => (abs_nonneg _).trans (listSum_le l)
  have mono : ∀ (k k' : ℕ) (A A' : ℝ), 0 ≤ A → A ≤ A' → k ≤ k' →
      (1 + u) ^ k * (A + k * L) ≤ (1 + u) ^ k' * (A' + k' * L) := by
    intro k k' A A' a0 aa kk
    have kr : (k : ℝ) ≤ k' := by exact_mod_cast kk
    exact mul_le_mul (pow_le_pow_right₀ one kk) (add_le_add aa (mul_le_mul_of_nonneg_right kr L0))
      (add_nonneg a0 (mul_nonneg (Nat.cast_nonneg _) L0)) (pow_nonneg (by linarith) _)
  have size : ∀ (v S A : ℝ) (k : ℕ), |S| ≤ A → |v - S| ≤ ((1 + u) ^ k - 1) * A + k * L * (1 + u) ^ k →
      |v| ≤ (1 + u) ^ k * (A + k * L) := by
    intro v S A k sa e
    have := abs_sub_abs_le_abs_sub v S
    have eq : (1 + u) ^ k * (A + k * L) = A + (((1 + u) ^ k - 1) * A + k * L * (1 + u) ^ k) := by ring
    rw [eq]; linarith
  intro t
  induction t with
  | prod a b =>
    intro hp h
    obtain ⟨fa, fb, leaf⟩ := hp (a, b) (by simp [leafPairs])
    simp only [leafPairs, List.length_singleton, pow_one, Nat.cast_one, one_mul, listSum, listAbs, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, DotTree.evalRN] at h ⊢
    have e := mul_rn_finite M fa fb
    have fin : (M.mul_rn a b).IsFin := by
      rcases h with h | h
      · exact h
      rw [e]
      refine round_fin M (le_trans ?_ h)
      have := le_mul_of_one_le_left (add_nonneg (abs_nonneg (a.val * b.val)) L0) one
      linarith
    refine ⟨fin, ?_⟩
    rw [mul_rn_val M fin]
    refine leaf.1.trans (add_le_add (le_of_eq (by ring)) (le_mul_of_one_le_right L0 one))
  | add s t ih₁ ih₂ =>
    intro hp h
    simp only [DotTree.evalRN] at h ⊢
    have es : listSum (leafPairs (.add s t)) = listSum (leafPairs s) + listSum (leafPairs t) := by
      simp [listSum, leafPairs]
    have ea : listAbs (leafPairs (.add s t)) = listAbs (leafPairs s) + listAbs (leafPairs t) := by
      simp [listAbs, leafPairs]
    have el : (leafPairs (.add s t)).length = (leafPairs s).length + (leafPairs t).length := by simp [leafPairs]
    rw [es, ea, el]
    rw [ea, el] at h
    have n1 := len_pos s
    have n2 := len_pos t
    simp only [leafPairs] at hp
    set n := (leafPairs s).length with hn
    set m := (leafPairs t).length with hm
    set S1 := listSum (leafPairs s) with hS1
    set S2 := listSum (leafPairs t) with hS2
    set A1 := listAbs (leafPairs s) with hA1
    set A2 := listAbs (leafPairs t) with hA2
    have A10 : 0 ≤ A1 := A0 _
    have A20 : 0 ≤ A2 := A0 _
    have c1 : (s.evalRN M).IsFin ∨ (1 + u) ^ n * (A1 + n * L) ≤ omegaMax := by
      rcases h with h | h
      · exact Or.inl (add_rn_isFin_args M h).1
      · exact Or.inr ((mono n (n + m) A1 (A1 + A2) A10 (by linarith) (by omega)).trans h)
    have c2 : (t.evalRN M).IsFin ∨ (1 + u) ^ m * (A2 + m * L) ≤ omegaMax := by
      rcases h with h | h
      · exact Or.inl (add_rn_isFin_args M h).2
      · exact Or.inr ((mono m (n + m) A2 (A1 + A2) A20 (by linarith) (by omega)).trans h)
    obtain ⟨f1, e1⟩ := ih₁ (fun p w => hp p (List.mem_append_left _ w)) c1
    obtain ⟨f2, e2⟩ := ih₂ (fun p w => hp p (List.mem_append_right _ w)) c2
    set v1 := (s.evalRN M).val with hv1
    set v2 := (t.evalRN M).val with hv2
    have eadd := add_rn_finite M f1 f2
    rw [← hv1, ← hv2] at eadd
    have p1 : (1 + u) * (1 + u) ^ n ≤ (1 + u) ^ (n + m) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ one (by omega)
    have p2 : (1 + u) * (1 + u) ^ m ≤ (1 + u) ^ (n + m) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ one (by omega)
    have fin : (M.add_rn (s.evalRN M) (t.evalRN M)).IsFin := by
      rcases h with h | h
      · exact h
      rw [eadd]
      refine round_fin M (le_trans ((abs_add_le _ _).trans (add_le_add (size _ _ _ _ (listSum_le _) e1)
        (size _ _ _ _ (listSum_le _) e2))) (le_trans ?_ h))
      have q1 : (1 + u) ^ n ≤ (1 + u) ^ (n + m) := pow_le_pow_right₀ one (by omega)
      have q2 : (1 + u) ^ m ≤ (1 + u) ^ (n + m) := pow_le_pow_right₀ one (by omega)
      have h1 := mul_le_mul_of_nonneg_right q1 (add_nonneg A10 (mul_nonneg (Nat.cast_nonneg n) L0))
      have h2 := mul_le_mul_of_nonneg_right q2 (add_nonneg A20 (mul_nonneg (Nat.cast_nonneg m) L0))
      refine (add_le_add h1 h2).trans (le_of_eq ?_)
      push_cast; ring
    refine ⟨fin, ?_⟩
    rw [add_rn_val M fin, ← hv1, ← hv2]
    have r := rn_add_err M (isFloat64Unbounded_val f1) (isFloat64Unbounded_val f2)
    rw [← hv1, ← hv2] at r
    set P := (1 + u) ^ (n + m) with hP
    have key : ∀ (e A : ℝ) (k : ℕ), 0 ≤ A → (1 + u) * (1 + u) ^ k ≤ P →
        e ≤ ((1 + u) ^ k - 1) * A + k * L * (1 + u) ^ k → (1 + u) * e + u * A ≤ (P - 1) * A + k * L * P := by
      intro e A k a0 p he
      have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + u by linarith)
      have h2 := mul_le_mul_of_nonneg_right p a0
      have h3 := mul_le_mul_of_nonneg_left p (mul_nonneg (Nat.cast_nonneg k) L0 : (0 : ℝ) ≤ k * L)
      have e1 : (1 + u) * (((1 + u) ^ k - 1) * A + k * L * (1 + u) ^ k) + u * A
          = (1 + u) * (1 + u) ^ k * A - A + k * L * ((1 + u) * (1 + u) ^ k) := by ring
      have e2 : (P - 1) * A = P * A - A := by ring
      linarith
    have k1 := key _ A1 n A10 p1 e1
    have k2 := key _ A2 m A20 p2 e2
    have vs : |v1 + v2| ≤ A1 + A2 + |v1 - S1| + |v2 - S2| := by
      have h1 : |v1| ≤ |S1| + |v1 - S1| := by
        have := abs_sub_abs_le_abs_sub v1 S1; linarith
      have h2 : |v2| ≤ |S2| + |v2 - S2| := by
        have := abs_sub_abs_le_abs_sub v2 S2; linarith
      have := listSum_le (leafPairs s)
      have := listSum_le (leafPairs t)
      refine (abs_add_le _ _).trans ?_
      linarith
    have tri : |M.rn (v1 + v2) - (S1 + S2)| ≤ u * |v1 + v2| + |v1 - S1| + |v2 - S2| := by
      have e : M.rn (v1 + v2) - (S1 + S2) = (M.rn (v1 + v2) - (v1 + v2)) + (v1 - S1) + (v2 - S2) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add r le_rfl)) le_rfl)
    have h4 := mul_le_mul_of_nonneg_left vs hu
    have e3 : (((n + m : ℕ) : ℝ)) * L * P = n * L * P + m * L * P := by push_cast; ring
    have e4 : (P - 1) * (A1 + A2) = (P - 1) * A1 + (P - 1) * A2 := by ring
    linarith
  | fma a b t ih =>
    intro hp h
    simp only [DotTree.evalRN] at h ⊢
    have es : listSum (leafPairs (.fma a b t)) = a.val * b.val + listSum (leafPairs t) := by
      simp [listSum, leafPairs]
    have ea : listAbs (leafPairs (.fma a b t)) = |a.val * b.val| + listAbs (leafPairs t) := by
      simp [listAbs, leafPairs]
    have el : (leafPairs (.fma a b t)).length = (leafPairs t).length + 1 := by simp [leafPairs]
    rw [es, ea, el]
    rw [ea, el] at h
    simp only [leafPairs] at hp
    obtain ⟨fa, fb, leaf⟩ := hp (a, b) List.mem_cons_self
    set n := (leafPairs t).length with hn
    set S := listSum (leafPairs t) with hS
    set A := listAbs (leafPairs t) with hA
    set z := a.val * b.val with hz
    have A00 : 0 ≤ A := A0 _
    have c : (t.evalRN M).IsFin ∨ (1 + u) ^ n * (A + n * L) ≤ omegaMax := by
      rcases h with h | h
      · exact Or.inl (fma_rn_isFin_args M h).2.2
      · have := abs_nonneg z
        exact Or.inr ((mono n (n + 1) A (|z| + A) A00 (by linarith) (by omega)).trans h)
    obtain ⟨f1, e1⟩ := ih (fun p w => hp p (List.mem_cons_of_mem _ w)) c
    set v := (t.evalRN M).val with hv
    have efma := fma_rn_finite M fa fb f1
    rw [← hv, ← hz] at efma
    set P := (1 + u) ^ (n + 1) with hP
    have p1 : (1 + u) * (1 + u) ^ n = P := by rw [hP, pow_succ']
    have P1 : 1 ≤ P := one_le_pow₀ one
    have fin : (M.fma_rn a b (t.evalRN M)).IsFin := by
      rcases h with h | h
      · exact h
      rw [efma]
      refine round_fin M (le_trans ((abs_add_le _ _).trans (add_le_add le_rfl
        (size _ _ _ _ (listSum_le _) e1))) (le_trans ?_ h))
      have q1 : (1 + u) ^ n ≤ P := pow_le_pow_right₀ one (by omega)
      have h1 := mul_le_mul_of_nonneg_right q1 (add_nonneg A00 (mul_nonneg (Nat.cast_nonneg n) L0))
      have h2 := le_mul_of_one_le_left (abs_nonneg z) P1
      have h3 := mul_nonneg (le_trans zero_le_one P1) L0
      have e : P * (|z| + A + ((n + 1 : ℕ) : ℝ) * L) = P * |z| + P * (A + n * L) + P * L := by push_cast; ring
      rw [e]
      linarith
    refine ⟨fin, ?_⟩
    rw [fma_rn_val M fin, ← hv, ← hz]
    have r := leaf.2 v (isFloat64Unbounded_val f1)
    rw [← hz] at r
    have tri : |M.rn (z + v) - (z + S)| ≤ u * |z + v| + L + |v - S| := by
      have e : M.rn (z + v) - (z + S) = (M.rn (z + v) - (z + v)) + (v - S) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add r le_rfl)
    have zv : |z + v| ≤ |z| + A + |v - S| := by
      have h1 : |v| ≤ |S| + |v - S| := by
        have := abs_sub_abs_le_abs_sub v S; linarith
      have := listSum_le (leafPairs t)
      exact (abs_add_le _ _).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left zv hu
    have h5 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1 + u by linarith)
    have e2 : (1 + u) * (((1 + u) ^ n - 1) * A + n * L * (1 + u) ^ n) + u * A = (P - 1) * A + n * L * P := by
      rw [← p1]; ring
    have Pu : u ≤ P - 1 := by
      have : (1 + u) ^ 1 ≤ P := pow_le_pow_right₀ one (by omega)
      rw [pow_one] at this; linarith
    have h6 := mul_le_mul_of_nonneg_right Pu (abs_nonneg z)
    have h7 := le_mul_of_one_le_right L0 P1
    have e3 : (((n + 1 : ℕ) : ℝ)) * L * P = n * L * P + L * P := by push_cast; ring
    have e4 : (P - 1) * (|z| + A) = (P - 1) * |z| + (P - 1) * A := by ring
    linarith

/-! ## The growth of `(1 ± u)^n` -/

private lemma count_u {J : ℕ} (hJ : J ≤ 2 ^ 24) : ((J : ℝ) + 1 / 20) * u ≤ 1 := by
  have h : (J : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hJ
  have := mul_le_mul_of_nonneg_right (add_le_add h (le_refl (1 / 20 : ℝ))) u_nonneg
  exact this.trans (by unfold u; norm_num)

/-- A tree of `J <= 2^24` products keeps the constant of the check. -/
lemma growth_checked {J : ℕ} (hJ : J ≤ 2 ^ 24) : (1 + u) ^ J - 1 ≤ ((J : ℝ) + 1 / 20) * u := by
  have hu := u_nonneg
  have Jr : (J : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hJ
  have h1 : (1 + u) ^ J ≤ Real.exp (J * u) := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 + u by linarith)
      (show 1 + u ≤ Real.exp u by rw [add_comm]; exact Real.add_one_le_exp u) J
    rwa [← Real.exp_nat_mul] at h
  have x0 : 0 ≤ (J : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  have x1 : |(J : ℝ) * u| ≤ 1 := by
    rw [abs_of_nonneg x0]
    exact (mul_le_mul_of_nonneg_right Jr hu).trans (by unfold u; norm_num)
  have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le x1)).2
  have h4 : ((J : ℝ) * u) ^ 2 ≤ u / 20 := by
    have e : ((J : ℝ) * u) ^ 2 = u * ((J : ℝ) ^ 2 * u) := by ring
    have s : (J : ℝ) ^ 2 * u ≤ 1 / 20 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) Jr 2) hu).trans (by unfold u; norm_num)
    have := mul_le_mul_of_nonneg_left s hu
    rw [e]; linarith
  linarith

private lemma one_add_mul_u (n : ℕ) : 1 + (n : ℝ) * u ≤ (1 + u) ^ n :=
  one_add_mul_le_pow (by linarith [u_nonneg]) n

private lemma one_sub_u_pow_le (n : ℕ) : (1 - u) ^ n ≤ 1 - (n : ℝ) * u + ((n : ℝ) * u) ^ 2 := by
  have hu := u_nonneg
  set t := (n : ℝ) * u with ht
  have t0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hu
  have h1 : (1 - u) ^ n * (1 + t) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (one_add_mul_u n) (one_sub_u_pow_nonneg n)).trans ?_
    rw [← mul_pow]
    have e : (1 - u) * (1 + u) = 1 - u ^ 2 := by ring
    rw [e]
    have u1 : u ≤ 1 := u_lt_one.le
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : 1 ≤ (1 - t + t ^ 2) * (1 + t) := by
    have e : (1 - t + t ^ 2) * (1 + t) = 1 + t ^ 3 := by ring
    rw [e]
    have := pow_nonneg t0 3
    linarith
  exact le_of_mul_le_mul_right (h1.trans h2) (by linarith)

/-! ## (a) The check gives `Checked` -/

lemma productLoss_nonneg (lossy : Bool) (J : ℕ) : 0 ≤ productLoss lossy J := by
  unfold productLoss
  split_ifs
  · exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith [u_nonneg]) _) (Nat.cast_nonneg _))
      (div_nonneg etaMin_nonneg zero_le_two)
  · exact le_rfl

lemma productLoss_le (lossy : Bool) (J : ℕ) : productLoss lossy J ≤ (1 + u) ^ J * J * (etaMin / 2) := by
  cases lossy
  · exact (productLoss_nonneg true J)
  · exact le_rfl

theorem CheckPassed.checked {lossy : Bool} {J : ℕ} {x y : Fin J → Float64Val} {r : Float64Val}
    (h : CheckPassed lossy x y r) : Checked lossy x y r := by
  refine ⟨h.finite, fun f => (h.error f).trans (add_le_add le_rfl ?_), h.zero, h.sign, h.size⟩
  unfold productLoss
  split_ifs
  · rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (div_nonneg etaMin_nonneg zero_le_two))
      (one_le_one_add_u_pow J)
  · exact le_rfl

/-! ## (b) A tree of rounded products gives `Checked` -/

theorem checked_of_tree (M : ArithModel) {lossy : Bool} {J : ℕ} (hJ : J ≤ 2 ^ 24) {x y : Fin J → Float64Val}
    {t : DotTree} (perm : (leafPairs t).Perm (List.ofFn fun k => (x k, y k)))
    (quiet : lossy = false → ∀ k, (x k).val * (y k).val = 0 ∨ (2 : ℝ) ^ (-968 : ℤ) ≤ |(x k).val * (y k).val|) :
    Checked lossy x y (t.evalRN M) := by
  have len : (leafPairs t).length = J := by rw [perm.length_eq, List.length_ofFn]
  have sum : ∀ f : Float64Val × Float64Val → ℝ, ((leafPairs t).map f).sum = ∑ k, f (x k, y k) := by
    intro f
    rw [(perm.map f).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
  have es : listSum (leafPairs t) = ∑ k, (x k).val * (y k).val := sum _
  have ea : listAbs (leafPairs t) = ∑ k, |(x k).val * (y k).val| := sum _
  have leaves : ∀ {P : Float64Val × Float64Val → Prop}, (∀ k, P (x k, y k)) → ∀ p ∈ leafPairs t, P p := by
    intro P h p hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hp)
    exact h k
  have mem : ∀ k, (x k, y k) ∈ leafPairs t := fun k => perm.mem_iff.2 (List.mem_ofFn.2 ⟨k, rfl⟩)
  have factors : (t.evalRN M).IsFin → ∀ k, (x k).IsFin ∧ (y k).IsFin :=
    fun f k => tree_factors M t f _ (mem k)
  have half : 0 ≤ etaMin / 2 := div_nonneg etaMin_nonneg zero_le_two
  refine ⟨factors, fun f => ?_, fun f h0 => ?_, fun h => ?_, fun nf => ?_⟩
  · have fk := factors f
    have key : ∀ L : ℝ, 0 ≤ L → (∀ k, LeafLoss M L (x k).val (y k).val) →
        |(t.evalRN M).val - ∑ k, (x k).val * (y k).val|
          ≤ ((J : ℝ) + 1 / 20) * u * (∑ k, |(x k).val * (y k).val|) + J * L * (1 + u) ^ J := by
      intro L L0 leaf
      have b := (tree_bound M L0 t (leaves (P := fun p => p.1.IsFin ∧ p.2.IsFin ∧ LeafLoss M L p.1.val p.2.val)
        fun k => ⟨(fk k).1, (fk k).2, leaf k⟩) (Or.inl f)).2
      rw [len, es, ea] at b
      exact b.trans (add_le_add (mul_le_mul_of_nonneg_right (growth_checked hJ)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)) le_rfl)
    cases lossy with
    | true =>
      refine (key _ half fun k => leafLoss_half M _ _).trans (add_le_add le_rfl (le_of_eq ?_))
      unfold productLoss; rw [if_pos rfl]; ring
    | false =>
      refine (key 0 le_rfl fun k => leafLoss_zero M (isFloat64Unbounded_val (fk k).1)
        (isFloat64Unbounded_val (fk k).2) (quiet rfl k)).trans (add_le_add le_rfl (le_of_eq ?_))
      simp [productLoss]
  · have fk := factors f
    have z : ∀ k, (x k).val * (y k).val = 0 := fun k => abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h0 k (Finset.mem_univ _))
    have b := (tree_bound M le_rfl t (leaves (P := fun p => p.1.IsFin ∧ p.2.IsFin ∧ LeafLoss M 0 p.1.val p.2.val)
      fun k => ⟨(fk k).1, (fk k).2, leafLoss_zero M (isFloat64Unbounded_val (fk k).1)
        (isFloat64Unbounded_val (fk k).2) (Or.inl (z k))⟩) (Or.inl f)).2
    rw [es, ea, h0, Finset.sum_eq_zero fun k _ => z k, sub_zero] at b
    simp only [mul_zero, zero_mul, add_zero] at b
    exact abs_nonpos_iff.1 b
  · by_contra c
    have n := tree_nni M t (leaves (P := fun p => ¬ NegProduct p.1 p.2) fun k hk => c ⟨k, hk⟩)
    exact n.1 h
  · by_cases fk : ∀ k, (x k).IsFin ∧ (y k).IsFin
    swap
    · obtain ⟨k, hk⟩ := not_forall.1 fk
      exact Or.inl ⟨k, not_and_or.1 hk⟩
    refine Or.inr (le_of_lt (not_le.1 fun small => nf ?_))
    refine (tree_bound M half t (leaves (P := fun p => p.1.IsFin ∧ p.2.IsFin ∧
      LeafLoss M (etaMin / 2) p.1.val p.2.val) fun k => ⟨(fk k).1, (fk k).2, leafLoss_half M _ _⟩) (Or.inr ?_)).1
    rw [len, ea]
    have S : ∑ k, |(x k).val * (y k).val| ≤ 2 ^ (1022 : ℤ) - 2 ^ (994 : ℤ) := by
      refine (not_lt.1 fun c => absurd (small.trans (le_of_eq ?_)) (not_le.2 c)).trans (le_of_eq rfl)
      rw [sub_mul, one_mul, ← zpow_add₀ two_ne_zero]; norm_num
    have loss : (J : ℝ) * (etaMin / 2) ≤ 2 ^ (994 : ℤ) := by
      have Jr : (J : ℝ) ≤ 2 ^ (24 : ℤ) := by rw [zpow_ofNat]; exact_mod_cast hJ
      have e : etaMin / 2 ≤ 2 ^ (0 : ℤ) := by
        have : etaMin ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        linarith [etaMin_nonneg]
      refine (mul_le_mul Jr e half (zpow_nonneg zero_le_two _)).trans ?_
      rw [← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have P2 : (1 + u) ^ J ≤ 2 := one_add_u_pow_le_two (hJ.trans (by norm_num))
    have tot : ∑ k, |(x k).val * (y k).val| + J * (etaMin / 2) ≤ 2 ^ (1022 : ℤ) := by linarith
    have T0 : 0 ≤ ∑ k, |(x k).val * (y k).val| + J * (etaMin / 2) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) half)
    refine (mul_le_mul P2 tot T0 zero_le_two).trans ?_
    have e : (2 : ℝ) * 2 ^ (1022 : ℤ) = 2 ^ (1023 : ℤ) := by
      rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    rw [e]
    exact two_zpow_le_omegaMax le_rfl

theorem checkedSigned_of_tree (M : ArithModel) {J : ℕ} (hJ : J ≤ 2 ^ 24) {x y : Fin J → Float64Val} {t : DotTree}
    (perm : (leafPairs t).Perm (List.ofFn fun k => (x k, y k))) : CheckedSigned x y (t.evalRN M) := by
  refine ⟨checked_of_tree M hJ perm (by simp), fun h => tree_nni M t fun p hp => ?_⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hp)
  exact h k

theorem CheckedSigned.of_matmul (M : ArithModel) {J : ℕ} (hJ : J ≤ 2 ^ 24) {x y : Fin J → Float64Val}
    {r : Float64Val} (h : IsMatmulRealResult M x y r) : CheckedSigned x y r := by
  obtain ⟨t, perm, rfl⟩ := h
  exact checkedSigned_of_tree M hJ perm

theorem Checked.of_matmul (M : ArithModel) {J : ℕ} (hJ : J ≤ 2 ^ 24) {x y : Fin J → Float64Val} {r : Float64Val}
    (h : IsMatmulRealResult M x y r) : Checked true x y r :=
  (CheckedSigned.of_matmul M hJ h).checked

private lemma ofFn_pairs {J : ℕ} (a b c d : Fin J → Float64Val) :
    (List.ofFn fun k => (Fin.append a b k, Fin.append c d k))
      = (List.ofFn fun k => (a k, c k)) ++ (List.ofFn fun k => (b k, d k)) := by
  rw [← List.ofFn_fin_append]
  refine congrArg _ (funext fun k => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp only [Fin.append_left, Fin.append_right]

theorem CheckedC.of_matmul (M : ArithModel) {J : ℕ} (hJ : J + J ≤ 2 ^ 24) {x y : Fin J → Float64Val × Float64Val}
    {z : Float64Val × Float64Val} (h : IsMatmulComplexResult M x y z) : CheckedC true x y z := by
  obtain ⟨⟨s, ps, es⟩, ⟨t, pt, et⟩⟩ := h
  refine ⟨?_, ?_⟩
  · rw [es]
    refine checked_of_tree M hJ (ps.trans (List.Perm.of_eq ?_)) (by simp)
    exact (ofFn_pairs _ _ _ _).symm
  · rw [et]
    refine checked_of_tree M hJ (pt.trans (List.Perm.of_eq ?_)) (by simp)
    exact (ofFn_pairs _ _ _ _).symm

/-! ## A result exists, for all factors: the exact sum rounded once -/

/-- The exact sum of the products rounded once; "not a number" if a factor is not finite. -/
noncomputable def onceRounded (M : ArithModel) {J : ℕ} (x y : Fin J → Float64Val) : Float64Val :=
  open Classical in
  if ∀ k, (x k).IsFin ∧ (y k).IsFin then roundRNVal M.rn M.rn_mem (∑ k, (x k).val * (y k).val) else .nan

theorem CheckedSigned.of_nonfinite {J : ℕ} {x y : Fin J → Float64Val} (h : ∃ k, ¬ (x k).IsFin ∨ ¬ (y k).IsFin) :
    CheckedSigned x y .nan :=
  ⟨⟨fun f => f.elim, fun f => f.elim, fun f => f.elim, fun e => by simp at e, fun _ => Or.inl h⟩,
    fun _ => ⟨by simp, fun f => f.elim⟩⟩

theorem checkedSigned_onceRounded (M : ArithModel) {J : ℕ} (x y : Fin J → Float64Val) :
    CheckedSigned x y (onceRounded M x y) := by
  unfold onceRounded
  split_ifs with fk
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 fk
    exact CheckedSigned.of_nonfinite ⟨k, not_and_or.1 hk⟩
  set S := ∑ k, (x k).val * (y k).val with hS
  set A := ∑ k, |(x k).val * (y k).val| with hA
  have SA : |S| ≤ A := Finset.abs_sum_le_sum_abs _ _
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have nni : (∀ k, ¬ NegProduct (x k) (y k)) → NonNegOrInf (roundRNVal M.rn M.rn_mem S) := fun h =>
    round_nni M (Finset.sum_nonneg fun k _ => not_lt.1 fun c => h k ((negProduct_iff (fk k).1 (fk k).2).2 c))
  refine ⟨⟨fun _ => fk, fun f => ?_, fun f h0 => ?_, fun e => ?_, fun nf => ?_⟩, nni⟩
  · rw [roundRNVal_val M f, ← hS, ← hA]
    rcases Nat.eq_zero_or_pos J with j | j
    · subst j
      simp [hS, hA, rn_zero, productLoss]
    have j1 : (1 : ℝ) ≤ J := by exact_mod_cast j
    have half : 0 ≤ etaMin / 2 := div_nonneg etaMin_nonneg zero_le_two
    refine (abs_rn_sub_le M S).trans (add_le_add ?_ ?_)
    · refine (mul_le_mul_of_nonneg_left SA u_nonneg).trans (mul_le_mul_of_nonneg_right ?_ A0)
      exact le_mul_of_one_le_left u_nonneg (by linarith)
    · unfold productLoss
      rw [if_pos rfl]
      exact le_mul_of_one_le_left half (one_le_mul_of_one_le_of_one_le (one_le_one_add_u_pow J) j1)
  · have z : S = 0 := abs_nonpos_iff.1 (SA.trans_eq h0)
    rw [roundRNVal_val M f, z, rn_zero]
  · by_contra c
    exact (nni fun k hk => c ⟨k, hk⟩).1 e
  · refine Or.inr (le_of_lt (not_le.1 fun small => nf (round_fin M (SA.trans (small.trans ?_)))))
    have h1 : (1 - (2 : ℝ) ^ (-28 : ℤ)) * 2 ^ (1022 : ℤ) ≤ 2 ^ (1022 : ℤ) :=
      mul_le_of_le_one_left (zpow_nonneg zero_le_two _) (by
        have := zpow_nonneg (zero_le_two (α := ℝ)) (-28)
        linarith)
    exact h1.trans (two_zpow_le_omegaMax (by norm_num))

theorem exists_checkedSigned (M : ArithModel) {J : ℕ} (x y : Fin J → Float64Val) : ∃ r, CheckedSigned x y r :=
  ⟨_, checkedSigned_onceRounded M x y⟩

theorem exists_checked (M : ArithModel) {J : ℕ} (x y : Fin J → Float64Val) : ∃ r, Checked true x y r :=
  ⟨_, (checkedSigned_onceRounded M x y).checked⟩

theorem exists_checkedC (M : ArithModel) {J : ℕ} (x y : Fin J → Float64Val × Float64Val) :
    ∃ z, CheckedC true x y z :=
  ⟨(onceRounded M (reLeft x) (reRight y), onceRounded M (imLeft x) (imRight y)),
    (checkedSigned_onceRounded M _ _).checked, (checkedSigned_onceRounded M _ _).checked⟩

/-- All products are 0: the result 0. -/
theorem CheckedSigned.of_zero {J : ℕ} {x y : Fin J → Float64Val}
    (h : ∀ k, (x k).IsFin ∧ (y k).IsFin ∧ (x k).val * (y k).val = 0) : CheckedSigned x y float64Zero := by
  have s : ∑ k, (x k).val * (y k).val = 0 := Finset.sum_eq_zero fun k _ => (h k).2.2
  refine ⟨⟨fun _ k => ⟨(h k).1, (h k).2.1⟩, fun _ => ?_, fun _ _ => rfl, fun e => by simp [float64Zero] at e,
    fun nf => absurd isFin_float64Zero nf⟩, fun _ => nonNegOrInf_zero⟩
  rw [val_float64Zero, s, sub_zero, abs_zero]
  exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) u_nonneg) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (productLoss_nonneg _ _)

/-! ## (c) What a user takes from a number -/

namespace Checked

variable {lossy : Bool} {J : ℕ} {x y : Fin J → Float64Val} {r : Float64Val}

/-- No loss implies the statement with loss. -/
lemma weaken (h : Checked false x y r) (lossy : Bool) : Checked lossy x y r :=
  ⟨h.finite, fun f => (h.error f).trans (add_le_add le_rfl (by
    simpa [productLoss] using productLoss_nonneg lossy J)), h.zero, h.sign, h.size⟩

/-- The error in the form of `prod_sum_err` (`cell_polynomials`): `J + 1` roundings, loss `J eta / 2`. -/
lemma err_succ (h : Checked lossy x y r) (fin : r.IsFin) :
    (∀ k, (x k).IsFin ∧ (y k).IsFin) ∧ |r.val - ∑ k, (x k).val * (y k).val| ≤
      ((1 + u) ^ (J + 1) - 1) * ∑ k, |(x k).val * (y k).val| + (1 + u) ^ J * J * (etaMin / 2) := by
  refine ⟨h.finite fin, (h.error fin).trans (add_le_add (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (productLoss_le _ _))⟩
  have b := one_add_mul_u (J + 1)
  push_cast at b
  have e : ((J : ℝ) + 1 / 20) * u ≤ (J + 1) * u := mul_le_mul_of_nonneg_right (by linarith) u_nonneg
  linarith

/-- The error in the form of `matmul_err` (`cell_models`): the constant of the check, the loss `J eta (1+u)^J`. -/
lemma err (h : Checked lossy x y r) (fin : r.IsFin) :
    (∀ k, (x k).IsFin ∧ (y k).IsFin) ∧ |r.val - ∑ k, (x k).val * (y k).val| ≤
      ((J : ℝ) + 1 / 20) * u * (∑ k, |(x k).val * (y k).val|) + J * etaMin * (1 + u) ^ J := by
  refine ⟨h.finite fin, (h.error fin).trans (add_le_add le_rfl ((productLoss_le _ _).trans ?_))⟩
  have e : (1 + u) ^ J * J * (etaMin / 2) = J * (etaMin / 2) * (1 + u) ^ J := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (pow_nonneg (by linarith [u_nonneg]) _)
  linarith [etaMin_nonneg]

/-- Finite factors and a sum of moduli below the largest numbers: the result is finite. -/
lemma isFin_of (h : Checked lossy x y r) (fk : ∀ k, (x k).IsFin ∧ (y k).IsFin)
    (small : ∑ k, |(x k).val * (y k).val| < (1 - (2 : ℝ) ^ (-28 : ℤ)) * 2 ^ (1022 : ℤ)) : r.IsFin := by
  by_contra nf
  rcases h.size nf with ⟨k, hk | hk⟩ | big
  · exact hk (fk k).1
  · exact hk (fk k).2
  · exact absurd big (not_le.2 small)

/-- Every product is 0: the result is 0 (`sum_zero_of`). -/
lemma zero_of (h : Checked lossy x y r) (z : ∀ k, (x k).IsFin ∧ (y k).IsFin ∧ (x k).val * (y k).val = 0) :
    r = float64Zero := by
  have s : ∑ k, |(x k).val * (y k).val| = 0 := Finset.sum_eq_zero fun k _ => by rw [(z k).2.2, abs_zero]
  have f : r.IsFin := h.isFin_of (fun k => ⟨(z k).1, (z k).2.1⟩) (by
    rw [s]
    refine mul_pos ?_ (zpow_pos two_pos _)
    have : (2 : ℝ) ^ (-28 : ℤ) < 2 ^ (0 : ℤ) := zpow_lt_zpow_right₀ one_lt_two (by norm_num)
    rw [zpow_zero] at this
    linarith)
  exact eq_of_isFin_val f isFin_float64Zero (h.zero f s)

/-- Small products give a finite result (`matmul_small`). -/
lemma small (h : Checked lossy x y r) (hJ : J ≤ 2 ^ 24) {B : ℝ} (B0 : 0 ≤ B) (B1 : B ≤ 2 ^ (900 : ℤ))
    (hl : ∀ k, (x k).IsFin ∧ (y k).IsFin ∧ |(x k).val * (y k).val| ≤ B) :
    r.IsFin ∧ |r.val| ≤ 2 * J * (B + etaMin) := by
  have S0 : 0 ≤ ∑ k, |(x k).val * (y k).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have SB : ∑ k, |(x k).val * (y k).val| ≤ J * B := by
    refine (Finset.sum_le_sum fun k _ => (hl k).2.2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have Jr : (J : ℝ) ≤ 2 ^ (24 : ℤ) := by rw [zpow_ofNat]; exact_mod_cast hJ
  have f : r.IsFin := h.isFin_of (fun k => ⟨(hl k).1, (hl k).2.1⟩) (by
    refine lt_of_le_of_lt (SB.trans (mul_le_mul Jr B1 B0 (zpow_nonneg zero_le_two _))) ?_
    rw [← zpow_add₀ two_ne_zero]
    have h1 : (2 : ℝ) ^ ((24 : ℤ) + 900) < 2 ^ (1021 : ℤ) := zpow_lt_zpow_right₀ one_lt_two (by norm_num)
    refine h1.trans_le ?_
    have h2 : (2 : ℝ) ^ (-28 : ℤ) ≤ 1 / 2 := by
      have : (2 : ℝ) ^ (-28 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact this.trans (by norm_num)
    have e : (2 : ℝ) ^ (1022 : ℤ) = 2 * 2 ^ (1021 : ℤ) := by
      rw [show (1022 : ℤ) = 1 + 1021 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    rw [e]
    have Y0 := zpow_nonneg (zero_le_two (α := ℝ)) 1021
    generalize (2 : ℝ) ^ (1021 : ℤ) = Y at Y0 ⊢
    generalize (2 : ℝ) ^ (-28 : ℤ) = d at h2 ⊢
    have half := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - d by linarith)
      (mul_nonneg (zero_le_two (α := ℝ)) Y0)
    exact le_trans (le_of_eq (by ring)) half)
  refine ⟨f, ?_⟩
  have e := (h.err f).2
  have c := count_u hJ
  have h1 := abs_sub_abs_le_abs_sub r.val (∑ k, (x k).val * (y k).val)
  have h2 : |∑ k, (x k).val * (y k).val| ≤ ∑ k, |(x k).val * (y k).val| := Finset.abs_sum_le_sum_abs _ _
  have h3 := mul_le_mul_of_nonneg_right c S0
  have P2 : (1 + u) ^ J ≤ 2 := one_add_u_pow_le_two (hJ.trans (by norm_num))
  have h4 := mul_le_mul_of_nonneg_left P2 (mul_nonneg (Nat.cast_nonneg J) etaMin_nonneg : (0 : ℝ) ≤ J * etaMin)
  have e1 : 2 * (J : ℝ) * (B + etaMin) = J * B + J * B + J * etaMin * 2 := by ring
  rw [e1]
  linarith

/-- No product below 0: never `-∞`, also with loss. -/
lemma ne_negInf (h : Checked lossy x y r) (n : ∀ k, ¬ NegProduct (x k) (y k)) : r ≠ .negInf := by
  intro e
  obtain ⟨k, hk⟩ := h.sign e
  exact n k hk

/-- Bounds of a finite sum of products of numbers `≥ 0`. -/
lemma bounds (h : Checked lossy x y r) (fin : r.IsFin) (a0 : ∀ k, 0 ≤ (x k).val) (b0 : ∀ k, 0 ≤ (y k).val) :
    (∑ k, (x k).val * (y k).val)
        - (((J : ℝ) + 1 / 20) * u * (∑ k, (x k).val * (y k).val) + J * etaMin * (1 + u) ^ J) ≤ r.val ∧
      r.val ≤ (∑ k, (x k).val * (y k).val)
        + (((J : ℝ) + 1 / 20) * u * (∑ k, (x k).val * (y k).val) + J * etaMin * (1 + u) ^ J) := by
  have e := (h.err fin).2
  rw [Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => abs_of_nonneg (mul_nonneg (a0 k) (b0 k)), abs_le] at e
  constructor <;> linarith [e.1, e.2]

/-- Products `≥ 0` that are 0 or not tiny: a relative error only, one rounding more than the products, and the
result is 0 or not tiny. -/
lemma quiet (h : Checked lossy x y r) (hJ : J ≤ 2 ^ 17) (a0 : ∀ k, 0 ≤ (x k).val) (b0 : ∀ k, 0 ≤ (y k).val)
    (q : ∀ k, (x k).val * (y k).val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |(x k).val * (y k).val|) (fin : r.IsFin) :
    (∀ k, (x k).IsFin ∧ (y k).IsFin) ∧ (1 - u) ^ (J + 1) * ∑ k, (x k).val * (y k).val ≤ r.val ∧
      r.val ≤ (1 + u) ^ (J + 1) * ∑ k, (x k).val * (y k).val ∧ (r.val = 0 ∨ (2 : ℝ) ^ (-1004 : ℤ) ≤ r.val) := by
  refine ⟨h.finite fin, ?_⟩
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have p0 : ∀ k, 0 ≤ (x k).val * (y k).val := fun k => mul_nonneg (a0 k) (b0 k)
  have eabs : ∑ k, |(x k).val * (y k).val| = ∑ k, (x k).val * (y k).val :=
    Finset.sum_congr rfl fun k _ => abs_of_nonneg (p0 k)
  set S := ∑ k, (x k).val * (y k).val with hS
  by_cases all : ∀ k, (x k).val * (y k).val = 0
  · have z : S = 0 := Finset.sum_eq_zero fun k _ => all k
    have rz : r.val = 0 := h.zero fin (eabs.trans z)
    rw [rz, z, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl, Or.inl rfl⟩
  obtain ⟨k, hk⟩ := not_forall.1 all
  have big : (2 : ℝ) ^ (-1003 : ℤ) ≤ S := by
    have b := (q k).resolve_left hk
    rw [abs_of_nonneg (p0 k)] at b
    exact b.trans (Finset.single_le_sum (fun k _ => p0 k) (Finset.mem_univ k))
  have S0 : 0 ≤ S := Finset.sum_nonneg fun k _ => p0 k
  have e := h.error fin
  rw [eabs, ← hS, abs_le] at e
  have loss : productLoss lossy J ≤ u / 2 * S := by
    refine (productLoss_le _ _).trans ?_
    have P2 : (1 + u) ^ J ≤ 2 := one_add_u_pow_le_two (hJ.trans (by norm_num))
    have Jr : (J : ℝ) ≤ 2 ^ (17 : ℤ) := by rw [zpow_ofNat]; exact_mod_cast hJ
    have h1 : (1 + u) ^ J * J * (etaMin / 2) ≤ 2 * 2 ^ (17 : ℤ) * (etaMin / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul P2 Jr (Nat.cast_nonneg _) zero_le_two)
        (div_nonneg etaMin_nonneg zero_le_two)
    have h2 : 2 * (2 : ℝ) ^ (17 : ℤ) * (etaMin / 2) = u / 2 * 2 ^ (-1003 : ℤ) := by
      unfold u etaMin
      rw [show (2 : ℝ) ^ (-53 : ℤ) / 2 = 2 ^ (-54 : ℤ) by
        rw [show (-53 : ℤ) = 1 + -54 by norm_num, zpow_add₀ two_ne_zero, zpow_one]; ring]
      rw [show 2 * (2 : ℝ) ^ (17 : ℤ) * (2 ^ (-1074 : ℤ) / 2) = 2 ^ (17 : ℤ) * 2 ^ (-1074 : ℤ) by ring,
        ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      norm_num
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left big (by linarith))
  have n17 : ((J + 1 : ℕ) : ℝ) ≤ 2 ^ 18 := by
    have : J + 1 ≤ 2 ^ 18 := by
      have : (2 : ℕ) ^ 17 + 1 ≤ 2 ^ 18 := by norm_num
      omega
    exact_mod_cast this
  have low : (1 - u) ^ (J + 1) ≤ 1 - (((J : ℝ) + 1 / 20) * u + u / 2) := by
    refine (one_sub_u_pow_le (J + 1)).trans ?_
    have sq : (((J + 1 : ℕ) : ℝ) * u) ^ 2 ≤ u / 4 := by
      have e : (((J + 1 : ℕ) : ℝ) * u) ^ 2 = u * (((J + 1 : ℕ) : ℝ) ^ 2 * u) := by ring
      have s : ((J + 1 : ℕ) : ℝ) ^ 2 * u ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) n17 2) hu).trans (by unfold u; norm_num)
      have := mul_le_mul_of_nonneg_left s hu
      rw [e]; linarith
    push_cast at sq ⊢
    linarith
  have lo : (1 - u) ^ (J + 1) * S ≤ r.val := by
    refine (mul_le_mul_of_nonneg_right low S0).trans ?_
    have e2 : (1 - (((J : ℝ) + 1 / 20) * u + u / 2)) * S = S - (((J : ℝ) + 1 / 20) * u * S + u / 2 * S) := by ring
    rw [e2]; linarith [e.1]
  have high : r.val ≤ (1 + u) ^ (J + 1) * S := by
    have b := one_add_mul_u (J + 1)
    push_cast at b
    have c : ((J : ℝ) + 1 / 20) * u + u / 2 ≤ (J + 1) * u := by linarith
    have d := mul_le_mul_of_nonneg_right (show 1 + (((J : ℝ) + 1 / 20) * u + u / 2) ≤ (1 + u) ^ (J + 1) by
      linarith) S0
    have e2 : (1 + (((J : ℝ) + 1 / 20) * u + u / 2)) * S = S + (((J : ℝ) + 1 / 20) * u * S + u / 2 * S) := by ring
    rw [e2] at d
    linarith [e.2]
  refine ⟨lo, high, Or.inr (le_trans ?_ lo)⟩
  have half : 1 / 2 ≤ (1 - u) ^ (J + 1) := by
    refine le_trans ?_ (bernoulli_one_sub_u (J + 1))
    have := mul_le_mul_of_nonneg_right n17 hu
    have c : (2 : ℝ) ^ 18 * u ≤ 1 / 2 := by unfold u; norm_num
    linarith
  have two : (2 : ℝ) ^ (-1004 : ℤ) = 1 / 2 * 2 ^ (-1003 : ℤ) := by
    rw [show (-1003 : ℤ) = 1 + -1004 by norm_num, zpow_add₀ two_ne_zero, zpow_one]; ring
  rw [two]
  exact mul_le_mul half big (zpow_nonneg zero_le_two _) (one_sub_u_pow_nonneg _)

/-- Numbers `≥ 0` whose products are 0 or not tiny: never below 0, also with loss. -/
lemma nonNegOrInf_quiet (h : Checked lossy x y r) (hJ : J ≤ 2 ^ 17) (a0 : ∀ k, NonNegOrInf (x k))
    (b0 : ∀ k, NonNegOrInf (y k))
    (q : ∀ k, (x k).val * (y k).val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |(x k).val * (y k).val|) : NonNegOrInf r := by
  refine ⟨h.ne_negInf fun k => not_negProduct_of_nonNegOrInf (a0 k) (b0 k), fun fin => ?_⟩
  have v : ∀ c : Float64Val, NonNegOrInf c → 0 ≤ c.val := by
    intro c hc
    cases c with
    | finite w hw => exact hc.2 trivial
    | posInf => exact le_rfl
    | negInf => exact le_rfl
    | nan => exact le_rfl
  obtain ⟨_, lo, _, _⟩ := h.quiet hJ (fun k => v _ (a0 k)) (fun k => v _ (b0 k)) q fin
  exact (mul_nonneg (one_sub_u_pow_nonneg _)
    (Finset.sum_nonneg fun k _ => mul_nonneg (v _ (a0 k)) (v _ (b0 k)))).trans lo

/-- Without loss: no product below 0 gives a result that is not below 0. -/
lemma nonNegOrInf (h : Checked false x y r) (hJ : J ≤ 2 ^ 24) (n : ∀ k, ¬ NegProduct (x k) (y k)) :
    NonNegOrInf r := by
  refine ⟨h.ne_negInf n, fun fin => ?_⟩
  have fk := h.finite fin
  have p0 : ∀ k, 0 ≤ (x k).val * (y k).val :=
    fun k => not_lt.1 fun c => n k ((negProduct_iff (fk k).1 (fk k).2).2 c)
  have e := h.error fin
  rw [Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => abs_of_nonneg (p0 k), abs_le] at e
  have S0 : 0 ≤ ∑ k, (x k).val * (y k).val := Finset.sum_nonneg fun k _ => p0 k
  have c := mul_le_mul_of_nonneg_right (count_u hJ) S0
  have l : productLoss false J = 0 := by simp [productLoss]
  linarith [e.1]

lemma signed (h : Checked false x y r) (hJ : J ≤ 2 ^ 24) : CheckedSigned x y r :=
  ⟨h.weaken true, h.nonNegOrInf hJ⟩

/-- Without loss: no product below 0 and one above 0 give a result above 0. -/
lemma pos (h : Checked false x y r) (hJ : J ≤ 2 ^ 24) (fin : r.IsFin) (p0 : ∀ k, 0 ≤ (x k).val * (y k).val)
    (one : ∃ k, 0 < (x k).val * (y k).val) : 0 < r.val := by
  have e := h.error fin
  rw [Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => abs_of_nonneg (p0 k), abs_le] at e
  obtain ⟨k, hk⟩ := one
  have S0 : 0 < ∑ k, (x k).val * (y k).val :=
    lt_of_lt_of_le hk (Finset.single_le_sum (fun k _ => p0 k) (Finset.mem_univ k))
  have c : ((J : ℝ) + 1 / 20) * u < 1 := by
    have Jr : (J : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hJ
    have := mul_le_mul_of_nonneg_right (add_le_add Jr (le_refl (1 / 20 : ℝ))) u_nonneg
    exact this.trans_lt (by unfold u; norm_num)
  have d := mul_lt_mul_of_pos_right c S0
  have l : productLoss false J = 0 := by simp [productLoss]
  linarith [e.1]

end Checked

/-- (B) without loss gives the signs too. -/
theorem CheckPassed.signed {J : ℕ} (hJ : J ≤ 2 ^ 24) {x y : Fin J → Float64Val} {r : Float64Val}
    (h : CheckPassed false x y r) : CheckedSigned x y r :=
  h.checked.signed hJ

/-- Factors `≥ 0`: the result is not below 0. -/
lemma CheckedSigned.nni {J : ℕ} {x y : Fin J → Float64Val} {r : Float64Val} (h : CheckedSigned x y r)
    (a0 : ∀ k, NonNegOrInf (x k)) (b0 : ∀ k, NonNegOrInf (y k)) : NonNegOrInf r :=
  h.nonneg fun k => not_negProduct_of_nonNegOrInf (a0 k) (b0 k)

/-! ### Complex numbers -/

namespace CheckedC

variable {lossy : Bool} {J : ℕ} {x y : Fin J → Float64Val × Float64Val} {z : Float64Val × Float64Val}

private lemma sum_append (a b c d : Fin J → Float64Val) (f : ℝ → ℝ) :
    ∑ k, f ((Fin.append a b k).val * (Fin.append c d k).val)
      = ∑ k, f ((a k).val * (c k).val) + ∑ k, f ((b k).val * (d k).val) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The real part: the factors are finite, and the error against `Re Σ x y` with `J + J` products. -/
lemma re_err (h : CheckedC lossy x y z) (fin : z.1.IsFin) :
    (∀ k, (x k).1.IsFin ∧ (x k).2.IsFin ∧ (y k).1.IsFin ∧ (y k).2.IsFin) ∧
    |z.1.val - ∑ k, ((x k).1.val * (y k).1.val - (x k).2.val * (y k).2.val)| ≤
      (((J + J : ℕ) : ℝ) + 1 / 20) * u
          * (∑ k, (|(x k).1.val * (y k).1.val| + |(x k).2.val * (y k).2.val|))
        + productLoss lossy (J + J) := by
  refine ⟨fun k => ?_, ?_⟩
  · have a := h.re.finite fin (Fin.castAdd J k)
    have b := h.re.finite fin (Fin.natAdd J k)
    simp only [reLeft, reRight, Fin.append_left, Fin.append_right] at a b
    exact ⟨a.1, isFin_neg_iff.1 b.1, a.2, b.2⟩
  have e := h.re.error fin
  unfold reLeft reRight at e
  have s := sum_append (fun k => (x k).1) (fun k => (x k).2.neg) (fun k => (y k).1) (fun k => (y k).2) id
  have a := sum_append (fun k => (x k).1) (fun k => (x k).2.neg) (fun k => (y k).1) (fun k => (y k).2)
    (fun t => |t|)
  simp only [id_eq, val_neg, neg_mul, abs_neg, Finset.sum_neg_distrib] at s a
  rw [s, a, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] at e
  exact e

/-- The imaginary part. -/
lemma im_err (h : CheckedC lossy x y z) (fin : z.2.IsFin) :
    (∀ k, (x k).1.IsFin ∧ (x k).2.IsFin ∧ (y k).1.IsFin ∧ (y k).2.IsFin) ∧
    |z.2.val - ∑ k, ((x k).1.val * (y k).2.val + (x k).2.val * (y k).1.val)| ≤
      (((J + J : ℕ) : ℝ) + 1 / 20) * u
          * (∑ k, (|(x k).1.val * (y k).2.val| + |(x k).2.val * (y k).1.val|))
        + productLoss lossy (J + J) := by
  refine ⟨fun k => ?_, ?_⟩
  · have a := h.im.finite fin (Fin.castAdd J k)
    have b := h.im.finite fin (Fin.natAdd J k)
    simp only [imLeft, imRight, Fin.append_left, Fin.append_right] at a b
    exact ⟨a.1, b.1, b.2, a.2⟩
  have e := h.im.error fin
  unfold imLeft imRight at e
  have s := sum_append (fun k => (x k).1) (fun k => (x k).2) (fun k => (y k).2) (fun k => (y k).1) id
  have a := sum_append (fun k => (x k).1) (fun k => (x k).2) (fun k => (y k).2) (fun k => (y k).1) (fun t => |t|)
  simp only [id_eq] at s
  rw [s, a, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at e
  exact e

private lemma two_terms (a b c d : ℝ) :
    |a * c| + |b * d| ≤ ‖(⟨a, b⟩ : ℂ)‖ * ‖(⟨c, d⟩ : ℂ)‖ := by
  have h : (|a * c| + |b * d|) ^ 2 ≤ (‖(⟨a, b⟩ : ℂ)‖ * ‖(⟨c, d⟩ : ℂ)‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk, abs_mul, abs_mul]
    nlinarith [sq_nonneg (|a| * |d| - |b| * |c|), sq_abs a, sq_abs b, sq_abs c, sq_abs d]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h

/-- The modulus of the error of a finite complex number. -/
lemma norm_err (h : CheckedC lossy x y z) (f1 : z.1.IsFin) (f2 : z.2.IsFin) :
    ‖(⟨z.1.val, z.2.val⟩ : ℂ) - ∑ k, (⟨(x k).1.val, (x k).2.val⟩ : ℂ) * ⟨(y k).1.val, (y k).2.val⟩‖ ≤
      Real.sqrt 2 * ((((J + J : ℕ) : ℝ) + 1 / 20) * u
          * (∑ k, ‖(⟨(x k).1.val, (x k).2.val⟩ : ℂ)‖ * ‖(⟨(y k).1.val, (y k).2.val⟩ : ℂ)‖)
        + productLoss lossy (J + J)) := by
  have c0 : 0 ≤ (((J + J : ℕ) : ℝ) + 1 / 20) * u := mul_nonneg (by positivity) u_nonneg
  have re := (h.re_err f1).2
  have im := (h.im_err f2).2
  refine (Complex.norm_le_sqrt_two_mul_max _).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (Real.sqrt_nonneg _))
  · rw [Complex.sub_re, Complex.re_sum]
    refine re.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) c0) le_rfl)
    exact two_terms _ _ _ _
  · rw [Complex.sub_im, Complex.im_sum]
    refine im.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) c0) le_rfl)
    have t := two_terms (x k).1.val (x k).2.val (y k).2.val (y k).1.val
    have s : ‖(⟨(y k).2.val, (y k).1.val⟩ : ℂ)‖ = ‖(⟨(y k).1.val, (y k).2.val⟩ : ℂ)‖ := by
      rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_mk, add_comm]
    rwa [s] at t

end CheckedC

end Common
