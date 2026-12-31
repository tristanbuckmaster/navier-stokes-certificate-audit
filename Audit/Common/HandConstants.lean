import Audit.Common.Float
import Audit.Common.HandModulus
import Audit.Common.Assumptions

/-!
# Bounds that `Assumptions.md` had only by hand: formulas of rounded sums, section 8 (L1, L5), section 5 (C1-C3)

Five parts, in this order: the library values within 2 ulp (`within_ulp`, the modulus of `torch_modulus`); any formula of
rounded products and sums (`Hand.Tree`); complex product, quotient, reciprocal and real arrays; complex root, sine,
cosine, exponential and `vector_norm`; complex matrix products with three or four real products.
-/

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

/-! ### Part: the card's hypot, atan2 and other library values within 2 ulp -/

section

/-!
# A library function within `c` ulp of the correctly rounded value, for every real number

`Hand.ulp_of_rounded` asks `-1021 ≤ k`; so `2^-1022 < x` with `RN x < 2^-1021` was in no theorem. Here `-1022 ≤ k`,
and one statement for all `x`. This is what the Lean models of the card's functions need:

* `adjoint/adjoint_defect.lean`, `torch_modulus` (program `adjoint/adjoint_defect.py:225`, `Assumptions.md`, section 8,
  L1): relative error `5 u` from `2^-1022` on, absolute error `3 eta` below (`Hand.torch_modulus_bounds`).
* `arith/RangeMonitorTorch.lean`, `ModulusBound` (program `arith/range_monitor_torch.py`): the same two bounds.
* the other functions of `Assumptions.md`, section 3 and N11 (program `models/cell_models.py:466-502`,
  `holds/enclosures.py:468-737`, `defect/projected.py:387-389`): `c = 1` gives `3 u`, `c = 2` gives `5 u`.

The table of the CUDA guide counts the doubles between the result and the correctly rounded value. Both readings of
"within `c` ulp" are covered: the distance `c ulp(y)` (`within_ulp`), and `c` steps from double to double, which
just below a power of two can go up to `2 c ulp(y)` (`within_steps`).
-/

open NSOrbit NSOrbit.KitFloat

namespace Hand

private lemma two0_m : (2 : ℝ) ≠ 0 := by norm_num

/-- As `ulp_of_rounded`, also for the first binade of the normal range. -/
theorem ulp_of_rounded' (M : ArithModel) {x r c : ℝ} {k : ℤ} (hk : -1022 ≤ k) (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ x)
    (lo : (2 : ℝ) ^ k ≤ M.rn x) (c0 : 0 ≤ c) (cs : c ≤ 100) (h : |r - M.rn x| ≤ c * (2 * u * (2 : ℝ) ^ k)) :
    |r - x| ≤ (2 * c + 1) * u * x := by
  by_cases hk' : -1021 ≤ k
  · exact ulp_of_rounded M hk' hx lo c0 cs h
  obtain rfl : k = -1022 := by omega
  have u0 : (0 : ℝ) < u := u_pos
  have err : |M.rn x - x| ≤ u * x := rn_rel_err_pos M hx
  have tri : |r - x| ≤ |r - M.rn x| + |M.rn x - x| := abs_sub_le _ _ _
  have e1 : c * (2 * u * (2 : ℝ) ^ (-1022 : ℤ)) ≤ c * (2 * u * x) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity)) c0
  have e2 : c * (2 * u * x) + u * x = (2 * c + 1) * u * x := by ring
  linarith

/-- The unit in the last place of a real number, for doubles: `2^(e-52)` with `2^e ≤ |y| < 2^(e+1)`, and `etaMin`
below `2^-1022`. -/
noncomputable def ulp (y : ℝ) : ℝ :=
  if |y| < (2 : ℝ) ^ (-1022 : ℤ) then etaMin else 2 * u * (2 : ℝ) ^ (Int.log 2 |y|)

lemma ulp_neg (y : ℝ) : ulp (-y) = ulp y := by simp only [ulp, abs_neg]

lemma two_u_first : 2 * u * (2 : ℝ) ^ (-1022 : ℤ) = etaMin := by
  have h := etaMin_half_eq_u_mul
  linear_combination -2 * h

lemma log_bounds {y : ℝ} (y0 : 0 < y) : (2 : ℝ) ^ (Int.log 2 y) ≤ y ∧ y < (2 : ℝ) ^ (Int.log 2 y + 1) := by
  have a := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) y0
  have b := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) y
  exact ⟨by simpa using a, by simpa using b⟩

lemma le_log {y : ℝ} {k : ℤ} (h : (2 : ℝ) ^ k ≤ y) : k ≤ Int.log 2 y := by
  have y0 : 0 < y := lt_of_lt_of_le (zpow_pos (by norm_num) _) h
  have b := (log_bounds y0).2
  have := h.trans_lt b
  rw [zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at this
  omega

lemma ulp_first {y : ℝ} (y0 : 0 ≤ y) (h : y ≤ (2 : ℝ) ^ (-1022 : ℤ)) : ulp y = etaMin := by
  unfold ulp
  rw [abs_of_nonneg y0]
  split_ifs with h1
  · rfl
  have e : y = (2 : ℝ) ^ (-1022 : ℤ) := le_antisymm h (not_lt.1 h1)
  have l : Int.log 2 y = -1022 := by
    rw [e]
    exact_mod_cast Int.log_zpow (R := ℝ) (b := 2) (by norm_num) (-1022)
  rw [l]; exact two_u_first

private lemma within_ulp_nonneg (M : ArithModel) {x r c : ℝ} (x0 : 0 ≤ x) (c0 : 0 ≤ c) (cs : c ≤ 100)
    (h : |r - M.rn x| ≤ c * ulp (M.rn x)) :
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ x → |r - x| ≤ (2 * c + 1) * u * x) ∧
    (x ≤ (2 : ℝ) ^ (-1022 : ℤ) → |r - x| ≤ (c + 1) * etaMin) := by
  have y0 : 0 ≤ M.rn x := rn_nonneg M x0
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have yn : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn x := le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) hx
    have yp : 0 < M.rn x := lt_of_lt_of_le (zpow_pos (by norm_num) _) yn
    have e : ulp (M.rn x) = 2 * u * (2 : ℝ) ^ (Int.log 2 (M.rn x)) := by
      unfold ulp
      rw [abs_of_nonneg y0, if_neg (not_lt.2 yn)]
    rw [e] at h
    exact ulp_of_rounded' M (le_log yn) hx (log_bounds yp).1 c0 cs h
  · have ys : M.rn x ≤ (2 : ℝ) ^ (-1022 : ℤ) := rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) hx
    rw [ulp_first y0 ys] at h
    exact ulp_of_rounded_small M x0 hx h

/-- **A result within `c ulp` of `RN x`**, for every real `x`. -/
theorem within_ulp (M : ArithModel) {x r c : ℝ} (c0 : 0 ≤ c) (cs : c ≤ 100) (h : |r - M.rn x| ≤ c * ulp (M.rn x)) :
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ |x| → |r - x| ≤ (2 * c + 1) * u * |x|) ∧
    (|x| ≤ (2 : ℝ) ^ (-1022 : ℤ) → |r - x| ≤ (c + 1) * etaMin) ∧
    |r - x| ≤ (2 * c + 1) * u * |x| + (c + 1) * etaMin := by
  have main : ((2 : ℝ) ^ (-1022 : ℤ) ≤ |x| → |r - x| ≤ (2 * c + 1) * u * |x|) ∧
      (|x| ≤ (2 : ℝ) ^ (-1022 : ℤ) → |r - x| ≤ (c + 1) * etaMin) := by
    rcases le_or_gt 0 x with x0 | x0
    · rw [abs_of_nonneg x0]
      exact within_ulp_nonneg M x0 c0 cs h
    · have h' : |(-r) - M.rn (-x)| ≤ c * ulp (M.rn (-x)) := by
        rw [rn_neg, ulp_neg, show -r - -M.rn x = -(r - M.rn x) by ring, abs_neg]
        exact h
      have e : |(-r) - (-x)| = |r - x| := by rw [show -r - -x = -(r - x) by ring, abs_neg]
      have k := within_ulp_nonneg M (x := -x) (r := -r) (by linarith) c0 cs h'
      rw [e] at k
      rw [abs_of_neg x0]
      exact k
  refine ⟨main.1, main.2, ?_⟩
  have a : 0 ≤ (2 * c + 1) * u * |x| := mul_nonneg (mul_nonneg (by linarith) u_nonneg) (abs_nonneg _)
  have b : 0 ≤ (c + 1) * etaMin := mul_nonneg (by linarith) etaMin_nonneg
  rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) |x| with g | g
  · exact (main.1 g).trans (le_add_of_nonneg_right b)
  · exact (main.2 g.le).trans (le_add_of_nonneg_left a)

/-- Rounding to nearest, for a number of the binade `[2^k, 2^(k+1))`: the error is at most half the spacing. -/
lemma rn_half_spacing (M : ArithModel) {x : ℝ} {k : ℤ} (hk : -1022 ≤ k) (lo : (2 : ℝ) ^ k ≤ x)
    (hi : x < (2 : ℝ) ^ (k + 1)) : |M.rn x - x| ≤ u * (2 : ℝ) ^ k := by
  set s : ℝ := (2 : ℝ) ^ (k - 52) with hs
  have s0 : 0 < s := zpow_pos (by norm_num) _
  set m : ℤ := round (x / s) with hm
  have near : |x / s - m| ≤ 1 / 2 := abs_sub_round _
  have dist : |(m : ℝ) * s - x| ≤ s / 2 := by
    have e : (m : ℝ) * s - x = -((x / s - m) * s) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos s0]
    have := mul_le_mul_of_nonneg_right near s0.le
    linarith
  have top : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (53 : ℕ) * s := by
    rw [hs, ← zpow_natCast, ← zpow_add₀ two0_m]; congr 1; push_cast; ring
  have x0 : 0 ≤ x := (zpow_nonneg (by norm_num) _).trans lo
  have m0 : (0 : ℤ) ≤ m := by
    have h1 : (0 : ℝ) ≤ x / s := div_nonneg x0 s0.le
    have h2 := (abs_le.1 near).2
    have h3 : (-1 : ℝ) < (m : ℝ) := by linarith
    have h4 : (-1 : ℤ) < m := by exact_mod_cast h3
    omega
  have m1 : m ≤ 2 ^ 53 := by
    have h1 : x / s < (2 : ℝ) ^ (53 : ℕ) := by rw [div_lt_iff₀ s0, ← top]; exact hi
    have h2 := (abs_le.1 near).1
    have h3 : (m : ℝ) < ((2 ^ 53 + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h4 : m < 2 ^ 53 + 1 := by exact_mod_cast h3
    omega
  have f : IsFloat64Unbounded ((m : ℝ) * s) := by
    rcases eq_or_lt_of_le m1 with e | l
    · have : (m : ℝ) * s = (2 : ℝ) ^ (k + 1) := by rw [e, top]; push_cast; ring
      rw [this]
      exact isFloat64Unbounded_zpow (by omega)
    · exact isFloat64Unbounded_dyadic (by rw [abs_of_nonneg m0]; omega) (by omega)
  refine (M.rn_nearest x _ f).trans (dist.trans (le_of_eq ?_))
  have e : u * (2 : ℝ) ^ k = s / 2 := by
    rw [hs, u_eq, ← zpow_add₀ two0_m, eq_div_iff two0_m, ← zpow_add_one₀ two0_m]
    congr 1; ring
  exact e.symm

/-- **The reading "at most `c` doubles away".** `y = RN x`. Within `c ulp(y)` on both sides nothing is new. Where `y`
is within `c ulp(y)` of the next power of two, `c` steps up can reach `y + 2 c ulp(y)`; the bound is the same. -/
theorem within_steps (M : ArithModel) {x r c : ℝ} (c0 : 0 ≤ c) (cs : c ≤ 100) (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ x)
    (below : M.rn x - c * ulp (M.rn x) ≤ r)
    (above : r ≤ M.rn x + c * ulp (M.rn x) ∨
      ((2 : ℝ) ^ (Int.log 2 (M.rn x) + 1) - c * ulp (M.rn x) ≤ M.rn x ∧ r ≤ M.rn x + 2 * c * ulp (M.rn x))) :
    |r - x| ≤ (2 * c + 1) * u * x := by
  have x0 : 0 < x := lt_of_lt_of_le (zpow_pos (by norm_num) _) hx
  have yn : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn x := le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) hx
  have yp : 0 < M.rn x := lt_of_lt_of_le (zpow_pos (by norm_num) _) yn
  have ulp0 : 0 ≤ ulp (M.rn x) := by
    unfold ulp
    split_ifs
    · exact etaMin_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (zpow_nonneg (by norm_num) _)
  have near : r ≤ M.rn x + c * ulp (M.rn x) → |r - x| ≤ (2 * c + 1) * u * x := fun a => by
    have h : |r - M.rn x| ≤ c * ulp (M.rn x) := abs_le.2 ⟨by linarith, by linarith⟩
    have := (within_ulp M c0 cs h).1 (by rwa [abs_of_pos x0])
    rwa [abs_of_pos x0] at this
  rcases above with a | ⟨top, a⟩
  · exact near a
  rcases le_or_gt r (M.rn x + c * ulp (M.rn x)) with g | g
  · exact near g
  set k := Int.log 2 (M.rn x) with hk
  have k1 : -1022 ≤ k := le_log yn
  have b := log_bounds yp
  rw [← hk] at b
  have eu : ulp (M.rn x) = 2 * u * (2 : ℝ) ^ k := by
    unfold ulp
    rw [abs_of_pos yp, if_neg (not_lt.2 yn), ← hk]
  have p0 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  have p1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [zpow_add_one₀ two0_m]; ring
  have u0 := u_pos
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have xhi : x < (2 : ℝ) ^ (k + 1) := by
    by_contra h
    have := le_rn_of_le M (isFloat64Unbounded_zpow (e := k + 1) (by omega)) (not_lt.1 h)
    exact absurd b.2 (not_lt.2 this)
  have cu : c * u ≤ 1 / 10 ^ 13 := by
    have := mul_le_mul cs uu u0.le (by norm_num : (0 : ℝ) ≤ 100)
    linarith
  have xlo : (2 : ℝ) ^ k ≤ x := by
    by_contra h
    have h1 := rn_le_of_le M (isFloat64Unbounded_zpow (e := k) (by omega)) (not_le.1 h).le
    rw [eu, p1] at top
    have h2 : c * (2 * u * (2 : ℝ) ^ k) ≤ 2 * (1 / 10 ^ 13) * (2 : ℝ) ^ k := by
      have := mul_le_mul_of_nonneg_right cu p0.le
      nlinarith
    linarith
  have err := rn_half_spacing M k1 xlo xhi
  have tri : |r - x| ≤ |r - M.rn x| + |M.rn x - x| := abs_sub_le _ _ _
  have d : |r - M.rn x| ≤ 2 * c * ulp (M.rn x) := by
    have : 0 ≤ c * ulp (M.rn x) := mul_nonneg c0 ulp0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e2 := (abs_le.1 err).2
  have xbig : (2 : ℝ) ^ k * (2 - (2 * c + 1) * u) ≤ x := by
    try rw [eu, p1] at top
    linear_combination top + e2
  have sq : (2 * c + 1) * ((2 * c + 1) * u) ≤ 1 := by
    have h1 : (2 * c + 1) * u ≤ 201 * (1 / 10 ^ 15) := mul_le_mul (by linarith) uu u0.le (by norm_num)
    have h2 := mul_le_mul (show 2 * c + 1 ≤ 201 by linarith) h1 (mul_nonneg (by linarith) u0.le)
      (by norm_num : (0 : ℝ) ≤ 201)
    linarith
  have key : (4 * c + 1) * (u * (2 : ℝ) ^ k) ≤ (2 * c + 1) * u * x := by
    have h1 := mul_le_mul_of_nonneg_left xbig (show (0 : ℝ) ≤ (2 * c + 1) * u from mul_nonneg (by linarith) u0.le)
    have h2 := mul_le_mul_of_nonneg_right sq (mul_nonneg u0.le p0.le)
    linear_combination h1 + h2
  have d' : 2 * c * ulp (M.rn x) = 4 * c * (u * (2 : ℝ) ^ k) := by rw [eu]; ring
  have : (4 * c + 1) * (u * (2 : ℝ) ^ k) = 4 * c * (u * (2 : ℝ) ^ k) + u * (2 : ℝ) ^ k := by ring
  linarith

/-- **The modulus on the card** (`hypot`, 2 ulp; L1), in the two forms of `torch_modulus` and `ModulusBound`. -/
theorem torch_modulus_bounds (M : ArithModel) {z : ℂ} {r : ℝ} (h : |r - M.rn ‖z‖| ≤ 2 * ulp (M.rn ‖z‖)) :
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ ‖z‖ → |r - ‖z‖| ≤ 5 * u * ‖z‖) ∧
    (‖z‖ < (2 : ℝ) ^ (-1022 : ℤ) → |r - ‖z‖| ≤ 3 * etaMin) := by
  have w := within_ulp M (x := ‖z‖) (r := r) (c := 2) (by norm_num) (by norm_num) h
  rw [abs_of_nonneg (norm_nonneg z)] at w
  exact ⟨fun hz => (w.1 hz).trans_eq (by ring), fun hz => (w.2.1 hz.le).trans_eq (by ring)⟩

end Hand

#print axioms Hand.within_ulp
#print axioms Hand.within_steps
#print axioms Hand.torch_modulus_bounds

end

/-! ### Part: SumTree -/

section

/-!
# Any formula made of rounded sums, differences, products and fused steps

`Tree` is a formula: rounded product, sum, difference (`add s (neg t)`), negation and fused multiply-add of stored
numbers, in any order and with any brackets. `terms` are the exact products in it, with their signs. If the result is
finite, then so are all factors, and the error is at most `((1+u)^k - 1)` times the sum of the sizes of the `k` terms
that are not 0, besides `k etaMin/2 (1+u)^k` for lost small numbers. Sums of stored numbers lose no small numbers.

Used for `vector_norm` (`HandComplex.lean`, program `models/cell_models.py:289`, `Assumptions.md`, section 8, L5) and for
complex matrix products with three real products (`HandThreeProducts.lean`, `holds/enclosures.py:294-336`).
-/

open NSOrbit NSOrbit.KitFloat

namespace Hand

inductive Tree where
  | prod (a b : Float64Val)
  | add (s t : Tree)
  | neg (t : Tree)
  | fma (a b : Float64Val) (t : Tree)

namespace Tree

noncomputable def eval (M : ArithModel) : Tree → Float64Val
  | prod a b => M.mul_rn a b
  | add s t => M.add_rn (s.eval M) (t.eval M)
  | neg t => (t.eval M).neg
  | fma a b t => M.fma_rn a b (t.eval M)

/-- The exact products, with their signs. -/
noncomputable def terms : Tree → List ℝ
  | prod a b => [a.val * b.val]
  | add s t => s.terms ++ t.terms
  | neg t => t.terms.map Neg.neg
  | fma a b t => (a.val * b.val) :: t.terms

/-- The factors of all products. -/
def factors : Tree → List (Float64Val × Float64Val)
  | prod a b => [(a, b)]
  | add s t => s.factors ++ t.factors
  | neg t => t.factors
  | fma a b t => (a, b) :: t.factors

/-- The number of terms that are not 0. -/
noncomputable def count (l : List ℝ) : ℕ := open Classical in (l.filter fun v => decide (v ≠ 0)).length

/-- The sum of the sizes. -/
noncomputable def size (l : List ℝ) : ℝ := (l.map fun v => |v|).sum

lemma count_nil : count [] = 0 := by simp [count]

lemma count_cons_zero (l : List ℝ) : count (0 :: l) = count l := by
  unfold count; rw [List.filter_cons_of_neg (by simp)]

lemma count_cons_ne {v : ℝ} (h : v ≠ 0) (l : List ℝ) : count (v :: l) = count l + 1 := by
  unfold count; rw [List.filter_cons_of_pos (by simpa using h), List.length_cons]

lemma count_append (s t : List ℝ) : count (s ++ t) = count s + count t := by
  unfold count; rw [List.filter_append, List.length_append]

lemma count_neg (t : List ℝ) : count (t.map Neg.neg) = count t := by
  induction t with
  | nil => rfl
  | cons v t ih =>
    by_cases h : v = 0
    · subst h; rw [List.map_cons, neg_zero, count_cons_zero, count_cons_zero, ih]
    · rw [List.map_cons, count_cons_ne (neg_ne_zero.2 h), count_cons_ne h, ih]

lemma size_nonneg (l : List ℝ) : 0 ≤ size l :=
  List.sum_nonneg fun x hx => by obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg v

lemma size_cons (v : ℝ) (l : List ℝ) : size (v :: l) = |v| + size l := by simp [size]

lemma size_append (s t : List ℝ) : size (s ++ t) = size s + size t := by simp [size]

lemma size_neg (t : List ℝ) : size (t.map Neg.neg) = size t := by
  induction t with
  | nil => rfl
  | cons v t ih => rw [List.map_cons, size_cons, size_cons, abs_neg, ih]

lemma sum_neg (t : List ℝ) : (t.map Neg.neg).sum = -t.sum := by
  induction t with
  | nil => simp
  | cons v t ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih]; ring

lemma all_zero {l : List ℝ} (h : count l = 0) : l.sum = 0 ∧ size l = 0 := by
  induction l with
  | nil => simp [size]
  | cons v l ih =>
    by_cases hv : v = 0
    · subst hv
      rw [count_cons_zero] at h
      rw [List.sum_cons, size_cons, abs_zero, zero_add, zero_add]
      exact ih h
    · rw [count_cons_ne hv] at h
      omega

/-- The bound for `k` terms that are not 0, of total size `A`. -/
noncomputable def bound (k : ℕ) (A : ℝ) : ℝ := ((1 + u) ^ k - 1) * A + k * (etaMin / 2) * (1 + u) ^ k

lemma one_le_pow' (k : ℕ) : 1 ≤ (1 + u) ^ k := one_le_pow₀ one_le_one_add_u

lemma bound_nonneg (k : ℕ) {A : ℝ} (A0 : 0 ≤ A) : 0 ≤ bound k A := by
  unfold bound
  have h := one_le_pow' k
  have e := etaMin_nonneg
  have h1 : 0 ≤ ((1 + u) ^ k - 1) * A := mul_nonneg (by linarith) A0
  have h2 : 0 ≤ (k : ℝ) * (etaMin / 2) * (1 + u) ^ k := by
    have := k.cast_nonneg (α := ℝ)
    positivity
  linarith

/-- One rounded sum of two inexact numbers. -/
private lemma step_add {a b As At vs vt ss st : ℝ} {ks kt : ℕ} (ks1 : 1 ≤ ks) (kt1 : 1 ≤ kt)
    (As0 : 0 ≤ As) (At0 : 0 ≤ At) (hs : |vs - ss| ≤ bound ks As) (ht : |vt - st| ≤ bound kt At)
    (ha : |ss| ≤ As) (hb : |st| ≤ At) (hr : |a - (vs + vt)| ≤ u * |vs + vt|) (hb' : b = ss + st) :
    |a - b| ≤ bound (ks + kt) (As + At) := by
  have u0 := u_nonneg
  have h1 : |vs + vt| ≤ (|vs - ss| + |vt - st|) + (As + At) := by
    have e : vs + vt = ((vs - ss) + (vt - st)) + (ss + st) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ((abs_add_le _ _).trans (add_le_add ha hb)))
  have h2 : |a - b| ≤ (1 + u) * (|vs - ss| + |vt - st|) + u * (As + At) := by
    have tri : |a - b| ≤ |a - (vs + vt)| + |(vs + vt) - b| := abs_sub_le _ _ _
    have e : (vs + vt) - b = (vs - ss) + (vt - st) := by rw [hb']; ring
    rw [e] at tri
    have h3 := abs_add_le (vs - ss) (vt - st)
    have h4 := mul_le_mul_of_nonneg_left h1 u0
    linarith
  refine h2.trans ?_
  have p1 : (1 + u) ^ (ks + 1) ≤ (1 + u) ^ (ks + kt) := pow_le_pow_right₀ one_le_one_add_u (by omega)
  have p2 : (1 + u) ^ (kt + 1) ≤ (1 + u) ^ (ks + kt) := pow_le_pow_right₀ one_le_one_add_u (by omega)
  have q1 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 1 + u by linarith)
  have q2 := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 1 + u by linarith)
  have r1 := mul_le_mul_of_nonneg_right p1 As0
  have r2 := mul_le_mul_of_nonneg_right p2 At0
  have e0 := etaMin_nonneg
  have s1 := mul_le_mul_of_nonneg_left p1 (show (0 : ℝ) ≤ ks * (etaMin / 2) by
    have := ks.cast_nonneg (α := ℝ); positivity)
  have s2 := mul_le_mul_of_nonneg_left p2 (show (0 : ℝ) ≤ kt * (etaMin / 2) by
    have := kt.cast_nonneg (α := ℝ); positivity)
  unfold bound at q1 q2 ⊢
  push_cast
  rw [pow_succ] at r1 r2 s1 s2
  linear_combination q1 + q2 + r1 + r2 + s1 + s2

/-- **Any formula.** A finite result: all factors are finite, and the error is bounded by the number and the size of the
terms that are not 0. -/
theorem contract (M : ArithModel) (t : Tree) (fin : (t.eval M).IsFin) :
    (∀ p ∈ t.factors, p.1.IsFin ∧ p.2.IsFin) ∧ |(t.eval M).val - t.terms.sum| ≤ bound (count t.terms) (size t.terms) ∧
    |t.terms.sum| ≤ size t.terms ∧ (count t.terms = 0 → (t.eval M).val = 0) := by
  have abs_sum : ∀ l : List ℝ, |l.sum| ≤ size l := by
    intro l
    induction l with
    | nil => simp [size]
    | cons v l ih =>
      rw [List.sum_cons, size_cons]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have prod_err : ∀ v : ℝ, v ≠ 0 → |M.rn v - v| ≤ bound 1 |v| := by
    intro v _
    refine (abs_rn_sub_le M v).trans ?_
    unfold bound
    rw [pow_one]
    push_cast
    nlinarith [mul_nonneg e0 u0]
  induction t with
  | prod a b =>
    have ab := mul_rn_isFin_args M (a := a) (b := b) fin
    have ev : (eval M (prod a b)).val = M.rn (a.val * b.val) := mul_rn_val M fin
    refine ⟨fun p hp => ?_, ?_, abs_sum _, fun c => ?_⟩
    · simp only [factors, List.mem_singleton] at hp; subst hp; exact ab
    · rw [ev]
      by_cases h : a.val * b.val = 0
      · simp only [terms, h, rn_zero, List.sum_cons, List.sum_nil, add_zero, sub_zero, abs_zero]
        exact bound_nonneg _ (size_nonneg _)
      · have c : count [a.val * b.val] = 1 := by rw [count_cons_ne h, count_nil]
        simp only [terms, c, size_cons, List.sum_cons, List.sum_nil, add_zero]
        have s : size ([] : List ℝ) = 0 := by simp [size]
        rw [s, add_zero]
        exact prod_err _ h
    · rw [ev]
      by_cases h : a.val * b.val = 0
      · rw [h, rn_zero]
      · simp only [terms] at c
        rw [count_cons_ne h] at c
        omega
  | add s t ihs iht =>
    have args := add_rn_isFin_args M (a := s.eval M) (b := t.eval M) fin
    obtain ⟨fs, es, as', zs⟩ := ihs args.1
    obtain ⟨ft, et, at', zt⟩ := iht args.2
    have ev : (eval M (add s t)).val = M.rn ((s.eval M).val + (t.eval M).val) := add_rn_val M fin
    have us := isFloat64Unbounded_val args.1
    have ut := isFloat64Unbounded_val args.2
    have cnt : count (add s t).terms = count s.terms + count t.terms := by rw [terms, count_append]
    refine ⟨fun p hp => ?_, ?_, abs_sum _, fun c => ?_⟩
    · simp only [factors, List.mem_append] at hp
      exact hp.elim (fs p) (ft p)
    · rw [ev, cnt]
      simp only [terms, List.sum_append, size_append]
      by_cases cs : count s.terms = 0
      · rw [zs cs, zero_add, rn_of_unbounded M ut, (all_zero cs).1, (all_zero cs).2, cs, zero_add, zero_add,
          zero_add]
        exact et
      by_cases ct : count t.terms = 0
      · rw [zt ct, add_zero, rn_of_unbounded M us, (all_zero ct).1, (all_zero ct).2, ct, add_zero, add_zero,
          add_zero]
        exact es
      exact step_add (by omega) (by omega) (size_nonneg _) (size_nonneg _) es et as' at' (rn_add_err M us ut) rfl
    · rw [cnt] at c
      rw [ev, zs (by omega), zt (by omega), add_zero, rn_zero]
  | neg t ih =>
    have f : (t.eval M).IsFin := isFin_neg_iff.1 fin
    obtain ⟨ft, et, -, zt⟩ := ih f
    have ev : (eval M (neg t)).val = -(t.eval M).val := val_neg _
    refine ⟨ft, ?_, abs_sum _, fun c => ?_⟩
    · rw [ev]
      simp only [terms, count_neg, size_neg, sum_neg]
      rw [show -(eval M t).val - -t.terms.sum = -((eval M t).val - t.terms.sum) by ring, abs_neg]
      exact et
    · simp only [terms, count_neg] at c
      rw [ev, zt c, neg_zero]
  | fma a b t ih =>
    have args := fma_rn_isFin_args M (a := a) (b := b) (c := t.eval M) fin
    obtain ⟨ft, et, at', zt⟩ := ih args.2.2
    have ev : (eval M (fma a b t)).val = M.rn (a.val * b.val + (t.eval M).val) := fma_rn_val M fin
    have ut := isFloat64Unbounded_val args.2.2
    refine ⟨fun p hp => ?_, ?_, abs_sum _, fun c => ?_⟩
    · simp only [factors, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨args.1, args.2.1⟩
      · exact ft p hp
    · rw [ev]
      simp only [terms, List.sum_cons, size_cons]
      by_cases h : a.val * b.val = 0
      · rw [h, zero_add, zero_add, rn_of_unbounded M ut, abs_zero, zero_add, count_cons_zero]
        exact et
      rw [count_cons_ne h]
      by_cases ct : count t.terms = 0
      · rw [zt ct, add_zero, (all_zero ct).1, (all_zero ct).2, ct, add_zero, add_zero, zero_add]
        exact prod_err _ h
      set v := a.val * b.val with hv
      set w := (eval M t).val with hw
      set S := t.terms.sum with hS
      set A := size t.terms with hA
      set k := count t.terms with hk
      have A0 : 0 ≤ A := size_nonneg _
      have h1 := abs_rn_sub_le M (v + w)
      have h2 : |v + w| ≤ |v| + |w - S| + A := by
        have e : v + w = v + (w - S) + S := by ring
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) at')
      have h3 : |M.rn (v + w) - (v + S)| ≤ (1 + u) * |w - S| + u * (|v| + A) + etaMin / 2 := by
        have tri : |M.rn (v + w) - (v + S)| ≤ |M.rn (v + w) - (v + w)| + |(v + w) - (v + S)| := abs_sub_le _ _ _
        rw [show (v + w) - (v + S) = w - S by ring] at tri
        have h4 := mul_le_mul_of_nonneg_left h2 u0
        linarith
      refine h3.trans ?_
      have p0 : 1 + u ≤ (1 + u) ^ (k + 1) := by
        have := pow_le_pow_right₀ one_le_one_add_u (show 1 ≤ k + 1 by omega)
        rwa [pow_one] at this
      have q := mul_le_mul_of_nonneg_left et (show (0 : ℝ) ≤ 1 + u by linarith)
      have r : u * |v| ≤ ((1 + u) ^ (k + 1) - 1) * |v| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg v)
      have one : (1 : ℝ) ≤ (1 + u) ^ (k + 1) := one_le_pow' _
      have s := mul_le_mul_of_nonneg_left one (show 0 ≤ etaMin / 2 by linarith)
      unfold bound at q ⊢
      rw [pow_succ] at r s ⊢
      push_cast
      linear_combination q + r + s
    · simp only [terms] at c
      by_cases h : a.val * b.val = 0
      · rw [h, count_cons_zero] at c
        rw [ev, h, zt c, add_zero, rn_zero]
      · rw [count_cons_ne h] at c
        omega

end Tree

end Hand

#print axioms Hand.Tree.contract

end

/-! ### Part: Complex -/

section

/-!
# The constants of `Assumptions.md`, section 8, L1 and L5, which were counted by hand

The formulas are those of the source of PyTorch 2.9.1 named there (`Sources.md`, L1, L5): product `ac - bd`, `ad + bc`;
quotient with the scaling by the larger part of the divisor; reciprocal as `1/z` by the same quotient; root
`polar(sqrt(abs z), arg z / 2)`; sine and cosine through `sinh` and `cosh`; `exp z = (e cos y, e sin y)`;
`vector_norm` as the root of a sum of squares. Each rounded operation may be fused with a following sum, as the
compiler of the card likes. `M.rn` is rounding to nearest with no upper end: all statements are for runs in which
nothing overflows. A library function is any value within the bound of the table of the CUDA guide
(`Hand.within_ulp`: 2 ulp give `5 u |x| + 3 eta`, 1 ulp gives `3 u |x| + 2 eta`).

Used by: `adjoint/adjoint_defect.py:225`, `bounds/second_model_suprema`, `defect/projected.py:159, 214`,
`holds/covers.py:171-260`, `holds/enclosures.py:402, 716`, `models/cell_models.py:289, 466-502`.

Where a bound of L1 holds only up to terms of order `u^2` (`sin`, `cos`: `11 u + 35 u^2`; `exp`: `9 u + 23 u^2`) the
statement here says `11.1 u` and `9.01 u`. All pages that use them have `16 u`.
-/

open NSOrbit NSOrbit.KitFloat

namespace Hand

variable (M : ArithModel)

private lemma two0 : (2 : ℝ) ≠ 0 := by norm_num

private lemma eta_le_u_sq : etaMin ≤ u * u * (2 : ℝ) ^ (-900 : ℤ) := by
  have e : u * u * (2 : ℝ) ^ (-900 : ℤ) = (2 : ℝ) ^ (-1006 : ℤ) := by
    rw [u_eq, ← zpow_add₀ two0, ← zpow_add₀ two0]; norm_num
  rw [e, etaMin_eq]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private lemma eta_le_u_sq_one : etaMin ≤ u * u := by
  refine eta_le_u_sq.trans ?_
  have h : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have := mul_le_mul_of_nonneg_left h (mul_nonneg u_nonneg u_nonneg)
  linarith

private lemma u_small : u ≤ 1 / 10 ^ 15 := u_le

/-! ## Norms of pairs -/

private lemma norm_mk_le {a b c : ℝ} (c0 : 0 ≤ c) (h : a ^ 2 + b ^ 2 ≤ c ^ 2) : ‖(⟨a, b⟩ : ℂ)‖ ≤ c := by
  rw [Complex.norm_def, Real.sqrt_le_left c0, Complex.normSq_apply]
  change a * a + b * b ≤ c ^ 2
  nlinarith

private lemma sq_norm_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change a * a + b * b = _
  ring

private lemma sq_norm' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma norm_comp {z : ℂ} {a b : ℝ} (h1 : |z.re| ≤ a) (h2 : |z.im| ≤ b) : ‖z‖ ≤ ‖(⟨a, b⟩ : ℂ)‖ := by
  have r : z.re ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have i : z.im ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h : ‖z‖ ^ 2 ≤ ‖(⟨a, b⟩ : ℂ)‖ ^ 2 := by rw [sq_norm', sq_norm_mk]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- Components within `x + e`: the norm of the `x` and the two `e`. -/
private lemma norm_split {z : ℂ} {x1 x2 e1 e2 : ℝ} (h1 : |z.re| ≤ x1 + e1) (h2 : |z.im| ≤ x2 + e2) (e10 : 0 ≤ e1)
    (e20 : 0 ≤ e2) : ‖z‖ ≤ ‖(⟨x1, x2⟩ : ℂ)‖ + (e1 + e2) := by
  refine (norm_comp h1 h2).trans ?_
  have e : (⟨x1 + e1, x2 + e2⟩ : ℂ) = ⟨x1, x2⟩ + ⟨e1, e2⟩ := Complex.ext rfl rfl
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  change |e1| + |e2| = _
  rw [abs_of_nonneg e10, abs_of_nonneg e20]

private lemma norm_scaled {k a b : ℝ} (k0 : 0 ≤ k) : ‖(⟨k * a, k * b⟩ : ℂ)‖ = k * ‖(⟨a, b⟩ : ℂ)‖ := by
  have e : (⟨k * a, k * b⟩ : ℂ) = (k : ℂ) * ⟨a, b⟩ := by
    apply Complex.ext <;> simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg k0]

private lemma norm_abs_pair (a b : ℝ) : ‖(⟨|a|, |b|⟩ : ℂ)‖ = ‖(⟨a, b⟩ : ℂ)‖ := by
  have h : ‖(⟨|a|, |b|⟩ : ℂ)‖ ^ 2 = ‖(⟨a, b⟩ : ℂ)‖ ^ 2 := by rw [sq_norm_mk, sq_norm_mk, sq_abs, sq_abs]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-! ## The product of complex numbers -/

/-- `p + q` for two products: both rounded and then added, or one of them fused into the sum. -/
def Two (p q r : ℝ) : Prop := r = M.rn (M.rn p + M.rn q) ∨ r = M.rn (p + M.rn q) ∨ r = M.rn (M.rn p + q)

lemma two_err {p q r : ℝ} (h : Two M p q r) :
    |r - (p + q)| ≤ (2 * u + u ^ 2) * (|p| + |q|) + (1 + u) * etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have e1 := abs_rn_sub_le M p
  have e2 := abs_rn_sub_le M q
  have p0 := abs_nonneg p
  have q0 := abs_nonneg q
  have mixed : ∀ a b : ℝ, |M.rn (a + M.rn b) - (a + b)| ≤ (2 * u + u ^ 2) * (|a| + |b|) + (1 + u) * etaMin := by
    intro a b
    have eb := abs_rn_sub_le M b
    have h1 := abs_rn_sub_le M (a + M.rn b)
    have h2 : |a + M.rn b| ≤ |a| + |b| + |M.rn b - b| := by
      have e : a + M.rn b = (a + b) + (M.rn b - b) := by ring
      rw [e]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have tri : |M.rn (a + M.rn b) - (a + b)| ≤ |M.rn (a + M.rn b) - (a + M.rn b)| + |M.rn b - b| := by
      have := abs_sub_le (M.rn (a + M.rn b)) (a + M.rn b) (a + b)
      rwa [show a + M.rn b - (a + b) = M.rn b - b by ring] at this
    have h3 := mul_le_mul_of_nonneg_left h2 u0
    have h4 := mul_le_mul_of_nonneg_left eb (show (0 : ℝ) ≤ 1 + u by linarith)
    have h5 := mul_nonneg u0 (mul_nonneg u0 (abs_nonneg a))
    have h6 := mul_nonneg u0 e0
    have h7 := mul_nonneg u0 (abs_nonneg a)
    nlinarith
  rcases h with rfl | rfl | rfl
  · have h1 := rn_add_err M (M.rn_mem p) (M.rn_mem q)
    have h2 : |M.rn p + M.rn q| ≤ |p| + |q| + |M.rn p - p| + |M.rn q - q| := by
      have e : M.rn p + M.rn q = p + q + (M.rn p - p) + (M.rn q - q) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have tri : |M.rn (M.rn p + M.rn q) - (p + q)| ≤
        |M.rn (M.rn p + M.rn q) - (M.rn p + M.rn q)| + (|M.rn p - p| + |M.rn q - q|) := by
      have := abs_sub_le (M.rn (M.rn p + M.rn q)) (M.rn p + M.rn q) (p + q)
      rw [show M.rn p + M.rn q - (p + q) = (M.rn p - p) + (M.rn q - q) by ring] at this
      exact this.trans (add_le_add le_rfl (abs_add_le _ _))
    have h3 := mul_le_mul_of_nonneg_left h2 u0
    have h4 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) (show (0 : ℝ) ≤ 1 + u by linarith)
    nlinarith
  · exact mixed p q
  · have := mixed q p
    rw [add_comm q, add_comm q p, add_comm |q|] at this
    exact this

lemma two_zero_right {p r : ℝ} (h : Two M p 0 r) : r = M.rn p := by
  rcases h with rfl | rfl | rfl <;> simp only [rn_zero, add_zero, rn_rn]

/-- **The product**: each part `ac - bd`, `ad + bc`, fused or not. L1 has `2.83 u`, and at most `etaMin` more in each
part. -/
theorem cmul (z w : ℂ) {re im : ℝ} (hre : Two M (z.re * w.re) (-(z.im * w.im)) re)
    (him : Two M (z.re * w.im) (z.im * w.re) im) :
    ‖(⟨re, im⟩ : ℂ) - z * w‖ ≤ 283 / 100 * u * (‖z‖ * ‖w‖) + 2 * etaMin := by
  have u0 := u_nonneg
  have us := u_small
  have e0 := etaMin_nonneg
  set N := ‖z‖ * ‖w‖ with hN
  have N0 : 0 ≤ N := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have cauchy : ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = ‖z‖ ^ 2 → c ^ 2 + d ^ 2 = ‖w‖ ^ 2 → |a * c| + |b * d| ≤ N := by
    intro a b c d h1 h2
    have s : (|a * c| + |b * d|) ^ 2 ≤ N ^ 2 := by
      rw [hN, mul_pow, ← h1, ← h2, abs_mul, abs_mul, ← sq_abs a, ← sq_abs b, ← sq_abs c, ← sq_abs d]
      nlinarith [sq_nonneg (|a| * |d| - |b| * |c|)]
    exact (pow_le_pow_iff_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) N0 two_ne_zero).1 s
  have hz := (sq_norm' z).symm
  have hw := (sq_norm' w).symm
  have P : |z.re * w.re| + |-(z.im * w.im)| ≤ N := by
    rw [abs_neg]; exact cauchy _ _ _ _ hz hw
  have Q : |z.re * w.im| + |z.im * w.re| ≤ N :=
    cauchy _ _ _ _ hz (by rw [add_comm]; exact hw)
  set a := (2 * u + u ^ 2) * N + (1 + u) * etaMin with ha
  have g0 : 0 ≤ 2 * u + u ^ 2 := by positivity
  have a0 : 0 ≤ a := add_nonneg (mul_nonneg g0 N0) (mul_nonneg (by linarith) e0)
  have r1 : |((⟨re, im⟩ : ℂ) - z * w).re| ≤ a := by
    have e : ((⟨re, im⟩ : ℂ) - z * w).re = re - (z.re * w.re + -(z.im * w.im)) := by
      rw [Complex.sub_re, Complex.mul_re]; ring
    rw [e]
    exact (two_err M hre).trans (add_le_add (mul_le_mul_of_nonneg_left P g0) le_rfl)
  have r2 : |((⟨re, im⟩ : ℂ) - z * w).im| ≤ a := by
    have e : ((⟨re, im⟩ : ℂ) - z * w).im = im - (z.re * w.im + z.im * w.re) := by
      rw [Complex.sub_im, Complex.mul_im]
    rw [e]
    exact (two_err M him).trans (add_le_add (mul_le_mul_of_nonneg_left Q g0) le_rfl)
  refine (norm_comp r1 r2).trans ?_
  have b0 : 0 ≤ 283 / 100 * u * N + 2 * etaMin :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) u0) N0) (mul_nonneg (by norm_num) e0)
  refine norm_mk_le b0 ?_
  have h : 14143 / 10000 * a ≤ 283 / 100 * u * N + 2 * etaMin := by
    have h1 : 14143 / 10000 * (2 * u + u ^ 2) ≤ 283 / 100 * u := by nlinarith
    have h2 : 14143 / 10000 * (1 + u) ≤ 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h1 N0
    have h4 := mul_le_mul_of_nonneg_right h2 e0
    rw [ha]; linarith
  have h5 := pow_le_pow_left₀ (mul_nonneg (by norm_num) a0) h 2
  nlinarith [sq_nonneg a]

/-- A factor that is real: one rounding in each part (L1). -/
theorem cmul_real (z : ℂ) (s : ℝ) {re im : ℝ} (hre : re = M.rn (z.re * s)) (him : im = M.rn (z.im * s)) :
    ‖(⟨re, im⟩ : ℂ) - z * (s : ℂ)‖ ≤ u * (‖z‖ * |s|) + etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have r1 : |((⟨re, im⟩ : ℂ) - z * (s : ℂ)).re| ≤ (u * |s|) * |z.re| + etaMin / 2 := by
    have e : ((⟨re, im⟩ : ℂ) - z * (s : ℂ)).re = re - z.re * s := by
      rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [e, hre]
    refine (abs_rn_sub_le M _).trans (le_of_eq ?_)
    rw [abs_mul]; ring
  have r2 : |((⟨re, im⟩ : ℂ) - z * (s : ℂ)).im| ≤ (u * |s|) * |z.im| + etaMin / 2 := by
    have e : ((⟨re, im⟩ : ℂ) - z * (s : ℂ)).im = im - z.im * s := by
      rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [e, him]
    refine (abs_rn_sub_le M _).trans (le_of_eq ?_)
    rw [abs_mul]; ring
  refine (norm_split r1 r2 (by linarith) (by linarith)).trans (le_of_eq ?_)
  have z' : (⟨z.re, z.im⟩ : ℂ) = z := rfl
  rw [norm_scaled (mul_nonneg u0 (abs_nonneg s)), norm_abs_pair, z']
  ring

/-! ## The quotient -/

/-- `a + p` for a stored `a` and a product `p`: rounded product and sum, or fused. -/
def Sum1 (a p r : ℝ) : Prop := r = M.rn (a + M.rn p) ∨ r = M.rn (a + p)

private lemma sum1_err {a p r : ℝ} (ha : IsFloat64Unbounded a) (h : Sum1 M a p r) :
    |r - (a + p)| ≤ u * |a + p| + (1 + u) * (u * |p|) + (1 + u) * (etaMin / 2) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have ep := abs_rn_sub_le M p
  rcases h with rfl | rfl
  · have h1 := rn_add_err M ha (M.rn_mem p)
    have h2 : |a + M.rn p| ≤ |a + p| + |M.rn p - p| := by
      have e : a + M.rn p = (a + p) + (M.rn p - p) := by ring
      rw [e]; exact abs_add_le _ _
    have tri : |M.rn (a + M.rn p) - (a + p)| ≤ |M.rn (a + M.rn p) - (a + M.rn p)| + |M.rn p - p| := by
      have := abs_sub_le (M.rn (a + M.rn p)) (a + M.rn p) (a + p)
      rwa [show a + M.rn p - (a + p) = M.rn p - p by ring] at this
    have h3 := mul_le_mul_of_nonneg_left h2 u0
    have h4 := mul_le_mul_of_nonneg_left ep (show (0 : ℝ) ≤ 1 + u by linarith)
    linarith
  · have h1 := abs_rn_sub_le M (a + p)
    have h2 := mul_nonneg (show (0 : ℝ) ≤ 1 + u by linarith) (mul_nonneg u0 (abs_nonneg p))
    have h3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + u by linarith) (show 0 ≤ etaMin / 2 by linarith)
    linarith

/-- The quotient `(a + ib)/(c + id)` of the program, branch `|d| ≤ |c|`. -/
def Quot1 (a b c d re im : ℝ) : Prop :=
  ∃ s p q, Sum1 M c (d * M.rn (d / c)) s ∧ Sum1 M a (b * M.rn (d / c)) p ∧ Sum1 M b (-(a * M.rn (d / c))) q ∧
    re = M.rn (p * M.rn (1 / s)) ∧ im = M.rn (q * M.rn (1 / s))

/-- The branch `|d| > |c|`: `rat = c/d`, `scl = 1/(d + c rat)`, `re = (a rat + b) scl`, `im = (b rat - a) scl`. -/
def Quot2 (a b c d re im : ℝ) : Prop :=
  ∃ s p q, Sum1 M d (c * M.rn (c / d)) s ∧ Sum1 M b (a * M.rn (c / d)) p ∧ Sum1 M (-a) (b * M.rn (c / d)) q ∧
    re = M.rn (p * M.rn (1 / s)) ∧ im = M.rn (q * M.rn (1 / s))

def Quot (a b c d re im : ℝ) : Prop :=
  if |d| ≤ |c| then Quot1 M a b c d re im else Quot2 M a b c d re im

lemma quot2_reduce {a b c d re im : ℝ} (h : Quot2 M a b c d re im) : Quot1 M b (-a) d (-c) re im := by
  obtain ⟨s, p, q, hs, hp, hq, hre, him⟩ := h
  have rat : M.rn (-c / d) = -M.rn (c / d) := by rw [neg_div, rn_neg]
  refine ⟨s, p, q, ?_, ?_, ?_, hre, him⟩
  · rw [rat, neg_mul_neg]; exact hs
  · rw [rat, neg_mul_neg]; exact hp
  · rw [rat, mul_neg, neg_neg]; exact hq

/-- What the two branches have in common: the ratio, the sum and its inverse. -/
private lemma scale_facts {c d s : ℝ} (hc1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |c|) (hc2 : |c| ≤ (2 : ℝ) ^ (900 : ℤ))
    (cf : IsFloat64Unbounded c) (hd : |d| ≤ |c|) (hs : Sum1 M c (d * M.rn (d / c)) s) :
    |d / c| ≤ 1 ∧ |M.rn (d / c) - d / c| ≤ u * |d / c| + etaMin / 2 ∧ 0 < |c * (1 + (d / c) ^ 2)| ∧
    |c| ≤ |c * (1 + (d / c) ^ 2)| ∧ |M.rn (1 / s) * (c * (1 + (d / c) ^ 2)) - 1| ≤ 302 / 100 * u := by
  have u0 := u_nonneg
  have us := u_small
  have e0 := etaMin_nonneg
  have cp : 0 < |c| := lt_of_lt_of_le (zpow_pos (by norm_num) _) hc1
  have c0 : c ≠ 0 := abs_pos.1 cp
  set r := d / c with hr
  have r1 : |r| ≤ 1 := by rw [hr, abs_div]; exact (div_le_one cp).2 hd
  have dr : d = c * r := by rw [hr]; field_simp
  have er := abs_rn_sub_le M r
  set rat := M.rn r with hrat
  set S := c * (1 + r ^ 2) with hS
  have r0 := abs_nonneg r
  have rr : r ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ r0 r1
  have r20 : 0 ≤ r ^ 2 := sq_nonneg r
  have Sa : |S| = |c| * (1 + r ^ 2) := by rw [hS, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + r ^ 2)]
  have cS : |c| ≤ |S| := by
    rw [Sa]; exact le_mul_of_one_le_right cp.le (by linarith)
  have Sp : 0 < |S| := lt_of_lt_of_le cp cS
  refine ⟨r1, er, Sp, cS, ?_⟩
  have h1 := sum1_err M cf hs
  have dS : |c + d * rat - S| ≤ |c| * (u * r ^ 2 + |r| * (etaMin / 2)) := by
    have e : c + d * rat - S = c * (r * (rat - r)) := by rw [hS, dr]; ring
    rw [e, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ cp.le
    refine (mul_le_mul_of_nonneg_left er r0).trans (le_of_eq ?_)
    rw [← sq_abs r]; ring
  have rata : |rat| ≤ |r| * (1 + u) + etaMin / 2 := by
    have : |rat| ≤ |r| + |rat - r| := by
      have := abs_add_le r (rat - r); rwa [add_sub_cancel] at this
    linarith
  have drat : |d * rat| ≤ |c| * (r ^ 2 * (1 + u) + |r| * (etaMin / 2)) := by
    rw [abs_mul, dr, abs_mul]
    have := mul_le_mul_of_nonneg_left rata (mul_nonneg cp.le r0)
    refine this.trans (le_of_eq ?_)
    rw [← sq_abs r]; ring
  have sum : |c + d * rat| ≤ |S| + |c| * (u * r ^ 2 + |r| * (etaMin / 2)) := by
    have := abs_add_le S (c + d * rat - S)
    rw [add_sub_cancel] at this
    linarith
  have half : |c| * r ^ 2 ≤ |S| / 2 := by
    have h := mul_le_mul_of_nonneg_left (show r ^ 2 ≤ (1 + r ^ 2) / 2 by linarith) cp.le
    rw [Sa]; linarith
  have cr : |c| * |r| ≤ |S| := (mul_le_of_le_one_right cp.le r1).trans cS
  have eS : etaMin ≤ u * u * |S| :=
    eta_le_u_sq.trans (mul_le_mul_of_nonneg_left (hc1.trans cS) (mul_nonneg u0 u0))
  have eu : etaMin ≤ u * u := eta_le_u_sq_one
  have main : |s - S| ≤ 201 / 100 * u * |S| := by
    have tri : |s - S| ≤ |s - (c + d * rat)| + |c + d * rat - S| := abs_sub_le _ _ _
    have a1 := mul_le_mul_of_nonneg_left sum u0
    have a2 := mul_le_mul_of_nonneg_left drat (mul_nonneg (show (0 : ℝ) ≤ 1 + u by linarith) u0)
    have total : |s - S| ≤ u * |S| + (|c| * r ^ 2) * (u * (1 + u) * (2 + u))
        + (|c| * |r|) * (etaMin / 2 * ((1 + u) * (1 + u))) + (1 + u) * (etaMin / 2) := by
      linear_combination tri + h1 + a1 + a2 + dS
    have b1 := mul_le_mul_of_nonneg_right half (show 0 ≤ u * (1 + u) * (2 + u) by positivity)
    have b2 := mul_le_mul_of_nonneg_right cr
      (show 0 ≤ etaMin / 2 * ((1 + u) * (1 + u)) by positivity)
    have k1 : etaMin / 2 * ((1 + u) * (1 + u)) ≤ u * u := by
      have : (1 + u) * (1 + u) ≤ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ etaMin / 2 by linarith)
      linarith
    have b3 := mul_le_mul_of_nonneg_left k1 Sp.le
    have b4 : (1 + u) * (etaMin / 2) ≤ u * u * |S| := by
      have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith) (show 0 ≤ etaMin / 2 by linarith)
      linarith
    have q : u * |S| + |S| / 2 * (u * (1 + u) * (2 + u)) + |S| * (u * u) + u * u * |S| ≤ 201 / 100 * u * |S| := by
      have k : u + u * (1 + u) * (2 + u) / 2 + u * u + u * u ≤ 201 / 100 * u := by
        have e : u + u * (1 + u) * (2 + u) / 2 + u * u + u * u = u * (2 + 7 / 2 * u + u * u / 2) := by ring
        rw [e, mul_comm (201 / 100) u]
        exact mul_le_mul_of_nonneg_left (by nlinarith) u0
      have := mul_le_mul_of_nonneg_right k Sp.le
      linear_combination this
    linarith
  have slow : (1 - 201 / 100 * u) * |S| ≤ |s| := by
    have := abs_sub_abs_le_abs_sub S s
    rw [abs_sub_comm] at this
    linarith
  have c1 : 0 < 1 - 201 / 100 * u := by linarith
  have sp : 0 < |s| := lt_of_lt_of_le (mul_pos c1 Sp) slow
  have s0 : s ≠ 0 := abs_pos.1 sp
  have shi : |s| ≤ (2 : ℝ) ^ (902 : ℤ) := by
    have h2 : |s| ≤ |S| + |s - S| := by
      have := abs_add_le S (s - S); rwa [add_sub_cancel] at this
    have h3 : |S| ≤ 2 * |c| := by
      rw [Sa, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith) cp.le
    have h4 : |s| ≤ 4 * |c| := by
      have : 201 / 100 * u * |S| ≤ |S| := mul_le_of_le_one_left Sp.le (by linarith)
      linarith
    have e : (2 : ℝ) ^ (902 : ℤ) = 4 * (2 : ℝ) ^ (900 : ℤ) := by
      rw [show (902 : ℤ) = 2 + 900 by norm_num, zpow_add₀ two0]; congr 1; norm_num
    rw [e]; linarith
  have inv : |M.rn (1 / s) - 1 / s| ≤ u * |1 / s| := by
    refine rn_rel_err_of_ge M ?_
    rw [abs_div, abs_one, one_div]
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-902 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (-902 : ℤ) = ((2 : ℝ) ^ (902 : ℤ))⁻¹ := by rw [← zpow_neg]
    exact h1.trans (h2 ▸ inv_anti₀ sp shi)
  have key : |M.rn (1 / s) * S - 1| * |s| ≤ 301 / 100 * u * |S| := by
    have e : (M.rn (1 / s) * S - 1) * s = (M.rn (1 / s) - 1 / s) * s * S + (S - s) := by field_simp; ring
    rw [← abs_mul, e]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(M.rn (1 / s) - 1 / s) * s * S| ≤ u * |S| := by
      rw [abs_mul, abs_mul]
      have h2 := mul_le_mul_of_nonneg_right inv sp.le
      have h3 : u * |1 / s| * |s| = u := by
        rw [abs_div, abs_one]; field_simp
      rw [h3] at h2
      exact mul_le_mul_of_nonneg_right h2 Sp.le
    rw [abs_sub_comm S]
    linarith
  have key2 : |M.rn (1 / s) * S - 1| * (1 - 201 / 100 * u) ≤ 301 / 100 * u := by
    have h1 := (mul_le_mul_of_nonneg_left slow (abs_nonneg (M.rn (1 / s) * S - 1))).trans key
    rw [← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 Sp
  have k : 301 / 100 * u ≤ 302 / 100 * u * (1 - 201 / 100 * u) := by nlinarith
  exact le_of_mul_le_mul_right (key2.trans k) c1

/-- One part of the quotient: the numerator `a + m r`. -/
private lemma part_err {a m r S s p out : ℝ} (af : IsFloat64Unbounded a) (r1 : |r| ≤ 1)
    (er : |M.rn r - r| ≤ u * |r| + etaMin / 2) (Sp : 0 < |S|) (κ : |M.rn (1 / s) * S - 1| ≤ 302 / 100 * u)
    (hp : Sum1 M a (m * M.rn r) p) (ho : out = M.rn (p * M.rn (1 / s))) :
    |out - (a + m * r) / S| ≤ 504 / 100 * u * |(a + m * r) / S| + 202 / 100 * u * |m * r / S|
      + (2 * etaMin * (|m| + 1) / |S| + etaMin / 2) := by
  have u0 := u_nonneg
  have us := u_small
  have e0 := etaMin_nonneg
  set N := a + m * r with hN
  set rat := M.rn r with hrat
  set k := M.rn (1 / s) * S with hk
  have S0 : S ≠ 0 := abs_pos.1 Sp
  have m0 := abs_nonneg m
  have r0 := abs_nonneg r
  have h1 := sum1_err M af hp
  have mer : |m * rat - m * r| ≤ |m| * (u * |r| + etaMin / 2) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left er m0
  have rata : |rat| ≤ |r| * (1 + u) + etaMin / 2 := by
    have : |rat| ≤ |r| + |rat - r| := by
      have := abs_add_le r (rat - r); rwa [add_sub_cancel] at this
    linarith
  have mrat : |m * rat| ≤ |m| * (|r| * (1 + u) + etaMin / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left rata m0
  have sum : |a + m * rat| ≤ |N| + |m| * (u * |r| + etaMin / 2) := by
    have e : a + m * rat = N + (m * rat - m * r) := by rw [hN]; ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add le_rfl mer)
  have pN : |p - N| ≤ u * |N| + 201 / 100 * u * |m * r| + etaMin * (|m| + 1) := by
    have tri : |p - N| ≤ |p - (a + m * rat)| + |m * rat - m * r| := by
      have := abs_sub_le p (a + m * rat) N
      rwa [show a + m * rat - N = m * rat - m * r by rw [hN]; ring] at this
    have a1 := mul_le_mul_of_nonneg_left sum u0
    have a2 := mul_le_mul_of_nonneg_left mrat (mul_nonneg (show (0 : ℝ) ≤ 1 + u by linarith) u0)
    have total : |p - N| ≤ u * |N| + (|m| * |r|) * (u * (1 + u) * (2 + u))
        + |m| * (etaMin / 2 * ((1 + u) * (1 + u))) + (1 + u) * (etaMin / 2) := by
      linear_combination tri + h1 + a1 + a2 + mer
    have c1 : u * (1 + u) * (2 + u) ≤ 201 / 100 * u := by
      have : (1 + u) * (2 + u) ≤ 201 / 100 := by nlinarith
      have := mul_le_mul_of_nonneg_left this u0
      linarith
    have c2 : etaMin / 2 * ((1 + u) * (1 + u)) ≤ etaMin := by
      have : (1 + u) * (1 + u) ≤ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ etaMin / 2 by linarith)
      linarith
    have c3 : (1 + u) * (etaMin / 2) ≤ etaMin := by
      have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith) (show 0 ≤ etaMin / 2 by linarith)
      linarith
    have d1 := mul_le_mul_of_nonneg_left c1 (mul_nonneg m0 r0)
    have d2 := mul_le_mul_of_nonneg_left c2 m0
    rw [abs_mul m r]
    linarith
  have ka : |k| ≤ 1 + 302 / 100 * u := by
    have : |k| ≤ 1 + |k - 1| := by
      have := abs_add_le (1 : ℝ) (k - 1); rwa [add_sub_cancel, abs_one] at this
    linarith
  have pk : p * M.rn (1 / s) - N / S = ((p - N) * k + N * (k - 1)) / S := by rw [hk]; field_simp; ring
  set E := (|p - N| * |k| + |N| * |k - 1|) / |S| with hE
  have E0 : 0 ≤ E := div_nonneg (by positivity) Sp.le
  have h2 : |p * M.rn (1 / s) - N / S| ≤ E := by
    rw [pk, abs_div, hE]
    refine div_le_div_of_nonneg_right ?_ Sp.le
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul (p - N) k, abs_mul N (k - 1)]
  have h3 : |p * M.rn (1 / s)| ≤ |N / S| + E := by
    have := abs_add_le (N / S) (p * M.rn (1 / s) - N / S)
    rw [add_sub_cancel] at this
    linarith
  have h4 : |out - N / S| ≤ u * |N / S| + (1 + u) * E + etaMin / 2 := by
    have h5 := abs_rn_sub_le M (p * M.rn (1 / s))
    rw [← ho] at h5
    have tri : |out - N / S| ≤ |out - p * M.rn (1 / s)| + |p * M.rn (1 / s) - N / S| := abs_sub_le _ _ _
    have h6 := mul_le_mul_of_nonneg_left h3 u0
    linear_combination tri + h5 + h6 + h2
  have h7 : (1 + u) * E ≤ (101 / 100 * u * |N| + 202 / 100 * u * |m * r| + 2 * etaMin * (|m| + 1)) / |S|
      + 303 / 100 * u * |N| / |S| := by
    rw [hE, ← add_div, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ Sp.le
    have g1 : (1 + u) * |k| ≤ 1 + 5 * u := by
      have := mul_le_mul_of_nonneg_left ka (show (0 : ℝ) ≤ 1 + u by linarith)
      nlinarith
    have g2 : (1 + u) * |k - 1| ≤ 303 / 100 * u := by
      have := mul_le_mul_of_nonneg_left κ (show (0 : ℝ) ≤ 1 + u by linarith)
      nlinarith
    have g3 := mul_le_mul g1 pN (abs_nonneg _) (by linarith : (0 : ℝ) ≤ 1 + 5 * u)
    have g4 := mul_le_mul_of_nonneg_left g2 (abs_nonneg N)
    have g5 : (1 + 5 * u) * (u * |N| + 201 / 100 * u * |m * r| + etaMin * (|m| + 1))
        ≤ 101 / 100 * u * |N| + 202 / 100 * u * |m * r| + 2 * etaMin * (|m| + 1) := by
      have i1 : (1 + 5 * u) * u ≤ 101 / 100 * u := by nlinarith
      have i2 : (1 + 5 * u) * (201 / 100 * u) ≤ 202 / 100 * u := by nlinarith
      have i3 : (1 + 5 * u) * etaMin ≤ 2 * etaMin := mul_le_mul_of_nonneg_right (by linarith) e0
      have j1 := mul_le_mul_of_nonneg_right i1 (abs_nonneg N)
      have j2 := mul_le_mul_of_nonneg_right i2 (abs_nonneg (m * r))
      have j3 := mul_le_mul_of_nonneg_right i3 (show (0 : ℝ) ≤ |m| + 1 by linarith)
      linear_combination j1 + j2 + j3
    linear_combination g3 + g4 + g5
  have e : u * |N / S| + ((101 / 100 * u * |N| + 202 / 100 * u * |m * r| + 2 * etaMin * (|m| + 1)) / |S|
      + 303 / 100 * u * |N| / |S|) + etaMin / 2
      = 504 / 100 * u * |N / S| + 202 / 100 * u * |m * r / S| + (2 * etaMin * (|m| + 1) / |S| + etaMin / 2) := by
    rw [abs_div, abs_div (m * r)]; ring
  linarith

private lemma quot_exact {a b c d : ℝ} (c0 : c ≠ 0) :
    (⟨a, b⟩ : ℂ) / ⟨c, d⟩ = ⟨(a + b * (d / c)) / (c * (1 + (d / c) ^ 2)),
      (b - a * (d / c)) / (c * (1 + (d / c) ^ 2))⟩ := by
  have p : 0 < c * c + d * d := by
    have := mul_self_pos.2 c0
    have := mul_self_nonneg d
    linarith
  have q : 0 < 1 + (d / c) ^ 2 := by positivity
  apply Complex.ext
  · rw [Complex.div_re, Complex.normSq_apply]
    change a * c / (c * c + d * d) + b * d / (c * c + d * d) = (a + b * (d / c)) / (c * (1 + (d / c) ^ 2))
    have : c ^ 2 + d ^ 2 ≠ 0 := by nlinarith
    field_simp
  · rw [Complex.div_im, Complex.normSq_apply]
    change b * c / (c * c + d * d) - a * d / (c * c + d * d) = (b - a * (d / c)) / (c * (1 + (d / c) ^ 2))
    have : c ^ 2 + d ^ 2 ≠ 0 := by nlinarith
    field_simp

private lemma quot1_bound {a b c d re im : ℝ} (af : IsFloat64Unbounded a) (bf : IsFloat64Unbounded b)
    (cf : IsFloat64Unbounded c) (hc1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |c|) (hc2 : |c| ≤ (2 : ℝ) ^ (900 : ℤ)) (hd : |d| ≤ |c|)
    (h : Quot1 M a b c d re im) :
    ‖(⟨re, im⟩ : ℂ) - ⟨a, b⟩ / ⟨c, d⟩‖ ≤ 13 / 2 * u * ‖(⟨a, b⟩ : ℂ) / ⟨c, d⟩‖ + 4 * etaMin * (1 + 1 / |c|) := by
  obtain ⟨s, p, q, hs, hp, hq, hre, him⟩ := h
  have u0 := u_nonneg
  have us := u_small
  have e0 := etaMin_nonneg
  have cp : 0 < |c| := lt_of_lt_of_le (zpow_pos (by norm_num) _) hc1
  have c0 : c ≠ 0 := abs_pos.1 cp
  obtain ⟨r1, er, Sp, cS, κ⟩ := scale_facts M hc1 hc2 cf hd hs
  set r := d / c with hr
  set S := c * (1 + r ^ 2) with hS
  have S0 : S ≠ 0 := abs_pos.1 Sp
  have q' : Sum1 M b (-a * M.rn r) q := by rwa [neg_mul]
  have P1 := part_err M af r1 er Sp κ hp hre
  have P2 := part_err M bf r1 er Sp κ q' him
  rw [neg_mul, ← sub_eq_add_neg, abs_neg, neg_div, abs_neg] at P2
  have ex : (⟨a, b⟩ : ℂ) / ⟨c, d⟩ = ⟨(a + b * r) / S, (b - a * r) / S⟩ := quot_exact c0
  set N1 := (a + b * r) / S with hN1
  set N2 := (b - a * r) / S with hN2
  have r0 := abs_nonneg r
  have rr : r ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ r0 r1
  have r20 : 0 ≤ r ^ 2 := sq_nonneg r
  have Sa : |S| = |c| * (1 + r ^ 2) := by rw [hS, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + r ^ 2)]
  set Q := ‖(⟨N1, N2⟩ : ℂ)‖ with hQ
  have Q0 : 0 ≤ Q := norm_nonneg _
  set Z := ‖(⟨a, b⟩ : ℂ)‖ with hZ
  have Z0 : 0 ≤ Z := norm_nonneg _
  set t := Real.sqrt (1 + r ^ 2) with ht
  have t2 : t ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by linarith)
  have t0 : 0 < t := Real.sqrt_pos.2 (by linarith)
  have t1 : 1 ≤ t := by rw [ht]; exact Real.one_le_sqrt.2 (by linarith)
  have QZ : Q * |c| * t = Z := by
    have h : (Q * |c| * t) ^ 2 = Z ^ 2 := by
      rw [mul_pow, mul_pow, t2, sq_abs, hQ, hZ, sq_norm_mk, sq_norm_mk, hN1, hN2, hS]
      have : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    exact (pow_left_inj₀ (by positivity) Z0 two_ne_zero).1 h
  have X : ∀ z : ℂ, z = (⟨re, im⟩ : ℂ) - ⟨N1, N2⟩ →
      ‖z‖ ≤ 504 / 100 * u * Q + 202 / 100 * u * (|r / S| * Z)
        + (2 * etaMin * (|a| + |b| + 2) / |S| + etaMin) := by
    intro z hz
    have z1 : |z.re| ≤ (504 / 100 * u) * |N1| + (202 / 100 * u * |r / S|) * |b|
        + (2 * etaMin * (|b| + 1) / |S| + etaMin / 2) := by
      rw [hz, Complex.sub_re]
      refine P1.trans (le_of_eq ?_)
      rw [abs_div (b * r), abs_mul, abs_div r]; ring
    have z2 : |z.im| ≤ (504 / 100 * u) * |N2| + (202 / 100 * u * |r / S|) * |a|
        + (2 * etaMin * (|a| + 1) / |S| + etaMin / 2) := by
      rw [hz, Complex.sub_im]
      refine P2.trans (le_of_eq ?_)
      rw [abs_div (a * r), abs_mul, abs_div r]; ring
    have h1 := norm_split z1 z2 (add_nonneg (div_nonneg (by positivity) (abs_nonneg _)) (by linarith))
      (add_nonneg (div_nonneg (by positivity) (abs_nonneg _)) (by linarith))
    have e : (⟨504 / 100 * u * |N1| + 202 / 100 * u * |r / S| * |b|,
          504 / 100 * u * |N2| + 202 / 100 * u * |r / S| * |a|⟩ : ℂ)
        = ⟨504 / 100 * u * |N1|, 504 / 100 * u * |N2|⟩
          + ⟨202 / 100 * u * |r / S| * |b|, 202 / 100 * u * |r / S| * |a|⟩ := Complex.ext rfl rfl
    rw [e] at h1
    have h2 := h1.trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_scaled (by positivity), norm_scaled (mul_nonneg (by positivity) (abs_nonneg _)), norm_abs_pair,
      norm_abs_pair] at h2
    have swap : ‖(⟨b, a⟩ : ℂ)‖ = Z := by
      have h : ‖(⟨b, a⟩ : ℂ)‖ ^ 2 = Z ^ 2 := by rw [hZ, sq_norm_mk, sq_norm_mk, add_comm]
      exact (pow_left_inj₀ (norm_nonneg _) Z0 two_ne_zero).1 h
    rw [swap, ← hQ] at h2
    refine h2.trans (le_of_eq ?_)
    ring
  have m := X _ rfl
  have rt : |r| ≤ 7072 / 10000 * t := by
    have h : |r| ^ 2 ≤ (7072 / 10000 * t) ^ 2 := by
      rw [sq_abs, mul_pow, t2]; linarith
    exact (pow_le_pow_iff_left₀ r0 (by positivity) two_ne_zero).1 h
  have rel : |r / S| * Z ≤ 7072 / 10000 * Q := by
    rw [abs_div, Sa, ← QZ, div_mul_eq_mul_div, div_le_iff₀ (mul_pos cp (by linarith))]
    have h := mul_le_mul_of_nonneg_right rt (mul_nonneg (mul_nonneg Q0 cp.le) t0.le)
    have e : 7072 / 10000 * t * (Q * |c| * t) = 7072 / 10000 * Q * (|c| * (1 + r ^ 2)) := by
      rw [← t2]; ring
    linarith
  have big : ∀ v : ℝ, |v| ≤ Z → |v| / |S| ≤ Q := by
    intro v hv
    rw [div_le_iff₀ Sp, Sa]
    refine hv.trans ?_
    rw [← QZ, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ cp.le) Q0
    rw [← t2]
    calc t = t * 1 := (mul_one t).symm
      _ ≤ t * t := mul_le_mul_of_nonneg_left t1 t0.le
      _ = t ^ 2 := (sq t).symm
  have ha' : |a| ≤ Z := Complex.abs_re_le_norm (⟨a, b⟩ : ℂ)
  have hb' : |b| ≤ Z := Complex.abs_im_le_norm (⟨a, b⟩ : ℂ)
  have one : 1 / |S| ≤ 1 / |c| := one_div_le_one_div_of_le cp cS
  have abs_part : 2 * etaMin * (|a| + |b| + 2) / |S| + etaMin ≤ 4 * etaMin * Q + 4 * etaMin * (1 + 1 / |c|) := by
    have e : 2 * etaMin * (|a| + |b| + 2) / |S|
        = 2 * etaMin * (|a| / |S|) + 2 * etaMin * (|b| / |S|) + 4 * etaMin * (1 / |S|) := by ring
    have h1 := mul_le_mul_of_nonneg_left (big a ha') (show 0 ≤ 2 * etaMin by linarith)
    have h2 := mul_le_mul_of_nonneg_left (big b hb') (show 0 ≤ 2 * etaMin by linarith)
    have h3 := mul_le_mul_of_nonneg_left one (show 0 ≤ 4 * etaMin by linarith)
    rw [e]; linear_combination h1 + h2 + h3 + 3 * etaMin_nonneg
  have tiny : 4 * etaMin ≤ u / 100 := by
    have h := eta_le_u_sq_one
    have h2 : u * u ≤ u * (1 / 10 ^ 15) := mul_le_mul_of_nonneg_left us u0
    linarith
  have h4 := mul_le_mul_of_nonneg_right tiny Q0
  have h5 := mul_le_mul_of_nonneg_left rel (show (0 : ℝ) ≤ 202 / 100 * u by positivity)
  have h6 := mul_nonneg u0 Q0
  rw [ex, ← hQ]
  linear_combination m + abs_part + h4 + h5 + (13 / 2 - 504 / 100 - 1 / 100 - 202 / 100 * (7072 / 10000)) * h6

private lemma minus_i (a b : ℝ) : (⟨b, -a⟩ : ℂ) = -Complex.I * ⟨a, b⟩ := by
  apply Complex.ext <;> simp

/-- **The quotient** of complex numbers as PyTorch forms it, both branches: L1 has `6.5 u`. The divisor: its larger
part between `2^-900` and `2^900`. -/
theorem cdiv {a b c d re im : ℝ} (af : IsFloat64Unbounded a) (bf : IsFloat64Unbounded b) (cf : IsFloat64Unbounded c)
    (df : IsFloat64Unbounded d) (lo : (2 : ℝ) ^ (-900 : ℤ) ≤ max |c| |d|) (hi : max |c| |d| ≤ (2 : ℝ) ^ (900 : ℤ))
    (h : Quot M a b c d re im) :
    ‖(⟨re, im⟩ : ℂ) - ⟨a, b⟩ / ⟨c, d⟩‖ ≤
      13 / 2 * u * ‖(⟨a, b⟩ : ℂ) / ⟨c, d⟩‖ + 4 * etaMin * (1 + 1 / max |c| |d|) := by
  unfold Quot at h
  split_ifs at h with g
  · rw [max_eq_left g] at lo hi ⊢
    exact quot1_bound M af bf cf lo hi g h
  · have g' : |c| ≤ |d| := (not_le.1 g).le
    rw [max_eq_right g'] at lo hi ⊢
    have k := quot1_bound M bf (isFloat64Unbounded_neg af) df lo hi (by rwa [abs_neg]) (quot2_reduce M h)
    have e : (⟨b, -a⟩ : ℂ) / ⟨d, -c⟩ = ⟨a, b⟩ / ⟨c, d⟩ := by
      rw [minus_i a b, minus_i c d, mul_div_mul_left _ _ (neg_ne_zero.2 Complex.I_ne_zero)]
    rwa [e] at k

/-! ## The reciprocal -/

private lemma recip1 {c d re im : ℝ} (cf : IsFloat64Unbounded c) (hc1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |c|)
    (hc2 : |c| ≤ (2 : ℝ) ^ (900 : ℤ)) (hd : |d| ≤ |c|) (h : Quot1 M 1 0 c d re im) :
    ‖(⟨re, im⟩ : ℂ) - 1 / ⟨c, d⟩‖ ≤ 42 / 10 * u * ‖(1 : ℂ) / ⟨c, d⟩‖ + etaMin * (1 + 1 / |c|) := by
  obtain ⟨s, p, q, hs, hp, hq, hre, him⟩ := h
  have u0 := u_nonneg
  have us := u_small
  have e0 := etaMin_nonneg
  have cp : 0 < |c| := lt_of_lt_of_le (zpow_pos (by norm_num) _) hc1
  have c0 : c ≠ 0 := abs_pos.1 cp
  obtain ⟨r1, er, Sp, cS, κ⟩ := scale_facts M hc1 hc2 cf hd hs
  set r := d / c with hr
  set S := c * (1 + r ^ 2) with hS
  set scl := M.rn (1 / s) with hscl
  set rat := M.rn r with hrat
  have S0 : S ≠ 0 := abs_pos.1 Sp
  have ratf : IsFloat64Unbounded rat := M.rn_mem r
  have p1 : p = 1 := by
    rcases hp with h | h <;> rw [h]
    · rw [zero_mul, rn_zero, add_zero, rn_one]
    · rw [zero_mul, add_zero, rn_one]
  have q1 : q = -rat := by
    have e : M.rn (-rat) = -rat := rn_of_unbounded M (isFloat64Unbounded_neg ratf)
    rcases hq with h | h <;> rw [h]
    · rw [one_mul, rn_neg, rn_of_unbounded M ratf, zero_add, e]
    · rw [one_mul, zero_add, e]
  have re1 : re = scl := by rw [hre, p1, one_mul]; exact rn_rn M _
  set k := scl * S with hk
  have r0 := abs_nonneg r
  have ka : |k| ≤ 1 + 302 / 100 * u := by
    have : |k| ≤ 1 + |k - 1| := by
      have := abs_add_le (1 : ℝ) (k - 1); rwa [add_sub_cancel, abs_one] at this
    linarith
  have dre : |re - 1 / S| ≤ (u / |S|) * (302 / 100) := by
    have e : re - 1 / S = (k - 1) / S := by rw [re1, hk]; field_simp
    rw [e, abs_div]
    refine (div_le_div_of_nonneg_right κ Sp.le).trans (le_of_eq ?_)
    ring
  set E := (|rat - r| * |k| + |r| * |k - 1|) / |S| with hE
  have E0 : 0 ≤ E := div_nonneg (by positivity) Sp.le
  have h2 : |rat * scl - r / S| ≤ E := by
    have e : rat * scl - r / S = ((rat - r) * k + r * (k - 1)) / S := by rw [hk]; field_simp; ring
    rw [e, abs_div, hE]
    refine div_le_div_of_nonneg_right ?_ Sp.le
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul (rat - r) k, abs_mul r (k - 1)]
  have h3 : |rat * scl| ≤ |r / S| + E := by
    have := abs_add_le (r / S) (rat * scl - r / S)
    rw [add_sub_cancel] at this
    linarith
  have dim : |im - -(r / S)| ≤ (u / |S|) * (504 / 100 * |r|) + (etaMin / |S| + etaMin / 2) := by
    have h5 := abs_rn_sub_le M (q * scl)
    rw [← him] at h5
    have e1 : q * scl = -(rat * scl) := by rw [q1]; ring
    rw [e1, abs_neg] at h5
    have tri : |im - -(r / S)| ≤ |im - -(rat * scl)| + |rat * scl - r / S| := by
      have := abs_sub_le im (-(rat * scl)) (-(r / S))
      rwa [show -(rat * scl) - -(r / S) = -(rat * scl - r / S) by ring, abs_neg] at this
    have h6 := mul_le_mul_of_nonneg_left h3 u0
    have h4 : |im - -(r / S)| ≤ u * |r / S| + (1 + u) * E + etaMin / 2 := by
      linear_combination tri + h5 + h6 + h2
    have h7 : (1 + u) * E ≤ (101 / 100 * u * |r| + etaMin) / |S| + 303 / 100 * u * |r| / |S| := by
      rw [hE, ← add_div, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ Sp.le
      have g1 : (1 + u) * |k| ≤ 1 + 5 * u := by
        have := mul_le_mul_of_nonneg_left ka (show (0 : ℝ) ≤ 1 + u by linarith)
        nlinarith
      have g2 : (1 + u) * |k - 1| ≤ 303 / 100 * u := by
        have := mul_le_mul_of_nonneg_left κ (show (0 : ℝ) ≤ 1 + u by linarith)
        nlinarith
      have g3 := mul_le_mul g1 er (abs_nonneg _) (by linarith : (0 : ℝ) ≤ 1 + 5 * u)
      have g4 := mul_le_mul_of_nonneg_left g2 r0
      have g5 : (1 + 5 * u) * (u * |r| + etaMin / 2) ≤ 101 / 100 * u * |r| + etaMin := by
        have i1 : (1 + 5 * u) * u ≤ 101 / 100 * u := by nlinarith
        have i3 : (1 + 5 * u) * (etaMin / 2) ≤ etaMin := by
          have := mul_le_mul_of_nonneg_right (show 1 + 5 * u ≤ 2 by linarith) (show 0 ≤ etaMin / 2 by linarith)
          linarith
        have j1 := mul_le_mul_of_nonneg_right i1 r0
        linear_combination j1 + i3
      linear_combination g3 + g4 + g5
    have e : u * |r / S| + ((101 / 100 * u * |r| + etaMin) / |S| + 303 / 100 * u * |r| / |S|) + etaMin / 2
        = (u / |S|) * (504 / 100 * |r|) + (etaMin / |S| + etaMin / 2) := by
      rw [abs_div]; ring
    linarith
  have ex : (1 : ℂ) / ⟨c, d⟩ = ⟨1 / S, -(r / S)⟩ := by
    have one : (1 : ℂ) = ⟨1, 0⟩ := rfl
    rw [one, quot_exact c0]
    apply Complex.ext
    · change (1 + 0 * (d / c)) / (c * (1 + (d / c) ^ 2)) = 1 / S
      rw [zero_mul, add_zero, ← hr, ← hS]
    · change (0 - 1 * (d / c)) / (c * (1 + (d / c) ^ 2)) = -(r / S)
      rw [zero_sub, one_mul, ← hr, ← hS, neg_div]
  set t := Real.sqrt (1 + r ^ 2) with ht
  have rr : r ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ r0 r1
  have r20 : 0 ≤ r ^ 2 := sq_nonneg r
  have t2 : t ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by linarith)
  have t0 : 0 < t := Real.sqrt_pos.2 (by linarith)
  have Sa : |S| = |c| * t ^ 2 := by
    rw [hS, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + r ^ 2), t2]
  have Q : ‖(1 : ℂ) / ⟨c, d⟩‖ = 1 / (|c| * t) := by
    have h : ‖(1 : ℂ) / ⟨c, d⟩‖ ^ 2 = (1 / (|c| * t)) ^ 2 := by
      rw [ex, sq_norm_mk, div_pow (1 : ℝ) (|c| * t), mul_pow, sq_abs, t2, hS]
      have : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
      field_simp
      try ring
    exact (pow_left_inj₀ (norm_nonneg _) (div_nonneg zero_le_one (mul_pos cp t0).le) two_ne_zero).1 h
  have z1 : |((⟨re, im⟩ : ℂ) - 1 / ⟨c, d⟩).re| ≤ (u / |S|) * (302 / 100) + 0 := by
    rw [ex, Complex.sub_re, add_zero]; exact dre
  have z2 : |((⟨re, im⟩ : ℂ) - 1 / ⟨c, d⟩).im| ≤ (u / |S|) * (504 / 100 * |r|) + (etaMin / |S| + etaMin / 2) := by
    rw [ex, Complex.sub_im]; exact dim
  have m := norm_split z1 z2 le_rfl (add_nonneg (div_nonneg e0 (abs_nonneg _)) (by linarith))
  rw [norm_scaled (div_nonneg u0 (abs_nonneg _)), zero_add] at m
  have v : ‖(⟨302 / 100, 504 / 100 * |r|⟩ : ℂ)‖ ≤ 42 / 10 * t := by
    refine norm_mk_le (by positivity) ?_
    rw [mul_pow, mul_pow, t2, sq_abs]; linarith
  have h8 := mul_le_mul_of_nonneg_left v (div_nonneg u0 (abs_nonneg S))
  have e : u / |S| * (42 / 10 * t) = 42 / 10 * u * (1 / (|c| * t)) := by
    rw [Sa]; field_simp
    try ring
  have h9 : etaMin / |S| + etaMin / 2 ≤ etaMin * (1 + 1 / |c|) := by
    have h1 : etaMin / |S| ≤ etaMin / |c| := div_le_div_of_nonneg_left e0 cp cS
    have h2 : etaMin * (1 + 1 / |c|) = etaMin / |c| + etaMin := by ring
    linarith
  rw [Q]
  linarith

/-- The reciprocal `1/z` of PyTorch: the quotient of `1 + 0i` by `z`. L1 has `5 u`; here `4.2 u`. -/
theorem recip {c d re im : ℝ} (cf : IsFloat64Unbounded c) (df : IsFloat64Unbounded d)
    (lo : (2 : ℝ) ^ (-900 : ℤ) ≤ max |c| |d|) (hi : max |c| |d| ≤ (2 : ℝ) ^ (900 : ℤ)) (h : Quot M 1 0 c d re im) :
    ‖(⟨re, im⟩ : ℂ) - 1 / ⟨c, d⟩‖ ≤ 42 / 10 * u * ‖(1 : ℂ) / ⟨c, d⟩‖ + etaMin * (1 + 1 / max |c| |d|) := by
  unfold Quot at h
  split_ifs at h with g
  · rw [max_eq_left g] at lo hi ⊢
    exact recip1 M cf lo hi g h
  have g' : |c| ≤ |d| := (not_le.1 g).le
  rw [max_eq_right g'] at lo hi ⊢
  obtain ⟨s, p, q, hs, hp, hq, hre, him⟩ := h
  set rat := M.rn (c / d) with hrat
  set scl := M.rn (1 / s) with hscl
  have ratf : IsFloat64Unbounded rat := M.rn_mem _
  have sclf : IsFloat64Unbounded scl := M.rn_mem _
  have m1 : IsFloat64Unbounded (-1) := isFloat64Unbounded_neg isFloat64Unbounded_one
  have p1 : p = rat := by
    have e := rn_of_unbounded M ratf
    rcases hp with h | h <;> rw [h]
    · rw [one_mul, e, zero_add, e]
    · rw [one_mul, zero_add, e]
  have q1 : q = -1 := by
    have e := rn_of_unbounded M m1
    rcases hq with h | h <;> rw [h]
    · rw [zero_mul, rn_zero, add_zero, e]
    · rw [zero_mul, add_zero, e]
  have im1 : im = -scl := by
    rw [him, q1, neg_one_mul]
    exact rn_of_unbounded M (isFloat64Unbounded_neg sclf)
  have rm : M.rn (-c / d) = -rat := by rw [neg_div, rn_neg]
  have red : Quot1 M 1 0 d (-c) scl re := by
    refine ⟨s, 1, rat, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rm, neg_mul_neg]; exact hs
    · left; rw [zero_mul, rn_zero, add_zero, rn_one]
    · right
      rw [rm, one_mul, neg_neg, zero_add]
      exact (rn_of_unbounded M ratf).symm
    · rw [one_mul]; exact (rn_of_unbounded M sclf).symm
    · rw [← p1]; exact hre
  have k := recip1 M df lo hi (by rwa [abs_neg]) red
  have e1 : (⟨re, im⟩ : ℂ) = -Complex.I * ⟨scl, re⟩ := by rw [im1]; exact minus_i scl re
  have e2 : (1 : ℂ) / ⟨c, d⟩ = -Complex.I * (1 / ⟨d, -c⟩) := by
    rw [minus_i c d, one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero),
      one_mul]
  rw [e1, e2, ← mul_sub, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, one_mul]
  exact k

/-- Imaginary part 0: `1/(x + 0i)` is the rounded inverse of `x`, with imaginary part 0 (`Assumptions.md`, section 8,
L1; the sign of the zero is not recorded). -/
theorem recip_real {x re im : ℝ} (xf : IsFloat64Unbounded x) (h : Quot M 1 0 x 0 re im) :
    re = M.rn (1 / x) ∧ im = 0 := by
  unfold Quot at h
  rw [if_pos (by rw [abs_zero]; exact abs_nonneg x)] at h
  obtain ⟨s, p, q, hs, hp, hq, hre, him⟩ := h
  have r : M.rn (0 / x) = 0 := by rw [zero_div, rn_zero]
  have ex := rn_of_unbounded M xf
  have s1 : s = x := by
    rcases hs with h | h <;> rw [h, r] <;> simp [rn_zero, ex]
  have p1 : p = 1 := by
    rcases hp with h | h <;> rw [h, r] <;> simp [rn_zero, rn_one]
  have q1 : q = 0 := by
    rcases hq with h | h <;> rw [h, r] <;> simp [rn_zero]
  constructor
  · rw [hre, p1, s1, one_mul, rn_rn]
  · rw [him, q1, zero_mul, rn_zero]

/-! ## A number divided by an array, and real arrays -/

/-- A complex number `v` divided by an array entry `w`: the reciprocal, then the product (L1: `7.9 u`). -/
theorem num_over (v q wt p : ℂ) {A : ℝ} (A0 : 0 ≤ A) (hw : ‖wt - q‖ ≤ 42 / 10 * u * ‖q‖ + A)
    (hp : ‖p - v * wt‖ ≤ 283 / 100 * u * (‖v‖ * ‖wt‖) + 2 * etaMin) :
    ‖p - v * q‖ ≤ 79 / 10 * u * (‖v‖ * ‖q‖) + (2 * (‖v‖ * A) + 2 * etaMin) := by
  have u0 := u_nonneg
  have us := u_small
  have v0 := norm_nonneg v
  have q0 := norm_nonneg q
  have wn : ‖wt‖ ≤ ‖q‖ + (42 / 10 * u * ‖q‖ + A) := by
    have := norm_add_le q (wt - q)
    rw [add_sub_cancel] at this
    linarith
  have tri : ‖p - v * q‖ ≤ ‖p - v * wt‖ + ‖v‖ * ‖wt - q‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub p (v * wt) (v * q)
    rwa [← mul_sub, norm_mul] at this
  have h1 := mul_le_mul_of_nonneg_left hw v0
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left wn v0) (show (0 : ℝ) ≤ 283 / 100 * u by positivity)
  have vq := mul_nonneg v0 q0
  have key : (283 / 100 * u * (1 + 42 / 10 * u) + 42 / 10 * u) * (‖v‖ * ‖q‖) ≤ 79 / 10 * u * (‖v‖ * ‖q‖) :=
    mul_le_mul_of_nonneg_right (by nlinarith) vq
  have h3 : (283 / 100 * u) * (‖v‖ * A) ≤ 1 * (‖v‖ * A) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg v0 A0)
  linear_combination tri + hp + h1 + h2 + key + h3

/-- Real arrays: an array divided by a number, or a number divided by an array, is the product with the rounded inverse:
two roundings (L1, L5). -/
theorem real_quot {x c : ℝ} (hc : (2 : ℝ) ^ (-1022 : ℤ) ≤ |1 / c|) :
    |M.rn (x * M.rn (1 / c)) - x / c| ≤ (2 * u + u ^ 2) * |x / c| + etaMin / 2 := by
  have u0 := u_nonneg
  have i := rn_rel_err_of_ge M hc
  set w := M.rn (1 / c) with hw
  have h1 : |x * w - x / c| ≤ u * |x / c| := by
    have e : x * w - x / c = x * (w - 1 / c) := by ring
    rw [e, abs_mul]
    refine (mul_le_mul_of_nonneg_left i (abs_nonneg x)).trans (le_of_eq ?_)
    rw [show x / c = x * (1 / c) by ring, abs_mul x]; ring
  have h2 : |x * w| ≤ |x / c| + u * |x / c| := by
    have := abs_add_le (x / c) (x * w - x / c)
    rw [add_sub_cancel] at this
    linarith
  have h3 := abs_rn_sub_le M (x * w)
  have tri : |M.rn (x * w) - x / c| ≤ |M.rn (x * w) - x * w| + |x * w - x / c| := abs_sub_le _ _ _
  have h4 := mul_le_mul_of_nonneg_left h2 u0
  linear_combination tri + h3 + h4 + h1

end Hand

end

/-! ### Part: Functions -/

section

/-!
# Root, sine, cosine, exponential of complex numbers, and `vector_norm` (`Assumptions.md`, section 8, L1 and L5)

The formulas are those of the source of PyTorch 2.9.1 (`ATen/cuda/llvm_complex.cpp`): `sqrt z = polar(sqrt(abs z),
arg z / 2)`, `sin z = -i sinh(iz)`, `cos z = cosh(iz)`, `sinh(x + iy) = (sinh x cos y, cosh x sin y)`,
`exp(x + iy) = (e^x cos y, e^x sin y)`. Every library value is within the bound of the CUDA table: 2 ulp give
`5 u |x| + 3 eta`, 1 ulp gives `3 u |x| + 2 eta` (`Hand.within_ulp`).

The values at 0 that are needed for a real argument, `cosh(±0) = 1`, `sinh(±0) = ±0`, `exp(±0) = 1`, stand in the
CUDA Math API 13.0.1, double precision. Without them the bounds `5.1 u` of L1 would not follow.

Used by: `holds/covers.py:171-260` (root), `defect/projected.py`, `holds/enclosures.py:402`, `models/cell_models.py:289`
(`vector_norm`).
-/

open NSOrbit NSOrbit.KitFloat

namespace Hand

variable (M : ArithModel)

private lemma two0_f : (2 : ℝ) ≠ 0 := by norm_num

private lemma eta_le (k : ℤ) (hk : -1074 ≤ k) : etaMin ≤ (2 : ℝ) ^ k := by
  rw [etaMin_eq]; exact zpow_le_zpow_right₀ (by norm_num) hk

/-- A library value within `k u |x|`, and `a etaMin` for small numbers. -/
def Near (k a r x : ℝ) : Prop := |r - x| ≤ k * u * |x| + a * etaMin

private lemma norm_mk_le_f {a b c : ℝ} (c0 : 0 ≤ c) (h : a ^ 2 + b ^ 2 ≤ c ^ 2) : ‖(⟨a, b⟩ : ℂ)‖ ≤ c := by
  rw [Complex.norm_def, Real.sqrt_le_left c0, Complex.normSq_apply]
  change a * a + b * b ≤ c ^ 2
  nlinarith

private lemma sq_norm_mk_f (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change a * a + b * b = _
  ring

/-- Components within `k |x| + e`: the norm of the error is at most `k` times the norm of `x`, and the two `e`. -/
private lemma norm_parts {a b x y k e f : ℝ} (k0 : 0 ≤ k) (h1 : |a - x| ≤ k * |x| + e) (h2 : |b - y| ≤ k * |y| + f)
    (e0 : 0 ≤ e) (f0 : 0 ≤ f) : ‖(⟨a, b⟩ : ℂ) - ⟨x, y⟩‖ ≤ k * ‖(⟨x, y⟩ : ℂ)‖ + (e + f) := by
  have le : ‖(⟨a, b⟩ : ℂ) - ⟨x, y⟩‖ ≤ ‖(⟨k * |x| + e, k * |y| + f⟩ : ℂ)‖ := by
    have r : (a - x) ^ 2 ≤ (k * |x| + e) ^ 2 := by
      rw [← sq_abs (a - x)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have i : (b - y) ^ 2 ≤ (k * |y| + f) ^ 2 := by
      rw [← sq_abs (b - y)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have s : ‖(⟨a, b⟩ : ℂ) - ⟨x, y⟩‖ ^ 2 ≤ ‖(⟨k * |x| + e, k * |y| + f⟩ : ℂ)‖ ^ 2 := by
      have d : (⟨a, b⟩ : ℂ) - ⟨x, y⟩ = ⟨a - x, b - y⟩ := rfl
      rw [d, sq_norm_mk_f, sq_norm_mk_f]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 s
  refine le.trans ?_
  have d : (⟨k * |x| + e, k * |y| + f⟩ : ℂ) = (k : ℂ) * ⟨|x|, |y|⟩ + ⟨e, f⟩ := by
    apply Complex.ext <;> simp
  rw [d]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · have h : ‖(⟨|x|, |y|⟩ : ℂ)‖ = ‖(⟨x, y⟩ : ℂ)‖ := by
      have h : ‖(⟨|x|, |y|⟩ : ℂ)‖ ^ 2 = ‖(⟨x, y⟩ : ℂ)‖ ^ 2 := by rw [sq_norm_mk_f, sq_norm_mk_f, sq_abs, sq_abs]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg k0, h]
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    change |e| + |f| = _
    rw [abs_of_nonneg e0, abs_of_nonneg f0]

/-! ## The root -/

/-- **The principal root** `polar(sqrt(hypot), atan2 / 2)`. L1: `14.7 u`, and `11.4 u` for `Re c ≥ 0`. The modulus of
`c` between `2^-900` and `2^900`: for a subnormal modulus the bound of L1 is false. -/
theorem csqrt (c : ℂ) (lo : (2 : ℝ) ^ (-900 : ℤ) ≤ ‖c‖) {m t C S re im : ℝ}
    (hm : Near 5 3 m ‖c‖) (tf : IsFloat64Unbounded t) (ht : Near 5 3 t c.arg)
    (hC : Near 5 3 C (Real.cos (M.rn (t / 2)))) (hS : Near 5 3 S (Real.sin (M.rn (t / 2))))
    (hre : re = M.rn (M.rn (Real.sqrt m) * C)) (him : im = M.rn (M.rn (Real.sqrt m) * S)) :
    ‖(⟨re, im⟩ : ℂ) - c ^ ((1 : ℂ) / 2)‖ ≤ 147 / 10 * u * ‖c ^ ((1 : ℂ) / 2)‖ + 2 * etaMin ∧
    (0 ≤ c.re → ‖(⟨re, im⟩ : ℂ) - c ^ ((1 : ℂ) / 2)‖ ≤ 114 / 10 * u * ‖c ^ ((1 : ℂ) / 2)‖ + 2 * etaMin) := by
  have u0 := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have e0 := etaMin_nonneg
  have np : 0 < ‖c‖ := lt_of_lt_of_le (zpow_pos (by norm_num) _) lo
  have c0 : c ≠ 0 := norm_pos_iff.1 np
  set σ := Real.sqrt ‖c‖ with hσ
  have σ2 : σ ^ 2 = ‖c‖ := Real.sq_sqrt np.le
  have σ0 : 0 < σ := Real.sqrt_pos.2 np
  set ψ := c.arg / 2 with hψ
  -- the exact root
  have root : c ^ ((1 : ℂ) / 2) = ⟨σ * Real.cos ψ, σ * Real.sin ψ⟩ := by
    have e : Complex.log c * (1 / 2) = (Real.log ‖c‖ / 2 : ℝ) + (ψ : ℂ) * Complex.I := by
      rw [Complex.log, hψ]; push_cast; ring
    rw [Complex.cpow_def_of_ne_zero c0, e, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_half, Real.exp_log np,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← hσ]
    apply Complex.ext
    · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have nroot : ‖c ^ ((1 : ℂ) / 2)‖ = σ := by
    have h : ‖c ^ ((1 : ℂ) / 2)‖ ^ 2 = σ ^ 2 := by
      rw [root, sq_norm_mk_f, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    exact (pow_left_inj₀ (norm_nonneg _) σ0.le two_ne_zero).1 h
  -- small numbers
  have eta_u : etaMin ≤ u * u * (2 : ℝ) ^ (-900 : ℤ) := by
    have e : u * u * (2 : ℝ) ^ (-900 : ℤ) = (2 : ℝ) ^ (-1006 : ℤ) := by
      rw [u_eq, ← zpow_add₀ two0_f, ← zpow_add₀ two0_f]; norm_num
    rw [e]; exact eta_le _ (by norm_num)
  have σlo : (2 : ℝ) ^ (-450 : ℤ) ≤ σ := by
    rw [hσ]
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) lo)
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  have eta_σ : 8 * etaMin ≤ u / 2000 * σ := by
    have h1 : 8 * etaMin ≤ u / 2000 * (2 : ℝ) ^ (-450 : ℤ) := by
      have a : etaMin ≤ u * u * (2 : ℝ) ^ (-450 : ℤ) :=
        eta_u.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
          (mul_nonneg u0 u0))
      have b : 8 * u ≤ 1 / 2000 := by linarith
      calc 8 * etaMin ≤ 8 * (u * u * (2 : ℝ) ^ (-450 : ℤ)) := mul_le_mul_of_nonneg_left a (by norm_num)
        _ = 8 * u * (u * (2 : ℝ) ^ (-450 : ℤ)) := by ring
        _ ≤ 1 / 2000 * (u * (2 : ℝ) ^ (-450 : ℤ)) :=
          mul_le_mul_of_nonneg_right b (mul_nonneg u0 (zpow_nonneg (by norm_num) _))
        _ = u / 2000 * (2 : ℝ) ^ (-450 : ℤ) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left σlo (by positivity))
  -- the modulus and its root
  have mm : |m - ‖c‖| ≤ 5001 / 1000 * u * ‖c‖ := by
    unfold Near at hm
    rw [abs_of_nonneg np.le] at hm
    have a : 3 * etaMin ≤ u / 1000 * ‖c‖ := by
      have h1 : 3 * etaMin ≤ u / 1000 * (2 : ℝ) ^ (-900 : ℤ) := by
        have b : 3 * u ≤ 1 / 1000 := by linarith
        calc 3 * etaMin ≤ 3 * (u * u * (2 : ℝ) ^ (-900 : ℤ)) := mul_le_mul_of_nonneg_left eta_u (by norm_num)
          _ = 3 * u * (u * (2 : ℝ) ^ (-900 : ℤ)) := by ring
          _ ≤ 1 / 1000 * (u * (2 : ℝ) ^ (-900 : ℤ)) :=
            mul_le_mul_of_nonneg_right b (mul_nonneg u0 (zpow_nonneg (by norm_num) _))
          _ = u / 1000 * (2 : ℝ) ^ (-900 : ℤ) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left lo (by positivity))
    linarith
  have mm' := abs_le.1 mm
  have m0 : 0 ≤ m := by
    have : 5001 / 1000 * u * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right (by linarith) np.le
    linarith [mm'.1]
  have sm_hi : Real.sqrt m ≤ σ * (1 + 2501 / 1000 * u) := by
    rw [Real.sqrt_le_left (mul_nonneg σ0.le (by linarith)), mul_pow, σ2]
    have h : 1 + 5001 / 1000 * u ≤ (1 + 2501 / 1000 * u) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h np.le
    linarith [mm'.2]
  have sm_lo : σ * (1 - 2501 / 1000 * u) ≤ Real.sqrt m := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, σ2]
    have h : (1 - 2501 / 1000 * u) ^ 2 ≤ 1 - 5001 / 1000 * u := by nlinarith
    have := mul_le_mul_of_nonneg_left h np.le
    linarith [mm'.1]
  set ρ := M.rn (Real.sqrt m) with hρ
  have smn : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt m := by
    refine le_trans ?_ sm_lo
    have h1 : (2 : ℝ) ^ (-451 : ℤ) ≤ σ * (1 - 2501 / 1000 * u) := by
      have e : (2 : ℝ) ^ (-451 : ℤ) = (2 : ℝ) ^ (-450 : ℤ) * (1 / 2) := by
        rw [show (-451 : ℤ) = -450 + -1 by norm_num, zpow_add₀ two0_f, zpow_neg_one, one_div]
      rw [e]
      exact mul_le_mul σlo (by linarith) (by norm_num) σ0.le
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1
  have ρerr := abs_le.1 (rn_rel_err_pos M smn)
  rw [← hρ] at ρerr
  have sm0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have usm := mul_le_mul_of_nonneg_left sm_hi u0
  have ρσ : |ρ - σ| ≤ 351 / 100 * u * σ := by
    rw [abs_le]
    have q : u * (σ * (1 + 2501 / 1000 * u)) + 2501 / 1000 * u * σ ≤ 351 / 100 * u * σ := by
      have h : u * (1 + 2501 / 1000 * u) + 2501 / 1000 * u ≤ 351 / 100 * u := by nlinarith
      have := mul_le_mul_of_nonneg_right h σ0.le
      linear_combination this
    constructor
    · linarith [ρerr.1]
    · linarith [ρerr.2]
  have ρ0 : 0 ≤ ρ := rn_nonneg M sm0
  have ρhi : ρ ≤ σ * (1 + 351 / 100 * u) := by
    linarith [(abs_le.1 ρσ).2]
  -- the angle
  set θ := M.rn (t / 2) with hθ
  have half : |θ - t / 2| ≤ (2 : ℝ) ^ (-950 : ℤ) := by
    by_cases ht0 : (2 : ℝ) ^ (-900 : ℤ) ≤ |t|
    · have f : IsFloat64Unbounded (t / 2) := by
        obtain ⟨k, e, hk, he, rfl⟩ := tf
        have e1 : -1073 ≤ e := by
          by_contra h
          have h1 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h2 : |(k : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := by
            have : |k| ≤ 2 ^ 53 := le_trans hk (by norm_num)
            calc |(k : ℝ)| = ((|k| : ℤ) : ℝ) := by push_cast; ring
              _ ≤ ((2 ^ 53 : ℤ) : ℝ) := by exact_mod_cast this
              _ = (2 : ℝ) ^ (53 : ℤ) := by norm_num
          rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)] at ht0
          have h3 := mul_le_mul h2 h1 (zpow_nonneg (by norm_num) _) (zpow_nonneg (by norm_num) _)
          rw [← zpow_add₀ two0_f] at h3
          have h4 : (2 : ℝ) ^ ((53 : ℤ) + -1074) < (2 : ℝ) ^ (-900 : ℤ) :=
            zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
          linarith
        have ee : (k : ℝ) * (2 : ℝ) ^ e / 2 = (k : ℝ) * (2 : ℝ) ^ (e - 1) := by
          rw [zpow_sub_one₀ two0_f]; ring
        rw [ee]
        exact isFloat64Unbounded_dyadic hk (by omega)
      rw [hθ, rn_of_unbounded M f, sub_self, abs_zero]
      exact zpow_nonneg (by norm_num) _
    · have h1 := abs_rn_sub_le M (t / 2)
      rw [← hθ, abs_div, abs_two] at h1
      have h2 : u * (|t| / 2) ≤ (2 : ℝ) ^ (-953 : ℤ) := by
        have a : |t| / 2 ≤ (2 : ℝ) ^ (-900 : ℤ) := (half_le_self (abs_nonneg t)).trans (not_le.1 ht0).le
        have := mul_le_mul_of_nonneg_left a u0
        refine this.trans (le_of_eq ?_)
        rw [u_eq, ← zpow_add₀ two0_f]; norm_num
      have h3 : etaMin / 2 ≤ (2 : ℝ) ^ (-953 : ℤ) :=
        (half_le_self e0).trans (eta_le (-953) (by norm_num))
      have h4 : (2 : ℝ) ^ (-953 : ℤ) + (2 : ℝ) ^ (-953 : ℤ) ≤ (2 : ℝ) ^ (-950 : ℤ) := by
        have e : (2 : ℝ) ^ (-950 : ℤ) = (2 : ℝ) ^ (-953 : ℤ) * 8 := by
          rw [show (-950 : ℤ) = -953 + 3 by norm_num, zpow_add₀ two0_f]; norm_num
        have := zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-953)
        linarith
      exact h1.trans ((add_le_add h2 h3).trans h4)
  have τ : (2 : ℝ) ^ (-950 : ℤ) ≤ u / 10000 := by
    have e : (2 : ℝ) ^ (-950 : ℤ) = u * (2 : ℝ) ^ (-897 : ℤ) := by rw [u_eq, ← zpow_add₀ two0_f]; norm_num
    have h : (2 : ℝ) ^ (-897 : ℤ) ≤ (2 : ℝ) ^ (-14 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h' : (2 : ℝ) ^ (-14 : ℤ) ≤ 1 / 10000 := by norm_num [zpow_neg]
    rw [e]
    have := mul_le_mul_of_nonneg_left (h.trans h') u0
    linarith
  have eta3 : 3 * etaMin ≤ u / 10000 := by
    have h1 : etaMin ≤ u * (2 : ℝ) ^ (-900 : ℤ) := eta_u.trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left u0 (by linarith)) (zpow_nonneg (by norm_num) _))
    have h2 : (2 : ℝ) ^ (-900 : ℤ) ≤ (2 : ℝ) ^ (-16 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ^ (-16 : ℤ) ≤ 1 / 30000 := by norm_num [zpow_neg]
    have k : etaMin ≤ u * (1 / 30000) := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) u0)
    linarith
  have Δ : |θ - ψ| ≤ 5 / 2 * u * |c.arg| + 3 * (u / 10000) := by
    unfold Near at ht
    have tri : |θ - ψ| ≤ |θ - t / 2| + |t / 2 - ψ| := abs_sub_le _ _ _
    have e : |t / 2 - ψ| = |t - c.arg| / 2 := by
      rw [hψ, show t / 2 - c.arg / 2 = (t - c.arg) / 2 by ring, abs_div, abs_two]
    linarith
  -- cosine and sine
  have part : ∀ v V w : ℝ, |v| ≤ 1 → Near 5 3 V v → w = M.rn (ρ * V) →
      |w - ρ * v| ≤ 601 / 100 * u * ρ * |v| + (4 * etaMin * ρ + etaMin / 2) := by
    intro v V w _ hV hw
    unfold Near at hV
    have h1 := abs_rn_sub_le M (ρ * V)
    rw [← hw, abs_mul, abs_of_nonneg ρ0] at h1
    have h2 : |ρ * V - ρ * v| ≤ ρ * (5 * u * |v| + 3 * etaMin) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg ρ0]
      exact mul_le_mul_of_nonneg_left hV ρ0
    have h3 : |V| ≤ |v| + (5 * u * |v| + 3 * etaMin) := by
      have := abs_add_le v (V - v)
      rw [add_sub_cancel] at this
      linarith
    have tri : |w - ρ * v| ≤ |w - ρ * V| + |ρ * V - ρ * v| := abs_sub_le _ _ _
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 ρ0) u0
    have q : u * (1 + 5 * u) * |v| + 5 * u * |v| ≤ 601 / 100 * u * |v| := by
      have : u * (1 + 5 * u) + 5 * u ≤ 601 / 100 * u := by nlinarith
      have := mul_le_mul_of_nonneg_right this (abs_nonneg v)
      linear_combination this
    have q' : (3 + 3 * u) * etaMin ≤ 4 * etaMin := mul_le_mul_of_nonneg_right (by linarith) e0
    have r1 := mul_le_mul_of_nonneg_left q ρ0
    have r2 := mul_le_mul_of_nonneg_left q' ρ0
    linear_combination tri + h1 + h2 + h4 + r1 + r2
  have p1 := part _ _ _ (Real.abs_cos_le_one θ) hC hre
  have p2 := part _ _ _ (Real.abs_sin_le_one θ) hS him
  have first : ‖(⟨re, im⟩ : ℂ) - ⟨ρ * Real.cos θ, ρ * Real.sin θ⟩‖
      ≤ 601 / 100 * u * ρ + (8 * etaMin * ρ + etaMin) := by
    have e1 : |ρ * Real.cos θ| = ρ * |Real.cos θ| := by rw [abs_mul, abs_of_nonneg ρ0]
    have e2 : |ρ * Real.sin θ| = ρ * |Real.sin θ| := by rw [abs_mul, abs_of_nonneg ρ0]
    have h := norm_parts (k := 601 / 100 * u) (e := 4 * etaMin * ρ + etaMin / 2) (f := 4 * etaMin * ρ + etaMin / 2)
      (a := re) (b := im) (x := ρ * Real.cos θ) (y := ρ * Real.sin θ) (mul_nonneg (by norm_num) u0)
      (by rw [e1]; refine p1.trans (le_of_eq ?_); ring) (by rw [e2]; refine p2.trans (le_of_eq ?_); ring)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) e0) ρ0) (by linarith))
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) e0) ρ0) (by linarith))
    have n : ‖(⟨ρ * Real.cos θ, ρ * Real.sin θ⟩ : ℂ)‖ = ρ := by
      have h : ‖(⟨ρ * Real.cos θ, ρ * Real.sin θ⟩ : ℂ)‖ ^ 2 = ρ ^ 2 := by
        rw [sq_norm_mk_f, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      exact (pow_left_inj₀ (norm_nonneg _) ρ0 two_ne_zero).1 h
    rw [n] at h
    refine h.trans (le_of_eq ?_)
    ring
  have second : ∀ D B : ℝ, |θ - ψ| ≤ D * u → 0 ≤ D → D ≤ 8 → 0 ≤ B →
      (351 / 100) ^ 2 + (1 + 351 / 100 * u) * D ^ 2 ≤ B ^ 2 →
      ‖(⟨ρ * Real.cos θ, ρ * Real.sin θ⟩ : ℂ) - ⟨σ * Real.cos ψ, σ * Real.sin ψ⟩‖ ≤ B * u * σ := by
    intro D B hD D0 _ B0 hB
    have d : (⟨ρ * Real.cos θ, ρ * Real.sin θ⟩ : ℂ) - ⟨σ * Real.cos ψ, σ * Real.sin ψ⟩
        = ⟨ρ * Real.cos θ - σ * Real.cos ψ, ρ * Real.sin θ - σ * Real.sin ψ⟩ := rfl
    rw [d]
    refine norm_mk_le_f (mul_nonneg (mul_nonneg B0 u0) σ0.le) ?_
    have e : (ρ * Real.cos θ - σ * Real.cos ψ) ^ 2 + (ρ * Real.sin θ - σ * Real.sin ψ) ^ 2
        = (ρ - σ) ^ 2 + 2 * ρ * σ * (1 - Real.cos (θ - ψ)) := by
      rw [Real.cos_sub]
      have a := Real.cos_sq_add_sin_sq θ
      have b := Real.cos_sq_add_sin_sq ψ
      linear_combination ρ ^ 2 * a + σ ^ 2 * b
    rw [e]
    have k1 : 2 * (1 - Real.cos (θ - ψ)) ≤ (D * u) ^ 2 := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := θ - ψ)
      have h2 : (θ - ψ) ^ 2 ≤ (D * u) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
      linarith
    have k2 : (ρ - σ) ^ 2 ≤ (351 / 100 * u * σ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ρσ 2
    have k3 : 2 * ρ * σ * (1 - Real.cos (θ - ψ)) ≤ (σ * (1 + 351 / 100 * u)) * σ * (D * u) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left k1 (mul_nonneg ρ0 σ0.le)
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ρhi σ0.le) (sq_nonneg (D * u))
      linear_combination h + h'
    have k4 := mul_le_mul_of_nonneg_right hB (mul_nonneg (mul_nonneg u0 u0) (mul_nonneg σ0.le σ0.le))
    linear_combination k2 + k3 + k4
  have total : ∀ D B T : ℝ, |θ - ψ| ≤ D * u → 0 ≤ D → D ≤ 8 → 0 ≤ B →
      (351 / 100) ^ 2 + (1 + 351 / 100 * u) * D ^ 2 ≤ B ^ 2 → 6012 / 1000 + B ≤ T →
      ‖(⟨re, im⟩ : ℂ) - c ^ ((1 : ℂ) / 2)‖ ≤ T * u * ‖c ^ ((1 : ℂ) / 2)‖ + 2 * etaMin := by
    intro D B T h1 h2 h3 h4 h5 h6
    rw [nroot, root]
    have s := second D B h1 h2 h3 h4 h5
    have tri := norm_sub_le_norm_sub_add_norm_sub (⟨re, im⟩ : ℂ) ⟨ρ * Real.cos θ, ρ * Real.sin θ⟩
      ⟨σ * Real.cos ψ, σ * Real.sin ψ⟩
    have a : 601 / 100 * u * ρ ≤ 6011 / 1000 * u * σ := by
      have h := mul_le_mul_of_nonneg_left ρhi (show (0 : ℝ) ≤ 601 / 100 * u by positivity)
      have q : 601 / 100 * u * (1 + 351 / 100 * u) ≤ 6011 / 1000 * u := by nlinarith
      have := mul_le_mul_of_nonneg_right q σ0.le
      linear_combination h + this
    have b : 8 * etaMin * ρ ≤ u / 1000 * σ := by
      have h : ρ ≤ 2 * σ := by
        have : 351 / 100 * u * σ ≤ 1 * σ := mul_le_mul_of_nonneg_right (by linarith) σ0.le
        linarith
      have h1' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 8 * etaMin by linarith)
      have h2' : 2 * σ * (8 * etaMin) ≤ u / 1000 * σ := by
        have q : 16 * etaMin ≤ u / 1000 := by linarith
        have := mul_le_mul_of_nonneg_right q σ0.le
        linear_combination this
      linear_combination h1' + h2'
    have c' := mul_le_mul_of_nonneg_right h6 (mul_nonneg u0 σ0.le)
    linear_combination tri + first + s + a + b + c' + e0
  have hπ : Real.pi ≤ 31416 / 10000 := Real.pi_lt_d4.le.trans (by norm_num)
  have argπ : |c.arg| ≤ 31416 / 10000 := (Complex.abs_arg_le_pi c).trans hπ
  refine ⟨?_, fun h => ?_⟩
  · refine total (7855 / 1000) (861 / 100) _ (Δ.trans ?_) (by norm_num) (by norm_num) (by norm_num) (by nlinarith)
      (by norm_num)
    have := mul_le_mul_of_nonneg_left argπ (show (0 : ℝ) ≤ 5 / 2 * u by positivity)
    linarith
  · have argh : |c.arg| ≤ 31416 / 20000 :=
      (Complex.abs_arg_le_pi_div_two_iff.2 h).trans (by linarith)
    refine total (3928 / 1000) (527 / 100) _ (Δ.trans ?_) (by norm_num) (by norm_num) (by norm_num) (by nlinarith)
      (by norm_num)
    have := mul_le_mul_of_nonneg_left argh (show (0 : ℝ) ≤ 5 / 2 * u by positivity)
    linarith

/-! ## Sine, cosine, exponential -/

/-- The rounded product of two library values. -/
private lemma prod_lib {F G F' G' : ℝ} (hF : Near 5 3 F' F) (hG : Near 5 3 G' G) :
    |M.rn (F' * G') - F * G| ≤ 111 / 10 * u * |F * G| + 5 * etaMin * (|F| + |G| + 1) := by
  unfold Near at hF hG
  have u0 := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have e0 := etaMin_nonneg
  have es : etaMin ≤ 1 / 1000 := by
    have h := eta_le (-20) (by norm_num)
    have h' : etaMin ≤ (2 : ℝ) ^ (-20 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact h'.trans (by norm_num [zpow_neg])
  have F0 := abs_nonneg F
  have G0 := abs_nonneg G
  have d : |F' * G' - F * G| ≤ |F| * (5 * u * |G| + 3 * etaMin) + (5 * u * |F| + 3 * etaMin) * |G|
      + (5 * u * |F| + 3 * etaMin) * (5 * u * |G| + 3 * etaMin) := by
    have e : F' * G' - F * G = F * (G' - G) + (F' - F) * G + (F' - F) * (G' - G) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hG F0
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hF G0
    · rw [abs_mul]; exact mul_le_mul hF hG (abs_nonneg _) (by positivity)
  have h1 := abs_rn_sub_le M (F' * G')
  have h2 : |F' * G'| ≤ |F * G| + |F' * G' - F * G| := by
    have := abs_add_le (F * G) (F' * G' - F * G)
    rwa [add_sub_cancel] at this
  have tri : |M.rn (F' * G') - F * G| ≤ |M.rn (F' * G') - F' * G'| + |F' * G' - F * G| := abs_sub_le _ _ _
  have h3 := mul_le_mul_of_nonneg_left h2 u0
  have main : |M.rn (F' * G') - F * G| ≤ (1 + u) * |F' * G' - F * G| + u * |F * G| + etaMin / 2 := by
    linear_combination tri + h1 + h3
  have h4 := mul_le_mul_of_nonneg_left d (show (0 : ℝ) ≤ 1 + u by linarith)
  have rel : (1 + u) * (10 * u + 25 * u ^ 2) + u ≤ 111 / 10 * u := by nlinarith
  have r := mul_le_mul_of_nonneg_right rel (mul_nonneg F0 G0)
  have c1 : (1 + u) * (3 + 15 * u) * etaMin ≤ 4 * etaMin := by
    refine mul_le_mul_of_nonneg_right ?_ e0
    nlinarith
  have c2 : (1 + u) * (9 * etaMin) * etaMin + etaMin / 2 ≤ etaMin := by
    have h : (1 + u) * (9 * etaMin) ≤ 1 / 2 := by
      have h1 : (1 + u) * (9 * etaMin) ≤ 2 * (9 * etaMin) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : etaMin ≤ 1 / 100 := by
        have h' : etaMin ≤ (2 : ℝ) ^ (-20 : ℤ) := by
          rw [etaMin_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        exact h'.trans (by norm_num [zpow_neg])
      linarith
    have := mul_le_mul_of_nonneg_right h e0
    linarith
  have s := mul_le_mul_of_nonneg_right c1 (add_nonneg F0 G0)
  rw [abs_mul F G] at main ⊢
  linear_combination main + h4 + r + s + c2 + mul_nonneg e0 F0 + mul_nonneg e0 G0 + 4 * e0

private lemma small_parts (x y : ℝ) : |Real.sin x| ≤ 1 ∧ |Real.cos x| ≤ 1 ∧ |Real.sinh y| ≤ Real.cosh y ∧
    |Real.cosh y| = Real.cosh y := by
  refine ⟨Real.abs_sin_le_one x, Real.abs_cos_le_one x, ?_, abs_of_pos (Real.cosh_pos y)⟩
  rw [Real.abs_sinh]
  have h := Real.sinh_lt_cosh |y|
  rw [Real.cosh_abs] at h
  exact h.le

/-- Two parts of this kind: the error of the pair. -/
private lemma pair_lib {a b F1 G1 F2 G2 E k : ℝ} (k0 : 0 ≤ k) (E0 : 0 ≤ E)
    (h1 : |a - F1 * G1| ≤ k * |F1 * G1| + E) (h2 : |b - F2 * G2| ≤ k * |F2 * G2| + E) :
    ‖(⟨a, b⟩ : ℂ) - ⟨F1 * G1, F2 * G2⟩‖ ≤ k * ‖(⟨F1 * G1, F2 * G2⟩ : ℂ)‖ + 2 * E :=
  (norm_parts k0 h1 h2 E0 E0).trans (le_of_eq (by ring))

/-- **Sine and cosine of `a + ib`**, `b` of any size. L1: `11 u` times the modulus of the value. -/
theorem csin_ccos (a b : ℝ) {H1 H2 S C re im re' im' : ℝ} (h1 : Near 5 3 H1 (Real.cosh b))
    (h2 : Near 5 3 H2 (Real.sinh b)) (hS : Near 5 3 S (Real.sin a)) (hC : Near 5 3 C (Real.cos a))
    (hre : re = M.rn (H1 * S)) (him : im = M.rn (H2 * C)) (hre' : re' = M.rn (H1 * C))
    (him' : im' = -M.rn (H2 * S)) :
    ‖(⟨re, im⟩ : ℂ) - Complex.sin ⟨a, b⟩‖ ≤
      111 / 10 * u * ‖Complex.sin ⟨a, b⟩‖ + 20 * etaMin * (Real.cosh b + 2) ∧
    ‖(⟨re', im'⟩ : ℂ) - Complex.cos ⟨a, b⟩‖ ≤
      111 / 10 * u * ‖Complex.cos ⟨a, b⟩‖ + 20 * etaMin * (Real.cosh b + 2) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  obtain ⟨s1, c1, sc, ca⟩ := small_parts a b
  have ch := Real.cosh_pos b
  have E : ∀ F G : ℝ, |F| ≤ Real.cosh b → |G| ≤ 1 →
      5 * etaMin * (|F| + |G| + 1) ≤ 5 * etaMin * (Real.cosh b + 2) := fun F G hF hG =>
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have E0 : 0 ≤ 5 * etaMin * (Real.cosh b + 2) := mul_nonneg (by positivity) (by linarith)
  have big : 2 * (5 * etaMin * (Real.cosh b + 2)) ≤ 20 * etaMin * (Real.cosh b + 2) := by
    have := mul_nonneg e0 (show 0 ≤ Real.cosh b + 2 by linarith)
    linarith
  have hb : ⟨a, b⟩ = (a : ℂ) + (b : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have es : Complex.sin ⟨a, b⟩ = ⟨Real.cosh b * Real.sin a, Real.sinh b * Real.cos a⟩ := by
    rw [hb, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
    apply Complex.ext <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh] <;>
      ring
  have ec : Complex.cos ⟨a, b⟩ = ⟨Real.cosh b * Real.cos a, -(Real.sinh b * Real.sin a)⟩ := by
    rw [hb, Complex.cos_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
    apply Complex.ext <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh] <;>
      ring
  have k0 : (0 : ℝ) ≤ 111 / 10 * u := by positivity
  have sca : |Real.sinh b| ≤ Real.cosh b := sc
  have cca : |Real.cosh b| ≤ Real.cosh b := ca.le
  constructor
  · rw [es]
    refine (pair_lib k0 E0 ?_ ?_).trans (add_le_add le_rfl big)
    · rw [hre]; exact (prod_lib M h1 hS).trans (add_le_add le_rfl (E _ _ cca s1))
    · rw [him]; exact (prod_lib M h2 hC).trans (add_le_add le_rfl (E _ _ sca c1))
  · rw [ec]
    have p1 : |re' - Real.cosh b * Real.cos a| ≤
        111 / 10 * u * |Real.cosh b * Real.cos a| + 5 * etaMin * (Real.cosh b + 2) := by
      rw [hre']; exact (prod_lib M h1 hC).trans (add_le_add le_rfl (E _ _ cca c1))
    have p2 : |im' - -(Real.sinh b * Real.sin a)| ≤
        111 / 10 * u * |-(Real.sinh b * Real.sin a)| + 5 * etaMin * (Real.cosh b + 2) := by
      rw [him', abs_neg, show -M.rn (H2 * S) - -(Real.sinh b * Real.sin a)
        = -(M.rn (H2 * S) - Real.sinh b * Real.sin a) by ring, abs_neg]
      exact (prod_lib M h2 hS).trans (add_le_add le_rfl (E _ _ sca s1))
    refine (norm_parts k0 p1 p2 E0 E0).trans ?_
    exact add_le_add le_rfl (by linarith)

/-- **A real argument** (`Im c = 0`): with `cosh(±0) = 1` and `sinh(±0) = 0` the parts are the library values of sine
and cosine themselves, and the imaginary part is 0. -/
theorem trig_real_arg {S C : ℝ} (Sf : IsFloat64Unbounded S) (Cf : IsFloat64Unbounded C) :
    M.rn (1 * S) = S ∧ M.rn (1 * C) = C ∧ M.rn (0 * C) = 0 ∧ M.rn (0 * S) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_mul, rn_of_unbounded M Sf]
  · rw [one_mul, rn_of_unbounded M Cf]
  · rw [zero_mul, rn_zero]
  · rw [zero_mul, rn_zero]

/-- `exp(iy)`: `exp(±0) = 1`, so the parts are the cosine and the sine. L1: `5.1 u`. -/
theorem cexp_imag (y : ℝ) {S C : ℝ} (hS : Near 5 3 S (Real.sin y)) (hC : Near 5 3 C (Real.cos y)) :
    ‖(⟨C, S⟩ : ℂ) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ 5 * u + 6 * etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have e : Complex.exp ((y : ℂ) * Complex.I) = ⟨Real.cos y, Real.sin y⟩ := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have n : ‖(⟨Real.cos y, Real.sin y⟩ : ℂ)‖ = 1 := by
    have h : ‖(⟨Real.cos y, Real.sin y⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by rw [sq_norm_mk_f, Real.cos_sq_add_sin_sq, one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h
  unfold Near at hS hC
  rw [e]
  refine (norm_parts (k := 5 * u) (e := 3 * etaMin) (f := 3 * etaMin) (by positivity) hC hS (by positivity)
    (by positivity)).trans (le_of_eq ?_)
  rw [n]; ring

/-- **`exp(x + iy)`**: L1 has `9 u`; the bound is `9 u + 23 u^2`. -/
theorem cexp (x y : ℝ) {E S C re im : ℝ} (hE : Near 3 2 E (Real.exp x)) (hS : Near 5 3 S (Real.sin y))
    (hC : Near 5 3 C (Real.cos y)) (hre : re = M.rn (E * C)) (him : im = M.rn (E * S)) :
    ‖(⟨re, im⟩ : ℂ) - Complex.exp ⟨x, y⟩‖ ≤
      901 / 100 * u * ‖Complex.exp ⟨x, y⟩‖ + 10 * etaMin * (Real.exp x + 2) := by
  have u0 := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have e0 := etaMin_nonneg
  have es : etaMin ≤ 1 / 100 := by
    have h' : etaMin ≤ (2 : ℝ) ^ (-20 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact h'.trans (by norm_num [zpow_neg])
  set F := Real.exp x with hF
  have F0 : 0 < F := Real.exp_pos x
  have part : ∀ G G' out : ℝ, |G| ≤ 1 → Near 5 3 G' G → out = M.rn (E * G') →
      |out - F * G| ≤ 901 / 100 * u * |F * G| + 5 * etaMin * (F + 2) := by
    intro G G' out G1 hG ho
    unfold Near at hG hE
    rw [abs_of_pos F0] at hE
    have G0 := abs_nonneg G
    have d : |E * G' - F * G| ≤ F * (5 * u * |G| + 3 * etaMin) + (3 * u * F + 2 * etaMin) * |G|
        + (3 * u * F + 2 * etaMin) * (5 * u * |G| + 3 * etaMin) := by
      have e : E * G' - F * G = F * (G' - G) + (E - F) * G + (E - F) * (G' - G) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_of_pos F0]; exact mul_le_mul_of_nonneg_left hG F0.le
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hE G0
      · rw [abs_mul]; exact mul_le_mul hE hG (abs_nonneg _) (by positivity)
    have h1 := abs_rn_sub_le M (E * G')
    rw [← ho] at h1
    have h2 : |E * G'| ≤ F * |G| + |E * G' - F * G| := by
      have := abs_add_le (F * G) (E * G' - F * G)
      rw [add_sub_cancel, abs_mul F G, abs_of_pos F0] at this
      exact this
    have tri : |out - F * G| ≤ |out - E * G'| + |E * G' - F * G| := abs_sub_le _ _ _
    have h3 := mul_le_mul_of_nonneg_left h2 u0
    have main : |out - F * G| ≤ (1 + u) * |E * G' - F * G| + u * (F * |G|) + etaMin / 2 := by
      linear_combination tri + h1 + h3
    have h4 := mul_le_mul_of_nonneg_left d (show (0 : ℝ) ≤ 1 + u by linarith)
    have rel : (1 + u) * (8 * u + 15 * u ^ 2) + u ≤ 901 / 100 * u := by nlinarith
    have r := mul_le_mul_of_nonneg_right rel (mul_nonneg F0.le G0)
    have c1 : (1 + u) * (3 + 9 * u) * etaMin ≤ 4 * etaMin := mul_le_mul_of_nonneg_right (by nlinarith) e0
    have c2 : (1 + u) * (2 + 10 * u) * etaMin ≤ 3 * etaMin := mul_le_mul_of_nonneg_right (by nlinarith) e0
    have c3 : (1 + u) * (6 * etaMin) * etaMin + etaMin / 2 ≤ etaMin := by
      have h : (1 + u) * (6 * etaMin) ≤ 1 / 2 := by
        have : (1 + u) * (6 * etaMin) ≤ 2 * (6 * etaMin) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      have := mul_le_mul_of_nonneg_right h e0
      linarith
    have s1 := mul_le_mul_of_nonneg_right c1 F0.le
    have s2 := mul_le_mul_of_nonneg_right c2 G0
    have s3 := mul_le_mul_of_nonneg_left G1 (show 0 ≤ 3 * etaMin by linarith)
    have e : |F * G| = F * |G| := by rw [abs_mul, abs_of_pos F0]
    rw [e]
    linear_combination main + h4 + r + s1 + s2 + s3 + c3 + mul_nonneg e0 F0.le + 6 * e0
  have hb : (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have ex : Complex.exp ⟨x, y⟩ = ⟨F * Real.cos y, F * Real.sin y⟩ := by
    rw [hb, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← hF]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [ex]
  refine (pair_lib (by positivity) (mul_nonneg (by positivity) (by linarith))
    (part _ _ _ (Real.abs_cos_le_one y) hC hre) (part _ _ _ (Real.abs_sin_le_one y) hS him)).trans
    (add_le_add le_rfl (le_of_eq (by ring)))

/-! ## `vector_norm` -/

/-- **`torch.linalg.vector_norm` of a row of real doubles**: the squares are added in any order, rounded alone or fused
with a sum, then the root is taken. L5: error at most `(n/2 + 4) u` of the length plus `2.3e-158`, for `n < 2e8`. -/
theorem vector_norm {n : ℕ} (hn : n < 2 * 10 ^ 8) (x : Fin n → ℝ) (t : Tree)
    (terms : t.terms.Perm (List.ofFn fun i => x i ^ 2)) (fin : (M.sqrt_rn (t.eval M)).IsFin) :
    |(M.sqrt_rn (t.eval M)).val - Real.sqrt (∑ i, x i ^ 2)| ≤
      (n / 2 + 4) * u * Real.sqrt (∑ i, x i ^ 2) + 23 / 10 ^ 159 := by
  have u0 := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have uv : u ≤ 1111 / 10 ^ 19 := by unfold u; norm_num
  have e0 := etaMin_nonneg
  obtain ⟨sfin, s0⟩ := sqrt_rn_isFin_args M fin
  obtain ⟨-, err, -, -⟩ := Tree.contract M t sfin
  set S := ∑ i, x i ^ 2 with hS
  set St := (t.eval M).val with hSt
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have sum : t.terms.sum = S := by rw [terms.sum_eq, List.sum_ofFn]
  have size : Tree.size t.terms = S := by
    unfold Tree.size
    rw [(terms.map _).sum_eq, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (sq_nonneg _)
  have cnt : Tree.count t.terms ≤ n := by
    unfold Tree.count
    refine (List.length_filter_le _ _).trans ?_
    rw [terms.length_eq, List.length_ofFn]
  have err' : |St - S| ≤ ((1 + u) ^ n - 1) * S + n * (etaMin / 2) * (1 + u) ^ n := by
    rw [sum, size] at err
    refine err.trans ?_
    unfold Tree.bound
    have p : (1 + u) ^ Tree.count t.terms ≤ (1 + u) ^ n := pow_le_pow_right₀ one_le_one_add_u cnt
    have c : (Tree.count t.terms : ℝ) ≤ n := by exact_mod_cast cnt
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) S0)
      (mul_le_mul (mul_le_mul_of_nonneg_right c (by linarith)) p (pow_nonneg (by linarith) _)
        (mul_nonneg n.cast_nonneg (by linarith)))
  have nr : (n : ℝ) ≤ 2 * 10 ^ 8 := by exact_mod_cast hn.le
  have nn : (0 : ℝ) ≤ n := n.cast_nonneg
  set e := (n : ℝ) * u with he
  have e_0 : 0 ≤ e := mul_nonneg nn u0
  have e_s : e ≤ 23 / 10 ^ 9 := by
    have := mul_le_mul nr uv u0 (by norm_num)
    linarith
  have pow : (1 + u) ^ n ≤ 1 + e + e ^ 2 / 2 + e ^ 3 := by
    have h1 : (1 + u) ^ n ≤ Real.exp e := by
      rw [he, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) n
    have h2 := Real.exp_bound (x := e) (by rw [abs_of_nonneg e_0]; linarith) (n := 3) (by norm_num)
    rw [abs_of_nonneg e_0] at h2
    have h3 := (abs_le.1 h2).2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h3
    norm_num at h3
    have := pow_nonneg e_0 3
    linarith
  set γ := (1 + u) ^ n - 1 with hγ
  have γ0 : 0 ≤ γ := by
    have := one_le_pow₀ (n := n) (one_le_one_add_u)
    linarith
  set g := e + e ^ 2 / 2 + e ^ 3 with hg
  have γg : γ ≤ g := by rw [hγ, hg]; linarith
  have e2 : e ^ 3 ≤ e ^ 2 / 1000 := by
    have := mul_le_mul_of_nonneg_left (show e ≤ 1 / 1000 by linarith) (sq_nonneg e)
    nlinarith
  have g1 : g ≤ 10001 / 10000 * e := by
    have : e ^ 2 ≤ e * (23 / 10 ^ 9) := by rw [sq]; exact mul_le_mul_of_nonneg_left e_s e_0
    rw [hg]; linarith
  have g0 : 0 ≤ g := γ0.trans γg
  have gs : g ≤ 1 / 10 ^ 6 := by linarith
  set c := g / 2 + g ^ 2 / 3 with hc
  have c0 : 0 ≤ c := by positivity
  have cb : c ≤ e / 2 + 6 / 10 * e ^ 2 := by
    have h : g ^ 2 ≤ (10001 / 10000 * e) ^ 2 := pow_le_pow_left₀ g0 g1 2
    have := sq_nonneg e
    have half : g / 2 = e / 2 + e ^ 2 / 4 + e ^ 3 / 2 := by rw [hg]; ring
    rw [hc]
    linarith
  set L := (n : ℝ) * (etaMin / 2) * (1 + u) ^ n with hL
  have p2 : (1 + u) ^ n ≤ 1 + 1 / 10 ^ 6 := by linarith
  have L0 : 0 ≤ L := mul_nonneg (mul_nonneg nn (by linarith)) (pow_nonneg (by linarith) _)
  have Lsmall : L ≤ (223 / 10 ^ 160) ^ 2 := by
    have h1 : L ≤ (2 * 10 ^ 8) * (etaMin / 2) * (1 + 1 / 10 ^ 6) :=
      mul_le_mul (mul_le_mul_of_nonneg_right nr (by linarith)) p2 (pow_nonneg (by linarith) _)
        (mul_nonneg (by norm_num) (by linarith))
    refine h1.trans ?_
    rw [etaMin_eq, show (-1074 : ℤ) = -179 * 6 by norm_num, zpow_mul]
    norm_num [zpow_neg]
  have sL : Real.sqrt L ≤ 223 / 10 ^ 160 := by
    rw [Real.sqrt_le_left (by positivity)]; exact Lsmall
  have sL0 := Real.sqrt_nonneg L
  set a := Real.sqrt S with ha
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have a2 : a ^ 2 = S := Real.sq_sqrt S0
  have errg : |St - S| ≤ γ * S + L := err'
  have er := abs_le.1 errg
  have up : Real.sqrt St ≤ a * (1 + c) + Real.sqrt L := by
    rw [Real.sqrt_le_left (add_nonneg (mul_nonneg a0 (by linarith)) sL0)]
    have h1 : γ ≤ 2 * c := by
      have := sq_nonneg g
      rw [hc]; linarith
    have h2 : S * (1 + γ) ≤ (a * (1 + c)) ^ 2 := by
      rw [mul_pow, a2]
      refine mul_le_mul_of_nonneg_left ?_ S0
      nlinarith [sq_nonneg c]
    have h3 : (a * (1 + c)) ^ 2 + L ≤ (a * (1 + c) + Real.sqrt L) ^ 2 := by
      rw [add_sq, Real.sq_sqrt L0]
      have := mul_nonneg (mul_nonneg a0 (show 0 ≤ 1 + c by linarith)) sL0
      linarith
    linarith [er.2]
  have low : a * (1 - c) - Real.sqrt L ≤ Real.sqrt St := by
    have c1 : c ≤ 1 := by
      have : g ^ 2 ≤ 1 := pow_le_one₀ g0 (by linarith)
      rw [hc]; linarith
    have h1 : (a * (1 - c)) ^ 2 ≤ S * (1 - γ) := by
      rw [mul_pow, a2]
      refine mul_le_mul_of_nonneg_left ?_ S0
      have hc2 : c ^ 2 ≤ 2 / 3 * g ^ 2 := by
        have h : c ≤ 6 / 10 * g := by
          have : g ^ 2 ≤ g * (1 / 10 ^ 6) := by rw [sq]; exact mul_le_mul_of_nonneg_left gs g0
          rw [hc]; linarith
        have h' := pow_le_pow_left₀ c0 h 2
        have := sq_nonneg g
        linarith [sq_nonneg g]
      have sq1 : (1 - c) ^ 2 = 1 - 2 * c + c ^ 2 := by ring
      have two_c : 2 * c = g + 2 / 3 * g ^ 2 := by rw [hc]; ring
      linarith
    have h2 : a * (1 - c) ≤ Real.sqrt St + Real.sqrt L := by
      have h3 : (a * (1 - c)) ^ 2 ≤ (Real.sqrt St + Real.sqrt L) ^ 2 := by
        rw [add_sq, Real.sq_sqrt s0, Real.sq_sqrt L0]
        have := mul_nonneg (Real.sqrt_nonneg St) sL0
        linarith [er.1]
      exact (pow_le_pow_iff_left₀ (mul_nonneg a0 (by linarith)) (add_nonneg (Real.sqrt_nonneg _) sL0)
        two_ne_zero).1 h3
    linarith
  have mid : |Real.sqrt St - a| ≤ c * a + Real.sqrt L := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [sqrt_rn_val M fin, ← hSt]
  have h1 := abs_rn_sub_le M (Real.sqrt St)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h1
  have h2 : Real.sqrt St ≤ a + (c * a + Real.sqrt L) := by linarith [(abs_le.1 mid).2]
  have tri : |M.rn (Real.sqrt St) - a| ≤ |M.rn (Real.sqrt St) - Real.sqrt St| + |Real.sqrt St - a| := abs_sub_le _ _ _
  have h3 := mul_le_mul_of_nonneg_left h2 u0
  have total : |M.rn (Real.sqrt St) - a| ≤ (c + u * (1 + c)) * a + (1 + u) * Real.sqrt L + etaMin / 2 := by
    linear_combination tri + h1 + h3 + mid
  have rel : c + u * (1 + c) ≤ (n / 2 + 4) * u := by
    have e2' : e ^ 2 ≤ 45 / 10 * u := by
      have h1 : e ^ 2 ≤ (2 * 10 ^ 8 * u) ^ 2 :=
        pow_le_pow_left₀ e_0 (mul_le_mul_of_nonneg_right nr u0) 2
      have h2 : (2 * 10 ^ 8 * u) * (2 * 10 ^ 8 * u) ≤ 45 / 10 * u := by
        have h3 : 4 * 10 ^ 16 * u ≤ 45 / 10 := by linarith
        have := mul_le_mul_of_nonneg_right h3 u0
        linear_combination this
      rw [sq] at h1
      linear_combination h1 + h2
    have uc : u * c ≤ u / 10 := by
      have : c ≤ 1 / 10 := by linarith
      have := mul_le_mul_of_nonneg_left this u0
      linarith
    have e3 : (n / 2 + 4) * u = e / 2 + 4 * u := by rw [he]; ring
    rw [e3]; linarith
  have abs_part : (1 + u) * Real.sqrt L + etaMin / 2 ≤ 23 / 10 ^ 159 := by
    have h1' := mul_le_mul (show 1 + u ≤ 1001 / 1000 by linarith) sL sL0 (by norm_num)
    have h2' : etaMin ≤ 1 / 10 ^ 200 := by
      rw [etaMin_eq, show (-1074 : ℤ) = -179 * 6 by norm_num, zpow_mul]
      norm_num [zpow_neg]
    have h3' : (1001 : ℝ) / 1000 * (223 / 10 ^ 160) + 1 / 10 ^ 200 ≤ 23 / 10 ^ 159 := by norm_num
    linarith
  have h4 := mul_le_mul_of_nonneg_right rel a0
  linarith

end Hand

#print axioms Hand.cmul
#print axioms Hand.cdiv
#print axioms Hand.recip
#print axioms Hand.recip_real
#print axioms Hand.num_over
#print axioms Hand.real_quot
#print axioms Hand.cexp_imag
#print axioms Hand.csqrt
#print axioms Hand.csin_ccos
#print axioms Hand.cexp
#print axioms Hand.vector_norm

end

/-! ### Part: ThreeProducts -/

section

/-!
# Complex products with three or four real products: the bounds (C1), (C2), (C3)

`Assumptions.md`, section 5, below the table, has these bounds by hand (checked with a script). One entry
`Σ a_j b_j` of a product of complex matrices, `a = x + iy`, `b = c + id`. Each real product is `S T` with `S` one of
`x, y, x + y, x - y` and `T` one of `c, d, c + d, c - d`; each part of the result uses each product with `+`, `-` or not
at all. Here: every part is **any formula** (`Hand.Tree`) in these products, in any order, fused or not.

* `good_three`: every choice of three products that gives both parts has the sizes that the bounds need (all ways are
  checked by the kernel, not by a script);
* `good_four`: the usual way with four products;
* `c1`, `c2`, `c3`: the three bounds, for any order (`m = 3n+2`, `2n'+1`, and `n`, `2n`). The smaller `m` for three
  whole matrix products (`n+4`, `n'+2`) is not here.

`c2` serves `bounds/second_model_suprema`, `defect/projected` and `bounds/bernstein`. Only for `n ≤ 2^50` terms. It is
not the statement `holds.enclosures.RealComplexEntry` (`holds/EnclosuresCellRun.lean`): that one asks `CheckedC` of
`Common/CheckedProduct.lean`, which follows from four real products (`CheckedC.of_matmul`).
-/

open NSOrbit NSOrbit.KitFloat

namespace Hand

/-! ## The ways -/

/-- The coefficient of the first (`i = 0`) or second part of a factor in the combination number `s`. -/
def cS (s i : ℕ) : ℤ := if i = 0 then (if s = 1 then 0 else 1) else (if s = 0 then 0 else if s = 3 then -1 else 1)

private def ent (P i j : ℕ) : ℤ := cS (P / 4) i * cS (P % 4) j

private def isMat (P1 P2 P3 : ℕ) (g : ℤ × ℤ × ℤ) (t00 t01 t10 t11 : ℤ) : Bool :=
  (g.1 * ent P1 0 0 + g.2.1 * ent P2 0 0 + g.2.2 * ent P3 0 0 == t00) &&
  (g.1 * ent P1 0 1 + g.2.1 * ent P2 0 1 + g.2.2 * ent P3 0 1 == t01) &&
  (g.1 * ent P1 1 0 + g.2.1 * ent P2 1 0 + g.2.2 * ent P3 1 0 == t10) &&
  (g.1 * ent P1 1 1 + g.2.1 * ent P2 1 1 + g.2.2 * ent P3 1 1 == t11)

private def nent (P1 P2 P3 : ℕ) (g : ℤ × ℤ × ℤ) (i j : ℕ) : ℕ :=
  g.1.natAbs * (ent P1 i j).natAbs + g.2.1.natAbs * (ent P2 i j).natAbs + g.2.2.natAbs * (ent P3 i j).natAbs

private def key (P1 P2 P3 : ℕ) (g : ℤ × ℤ × ℤ) : ℕ :=
  nent P1 P2 P3 g 0 0 + 4 * nent P1 P2 P3 g 0 1 + 16 * nent P1 P2 P3 g 1 0 + 64 * nent P1 P2 P3 g 1 1

private def cnt (q : ℕ → Bool) (P1 P2 P3 : ℕ) (g : ℤ × ℤ × ℤ) : ℕ :=
  (if g.1 ≠ 0 ∧ q P1 = true then 1 else 0) + (if g.2.1 ≠ 0 ∧ q P2 = true then 1 else 0)
    + (if g.2.2 ≠ 0 ∧ q P3 = true then 1 else 0)

/-- `S` is not the second part alone. -/
private def q1 (P : ℕ) : Bool := P / 4 != 1
/-- Neither `S` nor `T` is the second part alone. -/
private def q2 (P : ℕ) : Bool := (P / 4 != 1) && (P % 4 != 1)

private def signs : List (ℤ × ℤ × ℤ) :=
  [-1, 0, 1].flatMap fun a => [-1, 0, 1].flatMap fun b => [-1, 0, 1].map fun c => (a, b, c)

/-- The pairs of size matrices `(N_re, N_im)`, coded. -/
private def allowed : List ℕ :=
  [(1 + 64) * 256 + (2 + 4 + 16 + 128), (1 + 32 + 64) * 256 + (4 + 16 + 128), (1 + 32 + 64) * 256 + (2 + 4 + 16),
   (1 + 8 + 64) * 256 + (4 + 16 + 128), (1 + 8 + 64) * 256 + (2 + 4 + 16), (1 + 8 + 32 + 64) * 256 + (4 + 16)]

private def check1 (P1 : ℕ) : Bool :=
  (List.range 16).all fun P2 => (List.range 16).all fun P3 => signs.all fun g =>
    if isMat P1 P2 P3 g 1 0 0 (-1) then
      signs.all fun h =>
        if isMat P1 P2 P3 h 0 1 1 0 then
          allowed.contains (key P1 P2 P3 g * 256 + key P1 P2 P3 h) &&
          decide (cnt q1 P1 P2 P3 g ≤ 2) && decide (cnt q1 P1 P2 P3 h ≤ 2) &&
          decide (cnt q2 P1 P2 P3 g ≤ 1) && decide (cnt q2 P1 P2 P3 h ≤ 2)
        else true
    else true

private theorem check_all (P1 : ℕ) (h : P1 < 16) : check1 P1 = true := by
  interval_cases P1 <;> decide +kernel

private lemma mem_signs {a b c : ℤ} (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hc : c = -1 ∨ c = 0 ∨ c = 1) : (a, b, c) ∈ signs := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> decide

/-! ## What the bounds need of a way -/

/-- The combination number `i` of the two parts of a factor, exactly. -/
def lin (x y : ℝ) (i : Fin 4) : ℝ := ![x, y, x + y, x - y] i

/-- Its size. -/
def labs (x y : ℝ) (i : Fin 4) : ℝ := ![x, y, x + y, x + y] i

/-- The products that a part uses. -/
def used {r : ℕ} (σ : Fin r → ℤ) : Finset (Fin r) := Finset.univ.filter fun k => σ k ≠ 0

/-- The sum of the sizes of the products of one part, for one term, with the sizes `α, β, γ, δ` of `x, y, c, d`. -/
def reach {r : ℕ} (p : Fin r → Fin 4 × Fin 4) (σ : Fin r → ℤ) (α β γ δ : ℝ) : ℝ :=
  ∑ k ∈ used σ, labs α β (p k).1 * labs γ δ (p k).2

structure Good {r : ℕ} (p : Fin r → Fin 4 × Fin 4) (σ τ : Fin r → ℤ) : Prop where
  sign_re : ∀ k, σ k = -1 ∨ σ k = 0 ∨ σ k = 1
  sign_im : ∀ k, τ k = -1 ∨ τ k = 0 ∨ τ k = 1
  re_id : ∀ x y c d : ℝ, ∑ k ∈ used σ, (σ k : ℝ) * (lin x y (p k).1 * lin c d (p k).2) = x * c - y * d
  im_id : ∀ x y c d : ℝ, ∑ k ∈ used τ, (τ k : ℝ) * (lin x y (p k).1 * lin c d (p k).2) = x * d + y * c
  pair : ∀ α β γ δ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → 0 ≤ δ →
    reach p σ α β γ δ ^ 2 + reach p τ α β γ δ ^ 2 ≤ 10 * (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2)
  one_re : ∀ α β γ δ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → 0 ≤ δ →
    reach p σ α β γ δ ^ 2 ≤ 9 * (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2)
  one_im : ∀ α β γ δ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → 0 ≤ δ →
    reach p τ α β γ δ ^ 2 ≤ 9 * (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2)
  real_pair : ∀ α γ δ : ℝ, 0 ≤ α → 0 ≤ γ → 0 ≤ δ →
    reach p σ α 0 γ δ ^ 2 + reach p τ α 0 γ δ ^ 2 ≤ 9 * α ^ 2 * (γ ^ 2 + δ ^ 2)
  len_re : (used σ).card ≤ 3
  len_im : (used τ).card ≤ 3
  real_re : ((used σ).filter fun k => (p k).1 ≠ 1).card ≤ 2
  real_im : ((used τ).filter fun k => (p k).1 ≠ 1).card ≤ 2
  both_re : ((used σ).filter fun k => (p k).1 ≠ 1 ∧ (p k).2 ≠ 1).card ≤ 1
  both_im : ((used τ).filter fun k => (p k).1 ≠ 1 ∧ (p k).2 ≠ 1).card ≤ 2

/-! ## The inequalities for the size matrices -/

private lemma cs2 {α β f g : ℝ} : (α * f + β * g) ^ 2 ≤ (α ^ 2 + β ^ 2) * (f ^ 2 + g ^ 2) := by
  nlinarith [sq_nonneg (α * g - β * f)]

private lemma frob {α β γ δ f1 g1 f2 g2 : ℝ}
    (h : f1 ^ 2 + g1 ^ 2 + f2 ^ 2 + g2 ^ 2 ≤ 10 * (γ ^ 2 + δ ^ 2)) :
    (α * f1 + β * g1) ^ 2 + (α * f2 + β * g2) ^ 2 ≤ 10 * (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2) := by
  have a := cs2 (α := α) (β := β) (f := f1) (g := g1)
  have b := cs2 (α := α) (β := β) (f := f2) (g := g2)
  have c := mul_le_mul_of_nonneg_left h (show 0 ≤ α ^ 2 + β ^ 2 by positivity)
  nlinarith

/-- A symmetric matrix `[[p, q], [q, p]]` with `p, q ≥ 0` has norm `p + q`. -/
private lemma sym {a b p q K : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (h : (p + q) ^ 2 ≤ K) :
    (p * a + q * b) ^ 2 + (q * a + p * b) ^ 2 ≤ K * (a ^ 2 + b ^ 2) := by
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ a ^ 2 + b ^ 2 by positivity)
  have h2 := mul_nonneg (mul_nonneg p0 q0) (sq_nonneg (a - b))
  nlinarith

private def N (n00 n01 n10 n11 : ℕ) (α β γ δ : ℝ) : ℝ := α * (n00 * γ + n01 * δ) + β * (n10 * γ + n11 * δ)

private lemma part9 {α β γ δ f g : ℝ} (h : f ^ 2 + g ^ 2 ≤ 9 * (γ ^ 2 + δ ^ 2)) :
    (α * f + β * g) ^ 2 ≤ 9 * (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2) := by
  have a := cs2 (α := α) (β := β) (f := f) (g := g)
  have c := mul_le_mul_of_nonneg_left h (show 0 ≤ α ^ 2 + β ^ 2 by positivity)
  nlinarith

/-- What the six pairs, and the pair of four products, satisfy. -/
private def Sizes (R I : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ α β γ δ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → 0 ≤ δ →
    R α β γ δ ^ 2 + I α β γ δ ^ 2 ≤ 10 * (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2)) ∧
  (∀ α β γ δ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → 0 ≤ δ → R α β γ δ ^ 2 ≤ 9 * (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2)) ∧
  (∀ α β γ δ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → 0 ≤ δ → I α β γ δ ^ 2 ≤ 9 * (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2)) ∧
  (∀ α γ δ : ℝ, 0 ≤ α → 0 ≤ γ → 0 ≤ δ → R α 0 γ δ ^ 2 + I α 0 γ δ ^ 2 ≤ 9 * α ^ 2 * (γ ^ 2 + δ ^ 2))

private lemma real9 {α γ δ f g : ℝ} (h : f ^ 2 + g ^ 2 ≤ 9 * (γ ^ 2 + δ ^ 2)) :
    (α * f) ^ 2 + (α * g) ^ 2 ≤ 9 * α ^ 2 * (γ ^ 2 + δ ^ 2) := by
  have := mul_le_mul_of_nonneg_left h (sq_nonneg α)
  nlinarith

private lemma sizes1 : Sizes (N 1 0 0 1) (N 2 1 1 2) := by
  refine ⟨fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_,
    fun α γ δ _ γ0 δ0 => ?_⟩ <;> simp only [N] <;> push_cast <;> simp only [one_mul, zero_mul, add_zero, zero_add]
  · exact frob (by nlinarith [sq_nonneg (γ - δ)])
  · exact part9 (by nlinarith [sq_nonneg (γ - δ)])
  · exact part9 (by nlinarith [sq_nonneg (γ - δ)])
  · exact real9 (by nlinarith [sq_nonneg (γ - δ), sq_nonneg (2 * γ - δ), mul_nonneg γ0 δ0])

private lemma sizes2 : Sizes (N 1 0 2 1) (N 0 1 1 2) := by
  refine ⟨fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_,
    fun α γ δ _ γ0 δ0 => ?_⟩ <;> simp only [N] <;> push_cast <;> simp only [one_mul, zero_mul, add_zero, zero_add]
  · exact frob (by nlinarith [sq_nonneg (γ - δ)])
  · exact part9 (by nlinarith [sq_nonneg (γ - δ), sq_nonneg (2 * γ - δ)])
  · exact part9 (by nlinarith [sq_nonneg (γ - δ), sq_nonneg (γ - 2 * δ)])
  · exact real9 (by nlinarith [sq_nonneg (γ - δ), mul_nonneg γ0 δ0])

private lemma sizes3 : Sizes (N 1 0 2 1) (N 2 1 1 0) := by
  refine ⟨fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_,
    fun α γ δ _ γ0 δ0 => ?_⟩ <;> simp only [N] <;> push_cast <;> simp only [one_mul, zero_mul, add_zero, zero_add]
  · have h := sym (a := α) (b := β) (p := γ) (q := 2 * γ + δ) (K := 10 * (γ ^ 2 + δ ^ 2)) γ0 (by positivity)
      (by nlinarith [sq_nonneg (γ - 3 * δ)])
    refine le_trans (le_of_eq (by ring)) (h.trans (le_of_eq (by ring)))
  · exact part9 (by nlinarith [sq_nonneg (γ - δ), sq_nonneg (2 * γ - δ)])
  · exact part9 (by nlinarith [sq_nonneg (γ - δ), sq_nonneg (2 * γ - δ)])
  · exact real9 (by nlinarith [sq_nonneg (γ - δ), sq_nonneg (2 * γ - δ), mul_nonneg γ0 δ0])

private lemma sizes4 : Sizes (N 1 2 0 1) (N 0 1 1 2) := by
  refine ⟨fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_,
    fun α γ δ _ γ0 δ0 => ?_⟩ <;> simp only [N] <;> push_cast <;> simp only [one_mul, zero_mul, add_zero, zero_add]
  · have h := sym (a := α) (b := β) (p := γ + 2 * δ) (q := δ) (K := 10 * (γ ^ 2 + δ ^ 2)) (by positivity) δ0
      (by nlinarith [sq_nonneg (3 * γ - δ)])
    refine le_trans (le_of_eq (by ring)) (h.trans (le_of_eq (by ring)))
  · exact part9 (by nlinarith [sq_nonneg (γ - δ), sq_nonneg (γ - 2 * δ)])
  · exact part9 (by nlinarith [sq_nonneg (γ - δ), sq_nonneg (γ - 2 * δ)])
  · exact real9 (by nlinarith [sq_nonneg (γ - δ), sq_nonneg (γ - 2 * δ), mul_nonneg γ0 δ0])

private lemma sizes5 : Sizes (N 1 2 0 1) (N 2 1 1 0) := by
  refine ⟨fun α β γ δ α0 β0 γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_,
    fun α γ δ _ γ0 δ0 => ?_⟩ <;> simp only [N] <;> push_cast <;> simp only [one_mul, zero_mul, add_zero, zero_add]
  · have h := sym (a := γ) (b := δ) (p := α) (q := 2 * α + β) (K := 10 * (α ^ 2 + β ^ 2)) α0 (by positivity)
      (by nlinarith [sq_nonneg (α - 3 * β)])
    refine le_trans (le_of_eq (by ring)) h
  · exact part9 (by nlinarith [sq_nonneg (γ - δ), sq_nonneg (γ - 2 * δ)])
  · exact part9 (by nlinarith [sq_nonneg (γ - δ), sq_nonneg (2 * γ - δ)])
  · exact real9 (by nlinarith [sq_nonneg (γ - δ), mul_nonneg γ0 δ0])

private lemma sizes6 : Sizes (N 1 2 2 1) (N 0 1 1 0) := by
  refine ⟨fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_,
    fun α γ δ _ γ0 δ0 => ?_⟩ <;> simp only [N] <;> push_cast <;> simp only [one_mul, zero_mul, add_zero, zero_add]
  · exact frob (by nlinarith [sq_nonneg (γ - δ)])
  · exact part9 (by nlinarith [sq_nonneg (γ - δ)])
  · exact part9 (by nlinarith [sq_nonneg (γ - δ)])
  · exact real9 (by nlinarith [sq_nonneg (γ - δ), sq_nonneg (γ - 2 * δ), mul_nonneg γ0 δ0])

private lemma sizes_four : Sizes (N 1 0 0 1) (N 0 1 1 0) := by
  refine ⟨fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_, fun α β γ δ _ _ γ0 δ0 => ?_,
    fun α γ δ _ γ0 δ0 => ?_⟩ <;> simp only [N] <;> push_cast <;> simp only [one_mul, zero_mul, add_zero, zero_add]
  · exact frob (by nlinarith [sq_nonneg (γ - δ)])
  · exact part9 (by nlinarith [sq_nonneg γ, sq_nonneg δ])
  · exact part9 (by nlinarith [sq_nonneg γ, sq_nonneg δ])
  · exact real9 (by nlinarith [sq_nonneg γ, sq_nonneg δ])

private lemma lin_one (s : Fin 4) : lin 1 0 s = (cS s.1 0 : ℝ) ∧ lin 0 1 s = (cS s.1 1 : ℝ) := by
  fin_cases s <;> constructor <;> simp [lin, cS]

private lemma labs_eq (x y : ℝ) (s : Fin 4) : labs x y s = ((cS s.1 0).natAbs : ℝ) * x + ((cS s.1 1).natAbs : ℝ) * y := by
  fin_cases s <;> simp [labs, cS]

private lemma sum_used {r : ℕ} (σ : Fin r → ℤ) (hσ : ∀ k, σ k = -1 ∨ σ k = 0 ∨ σ k = 1) (f : Fin r → ℝ) :
    ∑ k ∈ used σ, f k = ∑ k, ((σ k).natAbs : ℝ) * f k := by
  unfold used
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases hσ k with h | h | h <;> simp [h]

private lemma sum_used_signed {r : ℕ} (σ : Fin r → ℤ) (f : Fin r → ℝ) :
    ∑ k ∈ used σ, (σ k : ℝ) * f k = ∑ k, (σ k : ℝ) * f k := by
  unfold used
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rfl
  · rw [not_not.1 h]; simp

private lemma card_used_three (σ : Fin 3 → ℤ) (q : Fin 3 → Prop) [DecidablePred q] :
    ((used σ).filter q).card =
      (if σ 0 ≠ 0 ∧ q 0 then 1 else 0) + (if σ 1 ≠ 0 ∧ q 1 then 1 else 0) + (if σ 2 ≠ 0 ∧ q 2 then 1 else 0) := by
  unfold used
  rw [Finset.filter_filter, Finset.card_filter, Fin.sum_univ_three]

private def code (x : Fin 4 × Fin 4) : ℕ := 4 * x.1.1 + x.2.1

private lemma code_lt (x : Fin 4 × Fin 4) : code x < 16 := by
  unfold code; have := x.1.2; have := x.2.2; omega

private lemma code_div (x : Fin 4 × Fin 4) : code x / 4 = x.1.1 := by
  unfold code; have := x.2.2; omega

private lemma code_mod (x : Fin 4 × Fin 4) : code x % 4 = x.2.1 := by
  unfold code; have := x.2.2; omega

private lemma fin4_one (s : Fin 4) : s ≠ 1 ↔ s.1 ≠ 1 := by
  rw [Ne, Ne, Fin.ext_iff]; rfl

/-- **Every way with three products** that gives both parts has these sizes. -/
theorem good_three (p : Fin 3 → Fin 4 × Fin 4) (σ τ : Fin 3 → ℤ) (hσ : ∀ k, σ k = -1 ∨ σ k = 0 ∨ σ k = 1)
    (hτ : ∀ k, τ k = -1 ∨ τ k = 0 ∨ τ k = 1)
    (re_id : ∀ x y c d : ℝ, ∑ k, (σ k : ℝ) * (lin x y (p k).1 * lin c d (p k).2) = x * c - y * d)
    (im_id : ∀ x y c d : ℝ, ∑ k, (τ k : ℝ) * (lin x y (p k).1 * lin c d (p k).2) = x * d + y * c) :
    Good p σ τ := by
  set P1 := code (p 0) with h1
  set P2 := code (p 1) with h2
  set P3 := code (p 2) with h3
  have mat : ∀ (g : Fin 3 → ℤ) (t00 t01 t10 t11 : ℤ),
      (∀ x y c d : ℝ, ∑ k, (g k : ℝ) * (lin x y (p k).1 * lin c d (p k).2)
        = x * c * t00 + x * d * t01 + y * c * t10 + y * d * t11) →
      isMat P1 P2 P3 (g 0, g 1, g 2) t00 t01 t10 t11 = true := by
    intro g t00 t01 t10 t11 h
    have e : ∀ (k : Fin 3) (i j : ℕ), ent (code (p k)) i j = cS (p k).1.1 i * cS (p k).2.1 j := by
      intro k i j
      rw [ent, code_div, code_mod]
    have z : ∀ a b : ℤ, ((a : ℝ) = (b : ℝ)) → a = b := fun a b h => by exact_mod_cast h
    have k00 := h 1 0 1 0
    have k01 := h 1 0 0 1
    have k10 := h 0 1 1 0
    have k11 := h 0 1 0 1
    simp only [Fin.sum_univ_three, (lin_one _).1, (lin_one _).2] at k00 k01 k10 k11
    simp only [mul_one, mul_zero, add_zero, zero_add, one_mul, zero_mul] at k00 k01 k10 k11
    unfold isMat
    simp only [h1, h2, h3, e, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨z _ _ ?_, z _ _ ?_⟩, z _ _ ?_⟩, z _ _ ?_⟩ <;> push_cast <;> assumption
  have mre := mat σ 1 0 0 (-1) (fun x y c d => by rw [re_id]; push_cast; ring)
  have mim := mat τ 0 1 1 0 (fun x y c d => by rw [im_id]; push_cast; ring)
  have c := check_all P1 (code_lt _)
  unfold check1 at c
  rw [List.all_eq_true] at c
  have c := c P2 (List.mem_range.2 (code_lt _))
  rw [List.all_eq_true] at c
  have c := c P3 (List.mem_range.2 (code_lt _))
  rw [List.all_eq_true] at c
  have c := c _ (mem_signs (hσ 0) (hσ 1) (hσ 2))
  rw [if_pos mre, List.all_eq_true] at c
  have c := c _ (mem_signs (hτ 0) (hτ 1) (hτ 2))
  rw [if_pos mim] at c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨inlist, r1⟩, i1⟩, r2⟩, i2⟩ := c
  have inlist : key P1 P2 P3 (σ 0, σ 1, σ 2) * 256 + key P1 P2 P3 (τ 0, τ 1, τ 2) ∈ allowed := by
    simpa using inlist
  have reach_eq : ∀ (g : Fin 3 → ℤ), (∀ k, g k = -1 ∨ g k = 0 ∨ g k = 1) → ∀ α β γ δ : ℝ,
      reach p g α β γ δ = N (nent P1 P2 P3 (g 0, g 1, g 2) 0 0) (nent P1 P2 P3 (g 0, g 1, g 2) 0 1)
        (nent P1 P2 P3 (g 0, g 1, g 2) 1 0) (nent P1 P2 P3 (g 0, g 1, g 2) 1 1) α β γ δ := by
    intro g hg α β γ δ
    have e : ∀ (k : Fin 3) (i j : ℕ), (ent (code (p k)) i j).natAbs
        = (cS (p k).1.1 i).natAbs * (cS (p k).2.1 j).natAbs := by
      intro k i j
      rw [ent, code_div, code_mod, Int.natAbs_mul]
    unfold reach
    rw [sum_used g hg, Fin.sum_univ_three]
    simp only [labs_eq, N, nent, h1, h2, h3, e]
    push_cast
    ring
  have le3 : ∀ (g : Fin 3 → ℤ), (∀ k, g k = -1 ∨ g k = 0 ∨ g k = 1) → ∀ i j,
      nent P1 P2 P3 (g 0, g 1, g 2) i j ≤ 3 := by
    intro g hg i j
    have one : ∀ (a : ℤ) (x : Fin 4 × Fin 4), (a = -1 ∨ a = 0 ∨ a = 1) → a.natAbs * (ent (code x) i j).natAbs ≤ 1 := by
      intro a x ha
      have c1 : ∀ s i : ℕ, (cS s i).natAbs ≤ 1 := by
        intro s i; unfold cS; split_ifs <;> decide
      have h1 : a.natAbs ≤ 1 := by rcases ha with rfl | rfl | rfl <;> decide
      have h2 : (ent (code x) i j).natAbs ≤ 1 := by
        rw [ent, Int.natAbs_mul]; exact Nat.mul_le_mul (c1 _ _) (c1 _ _)
      exact Nat.mul_le_mul h1 h2
    unfold nent
    have a := one (g 0) (p 0) (hg 0)
    have b := one (g 1) (p 1) (hg 1)
    have c := one (g 2) (p 2) (hg 2)
    rw [h1, h2, h3]
    dsimp only
    omega
  have sizes : Sizes (reach p σ) (reach p τ) := by
    have fr : reach p σ = N (nent P1 P2 P3 (σ 0, σ 1, σ 2) 0 0) (nent P1 P2 P3 (σ 0, σ 1, σ 2) 0 1)
        (nent P1 P2 P3 (σ 0, σ 1, σ 2) 1 0) (nent P1 P2 P3 (σ 0, σ 1, σ 2) 1 1) := by
      funext α β γ δ; exact reach_eq σ hσ α β γ δ
    have fi : reach p τ = N (nent P1 P2 P3 (τ 0, τ 1, τ 2) 0 0) (nent P1 P2 P3 (τ 0, τ 1, τ 2) 0 1)
        (nent P1 P2 P3 (τ 0, τ 1, τ 2) 1 0) (nent P1 P2 P3 (τ 0, τ 1, τ 2) 1 1) := by
      funext α β γ δ; exact reach_eq τ hτ α β γ δ
    rw [fr, fi]
    have a00 := le3 σ hσ 0 0
    have a01 := le3 σ hσ 0 1
    have a10 := le3 σ hσ 1 0
    have a11 := le3 σ hσ 1 1
    have b00 := le3 τ hτ 0 0
    have b01 := le3 τ hτ 0 1
    have b10 := le3 τ hτ 1 0
    have b11 := le3 τ hτ 1 1
    unfold key at inlist
    simp only [allowed, List.mem_cons, List.not_mem_nil, or_false] at inlist
    generalize nent P1 P2 P3 (σ 0, σ 1, σ 2) 0 0 = x00 at *
    generalize nent P1 P2 P3 (σ 0, σ 1, σ 2) 0 1 = x01 at *
    generalize nent P1 P2 P3 (σ 0, σ 1, σ 2) 1 0 = x10 at *
    generalize nent P1 P2 P3 (σ 0, σ 1, σ 2) 1 1 = x11 at *
    generalize nent P1 P2 P3 (τ 0, τ 1, τ 2) 0 0 = y00 at *
    generalize nent P1 P2 P3 (τ 0, τ 1, τ 2) 0 1 = y01 at *
    generalize nent P1 P2 P3 (τ 0, τ 1, τ 2) 1 0 = y10 at *
    generalize nent P1 P2 P3 (τ 0, τ 1, τ 2) 1 1 = y11 at *
    rcases inlist with h | h | h | h | h | h
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : x00 = 1 ∧ x01 = 0 ∧ x10 = 0 ∧ x11 = 1 ∧
          y00 = 2 ∧ y01 = 1 ∧ y10 = 1 ∧ y11 = 2 := by omega
      exact sizes1
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : x00 = 1 ∧ x01 = 0 ∧ x10 = 2 ∧ x11 = 1 ∧
          y00 = 0 ∧ y01 = 1 ∧ y10 = 1 ∧ y11 = 2 := by omega
      exact sizes2
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : x00 = 1 ∧ x01 = 0 ∧ x10 = 2 ∧ x11 = 1 ∧
          y00 = 2 ∧ y01 = 1 ∧ y10 = 1 ∧ y11 = 0 := by omega
      exact sizes3
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : x00 = 1 ∧ x01 = 2 ∧ x10 = 0 ∧ x11 = 1 ∧
          y00 = 0 ∧ y01 = 1 ∧ y10 = 1 ∧ y11 = 2 := by omega
      exact sizes4
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : x00 = 1 ∧ x01 = 2 ∧ x10 = 0 ∧ x11 = 1 ∧
          y00 = 2 ∧ y01 = 1 ∧ y10 = 1 ∧ y11 = 0 := by omega
      exact sizes5
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : x00 = 1 ∧ x01 = 2 ∧ x10 = 2 ∧ x11 = 1 ∧
          y00 = 0 ∧ y01 = 1 ∧ y10 = 1 ∧ y11 = 0 := by omega
      exact sizes6
  have e1 : ∀ k : Fin 3, (q1 (code (p k)) = true) = ((p k).1 ≠ 1) := by
    intro k
    rw [q1, code_div, bne_iff_ne, fin4_one]
  have e2 : ∀ k : Fin 3, (q2 (code (p k)) = true) = ((p k).1 ≠ 1 ∧ (p k).2 ≠ 1) := by
    intro k
    rw [q2, code_div, code_mod, Bool.and_eq_true, bne_iff_ne, bne_iff_ne, fin4_one, fin4_one]
  unfold cnt at r1 i1 r2 i2
  simp only [h1, h2, h3, e1, e2] at r1 i1 r2 i2
  have three : ∀ g : Fin 3 → ℤ, (used g).card ≤ 3 := fun g => (Finset.card_le_univ _).trans (by simp)
  exact ⟨hσ, hτ, fun x y c d => by rw [sum_used_signed]; exact re_id x y c d,
    fun x y c d => by rw [sum_used_signed]; exact im_id x y c d,
    sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2, three σ, three τ,
    by rw [card_used_three]; exact r1, by rw [card_used_three]; exact i1,
    by rw [card_used_three]; exact r2, by rw [card_used_three]; exact i2⟩

/-- **The four products** `x c`, `y d`, `x d`, `y c`. -/
theorem good_four : Good ![(0, 0), (1, 1), (0, 1), (1, 0)] ![1, -1, 0, 0] ![0, 0, 1, 1] := by
  have ur : used ![(1 : ℤ), -1, 0, 0] = {0, 1} := by decide
  have ui : used ![(0 : ℤ), 0, 1, 1] = {2, 3} := by decide
  have rr : reach ![(0, 0), (1, 1), (0, 1), (1, 0)] ![1, -1, 0, 0] = N 1 0 0 1 := by
    funext α β γ δ
    unfold reach N
    rw [ur, Finset.sum_pair (by decide)]
    simp [labs]
  have ri : reach ![(0, 0), (1, 1), (0, 1), (1, 0)] ![0, 0, 1, 1] = N 0 1 1 0 := by
    funext α β γ δ
    unfold reach N
    rw [ui, Finset.sum_pair (by decide)]
    simp [labs]
  have s : Sizes (N 1 0 0 1) (N 0 1 1 0) := sizes_four
  rw [← rr, ← ri] at s
  refine ⟨by decide, by decide, fun x y c d => ?_, fun x y c d => ?_, s.1, s.2.1, s.2.2.1, s.2.2.2,
    by rw [ur]; decide, by rw [ui]; decide, by rw [ur]; decide, by rw [ui]; decide, by rw [ur]; decide,
    by rw [ui]; decide⟩
  · rw [ur, Finset.sum_pair (by decide)]
    simp [lin]
    ring
  · rw [ui, Finset.sum_pair (by decide)]
    simp [lin]

/-! ## The run -/

variable (M : ArithModel)

/-- The combination number `i` of the two parts of a factor, as held. -/
noncomputable def comb (a : Float64Val × Float64Val) (i : Fin 4) : Float64Val :=
  ![a.1, a.2, M.add_rn a.1 a.2, M.sub_rn a.1 a.2] i

variable {r n : ℕ}

/-- The factors of the products of one part. -/
noncomputable def facs (p : Fin r → Fin 4 × Fin 4) (σ : Fin r → ℤ) (A B : Fin n → Float64Val × Float64Val) :
    List (Float64Val × Float64Val) :=
  (List.finRange n).flatMap fun j => (used σ).toList.map fun k => (comb M (A j) (p k).1, comb M (B j) (p k).2)

/-- The exact signed products of one part, of the held factors. -/
noncomputable def vals (p : Fin r → Fin 4 × Fin 4) (σ : Fin r → ℤ) (A B : Fin n → Float64Val × Float64Val) : List ℝ :=
  (List.finRange n).flatMap fun j => (used σ).toList.map fun k =>
    (σ k : ℝ) * ((comb M (A j) (p k).1).val * (comb M (B j) (p k).2).val)

/-- `t` is a way to form this part: its products are those, each once, with their signs. -/
def Forms (p : Fin r → Fin 4 × Fin 4) (σ : Fin r → ℤ) (A B : Fin n → Float64Val × Float64Val) (t : Tree) : Prop :=
  t.factors.Perm (facs M p σ A B) ∧ t.terms.Perm (vals M p σ A B)

private lemma sum_flat (l : List (Fin n)) (f : Fin n → List ℝ) : (l.flatMap f).sum = (l.map fun j => (f j).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma size_flat (l : List (Fin n)) (f : Fin n → List ℝ) :
    Tree.size (l.flatMap f) = (l.map fun j => Tree.size (f j)).sum := by
  induction l with
  | nil => simp [Tree.size]
  | cons a l ih => simp [Tree.size_append, ih]

private lemma count_flat (l : List (Fin n)) (f : Fin n → List ℝ) :
    Tree.count (l.flatMap f) = (l.map fun j => Tree.count (f j)).sum := by
  induction l with
  | nil => simp [Tree.count_nil]
  | cons a l ih => simp [Tree.count_append, ih]

private lemma over_fin (f : Fin n → ℝ) : ((List.finRange n).map f).sum = ∑ j, f j := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

private lemma over_fin_nat (f : Fin n → ℕ) : ((List.finRange n).map f).sum = ∑ j, f j := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

private lemma count_used (s t : Finset (Fin r)) (f : Fin r → ℝ) (h : ∀ k ∈ s, f k ≠ 0 → k ∈ t) :
    Tree.count (s.toList.map f) ≤ t.card := by
  classical
  unfold Tree.count
  rw [List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup (s.nodup_toList.filter _)]
  refine Finset.card_le_card fun k hk => ?_
  rw [List.mem_toFinset, List.mem_filter] at hk
  exact h k (Finset.mem_toList.1 hk.1) (by simpa using hk.2)

/-- One part: all inputs are finite, and the error against the exact value, when each held combination is off by at
most `((1+u)^e - 1)` of the product. -/
private lemma part (p : Fin r → Fin 4 × Fin 4) (σ : Fin r → ℤ) (A B : Fin n → Float64Val × Float64Val) (t : Tree)
    (forms : Forms M p σ A B t) (fin : (t.eval M).IsFin)
    (sign : ∀ k, σ k = -1 ∨ σ k = 0 ∨ σ k = 1) (exact R : Fin n → ℝ) (e k : ℕ)
    (ident : (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin) →
      ∀ j, ∑ i ∈ used σ, (σ i : ℝ) * (lin (A j).1.val (A j).2.val (p i).1 * lin (B j).1.val (B j).2.val (p i).2)
        = exact j)
    (inputs : (∀ x ∈ t.factors, x.1.IsFin ∧ x.2.IsFin) →
      ∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin)
    (near : (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin) →
      (∀ x ∈ t.factors, x.1.IsFin ∧ x.2.IsFin) → ∀ j, ∀ i ∈ used σ,
      |(comb M (A j) (p i).1).val * (comb M (B j) (p i).2).val
          - lin (A j).1.val (A j).2.val (p i).1 * lin (B j).1.val (B j).2.val (p i).2|
        ≤ ((1 + u) ^ e - 1) * |lin (A j).1.val (A j).2.val (p i).1 * lin (B j).1.val (B j).2.val (p i).2|)
    (size : (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin) → ∀ j,
      ∑ i ∈ used σ, |lin (A j).1.val (A j).2.val (p i).1 * lin (B j).1.val (B j).2.val (p i).2| ≤ R j)
    (count : (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin) →
      Tree.count (vals M p σ A B) ≤ k) :
    (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin) ∧
    |(t.eval M).val - ∑ j, exact j| ≤ ((1 + u) ^ (k + e) - 1) * (∑ j, R j) + k * (etaMin / 2) * (1 + u) ^ k := by
  obtain ⟨ffin, err, -, -⟩ := Tree.contract M t fin
  have fins := inputs ffin
  refine ⟨fins, ?_⟩
  set w : Fin n → Fin r → ℝ := fun j i =>
    lin (A j).1.val (A j).2.val (p i).1 * lin (B j).1.val (B j).2.val (p i).2 with hw
  set h : Fin n → Fin r → ℝ := fun j i => (comb M (A j) (p i).1).val * (comb M (B j) (p i).2).val with hh
  set γ := (1 + u) ^ e - 1 with hγ
  have γ0 : 0 ≤ γ := by
    have := one_le_pow₀ (n := e) one_le_one_add_u
    linarith
  have one : ∀ i, |(σ i : ℝ)| ≤ 1 := by
    intro i; rcases sign i with h | h | h <;> simp [h]
  have vs : t.terms.sum = ∑ j, ∑ i ∈ used σ, (σ i : ℝ) * h j i := by
    rw [forms.2.sum_eq, vals, sum_flat, over_fin]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_map_toList _ _
  have vz : Tree.size t.terms ≤ ∑ j, ∑ i ∈ used σ, (1 + γ) * |w j i| := by
    have e1 : Tree.size t.terms = ∑ j, ∑ i ∈ used σ, |(σ i : ℝ) * h j i| := by
      have p1 : Tree.size t.terms = Tree.size (vals M p σ A B) := by
        unfold Tree.size; exact (forms.2.map _).sum_eq
      rw [p1, vals, size_flat, over_fin]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold Tree.size
      rw [List.map_map]
      exact Finset.sum_map_toList _ _
    rw [e1]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i hi => ?_
    have a := near fins ffin j i hi
    have b : |h j i| ≤ |w j i| + |h j i - w j i| := by
      have := abs_add_le (w j i) (h j i - w j i); rwa [add_sub_cancel] at this
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (one i)).trans ?_
    linarith
  have diff : |t.terms.sum - ∑ j, exact j| ≤ ∑ j, ∑ i ∈ used σ, γ * |w j i| := by
    have e1 : ∑ j, exact j = ∑ j, ∑ i ∈ used σ, (σ i : ℝ) * w j i :=
      Finset.sum_congr rfl fun j _ => (ident fins j).symm
    rw [vs, e1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (one i)).trans (near fins ffin j i hi)
  set W := ∑ j, ∑ i ∈ used σ, |w j i| with hW
  have W0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have WR : W ≤ ∑ j, R j := Finset.sum_le_sum fun j _ => size fins j
  have m1 : ∀ c : ℝ, ∑ j, ∑ i ∈ used σ, c * |w j i| = c * W := by
    intro c
    rw [hW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [m1] at vz diff
  have cnt : Tree.count t.terms ≤ k := by
    have p1 : Tree.count t.terms = Tree.count (vals M p σ A B) := by
      unfold Tree.count; exact (forms.2.filter _).length_eq
    rw [p1]; exact count fins
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have q1 : (1 : ℝ) ≤ (1 + u) ^ k := one_le_pow₀ one_le_one_add_u
  have err' : |(t.eval M).val - t.terms.sum| ≤ ((1 + u) ^ k - 1) * ((1 + γ) * W) + k * (etaMin / 2) * (1 + u) ^ k := by
    refine err.trans ?_
    unfold Tree.bound
    have pc : (1 + u) ^ Tree.count t.terms ≤ (1 + u) ^ k := pow_le_pow_right₀ one_le_one_add_u cnt
    have cc : (Tree.count t.terms : ℝ) ≤ k := by exact_mod_cast cnt
    have q0 : (1 : ℝ) ≤ (1 + u) ^ Tree.count t.terms := one_le_pow₀ one_le_one_add_u
    exact add_le_add (mul_le_mul (by linarith) vz (Tree.size_nonneg _) (by linarith))
      (mul_le_mul (mul_le_mul_of_nonneg_right cc (by linarith)) pc (by linarith)
        (mul_nonneg k.cast_nonneg (by linarith)))
  have tri : |(t.eval M).val - ∑ j, exact j| ≤ |(t.eval M).val - t.terms.sum| + |t.terms.sum - ∑ j, exact j| :=
    abs_sub_le _ _ _
  have id : ((1 + u) ^ k - 1) * ((1 + γ) * W) + γ * W = ((1 + u) ^ (k + e) - 1) * W := by
    rw [hγ, pow_add]; ring
  have mono : ((1 + u) ^ (k + e) - 1) * W ≤ ((1 + u) ^ (k + e) - 1) * ∑ j, R j := by
    have := one_le_pow₀ (n := k + e) one_le_one_add_u
    exact mul_le_mul_of_nonneg_left WR (by linarith)
  linarith

private lemma comb_exact (a : Float64Val × Float64Val) (i : Fin 4) (f : (comb M a i).IsFin) :
    (i = 0 → a.1.IsFin) ∧ (i = 1 → a.2.IsFin) ∧ (i ≠ 0 → i ≠ 1 → a.1.IsFin ∧ a.2.IsFin) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h0 h1 => ?_⟩
  · subst h; exact f
  · subst h; exact f
  · fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact add_rn_isFin_args M f
    · exact sub_rn_isFin_args M f

private lemma comb_err (a : Float64Val × Float64Val) (i : Fin 4) (f : (comb M a i).IsFin) (f1 : a.1.IsFin)
    (f2 : a.2.IsFin) : |(comb M a i).val - lin a.1.val a.2.val i| ≤ u * |lin a.1.val a.2.val i| := by
  have u0 := u_nonneg
  have z : ∀ x : ℝ, |x - x| ≤ u * |x| := fun x => by
    rw [sub_self, abs_zero]; exact mul_nonneg u0 (abs_nonneg _)
  have x1 := isFloat64Unbounded_val f1
  have x2 := isFloat64Unbounded_val f2
  fin_cases i
  · exact z _
  · exact z _
  · change |(M.add_rn a.1 a.2).val - (a.1.val + a.2.val)| ≤ u * |a.1.val + a.2.val|
    rw [add_rn_val M f]; exact rn_add_err M x1 x2
  · change |(M.sub_rn a.1 a.2).val - (a.1.val - a.2.val)| ≤ u * |a.1.val - a.2.val|
    rw [sub_rn_val M f, sub_eq_add_neg]; exact rn_add_err M x1 (isFloat64Unbounded_neg x2)

private lemma abs_lin (x y : ℝ) (i : Fin 4) : |lin x y i| ≤ labs |x| |y| i := by
  fin_cases i
  · exact le_of_eq rfl
  · exact le_of_eq rfl
  · exact abs_add_le x y
  · exact abs_sub x y

private lemma labs_nonneg {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (i : Fin 4) : 0 ≤ labs x y i := by
  fin_cases i <;> simp [labs] <;> linarith

/-- The inputs are finite: each of the four numbers stands in a product of one of the parts. -/
private lemma inputs_fin {p : Fin r → Fin 4 × Fin 4} {σ τ : Fin r → ℤ} (g : Good p σ τ)
    (A B : Fin n → Float64Val × Float64Val) (t : Tree) (forms : Forms M p σ A B t)
    (ffin : ∀ x ∈ t.factors, x.1.IsFin ∧ x.2.IsFin) (j : Fin n) :
    (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin := by
  have leaf : ∀ k ∈ used σ, (comb M (A j) (p k).1).IsFin ∧ (comb M (B j) (p k).2).IsFin := by
    intro k hk
    refine ffin (comb M (A j) (p k).1, comb M (B j) (p k).2) (forms.1.mem_iff.2 ?_)
    unfold facs
    rw [List.mem_flatMap]
    exact ⟨j, List.mem_finRange j, List.mem_map.2 ⟨k, Finset.mem_toList.2 hk, rfl⟩⟩
  have find : ∀ x y c d : ℝ, x * c - y * d ≠ 0 →
      ∃ k ∈ used σ, lin x y (p k).1 ≠ 0 ∧ lin c d (p k).2 ≠ 0 := by
    intro x y c d h
    rw [← g.re_id x y c d] at h
    obtain ⟨k, hk, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨k, hk, left_ne_zero_of_mul (right_ne_zero_of_mul ne), right_ne_zero_of_mul (right_ne_zero_of_mul ne)⟩
  have first : ∀ (a : Float64Val × Float64Val) (i : Fin 4), (comb M a i).IsFin → lin 1 0 i ≠ 0 → a.1.IsFin := by
    intro a i f h
    have k := comb_exact M a i f
    by_cases h0 : i = 0
    · exact k.1 h0
    by_cases h1 : i = 1
    · subst h1; exact absurd (by simp [lin]) h
    exact (k.2.2 h0 h1).1
  have second : ∀ (a : Float64Val × Float64Val) (i : Fin 4), (comb M a i).IsFin → lin 0 1 i ≠ 0 → a.2.IsFin := by
    intro a i f h
    have k := comb_exact M a i f
    by_cases h1 : i = 1
    · exact k.2.1 h1
    by_cases h0 : i = 0
    · subst h0; exact absurd (by simp [lin]) h
    exact (k.2.2 h0 h1).2
  obtain ⟨k1, m1, a1, b1⟩ := find 1 0 1 0 (by norm_num)
  obtain ⟨k2, m2, a2, b2⟩ := find 0 1 0 1 (by norm_num)
  exact ⟨first _ _ (leaf k1 m1).1 a1, second _ _ (leaf k2 m2).1 a2, first _ _ (leaf k1 m1).2 b1,
    second _ _ (leaf k2 m2).2 b2⟩

/-- The same from the imaginary part. -/
private lemma inputs_fin_im {p : Fin r → Fin 4 × Fin 4} {σ τ : Fin r → ℤ} (g : Good p σ τ)
    (A B : Fin n → Float64Val × Float64Val) (t : Tree) (forms : Forms M p τ A B t)
    (ffin : ∀ x ∈ t.factors, x.1.IsFin ∧ x.2.IsFin) (j : Fin n) :
    (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin := by
  have leaf : ∀ k ∈ used τ, (comb M (A j) (p k).1).IsFin ∧ (comb M (B j) (p k).2).IsFin := by
    intro k hk
    refine ffin (comb M (A j) (p k).1, comb M (B j) (p k).2) (forms.1.mem_iff.2 ?_)
    unfold facs
    rw [List.mem_flatMap]
    exact ⟨j, List.mem_finRange j, List.mem_map.2 ⟨k, Finset.mem_toList.2 hk, rfl⟩⟩
  have find : ∀ x y c d : ℝ, x * d + y * c ≠ 0 →
      ∃ k ∈ used τ, lin x y (p k).1 ≠ 0 ∧ lin c d (p k).2 ≠ 0 := by
    intro x y c d h
    rw [← g.im_id x y c d] at h
    obtain ⟨k, hk, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨k, hk, left_ne_zero_of_mul (right_ne_zero_of_mul ne), right_ne_zero_of_mul (right_ne_zero_of_mul ne)⟩
  have first : ∀ (a : Float64Val × Float64Val) (i : Fin 4), (comb M a i).IsFin → lin 1 0 i ≠ 0 → a.1.IsFin := by
    intro a i f h
    have k := comb_exact M a i f
    by_cases h0 : i = 0
    · exact k.1 h0
    by_cases h1 : i = 1
    · subst h1; exact absurd (by simp [lin]) h
    exact (k.2.2 h0 h1).1
  have second : ∀ (a : Float64Val × Float64Val) (i : Fin 4), (comb M a i).IsFin → lin 0 1 i ≠ 0 → a.2.IsFin := by
    intro a i f h
    have k := comb_exact M a i f
    by_cases h1 : i = 1
    · exact k.2.1 h1
    by_cases h0 : i = 0
    · subst h0; exact absurd (by simp [lin]) h
    exact (k.2.2 h0 h1).2
  obtain ⟨k1, m1, a1, b1⟩ := find 1 0 0 1 (by norm_num)
  obtain ⟨k2, m2, a2, b2⟩ := find 0 1 1 0 (by norm_num)
  exact ⟨first _ _ (leaf k1 m1).1 a1, second _ _ (leaf k2 m2).1 a2, first _ _ (leaf k2 m2).2 b2,
    second _ _ (leaf k1 m1).2 b1⟩

private lemma loss {k n : ℕ} (hk : k ≤ 3 * n) (hn : n ≤ 2 ^ 50) :
    (k : ℝ) * (etaMin / 2) * (1 + u) ^ k ≤ 3 * n * etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have h1 : (1 + u) ^ k ≤ 2 := by
    have a : (1 + u) ^ k ≤ Real.exp (k * u) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) k
    have b : (k : ℝ) * u ≤ 1 / 2 := by
      have c : (k : ℝ) ≤ 3 * 2 ^ 50 := by exact_mod_cast le_trans hk (Nat.mul_le_mul_left 3 hn)
      have := mul_le_mul_of_nonneg_right c u0
      refine this.trans ?_
      unfold u; norm_num
    have d := Real.exp_le_exp.2 b
    have e : Real.exp (1 / 2) ≤ 2 := by
      have h := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h
      norm_num at h
      linarith
    linarith
  have kn : (k : ℝ) ≤ 3 * n := by exact_mod_cast hk
  have := mul_le_mul (mul_le_mul_of_nonneg_right kn (show 0 ≤ etaMin / 2 by linarith)) h1 (pow_nonneg (by linarith) _)
    (mul_nonneg (by positivity) (by linarith))
  refine this.trans (le_of_eq ?_)
  ring

/-- Two real parts with sizes: the complex error. -/
private lemma pair_norm {n : ℕ} {a b g K L : ℝ} (R I q : Fin n → ℝ) (g0 : 0 ≤ g) (K0 : 0 ≤ K) (L0 : 0 ≤ L)
    (R0 : ∀ j, 0 ≤ R j) (I0 : ∀ j, 0 ≤ I j) (q0 : ∀ j, 0 ≤ q j)
    (ha : |a| ≤ g * (∑ j, R j) + L) (hb : |b| ≤ g * (∑ j, I j) + L)
    (h : ∀ j, R j ^ 2 + I j ^ 2 ≤ (K * q j) ^ 2) :
    ‖(⟨a, b⟩ : ℂ)‖ ≤ g * K * (∑ j, q j) + 2 * L := by
  have each : ∀ j, ‖(⟨R j, I j⟩ : ℂ)‖ ≤ K * q j := by
    intro j
    rw [Complex.norm_def, Real.sqrt_le_left (mul_nonneg K0 (q0 j)), Complex.normSq_apply]
    refine le_trans (le_of_eq ?_) (h j)
    change R j * R j + I j * I j = _
    ring
  have sum : ‖∑ j, (⟨R j, I j⟩ : ℂ)‖ ≤ K * ∑ j, q j := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => each j
  have s : (∑ j, (⟨R j, I j⟩ : ℂ)) = ⟨∑ j, R j, ∑ j, I j⟩ := by
    apply Complex.ext
    · rw [Complex.re_sum]
    · rw [Complex.im_sum]
  rw [s] at sum
  have R' : 0 ≤ ∑ j, R j := Finset.sum_nonneg fun j _ => R0 j
  have I' : 0 ≤ ∑ j, I j := Finset.sum_nonneg fun j _ => I0 j
  have ap : 0 ≤ g * (∑ j, R j) + L := add_nonneg (mul_nonneg g0 R') L0
  have bp : 0 ≤ g * (∑ j, I j) + L := add_nonneg (mul_nonneg g0 I') L0
  have le : ‖(⟨a, b⟩ : ℂ)‖ ≤ ‖(⟨g * (∑ j, R j) + L, g * (∑ j, I j) + L⟩ : ℂ)‖ := by
    have r : a * a ≤ (g * (∑ j, R j) + L) * (g * (∑ j, R j) + L) := by
      rw [← abs_mul_abs_self a]; exact mul_le_mul ha ha (abs_nonneg _) ap
    have i : b * b ≤ (g * (∑ j, I j) + L) * (g * (∑ j, I j) + L) := by
      rw [← abs_mul_abs_self b]; exact mul_le_mul hb hb (abs_nonneg _) bp
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    exact Real.sqrt_le_sqrt (add_le_add r i)
  have d : (⟨g * (∑ j, R j) + L, g * (∑ j, I j) + L⟩ : ℂ) = (g : ℂ) * ⟨∑ j, R j, ∑ j, I j⟩ + ⟨L, L⟩ := by
    apply Complex.ext <;> simp
  rw [d] at le
  have l : ‖(⟨L, L⟩ : ℂ)‖ ≤ 2 * L := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    change |L| + |L| = _
    rw [abs_of_nonneg L0]; ring
  have t := le.trans (norm_add_le _ _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg g0] at t
  have m := mul_le_mul_of_nonneg_left sum g0
  linear_combination t + l + m

/-! ## (C1), (C2), (C3) -/

private lemma reach_nonneg {p : Fin r → Fin 4 × Fin 4} {σ : Fin r → ℤ} {α β γ δ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β)
    (c : 0 ≤ γ) (d : 0 ≤ δ) : 0 ≤ reach p σ α β γ δ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (labs_nonneg a b _) (labs_nonneg c d _)

private lemma size_le (p : Fin r → Fin 4 × Fin 4) (σ : Fin r → ℤ) (x y c d : ℝ) :
    ∑ i ∈ used σ, |lin x y (p i).1 * lin c d (p i).2| ≤ reach p σ |x| |y| |c| |d| := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul (abs_lin _ _ _) (abs_lin _ _ _) (abs_nonneg _) (labs_nonneg (abs_nonneg _) (abs_nonneg _) _)

private lemma count_le (p : Fin r → Fin 4 × Fin 4) (σ : Fin r → ℤ) (A B : Fin n → Float64Val × Float64Val)
    (T : Fin n → Finset (Fin r))
    (h : ∀ j, ∀ k ∈ used σ, (comb M (A j) (p k).1).val * (comb M (B j) (p k).2).val ≠ 0 → k ∈ T j) :
    Tree.count (vals M p σ A B) ≤ ∑ j, (T j).card := by
  unfold vals
  rw [count_flat, over_fin_nat]
  refine Finset.sum_le_sum fun j _ => count_used _ _ _ fun k hk ne => ?_
  exact h j k hk (right_ne_zero_of_mul ne)

private lemma used_le {p : Fin r → Fin 4 × Fin 4} {σ : Fin r → ℤ} (len : (used σ).card ≤ 3)
    (A B : Fin n → Float64Val × Float64Val) : Tree.count (vals M p σ A B) ≤ 3 * n := by
  refine (count_le M p σ A B (fun _ => used σ) fun _ _ hk _ => hk).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_right n len

/-- A combination is 0 if it is 0 exactly. -/
private lemma comb_zero (a : Float64Val × Float64Val) (i : Fin 4) (f : (comb M a i).IsFin) (f1 : a.1.IsFin)
    (f2 : a.2.IsFin) (z : lin a.1.val a.2.val i = 0) : (comb M a i).val = 0 := by
  have h := comb_err M a i f f1 f2
  rw [z, abs_zero, mul_zero, sub_zero] at h
  exact abs_nonpos_iff.1 h

private lemma near_two {h g w v : ℝ} (a : |h - w| ≤ u * |w|) (b : |g - v| ≤ u * |v|) :
    |h * g - w * v| ≤ ((1 + u) ^ 2 - 1) * |w * v| := by
  have u0 := u_nonneg
  have e : h * g - w * v = (h - w) * v + w * (g - v) + (h - w) * (g - v) := by ring
  have t : |h * g - w * v| ≤ |h - w| * |v| + |w| * |g - v| + |h - w| * |g - v| := by
    rw [e, ← abs_mul, ← abs_mul, ← abs_mul]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have p := mul_le_mul_of_nonneg_right a (abs_nonneg v)
  have q := mul_le_mul_of_nonneg_left b (abs_nonneg w)
  have s := mul_le_mul a b (abs_nonneg _) (mul_nonneg u0 (abs_nonneg w))
  rw [abs_mul w v]
  linear_combination t + p + q + s

/-- What a finite pair of parts of a good way gives, before the sizes are put in. -/
private lemma parts {p : Fin r → Fin 4 × Fin 4} {σ τ : Fin r → ℤ} (g : Good p σ τ) (hn : n ≤ 2 ^ 50)
    (A B : Fin n → Float64Val × Float64Val) (tR tI : Tree) (fR : Forms M p σ A B tR) (fI : Forms M p τ A B tI)
    (hR : (tR.eval M).IsFin) (hI : (tI.eval M).IsFin) (e kR kI : ℕ) (kR3 : kR ≤ 3 * n) (kI3 : kI ≤ 3 * n)
    (near : ∀ t : Tree, (∀ x ∈ t.factors, x.1.IsFin ∧ x.2.IsFin) → ∀ σ' : Fin r → ℤ, Forms M p σ' A B t →
      (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin) → ∀ j, ∀ i ∈ used σ',
      |(comb M (A j) (p i).1).val * (comb M (B j) (p i).2).val
          - lin (A j).1.val (A j).2.val (p i).1 * lin (B j).1.val (B j).2.val (p i).2|
        ≤ ((1 + u) ^ e - 1) * |lin (A j).1.val (A j).2.val (p i).1 * lin (B j).1.val (B j).2.val (p i).2|)
    (cR : (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin) → Tree.count (vals M p σ A B) ≤ kR)
    (cI : (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin) → Tree.count (vals M p τ A B) ≤ kI) :
    (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin) ∧
    |(tR.eval M).val - ∑ j, ((A j).1.val * (B j).1.val - (A j).2.val * (B j).2.val)| ≤
      ((1 + u) ^ (kR + e) - 1)
        * (∑ j, reach p σ |(A j).1.val| |(A j).2.val| |(B j).1.val| |(B j).2.val|) + 3 * n * etaMin ∧
    |(tI.eval M).val - ∑ j, ((A j).1.val * (B j).2.val + (A j).2.val * (B j).1.val)| ≤
      ((1 + u) ^ (kI + e) - 1)
        * (∑ j, reach p τ |(A j).1.val| |(A j).2.val| |(B j).1.val| |(B j).2.val|) + 3 * n * etaMin := by
  have PR := part M p σ A B tR fR hR g.sign_re (fun j => (A j).1.val * (B j).1.val - (A j).2.val * (B j).2.val)
    (fun j => reach p σ |(A j).1.val| |(A j).2.val| |(B j).1.val| |(B j).2.val|) e kR
    (fun _ j => g.re_id _ _ _ _) (fun ff j => inputs_fin M g A B tR fR ff j)
    (fun fins ff => near tR ff σ fR fins) (fun _ j => size_le _ _ _ _ _ _) cR
  have PI := part M p τ A B tI fI hI g.sign_im (fun j => (A j).1.val * (B j).2.val + (A j).2.val * (B j).1.val)
    (fun j => reach p τ |(A j).1.val| |(A j).2.val| |(B j).1.val| |(B j).2.val|) e kI
    (fun _ j => g.im_id _ _ _ _) (fun ff j => inputs_fin_im M g A B tI fI ff j)
    (fun fins ff => near tI ff τ fI fins) (fun _ j => size_le _ _ _ _ _ _) cI
  exact ⟨PR.1, PR.2.trans (add_le_add le_rfl (loss kR3 hn)), PI.2.trans (add_le_add le_rfl (loss kI3 hn))⟩

private lemma comb_fin_of (p : Fin r → Fin 4 × Fin 4) (σ : Fin r → ℤ) (A B : Fin n → Float64Val × Float64Val)
    (t : Tree) (forms : Forms M p σ A B t) (ff : ∀ x ∈ t.factors, x.1.IsFin ∧ x.2.IsFin) (j : Fin n) (i : Fin r)
    (hi : i ∈ used σ) : (comb M (A j) (p i).1).IsFin ∧ (comb M (B j) (p i).2).IsFin := by
  refine ff (comb M (A j) (p i).1, comb M (B j) (p i).2) (forms.1.mem_iff.2 ?_)
  unfold facs
  rw [List.mem_flatMap]
  exact ⟨j, List.mem_finRange j, List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩⟩

private lemma cval (w : ComplexF) : ‖w.val‖ ^ 2 = |w.1.val| ^ 2 + |w.2.val| ^ 2 := by
  unfold ComplexF.val
  rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]
  change w.1.val * w.1.val + w.2.val * w.2.val = _
  ring

private lemma exact_split (z : ComplexF) (A B : Fin n → ComplexF) :
    z.val - ∑ j, (A j).val * (B j).val =
      ⟨z.1.val - ∑ j, ((A j).1.val * (B j).1.val - (A j).2.val * (B j).2.val),
       z.2.val - ∑ j, ((A j).1.val * (B j).2.val + (A j).2.val * (B j).1.val)⟩ := by
  apply Complex.ext
  · rw [Complex.sub_re, Complex.re_sum]; rfl
  · rw [Complex.sub_im, Complex.im_sum]; rfl

/-- **(C1)**, any order: a finite result has finite inputs, and the error of the entry is at most
`sqrt 10 γ_(3n+2) E + 6n etaMin`, where `E = Σ |a_j| |b_j|`; each part at most `3 γ_(3n+2) E + 3n etaMin`. -/
theorem c1 {p : Fin r → Fin 4 × Fin 4} {σ τ : Fin r → ℤ} (g : Good p σ τ) (hn : n ≤ 2 ^ 50)
    (A B : Fin n → ComplexF) (tR tI : Tree) (fR : Forms M p σ A B tR) (fI : Forms M p τ A B tI)
    (hR : (tR.eval M).IsFin) (hI : (tI.eval M).IsFin) :
    (∀ j, (A j).IsFin ∧ (B j).IsFin) ∧
    ‖ComplexF.val (tR.eval M, tI.eval M) - ∑ j, (A j).val * (B j).val‖
      ≤ Real.sqrt 10 * ((1 + u) ^ (3 * n + 2) - 1) * (∑ j, ‖(A j).val‖ * ‖(B j).val‖) + 6 * n * etaMin ∧
    |(tR.eval M).val - (∑ j, (A j).val * (B j).val).re|
      ≤ 3 * ((1 + u) ^ (3 * n + 2) - 1) * (∑ j, ‖(A j).val‖ * ‖(B j).val‖) + 3 * n * etaMin ∧
    |(tI.eval M).val - (∑ j, (A j).val * (B j).val).im|
      ≤ 3 * ((1 + u) ^ (3 * n + 2) - 1) * (∑ j, ‖(A j).val‖ * ‖(B j).val‖) + 3 * n * etaMin := by
  have near : ∀ t : Tree, (∀ x ∈ t.factors, x.1.IsFin ∧ x.2.IsFin) → ∀ σ' : Fin r → ℤ, Forms M p σ' A B t →
      (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin) → ∀ j, ∀ i ∈ used σ',
      |(comb M (A j) (p i).1).val * (comb M (B j) (p i).2).val
          - lin (A j).1.val (A j).2.val (p i).1 * lin (B j).1.val (B j).2.val (p i).2|
        ≤ ((1 + u) ^ 2 - 1) * |lin (A j).1.val (A j).2.val (p i).1 * lin (B j).1.val (B j).2.val (p i).2| := by
    intro t ff σ' forms fins j i hi
    have f := comb_fin_of M p σ' A B t forms ff j i hi
    exact near_two (comb_err M _ _ f.1 (fins j).1 (fins j).2.1) (comb_err M _ _ f.2 (fins j).2.2.1 (fins j).2.2.2)
  obtain ⟨fins, eR, eI⟩ := parts M g hn A B tR tI fR fI hR hI 2 (3 * n) (3 * n) le_rfl le_rfl near
    (fun _ => used_le M g.len_re A B) (fun _ => used_le M g.len_im A B)
  refine ⟨fun j => ⟨⟨(fins j).1, (fins j).2.1⟩, (fins j).2.2.1, (fins j).2.2.2⟩, ?_⟩
  set γ := (1 + u) ^ (3 * n + 2) - 1 with hγ
  have γ0 : 0 ≤ γ := by
    have := one_le_pow₀ (n := 3 * n + 2) one_le_one_add_u
    linarith
  set q := fun j => ‖(A j).val‖ * ‖(B j).val‖ with hq
  have q0 : ∀ j, 0 ≤ q j := fun j => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  set R := fun j => reach p σ |(A j).1.val| |(A j).2.val| |(B j).1.val| |(B j).2.val| with hRd
  set I := fun j => reach p τ |(A j).1.val| |(A j).2.val| |(B j).1.val| |(B j).2.val| with hId
  have R0 : ∀ j, 0 ≤ R j := fun j => reach_nonneg (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  have I0 : ∀ j, 0 ≤ I j := fun j => reach_nonneg (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  have L0 : (0 : ℝ) ≤ 3 * n * etaMin := mul_nonneg (by positivity) etaMin_nonneg
  have sq10 : ∀ j, R j ^ 2 + I j ^ 2 ≤ (Real.sqrt 10 * q j) ^ 2 := by
    intro j
    have h := g.pair _ _ _ _ (abs_nonneg (A j).1.val) (abs_nonneg (A j).2.val) (abs_nonneg (B j).1.val)
      (abs_nonneg (B j).2.val)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), hq]
    simp only [mul_pow, cval]
    linear_combination h
  have three : ∀ (X : Fin n → ℝ), (∀ j, 0 ≤ X j) →
      (∀ j, X j ^ 2 ≤ 9 * (|(A j).1.val| ^ 2 + |(A j).2.val| ^ 2) * (|(B j).1.val| ^ 2 + |(B j).2.val| ^ 2)) →
      ∑ j, X j ≤ 3 * ∑ j, q j := by
    intro X X0 h
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (pow_le_pow_iff_left₀ (X0 j) (mul_nonneg (by norm_num) (q0 j)) two_ne_zero).1 ((h j).trans (le_of_eq ?_))
    rw [hq]
    simp only [mul_pow, cval]
    ring
  have R3 := three R R0 (fun j => g.one_re _ _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _))
  have I3 := three I I0 (fun j => g.one_im _ _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · rw [exact_split]
    have h := pair_norm (K := Real.sqrt 10) R I q γ0 (Real.sqrt_nonneg _) L0 R0 I0 q0 eR eI sq10
    refine h.trans (le_of_eq ?_)
    ring
  · have e : (∑ j, (A j).val * (B j).val).re = ∑ j, ((A j).1.val * (B j).1.val - (A j).2.val * (B j).2.val) := by
      rw [Complex.re_sum]; rfl
    rw [e]
    refine eR.trans ?_
    have := mul_le_mul_of_nonneg_left R3 γ0
    linear_combination this
  · have e : (∑ j, (A j).val * (B j).val).im = ∑ j, ((A j).1.val * (B j).2.val + (A j).2.val * (B j).1.val) := by
      rw [Complex.im_sum]; rfl
    rw [e]
    refine eI.trans ?_
    have := mul_le_mul_of_nonneg_left I3 γ0
    linear_combination this

private lemma comb_real (x z0 : Float64Val) (i : Fin 4) (f : (comb M (x, z0) i).IsFin) (xf : x.IsFin)
    (zf : z0.IsFin) (z : z0.val = 0) : (comb M (x, z0) i).val = lin x.val z0.val i := by
  have e : M.rn x.val = x.val := rn_of_unbounded M (isFloat64Unbounded_val xf)
  fin_cases i
  · rfl
  · rfl
  · change (M.add_rn x z0).val = x.val + z0.val
    rw [add_rn_val M f, z, add_zero, e]
  · change (M.sub_rn x z0).val = x.val - z0.val
    rw [sub_rn_val M f, z, sub_zero, e]

/-- **(C2)**: one factor is real, stored as complex with imaginary part 0. Any order, three or four products. Only for `n ≤ 2^50`. -/
theorem c2 {p : Fin r → Fin 4 × Fin 4} {σ τ : Fin r → ℤ} (g : Good p σ τ) (hn : n ≤ 2 ^ 50)
    (x : Fin n → Float64Val) (z0 : Float64Val) (zf : z0.IsFin) (z00 : z0.val = 0) (y : Fin n → ComplexF)
    (tR tI : Tree) (fR : Forms M p σ (fun j => (x j, z0)) y tR) (fI : Forms M p τ (fun j => (x j, z0)) y tI)
    (z : ComplexF) (hz : z = (tR.eval M, tI.eval M)) (fin : z.IsFin) :
    (∀ k, (x k).IsFin ∧ (y k).IsFin) ∧
    ‖z.val - ∑ k, ((x k).val : ℂ) * (y k).val‖
      ≤ 3 * ((1 + u) ^ (2 * (Finset.univ.filter fun k => (x k).val ≠ 0).card + 1) - 1)
        * (∑ k, |(x k).val| * ‖(y k).val‖) + 6 * n * etaMin ∧
    ((∀ k, (x k).val = 0 ∨ (y k).val = 0) → z.val = 0) := by
  subst hz
  obtain ⟨hR, hI⟩ := fin
  set A : Fin n → ComplexF := fun j => (x j, z0) with hA
  set S := Finset.univ.filter fun k => (x k).val ≠ 0 with hS
  have near : ∀ t : Tree, (∀ v ∈ t.factors, v.1.IsFin ∧ v.2.IsFin) → ∀ σ' : Fin r → ℤ, Forms M p σ' A y t →
      (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (y j).1.IsFin ∧ (y j).2.IsFin) → ∀ j, ∀ i ∈ used σ',
      |(comb M (A j) (p i).1).val * (comb M (y j) (p i).2).val
          - lin (A j).1.val (A j).2.val (p i).1 * lin (y j).1.val (y j).2.val (p i).2|
        ≤ ((1 + u) ^ 1 - 1) * |lin (A j).1.val (A j).2.val (p i).1 * lin (y j).1.val (y j).2.val (p i).2| := by
    intro t ff σ' forms fins j i hi
    have f := comb_fin_of M p σ' A y t forms ff j i hi
    have a : (comb M (A j) (p i).1).val = lin (A j).1.val (A j).2.val (p i).1 :=
      comb_real M (x j) z0 _ f.1 (fins j).1 zf z00
    have b := comb_err M _ _ f.2 (fins j).2.2.1 (fins j).2.2.2
    rw [a, ← mul_sub, abs_mul, pow_one, show (1 : ℝ) + u - 1 = u by ring, abs_mul (lin (A j).1.val _ _)]
    refine (mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans (le_of_eq ?_)
    ring
  -- the terms that are not 0
  have count : ∀ (t : Tree) (σ' : Fin r → ℤ), ((used σ').filter fun k => (p k).1 ≠ 1).card ≤ 2 →
      Forms M p σ' A y t → (∀ v ∈ t.factors, v.1.IsFin ∧ v.2.IsFin) →
      (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (y j).1.IsFin ∧ (y j).2.IsFin) →
      Tree.count (vals M p σ' A y) ≤ 2 * S.card := by
    intro t σ' two forms ff fins
    refine (count_le M p σ' A y
      (fun j => if (x j).val = 0 then ∅ else (used σ').filter fun k => (p k).1 ≠ 1) fun j k hk ne => ?_).trans ?_
    · have f := comb_fin_of M p σ' A y t forms ff j k hk
      have a : (comb M (A j) (p k).1).val = lin (x j).val z0.val (p k).1 :=
        comb_real M (x j) z0 _ f.1 (fins j).1 zf z00
      have ne' := left_ne_zero_of_mul ne
      rw [a, z00] at ne'
      have x0 : (x j).val ≠ 0 := by
        intro h
        rw [h] at ne'
        have l : ∀ i : Fin 4, lin 0 0 i = 0 := by intro i; fin_cases i <;> simp [lin]
        exact ne' (l _)
      rw [if_neg x0, Finset.mem_filter]
      refine ⟨hk, fun h => ne' ?_⟩
      rw [h]; rfl
    · have h : ∀ j, (if (x j).val = 0 then ∅ else (used σ').filter fun k => (p k).1 ≠ 1).card
          ≤ if (x j).val ≠ 0 then 2 else 0 := by
        intro j
        by_cases h : (x j).val = 0
        · simp [h]
        · rw [if_neg h, if_pos h]; exact two
      refine (Finset.sum_le_sum fun j _ => h j).trans (le_of_eq ?_)
      rw [← Finset.sum_filter, ← hS, Finset.sum_const, smul_eq_mul, mul_comm]
  have Sn : S.card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have ffR := (Tree.contract M tR hR).1
  have ffI := (Tree.contract M tI hI).1
  obtain ⟨fins, eR, eI⟩ := parts M g hn A y tR tI fR fI hR hI 1 (2 * S.card) (2 * S.card) (by omega) (by omega)
    near (fun fins => count tR σ g.real_re fR ffR fins) (fun fins => count tI τ g.real_im fI ffI fins)
  refine ⟨fun k => ⟨(fins k).1, (fins k).2.2.1, (fins k).2.2.2⟩, ?_, fun zero => ?_⟩
  · set γ := (1 + u) ^ (2 * S.card + 1) - 1 with hγ
    have γ0 : 0 ≤ γ := by
      have := one_le_pow₀ (n := 2 * S.card + 1) one_le_one_add_u
      linarith
    set q := fun j => |(x j).val| * ‖(y j).val‖ with hq
    have q0 : ∀ j, 0 ≤ q j := fun j => mul_nonneg (abs_nonneg _) (norm_nonneg _)
    set R := fun j => reach p σ |(A j).1.val| |(A j).2.val| |(y j).1.val| |(y j).2.val| with hRd
    set I := fun j => reach p τ |(A j).1.val| |(A j).2.val| |(y j).1.val| |(y j).2.val| with hId
    have R0 : ∀ j, 0 ≤ R j := fun j => reach_nonneg (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    have I0 : ∀ j, 0 ≤ I j := fun j => reach_nonneg (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    have L0 : (0 : ℝ) ≤ 3 * n * etaMin := mul_nonneg (by positivity) etaMin_nonneg
    have sq9 : ∀ j, R j ^ 2 + I j ^ 2 ≤ (3 * q j) ^ 2 := by
      intro j
      have h := g.real_pair _ _ _ (abs_nonneg (x j).val) (abs_nonneg (y j).1.val) (abs_nonneg (y j).2.val)
      have a : |(A j).2.val| = 0 := by change |z0.val| = 0; rw [z00, abs_zero]
      rw [hRd, hId, hq]
      simp only [a, mul_pow, cval]
      linear_combination h
    have e : (∑ k, ((x k).val : ℂ) * (y k).val) = ∑ j, (ComplexF.val (A j)) * (y j).val := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ComplexF.val (A j) = ((x j).val : ℂ) := by
        apply Complex.ext
        · rfl
        · change z0.val = 0; exact z00
      rw [this]
    rw [e, exact_split]
    have h := pair_norm (K := 3) R I q γ0 (by norm_num) L0 R0 I0 q0 eR eI sq9
    refine h.trans (le_of_eq ?_)
    ring
  · have nil : ∀ (t : Tree) (σ' : Fin r → ℤ), Forms M p σ' A y t → (t.eval M).IsFin →
        (t.eval M).val = 0 := by
      intro t σ' forms fin
      obtain ⟨ff, -, -, z⟩ := Tree.contract M t fin
      refine z ?_
      have c : Tree.count t.terms = Tree.count (vals M p σ' A y) := by
        unfold Tree.count; exact (forms.2.filter _).length_eq
      rw [c]
      have h := count_le M p σ' A y (fun _ => ∅) fun j k hk ne => by
        have f := comb_fin_of M p σ' A y t forms ff j k hk
        refine absurd ne (not_not.2 ?_)
        rcases zero j with h | h
        · have a : (comb M (A j) (p k).1).val = 0 := by
            refine comb_zero M _ _ f.1 (fins j).1 (fins j).2.1 ?_
            change lin (x j).val z0.val (p k).1 = 0
            rw [h, z00]
            have l : ∀ i : Fin 4, lin 0 0 i = 0 := by intro i; fin_cases i <;> simp [lin]
            exact l _
          rw [a, zero_mul]
        · have b : (comb M (y j) (p k).2).val = 0 := by
            refine comb_zero M _ _ f.2 (fins j).2.2.1 (fins j).2.2.2 ?_
            have h1 : (y j).1.val = 0 := congrArg Complex.re h
            have h2 : (y j).2.val = 0 := congrArg Complex.im h
            rw [h1, h2]
            have l : ∀ i : Fin 4, lin 0 0 i = 0 := by intro i; fin_cases i <;> simp [lin]
            exact l _
          rw [b, mul_zero]
      simpa using h
    apply Complex.ext
    · exact nil tR σ fR hR
    · exact nil tI τ fI hI

/-- **(C3)**: both factors are real, stored as complex. The real part is within the bound of a real sum, and the
imaginary part, which is exactly 0 or a difference of the same products, within `2 γ_(2n) E`. -/
theorem c3 {p : Fin r → Fin 4 × Fin 4} {σ τ : Fin r → ℤ} (g : Good p σ τ) (hn : n ≤ 2 ^ 50)
    (x c : Fin n → Float64Val) (z0 : Float64Val) (zf : z0.IsFin) (z00 : z0.val = 0) (tR tI : Tree)
    (fR : Forms M p σ (fun j => (x j, z0)) (fun j => (c j, z0)) tR)
    (fI : Forms M p τ (fun j => (x j, z0)) (fun j => (c j, z0)) tI)
    (hR : (tR.eval M).IsFin) (hI : (tI.eval M).IsFin) :
    (∀ k, (x k).IsFin ∧ (c k).IsFin) ∧
    |(tR.eval M).val - ∑ k, (x k).val * (c k).val|
      ≤ ((1 + u) ^ n - 1) * (∑ k, |(x k).val * (c k).val|) + 3 * n * etaMin ∧
    |(tI.eval M).val| ≤ 2 * ((1 + u) ^ (2 * n) - 1) * (∑ k, |(x k).val * (c k).val|) + 3 * n * etaMin := by
  set A : Fin n → ComplexF := fun j => (x j, z0) with hA
  set B : Fin n → ComplexF := fun j => (c j, z0) with hB
  have l0 : ∀ i : Fin 4, lin 0 0 i = 0 := by intro i; fin_cases i <;> simp [lin]
  have near : ∀ t : Tree, (∀ v ∈ t.factors, v.1.IsFin ∧ v.2.IsFin) → ∀ σ' : Fin r → ℤ, Forms M p σ' A B t →
      (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin) → ∀ j, ∀ i ∈ used σ',
      |(comb M (A j) (p i).1).val * (comb M (B j) (p i).2).val
          - lin (A j).1.val (A j).2.val (p i).1 * lin (B j).1.val (B j).2.val (p i).2|
        ≤ ((1 + u) ^ 0 - 1) * |lin (A j).1.val (A j).2.val (p i).1 * lin (B j).1.val (B j).2.val (p i).2| := by
    intro t ff σ' forms fins j i hi
    have f := comb_fin_of M p σ' A B t forms ff j i hi
    have a : (comb M (A j) (p i).1).val = lin (A j).1.val (A j).2.val (p i).1 :=
      comb_real M (x j) z0 _ f.1 (fins j).1 zf z00
    have b : (comb M (B j) (p i).2).val = lin (B j).1.val (B j).2.val (p i).2 :=
      comb_real M (c j) z0 _ f.2 (fins j).2.2.1 zf z00
    rw [a, b, sub_self, abs_zero, pow_zero, sub_self, zero_mul]
  have count : ∀ (t : Tree) (σ' : Fin r → ℤ) (m : ℕ),
      ((used σ').filter fun k => (p k).1 ≠ 1 ∧ (p k).2 ≠ 1).card ≤ m →
      Forms M p σ' A B t → (∀ v ∈ t.factors, v.1.IsFin ∧ v.2.IsFin) →
      (∀ j, (A j).1.IsFin ∧ (A j).2.IsFin ∧ (B j).1.IsFin ∧ (B j).2.IsFin) →
      Tree.count (vals M p σ' A B) ≤ m * n := by
    intro t σ' m le forms ff fins
    refine (count_le M p σ' A B (fun _ => (used σ').filter fun k => (p k).1 ≠ 1 ∧ (p k).2 ≠ 1)
      fun j k hk ne => ?_).trans ?_
    · have f := comb_fin_of M p σ' A B t forms ff j k hk
      have a : (comb M (A j) (p k).1).val = lin (x j).val z0.val (p k).1 :=
        comb_real M (x j) z0 _ f.1 (fins j).1 zf z00
      have b : (comb M (B j) (p k).2).val = lin (c j).val z0.val (p k).2 :=
        comb_real M (c j) z0 _ f.2 (fins j).2.2.1 zf z00
      have ne1 := left_ne_zero_of_mul ne
      have ne2 := right_ne_zero_of_mul ne
      rw [a, z00] at ne1
      rw [b, z00] at ne2
      rw [Finset.mem_filter]
      refine ⟨hk, fun h => ne1 ?_, fun h => ne2 ?_⟩
      · rw [h]; rfl
      · rw [h]; rfl
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_right n le
  have ffR := (Tree.contract M tR hR).1
  have ffI := (Tree.contract M tI hI).1
  obtain ⟨fins, eR, eI⟩ := parts M g hn A B tR tI fR fI hR hI 0 (1 * n) (2 * n) (by omega) (by omega)
    near (fun fins => count tR σ 1 g.both_re fR ffR fins) (fun fins => count tI τ 2 g.both_im fI ffI fins)
  refine ⟨fun k => ⟨(fins k).1, (fins k).2.2.1⟩, ?_, ?_⟩
  · have az : ∀ j, |(A j).2.val| = 0 := fun j => by change |z0.val| = 0; rw [z00, abs_zero]
    have bz : ∀ j, |(B j).2.val| = 0 := fun j => by change |z0.val| = 0; rw [z00, abs_zero]
    have ex : ∑ j, ((A j).1.val * (B j).1.val - (A j).2.val * (B j).2.val) = ∑ k, (x k).val * (c k).val := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change (x j).val * (c j).val - z0.val * z0.val = _
      rw [z00, mul_zero, sub_zero]
    rw [ex, one_mul, add_zero] at eR
    refine eR.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) ?_) le_rfl)
    · have only : ∀ k ∈ used σ, labs |(x j).val| 0 (p k).1 * labs |(c j).val| 0 (p k).2 ≠ 0 →
          (p k).1 ≠ 1 ∧ (p k).2 ≠ 1 := by
        intro k _ ne
        refine ⟨fun h => ne ?_, fun h => ne ?_⟩
        · rw [h]; simp [labs]
        · rw [h]; simp [labs]
      simp only [az, bz]
      change reach p σ |(x j).val| 0 |(c j).val| 0 ≤ _
      unfold reach
      rw [← Finset.sum_filter_of_ne only]
      have le : ∀ (v : ℝ), 0 ≤ v → ∀ i : Fin 4, labs v 0 i ≤ v := by
        intro v v0 i; fin_cases i <;> simp [labs, v0]
      refine (Finset.sum_le_sum fun k _ => mul_le_mul (le _ (abs_nonneg _) _) (le _ (abs_nonneg _) _)
        (labs_nonneg (abs_nonneg _) le_rfl _) (abs_nonneg _)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, abs_mul]
      refine mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
      exact_mod_cast g.both_re
    · have := one_le_pow₀ (n := n) one_le_one_add_u
      linarith
  · have az : ∀ j, |(A j).2.val| = 0 := fun j => by change |z0.val| = 0; rw [z00, abs_zero]
    have bz : ∀ j, |(B j).2.val| = 0 := fun j => by change |z0.val| = 0; rw [z00, abs_zero]
    have ex : ∑ j, ((A j).1.val * (B j).2.val + (A j).2.val * (B j).1.val) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      change (x j).val * z0.val + z0.val * (c j).val = 0
      rw [z00, mul_zero, zero_mul, add_zero]
    rw [ex, sub_zero, add_zero] at eI
    have g0 : 0 ≤ (1 + u) ^ (2 * n) - 1 := by
      have := one_le_pow₀ (n := 2 * n) one_le_one_add_u
      linarith
    refine eI.trans (add_le_add ?_ le_rfl)
    rw [show 2 * ((1 + u) ^ (2 * n) - 1) * (∑ k, |(x k).val * (c k).val|)
      = ((1 + u) ^ (2 * n) - 1) * (2 * ∑ k, |(x k).val * (c k).val|) by ring]
    refine mul_le_mul_of_nonneg_left ?_ g0
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have only : ∀ k ∈ used τ, labs |(x j).val| 0 (p k).1 * labs |(c j).val| 0 (p k).2 ≠ 0 →
        (p k).1 ≠ 1 ∧ (p k).2 ≠ 1 := by
      intro k _ ne
      refine ⟨fun h => ne ?_, fun h => ne ?_⟩
      · rw [h]; simp [labs]
      · rw [h]; simp [labs]
    simp only [az, bz]
    change reach p τ |(x j).val| 0 |(c j).val| 0 ≤ _
    unfold reach
    rw [← Finset.sum_filter_of_ne only]
    have le : ∀ (v : ℝ), 0 ≤ v → ∀ i : Fin 4, labs v 0 i ≤ v := by
      intro v v0 i; fin_cases i <;> simp [labs, v0]
    refine (Finset.sum_le_sum fun k _ => mul_le_mul (le _ (abs_nonneg _) _) (le _ (abs_nonneg _) _)
      (labs_nonneg (abs_nonneg _) le_rfl _) (abs_nonneg _)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact_mod_cast g.both_im

end Hand

#print axioms Hand.good_three
#print axioms Hand.c1
#print axioms Hand.c2
#print axioms Hand.c3

end
