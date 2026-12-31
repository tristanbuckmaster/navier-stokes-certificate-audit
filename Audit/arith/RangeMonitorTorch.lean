import Audit.arith.range_monitor_numpy
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# `arith/range_monitor_torch.py`: the range monitor for PyTorch

Page: `range_monitor_torch.md`. Three functions of `LEAN_SCOPE.md`: the step of the matrix products in
`_DispatchMonitor.__torch_dispatch__` (lines 385-386), `_exact_value_nonzero` (410-423) and the test at line 440 of
`_product_like`. The number `smallest_nonzero`, the events and the sums of products are those of
`range_monitor_numpy.lean` (`RangeEvent`).

Each statement stands first as `<Function>.Contract`.

Not in Lean: the dispatch itself (which name goes to which branch), the branches for the exact operations and for
`cos`, `log`, `sqrt`, `cosh`, `angle`; the events of lines 429-439 of `_product_like` (rounding mode, short result,
number factor), so conclusions 5 and 6 of the page; conclusion 3 (`exp(iy)`: it is the assumed library error itself).
`_flush`, `_note`, `report` hand the marks on; a mark is here the event that the function counts.
Also not in Lean: the count of operations `_ops` (line 381); "the power `0^0` is exactly 1" (the assumed library fact).
Conclusion 2 is for the modulus of the result. A modulus that overflows is covered when the result has modulus at
least 1; that an overflow happens only then is a hypothesis.
-/

open NSOrbit NSOrbit.KitFloat Common RangeEvent
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulComplexResult)

namespace arith.range_monitor_torch

/-! ## `_DispatchMonitor.__torch_dispatch__`, the matrix products, lines 384-387 -/

/-- `log2` of the card on a double (`Assumptions.md`, section 3 and section 8, N11): an absolute error of at most
`1 + 2^-20` for a number `> 0`, and `log2(+inf) = +inf`. The check of the library functions gives this bound
(`Common.FunctionCheck.rowLog2`). -/
def torch_log2 (x : Float64Val) : Prog Float64Val := Prog.any fun r =>
  (x.IsFin → 0 < x.val → r.IsFin ∧ |r.val - Real.logb 2 x.val| ≤ 1 + (2 : ℝ) ^ (-20 : ℤ)) ∧ (x = .posInf → r = .posInf)

open Classical in
/-- Lines 384-387. `a` and `b` are the parts of the two factors (for complex factors both parts of each entry).
`smallest_nonzero` (lines 130-138) is `smallestNonzero` of the moduli of the parts; a part that is not finite has
`val = 0` and is passed over. The mark `~(exponent >= -1000)` is counted as one event. The result of the operation is
handed back unchanged. -/
noncomputable def _DispatchMonitor.__torch_dispatch__ (M : ArithModel) (site : Site) {ι κ : Type} [Fintype ι]
    [Fintype κ] {α : Type} (name : String) (a : ι → Float64Val) (b : κ → Float64Val) (result : α) :
    Prog (Watched α) := do
  let la ← torch_log2 (smallestNonzero M fun i => |(a i).val|)
  let lb ← torch_log2 (smallestNonzero M fun k => |(b k).val|)
  let exponent := M.add_rn la lb
  pure { result := result
         events := counted name site (if Float64Val.le (lit M (-1000)) exponent then 0 else 1) }

/-- With no event, for finite parts: every product of a part of `a` and a part of `b` that are both not 0 has modulus
at least `2^-1003`. So every sum of `N` such products (with signs), formed in any order, fused or not, has the error of
`N` rounded operations and no absolute loss, if its result is finite. -/
def _DispatchMonitor.__torch_dispatch__.Contract : Prop :=
  ∀ (M : ArithModel) (site : Site) (ι κ : Type) [Fintype ι] [Fintype κ] (α : Type) (name : String)
    (a : ι → Float64Val) (b : κ → Float64Val) (result : α) (c : Watched α),
    c ∈ _DispatchMonitor.__torch_dispatch__ M site name a b result →
    c.result = result ∧
    (c.events = 0 → (∀ i, (a i).IsFin) → (∀ k, (b k).IsFin) →
      (∀ i k, (a i).val ≠ 0 → (b k).val ≠ 0 → (2 : ℝ) ^ (-1003 : ℤ) ≤ |(a i).val * (b k).val|) ∧
      ∀ t : DotTree, (∀ p ∈ leafPairs t, ∃ i k, (p.1 = a i ∨ p.1 = (a i).neg) ∧ p.2 = b k) → (t.evalRN M).IsFin →
        |(t.evalRN M).val - t.evalExact| ≤ ((1 + u) ^ (leafPairs t).length - 1) * t.evalAbs)

private lemma smallest (M : ArithModel) {ι : Type} [Fintype ι] (a : ι → Float64Val) (i : ι) (hi : (a i).val ≠ 0) :
    ∃ s, ∃ hs : IsFloat64 s, 0 < s ∧ s ≤ |(a i).val| ∧ s ≤ omegaMax ∧
      smallestNonzero M (fun j => |(a j).val|) = .finite s hs := by
  rcases smallestNonzero_cases M (fun j => |(a j).val|) (fun _ => abs_nonneg _) with ⟨z, -⟩ | ⟨j, hj, least, e⟩
  · exact absurd (z i) (abs_ne_zero.2 hi)
  have fin : (a j).IsFin := by
    by_contra h
    refine hj (abs_eq_zero.2 ?_)
    cases haj : a j with
    | finite v hv => rw [haj] at h; exact absurd trivial h
    | posInf => rfl
    | negInf => rfl
    | nan => rfl
  have hs : IsFloat64 |(a j).val| := isFloat64_abs (isFloat64_val fin)
  refine ⟨_, hs, lt_of_le_of_ne (abs_nonneg _) (Ne.symm hj), least i (abs_ne_zero.2 hi), abs_val_le_omegaMax fin, ?_⟩
  rw [e]
  exact roundRNVal_eq_self M hs

private lemma log_range {s : ℝ} (hs : IsFloat64 s) (pos : 0 < s) (le : s ≤ omegaMax) :
    -1074 ≤ Real.logb 2 s ∧ Real.logb 2 s ≤ 1024 := by
  have low : (2 : ℝ) ^ (-1074 : ℤ) ≤ s := by
    obtain ⟨n, hn⟩ := exists_int_mul_etaMin hs.1
    have n0 : (0 : ℝ) < n := by
      rcases lt_or_ge (0 : ℝ) n with h | h
      · exact h
      · exact absurd (hn ▸ mul_nonpos_of_nonpos_of_nonneg h etaMin_nonneg) (not_le.2 pos)
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast n0)
    rw [← etaMin_eq, hn]
    exact le_mul_of_one_le_left etaMin_nonneg n1
  have high : s ≤ (2 : ℝ) ^ (1024 : ℤ) := le.trans omegaMax_lt_two_zpow.le
  have val : ∀ e : ℤ, Real.logb 2 ((2 : ℝ) ^ e) = e := fun e => by
    rw [Real.logb, Real.log_zpow, mul_div_assoc, div_self (Real.log_pos one_lt_two).ne', mul_one]
  constructor
  · have h := Real.logb_le_logb_of_le one_lt_two (zpow_pos two_pos _) low
    rw [val] at h
    exact_mod_cast h
  · have h := Real.logb_le_logb_of_le one_lt_two pos high
    rw [val] at h
    exact_mod_cast h

theorem _DispatchMonitor.__torch_dispatch__.contract : _DispatchMonitor.__torch_dispatch__.Contract := by
  intro M site ι κ _ _ α name a b result c call
  unfold _DispatchMonitor.__torch_dispatch__ at call
  obtain ⟨la, hla, call⟩ := Prog.mem_bind.1 call
  obtain ⟨lb, hlb, call⟩ := Prog.mem_bind.1 call
  obtain rfl := Prog.mem_pure.1 call
  refine ⟨rfl, fun ev afin bfin => ?_⟩
  have test : Float64Val.le (lit M (-1000)) (M.add_rn la lb) := by
    have h := counted_eq_zero.1 ev
    by_contra hn
    rw [if_neg hn] at h
    exact one_ne_zero h
  have big : ∀ i k, (a i).val ≠ 0 → (b k).val ≠ 0 → (2 : ℝ) ^ (-1003 : ℤ) ≤ |(a i).val * (b k).val| := by
    intro i k hi hk
    obtain ⟨s, hs, s0, sle, som, es⟩ := smallest M a i hi
    obtain ⟨t, ht, t0, tle, tom, et⟩ := smallest M b k hk
    rw [es] at hla
    rw [et] at hlb
    obtain ⟨fa, ea⟩ := hla.1 trivial s0
    obtain ⟨fb, eb⟩ := hlb.1 trivial t0
    change |la.val - Real.logb 2 s| ≤ 1 + (2 : ℝ) ^ (-20 : ℤ) at ea
    change |lb.val - Real.logb 2 t| ≤ 1 + (2 : ℝ) ^ (-20 : ℤ) at eb
    replace ea : |la.val - Real.logb 2 s| ≤ 5 / 4 := ea.trans (by norm_num)
    replace eb : |lb.val - Real.logb 2 t| ≤ 5 / 4 := eb.trans (by norm_num)
    have ra := log_range hs s0 som
    have rb := log_range ht t0 tom
    have ea' := abs_le.1 ea
    have eb' := abs_le.1 eb
    have size : |la.val + lb.val| ≤ (2 : ℝ) ^ (12 : ℤ) := by
      rw [show (2 : ℝ) ^ (12 : ℤ) = 4096 by norm_num, abs_le]
      constructor <;> linarith [ra.1, ra.2, rb.1, rb.2, ea'.1, ea'.2, eb'.1, eb'.2]
    have rsize := abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) size
    have sumfin : (M.add_rn la lb).IsFin := by
      rw [add_rn_finite M fa fb, roundRNVal_isFin_iff]
      exact rsize.trans (two_zpow_le_omegaMax (by norm_num))
    have low : (-1000 : ℝ) ≤ M.rn (la.val + lb.val) := by
      have h1000 : IsFloat64 ((-1000 : ℤ) : ℝ) := isFloat64_int (by norm_num)
      have e1000 : lit M (-1000) = .finite _ h1000 := by
        unfold lit
        rw [show (-1000 : ℝ) = ((-1000 : ℤ) : ℝ) by norm_num]
        exact roundRNVal_eq_self M h1000
      rw [e1000] at test
      obtain ⟨v, hv, ev'⟩ := exists_finite_of_isFin sumfin
      have vv : v = M.rn (la.val + lb.val) := by
        have h := add_rn_val M sumfin
        rw [ev'] at h
        exact h
      rw [ev'] at test
      change ((-1000 : ℤ) : ℝ) ≤ v at test
      rw [vv] at test
      exact_mod_cast test
    -- `-1000.5` is a double, so a sum below it is not rounded up to `-1000`
    have sum : -1000.5 ≤ la.val + lb.val := by
      by_contra hn
      have half : IsFloat64Unbounded (((-2001 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ)) :=
        isFloat64Unbounded_dyadic (by norm_num) (by norm_num)
      have e : ((-2001 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) = -1000.5 := by norm_num
      rw [e] at half
      have h := rn_le_of_le M half (not_le.1 hn).le
      linarith
    have logs : (-1003 : ℝ) ≤ Real.logb 2 (s * t) := by
      rw [Real.logb_mul s0.ne' t0.ne']
      linarith [ea'.1, eb'.1]
    have prod : (2 : ℝ) ^ (-1003 : ℤ) ≤ s * t := by
      have h := (Real.le_logb_iff_rpow_le one_lt_two (mul_pos s0 t0)).1 logs
      rwa [show (-1003 : ℝ) = ((-1003 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] at h
    rw [abs_mul]
    exact prod.trans (mul_le_mul sle tle t0.le (abs_nonneg _))
  refine ⟨big, fun t leaves fin => ?_⟩
  have normal : ∀ p ∈ leafPairs t, p.1.val * p.2.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |p.1.val * p.2.val| := by
    intro p hp
    obtain ⟨i, k, h1, h2⟩ := leaves p hp
    have m1 : |p.1.val| = |(a i).val| := by
      rcases h1 with h | h <;> rw [h]
      rw [val_neg, abs_neg]
    by_cases hz : p.1.val * p.2.val = 0
    · exact Or.inl hz
    right
    have ha : (a i).val ≠ 0 := by
      rw [← abs_ne_zero, ← m1, abs_ne_zero]; exact left_ne_zero_of_mul hz
    have hb : (b k).val ≠ 0 := by rw [← h2]; exact right_ne_zero_of_mul hz
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) ((big i k ha hb).trans_eq ?_)
    rw [abs_mul, abs_mul, m1, h2]
  have bound := sum_of_products_bound M t normal fin
  have nonneg : 0 ≤ t.evalAbs := (abs_nonneg _).trans (abs_evalExact_le t)
  exact bound.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (pow_le_pow_right₀ one_le_one_add_u List.countP_le_length) 1) nonneg)

/-- A call with factors 1 that counts no event exists. -/
example (M : ArithModel) (site : Site) : ∃ c ∈ _DispatchMonitor.__torch_dispatch__ M site "mm"
    (fun _ : Fin 1 => float64One) (fun _ : Fin 1 => float64One) (), c.events = 0 := by
  have s : smallestNonzero M (fun _ : Fin 1 => |float64One.val|) = float64One := by
    obtain ⟨s, hs, -, -, -, e⟩ := smallest M (fun _ : Fin 1 => float64One) 0 (by rw [val_float64One]; exact one_ne_zero)
    rcases smallestNonzero_cases M (fun _ : Fin 1 => |float64One.val|) (fun _ => abs_nonneg _) with
      ⟨z, -⟩ | ⟨i, -, -, e'⟩
    · have h := z 0
      rw [val_float64One, abs_one] at h
      exact absurd h one_ne_zero
    · rw [e', val_float64One, abs_one]
      exact roundRNVal_eq_self M isFloat64_one
  have l : float64Zero ∈ torch_log2 float64One := by
    refine ⟨fun _ _ => ⟨isFin_float64Zero, ?_⟩, fun h => ?_⟩
    · rw [val_float64One, val_float64Zero, Real.logb_one]; norm_num
    · have k := isFin_float64One
      rw [h] at k
      exact k.elim
  have t : Float64Val.le (lit M (-1000)) (M.add_rn float64Zero float64Zero) := by
    have h1000 : IsFloat64 ((-1000 : ℤ) : ℝ) := isFloat64_int (by norm_num)
    have e1000 : lit M (-1000) = .finite _ h1000 := by
      unfold lit
      rw [show (-1000 : ℝ) = ((-1000 : ℤ) : ℝ) by norm_num]
      exact roundRNVal_eq_self M h1000
    rw [add_rn_zero_zero, e1000]
    change ((-1000 : ℤ) : ℝ) ≤ 0
    norm_num
  refine ⟨{ result := (), events := 0 }, ?_, rfl⟩
  unfold _DispatchMonitor.__torch_dispatch__
  simp only [s]
  refine Prog.mem_bind.2 ⟨_, l, Prog.mem_bind.2 ⟨_, l, Prog.mem_pure.2 ?_⟩⟩
  rw [if_pos t, counted_eq_zero.2 rfl]

/-- A result of `log2` exists for every number. -/
theorem torch_log2.exists_result (x : Float64Val) : ∃ r, r ∈ torch_log2 x := by
  by_cases h : x.IsFin ∧ 0 < x.val
  · obtain ⟨f, p⟩ := h
    have range := log_range (isFloat64_val f) p ((le_abs_self _).trans (abs_val_le_omegaMax f))
    have n : |⌊Real.logb 2 x.val⌋| ≤ 2 ^ 53 - 1 := by
      have l : (-1074 : ℤ) ≤ ⌊Real.logb 2 x.val⌋ := Int.le_floor.2 (by exact_mod_cast range.1)
      have r : ⌊Real.logb 2 x.val⌋ ≤ (1024 : ℤ) := by
        exact_mod_cast (Int.floor_le (Real.logb 2 x.val)).trans range.2
      rw [abs_le]
      constructor <;> omega
    refine ⟨.finite _ (isFloat64_int n), fun _ _ => ⟨trivial, ?_⟩, fun e => ?_⟩
    · refine le_trans ?_ (show (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-20 : ℤ) by norm_num)
      change |((⌊Real.logb 2 x.val⌋ : ℤ) : ℝ) - Real.logb 2 x.val| ≤ 1
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (Real.logb 2 x.val), Int.lt_floor_add_one (Real.logb 2 x.val)]
    · rw [e] at f; exact f.elim
  · exact ⟨.posInf, fun f p => absurd ⟨f, p⟩ h, fun _ => rfl⟩

/-- A call on matrix products has a result, for all factors. -/
theorem _DispatchMonitor.__torch_dispatch__.exists_result (M : ArithModel) (site : Site) {ι κ : Type} [Fintype ι]
    [Fintype κ] {α : Type} (name : String) (a : ι → Float64Val) (b : κ → Float64Val) (result : α) :
    ∃ c, c ∈ _DispatchMonitor.__torch_dispatch__ M site name a b result := by
  unfold _DispatchMonitor.__torch_dispatch__
  exact Prog.exists_bind (torch_log2.exists_result _) fun _ _ =>
    Prog.exists_bind (torch_log2.exists_result _) fun _ _ => Prog.exists_pure _

/-! ## `_exact_value_nonzero`, lines 410-423 -/

/-- The eleven names of `_PRODUCT_LIKE`. -/
inductive Name | abs | asin | asinh | div | exp | hypot | log1p | mul | pow | reciprocal | sin

/-- The names with two operands. -/
def Name.binary : Name → Prop
  | .mul | .div | .pow | .hypot => True
  | _ => False

/-- `a != 0` for one entry: one part is not 0; "not a number" counts as not 0. A real entry has the second part 0. -/
def _nonzero (z : ComplexF) : Prop := Ne0 z.1 ∨ Ne0 z.2

/-- `isfinite` for one entry. Whole numbers and truth values are finite entries. -/
def _finite (z : ComplexF) : Prop := z.IsFin

/-- `_exact_value_nonzero`, lines 410-423, for one entry. `a` and `b` are the first two operands. -/
def _exact_value_nonzero (name : Name) (a b : ComplexF) : Prop :=
  match name with
  | .exp | .reciprocal => _finite a
  | .mul => _nonzero a ∧ _nonzero b
  | .div => _nonzero a ∧ _finite b
  | .pow => _nonzero a ∧ _finite a ∧ _finite b
  | .hypot => _nonzero a ∨ _nonzero b
  | _ => _nonzero a

/-- "`X` is the exact value of the operation on `a` and `b`, and it is defined". For `asin`, `asinh`, `log1p` this
says of `X` only what the principal value satisfies. -/
def IsValue : Name → ℂ → ℂ → ℂ → Prop
  | .mul, a, b, X => X = a * b
  | .div, a, b, X => b ≠ 0 ∧ X = a / b
  | .pow, a, b, X => (a = 0 → b = 0 ∨ 0 < b.re) ∧ X = a ^ b
  | .exp, a, _, X => X = Complex.exp a
  | .reciprocal, a, _, X => a ≠ 0 ∧ X = a⁻¹
  | .hypot, a, b, X => a.im = 0 ∧ b.im = 0 ∧ X = (Real.sqrt (a.re ^ 2 + b.re ^ 2) : ℂ)
  | .abs, a, _, X => X = (‖a‖ : ℂ)
  | .asin, a, _, X => Complex.sin X = a ∧ (a = 0 → X = 0)
  | .asinh, a, _, X => Complex.sinh X = a ∧ (a = 0 → X = 0)
  | .log1p, a, _, X => Complex.exp X = 1 + a ∧ (a = 0 → X = 0)
  | .sin, a, _, X => X = Complex.sin a

/-- For finite operands: "yes" gives that the exact value (where defined) is not 0; "no" gives that it is 0, or is
the power `0^0 = 1`. -/
def _exact_value_nonzero.Contract : Prop :=
  ∀ (name : Name) (a b : ComplexF), a.IsFin → (name.binary → b.IsFin) → ∀ X : ℂ, IsValue name a.val b.val X →
    (_exact_value_nonzero name a b → X ≠ 0) ∧
    (¬ _exact_value_nonzero name a b → X = 0 ∨ (name = .pow ∧ X = 1 ∧ a.val = 0 ∧ b.val = 0))

private lemma nonzero_iff {z : ComplexF} (h : z.IsFin) : _nonzero z ↔ z.val ≠ 0 := by
  have e : z.val = 0 ↔ z.1.val = 0 ∧ z.2.val = 0 := by rw [Complex.ext_iff]; rfl
  unfold _nonzero Ne0
  rw [Ne, e]
  simp only [h.1, h.2, true_and]
  tauto

/-- `sin` of a double that is not 0 is not 0, since `π` is irrational. -/
private lemma sin_ne_zero {z : ComplexF} (h : z.IsFin) (ne : z.val ≠ 0) : Complex.sin z.val ≠ 0 := by
  intro zero
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 zero
  have k0 : k ≠ 0 := fun k0 => ne (by rw [hk, k0]; simp)
  have re : z.1.val = k * Real.pi := by
    have h' := congrArg Complex.re hk
    simpa [ComplexF.val] using h'
  obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val h.1)
  refine irrational_pi ⟨(n : ℚ) * ((2 : ℚ) ^ 1074)⁻¹ / k, ?_⟩
  have eta : etaMin = ((2 : ℝ) ^ 1074)⁻¹ := by rw [etaMin_eq, zpow_neg]; norm_cast
  push_cast
  rw [← eta, ← hn, re, mul_div_cancel_left₀]
  exact_mod_cast k0

theorem _exact_value_nonzero.contract : _exact_value_nonzero.Contract := by
  intro name a b ha hb X value
  cases name with
  | abs =>
    change X = (‖a.val‖ : ℂ) at value
    simp only [_exact_value_nonzero, nonzero_iff ha, not_not]
    exact ⟨fun h => by rw [value]; exact_mod_cast norm_ne_zero_iff.2 h, fun h => Or.inl (by rw [value, h]; simp)⟩
  | asin =>
    simp only [_exact_value_nonzero, nonzero_iff ha, not_not]
    exact ⟨fun h hX => h (by rw [← value.1, hX, Complex.sin_zero]), fun h => Or.inl (value.2 h)⟩
  | asinh =>
    simp only [_exact_value_nonzero, nonzero_iff ha, not_not]
    exact ⟨fun h hX => h (by rw [← value.1, hX, Complex.sinh_zero]), fun h => Or.inl (value.2 h)⟩
  | log1p =>
    simp only [_exact_value_nonzero, nonzero_iff ha, not_not]
    refine ⟨fun h hX => h ?_, fun h => Or.inl (value.2 h)⟩
    have e := value.1
    rw [hX, Complex.exp_zero] at e
    linear_combination -e
  | sin =>
    change X = Complex.sin a.val at value
    simp only [_exact_value_nonzero, nonzero_iff ha, not_not]
    exact ⟨fun h => value ▸ sin_ne_zero ha h, fun h => Or.inl (by rw [value, h, Complex.sin_zero])⟩
  | exp =>
    change X = Complex.exp a.val at value
    exact ⟨fun _ => value ▸ Complex.exp_ne_zero _, fun h => absurd ha h⟩
  | reciprocal =>
    exact ⟨fun _ => value.2 ▸ inv_ne_zero value.1, fun h => absurd ha h⟩
  | mul =>
    have fb : b.IsFin := hb trivial
    change X = a.val * b.val at value
    simp only [_exact_value_nonzero, nonzero_iff ha, nonzero_iff fb]
    refine ⟨fun h => value ▸ mul_ne_zero h.1 h.2, fun h => Or.inl ?_⟩
    rcases not_and_or.1 h with h | h <;> rw [value, not_not.1 h]
    · exact zero_mul _
    · exact mul_zero _
  | div =>
    have fb : b.IsFin := hb trivial
    simp only [_exact_value_nonzero, nonzero_iff ha, _finite]
    refine ⟨fun h => value.2 ▸ div_ne_zero h.1 value.1, fun h => Or.inl ?_⟩
    have a0 : a.val = 0 := by
      by_contra hn; exact h ⟨hn, fb⟩
    rw [value.2, a0, zero_div]
  | pow =>
    have fb : b.IsFin := hb trivial
    simp only [_exact_value_nonzero, nonzero_iff ha, _finite]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [value.2]; exact Complex.cpow_ne_zero_iff.2 (Or.inl h.1)
    have a0 : a.val = 0 := by
      by_contra hn; exact h ⟨hn, ha, fb⟩
    by_cases b0 : b.val = 0
    · exact Or.inr ⟨trivial, by rw [value.2, b0, Complex.cpow_zero], a0, b0⟩
    · exact Or.inl (by rw [value.2, a0, Complex.zero_cpow b0])
  | hypot =>
    have fb : b.IsFin := hb trivial
    obtain ⟨ia, ib, value⟩ := value
    have za : a.val = 0 ↔ a.val.re = 0 := by rw [Complex.ext_iff]; simp [ia]
    have zb : b.val = 0 ↔ b.val.re = 0 := by rw [Complex.ext_iff]; simp [ib]
    simp only [_exact_value_nonzero, nonzero_iff ha, nonzero_iff fb]
    refine ⟨fun h => ?_, fun h => Or.inl ?_⟩
    · have pos : 0 < a.val.re ^ 2 + b.val.re ^ 2 := by
        rcases h with h | h
        · have := sq_pos_of_ne_zero (mt za.2 h); positivity
        · have := sq_pos_of_ne_zero (mt zb.2 h); positivity
      rw [value]
      exact_mod_cast (Real.sqrt_pos.2 pos).ne'
    · obtain ⟨h1, h2⟩ := not_or.1 h
      rw [value, za.1 (not_not.1 h1), zb.1 (not_not.1 h2)]
      simp

/-- The assumptions can hold: the product `1 * 1`, with the answer "yes". -/
example : ComplexF.IsFin (float64One, float64Zero) ∧ IsValue .mul (ComplexF.val (float64One, float64Zero))
    (ComplexF.val (float64One, float64Zero)) 1 ∧
    _exact_value_nonzero .mul (float64One, float64Zero) (float64One, float64Zero) := by
  have f : ComplexF.IsFin (float64One, float64Zero) := ⟨isFin_float64One, isFin_float64Zero⟩
  have v : ComplexF.val (float64One, float64Zero) = 1 := by
    rw [Complex.ext_iff]; simp [ComplexF.val, val_float64One, val_float64Zero]
  refine ⟨f, ?_, ?_⟩
  · rw [v]; change (1 : ℂ) = 1 * 1; simp
  · have h := (nonzero_iff f).2 (by rw [v]; exact one_ne_zero)
    exact ⟨h, h⟩

/-! ## `_product_like`, the test of line 440 -/

open Classical in
/-- Lines 427-428 and 435-441. `isComplex` is `args[0].is_complex()`: the modulus of a REAL array is returned at once
and is not looked at. `out` is what the operation gave, `modulus i` is `out.abs()` as the card forms it, `a`, `b` are the
operands (read before an in-place operation). One mark: "some entry has `out.abs() < TINY` and the answer yes". The
result is handed back unchanged. -/
noncomputable def _product_like (site : Site) (name : Name) (label : String) (isComplex : Bool) {ι : Type}
    (out : ι → ComplexF) (modulus : ι → Float64Val) (a b : ι → ComplexF) : Watched (ι → ComplexF) :=
  { result := out
    events := counted label site
      (if ¬ (name = .abs ∧ isComplex = false) ∧ ∃ i, Tiny (modulus i) ∧ _exact_value_nonzero name (a i) (b i)
        then 1 else 0) }

/-- What is assumed of the library for a real result `X'` with the exact value `X` (page, `_product_like`, second
assumption). -/
def LibraryBound (k X X' : ℝ) : Prop :=
  (X = 0 → X' = 0) ∧ ((2 : ℝ) ^ (-1022 : ℤ) ≤ |X| → |X' - X| ≤ k * u * |X|) ∧
  (0 < |X| → |X| < (2 : ℝ) ^ (-1022 : ℤ) → |X'| < tiny)

/-- The modulus `m` that the card forms of a complex number of modulus `r` (`Assumptions.md`, section 8, L1:
`hypot`, relative error `5 u + 4 u^2`). -/
def ModulusBound (m r : ℝ) : Prop :=
  ((2 : ℝ) ^ (-1022 : ℤ) ≤ r → |m - r| ≤ (5 * u + 4 * u ^ 2) * r) ∧ (r < (2 : ℝ) ^ (-1022 : ℤ) → |m - r| ≤ 3 * etaMin)

/-- With no event:
(1) a real result (also the modulus of a complex number, not the modulus of a real one), library error `k u`, `k <= 8`: the exact value and the
result are both 0, or `|X| > 2^-1001` and the error is relative;
(2) a product of two complex numbers with finite result: both 0, or `|X| >= 2^-1001` and `|X' - X| <= 3 u |X|`.
In (2) the modulus of a huge result may overflow: asked is only that a modulus that is not finite belongs to a result
of modulus at least 1. -/
def _product_like.Contract : Prop :=
  ∀ (site : Site) (name : Name) (label : String) (isComplex : Bool) (ι : Type) (out : ι → ComplexF)
    (modulus : ι → Float64Val) (a b : ι → ComplexF),
    let c := _product_like site name label isComplex out modulus a b
    c.result = out ∧
    (c.events = 0 ↔ (name = .abs ∧ isComplex = false) ∨
      ∀ i, ¬ (Tiny (modulus i) ∧ _exact_value_nonzero name (a i) (b i))) ∧
    (c.events = 0 → (name = .abs → isComplex = true) → ∀ (i : ι) (k x : ℝ), 0 ≤ k → k ≤ 8 → (a i).IsFin → (name.binary → (b i).IsFin) →
      IsValue name (a i).val (b i).val (x : ℂ) → (out i).1.IsFin → modulus i = (out i).1.abs →
      LibraryBound k x (out i).1.val →
      (x = 0 ∧ (out i).1.val = 0) ∨ ((2 : ℝ) ^ (-1001 : ℤ) < |x| ∧ |(out i).1.val - x| ≤ k * u * |x|)) ∧
    (c.events = 0 → ∀ (M : ArithModel) (i : ι), name = .mul → (a i).IsFin → (b i).IsFin → (out i).IsFin →
      IsMatmulComplexResult M (fun _ : Fin 1 => a i) (fun _ => b i) (out i) →
      ((modulus i).IsFin ∨ 1 ≤ ‖(out i).val‖) → ((modulus i).IsFin → ModulusBound (modulus i).val ‖(out i).val‖) →
      ((a i).val * (b i).val = 0 ∧ (out i).val = 0) ∨
      ((2 : ℝ) ^ (-1001 : ℤ) ≤ ‖(a i).val * (b i).val‖ ∧
        ‖(out i).val - (a i).val * (b i).val‖ ≤ 3 * u * ‖(a i).val * (b i).val‖))

/-- Two rounded products and their sum, in either order, fused or not. -/
private lemma two_leaves (M : ArithModel) (t : DotTree) {p q : Float64Val × Float64Val}
    (perm : (leafPairs t).Perm [p, q]) (fin : (t.evalRN M).IsFin) :
    |(t.evalRN M).val - (p.1.val * p.2.val + q.1.val * q.2.val)| ≤
      (1 + u) * (u * (|p.1.val * p.2.val| + |q.1.val * q.2.val|) + etaMin) +
        u * |p.1.val * p.2.val + q.1.val * q.2.val| := by
  have pos : ∀ t : DotTree, 0 < (leafPairs t).length := by
    intro t; induction t with
    | prod => simp [leafPairs]
    | add _ _ h _ => simp [leafPairs]; omega
    | fma => simp [leafPairs]
  have len := perm.length_eq
  -- the sum of the exact products, whatever the order of the leaves
  have ex : ((leafPairs t).map fun s => s.1.val * s.2.val).sum = p.1.val * p.2.val + q.1.val * q.2.val := by
    rw [(perm.map _).sum_eq]; simp
  have ab : ((leafPairs t).map fun s => |s.1.val * s.2.val|).sum =
      |p.1.val * p.2.val| + |q.1.val * q.2.val| := by
    rw [(perm.map _).sum_eq]; simp
  have uu := u_nonneg
  have eta := etaMin_nonneg
  cases t with
  | prod => simp [leafPairs] at len
  | add t1 t2 =>
    have l1 := pos t1
    have l2 := pos t2
    simp only [leafPairs, List.length_append, List.length_cons, List.length_nil] at len
    cases t1 with
    | add s1 s2 => have := pos s1; have := pos s2; simp only [leafPairs, List.length_append, List.length_cons, List.length_nil] at len l1; omega
    | fma x y s => have := pos s; simp only [leafPairs, List.length_append, List.length_cons, List.length_nil] at len; omega
    | prod x y =>
      cases t2 with
      | add s1 s2 => have := pos s1; have := pos s2; simp only [leafPairs, List.length_append, List.length_cons, List.length_nil] at len l2; omega
      | fma v w s => have := pos s; simp only [leafPairs, List.length_append, List.length_cons, List.length_nil] at len; omega
      | prod v w =>
        simp only [leafPairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero] at ex ab
        have fin' : (M.add_rn (M.mul_rn x y) (M.mul_rn v w)).IsFin := fin
        obtain ⟨f1, f2⟩ := add_rn_isFin_args M fin'
        have e : ((DotTree.add (.prod x y) (.prod v w)).evalRN M).val =
            M.rn ((M.mul_rn x y).val + (M.mul_rn v w).val) := add_rn_val M fin'
        have e1 : (M.mul_rn x y).val = M.rn (x.val * y.val) := mul_rn_val M f1
        have e2 : (M.mul_rn v w).val = M.rn (v.val * w.val) := mul_rn_val M f2
        have h1 := abs_rn_sub_le M (x.val * y.val)
        have h2 := abs_rn_sub_le M (v.val * w.val)
        have h3 := rn_add_err M (isFloat64Unbounded_val f1) (isFloat64Unbounded_val f2)
        rw [e1] at h3 e
        rw [e2] at h3 e
        rw [e, ← ex, ← ab]
        set P := M.rn (x.val * y.val)
        set Q := M.rn (v.val * w.val)
        set X := x.val * y.val + v.val * w.val with hX
        set D := u * (|x.val * y.val| + |v.val * w.val|) + etaMin with hD
        have d : |P + Q - X| ≤ D := by
          have h : P + Q - X = (P - x.val * y.val) + (Q - v.val * w.val) := by rw [hX]; ring
          rw [h, hD]
          exact (abs_add_le _ _).trans (by linarith)
        have s : |P + Q| ≤ |X| + D := by
          have := abs_sub_abs_le_abs_sub (P + Q) X
          linarith
        have tri := abs_sub_le (M.rn (P + Q)) (P + Q) X
        have := mul_le_mul_of_nonneg_left s uu
        linarith
  | fma x y s =>
    cases s with
    | add s1 s2 => have := pos s1; have := pos s2; simp only [leafPairs, List.length_append, List.length_cons, List.length_nil] at len; omega
    | fma v w s => have := pos s; simp only [leafPairs, List.length_append, List.length_cons, List.length_nil] at len; omega
    | prod v w =>
      simp only [leafPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ex ab
      have fin' : (M.fma_rn x y (M.mul_rn v w)).IsFin := fin
      obtain ⟨-, -, f2⟩ := fma_rn_isFin_args M fin'
      have e : ((DotTree.fma x y (.prod v w)).evalRN M).val =
          M.rn (x.val * y.val + (M.mul_rn v w).val) := fma_rn_val M fin'
      have e2 : (M.mul_rn v w).val = M.rn (v.val * w.val) := mul_rn_val M f2
      have h2 := abs_rn_sub_le M (v.val * w.val)
      rw [e2] at e
      have h3 := abs_rn_sub_le M (x.val * y.val + M.rn (v.val * w.val))
      rw [e, ← ex, ← ab]
      set Q := M.rn (v.val * w.val)
      set X := x.val * y.val + v.val * w.val with hX
      have d : |x.val * y.val + Q - X| ≤ u * |v.val * w.val| + etaMin / 2 := by
        have h : x.val * y.val + Q - X = Q - v.val * w.val := by rw [hX]; ring
        rwa [h]
      have s : |x.val * y.val + Q| ≤ |X| + (u * |v.val * w.val| + etaMin / 2) := by
        have := abs_sub_abs_le_abs_sub (x.val * y.val + Q) X
        linarith
      have tri := abs_sub_le (M.rn (x.val * y.val + Q)) (x.val * y.val + Q) X
      have := mul_le_mul_of_nonneg_left s uu
      have : 0 ≤ u * |x.val * y.val| := mul_nonneg uu (abs_nonneg _)
      have : 0 ≤ u * (u * |x.val * y.val|) := mul_nonneg uu this
      have : 0 ≤ u * etaMin := mul_nonneg uu eta
      linarith

private lemma norm_mono {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : ‖(⟨a, b⟩ : ℂ)‖ ≤ ‖(⟨c, d⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_mk]
  refine Real.sqrt_le_sqrt ?_
  have c0 : 0 ≤ c := (abs_nonneg _).trans ha
  have d0 : 0 ≤ d := (abs_nonneg _).trans hb
  have h1 := mul_le_mul ha ha (abs_nonneg _) c0
  have h2 := mul_le_mul hb hb (abs_nonneg _) d0
  rw [abs_mul_abs_self] at h1 h2
  linarith

/-- `(|ac|+|bd|)^2 + (|ad|+|bc|)^2 <= 2 |z|^2 |w|^2`. -/
private lemma four (z w : ℂ) : ‖(⟨|z.re * w.re| + |(-z.im) * w.im|, |z.re * w.im| + |z.im * w.re|⟩ : ℂ)‖ ≤
    1415 / 1000 * ‖z * w‖ := by
  have sq : ∀ x y : ℝ, ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [sq, mul_pow, norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [abs_mul, abs_neg]
  rw [← abs_mul_abs_self z.re, ← abs_mul_abs_self z.im, ← abs_mul_abs_self w.re, ← abs_mul_abs_self w.im]
  have h1 := two_mul_le_add_sq |z.re| |z.im|
  have h2 := two_mul_le_add_sq |w.re| |w.im|
  have a0 : 0 ≤ |z.re| := abs_nonneg _
  have b0 : 0 ≤ |z.im| := abs_nonneg _
  have c0 : 0 ≤ |w.re| := abs_nonneg _
  have d0 : 0 ≤ |w.im| := abs_nonneg _
  generalize |z.re| = a at *
  generalize |z.im| = b at *
  generalize |w.re| = c at *
  generalize |w.im| = d at *
  have key : (2 * a * b) * (2 * c * d) ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) :=
    mul_le_mul h1 h2 (mul_nonneg (mul_nonneg zero_le_two c0) d0) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have pos : 0 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) :=
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith

theorem _product_like.contract : _product_like.Contract := by
  intro site name label isComplex ι out modulus a b c
  have hc : c = _product_like site name label isComplex out modulus a b := rfl
  have events : c.events = 0 ↔ (name = .abs ∧ isComplex = false) ∨
      ∀ i, ¬ (Tiny (modulus i) ∧ _exact_value_nonzero name (a i) (b i)) := by
    classical
    rw [hc, _product_like]
    change counted label site _ = 0 ↔ _
    rw [counted_eq_zero, ← not_exists]
    by_cases h : ¬ (name = .abs ∧ isComplex = false) ∧ ∃ i, Tiny (modulus i) ∧ _exact_value_nonzero name (a i) (b i)
    · rw [if_pos h]; exact ⟨fun k => absurd k one_ne_zero, fun k => (k.elim h.1 fun n => n h.2).elim⟩
    · rw [if_neg h]; exact ⟨fun _ => (not_and_or.1 h).imp not_not.1 id, fun _ => rfl⟩
  have tiny_val : tiny = (2 : ℝ) ^ (-1000 : ℤ) := rfl
  refine ⟨rfl, events, ?_, ?_⟩
  · intro ev real i k x k0 k8 fa fb value fo em lib
    have no : ¬ (Tiny (modulus i) ∧ _exact_value_nonzero name (a i) (b i)) := by
      rcases events.1 ev with h | h
      · exact absurd ((real h.1).symm.trans h.2) Bool.noConfusion
      · exact h i
    have facts := _exact_value_nonzero.contract name (a i) (b i) fa fb (x : ℂ) value
    have mfin : (modulus i).IsFin := by rw [em, isFin_abs_iff]; exact fo
    have mval : (modulus i).val = |(out i).1.val| := by rw [em, val_abs]
    -- the answer "yes" gives a result that is not tiny
    have notTiny : _exact_value_nonzero name (a i) (b i) → tiny ≤ |(out i).1.val| := by
      intro yes
      by_contra lt
      exact no ⟨⟨mfin, by rw [mval, abs_abs]; exact not_le.1 lt⟩, yes⟩
    by_cases x0 : x = 0
    · exact Or.inl ⟨x0, lib.1 x0⟩
    right
    have xpos : 0 < |x| := abs_pos.2 x0
    have xC : (x : ℂ) ≠ 0 := by exact_mod_cast x0
    have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x| := by
      by_contra lt
      push Not at lt
      have yes : _exact_value_nonzero name (a i) (b i) := by
        by_contra n
        rcases facts.2 n with h | ⟨-, h, -⟩
        · exact xC h
        · have x1 : x = 1 := by exact_mod_cast h
          rw [x1, abs_one] at lt
          exact absurd lt (not_lt.2 (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)))
      exact absurd (lib.2.2 xpos lt) (not_lt.2 (notTiny yes))
    have err := lib.2.1 big
    refine ⟨?_, err⟩
    have half : (2 : ℝ) ^ (-1001 : ℤ) = tiny / 2 := by
      rw [tiny_val, show (-1001 : ℤ) = -1000 - 1 by norm_num, zpow_sub_one₀ two_ne_zero]; ring
    by_cases yes : _exact_value_nonzero name (a i) (b i)
    · have h := notTiny yes
      have tri := abs_sub_abs_le_abs_sub (out i).1.val x
      have ku : k * u ≤ 1 / 2 := by
        have := mul_le_mul k8 u_le u_nonneg (by norm_num : (0 : ℝ) ≤ 8)
        linarith [show (8 : ℝ) * (1 / 10 ^ 15) ≤ 1 / 2 by norm_num]
      have := mul_le_mul_of_nonneg_right ku xpos.le
      rw [half]
      have := tiny_pos
      linarith
    · rcases facts.2 yes with h | ⟨-, h, -⟩
      · exact absurd h xC
      · have x1 : x = 1 := by exact_mod_cast h
        rw [x1, abs_one]
        exact zpow_lt_one_of_neg₀ one_lt_two (by norm_num)
  · intro ev M i hn fa fb fo prod mhuge mb'
    have no : ¬ (Tiny (modulus i) ∧ _exact_value_nonzero name (a i) (b i)) := by
      rcases events.1 ev with h | h
      · rw [hn] at h; cases h.1
      · exact h i
    obtain ⟨⟨tRe, pRe, eRe⟩, ⟨tIm, pIm, eIm⟩⟩ := prod
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append] at pRe pIm
    set z := (a i).val with hz
    set w := (b i).val with hw
    set X := z * w with hX
    set X' := (out i).val with hX'
    by_cases X0 : X = 0
    · left
      refine ⟨X0, ?_⟩
      have parts : z = 0 ∨ w = 0 := mul_eq_zero.1 X0
      have zz : ∀ {y : ComplexF}, y.val = 0 → y.1.val = 0 ∧ y.2.val = 0 := fun h => by
        rw [Complex.ext_iff] at h; exact h
      have allZero : ∀ t : DotTree, (∀ s ∈ leafPairs t, s.1.IsFin ∧ s.2.IsFin ∧ s.1.val * s.2.val = 0) →
          (t.evalRN M).val = 0 := fun t h => (evalRN_of_zero_products M t h).2
      have re : (out i).1.val = 0 := by
        rw [eRe]
        refine allZero _ fun s hs => ?_
        have h := pRe.mem_iff.1 hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact ⟨fa.1, fb.1, by rcases parts with h | h <;> simp [(zz h).1]⟩
        · exact ⟨isFin_neg_iff.2 fa.2, fb.2, by rcases parts with h | h <;> simp [(zz h).2, val_neg]⟩
      have im : (out i).2.val = 0 := by
        rw [eIm]
        refine allZero _ fun s hs => ?_
        have h := pIm.mem_iff.1 hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact ⟨fa.1, fb.2, by rcases parts with h | h <;> simp [(zz h).1, (zz h).2]⟩
        · exact ⟨fa.2, fb.1, by rcases parts with h | h <;> simp [(zz h).1, (zz h).2]⟩
      rw [hX', Complex.ext_iff]
      exact ⟨re, im⟩
    right
    have z0 : z ≠ 0 := left_ne_zero_of_mul X0
    have w0 : w ≠ 0 := right_ne_zero_of_mul X0
    have hre := two_leaves M tRe pRe (eRe ▸ fo.1)
    have him := two_leaves M tIm pIm (eIm ▸ fo.2)
    dsimp only at hre him
    rw [← eRe, val_neg] at hre
    rw [← eIm] at him
    have Xre : X.re = (a i).1.val * (b i).1.val + -(a i).2.val * (b i).2.val := by
      rw [hX, Complex.mul_re]; change _ - (a i).2.val * (b i).2.val = _; rw [neg_mul, ← sub_eq_add_neg]; rfl
    have Xim : X.im = (a i).1.val * (b i).2.val + (a i).2.val * (b i).1.val := by
      rw [hX, Complex.mul_im]; rfl
    rw [← Xre] at hre
    rw [← Xim] at him
    have uu := u_nonneg
    have ule := u_le
    have eta := etaMin_nonneg
    set α := |(a i).1.val * (b i).1.val| + |-(a i).2.val * (b i).2.val| with hα
    set β := |(a i).1.val * (b i).2.val| + |(a i).2.val * (b i).1.val| with hβ
    -- the error of the two parts as one complex number
    have dist : ‖X' - X‖ ≤ (1 + u) * u * (1415 / 1000 * ‖X‖) + 2 * ((1 + u) * etaMin) + u * ‖X‖ := by
      have mono : ‖X' - X‖ ≤ ‖(⟨(1 + u) * (u * α + etaMin) + u * |X.re|,
          (1 + u) * (u * β + etaMin) + u * |X.im|⟩ : ℂ)‖ := by
        have e : X' - X = ⟨(out i).1.val - X.re, (out i).2.val - X.im⟩ := by
          rw [Complex.ext_iff]; exact ⟨rfl, rfl⟩
        rw [e]; exact norm_mono hre him
      have split : (⟨(1 + u) * (u * α + etaMin) + u * |X.re|, (1 + u) * (u * β + etaMin) + u * |X.im|⟩ : ℂ) =
          (((1 + u) * u : ℝ) : ℂ) * ⟨α, β⟩ + (((1 + u) * etaMin : ℝ) : ℂ) * ⟨1, 1⟩ +
            ((u : ℝ) : ℂ) * ⟨|X.re|, |X.im|⟩ := by
        rw [Complex.ext_iff]
        constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul] <;> ring
      rw [split] at mono
      refine mono.trans ((norm_add₃_le).trans ?_)
      have n1 : 0 ≤ (1 + u) * u := mul_nonneg one_add_u_pos.le uu
      have n2 : 0 ≤ (1 + u) * etaMin := mul_nonneg one_add_u_pos.le eta
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg n1, Complex.norm_of_nonneg n2,
        Complex.norm_of_nonneg uu]
      have h1 : ‖(⟨α, β⟩ : ℂ)‖ ≤ 1415 / 1000 * ‖X‖ := four z w
      have h2 : ‖(⟨1, 1⟩ : ℂ)‖ ≤ 2 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        norm_num
      have h3 : ‖(⟨|X.re|, |X.im|⟩ : ℂ)‖ = ‖X‖ := by
        rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, abs_mul_abs_self, abs_mul_abs_self,
          Complex.normSq_apply]
      have c1 := mul_le_mul_of_nonneg_left h1 n1
      have c2 := mul_le_mul_of_nonneg_left h2 n2
      rw [h3]
      linarith
    have coef : (1 + u) * u * (1415 / 1000 * ‖X‖) + u * ‖X‖ ≤ 2.5 * u * ‖X‖ := by
      have h : (1 + u) * (1415 / 1000) + 1 ≤ 2.5 := by
        have : u ≤ 1 / 100 := ule.trans (by norm_num)
        nlinarith
      have := mul_le_mul_of_nonneg_right h (mul_nonneg uu (norm_nonneg X))
      nlinarith
    have eta2 : 2 * ((1 + u) * etaMin) ≤ 3 * etaMin := by
      have : u ≤ 1 / 2 := ule.trans (by norm_num)
      nlinarith
    have yes : _exact_value_nonzero name (a i) (b i) := by
      rw [hn]
      exact ⟨(nonzero_iff fa).2 z0, (nonzero_iff fb).2 w0⟩
    have big : (2 : ℝ) ^ (-1001 : ℤ) ≤ ‖X‖ := by
      by_contra lt
      push Not at lt
      by_cases mfin : (modulus i).IsFin
      swap
      · have huge : 1 ≤ ‖X'‖ := mhuge.resolve_left mfin
        have tri := norm_le_insert' X' X
        have h25 : 2.5 * u * ‖X‖ ≤ ‖X‖ / 100 := by
          have h : 2.5 * u ≤ 1 / 100 := (mul_le_mul_of_nonneg_left ule (by norm_num)).trans (by norm_num)
          have := mul_le_mul_of_nonneg_right h (norm_nonneg X)
          linarith
        have small1 : ‖X‖ ≤ 1 / 4 :=
          lt.le.trans ((zpow_le_zpow_right₀ one_le_two (show (-1001 : ℤ) ≤ -2 by norm_num)).trans
            (by norm_num [zpow_neg]))
        have e3 : 3 * etaMin ≤ 1 / 4 := by
          have h : etaMin ≤ 1 / 16 := by
            rw [etaMin_eq]
            exact (zpow_le_zpow_right₀ one_le_two (show (-1074 : ℤ) ≤ -4 by norm_num)).trans (by norm_num [zpow_neg])
          linarith only [h]
        linarith
      have mb := mb' mfin
      refine no ⟨⟨mfin, ?_⟩, yes⟩
      have half : (2 : ℝ) ^ (-1001 : ℤ) = tiny / 2 := by
        rw [tiny_val, show (-1001 : ℤ) = -1000 - 1 by norm_num, zpow_sub_one₀ two_ne_zero]; ring
      have small : 3 * etaMin ≤ tiny / 100 := by
        have h : (2 : ℝ) ^ (-1000 : ℤ) = 2 ^ (74 : ℤ) * etaMin := by
          rw [etaMin_eq, ← zpow_add₀ two_ne_zero]; norm_num
        rw [tiny_val, h]
        have : (300 : ℝ) ≤ 2 ^ (74 : ℤ) := by norm_num
        nlinarith
      have X'n : ‖X'‖ ≤ tiny * (51 / 100) + 3 * etaMin := by
        have tri := norm_le_insert' X' X
        have h25 : 2.5 * u * ‖X‖ ≤ ‖X‖ / 100 := by
          have h : 2.5 * u ≤ 1 / 100 := (mul_le_mul_of_nonneg_left ule (by norm_num)).trans (by norm_num)
          have := mul_le_mul_of_nonneg_right h (norm_nonneg X)
          linarith
        rw [half] at lt
        linarith
      have mval : (modulus i).val ≤ ‖X'‖ * (101 / 100) + 3 * etaMin := by
        rcases lt_or_ge ‖X'‖ ((2 : ℝ) ^ (-1022 : ℤ)) with h | h
        · have := (abs_le.1 (mb.2 h)).2
          have := norm_nonneg X'
          linarith
        · have h' := (abs_le.1 (mb.1 h)).2
          have h5 : 5 * u + 4 * u ^ 2 ≤ 1 / 100 := by
            have u1000 : u ≤ 1 / 1000 := ule.trans (by norm_num)
            have := mul_le_mul_of_nonneg_left u1000 uu
            nlinarith only [this, u1000]
          have := mul_le_mul_of_nonneg_right h5 (norm_nonneg X')
          linarith
      have m0 : -(3 * etaMin) ≤ (modulus i).val := by
        rcases lt_or_ge ‖X'‖ ((2 : ℝ) ^ (-1022 : ℤ)) with h | h
        · have := (abs_le.1 (mb.2 h)).1
          have := norm_nonneg X'
          linarith
        · have h' := (abs_le.1 (mb.1 h)).1
          have h5 : 5 * u + 4 * u ^ 2 ≤ 1 := by
            have u100 : u ≤ 1 / 100 := ule.trans (by norm_num)
            have := mul_le_mul_of_nonneg_left u100 uu
            nlinarith only [this, u100]
          have := mul_le_mul_of_nonneg_right h5 (norm_nonneg X')
          linarith
      have tp := tiny_pos
      rw [abs_lt]
      constructor <;> linarith
    refine ⟨big, ?_⟩
    have small : 3 * etaMin ≤ u / 2 * ‖X‖ := by
      have h : u / 2 * (2 : ℝ) ^ (-1001 : ℤ) = 2 ^ (19 : ℤ) * etaMin := by
        rw [u_eq, etaMin_eq, div_eq_mul_inv, show ((2 : ℝ))⁻¹ = 2 ^ (-1 : ℤ) by norm_num,
          ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
        norm_num
      have h2 : 3 * etaMin ≤ 2 ^ (19 : ℤ) * etaMin := mul_le_mul_of_nonneg_right (by norm_num) eta
      exact h2.trans (h ▸ mul_le_mul_of_nonneg_left big (div_nonneg uu zero_le_two))
    linarith

/-- The assumptions of both conclusions can hold: `1 * 1 = 1`, the modulus 1, no event. -/
example (M : ArithModel) (site : Site) :
    let one : ComplexF := (float64One, float64Zero)
    let c := _product_like site .mul "mul" true (fun _ : Fin 1 => one) (fun _ => float64One.abs) (fun _ => one)
      (fun _ => one)
    c.events = 0 ∧ one.IsFin ∧ IsValue .mul one.val one.val ((1 : ℝ) : ℂ) ∧ LibraryBound 0 1 one.1.val ∧
    IsMatmulComplexResult M (fun _ : Fin 1 => one) (fun _ => one) one ∧
    (float64One.abs.IsFin ∨ 1 ≤ ‖one.val‖) ∧ ModulusBound float64One.abs.val ‖one.val‖ := by
  intro one c
  have v : one.val = 1 := by
    rw [Complex.ext_iff]; simp [one, ComplexF.val, val_float64One, val_float64Zero]
  have mv : float64One.abs.val = 1 := by rw [val_abs, val_float64One, abs_one]
  have ev : c.events = 0 := by
    refine (_product_like.contract site .mul "mul" true (Fin 1) _ _ _ _).2.1.2 (Or.inr fun _ h => ?_)
    have h1 := h.1.2
    rw [mv, abs_one] at h1
    exact absurd h1 (not_lt.2 tiny_lt_one.le)
  have z : roundRNVal M.rn M.rn_mem 0 = float64Zero := roundRNVal_eq_self M isFloat64_zero
  have m11 : M.mul_rn float64One float64One = float64One := by
    rw [mul_rn_finite M isFin_float64One isFin_float64One, val_float64One, mul_one]
    exact roundRNVal_eq_self M isFloat64_one
  have m0 : ∀ x y : Float64Val, x.IsFin → y.IsFin → x.val * y.val = 0 → M.mul_rn x y = float64Zero := by
    intro x y hx hy h
    rw [mul_rn_finite M hx hy, h, z]
  have a10 : M.add_rn float64One float64Zero = float64One := by
    rw [add_rn_finite M isFin_float64One isFin_float64Zero, val_float64One, val_float64Zero, add_zero]
    exact roundRNVal_eq_self M isFloat64_one
  refine ⟨ev, ⟨isFin_float64One, isFin_float64Zero⟩, ?_, ?_, ?_, Or.inr (by rw [v, norm_one]), ?_⟩
  · rw [v]; change ((1 : ℝ) : ℂ) = 1 * 1; simp
  · refine ⟨fun h => absurd h one_ne_zero, fun _ => ?_, fun _ h => ?_⟩
    · simp [one, val_float64One]
    · rw [abs_one] at h
      exact absurd h (not_lt.2 (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)))
  · refine ⟨⟨.add (.prod float64One float64One) (.prod float64Zero.neg float64Zero), ?_, ?_⟩,
      ⟨.add (.prod float64One float64Zero) (.prod float64Zero float64One), ?_, ?_⟩⟩
    · simp [leafPairs, one]
    · change float64One = M.add_rn (M.mul_rn float64One float64One) (M.mul_rn float64Zero.neg float64Zero)
      rw [m11, m0 _ _ (isFin_neg_iff.2 isFin_float64Zero) isFin_float64Zero (by rw [val_float64Zero, mul_zero]), a10]
    · simp [leafPairs, one]
    · change float64Zero = M.add_rn (M.mul_rn float64One float64Zero) (M.mul_rn float64Zero float64One)
      rw [m0 _ _ isFin_float64One isFin_float64Zero (by rw [val_float64Zero, mul_zero]),
        m0 _ _ isFin_float64Zero isFin_float64One (by rw [val_float64Zero, zero_mul]), add_rn_zero_zero]
  · rw [v, norm_one, mv]
    have h5 : 0 ≤ 5 * u + 4 * u ^ 2 := add_nonneg (mul_nonneg (by norm_num) u_nonneg)
      (mul_nonneg (by norm_num) (sq_nonneg _))
    refine ⟨fun _ => by rw [sub_self, abs_zero, mul_one]; exact h5, fun _ => ?_⟩
    rw [sub_self, abs_zero]
    exact mul_nonneg (by norm_num) etaMin_nonneg

end arith.range_monitor_torch

#print axioms arith.range_monitor_torch._DispatchMonitor.__torch_dispatch__.contract
#print axioms arith.range_monitor_torch._exact_value_nonzero.contract
#print axioms arith.range_monitor_torch._product_like.contract
