import Audit.Common.Prog
import Audit.Common.Float
import NSOrbit.Proofs.Rnd220Main

/-!
# `cells/global_leaf.py`: the split of an exact number into two 64-bit numbers

Page: `global_leaf.md`. Here: `split_below` (the only function of the file in the Lean list).

`M` is the rounded arithmetic; `x` is the exact fraction; `lit M q` is `float(q)` of a fraction `q`
(`Assumptions.md`, section 8, L10).

The call of `math.nextafter` towards minus infinity is written with the relation `IsNextAfterUp` of the supporting statements, applied to `-lo`.
The supporting theorem `RND-220` gives of this function only `hi + lo ≤ x`, which is what line 37 tests; conclusion 2
of the page (the size of `lo`) is proved here.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace cells.global_leaf

/-- `split_below`, lines 30-38. -/
noncomputable def split_below (M : ArithModel) (x : ℝ) : Prog (Float64Val × Float64Val) := do
  let hi := lit M x
  Prog.require hi.IsFin
  let gap := x - hi.val
  let lo₀ := lit M gap
  let lo ← Prog.any fun w : Float64Val =>
    (gap < lo₀.val → IsNextAfterUp lo₀.neg w.neg) ∧ (¬ gap < lo₀.val → w = lo₀)
  Prog.require (hi.val + lo.val ≤ x)
  pure (hi, lo)

/-- The next 64-bit number above a finite one. -/
lemma exists_next (M : ArithModel) {a : Float64Val} (ha : a.IsFin) : ∃ n, IsNextAfterUp a n := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin ha
  set z := M.ru (v + etaMin / 2) with hz
  have zge : v + etaMin / 2 ≤ z := M.ru_ge _
  have eta := etaMin_pos
  have least : ∀ y : ℝ, IsFloat64 y → v < y → v < z ∧ z ≤ y := by
    intro y hy lt
    obtain ⟨n, hn⟩ := exists_int_mul_etaMin hy.1
    obtain ⟨m, hm⟩ := exists_int_mul_etaMin hv.1
    have mn : (m : ℝ) < n := lt_of_mul_lt_mul_right (hm ▸ hn ▸ lt) eta.le
    have mn' : m + 1 ≤ n := by exact_mod_cast mn
    have step : ((m : ℝ) + 1) * etaMin ≤ (n : ℝ) * etaMin :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast mn') eta.le
    refine ⟨by linarith, M.ru_least _ _ hy.1 ?_⟩
    rw [hn, hm]
    linarith
  by_cases om : z ≤ omegaMax
  · have zf : IsFloat64 z := by
      refine ⟨M.ru_mem _, abs_le.2 ⟨?_, om⟩⟩
      have := (abs_le.1 hv.2).1
      linarith
    refine ⟨.finite z zf, ?_, ?_⟩
    · intro y hy lt
      exact least y hy lt
    · intro all
      exact absurd (all z zf) (not_le.2 (by linarith))
  · refine ⟨.posInf, ?_, fun _ => rfl⟩
    intro y hy lt
    exact om ((least y hy lt).2.trans ((abs_le.1 hy.2).2))

/-- If `h` is the nearest number to `x` and `h = m * 2^j`, then `x` is within half of `2^j` of `h`. -/
lemma half_step (M : ArithModel) (x : ℝ) (m j : ℤ) (hm : |m| ≤ 2 ^ 53 - 1) (hj : -1074 ≤ j)
    (h : M.rn x = m * (2 : ℝ) ^ j) : |x - M.rn x| ≤ (2 : ℝ) ^ j / 2 := by
  have p : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos _
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  have up : ∀ k : ℤ, -(2 ^ 53) ≤ k → k ≤ 2 ^ 53 → IsFloat64Unbounded ((k : ℝ) * (2 : ℝ) ^ j) := by
    intro k k1 k2
    by_cases c : |k| ≤ 2 ^ 53 - 1
    · exact ⟨k, j, c, hj, rfl⟩
    have e : k = 2 ^ 52 * 2 ∨ k = -(2 ^ 52) * 2 := by
      rcases abs_cases k with ⟨a, -⟩ | ⟨a, -⟩
      · left; omega
      · right; omega
    have pw : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := by rw [zpow_add_one₀ (by norm_num)]
    rcases e with rfl | rfl
    · exact ⟨2 ^ 52, j + 1, by norm_num, by omega, by rw [pw]; push_cast; ring⟩
    · exact ⟨-(2 ^ 52), j + 1, by norm_num, by omega, by rw [pw]; push_cast; ring⟩
  by_contra c
  rw [not_le] at c
  rcases le_total (M.rn x) x with le | le
  · rw [abs_of_nonneg (by linarith)] at c
    have n := M.rn_nearest x _ (up (m + 1) (by omega) (by omega))
    have e : ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ j = M.rn x + (2 : ℝ) ^ j := by rw [h]; push_cast; ring
    rw [e, abs_sub_comm, abs_of_nonneg (show 0 ≤ x - M.rn x by linarith)] at n
    have s : |M.rn x + (2 : ℝ) ^ j - x| < x - M.rn x := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  · rw [abs_of_nonpos (by linarith)] at c
    have n := M.rn_nearest x _ (up (m - 1) (by omega) (by omega))
    have e : ((m - 1 : ℤ) : ℝ) * (2 : ℝ) ^ j = M.rn x - (2 : ℝ) ^ j := by rw [h]; push_cast; ring
    rw [e, abs_of_nonneg (show 0 ≤ M.rn x - x by linarith)] at n
    have s : |M.rn x - (2 : ℝ) ^ j - x| < M.rn x - x := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith

/-- A number `D` of the format that bounds the gap `x - RN x`, as small as conclusion 2 asks. -/
lemma gap_bound (M : ArithModel) (x : ℝ) (hx : |M.rn x| ≤ omegaMax) :
    ∃ D : ℝ, IsFloat64 D ∧ 0 ≤ D ∧ |x - M.rn x| ≤ D ∧ (D ≤ u * |M.rn x| ∨ D ≤ etaMin) ∧
      (2 ^ (-1021 : ℤ) ≤ |M.rn x| → D ≤ u * |M.rn x|) := by
  by_cases big : (2 : ℝ) ^ (-1021 : ℤ) ≤ |M.rn x|
  · set h := M.rn x with hh
    have h0 : 0 < |h| := lt_of_lt_of_le (zpow_pos two_pos _) big
    set k := Int.log 2 |h| with hk
    have lo : (2 : ℝ) ^ k ≤ |h| := by exact_mod_cast Int.zpow_log_le_self (b := 2) one_lt_two h0
    have hi : |h| < (2 : ℝ) ^ (k + 1) := by exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) one_lt_two |h|
    have kl : -1021 ≤ k := by
      have : (2 : ℝ) ^ (-1021 : ℤ) < (2 : ℝ) ^ (k + 1) := big.trans_lt hi
      have := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 this
      omega
    have ku : k ≤ 1023 := by
      have : (2 : ℝ) ^ k < (2 : ℝ) ^ (1024 : ℤ) := lo.trans_lt (hx.trans_lt omegaMax_lt_two_zpow)
      have := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 this
      omega
    -- `h` is a multiple of `2^(k-52)`
    obtain ⟨M₀, e₀, hM, -, he⟩ := M.rn_mem x
    rw [← hh] at he
    have pe : (0 : ℝ) < (2 : ℝ) ^ e₀ := zpow_pos two_pos _
    have ha : |h| = |(M₀ : ℝ)| * (2 : ℝ) ^ e₀ := by rw [he, abs_mul, abs_of_pos pe]
    have Mb : |(M₀ : ℝ)| < 2 ^ (53 : ℤ) := by
      have : |M₀| < 2 ^ 53 := by omega
      exact_mod_cast this
    have ee : k - 52 ≤ e₀ := by
      have h1 : (2 : ℝ) ^ k < (2 : ℝ) ^ ((53 : ℤ) + e₀) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact lo.trans_lt (ha ▸ mul_lt_mul_of_pos_right Mb pe)
      have := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 h1
      omega
    set m : ℤ := M₀ * 2 ^ (e₀ - (k - 52)).toNat with hm
    have hme : h = m * (2 : ℝ) ^ (k - 52) := by
      rw [he, hm]
      push_cast
      rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2
      omega
    have mb : |m| ≤ 2 ^ 53 - 1 := by
      have pj : (0 : ℝ) < (2 : ℝ) ^ (k - 52) := zpow_pos two_pos _
      have e1 : |(m : ℝ)| * (2 : ℝ) ^ (k - 52) = |h| := by rw [hme, abs_mul, abs_of_pos pj]
      have e2 : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (k - 52) = (2 : ℝ) ^ (k + 1) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        ring
      have h1 : |(m : ℝ)| * (2 : ℝ) ^ (k - 52) < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (k - 52) := by
        rw [e1, e2]
        exact hi
      have h2 := lt_of_mul_lt_mul_right h1 pj.le
      have h3 : |m| < 2 ^ 53 := by exact_mod_cast h2
      omega
    have half := half_step M x m (k - 52) mb (by omega) hme
    rw [← hh] at half
    have D2 : (2 : ℝ) ^ (k - 52) / 2 = (2 : ℝ) ^ (k - 53) := by
      rw [show k - 52 = (k - 53) + 1 by ring, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    have Du : (2 : ℝ) ^ (k - 53) ≤ u * |h| := by
      have e : (2 : ℝ) ^ (k - 53) = u * (2 : ℝ) ^ k := by
        rw [show k - 53 = k + (-53) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
        rfl
      rw [e]
      exact mul_le_mul_of_nonneg_left lo u_nonneg
    refine ⟨(2 : ℝ) ^ (k - 53), ⟨isFloat64Unbounded_zpow (by omega), ?_⟩, (zpow_pos two_pos _).le,
      D2 ▸ half, Or.inl Du, fun _ => Du⟩
    rw [abs_of_pos (zpow_pos two_pos _)]
    refine le_trans (zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show k - 53 ≤ 971 by omega)) ?_
    unfold omegaMax
    rw [show (1024 : ℤ) = 971 + 53 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have a : (0 : ℝ) < (2 : ℝ) ^ (971 : ℤ) := zpow_pos two_pos _
    have b : (2 : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by norm_num
    generalize (2 : ℝ) ^ (971 : ℤ) = p at a ⊢
    generalize (2 : ℝ) ^ (53 : ℤ) = q at b ⊢
    have c := mul_le_mul_of_nonneg_left b a.le
    linarith
  · -- below `2^-1021` the numbers are the multiples of `2^-1074`
    obtain ⟨n, hn⟩ := exists_int_mul_etaMin (M.rn_mem x)
    have eta := etaMin_pos
    have nb : |n| ≤ 2 ^ 53 - 1 := by
      have e : (2 : ℝ) ^ (-1021 : ℤ) = (2 : ℝ) ^ (53 : ℤ) * etaMin := by
        rw [etaMin_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      have h1 : |(n : ℝ)| * etaMin < (2 : ℝ) ^ (53 : ℤ) * etaMin := by
        rw [← e, ← abs_of_pos eta, ← abs_mul, ← hn]
        exact not_le.1 big
      have h2 := lt_of_mul_lt_mul_right h1 eta.le
      have h3 : |n| < 2 ^ 53 := by exact_mod_cast h2
      omega
    have half := half_step M x n (-1074) nb le_rfl hn
    rw [← etaMin_eq] at half
    refine ⟨etaMin, ⟨isFloat64Unbounded_zpow le_rfl, ?_⟩, eta.le, half.trans (by linarith),
      Or.inr le_rfl, fun h => absurd h big⟩
    rw [abs_of_pos eta]
    refine le_trans ?_ one_le_omegaMax
    rw [etaMin_eq]
    exact zpow_le_one_of_nonpos₀ (one_le_two : (1 : ℝ) ≤ 2) (by norm_num)

/-- What the second number of the split can be, before the test of line 37. -/
private lemma lo_bounds (M : ArithModel) {g D : ℝ} (Df : IsFloat64 D) (hg : |g| ≤ D)
    {w : Float64Val} (step : g < (lit M g).val → IsNextAfterUp (lit M g).neg w.neg)
    (stay : ¬ g < (lit M g).val → w = lit M g) : w.IsFin ∧ w.val ≤ g ∧ |w.val| ≤ D := by
  obtain ⟨g1, g2⟩ := abs_le.1 hg
  have a : -D ≤ M.rn g := le_rn_of_le M (isFloat64Unbounded_neg Df.1) g1
  have b : M.rn g ≤ D := rn_le_of_le M Df.1 g2
  have rf : (lit M g).IsFin :=
    (roundRNVal_isFin_iff M).2 ((abs_le.2 ⟨a, b⟩).trans ((le_abs_self D).trans Df.2))
  have rv : (lit M g).val = M.rn g := roundRNVal_val M rf
  by_cases c : g < (lit M g).val
  swap
  · rw [stay c]
    exact ⟨rf, not_lt.1 c, by rw [rv]; exact abs_le.2 ⟨a, b⟩⟩
  obtain ⟨v, hv, e⟩ := exists_finite_of_isFin rf
  have vr : v = M.rn g := by rw [← rv, e]; rfl
  have next := step c
  rw [e] at next c
  change g < v at c
  obtain ⟨n1, -⟩ := next
  have Dlt : -v < D := by linarith
  have h := n1 D Df Dlt
  rcases w with ⟨q, hq⟩ | _ | _ | _
  swap
  · exact h.elim
  swap
  · exact h.elim
  swap
  · exact h.elim
  obtain ⟨h1, h2⟩ : -v < -q ∧ -q ≤ D := h
  have qv : q < v := by linarith
  have qD : |q| ≤ D := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨trivial, ?_, qD⟩
  show q ≤ g
  by_contra far
  rw [not_le] at far
  have n := M.rn_nearest g q hq.1
  rw [← vr, abs_of_nonneg (by linarith : 0 ≤ v - g), abs_of_nonneg (by linarith : 0 ≤ q - g)] at n
  linarith

/-- A result exists whenever `float(x)` does. -/
theorem split_below.exists_result (M : ArithModel) (x : ℝ) (converts : (lit M x).IsFin) :
    ∃ r, r ∈ split_below M x := by
  have hv : (lit M x).val = M.rn x := roundRNVal_val M converts
  have hx : |M.rn x| ≤ omegaMax := hv ▸ abs_val_le_omegaMax converts
  obtain ⟨D, Df, -, gD, -, -⟩ := gap_bound M x hx
  rw [← hv] at gD
  set g := x - (lit M x).val with hg
  have rf : (lit M g).IsFin := by
    obtain ⟨g1, g2⟩ := abs_le.1 gD
    exact (roundRNVal_isFin_iff M).2 ((abs_le.2 ⟨le_rn_of_le M (isFloat64Unbounded_neg Df.1) g1,
      rn_le_of_le M Df.1 g2⟩).trans ((le_abs_self D).trans Df.2))
  obtain ⟨w, step, stay⟩ : ∃ w : Float64Val, (g < (lit M g).val → IsNextAfterUp (lit M g).neg w.neg) ∧
      (¬ g < (lit M g).val → w = lit M g) := by
    by_cases c : g < (lit M g).val
    · obtain ⟨n, hn⟩ := exists_next M (a := (lit M g).neg) (isFin_neg_iff.2 rf)
      have nn : n.neg.neg = n := by
        cases n <;> simp [Float64Val.neg]
      exact ⟨n.neg, fun _ => nn.symm ▸ hn, fun h => absurd c h⟩
    · exact ⟨lit M g, fun h => absurd h c, fun _ => rfl⟩
  have b := lo_bounds M Df gD step stay
  have sum : (lit M x).val + w.val ≤ x := by have := b.2.1; linarith
  exact ⟨_, (), converts, w, ⟨step, stay⟩, (), sum, rfl⟩

theorem split_below.contract (M : ArithModel) (x : ℝ) {r : Float64Val × Float64Val} (hr : r ∈ split_below M x) :
    r.1.IsFin ∧ r.2.IsFin ∧ r.1.val + r.2.val ≤ x ∧ r.1.val = M.rn x ∧
    (|r.2.val| ≤ u * |r.1.val| ∨ |r.2.val| ≤ 2 ^ (-1074 : ℤ)) ∧
    (2 ^ (-1021 : ℤ) ≤ |r.1.val| → |r.2.val| ≤ u * |r.1.val|) := by
  obtain ⟨_, converts, lo, ⟨step, stay⟩, _, sum, rfl⟩ := hr
  replace converts : (lit M x).IsFin := converts
  have hv : (lit M x).val = M.rn x := roundRNVal_val M converts
  have hx : |M.rn x| ≤ omegaMax := hv ▸ abs_val_le_omegaMax converts
  obtain ⟨D, Df, -, gD, small, big⟩ := gap_bound M x hx
  rw [← hv] at gD small big
  have b := lo_bounds M Df gD step stay
  refine ⟨converts, b.1, sum, hv, ?_, fun h => b.2.2.trans (big h)⟩
  exact small.imp (fun h => b.2.2.trans h) (fun h => b.2.2.trans (h.trans_eq etaMin_eq))

end cells.global_leaf
