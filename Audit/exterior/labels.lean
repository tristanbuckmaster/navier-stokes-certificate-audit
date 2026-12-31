import Audit.Common.Fields
import Audit.Common.Library
import Audit.Common.Prog
import NSOrbit.Proofs.Rnd403Main
import NSOrbit.Proofs.Rnd419Main

/-!
# exterior/labels.py

The page is `Audit/exterior/labels.md`. Here: `lowered` (lines 27-29) and `pointwise_test` (lines 32-44).
Arrays are treated entry by entry. `M` is the rounded arithmetic.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace exterior.labels

/-! ## The condition of the range monitor

`Monitor.small x r = false` (`Common/Library.lean`): the watched operation with exact result `x` and stored result `r`
was not counted. -/

private lemma quiet_err (M : ArithModel) {x : ℝ} (h : Monitor.small x (roundRNVal M.rn M.rn_mem x) = false)
    (hf : (roundRNVal M.rn M.rn_mem x).IsFin) : |(roundRNVal M.rn M.rn_mem x).val - x| ≤ u * |x| := by
  rw [Monitor.small_eq_false] at h
  have hv := roundRNVal_val M hf
  by_cases h0 : x = 0
  · rw [hv, h0, rn_zero]; simp
  have hbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x| := by
    by_contra hc
    have h1 : |M.rn x| ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
      abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) (le_of_lt (not_le.1 hc))
    refine h0 (h hf ?_)
    rw [hv]
    exact lt_of_le_of_lt h1 (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  rw [hv]; exact rn_rel_err_of_ge M hbig

lemma mul_err (M : ArithModel) {a b : Float64Val} (h : Monitor.small (a.val * b.val) (M.mul_rn a b) = false)
    (hf : (M.mul_rn a b).IsFin) : |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val| := by
  have hab := mul_rn_isFin_args M hf
  rw [mul_rn_finite M hab.1 hab.2] at h hf ⊢
  exact quiet_err M h hf

private lemma div_err (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0)
    (h : Monitor.small (a.val / b.val) (M.div_rn a b) = false) (hf : (M.div_rn a b).IsFin) :
    |(M.div_rn a b).val - a.val / b.val| ≤ u * |a.val / b.val| := by
  rw [div_rn_finite M ha hb hb0] at h hf ⊢
  exact quiet_err M h hf

/-! ## `lowered` (lines 27-29) -/

/-- The double of `1e-11`. -/
noncomputable def delta (M : ArithModel) : Float64Val := lit M (1 / 10 ^ 11)

/-- `sum(terms)`: added from left to right, one rounding each. -/
noncomputable def lowered.total (M : ArithModel) (ts : List Float64Val) : Float64Val :=
  ts.foldl (fun acc t => M.add_rn acc t) float64Zero

/-- `sum(abs(t) for t in terms)`. -/
noncomputable def lowered.size (M : ArithModel) (ts : List Float64Val) : Float64Val :=
  ts.foldl (fun acc t => M.add_rn acc t.abs) float64Zero

/-- `lowered(*terms)`, lines 27-29: the rounded sum minus `1e-11` times the rounded sum of the sizes. -/
noncomputable def lowered (M : ArithModel) (ts : List Float64Val) : Float64Val :=
  M.sub_rn (lowered.total M ts) (M.mul_rn (delta M) (lowered.size M ts))

/-- The range monitor counted nothing at the product of line 29. -/
def lowered.Kept (M : ArithModel) (ts : List Float64Val) : Prop :=
  Monitor.small ((delta M).val * (lowered.size M ts).val) (M.mul_rn (delta M) (lowered.size M ts)) = false

private lemma scanl_isFin (M : ArithModel) (f : Float64Val → Float64Val) :
    ∀ (l : List Float64Val) (init : Float64Val), (l.foldl (fun s x => M.add_rn s (f x)) init).IsFin →
      ∀ p ∈ l.scanl (fun s x => M.add_rn s (f x)) init, p.IsFin := by
  intro l
  induction l with
  | nil => intro init h p hp; simp at hp; subst hp; exact h
  | cons y l ih =>
    intro init h p hp
    rw [List.scanl_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (foldl_add_rn_isFin_args M (y :: l) f p h).1
    · exact ih _ h p hp

/-- A finite result shows that every operation was finite. -/
private lemma lowered_allFin (M : ArithModel) (ts : List Float64Val) (h : (lowered M ts).IsFin) :
    Rnd5aA.LoweredAllFin M ts := by
  have hsub := sub_rn_isFin_args M h
  have hmul := mul_rn_isFin_args M hsub.2
  have hS : (ts.foldl (fun acc t => M.add_rn acc t) float64Zero).IsFin := hsub.1
  have hT : (ts.foldl (fun acc t => M.add_rn acc t.abs) float64Zero).IsFin := hmul.2
  refine ⟨(foldl_add_rn_isFin_args M ts (fun t => t) float64Zero hS).2,
    scanl_isFin M (fun t => t) ts float64Zero hS, scanl_isFin M (fun t => t.abs) ts float64Zero hT,
    hsub.2, h⟩

/-- A finite result of `lowered` has finite terms. -/
theorem lowered.terms_isFin (M : ArithModel) {ts : List Float64Val} (h : (lowered M ts).IsFin) :
    ∀ t ∈ ts, t.IsFin := (lowered_allFin M ts h).1

private lemma size_nonneg (M : ArithModel) (l : List Float64Val) :
    ∀ init, NonNegOrInf init → NonNegOrInf (l.foldl (fun s x => M.add_rn s x.abs) init) := by
  induction l with
  | nil => exact fun _ h => h
  | cons y l ih => exact fun init h => ih _ (nonNegOrInf_add_rn M h (nonNegOrInf_abs y))

private lemma total_le_size (M : ArithModel) (l : List Float64Val) :
    ∀ s a : Float64Val, s.IsFin → |s.val| ≤ a.val → (l.foldl (fun s x => M.add_rn s x.abs) a).IsFin →
      (l.foldl (fun s x => M.add_rn s x) s).IsFin ∧
      |(l.foldl (fun s x => M.add_rn s x) s).val| ≤ (l.foldl (fun s x => M.add_rn s x.abs) a).val := by
  induction l with
  | nil => exact fun _ _ hs h _ => ⟨hs, h⟩
  | cons y l ih =>
    intro s a hs hsa h
    have h1 := (foldl_add_rn_isFin_args M l (fun t => t.abs) (M.add_rn a y.abs) h).1
    have h2 := add_rn_isFin_args M h1
    have hy : y.IsFin := isFin_abs_iff.1 h2.2
    have hv := add_rn_val M h1
    rw [val_abs] at hv
    have hA : |M.rn (s.val + y.val)| ≤ M.rn (a.val + |y.val|) := by
      rw [← rn_abs]
      exact rn_mono M ((abs_add_le _ _).trans (add_le_add hsa le_rfl))
    have hfin : (M.add_rn s y).IsFin := by
      rw [add_rn_finite M hs hy, roundRNVal_isFin_iff]
      refine hA.trans ?_
      rw [← hv]
      exact (le_abs_self _).trans (abs_val_le_omegaMax h1)
    refine ih _ _ hfin ?_ h
    rw [add_rn_val M hfin, hv]
    exact hA

/-- `lowered` never returns `+∞`. -/
theorem lowered.ne_posInf (M : ArithModel) (ts : List Float64Val) : lowered M ts ≠ .posInf := by
  have hδ : (delta M).IsFin ∧ 0 < (delta M).val ∧ (delta M).val ≤ 1 := by
    have h := lit_val M (x := 1 / 10 ^ 11) (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by norm_num) one_le_omegaMax)
    refine ⟨h.1, ?_, ?_⟩
    · show 0 < (lit M (1 / 10 ^ 11)).val
      rw [h.2]
      have := rn_ge_of_normal M (x := 1 / 10 ^ 11)
        (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -40)) (by norm_num))
      exact lt_of_lt_of_le (mul_pos one_sub_u_pos (by norm_num)) this
    · show (lit M (1 / 10 ^ 11)).val ≤ 1
      rw [h.2]
      exact rn_le_of_le M isFloat64Unbounded_one (by norm_num)
  have hTn : NonNegOrInf (lowered.size M ts) := size_nonneg M ts _ nonNegOrInf_zero
  unfold lowered
  by_cases hT : (lowered.size M ts).IsFin
  · have hS := total_le_size M ts float64Zero float64Zero isFin_float64Zero (by simp [float64Zero, Float64Val.val]) hT
    change (lowered.total M ts).IsFin ∧ |(lowered.total M ts).val| ≤ (lowered.size M ts).val at hS
    have hT0 : 0 ≤ (lowered.size M ts).val := hTn.2 hT
    have hprod : (M.mul_rn (delta M) (lowered.size M ts)).IsFin := by
      rw [mul_rn_finite M hδ.1 hT, roundRNVal_isFin_iff]
      refine abs_rn_le_omegaMax M ?_
      rw [abs_mul, abs_of_pos hδ.2.1, abs_of_nonneg hT0]
      refine le_trans (mul_le_of_le_one_left hT0 hδ.2.2) ?_
      exact (le_abs_self _).trans (abs_val_le_omegaMax hT)
    have hP0 : 0 ≤ (M.mul_rn (delta M) (lowered.size M ts)).val := by
      rw [mul_rn_val M hprod]
      exact rn_nonneg M (mul_nonneg hδ.2.1.le hT0)
    rw [sub_rn_finite M hS.1 hprod]
    intro hc
    have hx : (lowered.total M ts).val - (M.mul_rn (delta M) (lowered.size M ts)).val ≤ omegaMax := by
      have := (le_abs_self _).trans (abs_val_le_omegaMax hS.1)
      linarith
    unfold roundRNVal at hc
    split_ifs at hc with h1 h2
    refine h1 (abs_rn_le_omegaMax M ?_)
    rw [abs_of_pos h2]; exact hx
  · have hcases : lowered.size M ts = .posInf ∨ lowered.size M ts = .nan := by
      rcases h : lowered.size M ts with ⟨v, hv⟩ | _ | _ | _
      · rw [h] at hT; exact absurd trivial hT
      · exact Or.inl rfl
      · rw [h] at hTn; exact absurd rfl hTn.1
      · exact Or.inr rfl
    obtain ⟨d, hd, hde⟩ := exists_finite_of_isFin hδ.1
    have hd0 : 0 < d := by have := hδ.2.1; rwa [hde] at this
    have hprod : M.mul_rn (delta M) (lowered.size M ts) = .posInf ∨
        M.mul_rn (delta M) (lowered.size M ts) = .nan := by
      rcases hcases with h | h
      · left; rw [h, hde, M.mul_rn_eq]; simp [ieeeMul, hd0, hd0.ne']
      · right; rw [h, hde, M.mul_rn_eq]; rfl
    rw [M.sub_rn_eq]
    rcases hprod with h | h <;> rw [h] <;>
      rcases lowered.total M ts with ⟨s, hs⟩ | _ | _ | _ <;> simp [ieeeAdd, Float64Val.neg]

/-- `lowered(*terms)`: a finite result has finite terms and lies below their exact sum by `90050 u` times the sum of
their sizes. So it is below `Σ τ` if each term is `τ_i` with some roundings. It is never `+∞`. -/
theorem lowered.contract (M : ArithModel) (ts : List Float64Val)
    -- page, `lowered`, Assumes: 2 to 7 terms (the callers, lines 39-43, 188-195, 242-245, 269, 270)
    (two_le : 2 ≤ ts.length) (le_seven : ts.length ≤ 7)
    -- page, `lowered`, Assumes: the product with `1e-11` is not lost (test: range monitor, line 29)
    (product_kept : lowered.Kept M ts) :
    lowered M ts ≠ .posInf ∧
    ((lowered M ts).IsFin →
      (∀ t ∈ ts, t.IsFin) ∧
      (lowered M ts).val ≤ (ts.map Float64Val.val).sum - 90050 * u * (ts.map fun t => |t.val|).sum ∧
      ∀ taus : List ℝ, List.Forall₂ (fun t τ => t.val ≤ τ + 90000 * u * |t.val|) ts taus →
        (lowered M ts).val ≤ taus.sum) := by
  refine ⟨lowered.ne_posInf M ts, fun hfin => ?_⟩
  have hall := lowered_allFin M ts hfin
  have hsub := sub_rn_isFin_args M hfin
  have hmul := mul_rn_isFin_args M hsub.2
  have hnuf : Rnd5aA.NoUF1 ((Rnd5a.c11 M).val * (ts.foldl (fun acc t => M.add_rn acc t.abs) float64Zero).val) := by
    change Rnd5aA.NoUF1 ((delta M).val * (lowered.size M ts).val)
    by_cases h0 : (delta M).val * (lowered.size M ts).val = 0
    · exact Or.inl h0
    refine Or.inr ?_
    by_contra hc
    have h1 : |M.rn ((delta M).val * (lowered.size M ts).val)| ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
      abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) (le_of_lt (not_le.1 hc))
    refine h0 ((Monitor.small_eq_false _ _).1 product_kept hsub.2 ?_)
    rw [mul_rn_val M hsub.2]
    exact lt_of_le_of_lt h1 (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have h := rnd_403 M ts
  have h1 := (h [] two_le le_seven hall hnuf).1
  exact ⟨hall.1, h1, fun taus ht => (h taus two_le le_seven hall hnuf).2 ht⟩

/-- The three assumptions can hold together: two terms 0. -/
example (M : ArithModel) : 2 ≤ [float64Zero, float64Zero].length ∧ [float64Zero, float64Zero].length ≤ 7 ∧
    lowered.Kept M [float64Zero, float64Zero] := by
  have hT : lowered.size M [float64Zero, float64Zero] = float64Zero := by
    have habs : float64Zero.abs = float64Zero := by simp [float64Zero, Float64Val.abs]
    simp [lowered.size, habs, add_rn_zero_zero]
  refine ⟨by simp, by simp, ?_⟩
  unfold lowered.Kept
  rw [Monitor.small_eq_false, hT]
  simp [float64Zero, Float64Val.val]

/-! ## `pointwise_test` (lines 32-44) -/

/-- `UPWARD`, line 7: `1 + 1e-11`. -/
noncomputable def UPWARD (M : ArithModel) : Float64Val := M.add_rn float64One (delta M)

/-- The double `0.5` and the whole number 4, both exact. -/
noncomputable def half (M : ArithModel) : Float64Val := lit M (1 / 2)
noncomputable def four (M : ArithModel) : Float64Val := lit M 4

open Classical in
/-- `np.minimum(a, 0)`: `a` if it is below 0 or not a number, otherwise 0. -/
noncomputable def npMin0 (a : Float64Val) : Float64Val := if a = .nan ∨ a.lt float64Zero then a else float64Zero

namespace pointwise_test

variable (M : ArithModel)

/-- Line 39. -/
noncomputable def A_om (a_om lam c0 e_om x1 : Float64Val) : Float64Val :=
  lowered M [a_om, lam.neg, c0.neg, M.mul_rn e_om x1]

/-- `-.5 * kappa * gp`, lines 40 and 41, from the left. -/
noncomputable def halfKG (kappa gp : Float64Val) : Float64Val := M.mul_rn (M.mul_rn (half M).neg kappa) gp

/-- `-.5 * kappa * gp * ell * UPWARD`, line 40. -/
noncomputable def termA (kappa gp ell : Float64Val) : Float64Val :=
  M.mul_rn (M.mul_rn (halfKG M kappa gp) ell) (UPWARD M)

/-- `-.5 * kappa * gp / ell * UPWARD`, line 41. -/
noncomputable def termB (kappa gp ell : Float64Val) : Float64Val :=
  M.mul_rn (M.div_rn (halfKG M kappa gp) ell) (UPWARD M)

/-- Line 40. -/
noncomputable def A (e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa : Float64Val) : Float64Val :=
  lowered M [a_s, termA M kappa gp ell, c1.neg, g_D.neg,
    M.mul_rn float64Two (npMin0 (A_om M a_om lam c0 e_om x1)), M.mul_rn e x2]

/-- Line 41. -/
noncomputable def B (a_v gp ell c2 kappa : Float64Val) : Float64Val :=
  lowered M [a_v, termB M kappa gp ell, c2.neg]

/-- Line 42. -/
noncomputable def C (kappa g0 : Float64Val) : Float64Val := M.mul_rn (M.mul_rn kappa g0) (UPWARD M)

/-- `-C * np.sqrt(x1) * UPWARD ** 2`, line 43; `m2` is the result of `UPWARD ** 2`. -/
noncomputable def termC (m2 kappa g0 x1 : Float64Val) : Float64Val :=
  M.mul_rn (M.mul_rn (C M kappa g0).neg (M.sqrt_rn x1)) m2

/-- The truth value of lines 43-44, from the four numbers of the test. -/
def verdict (m2 m2' e e_om A B C x1 sqC : Float64Val) : Prop :=
  float64Zero.le e ∧ float64Zero.le e_om ∧
  ((float64Zero.le (lowered M [M.mul_rn A x1, B.neg]) ∧ float64Zero.le (lowered M [M.mul_rn A x1, B, sqC])) ∨
   (float64Zero.le A ∧ float64Zero.le B ∧
     (M.mul_rn (M.mul_rn C C) m2').le (M.mul_rn (M.mul_rn (four M) A) B)))

end pointwise_test

/-- `pointwise_test`, lines 32-44, one entry. `c0 c1 c2` are the three charges. The two powers `UPWARD ** 2` are
calls of Python's `pow`: any result within `1000 u` (`Assumptions.md`, section 5). -/
noncomputable def pointwise_test (M : ArithModel)
    (e e_om a_om a_s a_v lam g0 gp ell c0 c1 c2 g_D x1 x2 kappa : Float64Val) : Prog Prop := do
  let m2 ← Lib.rel True (1000 * u) ((UPWARD M).val ^ 2)
  let m2' ← Lib.rel True (1000 * u) ((UPWARD M).val ^ 2)
  pure (pointwise_test.verdict M m2 m2' e e_om
    (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa)
    (pointwise_test.B M a_v gp ell c2 kappa) (pointwise_test.C M kappa g0) x1
    (pointwise_test.termC M m2 kappa g0 x1))

theorem pointwise_test.exists_result (M : ArithModel)
    (e e_om a_om a_s a_v lam g0 gp ell c0 c1 c2 g_D x1 x2 kappa : Float64Val) :
    ∃ r, r ∈ pointwise_test M e e_om a_om a_s a_v lam g0 gp ell c0 c1 c2 g_D x1 x2 kappa := by
  have h : u ≤ 1000 * u := by have := u_nonneg; linarith
  refine Prog.exists_bind (Lib.exists_rel h) fun _ _ => Prog.exists_bind (Lib.exists_rel h) fun _ _ => ?_
  exact Prog.exists_pure _

/-- The range monitor counted nothing in the call: no product or quotient that it watches was lost by underflow. -/
structure pointwise_test.Kept (M : ArithModel)
    (e e_om a_om a_s a_v lam g0 gp ell c0 c1 c2 g_D x1 x2 kappa : Float64Val) : Prop where
  eom_x1 : Monitor.small (e_om.val * x1.val) (M.mul_rn e_om x1) = false
  low_om : lowered.Kept M [a_om, lam.neg, c0.neg, M.mul_rn e_om x1]
  half_kappa : Monitor.small ((half M).neg.val * kappa.val) (M.mul_rn (half M).neg kappa) = false
  times_gp : Monitor.small ((M.mul_rn (half M).neg kappa).val * gp.val) (pointwise_test.halfKG M kappa gp) = false
  times_ell : Monitor.small ((pointwise_test.halfKG M kappa gp).val * ell.val)
    (M.mul_rn (pointwise_test.halfKG M kappa gp) ell) = false
  up_A : Monitor.small ((M.mul_rn (pointwise_test.halfKG M kappa gp) ell).val * (UPWARD M).val)
    (pointwise_test.termA M kappa gp ell) = false
  two_min : Monitor.small (float64Two.val * (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1)).val)
    (M.mul_rn float64Two (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1))) = false
  e_x2 : Monitor.small (e.val * x2.val) (M.mul_rn e x2) = false
  low_A : lowered.Kept M [a_s, pointwise_test.termA M kappa gp ell, c1.neg, g_D.neg,
    M.mul_rn float64Two (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1)), M.mul_rn e x2]
  by_ell : Monitor.small ((pointwise_test.halfKG M kappa gp).val / ell.val)
    (M.div_rn (pointwise_test.halfKG M kappa gp) ell) = false
  up_B : Monitor.small ((M.div_rn (pointwise_test.halfKG M kappa gp) ell).val * (UPWARD M).val)
    (pointwise_test.termB M kappa gp ell) = false
  low_B : lowered.Kept M [a_v, pointwise_test.termB M kappa gp ell, c2.neg]
  kappa_g0 : Monitor.small (kappa.val * g0.val) (M.mul_rn kappa g0) = false
  up_C : Monitor.small ((M.mul_rn kappa g0).val * (UPWARD M).val) (pointwise_test.C M kappa g0) = false
  A_x1 : Monitor.small ((pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa).val * x1.val)
    (M.mul_rn (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa) x1) = false
  C_sqrt : Monitor.small ((pointwise_test.C M kappa g0).neg.val * (M.sqrt_rn x1).val)
    (M.mul_rn (pointwise_test.C M kappa g0).neg (M.sqrt_rn x1)) = false
  C_sqrt_up : ∀ m2 ∈ Lib.rel True (1000 * u) ((UPWARD M).val ^ 2),
    Monitor.small ((M.mul_rn (pointwise_test.C M kappa g0).neg (M.sqrt_rn x1)).val * m2.val)
      (pointwise_test.termC M m2 kappa g0 x1) = false
  low_one : lowered.Kept M [M.mul_rn (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa) x1,
    (pointwise_test.B M a_v gp ell c2 kappa).neg]
  low_two : ∀ m2 ∈ Lib.rel True (1000 * u) ((UPWARD M).val ^ 2),
    lowered.Kept M [M.mul_rn (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa) x1,
      pointwise_test.B M a_v gp ell c2 kappa, pointwise_test.termC M m2 kappa g0 x1]
  C_C : Monitor.small ((pointwise_test.C M kappa g0).val * (pointwise_test.C M kappa g0).val)
    (M.mul_rn (pointwise_test.C M kappa g0) (pointwise_test.C M kappa g0)) = false
  C_C_up : ∀ m2 ∈ Lib.rel True (1000 * u) ((UPWARD M).val ^ 2),
    Monitor.small ((M.mul_rn (pointwise_test.C M kappa g0) (pointwise_test.C M kappa g0)).val * m2.val)
      (M.mul_rn (M.mul_rn (pointwise_test.C M kappa g0) (pointwise_test.C M kappa g0)) m2) = false
  four_A : Monitor.small
    ((four M).val * (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa).val)
    (M.mul_rn (four M) (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa)) = false
  four_A_B : Monitor.small
    ((M.mul_rn (four M) (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa)).val
      * (pointwise_test.B M a_v gp ell c2 kappa).val)
    (M.mul_rn (M.mul_rn (four M) (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa))
      (pointwise_test.B M a_v gp ell c2 kappa)) = false

/-! ### Facts for the proof -/

private lemma up_bounds (M : ArithModel) :
    (UPWARD M).IsFin ∧ 1 + 90000 * u ≤ (UPWARD M).val ∧ (UPWARD M).val ≤ 1 + 90100 * u := by
  have hδ := lit_val M (x := 1 / 10 ^ 11) (by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) one_le_omegaMax)
  have hsm : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 11 :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -40)) (by norm_num)
  have h1 := rn_ge_of_normal M hsm
  have h2 := rn_le_of_normal M hsm
  have hu : u = 1 / 9007199254740992 := by unfold u; norm_num
  have hd1 : (90071 : ℝ) * u ≤ M.rn (1 / 10 ^ 11) := by
    refine le_trans ?_ h1; rw [hu]; norm_num
  have hd2 : M.rn (1 / 10 ^ 11) ≤ (90073 : ℝ) * u := by
    refine le_trans h2 ?_; rw [hu]; norm_num
  have hu0 := u_nonneg
  have hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 + M.rn (1 / 10 ^ 11) := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith
  have h3 := rn_ge_of_normal M hx
  have h4 := rn_le_of_normal M hx
  have hsmall : 90100 * u ≤ 1 := by rw [hu]; norm_num
  have hfin : (UPWARD M).IsFin := by
    unfold UPWARD delta
    rw [add_rn_finite M isFin_float64One hδ.1, val_float64One, hδ.2, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) two_le_omegaMax
  have hv : (UPWARD M).val = M.rn (1 + M.rn (1 / 10 ^ 11)) := by
    have := add_rn_val M hfin
    unfold UPWARD delta at this ⊢
    rw [this, val_float64One, hδ.2]
  refine ⟨hfin, ?_, ?_⟩
  · rw [hv]
    refine le_trans ?_ h3
    have : (1 - u) * (1 + 90071 * u) ≤ (1 - u) * (1 + M.rn (1 / 10 ^ 11)) :=
      mul_le_mul_of_nonneg_left (by linarith) one_sub_u_nonneg
    refine le_trans ?_ this
    rw [hu]; norm_num
  · rw [hv]
    refine le_trans h4 ?_
    have : (1 + u) * (1 + M.rn (1 / 10 ^ 11)) ≤ (1 + u) * (1 + 90073 * u) :=
      mul_le_mul_of_nonneg_left (by linarith) one_add_u_pos.le
    refine le_trans this ?_
    rw [hu]; norm_num

private lemma half_val (M : ArithModel) : (half M).IsFin ∧ (half M).val = 1 / 2 := by
  have h := lit_val M (x := 1 / 2) (by
    rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax)
  exact ⟨h.1, h.2.trans (rn_of_isFloat64 M isFloat64_half)⟩

private lemma four_val (M : ArithModel) : (four M).IsFin ∧ (four M).val = 4 := by
  have h4 : IsFloat64Unbounded 4 := by
    have := isFloat64Unbounded_zpow (e := 2) (by norm_num)
    norm_num at this; exact this
  have h := lit_val M (x := 4) (by
    rw [abs_of_nonneg (by norm_num)]
    exact le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 100) ten_pow_100_le_omegaMax)
  exact ⟨h.1, h.2.trans (rn_of_unbounded M h4)⟩

/-- A rounded number is within `90000 u` of its own size of the exact one. -/
private lemma near {r x : ℝ} (h : |r - x| ≤ u * |x|) : r ≤ x + 90000 * u * |r| ∧ x ≤ r + 90000 * u * |r| := by
  have hu : u ≤ 1 / 2 := by unfold u; norm_num
  have hu0 := u_nonneg
  have h1 : |x| - |r| ≤ |r - x| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub x r
  have h2 : u * |x| ≤ 1 / 2 * |x| := mul_le_mul_of_nonneg_right hu (abs_nonneg x)
  have h3 : |x| ≤ 2 * |r| := by linarith
  have h4 : u * |x| ≤ u * (2 * |r|) := mul_le_mul_of_nonneg_left h3 hu0
  have h5 : 0 ≤ u * |r| := mul_nonneg hu0 (abs_nonneg r)
  have h6 := abs_le.1 (h.trans h4)
  constructor <;> linarith [h6.1, h6.2]

/-- One rounding of a number `≤ -q` with `q ≥ 0`. -/
private lemma neg_step {r x q : ℝ} (h : |r - x| ≤ u * |x|) (hx : x ≤ -q) (hq : 0 ≤ q) : r ≤ -((1 - u) * q) := by
  have hx0 : x ≤ 0 := by linarith
  rw [abs_of_nonpos hx0] at h
  have h1 := (abs_le.1 h).2
  have h2 : (1 - u) * x ≤ (1 - u) * (-q) := mul_le_mul_of_nonneg_left hx one_sub_u_nonneg
  linarith

/-- One rounding of a number `≥ q ≥ 0`. -/
private lemma pos_step {r x q : ℝ} (h : |r - x| ≤ u * |x|) (hx : q ≤ x) (hq : 0 ≤ q) : (1 - u) * q ≤ r := by
  have hx0 : 0 ≤ x := hq.trans hx
  rw [abs_of_nonneg hx0] at h
  have h1 := (abs_le.1 h).1
  have h2 : (1 - u) * q ≤ (1 - u) * x := mul_le_mul_of_nonneg_left hx one_sub_u_nonneg
  linarith

private lemma le_zero_fin {a : Float64Val} (h : float64Zero.le a) (hf : a.IsFin) : 0 ≤ a.val := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hf
  exact h

/-- A result of `lowered` that passes `≥ 0` is finite. -/
private lemma le_lowered_fin (M : ArithModel) {ts : List Float64Val} (h : float64Zero.le (lowered M ts)) :
    (lowered M ts).IsFin := by
  have h1 := lowered.ne_posInf M ts
  rcases hr : lowered M ts with ⟨v, hv⟩ | _ | _ | _
  · trivial
  · exact absurd hr h1
  · rw [hr] at h; exact h.elim
  · rw [hr] at h; exact h.elim

private lemma npMin0_of_fin {a : Float64Val} (ha : a.IsFin) :
    (npMin0 a).IsFin ∧ (npMin0 a).val = min a.val 0 := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin ha
  unfold npMin0
  by_cases h : v < 0
  · rw [if_pos (Or.inr (show (Float64Val.finite v hv).lt float64Zero from h))]
    exact ⟨trivial, (min_eq_left h.le).symm⟩
  · have hn : ¬ (Float64Val.finite v hv = .nan ∨ (Float64Val.finite v hv).lt float64Zero) := by
      rintro (h' | h')
      · cases h'
      · exact h h'
    rw [if_neg hn]
    exact ⟨isFin_float64Zero, (min_eq_right (not_lt.1 h)).symm⟩

private lemma fin_of_npMin0 {a : Float64Val} (h : (npMin0 a).IsFin) (ha : a ≠ .posInf) : a.IsFin := by
  rcases a with ⟨v, hv⟩ | _ | _ | _
  · trivial
  · exact absurd rfl ha
  · simp [npMin0, Float64Val.lt, float64Zero, Float64Val.IsFin] at h
  · simp [npMin0, Float64Val.IsFin] at h

/-- If `C * C * m2` passes `≤` a finite number, then `C` is finite. -/
private lemma fin_of_square_le (M : ArithModel) {c m y : Float64Val} (hm : m.IsFin) (hm0 : 0 < m.val)
    (hy : y.IsFin) (h : (M.mul_rn (M.mul_rn c c) m).le y) : c.IsFin := by
  obtain ⟨y', hy', rfl⟩ := exists_finite_of_isFin hy
  obtain ⟨m', hm', rfl⟩ := exists_finite_of_isFin hm
  have h0 : 0 < m' := hm0
  rcases c with ⟨v, hv⟩ | _ | _ | _
  · trivial
  all_goals
    exfalso
    simp [M.mul_rn_eq, ieeeMul, h0, h0.ne', Float64Val.le] at h

/-- Lines 43-44 passed, with the computed `A`, `B` and a `c ≤ C`: there is `σ` for the computed numbers. -/
private lemma sigma_of {a b c x : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (h : (b ≤ a * x ∧ c * Real.sqrt x ≤ a * x + b) ∨ (0 ≤ a ∧ 0 ≤ b ∧ c ^ 2 ≤ 4 * a * b)) :
    ∃ σ, 0 ≤ σ ∧ ∀ a' b' x' c', a ≤ a' → b ≤ b' → x ≤ x' → 0 ≤ c' → c' ≤ c →
      σ ≤ a' ∧ 0 ≤ b' + σ * x' ∧ c' ^ 2 ≤ 4 * (a' - σ) * (b' + σ * x') := by
  rcases h with ⟨h1, h2⟩ | ⟨ha, hb, hq⟩
  · have hsum : 0 ≤ a * x + b := le_trans (mul_nonneg hc (Real.sqrt_nonneg x)) h2
    have hσ : 0 ≤ (a * x - b) / (2 * x) := div_nonneg (by linarith) (by linarith)
    refine ⟨_, hσ, fun a' b' x' c' haa hbb hxx hc0 hcc => ?_⟩
    have e1 : a - (a * x - b) / (2 * x) = (a * x + b) / (2 * x) := by field_simp; ring
    have e2 : b + (a * x - b) / (2 * x) * x = (a * x + b) / 2 := by field_simp; ring
    have f1 : (a * x + b) / (2 * x) ≤ a' - (a * x - b) / (2 * x) := by rw [← e1]; linarith
    have f2 : (a * x + b) / 2 ≤ b' + (a * x - b) / (2 * x) * x' := by
      rw [← e2]; exact add_le_add hbb (mul_le_mul_of_nonneg_left hxx hσ)
    have g1 : 0 ≤ (a * x + b) / (2 * x) := div_nonneg hsum (by linarith)
    have g2 : 0 ≤ (a * x + b) / 2 := by linarith
    refine ⟨by linarith, g2.trans f2, ?_⟩
    have hsq : (c * Real.sqrt x) ^ 2 ≤ (a * x + b) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc (Real.sqrt_nonneg x)) h2 2
    rw [mul_pow, Real.sq_sqrt hx.le] at hsq
    have h3 : c ^ 2 ≤ (a * x + b) ^ 2 / x := by rw [le_div_iff₀ hx]; exact hsq
    calc c' ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hc0 hcc 2
      _ ≤ (a * x + b) ^ 2 / x := h3
      _ = 4 * ((a * x + b) / (2 * x)) * ((a * x + b) / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left f1 (by norm_num)) f2 g2
          (mul_nonneg (by norm_num) (g1.trans f1))
  · refine ⟨0, le_rfl, fun a' b' x' c' haa hbb _ hc0 hcc => ?_⟩
    have ha' := ha.trans haa
    have hb' := hb.trans hbb
    refine ⟨ha', by simpa using hb', ?_⟩
    simp only [sub_zero, zero_mul, add_zero]
    calc c' ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hc0 hcc 2
      _ ≤ 4 * a * b := hq
      _ ≤ 4 * a' * b' := mul_le_mul (mul_le_mul_of_nonneg_left haa (by norm_num)) hbb hb
          (mul_nonneg (by norm_num) ha')

/-! ### Steps of the proof

`A`, `B`, `C` and the results of `pow` are variables where possible. -/

private lemma pow_facts (M : ArithModel) {m : Float64Val} (hm : m ∈ Lib.rel True (1000 * u) ((UPWARD M).val ^ 2)) :
    m.IsFin ∧ 0 < m.val ∧ (1 + u) ^ 2 ≤ (1 - u) ^ 3 * m.val := by
  have hup := up_bounds M
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hy1 : 1 ≤ (UPWARD M).val ^ 2 := one_le_pow₀ (by linarith [hup.2.1])
  have hy2 : (UPWARD M).val ^ 2 ≤ 4 := by
    have : (UPWARD M).val ≤ 2 := by linarith [hup.2.2]
    nlinarith [hup.2.1]
  have h := hm trivial (Or.inr (by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) hy1))
    (by
      rw [abs_of_nonneg (sq_nonneg _)]
      have : (8 : ℝ) ≤ omegaMax := le_trans (by norm_num) ten_pow_100_le_omegaMax
      linarith)
  have h1 := (abs_le.1 h.2).1
  rw [abs_of_nonneg (sq_nonneg _)] at h1
  have h2 : (1 - 1000 * u) * (UPWARD M).val ^ 2 ≤ m.val := by linarith
  refine ⟨h.1, lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) h2, ?_⟩
  have h3 : (1 + 90000 * u) ^ 2 ≤ (UPWARD M).val ^ 2 := pow_le_pow_left₀ (by linarith) hup.2.1 2
  have h4 : (1 - 1000 * u) * (1 + 90000 * u) ^ 2 ≤ m.val :=
    (mul_le_mul_of_nonneg_left h3 (by linarith)).trans h2
  have h5 : 1 - 4 * u ≤ (1 - u) ^ 3 := by
    have h6 : 1 - 3 * u ≤ (1 - u) ^ 3 := by
      have := one_add_mul_le_pow (a := -u) (by linarith) 3
      simpa [sub_eq_add_neg, mul_neg] using this
    linarith
  have h7 : (1 - 4 * u) * ((1 - 1000 * u) * (1 + 90000 * u) ^ 2) ≤ (1 - u) ^ 3 * m.val :=
    mul_le_mul h5 h4 (mul_nonneg (by linarith) (sq_nonneg _)) (pow_nonneg one_sub_u_nonneg _)
  refine le_trans ?_ h7
  have hu' : u = 1 / 9007199254740992 := by unfold u; norm_num
  rw [hu']; norm_num

/-- The two terms with `gp` are on the safe side. -/
private lemma term_bounds (M : ArithModel) {kappa gp ell : Float64Val} (gp_nonneg : 0 ≤ gp.val)
    (kappa_nonneg : 0 ≤ kappa.val) (hellp : 0 < ell.val)
    (k1 : Monitor.small ((half M).neg.val * kappa.val) (M.mul_rn (half M).neg kappa) = false)
    (k2 : Monitor.small ((M.mul_rn (half M).neg kappa).val * gp.val) (pointwise_test.halfKG M kappa gp) = false)
    (ht2 : (pointwise_test.halfKG M kappa gp).IsFin) :
    (pointwise_test.halfKG M kappa gp).val ≤ -((1 - u) ^ 2 * (kappa.val / 2 * gp.val)) := by
  have ht1 : (M.mul_rn (half M).neg kappa).IsFin := (mul_rn_isFin_args M ht2).1
  have hhalf := half_val M
  have hq1 : 0 ≤ kappa.val / 2 := by linarith
  have e1 : (M.mul_rn (half M).neg kappa).val ≤ -((1 - u) * (kappa.val / 2)) := by
    refine neg_step (mul_err M k1 ht1) ?_ hq1
    rw [val_neg, hhalf.2]; linarith
  have hq2 : 0 ≤ (1 - u) * (kappa.val / 2) := mul_nonneg one_sub_u_nonneg hq1
  have e2 : (pointwise_test.halfKG M kappa gp).val ≤ -((1 - u) * ((1 - u) * (kappa.val / 2) * gp.val)) := by
    refine neg_step (mul_err M k2 ht2) ?_ (mul_nonneg hq2 gp_nonneg)
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right e1 gp_nonneg
  exact le_of_le_of_eq e2 (by ring)

/-- Four roundings down and one factor `UPWARD`: nothing is lost. -/
private lemma up_factor (M : ArithModel) {q : ℝ} (hq : 0 ≤ q) : q ≤ (1 - u) * ((1 - u) ^ 3 * q * (UPWARD M).val) := by
  have hup := up_bounds M
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have h1 : (1 : ℝ) ≤ (1 - u) ^ 4 * (1 + 90000 * u) := by
    have h2 : 1 - 4 * u ≤ (1 - u) ^ 4 := by
      have := one_add_mul_le_pow (a := -u) (by linarith) 4
      simpa [sub_eq_add_neg, mul_neg] using this
    have h3 : (1 - 4 * u) * (1 + 90000 * u) ≤ (1 - u) ^ 4 * (1 + 90000 * u) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    nlinarith
  have h4 : (1 : ℝ) ≤ (1 - u) ^ 4 * (UPWARD M).val :=
    h1.trans (mul_le_mul_of_nonneg_left hup.2.1 (pow_nonneg one_sub_u_nonneg _))
  have h5 := mul_le_mul_of_nonneg_left h4 hq
  rw [mul_one] at h5
  exact le_of_le_of_eq h5 (by ring)

private lemma termA_le (M : ArithModel) {kappa gp ell : Float64Val} (gp_nonneg : 0 ≤ gp.val)
    (kappa_nonneg : 0 ≤ kappa.val) (hellp : 0 < ell.val)
    (k1 : Monitor.small ((half M).neg.val * kappa.val) (M.mul_rn (half M).neg kappa) = false)
    (k2 : Monitor.small ((M.mul_rn (half M).neg kappa).val * gp.val) (pointwise_test.halfKG M kappa gp) = false)
    (k3 : Monitor.small ((pointwise_test.halfKG M kappa gp).val * ell.val)
      (M.mul_rn (pointwise_test.halfKG M kappa gp) ell) = false)
    (k4 : Monitor.small ((M.mul_rn (pointwise_test.halfKG M kappa gp) ell).val * (UPWARD M).val)
      (pointwise_test.termA M kappa gp ell) = false)
    (htA : (pointwise_test.termA M kappa gp ell).IsFin) :
    (pointwise_test.termA M kappa gp ell).val ≤ -(kappa.val / 2 * gp.val * ell.val) := by
  have ht3 : (M.mul_rn (pointwise_test.halfKG M kappa gp) ell).IsFin := (mul_rn_isFin_args M htA).1
  have ht2 : (pointwise_test.halfKG M kappa gp).IsFin := (mul_rn_isFin_args M ht3).1
  have e2 := term_bounds M gp_nonneg kappa_nonneg hellp k1 k2 ht2
  have hW : 0 ≤ kappa.val / 2 * gp.val := mul_nonneg (by linarith) gp_nonneg
  have hq3 : 0 ≤ (1 - u) ^ 2 * (kappa.val / 2 * gp.val) := mul_nonneg (pow_nonneg one_sub_u_nonneg _) hW
  have hUp0 : 0 ≤ (UPWARD M).val := by linarith [(up_bounds M).2.1, u_nonneg]
  have hW' : 0 ≤ kappa.val / 2 * gp.val * ell.val := mul_nonneg hW hellp.le
  have h3 : (M.mul_rn (pointwise_test.halfKG M kappa gp) ell).val
      ≤ -((1 - u) ^ 3 * (kappa.val / 2 * gp.val * ell.val)) := by
    refine le_of_le_of_eq (neg_step (q := (1 - u) ^ 2 * (kappa.val / 2 * gp.val) * ell.val)
      (mul_err M k3 ht3) ?_ (mul_nonneg hq3 hellp.le)) (by ring)
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right e2 hellp.le
  have h4 := neg_step (q := (1 - u) ^ 3 * (kappa.val / 2 * gp.val * ell.val) * (UPWARD M).val)
    (mul_err M k4 htA) (by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right h3 hUp0)
    (mul_nonneg (mul_nonneg (pow_nonneg one_sub_u_nonneg _) hW') hUp0)
  exact h4.trans (neg_le_neg (up_factor M hW'))

private lemma termB_le (M : ArithModel) {kappa gp ell : Float64Val} (gp_nonneg : 0 ≤ gp.val)
    (kappa_nonneg : 0 ≤ kappa.val) (hell : ell.IsFin) (hellp : 0 < ell.val)
    (k1 : Monitor.small ((half M).neg.val * kappa.val) (M.mul_rn (half M).neg kappa) = false)
    (k2 : Monitor.small ((M.mul_rn (half M).neg kappa).val * gp.val) (pointwise_test.halfKG M kappa gp) = false)
    (k3 : Monitor.small ((pointwise_test.halfKG M kappa gp).val / ell.val)
      (M.div_rn (pointwise_test.halfKG M kappa gp) ell) = false)
    (k4 : Monitor.small ((M.div_rn (pointwise_test.halfKG M kappa gp) ell).val * (UPWARD M).val)
      (pointwise_test.termB M kappa gp ell) = false)
    (htB : (pointwise_test.termB M kappa gp ell).IsFin) :
    (pointwise_test.termB M kappa gp ell).val ≤ -(kappa.val / 2 * gp.val / ell.val) := by
  have hd : (M.div_rn (pointwise_test.halfKG M kappa gp) ell).IsFin := (mul_rn_isFin_args M htB).1
  have ht2 : (pointwise_test.halfKG M kappa gp).IsFin := div_rn_isFin_left M hd
  have e2 := term_bounds M gp_nonneg kappa_nonneg hellp k1 k2 ht2
  have hW : 0 ≤ kappa.val / 2 * gp.val := mul_nonneg (by linarith) gp_nonneg
  have hq3 : 0 ≤ (1 - u) ^ 2 * (kappa.val / 2 * gp.val) := mul_nonneg (pow_nonneg one_sub_u_nonneg _) hW
  have hUp0 : 0 ≤ (UPWARD M).val := by linarith [(up_bounds M).2.1, u_nonneg]
  have hW' : 0 ≤ kappa.val / 2 * gp.val / ell.val := div_nonneg hW hellp.le
  have h3 : (M.div_rn (pointwise_test.halfKG M kappa gp) ell).val
      ≤ -((1 - u) ^ 3 * (kappa.val / 2 * gp.val / ell.val)) := by
    refine le_of_le_of_eq (neg_step (q := (1 - u) ^ 2 * (kappa.val / 2 * gp.val) / ell.val)
      (div_err M ht2 hell hellp.ne' k3 hd) ?_ (div_nonneg hq3 hellp.le)) (by ring)
    rw [← neg_div]; exact div_le_div_of_nonneg_right e2 hellp.le
  have h4 := neg_step (q := (1 - u) ^ 3 * (kappa.val / 2 * gp.val / ell.val) * (UPWARD M).val)
    (mul_err M k4 htB) (by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right h3 hUp0)
    (mul_nonneg (mul_nonneg (pow_nonneg one_sub_u_nonneg _) hW') hUp0)
  exact h4.trans (neg_le_neg (up_factor M hW'))

private lemma self_le (t : Float64Val) {τ : ℝ} (h : t.val ≤ τ) : t.val ≤ τ + 90000 * u * |t.val| :=
  le_add_of_le_of_nonneg h (mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (abs_nonneg _))

/-- `lowered` is below every sum of upper bounds of its terms. -/
private lemma lowered_le (M : ArithModel) {ts : List Float64Val} {taus : List ℝ} (two : 2 ≤ ts.length)
    (seven : ts.length ≤ 7) (kept : lowered.Kept M ts) (hf : (lowered M ts).IsFin)
    (h : List.Forall₂ (fun t τ => t.val ≤ τ + 90000 * u * |t.val|) ts taus) : (lowered M ts).val ≤ taus.sum :=
  ((lowered.contract M ts two seven kept).2 hf).2.2 taus h

/-- `C ≥ kappa g0`. -/
private lemma C_ge (M : ArithModel) {kappa g0 : Float64Val} (hkg : 0 ≤ kappa.val * g0.val)
    (k1 : Monitor.small (kappa.val * g0.val) (M.mul_rn kappa g0) = false)
    (k2 : Monitor.small ((M.mul_rn kappa g0).val * (UPWARD M).val) (pointwise_test.C M kappa g0) = false)
    (hCf : (pointwise_test.C M kappa g0).IsFin) : kappa.val * g0.val ≤ (pointwise_test.C M kappa g0).val := by
  have hup := up_bounds M
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hk0f : (M.mul_rn kappa g0).IsFin := (mul_rn_isFin_args M hCf).1
  have hUp0 : 0 ≤ (UPWARD M).val := by linarith [hup.2.1]
  have h1 := pos_step (mul_err M k1 hk0f) le_rfl hkg
  have h2 := pos_step (q := (1 - u) * (kappa.val * g0.val) * (UPWARD M).val) (mul_err M k2 hCf)
    (mul_le_mul_of_nonneg_right h1 hUp0) (mul_nonneg (mul_nonneg one_sub_u_nonneg hkg) hUp0)
  refine le_trans ?_ h2
  have h3 : (1 : ℝ) ≤ (1 - u) ^ 2 * (UPWARD M).val := by
    have h5 : 1 - 2 * u ≤ (1 - u) ^ 2 := by nlinarith [mul_nonneg hu0 hu0]
    refine le_trans ?_ (mul_le_mul h5 hup.2.1 (by linarith) (sq_nonneg _))
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hkg
  rw [mul_one] at h4
  exact le_of_le_of_eq h4 (by ring)

/-- Line 43 passed. -/
private lemma way_one (M : ArithModel) {vA vB vC x1 m2 : Float64Val} (hx1 : x1.IsFin) (hx1p : 0 < x1.val)
    (hC0 : 0 ≤ vC.val) (hm0 : 0 < m2.val) (hmarg : (1 + u) ^ 2 ≤ (1 - u) ^ 3 * m2.val)
    (h1 : float64Zero.le (lowered M [M.mul_rn vA x1, vB.neg]))
    (h2 : float64Zero.le (lowered M [M.mul_rn vA x1, vB, M.mul_rn (M.mul_rn vC.neg (M.sqrt_rn x1)) m2]))
    (k_Ax : Monitor.small (vA.val * x1.val) (M.mul_rn vA x1) = false)
    (k_Cs : Monitor.small (vC.neg.val * (M.sqrt_rn x1).val) (M.mul_rn vC.neg (M.sqrt_rn x1)) = false)
    (k_Csu : Monitor.small ((M.mul_rn vC.neg (M.sqrt_rn x1)).val * m2.val)
      (M.mul_rn (M.mul_rn vC.neg (M.sqrt_rn x1)) m2) = false)
    (low1 : lowered.Kept M [M.mul_rn vA x1, vB.neg])
    (low2 : lowered.Kept M [M.mul_rn vA x1, vB, M.mul_rn (M.mul_rn vC.neg (M.sqrt_rn x1)) m2]) :
    vB.val ≤ vA.val * x1.val ∧ vC.val * Real.sqrt x1.val ≤ vA.val * x1.val + vB.val := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  set cs := M.mul_rn (M.mul_rn vC.neg (M.sqrt_rn x1)) m2 with hcsd
  set px := M.mul_rn vA x1 with hpxd
  have f1 := le_lowered_fin M h1
  have f2 := le_lowered_fin M h2
  have hk1 := (lowered.contract M _ (by simp) (by simp) low1).2 f1
  have hk2 := (lowered.contract M _ (by simp) (by simp) low2).2 f2
  have v1 := le_trans (le_zero_fin h1 f1) hk1.2.1
  have v2 := le_trans (le_zero_fin h2 f2) hk2.2.1
  have hpx : px.IsFin := hk1.1 _ (by simp)
  have hcs : cs.IsFin := hk2.1 _ (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val_neg, abs_neg] at v1 v2
  have hpxn := (near (mul_err M k_Ax hpx)).2
  have hpxl := (near (mul_err M k_Ax hpx)).1
  rw [← hpxd] at hpxn hpxl
  have hn1 := mul_nonneg hu0 (abs_nonneg px.val)
  have hn2 := mul_nonneg hu0 (abs_nonneg vB.val)
  have hn3 := mul_nonneg hu0 (abs_nonneg cs.val)
  have hBx : vB.val ≤ vA.val * x1.val := by
    have h6 := mul_err M k_Ax hpx
    rw [← hpxd] at h6
    have h := (abs_le.1 h6).2
    have h' : |vA.val * x1.val| ≤ 2 * |px.val| := by
      have h5 := abs_sub_abs_le_abs_sub (vA.val * x1.val) px.val
      rw [abs_sub_comm (vA.val * x1.val)] at h5
      have h7 : u * |vA.val * x1.val| ≤ 1 / 2 * |vA.val * x1.val| :=
        mul_le_mul_of_nonneg_right (le_trans hu (by norm_num)) (abs_nonneg _)
      linarith
    have h8 := mul_le_mul_of_nonneg_left h' hu0
    linarith
  refine ⟨hBx, ?_⟩
  -- the root and the product with it
  have hsx : (M.sqrt_rn x1).IsFin := by
    have h := (mul_rn_isFin_args M (mul_rn_isFin_args M hcs).1).2
    exact h
  have hxmin : (2 : ℝ) ^ (-1074 : ℤ) ≤ x1.val := by
    obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val hx1)
    have h5 : (0 : ℝ) < n := by
      rw [hn] at hx1p; exact (pos_iff_pos_of_mul_pos hx1p).2 etaMin_pos
    have h6 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 h5 : 0 < n)
    rw [hn, ← etaMin_eq]
    exact le_mul_of_one_le_left etaMin_nonneg h6
  have hroot : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt x1.val := by
    have h5 : (2 : ℝ) ^ (-537 : ℤ) ≤ Real.sqrt x1.val := by
      refine (Real.le_sqrt (zpow_pos (by norm_num) _).le hx1p.le).2 ?_
      refine le_of_eq_of_le ?_ hxmin
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h5
  have hsxge : (1 - u) * Real.sqrt x1.val ≤ (M.sqrt_rn x1).val := by
    rw [sqrt_rn_val M hsx]
    exact rn_ge_of_normal M hroot
  have ht := (mul_rn_isFin_args M hcs).1
  have hroot0 := Real.sqrt_nonneg x1.val
  have s1 : (M.mul_rn vC.neg (M.sqrt_rn x1)).val ≤ -((1 - u) * (vC.val * ((1 - u) * Real.sqrt x1.val))) := by
    refine neg_step (mul_err M k_Cs ht) ?_ (mul_nonneg hC0 (mul_nonneg one_sub_u_nonneg hroot0))
    rw [val_neg, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hsxge hC0)
  have q1 : 0 ≤ (1 - u) * (vC.val * ((1 - u) * Real.sqrt x1.val)) :=
    mul_nonneg one_sub_u_nonneg (mul_nonneg hC0 (mul_nonneg one_sub_u_nonneg hroot0))
  have s2 : cs.val ≤ -((1 - u) * ((1 - u) * (vC.val * ((1 - u) * Real.sqrt x1.val)) * m2.val)) := by
    refine neg_step (mul_err M k_Csu hcs) ?_ (mul_nonneg q1 hm0.le)
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right s1 hm0.le
  have s3 : vC.val * Real.sqrt x1.val ≤ -cs.val := by
    have h5 : (1 : ℝ) ≤ (1 - u) ^ 3 * m2.val := le_trans (one_le_pow₀ (by linarith)) hmarg
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hC0 hroot0)
    rw [mul_one] at h6
    have h7 : vC.val * Real.sqrt x1.val
        ≤ (1 - u) * ((1 - u) * (vC.val * ((1 - u) * Real.sqrt x1.val)) * m2.val) :=
      le_of_le_of_eq h6 (by ring)
    linarith
  linarith

private lemma square_ne_negInf (M : ArithModel) (a : Float64Val) : M.mul_rn a a ≠ .negInf := by
  intro h
  rcases a with ⟨x, hx⟩ | _ | _ | _
  · rw [mul_rn_finite M (a := .finite x hx) (b := .finite x hx) trivial trivial] at h
    change roundRNVal M.rn M.rn_mem (x * x) = .negInf at h
    unfold roundRNVal at h
    split at h
    · cases h
    rename_i h1
    split at h
    · cases h
    rename_i h2
    have h3 : x * x = 0 := le_antisymm (not_lt.1 h2) (mul_self_nonneg x)
    exact h1 (by rw [h3, rn_zero, abs_zero]; exact omegaMax_nonneg)
  all_goals simp [M.mul_rn_eq, ieeeMul] at h

/-- Line 44 passed. -/
private lemma way_two (M : ArithModel) {vA vB vC m2 : Float64Val} (hAf : vA.IsFin) (hBf : vB.IsFin)
    (hm : m2.IsFin) (hm0 : 0 < m2.val) (hmarg : (1 + u) ^ 2 ≤ (1 - u) ^ 3 * m2.val)
    (h1 : float64Zero.le vA) (h2 : float64Zero.le vB)
    (h3 : (M.mul_rn (M.mul_rn vC vC) m2).le (M.mul_rn (M.mul_rn (four M) vA) vB))
    (hfab : (M.mul_rn (M.mul_rn (four M) vA) vB).IsFin)
    (k_CC : Monitor.small (vC.val * vC.val) (M.mul_rn vC vC) = false)
    (k_CCu : Monitor.small ((M.mul_rn vC vC).val * m2.val) (M.mul_rn (M.mul_rn vC vC) m2) = false)
    (k_4A : Monitor.small ((four M).val * vA.val) (M.mul_rn (four M) vA) = false)
    (k_4AB : Monitor.small ((M.mul_rn (four M) vA).val * vB.val) (M.mul_rn (M.mul_rn (four M) vA) vB) = false) :
    0 ≤ vA.val ∧ 0 ≤ vB.val ∧ vC.val ^ 2 ≤ 4 * vA.val * vB.val := by
  have hu0 := u_nonneg
  have hfour := four_val M
  have ha0 := le_zero_fin h1 hAf
  have hb0 := le_zero_fin h2 hBf
  have hfa := (mul_rn_isFin_args M hfab).1
  have hlhsf : (M.mul_rn (M.mul_rn vC vC) m2).IsFin := by
    obtain ⟨y, hy, hey⟩ := exists_finite_of_isFin hfab
    have hcc : (M.mul_rn vC vC).IsFin := by
      have hne := square_ne_negInf M vC
      rcases hh : M.mul_rn vC vC with ⟨v, hv⟩ | _ | _ | _
      · trivial
      · exfalso
        obtain ⟨m', hm', he'⟩ := exists_finite_of_isFin hm
        have h0 : 0 < m' := by rwa [he'] at hm0
        rw [hh, hey, he'] at h3
        simp [M.mul_rn_eq, ieeeMul, h0, h0.ne', Float64Val.le] at h3
      · exact absurd hh hne
      · exfalso
        obtain ⟨m', hm', he'⟩ := exists_finite_of_isFin hm
        have h0 : 0 < m' := by rwa [he'] at hm0
        rw [hh, hey, he'] at h3
        simp [M.mul_rn_eq, ieeeMul, h0, h0.ne', Float64Val.le] at h3
    have h4 : NonNegOrInf (M.mul_rn (M.mul_rn vC vC) m2) := by
      refine nonNegOrInf_mul_rn M (nonNegOrInf_of_fin hcc ?_) (nonNegOrInf_of_fin hm hm0.le)
      rw [mul_rn_val M hcc]
      exact rn_nonneg M (mul_self_nonneg _)
    rw [hey] at h3
    rcases hh : M.mul_rn (M.mul_rn vC vC) m2 with ⟨v, hv⟩ | _ | _ | _
    · trivial
    · rw [hh] at h3; exact h3.elim
    · exact absurd hh h4.1
    · rw [hh] at h3; exact h3.elim
  have hcc := (mul_rn_isFin_args M hlhsf).1
  have hle : (M.mul_rn (M.mul_rn vC vC) m2).val ≤ (M.mul_rn (M.mul_rn (four M) vA) vB).val := by
    obtain ⟨y, hy, hey⟩ := exists_finite_of_isFin hfab
    obtain ⟨z, hz, hez⟩ := exists_finite_of_isFin hlhsf
    rw [hey, hez] at h3 ⊢; exact h3
  have l1 := pos_step (mul_err M k_CC hcc) le_rfl (mul_self_nonneg vC.val)
  have l2 := pos_step (q := (1 - u) * (vC.val * vC.val) * m2.val) (mul_err M k_CCu hlhsf)
    (mul_le_mul_of_nonneg_right l1 hm0.le)
    (mul_nonneg (mul_nonneg one_sub_u_nonneg (mul_self_nonneg _)) hm0.le)
  have r1 := (abs_le.1 (mul_err M k_4A hfa)).2
  rw [hfour.2, abs_of_nonneg (mul_nonneg (by norm_num) ha0)] at r1
  have r1' : (M.mul_rn (four M) vA).val ≤ (1 + u) * (4 * vA.val) := by linarith
  have r2 := (abs_le.1 (mul_err M k_4AB hfab)).2
  have hfa0 : 0 ≤ (M.mul_rn (four M) vA).val := by
    rw [mul_rn_val M hfa, hfour.2]; exact rn_nonneg M (mul_nonneg (by norm_num) ha0)
  rw [abs_of_nonneg (mul_nonneg hfa0 hb0)] at r2
  have r3 : (M.mul_rn (M.mul_rn (four M) vA) vB).val ≤ (1 + u) ^ 2 * (4 * vA.val * vB.val) := by
    have h5 : (M.mul_rn (M.mul_rn (four M) vA) vB).val ≤ (1 + u) * ((M.mul_rn (four M) vA).val * vB.val) := by
      linarith
    refine h5.trans ?_
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r1' hb0) one_add_u_pos.le) (by ring)
  refine ⟨ha0, hb0, ?_⟩
  have h7 : (1 + u) ^ 2 * vC.val ^ 2 ≤ (1 + u) ^ 2 * (4 * vA.val * vB.val) := by
    refine le_trans ?_ (le_trans l2 (hle.trans r3))
    have h8 : (1 - u) * ((1 - u) * (vC.val * vC.val) * m2.val) = (1 - u) ^ 2 * m2.val * (vC.val * vC.val) := by ring
    rw [h8]
    have h9 : (1 - u) ^ 3 * m2.val ≤ (1 - u) ^ 2 * m2.val :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one one_sub_u_nonneg one_sub_u_le_one (by norm_num)) hm0.le
    have h10 := mul_le_mul_of_nonneg_right (hmarg.trans h9) (mul_self_nonneg vC.val)
    exact le_of_eq_of_le (by ring) h10
  exact le_of_mul_le_mul_left h7 (pow_pos one_add_u_pos 2)

/-! ### The contract -/

/-- `A ≤ 𝐀` for the computed `A`. -/
private lemma A_le (M : ArithModel) {e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa : Float64Val}
    (gp_nonneg : 0 ≤ gp.val) (kappa_nonneg : 0 ≤ kappa.val) (hellp : 0 < ell.val)
    (eom_x1 : Monitor.small (e_om.val * x1.val) (M.mul_rn e_om x1) = false)
    (low_om : lowered.Kept M [a_om, lam.neg, c0.neg, M.mul_rn e_om x1])
    (k1 : Monitor.small ((half M).neg.val * kappa.val) (M.mul_rn (half M).neg kappa) = false)
    (k2 : Monitor.small ((M.mul_rn (half M).neg kappa).val * gp.val) (pointwise_test.halfKG M kappa gp) = false)
    (k3 : Monitor.small ((pointwise_test.halfKG M kappa gp).val * ell.val)
      (M.mul_rn (pointwise_test.halfKG M kappa gp) ell) = false)
    (k4 : Monitor.small ((M.mul_rn (pointwise_test.halfKG M kappa gp) ell).val * (UPWARD M).val)
      (pointwise_test.termA M kappa gp ell) = false)
    (two_min : Monitor.small (float64Two.val * (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1)).val)
      (M.mul_rn float64Two (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1))) = false)
    (e_x2 : Monitor.small (e.val * x2.val) (M.mul_rn e x2) = false)
    (low_A : lowered.Kept M [a_s, pointwise_test.termA M kappa gp ell, c1.neg, g_D.neg,
      M.mul_rn float64Two (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1)), M.mul_rn e x2])
    (hAf : (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa).IsFin) :
    (∀ t ∈ [a_om, a_s, lam, gp, ell, c0, c1, g_D, x1, x2, e, e_om, kappa], t.IsFin) ∧
    (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa).val ≤
      a_s.val - kappa.val / 2 * gp.val * ell.val - c1.val - g_D.val
        + 2 * min (a_om.val - lam.val - c0.val + e_om.val * x1.val) 0 + e.val * x2.val := by
  have hAt := lowered.terms_isFin M (ts := [a_s, pointwise_test.termA M kappa gp ell, c1.neg, g_D.neg,
    M.mul_rn float64Two (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1)), M.mul_rn e x2]) hAf
  have has : a_s.IsFin := hAt _ (by simp)
  have htA : (pointwise_test.termA M kappa gp ell).IsFin := hAt _ (by simp)
  have hc1 : c1.IsFin := isFin_neg_iff.1 (hAt c1.neg (by simp))
  have hgD : g_D.IsFin := isFin_neg_iff.1 (hAt g_D.neg (by simp))
  have h2min : (M.mul_rn float64Two (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1))).IsFin := hAt _ (by simp)
  have hex2 : (M.mul_rn e x2).IsFin := hAt _ (by simp)
  have ht3 := (mul_rn_isFin_args M htA).1
  have ht2 : (pointwise_test.halfKG M kappa gp).IsFin := (mul_rn_isFin_args M ht3).1
  have hell : ell.IsFin := (mul_rn_isFin_args M ht3).2
  have ht1 : (M.mul_rn (half M).neg kappa).IsFin := (mul_rn_isFin_args M ht2).1
  have hgp : gp.IsFin := (mul_rn_isFin_args M ht2).2
  have hkappa : kappa.IsFin := (mul_rn_isFin_args M ht1).2
  have hmin : (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1)).IsFin := (mul_rn_isFin_args M h2min).2
  have hAomf : (pointwise_test.A_om M a_om lam c0 e_om x1).IsFin := fin_of_npMin0 hmin (lowered.ne_posInf M _)
  have hAomt := lowered.terms_isFin M (ts := [a_om, lam.neg, c0.neg, M.mul_rn e_om x1]) hAomf
  have haom : a_om.IsFin := hAomt _ (by simp)
  have hlam : lam.IsFin := isFin_neg_iff.1 (hAomt lam.neg (by simp))
  have hc0 : c0.IsFin := isFin_neg_iff.1 (hAomt c0.neg (by simp))
  have heomx1 : (M.mul_rn e_om x1).IsFin := hAomt _ (by simp)
  have heomf := (mul_rn_isFin_args M heomx1).1
  have hx1 := (mul_rn_isFin_args M heomx1).2
  have hef := (mul_rn_isFin_args M hex2).1
  have hx2 := (mul_rn_isFin_args M hex2).2
  refine ⟨?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have etA := termA_le M gp_nonneg kappa_nonneg hellp k1 k2 k3 k4 htA
  have self' : ∀ t : Float64Val, t.val ≤ t.val + 90000 * u * |t.val| := fun t => self_le t le_rfl
  have neg' : ∀ t : Float64Val, t.neg.val ≤ -t.val + 90000 * u * |t.neg.val| := fun t => self_le _ (val_neg t).le
  have hAomle : (pointwise_test.A_om M a_om lam c0 e_om x1).val
      ≤ a_om.val - lam.val - c0.val + e_om.val * x1.val := by
    have h := lowered_le M (ts := [a_om, lam.neg, c0.neg, M.mul_rn e_om x1])
      (taus := [a_om.val, -lam.val, -c0.val, e_om.val * x1.val]) (by simp) (by simp) low_om hAomf
      (.cons (self' _) (.cons (neg' _) (.cons (neg' _)
        (.cons (near (mul_err M eom_x1 heomx1)).1 .nil))))
    simp only [List.sum_cons, List.sum_nil, add_zero] at h
    exact le_trans h (le_of_eq (by ring))
  have h2m : (M.mul_rn float64Two (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1))).val
      ≤ 2 * min (a_om.val - lam.val - c0.val + e_om.val * x1.val) 0
        + 90000 * u * |(M.mul_rn float64Two (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1))).val| := by
    have h := (near (mul_err M two_min h2min)).1
    rw [val_float64Two] at h
    refine h.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _)
    rw [(npMin0_of_fin hAomf).2]; exact min_le_min_right 0 hAomle
  have h := lowered_le M (ts := [a_s, pointwise_test.termA M kappa gp ell, c1.neg, g_D.neg,
      M.mul_rn float64Two (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1)), M.mul_rn e x2])
    (taus := [a_s.val, -(kappa.val / 2 * gp.val * ell.val), -c1.val, -g_D.val,
      2 * min (a_om.val - lam.val - c0.val + e_om.val * x1.val) 0, e.val * x2.val])
    (by simp) (by simp) low_A hAf
    (.cons (self' _) (.cons (self_le _ etA) (.cons (neg' _) (.cons (neg' _)
      (.cons h2m (.cons (near (mul_err M e_x2 hex2)).1 .nil))))))
  simp only [List.sum_cons, List.sum_nil, add_zero] at h
  exact le_trans h (le_of_eq (by ring))

/-- `B ≤ 𝐁` for the computed `B`. -/
private lemma B_le (M : ArithModel) {a_v gp ell c2 kappa : Float64Val} (gp_nonneg : 0 ≤ gp.val)
    (kappa_nonneg : 0 ≤ kappa.val) (hell : ell.IsFin) (hellp : 0 < ell.val)
    (k1 : Monitor.small ((half M).neg.val * kappa.val) (M.mul_rn (half M).neg kappa) = false)
    (k2 : Monitor.small ((M.mul_rn (half M).neg kappa).val * gp.val) (pointwise_test.halfKG M kappa gp) = false)
    (k3 : Monitor.small ((pointwise_test.halfKG M kappa gp).val / ell.val)
      (M.div_rn (pointwise_test.halfKG M kappa gp) ell) = false)
    (k4 : Monitor.small ((M.div_rn (pointwise_test.halfKG M kappa gp) ell).val * (UPWARD M).val)
      (pointwise_test.termB M kappa gp ell) = false)
    (low_B : lowered.Kept M [a_v, pointwise_test.termB M kappa gp ell, c2.neg])
    (hBf : (pointwise_test.B M a_v gp ell c2 kappa).IsFin) :
    a_v.IsFin ∧ c2.IsFin ∧
    (pointwise_test.B M a_v gp ell c2 kappa).val ≤ a_v.val - kappa.val / 2 * gp.val / ell.val - c2.val := by
  have hBt := lowered.terms_isFin M (ts := [a_v, pointwise_test.termB M kappa gp ell, c2.neg]) hBf
  have hav : a_v.IsFin := hBt _ (by simp)
  have htB : (pointwise_test.termB M kappa gp ell).IsFin := hBt _ (by simp)
  have hc2 : c2.IsFin := isFin_neg_iff.1 (hBt c2.neg (by simp))
  have etB := termB_le M gp_nonneg kappa_nonneg hell hellp k1 k2 k3 k4 htB
  have h := lowered_le M (ts := [a_v, pointwise_test.termB M kappa gp ell, c2.neg])
    (taus := [a_v.val, -(kappa.val / 2 * gp.val / ell.val), -c2.val]) (by simp) (by simp) low_B hBf
    (.cons (self_le _ le_rfl) (.cons (self_le _ etB) (.cons (self_le _ (val_neg c2).le) .nil)))
  simp only [List.sum_cons, List.sum_nil, add_zero] at h
  exact ⟨hav, hc2, le_trans h (le_of_eq (by ring))⟩

/-- If lines 43-44 pass, then `A`, `B`, `C` are finite. -/
private lemma verdict_fin (M : ArithModel) {vA vB vC x1 m2 m2' e e_om : Float64Val}
    (hm' : m2'.IsFin) (hm'0 : 0 < m2'.val)
    (no_overflow : vA.IsFin → vB.IsFin → (M.mul_rn (M.mul_rn (four M) vA) vB).IsFin)
    (hA : float64Zero.le vA → vA.IsFin) (hB : float64Zero.le vB → vB.IsFin)
    (h : pointwise_test.verdict M m2 m2' e e_om vA vB vC x1 (M.mul_rn (M.mul_rn vC.neg (M.sqrt_rn x1)) m2)) :
    vA.IsFin ∧ vB.IsFin ∧ vC.IsFin := by
  rcases h.2.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have hf1 := lowered.terms_isFin M (le_lowered_fin M h1)
    have hf2 := lowered.terms_isFin M (le_lowered_fin M h2)
    have hpx := hf1 (M.mul_rn vA x1) List.mem_cons_self
    have hnb := hf1 vB.neg (List.mem_cons_of_mem _ List.mem_cons_self)
    have hcs := hf2 (M.mul_rn (M.mul_rn vC.neg (M.sqrt_rn x1)) m2)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ⟨(mul_rn_isFin_args M hpx).1, isFin_neg_iff.1 hnb,
      isFin_neg_iff.1 (mul_rn_isFin_args M (mul_rn_isFin_args M hcs).1).1⟩
  · have hfa := hA h1
    have hfb := hB h2
    have hfab := no_overflow hfa hfb
    refine ⟨hfa, hfb, ?_⟩
    obtain ⟨y, hy, hey⟩ := exists_finite_of_isFin hfab
    obtain ⟨m', hm'', he'⟩ := exists_finite_of_isFin hm'
    have h0 : 0 < m' := by rwa [he'] at hm'0
    rcases hc : vC with ⟨v, hv⟩ | _ | _ | _
    · trivial
    all_goals
      exfalso
      rw [hc, hey, he'] at h3
      simp [M.mul_rn_eq, ieeeMul, h0, h0.ne', Float64Val.le] at h3

/-- If `pointwise_test` returns true, then all arguments are finite, `e ≥ 0`, `e_om ≥ 0`, and there is `σ ≥ 0`, made
only from the arguments, with `𝐀 ≥ σ`, `𝐁 + σ x1 ≥ 0`, `(kappa g0)² ≤ 4 (𝐀 - σ)(𝐁 + σ x1)`; the three stay true with
the same `σ` if `𝐀`, `𝐁` or `x1` grow or the product `kappa g0` shrinks. `𝐀` and `𝐁` are the exact numbers of the
page. The page also assumes `lam`, `x2`, `g_D` and the charges `≥ 0`; this is not needed. -/
theorem pointwise_test.contract (M : ArithModel)
    {e e_om a_om a_s a_v lam g0 gp ell c0 c1 c2 g_D x1 x2 kappa : Float64Val}
    -- page, `pointwise_test`, Assumes: signs (callers: lines 55, 86, 87, 119, 172-174, 198-202)
    (g0_nonneg : 0 ≤ g0.val) (gp_nonneg : 0 ≤ gp.val) (ell_pos : ell.IsFin → 0 < ell.val)
    -- page, second item: `x1 > 0` (lines 119 and 201; `exterior_labels`)
    (x1_pos : x1.IsFin → 0 < x1.val)
    -- page: `kappa ≥ 0` (the caller passes `kappa_7`)
    (kappa_nonneg : 0 ≤ kappa.val)
    -- page, third item: nothing is lost by underflow (test: range monitor, `exterior/stage.py:35-42`)
    (kept : pointwise_test.Kept M e e_om a_om a_s a_v lam g0 gp ell c0 c1 c2 g_D x1 x2 kappa)
    -- page, third item: none overflows. Only `4 * A * B` is needed (test: range monitor, overflow reports)
    (no_overflow :
      (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa).IsFin →
      (pointwise_test.B M a_v gp ell c2 kappa).IsFin →
      (M.mul_rn (M.mul_rn (four M) (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa))
        (pointwise_test.B M a_v gp ell c2 kappa)).IsFin)
    {r : Prop} (call : r ∈ pointwise_test M e e_om a_om a_s a_v lam g0 gp ell c0 c1 c2 g_D x1 x2 kappa)
    (passed : r) :
    (∀ t ∈ [e, e_om, a_om, a_s, a_v, lam, g0, gp, ell, c0, c1, c2, g_D, x1, x2, kappa], t.IsFin) ∧
    0 ≤ e.val ∧ 0 ≤ e_om.val ∧
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ A' B' x' c' : ℝ,
      a_s.val - kappa.val / 2 * gp.val * ell.val - c1.val - g_D.val
          + 2 * min (a_om.val - lam.val - c0.val + e_om.val * x1.val) 0 + e.val * x2.val ≤ A' →
      a_v.val - kappa.val / 2 * gp.val / ell.val - c2.val ≤ B' →
      x1.val ≤ x' → 0 ≤ c' → c' ≤ kappa.val * g0.val →
      σ ≤ A' ∧ 0 ≤ B' + σ * x' ∧ c' ^ 2 ≤ 4 * (A' - σ) * (B' + σ * x') := by
  obtain ⟨m2, hm2, m2', hm2', hr⟩ := call
  have hr' : r = pointwise_test.verdict M m2 m2' e e_om
      (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa)
      (pointwise_test.B M a_v gp ell c2 kappa) (pointwise_test.C M kappa g0) x1
      (M.mul_rn (M.mul_rn (pointwise_test.C M kappa g0).neg (M.sqrt_rn x1)) m2) := hr
  rw [hr'] at passed
  have hm := pow_facts M hm2
  have hm' := pow_facts M hm2'
  have hfin := verdict_fin M hm'.1 hm'.2.1 no_overflow (fun h => le_lowered_fin M h)
    (fun h => le_lowered_fin M h) passed
  obtain ⟨hAf, hBf, hCf⟩ := hfin
  obtain ⟨he, heom, hbr⟩ := passed
  have hg0 : g0.IsFin := (mul_rn_isFin_args M (mul_rn_isFin_args M hCf).1).2
  have hkappa : kappa.IsFin := (mul_rn_isFin_args M (mul_rn_isFin_args M hCf).1).1
  have ht2 : (pointwise_test.termB M kappa gp ell).IsFin := by
    have hBt := lowered.terms_isFin M (ts := [a_v, pointwise_test.termB M kappa gp ell, c2.neg]) hBf
    exact hBt _ (by simp)
  have hell : ell.IsFin := by
    have hAt := lowered.terms_isFin M (ts := [a_s, pointwise_test.termA M kappa gp ell, c1.neg, g_D.neg,
      M.mul_rn float64Two (npMin0 (pointwise_test.A_om M a_om lam c0 e_om x1)), M.mul_rn e x2]) hAf
    have htA : (pointwise_test.termA M kappa gp ell).IsFin := hAt _ (by simp)
    exact (mul_rn_isFin_args M (mul_rn_isFin_args M htA).1).2
  have hellp := ell_pos hell
  have hA := A_le M gp_nonneg kappa_nonneg hellp kept.eom_x1 kept.low_om kept.half_kappa kept.times_gp
    kept.times_ell kept.up_A kept.two_min kept.e_x2 kept.low_A hAf
  have hB := B_le M gp_nonneg kappa_nonneg hell hellp kept.half_kappa kept.times_gp kept.by_ell kept.up_B
    kept.low_B hBf
  have hx1 : x1.IsFin := hA.1 x1 (by simp)
  have hx1p := x1_pos hx1
  have hef : e.IsFin := hA.1 e (by simp)
  have heomf : e_om.IsFin := hA.1 e_om (by simp)
  have hkg : 0 ≤ kappa.val * g0.val := mul_nonneg kappa_nonneg g0_nonneg
  have hCge := C_ge M hkg kept.kappa_g0 kept.up_C hCf
  have hC0 := hkg.trans hCge
  have hcase : ((pointwise_test.B M a_v gp ell c2 kappa).val
          ≤ (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa).val * x1.val ∧
        (pointwise_test.C M kappa g0).val * Real.sqrt x1.val
          ≤ (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa).val * x1.val
            + (pointwise_test.B M a_v gp ell c2 kappa).val) ∨
      (0 ≤ (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa).val ∧
        0 ≤ (pointwise_test.B M a_v gp ell c2 kappa).val ∧
        (pointwise_test.C M kappa g0).val ^ 2
          ≤ 4 * (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa).val
            * (pointwise_test.B M a_v gp ell c2 kappa).val) := by
    rcases hbr with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl (way_one M hx1 hx1p hC0 hm.2.1 hm.2.2 h1 h2 kept.A_x1 kept.C_sqrt (kept.C_sqrt_up m2 hm2)
        kept.low_one (kept.low_two m2 hm2))
    · exact Or.inr (way_two M hAf hBf hm'.1 hm'.2.1 hm'.2.2 h1 h2 h3 (no_overflow hAf hBf) kept.C_C
        (kept.C_C_up m2' hm2') kept.four_A kept.four_A_B)
  refine ⟨?_, le_zero_fin he hef, le_zero_fin heom heomf, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hef
    · exact heomf
    · exact hA.1 _ (by simp)
    · exact hA.1 _ (by simp)
    · exact hB.1
    · exact hA.1 _ (by simp)
    · exact hg0
    · exact hA.1 _ (by simp)
    · exact hell
    · exact hA.1 _ (by simp)
    · exact hA.1 _ (by simp)
    · exact hB.2.1
    · exact hA.1 _ (by simp)
    · exact hx1
    · exact hA.1 _ (by simp)
    · exact hkappa
  obtain ⟨σ, hσ, h⟩ := sigma_of hx1p hC0 hcase
  exact ⟨σ, hσ, fun A' B' x' c' hA' hB' hx' hc' hcc =>
    h A' B' x' c' (hA.2.trans hA') (hB.2.2.trans hB') hx' hc' (hcc.trans hCge)⟩

/-! ### The assumptions can hold together

All numbers 0, only `ell = 1` and `x1 = 1`. Every step is exact and the test is passed. -/

private lemma zero_of {a : Float64Val} (hf : a.IsFin) (hv : a.val = 0) : a = float64Zero :=
  eq_of_isFin_val hf isFin_float64Zero (by rw [hv, val_float64Zero])

private lemma neg_zero64 : float64Zero.neg = float64Zero :=
  zero_of (isFin_neg_iff.2 isFin_float64Zero) (by rw [val_neg, val_float64Zero, neg_zero])

private lemma abs_zero64 : float64Zero.abs = float64Zero :=
  zero_of (isFin_abs_iff.2 isFin_float64Zero) (by rw [val_abs, val_float64Zero, abs_zero])

private lemma sub_zero64 (M : ArithModel) : M.sub_rn float64Zero float64Zero = float64Zero := by
  have h : (M.sub_rn float64Zero float64Zero).IsFin := by
    rw [sub_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, sub_zero, roundRNVal_isFin_iff,
      rn_zero, abs_zero]
    exact omegaMax_nonneg
  exact zero_of h (by rw [sub_rn_val M h, val_float64Zero, sub_zero, rn_zero])

private lemma foldl_zero (M : ArithModel) (f : Float64Val → Float64Val) :
    ∀ ts : List Float64Val, (∀ t ∈ ts, f t = float64Zero) →
      ts.foldl (fun acc t => M.add_rn acc (f t)) float64Zero = float64Zero := by
  intro ts
  induction ts with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    rw [List.foldl_cons, h a List.mem_cons_self, add_rn_zero_zero]
    exact ih fun t ht => h t (List.mem_cons_of_mem _ ht)

private lemma delta_fin (M : ArithModel) : (delta M).IsFin :=
  (lit_val M (x := 1 / 10 ^ 11) (by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) one_le_omegaMax)).1

private lemma lowered_zero (M : ArithModel) (ts : List Float64Val) (h : ∀ t ∈ ts, t = float64Zero) :
    lowered M ts = float64Zero := by
  have h1 : lowered.total M ts = float64Zero := foldl_zero M (fun t => t) ts h
  have h2 : lowered.size M ts = float64Zero :=
    foldl_zero M Float64Val.abs ts fun t ht => by rw [h t ht, abs_zero64]
  unfold lowered
  rw [h1, h2, mul_rn_zero_right M (delta_fin M), sub_zero64]

private lemma small_zero {x : ℝ} {r : Float64Val} (h : x = 0) : Monitor.small x r = false :=
  (Monitor.small_eq_false _ _).2 fun _ _ => h

/-- The assumptions of `pointwise_test.contract` can hold together, and the test can be passed. -/
example (M : ArithModel) : ∃ r,
    r ∈ pointwise_test M float64Zero float64Zero float64Zero float64Zero float64Zero float64Zero float64Zero
      float64Zero float64One float64Zero float64Zero float64Zero float64Zero float64One float64Zero float64Zero ∧
    r ∧
    pointwise_test.Kept M float64Zero float64Zero float64Zero float64Zero float64Zero float64Zero float64Zero
      float64Zero float64One float64Zero float64Zero float64Zero float64Zero float64One float64Zero float64Zero ∧
    (M.mul_rn (M.mul_rn (four M) (pointwise_test.A M float64Zero float64Zero float64Zero float64Zero float64Zero
        float64Zero float64One float64Zero float64Zero float64Zero float64One float64Zero float64Zero))
      (pointwise_test.B M float64Zero float64Zero float64One float64Zero float64Zero)).IsFin := by
  have hup := (up_bounds M).1
  have hhalf := (half_val M).1
  have hfour := (four_val M).1
  have m00 : M.mul_rn float64Zero float64Zero = float64Zero := mul_rn_zero_left M isFin_float64Zero
  have m01 : M.mul_rn float64Zero float64One = float64Zero := mul_rn_zero_left M isFin_float64One
  have mup : M.mul_rn float64Zero (UPWARD M) = float64Zero := mul_rn_zero_left M hup
  have mtwo : M.mul_rn float64Two float64Zero = float64Zero := mul_rn_zero_right M trivial
  have mfour : M.mul_rn (four M) float64Zero = float64Zero := mul_rn_zero_right M hfour
  have d01 : M.div_rn float64Zero float64One = float64Zero := by
      have h1 : float64One.val ≠ 0 := by simp [float64One, Float64Val.val]
      have h : (M.div_rn float64Zero float64One).IsFin := by
        rw [div_rn_finite M isFin_float64Zero isFin_float64One h1, val_float64Zero, zero_div,
          roundRNVal_isFin_iff, rn_zero, abs_zero]
        exact omegaMax_nonneg
      refine zero_of h ?_
      rw [div_rn_finite M isFin_float64Zero isFin_float64One h1] at h ⊢
      rw [roundRNVal_val M h, val_float64Zero, zero_div, rn_zero]
  have hAom : pointwise_test.A_om M float64Zero float64Zero float64Zero float64Zero float64One = float64Zero := by
    refine lowered_zero M _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, neg_zero64, m01] at ht
    rcases ht with h | h | h | h <;> exact h
  have hmin : npMin0 float64Zero = float64Zero :=
    zero_of (npMin0_of_fin isFin_float64Zero).1 (by rw [(npMin0_of_fin isFin_float64Zero).2, val_float64Zero, min_self])
  have hKG : pointwise_test.halfKG M float64Zero float64Zero = float64Zero := by
    unfold pointwise_test.halfKG
    rw [mul_rn_zero_right M (isFin_neg_iff.2 hhalf), m00]
  have htA : pointwise_test.termA M float64Zero float64Zero float64One = float64Zero := by
    unfold pointwise_test.termA
    rw [hKG, m01, mup]
  have htB : pointwise_test.termB M float64Zero float64Zero float64One = float64Zero := by
    unfold pointwise_test.termB
    rw [hKG, d01, mup]
  have hA : pointwise_test.A M float64Zero float64Zero float64Zero float64Zero float64Zero float64Zero float64One
      float64Zero float64Zero float64Zero float64One float64Zero float64Zero = float64Zero := by
    refine lowered_zero M _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, htA, hAom, hmin, neg_zero64, m00, mtwo] at ht
    rcases ht with h | h | h | h | h | h <;> exact h
  have hB : pointwise_test.B M float64Zero float64Zero float64One float64Zero float64Zero = float64Zero := by
    refine lowered_zero M _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, htB, neg_zero64] at ht
    rcases ht with h | h | h <;> exact h
  have hC : pointwise_test.C M float64Zero float64Zero = float64Zero := by
    unfold pointwise_test.C
    rw [m00, mup]
  have hroot : (M.sqrt_rn float64One).IsFin := by
    have e : M.sqrt_rn float64One = float64One := by
      rw [M.sqrt_rn_eq]
      simp [float64One, roundRNVal_eq_self M isFloat64_one]
    rw [e]; exact isFin_float64One
  have mroot : M.mul_rn float64Zero (M.sqrt_rn float64One) = float64Zero := mul_rn_zero_left M hroot
  have htC : ∀ m2 : Float64Val, m2.IsFin →
      pointwise_test.termC M m2 float64Zero float64Zero float64One = float64Zero := by
    intro m2 hm2
    unfold pointwise_test.termC
    rw [hC, neg_zero64, mroot, mul_rn_zero_left M hm2]
  have one : u ≤ 1000 * u := by have := u_nonneg; linarith
  obtain ⟨m2, hm2⟩ := Lib.exists_rel (ok := True) (y := (UPWARD M).val ^ 2) one
  have hm2f := (pow_facts M hm2).1
  have v0 : float64Zero.val = 0 := val_float64Zero
  have le00 : float64Zero.le float64Zero := le_refl (0 : ℝ)
  have low2 : ∀ a b c : Float64Val, a = float64Zero → b = float64Zero → c = float64Zero →
      lowered M [a, b, c] = float64Zero := fun a b c ha hb hc => by
    refine lowered_zero M _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, ha, hb, hc] at ht
    rcases ht with h | h | h <;> exact h
  have low1 : ∀ a b : Float64Val, a = float64Zero → b = float64Zero → lowered M [a, b] = float64Zero := fun a b ha hb => by
    refine lowered_zero M _ fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, ha, hb] at ht
    rcases ht with h | h <;> exact h
  have kept0 : ∀ ts : List Float64Val, (∀ t ∈ ts, t = float64Zero) → lowered.Kept M ts := by
    intro ts h
    refine small_zero ?_
    have e : lowered.size M ts = float64Zero :=
      foldl_zero M Float64Val.abs ts fun t ht => by rw [h t ht, abs_zero64]
    rw [e, v0, mul_zero]
  refine ⟨_, ⟨m2, hm2, m2, hm2, rfl⟩, ?_, ?_, ?_⟩
  · rw [hA, hB, hC, htC m2 hm2f]
    refine ⟨le00, le00, Or.inr ⟨le00, le00, ?_⟩⟩
    rw [m00, mul_rn_zero_left M hm2f, mfour, m00]
    exact le00
  · constructor
    case eom_x1 => exact small_zero (by rw [v0, zero_mul])
    case low_om =>
      refine kept0 _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, neg_zero64, m01] at ht
      rcases ht with h | h | h | h <;> exact h
    case half_kappa => exact small_zero (by rw [v0, mul_zero])
    case times_gp => exact small_zero (by rw [v0, mul_zero])
    case times_ell => exact small_zero (by rw [hKG, v0, zero_mul])
    case up_A => exact small_zero (by rw [hKG, m01, v0, zero_mul])
    case two_min => exact small_zero (by rw [hAom, hmin, v0, mul_zero])
    case e_x2 => exact small_zero (by rw [v0, zero_mul])
    case low_A =>
      refine kept0 _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, htA, hAom, hmin, neg_zero64, m00, mtwo] at ht
      rcases ht with h | h | h | h | h | h <;> exact h
    case by_ell => exact small_zero (by rw [hKG, v0, zero_div])
    case up_B => exact small_zero (by rw [hKG, d01, v0, zero_mul])
    case low_B =>
      refine kept0 _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, htB, neg_zero64] at ht
      rcases ht with h | h | h <;> exact h
    case kappa_g0 => exact small_zero (by rw [v0, mul_zero])
    case up_C => exact small_zero (by rw [m00, v0, zero_mul])
    case A_x1 => exact small_zero (by rw [hA, v0, zero_mul])
    case C_sqrt => exact small_zero (by rw [hC, neg_zero64, v0, zero_mul])
    case C_sqrt_up =>
      intro m _
      exact small_zero (by rw [hC, neg_zero64, mroot, v0, zero_mul])
    case low_one =>
      refine kept0 _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, hA, hB, neg_zero64, m01] at ht
      rcases ht with h | h <;> exact h
    case low_two =>
      intro m hm
      refine kept0 _ fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, hA, hB, htC m (pow_facts M hm).1, m01] at ht
      rcases ht with h | h | h <;> exact h
    case C_C => exact small_zero (by rw [hC, v0, mul_zero])
    case C_C_up =>
      intro m _
      exact small_zero (by rw [hC, m00, v0, zero_mul])
    case four_A => exact small_zero (by rw [hA, v0, mul_zero])
    case four_A_B => exact small_zero (by rw [hB, v0, mul_zero])
  · rw [hA, hB, mfour, m00]
    exact isFin_float64Zero

/-! ## `exterior_labels` (lines 59-286)

Only the steps that `LEAN_SCOPE.md` names: line 89, the row sums (95-105), the first test (108-124), the mesh bounds (133-139,
146-174), the second test (184-205), all larger `n` (210-213) and the tests outside the square (231-278). One
certificate cell `K`; the arrays of the mesh are entry by entry. -/

/-! ### The pointwise condition (P) of the page -/

/-- `𝒜` of the page: the factor of `|s|²`. `aω aS h e` are the four exact coefficients, `lam gp` the numbers of the
field, `rho` the distance to the axis. -/
noncomputable def formA (h e aω aS lam gp rho ell ch0 ch1 γ : ℝ) (k : ℕ) : ℝ :=
  aS - Real.sqrt (7 / 2) / 2 * gp * ell - ch1 - γ
    + 2 * min (aω - lam - ch0 + e * (((k : ℝ) - 1) ^ 2 / rho ^ 2)) 0
    + h * (((k : ℝ) - 2) ^ 2 / rho ^ 2)

/-- `𝒱` of the page: the factor of `|v|²`; `vB` is `(s/L0)² B°`. -/
noncomputable def formV (vB gp ell ch2 : ℝ) : ℝ := vB - Real.sqrt (7 / 2) / 2 * gp / ell - ch2

/-- (P) of the page with the number `σ`. -/
def PointP (h e aω aS vB lam gp g0 rho ell ch0 ch1 ch2 γ : ℝ) (k : ℕ) (σ : ℝ) : Prop :=
  0 ≤ h ∧ 0 ≤ e ∧ 0 ≤ σ ∧ σ ≤ formA h e aω aS lam gp rho ell ch0 ch1 γ k ∧
  0 ≤ formV vB gp ell ch2 + σ * (((k : ℝ) - 1) ^ 2 / rho ^ 2) ∧
  7 / 2 * g0 ^ 2 ≤ 4 * (formA h e aω aS lam gp rho ell ch0 ch1 γ k - σ)
    * (formV vB gp ell ch2 + σ * (((k : ℝ) - 1) ^ 2 / rho ^ 2))

/-- What (P) is for: with `X = |s|`, `Y = |v|` and `|v| ≤ rho |s| / (k - 1)` the form of the page is `≥ 0`. -/
theorem PointP.form {h e aω aS vB lam gp g0 rho ell ch0 ch1 ch2 γ σ : ℝ} {k : ℕ}
    (p : PointP h e aω aS vB lam gp g0 rho ell ch0 ch1 ch2 γ k σ) (g0_nonneg : 0 ≤ g0) (k_pos : 1 ≤ k)
    (rho_pos : 0 < rho) {X Y : ℝ} (Y_nonneg : 0 ≤ Y) (X_ge : ((k : ℝ) - 1) * Y / rho ≤ X) :
    0 ≤ formA h e aω aS lam gp rho ell ch0 ch1 γ k * X ^ 2 + formV vB gp ell ch2 * Y ^ 2
      - Real.sqrt (7 / 2) * g0 * X * Y := by
  obtain ⟨_, _, σ0, hA, hB, hprod⟩ := p
  have k1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k_pos
    linarith
  have low : 0 ≤ ((k : ℝ) - 1) * Y / rho := div_nonneg (mul_nonneg k1 Y_nonneg) rho_pos.le
  have X0 : 0 ≤ X := low.trans X_ge
  have sq : σ * (((k : ℝ) - 1) ^ 2 / rho ^ 2) * Y ^ 2 ≤ σ * X ^ 2 := by
    have e1 : σ * (((k : ℝ) - 1) ^ 2 / rho ^ 2) * Y ^ 2 = σ * (((k : ℝ) - 1) * Y / rho) ^ 2 := by
      rw [div_pow, mul_pow]; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low X_ge 2) σ0
  set A := formA h e aω aS lam gp rho ell ch0 ch1 γ k
  set V := formV vB gp ell ch2
  set W := σ * (((k : ℝ) - 1) ^ 2 / rho ^ 2) with hW
  have α0 : 0 ≤ A - σ := by linarith
  have key : Real.sqrt (7 / 2) * g0 * X * Y ≤ (A - σ) * X ^ 2 + (V + W) * Y ^ 2 := by
    have r0 : 0 ≤ (A - σ) * X ^ 2 + (V + W) * Y ^ 2 :=
      add_nonneg (mul_nonneg α0 (sq_nonneg _)) (mul_nonneg hB (sq_nonneg _))
    refine le_of_pow_le_pow_left₀ two_ne_zero r0 ?_
    have e1 : (Real.sqrt (7 / 2) * g0 * X * Y) ^ 2 = 7 / 2 * g0 ^ 2 * (X ^ 2 * Y ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_right hprod (mul_nonneg (sq_nonneg X) (sq_nonneg Y))).trans ?_
    nlinarith [sq_nonneg ((A - σ) * X ^ 2 - (V + W) * Y ^ 2)]
  have e2 : A * X ^ 2 + V * Y ^ 2 = (A - σ) * X ^ 2 + (V + W) * Y ^ 2 + (σ * X ^ 2 - W * Y ^ 2) := by ring
  rw [e2]
  linarith

/-- From the conclusion of `pointwise_test.contract` (the hypothesis `H`, for the computed numbers) to (P) at one
point: steps 1 of the page. `k` may be any number with `x1 ≤ (k-1)²/rho²`. -/
private lemma step1 {e eom aom as_ av lam g0 gp ell c0 c1 c2 gD x1 x2 kap σ : ℝ} (σ0 : 0 ≤ σ)
    (H : ∀ A' B' x' c' : ℝ,
      as_ - kap / 2 * gp * ell - c1 - gD + 2 * min (aom - lam - c0 + eom * x1) 0 + e * x2 ≤ A' →
      av - kap / 2 * gp / ell - c2 ≤ B' → x1 ≤ x' → 0 ≤ c' → c' ≤ kap * g0 →
      σ ≤ A' ∧ 0 ≤ B' + σ * x' ∧ c' ^ 2 ≤ 4 * (A' - σ) * (B' + σ * x'))
    (e0 : 0 ≤ e) (eom0 : 0 ≤ eom) (x10 : 0 ≤ x1) (x20 : 0 ≤ x2) (gp0 : 0 ≤ gp) (ell0 : 0 < ell)
    {hh ee aω aso vB lamP gpP g0P rho ch0 ch1 ch2 γ : ℝ} {k : ℕ}
    (ha : e ≤ hh) (heo : eom ≤ ee)
    (hb : as_ + 2 * min (aom - (lam + c0 - eom * x1)) 0 ≤ aso + 2 * min (aω - (lam + c0 - eom * x1)) 0)
    (hc : av ≤ vB) (hlam : lamP ≤ lam) (hg0 : g0P ≤ g0) (g0P0 : 0 ≤ g0P) (hgp : gpP ≤ gp) (gpP0 : 0 ≤ gpP)
    (h0 : ch0 ≤ c0) (h1 : ch1 ≤ c1) (h2 : ch2 ≤ c2) (hγ : γ ≤ gD)
    (f1 : x1 ≤ ((k : ℝ) - 1) ^ 2 / rho ^ 2) (f2 : x2 ≤ ((k : ℝ) - 2) ^ 2 / rho ^ 2)
    (hk : Real.sqrt (7 / 2) ≤ kap) :
    PointP hh ee aω aso vB lamP gpP g0P rho ell ch0 ch1 ch2 γ k σ := by
  set X1 := ((k : ℝ) - 1) ^ 2 / rho ^ 2 with hX1
  set X2 := ((k : ℝ) - 2) ^ 2 / rho ^ 2 with hX2
  have hh0 : 0 ≤ hh := e0.trans ha
  have ee0 : 0 ≤ ee := eom0.trans heo
  have κ0 : 0 ≤ Real.sqrt (7 / 2) := Real.sqrt_nonneg _
  have kap0 : 0 ≤ kap := κ0.trans hk
  have tg : Real.sqrt (7 / 2) / 2 * gpP ≤ kap / 2 * gp :=
    mul_le_mul (by linarith) hgp gpP0 (by linarith)
  have prod1 : eom * x1 ≤ ee * X1 := mul_le_mul heo f1 x10 ee0
  have prod2 : e * x2 ≤ hh * X2 := mul_le_mul ha f2 x20 hh0
  have hA : as_ - kap / 2 * gp * ell - c1 - gD + 2 * min (aom - lam - c0 + eom * x1) 0 + e * x2
      ≤ formA hh ee aω aso lamP gpP rho ell ch0 ch1 γ k := by
    unfold formA
    rw [← hX1, ← hX2]
    have m1 : min (aω - (lam + c0 - eom * x1)) 0 ≤ min (aω - lamP - ch0 + ee * X1) 0 :=
      min_le_min (by linarith) le_rfl
    have e1 : aom - (lam + c0 - eom * x1) = aom - lam - c0 + eom * x1 := by ring
    rw [e1] at hb
    have t1 : Real.sqrt (7 / 2) / 2 * gpP * ell ≤ kap / 2 * gp * ell := mul_le_mul_of_nonneg_right tg ell0.le
    linarith
  have hB : av - kap / 2 * gp / ell - c2 ≤ formV vB gpP ell ch2 := by
    unfold formV
    have t1 : Real.sqrt (7 / 2) / 2 * gpP / ell ≤ kap / 2 * gp / ell := div_le_div_of_nonneg_right tg ell0.le
    linarith
  have hC : Real.sqrt (7 / 2) * g0P ≤ kap * g0 := mul_le_mul hk hg0 g0P0 kap0
  have h := H _ _ X1 _ hA hB f1 (mul_nonneg κ0 g0P0) hC
  refine ⟨hh0, ee0, σ0, h.1, h.2.1, ?_⟩
  have e2 : (Real.sqrt (7 / 2) * g0P) ^ 2 = 7 / 2 * g0P ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [← e2]; exact h.2.2

/-! ### Rounding of one operation, with the factor `1 ± u` -/

lemma two_side {r x : ℝ} (h : |r - x| ≤ u * |x|) (hx : 0 ≤ x) : (1 - u) * x ≤ r ∧ r ≤ (1 + u) * x := by
  rw [abs_of_nonneg hx] at h
  have := abs_le.1 h
  constructor <;> linarith [this.1, this.2]

lemma m_lo (M : ArithModel) {a b : Float64Val} (q : Monitor.small (a.val * b.val) (M.mul_rn a b) = false)
    (f : (M.mul_rn a b).IsFin) {x y : ℝ} (hx : x ≤ a.val) (hy : y ≤ b.val) (x0 : 0 ≤ x) (y0 : 0 ≤ y) :
    (1 - u) * (x * y) ≤ (M.mul_rn a b).val := by
  have h : x * y ≤ a.val * b.val := mul_le_mul hx hy y0 (x0.trans hx)
  exact (mul_le_mul_of_nonneg_left h one_sub_u_nonneg).trans
    (two_side (mul_err M q f) ((mul_nonneg x0 y0).trans h)).1

lemma m_hi (M : ArithModel) {a b : Float64Val} (q : Monitor.small (a.val * b.val) (M.mul_rn a b) = false)
    (f : (M.mul_rn a b).IsFin) {x y : ℝ} (hx : a.val ≤ x) (hy : b.val ≤ y) (a0 : 0 ≤ a.val) (b0 : 0 ≤ b.val) :
    (M.mul_rn a b).val ≤ (1 + u) * (x * y) :=
  (two_side (mul_err M q f) (mul_nonneg a0 b0)).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hx hy b0 (a0.trans hx)) one_add_u_pos.le)

lemma d_lo (M : ArithModel) {a b : Float64Val} (q : Monitor.small (a.val / b.val) (M.div_rn a b) = false)
    (f : (M.div_rn a b).IsFin) (hb : b.IsFin) {x y : ℝ} (hx : x ≤ a.val) (hy : b.val ≤ y) (x0 : 0 ≤ x)
    (b0 : 0 < b.val) : (1 - u) * (x / y) ≤ (M.div_rn a b).val := by
  have ha := div_rn_isFin_left M f
  have h : x / y ≤ a.val / b.val := div_le_div₀ (x0.trans hx) hx b0 hy
  exact (mul_le_mul_of_nonneg_left h one_sub_u_nonneg).trans
    (two_side (div_err M ha hb b0.ne' q f) (div_nonneg (x0.trans hx) b0.le)).1

lemma d_hi (M : ArithModel) {a b : Float64Val} (q : Monitor.small (a.val / b.val) (M.div_rn a b) = false)
    (f : (M.div_rn a b).IsFin) (hb : b.IsFin) {x y : ℝ} (hx : a.val ≤ x) (hy : y ≤ b.val) (a0 : 0 ≤ a.val)
    (y0 : 0 < y) : (M.div_rn a b).val ≤ (1 + u) * (x / y) := by
  have ha := div_rn_isFin_left M f
  have b0 : 0 < b.val := lt_of_lt_of_le y0 hy
  exact (two_side (div_err M ha hb b0.ne' q f) (div_nonneg a0 b0.le)).2.trans
    (mul_le_mul_of_nonneg_left (div_le_div₀ (a0.trans hx) hx y0 hy) one_add_u_pos.le)

lemma a_lo (M : ArithModel) {a b : Float64Val} (f : (M.add_rn a b).IsFin) {x y : ℝ} (hx : x ≤ a.val)
    (hy : y ≤ b.val) (x0 : 0 ≤ x) (y0 : 0 ≤ y) : (1 - u) * (x + y) ≤ (M.add_rn a b).val :=
  (mul_le_mul_of_nonneg_left (add_le_add hx hy) one_sub_u_nonneg).trans
    (two_side (add_rn_rel_err M f) (add_nonneg (x0.trans hx) (y0.trans hy))).1

/-- A product `x · f` with `x ≥ 0` and `f ≥ 1` is not rounded below `x`. -/
private lemma raised_ge (M : ArithModel) {x f : Float64Val} (h : (M.mul_rn x f).IsFin) (x0 : 0 ≤ x.val)
    (f1 : 1 ≤ f.val) : x.val ≤ (M.mul_rn x f).val := by
  have hx := (mul_rn_isFin_args M h).1
  rw [mul_rn_val M h]
  exact le_rn_of_le M (isFloat64Unbounded_val hx) (le_mul_of_one_le_right x0 f1)

lemma up_one (M : ArithModel) : 1 ≤ (UPWARD M).val := by
  linarith [(up_bounds M).2.1, u_nonneg]

lemma up_nonneg (M : ArithModel) : 0 ≤ (UPWARD M).val := zero_le_one.trans (up_one M)

/-- `UPWARD ≥ 1 + 90000 u`. -/
lemma up_ge (M : ArithModel) : (UPWARD M).IsFin ∧ 1 + 90000 * u ≤ (UPWARD M).val :=
  ⟨(up_bounds M).1, (up_bounds M).2.1⟩

lemma half_value (M : ArithModel) : (half M).IsFin ∧ (half M).val = 1 / 2 := half_val M

/-! ### Library calls -/

/-- The relative error of one power of a NumPy number or array and of `hypot` (assumption 13 of the page). -/
noncomputable def npErr : ℝ := 1 / 10 ^ 12

/-- What the range monitor gives for a library result: the exact value is 0 or in the normal range, and it does not
overflow. -/
def InRange (y : ℝ) : Prop := (y = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |y|) ∧ |y| ≤ omegaMax / 2

lemma rel_spec {ok : Prop} {e y : ℝ} {p : Float64Val} (h : p ∈ Lib.rel ok e y) (hok : ok) (r : InRange y)
    (y0 : 0 ≤ y) : p.IsFin ∧ (1 - e) * y ≤ p.val ∧ p.val ≤ (1 + e) * y := by
  have h' := h hok r.1 r.2
  rw [abs_of_nonneg y0] at h'
  have := abs_le.1 h'.2
  exact ⟨h'.1, by linarith [this.1], by linarith [this.2]⟩

private lemma u_le_npErr : u ≤ npErr := by unfold u npErr; norm_num

lemma inRange_of_one_le {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 10 ^ 99) : InRange y := by
  have y0 : 0 ≤ y := zero_le_one.trans h1
  refine ⟨Or.inr ?_, ?_⟩
  · rw [abs_of_nonneg y0]
    exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) h1
  · rw [abs_of_nonneg y0]
    have h3 : (10 : ℝ) ^ 100 = 10 * 10 ^ 99 := by rw [pow_succ]; ring
    have h4 := ten_pow_100_le_omegaMax
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 10) 99]

/-! ### The two numbers `x`, lowered (lines 119-120, 201-202, 268) -/

/-- One number `x1` or `x2`: `k` is `n m - 1` or `n m - 2`, `r` the radius. The two powers are library calls. -/
noncomputable def exterior_labels.x_of (M : ArithModel) (k : ℕ) (r : Float64Val) : Prog Float64Val := do
  let p ← Lib.rel True npErr ((lit M k).val ^ 2)
  let q ← Lib.rel r.IsFin npErr (r.val ^ 2)
  pure (M.div_rn (M.div_rn p q) (UPWARD M))

/-- The range monitor at one such number: the square of the radius neither underflows nor overflows, and the two quotients are not
lost. -/
structure exterior_labels.XKept (M : ArithModel) (k : ℕ) (r : Float64Val) : Prop where
  range : InRange (r.val ^ 2)
  quot : ∀ p ∈ Lib.rel True npErr ((lit M k).val ^ 2), ∀ q ∈ Lib.rel r.IsFin npErr (r.val ^ 2),
    Monitor.small (p.val / q.val) (M.div_rn p q) = false ∧
    Monitor.small ((M.div_rn p q).val / (UPWARD M).val) (M.div_rn (M.div_rn p q) (UPWARD M)) = false

private lemma x_spec (M : ArithModel) {k : ℕ} (hk : k < 2 ^ 53) {r x : Float64Val} (r_fin : r.IsFin)
    (r_pos : 0 < r.val) (kept : exterior_labels.XKept M k r) (hx : x ∈ exterior_labels.x_of M k r) (fin : x.IsFin) :
    0 ≤ x.val ∧ x.val ≤ (k : ℝ) ^ 2 / r.val ^ 2 ∧ (1 ≤ k → 0 < x.val) := by
  obtain ⟨p, hp, q, hq, e⟩ := hx
  have e' : x = M.div_rn (M.div_rn p q) (UPWARD M) := e
  subst e'
  have kquot := kept.quot p hp q hq
  have klit : (lit M k).val = (k : ℝ) := by
    have hF : IsFloat64 (k : ℝ) := isFloat64_natCast (by omega)
    have h := lit_val M (x := (k : ℝ)) (by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact (le_abs_self _).trans ((abs_of_nonneg (Nat.cast_nonneg k)).le.trans (by
        have h1 : (k : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hk.le
        exact h1.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax))))
    rw [h.2, rn_of_isFloat64 M hF]
  have u0 := u_nonneg
  have P0 : (0 : ℝ) ≤ npErr := u0.trans u_le_npErr
  have P1 : 0 < 1 - npErr := by unfold npErr; norm_num
  have k0 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have r2 : 0 < r.val ^ 2 := pow_pos r_pos 2
  have rk : InRange ((k : ℝ) ^ 2) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      refine ⟨Or.inl (by simp), ?_⟩
      simpa using div_nonneg omegaMax_nonneg zero_le_two
    · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
      have h2 : (k : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hk.le
      refine inRange_of_one_le (one_le_pow₀ h1) ?_
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2).trans (by norm_num)
  rw [klit] at hp
  have hp' := rel_spec hp trivial rk k0
  have hq' := rel_spec hq r_fin kept.range r2.le
  have q0 : 0 < q.val := lt_of_lt_of_le (mul_pos P1 r2) hq'.2.1
  have p0 : 0 ≤ p.val := (mul_nonneg P1.le k0).trans hp'.2.1
  have hU := up_bounds M
  have U0 : 0 < (UPWARD M).val := lt_of_lt_of_le one_pos (up_one M)
  have f1 : (M.div_rn p q).IsFin := div_rn_isFin_left M fin
  have d1 := two_side (div_err M hp'.1 hq'.1 q0.ne' kquot.1 f1) (div_nonneg p0 q0.le)
  have d10 : 0 ≤ (M.div_rn p q).val := (mul_nonneg one_sub_u_nonneg (div_nonneg p0 q0.le)).trans d1.1
  have d2 := two_side (div_err M f1 hU.1 U0.ne' kquot.2 fin) (div_nonneg d10 U0.le)
  refine ⟨(mul_nonneg one_sub_u_nonneg (div_nonneg d10 U0.le)).trans d2.1, ?_, fun k1 => ?_⟩
  · have hpq : p.val / q.val ≤ (1 + npErr) * (k : ℝ) ^ 2 / ((1 - npErr) * r.val ^ 2) :=
      div_le_div₀ (mul_nonneg (by linarith) k0) hp'.2.2 (mul_pos P1 r2) hq'.2.1
    have h1 : (M.div_rn p q).val ≤ (1 + u) * ((1 + npErr) * (k : ℝ) ^ 2 / ((1 - npErr) * r.val ^ 2)) :=
      d1.2.trans (mul_le_mul_of_nonneg_left hpq one_add_u_pos.le)
    have h2 : (M.div_rn (M.div_rn p q) (UPWARD M)).val
        ≤ (1 + u) * ((1 + u) * ((1 + npErr) * (k : ℝ) ^ 2 / ((1 - npErr) * r.val ^ 2)) / (1 + 90000 * u)) :=
      d2.2.trans (mul_le_mul_of_nonneg_left
        (div_le_div₀ (d10.trans h1) h1 (by linarith) hU.2.1) one_add_u_pos.le)
    refine h2.trans ?_
    have e1 : (1 + u) * ((1 + u) * ((1 + npErr) * (k : ℝ) ^ 2 / ((1 - npErr) * r.val ^ 2)) / (1 + 90000 * u))
        = ((1 + u) ^ 2 * (1 + npErr) / ((1 - npErr) * (1 + 90000 * u))) * ((k : ℝ) ^ 2 / r.val ^ 2) := by
      have h3 : (1 - npErr) ≠ 0 := P1.ne'
      have h4 : (1 + 90000 * u) ≠ 0 := by positivity
      have h5 : r.val ≠ 0 := r_pos.ne'
      field_simp
    rw [e1]
    refine mul_le_of_le_one_left (div_nonneg k0 r2.le) ?_
    rw [div_le_one (mul_pos P1 (by positivity))]
    unfold u npErr; norm_num
  · have k1' : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos (by exact_mod_cast k1) 2
    have pp : 0 < p.val := lt_of_lt_of_le (mul_pos P1 k1') hp'.2.1
    have s1 : 0 < (M.div_rn p q).val :=
      lt_of_lt_of_le (mul_pos one_sub_u_pos (div_pos pp q0)) d1.1
    exact lt_of_lt_of_le (mul_pos one_sub_u_pos (div_pos s1 U0)) d2.1

/-! ### The elementwise minimum and maximum of NumPy -/

open Classical in
/-- The elementwise minimum of NumPy: "not a number" goes through. -/
noncomputable def npMin (a b : Float64Val) : Float64Val :=
  if a = .nan ∨ b = .nan then .nan else if b.lt a then b else a

open Classical in
/-- The elementwise maximum of NumPy. -/
noncomputable def npMax (a b : Float64Val) : Float64Val :=
  if a = .nan ∨ b = .nan then .nan else if a.lt b then b else a

private lemma npMin_cases {a b : Float64Val} (h : (npMin a b).IsFin) : npMin a b = a ∨ npMin a b = b := by
  unfold npMin at h ⊢
  split_ifs at h ⊢
  · exact h.elim
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma npMax_cases {a b : Float64Val} (h : (npMax a b).IsFin) : npMax a b = a ∨ npMax a b = b := by
  unfold npMax at h ⊢
  split_ifs at h ⊢
  · exact h.elim
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The value of a maximum is between bounds that both arguments keep, also if it is not finite (its value is 0). -/
private lemma npMax_val {a b : Float64Val} {B : ℝ} (ha : 0 ≤ a.val) (ha' : a.val ≤ B) (hb : 0 ≤ b.val)
    (hb' : b.val ≤ B) : 0 ≤ (npMax a b).val ∧ (npMax a b).val ≤ B := by
  unfold npMax
  split_ifs
  · exact ⟨le_rfl, ha.trans ha'⟩
  · exact ⟨hb, hb'⟩
  · exact ⟨ha, ha'⟩

private lemma npMin_nonneg {a b : Float64Val} (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) : 0 ≤ (npMin a b).val := by
  unfold npMin
  split_ifs
  · exact le_rfl
  · exact hb
  · exact ha

/-- The elementwise minimum of a finite number with a number that is `+∞` or finite. -/
private lemma npMin_le_inf {a b : Float64Val} {x : ℝ} (ha : a.IsFin) (hxa : x ≤ a.val)
    (hb : b = .posInf ∨ (b.IsFin ∧ x ≤ b.val)) : (npMin a b).IsFin ∧ x ≤ (npMin a b).val := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin ha
  rcases hb with rfl | ⟨hbf, hxb⟩
  · have h : npMin (.finite v hv) .posInf = .finite v hv := by
      unfold npMin
      rw [if_neg (by simp), if_neg (by simp [Float64Val.lt])]
    rw [h]; exact ⟨trivial, hxa⟩
  · obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin hbf
    have h : npMin (.finite v hv) (.finite w hw) = .finite v hv ∨ npMin (.finite v hv) (.finite w hw) = .finite w hw := by
      unfold npMin
      rw [if_neg (by simp)]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    rcases h with h | h <;> rw [h]
    · exact ⟨trivial, hxa⟩
    · exact ⟨trivial, hxb⟩

/-! ### Line 89-90: `kappa_7` -/

/-- Line 89: the double of `kappa`, raised. -/
noncomputable def exterior_labels.kappa7 (M : ArithModel) (kappa : Float64Val) : Float64Val :=
  M.mul_rn kappa (UPWARD M)

/-- The test of line 90 gives `kappa_7 ≥ (7/2)^(1/2)`, if `kappa_7` is finite. -/
private lemma kappa_ge (M : ArithModel) {s35 kappa : Float64Val}
    (h35 : s35 ∈ Lib.rel True (2 * u) (Real.sqrt (7 / 2)))
    (test : (M.mul_rn s35 (UPWARD M)).le (exterior_labels.kappa7 M kappa))
    (fin : (exterior_labels.kappa7 M kappa).IsFin) :
    Real.sqrt (7 / 2) ≤ (exterior_labels.kappa7 M kappa).val := by
  have κ1 : 1 ≤ Real.sqrt (7 / 2) := Real.one_le_sqrt.2 (by norm_num)
  have κ2 : Real.sqrt (7 / 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have r : InRange (Real.sqrt (7 / 2)) := inRange_of_one_le κ1 (κ2.trans (by norm_num))
  have h := rel_spec h35 trivial r (Real.sqrt_nonneg _)
  have hU := up_bounds M
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have u0 := u_nonneg
  have s0 : (1 - 2 * u) * Real.sqrt (7 / 2) ≤ s35.val := h.2.1
  have s1 : 1 / 2 ≤ s35.val := by
    refine le_trans ?_ s0
    have : (1 / 2 : ℝ) * 1 ≤ (1 - 2 * u) * Real.sqrt (7 / 2) :=
      mul_le_mul (by linarith) κ1 zero_le_one (by linarith)
    linarith
  have s2 : s35.val ≤ 3 := by
    refine h.2.2.trans ?_
    have : (1 + 2 * u) * Real.sqrt (7 / 2) ≤ (3 / 2) * 2 :=
      mul_le_mul (by linarith) κ2 (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have U2 : (UPWARD M).val ≤ 2 := by linarith [hU.2.2]
  have s00 : 0 ≤ s35.val := le_trans (by norm_num) s1
  have prod1 : 1 / 2 ≤ s35.val * (UPWARD M).val := s1.trans (le_mul_of_one_le_right s00 (up_one M))
  have prod2 : s35.val * (UPWARD M).val ≤ 6 :=
    (mul_le_mul s2 U2 (up_nonneg M) (by norm_num)).trans (by norm_num)
  have prod0 : 0 ≤ s35.val * (UPWARD M).val := le_trans (by norm_num) prod1
  have fl : (M.mul_rn s35 (UPWARD M)).IsFin := by
    rw [mul_rn_finite M h.1 hU.1, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg prod0]
    exact prod2.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax)
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ s35.val * (UPWARD M).val :=
    le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -1)) (by norm_num)) prod1
  have v : (1 - u) * (s35.val * (UPWARD M).val) ≤ (M.mul_rn s35 (UPWARD M)).val := by
    rw [mul_rn_val M fl]; exact rn_ge_of_normal M normal
  have le' : (M.mul_rn s35 (UPWARD M)).val ≤ (exterior_labels.kappa7 M kappa).val := by
    obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin fl
    obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin fin
    rw [ea, eb] at test ⊢; exact test
  refine le_trans ?_ (v.trans le')
  have c : (1 : ℝ) ≤ (1 - u) * ((1 - 2 * u) * (1 + 90000 * u)) := by unfold u; norm_num
  have m : (1 - u) * (((1 - 2 * u) * Real.sqrt (7 / 2)) * (1 + 90000 * u))
      ≤ (1 - u) * (s35.val * (UPWARD M).val) :=
    mul_le_mul_of_nonneg_left (mul_le_mul s0 hU.2.1 (by linarith) s00) one_sub_u_nonneg
  refine le_trans (le_trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) c) (le_of_eq (by ring))) m

/-! ### The first test (lines 95-124) -/

/-- The weight table for one certificate cell: the entries of `base` at the levels of `(l, l')`, and the entries of
`grade_l`, `grade_shift` at the depth of `l` or `l'` (lines 77-79, 101). -/
structure exterior_labels.Table where
  base : ℕ → ℕ → Fin 5 → Float64Val
  gradeL : ℕ → Fin 4 → Float64Val
  gradeS : ℕ → Fin 4 → Float64Val

/-- Lines 102-104: `g[0]` to row 1, `g[2] + 2*g[1]` to row 3, `g[3]` to row 4. -/
noncomputable def exterior_labels.add_graded (M : ArithModel) (T : Fin 5 → Float64Val) (g : Fin 4 → Float64Val) :
    Fin 5 → Float64Val :=
  ![T 0, M.add_rn (T 1) (g 0), T 2, M.add_rn (T 3) (M.add_rn (g 2) (M.mul_rn float64Two (g 1))), M.add_rn (T 4) (g 3)]

/-- `table_bounds`, lines 95-105, for one level `L`: the graded parts are added for `l ≤ L` and for `l' ≤ L`. -/
noncomputable def exterior_labels.row (M : ArithModel) (L : ℕ) (T : exterior_labels.Table) (l q : ℕ) :
    Fin 5 → Float64Val :=
  let a := if l ≤ L then exterior_labels.add_graded M (T.base l q) (T.gradeL l) else T.base l q
  if q ≤ L then exterior_labels.add_graded M a (T.gradeS q) else a

/-- The numbers of one certificate cell, as lines 75-87 give them: box, length, `λ` (after the maximum with 0 of line
86), `g0`, `g′`, `γ_D`, the charges, the low charges, `N_low` and `J_K`. -/
structure exterior_labels.Cell where
  r1 : Float64Val
  r2 : Float64Val
  z1 : Float64Val
  z2 : Float64Val
  ell : Float64Val
  lam : Float64Val
  g0 : Float64Val
  gp : Float64Val
  gD : Float64Val
  aD : Fin 3 → Float64Val
  aDlow : Fin 3 → Float64Val
  Nlow : ℕ
  J : ℕ

/-- The class of `l - n` (side `true`, sign +1) or of `l + n`, line 116. -/
def exterior_labels.partner (L l n : ℕ) (side : Bool) : ℕ :=
  min ((l : ℤ) - (if side then 1 else -1) * (n : ℤ)).natAbs (L + 1)

/-- Line 112: the largest `n` of the block `l`. -/
def exterior_labels.Nl (L Jmax l : ℕ) : ℕ := max (l + L + 1) (Jmax + 1)

/-- Lines 121-122: the charge `q`, low if `n ≤ N_low`, raised. -/
noncomputable def exterior_labels.charge (M : ArithModel) (K : exterior_labels.Cell) (n : ℕ) (q : Fin 3) :
    Float64Val :=
  M.mul_rn (if n ≤ K.Nlow then K.aDlow q else K.aD q) (UPWARD M)

/-- Lines 124 and 200: the raised charge of the hold columns, or zero above `l_b`. -/
noncomputable def exterior_labels.gamma (M : ArithModel) (lb l : ℕ) (gD : Float64Val) : Float64Val :=
  M.mul_rn (M.mul_rn gD (UPWARD M)) (if l ≤ lb then float64One else float64Zero)

/-- Lines 116-124, one entry: the first test for the block `l`, the number `n` and one side, with the row `T`. -/
noncomputable def exterior_labels.first_test (M : ArithModel) (m lb : ℕ) (T : Fin 5 → Float64Val)
    (K : exterior_labels.Cell) (kappa : Float64Val) (l n : ℕ) : Prog Prop := do
  let x1 ← exterior_labels.x_of M (n * m - 1) K.r2
  let x2 ← exterior_labels.x_of M (n * m - 2) K.r2
  pointwise_test M (T 0) (T 1) (T 2) (T 3) (T 4) K.lam K.g0 K.gp K.ell (exterior_labels.charge M K n 0)
    (exterior_labels.charge M K n 1) (exterior_labels.charge M K n 2) (exterior_labels.gamma M lb l K.gD) x1 x2
    (exterior_labels.kappa7 M kappa)

/-- The range monitor at one call of `pointwise_test`: nothing lost by underflow, and the product of four, `A` and `B` does not overflow. -/
structure exterior_labels.TestKept (M : ArithModel)
    (e e_om a_om a_s a_v lam g0 gp ell c0 c1 c2 g_D x1 x2 kappa : Float64Val) : Prop where
  kept : pointwise_test.Kept M e e_om a_om a_s a_v lam g0 gp ell c0 c1 c2 g_D x1 x2 kappa
  no_overflow :
    (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa).IsFin →
    (pointwise_test.B M a_v gp ell c2 kappa).IsFin →
    (M.mul_rn (M.mul_rn (four M) (pointwise_test.A M e e_om a_om a_s lam gp ell c0 c1 g_D x1 x2 kappa))
      (pointwise_test.B M a_v gp ell c2 kappa)).IsFin

/-- The range monitor at one first test. -/
structure exterior_labels.FirstKept (M : ArithModel) (m lb : ℕ) (T : Fin 5 → Float64Val)
    (K : exterior_labels.Cell) (kappa : Float64Val) (l n : ℕ) : Prop where
  x1 : exterior_labels.XKept M (n * m - 1) K.r2
  x2 : exterior_labels.XKept M (n * m - 2) K.r2
  test : ∀ x1 ∈ exterior_labels.x_of M (n * m - 1) K.r2, ∀ x2 ∈ exterior_labels.x_of M (n * m - 2) K.r2,
    exterior_labels.TestKept M (T 0) (T 1) (T 2) (T 3) (T 4) K.lam K.g0 K.gp K.ell (exterior_labels.charge M K n 0)
      (exterior_labels.charge M K n 1) (exterior_labels.charge M K n 2) (exterior_labels.gamma M lb l K.gD) x1 x2
      (exterior_labels.kappa7 M kappa)

/-- Tests on the data of one certificate cell (assumptions 5, 10, 14 of the page). -/
structure exterior_labels.CellTests (L Jmax : ℕ) (K : exterior_labels.Cell) : Prop where
  r1_fin : K.r1.IsFin                                                      -- line 53, `weights/tail.py:268`
  r2_fin : K.r2.IsFin
  z1_fin : K.z1.IsFin
  z2_fin : K.z2.IsFin
  r2_pos : 0 < K.r2.val                                                    -- `weights/tail.py:269`
  ell_pos : 0 < K.ell.val                                                  -- line 87
  g0_nonneg : 0 ≤ K.g0.val                                                 -- line 55
  gp_nonneg : 0 ≤ K.gp.val
  gD_nonneg : 0 ≤ K.gD.val
  charges_nonneg : ∀ q, 0 ≤ (K.aD q).val ∧ 0 ≤ (K.aDlow q).val
  last_pays : ∀ l ≤ L, K.Nlow < exterior_labels.Nl L Jmax l ∨ ∀ q, K.aDlow q = K.aD q     -- line 113
  J_le : K.J ≤ Jmax                                                        -- `J_K.max()`, line 112

/-- The stored charges of the label with this `n`, as numbers. -/
noncomputable def exterior_labels.chargeV (K : exterior_labels.Cell) (n : ℕ) (q : Fin 3) : ℝ :=
  (if n ≤ K.Nlow then K.aDlow q else K.aD q).val

/-- One passed first test: one `σ` for every point of the cell and every `k ≥ n m`. The exact numbers
`hh ee aω aso vB` need only the inequalities of the tested table. -/
private lemma first_sound (M : ArithModel) {m lb l n Jmax L : ℕ} {T : Fin 5 → Float64Val}
    {K : exterior_labels.Cell} {kappa : Float64Val} (data : exterior_labels.CellTests L Jmax K)
    (kap : (exterior_labels.kappa7 M kappa).IsFin → Real.sqrt (7 / 2) ≤ (exterior_labels.kappa7 M kappa).val)
    (m2 : 2 ≤ m) (n1 : 1 ≤ n) (mem : n * m < 2 ^ 53)
    (kept : exterior_labels.FirstKept M m lb T K kappa l n)
    {r : Prop} (call : r ∈ exterior_labels.first_test M m lb T K kappa l n) (passed : r) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ hh ee aω aso vB lam gp g0 rho : ℝ, (T 0).val ≤ hh → (T 1).val ≤ ee →
      (T 3).val ≤ aso + 2 * min (aω - (T 2).val) 0 → (T 4).val ≤ vB → lam ≤ K.lam.val → 0 ≤ gp → gp ≤ K.gp.val →
      0 ≤ g0 → g0 ≤ K.g0.val → 0 < rho → rho ≤ K.r2.val → ∀ k : ℕ, n * m ≤ k →
      PointP hh ee aω aso vB lam gp g0 rho K.ell.val (exterior_labels.chargeV K n 0) (exterior_labels.chargeV K n 1)
        (exterior_labels.chargeV K n 2) (if l ≤ lb then K.gD.val else 0) k σ := by
  obtain ⟨x1, hx1, x2, hx2, call⟩ := call
  have tk := kept.test x1 hx1 x2 hx2
  have nm2 : 2 ≤ n * m := le_trans m2 (Nat.le_mul_of_pos_left m n1)
  have kap0 : 0 ≤ (exterior_labels.kappa7 M kappa).val := by
    by_cases h : (exterior_labels.kappa7 M kappa).IsFin
    · exact (Real.sqrt_nonneg _).trans (kap h)
    · have : (exterior_labels.kappa7 M kappa).val = 0 := by
        rcases e : exterior_labels.kappa7 M kappa with ⟨v, hv⟩ | _ | _ | _
        · rw [e] at h; exact absurd trivial h
        all_goals rfl
      rw [this]
  have r2pos := data.r2_pos
  have xs1 := fun h => x_spec M (k := n * m - 1) (by omega) data.r2_fin r2pos kept.x1 hx1 h
  have xs2 := fun h => x_spec M (k := n * m - 2) (by omega) data.r2_fin r2pos kept.x2 hx2 h
  have c := pointwise_test.contract M data.g0_nonneg data.gp_nonneg (fun _ => data.ell_pos)
    (fun h => (xs1 h).2.2 (by omega)) kap0 tk.kept tk.no_overflow call passed
  obtain ⟨fin, e0, eom0, σ, σ0, H⟩ := c
  have x1f : x1.IsFin := fin _ (by simp)
  have x2f : x2.IsFin := fin _ (by simp)
  have kf : (exterior_labels.kappa7 M kappa).IsFin := fin _ (by simp)
  have gpf : K.gp.IsFin := fin _ (by simp)
  have g0f : K.g0.IsFin := fin _ (by simp)
  have c0f : (exterior_labels.charge M K n 0).IsFin := fin _ (by simp)
  have c1f : (exterior_labels.charge M K n 1).IsFin := fin _ (by simp)
  have c2f : (exterior_labels.charge M K n 2).IsFin := fin _ (by simp)
  have gf : (exterior_labels.gamma M lb l K.gD).IsFin := fin _ (by simp)
  have raised : ∀ q, (exterior_labels.charge M K n q).IsFin →
      exterior_labels.chargeV K n q ≤ (exterior_labels.charge M K n q).val := by
    intro q h
    refine raised_ge M h ?_ (up_one M)
    split
    · exact (data.charges_nonneg q).2
    · exact (data.charges_nonneg q).1
  have gam : (if l ≤ lb then K.gD.val else 0) ≤ (exterior_labels.gamma M lb l K.gD).val := by
    have h1 : (M.mul_rn K.gD (UPWARD M)).IsFin := (mul_rn_isFin_args M gf).1
    have h2 := raised_ge M h1 data.gD_nonneg (up_one M)
    unfold exterior_labels.gamma at gf ⊢
    rw [mul_rn_val M gf]
    split
    · rw [val_float64One, mul_one, rn_of_unbounded M (isFloat64Unbounded_val h1)]
      exact h2
    · rw [val_float64Zero, mul_zero, rn_zero]
  refine ⟨σ, σ0, fun hh ee aω aso vB lam gp g0 rho ha heo hb hc hlam gp0 hgp g00 hg0 rho0 hrho k hk => ?_⟩
  have s1 := xs1 x1f
  have s2 := xs2 x2f
  have rr : rho ^ 2 ≤ K.r2.val ^ 2 := pow_le_pow_left₀ rho0.le hrho 2
  have knm : ((n * m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have two : (2 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast nm2
  have cast1 : ((n * m - 1 : ℕ) : ℝ) = ((n * m : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have cast2 : ((n * m - 2 : ℕ) : ℝ) = ((n * m : ℕ) : ℝ) - 2 := by
    rw [Nat.cast_sub nm2]; norm_num
  have f1 : x1.val ≤ ((k : ℝ) - 1) ^ 2 / rho ^ 2 := by
    refine s1.2.1.trans ?_
    rw [cast1]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (pow_pos rho0 2) rr
  have f2 : x2.val ≤ ((k : ℝ) - 2) ^ 2 / rho ^ 2 := by
    refine s2.2.1.trans ?_
    rw [cast2]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (pow_pos rho0 2) rr
  refine step1 σ0 H e0 eom0 s1.1 s2.1 (gp0.trans hgp) data.ell_pos ha heo ?_ hc hlam hg0 g00 hgp gp0
    (raised 0 c0f) (raised 1 c1f) (raised 2 c2f) gam f1 f2 (kap kf)
  -- (b): `T3 ≤ a_s + 2 min(a_ω - T2, 0)` and `min p 0 + min q 0 ≤ min (p + q) 0`
  set μ := K.lam.val + (exterior_labels.charge M K n 0).val - (T 1).val * x1.val
  have key : min (aω - (T 2).val) 0 + min ((T 2).val - μ) 0 ≤ min (aω - μ) 0 := by
    refine le_min ?_ ?_
    · have h1 := min_le_left (aω - (T 2).val) 0
      have h2 := min_le_left ((T 2).val - μ) 0
      linarith
    · have h1 := min_le_right (aω - (T 2).val) 0
      have h2 := min_le_right ((T 2).val - μ) 0
      linarith
  linarith

/-! ### The mesh (lines 133-139, 154-163) -/

/-- What the steps read of the mesh: the mesh points `BT`, `BX`, `L0`, `L0sq`, the upper bound `Q_up` of
`(1 - x²)^(1/2)` on each mesh cell, and the side `H` of the square. A mesh cell is a pair `(i, q)`. -/
structure exterior_labels.Mesh where
  nt : ℕ
  nx : ℕ
  BT : ℕ → Float64Val
  BX : ℕ → Float64Val
  L0 : Float64Val
  L0sq : Float64Val
  Qup : ℕ × ℕ → Float64Val
  H : Float64Val

/-- `s_up`, `s_lo`, `i_t` of `weights/tail.py` for the ring `i`; `t_up` is `BT (i+1)`. -/
noncomputable def exterior_labels.sUp (M : ArithModel) (G : exterior_labels.Mesh) (i : ℕ) : Float64Val :=
  M.sub_rn float64One (G.BT i)

noncomputable def exterior_labels.sLo (M : ArithModel) (G : exterior_labels.Mesh) (i : ℕ) : Float64Val :=
  M.sub_rn float64One (G.BT (i + 1))

noncomputable def exterior_labels.invT (M : ArithModel) (G : exterior_labels.Mesh) (i : ℕ) : Float64Val :=
  M.div_rn float64One (G.BT i)

/-- Lines 135-138 and 154-156: `rho_min`, `rho_max`, `z_min`, `z_max` of one mesh cell. These are the lines of
`weights/tail.py:288-295`. -/
noncomputable def exterior_labels.corners (M : ArithModel) (G : exterior_labels.Mesh) (Z : ℕ × ℕ) :
    Float64Val × Float64Val × Float64Val × Float64Val :=
  NSOrbit.Rnd5a.meshCorners M G.L0 (G.BT Z.1) (G.BT (Z.1 + 1)) (G.BX Z.2) (G.BX (Z.2 + 1))
    (decide (Z.1 + 1 = G.nt))

/-- Line 139: `beyond_square`. -/
def exterior_labels.outside (M : ArithModel) (G : exterior_labels.Mesh) (Z : ℕ × ℕ) : Prop :=
  NSOrbit.Rnd5a.meshOutside (exterior_labels.corners M G Z).2.1 (exterior_labels.corners M G Z).2.2.2 G.H = true

/-- Lines 160-161: the mesh cell meets the box of `K`. -/
def exterior_labels.meets (M : ArithModel) (G : exterior_labels.Mesh) (K : exterior_labels.Cell) (Z : ℕ × ℕ) : Prop :=
  NSOrbit.Rnd5a.meshMeetsRect (exterior_labels.corners M G Z).1 (exterior_labels.corners M G Z).2.1
    (exterior_labels.corners M G Z).2.2.1 (exterior_labels.corners M G Z).2.2.2 K.r1 K.r2 K.z1 K.z2 = true

/-- The point with distance `rho` to the axis and height `z` lies in the mesh cell `Z`, with `r = (rho² + z²)^(1/2)`:
`L0 t/(1-t)` at the two ends bounds `r` (no upper bound in the last ring), and `z / r` lies in the cell of `x`. -/
def exterior_labels.InZ (G : exterior_labels.Mesh) (Z : ℕ × ℕ) (rho z : ℝ) : Prop :=
  Z.1 < G.nt ∧ Z.2 < G.nx ∧
  G.L0.val * (G.BT Z.1).val / (1 - (G.BT Z.1).val) ≤ Real.sqrt (rho ^ 2 + z ^ 2) ∧
  (Z.1 + 1 < G.nt → Real.sqrt (rho ^ 2 + z ^ 2) ≤ G.L0.val * (G.BT (Z.1 + 1)).val / (1 - (G.BT (Z.1 + 1)).val)) ∧
  (G.BX Z.2).val * Real.sqrt (rho ^ 2 + z ^ 2) ≤ z ∧ z ≤ (G.BX (Z.2 + 1)).val * Real.sqrt (rho ^ 2 + z ^ 2)

/-- Tests on the mesh (assumptions 9 and 10 of the page; `weights/tail.py:72-73, 82`, lines 140, 142). -/
structure exterior_labels.MeshTests (M : ArithModel) (G : exterior_labels.Mesh) : Prop where
  bt_fin : ∀ i ≤ G.nt, (G.BT i).IsFin
  bx_fin : ∀ q ≤ G.nx, (G.BX q).IsFin
  bt_zero : (G.BT 0).val = 0
  bt_one : (G.BT G.nt).val = 1
  bt_step : ∀ i < G.nt, (G.BT i).val < (G.BT (i + 1)).val
  bx_zero : (G.BX 0).val = 0
  bx_one : (G.BX G.nx).val = 1
  bx_step : ∀ q < G.nx, (G.BX q).val < (G.BX (q + 1)).val
  far_from_one : ∀ q ≤ G.nx, (G.BX q).val < 1 → 1 / 10 ^ 4 ≤ 1 - (G.BX q).val   -- `weights/tail.py:84`
  L0_fin : G.L0.IsFin
  L0_pos : 0 < G.L0.val
  L0sq_fin : G.L0sq.IsFin
  L0sq_near : |G.L0sq.val - G.L0.val ^ 2| ≤ 8 * u * G.L0.val ^ 2       -- `tail_enclosures`, conclusion 1
  H_fin : G.H.IsFin
  first_ring : ∀ q < G.nx, ¬ exterior_labels.outside M G (0, q)            -- line 140

private lemma step_mono {f : ℕ → ℝ} {N : ℕ} (h : ∀ i < N, f i < f (i + 1)) :
    ∀ i j, i ≤ j → j ≤ N → f i ≤ f j := by
  intro i j hij
  induction hij with
  | refl => exact fun _ => le_rfl
  | @step j hij ih =>
    intro hj
    exact (ih (by omega)).trans (h j (by omega)).le

private lemma bt_range {M : ArithModel} {G : exterior_labels.Mesh} (mesh : exterior_labels.MeshTests M G) {i : ℕ}
    (hi : i < G.nt) : 0 ≤ (G.BT i).val ∧ (G.BT i).val < 1 ∧ (G.BT (i + 1)).val ≤ 1 := by
  have mono := step_mono (f := fun i => (G.BT i).val) mesh.bt_step
  have h0 := mono 0 i (Nat.zero_le _) hi.le
  have h1 := mono (i + 1) G.nt (by omega) le_rfl
  rw [mesh.bt_zero] at h0
  rw [mesh.bt_one] at h1
  exact ⟨h0, lt_of_lt_of_le (mesh.bt_step i hi) h1, h1⟩

/-- Every point of the half plane off the axis lies in a mesh cell. -/
theorem exterior_labels.mesh_cover {M : ArithModel} {G : exterior_labels.Mesh} (mesh : exterior_labels.MeshTests M G)
    {rho z : ℝ} (rho_pos : 0 < rho) (z_nonneg : 0 ≤ z) : ∃ Z, exterior_labels.InZ G Z rho z := by
  set R := Real.sqrt (rho ^ 2 + z ^ 2) with hR
  have R0 : 0 < R := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos rho_pos 2) (sq_nonneg _))
  have zR : z ≤ R := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have nt0 : 0 < G.nt := by
    rcases Nat.eq_zero_or_pos G.nt with h | h
    · have h1 := mesh.bt_one
      rw [h, mesh.bt_zero] at h1
      exact absurd h1 (by norm_num)
    · exact h
  have nx0 : 0 < G.nx := by
    rcases Nat.eq_zero_or_pos G.nx with h | h
    · have h1 := mesh.bx_one
      rw [h, mesh.bx_zero] at h1
      exact absurd h1 (by norm_num)
    · exact h
  classical
  let P : ℕ → Prop := fun i => G.L0.val * (G.BT i).val / (1 - (G.BT i).val) ≤ R
  have P0 : P 0 := by
    change G.L0.val * (G.BT 0).val / (1 - (G.BT 0).val) ≤ R
    rw [mesh.bt_zero, mul_zero, zero_div]; exact R0.le
  set i := Nat.findGreatest P (G.nt - 1) with hi
  have Pi : P i := Nat.findGreatest_spec (P := P) (Nat.zero_le _) P0
  have ilt : i < G.nt := lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
  let Q : ℕ → Prop := fun q => (G.BX q).val * R ≤ z
  have Q0 : Q 0 := by
    change (G.BX 0).val * R ≤ z
    rw [mesh.bx_zero, zero_mul]; exact z_nonneg
  set q := Nat.findGreatest Q (G.nx - 1) with hq
  have Qq : Q q := Nat.findGreatest_spec (P := Q) (Nat.zero_le _) Q0
  have qlt : q < G.nx := lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
  refine ⟨(i, q), ilt, qlt, Pi, fun h => ?_, Qq, ?_⟩
  · have h' : i + 1 < G.nt := h
    have nP : ¬ P (i + 1) := Nat.findGreatest_is_greatest (P := P) (n := G.nt - 1) (by omega) (by omega)
    exact (not_le.1 nP).le
  · change z ≤ (G.BX (q + 1)).val * R
    by_cases h : q + 1 < G.nx
    · have nQ : ¬ Q (q + 1) := Nat.findGreatest_is_greatest (P := Q) (n := G.nx - 1) (by omega) (by omega)
      exact (not_le.1 nQ).le
    · have e : q + 1 = G.nx := by omega
      rw [e, mesh.bx_one, one_mul]; exact zR

/-- The range monitor at lines 135-138 and 154-156: nothing is lost by underflow, nothing overflows. -/
structure exterior_labels.CornersKept (M : ArithModel) (G : exterior_labels.Mesh) (Z : ℕ × ℕ) : Prop where
  low_fin : (exterior_labels.corners M G Z).1.IsFin ∧ (exterior_labels.corners M G Z).2.2.1.IsFin
  high : Z.1 + 1 ≠ G.nt →
    (exterior_labels.corners M G Z).2.1.IsFin ∧ (exterior_labels.corners M G Z).2.2.2.IsFin ∧
    NSOrbit.Rnd5aB.InNormRange (G.L0.val * (G.BT (Z.1 + 1)).val) ∧
    NSOrbit.Rnd5aB.InNormRange ((M.mul_rn G.L0 (G.BT (Z.1 + 1))).val / (M.sub_rn float64One (G.BT (Z.1 + 1))).val) ∧
    NSOrbit.Rnd5aB.InNormRange ((M.div_rn (M.mul_rn G.L0 (G.BT (Z.1 + 1))) (M.sub_rn float64One (G.BT (Z.1 + 1)))).val
      * (M.sqrt_rn (M.sub_rn float64One (M.mul_rn (G.BX Z.2) (G.BX Z.2)))).val) ∧
    NSOrbit.Rnd5aB.InNormRange ((M.mul_rn (M.div_rn (M.mul_rn G.L0 (G.BT (Z.1 + 1)))
        (M.sub_rn float64One (G.BT (Z.1 + 1))))
      (M.sqrt_rn (M.sub_rn float64One (M.mul_rn (G.BX Z.2) (G.BX Z.2))))).val * (NSOrbit.Rnd5a.oneAdd1e12 M).val) ∧
    NSOrbit.Rnd5aB.InNormRange ((M.div_rn (M.mul_rn G.L0 (G.BT (Z.1 + 1))) (M.sub_rn float64One (G.BT (Z.1 + 1)))).val
      * (G.BX (Z.2 + 1)).val) ∧
    NSOrbit.Rnd5aB.InNormRange ((M.mul_rn (M.div_rn (M.mul_rn G.L0 (G.BT (Z.1 + 1)))
      (M.sub_rn float64One (G.BT (Z.1 + 1)))) (G.BX (Z.2 + 1))).val * (NSOrbit.Rnd5a.oneAdd1e12 M).val)
  r_num : NSOrbit.Rnd5aB.InNormRange (G.L0.val * (G.BT Z.1).val)
  r_quot : NSOrbit.Rnd5aB.InNormRange ((M.mul_rn G.L0 (G.BT Z.1)).val / (M.sub_rn float64One (G.BT Z.1)).val)
  sq_next : NSOrbit.Rnd5aB.InNormRange ((G.BX (Z.2 + 1)).val * (G.BX (Z.2 + 1)).val)
  sq_low : NSOrbit.Rnd5aB.InNormRange ((G.BX Z.2).val * (G.BX Z.2).val)
  root_next : NSOrbit.Rnd5aB.InNormRange (Real.sqrt (M.sub_rn float64One (M.mul_rn (G.BX (Z.2 + 1)) (G.BX (Z.2 + 1)))).val)
  root_low : NSOrbit.Rnd5aB.InNormRange (Real.sqrt (M.sub_rn float64One (M.mul_rn (G.BX Z.2) (G.BX Z.2))).val)
  rho_1 : NSOrbit.Rnd5aB.InNormRange ((M.div_rn (M.mul_rn G.L0 (G.BT Z.1)) (M.sub_rn float64One (G.BT Z.1))).val
    * (M.sqrt_rn (M.sub_rn float64One (M.mul_rn (G.BX (Z.2 + 1)) (G.BX (Z.2 + 1))))).val)
  rho_2 : NSOrbit.Rnd5aB.InNormRange ((M.mul_rn (M.div_rn (M.mul_rn G.L0 (G.BT Z.1)) (M.sub_rn float64One (G.BT Z.1)))
    (M.sqrt_rn (M.sub_rn float64One (M.mul_rn (G.BX (Z.2 + 1)) (G.BX (Z.2 + 1)))))).val
      * (M.sub_rn float64One (NSOrbit.Rnd5a.c12 M)).val)
  z_1 : NSOrbit.Rnd5aB.InNormRange ((M.div_rn (M.mul_rn G.L0 (G.BT Z.1)) (M.sub_rn float64One (G.BT Z.1))).val
    * (G.BX Z.2).val)
  z_2 : NSOrbit.Rnd5aB.InNormRange ((M.mul_rn (M.div_rn (M.mul_rn G.L0 (G.BT Z.1)) (M.sub_rn float64One (G.BT Z.1)))
    (G.BX Z.2)).val * (M.sub_rn float64One (NSOrbit.Rnd5a.c12 M)).val)

/-- The four corners bound the points of the mesh cell; a point of the box of `K` makes `Z` meet `K`; a point with
distance or height `≥ H` makes `Z` outside. Old proof `RND-419`. -/
private lemma corner_facts (M : ArithModel) {G : exterior_labels.Mesh} (mesh : exterior_labels.MeshTests M G)
    {Z : ℕ × ℕ} (kept : exterior_labels.CornersKept M G Z) {rho z : ℝ} (inz : exterior_labels.InZ G Z rho z)
    (rho_pos : 0 < rho) (z_nonneg : 0 ≤ z) (r1 r2 z1 z2 : Float64Val) (f1 : r1.IsFin) (f2 : r2.IsFin)
    (f3 : z1.IsFin) (f4 : z2.IsFin) :
    ((exterior_labels.corners M G Z).2.1 = .posInf ∨
      ((exterior_labels.corners M G Z).2.1.IsFin ∧ rho ≤ (exterior_labels.corners M G Z).2.1.val)) ∧
    (r1.val ≤ rho → rho ≤ r2.val → z1.val ≤ z → z ≤ z2.val →
      NSOrbit.Rnd5a.meshMeetsRect (exterior_labels.corners M G Z).1 (exterior_labels.corners M G Z).2.1
        (exterior_labels.corners M G Z).2.2.1 (exterior_labels.corners M G Z).2.2.2 r1 r2 z1 z2 = true) ∧
    ((G.H.val ≤ rho ∨ G.H.val ≤ z) → exterior_labels.outside M G Z) := by
  obtain ⟨hi, hq, R_low, R_high, x_low, x_high⟩ := inz
  set R := Real.sqrt (rho ^ 2 + z ^ 2) with hR
  have R0 : 0 < R := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos rho_pos 2) (sq_nonneg _))
  have R2 : R ^ 2 = rho ^ 2 + z ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have bt := bt_range mesh hi
  have xmono := step_mono (f := fun q => (G.BX q).val) mesh.bx_step
  have xj0 : 0 ≤ (G.BX Z.2).val := by
    have h := xmono 0 Z.2 (Nat.zero_le _) hq.le
    rwa [mesh.bx_zero] at h
  have xn1 : (G.BX (Z.2 + 1)).val ≤ 1 := by
    have h := xmono (Z.2 + 1) G.nx (by omega) le_rfl
    rwa [mesh.bx_one] at h
  have ex : R * (z / R) = z := by field_simp
  have erho : R * Real.sqrt (1 - (z / R) ^ 2) = rho := by
    have e1 : 1 - (z / R) ^ 2 = (rho / R) ^ 2 := by
      have h5 : R ≠ 0 := R0.ne'
      field_simp
      linarith
    rw [e1, Real.sqrt_sq (div_nonneg rho_pos.le R0.le)]
    field_simp
  have top_iff : decide (Z.1 + 1 = G.nt) = true ↔ (G.BT (Z.1 + 1)).val = 1 := by
    rw [decide_eq_true_iff]
    constructor
    · intro h; rw [h, mesh.bt_one]
    · intro h
      by_contra hc
      have h1 := mesh.bt_step (Z.1 + 1) (by omega)
      have h2 := (bt_range mesh (i := Z.1 + 1) (by omega)).2.2
      linarith
  have h := NSOrbit.rnd_419 M G.L0 (G.BT Z.1) (G.BT (Z.1 + 1)) (G.BX Z.2) (G.BX (Z.2 + 1)) r1 r2 z1 z2 G.H
    (decide (Z.1 + 1 = G.nt)) R (z / R) mesh.L0_fin (mesh.bt_fin _ hi.le) (mesh.bt_fin _ hi)
    (mesh.bx_fin _ hq.le) (mesh.bx_fin _ hq) f1 f2 f3 f4 mesh.H_fin mesh.L0_pos bt.1 (mesh.bt_step _ hi) bt.2.2
    top_iff xj0 (mesh.bx_step _ hq) xn1
    (fun h => mesh.far_from_one _ hq.le (lt_of_lt_of_le (mesh.bx_step _ hq) xn1))
    (fun h => mesh.far_from_one _ hq h) R_low
    (fun h => R_high (by rw [decide_eq_false_iff_not] at h; omega))
    ((le_div_iff₀ R0).2 x_low) ((div_le_iff₀ R0).2 x_high) kept.low_fin.1 kept.low_fin.2
    (fun h => kept.high (by rwa [decide_eq_false_iff_not] at h))
    kept.r_num kept.r_quot kept.sq_next kept.sq_low kept.root_next kept.root_low kept.rho_1 kept.rho_2 kept.z_1
    kept.z_2
  rw [erho, ex] at h
  exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- `t = r/(r+L0)` and `s = 1 - t` at a point of the mesh cell. -/
private lemma pos_facts {M : ArithModel} {G : exterior_labels.Mesh} (mesh : exterior_labels.MeshTests M G)
    {Z : ℕ × ℕ} {rho z : ℝ} (inz : exterior_labels.InZ G Z rho z) (rho_pos : 0 < rho) :
    let R := Real.sqrt (rho ^ 2 + z ^ 2)
    let s := G.L0.val / (R + G.L0.val)
    let t := R / (R + G.L0.val)
    0 < R ∧ 0 < s ∧ 0 < t ∧ s + t = 1 ∧ (G.BT Z.1).val ≤ t ∧ t ≤ (G.BT (Z.1 + 1)).val := by
  intro R s t
  obtain ⟨hi, hq, R_low, R_high, _, _⟩ := inz
  have R0 : 0 < R := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos rho_pos 2) (sq_nonneg _))
  have L0 := mesh.L0_pos
  have d : 0 < R + G.L0.val := add_pos R0 L0
  have bt := bt_range mesh hi
  have e : s + t = 1 := by
    change G.L0.val / (R + G.L0.val) + R / (R + G.L0.val) = 1
    rw [← add_div, add_comm, div_self d.ne']
  have low : (G.BT Z.1).val ≤ t := by
    change (G.BT Z.1).val ≤ R / (R + G.L0.val)
    rw [le_div_iff₀ d]
    have h := (div_le_iff₀ (by linarith : 0 < 1 - (G.BT Z.1).val)).1 R_low
    nlinarith
  have high : t ≤ (G.BT (Z.1 + 1)).val := by
    change R / (R + G.L0.val) ≤ (G.BT (Z.1 + 1)).val
    rw [div_le_iff₀ d]
    rcases bt.2.2.lt_or_eq with h1 | h1
    · have h2 : Z.1 + 1 < G.nt := by
        by_contra hc
        have e1 : Z.1 + 1 = G.nt := by omega
        rw [e1, mesh.bt_one] at h1
        exact lt_irrefl _ h1
      have h := (le_div_iff₀ (by linarith : 0 < 1 - (G.BT (Z.1 + 1)).val)).1 (R_high h2)
      nlinarith
    · rw [h1]; linarith
  exact ⟨R0, div_pos L0 d, div_pos R0 d, e, low, high⟩

/-! ### The second test (lines 146-205) -/

/-- What the steps read of `enc`, `table` and the potentials, one entry per mesh cell. `l`, `q` are the classes of
`l` and of `l - n`. `Up l Z`, `Um q Z` are the four rows of `contributions[+1][l]`, `contributions[-1][q]`; `sg` is
`enc.scaled_gradient` of `Pgp`. -/
structure exterior_labels.Enc where
  encLam : ℕ × ℕ → Float64Val
  encG0 : ℕ × ℕ → Float64Val
  encGp : ℕ × ℕ → Float64Val
  thLo : ℕ → ℕ → ℕ × ℕ → Float64Val
  thUp : ℕ → ℕ → ℕ × ℕ → Float64Val
  d2th : ℕ → ℕ → ℕ × ℕ → Float64Val
  vpLo : ℕ → ℕ → ℕ × ℕ → Float64Val
  vpUp : ℕ → ℕ → ℕ × ℕ → Float64Val
  d2vp : ℕ → ℕ → ℕ × ℕ → Float64Val
  Up : ℕ → ℕ × ℕ → Fin 4 → Float64Val
  Um : ℕ → ℕ × ℕ → Fin 4 → Float64Val
  Pgp : ℕ × ℕ → Float64Val
  Pg0 : ℕ × ℕ → Float64Val
  sg : ℕ × ℕ → Float64Val
  c : Float64Val
  w0 : Float64Val
  cex : Float64Val

namespace exterior_labels

/-- The constant `.25`. -/
noncomputable def quarter (M : ArithModel) : Float64Val := lit M (1 / 4)

/-- The raised product of minus `c` and `w0`, lines 195 and 244. -/
noncomputable def shift (M : ArithModel) (E : Enc) : Float64Val :=
  M.mul_rn (M.mul_rn E.c.neg E.w0) (UPWARD M)

/-- Lines 193 and 242: the lowered sum that bounds the coefficient of `e` from below. -/
noncomputable def e_om (M : ArithModel) (E : Enc) (l q : ℕ) (Z : ℕ × ℕ) : Float64Val :=
  lowered M [float64One, M.mul_rn (M.add_rn (E.Up l Z 0) (E.Um q Z 0)).neg (UPWARD M), (E.thUp l q Z).neg]

/-- Line 192: the lowered difference of the lower bound of `θ` and `c`, at least zero. -/
noncomputable def pe (M : ArithModel) (E : Enc) (l q : ℕ) (Z : ℕ × ℕ) : Float64Val :=
  npMax (lowered M [E.thLo l q Z, E.c.neg]) float64Zero

/-- Line 194. -/
noncomputable def pa_om (M : ArithModel) (E : Enc) (l q : ℕ) (Z : ℕ × ℕ) : Float64Val :=
  lowered M [quarter M, E.Up l Z 1, E.Um q Z 1, (E.vpUp l q Z).neg]

/-- Line 195. -/
noncomputable def pa_s (M : ArithModel) (E : Enc) (l q : ℕ) (Z : ℕ × ℕ) : Float64Val :=
  lowered M [E.vpLo l q Z, (E.d2th l q Z).neg, shift M E, E.Up l Z 2, E.Um q Z 2]

/-- Lines 188 and 245 without the gradient term: `B_partner`. -/
noncomputable def pB (M : ArithModel) (E : Enc) (l q : ℕ) (Z : ℕ × ℕ) : Float64Val :=
  lowered M [E.Up l Z 3, E.Um q Z 3, (E.d2vp l q Z).neg]

/-- Line 171: `s` at the raised distance of the far corner; `h` is the result of `hypot`. -/
noncomputable def dfar (M : ArithModel) (G : Mesh) (h : Float64Val) : Float64Val :=
  M.div_rn G.L0 (M.add_rn (M.mul_rn h (UPWARD M)) G.L0)

/-- Lines 170-171: `s_lower_pair`. -/
noncomputable def sLow (M : ArithModel) (G : Mesh) (i : ℕ) (h : Float64Val) : Float64Val :=
  npMax (sLo M G i) (dfar M G h)

/-- Lines 196-197: the fourth coefficient; `s2up`, `s2lo` are the squares of the upper and the lower `s` of the pair. -/
noncomputable def pa_v (M : ArithModel) (G : Mesh) (B s2up s2lo : Float64Val) [Decidable (B.lt float64Zero)] :
    Float64Val :=
  M.div_rn (if B.lt float64Zero then M.mul_rn (M.mul_rn B s2up) (UPWARD M)
    else M.div_rn (M.mul_rn B s2lo) (UPWARD M)) G.L0sq

/-- Lines 172-174: the smaller of the number of `K` and the raised number of the mesh cell. -/
noncomputable def pairMin (M : ArithModel) (k z : Float64Val) : Float64Val := npMin k (M.mul_rn z (UPWARD M))

/-- Line 168: `r_pair`. -/
noncomputable def rpair (M : ArithModel) (G : Mesh) (K : Cell) (Z : ℕ × ℕ) : Float64Val :=
  npMin K.r2 (corners M G Z).2.1

open Classical in
/-- Lines 184-203, one pair `(Z, K)`: the second test for the classes `(l, q)` and the number `n`. -/
noncomputable def second_test (M : ArithModel) (G : Mesh) (E : Enc) (K : Cell) (m lb : ℕ) (kappa : Float64Val)
    (l q n : ℕ) (Z : ℕ × ℕ) : Prog Prop := do
  let s2up ← Lib.rel (sUp M G Z.1).IsFin npErr ((sUp M G Z.1).val ^ 2)
  let h ← Lib.rel (K.r2.IsFin ∧ K.z2.IsFin) npErr (Real.sqrt (K.r2.val ^ 2 + K.z2.val ^ 2))
  let s2lo ← Lib.rel (sLow M G Z.1 h).IsFin npErr ((sLow M G Z.1 h).val ^ 2)
  let x1 ← x_of M (n * m - 1) (rpair M G K Z)
  let x2 ← x_of M (n * m - 2) (rpair M G K Z)
  pointwise_test M (pe M E l q Z) (e_om M E l q Z) (pa_om M E l q Z) (pa_s M E l q Z)
    (pa_v M G (pB M E l q Z) s2up s2lo) (pairMin M K.lam (E.encLam Z)) (pairMin M K.g0 (E.encG0 Z))
    (pairMin M K.gp (E.encGp Z)) K.ell (charge M K n 0) (charge M K n 1) (charge M K n 2) (gamma M lb l K.gD) x1 x2
    (kappa7 M kappa)

open Classical in
/-- The range monitor at one pair of the second test. -/
structure PairKept (M : ArithModel) (G : Mesh) (E : Enc) (K : Cell) (m lb : ℕ) (kappa : Float64Val) (l q n : ℕ)
    (Z : ℕ × ℕ) : Prop where
  low_e : lowered.Kept M [E.thLo l q Z, E.c.neg]
  low_om : lowered.Kept M [float64One, M.mul_rn (M.add_rn (E.Up l Z 0) (E.Um q Z 0)).neg (UPWARD M), (E.thUp l q Z).neg]
  low_ao : lowered.Kept M [quarter M, E.Up l Z 1, E.Um q Z 1, (E.vpUp l q Z).neg]
  low_as : lowered.Kept M [E.vpLo l q Z, (E.d2th l q Z).neg, shift M E, E.Up l Z 2, E.Um q Z 2]
  low_B : lowered.Kept M [E.Up l Z 3, E.Um q Z 3, (E.d2vp l q Z).neg]
  up_om : Monitor.small ((M.add_rn (E.Up l Z 0) (E.Um q Z 0)).neg.val * (UPWARD M).val)
    (M.mul_rn (M.add_rn (E.Up l Z 0) (E.Um q Z 0)).neg (UPWARD M)) = false
  cw : Monitor.small (E.c.neg.val * E.w0.val) (M.mul_rn E.c.neg E.w0) = false
  cw_up : Monitor.small ((M.mul_rn E.c.neg E.w0).val * (UPWARD M).val) (shift M E) = false
  lam_up : Monitor.small ((E.encLam Z).val * (UPWARD M).val) (M.mul_rn (E.encLam Z) (UPWARD M)) = false
  g0_up : Monitor.small ((E.encG0 Z).val * (UPWARD M).val) (M.mul_rn (E.encG0 Z) (UPWARD M)) = false
  gp_up : Monitor.small ((E.encGp Z).val * (UPWARD M).val) (M.mul_rn (E.encGp Z) (UPWARD M)) = false
  s2up_range : InRange ((sUp M G Z.1).val ^ 2)
  hyp_range : InRange (Real.sqrt (K.r2.val ^ 2 + K.z2.val ^ 2))
  far : ∀ h ∈ Lib.rel (K.r2.IsFin ∧ K.z2.IsFin) npErr (Real.sqrt (K.r2.val ^ 2 + K.z2.val ^ 2)),
    (M.add_rn (M.mul_rn h (UPWARD M)) G.L0).IsFin ∧
    Monitor.small (h.val * (UPWARD M).val) (M.mul_rn h (UPWARD M)) = false ∧
    Monitor.small (G.L0.val / (M.add_rn (M.mul_rn h (UPWARD M)) G.L0).val) (dfar M G h) = false ∧
    InRange ((sLow M G Z.1 h).val ^ 2)
  av_neg : ∀ p ∈ Lib.rel (sUp M G Z.1).IsFin npErr ((sUp M G Z.1).val ^ 2),
    Monitor.small ((pB M E l q Z).val * p.val) (M.mul_rn (pB M E l q Z) p) = false ∧
    Monitor.small ((M.mul_rn (pB M E l q Z) p).val * (UPWARD M).val)
      (M.mul_rn (M.mul_rn (pB M E l q Z) p) (UPWARD M)) = false ∧
    Monitor.small ((M.mul_rn (M.mul_rn (pB M E l q Z) p) (UPWARD M)).val / G.L0sq.val)
      (M.div_rn (M.mul_rn (M.mul_rn (pB M E l q Z) p) (UPWARD M)) G.L0sq) = false
  av_pos : ∀ h ∈ Lib.rel (K.r2.IsFin ∧ K.z2.IsFin) npErr (Real.sqrt (K.r2.val ^ 2 + K.z2.val ^ 2)),
    ∀ p ∈ Lib.rel (sLow M G Z.1 h).IsFin npErr ((sLow M G Z.1 h).val ^ 2),
    Monitor.small ((pB M E l q Z).val * p.val) (M.mul_rn (pB M E l q Z) p) = false ∧
    Monitor.small ((M.mul_rn (pB M E l q Z) p).val / (UPWARD M).val)
      (M.div_rn (M.mul_rn (pB M E l q Z) p) (UPWARD M)) = false ∧
    Monitor.small ((M.div_rn (M.mul_rn (pB M E l q Z) p) (UPWARD M)).val / G.L0sq.val)
      (M.div_rn (M.div_rn (M.mul_rn (pB M E l q Z) p) (UPWARD M)) G.L0sq) = false
  x1 : XKept M (n * m - 1) (rpair M G K Z)
  x2 : XKept M (n * m - 2) (rpair M G K Z)
  test : ∀ s2up ∈ Lib.rel (sUp M G Z.1).IsFin npErr ((sUp M G Z.1).val ^ 2),
    ∀ h ∈ Lib.rel (K.r2.IsFin ∧ K.z2.IsFin) npErr (Real.sqrt (K.r2.val ^ 2 + K.z2.val ^ 2)),
    ∀ s2lo ∈ Lib.rel (sLow M G Z.1 h).IsFin npErr ((sLow M G Z.1 h).val ^ 2),
    ∀ x1 ∈ x_of M (n * m - 1) (rpair M G K Z), ∀ x2 ∈ x_of M (n * m - 2) (rpair M G K Z),
    TestKept M (pe M E l q Z) (e_om M E l q Z) (pa_om M E l q Z) (pa_s M E l q Z)
      (pa_v M G (pB M E l q Z) s2up s2lo) (pairMin M K.lam (E.encLam Z)) (pairMin M K.g0 (E.encG0 Z))
      (pairMin M K.gp (E.encGp Z)) K.ell (charge M K n 0) (charge M K n 1) (charge M K n 2) (gamma M lb l K.gD) x1 x2
      (kappa7 M kappa)

/-- The exact functions at one point, and what `tail_enclosures` says about the stored numbers there
(`weights/tail.md`, conclusions 6 and 7): `θ`, `dθ`, `ϖ`, `dϖ` are `θ_ab`, `ϖ_ab` and the bounds of their second
derivatives; `thP apP aaP bP` are `Th°`, `A°`, `AA°`, `B°` of the side + for `l`, the others of the side − for `q`. -/
structure TailBounds (E : Enc) (l q : ℕ) (Z : ℕ × ℕ) (θ dθ ϖ dϖ thP apP aaP bP thM apM aaM bM : ℝ) : Prop where
  th_lo : (E.thLo l q Z).val ≤ θ
  th_up : θ ≤ (E.thUp l q Z).val
  d2_th : dθ ≤ (E.d2th l q Z).val
  vp_lo : (E.vpLo l q Z).val ≤ ϖ
  vp_up : ϖ ≤ (E.vpUp l q Z).val
  d2_vp : dϖ ≤ (E.d2vp l q Z).val
  th0 : thP ≤ (E.Up l Z 0).val ∧ thM ≤ (E.Um q Z 0).val
  rows0 : 0 ≤ (E.Up l Z 0).val ∧ 0 ≤ (E.Um q Z 0).val
  row1 : (E.Up l Z 1).val ≤ apP ∧ (E.Um q Z 1).val ≤ apM
  row2 : (E.Up l Z 2).val ≤ aaP ∧ (E.Um q Z 2).val ≤ aaM
  row3 : (E.Up l Z 3).val ≤ bP ∧ (E.Um q Z 3).val ≤ bM

/-- The exact functions of a point, for all classes. A "point" is a place off the knot lines, with a speed of the
interval. `rho` is the distance to the axis, `z` the height; `lam gp g0` are `λ`, `|∇ω|′`, `|∇ω|₀`. -/
structure Exact (Pt : Type) where
  rho : Pt → ℝ
  z : Pt → ℝ
  lam : Pt → ℝ
  gp : Pt → ℝ
  g0 : Pt → ℝ
  th : ℕ → ℕ → Pt → ℝ
  dth : ℕ → ℕ → Pt → ℝ
  vp : ℕ → ℕ → Pt → ℝ
  dvp : ℕ → ℕ → Pt → ℝ
  thP : ℕ → Pt → ℝ
  apP : ℕ → Pt → ℝ
  aaP : ℕ → Pt → ℝ
  bP : ℕ → Pt → ℝ
  thM : ℕ → Pt → ℝ
  apM : ℕ → Pt → ℝ
  aaM : ℕ → Pt → ℝ
  bM : ℕ → Pt → ℝ

variable {Pt : Type}

/-- `h°`, `e°`, `a_ω°`, `a_s°`, `B°` of the page `weights/tail.md`, for the classes `(l, q)`. -/
def Exact.h (X : Exact Pt) (cform : ℝ) (l q : ℕ) (p : Pt) : ℝ := X.th l q p - cform
def Exact.e (X : Exact Pt) (l q : ℕ) (p : Pt) : ℝ := 1 - X.thP l p - X.thM q p - X.th l q p
noncomputable def Exact.aw (X : Exact Pt) (l q : ℕ) (p : Pt) : ℝ := 1 / 4 + X.apP l p + X.apM q p - X.vp l q p
def Exact.as (X : Exact Pt) (cform w0 : ℝ) (l q : ℕ) (p : Pt) : ℝ :=
  X.vp l q p - X.dth l q p - cform * w0 + X.aaP l p + X.aaM q p
def Exact.B (X : Exact Pt) (l q : ℕ) (p : Pt) : ℝ := X.bP l p + X.bM q p - X.dvp l q p

/-- `r`, `s = 1 - t` of a point, and `vB = (s/L0)² B°`. -/
noncomputable def Exact.R (X : Exact Pt) (p : Pt) : ℝ := Real.sqrt (X.rho p ^ 2 + X.z p ^ 2)
noncomputable def Exact.s (X : Exact Pt) (L0 : ℝ) (p : Pt) : ℝ := L0 / (X.R p + L0)
noncomputable def Exact.vB (X : Exact Pt) (L0 : ℝ) (l q : ℕ) (p : Pt) : ℝ := (X.s L0 p / L0) ^ 2 * X.B l q p

end exterior_labels

/-! ### Sums in `lowered` -/

/-- A finite `lowered` is not above the sum of its terms. -/
private lemma low_le (M : ArithModel) {ts : List Float64Val} (two : 2 ≤ ts.length) (seven : ts.length ≤ 7)
    (kept : lowered.Kept M ts) (hf : (lowered M ts).IsFin) : (lowered M ts).val ≤ (ts.map Float64Val.val).sum := by
  refine ((lowered.contract M ts two seven kept).2 hf).2.1.trans (sub_le_self _ ?_)
  refine mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (List.sum_nonneg fun x hx => ?_)
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
  exact abs_nonneg _

/-- the raised negative sum is not above `-(U0 + M0)`. -/
private lemma om_term (M : ArithModel) {a b : Float64Val} (a0 : 0 ≤ a.val) (b0 : 0 ≤ b.val)
    (fin : (M.mul_rn (M.add_rn a b).neg (UPWARD M)).IsFin)
    (q : Monitor.small ((M.add_rn a b).neg.val * (UPWARD M).val) (M.mul_rn (M.add_rn a b).neg (UPWARD M)) = false) :
    (M.mul_rn (M.add_rn a b).neg (UPWARD M)).val ≤ -(a.val + b.val) := by
  have hU := up_bounds M
  have f1 : (M.add_rn a b).IsFin := isFin_neg_iff.1 (mul_rn_isFin_args M fin).1
  have w := two_side (add_rn_rel_err M f1) (add_nonneg a0 b0)
  have w0 : 0 ≤ (M.add_rn a b).val := (mul_nonneg one_sub_u_nonneg (add_nonneg a0 b0)).trans w.1
  have t : (M.mul_rn (M.add_rn a b).neg (UPWARD M)).val
      ≤ -((1 - u) * ((1 - u) * (a.val + b.val) * (UPWARD M).val)) := by
    refine neg_step (mul_err M q fin) ?_ (mul_nonneg (mul_nonneg one_sub_u_nonneg (add_nonneg a0 b0)) (up_nonneg M))
    rw [val_neg, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right w.1 (up_nonneg M))
  refine t.trans (neg_le_neg ?_)
  have c : (1 : ℝ) ≤ (1 - u) * ((1 - u) * (1 + 90000 * u)) := by unfold u; norm_num
  have h1 : (1 : ℝ) ≤ (1 - u) * ((1 - u) * (UPWARD M).val) :=
    c.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU.2.1 one_sub_u_nonneg) one_sub_u_nonneg)
  refine (le_mul_of_one_le_right (add_nonneg a0 b0) h1).trans (le_of_eq (by ring))

/-- The raised product of minus `c` and `w0` is not above the exact product. -/
private lemma shift_term (M : ArithModel) {E : exterior_labels.Enc} (c0 : 0 ≤ E.c.val) (w00 : 0 ≤ E.w0.val)
    (fin : (exterior_labels.shift M E).IsFin)
    (q1 : Monitor.small (E.c.neg.val * E.w0.val) (M.mul_rn E.c.neg E.w0) = false)
    (q2 : Monitor.small ((M.mul_rn E.c.neg E.w0).val * (UPWARD M).val) (exterior_labels.shift M E) = false) :
    (exterior_labels.shift M E).val ≤ -(E.c.val * E.w0.val) := by
  have hU := up_bounds M
  have f1 : (M.mul_rn E.c.neg E.w0).IsFin := (mul_rn_isFin_args M fin).1
  have t1 : (M.mul_rn E.c.neg E.w0).val ≤ -((1 - u) * (E.c.val * E.w0.val)) := by
    refine neg_step (mul_err M q1 f1) ?_ (mul_nonneg c0 w00)
    rw [val_neg, neg_mul]
  have t2 : (exterior_labels.shift M E).val
      ≤ -((1 - u) * ((1 - u) * (E.c.val * E.w0.val) * (UPWARD M).val)) := by
    refine neg_step (mul_err M q2 fin) ?_
      (mul_nonneg (mul_nonneg one_sub_u_nonneg (mul_nonneg c0 w00)) (up_nonneg M))
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right t1 (up_nonneg M)
  refine t2.trans (neg_le_neg ?_)
  have c : (1 : ℝ) ≤ (1 - u) * ((1 - u) * (1 + 90000 * u)) := by unfold u; norm_num
  have h1 : (1 : ℝ) ≤ (1 - u) * ((1 - u) * (UPWARD M).val) :=
    c.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU.2.1 one_sub_u_nonneg) one_sub_u_nonneg)
  refine (le_mul_of_one_le_right (mul_nonneg c0 w00) h1).trans (le_of_eq (by ring))

/-- A raised bound of the field on the mesh cell is at least `X`, if the stored bound is at least `(1 - 23u) X`. -/
private lemma enc_raised (M : ArithModel) {a : Float64Val} {x : ℝ} (a0 : 0 ≤ a.val)
    (h : (1 - 23 * u) * x ≤ a.val) (fin : (M.mul_rn a (UPWARD M)).IsFin)
    (q : Monitor.small (a.val * (UPWARD M).val) (M.mul_rn a (UPWARD M)) = false) :
    x ≤ (M.mul_rn a (UPWARD M)).val ∧ 0 ≤ (M.mul_rn a (UPWARD M)).val := by
  have hU := up_bounds M
  have v := two_side (mul_err M q fin) (mul_nonneg a0 (up_nonneg M))
  have v0 : 0 ≤ (M.mul_rn a (UPWARD M)).val :=
    (mul_nonneg one_sub_u_nonneg (mul_nonneg a0 (up_nonneg M))).trans v.1
  refine ⟨?_, v0⟩
  rcases le_total x 0 with hx | hx
  · exact hx.trans v0
  have s : 0 ≤ 1 - 23 * u := by unfold u; norm_num
  have c : (1 : ℝ) ≤ (1 - u) * ((1 - 23 * u) * (1 + 90000 * u)) := by unfold u; norm_num
  have h1 : (1 - u) * ((1 - 23 * u) * x * (1 + 90000 * u)) ≤ (1 - u) * (a.val * (UPWARD M).val) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h hU.2.1 (by have := u_nonneg; linarith) a0) one_sub_u_nonneg
  exact ((le_mul_of_one_le_left hx c).trans (le_of_eq (by ring))).trans (h1.trans v.1)

/-- One passed second test: one `σ` for all points of `Z ∩ K` and every `k ≥ n m`. -/
private lemma pair_sound (M : ArithModel) {G : exterior_labels.Mesh} {E : exterior_labels.Enc}
    {K : exterior_labels.Cell} {m lb L Jmax l q n : ℕ} {Z : ℕ × ℕ} {kappa : Float64Val} {cform : ℝ}
    (mesh : exterior_labels.MeshTests M G) (data : exterior_labels.CellTests L Jmax K)
    (corners : exterior_labels.CornersKept M G Z)
    (cform0 : 0 ≤ cform) (c_ge : cform ≤ E.c.val) (w00 : 0 ≤ E.w0.val)
    (L0_enc : 0 ≤ (E.encG0 Z).val ∧ 0 ≤ (E.encGp Z).val ∧ 0 ≤ (E.encLam Z).val)
    (kap : (exterior_labels.kappa7 M kappa).IsFin → Real.sqrt (7 / 2) ≤ (exterior_labels.kappa7 M kappa).val)
    (m2 : 2 ≤ m) (n1 : 1 ≤ n) (mem : n * m < 2 ^ 53)
    (kept : exterior_labels.PairKept M G E K m lb kappa l q n Z)
    {r : Prop} (call : r ∈ exterior_labels.second_test M G E K m lb kappa l q n Z) (passed : r) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ rho z θ dθ ϖ dϖ thP apP aaP bP thM apM aaM bM lam gp g0 : ℝ,
      exterior_labels.InZ G Z rho z → 0 < rho → 0 ≤ z → rho ≤ K.r2.val → z ≤ K.z2.val →
      exterior_labels.TailBounds E l q Z θ dθ ϖ dϖ thP apP aaP bP thM apM aaM bM → cform ≤ θ →
      (1 - 23 * u) * lam ≤ (E.encLam Z).val → (1 - 23 * u) * gp ≤ (E.encGp Z).val →
      (1 - 23 * u) * g0 ≤ (E.encG0 Z).val → lam ≤ K.lam.val → 0 ≤ gp → gp ≤ K.gp.val → 0 ≤ g0 → g0 ≤ K.g0.val →
      ∀ k : ℕ, n * m ≤ k →
      PointP (θ - cform) (1 - thP - thM - θ) (1 / 4 + apP + apM - ϖ) (ϖ - dθ - cform * E.w0.val + aaP + aaM)
        ((G.L0.val / (Real.sqrt (rho ^ 2 + z ^ 2) + G.L0.val) / G.L0.val) ^ 2 * (bP + bM - dϖ)) lam gp g0 rho
        K.ell.val (exterior_labels.chargeV K n 0) (exterior_labels.chargeV K n 1) (exterior_labels.chargeV K n 2)
        (if l ≤ lb then K.gD.val else 0) k σ := by
  classical
  by_cases ex : ∃ rho z, exterior_labels.InZ G Z rho z ∧ 0 < rho ∧ 0 ≤ z ∧ rho ≤ K.r2.val
  swap
  · exact ⟨0, le_rfl, fun rho z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => absurd ⟨rho, z, h1, h2, h3, h4⟩ ex⟩
  obtain ⟨rho0, z0, inz0, rp0, zz0, rle0⟩ := ex
  obtain ⟨s2up, h2up, h, hh, s2lo, h2lo, x1, hx1, x2, hx2, call⟩ := call
  have tk := kept.test s2up h2up h hh s2lo h2lo x1 hx1 x2 hx2
  have nm2 : 2 ≤ n * m := le_trans m2 (Nat.le_mul_of_pos_left m n1)
  -- the radius of the pair
  have radius : ∀ rho z, exterior_labels.InZ G Z rho z → 0 < rho → 0 ≤ z → rho ≤ K.r2.val →
      (exterior_labels.rpair M G K Z).IsFin ∧ rho ≤ (exterior_labels.rpair M G K Z).val := by
    intro rho z inz rp zz rle
    have c := (corner_facts M mesh corners inz rp zz K.r1 K.r2 K.z1 K.z2 data.r1_fin data.r2_fin data.z1_fin
      data.z2_fin).1
    exact npMin_le_inf data.r2_fin rle c
  have rfin := (radius rho0 z0 inz0 rp0 zz0 rle0).1
  have rpos : 0 < (exterior_labels.rpair M G K Z).val := lt_of_lt_of_le rp0 (radius rho0 z0 inz0 rp0 zz0 rle0).2
  have xs1 := fun hf => x_spec M (k := n * m - 1) (by omega) rfin rpos kept.x1 hx1 hf
  have xs2 := fun hf => x_spec M (k := n * m - 2) (by omega) rfin rpos kept.x2 hx2 hf
  have kap0 : 0 ≤ (exterior_labels.kappa7 M kappa).val := by
    by_cases hf : (exterior_labels.kappa7 M kappa).IsFin
    · exact (Real.sqrt_nonneg _).trans (kap hf)
    · have : (exterior_labels.kappa7 M kappa).val = 0 := by
        rcases e : exterior_labels.kappa7 M kappa with ⟨v, hv⟩ | _ | _ | _
        · rw [e] at hf; exact absurd trivial hf
        all_goals rfl
      rw [this]
  have mul0 : ∀ a : Float64Val, 0 ≤ a.val → 0 ≤ (M.mul_rn a (UPWARD M)).val := by
    intro a a0
    by_cases hf : (M.mul_rn a (UPWARD M)).IsFin
    · rw [mul_rn_val M hf]; exact rn_nonneg M (mul_nonneg a0 (up_nonneg M))
    · have : (M.mul_rn a (UPWARD M)).val = 0 := by
        rcases e : M.mul_rn a (UPWARD M) with ⟨v, hv⟩ | _ | _ | _
        · rw [e] at hf; exact absurd trivial hf
        all_goals rfl
      rw [this]
  have g00 : 0 ≤ (exterior_labels.pairMin M K.g0 (E.encG0 Z)).val := npMin_nonneg data.g0_nonneg (mul0 _ L0_enc.1)
  have gp0 : 0 ≤ (exterior_labels.pairMin M K.gp (E.encGp Z)).val := npMin_nonneg data.gp_nonneg (mul0 _ L0_enc.2.1)
  have c := pointwise_test.contract M g00 gp0 (fun _ => data.ell_pos) (fun hf => (xs1 hf).2.2 (by omega)) kap0
    tk.kept tk.no_overflow call passed
  obtain ⟨fin, e0, eom0, σ, σ0, H⟩ := c
  have x1f : x1.IsFin := fin _ (by simp)
  have x2f : x2.IsFin := fin _ (by simp)
  have kf : (exterior_labels.kappa7 M kappa).IsFin := fin _ (by simp)
  have ef : (exterior_labels.pe M E l q Z).IsFin := fin _ (by simp)
  have eomf : (exterior_labels.e_om M E l q Z).IsFin := fin _ (by simp)
  have aof : (exterior_labels.pa_om M E l q Z).IsFin := fin _ (by simp)
  have asf : (exterior_labels.pa_s M E l q Z).IsFin := fin _ (by simp)
  have avf : (exterior_labels.pa_v M G (exterior_labels.pB M E l q Z) s2up s2lo).IsFin := fin _ (by simp)
  have lamf : (exterior_labels.pairMin M K.lam (E.encLam Z)).IsFin := fin _ (by simp)
  have g0f : (exterior_labels.pairMin M K.g0 (E.encG0 Z)).IsFin := fin _ (by simp)
  have gpf : (exterior_labels.pairMin M K.gp (E.encGp Z)).IsFin := fin _ (by simp)
  have c0f : (exterior_labels.charge M K n 0).IsFin := fin _ (by simp)
  have c1f : (exterior_labels.charge M K n 1).IsFin := fin _ (by simp)
  have c2f : (exterior_labels.charge M K n 2).IsFin := fin _ (by simp)
  have gf : (exterior_labels.gamma M lb l K.gD).IsFin := fin _ (by simp)
  have raised : ∀ i, (exterior_labels.charge M K n i).IsFin →
      exterior_labels.chargeV K n i ≤ (exterior_labels.charge M K n i).val := by
    intro i hf
    refine raised_ge M hf ?_ (up_one M)
    split
    · exact (data.charges_nonneg i).2
    · exact (data.charges_nonneg i).1
  have gam : (if l ≤ lb then K.gD.val else 0) ≤ (exterior_labels.gamma M lb l K.gD).val := by
    have h1 : (M.mul_rn K.gD (UPWARD M)).IsFin := (mul_rn_isFin_args M gf).1
    have h2 := raised_ge M h1 data.gD_nonneg (up_one M)
    unfold exterior_labels.gamma at gf ⊢
    rw [mul_rn_val M gf]
    split
    · rw [val_float64One, mul_one, rn_of_unbounded M (isFloat64Unbounded_val h1)]
      exact h2
    · rw [val_float64Zero, mul_zero, rn_zero]
  refine ⟨σ, σ0, fun rho z θ dθ ϖ dϖ thP apP aaP bP thM apM aaM bM lam gp g0 inz rp zz rle zle tail θge
    lamenc gpenc g0enc lamK gpn gpK g0n g0K k hk => ?_⟩
  have s1 := xs1 x1f
  have s2 := xs2 x2f
  have rd := radius rho z inz rp zz rle
  -- the radius and the two numbers `x`
  have rr : rho ^ 2 ≤ (exterior_labels.rpair M G K Z).val ^ 2 := pow_le_pow_left₀ rp.le rd.2 2
  have knm : ((n * m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have two : (2 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast nm2
  have cast1 : ((n * m - 1 : ℕ) : ℝ) = ((n * m : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have cast2 : ((n * m - 2 : ℕ) : ℝ) = ((n * m : ℕ) : ℝ) - 2 := by
    rw [Nat.cast_sub nm2]; norm_num
  have f1 : x1.val ≤ ((k : ℝ) - 1) ^ 2 / rho ^ 2 := by
    refine s1.2.1.trans ?_
    rw [cast1]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (pow_pos rp 2) rr
  have f2 : x2.val ≤ ((k : ℝ) - 2) ^ 2 / rho ^ 2 := by
    refine s2.2.1.trans ?_
    rw [cast2]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (pow_pos rp 2) rr
  -- (a) `e ≤ h°`, `e_om ≤ e°`
  have ha : (exterior_labels.pe M E l q Z).val ≤ θ - cform := by
    unfold exterior_labels.pe at ef ⊢
    rcases npMax_cases ef with e | e
    · rw [e] at ef ⊢
      have h1 := low_le M (by simp) (by simp) kept.low_e ef
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val_neg] at h1
      linarith [tail.th_lo]
    · rw [e, val_float64Zero]; linarith
  have heo : (exterior_labels.e_om M E l q Z).val ≤ 1 - thP - thM - θ := by
    have terms := lowered.terms_isFin M (ts := [float64One,
      M.mul_rn (M.add_rn (E.Up l Z 0) (E.Um q Z 0)).neg (UPWARD M), (E.thUp l q Z).neg]) eomf
    have t := om_term M tail.rows0.1 tail.rows0.2 (terms _ (by simp)) kept.up_om
    have h1 := low_le M (by simp) (by simp) kept.low_om eomf
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val_neg, val_float64One] at h1
    unfold exterior_labels.e_om
    linarith [tail.th0.1, tail.th0.2, tail.th_up]
  -- (b) `a_ω`, `a_s`
  have haom : (exterior_labels.pa_om M E l q Z).val ≤ 1 / 4 + apP + apM - ϖ := by
    have h1 := low_le M (by simp) (by simp) kept.low_ao aof
    have q4 : (exterior_labels.quarter M).val = 1 / 4 := by
      have hf : IsFloat64Unbounded (1 / 4) := by
        have := isFloat64Unbounded_zpow (e := -2) (by norm_num)
        norm_num at this; norm_num; exact this
      have hl := lit_val M (x := 1 / 4) (by
        rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax)
      exact hl.2.trans (rn_of_unbounded M hf)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val_neg, q4] at h1
    unfold exterior_labels.pa_om
    linarith [tail.row1.1, tail.row1.2, tail.vp_up]
  have has : (exterior_labels.pa_s M E l q Z).val ≤ ϖ - dθ - cform * E.w0.val + aaP + aaM := by
    have terms := lowered.terms_isFin M (ts := [E.vpLo l q Z, (E.d2th l q Z).neg, exterior_labels.shift M E,
      E.Up l Z 2, E.Um q Z 2]) asf
    have t := shift_term M (cform0.trans c_ge) w00 (terms _ (by simp)) kept.cw kept.cw_up
    have h1 := low_le M (by simp) (by simp) kept.low_as asf
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val_neg] at h1
    have cw : cform * E.w0.val ≤ E.c.val * E.w0.val := mul_le_mul_of_nonneg_right c_ge w00
    unfold exterior_labels.pa_s
    linarith [tail.row2.1, tail.row2.2, tail.vp_lo, tail.d2_th]
  -- (c) the fourth coefficient
  have hc : (exterior_labels.pa_v M G (exterior_labels.pB M E l q Z) s2up s2lo).val
      ≤ (G.L0.val / (Real.sqrt (rho ^ 2 + z ^ 2) + G.L0.val) / G.L0.val) ^ 2 * (bP + bM - dϖ) := by
    have pf := pos_facts mesh inz rp
    simp only at pf
    set R := Real.sqrt (rho ^ 2 + z ^ 2) with hR
    set s := G.L0.val / (R + G.L0.val) with hs
    obtain ⟨R0, s0, t0, st, tlo, thi⟩ := pf
    have L0 := mesh.L0_pos
    have bt := bt_range mesh inz.1
    have hU := up_bounds M
    have Un := up_nonneg M
    have u0 := u_nonneg
    have P0 : (0 : ℝ) ≤ npErr := u0.trans u_le_npErr
    have P1 : (0 : ℝ) ≤ 1 - npErr := by unfold npErr; norm_num
    have L2 : 0 < G.L0.val ^ 2 := pow_pos L0 2
    have near8 := abs_le.1 mesh.L0sq_near
    have h8 : (0 : ℝ) < 1 - 8 * u := by unfold u; norm_num
    have sqlo : (1 - 8 * u) * G.L0.val ^ 2 ≤ G.L0sq.val := by linarith [near8.1]
    have sqhi : G.L0sq.val ≤ (1 + 8 * u) * G.L0.val ^ 2 := by linarith [near8.2]
    have sqpos : 0 < G.L0sq.val := lt_of_lt_of_le (mul_pos h8 L2) sqlo
    have target : (s / G.L0.val) ^ 2 = s ^ 2 / G.L0.val ^ 2 := div_pow _ _ _
    rw [target]
    set B := exterior_labels.pB M E l q Z with hBd
    unfold exterior_labels.pa_v at avf ⊢
    have self := div_rn_isFin_left M avf
    have Bf : B.IsFin := by
      by_cases hb : B.lt float64Zero
      · rw [if_pos hb] at self
        exact (mul_rn_isFin_args M (mul_rn_isFin_args M self).1).1
      · rw [if_neg hb] at self
        exact (mul_rn_isFin_args M (div_rn_isFin_left M self)).1
    have Ble : B.val ≤ bP + bM - dϖ := by
      have h1 := low_le M (by simp) (by simp) kept.low_B (show (exterior_labels.pB M E l q Z).IsFin from hBd ▸ Bf)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val_neg] at h1
      rw [hBd]; unfold exterior_labels.pB
      linarith [tail.row3.1, tail.row3.2, tail.d2_vp]
    have s2t : 0 ≤ s ^ 2 / G.L0.val ^ 2 := div_nonneg (sq_nonneg _) L2.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left Ble s2t)
    by_cases hb : B.lt float64Zero
    · rw [if_pos hb] at self avf ⊢
      have Bneg : B.val < 0 := by
        obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin Bf
        rw [ev] at hb ⊢; exact hb
      have q := kept.av_neg s2up h2up
      -- `s_up ≥ (1-u) s`
      have sUpf : (exterior_labels.sUp M G Z.1).IsFin := by
        have hb1 := mesh.bt_fin Z.1 inz.1.le
        unfold exterior_labels.sUp
        rw [sub_rn_finite M isFin_float64One hb1, val_float64One, roundRNVal_isFin_iff]
        refine abs_rn_le_omegaMax M ?_
        rw [abs_of_nonneg (by linarith [bt.2.1])]
        exact le_trans (by linarith [bt.1]) one_le_omegaMax
      have sUpv : (1 - u) * s ≤ (exterior_labels.sUp M G Z.1).val := by
        have h1 := two_side (sub_rn_rel_err M (a := float64One) (b := G.BT Z.1) sUpf)
          (by rw [val_float64One]; linarith [bt.2.1])
        rw [val_float64One] at h1
        refine le_trans (mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg) h1.1
        linarith
      have sUp0 : 0 ≤ (exterior_labels.sUp M G Z.1).val :=
        (mul_nonneg one_sub_u_nonneg s0.le).trans sUpv
      have p := rel_spec h2up sUpf kept.s2up_range (sq_nonneg _)
      have pv : (1 - npErr) * ((1 - u) * s) ^ 2 ≤ s2up.val :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg one_sub_u_nonneg s0.le) sUpv 2) P1).trans p.2.1
      set W := (1 - npErr) * ((1 - u) * s) ^ 2 with hW
      have W0 : 0 ≤ W := mul_nonneg P1 (sq_nonneg _)
      have p0 : 0 ≤ s2up.val := W0.trans pv
      have mb : 0 ≤ -B.val := by linarith
      have f2 := (mul_rn_isFin_args M self).1
      have t1 : (M.mul_rn B s2up).val ≤ -((1 - u) * (-B.val * W)) := by
        refine neg_step (mul_err M q.1 f2) ?_ (mul_nonneg mb W0)
        have h1 := mul_le_mul_of_nonneg_left pv mb
        linarith
      have t2 : (M.mul_rn (M.mul_rn B s2up) (UPWARD M)).val
          ≤ -((1 - u) * ((1 - u) * (-B.val * W) * (1 + 90000 * u))) := by
        refine neg_step (mul_err M q.2.1 self) ?_
          (mul_nonneg (mul_nonneg one_sub_u_nonneg (mul_nonneg mb W0)) (by positivity))
        have h2 := mul_le_mul_of_nonneg_left hU.2.1
          (mul_nonneg one_sub_u_nonneg (mul_nonneg mb W0))
        have h3 : (M.mul_rn B s2up).val * (UPWARD M).val ≤ -((1 - u) * (-B.val * W)) * (UPWARD M).val :=
          mul_le_mul_of_nonneg_right t1 Un
        linarith
      set T := (1 - u) * ((1 - u) * (-B.val * W) * (1 + 90000 * u)) with hT
      have T0 : 0 ≤ T := mul_nonneg one_sub_u_nonneg
        (mul_nonneg (mul_nonneg one_sub_u_nonneg (mul_nonneg mb W0)) (by positivity))
      have t3 : (M.div_rn (M.mul_rn (M.mul_rn B s2up) (UPWARD M)) G.L0sq).val
          ≤ -((1 - u) * (T / ((1 + 8 * u) * G.L0.val ^ 2))) := by
        have d0 : 0 ≤ T / ((1 + 8 * u) * G.L0.val ^ 2) := div_nonneg T0 (mul_nonneg (by positivity) L2.le)
        refine neg_step (div_err M self mesh.L0sq_fin sqpos.ne' q.2.2 avf) ?_ d0
        have h1 : (M.mul_rn (M.mul_rn B s2up) (UPWARD M)).val / G.L0sq.val ≤ -T / G.L0sq.val :=
          div_le_div_of_nonneg_right t2 sqpos.le
        have h2 : T / ((1 + 8 * u) * G.L0.val ^ 2) ≤ T / G.L0sq.val := div_le_div_of_nonneg_left T0 sqpos sqhi
        rw [neg_div] at h1
        linarith
      refine t3.trans ?_
      have e1 : (1 - u) * (T / ((1 + 8 * u) * G.L0.val ^ 2))
          = ((1 - u) ^ 5 * (1 - npErr) * (1 + 90000 * u) / (1 + 8 * u)) * (s ^ 2 / G.L0.val ^ 2 * -B.val) := by
        rw [hT, hW]
        have h9 : (1 + 8 * u) ≠ 0 := by positivity
        have h10 : G.L0.val ≠ 0 := L0.ne'
        field_simp
      have one : 1 ≤ (1 - u) ^ 5 * (1 - npErr) * (1 + 90000 * u) / (1 + 8 * u) := by
        rw [le_div_iff₀ (by positivity)]
        unfold u npErr; norm_num
      have h4 := le_mul_of_one_le_left (mul_nonneg s2t mb) one
      rw [← e1] at h4
      have h5 : s ^ 2 / G.L0.val ^ 2 * -B.val = -(s ^ 2 / G.L0.val ^ 2 * B.val) := by ring
      linarith
    · rw [if_neg hb] at self avf ⊢
      have Bpos : 0 ≤ B.val := by
        obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin Bf
        rw [ev] at hb ⊢; exact not_lt.1 hb
      have q := kept.av_pos h hh s2lo h2lo
      have far := kept.far h hh
      -- `s_lower_pair ≤ (1+3u) s`
      have hhf := rel_spec hh ⟨data.r2_fin, data.z2_fin⟩ kept.hyp_range (Real.sqrt_nonneg _)
      set S := Real.sqrt (K.r2.val ^ 2 + K.z2.val ^ 2) with hS
      have RS : R ≤ S := by
        rw [hR, hS]
        exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ rp.le rle 2) (pow_le_pow_left₀ zz zle 2))
      have S0 : 0 ≤ S := R0.le.trans RS
      have h0 : 0 ≤ h.val := (mul_nonneg P1 S0).trans hhf.2.1
      have den := far.1
      have dff : (exterior_labels.dfar M G h).IsFin := by
        have hd : 0 < (M.add_rn (M.mul_rn h (UPWARD M)) G.L0).val := by
          have mf : (M.mul_rn h (UPWARD M)).IsFin := (add_rn_isFin_args M den).1
          have m0 : 0 ≤ (M.mul_rn h (UPWARD M)).val := by
            rw [mul_rn_val M mf]; exact rn_nonneg M (mul_nonneg h0 Un)
          rw [add_rn_val M den]
          exact lt_of_lt_of_le L0 (le_rn_of_le M (isFloat64Unbounded_val mesh.L0_fin) (le_add_of_nonneg_left m0))
        have hge : G.L0.val ≤ (M.add_rn (M.mul_rn h (UPWARD M)) G.L0).val := by
          have mf : (M.mul_rn h (UPWARD M)).IsFin := (add_rn_isFin_args M den).1
          have m0 : 0 ≤ (M.mul_rn h (UPWARD M)).val := by
            rw [mul_rn_val M mf]; exact rn_nonneg M (mul_nonneg h0 Un)
          rw [add_rn_val M den]
          exact le_rn_of_le M (isFloat64Unbounded_val mesh.L0_fin) (le_add_of_nonneg_left m0)
        unfold exterior_labels.dfar
        rw [div_rn_finite M mesh.L0_fin den hd.ne', roundRNVal_isFin_iff]
        refine abs_rn_le_omegaMax M ?_
        rw [abs_of_nonneg (div_nonneg L0.le hd.le)]
        exact ((div_le_one hd).2 hge).trans one_le_omegaMax
      have mf : (M.mul_rn h (UPWARD M)).IsFin := (add_rn_isFin_args M den).1
      have v1 := m_lo M far.2.1 mf (x := (1 - npErr) * S) (y := 1 + 90000 * u) hhf.2.1 hU.2.1 (mul_nonneg P1 S0)
        (by positivity)
      have one1 : (1 : ℝ) ≤ (1 - u) * (1 - npErr) * (1 + 90000 * u) := by unfold u npErr; norm_num
      have v1' : R ≤ (M.mul_rn h (UPWARD M)).val := by
        refine RS.trans ((le_mul_of_one_le_left S0 one1).trans (le_trans (le_of_eq (by ring)) v1))
      have v2 := a_lo M den (x := R) (y := G.L0.val) v1' le_rfl R0.le L0.le
      have dpos : 0 < (1 - u) * (R + G.L0.val) := mul_pos one_sub_u_pos (add_pos R0 L0)
      have dv := d_hi M far.2.2.1 dff den (x := G.L0.val) (y := (1 - u) * (R + G.L0.val)) le_rfl v2 L0.le dpos
      have dv0 : 0 ≤ (exterior_labels.dfar M G h).val := by
        have qq := d_lo M far.2.2.1 dff den (x := G.L0.val)
          (y := (M.add_rn (M.mul_rn h (UPWARD M)) G.L0).val) le_rfl le_rfl L0.le (lt_of_lt_of_le dpos v2)
        exact (mul_nonneg one_sub_u_nonneg (div_nonneg L0.le (dpos.le.trans v2))).trans qq
      have c3 : (1 + u) / (1 - u) ≤ 1 + 3 * u := by
        rw [div_le_iff₀ one_sub_u_pos]; unfold u; norm_num
      have dvs : (exterior_labels.dfar M G h).val ≤ (1 + 3 * u) * s := by
        refine dv.trans ?_
        have e2 : (1 + u) * (G.L0.val / ((1 - u) * (R + G.L0.val))) = (1 + u) / (1 - u) * s := by
          rw [hs]
          have h9 : (1 - u) ≠ 0 := one_sub_u_pos.ne'
          have h10 : R + G.L0.val ≠ 0 := (add_pos R0 L0).ne'
          field_simp
        rw [e2]
        exact mul_le_mul_of_nonneg_right c3 s0.le
      have loi : 0 ≤ (exterior_labels.sLo M G Z.1).val ∧ (exterior_labels.sLo M G Z.1).val ≤ (1 + 3 * u) * s := by
        have bf := mesh.bt_fin (Z.1 + 1) inz.1
        have bn0 : 0 ≤ (G.BT (Z.1 + 1)).val := bt.1.trans (mesh.bt_step Z.1 inz.1).le
        have f : (exterior_labels.sLo M G Z.1).IsFin := by
          unfold exterior_labels.sLo
          rw [sub_rn_finite M isFin_float64One bf, val_float64One, roundRNVal_isFin_iff]
          refine abs_rn_le_omegaMax M ?_
          rw [abs_of_nonneg (by linarith [bt.2.2])]
          exact le_trans (by linarith) one_le_omegaMax
        have h1 := two_side (sub_rn_rel_err M (a := float64One) (b := G.BT (Z.1 + 1)) f)
          (by rw [val_float64One]; linarith [bt.2.2])
        rw [val_float64One] at h1
        refine ⟨(mul_nonneg one_sub_u_nonneg (by linarith [bt.2.2])).trans h1.1, h1.2.trans ?_⟩
        exact mul_le_mul (by linarith) (by linarith) (by linarith [bt.2.2]) (by positivity)
      have sl := npMax_val (B := (1 + 3 * u) * s) loi.1 loi.2 dv0 dvs
      have slf : (exterior_labels.sLow M G Z.1 h).IsFin := by
        unfold exterior_labels.sLow npMax
        have f : (exterior_labels.sLo M G Z.1).IsFin := by
          have bf := mesh.bt_fin (Z.1 + 1) inz.1
          have bn0 : 0 ≤ (G.BT (Z.1 + 1)).val := bt.1.trans (mesh.bt_step Z.1 inz.1).le
          unfold exterior_labels.sLo
          rw [sub_rn_finite M isFin_float64One bf, val_float64One, roundRNVal_isFin_iff]
          refine abs_rn_le_omegaMax M ?_
          rw [abs_of_nonneg (by linarith [bt.2.2])]
          exact le_trans (by linarith) one_le_omegaMax
        obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin f
        obtain ⟨b, hb', eb⟩ := exists_finite_of_isFin dff
        rw [ea, eb, if_neg (by simp)]
        split_ifs <;> trivial
      have p := rel_spec h2lo slf far.2.2.2 (sq_nonneg _)
      set W := (1 + npErr) * ((1 + 3 * u) * s) ^ 2 with hW
      have pv : s2lo.val ≤ W :=
        p.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sl.1 sl.2 2) (by linarith))
      have p0 : 0 ≤ s2lo.val := (mul_nonneg P1 (sq_nonneg _)).trans p.2.1
      have W0 : 0 ≤ W := p0.trans pv
      have f2 := div_rn_isFin_left M self
      have t1 := m_hi M q.1 f2 (x := B.val) (y := W) le_rfl pv Bpos p0
      have t10 : 0 ≤ (M.mul_rn B s2lo).val := by
        rw [mul_rn_val M f2]; exact rn_nonneg M (mul_nonneg Bpos p0)
      have t2 := d_hi M q.2.1 self hU.1 (x := (1 + u) * (B.val * W)) (y := 1 + 90000 * u) t1 hU.2.1 t10
        (by positivity)
      have t20 : 0 ≤ (M.div_rn (M.mul_rn B s2lo) (UPWARD M)).val := by
        have qq := d_lo M q.2.1 self hU.1 (x := (M.mul_rn B s2lo).val) (y := (UPWARD M).val) le_rfl le_rfl t10
          (lt_of_lt_of_le one_pos (up_one M))
        exact (mul_nonneg one_sub_u_nonneg (div_nonneg t10 Un)).trans qq
      have t3 := d_hi M q.2.2 avf mesh.L0sq_fin
        (x := (1 + u) * ((1 + u) * (B.val * W) / (1 + 90000 * u))) (y := (1 - 8 * u) * G.L0.val ^ 2) t2 sqlo t20
        (mul_pos h8 L2)
      refine t3.trans ?_
      have e1 : (1 + u) * ((1 + u) * ((1 + u) * (B.val * W) / (1 + 90000 * u)) / ((1 - 8 * u) * G.L0.val ^ 2))
          = ((1 + u) ^ 3 * (1 + npErr) * (1 + 3 * u) ^ 2 / ((1 + 90000 * u) * (1 - 8 * u)))
            * (s ^ 2 / G.L0.val ^ 2 * B.val) := by
        rw [hW]
        have h9 : (1 - 8 * u) ≠ 0 := h8.ne'
        have h10 : G.L0.val ≠ 0 := L0.ne'
        have h11 : (1 + 90000 * u) ≠ 0 := by positivity
        field_simp
      rw [e1]
      refine mul_le_of_le_one_left (mul_nonneg s2t Bpos) ?_
      rw [div_le_one (mul_pos (by positivity) h8)]
      unfold u npErr; norm_num
  -- (d) the field
  have field : ∀ (a b : Float64Val) (x : ℝ), (exterior_labels.pairMin M a b).IsFin → x ≤ a.val → 0 ≤ b.val →
      (1 - 23 * u) * x ≤ b.val →
      Monitor.small (b.val * (UPWARD M).val) (M.mul_rn b (UPWARD M)) = false →
      x ≤ (exterior_labels.pairMin M a b).val := by
    intro a b x hf xa b0 xb qb
    unfold exterior_labels.pairMin at hf ⊢
    rcases npMin_cases hf with e | e
    · rw [e]; exact xa
    · rw [e] at hf ⊢; exact (enc_raised M b0 xb hf qb).1
  have hlam := field _ _ lam lamf lamK L0_enc.2.2 lamenc kept.lam_up
  have hg0 := field _ _ g0 g0f g0K L0_enc.1 g0enc kept.g0_up
  have hgp := field _ _ gp gpf gpK L0_enc.2.1 gpenc kept.gp_up
  refine step1 σ0 H e0 eom0 s1.1 s2.1 gp0 data.ell_pos ha heo ?_ hc hlam hg0 g0n hgp gpn (raised 0 c0f)
    (raised 1 c1f) (raised 2 c2f) gam f1 f2 (kap kf)
  have m1 : ∀ μ : ℝ, min ((exterior_labels.pa_om M E l q Z).val - μ) 0 ≤ min (1 / 4 + apP + apM - ϖ - μ) 0 :=
    fun μ => min_le_min (by linarith) le_rfl
  linarith [m1 ((exterior_labels.pairMin M K.lam (E.encLam Z)).val + (exterior_labels.charge M K n 0).val
    - (exterior_labels.e_om M E l q Z).val * x1.val)]


/-! ### All larger `n` (lines 210-213) -/

open Classical in
/-- The last `n ≤ N` that fails, or 0. -/
noncomputable def exterior_labels.last_failure (passes : ℕ → Prop) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun n => ¬ passes n).sup id

open Classical in
/-- Lines 212-213: the mark for no passing number, one million, if the last `n` fails. A row of `entries` is written if this number is below it. -/
noncomputable def exterior_labels.first_passing (passes : ℕ → Prop) (N J : ℕ) : ℕ :=
  if passes N then max (exterior_labels.last_failure passes N + 1) (J + 1) else 10 ^ 6

private lemma last_failure_lt {passes : ℕ → Prop} {N : ℕ} (N0 : 0 < N) (last : passes N) :
    exterior_labels.last_failure passes N < N := by
  classical
  unfold exterior_labels.last_failure
  refine (Finset.sup_lt_iff N0).2 fun b hb => ?_
  have hb' := Finset.mem_filter.1 hb
  refine lt_of_le_of_ne (Finset.mem_Icc.1 hb'.1).2 fun e => hb'.2 ?_
  have e' : b = N := e
  rw [e']; exact last

private lemma first_passing_spec {passes : ℕ → Prop} {N J : ℕ} (JN : J + 1 ≤ N)
    (h : exterior_labels.first_passing passes N J < 10 ^ 6) :
    passes N ∧ J + 1 ≤ exterior_labels.first_passing passes N J ∧
      ∀ n, exterior_labels.first_passing passes N J ≤ n → n ≤ N → passes n := by
  classical
  unfold exterior_labels.first_passing at h ⊢
  split_ifs at h ⊢ with last
  · refine ⟨last, le_max_right _ _, fun n hn nN => ?_⟩
    by_contra fail
    have n1 : 1 ≤ n := le_trans (le_trans (Nat.le_add_left 1 J) (le_max_right _ _)) hn
    have mem : n ∈ (Finset.Icc 1 N).filter fun n => ¬ passes n :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨n1, nN⟩, fail⟩
    have le : n ≤ exterior_labels.last_failure passes N := Finset.le_sup (f := id) mem
    have := le_trans (le_max_left _ _) hn
    omega
  · exact absurd h (lt_irrefl _)

/-! ### Outside the square (lines 231-278) -/

/-- The mesh cells marked at line 139. -/
noncomputable def exterior_labels.marked (M : ArithModel) (G : exterior_labels.Mesh) : Finset (ℕ × ℕ) :=
  open Classical in (Finset.range G.nt ×ˢ Finset.range G.nx).filter fun Z => exterior_labels.outside M G Z

/-- Line 232: `lam_ext`. -/
noncomputable def exterior_labels.lamExt (M : ArithModel) (E : exterior_labels.Enc) (Z : ℕ × ℕ) : Float64Val :=
  M.mul_rn (E.encLam Z) (UPWARD M)

/-- Line 146: `gradient_potential`; `s2` is the result of the square of `s_up`. -/
noncomputable def exterior_labels.gradPot (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (s2 : Float64Val) (Z : ℕ × ℕ) : Float64Val :=
  M.div_rn (M.mul_rn (M.mul_rn s2 (E.Pgp Z)) (exterior_labels.invT M G Z.1)) G.L0sq

/-- One half of the constant `SQRT_7_2`, rounded. -/
noncomputable def exterior_labels.halfSq (M : ArithModel) (sq : Float64Val) : Float64Val :=
  M.mul_rn (half M) sq

/-- Line 233: `gp_ext`. -/
noncomputable def exterior_labels.gpExt (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (sq s2 : Float64Val) (Z : ℕ × ℕ) : Float64Val :=
  M.mul_rn (M.mul_rn (M.mul_rn (exterior_labels.halfSq M sq) (exterior_labels.gradPot M G E s2 Z)) E.cex) (UPWARD M)

/-- Line 234: `gp_ext_dual`. -/
noncomputable def exterior_labels.gpDual (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (sq : Float64Val) (Z : ℕ × ℕ) : Float64Val :=
  M.mul_rn (M.div_rn (M.mul_rn (exterior_labels.halfSq M sq)
    (M.mul_rn (exterior_labels.sUp M G Z.1) (E.sg Z))) E.cex) (UPWARD M)

/-- Line 243: `A_om`. -/
noncomputable def exterior_labels.oA_om (M : ArithModel) (E : exterior_labels.Enc) (l q : ℕ) (Z : ℕ × ℕ) :
    Float64Val :=
  lowered M [exterior_labels.quarter M, E.Up l Z 1, E.Um q Z 1, (E.vpUp l q Z).neg, (exterior_labels.lamExt M E Z).neg]

/-- Line 244: `A`. -/
noncomputable def exterior_labels.oA (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (sq s2 : Float64Val) (l q : ℕ) (Z : ℕ × ℕ) : Float64Val :=
  lowered M [E.vpLo l q Z, (E.d2th l q Z).neg, exterior_labels.shift M E, E.Up l Z 2, E.Um q Z 2,
    (exterior_labels.gpExt M G E sq s2 Z).neg, M.mul_rn float64Two (npMin0 (exterior_labels.oA_om M E l q Z))]

/-- Line 245: `B`. -/
noncomputable def exterior_labels.oB (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (sq : Float64Val) (l q : ℕ) (Z : ℕ × ℕ) : Float64Val :=
  lowered M [E.Up l Z 3, E.Um q Z 3, (E.d2vp l q Z).neg, (exterior_labels.gpDual M G E sq Z).neg]

/-- Line 259: `radius`. -/
noncomputable def exterior_labels.radius (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (Z : ℕ × ℕ) : Float64Val :=
  M.mul_rn (M.mul_rn (G.BT (Z.1 + 1)) (G.Qup Z)) (UPWARD M)

/-- The base of the cross term outside the square, lines 148 and 258. -/
noncomputable def exterior_labels.cbase (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (sq s2 : Float64Val) (Z : ℕ × ℕ) : Float64Val :=
  M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn sq s2) (E.Pg0 Z)) (exterior_labels.invT M G Z.1)) G.L0

/-- Line 258: `C_ext`; `m2` is the result of the square of `UPWARD`. -/
noncomputable def exterior_labels.cExt (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (sq s2 m2 : Float64Val) (Z : ℕ × ℕ) : Float64Val :=
  M.mul_rn (exterior_labels.cbase M G E sq s2 Z) m2

/-- Lines 262-264: the least `|n|` of the pair of classes; 0 means that the pair is skipped. -/
def exterior_labels.n0 (l q : ℕ) : ℕ := if q = l then 2 * l else ((q : ℤ) - l).natAbs

/-- Lines 270-271: `holds`. This is the truth value of `pointwise_test` with the factor `UPWARD` in place of its
square. -/
def exterior_labels.holds (M : ArithModel) (e A B C x : Float64Val) : Prop :=
  pointwise_test.verdict M (UPWARD M) (UPWARD M) float64Zero e A B C x
    (M.mul_rn (M.mul_rn C.neg (M.sqrt_rn x)) (UPWARD M))

/-- Line 253, one entry of the array under the maximum; `t2` is the result of the square of `t_up`. -/
noncomputable def exterior_labels.bz (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (sq : Float64Val) (t2 : ℕ × ℕ → Float64Val) (l : ℕ) (Z : ℕ × ℕ) : Float64Val :=
  M.mul_rn (npMax (exterior_labels.oB M G E sq l l Z).neg float64Zero) (t2 Z)

/-- Line 148, one entry of `c_0` before `max`. -/
noncomputable def exterior_labels.cT (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (sq : Float64Val) (s2 : ℕ × ℕ → Float64Val) (Z : ℕ × ℕ) : Float64Val :=
  M.mul_rn (exterior_labels.cbase M G E sq (s2 Z) Z) (G.BT (Z.1 + 1))

/-- The entries for the pairs `(l, l)`, `l ≤ L`, on the marked cells. -/
noncomputable def exterior_labels.diagonal (M : ArithModel) (G : exterior_labels.Mesh) (L : ℕ)
    (f : ℕ → ℕ × ℕ → Float64Val) : List Float64Val :=
  (List.range (L + 1)).flatMap fun l => (exterior_labels.marked M G).toList.map (f l)

/-- Line 253: `b_0`. -/
noncomputable def exterior_labels.b_0 (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (L : ℕ) (sq : Float64Val) (t2 : ℕ × ℕ → Float64Val) : Float64Val :=
  M.mul_rn ((exterior_labels.diagonal M G L (exterior_labels.bz M G E sq t2)).foldl npMax float64Zero) (UPWARD M)

/-- Line 148: `c_0`; `m2` is the result of the square of `UPWARD`. -/
noncomputable def exterior_labels.c_0 (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (sq : Float64Val) (s2 : ℕ × ℕ → Float64Val) (m2 : Float64Val) : Float64Val :=
  M.mul_rn (((exterior_labels.marked M G).toList.map (exterior_labels.cT M G E sq s2)).foldl npMax float64Zero) m2

/-- Line 254: `need`; `r2` is the result of the square root of two, `m2` of the square of `UPWARD`. -/
noncomputable def exterior_labels.need (M : ArithModel) (b0 c0 r2 m2 : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn (M.div_rn b0 float64Two) (M.div_rn c0 r2)) m2

/-! ### The function -/

/-- The truth values and numbers that the steps produce, for one certificate cell. -/
structure exterior_labels.Out where
  first : Bool → ℕ → ℕ → Prop                     -- the first test, lines 108-124
  passes : Bool → ℕ → ℕ → Prop
  firstN : Bool → ℕ → ℕ
  nonzero_ok : Prop
  zero_ok : Prop
  a : Float64Val
  b0 : Float64Val
  c0 : Float64Val

/-- `exterior_labels` for one certificate cell `K`: the steps of lines 89-90, 95-124, 133-205, 210-213, 231-278.
`side = true` is the sign +1 (`n` itself), `false` is -1 (`-n`). `sq` is the double `SQRT_7_2`. -/
noncomputable def exterior_labels (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (T : exterior_labels.Table) (K : exterior_labels.Cell) (m L lb Jmax : ℕ) (kappa sq : Float64Val) :
    Prog exterior_labels.Out := do
  -- line 90
  let s35 ← Lib.rel True (2 * u) (Real.sqrt (7 / 2))
  Prog.require ((M.mul_rn s35 (UPWARD M)).le (exterior_labels.kappa7 M kappa))
  -- lines 108-124
  let first ← Prog.each fun i : Bool × ℕ × ℕ =>
    exterior_labels.first_test M m lb (exterior_labels.row M L T i.2.1 (exterior_labels.partner L i.2.1 i.2.2 i.1))
      K kappa i.2.1 i.2.2
  -- lines 184-205
  let second ← Prog.each fun i : Bool × ℕ × ℕ × (ℕ × ℕ) =>
    exterior_labels.second_test M G E K m lb kappa i.2.1 (exterior_labels.partner L i.2.1 i.2.2.1 i.1) i.2.2.1
      i.2.2.2
  -- the powers of the lines 146, 148, 251, 258
  let s2P ← Prog.each fun Z : ℕ × ℕ => Lib.rel (exterior_labels.sUp M G Z.1).IsFin npErr
    ((exterior_labels.sUp M G Z.1).val ^ 2)
  let s2C ← Prog.each fun Z : ℕ × ℕ => Lib.rel (exterior_labels.sUp M G Z.1).IsFin npErr
    ((exterior_labels.sUp M G Z.1).val ^ 2)
  let s2E ← Prog.each fun Z : ℕ × ℕ => Lib.rel (exterior_labels.sUp M G Z.1).IsFin npErr
    ((exterior_labels.sUp M G Z.1).val ^ 2)
  let t2 ← Prog.each fun Z : ℕ × ℕ => Lib.rel (G.BT (Z.1 + 1)).IsFin npErr ((G.BT (Z.1 + 1)).val ^ 2)
  let m2c ← Lib.rel True (1000 * u) ((UPWARD M).val ^ 2)
  let m2e ← Lib.rel True (1000 * u) ((UPWARD M).val ^ 2)
  let m2n ← Lib.rel True (1000 * u) ((UPWARD M).val ^ 2)
  let r2 ← Lib.rel True (2 * u) (Real.sqrt 2)
  -- line 265
  let x ← Prog.each fun i : ℕ × ℕ × (ℕ × ℕ) =>
    exterior_labels.x_of M (exterior_labels.n0 i.1 i.2.1 * m - 1) (exterior_labels.radius M G E i.2.2)
  let passes : Bool → ℕ → ℕ → Prop := fun side l n =>
    first (side, l, n) ∨ (K.J < n ∧
      ∀ Z : ℕ × ℕ, Z.1 < G.nt → Z.2 < G.nx → exterior_labels.meets M G K Z → second (side, l, n, Z))
  -- line 246, for all calls of `exterior_coefficients`
  let finite : Prop := ∀ l ≤ L, ∀ q ≤ L + 1, ∀ Z ∈ exterior_labels.marked M G,
    (exterior_labels.e_om M E l q Z).IsFin ∧ (exterior_labels.oA M G E sq (s2P Z) l q Z).IsFin ∧
    (exterior_labels.oB M G E sq l q Z).IsFin
  let a := (exterior_labels.diagonal M G L fun l Z => exterior_labels.oA M G E sq (s2P Z) l l Z).foldl npMin .posInf
  let e := (exterior_labels.diagonal M G L fun l Z => exterior_labels.e_om M E l l Z).foldl npMin .posInf
  let b0 := exterior_labels.b_0 M G E L sq t2
  let c0 := exterior_labels.c_0 M G E sq s2C m2c
  pure
    { first := fun side l n => first (side, l, n)
      passes := passes
      firstN := fun side l =>
        exterior_labels.first_passing (passes side l) (exterior_labels.Nl L Jmax l) K.J
      nonzero_ok := finite ∧ ∀ l ≤ L, ∀ q ≤ L + 1, exterior_labels.n0 l q ≠ 0 →
        ∀ Z ∈ exterior_labels.marked M G,
          exterior_labels.holds M (exterior_labels.e_om M E l q Z) (exterior_labels.oA M G E sq (s2P Z) l q Z)
            (exterior_labels.oB M G E sq l q Z) (exterior_labels.cExt M G E sq (s2E Z) m2e Z) (x (l, q, Z))
      zero_ok := finite ∧ a.IsFin ∧ float64Zero.le e ∧ (exterior_labels.need M b0 c0 r2 m2n).le a
      a := a
      b0 := b0
      c0 := c0 }

/-- The function has a result if the test of line 90 can pass. -/
theorem exterior_labels.exists_result (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (T : exterior_labels.Table) (K : exterior_labels.Cell) (m L lb Jmax : ℕ) (kappa sq : Float64Val)
    (test90 : ∃ s35 ∈ Lib.rel True (2 * u) (Real.sqrt (7 / 2)),
      (M.mul_rn s35 (UPWARD M)).le (exterior_labels.kappa7 M kappa)) :
    ∃ r, r ∈ exterior_labels M G E T K m L lb Jmax kappa sq := by
  have u0 := u_nonneg
  have h1 : u ≤ 1000 * u := by linarith
  have h2 : u ≤ 2 * u := by linarith
  have hx : ∀ k r, ∃ x, x ∈ exterior_labels.x_of M k r := fun k r =>
    Prog.exists_bind (Lib.exists_rel u_le_npErr) fun _ _ =>
      Prog.exists_bind (Lib.exists_rel u_le_npErr) fun _ _ => Prog.exists_pure _
  have hpt := fun a b c d e f g h i j k l n o p q =>
    pointwise_test.exists_result M a b c d e f g h i j k l n o p q
  have first : ∀ T5 l n, ∃ r, r ∈ exterior_labels.first_test M m lb T5 K kappa l n := fun _ _ _ =>
    Prog.exists_bind (hx _ _) fun _ _ => Prog.exists_bind (hx _ _) fun _ _ => hpt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have second : ∀ l q n Z, ∃ r, r ∈ exterior_labels.second_test M G E K m lb kappa l q n Z := fun _ _ _ _ =>
    Prog.exists_bind (Lib.exists_rel u_le_npErr) fun _ _ =>
      Prog.exists_bind (Lib.exists_rel u_le_npErr) fun _ _ =>
        Prog.exists_bind (Lib.exists_rel u_le_npErr) fun _ _ =>
          Prog.exists_bind (hx _ _) fun _ _ => Prog.exists_bind (hx _ _) fun _ _ =>
            hpt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have bind_of : ∀ {α β : Type} {p : Prog α} {f : α → Prog β} (a : α), a ∈ p → (∃ b, b ∈ f a) →
      ∃ b, b ∈ (p >>= f) := fun a ha h => by
    obtain ⟨b, hb⟩ := h
    exact ⟨b, a, ha, hb⟩
  obtain ⟨s35, hs, ht⟩ := test90
  unfold exterior_labels
  refine bind_of s35 hs ?_
  refine Prog.exists_bind (Prog.exists_require ht) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => first _ _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => second _ _ _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Lib.exists_rel u_le_npErr) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Lib.exists_rel u_le_npErr) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Lib.exists_rel u_le_npErr) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Lib.exists_rel u_le_npErr) fun _ _ => ?_
  refine Prog.exists_bind (Lib.exists_rel h1) fun _ _ => ?_
  refine Prog.exists_bind (Lib.exists_rel h1) fun _ _ => ?_
  refine Prog.exists_bind (Lib.exists_rel h1) fun _ _ => ?_
  refine Prog.exists_bind (Lib.exists_rel h2) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => hx _ _) fun _ _ => ?_
  exact Prog.exists_pure _

/-! ### Outside the square: proof -/

private lemma sUp_lo (M : ArithModel) {G : exterior_labels.Mesh} (mesh : exterior_labels.MeshTests M G)
    {i : ℕ} (hi : i < G.nt) {s t : ℝ} (s0 : 0 ≤ s) (st : s + t = 1) (tlo : (G.BT i).val ≤ t) :
    (exterior_labels.sUp M G i).IsFin ∧ (1 - u) * s ≤ (exterior_labels.sUp M G i).val := by
  have bt := bt_range mesh hi
  have hb := mesh.bt_fin i hi.le
  have f : (exterior_labels.sUp M G i).IsFin := by
    unfold exterior_labels.sUp
    rw [sub_rn_finite M isFin_float64One hb, val_float64One, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg (by linarith [bt.2.1])]
    exact le_trans (by linarith [bt.1]) one_le_omegaMax
  refine ⟨f, ?_⟩
  have h1 := two_side (sub_rn_rel_err M (a := float64One) (b := G.BT i) f)
    (by rw [val_float64One]; linarith [bt.2.1])
  rw [val_float64One] at h1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg) h1.1
  linarith

/-- `i_t = 1 / t_lo` is at least `(1-u)/t`. -/
private lemma invT_lo (M : ArithModel) {G : exterior_labels.Mesh} (mesh : exterior_labels.MeshTests M G)
    {i : ℕ} (hi : i < G.nt) (i0 : 0 < (G.BT i).val) {t : ℝ} (tlo : (G.BT i).val ≤ t)
    (q : Monitor.small (float64One.val / (G.BT i).val) (exterior_labels.invT M G i) = false)
    (f : (exterior_labels.invT M G i).IsFin) : (1 - u) * (1 / t) ≤ (exterior_labels.invT M G i).val :=
  d_lo M q f (mesh.bt_fin i hi.le) (x := 1) (y := t) (by rw [val_float64One]) tlo zero_le_one i0

/-- The monitor at `cbase`. -/
structure exterior_labels.CbaseKept (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (sq s2 : Float64Val) (Z : ℕ × ℕ) : Prop where
  c1 : Monitor.small (sq.val * s2.val) (M.mul_rn sq s2) = false
  c2 : Monitor.small ((M.mul_rn sq s2).val * (E.Pg0 Z).val) (M.mul_rn (M.mul_rn sq s2) (E.Pg0 Z)) = false
  inv : Monitor.small (float64One.val / (G.BT Z.1).val) (exterior_labels.invT M G Z.1) = false
  c3 : Monitor.small ((M.mul_rn (M.mul_rn sq s2) (E.Pg0 Z)).val * (exterior_labels.invT M G Z.1).val)
    (M.mul_rn (M.mul_rn (M.mul_rn sq s2) (E.Pg0 Z)) (exterior_labels.invT M G Z.1)) = false
  c4 : Monitor.small ((M.mul_rn (M.mul_rn (M.mul_rn sq s2) (E.Pg0 Z)) (exterior_labels.invT M G Z.1)).val / G.L0.val)
    (exterior_labels.cbase M G E sq s2 Z) = false

/-- `κ` of the page. -/
private lemma sq_ge {sq : Float64Val} (sq0 : 0 ≤ sq.val) (sq2 : 7 / 2 ≤ sq.val ^ 2) :
    Real.sqrt (7 / 2) ≤ sq.val := by
  rw [Real.sqrt_le_left sq0]; exact sq2

private lemma cbase_lo (M : ArithModel) {G : exterior_labels.Mesh} {E : exterior_labels.Enc} {sq s2 : Float64Val}
    {Z : ℕ × ℕ} (mesh : exterior_labels.MeshTests M G) (hi : Z.1 < G.nt) (i0 : 0 < (G.BT Z.1).val)
    (kept : exterior_labels.CbaseKept M G E sq s2 Z) (f : (exterior_labels.cbase M G E sq s2 Z).IsFin)
    (sq0 : 0 ≤ sq.val) (sq2 : 7 / 2 ≤ sq.val ^ 2) {s t W : ℝ} (s0 : 0 ≤ s) (tlo : (G.BT Z.1).val ≤ t)
    (W0 : 0 ≤ W) (hW : W ≤ s2.val) (P0 : 0 ≤ (E.Pg0 Z).val) :
    (1 - u) ^ 5 * (Real.sqrt (7 / 2) * W * (E.Pg0 Z).val / (t * G.L0.val))
      ≤ (exterior_labels.cbase M G E sq s2 Z).val := by
  have L0 := mesh.L0_pos
  have t0 : 0 < t := lt_of_lt_of_le i0 tlo
  have κ0 : 0 ≤ Real.sqrt (7 / 2) := Real.sqrt_nonneg _
  have f3 := div_rn_isFin_left M f
  have f2 := (mul_rn_isFin_args M f3).1
  have fi := (mul_rn_isFin_args M f3).2
  have f1 := (mul_rn_isFin_args M f2).1
  have o := one_sub_u_nonneg
  have v1 := m_lo M kept.c1 f1 (sq_ge sq0 sq2) hW κ0 W0
  have n1 : 0 ≤ (1 - u) * (Real.sqrt (7 / 2) * W) := mul_nonneg o (mul_nonneg κ0 W0)
  have v2 := m_lo M kept.c2 f2 v1 le_rfl n1 P0
  have n2 := mul_nonneg o (mul_nonneg n1 P0)
  have vi := invT_lo M mesh hi i0 tlo kept.inv fi
  have ni : 0 ≤ (1 - u) * (1 / t) := mul_nonneg o (div_nonneg zero_le_one t0.le)
  have v3 := m_lo M kept.c3 f3 v2 vi n2 ni
  have n3 := mul_nonneg o (mul_nonneg n2 ni)
  have v4 := d_lo M kept.c4 f mesh.L0_fin v3 le_rfl n3 L0
  refine le_trans (le_of_eq ?_) v4
  have h1 : t ≠ 0 := t0.ne'
  have h2 : G.L0.val ≠ 0 := L0.ne'
  field_simp

/-- The monitor at the coefficients of one pair of classes on one marked cell. -/
structure exterior_labels.CoefKept (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (sq s2 : Float64Val) (l q : ℕ) (Z : ℕ × ℕ) : Prop where
  s2_range : InRange ((exterior_labels.sUp M G Z.1).val ^ 2)
  low_om : lowered.Kept M [float64One, M.mul_rn (M.add_rn (E.Up l Z 0) (E.Um q Z 0)).neg (UPWARD M), (E.thUp l q Z).neg]
  low_ao : lowered.Kept M [exterior_labels.quarter M, E.Up l Z 1, E.Um q Z 1, (E.vpUp l q Z).neg,
    (exterior_labels.lamExt M E Z).neg]
  low_A : lowered.Kept M [E.vpLo l q Z, (E.d2th l q Z).neg, exterior_labels.shift M E, E.Up l Z 2, E.Um q Z 2,
    (exterior_labels.gpExt M G E sq s2 Z).neg, M.mul_rn float64Two (npMin0 (exterior_labels.oA_om M E l q Z))]
  low_B : lowered.Kept M [E.Up l Z 3, E.Um q Z 3, (E.d2vp l q Z).neg, (exterior_labels.gpDual M G E sq Z).neg]
  up_om : Monitor.small ((M.add_rn (E.Up l Z 0) (E.Um q Z 0)).neg.val * (UPWARD M).val)
    (M.mul_rn (M.add_rn (E.Up l Z 0) (E.Um q Z 0)).neg (UPWARD M)) = false
  cw : Monitor.small (E.c.neg.val * E.w0.val) (M.mul_rn E.c.neg E.w0) = false
  cw_up : Monitor.small ((M.mul_rn E.c.neg E.w0).val * (UPWARD M).val) (exterior_labels.shift M E) = false
  lam_up : Monitor.small ((E.encLam Z).val * (UPWARD M).val) (exterior_labels.lamExt M E Z) = false
  two : Monitor.small (float64Two.val * (npMin0 (exterior_labels.oA_om M E l q Z)).val)
    (M.mul_rn float64Two (npMin0 (exterior_labels.oA_om M E l q Z))) = false
  inv : Monitor.small (float64One.val / (G.BT Z.1).val) (exterior_labels.invT M G Z.1) = false
  g1 : Monitor.small (s2.val * (E.Pgp Z).val) (M.mul_rn s2 (E.Pgp Z)) = false
  g2 : Monitor.small ((M.mul_rn s2 (E.Pgp Z)).val * (exterior_labels.invT M G Z.1).val)
    (M.mul_rn (M.mul_rn s2 (E.Pgp Z)) (exterior_labels.invT M G Z.1)) = false
  g3 : Monitor.small ((M.mul_rn (M.mul_rn s2 (E.Pgp Z)) (exterior_labels.invT M G Z.1)).val / G.L0sq.val)
    (exterior_labels.gradPot M G E s2 Z) = false
  hk : Monitor.small ((half M).val * sq.val) (exterior_labels.halfSq M sq) = false
  e1 : Monitor.small ((exterior_labels.halfSq M sq).val * (exterior_labels.gradPot M G E s2 Z).val)
    (M.mul_rn (exterior_labels.halfSq M sq) (exterior_labels.gradPot M G E s2 Z)) = false
  e2 : Monitor.small ((M.mul_rn (exterior_labels.halfSq M sq) (exterior_labels.gradPot M G E s2 Z)).val * E.cex.val)
    (M.mul_rn (M.mul_rn (exterior_labels.halfSq M sq) (exterior_labels.gradPot M G E s2 Z)) E.cex) = false
  e3 : Monitor.small
    ((M.mul_rn (M.mul_rn (exterior_labels.halfSq M sq) (exterior_labels.gradPot M G E s2 Z)) E.cex).val
      * (UPWARD M).val) (exterior_labels.gpExt M G E sq s2 Z) = false
  d1 : Monitor.small ((exterior_labels.sUp M G Z.1).val * (E.sg Z).val)
    (M.mul_rn (exterior_labels.sUp M G Z.1) (E.sg Z)) = false
  d2 : Monitor.small ((exterior_labels.halfSq M sq).val * (M.mul_rn (exterior_labels.sUp M G Z.1) (E.sg Z)).val)
    (M.mul_rn (exterior_labels.halfSq M sq) (M.mul_rn (exterior_labels.sUp M G Z.1) (E.sg Z))) = false
  d3 : Monitor.small ((M.mul_rn (exterior_labels.halfSq M sq) (M.mul_rn (exterior_labels.sUp M G Z.1) (E.sg Z))).val
      / E.cex.val)
    (M.div_rn (M.mul_rn (exterior_labels.halfSq M sq) (M.mul_rn (exterior_labels.sUp M G Z.1) (E.sg Z))) E.cex) = false
  d4 : Monitor.small ((M.div_rn (M.mul_rn (exterior_labels.halfSq M sq)
      (M.mul_rn (exterior_labels.sUp M G Z.1) (E.sg Z))) E.cex).val * (UPWARD M).val)
    (exterior_labels.gpDual M G E sq Z) = false

/-- What `tail_enclosures` and the potentials say at a point of a marked cell. `s = L0/(r+L0)`, `t = r/(r+L0)`. -/
structure exterior_labels.PotBounds (G : exterior_labels.Mesh) (E : exterior_labels.Enc) (Z : ℕ × ℕ)
    (rho R s t gp g0 : ℝ) : Prop where
  gp_nonneg : 0 ≤ gp
  g0_nonneg : 0 ≤ g0
  P_gp_nonneg : 0 ≤ (E.Pgp Z).val
  P_g0_nonneg : 0 ≤ (E.Pg0 Z).val
  gp_le : gp ≤ s ^ 3 * (E.Pgp Z).val / (G.L0.val ^ 2 * t)
  g0_le : g0 ≤ s ^ 3 * (E.Pg0 Z).val / (G.L0.val ^ 2 * t)
  scaled : (E.sg Z).IsFin → (1 - 4 * u) * (s * (E.Pgp Z).val / t) ≤ (E.sg Z).val   -- `tail_enclosures`, `scaled_gradient`
  Q_le : rho / R ≤ (G.Qup Z).val                                            -- `tail_enclosures`, `Q_up`

/-- The coefficients of lines 242-245 bound the exact ones at one point. -/
private lemma coef_bounds (M : ArithModel) {G : exterior_labels.Mesh} {E : exterior_labels.Enc}
    {sq s2 : Float64Val} {l q : ℕ} {Z : ℕ × ℕ} {cform : ℝ} (mesh : exterior_labels.MeshTests M G)
    (hi : Z.1 < G.nt) (i0 : 0 < (G.BT Z.1).val)
    (cform0 : 0 ≤ cform) (c_ge : cform ≤ E.c.val) (w00 : 0 ≤ E.w0.val) (cex0 : 0 < E.cex.val) (cex_fin : E.cex.IsFin)
    (sq0 : 0 ≤ sq.val) (sq2 : 7 / 2 ≤ sq.val ^ 2) (encLam0 : 0 ≤ (E.encLam Z).val)
    (kept : exterior_labels.CoefKept M G E sq s2 l q Z)
    (h2 : s2 ∈ Lib.rel (exterior_labels.sUp M G Z.1).IsFin npErr ((exterior_labels.sUp M G Z.1).val ^ 2))
    (eomf : (exterior_labels.e_om M E l q Z).IsFin) (Af : (exterior_labels.oA M G E sq s2 l q Z).IsFin)
    (Bf : (exterior_labels.oB M G E sq l q Z).IsFin)
    {rho R s t θ dθ ϖ dϖ thP apP aaP bP thM apM aaM bM lam gp g0 : ℝ}
    (s0 : 0 < s) (st : s + t = 1) (tlo : (G.BT Z.1).val ≤ t)
    (tail : exterior_labels.TailBounds E l q Z θ dθ ϖ dϖ thP apP aaP bP thM apM aaM bM)
    (lamenc : (1 - 23 * u) * lam ≤ (E.encLam Z).val)
    (pot : exterior_labels.PotBounds G E Z rho R s t gp g0) :
    (exterior_labels.e_om M E l q Z).val ≤ 1 - thP - thM - θ ∧
    (exterior_labels.oA M G E sq s2 l q Z).val
      ≤ (ϖ - dθ - cform * E.w0.val + aaP + aaM) - Real.sqrt (7 / 2) / 2 * gp * (E.cex.val / s)
        + 2 * min (1 / 4 + apP + apM - ϖ - lam) 0 ∧
    (exterior_labels.oB M G E sq l q Z).val
      ≤ (bP + bM - dϖ) - (G.L0.val / s) ^ 2 * (Real.sqrt (7 / 2) / 2 * gp / (E.cex.val / s)) := by
  have u0 := u_nonneg
  have o := one_sub_u_nonneg
  have hU := up_bounds M
  have Un := up_nonneg M
  have L0 := mesh.L0_pos
  have t0 : 0 < t := lt_of_lt_of_le i0 tlo
  have κ0 : 0 ≤ Real.sqrt (7 / 2) := Real.sqrt_nonneg _
  have κsq := sq_ge sq0 sq2
  have P0 : (0 : ℝ) ≤ npErr := u0.trans u_le_npErr
  have P1 : (0 : ℝ) ≤ 1 - npErr := by unfold npErr; norm_num
  have su := sUp_lo M mesh hi s0.le st tlo
  have p := rel_spec h2 su.1 kept.s2_range (sq_nonneg _)
  set W := (1 - npErr) * ((1 - u) * s) ^ 2 with hW
  have W0 : 0 ≤ W := mul_nonneg P1 (sq_nonneg _)
  have pv : W ≤ s2.val :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg o s0.le) su.2 2) P1).trans p.2.1
  have Aterms := lowered.terms_isFin M (ts := [E.vpLo l q Z, (E.d2th l q Z).neg, exterior_labels.shift M E,
    E.Up l Z 2, E.Um q Z 2, (exterior_labels.gpExt M G E sq s2 Z).neg,
    M.mul_rn float64Two (npMin0 (exterior_labels.oA_om M E l q Z))]) Af
  have Bterms := lowered.terms_isFin M (ts := [E.Up l Z 3, E.Um q Z 3, (E.d2vp l q Z).neg,
    (exterior_labels.gpDual M G E sq Z).neg]) Bf
  have gpf : (exterior_labels.gpExt M G E sq s2 Z).IsFin := isFin_neg_iff.1 (Aterms _ (by simp))
  have dualf : (exterior_labels.gpDual M G E sq Z).IsFin := isFin_neg_iff.1 (Bterms _ (by simp))
  have twof : (M.mul_rn float64Two (npMin0 (exterior_labels.oA_om M E l q Z))).IsFin := Aterms _ (by simp)
  -- `½ SQRT_7_2`
  have half_v := half_val M
  -- the gradient term of `A`
  have gp_low : Real.sqrt (7 / 2) / 2 * gp * (E.cex.val / s) ≤ (exterior_labels.gpExt M G E sq s2 Z).val := by
    have f3 := (mul_rn_isFin_args M gpf).1
    have f2 := (mul_rn_isFin_args M f3).1
    have fh := (mul_rn_isFin_args M f2).1
    have fg := (mul_rn_isFin_args M f2).2
    have fg2 := div_rn_isFin_left M fg
    have fg1 := (mul_rn_isFin_args M fg2).1
    have fi := (mul_rn_isFin_args M fg2).2
    have near8 := abs_le.1 mesh.L0sq_near
    have L2 : 0 < G.L0.val ^ 2 := pow_pos L0 2
    have h8 : (0 : ℝ) < 1 - 8 * u := by unfold u; norm_num
    have sqpos : 0 < G.L0sq.val := lt_of_lt_of_le (mul_pos h8 L2) (by linarith [near8.1])
    have sqhi : G.L0sq.val ≤ (1 + 8 * u) * G.L0.val ^ 2 := by linarith [near8.2]
    have v1 := m_lo M kept.g1 fg1 pv (le_refl (E.Pgp Z).val) W0 pot.P_gp_nonneg
    have n1 := mul_nonneg o (mul_nonneg W0 pot.P_gp_nonneg)
    have vi := invT_lo M mesh hi i0 tlo kept.inv fi
    have ni : 0 ≤ (1 - u) * (1 / t) := mul_nonneg o (div_nonneg zero_le_one t0.le)
    have v2 := m_lo M kept.g2 fg2 v1 vi n1 ni
    have n2 := mul_nonneg o (mul_nonneg n1 ni)
    have v3 := d_lo M kept.g3 fg mesh.L0sq_fin v2 sqhi n2 sqpos
    have n3 : 0 ≤ (1 - u) * ((1 - u) * ((1 - u) * (W * (E.Pgp Z).val) * ((1 - u) * (1 / t)))
        / ((1 + 8 * u) * G.L0.val ^ 2)) := mul_nonneg o (div_nonneg n2 (mul_nonneg (by positivity) L2.le))
    have vh := m_lo M kept.hk fh (x := 1 / 2) (y := Real.sqrt (7 / 2)) (by rw [half_v.2]) κsq (by norm_num) κ0
    have nh : 0 ≤ (1 - u) * (1 / 2 * Real.sqrt (7 / 2)) := mul_nonneg o (mul_nonneg (by norm_num) κ0)
    have v4 := m_lo M kept.e1 f2 vh v3 nh n3
    have n4 := mul_nonneg o (mul_nonneg nh n3)
    have v5 := m_lo M kept.e2 f3 v4 (le_refl E.cex.val) n4 cex0.le
    have n5 := mul_nonneg o (mul_nonneg n4 cex0.le)
    have v6 := m_lo M kept.e3 gpf v5 hU.2.1 n5 (by positivity)
    refine le_trans ?_ v6
    have target : Real.sqrt (7 / 2) / 2 * gp * (E.cex.val / s)
        ≤ Real.sqrt (7 / 2) / 2 * (s ^ 2 * (E.Pgp Z).val / (G.L0.val ^ 2 * t)) * E.cex.val := by
      have h1 : Real.sqrt (7 / 2) / 2 * gp * (E.cex.val / s)
          ≤ Real.sqrt (7 / 2) / 2 * (s ^ 3 * (E.Pgp Z).val / (G.L0.val ^ 2 * t)) * (E.cex.val / s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pot.gp_le (by positivity)) (div_nonneg cex0.le s0.le)
      refine h1.trans (le_of_eq ?_)
      have h2 : s ≠ 0 := s0.ne'
      have h3 : t ≠ 0 := t0.ne'
      have h4 : G.L0.val ≠ 0 := L0.ne'
      field_simp
    refine target.trans ?_
    have e : (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * (1 / 2 * Real.sqrt (7 / 2)) *
          ((1 - u) * ((1 - u) * ((1 - u) * (W * (E.Pgp Z).val) * ((1 - u) * (1 / t)))
            / ((1 + 8 * u) * G.L0.val ^ 2)))) * E.cex.val) * (1 + 90000 * u))
        = ((1 - u) ^ 10 * (1 - npErr) * (1 + 90000 * u) / (1 + 8 * u))
          * (Real.sqrt (7 / 2) / 2 * (s ^ 2 * (E.Pgp Z).val / (G.L0.val ^ 2 * t)) * E.cex.val) := by
      rw [hW]
      have h2 : (1 + 8 * u) ≠ 0 := by positivity
      have h3 : t ≠ 0 := t0.ne'
      have h4 : G.L0.val ≠ 0 := L0.ne'
      field_simp
    rw [e]
    refine le_mul_of_one_le_left ?_ ?_
    · exact mul_nonneg (mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg (sq_nonneg _) pot.P_gp_nonneg) (mul_nonneg (sq_nonneg _) t0.le))) cex0.le
    · rw [le_div_iff₀ (by positivity)]
      unfold u npErr; norm_num
  -- the gradient term of `B`
  have dual_low : (G.L0.val / s) ^ 2 * (Real.sqrt (7 / 2) / 2 * gp / (E.cex.val / s))
      ≤ (exterior_labels.gpDual M G E sq Z).val := by
    have f3 := (mul_rn_isFin_args M dualf).1
    have f2 := div_rn_isFin_left M f3
    have fh := (mul_rn_isFin_args M f2).1
    have f1 := (mul_rn_isFin_args M f2).2
    have h4u : (0 : ℝ) ≤ 1 - 4 * u := by unfold u; norm_num
    have gsc : 0 ≤ (1 - 4 * u) * (s * (E.Pgp Z).val / t) :=
      mul_nonneg h4u (div_nonneg (mul_nonneg s0.le pot.P_gp_nonneg) t0.le)
    have su0 : 0 ≤ (1 - u) * s := mul_nonneg o s0.le
    have v1 := m_lo M kept.d1 f1 su.2 (pot.scaled (mul_rn_isFin_args M f1).2) su0 gsc
    have n1 := mul_nonneg o (mul_nonneg su0 gsc)
    have vh := m_lo M kept.hk fh (x := 1 / 2) (y := Real.sqrt (7 / 2)) (by rw [half_v.2]) κsq (by norm_num) κ0
    have nh : 0 ≤ (1 - u) * (1 / 2 * Real.sqrt (7 / 2)) := mul_nonneg o (mul_nonneg (by norm_num) κ0)
    have v2 := m_lo M kept.d2 f2 vh v1 nh n1
    have n2 := mul_nonneg o (mul_nonneg nh n1)
    have v3 := d_lo M kept.d3 f3 cex_fin v2 (le_refl E.cex.val) n2 cex0
    have n3 := mul_nonneg o (div_nonneg n2 cex0.le)
    have v4 := m_lo M kept.d4 dualf v3 hU.2.1 n3 (by positivity)
    refine le_trans ?_ v4
    have target : (G.L0.val / s) ^ 2 * (Real.sqrt (7 / 2) / 2 * gp / (E.cex.val / s))
        ≤ Real.sqrt (7 / 2) / 2 * (s ^ 2 * (E.Pgp Z).val / t) / E.cex.val := by
      have h1 : (G.L0.val / s) ^ 2 * (Real.sqrt (7 / 2) / 2 * gp / (E.cex.val / s))
          ≤ (G.L0.val / s) ^ 2 * (Real.sqrt (7 / 2) / 2 * (s ^ 3 * (E.Pgp Z).val / (G.L0.val ^ 2 * t))
            / (E.cex.val / s)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left pot.gp_le (by positivity)) (div_nonneg cex0.le s0.le)) (sq_nonneg _)
      refine h1.trans (le_of_eq ?_)
      have h2 : s ≠ 0 := s0.ne'
      have h3 : t ≠ 0 := t0.ne'
      have h4 : G.L0.val ≠ 0 := L0.ne'
      have h5 : E.cex.val ≠ 0 := cex0.ne'
      field_simp
    refine target.trans ?_
    have e : (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * (1 / 2 * Real.sqrt (7 / 2)) *
          ((1 - u) * ((1 - u) * s * ((1 - 4 * u) * (s * (E.Pgp Z).val / t))))) / E.cex.val) * (1 + 90000 * u))
        = ((1 - u) ^ 6 * (1 - 4 * u) * (1 + 90000 * u))
          * (Real.sqrt (7 / 2) / 2 * (s ^ 2 * (E.Pgp Z).val / t) / E.cex.val) := by
      have h3 : t ≠ 0 := t0.ne'
      have h5 : E.cex.val ≠ 0 := cex0.ne'
      field_simp
    rw [e]
    refine le_mul_of_one_le_left ?_ ?_
    · exact div_nonneg (mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg (sq_nonneg _) pot.P_gp_nonneg) t0.le)) cex0.le
    · unfold u; norm_num
  -- `e_om`
  have heo : (exterior_labels.e_om M E l q Z).val ≤ 1 - thP - thM - θ := by
    have terms := lowered.terms_isFin M (ts := [float64One,
      M.mul_rn (M.add_rn (E.Up l Z 0) (E.Um q Z 0)).neg (UPWARD M), (E.thUp l q Z).neg]) eomf
    have tm := om_term M tail.rows0.1 tail.rows0.2 (terms _ (by simp)) kept.up_om
    have h1 := low_le M (by simp) (by simp) kept.low_om eomf
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val_neg, val_float64One] at h1
    unfold exterior_labels.e_om
    linarith [tail.th0.1, tail.th0.2, tail.th_up]
  refine ⟨heo, ?_, ?_⟩
  · -- `A`
    set aom := exterior_labels.oA_om M E l q Z with haom
    have m0f : (npMin0 aom).IsFin := (mul_rn_isFin_args M twof).2
    have aof : aom.IsFin := fin_of_npMin0 m0f (lowered.ne_posInf M _)
    have lam_up : lam ≤ (exterior_labels.lamExt M E Z).val := by
      have aoterms := lowered.terms_isFin M (ts := [exterior_labels.quarter M, E.Up l Z 1, E.Um q Z 1,
        (E.vpUp l q Z).neg, (exterior_labels.lamExt M E Z).neg]) (show (lowered M _).IsFin from aof)
      have lf : (exterior_labels.lamExt M E Z).IsFin := isFin_neg_iff.1 (aoterms _ (by simp))
      exact (enc_raised M encLam0 lamenc lf kept.lam_up).1
    have aoval : aom.val ≤ 1 / 4 + apP + apM - ϖ - lam := by
      have h1 := low_le M (by simp) (by simp) kept.low_ao (show (lowered M _).IsFin from aof)
      have q4 : (exterior_labels.quarter M).val = 1 / 4 := by
        have hf : IsFloat64Unbounded (1 / 4) := by
          have := isFloat64Unbounded_zpow (e := -2) (by norm_num)
          norm_num at this; norm_num; exact this
        have hl := lit_val M (x := 1 / 4) (by
          rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax)
        exact hl.2.trans (rn_of_unbounded M hf)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val_neg, q4] at h1
      rw [haom]; unfold exterior_labels.oA_om
      linarith [tail.row1.1, tail.row1.2, tail.vp_up]
    have m0 := npMin0_of_fin aof
    set w := M.mul_rn float64Two (npMin0 aom) with hw
    have wval : w.val ≤ 2 * min (1 / 4 + apP + apM - ϖ - lam) 0 + 90000 * u * |w.val| := by
      have h1 := (near (mul_err M kept.two twof)).1
      rw [val_float64Two, m0.2] at h1
      have h2 : min aom.val 0 ≤ min (1 / 4 + apP + apM - ϖ - lam) 0 := min_le_min aoval le_rfl
      rw [← hw] at h1
      linarith
    have tm := shift_term M (cform0.trans c_ge) w00 (Aterms _ (by simp)) kept.cw kept.cw_up
    have cw : cform * E.w0.val ≤ E.c.val * E.w0.val := mul_le_mul_of_nonneg_right c_ge w00
    have h := lowered_le M (by simp) (by simp) kept.low_A Af
      (taus := [ϖ, -dθ, -(cform * E.w0.val), aaP, aaM,
        -(Real.sqrt (7 / 2) / 2 * gp * (E.cex.val / s)), 2 * min (1 / 4 + apP + apM - ϖ - lam) 0])
      (.cons (self_le _ (tail.vp_lo)) (.cons (self_le _ (by rw [val_neg]; linarith [tail.d2_th]))
        (.cons (self_le _ (by linarith)) (.cons (self_le _ tail.row2.1) (.cons (self_le _ tail.row2.2)
          (.cons (self_le _ (by rw [val_neg]; linarith)) (.cons wval .nil)))))))
    simp only [List.sum_cons, List.sum_nil, add_zero] at h
    unfold exterior_labels.oA
    linarith
  · have h := low_le M (by simp) (by simp) kept.low_B Bf
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val_neg] at h
    unfold exterior_labels.oB
    linarith [tail.row3.1, tail.row3.2, tail.d2_vp]

/-- The monitor at the test of one pair of classes on one marked cell (lines 265-271). -/
structure exterior_labels.HoldKept (M : ArithModel) (e A B C x : Float64Val) : Prop where
  Ax : Monitor.small (A.val * x.val) (M.mul_rn A x) = false
  Cs : Monitor.small (C.neg.val * (M.sqrt_rn x).val) (M.mul_rn C.neg (M.sqrt_rn x)) = false
  Csu : Monitor.small ((M.mul_rn C.neg (M.sqrt_rn x)).val * (UPWARD M).val)
    (M.mul_rn (M.mul_rn C.neg (M.sqrt_rn x)) (UPWARD M)) = false
  low1 : lowered.Kept M [M.mul_rn A x, B.neg]
  low2 : lowered.Kept M [M.mul_rn A x, B, M.mul_rn (M.mul_rn C.neg (M.sqrt_rn x)) (UPWARD M)]
  CC : Monitor.small (C.val * C.val) (M.mul_rn C C) = false
  CCu : Monitor.small ((M.mul_rn C C).val * (UPWARD M).val) (M.mul_rn (M.mul_rn C C) (UPWARD M)) = false
  fourA : Monitor.small ((four M).val * A.val) (M.mul_rn (four M) A) = false
  fourAB : Monitor.small ((M.mul_rn (four M) A).val * B.val)
    (M.mul_rn (M.mul_rn (four M) A) B) = false
  no_overflow : A.IsFin → B.IsFin → (M.mul_rn (M.mul_rn (four M) A) B).IsFin

/-- A passed test of lines 270-271 gives a `σ` for the computed numbers. -/
private lemma holds_sigma (M : ArithModel) {e A B C x : Float64Val} (kept : exterior_labels.HoldKept M e A B C x)
    (hx : x.IsFin → 0 < x.val) (Afin : float64Zero.le A → A.IsFin) (Bfin : float64Zero.le B → B.IsFin)
    (C0 : C.IsFin → 0 ≤ C.val) (xf : x.IsFin) (h : exterior_labels.holds M e A B C x) :
    C.IsFin ∧ ∃ σ : ℝ, 0 ≤ σ ∧ ∀ a' b' x' c' : ℝ, A.val ≤ a' → B.val ≤ b' → x.val ≤ x' → 0 ≤ c' → c' ≤ C.val →
      σ ≤ a' ∧ 0 ≤ b' + σ * x' ∧ c' ^ 2 ≤ 4 * (a' - σ) * (b' + σ * x') := by
  have hU := up_bounds M
  have U0 : 0 < (UPWARD M).val := lt_of_lt_of_le one_pos (up_one M)
  have marg : (1 + u) ^ 2 ≤ (1 - u) ^ 3 * (UPWARD M).val := by
    have h1 : (1 + u) ^ 2 ≤ (1 - u) ^ 3 * (1 + 90000 * u) := by unfold u; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left hU.2.1 (pow_nonneg one_sub_u_nonneg 3))
  have fin := verdict_fin M hU.1 U0 kept.no_overflow Afin Bfin h
  obtain ⟨Af, Bf, Cf⟩ := fin
  have C00 := C0 Cf
  refine ⟨Cf, sigma_of (hx xf) C00 ?_⟩
  obtain ⟨_, _, h1 | h1⟩ := h
  · exact Or.inl (way_one M xf (hx xf) C00 U0 marg h1.1 h1.2 kept.Ax kept.Cs kept.Csu kept.low1 kept.low2)
  · refine Or.inr (way_two M Af Bf hU.1 U0 marg h1.1 h1.2.1 h1.2.2 (kept.no_overflow Af Bf) kept.CC kept.CCu
      kept.fourA kept.fourAB)

/-! ### Outside: the two tests -/

private lemma marked_mem {M : ArithModel} {G : exterior_labels.Mesh} {Z : ℕ × ℕ}
    (h : Z ∈ exterior_labels.marked M G) : Z.1 < G.nt ∧ Z.2 < G.nx ∧ exterior_labels.outside M G Z := by
  classical
  have h' := Finset.mem_filter.1 h
  have h'' := Finset.mem_product.1 h'.1
  exact ⟨Finset.mem_range.1 h''.1, Finset.mem_range.1 h''.2, h'.2⟩

/-- A marked cell is not in the first ring (test of line 140), so `t_lo > 0`. -/
private lemma marked_t {M : ArithModel} {G : exterior_labels.Mesh} (mesh : exterior_labels.MeshTests M G)
    {Z : ℕ × ℕ} (h : Z ∈ exterior_labels.marked M G) : 0 < (G.BT Z.1).val := by
  obtain ⟨hi, hq, out⟩ := marked_mem h
  have h0 : Z.1 ≠ 0 := by
    intro e
    refine mesh.first_ring Z.2 hq ?_
    have : Z = (0, Z.2) := Prod.ext e rfl
    rwa [this] at out
  have h1 := step_mono (f := fun i => (G.BT i).val) mesh.bt_step 1 Z.1 (by omega) hi.le
  have h2 := mesh.bt_step 0 (by omega)
  rw [mesh.bt_zero] at h2
  exact lt_of_lt_of_le h2 h1

/-- Lines 265-271 for one pair of classes on one marked cell: (P) holds at all points of the cell, for every
`k ≥ n0 m`, with one `σ`. -/
private lemma outside_pair (M : ArithModel) {G : exterior_labels.Mesh} {E : exterior_labels.Enc}
    {sq s2 s2e m2 x : Float64Val} {l q m : ℕ} {Z : ℕ × ℕ} {cform : ℝ} (mesh : exterior_labels.MeshTests M G)
    (hZ : Z ∈ exterior_labels.marked M G)
    (cform0 : 0 ≤ cform) (c_ge : cform ≤ E.c.val) (w00 : 0 ≤ E.w0.val) (cex0 : 0 < E.cex.val) (cex_fin : E.cex.IsFin)
    (sq0 : 0 ≤ sq.val) (sq2 : 7 / 2 ≤ sq.val ^ 2) (encLam0 : 0 ≤ (E.encLam Z).val)
    (P_g0 : 0 ≤ (E.Pg0 Z).val)
    (kept : exterior_labels.CoefKept M G E sq s2 l q Z)
    (ckept : exterior_labels.CbaseKept M G E sq s2e Z)
    (s2e_range : InRange ((exterior_labels.sUp M G Z.1).val ^ 2))
    (m2_call : m2 ∈ Lib.rel True (1000 * u) ((UPWARD M).val ^ 2))
    (cm2 : Monitor.small ((exterior_labels.cbase M G E sq s2e Z).val * m2.val)
      (exterior_labels.cExt M G E sq s2e m2 Z) = false)
    (hkept : exterior_labels.HoldKept M (exterior_labels.e_om M E l q Z) (exterior_labels.oA M G E sq s2 l q Z)
      (exterior_labels.oB M G E sq l q Z) (exterior_labels.cExt M G E sq s2e m2 Z) x)
    (xkept : exterior_labels.XKept M (exterior_labels.n0 l q * m - 1) (exterior_labels.radius M G E Z))
    (rad_fin : (exterior_labels.radius M G E Z).IsFin)
    (rad1 : Monitor.small ((G.BT (Z.1 + 1)).val * (G.Qup Z).val) (M.mul_rn (G.BT (Z.1 + 1)) (G.Qup Z)) = false)
    (rad2 : Monitor.small ((M.mul_rn (G.BT (Z.1 + 1)) (G.Qup Z)).val * (UPWARD M).val)
      (exterior_labels.radius M G E Z) = false)
    (h2 : s2 ∈ Lib.rel (exterior_labels.sUp M G Z.1).IsFin npErr ((exterior_labels.sUp M G Z.1).val ^ 2))
    (h2e : s2e ∈ Lib.rel (exterior_labels.sUp M G Z.1).IsFin npErr ((exterior_labels.sUp M G Z.1).val ^ 2))
    (hx : x ∈ exterior_labels.x_of M (exterior_labels.n0 l q * m - 1) (exterior_labels.radius M G E Z))
    (eomf : (exterior_labels.e_om M E l q Z).IsFin) (Af : (exterior_labels.oA M G E sq s2 l q Z).IsFin)
    (Bf : (exterior_labels.oB M G E sq l q Z).IsFin)
    (m2le : 2 ≤ m) (n00 : exterior_labels.n0 l q ≠ 0) (mem : exterior_labels.n0 l q * m < 2 ^ 53)
    (passed : exterior_labels.holds M (exterior_labels.e_om M E l q Z) (exterior_labels.oA M G E sq s2 l q Z)
      (exterior_labels.oB M G E sq l q Z) (exterior_labels.cExt M G E sq s2e m2 Z) x) (xf : x.IsFin) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ rho z θ dθ ϖ dϖ thP apP aaP bP thM apM aaM bM lam gp g0 : ℝ,
      exterior_labels.InZ G Z rho z → 0 < rho →
      exterior_labels.TailBounds E l q Z θ dθ ϖ dϖ thP apP aaP bP thM apM aaM bM → cform ≤ θ →
      (1 - 23 * u) * lam ≤ (E.encLam Z).val →
      exterior_labels.PotBounds G E Z rho (Real.sqrt (rho ^ 2 + z ^ 2))
        (G.L0.val / (Real.sqrt (rho ^ 2 + z ^ 2) + G.L0.val))
        (Real.sqrt (rho ^ 2 + z ^ 2) / (Real.sqrt (rho ^ 2 + z ^ 2) + G.L0.val)) gp g0 →
      ∀ k : ℕ, exterior_labels.n0 l q * m ≤ k →
      PointP (θ - cform) (1 - thP - thM - θ) (1 / 4 + apP + apM - ϖ) (ϖ - dθ - cform * E.w0.val + aaP + aaM)
        ((G.L0.val / (Real.sqrt (rho ^ 2 + z ^ 2) + G.L0.val) / G.L0.val) ^ 2 * (bP + bM - dϖ)) lam gp g0 rho
        (E.cex.val / (G.L0.val / (Real.sqrt (rho ^ 2 + z ^ 2) + G.L0.val))) 0 0 0 0 k σ := by
  classical
  by_cases ex : ∃ rho z, exterior_labels.InZ G Z rho z ∧ 0 < rho ∧
      rho / Real.sqrt (rho ^ 2 + z ^ 2) ≤ (G.Qup Z).val
  swap
  · exact ⟨0, le_rfl, fun rho z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _ h3 =>
      absurd ⟨rho, z, h1, h2, h3.Q_le⟩ ex⟩
  obtain ⟨rho1, z1, inz1, rp1, q1⟩ := ex
  have hi := (marked_mem hZ).1
  have i0 := marked_t mesh hZ
  have L0 := mesh.L0_pos
  have u0 := u_nonneg
  have o := one_sub_u_nonneg
  have hU := up_bounds M
  have bt := bt_range mesh hi
  have n01 : 1 ≤ exterior_labels.n0 l q := Nat.one_le_iff_ne_zero.2 n00
  have n0m : 2 ≤ exterior_labels.n0 l q * m := le_trans m2le (Nat.le_mul_of_pos_left m n01)
  -- the radius is at least `t Q`
  have radius : ∀ rho z, exterior_labels.InZ G Z rho z → 0 < rho →
      rho / Real.sqrt (rho ^ 2 + z ^ 2) ≤ (G.Qup Z).val →
      0 < rho * (G.L0.val / (Real.sqrt (rho ^ 2 + z ^ 2) + G.L0.val)) / G.L0.val ∧
      rho * (G.L0.val / (Real.sqrt (rho ^ 2 + z ^ 2) + G.L0.val)) / G.L0.val
        ≤ (exterior_labels.radius M G E Z).val := by
    intro rho z inz rp qle
    have pf := pos_facts mesh inz rp
    simp only at pf
    set R := Real.sqrt (rho ^ 2 + z ^ 2) with hR
    obtain ⟨R0, s0, t0, st, tlo, thi⟩ := pf
    have e : rho * (G.L0.val / (R + G.L0.val)) / G.L0.val = R / (R + G.L0.val) * (rho / R) := by
      have h1 : R ≠ 0 := R0.ne'
      have h2 : R + G.L0.val ≠ 0 := (add_pos R0 L0).ne'
      have h3 : G.L0.val ≠ 0 := L0.ne'
      field_simp
    rw [e]
    have Q0 : 0 < rho / R := div_pos rp R0
    refine ⟨mul_pos t0 Q0, ?_⟩
    have f1 := (mul_rn_isFin_args M rad_fin).1
    have tu0 : 0 ≤ (G.BT (Z.1 + 1)).val := t0.le.trans thi
    have v1 := m_lo M rad1 f1 (x := (G.BT (Z.1 + 1)).val) (y := rho / R) le_rfl qle tu0 Q0.le
    have v2 := m_lo M rad2 rad_fin v1 hU.2.1 (mul_nonneg o (mul_nonneg tu0 Q0.le)) (by positivity)
    have one1 : (1 : ℝ) ≤ (1 - u) * (1 - u) * (1 + 90000 * u) := by unfold u; norm_num
    refine (mul_le_mul_of_nonneg_right thi Q0.le).trans ?_
    refine (le_mul_of_one_le_left (mul_nonneg tu0 Q0.le) one1).trans (le_trans (le_of_eq (by ring)) v2)
  have rpos : 0 < (exterior_labels.radius M G E Z).val :=
    lt_of_lt_of_le (radius rho1 z1 inz1 rp1 q1).1 (radius rho1 z1 inz1 rp1 q1).2
  have xs := fun hf => x_spec M (k := exterior_labels.n0 l q * m - 1) (by omega) rad_fin rpos xkept hx hf
  -- `x` is finite: a passed test uses it
  have m2v : m2.IsFin ∧ 1 + 90000 * u ≤ m2.val := by
    have U1 := up_one M
    have h1 : 1 ≤ (UPWARD M).val ^ 2 := one_le_pow₀ U1
    have h2 : (UPWARD M).val ^ 2 ≤ 10 ^ 99 := by
      have : (UPWARD M).val ≤ 2 := by
        have h3 : u ≤ 1 / 10 ^ 15 := u_le
        linarith [hU.2.2]
      exact (pow_le_pow_left₀ (up_nonneg M) this 2).trans (by norm_num)
    have p := rel_spec m2_call trivial (inRange_of_one_le h1 h2) (sq_nonneg _)
    refine ⟨p.1, le_trans ?_ p.2.1⟩
    have s0 : (0 : ℝ) ≤ 1 - 1000 * u := by unfold u; norm_num
    have c : 1 + 90000 * u ≤ (1 - 1000 * u) * (1 + 90000 * u) ^ 2 := by unfold u; norm_num
    exact c.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU.2.1 2) s0)
  have P1 : (0 : ℝ) ≤ 1 - npErr := by unfold npErr; norm_num
  have κ0 : 0 ≤ Real.sqrt (7 / 2) := Real.sqrt_nonneg _
  -- `C` is at least `κ s² P0 / (t L0)`
  have C_low : (exterior_labels.cExt M G E sq s2e m2 Z).IsFin → ∀ s t : ℝ, 0 ≤ s → s + t = 1 →
      (G.BT Z.1).val ≤ t →
      Real.sqrt (7 / 2) * (s ^ 2 * (E.Pg0 Z).val / (t * G.L0.val)) ≤ (exterior_labels.cExt M G E sq s2e m2 Z).val := by
    intro Cf s t s0 st tlo
    have t0 : 0 < t := lt_of_lt_of_le i0 tlo
    have su := sUp_lo M mesh hi s0 st tlo
    have p := rel_spec h2e su.1 s2e_range (sq_nonneg _)
    set W := (1 - npErr) * ((1 - u) * s) ^ 2 with hW
    have W0 : 0 ≤ W := mul_nonneg P1 (sq_nonneg _)
    have pv : W ≤ s2e.val :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg o s0) su.2 2) P1).trans p.2.1
    have cf := (mul_rn_isFin_args M Cf).1
    have v1 := cbase_lo M mesh hi i0 ckept cf sq0 sq2 s0 tlo W0 pv P_g0
    have n1 : 0 ≤ (1 - u) ^ 5 * (Real.sqrt (7 / 2) * W * (E.Pg0 Z).val / (t * G.L0.val)) :=
      mul_nonneg (pow_nonneg o 5) (div_nonneg (mul_nonneg (mul_nonneg κ0 W0) P_g0) (mul_nonneg t0.le L0.le))
    have v2 := m_lo M cm2 Cf v1 m2v.2 n1 (by positivity)
    refine le_trans ?_ v2
    have e : (1 - u) * ((1 - u) ^ 5 * (Real.sqrt (7 / 2) * W * (E.Pg0 Z).val / (t * G.L0.val)) * (1 + 90000 * u))
        = ((1 - u) ^ 8 * (1 - npErr) * (1 + 90000 * u))
          * (Real.sqrt (7 / 2) * (s ^ 2 * (E.Pg0 Z).val / (t * G.L0.val))) := by
      rw [hW]; ring
    rw [e]
    refine le_mul_of_one_le_left (mul_nonneg κ0 (div_nonneg (mul_nonneg (sq_nonneg _) P_g0)
      (mul_nonneg t0.le L0.le))) ?_
    unfold u npErr; norm_num
  have C0 : (exterior_labels.cExt M G E sq s2e m2 Z).IsFin → 0 ≤ (exterior_labels.cExt M G E sq s2e m2 Z).val := by
    intro Cf
    have pf := pos_facts mesh inz1 rp1
    simp only at pf
    obtain ⟨_, s0, t0, st, tlo, _⟩ := pf
    refine le_trans ?_ (C_low Cf _ _ s0.le st tlo)
    exact mul_nonneg κ0 (div_nonneg (mul_nonneg (sq_nonneg _) P_g0) (mul_nonneg t0.le L0.le))
  obtain ⟨Cf, σ, σ0, H⟩ := holds_sigma M hkept (fun h => (xs h).2.2 (by omega))
    (fun h => le_lowered_fin M h) (fun h => le_lowered_fin M h) C0 xf passed
  refine ⟨σ, σ0, fun rho z θ dθ ϖ dϖ thP apP aaP bP thM apM aaM bM lam gp g0 inz rp tail θge lamenc pot k hk => ?_⟩
  have pf := pos_facts mesh inz rp
  simp only at pf
  have rd := radius rho z inz rp pot.Q_le
  set R := Real.sqrt (rho ^ 2 + z ^ 2) with hR
  set s := G.L0.val / (R + G.L0.val) with hs
  set t := R / (R + G.L0.val) with ht
  obtain ⟨R0, s0, t0, st, tlo, thi⟩ := pf
  have cb := coef_bounds M (cform := cform) mesh hi i0 cform0 c_ge w00 cex0 cex_fin sq0 sq2 encLam0 kept h2 eomf Af Bf
    s0 st tlo tail lamenc pot
  have s1 := xs xf
  have eomge : 0 ≤ (exterior_labels.e_om M E l q Z).val := le_zero_fin passed.2.1 eomf
  have e0 : 0 ≤ 1 - thP - thM - θ := eomge.trans cb.1
  have h0 : 0 ≤ θ - cform := by linarith
  set X1 := ((k : ℝ) - 1) ^ 2 / rho ^ 2 with hX1
  set X2 := ((k : ℝ) - 2) ^ 2 / rho ^ 2 with hX2
  set ρ2 := (G.L0.val / s) ^ 2 with hρ2
  have ρ2pos : 0 < ρ2 := pow_pos (div_pos L0 s0) 2
  set vB := (s / G.L0.val) ^ 2 * (bP + bM - dϖ) with hvB
  have inv : ρ2 * vB = bP + bM - dϖ := by
    have h1 : s ≠ 0 := s0.ne'
    have h2 : G.L0.val ≠ 0 := L0.ne'
    rw [hρ2, hvB]; field_simp
  set ell := E.cex.val / s with hell
  set aS := ϖ - dθ - cform * E.w0.val + aaP + aaM
  set aW := 1 / 4 + apP + apM - ϖ
  have hA : (exterior_labels.oA M G E sq s2 l q Z).val ≤ formA (θ - cform) (1 - thP - thM - θ) aW aS lam gp rho ell 0 0 0 k := by
    refine cb.2.1.trans ?_
    unfold formA
    rw [← hX1, ← hX2]
    have m1 : min (aW - lam) 0 ≤ min (aW - lam - 0 + (1 - thP - thM - θ) * X1) 0 := by
      refine min_le_min ?_ le_rfl
      have : 0 ≤ (1 - thP - thM - θ) * X1 := mul_nonneg e0 (div_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith
    have m2' : 0 ≤ (θ - cform) * X2 := mul_nonneg h0 (div_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hB : (exterior_labels.oB M G E sq l q Z).val ≤ ρ2 * formV vB gp ell 0 := by
    refine cb.2.2.trans (le_of_eq ?_)
    unfold formV
    rw [sub_zero, mul_sub, inv]
  have knm : ((exterior_labels.n0 l q * m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have two : (2 : ℝ) ≤ ((exterior_labels.n0 l q * m : ℕ) : ℝ) := by exact_mod_cast n0m
  have cast1 : ((exterior_labels.n0 l q * m - 1 : ℕ) : ℝ) = ((exterior_labels.n0 l q * m : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hxX : x.val ≤ ρ2 * X1 := by
    refine s1.2.1.trans ?_
    rw [cast1]
    have e : ρ2 * X1 = ((k : ℝ) - 1) ^ 2 / (rho * s / G.L0.val) ^ 2 := by
      have h1 : s ≠ 0 := s0.ne'
      have h2 : G.L0.val ≠ 0 := L0.ne'
      have h3 : rho ≠ 0 := rp.ne'
      rw [hρ2, hX1]; field_simp
    rw [e]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (pow_pos rd.1 2)
      (pow_le_pow_left₀ rd.1.le rd.2 2)
  have hC : Real.sqrt (7 / 2) * g0 * (G.L0.val / s) ≤ (exterior_labels.cExt M G E sq s2e m2 Z).val := by
    refine le_trans ?_ (C_low Cf s t s0.le st tlo)
    have h1 : Real.sqrt (7 / 2) * g0 * (G.L0.val / s)
        ≤ Real.sqrt (7 / 2) * (s ^ 3 * (E.Pg0 Z).val / (G.L0.val ^ 2 * t)) * (G.L0.val / s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pot.g0_le κ0) (div_nonneg L0.le s0.le)
    refine h1.trans (le_of_eq ?_)
    have h2 : s ≠ 0 := s0.ne'
    have h3 : t ≠ 0 := t0.ne'
    have h4 : G.L0.val ≠ 0 := L0.ne'
    field_simp
  have h := H _ _ _ _ hA hB hxX (mul_nonneg (mul_nonneg κ0 pot.g0_nonneg) (div_nonneg L0.le s0.le)) hC
  have eB : ρ2 * formV vB gp ell 0 + σ * (ρ2 * X1) = ρ2 * (formV vB gp ell 0 + σ * X1) := by ring
  rw [eB] at h
  refine ⟨h0, e0, σ0, h.1, ?_, ?_⟩
  · exact nonneg_of_mul_nonneg_right h.2.1 ρ2pos
  · have e1 : (Real.sqrt (7 / 2) * g0 * (G.L0.val / s)) ^ 2 = ρ2 * (7 / 2 * g0 ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← hρ2]; ring
    have h3 := h.2.2
    rw [e1] at h3
    exact le_of_mul_le_mul_left (h3.trans (le_of_eq (by ring))) ρ2pos

/-! ### The contract -/

private lemma up_sq (M : ArithModel) {m2 : Float64Val} (h : m2 ∈ Lib.rel True (1000 * u) ((UPWARD M).val ^ 2)) :
    m2.IsFin ∧ 1 + 90000 * u ≤ m2.val := by
  have hU := up_bounds M
  have u0 := u_nonneg
  have U1 := up_one M
  have h1 : 1 ≤ (UPWARD M).val ^ 2 := one_le_pow₀ U1
  have h2 : (UPWARD M).val ^ 2 ≤ 10 ^ 99 := by
    have : (UPWARD M).val ≤ 2 := by
      have h3 : u ≤ 1 / 10 ^ 15 := u_le
      linarith [hU.2.2]
    exact (pow_le_pow_left₀ (up_nonneg M) this 2).trans (by norm_num)
  have p := rel_spec h trivial (inRange_of_one_le h1 h2) (sq_nonneg _)
  refine ⟨p.1, le_trans ?_ p.2.1⟩
  have s0 : (0 : ℝ) ≤ 1 - 1000 * u := by unfold u; norm_num
  have c : 1 + 90000 * u ≤ (1 - 1000 * u) * (1 + 90000 * u) ^ 2 := by unfold u; norm_num
  exact c.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU.2.1 2) s0)

/-- `.max()` of finite numbers, started at 0. -/
private lemma fmax_spec : ∀ (l : List Float64Val) (a : Float64Val), a.IsFin → (∀ x ∈ l, x.IsFin) →
    (l.foldl npMax a).IsFin ∧ a.val ≤ (l.foldl npMax a).val ∧ ∀ x ∈ l, x.val ≤ (l.foldl npMax a).val := by
  intro l
  induction l with
  | nil => intro a ha _; exact ⟨ha, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons b l ih =>
    intro a ha h
    have hb : b.IsFin := h b List.mem_cons_self
    have step : (npMax a b).IsFin ∧ a.val ≤ (npMax a b).val ∧ b.val ≤ (npMax a b).val := by
      obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin ha
      obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin hb
      unfold npMax
      rw [if_neg (by simp)]
      split_ifs with c
      · exact ⟨trivial, le_of_lt (show v < w from c), le_rfl⟩
      · exact ⟨trivial, le_rfl, not_lt.1 (show ¬ v < w from c)⟩
    have r := ih (npMax a b) step.1 (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨r.1, step.2.1.trans r.2.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact step.2.2.trans r.2.1
    · exact r.2.2 x hx

/-- `.min()` of finite numbers, started at `+∞`. -/
private lemma fmin_spec : ∀ (l : List Float64Val) (a : Float64Val), (a = .posInf ∨ a.IsFin) → (∀ x ∈ l, x.IsFin) →
    (l.foldl npMin a = .posInf ∨ (l.foldl npMin a).IsFin) ∧
    ((a.IsFin ∨ l ≠ []) → (l.foldl npMin a).IsFin) ∧
    (a.IsFin → (l.foldl npMin a).val ≤ a.val) ∧ ∀ x ∈ l, (l.foldl npMin a).val ≤ x.val := by
  intro l
  induction l with
  | nil =>
    intro a ha _
    exact ⟨ha, fun h => h.resolve_right (fun c => c rfl), fun _ => le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons b l ih =>
    intro a ha h
    have hb : b.IsFin := h b List.mem_cons_self
    have step : (npMin a b).IsFin ∧ (a.IsFin → (npMin a b).val ≤ a.val) ∧ (npMin a b).val ≤ b.val := by
      obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin hb
      rcases ha with rfl | ha
      · have e : npMin .posInf (.finite w hw) = .finite w hw := by
          unfold npMin
          rw [if_neg (by simp), if_pos (by simp [Float64Val.lt])]
        rw [e]; exact ⟨trivial, fun c => c.elim, le_rfl⟩
      · obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin ha
        unfold npMin
        rw [if_neg (by simp)]
        split_ifs with c
        · exact ⟨trivial, fun _ => le_of_lt (show w < v from c), le_rfl⟩
        · exact ⟨trivial, fun _ => le_rfl, not_lt.1 (show ¬ w < v from c)⟩
    have r := ih (npMin a b) (Or.inr step.1) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have rf := r.2.1 (Or.inl step.1)
    have le := r.2.2.1 step.1
    refine ⟨r.1, fun _ => rf, fun af => le.trans (step.2.1 af), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le.trans step.2.2
    · exact r.2.2.2 x hx

private lemma diagonal_mem {M : ArithModel} {G : exterior_labels.Mesh} {L : ℕ} {f : ℕ → ℕ × ℕ → Float64Val}
    {x : Float64Val} : x ∈ exterior_labels.diagonal M G L f ↔
      ∃ l ≤ L, ∃ Z ∈ exterior_labels.marked M G, f l Z = x := by
  unfold exterior_labels.diagonal
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Finset.mem_toList, Nat.lt_succ_iff]

/-- A quotient of a number that is not negative by a positive one is not negative and not `-∞`. -/
private lemma nni_div (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : b.IsFin) (b0 : 0 < b.val) :
    NonNegOrInf (M.div_rn a b) := by
  rcases a with ⟨v, hv⟩ | _ | _ | _
  · have v0 : 0 ≤ v := ha.2 trivial
    have q0 : 0 ≤ v / b.val := div_nonneg v0 b0.le
    rw [div_rn_finite M (a := .finite v hv) trivial hb b0.ne']
    change NonNegOrInf (roundRNVal M.rn M.rn_mem (v / b.val))
    have r0 := rn_nonneg M q0
    unfold roundRNVal
    split_ifs with h1 h2
    · exact nonNegOrInf_of_fin trivial r0
    · exact ⟨by simp, fun h => h.elim⟩
    · exact absurd q0 (fun q => h2 (lt_of_le_of_ne q (fun e => h1 (by
        rw [← e, rn_zero, abs_zero]; exact omegaMax_nonneg))))
  · obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin hb
    have w0 : 0 < w := b0
    have e : M.div_rn .posInf (.finite w hw) = .posInf := by
      rw [M.div_rn_posInf_fin_ne w hw w0.ne', if_pos w0]
    rw [e]; exact ⟨by simp, fun h => h.elim⟩
  · exact absurd rfl ha.1
  · rw [M.div_rn_nan_left]; exact ⟨by simp, fun h => h.elim⟩

/-- A point of the cell `K`, off the axis. -/
structure exterior_labels.InCell {Pt : Type} (X : exterior_labels.Exact Pt) (K : exterior_labels.Cell) (p : Pt) :
    Prop where
  rho_pos : 0 < X.rho p
  z_nonneg : 0 ≤ X.z p
  r1 : K.r1.val ≤ X.rho p
  r2 : X.rho p ≤ K.r2.val
  z1 : K.z1.val ≤ X.z p
  z2 : X.z p ≤ K.z2.val

/-- A point outside the square `[0, H]²`, off the axis. -/
structure exterior_labels.Beyond {Pt : Type} (X : exterior_labels.Exact Pt) (G : exterior_labels.Mesh) (p : Pt) :
    Prop where
  rho_pos : 0 < X.rho p
  z_nonneg : 0 ≤ X.z p
  far : G.H.val ≤ X.rho p ∨ G.H.val ≤ X.z p

/-- The range monitor at one pair of classes on one marked cell in the test for `n ≠ 0`. -/
structure exterior_labels.OutKept (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc)
    (sq : Float64Val) (m l q : ℕ) (Z : ℕ × ℕ) (s2 s2e m2 x : Float64Val) : Prop where
  cbase : exterior_labels.CbaseKept M G E sq s2e Z
  s2e_range : InRange ((exterior_labels.sUp M G Z.1).val ^ 2)
  cm2 : Monitor.small ((exterior_labels.cbase M G E sq s2e Z).val * m2.val)
    (exterior_labels.cExt M G E sq s2e m2 Z) = false
  hold : exterior_labels.HoldKept M (exterior_labels.e_om M E l q Z) (exterior_labels.oA M G E sq s2 l q Z)
    (exterior_labels.oB M G E sq l q Z) (exterior_labels.cExt M G E sq s2e m2 Z) x
  x_kept : exterior_labels.XKept M (exterior_labels.n0 l q * m - 1) (exterior_labels.radius M G E Z)
  x_fin : x.IsFin
  rad_fin : (exterior_labels.radius M G E Z).IsFin
  rad1 : Monitor.small ((G.BT (Z.1 + 1)).val * (G.Qup Z).val) (M.mul_rn (G.BT (Z.1 + 1)) (G.Qup Z)) = false
  rad2 : Monitor.small ((M.mul_rn (G.BT (Z.1 + 1)) (G.Qup Z)).val * (UPWARD M).val)
    (exterior_labels.radius M G E Z) = false

/-- The range monitor in the test for `n = 0` (lines 148, 250-254). -/
structure exterior_labels.ZeroKept (M : ArithModel) (G : exterior_labels.Mesh) (E : exterior_labels.Enc) (L : ℕ)
    (sq : Float64Val) (t2 s2 : ℕ × ℕ → Float64Val) (m2c m2n r2 : Float64Val) : Prop where
  t_range : ∀ Z ∈ exterior_labels.marked M G, InRange ((G.BT (Z.1 + 1)).val ^ 2)
  bz_fin : ∀ l ≤ L, ∀ Z ∈ exterior_labels.marked M G, (exterior_labels.bz M G E sq t2 l Z).IsFin
  bz_q : ∀ l ≤ L, ∀ Z ∈ exterior_labels.marked M G,
    Monitor.small ((npMax (exterior_labels.oB M G E sq l l Z).neg float64Zero).val * (t2 Z).val)
      (exterior_labels.bz M G E sq t2 l Z) = false
  cbase : ∀ Z ∈ exterior_labels.marked M G, exterior_labels.CbaseKept M G E sq (s2 Z) Z
  s2_range : ∀ Z ∈ exterior_labels.marked M G, InRange ((exterior_labels.sUp M G Z.1).val ^ 2)
  cT_fin : ∀ Z ∈ exterior_labels.marked M G, (exterior_labels.cT M G E sq s2 Z).IsFin
  cT_q : ∀ Z ∈ exterior_labels.marked M G,
    Monitor.small ((exterior_labels.cbase M G E sq (s2 Z) Z).val * (G.BT (Z.1 + 1)).val)
      (exterior_labels.cT M G E sq s2 Z) = false
  b0_q : Monitor.small
    (((exterior_labels.diagonal M G L (exterior_labels.bz M G E sq t2)).foldl npMax float64Zero).val
      * (UPWARD M).val) (exterior_labels.b_0 M G E L sq t2) = false
  c0_q : Monitor.small
    ((((exterior_labels.marked M G).toList.map (exterior_labels.cT M G E sq s2)).foldl npMax float64Zero).val * m2c.val)
    (exterior_labels.c_0 M G E sq s2 m2c) = false
  half_q : Monitor.small ((exterior_labels.b_0 M G E L sq t2).val / float64Two.val)
    (M.div_rn (exterior_labels.b_0 M G E L sq t2) float64Two) = false
  root_q : Monitor.small ((exterior_labels.c_0 M G E sq s2 m2c).val / r2.val)
    (M.div_rn (exterior_labels.c_0 M G E sq s2 m2c) r2) = false
  need_q : Monitor.small
    ((M.add_rn (M.div_rn (exterior_labels.b_0 M G E L sq t2) float64Two)
      (M.div_rn (exterior_labels.c_0 M G E sq s2 m2c) r2)).val * m2n.val)
    (exterior_labels.need M (exterior_labels.b_0 M G E L sq t2) (exterior_labels.c_0 M G E sq s2 m2c) r2 m2n) = false

/-- **`exterior_labels`**, for one certificate cell `K`.

`X` holds the exact functions at the points (places off the knot lines with a speed of the interval) and `cform` the
constant `c` of the quadratic form. The result says:
1. every point off the axis lies in a mesh cell;
2. for both signs, each `l ≤ L` with a row (`firstN < 10^6`): `firstN ≥ J + 1`, and for ALL `n ≥ firstN` (P) holds at
every point of `K`, with one `σ` for all `n` from the last tested one on;
3. if the test for `n ≠ 0` passed: for ALL integers `n ≠ 0` and `l ≤ L`, (P) holds at every point outside the square;
4. if the test for `n = 0` passed: the three numbers and the bounds at every point outside the square.

The hypotheses up to `pot` are the page's assumptions about the callers' data; those with names in `_kept` are the range
monitor, for the operations that the program carries out. -/
theorem exterior_labels.contract (M : ArithModel) {G : exterior_labels.Mesh} {E : exterior_labels.Enc}
    {T : exterior_labels.Table} {K : exterior_labels.Cell} {m L lb Jmax : ℕ} {kappa sq : Float64Val}
    {Pt : Type} (X : exterior_labels.Exact Pt) {cform : ℝ}
    -- page, Assumes 5, 9, 10: tests on the data of the cell and on the mesh
    (data : exterior_labels.CellTests L Jmax K) (mesh : exterior_labels.MeshTests M G)
    -- page, Assumes 7 and 14
    (m_ge : 2 ≤ m) (memory : max (2 * L + 1) (Jmax + 1) * m < 2 ^ 53)
    -- page, Assumes 1 and 8, Why step 10: `c' ≥ c_form ≥ 0`, `w0`, `cex`
    (cform0 : 0 ≤ cform) (c_ge : cform ≤ E.c.val) (w00 : 0 ≤ E.w0.val) (cex0 : 0 < E.cex.val) (cex_fin : E.cex.IsFin)
    -- the constant `SQRT_7_2` is `≥ κ` (`checks/clauses.py:676, 794-796`)
    (sq0 : 0 ≤ sq.val) (sq2 : 7 / 2 ≤ sq.val ^ 2)
    -- `tail_enclosures`: the field bounds and `P'`, `P0` are not negative
    (enc0 : ∀ Z : ℕ × ℕ, Z.1 < G.nt → Z.2 < G.nx →
      0 ≤ (E.encG0 Z).val ∧ 0 ≤ (E.encGp Z).val ∧ 0 ≤ (E.encLam Z).val ∧ 0 ≤ (E.Pg0 Z).val)
    -- page, Assumes 4 (`suprema`)
    (suprema : ∀ p, exterior_labels.InCell X K p → X.lam p ≤ K.lam.val ∧ 0 ≤ X.g0 p ∧ X.g0 p ≤ K.g0.val ∧
      0 ≤ X.gp p ∧ X.gp p ≤ K.gp.val)
    -- page, Assumes 2 and 3 (the table; conclusion 1 of `tail_tests`), on the rows that lines 95-105 form
    (table : ∀ p, exterior_labels.InCell X K p → ∀ l ≤ L, ∀ q ≤ L + 1,
      (exterior_labels.row M L T l q 0).val ≤ X.h cform l q p ∧
      (exterior_labels.row M L T l q 1).val ≤ X.e l q p ∧
      (exterior_labels.row M L T l q 3).val
        ≤ X.as cform E.w0.val l q p + 2 * min (X.aw l q p - (exterior_labels.row M L T l q 2).val) 0 ∧
      (exterior_labels.row M L T l q 4).val ≤ X.vB G.L0.val l q p)
    -- page, Assumes 1 and 8 (`tail_enclosures`, conclusions 6 and 7; `θ ≥ c_form`)
    (tail : ∀ Z p, exterior_labels.InZ G Z (X.rho p) (X.z p) → 0 < X.rho p → 0 ≤ X.z p → ∀ l ≤ L, ∀ q ≤ L + 1,
      exterior_labels.TailBounds E l q Z (X.th l q p) (X.dth l q p) (X.vp l q p) (X.dvp l q p) (X.thP l p)
        (X.apP l p) (X.aaP l p) (X.bP l p) (X.thM q p) (X.apM q p) (X.aaM q p) (X.bM q p) ∧ cform ≤ X.th l q p)
    -- page, Why step 5 (d): the fields of `enc` are bounds on the mesh cell up to `1 - 23u`
    (field : ∀ Z p, exterior_labels.InZ G Z (X.rho p) (X.z p) → 0 < X.rho p → 0 ≤ X.z p →
      (1 - 23 * u) * X.lam p ≤ (E.encLam Z).val ∧ (1 - 23 * u) * X.gp p ≤ (E.encGp Z).val ∧
      (1 - 23 * u) * X.g0 p ≤ (E.encG0 Z).val)
    -- page, Why step 7: the potentials, the scaled gradient and `Q_up` outside the square
    (pot : ∀ Z p, exterior_labels.InZ G Z (X.rho p) (X.z p) → exterior_labels.Beyond X G p →
      exterior_labels.PotBounds G E Z (X.rho p) (X.R p) (X.s G.L0.val p) (X.R p / (X.R p + G.L0.val)) (X.gp p)
        (X.g0 p))
    -- page, Assumes 12: the range monitor
    (first_kept : ∀ side : Bool, ∀ l ≤ L, ∀ n, 1 ≤ n → n ≤ exterior_labels.Nl L Jmax l →
      exterior_labels.FirstKept M m lb (exterior_labels.row M L T l (exterior_labels.partner L l n side)) K kappa l n)
    (corners_kept : ∀ Z : ℕ × ℕ, Z.1 < G.nt → Z.2 < G.nx → exterior_labels.CornersKept M G Z)
    (coef_kept : ∀ l ≤ L, ∀ q ≤ L + 1, ∀ Z ∈ exterior_labels.marked M G,
      ∀ s2 ∈ Lib.rel (exterior_labels.sUp M G Z.1).IsFin npErr ((exterior_labels.sUp M G Z.1).val ^ 2),
      exterior_labels.CoefKept M G E sq s2 l q Z)
    (out_kept : ∀ l ≤ L, ∀ q ≤ L + 1, exterior_labels.n0 l q ≠ 0 → ∀ Z ∈ exterior_labels.marked M G,
      ∀ s2 ∈ Lib.rel (exterior_labels.sUp M G Z.1).IsFin npErr ((exterior_labels.sUp M G Z.1).val ^ 2),
      ∀ s2e ∈ Lib.rel (exterior_labels.sUp M G Z.1).IsFin npErr ((exterior_labels.sUp M G Z.1).val ^ 2),
      ∀ m2 ∈ Lib.rel True (1000 * u) ((UPWARD M).val ^ 2),
      ∀ x ∈ exterior_labels.x_of M (exterior_labels.n0 l q * m - 1) (exterior_labels.radius M G E Z),
      exterior_labels.OutKept M G E sq m l q Z s2 s2e m2 x)
    (zero_kept : ∀ t2 s2 : ℕ × ℕ → Float64Val,
      (∀ Z, t2 Z ∈ Lib.rel (G.BT (Z.1 + 1)).IsFin npErr ((G.BT (Z.1 + 1)).val ^ 2)) →
      (∀ Z, s2 Z ∈ Lib.rel (exterior_labels.sUp M G Z.1).IsFin npErr ((exterior_labels.sUp M G Z.1).val ^ 2)) →
      ∀ m2c ∈ Lib.rel True (1000 * u) ((UPWARD M).val ^ 2),
      ∀ m2n ∈ Lib.rel True (1000 * u) ((UPWARD M).val ^ 2),
      ∀ r2 ∈ Lib.rel True (2 * u) (Real.sqrt 2),
      exterior_labels.ZeroKept M G E L sq t2 s2 m2c m2n r2)
    {o : exterior_labels.Out} (call : o ∈ exterior_labels M G E T K m L lb Jmax kappa sq)
    -- the second test is run only for an `n > J` whose first test failed at `K` (lines 186-189)
    (pair_kept : ∀ side : Bool, ∀ l ≤ L, ∀ n, 1 ≤ n → n ≤ exterior_labels.Nl L Jmax l → K.J < n →
      ¬ o.first side l n → ∀ Z : ℕ × ℕ, Z.1 < G.nt → Z.2 < G.nx → exterior_labels.meets M G K Z →
      exterior_labels.PairKept M G E K m lb kappa l (exterior_labels.partner L l n side) n Z) :
    (∀ rho z : ℝ, 0 < rho → 0 ≤ z → ∃ Z, exterior_labels.InZ G Z rho z) ∧
    (∀ side : Bool, ∀ l ≤ L, o.firstN side l < 10 ^ 6 →
      K.J + 1 ≤ o.firstN side l ∧
      ∃ σ : ℕ → ℕ × ℕ → ℝ, (∀ n, exterior_labels.Nl L Jmax l ≤ n → σ n = σ (exterior_labels.Nl L Jmax l)) ∧
        ∀ n, o.firstN side l ≤ n → ∀ p, exterior_labels.InCell X K p → ∀ Z,
          exterior_labels.InZ G Z (X.rho p) (X.z p) →
          let q := exterior_labels.partner L l n side
          PointP (X.h cform l q p) (X.e l q p) (X.aw l q p) (X.as cform E.w0.val l q p) (X.vB G.L0.val l q p)
            (X.lam p) (X.gp p) (X.g0 p) (X.rho p) K.ell.val (exterior_labels.chargeV K n 0)
            (exterior_labels.chargeV K n 1) (exterior_labels.chargeV K n 2) (if l ≤ lb then K.gD.val else 0) (n * m)
            (σ n Z)) ∧
    (o.nonzero_ok → ∀ l ≤ L, ∀ n : ℤ, n ≠ 0 →
      let q := min ((l : ℤ) - n).natAbs (L + 1)
      ∃ σ : ℕ × ℕ → ℝ, ∀ p, exterior_labels.Beyond X G p → ∀ Z, exterior_labels.InZ G Z (X.rho p) (X.z p) →
        PointP (X.h cform l q p) (X.e l q p) (X.aw l q p) (X.as cform E.w0.val l q p) (X.vB G.L0.val l q p)
          (X.lam p) (X.gp p) (X.g0 p) (X.rho p) (E.cex.val / X.s G.L0.val p) 0 0 0 0 (m * n.natAbs) (σ Z)) ∧
    (o.zero_ok →
      o.a.IsFin ∧ o.b0.IsFin ∧ o.c0.IsFin ∧ 0 ≤ o.b0.val ∧ 0 ≤ o.c0.val ∧
      o.b0.val / 2 + o.c0.val / Real.sqrt 2 ≤ o.a.val ∧
      ∀ p, exterior_labels.Beyond X G p → ∀ l ≤ L,
        0 ≤ X.h cform l l p ∧ 0 ≤ X.e l l p ∧
        o.a.val ≤ X.as cform E.w0.val l l p
          - Real.sqrt (7 / 2) / 2 * X.gp p * (E.cex.val / X.s G.L0.val p) + 2 * min (X.aw l l p - X.lam p) 0 ∧
        -o.b0.val ≤ X.R p ^ 2 * formV (X.vB G.L0.val l l p) (X.gp p) (E.cex.val / X.s G.L0.val p) 0 ∧
        X.R p * Real.sqrt (7 / 2) * X.g0 p ≤ o.c0.val) := by
  classical
  obtain ⟨s35, h35, _, h90, first, hfirst, second, hsecond, s2P, hs2P, s2C, hs2C, s2E, hs2E, t2, ht2, m2c, hm2c,
    m2e, hm2e, m2n, hm2n, r2, hr2, x, hx, e⟩ := call
  have eo := e
  change o = _ at eo
  subst eo
  have test90 : (M.mul_rn s35 (UPWARD M)).le (exterior_labels.kappa7 M kappa) := h90
  have kap := fun h => kappa_ge M h35 test90 h
  have cover : ∀ rho z : ℝ, 0 < rho → 0 ≤ z → ∃ Z, exterior_labels.InZ G Z rho z := fun rho z h1 h2 =>
    exterior_labels.mesh_cover mesh h1 h2
  have u0 := u_nonneg
  have o1 := one_sub_u_nonneg
  have L0 := mesh.L0_pos
  -- a point beyond the square lies in a marked cell
  have mark : ∀ p, exterior_labels.Beyond X G p → ∀ Z, exterior_labels.InZ G Z (X.rho p) (X.z p) →
      Z ∈ exterior_labels.marked M G := by
    intro p far Z inz
    have c := corner_facts M mesh (corners_kept Z inz.1 inz.2.1) inz far.rho_pos far.z_nonneg K.r1 K.r2 K.z1 K.z2
      data.r1_fin data.r2_fin data.z1_fin data.z2_fin
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 inz.1, Finset.mem_range.2 inz.2.1⟩, ?_⟩
    exact c.2.2 far.far
  refine ⟨cover, fun side l hl row => ?_, fun ok l hl n n_ne => ?_, fun ok => ?_⟩
  · -- the cells
    set Nl := exterior_labels.Nl L Jmax l with hNl
    have JN : K.J + 1 ≤ Nl := le_trans (Nat.add_le_add_right data.J_le 1) (le_max_right _ _)
    have Nlmem : Nl ≤ max (2 * L + 1) (Jmax + 1) := max_le_max (by omega) le_rfl
    have row' : exterior_labels.first_passing (fun n => first (side, l, n) ∨ (K.J < n ∧ ∀ Z : ℕ × ℕ, Z.1 < G.nt →
        Z.2 < G.nx → exterior_labels.meets M G K Z → second (side, l, n, Z))) Nl K.J < 10 ^ 6 := row
    have sp := first_passing_spec JN row'
    obtain ⟨last, JF, between⟩ := sp
    -- one `σ` for a tested `n` that passes, on one mesh cell
    have one : ∀ n' Z, 1 ≤ n' → n' ≤ Nl → Z.1 < G.nt → Z.2 < G.nx →
        (first (side, l, n') ∨ (K.J < n' ∧ ∀ Z : ℕ × ℕ, Z.1 < G.nt → Z.2 < G.nx → exterior_labels.meets M G K Z →
          second (side, l, n', Z))) →
        ∃ σ : ℝ, ∀ p, exterior_labels.InCell X K p → exterior_labels.InZ G Z (X.rho p) (X.z p) →
          ∀ k, n' * m ≤ k →
          let q := exterior_labels.partner L l n' side
          PointP (X.h cform l q p) (X.e l q p) (X.aw l q p) (X.as cform E.w0.val l q p) (X.vB G.L0.val l q p)
            (X.lam p) (X.gp p) (X.g0 p) (X.rho p) K.ell.val (exterior_labels.chargeV K n' 0)
            (exterior_labels.chargeV K n' 1) (exterior_labels.chargeV K n' 2) (if l ≤ lb then K.gD.val else 0) k σ := by
      intro n' Z n1 nN Zt Zx pass
      have mem : n' * m < 2 ^ 53 := lt_of_le_of_lt (Nat.mul_le_mul_right m (nN.trans Nlmem)) memory
      have ql : exterior_labels.partner L l n' side ≤ L + 1 := min_le_right _ _
      have split : first (side, l, n') ∨ (¬ first (side, l, n') ∧ K.J < n' ∧ ∀ Z : ℕ × ℕ, Z.1 < G.nt →
          Z.2 < G.nx → exterior_labels.meets M G K Z → second (side, l, n', Z)) := by
        by_cases h : first (side, l, n')
        · exact Or.inl h
        · exact Or.inr ⟨h, pass.resolve_left h⟩
      rcases split with pass | ⟨failed, Jn, pass⟩
      · obtain ⟨σ, _, H⟩ := first_sound M data kap m_ge n1 mem (first_kept side l hl n' n1 nN)
          (hfirst (side, l, n')) pass
        refine ⟨σ, fun p inK _ k hk => ?_⟩
        have s := suprema p inK
        have t := table p inK l hl _ ql
        exact H _ _ _ _ _ _ _ _ _ t.1 t.2.1 t.2.2.1 t.2.2.2 s.1 s.2.2.2.1 s.2.2.2.2 s.2.1 s.2.2.1 inK.rho_pos
          inK.r2 k hk
      · by_cases ex : ∃ p, exterior_labels.InCell X K p ∧ exterior_labels.InZ G Z (X.rho p) (X.z p)
        swap
        · exact ⟨0, fun p inK inz => absurd ⟨p, inK, inz⟩ ex⟩
        obtain ⟨p0, in0, z0⟩ := ex
        have meet : exterior_labels.meets M G K Z :=
          (corner_facts M mesh (corners_kept Z Zt Zx) z0 in0.rho_pos in0.z_nonneg K.r1 K.r2 K.z1 K.z2 data.r1_fin
            data.r2_fin data.z1_fin data.z2_fin).2.1 in0.r1 in0.r2 in0.z1 in0.z2
        have e0 := enc0 Z Zt Zx
        have te := tail Z p0 z0 in0.rho_pos in0.z_nonneg l hl _ ql
        obtain ⟨σ, _, H⟩ := pair_sound M (cform := cform) mesh data (corners_kept Z Zt Zx) cform0 c_ge w00
          ⟨e0.1, e0.2.1, e0.2.2.1⟩ kap m_ge n1 mem (pair_kept side l hl n' n1 nN Jn failed Z Zt Zx meet)
          (hsecond (side, l, n', Z)) (pass Z Zt Zx meet)
        refine ⟨σ, fun p inK inz k hk => ?_⟩
        have s := suprema p inK
        have te := tail Z p inz inK.rho_pos inK.z_nonneg l hl _ ql
        have f := field Z p inz inK.rho_pos inK.z_nonneg
        exact H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inz inK.rho_pos inK.z_nonneg inK.r2 inK.z2 te.1 te.2 f.1 f.2.1 f.2.2
          s.1 s.2.2.2.1 s.2.2.2.2 s.2.1 s.2.2.1 k hk
    refine ⟨JF, ?_⟩
    have pick : ∀ n' Z, ∃ σ : ℝ, 1 ≤ n' → n' ≤ Nl → Z.1 < G.nt → Z.2 < G.nx →
        (first (side, l, n') ∨ (K.J < n' ∧ ∀ Z : ℕ × ℕ, Z.1 < G.nt → Z.2 < G.nx → exterior_labels.meets M G K Z →
          second (side, l, n', Z))) →
        ∀ p, exterior_labels.InCell X K p → exterior_labels.InZ G Z (X.rho p) (X.z p) → ∀ k, n' * m ≤ k →
          let q := exterior_labels.partner L l n' side
          PointP (X.h cform l q p) (X.e l q p) (X.aw l q p) (X.as cform E.w0.val l q p) (X.vB G.L0.val l q p)
            (X.lam p) (X.gp p) (X.g0 p) (X.rho p) K.ell.val (exterior_labels.chargeV K n' 0)
            (exterior_labels.chargeV K n' 1) (exterior_labels.chargeV K n' 2) (if l ≤ lb then K.gD.val else 0) k σ := by
      intro n' Z
      by_cases h : 1 ≤ n' ∧ n' ≤ Nl ∧ Z.1 < G.nt ∧ Z.2 < G.nx ∧
          (first (side, l, n') ∨ (K.J < n' ∧ ∀ Z : ℕ × ℕ, Z.1 < G.nt → Z.2 < G.nx → exterior_labels.meets M G K Z →
            second (side, l, n', Z)))
      · obtain ⟨σ, H⟩ := one n' Z h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
        exact ⟨σ, fun _ _ _ _ _ => H⟩
      · exact ⟨0, fun a b c d e => absurd ⟨a, b, c, d, e⟩ h⟩
    choose σf hσ using pick
    refine ⟨fun n Z => σf (min n Nl) Z, fun n hn => ?_, fun n hn p inK Z inz => ?_⟩
    · funext Z
      change σf (min n Nl) Z = σf (min Nl Nl) Z
      rw [min_eq_right hn, min_self]
    · intro q
      have n'F : exterior_labels.first_passing
          (fun n => first (side, l, n) ∨ (K.J < n ∧ ∀ Z : ℕ × ℕ, Z.1 < G.nt → Z.2 < G.nx →
            exterior_labels.meets M G K Z → second (side, l, n, Z))) Nl K.J ≤ min n Nl := by
        refine le_min hn ?_
        unfold exterior_labels.first_passing at row' ⊢
        split_ifs at row' ⊢ with h
        · refine max_le (last_failure_lt (lt_of_lt_of_le (Nat.succ_pos _) JN) ?_) JN
          exact h
        · exact absurd last h
      have pass := between _ n'F (min_le_right _ _)
      have n'1 : 1 ≤ min n Nl := le_trans (le_trans (Nat.le_add_left 1 K.J) JF) n'F
      have same : exterior_labels.partner L l n side = exterior_labels.partner L l (min n Nl) side := by
        rcases le_total n Nl with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h]
          have N1 : l + L + 1 ≤ Nl := le_max_left _ _
          have big : ∀ k, Nl ≤ k → exterior_labels.partner L l k side = L + 1 := by
            intro k hk
            unfold exterior_labels.partner
            refine min_eq_right ?_
            split <;> omega
          rw [big n h, big Nl le_rfl]
      have charges : ∀ i, exterior_labels.chargeV K n i = exterior_labels.chargeV K (min n Nl) i := by
        intro i
        rcases le_total n Nl with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h]
          unfold exterior_labels.chargeV
          rcases data.last_pays l hl with c | c
          · rw [if_neg (by omega), if_neg (by omega)]
          · rw [c i]; simp
      have H := hσ (min n Nl) Z n'1 (min_le_right _ _) inz.1 inz.2.1 pass p inK inz (n * m)
        (Nat.mul_le_mul_right m (min_le_left _ _))
      simp only at H
      change PointP (X.h cform l q p) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have eq : q = exterior_labels.partner L l (min n Nl) side := same
      rw [eq, charges 0, charges 1, charges 2]
      exact H
  · -- outside, `n ≠ 0`
    intro q
    obtain ⟨fin, holds⟩ := ok
    have qle : q ≤ L + 1 := min_le_right _ _
    have n00 : exterior_labels.n0 l q ≠ 0 ∧ exterior_labels.n0 l q ≤ n.natAbs ∧
        exterior_labels.n0 l q ≤ 2 * L + 1 := by
      have hq : q = min ((l : ℤ) - n).natAbs (L + 1) := rfl
      unfold exterior_labels.n0
      split_ifs with h
      · omega
      · omega
    have mem : exterior_labels.n0 l q * m < 2 ^ 53 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right m (n00.2.2.trans (le_max_left _ _))) memory
    have one : ∀ Z, ∃ σ : ℝ, ∀ p, exterior_labels.Beyond X G p → exterior_labels.InZ G Z (X.rho p) (X.z p) →
        PointP (X.h cform l q p) (X.e l q p) (X.aw l q p) (X.as cform E.w0.val l q p) (X.vB G.L0.val l q p)
          (X.lam p) (X.gp p) (X.g0 p) (X.rho p) (E.cex.val / X.s G.L0.val p) 0 0 0 0 (m * n.natAbs) σ := by
      intro Z
      by_cases hZ : Z ∈ exterior_labels.marked M G
      swap
      · exact ⟨0, fun p far inz => absurd (mark p far Z inz) hZ⟩
      have mm := marked_mem hZ
      have e0 := enc0 Z mm.1 mm.2.1
      have kk := out_kept l hl q qle n00.1 Z hZ (s2P Z) (hs2P Z) (s2E Z) (hs2E Z) m2e hm2e (x (l, q, Z)) (hx (l, q, Z))
      have fn := fin l hl q qle Z hZ
      obtain ⟨σ, _, H⟩ := outside_pair M (cform := cform) mesh hZ cform0 c_ge w00 cex0 cex_fin sq0 sq2 e0.2.2.1
        e0.2.2.2 (coef_kept l hl q qle Z hZ (s2P Z) (hs2P Z)) kk.cbase kk.s2e_range hm2e kk.cm2 kk.hold kk.x_kept
        kk.rad_fin kk.rad1 kk.rad2 (hs2P Z) (hs2E Z) (hx (l, q, Z)) fn.1 fn.2.1 fn.2.2 m_ge n00.1 mem
        (holds l hl q qle n00.1 Z hZ) kk.x_fin
      refine ⟨σ, fun p far inz => ?_⟩
      have te := tail Z p inz far.rho_pos far.z_nonneg l hl q qle
      have f := field Z p inz far.rho_pos far.z_nonneg
      exact H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inz far.rho_pos te.1 te.2 f.1 (pot Z p inz far) (m * n.natAbs)
        (by rw [Nat.mul_comm m]; exact Nat.mul_le_mul_right m n00.2.1)
    choose σ hσ using one
    exact ⟨σ, fun p far Z inz => hσ Z p far inz⟩
  · -- outside, `n = 0`
    obtain ⟨fin, afin, epos, test⟩ := ok
    set a := (exterior_labels.diagonal M G L fun l Z => exterior_labels.oA M G E sq (s2P Z) l l Z).foldl npMin .posInf
      with ha
    set em := (exterior_labels.diagonal M G L fun l Z => exterior_labels.e_om M E l l Z).foldl npMin .posInf with hem
    have zk := zero_kept t2 s2C ht2 hs2C m2c hm2c m2n hm2n r2 hr2
    set b0 := exterior_labels.b_0 M G E L sq t2 with hb0
    set c0 := exterior_labels.c_0 M G E sq s2C m2c with hc0
    have hU := up_bounds M
    have Un := up_nonneg M
    have U0 : 0 < (UPWARD M).val := lt_of_lt_of_le one_pos (up_one M)
    have mc := up_sq M hm2c
    have mn := up_sq M hm2n
    have r2v : r2.IsFin ∧ (1 - 2 * u) * Real.sqrt 2 ≤ r2.val ∧ r2.val ≤ (1 + 2 * u) * Real.sqrt 2 := by
      have h1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact rel_spec hr2 trivial (inRange_of_one_le h1 (h2.trans (by norm_num))) (Real.sqrt_nonneg _)
    have s2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have h2u : (0 : ℝ) < 1 - 2 * u := by unfold u; norm_num
    have r2pos : 0 < r2.val := lt_of_lt_of_le (mul_pos h2u s2pos) r2v.2.1
    -- the two maxima
    have bl : ∀ x ∈ exterior_labels.diagonal M G L (exterior_labels.bz M G E sq t2), x.IsFin := by
      intro x hx'
      obtain ⟨l, hl, Z, hZ, rfl⟩ := diagonal_mem.1 hx'
      exact zk.bz_fin l hl Z hZ
    have cl : ∀ x ∈ (exterior_labels.marked M G).toList.map (exterior_labels.cT M G E sq s2C), x.IsFin := by
      intro x hx'
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hx'
      exact zk.cT_fin Z (Finset.mem_toList.1 hZ)
    have bm := fmax_spec _ float64Zero isFin_float64Zero bl
    have cm := fmax_spec _ float64Zero isFin_float64Zero cl
    rw [val_float64Zero] at bm cm
    -- `need` is finite, since it is not above the finite `a`
    have nni_b : NonNegOrInf b0 := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin bm.1 bm.2.1)
      (nonNegOrInf_of_fin hU.1 Un)
    have nni_c : NonNegOrInf c0 := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin cm.1 cm.2.1)
      (nonNegOrInf_of_fin mc.1 (le_trans (by positivity) mc.2))
    have two0 : 0 < float64Two.val := by rw [val_float64Two]; norm_num
    have nni_n : NonNegOrInf (exterior_labels.need M b0 c0 r2 m2n) :=
      nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (nni_div M nni_b isFin_float64Two two0)
        (nni_div M nni_c r2v.1 r2pos)) (nonNegOrInf_of_fin mn.1 (le_trans (by positivity) mn.2))
    have needf : (exterior_labels.need M b0 c0 r2 m2n).IsFin := by
      obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin afin
      rcases h : exterior_labels.need M b0 c0 r2 m2n with ⟨w, hw⟩ | _ | _ | _
      · trivial
      · rw [h, ev] at test; exact test.elim
      · exact absurd h nni_n.1
      · rw [h] at test; exact test.elim
    have need_le : (exterior_labels.need M b0 c0 r2 m2n).val ≤ a.val := by
      obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin afin
      obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin needf
      rw [ew, ev] at test ⊢; exact test
    have sumf : (M.add_rn (M.div_rn b0 float64Two) (M.div_rn c0 r2)).IsFin := (mul_rn_isFin_args M needf).1
    have n1f := (add_rn_isFin_args M sumf).1
    have n2f := (add_rn_isFin_args M sumf).2
    have b0f : b0.IsFin := div_rn_isFin_left M n1f
    have c0f : c0.IsFin := div_rn_isFin_left M n2f
    have b00 : 0 ≤ b0.val := nni_b.2 b0f
    have c00 : 0 ≤ c0.val := nni_c.2 c0f
    have enough : b0.val / 2 + c0.val / Real.sqrt 2 ≤ a.val := by
      refine le_trans ?_ need_le
      have v1 := d_lo M zk.half_q n1f isFin_float64Two (x := b0.val) (y := 2) le_rfl (by rw [val_float64Two]) b00 two0
      have v2 := d_lo M zk.root_q n2f r2v.1 (x := c0.val) (y := (1 + 2 * u) * Real.sqrt 2) le_rfl r2v.2.2 c00 r2pos
      have m1 : 0 ≤ (1 - u) * (b0.val / 2) := mul_nonneg o1 (div_nonneg b00 zero_le_two)
      have m2' : 0 ≤ (1 - u) * (c0.val / ((1 + 2 * u) * Real.sqrt 2)) :=
        mul_nonneg o1 (div_nonneg c00 (mul_nonneg (by positivity) s2pos.le))
      have v3 := a_lo M sumf v1 v2 m1 m2'
      have m3 := mul_nonneg o1 (add_nonneg m1 m2')
      have v4 := m_lo M zk.need_q needf v3 mn.2 m3 (by positivity)
      refine le_trans ?_ v4
      have low : (1 - u) / (1 + 2 * u) * (b0.val / 2 + c0.val / Real.sqrt 2)
          ≤ (1 - u) * (b0.val / 2) + (1 - u) * (c0.val / ((1 + 2 * u) * Real.sqrt 2)) := by
        have p0 : (0 : ℝ) < 1 + 2 * u := by positivity
        have h1 : (1 - u) / (1 + 2 * u) * (b0.val / 2) ≤ (1 - u) * (b0.val / 2) :=
          mul_le_mul_of_nonneg_right (div_le_self o1 (by linarith)) (div_nonneg b00 zero_le_two)
        have h2 : (1 - u) / (1 + 2 * u) * (c0.val / Real.sqrt 2)
            = (1 - u) * (c0.val / ((1 + 2 * u) * Real.sqrt 2)) := by
          have h3 : (1 + 2 * u) ≠ 0 := p0.ne'
          have h4 : Real.sqrt 2 ≠ 0 := s2pos.ne'
          field_simp
        rw [mul_add, h2]; linarith
      have S0 : 0 ≤ b0.val / 2 + c0.val / Real.sqrt 2 :=
        add_nonneg (div_nonneg b00 zero_le_two) (div_nonneg c00 s2pos.le)
      have one1 : (1 : ℝ) ≤ (1 - u) * ((1 - u) * ((1 - u) / (1 + 2 * u)) * (1 + 90000 * u)) := by
        unfold u; norm_num
      refine (le_mul_of_one_le_left S0 one1).trans ?_
      have h5 := mul_le_mul_of_nonneg_left low o1
      have h6 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ 1 + 90000 * u by positivity)
      have h7 := mul_le_mul_of_nonneg_left h6 o1
      refine le_trans (le_of_eq (by ring)) h7
    refine ⟨afin, b0f, c0f, b00, c00, enough, fun p far l hl => ?_⟩
    change 0 ≤ X.h cform l l p ∧ 0 ≤ X.e l l p ∧ a.val ≤ _ ∧ -b0.val ≤ _ ∧ _ ≤ c0.val
    obtain ⟨Z, inz⟩ := cover (X.rho p) (X.z p) far.rho_pos far.z_nonneg
    have hZ := mark p far Z inz
    have mm := marked_mem hZ
    have i0 := marked_t mesh hZ
    have e0 := enc0 Z mm.1 mm.2.1
    have ql : l ≤ L + 1 := Nat.le_succ_of_le hl
    have te := tail Z p inz far.rho_pos far.z_nonneg l hl l ql
    have f := field Z p inz far.rho_pos far.z_nonneg
    have po := pot Z p inz far
    have fn := fin l hl l ql Z hZ
    have pf := pos_facts mesh inz far.rho_pos
    simp only at pf
    change 0 < X.R p ∧ 0 < X.s G.L0.val p ∧ 0 < X.R p / (X.R p + G.L0.val) ∧
      X.s G.L0.val p + X.R p / (X.R p + G.L0.val) = 1 ∧ (G.BT Z.1).val ≤ X.R p / (X.R p + G.L0.val) ∧
      X.R p / (X.R p + G.L0.val) ≤ (G.BT (Z.1 + 1)).val at pf
    obtain ⟨R0, s0, t0, st, tlo, thi⟩ := pf
    set s := X.s G.L0.val p with hs
    set t := X.R p / (X.R p + G.L0.val) with ht
    have cb := coef_bounds M (cform := cform) mesh mm.1 i0 cform0 c_ge w00 cex0 cex_fin sq0 sq2 e0.2.2.1
      (coef_kept l hl l ql Z hZ (s2P Z) (hs2P Z)) (hs2P Z) fn.1 fn.2.1 fn.2.2 s0 st tlo te.1 f.1 po
    have mem_a : (exterior_labels.oA M G E sq (s2P Z) l l Z) ∈
        exterior_labels.diagonal M G L fun l Z => exterior_labels.oA M G E sq (s2P Z) l l Z :=
      diagonal_mem.2 ⟨l, hl, Z, hZ, rfl⟩
    have mem_e : (exterior_labels.e_om M E l l Z) ∈
        exterior_labels.diagonal M G L fun l Z => exterior_labels.e_om M E l l Z :=
      diagonal_mem.2 ⟨l, hl, Z, hZ, rfl⟩
    have al := (fmin_spec _ .posInf (Or.inl rfl) (fun x hx' => by
      obtain ⟨l', hl', Z', hZ', rfl⟩ := diagonal_mem.1 hx'
      exact (fin l' hl' l' (Nat.le_succ_of_le hl') Z' hZ').2.1)).2.2.2 _ mem_a
    have els := fmin_spec (exterior_labels.diagonal M G L fun l Z => exterior_labels.e_om M E l l Z) .posInf
      (Or.inl rfl) (fun x hx' => by
        obtain ⟨l', hl', Z', hZ', rfl⟩ := diagonal_mem.1 hx'
        exact (fin l' hl' l' (Nat.le_succ_of_le hl') Z' hZ').1)
    have emf : em.IsFin := els.2.1 (Or.inr (List.ne_nil_of_mem mem_e))
    have em0 : 0 ≤ em.val := le_zero_fin epos emf
    have eomge : 0 ≤ (exterior_labels.e_om M E l l Z).val := em0.trans (els.2.2.2 _ mem_e)
    have h0 : 0 ≤ X.h cform l l p := sub_nonneg.2 te.2
    have e00 : 0 ≤ X.e l l p := eomge.trans cb.1
    have P1 : (0 : ℝ) ≤ 1 - npErr := by unfold npErr; norm_num
    have κ0 : 0 ≤ Real.sqrt (7 / 2) := Real.sqrt_nonneg _
    have R_eq : X.R p = G.L0.val * t / s := by
      rw [hs, ht]
      unfold exterior_labels.Exact.s
      have h1 : X.R p + G.L0.val ≠ 0 := (add_pos R0 L0).ne'
      have h2 : G.L0.val ≠ 0 := L0.ne'
      field_simp
    have tu0 : 0 ≤ (G.BT (Z.1 + 1)).val := t0.le.trans thi
    refine ⟨h0, e00, al.trans cb.2.1, ?_, ?_⟩
    · -- `b0`
      have Bf := fn.2.2
      set B := exterior_labels.oB M G E sq l l Z with hB
      have mx : (npMax B.neg float64Zero).val = max (-B.val) 0 := by
        obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin (isFin_neg_iff.2 Bf)
        have v' : v = -B.val := by
          have := congrArg Float64Val.val ev
          rw [val_neg] at this
          exact this.symm
        rw [ev]
        unfold npMax float64Zero
        rw [if_neg (by simp)]
        split_ifs with c
        · have c' : v < 0 := c
          rw [← v', max_eq_right c'.le]; rfl
        · have c' : ¬ v < 0 := c
          rw [← v', max_eq_left (not_lt.1 c')]; rfl
      have tr := zk.t_range Z hZ
      have tf := mesh.bt_fin (Z.1 + 1) mm.1
      have p2 := rel_spec (ht2 Z) tf tr (sq_nonneg _)
      have mem_b : exterior_labels.bz M G E sq t2 l Z ∈ exterior_labels.diagonal M G L (exterior_labels.bz M G E sq t2) :=
        diagonal_mem.2 ⟨l, hl, Z, hZ, rfl⟩
      have v1 := m_lo M (zk.bz_q l hl Z hZ) (zk.bz_fin l hl Z hZ) (x := max (-B.val) 0)
        (y := (1 - npErr) * (G.BT (Z.1 + 1)).val ^ 2) (le_of_eq mx.symm) p2.2.1 (le_max_right _ _)
        (mul_nonneg P1 (sq_nonneg _))
      have n1 : 0 ≤ (1 - u) * (max (-B.val) 0 * ((1 - npErr) * (G.BT (Z.1 + 1)).val ^ 2)) :=
        mul_nonneg o1 (mul_nonneg (le_max_right _ _) (mul_nonneg P1 (sq_nonneg _)))
      have v2 := m_lo M zk.b0_q b0f (x := (1 - u) * (max (-B.val) 0 * ((1 - npErr) * (G.BT (Z.1 + 1)).val ^ 2)))
        (y := 1 + 90000 * u) (v1.trans (bm.2.2 _ mem_b)) hU.2.1 n1 (by positivity)
      change _ ≤ b0.val at v2
      have big : max (-B.val) 0 * (G.BT (Z.1 + 1)).val ^ 2 ≤ b0.val := by
        refine le_trans ?_ v2
        have one1 : (1 : ℝ) ≤ (1 - u) * (1 - u) * (1 - npErr) * (1 + 90000 * u) := by unfold u npErr; norm_num
        refine (le_mul_of_one_le_left (mul_nonneg (le_max_right _ _) (sq_nonneg _)) one1).trans (le_of_eq (by ring))
      have eq : X.R p ^ 2 * formV (X.vB G.L0.val l l p) (X.gp p) (E.cex.val / s) 0
          = t ^ 2 * ((X.B l l p)
            - (G.L0.val / s) ^ 2 * (Real.sqrt (7 / 2) / 2 * X.gp p / (E.cex.val / s))) := by
        rw [R_eq]
        unfold formV exterior_labels.Exact.vB
        rw [← hs]
        have h1 : s ≠ 0 := s0.ne'
        have h2 : G.L0.val ≠ 0 := L0.ne'
        field_simp
        ring
      rw [eq]
      have low : -(max (-B.val) 0) ≤ X.B l l p
          - (G.L0.val / s) ^ 2 * (Real.sqrt (7 / 2) / 2 * X.gp p / (E.cex.val / s)) := by
        have h1 := le_max_left (-B.val) 0
        have h2 : B.val ≤ X.B l l p - (G.L0.val / s) ^ 2 * (Real.sqrt (7 / 2) / 2 * X.gp p / (E.cex.val / s)) :=
          cb.2.2
        linarith
      have h3 := mul_le_mul_of_nonneg_left low (sq_nonneg t)
      have h4 : max (-B.val) 0 * t ^ 2 ≤ max (-B.val) 0 * (G.BT (Z.1 + 1)).val ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0.le thi 2) (le_max_right _ _)
      linarith
    · -- `c0`
      have su := sUp_lo M mesh mm.1 s0.le st tlo
      have p2 := rel_spec (hs2C Z) su.1 (zk.s2_range Z hZ) (sq_nonneg _)
      set W := (1 - npErr) * ((1 - u) * s) ^ 2 with hW
      have W0 : 0 ≤ W := mul_nonneg P1 (sq_nonneg _)
      have pv : W ≤ (s2C Z).val :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg o1 s0.le) su.2 2) P1).trans p2.2.1
      have cTf := zk.cT_fin Z hZ
      have cbf := (mul_rn_isFin_args M cTf).1
      have v1 := cbase_lo M mesh mm.1 i0 (zk.cbase Z hZ) cbf sq0 sq2 s0.le tlo W0 pv po.P_g0_nonneg
      have n1 : 0 ≤ (1 - u) ^ 5 * (Real.sqrt (7 / 2) * W * (E.Pg0 Z).val / (t * G.L0.val)) :=
        mul_nonneg (pow_nonneg o1 5) (div_nonneg (mul_nonneg (mul_nonneg κ0 W0) po.P_g0_nonneg)
          (mul_nonneg t0.le L0.le))
      have v2 := m_lo M (zk.cT_q Z hZ) cTf v1 thi n1 t0.le
      have mem_c : exterior_labels.cT M G E sq s2C Z ∈
          (exterior_labels.marked M G).toList.map (exterior_labels.cT M G E sq s2C) :=
        List.mem_map.2 ⟨Z, Finset.mem_toList.2 hZ, rfl⟩
      have n2 := mul_nonneg o1 (mul_nonneg n1 t0.le)
      have v3 := m_lo M zk.c0_q c0f (v2.trans (cm.2.2 _ mem_c)) mc.2 n2 (by positivity)
      change _ ≤ c0.val at v3
      have e1 : X.R p * Real.sqrt (7 / 2) * X.g0 p ≤ Real.sqrt (7 / 2) * (s ^ 2 * (E.Pg0 Z).val / G.L0.val) := by
        have h1 : X.R p * Real.sqrt (7 / 2) * X.g0 p
            ≤ X.R p * Real.sqrt (7 / 2) * (s ^ 3 * (E.Pg0 Z).val / (G.L0.val ^ 2 * t)) :=
          mul_le_mul_of_nonneg_left po.g0_le (mul_nonneg R0.le κ0)
        refine h1.trans (le_of_eq ?_)
        rw [R_eq]
        have h2 : s ≠ 0 := s0.ne'
        have h3 : t ≠ 0 := t0.ne'
        have h4 : G.L0.val ≠ 0 := L0.ne'
        field_simp
      refine e1.trans (le_trans ?_ v3)
      have e2 : (1 - u) * ((1 - u) * ((1 - u) ^ 5 * (Real.sqrt (7 / 2) * W * (E.Pg0 Z).val / (t * G.L0.val)) * t)
            * (1 + 90000 * u))
          = ((1 - u) ^ 9 * (1 - npErr) * (1 + 90000 * u))
            * (Real.sqrt (7 / 2) * (s ^ 2 * (E.Pg0 Z).val / G.L0.val)) := by
        rw [hW]
        have h3 : t ≠ 0 := t0.ne'
        have h4 : G.L0.val ≠ 0 := L0.ne'
        field_simp
      rw [e2]
      refine le_mul_of_one_le_left (mul_nonneg κ0 (div_nonneg (mul_nonneg (sq_nonneg _) po.P_g0_nonneg) L0.le)) ?_
      unfold u npErr; norm_num

end exterior.labels

#print axioms exterior.labels.exterior_labels.contract
