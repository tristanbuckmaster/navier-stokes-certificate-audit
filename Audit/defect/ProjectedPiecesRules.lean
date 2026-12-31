import Audit.defect.ProjectedPiecesLen
import NSOrbit.Proofs.Sup46aMain

/-!
# `defect/projected.py`, `piece_rules`: the counts, and the error of one Gauss rule

Page: `projected.md`, `piece_rules`.

* `defect.projected.piece_rules.counts`: conclusion 1. The counts are multiples of 8 between 8 and 200, or there is
  no result; `E` is `≥ 0` or `+∞`, never "not a number". `log_majorant` is an input here: a number for each `rho` and
  variable which is finite or `+∞`. **Not proved:** `E` is finite if `log_target ≤ 700`.
* `defect.projected.piece_rules.gauss_step`: step 1 of *Why* of conclusion 2, the analytic step: a rule with `N ≥ 8`
  points which is exact up to degree `2N-1` and gives 0 for the odd `T_j` errs by at most
  `(64/15) B₀ r^(-2(N-1)) / (r²-1)` for a function which is holomorphic on the ellipse and `≤ B₀` there.
  Conclusion 2 is in `ProjectedRulesContract.lean`.

The loop `for rho in RHO_RULE` and the two variables stand in `rule`; arrays of pieces stay outside (one piece).
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory Polynomial
open Polynomial.Chebyshev (T)

namespace defect.projected

open Pieces

namespace piece_rules

/-! ### The counts -/

/-- The library functions of lines 243-270, with what is used of them. -/
structure Lib where
  /-- `log(2 * 64 / 15 / (rho * rho - 1))` -/
  logc : ℝ → Float64Val
  /-- `log(rho)` -/
  logr : ℝ → Float64Val
  exp : Float64Val → Float64Val

structure LibOk (L : Lib) (ρ : ℝ) : Prop where
  logc : (L.logc ρ).IsFin ∧ |(L.logc ρ).val| ≤ 10
  logr : (L.logr ρ).IsFin ∧ 1 / 4 ≤ (L.logr ρ).val ∧ (L.logr ρ).val ≤ 4

structure ExpOk (L : Lib) : Prop where
  exp : ∀ x, x ≠ .nan → PosInfty (L.exp x)

noncomputable def rhos : List ℝ := [13 / 10, 16 / 10, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48]

/-- `clamp(min=4, max=1e8)`: "not a number" stays. -/
noncomputable def clamp (x : Float64Val) : Float64Val :=
  match x with
  | .nan => .nan
  | .posInf => lit (Classical.choice arith_exists) (10 ^ 8)
  | .negInf => lit (Classical.choice arith_exists) 4
  | .finite y h => if y < 4 then lit (Classical.choice arith_exists) 4
      else if 10 ^ 8 < y then lit (Classical.choice arith_exists) (10 ^ 8) else .finite y h

/-- `ceil`; the integers that occur are doubles. -/
noncomputable def ceilF (x : Float64Val) : Float64Val :=
  match x with
  | .finite y _ => lit (Classical.choice arith_exists) (⌈y⌉ : ℝ)
  | z => z

structure State where
  nodes : Float64Val
  error : Float64Val

/-- Lines 261-266 for one `rho`, with `m` the number of lines 249-259. -/
noncomputable def step (M : ArithModel) (L : Lib) (lt m : Float64Val) (ρ : ℝ) (s : State) : State :=
  let m' := M.add_rn m (L.logc ρ)
  let need := clamp (M.add_rn (M.div_rn (M.sub_rn m' lt) (M.mul_rn float64Two (L.logr ρ))) float64One)
  let count := M.mul_rn (ceilF (M.div_rn need (lit M 8))) (lit M 8)
  open Classical in
  if count.lt s.nodes then
    ⟨count, M.sub_rn m' (M.mul_rn (M.mul_rn float64Two (M.sub_rn count float64One)) (L.logr ρ))⟩
  else s

/-- Lines 239-266: the loop for one variable. `m ρ` is what `log_majorant` gives. -/
noncomputable def rule (M : ArithModel) (L : Lib) (lt : Float64Val) (m : ℝ → Float64Val) : State :=
  rhos.foldl (fun s ρ => step M L lt (m ρ) ρ s) ⟨lit M (10 ^ 9), float64Zero⟩

/-- Lines 267-270. -/
noncomputable def piece_rules (M : ArithModel) (L : Lib) (lt half up : Float64Val) (m₀ m₁ : ℝ → Float64Val) :
    Prog (Float64Val × Float64Val × Float64Val) :=
  Prog.any fun r =>
    (rule M L lt m₀).nodes.le (lit M 200) ∧ (rule M L lt m₁).nodes.le (lit M 200) ∧
    r = ((rule M L lt m₀).nodes, (rule M L lt m₁).nodes,
      M.mul_rn (M.add_rn (M.mul_rn (L.exp (rule M L lt m₀).error) up)
        (M.mul_rn (L.exp (rule M L lt m₁).error) up)) half)

lemma lit_int (M : ArithModel) (k : ℤ) (hk : |k| ≤ 2 ^ 50) : (lit M (k : ℝ)).IsFin ∧ (lit M (k : ℝ)).val = k := by
  have small : |(k : ℝ)| ≤ 10 ^ 300 := by
    have a : |(k : ℝ)| ≤ 2 ^ 50 := by exact_mod_cast hk
    exact a.trans (le_trans (by norm_num : (2 : ℝ) ^ 50 ≤ 10 ^ 16) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have l := litv M small
  refine ⟨l.1, l.2.trans (rn_of_isFloat64 M ?_)⟩
  have e : (k : ℝ) = (k : ℝ) * (2 : ℝ) ^ (0 : ℤ) := by simp
  refine ⟨⟨k, 0, ?_, by norm_num, e⟩, ?_⟩
  · exact le_trans hk (by norm_num)
  · have a : |(k : ℝ)| ≤ (2 : ℝ) ^ (50 : ℤ) := by
      rw [show (2 : ℝ) ^ (50 : ℤ) = 2 ^ 50 from by norm_num]
      exact_mod_cast hk
    exact a.trans (two_zpow_le_omegaMax (by norm_num))

lemma lit_eq (M : ArithModel) (x : ℝ) (k : ℤ) (e : x = (k : ℝ)) (hk : |k| ≤ 2 ^ 50) :
    (lit M x).IsFin ∧ (lit M x).val = x := by
  subst e
  exact lit_int M k hk

lemma not_nan_round (M : ArithModel) (x : ℝ) : lit M x ≠ .nan := by
  unfold lit roundRNVal
  split_ifs <;> simp

/-- A count of the loop. -/
def Count (c : Float64Val) : Prop := c.IsFin ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12500000 ∧ c.val = 8 * k

lemma count_spec (M : ArithModel) (x : Float64Val) :
    M.mul_rn (ceilF (M.div_rn (clamp x) (lit M 8))) (lit M 8) = .nan ∨
      Count (M.mul_rn (ceilF (M.div_rn (clamp x) (lit M 8))) (lit M 8)) := by
  set A : ArithModel := Classical.choice arith_exists with hA
  have eight : (lit M 8).IsFin ∧ (lit M 8).val = 8 := by
    have := lit_int M 8 (by norm_num)
    simpa using this
  have four : (lit A 4).IsFin ∧ (lit A 4).val = 4 := by
    have := lit_int A 4 (by norm_num)
    simpa using this
  have big : (lit A (10 ^ 8)).IsFin ∧ (lit A (10 ^ 8)).val = 10 ^ 8 := by
    exact lit_eq A _ (10 ^ 8) (by norm_num) (by norm_num)
  -- the clamped number
  have cl : clamp x = .nan ∨ ((clamp x).IsFin ∧ 4 ≤ (clamp x).val ∧ (clamp x).val ≤ 10 ^ 8) := by
    cases x with
    | nan => exact Or.inl rfl
    | posInf =>
      refine Or.inr ⟨big.1, ?_, big.2.le⟩
      show 4 ≤ (lit A (10 ^ 8)).val
      rw [big.2]
      norm_num
    | negInf =>
      refine Or.inr ⟨four.1, four.2.ge, ?_⟩
      show (lit A 4).val ≤ 10 ^ 8
      rw [four.2]
      norm_num
    | finite y h =>
      unfold clamp
      simp only
      split_ifs with a b
      · exact Or.inr ⟨four.1, four.2.ge, by rw [four.2]; norm_num⟩
      · exact Or.inr ⟨big.1, by rw [big.2]; norm_num, big.2.le⟩
      · exact Or.inr ⟨trivial, le_of_not_gt a, le_of_not_gt b⟩
  rcases cl with e | ⟨cf, c4, c8⟩
  · refine Or.inl ?_
    rw [e, M.div_rn_nan_left]
    show M.mul_rn (ceilF .nan) _ = .nan
    rw [M.mul_rn_eq]
    rfl
  · refine Or.inr ?_
    have q0 : (8 : ℝ) ≠ 0 := by norm_num
    have small : |(clamp x).val / 8| ≤ 10 ^ 300 := by
      rw [abs_of_nonneg (div_nonneg (by linarith) (by norm_num))]
      have a : (clamp x).val / 8 ≤ 10 ^ 8 := by linarith
      exact a.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have d := litv M small
    have ed : M.div_rn (clamp x) (lit M 8) = lit M ((clamp x).val / 8) := by
      rw [div_lit M cf eight.1 (by rw [eight.2]; exact q0), eight.2]
    have dlo : (1 : ℝ) / 2 ≤ M.rn ((clamp x).val / 8) := by
      have h : (1 : ℝ) / 2 = M.rn (1 / 2) := by
        refine (rn_of_isFloat64 M ?_).symm
        have e : (1 : ℝ) / 2 = ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) := by norm_num
        rw [e]
        exact ⟨⟨1, -1, by norm_num, by norm_num, rfl⟩, by
          refine le_trans ?_ (two_zpow_le_omegaMax (e := 0) (by norm_num))
          norm_num⟩
      rw [h]
      exact rn_mono M (by linarith)
    have dhi : M.rn ((clamp x).val / 8) ≤ 12500000 := by
      have h : M.rn ((12500000 : ℤ) : ℝ) = ((12500000 : ℤ) : ℝ) := by
        have a := lit_int M 12500000 (by norm_num)
        have b := litv M (x := ((12500000 : ℤ) : ℝ)) (by
          rw [abs_of_nonneg (by norm_num)]
          exact le_trans (by norm_num : (((12500000 : ℤ)) : ℝ) ≤ 10 ^ 8) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
        rw [← b.2]
        exact a.2
      have := rn_mono M (show (clamp x).val / 8 ≤ ((12500000 : ℤ) : ℝ) by push_cast; linarith)
      rw [h] at this
      simpa using this
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin d.1
    have yv : y = M.rn ((clamp x).val / 8) := by
      have := d.2
      rw [ey] at this
      exact this
    have ec : ceilF (M.div_rn (clamp x) (lit M 8)) = lit A (⌈y⌉ : ℝ) := by
      rw [ed, ey]
      rfl
    have c1 : 1 ≤ ⌈y⌉ := by
      have : (0 : ℝ) < y := by rw [yv]; linarith
      exact Int.ceil_pos.2 this
    have c2 : ⌈y⌉ ≤ 12500000 := by
      refine Int.ceil_le.2 ?_
      rw [yv]
      exact_mod_cast dhi
    have ci := lit_int A ⌈y⌉ (by
      rw [abs_of_nonneg (by omega)]
      exact c2.trans (by norm_num))
    have em : M.mul_rn (lit A (⌈y⌉ : ℝ)) (lit M 8) = lit M (((8 * ⌈y⌉ : ℤ)) : ℝ) := by
      rw [mul_lit M ci.1 eight.1, ci.2, eight.2]
      congr 1
      push_cast
      ring
    have res := lit_int M (8 * ⌈y⌉) (by
      rw [abs_of_nonneg (by omega)]
      exact le_trans (by omega : 8 * ⌈y⌉ ≤ 100000000) (by norm_num))
    rw [ec, em]
    have kk : ((⌈y⌉.toNat : ℕ) : ℤ) = ⌈y⌉ := Int.toNat_of_nonneg (by omega)
    refine ⟨res.1, ⌈y⌉.toNat, by omega, by omega, ?_⟩
    rw [res.2]
    have : ((⌈y⌉.toNat : ℕ) : ℝ) = (⌈y⌉ : ℝ) := by exact_mod_cast kk
    rw [this]
    push_cast
    ring

lemma add_not_nan (M : ArithModel) {a b : Float64Val} (ha : PosInfty a ∨ a.IsFin) (hb : b.IsFin) :
    M.add_rn a b ≠ .nan := by
  rcases ha with (⟨af, -⟩ | rfl) | af
  · rw [add_lit M af hb]
    exact not_nan_round M _
  · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin hb
    rw [M.add_rn_eq]
    simp [ieeeAdd]
  · rw [add_lit M af hb]
    exact not_nan_round M _

lemma sub_not_nan (M : ArithModel) {a b : Float64Val} (ha : a ≠ .nan) (hb : b.IsFin) : M.sub_rn a b ≠ .nan := by
  cases a with
  | nan => exact absurd rfl ha
  | posInf =>
    rw [sub_posInf_left M hb]
    simp
  | negInf =>
    have e := sub_posInf_left M (isFin_neg_iff.2 hb)
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin hb
    rw [M.sub_rn_eq]
    simp [ieeeAdd, Float64Val.neg]
  | finite x hx =>
    rw [sub_lit M (show (Float64Val.finite x hx).IsFin from trivial) hb]
    exact not_nan_round M _

/-- The state of the loop: the start, or a count together with an exponent which is not "not a number". -/
def Inv (start : Float64Val) (s : State) : Prop := s.nodes = start ∨ (Count s.nodes ∧ s.error ≠ .nan)

lemma step_inv (M : ArithModel) {L : Lib} {ρ : ℝ} (ok : LibOk L ρ) (lt : Float64Val) {m : Float64Val}
    (hm : m.IsFin ∨ m = .posInf) {start : Float64Val} {s : State} (inv : Inv start s) :
    Inv start (step M L lt m ρ s) := by
  unfold step
  simp only
  split_ifs with c
  swap
  · exact inv
  refine Or.inr ?_
  rcases count_spec M (M.add_rn (M.div_rn (M.sub_rn (M.add_rn m (L.logc ρ)) lt)
    (M.mul_rn float64Two (L.logr ρ))) float64One) with e | e
  · rw [e] at c
    exact absurd c (by cases s.nodes <;> exact id)
  refine ⟨e, ?_⟩
  have m' : M.add_rn m (L.logc ρ) ≠ .nan := by
    refine add_not_nan M ?_ ok.logc.1
    rcases hm with h | h
    exacts [Or.inr h, Or.inl (Or.inr h)]
  refine sub_not_nan M m' ?_
  obtain ⟨cf, k, k1, k2, ev⟩ := e
  have two : float64Two.val = 2 := val_float64Two
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k2' : (k : ℝ) ≤ 12500000 := by exact_mod_cast k2
  generalize M.mul_rn (ceilF (M.div_rn (clamp (M.add_rn (M.div_rn (M.sub_rn (M.add_rn m (L.logc ρ)) lt)
    (M.mul_rn float64Two (L.logr ρ))) float64One)) (lit M 8))) (lit M 8) = count at cf ev
  have small : ∀ x : ℝ, |x| ≤ 10 ^ 10 → (lit M x).IsFin ∧ (lit M x).val = M.rn x := fun x h =>
    litv M (h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have bound : ∀ x B : ℝ, |x| ≤ B → M.rn B = B → |M.rn x| ≤ B := by
    intro x B h e
    have a := (abs_le.1 h)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have := rn_mono M a.1
      rwa [NSOrbit.KitFloat.rn_neg M, e] at this
    · have := rn_mono M a.2
      rwa [e] at this
  have rnint : ∀ z : ℤ, |z| ≤ 2 ^ 50 → M.rn (z : ℝ) = z := by
    intro z h
    have a := lit_int M z h
    have b := litv M (x := (z : ℝ)) (by
      have c : |(z : ℝ)| ≤ 2 ^ 50 := by exact_mod_cast h
      exact c.trans (le_trans (by norm_num : (2 : ℝ) ^ 50 ≤ 10 ^ 16) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    rw [← b.2]
    exact a.2
  have rnint' : ∀ (x : ℝ) (z : ℤ), x = (z : ℝ) → |z| ≤ 2 ^ 50 → M.rn x = x := by
    intro x z e h
    subst e
    exact rnint z h
  have d1 : |count.val - float64One.val| ≤ 10 ^ 8 := by
    rw [val_float64One, ev, abs_of_nonneg (by linarith)]
    linarith
  have s1 := small _ (d1.trans (by norm_num))
  have e1 : M.sub_rn count float64One = lit M (count.val - float64One.val) := sub_lit M cf isFin_float64One
  have r1 : |(M.sub_rn count float64One).val| ≤ 10 ^ 8 := by
    rw [e1, s1.2]
    refine bound _ _ d1 ?_
    exact rnint' _ (10 ^ 8) (by norm_num) (by norm_num)
  have f1 : (M.sub_rn count float64One).IsFin := by rw [e1]; exact s1.1
  have d2 : |float64Two.val * (M.sub_rn count float64One).val| ≤ 2 * 10 ^ 8 := by
    rw [two, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left r1 zero_le_two
  have s2 := small _ (d2.trans (by norm_num))
  have e2 : M.mul_rn float64Two (M.sub_rn count float64One) =
      lit M (float64Two.val * (M.sub_rn count float64One).val) := mul_lit M isFin_float64Two f1
  have r2 : |(M.mul_rn float64Two (M.sub_rn count float64One)).val| ≤ 2 * 10 ^ 8 := by
    rw [e2, s2.2]
    refine bound _ _ d2 ?_
    exact rnint' _ (2 * 10 ^ 8) (by norm_num) (by norm_num)
  have f2 : (M.mul_rn float64Two (M.sub_rn count float64One)).IsFin := by rw [e2]; exact s2.1
  have d3 : |(M.mul_rn float64Two (M.sub_rn count float64One)).val * (L.logr ρ).val| ≤ 10 ^ 10 := by
    rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) ok.logr.2.1)]
    refine (mul_le_mul r2 ok.logr.2.2 (le_trans (by norm_num) ok.logr.2.1) (by norm_num)).trans ?_
    norm_num
  rw [mul_lit M f2 ok.logr.1]
  exact (small _ d3).1

lemma rule_inv (M : ArithModel) {L : Lib} (ok : ∀ ρ ∈ rhos, LibOk L ρ) (lt : Float64Val) {m : ℝ → Float64Val}
    (hm : ∀ ρ ∈ rhos, (m ρ).IsFin ∨ m ρ = .posInf) : Inv (lit M (10 ^ 9)) (rule M L lt m) := by
  have gen : ∀ (l : List ℝ) (s : State), (∀ ρ ∈ l, ρ ∈ rhos) → Inv (lit M (10 ^ 9)) s →
      Inv (lit M (10 ^ 9)) (l.foldl (fun s ρ => step M L lt (m ρ) ρ s) s) := by
    intro l
    induction l with
    | nil => exact fun s _ h => h
    | cons a t ih =>
      intro s sub h
      exact ih _ (fun ρ k => sub ρ (List.mem_cons_of_mem _ k))
        (step_inv M (ok a (sub a (by simp))) lt (hm a (sub a (by simp))) h)
  exact gen rhos _ (fun _ h => h) (Or.inl rfl)

lemma final (M : ArithModel) {s : State} (inv : Inv (lit M (10 ^ 9)) s) (h : s.nodes.le (lit M 200)) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 25 ∧ s.nodes.IsFin ∧ s.nodes.val = 8 * k) ∧ s.error ≠ .nan := by
  have h200 : (lit M 200).IsFin ∧ (lit M 200).val = 200 := by
    have := lit_int M 200 (by norm_num)
    simpa using this
  have h9 : (lit M (10 ^ 9)).IsFin ∧ (lit M (10 ^ 9)).val = 10 ^ 9 := by
    exact lit_eq M _ (10 ^ 9) (by norm_num) (by norm_num)
  rcases inv with e | ⟨⟨cf, k, k1, -, ev⟩, ne⟩
  · rw [e] at h
    have := (le_fin h9.1 h200.1).1 h
    rw [h9.2, h200.2] at this
    exact absurd this (by norm_num)
  · have := (le_fin cf h200.1).1 h
    rw [ev, h200.2] at this
    have k25 : k ≤ 25 := by
      have a : (k : ℝ) ≤ 25 := by linarith
      exact_mod_cast a
    exact ⟨⟨k, k1, k25, cf, ev⟩, ne⟩

/-- **Conclusion 1 of `piece_rules`.** -/
theorem counts (M : ArithModel) {L : Lib} (ok : ∀ ρ ∈ rhos, LibOk L ρ) (eok : ExpOk L) (lt : Float64Val)
    {half up : Float64Val} (hf : half.IsFin) (h0 : 0 < half.val) (uf : up.IsFin) (u0 : 0 < up.val)
    {m₀ m₁ : ℝ → Float64Val} (hm₀ : ∀ ρ ∈ rhos, (m₀ ρ).IsFin ∨ m₀ ρ = .posInf)
    (hm₁ : ∀ ρ ∈ rhos, (m₁ ρ).IsFin ∨ m₁ ρ = .posInf) :
    ∀ r ∈ piece_rules M L lt half up m₀ m₁,
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ 25 ∧ r.1.IsFin ∧ r.1.val = 8 * k) ∧
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ 25 ∧ r.2.1.IsFin ∧ r.2.1.val = 8 * k) ∧ PosInfty r.2.2 := by
  intro r hr
  obtain ⟨a, b, e⟩ := hr
  have x := final M (rule_inv M ok lt hm₀) a
  have y := final M (rule_inv M ok lt hm₁) b
  subst e
  refine ⟨x.1, y.1, ?_⟩
  refine (pos_mul M hf h0 ?_).2
  exact pos_add M (pos_mul M uf u0 (eok.exp _ x.2)).2 (pos_mul M uf u0 (eok.exp _ y.2)).2

/-- The hypotheses can be met together. -/
example (M : ArithModel) :
    ∃ (L : Lib) (half up : Float64Val) (m : ℝ → Float64Val), (∀ ρ ∈ rhos, LibOk L ρ) ∧ ExpOk L ∧ half.IsFin ∧
      0 < half.val ∧ up.IsFin ∧ 0 < up.val ∧ ∀ ρ ∈ rhos, (m ρ).IsFin ∨ m ρ = .posInf := by
  have one : float64One.val = 1 := val_float64One
  refine ⟨⟨fun _ => float64One, fun _ => float64One, fun _ => float64One⟩, float64One, float64One,
    fun _ => float64Zero, fun _ _ => ⟨⟨isFin_float64One, by rw [one]; norm_num⟩,
      ⟨isFin_float64One, by rw [one]; norm_num, by rw [one]; norm_num⟩⟩,
    ⟨fun _ _ => Or.inl ⟨isFin_float64One, by rw [one]; norm_num⟩⟩, isFin_float64One,
    by rw [one]; norm_num, isFin_float64One, by rw [one]; norm_num, fun _ _ => Or.inl isFin_float64Zero⟩

/-! ### The error of one Gauss rule -/

/-- The integral of `T_j` over `[-1, 1]`. -/
lemma integral_T (j : ℕ) (j1 : j ≠ 1) :
    (∫ x in (-1 : ℝ)..1, (T ℝ (j : ℤ)).eval x) = if Even j then 2 / (1 - (j : ℝ) ^ 2) else 0 := by
  have sub : (∫ x in (-1 : ℝ)..1, (T ℝ (j : ℤ)).eval x) = ∫ t in (0 : ℝ)..π, Real.cos (j * t) * Real.sin t := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := π) (f := Real.cos)
      (f' := fun t => -Real.sin t) (g := fun x => (T ℝ (j : ℤ)).eval x)
      (fun t _ => Real.hasDerivAt_cos t) Real.continuous_sin.neg.continuousOn (T ℝ (j : ℤ)).continuous
    rw [Real.cos_zero, Real.cos_pi] at h
    rw [intervalIntegral.integral_symm, ← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [Polynomial.Chebyshev.T_real_cos]
  rw [sub]
  have a : (j : ℝ) + 1 ≠ 0 := by positivity
  have b : (1 : ℝ) - j ≠ 0 := by
    intro h
    have : (j : ℝ) = 1 := by linarith
    exact j1 (by exact_mod_cast this)
  have der : ∀ t : ℝ, HasDerivAt
      (fun t => -(Real.cos ((j + 1) * t) / (2 * (j + 1))) - Real.cos ((1 - j) * t) / (2 * (1 - j)))
      (Real.cos (j * t) * Real.sin t) t := by
    intro t
    have p := ((Real.hasDerivAt_cos (((j : ℝ) + 1) * t)).comp t ((hasDerivAt_id t).const_mul ((j : ℝ) + 1))).div_const
      (2 * ((j : ℝ) + 1))
    have q := ((Real.hasDerivAt_cos ((1 - (j : ℝ)) * t)).comp t ((hasDerivAt_id t).const_mul (1 - (j : ℝ)))).div_const
      (2 * (1 - (j : ℝ)))
    refine (p.neg.sub q).congr_deriv ?_
    have s1 : Real.sin ((j + 1) * t) = Real.sin (j * t) * Real.cos t + Real.cos (j * t) * Real.sin t := by
      rw [add_mul, one_mul, Real.sin_add]
    have s2 : Real.sin ((1 - j) * t) = Real.sin t * Real.cos (j * t) - Real.cos t * Real.sin (j * t) := by
      rw [sub_mul, one_mul, Real.sin_sub]
    rw [s1, s2]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, Real.cos_zero]
  have c1 : Real.cos ((j + 1) * π) = -(-1) ^ j := by
    rw [add_mul, one_mul, Real.cos_add_pi, Real.cos_nat_mul_pi]
  have c2 : Real.cos ((1 - j) * π) = -(-1) ^ j := by
    rw [sub_mul, one_mul, Real.cos_pi_sub, Real.cos_nat_mul_pi]
  rw [c1, c2]
  have d : (1 : ℝ) - (j : ℝ) ^ 2 ≠ 0 := by
    rw [show (1 : ℝ) - (j : ℝ) ^ 2 = (1 - j) * (j + 1) by ring]
    exact mul_ne_zero b a
  split_ifs with h
  · rw [h.neg_one_pow]
    field_simp
    ring
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]
    ring

/-- `gauss_step` with the constant `1024/255 = 4.0157` that the proof gives. -/
theorem gauss_step_sharp {N : ℕ} (N8 : 8 ≤ N) (x w : Fin N → ℝ) (xm : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1)
    (w0 : ∀ i, 0 ≤ w i)
    (exactness : ∀ p : ℝ[X], p.natDegree ≤ 2 * N - 1 → ∑ i, w i * p.eval (x i) = ∫ t in (-1 : ℝ)..1, p.eval t)
    (odd : ∀ j : ℕ, Odd j → ∑ i, w i * (T ℝ (j : ℤ)).eval (x i) = 0)
    {ρ B : ℝ} {V : Set ℂ} {F : ℂ → ℂ} (hρ : 1 < ρ) (B0 : 0 ≤ B) (hV : IsOpen V)
    (sub : bernsteinRegion ρ ⊆ V) (hF : AnalyticOnNhd ℂ F V) (hb : ∀ z ∈ bernsteinEllipse ρ, ‖F z‖ ≤ B) :
    ‖(∫ t in (-1 : ℝ)..1, F t) - ∑ i, (w i : ℂ) * F (x i)‖ ≤
      1024 / 255 * B * (ρ ^ (2 * (N - 1)))⁻¹ / (ρ ^ 2 - 1) := by
  have r0 : 0 < ρ := by linarith
  obtain ⟨hsum, -, c0, ck⟩ := sup_46a ℂ ρ B V F hρ B0 hV sub hF hb
  set c : ℕ → ℂ := fun k => chebCoeff ρ F k with hc
  set q : ℝ := ρ⁻¹ with hq
  have q0 : 0 ≤ q := inv_nonneg.2 r0.le
  have q1 : q < 1 := inv_lt_one_of_one_lt₀ hρ
  have coef : ∀ k : ℕ, ‖c k‖ ≤ 2 * B * q ^ k := by
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      rw [pow_zero]
      exact c0.trans (by linarith)
    · have := ck k h
      rwa [zpow_neg, zpow_natCast, ← inv_pow] at this
  have series : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasSum (fun k : ℕ => (((T ℝ (k : ℤ)).eval y : ℝ) : ℂ) * c k) (F y) := by
    intro y hy
    refine (hsum y hy).congr_fun fun k => ?_
    rw [← Polynomial.Chebyshev.complex_ofReal_eval_T, smul_eq_mul]
  have le1 : (-1 : ℝ) ≤ 1 := by norm_num
  have T1 : ∀ (k : ℕ) (y : ℝ), y ∈ Set.Icc (-1 : ℝ) 1 → |(T ℝ (k : ℤ)).eval y| ≤ 1 := fun k y hy =>
    Polynomial.Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hy)
  have sb : Summable fun k => 2 * B * q ^ k := (summable_geometric_of_lt_one q0 q1).mul_left _
  have int : HasSum (fun k : ℕ => ((∫ t in (-1 : ℝ)..1, (T ℝ (k : ℤ)).eval t : ℝ) : ℂ) * c k)
      (∫ t in (-1 : ℝ)..1, F t) := by
    have h : HasSum (fun k : ℕ => ∫ t in (-1 : ℝ)..1, (((T ℝ (k : ℤ)).eval t : ℝ) : ℂ) * c k)
        (∫ t in (-1 : ℝ)..1, F t) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ => 2 * B * q ^ k) (fun k => ?_) (fun k => ?_) (ae_of_all _ fun _ _ => sb)
        intervalIntegrable_const (ae_of_all _ fun t ht => ?_)
      · exact ((Complex.continuous_ofReal.comp (T ℝ (k : ℤ)).continuous).mul
          continuous_const).aestronglyMeasurable
      · refine ae_of_all _ fun t ht => ?_
        rw [Set.uIoc_of_le le1] at ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (T1 k t ⟨ht.1.le, ht.2⟩) (coef k) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [Set.uIoc_of_le le1] at ht
        exact series t ⟨ht.1.le, ht.2⟩
    refine h.congr_fun fun k => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  have pts : HasSum (fun k : ℕ => ((∑ i, w i * (T ℝ (k : ℤ)).eval (x i) : ℝ) : ℂ) * c k)
      (∑ i, (w i : ℂ) * F (x i)) := by
    have h := hasSum_sum (s := Finset.univ) fun i _ => (series (x i) (xm i)).mul_left (w i : ℂ)
    refine h.congr_fun fun k => ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have diff := int.sub pts
  have total : ∑ i, w i = 2 := by
    have := exactness 1 (by simp)
    simp only [eval_one, mul_one, intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  set C : ℝ := 2 * B * (512 / 255) with hC
  set g : ℕ → ℝ := fun k => if 2 * N ≤ k ∧ Even k then C * q ^ k else 0 with hg
  have err : ∀ k : ℕ, ‖((∫ t in (-1 : ℝ)..1, (T ℝ (k : ℤ)).eval t : ℝ) : ℂ) * c k -
      ((∑ i, w i * (T ℝ (k : ℤ)).eval (x i) : ℝ) : ℂ) * c k‖ ≤ g k := by
    intro k
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have g0 : 0 ≤ g k := by
      rw [hg]
      simp only
      split_ifs
      exacts [mul_nonneg (mul_nonneg (by linarith) (by norm_num)) (pow_nonneg q0 _), le_rfl]
    by_cases low : k ≤ 2 * N - 1
    · have e := exactness (T ℝ (k : ℤ)) (by
        rw [Polynomial.Chebyshev.natDegree_T]
        simpa using low)
      rw [e, sub_self, abs_zero, zero_mul]
      exact g0
    have k16 : 2 * N ≤ k := by omega
    have k1 : k ≠ 1 := by omega
    rw [integral_T k k1]
    by_cases ev : Even k
    swap
    · rw [if_neg ev, odd k (Nat.not_even_iff_odd.1 ev), sub_self, abs_zero, zero_mul]
      exact g0
    rw [if_pos ev]
    have gv : g k = C * q ^ k := by
      rw [hg]
      exact if_pos ⟨k16, ev⟩
    rw [gv]
    have a : |2 / (1 - (k : ℝ) ^ 2)| ≤ 2 / 255 := by
      have k' : (16 : ℝ) ≤ k := by exact_mod_cast (show 16 ≤ k by omega)
      have s : (255 : ℝ) ≤ (k : ℝ) ^ 2 - 1 := by
        have := mul_le_mul k' k' (by norm_num) (by linarith)
        nlinarith
      rw [show (1 : ℝ) - (k : ℝ) ^ 2 = -((k : ℝ) ^ 2 - 1) by ring, div_neg, abs_neg,
        abs_of_nonneg (div_nonneg zero_le_two (by linarith))]
      exact div_le_div_of_nonneg_left zero_le_two (by norm_num) s
    have b : |∑ i, w i * (T ℝ (k : ℤ)).eval (x i)| ≤ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ total.le)
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (w0 i)]
      exact mul_le_of_le_one_right (w0 i) (T1 k _ (xm i))
    have d : |2 / (1 - (k : ℝ) ^ 2) - ∑ i, w i * (T ℝ (k : ℤ)).eval (x i)| ≤ 512 / 255 := by
      refine (abs_sub _ _).trans ((add_le_add a b).trans (by norm_num))
    refine (mul_le_mul d (coef k) (norm_nonneg _) (by norm_num)).trans (le_of_eq ?_)
    rw [hC]
    ring
  have geo : HasSum g (C * q ^ (2 * N) / (1 - q ^ 2)) := by
    have inj : Function.Injective fun n : ℕ => 2 * N + 2 * n := fun a b h => by
      simp only at h
      omega
    have out : ∀ k ∉ Set.range (fun n : ℕ => 2 * N + 2 * n), g k = 0 := by
      intro k hk
      rw [hg]
      refine if_neg fun h => hk ?_
      obtain ⟨m, hm⟩ := h.2
      refine ⟨m - N, ?_⟩
      have := h.1
      show 2 * N + 2 * (m - N) = k
      omega
    refine (inj.hasSum_iff out).1 ?_
    have q2 : q ^ 2 < 1 := pow_lt_one₀ q0 q1 two_ne_zero
    have s := (hasSum_geometric_of_lt_one (pow_nonneg q0 2) q2).mul_left (C * q ^ (2 * N))
    rw [div_eq_mul_inv]
    refine s.congr_fun fun n => ?_
    have e : g (2 * N + 2 * n) = C * q ^ (2 * N + 2 * n) := by
      rw [hg]
      exact if_pos ⟨by omega, ⟨N + n, by omega⟩⟩
    show g (2 * N + 2 * n) = _
    rw [e, pow_add, pow_mul q 2 n]
    ring
  have bound := tsum_of_norm_bounded geo err
  rw [diff.tsum_eq] at bound
  refine bound.trans ?_
  have p2 : 0 < ρ ^ 2 - 1 := by
    have := one_lt_pow₀ hρ two_ne_zero
    linarith
  have pN : 0 < ρ ^ (2 * (N - 1)) := pow_pos r0 _
  have e : C * q ^ (2 * N) / (1 - q ^ 2) = 1024 / 255 * B * (ρ ^ (2 * (N - 1)))⁻¹ / (ρ ^ 2 - 1) := by
    have split : ρ ^ (2 * N) = ρ ^ (2 * (N - 1)) * ρ ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    have d : (1 : ℝ) - (ρ⁻¹) ^ 2 = (ρ ^ 2 - 1) / ρ ^ 2 := by
      rw [inv_pow]
      field_simp
    rw [hC, hq, d, inv_pow, split]
    field_simp
    ring
  exact e.le

/-- **Step 1 of *Why*.** A rule with `N ≥ 8` points, exact up to degree `2N-1`, with weights `≥ 0` and 0 on the odd
`T_j`, on a function holomorphic on the ellipse. -/
theorem gauss_step {N : ℕ} (N8 : 8 ≤ N) (x w : Fin N → ℝ) (xm : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1)
    (w0 : ∀ i, 0 ≤ w i)
    (exactness : ∀ p : ℝ[X], p.natDegree ≤ 2 * N - 1 → ∑ i, w i * p.eval (x i) = ∫ t in (-1 : ℝ)..1, p.eval t)
    (odd : ∀ j : ℕ, Odd j → ∑ i, w i * (T ℝ (j : ℤ)).eval (x i) = 0)
    {ρ B : ℝ} {V : Set ℂ} {F : ℂ → ℂ} (hρ : 1 < ρ) (B0 : 0 ≤ B) (hV : IsOpen V)
    (sub : bernsteinRegion ρ ⊆ V) (hF : AnalyticOnNhd ℂ F V) (hb : ∀ z ∈ bernsteinEllipse ρ, ‖F z‖ ≤ B) :
    ‖(∫ t in (-1 : ℝ)..1, F t) - ∑ i, (w i : ℂ) * F (x i)‖ ≤
      64 / 15 * B * (ρ ^ (2 * (N - 1)))⁻¹ / (ρ ^ 2 - 1) := by
  refine (gauss_step_sharp N8 x w xm w0 exactness odd hρ B0 hV sub hF hb).trans ?_
  have p2 : 0 < ρ ^ 2 - 1 := by
    have := one_lt_pow₀ hρ two_ne_zero
    linarith
  have pN : 0 < ρ ^ (2 * (N - 1)) := pow_pos (by linarith) _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) B0) (inv_nonneg.2 pN.le)) p2.le

end piece_rules

end defect.projected
