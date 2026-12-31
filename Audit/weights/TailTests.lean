import Audit.weights.tail

/-!
# `weights/tail.py`: `tail_tests` (lines 341-458)

Page: `tail.md`. What is proved here and what is only stated:

* `tail_tests.table.contract` — **proved**: conclusion 1, and conclusion 2 (the same test with the row of the
  second table). It includes what `_pair_test` (lines 331-334) concludes.
* `tail_tests.constants.contract` — conclusion 4.
* `tail_tests.pointwise.Contract` — conclusion 3, proved in `TailPointwise.lean` (`pointwise.contract`).

The loops, the choice of the rows, the verdict and the step from mesh cells to points are in `TailJoin.lean` and
`TailContract.lean` (`tail_tests.contract`, the whole function).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common
open scoped Classical

namespace weights.tail.tail_tests

/-! ### The table test (lines 410-435) -/

/-- The number of one mesh cell under the minimum of `_pair_test` (lines 333-334). -/
noncomputable def pairValue (M : ArithModel) (a_s a_omega b : Float64Val) : Float64Val :=
  M.add_rn a_s (M.mul_rn float64Two (minZero (M.sub_rn a_omega b)))

/-- The minimum of a number over the list of a cell (`np.minimum.reduceat`). If the result is finite, no entry is
`-∞` or not a number, and no finite entry is below it. -/
def cellMin {Z : Type} (K : List Z) (x : Z → Float64Val) : Prog Float64Val :=
  Prog.any fun m => m.IsFin → ∀ z ∈ K, x z ≠ .nan ∧ x z ≠ .negInf ∧ ((x z).IsFin → m.val ≤ (x z).val)

/-- The five numbers of a table for one cell, one pair of classes. -/
structure Row where
  (T0 T1 T2 T3 T4 : Float64Val)

/-- The five differences of `against`. -/
structure Gaps where
  (g0 g1 g2 g3 g4 : Float64Val)

/-- Lines 415-417 for one cell `K`: `co` gives the outputs of `coefficient_bounds` on the mesh cells. -/
noncomputable def against (M : ArithModel) {Z : Type} (K : List Z) (co : Z → Coeffs) (T : Row) : Prog Gaps := do
  let m0 ← cellMin K fun z => (co z).h
  let m1 ← cellMin K fun z => (co z).margin
  let m3 ← cellMin K fun z => pairValue M (co z).a_s (co z).a_omega T.T2
  let m4 ← cellMin K fun z => (co z).Bhat
  pure ⟨M.sub_rn m0 T.T0, M.sub_rn m1 T.T1, T.T2, M.sub_rn m3 T.T3, M.sub_rn m4 T.T4⟩

/-- Finite and not below 0. -/
def Good (x : Float64Val) : Prop := x.IsFin ∧ 0 ≤ x.val

/-- The cell passes: `_finite(gap)` and no difference below 0. -/
def Passed (g : Gaps) : Prop := Good g.g0 ∧ Good g.g1 ∧ Good g.g2 ∧ Good g.g3 ∧ Good g.g4

/-- The numbers of one mesh cell that `coefficient_bounds` reads: the rows of the two classes, the class functions,
`L0^2` as held, the two mesh points; `L0` is the exact number. -/
structure Inp where
  (U0 U1 U2 U3 M0 M1 M2 M3 th_lo th_up th_d2 vp_lo vp_up vp_d2 L0sq t_lo t_up : Float64Val)
  (L0 : ℝ)

/-- The outputs of `coefficient_bounds` for one mesh cell. -/
noncomputable def coeffs (M : ArithModel) (c w0 : Float64Val) (I : Inp) : Coeffs :=
  CertificateCells.coefficient_bounds M I.U0 I.U1 I.U2 I.U3 I.M0 I.M1 I.M2 I.M3 I.th_lo I.th_up I.th_d2 I.vp_lo
    I.vp_up I.vp_d2 c w0 (sOf M I.t_lo) (sOf M I.t_up) I.L0sq

/-- The assumptions of `coefficient_bounds` for one mesh cell, and that its six outputs are finite (the range monitor
counts an overflow). -/
structure Ok (M : ArithModel) (c w0 : Float64Val) (I : Inp) : Prop where
  ht : I.t_lo.IsFin ∧ 0 ≤ I.t_lo.val ∧ I.t_lo.val ≤ 1
  htu : I.t_up.IsFin ∧ 0 ≤ I.t_up.val ∧ I.t_up.val ≤ 1
  hL : 0 < I.L0
  hq : I.L0sq.IsFin ∧ |I.L0sq.val - I.L0 ^ 2| ≤ 8 * u * I.L0 ^ 2
  hU : I.U0.IsFin ∧ I.U1.IsFin ∧ I.U2.IsFin ∧ I.U3.IsFin
  hM : I.M0.IsFin ∧ I.M1.IsFin ∧ I.M2.IsFin ∧ I.M3.IsFin
  hfun : I.th_lo.IsFin ∧ I.th_up.IsFin ∧ I.th_d2.IsFin ∧ I.vp_lo.IsFin ∧ I.vp_up.IsFin ∧ I.vp_d2.IsFin
  rows0 : 0 ≤ I.U0.val ∧ 0 ≤ I.M0.val
  quiet : CoeffQuiet M I.U0 I.M0 I.U3 I.M3 I.vp_d2 c w0 (sOf M I.t_lo) (sOf M I.t_up) I.L0sq
  fh : (coeffs M c w0 I).h.IsFin
  fmargin : (coeffs M c w0 I).margin.IsFin
  fomega : (coeffs M c w0 I).a_omega.IsFin
  fs : (coeffs M c w0 I).a_s.IsFin
  fB : (coeffs M c w0 I).B.IsFin
  fBhat : (coeffs M c w0 I).Bhat.IsFin

/-! The exact numbers that the page speaks of, with what `coefficient_bounds` assumes of them. -/

/-- `h° = th - cform`. -/
def RelH (c : Float64Val) (I : Inp) (th cform S : ℝ) : Prop :=
  I.th_lo.val ≤ th - 250 * u * S ∧ |I.th_lo.val| ≤ (1 + 20 * u) * S ∧ cform ≤ th ∧ th ≤ S ∧ 0 ≤ cform ∧
    (1 + 7 * u) * cform ≤ c.val

/-- `e° = 1 - Thp - Thm - th`. -/
def RelE (I : Inp) (th S Thp Thm : ℝ) : Prop :=
  Thp ≤ I.U0.val ∧ Thm ≤ I.M0.val ∧ th + 240 * u * S ≤ I.th_up.val ∧ 1 / 20 ≤ th ∧ th ≤ S

/-- `a_ω° = 1/4 + Ap + Am - vp`. -/
def RelOmega (I : Inp) (vp S Ap Am : ℝ) : Prop :=
  I.U1.val ≤ Ap - 49000 * u * (|I.U1.val| + 1) ∧ I.M1.val ≤ Am - 49000 * u * (|I.M1.val| + 1) ∧
    vp + 240 * u * S ≤ I.vp_up.val ∧ |I.vp_up.val| ≤ (1 + 20 * u) * S + 1 / 10 ^ 299 ∧ 0 ≤ S

/-- `a_s° = vp - D - cform w' + Cp + Cm`. -/
def RelS (c w0 : Float64Val) (I : Inp) (vp S D cform w' Cp Cm : ℝ) : Prop :=
  I.vp_lo.val ≤ vp - 250 * u * S ∧ |I.vp_lo.val| ≤ (1 + 20 * u) * S ∧ 0 ≤ S ∧ 0 ≤ D ∧
    (1 + 49 * u) * D ≤ I.th_d2.val ∧ 0 ≤ cform ∧ (1 + 7 * u) * cform ≤ c.val ∧ w' ≤ (1 + u) * w0.val ∧
    I.U2.val ≤ Cp - 69000 * u * (|I.U2.val| + 1) ∧ I.M2.val ≤ Cm - 69000 * u * (|I.M2.val| + 1)

/-- `B° = Bp + Bm - D2`. -/
def RelB (I : Inp) (Bp Bm D2 : ℝ) : Prop :=
  I.U3.val ≤ Bp - 51000 * u * (|I.U3.val| + I.L0 ^ 2) ∧ I.M3.val ≤ Bm - 51000 * u * (|I.M3.val| + I.L0 ^ 2) ∧
    0 ≤ D2 ∧ (1 + 70 * u) * D2 ≤ I.vp_d2.val

/-- The five inequalities of conclusion 1, on one mesh cell of the list. -/
structure TableBounds (c w0 : Float64Val) (I : Inp) (T : Row) : Prop where
  b0 : ∀ th cform S : ℝ, RelH c I th cform S → T.T0.val ≤ th - cform
  b1 : ∀ th S Thp Thm : ℝ, RelE I th S Thp Thm → T.T1.val ≤ 1 - Thp - Thm - th
  b2 : 0 ≤ T.T2.val
  b3 : ∀ vpU S Ap Am vpL S' D cform w' Cp Cm : ℝ, RelOmega I vpU S Ap Am → RelS c w0 I vpL S' D cform w' Cp Cm →
    T.T3.val ≤ (vpL - D - cform * w' + Cp + Cm) + 2 * min (1 / 4 + Ap + Am - vpU - T.T2.val) 0
  b4 : ∀ Bp Bm D2 : ℝ, RelB I Bp Bm D2 → ∀ s : ℝ, 1 - I.t_up.val ≤ s → s ≤ 1 - I.t_lo.val →
    T.T4.val ≤ s ^ 2 / I.L0 ^ 2 * (Bp + Bm - D2)

/-! ### Proof of the table test -/

/-- A finite rounded difference `≥ 0` of doubles comes only from an exact difference `≥ 0` (page, (N4)). -/
lemma le_of_sub_rn_nonneg (M : ArithModel) {a b : Float64Val} (h : (M.sub_rn a b).IsFin)
    (h0 : 0 ≤ (M.sub_rn a b).val) : b.val ≤ a.val := by
  have args := sub_rn_isFin_args M h
  by_contra c
  rw [not_le] at c
  obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val args.1)
  obtain ⟨m, hm⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val args.2)
  have eta := etaMin_pos
  have e : (M.sub_rn a b).val = M.rn (a.val - b.val) := sub_rn_val M h
  have le : etaMin ≤ b.val - a.val := by
    rw [hn, hm] at c ⊢
    have nm : n < m := by exact_mod_cast lt_of_mul_lt_mul_right c eta.le
    have h1 : (1 : ℤ) ≤ m - n := by omega
    have h2 : (1 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast h1
    rw [← sub_mul]
    exact le_mul_of_one_le_left eta.le h2
  have fe : IsFloat64Unbounded etaMin := by unfold etaMin; exact isFloat64Unbounded_zpow le_rfl
  have r := le_rn_of_le M fe le
  rw [e, show a.val - b.val = -(b.val - a.val) by ring, rn_neg M] at h0
  linarith

private lemma double_float {x : ℝ} (h : IsFloat64Unbounded x) : IsFloat64Unbounded (2 * x) := by
  obtain ⟨m, e, h1, h2, rfl⟩ := h
  refine ⟨m, e + 1, h1, by omega, ?_⟩
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring

/-- **What `_pair_test` concludes on one mesh cell** (page, `_pair_test`, Why). -/
lemma pair_le (M : ArithModel) {a_s a_w b : Float64Val} (ha : a_w.IsFin) (hb : b.IsFin) (b0 : 0 ≤ b.val)
    (fin : (pairValue M a_s a_w b).IsFin) {A1 A2 R : ℝ} (R0 : 0 ≤ R) (h1 : a_w.val ≤ A1 - R)
    (h2 : a_s.val + u * |a_s.val| ≤ A2 - 138000 * u) (h3 : (4 + 2 * u) * (b.val + |a_w.val|) ≤ 138000 + 2 * R / u) :
    (pairValue M a_s a_w b).val ≤ A2 + 2 * min (A1 - b.val) 0 := by
  have hu : u ≤ 1 / 1000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have up : (0 : ℝ) < u := by unfold u; positivity
  unfold pairValue at fin ⊢
  set s := M.sub_rn a_w b with hs
  have fa := add_rn_isFin_args M fin
  have fm := mul_rn_isFin_args M fa.2
  have dle : M.rn (a_w.val - b.val) ≤ omegaMax :=
    rn_le_of_le M isFloat64Unbounded_omegaMax (by linarith [(abs_le.1 (abs_val_le_omegaMax ha)).2])
  have sne : s ≠ .posInf := by
    intro c
    have e : s = roundRNVal M.rn M.rn_mem (a_w.val - b.val) := sub_rn_finite M ha hb
    rw [e] at c
    unfold roundRNVal at c
    split_ifs at c with p q <;> try cases c
    apply p
    have om : (0 : ℝ) ≤ omegaMax := (abs_nonneg _).trans (abs_val_le_omegaMax ha)
    rw [abs_le]
    exact ⟨by linarith [rn_nonneg M q.le], dle⟩
  have sfin : s.IsFin := by
    have m := fm.2
    rcases e : s with ⟨v, hv⟩ | _ | _ | _
    · simp [Float64Val.IsFin]
    · exact absurd e sne
    · rw [e] at m
      simp [minZero, Float64Val.lt, float64Zero, Float64Val.IsFin] at m
    · rw [e] at m
      simp [minZero, Float64Val.IsFin] at m
  have mz := minZero_fin sfin
  have sv : s.val = M.rn (a_w.val - b.val) := sub_rn_val M sfin
  have serr : |s.val - (a_w.val - b.val)| ≤ u * |a_w.val - b.val| := sub_rn_rel_err M sfin
  have mv : (M.mul_rn float64Two (minZero s)).val = 2 * min s.val 0 := by
    rw [mul_rn_val M fa.2, val_float64Two, mz.2]
    refine rn_of_unbounded M (double_float ?_)
    rw [← mz.2]
    exact isFloat64Unbounded_val mz.1
  have xerr := add_rn_rel_err M fin
  rw [mv] at xerr
  have x1 := (abs_le.1 xerr).2
  by_cases d0 : 0 ≤ a_w.val - b.val
  · have s0 : 0 ≤ s.val := by rw [sv]; exact rn_nonneg M d0
    have xv : (M.add_rn a_s (M.mul_rn float64Two (minZero s))).val = a_s.val := by
      rw [add_rn_val M fin, mv, min_eq_right s0, mul_zero, add_zero]
      exact rn_of_unbounded M (isFloat64Unbounded_val fa.1)
    have m0 : min (A1 - b.val) 0 = 0 := min_eq_right (by linarith)
    rw [xv, m0]
    linarith [mul_nonneg hu0 (abs_nonneg a_s.val)]
  · rw [not_le] at d0
    have s0 : s.val ≤ 0 := by rw [sv]; exact rn_le_of_le M isFloat64Unbounded_zero d0.le
    rw [min_eq_left s0] at x1
    have se := abs_le.1 serr
    rw [abs_of_neg d0] at se
    have t1 : |a_s.val + 2 * s.val| ≤ |a_s.val| + 2 * (-s.val) := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le a_s.val], by linarith [le_abs_self a_s.val]⟩
    have t2 := mul_le_mul_of_nonneg_left t1 hu0
    have sb : -s.val ≤ (1 + u) * (-(a_w.val - b.val)) := by linarith [se.1]
    have t3 := mul_le_mul_of_nonneg_left sb (show 0 ≤ 2 * u by linarith)
    set D := -(a_w.val - b.val) with hD
    have D0 : 0 ≤ D := by linarith [hD, d0]
    have x2 : (M.add_rn a_s (M.mul_rn float64Two (minZero s))).val ≤ A2 - 138000 * u - 2 * D + (4 + 2 * u) * u * D := by
      have s2 : 2 * s.val ≤ -2 * D + 2 * u * D := by
        linarith [se.2, hD]
      linarith
    by_cases c : 0 ≤ -D + R
    · have m0 : min (A1 - b.val) 0 = 0 := min_eq_right (by linarith [hD, c, h1])
      rw [m0]
      have k : (4 + 2 * u) * u ≤ 2 := by
        have := mul_le_mul (show 4 + 2 * u ≤ 5 by linarith) hu hu0 (by norm_num : (0 : ℝ) ≤ 5)
        linarith
      have := mul_le_mul_of_nonneg_right k D0
      have := mul_nonneg (show (0 : ℝ) ≤ 138000 by norm_num) hu0
      linarith
    · rw [not_le] at c
      have m0 : -D + R ≤ min (A1 - b.val) 0 := le_min (by linarith [hD, h1]) c.le
      have Dle : D ≤ b.val + |a_w.val| := by
        linarith [hD, neg_abs_le a_w.val]
      have k := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left Dle (show 0 ≤ 4 + 2 * u by linarith)).trans h3) hu0
      rw [mul_add, mul_div_cancel₀ (2 * R) up.ne'] at k
      have e2 : u * ((4 + 2 * u) * D) = (4 + 2 * u) * u * D := by ring
      linarith

private lemma abs_rel {v z : ℝ} (h : |v - z| ≤ u * |z|) : |v| ≤ 1001 / 1000 * |z| := by
  have t := abs_sub_abs_le_abs_sub v z
  have k := mul_le_mul_of_nonneg_right (show u ≤ 1 / 1000 from le_trans u_le (by norm_num)) (abs_nonneg z)
  linarith

private lemma abs_add' (x y : ℝ) : |x + y| ≤ |x| + |y| :=
  abs_le.2 ⟨by linarith [neg_abs_le x, neg_abs_le y], by linarith [le_abs_self x, le_abs_self y]⟩

private lemma abs_sub'' (x y : ℝ) : |x - y| ≤ |x| + |y| :=
  abs_le.2 ⟨by linarith [neg_abs_le x, le_abs_self y], by linarith [le_abs_self x, neg_abs_le y]⟩

/-- The size of the third output of `coefficient_bounds`. -/
private lemma omega_abs (M : ArithModel) {U1 M1 v : Float64Val}
    (f : (M.sub_rn (M.add_rn (M.add_rn (lit M (1 / 4)) U1) M1) v).IsFin) :
    |(M.sub_rn (M.add_rn (M.add_rn (lit M (1 / 4)) U1) M1) v).val|
      ≤ 1005 / 1000 * (1 / 4 + |U1.val| + |M1.val| + |v.val|) := by
  have a1 := sub_rn_isFin_args M f
  have a2 := add_rn_isFin_args M a1.1
  have b1 := abs_rel (add_rn_rel_err M a2.1)
  have b2 := abs_rel (add_rn_rel_err M a1.1)
  have b3 := abs_rel (sub_rn_rel_err M f)
  rw [(quarter_facts M).2] at b1
  have c1 := abs_add' (1 / 4) U1.val
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)] at c1
  have c2 := abs_add' (M.add_rn (lit M (1 / 4)) U1).val M1.val
  have c3 := abs_sub'' (M.add_rn (M.add_rn (lit M (1 / 4)) U1) M1).val v.val
  linarith [abs_nonneg U1.val, abs_nonneg M1.val, abs_nonneg v.val]

private lemma below (M : ArithModel) {m T : Float64Val} (g : Good (M.sub_rn m T)) :
    m.IsFin ∧ T.IsFin ∧ T.val ≤ m.val :=
  ⟨(sub_rn_isFin_args M g.1).1, (sub_rn_isFin_args M g.1).2, le_of_sub_rn_nonneg M g.1 g.2⟩

private lemma entry {Z : Type} {K : List Z} {x : Z → Float64Val} {m : Float64Val} (h : m ∈ cellMin K x)
    (mf : m.IsFin) {z : Z} (hz : z ∈ K) (xf : (x z).IsFin) : m.val ≤ (x z).val :=
  ((Prog.mem_any.1 h) mf z hz).2.2 xf

/-- The value of the pair test is finite if `a_s` is finite and the value is not NaN or minus infinity. The second
term is not positive, so the sum cannot be plus infinity. -/
private lemma pair_fin (M : ArithModel) {a_s a_omega b : Float64Val} (sf : a_s.IsFin)
    (n1 : pairValue M a_s a_omega b ≠ .nan) (n2 : pairValue M a_s a_omega b ≠ .negInf) :
    (pairValue M a_s a_omega b).IsFin := by
  have key : ∀ m : Float64Val, (m = .nan ∨ m = .negInf ∨ (m.IsFin ∧ m.val ≤ 0)) →
      M.add_rn a_s m ≠ .nan → M.add_rn a_s m ≠ .negInf → (M.add_rn a_s m).IsFin := by
    intro m hm c1 c2
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin sf
    rcases hm with rfl | rfl | ⟨mf, m0⟩
    · exact absurd ((M.add_rn_eq _ _).trans rfl) c1
    · exact absurd ((M.add_rn_eq _ _).trans rfl) c2
    · obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin mf
      have y0 : y ≤ 0 := m0
      have e : M.add_rn (.finite x hx) (.finite y hy) = roundRNVal M.rn M.rn_mem (x + y) :=
        (M.add_rn_eq _ _).trans rfl
      rw [e] at c2 ⊢
      unfold roundRNVal at c2 ⊢
      split_ifs with h1 h2
      · trivial
      · exfalso
        have le : x + y ≤ omegaMax := by
          have := le_trans (le_abs_self x) hx.2
          linarith
        refine h1 ?_
        rw [abs_of_nonneg (rn_nonneg M h2.le)]
        exact rn_le_of_le M isFloat64Unbounded_omegaMax le
      · rw [dif_neg h1, if_neg h2] at c2
        exact (c2 rfl).elim
  have md : ∀ d : Float64Val, (minZero d = .nan ∨ minZero d = .negInf ∨
      ((minZero d).IsFin ∧ (minZero d).val ≤ 0)) := by
    intro d
    unfold minZero
    split_ifs with h
    · rcases h with rfl | h
      · exact Or.inl rfl
      · cases d with
        | finite v hv => exact Or.inr (Or.inr ⟨trivial, le_of_lt h⟩)
        | posInf => exact h.elim
        | negInf => exact Or.inr (Or.inl rfl)
        | nan => exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨trivial, le_of_eq val_float64Zero⟩)
  refine key _ ?_ n1 n2
  have h2 : (float64Two : Float64Val).IsFin := trivial
  rcases md (M.sub_rn a_omega b) with e | e | ⟨f, v⟩
  · left
    rw [e]
    exact (M.mul_rn_eq _ _).trans rfl
  · right; left
    rw [e, M.mul_rn_eq]
    change (if (2 : ℝ) = 0 then Float64Val.nan else if (0 : ℝ) < 2 then Float64Val.negInf
      else Float64Val.posInf) = _
    rw [if_neg two_ne_zero, if_pos two_pos]
  · have pr : float64Two.val * (minZero (M.sub_rn a_omega b)).val ≤ 0 := by
      rw [val_float64Two]; linarith
    rw [mul_rn_finite M h2 f]
    unfold roundRNVal
    split_ifs with h1 h3
    · exact Or.inr (Or.inr ⟨trivial, rn_nonpos M pr⟩)
    · exact absurd pr (not_le.2 h3)
    · exact Or.inr (Or.inl rfl)

/-- **Conclusions 1 and 2 of `tail_tests`.** `K` is the list of the mesh cells of one cell, `T` its row in the table
(or in the second table). The last assumption on `T` is the data check `T2 ≤ 80000`; `margin0` is the test
`thetahat_margin ≥ 0`. -/
theorem table.contract (M : ArithModel) (c w0 : Float64Val) (hc : c.IsFin ∧ 0 ≤ c.val) (hw : w0.IsFin ∧ 0 ≤ w0.val)
    {Z : Type} (K : List Z) (I : Z → Inp) (T : Row) (ok : ∀ z ∈ K, Ok M c w0 (I z))
    (margin0 : ∀ z ∈ K, 0 ≤ (coeffs M c w0 (I z)).margin.val) (limit : T.T2.val ≤ 80000) (g : Gaps)
    (hg : g ∈ against M K (fun z => coeffs M c w0 (I z)) T) (passed : Passed g) :
    ∀ z ∈ K, TableBounds c w0 (I z) T := by
  intro z hz
  obtain ⟨m0, h0, hg⟩ := Prog.mem_bind.1 hg
  obtain ⟨m1, h1, hg'⟩ := Prog.mem_bind.1 hg
  obtain ⟨m3, h3, hg''⟩ := Prog.mem_bind.1 hg'
  obtain ⟨m4, h4, hg3⟩ := Prog.mem_bind.1 hg''
  have eg := Prog.mem_pure.1 hg3
  rw [eg] at passed
  obtain ⟨p0, p1, p2, p3, p4⟩ := passed
  have O := ok z hz
  obtain ⟨C1, C2, C3, C4, _, C6⟩ := CertificateCells.coefficient_bounds.contract M (U0 := (I z).U0)
    (U1 := (I z).U1) (U2 := (I z).U2) (U3 := (I z).U3) (M0 := (I z).M0) (M1 := (I z).M1) (M2 := (I z).M2)
    (M3 := (I z).M3) (th_lo := (I z).th_lo) (th_up := (I z).th_up) (th_d2 := (I z).th_d2) (vp_lo := (I z).vp_lo)
    (vp_up := (I z).vp_up) (vp_d2 := (I z).vp_d2) (c := c) (w0 := w0) (L0sq := (I z).L0sq) (t_lo := (I z).t_lo)
    (t_up := (I z).t_up) (L0 := (I z).L0) O.ht O.htu O.hL O.hq O.hU O.hM O.hfun hc hw O.rows0 O.quiet
  refine ⟨?_, ?_, p2.2, ?_, ?_⟩
  · intro th cform S r
    have a := below M p0
    have e := entry h0 a.1 hz O.fh
    exact a.2.2.trans (e.trans (C1 O.fh th cform S r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2))
  · intro th S Thp Thm r
    have a := below M p1
    have e := entry h1 a.1 hz O.fmargin
    exact a.2.2.trans (e.trans (C2 O.fmargin (margin0 z hz) th S Thp Thm r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2))
  · intro vpU S Ap Am vpL S' D cform w' Cp Cm ro rs
    have a := below M p3
    have cm := (Prog.mem_any.1 h3) a.1 z hz
    have pz := pair_fin M (ok z hz).fs cm.1 cm.2.1
    have e := entry h3 a.1 hz pz
    refine a.2.2.trans (e.trans ?_)
    obtain ⟨o1, o2, o3, o4, o5⟩ := ro
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := rs
    have c3 := C3 O.fomega vpU S Ap Am o1 o2 o3 o4 o5
    have c4 := C4 O.fs vpL S' D cform w' Cp Cm s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
    have hu0 := u_nonneg
    have up : (0 : ℝ) < u := by unfold u; positivity
    have aw : |(coeffs M c w0 (I z)).a_omega.val|
        ≤ 1005 / 1000 * (1 / 4 + |(I z).U1.val| + |(I z).M1.val| + |(I z).vp_up.val|) := omega_abs M O.fomega
    have R0 : 0 ≤ 48900 * u * (2 + |(I z).U1.val| + |(I z).M1.val|) + 230 * u * S := by
      have n : 0 ≤ 2 + |(I z).U1.val| + |(I z).M1.val| := by
        linarith [abs_nonneg (I z).U1.val, abs_nonneg (I z).M1.val]
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0) n) (mul_nonneg (mul_nonneg (by norm_num) hu0) o5)
    refine pair_le M O.fomega p2.1 p2.2 pz R0 c3 c4 ?_
    have eR : 2 * (48900 * u * (2 + |(I z).U1.val| + |(I z).M1.val|) + 230 * u * S) / u
        = 97800 * (2 + |(I z).U1.val| + |(I z).M1.val|) + 460 * S := by
      rw [div_eq_iff up.ne']
      ring
    rw [eR]
    have vb : |(I z).vp_up.val| ≤ 1001 / 1000 * S + 1 / 10 ^ 299 := by
      have := mul_le_mul_of_nonneg_right (show 1 + 20 * u ≤ 1001 / 1000 by linarith) o5
      linarith
    have aw' : |(coeffs M c w0 (I z)).a_omega.val|
        ≤ 1005 / 1000 * (1 / 4 + |(I z).U1.val| + |(I z).M1.val| + (1001 / 1000 * S + 1 / 10 ^ 299)) := by
      linarith
    have k := mul_le_mul (show 4 + 2 * u ≤ 401 / 100 by linarith) (add_le_add limit aw')
      (add_nonneg p2.2 (abs_nonneg _)) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    refine k.trans ?_
    have e1 : (1 : ℝ) / 10 ^ 299 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    linarith [abs_nonneg (I z).U1.val, abs_nonneg (I z).M1.val]
  · intro Bp Bm D2 r s sl su
    have a := below M p4
    have e := entry h4 a.1 hz O.fBhat
    exact a.2.2.trans (e.trans (C6 O.fBhat Bp Bm D2 r.1 r.2.1 r.2.2.1 r.2.2.2 s sl su))

/-! ### The constants of `summary` (lines 436-443), conclusion 4 -/

/-- What one mesh cell gives to the constants, for the two sides (`true`: `+`). `two` is the whole number
`2 (L+1)` as a double. -/
structure CCell where
  (t_lo t_up : Float64Val)
  (eps mu : Bool → _root_.MidRad .real)
  (G sup msup : Bool → Float64Val)

structure CGlobal where
  (L0 two Omega1 : Float64Val)

noncomputable def epsE (M : ArithModel) (z : CCell) (j : Bool) : FE :=
  .mul (.f (sOf M z.t_lo)) (.mul (.f (weights.functions.real_upper M (z.eps j))) (.f (z.sup j)))

noncomputable def gradE (M : ArithModel) (C : CGlobal) (z : CCell) (j : Bool) : FE :=
  .div (.mul (.mul (.f (sOf M z.t_lo)) (.f (sOf M z.t_lo))) (.mul (.f (z.G j)) (.f (z.sup j)))) (.f C.L0)

noncomputable def muE (M : ArithModel) (C : CGlobal) (z : CCell) (j : Bool) : FE :=
  .div (.mul (.mul (.f (sOf M z.t_lo)) (.f (sOf M z.t_lo)))
    (.mul (.f (weights.functions.real_upper M (z.mu j))) (.f (z.msup j)))) (.mul (.f C.two) (.f C.Omega1))

/-- `sum(… for js in sides)`: from 0, the two sides in turn. -/
noncomputable def sidesE (f : Bool → FE) : FE := .add (.add (.f float64Zero) (f true)) (f false)

/-- `.max()` over the mesh cells. -/
def cellMax {Z : Type} (x : Z → Float64Val) : Prog Float64Val :=
  Prog.any fun m => m.IsFin → ∀ z, (x z).IsFin → (x z).val ≤ m.val

/-- Lines 437-443: `sup_epsilon`, `sup_grad_epsilon`, `kappa_bound`. -/
noncomputable def constants (M : ArithModel) (C : CGlobal) {Z : Type} (cells : Z → CCell) :
    Prog (Float64Val × Float64Val × Float64Val) := do
  let a ← cellMax fun z => (sidesE (epsE M (cells z))).ev M
  let b ← cellMax fun z => (sidesE (gradE M C (cells z))).ev M
  let c ← cellMax fun z => (sidesE (muE M C (cells z))).ev M
  pure (M.mul_rn a (NSOrbit.Rnd5a.margin M), M.mul_rn b (NSOrbit.Rnd5a.margin M),
    M.mul_rn c (NSOrbit.Rnd5a.margin M))

/-- The numbers of a cell are finite and not negative, and the range monitor counted nothing on it. -/
structure CellOk (M : ArithModel) (C : CGlobal) (z : CCell) : Prop where
  t : z.t_lo.IsFin ∧ 0 ≤ z.t_lo.val ∧ z.t_lo.val ≤ 1
  eps : ∀ j, Good (weights.functions.real_upper M (z.eps j))
  mu : ∀ j, Good (weights.functions.real_upper M (z.mu j))
  G : ∀ j, Good (z.G j)
  sup : ∀ j, Good (z.sup j)
  msup : ∀ j, Good (z.msup j)
  k1 : (sidesE (epsE M z)).Kept M ∧ ((sidesE (epsE M z)).ev M).IsFin
  k2 : (sidesE (gradE M C z)).Kept M ∧ ((sidesE (gradE M C z)).ev M).IsFin
  k3 : (sidesE (muE M C z)).Kept M ∧ ((sidesE (muE M C z)).ev M).IsFin

/-- The product with `MARGIN` pays `k ≤ 100` roundings. -/
private lemma raised (M : ArithModel) {k : ℕ} {X : ℝ} {m : Float64Val} (hk : k ≤ 100) (X0 : 0 ≤ X)
    (h : X * (1 - u) ^ k ≤ m.val) (kept : (FE.mul (.f m) (.f (NSOrbit.Rnd5a.margin M))).Kept M)
    (fin : (M.mul_rn m (NSOrbit.Rnd5a.margin M)).IsFin) :
    X ≤ (M.mul_rn m (NSOrbit.Rnd5a.margin M)).val := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have mg := margin_facts M
  have m0 : 0 ≤ m.val := (mul_nonneg X0 (q_pos k).le).trans h
  have g0 : 0 ≤ (NSOrbit.Rnd5a.margin M).val := le_trans (by linarith) mg.2.1
  have g := (Gd.exact (M := M) (x := m) m0).mul (Gd.exact (M := M) (x := NSOrbit.Rnd5a.margin M) g0)
  have w := (g.2 kept fin).1
  rw [show (0 + 0 + 1 : ℕ) = 1 from rfl, pow_one] at w
  change (1 - u) * (m.val * (NSOrbit.Rnd5a.margin M).val) ≤ (M.mul_rn m (NSOrbit.Rnd5a.margin M)).val at w
  have b : 1 - 100 * u ≤ (1 - u) ^ k := by
    have h1 : 1 - (100 : ℕ) * u ≤ (1 - u) ^ 100 := q_bernoulli 100
    exact le_trans (by simpa using h1) (q_anti hk)
  have p : 1 ≤ (1 - u) * (1 - 100 * u) * (1 + 90060 * u) := by
    have e : (1 - u) * (1 - 100 * u) * (1 + 90060 * u)
        = 1 + 89959 * u - 9095960 * (u * u) + 9006000 * (u * u * u) := by ring
    have uu : u * u ≤ u * (1 / 100000000) := mul_le_mul_of_nonneg_left hu hu0
    have u3 : 0 ≤ u * u * u := mul_nonneg (mul_nonneg hu0 hu0) hu0
    linarith
  have c1 : X ≤ X * ((1 - u) * (1 - 100 * u) * (1 + 90060 * u)) := le_mul_of_one_le_right X0 p
  have c2 : X * (1 - 100 * u) ≤ m.val := (mul_le_mul_of_nonneg_left b X0).trans h
  have c3 := mul_le_mul c2 mg.2.1 (by linarith) m0
  have c4 := mul_le_mul_of_nonneg_left c3 (show 0 ≤ 1 - u by linarith)
  refine c1.trans (le_trans ?_ (c4.trans w))
  exact le_of_eq (by ring)

/-- Two sides: if each term of the expression is `Xj` within `k` roundings, and `Yj (1-u)^p ≤ Xj`, then the raised
maximum is not below `Y true + Y false`. -/
private lemma sides_le (M : ArithModel) {k p : ℕ} (hk : k + 2 + p ≤ 100) (f : Bool → FE) (X Y : Bool → ℝ)
    (g : ∀ j, Gd M k (X j) (f j)) (Y0 : ∀ j, 0 ≤ Y j) (low : ∀ j, Y j * (1 - u) ^ p ≤ X j)
    (kept : (sidesE f).Kept M) (fin : ((sidesE f).ev M).IsFin) {m : Float64Val}
    (le : ((sidesE f).ev M).val ≤ m.val) (kept' : (FE.mul (.f m) (.f (NSOrbit.Rnd5a.margin M))).Kept M)
    (fin' : (M.mul_rn m (NSOrbit.Rnd5a.margin M)).IsFin) :
    Y true + Y false ≤ (M.mul_rn m (NSOrbit.Rnd5a.margin M)).val := by
  have z0 : (0 : ℝ) ≤ float64Zero.val := by simp [float64Zero, Float64Val.val]
  have zv : float64Zero.val = 0 := by simp [float64Zero, Float64Val.val]
  have s := ((Gd.exact (M := M) (x := float64Zero) z0).add (g true)).add (g false)
  have w := (s.2 kept fin).1
  have kk : max (max 0 k + 1) k + 1 = k + 2 := by omega
  rw [kk, zv, zero_add, mul_comm] at w
  refine raised M (k := k + 2 + p) hk (add_nonneg (Y0 true) (Y0 false)) ?_ kept' fin'
  have t : (Y true + Y false) * (1 - u) ^ p ≤ X true + X false := by
    rw [add_mul]; exact add_le_add (low true) (low false)
  have e : (Y true + Y false) * (1 - u) ^ (k + 2 + p)
      = ((Y true + Y false) * (1 - u) ^ p) * (1 - u) ^ (k + 2) := by
    rw [pow_add]; ring
  rw [e]
  exact (mul_le_mul_of_nonneg_right t (q_pos (k + 2)).le).trans (w.trans le)

/-- **Conclusion 4 of `tail_tests`**, at every mesh cell and every `s` of the cell. `ε`, `gε`, `μ` are the two
functions and the gradient at a point, below the upper numbers times the supports; `Ω ≥ Omega1`. -/
theorem constants.contract (M : ArithModel) (C : CGlobal) {Z : Type} (cells : Z → CCell) (ok : ∀ z, CellOk M C (cells z))
    (hL : C.L0.IsFin ∧ 0 < C.L0.val) (htwo : C.two.IsFin ∧ 0 < C.two.val) (hO : C.Omega1.IsFin ∧ 0 < C.Omega1.val)
    (den : (M.mul_rn C.two C.Omega1).IsFin) (r : Float64Val × Float64Val × Float64Val) (hr : r ∈ constants M C cells)
    (z : Z) (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1 - (cells z).t_lo.val) :
    (r.1.IsFin → (∀ a, r.1 = M.mul_rn a (NSOrbit.Rnd5a.margin M) →
        (FE.mul (.f a) (.f (NSOrbit.Rnd5a.margin M))).Kept M) → ∀ ε : Bool → ℝ,
      (∀ j, 0 ≤ ε j ∧ ε j ≤ (weights.functions.real_upper M ((cells z).eps j)).val * ((cells z).sup j).val) →
      s * ε true + s * ε false ≤ r.1.val) ∧
    (r.2.1.IsFin → (∀ a, r.2.1 = M.mul_rn a (NSOrbit.Rnd5a.margin M) →
        (FE.mul (.f a) (.f (NSOrbit.Rnd5a.margin M))).Kept M) → ∀ gε : Bool → ℝ,
      (∀ j, 0 ≤ gε j ∧ gε j ≤ s ^ 2 * (((cells z).G j).val * ((cells z).sup j).val) / C.L0.val) →
      gε true + gε false ≤ r.2.1.val) ∧
    (r.2.2.IsFin → (∀ a, r.2.2 = M.mul_rn a (NSOrbit.Rnd5a.margin M) →
        (FE.mul (.f a) (.f (NSOrbit.Rnd5a.margin M))).Kept M) → ∀ Ω : ℝ, C.Omega1.val ≤ Ω → ∀ μ : Bool → ℝ,
      (∀ j, 0 ≤ μ j ∧ μ j ≤ (weights.functions.real_upper M ((cells z).mu j)).val * ((cells z).msup j).val) →
      (s ^ 2 * μ true + s ^ 2 * μ false) / (C.two.val * Ω) ≤ r.2.2.val) := by
  obtain ⟨a, ha, hr1⟩ := Prog.mem_bind.1 hr
  obtain ⟨b, hb, hr2⟩ := Prog.mem_bind.1 hr1
  obtain ⟨c, hc, hr3⟩ := Prog.mem_bind.1 hr2
  have er := Prog.mem_pure.1 hr3
  have O := ok z
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have sf := sOf_facts M O.t.1 O.t.2.1 O.t.2.2
  have S0 : 0 ≤ 1 - (cells z).t_lo.val := by linarith [O.t.2.2]
  have sw : (1 - (cells z).t_lo.val) * (1 - u) ≤ (sOf M (cells z).t_lo).val := by
    have := sf.2.1.1
    rw [pow_one] at this
    linarith
  have q1 : (0 : ℝ) ≤ 1 - u := by linarith
  have sw2 : (1 - (cells z).t_lo.val) ^ 2 * (1 - u) ^ 2
      ≤ (sOf M (cells z).t_lo).val * (sOf M (cells z).t_lo).val := by
    have h := mul_le_mul sw sw (mul_nonneg S0 q1) sf.2.2.1
    refine le_trans (le_of_eq ?_) h
    ring
  refine ⟨fun fin kept ε hε => ?_, fun fin kept gε hg => ?_, fun fin kept Ω hΩ μ hμ => ?_⟩
  · have e1 : r.1 = M.mul_rn a (NSOrbit.Rnd5a.margin M) := by rw [er]
    have fin' : (M.mul_rn a (NSOrbit.Rnd5a.margin M)).IsFin := by rw [← e1]; exact fin
    have af := (mul_rn_isFin_args M fin').1
    have le := (Prog.mem_any.1 ha) af z O.k1.2
    have main := sides_le M (k := 2) (p := 1) (by omega) (epsE M (cells z))
      (fun j => (sOf M (cells z).t_lo).val *
        ((weights.functions.real_upper M ((cells z).eps j)).val * ((cells z).sup j).val))
      (fun j => (1 - (cells z).t_lo.val) *
        ((weights.functions.real_upper M ((cells z).eps j)).val * ((cells z).sup j).val))
      (fun j => (Gd.exact sf.2.2.1).mul ((Gd.exact (O.eps j).2).mul (Gd.exact (O.sup j).2)))
      (fun j => mul_nonneg S0 (mul_nonneg (O.eps j).2 (O.sup j).2))
      (fun j => by
        have h := mul_le_mul_of_nonneg_right sw (mul_nonneg (O.eps j).2 (O.sup j).2)
        rw [pow_one]
        refine le_trans (le_of_eq ?_) h
        ring)
      O.k1.1 O.k1.2 le (kept a e1) fin'
    rw [e1]
    refine le_trans (add_le_add ?_ ?_) main
    · exact mul_le_mul s1 (hε true).2 (hε true).1 S0
    · exact mul_le_mul s1 (hε false).2 (hε false).1 S0
  · have e1 : r.2.1 = M.mul_rn b (NSOrbit.Rnd5a.margin M) := by rw [er]
    have fin' : (M.mul_rn b (NSOrbit.Rnd5a.margin M)).IsFin := by rw [← e1]; exact fin
    have bf := (mul_rn_isFin_args M fin').1
    have le := (Prog.mem_any.1 hb) bf z O.k2.2
    have main := sides_le M (k := 4) (p := 2) (by omega) (gradE M C (cells z))
      (fun j => (sOf M (cells z).t_lo).val * (sOf M (cells z).t_lo).val *
        (((cells z).G j).val * ((cells z).sup j).val) / C.L0.val)
      (fun j => (1 - (cells z).t_lo.val) ^ 2 * (((cells z).G j).val * ((cells z).sup j).val) / C.L0.val)
      (fun j => (((Gd.exact sf.2.2.1).mul (Gd.exact sf.2.2.1)).mul
        ((Gd.exact (O.G j).2).mul (Gd.exact (O.sup j).2))).div (Gd.exact hL.2.le) hL.2 hL.1)
      (fun j => div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (O.G j).2 (O.sup j).2)) hL.2.le)
      (fun j => by
        have h := mul_le_mul_of_nonneg_right sw2 (mul_nonneg (O.G j).2 (O.sup j).2)
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) h) hL.2.le
        ring)
      O.k2.1 O.k2.2 le (kept b e1) fin'
    rw [e1]
    refine le_trans (add_le_add ?_ ?_) main
    all_goals
      refine le_trans (hg _).2 (div_le_div_of_nonneg_right ?_ hL.2.le)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 s1 2) (mul_nonneg (O.G _).2 (O.sup _).2)
  · have e1 : r.2.2 = M.mul_rn c (NSOrbit.Rnd5a.margin M) := by rw [er]
    have fin' : (M.mul_rn c (NSOrbit.Rnd5a.margin M)).IsFin := by rw [← e1]; exact fin
    have cf := (mul_rn_isFin_args M fin').1
    have le := (Prog.mem_any.1 hc) cf z O.k3.2
    have D0 : 0 < C.two.val * C.Omega1.val := mul_pos htwo.2 hO.2
    have main := sides_le M (k := 5) (p := 2) (by omega) (muE M C (cells z))
      (fun j => (sOf M (cells z).t_lo).val * (sOf M (cells z).t_lo).val *
        ((weights.functions.real_upper M ((cells z).mu j)).val * ((cells z).msup j).val) /
        (C.two.val * C.Omega1.val))
      (fun j => (1 - (cells z).t_lo.val) ^ 2 *
        ((weights.functions.real_upper M ((cells z).mu j)).val * ((cells z).msup j).val) /
        (C.two.val * C.Omega1.val))
      (fun j => (((Gd.exact sf.2.2.1).mul (Gd.exact sf.2.2.1)).mul
        ((Gd.exact (O.mu j).2).mul (Gd.exact (O.msup j).2))).div
          ((Gd.exact htwo.2.le).mul (Gd.exact hO.2.le)) D0 den)
      (fun j => div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (O.mu j).2 (O.msup j).2)) D0.le)
      (fun j => by
        have h := mul_le_mul_of_nonneg_right sw2 (mul_nonneg (O.mu j).2 (O.msup j).2)
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) h) D0.le
        ring)
      O.k3.1 O.k3.2 le (kept c e1) fin'
    rw [e1]
    refine le_trans ?_ main
    rw [← add_div]
    have num : ∀ j, s ^ 2 * μ j ≤ (1 - (cells z).t_lo.val) ^ 2 *
        ((weights.functions.real_upper M ((cells z).mu j)).val * ((cells z).msup j).val) := fun j =>
      mul_le_mul (pow_le_pow_left₀ s0 s1 2) (hμ j).2 (hμ j).1 (sq_nonneg _)
    refine div_le_div₀ ?_ (add_le_add (num true) (num false)) D0 (mul_le_mul_of_nonneg_left hΩ htwo.2.le)
    exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (O.mu true).2 (O.msup true).2))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (O.mu false).2 (O.msup false).2))

/-! ### The pointwise test (lines 372-409), conclusion 3: the statement -/

/-- What the test reads besides `Inp`, for one mesh cell and `v = L+1`: `k` is `k_min m`, `kappa` the constant of
line 21, `Lf` the double `L0`. -/
structure PIn where
  (Q_up lam_sup Pn P0 g H Lf ch0 ch1 ch2 ell_hi ell_lo Omega1 kappa : Float64Val)
  (k v_l : ℕ)

/-- The expressions of one share. -/
structure Exprs where
  (A_pt A_share B_share low cross quot : FE)

/-- Lines 372-401. -/
noncomputable def exprs (M : ArithModel) (c w0 : Float64Val) (I : Inp) (P : PIn) (share : Float64Val) : Exprs :=
  let o := coeffs M c w0 I
  let s_up := sOf M I.t_lo
  let s_lo := sOf M I.t_up
  let first : Bool := decide (I.t_lo.val = 0)
  let inv_t := if I.t_lo.val = 0 then float64Zero else invT M I.t_lo
  let tq : FE := .mul (.mul (.f I.t_up) (.f P.Q_up)) (.mul (.f I.t_up) (.f P.Q_up))
  let gain1 : FE := .div (.f (lit M (((P.k - 1 : ℕ) : ℝ) ^ 2))) tq
  let gain2 : FE := .div (.f (lit M (((P.k - 2 : ℕ) : ℝ) ^ 2))) tq
  let slo2 : FE := .mul (.f s_lo) (.f s_lo)
  let lam := TailEnclosures.area M s_up P.lam_sup P.Lf
  let term : FE := .div (.mul (.mul (.f (max0 o.margin)) gain1) slo2) (.f I.L0sq)
  let A_omega : FE := .sub (.add (.sub (.f o.a_omega) (.f lam)) term) (.f P.ch0)
  let theta : FE := .div (.mul (.mul (.f (max0 o.h)) gain2) slo2) (.f I.L0sq)
  let grad_p : FE := if I.t_lo.val = 0 then .div (.f P.g) (.f s_lo)
    else .div (.mul (.mul (.mul (.f s_up) (.f s_up)) (.f P.Pn)) (.f inv_t)) (.f I.L0sq)
  let gp_scaled := scaledE first P.g s_up s_lo P.Pn inv_t I.L0sq
  let half : FE := .mul (.f (lit M (1 / 2))) (.f P.kappa)
  let inner : FE := .mul (.mul half grad_p) (.f P.ell_hi)
  let outer : FE := .div (.mul (.mul half (.f s_up)) gp_scaled) (.f P.ell_lo)
  let far := certificate_cells.far M s_lo P.Lf P.H
  let charge_v : FE := if 0 < P.ch2.val then .div (.mul (.f P.ch2) (.f I.L0sq)) (.mul (.f far) (.f far))
    else .f float64Zero
  let A_pt : FE := .add (.add (.sub (.sub (.f o.a_s) inner) (.f P.ch1)) (.mul (.f float64Two) (.min0 A_omega))) theta
  let B_pt : FE := .sub (.sub (.f o.B) outer) charge_v
  let beta0 : FE := .mul (.f share) (.f (max0 (A_pt.ev M)))
  let total_A : FE := .add (.add (.add (.add (.add (.abs (.f o.a_s)) inner) (.f P.ch1))
    (.mul (.f float64Two) (.add (.add (.add (.abs (.f o.a_omega)) (.f lam)) term) (.f P.ch0)))) theta) beta0
  let total_B : FE := .add (.add (.add (.abs (.f o.B)) outer) charge_v) (.mul beta0 gain1)
  let c11 : FE := .f (lit M (1 / 10 ^ 11))
  let c13 : FE := .f (lit M (1 / 10 ^ 13))
  let A_share : FE := .sub (.sub (.sub A_pt beta0)
    (.mul c11 (.add (.add (.abs (.f o.a_s)) (.abs (.f o.a_omega))) (.f float64One)))) (.mul c13 total_A)
  let B_share : FE := .sub (.sub (.add B_pt (.mul beta0 gain1))
    (.mul c11 (.add (.abs (.f o.B)) (.mul (.mul (.f I.L0sq) (.f (lit M (P.v_l : ℝ)))) (.f P.Omega1)))))
    (.mul c13 total_B)
  let w : FE := .div (.mul (.mul (.mul (.f s_up) (.f s_up)) (.f P.P0)) (.f inv_t)) (.f P.Lf)
  let cross : FE := .mul (.mul (.f P.kappa) (.f P.kappa))
    (if I.t_lo.val = 0 then .div (.mul (.mul (.f P.g) (.f P.g)) (.f I.L0sq)) slo2 else .mul w w)
  let quot : FE := .sub (.div (.mul (.mul (.f (lit M 4)) A_share) B_share)
    (.add (.mul cross (.f (NSOrbit.Rnd5a.margin M))) (.f (lit M (1 / 10 ^ 300))))) (.f float64One)
  ⟨A_pt, A_share, B_share, .div B_share (.f I.L0sq), cross, quot⟩

/-- Lines 400-401: the number of one share. -/
noncomputable def cand (M : ArithModel) (e : Exprs) : Float64Val :=
  let A := e.A_share.ev M
  let B := e.B_share.ev M
  if float64Zero.le A ∧ float64Zero.le B then
    (if e.quot.ev M = .nan ∨ (e.quot.ev M).lt (lit M 9) then e.quot.ev M else lit M 9)
  else M.sub_rn (if A = .nan ∨ A.lt (e.low.ev M) then A else e.low.ev M) float64One

/-- The mesh cell passes the pointwise test: `e ≥ 0` and the number of one share is `≥ 0`; all numbers are finite
and the range monitor counted nothing. The last condition, the quotient is finite, is the part of "the range monitor
counted no overflow" that the proof needs; without it the statement is false (`TailPointwise.lean`). -/
def PointPassed (M : ArithModel) (c w0 : Float64Val) (I : Inp) (P : PIn) : Prop :=
  0 ≤ (coeffs M c w0 I).margin.val ∧
  ∃ share : Float64Val, share.IsFin ∧ share.val ∈ ({0, 1 / 8, 1 / 4, 1 / 2, 3 / 4} : Set ℝ) ∧
    (P.k < 2 → share.val = 0) ∧
    let e := exprs M c w0 I P share
    e.A_pt.Kept M ∧ e.A_share.Kept M ∧ e.B_share.Kept M ∧ e.low.Kept M ∧ e.cross.Kept M ∧ e.quot.Kept M ∧
    (e.A_share.ev M).IsFin ∧ (e.B_share.ev M).IsFin ∧ (e.cross.ev M).IsFin ∧ (cand M e).IsFin ∧
      0 ≤ (cand M e).val ∧ (e.quot.ev M).IsFin

/-- What the page assumes of the numbers of `PIn`. -/
structure PData (I : Inp) (P : PIn) : Prop where
  kappa : P.kappa.IsFin ∧ Real.sqrt (7 / 2) ≤ P.kappa.val
  Q_up : Good P.Q_up
  lam : Good P.lam_sup
  Pn : Good P.Pn
  P0 : Good P.P0
  g : Good P.g
  H : Good P.H
  Lf : P.Lf.IsFin ∧ P.Lf.val = I.L0
  ch : Good P.ch0 ∧ Good P.ch1 ∧ Good P.ch2
  ell : Good P.ell_hi ∧ P.ell_lo.IsFin ∧ 0 < P.ell_lo.val
  Omega1 : Good P.Omega1
  mesh : I.t_lo.val ≤ I.t_up.val ∧ I.t_lo.val < 1

/-- The inequalities of conclusion 3 at one mesh cell for one `σ`: for all points of the cell, all cells `K` that meet
it (their `ℓ` and charges are below the numbers of `PIn`; outside the square `ℓ = cex/s` and the charges are 0) and all
`k ≥ k_0`. On the axis (`Q = 0`, or `t = 0`) it is stated for `k ≤ 1`, where both gains are 0. For `k ≥ 2` the page
reads a gain there as `+∞`; that case is not stated. -/
def PointBoundAt (c w0 : Float64Val) (I : Inp) (P : PIn) (σ : ℝ) : Prop :=
  ∀ (t Q lam gp g0 ell ch0 ch1 ch2 : ℝ) (k : ℕ), I.t_lo.val ≤ t → t ≤ I.t_up.val → 0 ≤ t → t < 1 →
    0 ≤ Q → Q ≤ P.Q_up.val → ((0 < t ∧ 0 < Q) ∨ k ≤ 1) → P.k ≤ k → lam ≤ (1 - t) ^ 2 * P.lam_sup.val / I.L0 → 0 ≤ gp → 0 ≤ g0 →
    (I.t_lo.val ≠ 0 → gp ≤ (1 - t) ^ 3 * P.Pn.val / (I.L0 ^ 2 * t)) → (I.t_lo.val = 0 → gp ≤ P.g.val) →
    (I.t_lo.val ≠ 0 → g0 ≤ (1 - t) ^ 3 * P.P0.val / (I.L0 ^ 2 * t)) → (I.t_lo.val = 0 → g0 ≤ P.g.val) →
    0 < ell → P.ell_lo.val ≤ ell * (1 - t) → ell * (1 - t) ≤ P.ell_hi.val →
    0 ≤ ch0 → ch0 ≤ P.ch0.val → 0 ≤ ch1 → ch1 ≤ P.ch1.val → 0 ≤ ch2 → ch2 ≤ P.ch2.val →
    (ch2 = 0 ∨ I.L0 / (3 / 2 * P.H.val + I.L0) ≤ 1 - t) →
    ∀ th cform S th' S' Thp Thm vpU SU Ap Am vpL SL D cf w' Cp Cm Bp Bm D2 : ℝ,
    RelH c I th cform S → RelE I th' S' Thp Thm → RelOmega I vpU SU Ap Am → RelS c w0 I vpL SL D cf w' Cp Cm →
    RelB I Bp Bm D2 →
    let s := 1 - t
    let r := I.L0 * t / s
    let k1 : ℝ := ((k - 1 : ℕ) : ℝ) ^ 2
    let k2 : ℝ := ((k - 2 : ℕ) : ℝ) ^ 2
    let A := (vpL - D - cf * w' + Cp + Cm) - 1 / 2 * Real.sqrt (7 / 2) * gp * ell - ch1
      + 2 * min (1 / 4 + Ap + Am - vpU - lam - ch0 + (1 - Thp - Thm - th') * k1 / (r * Q) ^ 2) 0
      + max (th - cform) 0 * k2 / (r * Q) ^ 2
    let B := (Bp + Bm - D2) - 1 / 2 * Real.sqrt (7 / 2) * (I.L0 ^ 2 / s ^ 2) * gp / ell - I.L0 ^ 2 / s ^ 2 * ch2
    σ ≤ A ∧ 0 ≤ B + σ * k1 / (t * Q) ^ 2 ∧
      7 / 2 * (I.L0 / s) ^ 2 * g0 ^ 2 ≤ 4 * (A - σ) * (B + σ * k1 / (t * Q) ^ 2)

/-- Conclusion 3 at one mesh cell: one `σ` for all its points, all cells `K` there and the outside, all `k`. -/
def PointBound (c w0 : Float64Val) (I : Inp) (P : PIn) : Prop := ∃ σ : ℝ, 0 ≤ σ ∧ PointBoundAt c w0 I P σ

/-- Conclusion 3 of `tail_tests`. Proved in `TailPointwise.lean`. -/
def pointwise.Contract : Prop :=
  ∀ (M : ArithModel) (c w0 : Float64Val), c.IsFin ∧ 0 ≤ c.val → w0.IsFin ∧ 0 ≤ w0.val → ∀ (I : Inp) (P : PIn),
    Ok M c w0 I → PData I P → PointPassed M c w0 I P → PointBound c w0 I P

/-! ### The assumptions of the table test hold together -/

private lemma rr (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    (roundRNVal M.rn M.rn_mem x).IsFin ∧ (roundRNVal M.rn M.rn_mem x).val = x := by
  have e := rn_of_unbounded M hx.1
  have f : (roundRNVal M.rn M.rn_mem x).IsFin := (roundRNVal_isFin_iff M).2 (by rw [e]; exact hx.2)
  exact ⟨f, by rw [roundRNVal_val M f, e]⟩

private def Has (a : Float64Val) (x : ℝ) : Prop := a.IsFin ∧ a.val = x

private lemma xadd (M : ArithModel) {a b : Float64Val} {x y r : ℝ} (ha : Has a x) (hb : Has b y) (e : x + y = r)
    (hr : IsFloat64 r) : Has (M.add_rn a b) r := by
  unfold Has
  rw [add_rn_finite M ha.1 hb.1, ha.2, hb.2, e]; exact rr M hr

private lemma xsub (M : ArithModel) {a b : Float64Val} {x y r : ℝ} (ha : Has a x) (hb : Has b y) (e : x - y = r)
    (hr : IsFloat64 r) : Has (M.sub_rn a b) r := by
  unfold Has
  rw [sub_rn_finite M ha.1 hb.1, ha.2, hb.2, e]; exact rr M hr

private lemma xmul (M : ArithModel) {a b : Float64Val} {x y r : ℝ} (ha : Has a x) (hb : Has b y) (e : x * y = r)
    (hr : IsFloat64 r) : Has (M.mul_rn a b) r := by
  unfold Has
  rw [mul_rn_finite M ha.1 hb.1, ha.2, hb.2, e]; exact rr M hr

private lemma quiet0 {x : ℝ} {r : Float64Val} (h : x = 0) : Monitor.small x r = false :=
  (Monitor.small_eq_false _ _).2 fun _ _ => h

/-- One mesh cell with rows and class functions 0, the mesh points 0, `L0 = 1`; the row of the table 0. All the
assumptions of `table.contract` hold, and the cell passes. -/
example (M : ArithModel) : ∃ (I : Inp) (T : Row) (g : Gaps), Ok M float64Zero float64Zero I ∧
    0 ≤ (coeffs M float64Zero float64Zero I).margin.val ∧ T.T2.val ≤ 80000 ∧
    g ∈ against M [()] (fun _ => coeffs M float64Zero float64Zero I) T ∧ Passed g := by
  have z : Has float64Zero 0 := ⟨trivial, by simp [float64Zero, Float64Val.val]⟩
  have o : Has float64One 1 := ⟨trivial, val_float64One⟩
  have two : Has float64Two 2 := ⟨trivial, val_float64Two⟩
  have q : Has (lit M (1 / 4)) (1 / 4) := quarter_facts M
  have fq : IsFloat64 (1 / 4) := by
    have h := isFloat64_val q.1
    rwa [q.2] at h
  have mg := margin_facts M
  have mm : Has (NSOrbit.Rnd5a.margin M) (NSOrbit.Rnd5a.margin M).val := ⟨mg.1, rfl⟩
  have s1 : Has (sOf M float64Zero) 1 := xsub M o z (sub_zero 1) isFloat64_one
  have zz : Has (M.add_rn float64Zero float64Zero) 0 := xadd M z z (add_zero 0) isFloat64_zero
  have zs : Has (M.sub_rn float64Zero float64Zero) 0 := xsub M z z (sub_zero 0) isFloat64_zero
  have zm : Has (M.mul_rn float64Zero float64Zero) 0 := xmul M z z (mul_zero 0) isFloat64_zero
  have m1 : Has (M.mul_rn (M.add_rn float64Zero float64Zero) (NSOrbit.Rnd5a.margin M)) 0 :=
    xmul M zz mm (zero_mul _) isFloat64_zero
  have m2 := xsub M o m1 (sub_zero 1) isFloat64_one
  have m3 := xsub M m2 z (sub_zero 1) isFloat64_one
  have w1 := xadd M q z (add_zero (1 / 4)) fq
  have w2 := xadd M w1 z (add_zero (1 / 4)) fq
  have w3 := xsub M w2 z (sub_zero (1 / 4)) fq
  have a1 := xsub M zs zm (sub_zero 0) isFloat64_zero
  have a2 := xadd M a1 z (add_zero 0) isFloat64_zero
  have a3 := xadd M a2 z (add_zero 0) isFloat64_zero
  have B : Has (M.sub_rn (M.add_rn float64Zero float64Zero) float64Zero) 0 := xsub M zz z (sub_zero 0) isFloat64_zero
  have ss : Has (M.mul_rn (sOf M float64Zero) (sOf M float64Zero)) 1 := xmul M s1 s1 (mul_one 1) isFloat64_one
  have bs : Has (M.mul_rn (M.sub_rn (M.add_rn float64Zero float64Zero) float64Zero)
      (M.mul_rn (sOf M float64Zero) (sOf M float64Zero))) 0 := xmul M B ss (zero_mul 1) isFloat64_zero
  have bh : Has ((hatE (M.sub_rn (M.add_rn float64Zero float64Zero) float64Zero) (sOf M float64Zero)
      float64One).ev M) 0 := by
    change Has (M.div_rn (M.mul_rn (M.sub_rn (M.add_rn float64Zero float64Zero) float64Zero)
      (M.mul_rn (sOf M float64Zero) (sOf M float64Zero))) float64One) 0
    unfold Has
    rw [div_rn_finite M bs.1 o.1 (by rw [o.2]; norm_num), bs.2, o.2, zero_div]
    exact rr M isFloat64_zero
  have hk : (hatE (M.sub_rn (M.add_rn float64Zero float64Zero) float64Zero) (sOf M float64Zero) float64One).Kept M := by
    have big : Monitor.small ((sOf M float64Zero).val * (sOf M float64Zero).val)
        (M.mul_rn (sOf M float64Zero) (sOf M float64Zero)) = false := by
      refine (Monitor.small_eq_false _ _).2 fun _ h => absurd h (not_lt.2 ?_)
      rw [ss.2, abs_one]
      exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1000 : ℤ) ≤ 0)
    refine ⟨⟨trivial, ⟨trivial, trivial, big⟩, quiet0 ?_⟩, trivial, quiet0 ?_⟩
    · change (M.sub_rn (M.add_rn float64Zero float64Zero) float64Zero).val *
        (M.mul_rn (sOf M float64Zero) (sOf M float64Zero)).val = 0
      rw [B.2, zero_mul]
    · change (M.mul_rn (M.sub_rn (M.add_rn float64Zero float64Zero) float64Zero)
        (M.mul_rn (sOf M float64Zero) (sOf M float64Zero))).val / float64One.val = 0
      rw [bs.2, zero_div]
  let I : Inp := ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero,
    float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64One,
    float64Zero, float64Zero, 1⟩
  have eh : Has (coeffs M float64Zero float64Zero I).h 0 := zs
  have em : Has (coeffs M float64Zero float64Zero I).margin 1 := m3
  have ew : Has (coeffs M float64Zero float64Zero I).a_omega (1 / 4) := w3
  have es : Has (coeffs M float64Zero float64Zero I).a_s 0 := a3
  have eB : Has (coeffs M float64Zero float64Zero I).B 0 := B
  have eH : Has (coeffs M float64Zero float64Zero I).Bhat 0 := by
    have nl : ¬ (M.sub_rn (M.add_rn float64Zero float64Zero) float64Zero).lt float64Zero := by
      obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin B.1
      have x0 : x = 0 := by
        have h := B.2
        rwa [ex] at h
      rw [ex]
      intro c
      change x < 0 at c
      rw [x0] at c
      exact lt_irrefl _ c
    have e : (coeffs M float64Zero float64Zero I).Bhat = (hatE (M.sub_rn (M.add_rn float64Zero float64Zero)
        float64Zero) (sOf M float64Zero) float64One).ev M := if_neg nl
    rw [e]; exact bh
  have ok : Ok M float64Zero float64Zero I := by
    refine { ht := ⟨z.1, z.2.ge, by change float64Zero.val ≤ 1; rw [z.2]; norm_num⟩,
             htu := ⟨z.1, z.2.ge, by change float64Zero.val ≤ 1; rw [z.2]; norm_num⟩,
             hL := by change (0 : ℝ) < 1; norm_num, hq := ⟨o.1, ?_⟩, hU := ⟨z.1, z.1, z.1, z.1⟩,
             hM := ⟨z.1, z.1, z.1, z.1⟩, hfun := ⟨z.1, z.1, z.1, z.1, z.1, z.1⟩,
             rows0 := ⟨z.2.ge, z.2.ge⟩, quiet := ⟨?_, ?_, hk, hk⟩, fh := eh.1, fmargin := em.1,
             fomega := ew.1, fs := es.1, fB := eB.1, fBhat := eH.1 }
    · change |float64One.val - 1 ^ 2| ≤ 8 * u * 1 ^ 2
      rw [o.2]; norm_num [u_nonneg]
    · refine ⟨⟨trivial, trivial⟩, trivial, quiet0 ?_⟩
      change (M.add_rn float64Zero float64Zero).val * (NSOrbit.Rnd5a.margin M).val = 0
      rw [zz.2, zero_mul]
    · refine ⟨trivial, trivial, quiet0 ?_⟩
      change float64Zero.val * float64Zero.val = 0
      rw [z.2, zero_mul]
  have p : Has (pairValue M (coeffs M float64Zero float64Zero I).a_s (coeffs M float64Zero float64Zero I).a_omega
      float64Zero) 0 := by
    have d := xsub M ew z (sub_zero (1 / 4)) fq
    have mz : minZero (M.sub_rn (coeffs M float64Zero float64Zero I).a_omega float64Zero) = float64Zero := by
      unfold minZero
      rw [if_neg]
      obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin d.1
      have x0 : x = 1 / 4 := by
        have h := d.2
        rwa [ex] at h
      rw [ex]
      rintro (h | h)
      · cases h
      · change x < 0 at h
        rw [x0] at h
        norm_num at h
    unfold pairValue
    rw [mz]
    exact xadd M es (xmul M two z (mul_zero 2) isFloat64_zero) (add_zero 0) isFloat64_zero
  have g0 := xsub M eh z (sub_zero 0) isFloat64_zero
  have g1 := xsub M em z (sub_zero 1) isFloat64_one
  have g3 := xsub M p z (sub_zero 0) isFloat64_zero
  have g4 := xsub M eH z (sub_zero 0) isFloat64_zero
  refine ⟨I, ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩,
    ⟨M.sub_rn (coeffs M float64Zero float64Zero I).h float64Zero,
      M.sub_rn (coeffs M float64Zero float64Zero I).margin float64Zero, float64Zero,
      M.sub_rn (pairValue M (coeffs M float64Zero float64Zero I).a_s (coeffs M float64Zero float64Zero I).a_omega
        float64Zero) float64Zero,
      M.sub_rn (coeffs M float64Zero float64Zero I).Bhat float64Zero⟩,
    ok, by rw [em.2]; norm_num, by change float64Zero.val ≤ 80000; rw [z.2]; norm_num, ?_, ?_⟩
  · have least : ∀ (x : Float64Val) (v : ℝ), Has x v → x ∈ cellMin [()] (fun _ => x) := by
      intro x v h
      refine Prog.mem_any.2 fun _ _ _ => ⟨fun c => ?_, fun c => ?_, fun _ => le_rfl⟩
      · have c' : x = Float64Val.nan := c
        have f := h.1
        rw [c'] at f
        exact f
      · have c' : x = Float64Val.negInf := c
        have f := h.1
        rw [c'] at f
        exact f
    refine Prog.mem_bind.2 ⟨_, least _ _ eh, ?_⟩
    refine Prog.mem_bind.2 ⟨_, least _ _ em, ?_⟩
    refine Prog.mem_bind.2 ⟨_, least _ _ p, ?_⟩
    refine Prog.mem_bind.2 ⟨_, least _ _ eH, ?_⟩
    exact Prog.mem_pure.2 rfl
  · exact ⟨⟨g0.1, g0.2.ge⟩, ⟨g1.1, by rw [g1.2]; norm_num⟩, ⟨z.1, z.2.ge⟩, ⟨g3.1, g3.2.ge⟩, ⟨g4.1, g4.2.ge⟩⟩

end weights.tail.tail_tests
