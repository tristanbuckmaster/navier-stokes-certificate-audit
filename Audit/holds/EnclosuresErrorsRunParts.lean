import Batteries.Tactic.OpenPrivate
import Audit.holds.EnclosuresErrorsRunDefs
import Audit.holds.EnclosuresErrorsHelp
import Audit.models.cell_models

/-!
# `holds/enclosures.py`, `HoldErrors._quadrature`: the sizes of the weights and the sums

Helpers of `EnclosuresErrorsRun.lean`: the sizes of the three numbers of `weights_of_pieces`, the bound
`jac <= 10^12` (page, Why, items 3 and 8), `tail` over one call and over many, `gram` and lists of blocks.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)
open holds.covers (pyMax)

namespace holds.enclosures

namespace HoldErrors._quadrature

open HoldErrors.cell_errors (Piece Good)

open private ends_spec line_spec pyMax_fin from Audit.holds.enclosures

/-! ## Rounded operations with results in `[0, N]` -/

lemma rn_box (M : ArithModel) {x : ℝ} (N : ℕ) (h0 : 0 ≤ x) (h : x ≤ N) (hN : N ≤ 10 ^ 15) :
    |M.rn x| ≤ omegaMax ∧ 0 ≤ M.rn x ∧ M.rn x ≤ N := by
  have hN' : N ≤ 2 ^ 53 - 1 := le_trans hN (by norm_num)
  have h1 : M.rn x ≤ N := (rn_mono M h).trans_eq (rn_of_isFloat64 M (isFloat64_natCast hN'))
  have h2 := rn_nonneg M h0
  refine ⟨?_, h2, h1⟩
  rw [abs_of_nonneg h2]
  refine h1.trans (le_trans ?_ (two_zpow_le_omegaMax (e := 60) (by norm_num)))
  have : (N : ℝ) ≤ 10 ^ 15 := by exact_mod_cast hN
  exact this.trans (by norm_num)

lemma add_box (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (N : ℕ) (h0 : 0 ≤ a.val + b.val)
    (h : a.val + b.val ≤ N) (hN : N ≤ 10 ^ 15) :
    (M.add_rn a b).IsFin ∧ 0 ≤ (M.add_rn a b).val ∧ (M.add_rn a b).val ≤ N := by
  have r := rn_box M N h0 h hN
  have f : (M.add_rn a b).IsFin := (add_rn_isFin_iff M).2 ⟨ha, hb, r.1⟩
  refine ⟨f, ?_⟩
  rw [add_rn_val M f]; exact r.2

lemma sub_box (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (N : ℕ) (h0 : 0 ≤ a.val - b.val)
    (h : a.val - b.val ≤ N) (hN : N ≤ 10 ^ 15) :
    (M.sub_rn a b).IsFin ∧ 0 ≤ (M.sub_rn a b).val ∧ (M.sub_rn a b).val ≤ N := by
  have r := rn_box M N h0 h hN
  have f : (M.sub_rn a b).IsFin := (sub_rn_isFin_iff M).2 ⟨ha, hb, r.1⟩
  refine ⟨f, ?_⟩
  rw [sub_rn_val M f]; exact r.2

lemma mul_box (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (N : ℕ) (h0 : 0 ≤ a.val * b.val)
    (h : a.val * b.val ≤ N) (hN : N ≤ 10 ^ 15) :
    (M.mul_rn a b).IsFin ∧ 0 ≤ (M.mul_rn a b).val ∧ (M.mul_rn a b).val ≤ N := by
  have r := rn_box M N h0 h hN
  have f : (M.mul_rn a b).IsFin := (mul_rn_isFin_iff M).2 ⟨ha, hb, r.1⟩
  refine ⟨f, ?_⟩
  rw [mul_rn_val M f]; exact r.2

lemma div_box (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0) (N : ℕ)
    (h0 : 0 ≤ a.val / b.val) (h : a.val / b.val ≤ N) (hN : N ≤ 10 ^ 15) :
    (M.div_rn a b).IsFin ∧ 0 ≤ (M.div_rn a b).val ∧ (M.div_rn a b).val ≤ N := by
  have r := rn_box M N h0 h hN
  have e := div_rn_finite M ha hb hb0
  have f : (roundRNVal M.rn M.rn_mem (a.val / b.val)).IsFin := (roundRNVal_isFin_iff M).2 r.1
  rw [e]
  refine ⟨f, ?_⟩
  rw [roundRNVal_val M f]; exact r.2

lemma abs_rn_box (M : ArithModel) {x : ℝ} (N : ℕ) (h : |x| ≤ N) (hN : N ≤ 10 ^ 15) :
    |M.rn x| ≤ omegaMax ∧ |M.rn x| ≤ N := by
  have r := rn_box M N (abs_nonneg x) h hN
  have e : M.rn |x| = |M.rn x| := rn_abs M x
  have h1 : |M.rn x| ≤ N := e ▸ r.2.2
  refine ⟨?_, h1⟩
  rw [← e]
  exact (le_abs_self _).trans r.1

lemma mul_sym (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (N : ℕ) (h : |a.val * b.val| ≤ N)
    (hN : N ≤ 10 ^ 15) : (M.mul_rn a b).IsFin ∧ |(M.mul_rn a b).val| ≤ N := by
  have r := abs_rn_box M N h hN
  have f : (M.mul_rn a b).IsFin := (mul_rn_isFin_iff M).2 ⟨ha, hb, r.1⟩
  refine ⟨f, ?_⟩
  rw [mul_rn_val M f]; exact r.2

lemma add_sym (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (N : ℕ) (h : |a.val + b.val| ≤ N)
    (hN : N ≤ 10 ^ 15) : (M.add_rn a b).IsFin ∧ |(M.add_rn a b).val| ≤ N := by
  have r := abs_rn_box M N h hN
  have f : (M.add_rn a b).IsFin := (add_rn_isFin_iff M).2 ⟨ha, hb, r.1⟩
  refine ⟨f, ?_⟩
  rw [add_rn_val M f]; exact r.2

/-! ## The sizes of the three numbers of `weights_of_pieces` -/

private lemma line_size (M : ArithModel) (lo hi : Float64Val × Float64Val) (f1 : lo.1.IsFin) (f2 : lo.2.IsFin)
    (f3 : hi.1.IsFin) (f4 : hi.2.IsFin) (l1 : -1 ≤ lo.1.val) (l1' : lo.1.val ≤ 5801) (l2 : -1 ≤ lo.2.val)
    (l2' : lo.2.val ≤ 5801) (h1 : -5801 ≤ hi.1.val) (h1' : hi.1.val ≤ 7541) (h2 : -5801 ≤ hi.2.val)
    (h2' : hi.2.val ≤ 7541) :
    (HoldErrors.weights_of_pieces.line M lo hi).1.val ≤ 16002 ∧
    (HoldErrors.weights_of_pieces.line M lo hi).2.2.val ≤ 7700 := by
  have tf : (lit M (1 / 10 ^ 11)).IsFin ∧ (lit M (1 / 10 ^ 11)).val = M.rn (1 / 10 ^ 11) :=
    err.lit_spec M (by positivity) (le_trans (show (1 : ℝ) / 10 ^ 11 ≤ 1 by norm_num) (one_le_pow₀ (by norm_num)))
  have t0 : 0 ≤ (lit M (1 / 10 ^ 11)).val := by rw [tf.2]; exact rn_nonneg M (by positivity)
  have t1 : (lit M (1 / 10 ^ 11)).val ≤ 1 := by
    rw [tf.2]; exact (rn_mono M (by norm_num : (1 : ℝ) / 10 ^ 11 ≤ 1)).trans_eq (rn_one M)
  have gap : ∀ a b : Float64Val, a.IsFin → b.IsFin → -5801 ≤ a.val → a.val ≤ 7541 → -1 ≤ b.val → b.val ≤ 5801 →
      (M.add_rn (pyMax (M.sub_rn a b) float64Zero) (lit M (1 / 10 ^ 11))).IsFin ∧
      0 ≤ (M.add_rn (pyMax (M.sub_rn a b) float64Zero) (lit M (1 / 10 ^ 11))).val ∧
      (M.add_rn (pyMax (M.sub_rn a b) float64Zero) (lit M (1 / 10 ^ 11))).val ≤ (8001 : ℕ) := by
    intro a b fa fb a0 a1 b0 b1
    have hs : |a.val - b.val| ≤ ((13342 : ℕ) : ℝ) := by
      push_cast; rw [abs_le]; constructor <;> linarith
    have r := abs_rn_box M 13342 hs (by norm_num)
    have sf : (M.sub_rn a b).IsFin := (sub_rn_isFin_iff M).2 ⟨fa, fb, r.1⟩
    have sv : (M.sub_rn a b).val ≤ 8000 := by
      rw [sub_rn_val M sf]
      have e8 : M.rn ((8000 : ℕ) : ℝ) = ((8000 : ℕ) : ℝ) := rn_of_isFloat64 M (isFloat64_natCast (by norm_num))
      push_cast at e8
      exact (rn_mono M (show a.val - b.val ≤ 8000 by linarith)).trans_eq e8
    have pm := pyMax_fin sf isFin_float64Zero
    have p0 : 0 ≤ (pyMax (M.sub_rn a b) float64Zero).val := by
      rw [pm.2, val_float64Zero]; exact le_max_right _ _
    have p1 : (pyMax (M.sub_rn a b) float64Zero).val ≤ 8000 := by
      rw [pm.2, val_float64Zero]; exact max_le sv (by norm_num)
    exact add_box M pm.1 tf.1 8001 (add_nonneg p0 t0) (by push_cast; linarith) (by norm_num)
  have ga := gap hi.1 lo.1 f3 f1 h1 h1' l1 l1'
  have gb := gap hi.2 lo.2 f4 f2 h2 h2' l2 l2'
  have s := add_box M ga.1 gb.1 16002 (add_nonneg ga.2.1 gb.2.1)
    (by have := ga.2.2; have := gb.2.2; push_cast at *; linarith) (by norm_num)
  have two0 : float64Two.val ≠ 0 := by rw [val_float64Two]; norm_num
  have A := div_box M s.1 isFin_float64Two two0 16002 (by rw [val_float64Two]; exact div_nonneg s.2.1 (by norm_num))
    (by rw [val_float64Two, div_le_iff₀ (by norm_num)]; have := s.2.2; push_cast at *; linarith) (by norm_num)
  refine ⟨A.2.2.trans (le_of_eq Nat.cast_ofNat), ?_⟩
  -- the constant
  have p1 := pyMax_fin f3 f4
  have p2 := pyMax_fin p1.1 f1
  have p3 := pyMax_fin p2.1 f2
  set top := pyMax (pyMax (pyMax hi.1 hi.2) lo.1) lo.2 with htop
  have tv : top.val = max (max (max hi.1.val hi.2.val) lo.1.val) lo.2.val := by
    rw [p3.2, p2.2, p1.2]
  have top1 : top.val ≤ 7541 := by
    rw [tv]; exact max_le (max_le (max_le h1' h2') (by linarith)) (by linarith)
  have top0 : -1 ≤ top.val := by
    rw [tv]; exact l2.trans (le_max_right _ _)
  have l12 : (lit M (1 / 10 ^ 12)).IsFin ∧ (lit M (1 / 10 ^ 12)).val = M.rn (1 / 10 ^ 12) :=
    err.lit_spec M (by positivity) (le_trans (show (1 : ℝ) / 10 ^ 12 ≤ 1 by norm_num) (one_le_pow₀ (by norm_num)))
  have q0 : 0 ≤ (lit M (1 / 10 ^ 12)).val := by rw [l12.2]; exact rn_nonneg M (by positivity)
  have q1 : (lit M (1 / 10 ^ 12)).val ≤ 1 / 1024 := by
    have e : M.rn (1 / 1024) = 1 / 1024 :=
      rn_of_unbounded M ⟨1, -10, by norm_num, by norm_num, by norm_num⟩
    rw [l12.2, ← e]; exact rn_mono M (by norm_num)
  have ov : float64One.val + (lit M (1 / 10 ^ 12)).val = 1 + (lit M (1 / 10 ^ 12)).val := by rw [val_float64One]
  have o := add_box M isFin_float64One l12.1 2 (by rw [ov]; linarith) (by rw [ov]; push_cast; linarith) (by norm_num)
  have o1 : (M.add_rn float64One (lit M (1 / 10 ^ 12))).val ≤ 1025 / 1024 := by
    have e : M.rn (1025 / 1024) = 1025 / 1024 :=
      rn_of_unbounded M ⟨1025, -10, by norm_num, by norm_num, by norm_num⟩
    rw [add_rn_val M o.1, ov, ← e]; exact rn_mono M (by linarith)
  set one := M.add_rn float64One (lit M (1 / 10 ^ 12)) with hone
  have xabs : |top.val * one.val| ≤ ((7600 : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg o.2.1]
    have h3 : |top.val| ≤ 7541 := abs_le.2 ⟨by linarith, top1⟩
    refine (mul_le_mul h3 o1 o.2.1 (by norm_num)).trans (by norm_num)
  have m := mul_sym M p3.1 o.1 7600 xabs (by norm_num)
  have mv : |(M.mul_rn top one).val + (lit M (1 / 10 ^ 11)).val| ≤ ((7601 : ℕ) : ℝ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg t0]
    have := m.2
    push_cast at *; linarith
  have T := add_sym M m.1 tf.1 7601 mv (by norm_num)
  have := (le_abs_self _).trans T.2
  show (M.add_rn (M.mul_rn top one) (lit M (1 / 10 ^ 11))).val ≤ 7700
  push_cast at this; linarith

/-- The three numbers `(A, B, T)` of every piece: finite, `|B| < A <= 16002`, `0 <= T <= 7700`. -/
lemma line_facts (M : ArithModel) {n : ℕ} (P : Fin n → holds.covers.pieces.Row)
    (lin : Fin n → Float64Val × Float64Val × Float64Val) (h : lin ∈ HoldErrors.weights_of_pieces M P) (k : Fin n)
    (H : PieceOk (P k)) :
    (lin k).1.IsFin ∧ (lin k).2.1.IsFin ∧ (lin k).2.2.IsFin ∧ |(lin k).2.1.val| < (lin k).1.val ∧
    (lin k).1.val ≤ 16002 ∧ 0 ≤ (lin k).2.2.val ∧ (lin k).2.2.val ≤ 7700 := by
  rw [HoldErrors.weights_of_pieces_def] at h
  obtain ⟨_, _, h⟩ := Prog.mem_bind.1 (Prog.mem_each.1 h k)
  rw [Prog.mem_pure] at h
  obtain ⟨f1, f2, f3, f4, La, Lb, Ha, Hb, e1, e2, e3, e4, La0, La1, Lb0, Lb1, Ha0, Ha1, Hb0, Hb1, -⟩ :=
    ends_spec M H
  have L := line_spec M f1 f2 f3 f4 e1 e2 e3 e4 La0 La1 Lb0 Lb1 Ha0 Ha1 Hb0 Hb1
  rw [← h] at L
  obtain ⟨g1, g2, g3, g4, -, -, A3⟩ := L
  have T0 : 0 ≤ (lin k).2.2.val :=
    le_trans La0 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) A3))
  have t1 : 26 / 10 * 5800 * u ≤ 1 := by unfold u; norm_num
  have t2 : 7 * 5800 * u ≤ 1 := by unfold u; norm_num
  have b1 := abs_le.1 (e1.trans t1)
  have b2 := abs_le.1 (e2.trans t1)
  have b3 := abs_le.1 (e3.trans t2)
  have b4 := abs_le.1 (e4.trans t2)
  have s := line_size M _ _ f1 f2 f3 f4 (by linarith [b1.1]) (by linarith [b1.2]) (by linarith [b2.1])
    (by linarith [b2.2]) (by linarith [b3.1]) (by linarith [b3.2]) (by linarith [b4.1]) (by linarith [b4.2])
  rw [← h] at s
  exact ⟨g1, g2, g3, g4, s.1, T0, s.2⟩

/-! ## The weights: `jac <= 10^12` -/

/-- Page, Why, item 8: every held weight is finite, not negative and at most `10^12`. -/
lemma jac_box (M : ArithModel) (line : Float64Val × Float64Val × Float64Val) (q : Piece) (s wa wb : Float64Val)
    (Af : line.1.IsFin) (Bf : line.2.1.IsFin) (Tf : line.2.2.IsFin) (hBA : |line.2.1.val| < line.1.val)
    (A1 : line.1.val ≤ 16002) (T0 : 0 ≤ line.2.2.val) (T1 : line.2.2.val ≤ 7700) (good : Good q)
    (a0 : 0 ≤ q.row.a.val) (c0 : 0 ≤ q.c.val) (d1 : q.d.val ≤ 1) (sf : s.IsFin) (hs : |s.val| ≤ 1)
    (waf : wa.IsFin) (wbf : wb.IsFin) (wa0 : 0 ≤ wa.val) (wa1 : wa.val ≤ 1) (wb0 : 0 ≤ wb.val) (wb1 : wb.val ≤ 1) :
    (jac M line q s wa wb).IsFin ∧ 0 ≤ (jac M line q s wa wb).val ∧ (jac M line q s wa wb).val ≤ 10 ^ 12 := by
  have ab := good.ab
  have cd := good.cd
  have b1 : q.row.b.val ≤ 5800 := (le_abs_self _).trans good.b_size
  have b0 : 0 ≤ q.row.b.val := a0.trans ab
  have B0 := abs_nonneg line.2.1.val
  have A0 : 0 ≤ line.1.val := B0.trans hBA.le
  -- the linear factor
  have Bs : |line.2.1.val * s.val| ≤ |line.2.1.val| := by
    rw [abs_mul]; exact mul_le_of_le_one_right B0 hs
  have m1f : (M.mul_rn line.2.1 s).IsFin ∧ |(M.mul_rn line.2.1 s).val| ≤ (16002 : ℕ) :=
    mul_sym M Bf sf 16002 (Bs.trans (by push_cast; linarith)) (by norm_num)
  have m1 : |(M.mul_rn line.2.1 s).val| ≤ |line.2.1.val| := by
    rw [mul_rn_val M m1f.1, ← rn_abs M]
    have e : M.rn |line.2.1.val| = |line.2.1.val| := by
      rw [rn_abs M, rn_of_unbounded M (isFloat64Unbounded_val Bf)]
    exact (rn_mono M Bs).trans_eq e
  have m1' := abs_le.1 m1
  have f := add_box M Af m1f.1 32004 (by linarith [m1'.1]) (by push_cast; linarith [m1'.2]) (by norm_num)
  -- the outer variable
  have r : (if q.row.kind = 1 then pyMax (outer M q s) float64Zero else line.2.2).IsFin ∧
      0 ≤ (if q.row.kind = 1 then pyMax (outer M q s) float64Zero else line.2.2).val ∧
      (if q.row.kind = 1 then pyMax (outer M q s) float64Zero else line.2.2).val ≤ (8700 : ℕ) := by
    split_ifs with hk
    swap
    · exact ⟨Tf, T0, T1.trans (by norm_num)⟩
    have two0 : float64Two.val ≠ 0 := by rw [val_float64Two]; norm_num
    have d := sub_box M good.b_fin good.a_fin 5800 (by linarith) (by push_cast; linarith) (by norm_num)
    have half := div_box M d.1 isFin_float64Two two0 2900
      (by rw [val_float64Two]; exact div_nonneg d.2.1 (by norm_num))
      (by rw [val_float64Two, div_le_iff₀ (by norm_num)]; have := d.2.2; push_cast at *; linarith) (by norm_num)
    have pr := mul_sym M sf half.1 2900 (by
      rw [abs_mul, abs_of_nonneg half.2.1]
      exact (mul_le_of_le_one_left half.2.1 hs).trans half.2.2) (by norm_num)
    have su := add_box M good.b_fin good.a_fin 11600 (by linarith) (by push_cast; linarith) (by norm_num)
    have half2 := div_box M su.1 isFin_float64Two two0 5800
      (by rw [val_float64Two]; exact div_nonneg su.2.1 (by norm_num))
      (by rw [val_float64Two, div_le_iff₀ (by norm_num)]; have := su.2.2; push_cast at *; linarith) (by norm_num)
    have o := add_sym M pr.1 half2.1 8700 (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg half2.2.1]
      have := pr.2
      have := half2.2.2
      push_cast at *; linarith) (by norm_num)
    have of' : (outer M q s).IsFin := o.1
    have ov : |(outer M q s).val| ≤ ((8700 : ℕ) : ℝ) := o.2
    have pm := pyMax_fin of' isFin_float64Zero
    refine ⟨pm.1, ?_, ?_⟩
    · rw [pm.2, val_float64Zero]; exact le_max_right _ _
    · rw [pm.2, val_float64Zero]
      exact max_le ((le_abs_self _).trans ov) (by positivity)
  -- the quarter of the area
  have dba := sub_box M good.b_fin good.a_fin 5800 (by linarith) (by push_cast; linarith) (by norm_num)
  have ddc := sub_box M good.d_fin good.c_fin 1 (by linarith) (by push_cast; linarith) (by norm_num)
  have p := mul_box M dba.1 ddc.1 5800 (mul_nonneg dba.2.1 ddc.2.1) (by
    refine (mul_le_mul dba.2.2 ddc.2.2 ddc.2.1 (Nat.cast_nonneg _)).trans (le_of_eq (by push_cast; ring)))
    (by norm_num)
  have four : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
    have l := err.lit_spec M (x := 4) (by norm_num)
      (le_trans (show (4 : ℝ) ≤ 10 ^ 1 by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    refine ⟨l.1, ?_⟩
    rw [l.2]
    have e4 : M.rn ((4 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := rn_of_isFloat64 M (isFloat64_natCast (by norm_num))
    simpa using e4
  have hq := div_box M p.1 four.1 (by rw [four.2]; norm_num) 1450
    (by rw [four.2]; exact div_nonneg p.2.1 (by norm_num))
    (by rw [four.2, div_le_iff₀ (by norm_num)]; have := p.2.2; push_cast at *; linarith) (by norm_num)
  -- the weights of the rule and the factor
  have ww := mul_box M waf wbf 1 (mul_nonneg wa0 wb0) (by
    rw [Nat.cast_one]; exact mul_le_one₀ wa1 wb0 wb1) (by norm_num)
  have op := err.onePlus_spec M (x := 1 / 10 ^ 10)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have op0 : 0 ≤ (err.onePlus M (1 / 10 ^ 10)).val := by
    refine le_trans (mul_nonneg one_sub_u_nonneg ?_) op.2.1
    have := one_sub_u_nonneg
    positivity
  -- the chain
  have g1 := mul_box M f.1 r.1 278434800 (mul_nonneg f.2.1 r.2.1) (by
    refine (mul_le_mul f.2.2 r.2.2 r.2.1 (Nat.cast_nonneg _)).trans (le_of_eq (by push_cast; ring))) (by norm_num)
  have g2 := mul_box M g1.1 hq.1 403730460000 (mul_nonneg g1.2.1 hq.2.1) (by
    refine (mul_le_mul g1.2.2 hq.2.2 hq.2.1 (Nat.cast_nonneg _)).trans (le_of_eq (by push_cast; ring)))
    (by norm_num)
  have g3 := mul_box M g2.1 ww.1 403730460000 (mul_nonneg g2.2.1 ww.2.1) (by
    refine (mul_le_mul g2.2.2 ww.2.2 ww.2.1 (Nat.cast_nonneg _)).trans (le_of_eq (by push_cast; ring)))
    (by norm_num)
  have g4 := mul_box M g3.1 op.1 807460920000 (mul_nonneg g3.2.1 op0) (by
    refine (mul_le_mul g3.2.2 op.2.2 op0 (Nat.cast_nonneg _)).trans (le_of_eq (by push_cast; ring))) (by norm_num)
  exact ⟨g4.1, g4.2.1, g4.2.2.trans (by norm_num)⟩

/-- With 0 events a held weight is 0 or at least `2^-1000`: its last product is watched. -/
lemma jac_zero_or_big (M : ArithModel) (line : Float64Val × Float64Val × Float64Val) (q : Piece)
    (s wa wb : Float64Val) (quiet : ∀ o ∈ jac_ops M line q s wa wb, Monitor.small o.1 o.2 = false)
    (hf : (jac M line q s wa wb).IsFin) (h0 : 0 ≤ (jac M line q s wa wb).val) :
    (jac M line q s wa wb).val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ (jac M line q s wa wb).val := by
  have ne : jac_ops M line q s wa wb ≠ [] := by simp [jac_ops]
  have h := quiet _ (List.getLast_mem ne)
  have hv : (jac M line q s wa wb).val = M.rn ((jac_ops M line q s wa wb).getLast ne).1 := mul_rn_val M hf
  have h' : Monitor.small ((jac_ops M line q s wa wb).getLast ne).1 (jac M line q s wa wb) = false := h
  rw [Monitor.small_eq_false] at h'
  by_cases c : (2 : ℝ) ^ (-1000 : ℤ) ≤ (jac M line q s wa wb).val
  · exact Or.inr c
  left
  have z := h' hf (by rw [abs_of_nonneg h0]; exact lt_of_not_ge c)
  rw [hv, z, rn_zero]

/-! ## `tail` -/

/-- One call of line 752: the old value loses one rounding, the new terms `n nm + 5`. -/
lemma tail_split (M : ArithModel) {n nm : ℕ} (old : Float64Val) (rem : Fin n → Fin nm → Float64Val)
    (W : Fin n → Float64Val) (mu : Fin nm → Float64Val) (hold : NonNegOrInf old)
    (hr : ∀ p a, NonNegOrInf (rem p a)) (hW : ∀ p, NonNegOrInf (W p)) (hmu : ∀ a, NonNegOrInf (mu a))
    (quiet : ∀ p a, Monitor.small ((rem p a).val * (rem p a).val) (M.mul_rn (rem p a) (rem p a)) = false ∧
      Monitor.small ((M.mul_rn (rem p a) (rem p a)).val * (W p).val) (M.mul_rn (M.mul_rn (rem p a) (rem p a)) (W p))
        = false ∧
      Monitor.small ((M.mul_rn (M.mul_rn (rem p a) (rem p a)) (W p)).val * (mu a).val)
        (tail_term M (rem p a) (W p) (mu a)) = false)
    (out : Float64Val) (hout : out ∈ tail M old rem W mu) (hf : out.IsFin) :
    old.IsFin ∧ (∀ p, ∀ _a : Fin nm, (W p).IsFin) ∧
    (1 - u) * old.val + (1 - u) ^ (n * nm + 5) * (∑ p, ∑ a, (rem p a).val ^ 2 * (W p).val * (mu a).val) ≤ out.val ∧
    (ZeroOrBig old → ZeroOrBig out) := by
  have hc := tail.chain_contract M n nm old rem W mu hold hr hW hmu quiet out hout hf
  unfold tail at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨sm, hsm, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  subst hout
  have args := add_rn_isFin_args M hf
  set term : Fin (n * nm) → Float64Val := fun k =>
    tail_term M (rem (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (W (finProdFinEquiv.symm k).1)
      (mu (finProdFinEquiv.symm k).2) with hterm
  have tn : ∀ k, NonNegOrInf (term k) := fun k =>
    nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (hr _ _) (hr _ _)) (hW _)) (hmu _)
  have low := torch.sum_lower M hsm tn
  have Wf : ∀ p, ∀ _a : Fin nm, (W p).IsFin := fun p a => by
    have h1 := (low.2 args.2).1 (finProdFinEquiv (p, a))
    simp only [hterm, Equiv.symm_apply_apply] at h1
    have h2 := mul_rn_isFin_args M h1
    exact (mul_rn_isFin_args M h2.1).2
  have s0 : 0 ≤ sm.val := low.1.2 args.2
  have o0 : 0 ≤ old.val := hold.2 args.1
  have sr : M.rn sm.val = sm.val := rn_of_unbounded M (isFloat64Unbounded_val args.2)
  have zv : float64Zero.val + sm.val = sm.val := by rw [val_float64Zero, zero_add]
  have zf : (M.add_rn float64Zero sm).IsFin :=
    (add_rn_isFin_iff M).2 ⟨isFin_float64Zero, args.2, by rw [zv, sr]; exact abs_val_le_omegaMax args.2⟩
  have zmem : M.add_rn float64Zero sm ∈ tail M float64Zero rem W mu := by
    unfold tail
    rw [Prog.mem_bind]
    exact ⟨sm, hsm, by rw [Prog.mem_pure]⟩
  have h0 := (tail.chain_contract M n nm float64Zero rem W mu nonNegOrInf_zero hr hW hmu quiet _ zmem zf).2.1
  rw [add_rn_val M zf, zv, sr, val_float64Zero, zero_add] at h0
  refine ⟨args.1, Wf, ?_, hc.2.2⟩
  have hu := one_sub_u_nonneg
  have e : (1 - u) * (old.val + sm.val) ≤ (M.add_rn old sm).val := by
    rw [add_rn_val M hf]
    exact rn_add_ge M (isFloat64Unbounded_val args.1) (isFloat64Unbounded_val args.2) (add_nonneg o0 s0)
  refine le_trans ?_ e
  rw [mul_add, show n * nm + 5 = (n * nm + 4) + 1 by omega, pow_succ', mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h0 hu)

/-- `tail` over many cells: each step costs the old value one rounding and the new terms `N k`. -/
theorem tail.chain_cells (K Nmax : ℕ) (t E : ℕ → ℝ) (N : ℕ → ℕ) (hE : ∀ k, 0 ≤ E k) (h0 : 0 ≤ t 0)
    (step : ∀ k < K, (1 - u) * t k + (1 - u) ^ N k * E k ≤ t (k + 1)) (hN : ∀ k < K, N k ≤ Nmax)
    (hT : Nmax + K ≤ 8 * 10 ^ 12) : (1 - 1 / 10 ^ 3) * (t 0 + ∑ k ∈ Finset.range K, E k) ≤ t K := by
  have hu0 := one_sub_u_nonneg
  have hu1 := one_sub_u_le_one
  have key : ∀ k ≤ K, (1 - u) ^ (Nmax + k) * (t 0 + ∑ j ∈ Finset.range k, E j) ≤ t k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.sum_range_zero, add_zero]
      exact mul_le_of_le_one_left h0 (pow_le_one₀ hu0 hu1)
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, show Nmax + (k + 1) = (Nmax + k) + 1 by omega, pow_succ']
      set F := ∑ j ∈ Finset.range k, E j
      have i := ih (by omega)
      refine le_trans ?_ (step k (by omega))
      have p : (1 - u) * (1 - u) ^ (Nmax + k) ≤ (1 - u) ^ N k := by
        rw [← pow_succ']
        exact pow_le_pow_of_le_one hu0 hu1 (by have := hN k (by omega); omega)
      have e : (1 - u) * (1 - u) ^ (Nmax + k) * (t 0 + (F + E k))
          = (1 - u) * ((1 - u) ^ (Nmax + k) * (t 0 + F)) + (1 - u) * (1 - u) ^ (Nmax + k) * E k := by ring
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left i hu0) (mul_le_mul_of_nonneg_right p (hE k))
  refine le_trans ?_ (key K le_rfl)
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg h0 (Finset.sum_nonneg fun k _ => hE k))
  refine le_trans ?_ (bernoulli_one_sub_u _)
  have h1 : ((Nmax + K : ℕ) : ℝ) ≤ 8 * 10 ^ 12 := by exact_mod_cast hT
  have h2 := mul_le_mul_of_nonneg_right h1 u_nonneg
  have c : (8 * 10 ^ 12 : ℝ) * u ≤ 1 / 10 ^ 3 := by unfold u; norm_num
  linarith

/-! ## `gram` and lists of blocks -/

/-- `gram` of two lists of blocks one after the other is `gram` of the joined list. So `gram.contract` holds for any
number of cells at once. -/
lemma gram_append (M : ArithModel) {H : ℕ} (l1 l2 : List ((N : ℕ) × (Fin H → Fin N → Float64Val))) :
    ∀ g r, r ∈ gram M g (l1 ++ l2) ↔ ∃ g1 ∈ gram M g l1, r ∈ gram M g1 l2 := by
  induction l1 with
  | nil =>
    intro g r
    constructor
    · intro h; exact ⟨g, by unfold gram; rw [List.foldlM_nil, Prog.mem_pure], h⟩
    · rintro ⟨g1, h1, h2⟩
      unfold gram at h1
      rw [List.foldlM_nil, Prog.mem_pure] at h1
      subst h1; exact h2
  | cons x l ih =>
    intro g r
    unfold gram at ih ⊢
    rw [List.cons_append, List.foldlM_cons, List.foldlM_cons, Prog.mem_bind]
    constructor
    · rintro ⟨g', hg', h⟩
      obtain ⟨g1, h1, h2⟩ := (ih g' r).1 h
      exact ⟨g1, Prog.mem_bind.2 ⟨g', hg', h1⟩, h2⟩
    · rintro ⟨g1, h1, h2⟩
      obtain ⟨g', hg', h1⟩ := Prog.mem_bind.1 h1
      exact ⟨g', hg', (ih g' r).2 ⟨g1, h1, h2⟩⟩

/-- A finite diagonal entry of `gram` shows that all held entries of its row are finite. -/
lemma gram_fin (M : ArithModel) {H : ℕ} (i : Fin H) : ∀ (l : List ((N : ℕ) × (Fin H → Fin N → Float64Val)))
    (g r : Fin H → Fin H → Float64Val), r ∈ gram M g l → (r i i).IsFin →
    (g i i).IsFin ∧ ∀ b ∈ l, ∀ col, (b.2 i col).IsFin := by
  intro l
  induction l with
  | nil =>
    intro g r hr hf
    have e : r = g := by simpa [gram, Prog.mem_pure] using hr
    subst e
    exact ⟨hf, by simp⟩
  | cons x l ih =>
    intro g r hr hf
    unfold gram at hr
    rw [List.foldlM_cons, Prog.mem_bind] at hr
    obtain ⟨g1, hg1, hr⟩ := hr
    rw [Prog.mem_bind] at hg1
    obtain ⟨p, hp, hg1⟩ := hg1
    rw [Prog.mem_pure] at hg1
    obtain ⟨g1f, rest⟩ := ih g1 r hr hf
    have e : g1 i i = M.add_rn (g i i) (p i i) := by rw [hg1]
    have args := add_rn_isFin_args M (e ▸ g1f)
    rw [Prog.mem_each] at hp
    have hpi := hp i
    rw [Prog.mem_each] at hpi
    have pii := hpi i
    refine ⟨args.1, fun b hb col => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ((Prog.mem_any.1 pii).1.finite args.2 col).1
    · exact rest b hb col

/-- Exact values beside the held blocks, block by block. -/
def liftY {α : Type} {H : ℕ} (f : α → (N : ℕ) × (Fin H → Fin N → Float64Val))
    (g : (a : α) → Fin H → Fin (f a).1 → ℝ) : (l : List α) → (b : Fin (l.map f).length) → Fin H →
      Fin ((l.map f).get b).1 → ℝ
  | [], b => b.elim0
  | a :: _, ⟨0, _⟩ => g a
  | _ :: l, ⟨k + 1, h⟩ => liftY f g l ⟨k, Nat.lt_of_succ_lt_succ h⟩

lemma liftY_forall {α : Type} {H : ℕ} (f : α → (N : ℕ) × (Fin H → Fin N → Float64Val))
    (g : (a : α) → Fin H → Fin (f a).1 → ℝ)
    (Q : (N : ℕ) → (Fin H → Fin N → Float64Val) → (Fin H → Fin N → ℝ) → Prop) :
    ∀ (l : List α), (∀ a ∈ l, Q (f a).1 (f a).2 (g a)) →
      ∀ b : Fin (l.map f).length, Q ((l.map f).get b).1 ((l.map f).get b).2 (liftY f g l b)
  | [], _, b => b.elim0
  | a :: _, h, ⟨0, _⟩ => h a List.mem_cons_self
  | _ :: l, h, ⟨k + 1, hk⟩ =>
    liftY_forall f g Q l (fun a ha => h a (List.mem_cons_of_mem _ ha)) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

lemma liftY_sum {α : Type} {H : ℕ} (f : α → (N : ℕ) × (Fin H → Fin N → Float64Val))
    (g : (a : α) → Fin H → Fin (f a).1 → ℝ) (F : (N : ℕ) → (Fin H → Fin N → ℝ) → ℝ) :
    ∀ (l : List α), ∑ b : Fin (l.map f).length, F ((l.map f).get b).1 (liftY f g l b)
      = (l.map fun a => F (f a).1 (g a)).sum
  | [] => by
    rw [List.map_nil (f := fun a => F (f a).1 (g a)), List.sum_nil]
    exact Finset.sum_eq_zero fun x _ => Fin.elim0 x
  | a :: l => by
    rw [List.map_cons (f := fun a => F (f a).1 (g a)), List.sum_cons, ← liftY_sum f g F l]
    exact Fin.sum_univ_succ (n := (l.map f).length) _

lemma sum_get {α : Type} (g : α → ℝ) : ∀ l : List α, ∑ k : Fin l.length, g (l.get k) = (l.map g).sum
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, ← sum_get g l]
    exact Fin.sum_univ_succ (n := l.length) _

/-- The blocks split the pieces: a sum over the blocks is the sum over the pieces. -/
lemma blocks_sum {n : ℕ} (bl : List (List (Fin n))) (h : bl.flatten.Perm (List.finRange n)) (g : Fin n → ℝ) :
    (bl.map fun b => (b.map g).sum).sum = ∑ p, g p := by
  have e : ∀ l : List (List (Fin n)), (l.map fun b => (b.map g).sum).sum = (l.flatten.map g).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [e, (h.map g).sum_eq, Fin.sum_univ_def]

/-- `y^T (Z Z^T) y = |Z^T y|^2`. -/
lemma quad_sum {ι κ : Type} [Fintype ι] [Fintype κ] (y : ι → ℝ) (Z : ι → κ → ℝ) :
    ∑ i, ∑ j, y i * y j * (∑ c, Z i c * Z j c) = ∑ c, (∑ i, y i * Z i c) ^ 2 := by
  have e : ∀ c, (∑ i, y i * Z i c) ^ 2 = ∑ i, ∑ j, y i * y j * (Z i c * Z j c) := by
    intro c
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma quad_list {ι α : Type} [Fintype ι] (κ : α → Type) [∀ a, Fintype (κ a)] (y : ι → ℝ)
    (Z : (a : α) → ι → κ a → ℝ) (l : List α) :
    ∑ i, ∑ j, y i * y j * (l.map fun a => ∑ c, Z a i c * Z a j c).sum
      = (l.map fun a => ∑ c, (∑ i, y i * Z a i c) ^ 2).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [ih, quad_sum y (Z a)]

end HoldErrors._quadrature

end holds.enclosures

#print axioms holds.enclosures.HoldErrors._quadrature.line_facts
#print axioms holds.enclosures.HoldErrors._quadrature.jac_box
#print axioms holds.enclosures.HoldErrors._quadrature.tail.chain_cells
