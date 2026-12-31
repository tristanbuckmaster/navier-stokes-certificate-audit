import Audit.holds.EnclosuresErrorsRun
import Audit.holds.EnclosuresErrorsSums

/-!
# `holds/enclosures.py`, `HoldErrors._quadrature`: the assumptions of the contract can hold together

One piece without width, one mode, one field, one component, one hold, 20 nodes, all data 0. All assumptions of
`run.Contract` hold, there is a run, and it has no events. The one thing not shown in Lean is that a rule with the
numbers of `GaussFacts` exists (the Gauss rule with 20 nodes does, classical): it is the hypothesis of the example.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.covers (pyMax)

namespace holds.enclosures

namespace HoldErrors._quadrature

open HoldErrors.cell_errors (Piece Good)

private lemma zm (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : a.val * b.val = 0) :
    M.mul_rn a b = float64Zero :=
  err.eq_zero_of_val (err.mul_zero_spec M ha hb h).1 (err.mul_zero_spec M ha hb h).2

private lemma quiet_of {x : ℝ} {r : Float64Val} (h : x = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ |r.val|) :
    Monitor.small x r = false := by
  rw [Monitor.small_eq_false]
  intro _ hr
  rcases h with h | h
  · exact h
  · exact absurd hr (not_lt.2 h)

private def zeroPiece : Piece where
  row := { i := 0, j := 0, kind := 1, a := float64Zero, b := float64Zero, lo := (0, float64Zero),
           hi := (0, float64Zero) }
  c := float64Zero
  d := float64Zero

private lemma zero_good : Good zeroPiece where
  a_fin := isFin_float64Zero
  b_fin := isFin_float64Zero
  c_fin := isFin_float64Zero
  d_fin := isFin_float64Zero
  ab := le_rfl
  cd := le_rfl
  a_size := by
    show |float64Zero.val| ≤ 5800
    rw [val_float64Zero, abs_zero]; norm_num
  b_size := by
    show |float64Zero.val| ≤ 5800
    rw [val_float64Zero, abs_zero]; norm_num
  c_size := by
    show |float64Zero.val| ≤ 5800
    rw [val_float64Zero, abs_zero]; norm_num
  d_size := by
    show |float64Zero.val| ≤ 5800
    rw [val_float64Zero, abs_zero]; norm_num

private lemma zero_ok : PieceOk zeroPiece.row := by
  have side0 : ∀ v, side (0, float64Zero) v = 0 := fun v => by simp [side, val_float64Zero]
  have ok : ∀ v, SideOk (0, float64Zero) v := fun v =>
    ⟨by norm_num, isFin_float64Zero, by rw [side0]; norm_num, fun h => absurd h (by norm_num)⟩
  exact ⟨isFin_float64Zero, isFin_float64Zero, le_of_eq val_float64Zero.symm, le_rfl, ok _, ok _, ok _, ok _,
    le_of_eq (side0 _).symm, le_of_eq (side0 _).symm⟩

/-- A double near a number of `[-1, 1]`. -/
private lemma near (M : ArithModel) {y : ℝ} (h : |y| ≤ 1) :
    (lit M y).IsFin ∧ |(lit M y).val - y| ≤ 21 / 10 ^ 16 := by
  have l := lit_val M (h.trans (le_trans (by norm_num) (two_zpow_le_omegaMax (e := 0) (by norm_num))))
  refine ⟨l.1, ?_⟩
  rw [l.2]
  refine (abs_rn_sub_le M y).trans ?_
  have e : etaMin ≤ u := by
    unfold etaMin u; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left h u_nonneg
  have h2 : 2 * u ≤ 21 / 10 ^ 16 := by unfold u; norm_num
  have h3 := u_nonneg
  linarith

/-- A double just above `4 pi`, as `__init__` makes it. -/
private lemma four_pi (M : ArithModel) : ∃ mu : Float64Val, mu.IsFin ∧ 4 * Real.pi ≤ mu.val ∧
    mu.val ≤ 4 * Real.pi * (1 + 2 / 10 ^ 15) := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_d2
  set z : ℝ := 4 * Real.pi * 2 ^ 49 with hz
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have zu : z ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by
    have h : z ≤ 4 * (315 / 100) * 2 ^ 49 := by
      rw [hz]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h.trans (by norm_num)
  have c1 : ⌈z⌉ ≤ (2 : ℤ) ^ 53 - 1 := Int.ceil_le.2 zu
  have c0 : 0 ≤ ⌈z⌉ := Int.ceil_nonneg z0
  set y : ℝ := (⌈z⌉ : ℝ) * (2 : ℝ) ^ (-49 : ℤ) with hy
  have yf : IsFloat64Unbounded y := ⟨⌈z⌉, -49, abs_le.2 ⟨le_trans (by norm_num) c0, c1⟩, by norm_num, rfl⟩
  have pw : (2 : ℝ) ^ (-49 : ℤ) = 1 / 2 ^ 49 := by norm_num
  have low : 4 * Real.pi ≤ y := by
    have h1 := mul_le_mul_of_nonneg_right (Int.le_ceil z) (show (0 : ℝ) ≤ (2 : ℝ) ^ (-49 : ℤ) by positivity)
    refine le_trans (le_of_eq ?_) h1
    rw [hz, pw, mul_assoc (4 * Real.pi), mul_one_div_cancel (show (2 : ℝ) ^ 49 ≠ 0 by positivity), mul_one]
  have high : y ≤ 4 * Real.pi + 1 / 2 ^ 49 := by
    have h1 := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one z).le
      (show (0 : ℝ) ≤ (2 : ℝ) ^ (-49 : ℤ) by positivity)
    refine h1.trans (le_of_eq ?_)
    rw [hz, pw, add_mul, mul_assoc (4 * Real.pi), mul_one_div_cancel (show (2 : ℝ) ^ 49 ≠ 0 by positivity), mul_one, one_mul]
  have y0 : 0 ≤ y := le_trans (by positivity) low
  have yom : |y| ≤ omegaMax := by
    rw [abs_of_nonneg y0]
    have h : y ≤ 2 ^ (4 : ℤ) := by
      have : (1 : ℝ) / 2 ^ 49 ≤ 1 := by norm_num
      have e : (2 : ℝ) ^ (4 : ℤ) = 16 := by norm_num
      linarith
    exact h.trans (two_zpow_le_omegaMax (by norm_num))
  have l := lit_val M yom
  have v : (lit M y).val = y := l.2.trans (rn_of_unbounded M yf)
  refine ⟨lit M y, l.1, low.trans_eq v.symm, v.le.trans (high.trans ?_)⟩
  have h : (1 : ℝ) / 2 ^ 49 ≤ 4 * 3 * (2 / 10 ^ 15) := by norm_num
  have h2 := mul_le_mul_of_nonneg_right (show 4 * 3 ≤ 4 * Real.pi by linarith)
    (show (0 : ℝ) ≤ 2 / 10 ^ 15 by positivity)
  rw [mul_add, mul_one]
  linarith

/-- The Gauss sums of the zero data. -/
private lemma piece_zero (M : ArithModel) : ∃ r, r ∈ piece_sum M (nv := 20 * 20) (mc := 1) (H := 1)
    (fun _ _ _ => (float64Zero, float64Zero)) (fun _ => float64Zero) float64Zero := by
  have mz : M.mul_rn float64Zero float64Zero = float64Zero :=
    zm M isFin_float64Zero isFin_float64Zero (by rw [val_float64Zero, mul_zero])
  have af : (M.add_rn float64Zero float64Zero).IsFin := (add_rn_isFin_iff M).2
    ⟨isFin_float64Zero, isFin_float64Zero, by
      rw [val_float64Zero, add_zero, rn_zero, abs_zero]; exact omegaMax_nonneg⟩
  have az : (M.add_rn float64Zero float64Zero).val = 0 := by
    rw [add_rn_val M af, val_float64Zero, add_zero, rn_zero]
  unfold piece_sum
  refine Prog.exists_bind (Prog.exists_each fun v => Prog.exists_each fun c => torch.exists_sum M _) fun h hh => ?_
  refine Prog.exists_bind (Prog.exists_each fun v => torch.exists_sum M _) fun f hf => ?_
  refine Prog.exists_bind (torch.exists_sum M _) fun g hg => ?_
  refine Prog.exists_bind (Lib.exists_rel (by linarith [u_nonneg])) fun F2 _ => ?_
  rw [Prog.mem_each] at hh hf
  have hz : ∀ v c, (h v c).IsFin ∧ (h v c).val = 0 := fun v c => by
    have h1 := hh v
    rw [Prog.mem_each] at h1
    refine err.sum_zero M (h1 c) fun k => ?_
    show (M.add_rn (M.mul_rn float64Zero float64Zero) (M.mul_rn float64Zero float64Zero)).IsFin ∧
      (M.add_rn (M.mul_rn float64Zero float64Zero) (M.mul_rn float64Zero float64Zero)).val = 0
    rw [mz]; exact ⟨af, az⟩
  have fz : ∀ v, (f v).IsFin ∧ (f v).val = 0 := fun v => err.sum_zero M (hf v) (hz v)
  have gz : g.IsFin ∧ g.val = 0 := err.sum_zero M hg fun v =>
    err.mul_zero_spec M (fz v).1 isFin_float64Zero (by rw [val_float64Zero, mul_zero])
  refine Prog.exists_bind (Prog.exists_require (Or.inr gz)) fun _ _ => ?_
  exact Prog.exists_bind (torch.exists_sum M _) fun W _ => Prog.exists_pure _

/-- The weights of the zero piece are 0, and the monitor sees no event. -/
private lemma jac_zero (M : ArithModel) (line : Float64Val × Float64Val × Float64Val) (s wa wb : Float64Val)
    (Af : line.1.IsFin) (Bf : line.2.1.IsFin) (hBA : |line.2.1.val| < line.1.val) (A1 : line.1.val ≤ 16002)
    (sf : s.IsFin) (hs : |s.val| ≤ 1) (waf : wa.IsFin) (wbf : wb.IsFin)
    (wa0 : 1 / 100 ≤ wa.val) (wa1 : wa.val ≤ 1) (wb0 : 1 / 100 ≤ wb.val) (wb1 : wb.val ≤ 1) :
    jac M line zeroPiece s wa wb = float64Zero ∧
    ∀ o ∈ jac_ops M line zeroPiece s wa wb, Monitor.small o.1 o.2 = false := by
  have zf := isFin_float64Zero
  have v0 := val_float64Zero
  have sub0 : M.sub_rn float64Zero float64Zero = float64Zero := by
    have z : float64Zero.val - float64Zero.val = 0 := by rw [v0, sub_zero]
    have hf : (M.sub_rn float64Zero float64Zero).IsFin :=
      (sub_rn_isFin_iff M).2 ⟨zf, zf, by rw [z, rn_zero, abs_zero]; exact omegaMax_nonneg⟩
    exact err.eq_zero_of_val hf (by rw [sub_rn_val M hf, z, rn_zero])
  have add0 : M.add_rn float64Zero float64Zero = float64Zero := by
    have z : float64Zero.val + float64Zero.val = 0 := by rw [v0, add_zero]
    have hf : (M.add_rn float64Zero float64Zero).IsFin :=
      (add_rn_isFin_iff M).2 ⟨zf, zf, by rw [z, rn_zero, abs_zero]; exact omegaMax_nonneg⟩
    exact err.eq_zero_of_val hf (by rw [add_rn_val M hf, z, rn_zero])
  have div0 : ∀ b : Float64Val, b.IsFin → b.val ≠ 0 → M.div_rn float64Zero b = float64Zero := fun b bf b0 => by
    have z : float64Zero.val / b.val = 0 := by rw [v0, zero_div]
    have hf : (M.div_rn float64Zero b).IsFin := by
      rw [div_rn_finite M zf bf b0, roundRNVal_isFin_iff, z, rn_zero, abs_zero]
      exact omegaMax_nonneg
    exact err.eq_zero_of_val hf (by rw [div_rn_val M zf bf hf, z, rn_zero])
  have two := div0 float64Two isFin_float64Two (by rw [val_float64Two]; norm_num)
  have l4 : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
    have l := err.lit_spec M (x := 4) (by norm_num)
      (le_trans (show (4 : ℝ) ≤ 10 ^ 1 by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    refine ⟨l.1, ?_⟩
    rw [l.2]
    have e4 : M.rn ((4 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := rn_of_isFloat64 M (isFloat64_natCast (by norm_num))
    simpa using e4
  have four := div0 (lit M 4) l4.1 (by rw [l4.2]; norm_num)
  have mz : M.mul_rn float64Zero float64Zero = float64Zero := zm M zf zf (by rw [v0, mul_zero])
  have sz : M.mul_rn s float64Zero = float64Zero := zm M sf zf (by rw [v0, mul_zero])
  have out0 : outer M zeroPiece s = float64Zero := by
    show M.add_rn (M.mul_rn s (M.div_rn (M.sub_rn float64Zero float64Zero) float64Two))
      (M.div_rn (M.add_rn float64Zero float64Zero) float64Two) = float64Zero
    rw [sub0, add0, two, sz, add0]
  have r0 : (if zeroPiece.row.kind = 1 then pyMax (outer M zeroPiece s) float64Zero else line.2.2)
      = float64Zero := by
    rw [if_pos (show zeroPiece.row.kind = 1 from rfl), out0]
    unfold pyMax
    split_ifs <;> rfl
  -- the linear factor is finite
  have m1 : (M.mul_rn line.2.1 s).IsFin ∧ |(M.mul_rn line.2.1 s).val| ≤ (16002 : ℕ) :=
    mul_sym M Bf sf 16002 (by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) hs).trans ?_
      push_cast; linarith) (by norm_num)
  have f := add_sym M Af m1.1 32004 (by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (le_trans (abs_nonneg _) hBA.le)]
    have := m1.2
    push_cast at *; linarith) (by norm_num)
  have fz : M.mul_rn (M.add_rn line.1 (M.mul_rn line.2.1 s)) float64Zero = float64Zero :=
    zm M f.1 zf (by rw [v0, mul_zero])
  have ww := mul_box M waf wbf 1 (mul_nonneg (by linarith) (by linarith)) (by
    rw [Nat.cast_one]; exact mul_le_one₀ wa1 (by linarith) wb1) (by norm_num)
  have gz : M.mul_rn float64Zero (M.mul_rn wa wb) = float64Zero := zm M zf ww.1 (by rw [v0, zero_mul])
  have op := err.onePlus_spec M (x := 1 / 10 ^ 10)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have oz : M.mul_rn float64Zero (err.onePlus M (1 / 10 ^ 10)) = float64Zero := zm M zf op.1 (by rw [v0, zero_mul])
  have ea : zeroPiece.row.a = float64Zero := rfl
  have eb : zeroPiece.row.b = float64Zero := rfl
  have ec : zeroPiece.c = float64Zero := rfl
  have ed : zeroPiece.d = float64Zero := rfl
  constructor
  · unfold jac
    try dsimp only
    rw [r0, ea, eb, ec, ed, fz, sub0, mz, four, mz, gz, oz]
  · have big : (2 : ℝ) ^ (-1000 : ℤ) ≤ |(M.mul_rn wa wb).val| := by
      have e : M.rn ((2 : ℝ) ^ (-20 : ℤ)) = (2 : ℝ) ^ (-20 : ℤ) :=
        rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))
      have h1 : (2 : ℝ) ^ (-20 : ℤ) ≤ wa.val * wb.val := by
        refine le_trans (show (2 : ℝ) ^ (-20 : ℤ) ≤ 1 / 100 * (1 / 100) by norm_num) ?_
        exact mul_le_mul wa0 wb0 (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-20 : ℤ) ≤ (M.mul_rn wa wb).val := by
        rw [mul_rn_val M ww.1, ← e]; exact rn_mono M h1
      refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (h2.trans (le_abs_self _))
    unfold jac_ops
    try dsimp only
    rw [r0, ea, eb, ec, ed, sub0, mz, four, fz, mz, gz, oz]
    simp only [List.forall_mem_cons]
    refine ⟨quiet_of (Or.inl ?_), quiet_of (Or.inl ?_), quiet_of (Or.inl ?_), quiet_of (Or.inl ?_),
      quiet_of (Or.inr big), quiet_of (Or.inl ?_), quiet_of (Or.inl ?_), by simp⟩ <;>
      simp only [v0, mul_zero, zero_mul, zero_div]

/-- The assumptions of `run.Contract` hold together, with a run without events. -/
example (M : ArithModel) (x w : Fin 20 → ℝ) (G : GaussFacts x w) :
    ∃ (s wts : Fin 20 → Float64Val) (mu : Fin 1 → Float64Val)
      (lin : Fin 1 → Float64Val × Float64Val × Float64Val) (out : Result 1 1 1 1),
      Assumed (n := 1) (H := 1) (fun _ => zeroPiece) x w s wts (fun _ => 1) mu
        (mc := fun _ : Fin 1 => 1) (fun _ _ _ _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero)
        (fun _ _ _ _ _ => 0) (fun _ _ _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) ∧
      [[(0 : Fin 1)]].flatten.Perm (List.finRange 1) ∧
      lin ∈ HoldErrors.weights_of_pieces M (fun _ : Fin 1 => zeroPiece.row) ∧
      out ∈ runAt M false (fun _ => zeroPiece) s wts (mc := fun _ : Fin 1 => 1)
        (fun _ _ _ _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero) mu float64Zero
        (fun _ => float64Zero) (fun _ _ => float64Zero) [[0]] lin ∧
      NoEvents M (fun _ => zeroPiece) s wts mu (fun _ _ (_ : Fin 1) => float64Zero) lin out.W := by
  have x1 : ∀ a, |x a| ≤ 1 := fun a => G.rule.1 a
  have w1 : ∀ a, |w a| ≤ 1 := fun a => by
    rw [abs_of_nonneg (le_trans (by norm_num) (G.low a))]
    exact (G.high a).trans (by norm_num)
  set s : Fin 20 → Float64Val := fun a => lit M (x a) with hs
  set wts : Fin 20 → Float64Val := fun a => lit M (w a) with hwts
  have node : ∀ a, (s a).IsFin ∧ |(s a).val - x a| ≤ 21 / 10 ^ 16 := fun a => near M (x1 a)
  have weight : ∀ a, (wts a).IsFin ∧ |(wts a).val - w a| ≤ 21 / 10 ^ 16 := fun a => near M (w1 a)
  obtain ⟨mu, muf, mul4, muh⟩ := four_pi M
  have vz : vec (fun (_ : Fin 1) (_ : Fin 1) => ((float64Zero, float64Zero) : ComplexF)) = 0 := by
    have cz : ComplexF.val (float64Zero, float64Zero) = 0 := by
      apply Complex.ext <;> simp [ComplexF.val, val_float64Zero]
    unfold vec; simp only [cz]; rfl
  obtain ⟨lin, hlin⟩ := HoldErrors.weights_of_pieces.exists_result M (fun _ : Fin 1 => zeroPiece.row)
    (fun _ => zero_ok)
  obtain ⟨Af, Bf, -, hBA, A1, -, -⟩ := line_facts M (fun _ : Fin 1 => zeroPiece.row) lin hlin 0 zero_ok
  have sv : ∀ a, |(s a).val| ≤ 1 := fun a => by
    have h1 : |x a| ≤ 99313 / 100000 := G.node a
    have h2 := abs_sub_abs_le_abs_sub (s a).val (x a)
    have h3 := (node a).2.trans (show (21 : ℝ) / 10 ^ 16 ≤ 1 / 1000 by norm_num)
    linarith
  have wv : ∀ a, 1 / 100 ≤ (wts a).val ∧ (wts a).val ≤ 1 := fun a => by
    have h3 := abs_le.1 ((weight a).2.trans (show (21 : ℝ) / 10 ^ 16 ≤ 1 / 1000 by norm_num))
    have h4 := G.low a
    have h5 := G.high a
    constructor <;> linarith [h3.1, h3.2]
  have jz := fun v : Fin (20 * 20) => jac_zero M (lin 0) (s (finProdFinEquiv.symm v).1)
    (wts (finProdFinEquiv.symm v).1) (wts (finProdFinEquiv.symm v).2) Af Bf hBA A1 (node _).1 (sv _) (weight _).1
    (weight _).1 (wv _).1 (wv _).2 (wv _).1 (wv _).2
  have J0 : weightAt M lin (fun _ => zeroPiece) s wts = fun _ _ => float64Zero := by
    funext p v
    have e : p = 0 := Subsingleton.elim _ _
    subst e
    exact (jz v).1
  have mz : M.mul_rn float64Zero float64Zero = float64Zero :=
    zm M isFin_float64Zero isFin_float64Zero (by rw [val_float64Zero, mul_zero])
  obtain ⟨r, hr⟩ := piece_zero M
  obtain ⟨b, hb⟩ : ∃ b, b ∈ _quadrature.e2 M (n := 1) (fun _ => r.2.2) := by
    unfold _quadrature.e2
    exact Prog.exists_bind (torch.exists_sum M _) fun _ _ => Prog.exists_pure _
  obtain ⟨gs, hgs⟩ := torch.exists_sum M (fun _ : Fin 1 => r.1)
  obtain ⟨W, hW⟩ := torch.exists_sum M (fun _ : Fin (20 * 20) => float64Zero)
  have Wz : W.IsFin ∧ W.val = 0 := err.sum_zero M hW fun _ => ⟨isFin_float64Zero, val_float64Zero⟩
  obtain ⟨t, ht⟩ : ∃ t, t ∈ _quadrature.tail M (n := 1) (nm := 1) float64Zero (fun _ _ => float64Zero)
      (fun _ => W) (fun _ => mu) := by
    unfold _quadrature.tail
    exact Prog.exists_bind (torch.exists_sum M _) fun _ _ => Prog.exists_pure _
  refine ⟨s, wts, fun _ => mu, lin, ⟨fun _ _ => b, fun _ _ => gs, 1, float64Zero, fun _ => W, fun _ => t,
    fun _ _ => float64Zero⟩, ?_, by decide, hlin, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num,
      fun _ => ⟨zero_good, zero_ok, le_of_eq val_float64Zero.symm, by
        show float64Zero.val ≤ 1
        rw [val_float64Zero]; norm_num⟩,
      G, node, weight, fun _ => ⟨le_rfl, by norm_num⟩,
      fun _ => ⟨muf, by
        show 4 * Real.pi * ((1 : ℕ) : ℝ) ≤ mu.val
        rw [Nat.cast_one, mul_one]; exact mul4, by
        show mu.val ≤ 4 * Real.pi * ((1 : ℕ) : ℝ) * (1 + 2 / 10 ^ 15)
        rw [Nat.cast_one, mul_one]; exact muh⟩,
      fun _ _ _ => continuous_const, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl,
      fun _ _ _ s' t' _ _ _ _ => by simp [poly], fun _ _ _ _ => by
        show ‖vec (fun (_ : Fin 1) (_ : Fin 1) => ((float64Zero, float64Zero) : ComplexF)) - 0‖ ≤ 0
        rw [vz, sub_zero, norm_zero],
      fun _ _ _ => ⟨isFin_float64Zero, le_of_eq val_float64Zero.symm, by
        show (2 : ℝ) * 0 + 0 ≤ float64Zero.val
        rw [val_float64Zero]; norm_num⟩,
      fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  · unfold runAt
    rw [J0]
    refine Prog.mem_bind.2 ⟨fun _ _ _ => r, Prog.mem_each.2 fun _ => Prog.mem_each.2 fun _ =>
      Prog.mem_each.2 fun _ => hr, ?_⟩
    refine Prog.mem_bind.2 ⟨fun _ _ => b, Prog.mem_each.2 fun _ => Prog.mem_each.2 fun _ => hb, ?_⟩
    refine Prog.mem_bind.2 ⟨fun _ _ => gs, Prog.mem_each.2 fun _ => Prog.mem_each.2 fun _ => hgs, ?_⟩
    refine Prog.mem_bind.2 ⟨fun _ => W, Prog.mem_each.2 fun _ => hW, ?_⟩
    refine Prog.mem_bind.2 ⟨fun _ => t, Prog.mem_each.2 fun _ => ht, ?_⟩
    refine Prog.mem_bind.2 ⟨fun _ _ => float64Zero, ?_, ?_⟩
    · simp [Prog.mem_pure]
    · rw [Prog.mem_pure]
  · refine ⟨fun p v => ?_, fun p a κ => ?_⟩
    · have e : p = 0 := Subsingleton.elim _ _
      subst e
      exact (jz v).2
    try dsimp only
    have r0 : M.mul_rn float64Zero W = float64Zero :=
      zm M isFin_float64Zero Wz.1 (by rw [val_float64Zero, zero_mul])
    refine ⟨quiet_of (Or.inl (by rw [val_float64Zero, mul_zero])), quiet_of (Or.inl ?_), quiet_of (Or.inl ?_)⟩
    · rw [mz, val_float64Zero, zero_mul]
    · show (M.mul_rn (M.mul_rn float64Zero float64Zero) W).val * mu.val = 0
      rw [mz, r0, val_float64Zero, zero_mul]

end HoldErrors._quadrature

end holds.enclosures
