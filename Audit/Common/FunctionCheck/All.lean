import Audit.Common.FunctionCheck.Exp
import Audit.Common.FunctionCheck.SinCos
import Audit.Common.FunctionCheck.Rows
import Audit.Common.FunctionCheck.RowsReal
import Audit.Common.FunctionCheck.RowsAngle
import Audit.Common.FunctionCheck.RowsComplexFun
import Audit.Common.FunctionCheck.RowsComplexAlg

/-!
# The parts joined: what a passed entry says, for all eighteen rows

The files `Rows...lean` take Theorems E and SC as hypotheses. Here `theoremE` and `theoremSC` are put in, so the theorems
below have no hypothesis but the rounding model `M` and what is said of the entry itself. `limitOf` is the script's
`limit(k)`; the theorems `..._need` say: an entry that passes with this limit has a relative error of at most `k u`.
`log2` has no `k`: its row gives an absolute error of at most `1 + 2^-20`. For the complex product and quotient `..._need_loss` is
the same for an entry that passes by the fixed loss near 0.
-/

open NSOrbit NSOrbit.KitFloat

namespace Common.FunctionCheck

/-! ### The rows without hypotheses -/

section
variable (M : ArithModel)

theorem rowExp : RowExp M := row_exp (theoremE M)
theorem rowCosh : RowCosh M := row_cosh (theoremE M)
theorem rowLog : RowLog M := row_log (theoremE M)
theorem rowLog2 : RowLog2 M := row_log2
theorem rowSin : RowSin M := row_sin (theoremSC M)
theorem rowCos : RowCos M := row_cos (theoremSC M)
theorem rowTan : RowTan M := row_tan (theoremSC M)
theorem rowModulus : RowModulus M := row_modulus
theorem rowLog1p : RowLog1p M := row_log1p (theoremE M)
theorem rowPow : RowPow M := row_pow (theoremE M)
theorem rowAngle : RowAngle M := row_angle (theoremSC M)
theorem rowAcos : RowAcos M := row_acos (theoremSC M)
theorem rowAsin : RowAsin M := row_asin (theoremSC M)
theorem rowCexp : RowCexp M := row_cexp (theoremE M) (theoremSC M)
theorem rowCsin : RowCsin M := row_csin (theoremE M) (theoremSC M)
theorem rowCsqrt : RowCsqrt M := row_csqrt
theorem rowCmul : RowCmul M := row_cmul
theorem rowCdiv : RowCdiv M := row_cdiv

/-! ### The limit of the script -/

open Classical in
/-- `limit(k) = min(k * U * SLACK, NEAR)`, with `U = 2^-53`, `SLACK = 1 - 2^-10`, `NEAR = 2^-45`. -/
noncomputable def limitOf (k : Float64Val) : Float64Val :=
  let a := M.mul_rn (M.mul_rn k (fc_pow2 M (-53))) (lit M (1 - (2 : ℝ) ^ (-10 : ℤ)))
  if (fc_pow2 M (-45)).lt a then fc_pow2 M (-45) else a

end

variable {M : ArithModel}

private lemma lt_iff {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : a.lt b ↔ a.val < b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact Iff.rfl

/-- `k 2^-53` is a double for a double `k ≥ 1`. -/
private lemma unit_repr {k : ℝ} (hk : IsFloat64Unbounded k) (k1 : 1 ≤ k) : IsFloat64Unbounded (k * (2 : ℝ) ^ (-53 : ℤ)) := by
  obtain ⟨m, e, hm, -, rfl⟩ := hk
  refine ⟨m, e + -53, hm, ?_, by rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]⟩
  have m1 : (m : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by
    have h1 : m ≤ 2 ^ 53 - 1 := (le_abs_self m).trans hm
    have h2 : (m : ℝ) ≤ ((2 ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast h1
    exact h2.trans (by norm_num)
  have h3 := k1.trans (mul_le_mul_of_nonneg_right m1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e))
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_zero (2 : ℝ)] at h3
  have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
  omega

/-- The limit is a number between 0 and `2^-45`, and at most `k u (1 - 2^-10)` with one rounding. -/
theorem limitOf_spec {k : Float64Val} (hk : k.IsFin) (k1 : 1 ≤ k.val) :
    Lim (limitOf M k) ∧ (limitOf M k).val ≤ k.val * u * (1 - (2 : ℝ) ^ (-10 : ℤ)) * (1 + u) := by
  have u0 := u_nonneg
  have ue : (2 : ℝ) ^ (-53 : ℤ) = u := by unfold u; norm_num
  obtain ⟨f53, v53⟩ := fc_pow2_exact (M := M) (n := -53) (by norm_num) (by norm_num)
  obtain ⟨f45, v45⟩ := fc_pow2_exact (M := M) (n := -45) (by norm_num) (by norm_num)
  obtain ⟨fs, vs⟩ := lit_exact (M := M) (x := 1 - (2 : ℝ) ^ (-10 : ℤ)) (by
    have h := isFloat64_dyadic (m := 1023) (e := -10) (by norm_num) (by norm_num) (by norm_num)
    have e : ((1023 : ℤ) : ℝ) * (2 : ℝ) ^ (-10 : ℤ) = 1 - (2 : ℝ) ^ (-10 : ℤ) := by norm_num
    rwa [e] at h)
  have kmax := abs_val_le_omegaMax hk
  have kp : 0 ≤ k.val := by linarith
  have u1 : u ≤ 1 := by unfold u; norm_num
  have ku0 : 0 ≤ k.val * u := mul_nonneg kp u0
  have ku : k.val * u ≤ omegaMax := by
    have := mul_le_mul_of_nonneg_left u1 kp
    have := le_abs_self k.val
    linarith
  have f1 : (M.mul_rn k (fc_pow2 M (-53))).IsFin :=
    mul_fin hk f53 (by rw [v53, ue, abs_of_nonneg ku0]; exact ku)
  have v1 : (M.mul_rn k (fc_pow2 M (-53))).val = k.val * u := by
    rw [mul_rn_val M f1, v53, rn_of_unbounded M (unit_repr (isFloat64Unbounded_val hk) k1), ue]
  have s0 : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-10 : ℤ) := by norm_num
  have s1 : 1 - (2 : ℝ) ^ (-10 : ℤ) ≤ (1 : ℝ) := by norm_num
  have p0 : 0 ≤ k.val * u * (1 - (2 : ℝ) ^ (-10 : ℤ)) := mul_nonneg ku0 s0
  have f2 : (M.mul_rn (M.mul_rn k (fc_pow2 M (-53))) (lit M (1 - (2 : ℝ) ^ (-10 : ℤ)))).IsFin := by
    refine mul_fin f1 fs ?_
    rw [v1, vs, abs_of_nonneg p0]
    exact (mul_le_of_le_one_right ku0 s1).trans ku
  have v2 := mul_rn_val M f2
  rw [v1, vs] at v2
  have big_ : (2 : ℝ) ^ (-1022 : ℤ) ≤ k.val * u * (1 - (2 : ℝ) ^ (-10 : ℤ)) := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (-54 : ℤ) ≤ u * (1 - (2 : ℝ) ^ (-10 : ℤ)) := by unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_right k1 (mul_nonneg u0 s0)
    calc _ ≤ 1 * (u * (1 - (2 : ℝ) ^ (-10 : ℤ))) := by rw [one_mul]; exact h1.trans h2
      _ ≤ k.val * (u * (1 - (2 : ℝ) ^ (-10 : ℤ))) := h3
      _ = _ := by ring
  have up := rn_le_of_normal M big_
  have lo := rn_nonneg M p0
  rw [← v2] at up lo
  unfold limitOf
  dsimp only
  split_ifs with c
  · refine ⟨⟨f45, by rw [v45]; positivity, by rw [v45]⟩, ?_⟩
    have := (lt_iff f45 f2).1 c
    exact this.le.trans (by linarith)
  · refine ⟨⟨f2, lo, ?_⟩, by linarith⟩
    have h := not_lt.1 (fun h => c ((lt_iff f45 f2).2 h))
    rwa [v45] at h

/-- Claim (V) at the script's own limit: the error is at most `k u`. -/
theorem need_of_limit {v k : Float64Val} {d T : ℝ} (hk : k.IsFin) (k1 : 1 ≤ k.val) (hT : 0 ≤ T)
    (h : Claim v (limitOf M k) d T) : d ≤ k.val * u * T :=
  need_of_claim h hT k1 (limitOf_spec hk k1).2

/-- The same where the row chooses between two limits. -/
private lemma need_ite {c : Prop} [Decidable c] {v k k' : Float64Val} {d T : ℝ} (hk : k.IsFin) (k1 : 1 ≤ k.val)
    (hk' : k'.IsFin) (k1' : 1 ≤ k'.val) (hT : 0 ≤ T) (h : Claim v (if c then limitOf M k' else limitOf M k) d T) :
    d ≤ (if c then k' else k).val * u * T := by
  split_ifs at h ⊢
  · exact need_of_limit hk' k1' hT h
  · exact need_of_limit hk k1 hT h

/-- The same with three limits. -/
private lemma need_ite3 {c c' : Prop} [Decidable c] [Decidable c'] {v k kr kb : Float64Val} {d T : ℝ} (hk : k.IsFin)
    (k1 : 1 ≤ k.val) (hkr : kr.IsFin) (kr1 : 1 ≤ kr.val) (hkb : kb.IsFin) (kb1 : 1 ≤ kb.val) (hT : 0 ≤ T)
    (h : Claim v (if c then limitOf M kb else if c' then limitOf M kr else limitOf M k) d T) :
    d ≤ (if c then kb else if c' then kr else k).val * u * T := by
  split_ifs at h ⊢
  · exact need_of_limit hkb kb1 hT h
  · exact need_of_limit hkr kr1 hT h
  · exact need_of_limit hk k1 hT h

/-- A number up to the limit itself keeps the need too. -/
private lemma claim_self {l : Float64Val} {d T : ℝ} (hl : Lim l)
    (h : d ≤ (l.val * (1 + (2 : ℝ) ^ (-30 : ℤ)) + (2 : ℝ) ^ (-64 : ℤ)) * T) : Claim l l d T :=
  ⟨hl.fin, hl.nonneg, le_rfl, h⟩

/-- `y` is `t` up to a loss of `loss` units `2^-1074` in each part and a rest of `k u T`. -/
def NeedLoss (loss k : ℝ) (y t : ℂ) (T : ℝ) : Prop := ∃ d : ℂ,
  |d.re| ≤ loss * etaMin * (1 + (2 : ℝ) ^ (-100 : ℤ)) ∧ |d.im| ≤ loss * etaMin * (1 + (2 : ℝ) ^ (-100 : ℤ)) ∧
  ‖y - t - d‖ ≤ k * u * T

/-! ### A passed entry has its need -/

section
variable {k x y : Float64Val} (hk : k.IsFin) (k1 : 1 ≤ k.val)
include hk k1

theorem exp_need (h : (o_exp M x y (limitOf M k)).code = .pass) :
    |y.val - Real.exp x.val| ≤ k.val * u * Real.exp x.val :=
  need_of_limit hk k1 (Real.exp_pos _).le ((rowExp M x y _ (limitOf_spec hk k1).1).1 h).2.2

theorem cosh_need (h : (o_cosh M x y (limitOf M k)).code = .pass) :
    |y.val - Real.cosh x.val| ≤ k.val * u * Real.cosh x.val :=
  need_of_limit hk k1 (Real.cosh_pos _).le ((rowCosh M x y _ (limitOf_spec hk k1).1).1 h).2.2

theorem log_need (h : (o_log M x y (limitOf M k)).code = .pass) :
    |y.val - Real.log x.val| ≤ k.val * u * |Real.log x.val| :=
  need_of_limit hk k1 (abs_nonneg _) ((rowLog M x y _ (limitOf_spec hk k1).1).1 h).2.2.2

theorem sin_need (h : (o_sin M x y (limitOf M k)).code = .pass) :
    |y.val - Real.sin x.val| ≤ k.val * u * |Real.sin x.val| :=
  need_of_limit hk k1 (abs_nonneg _) ((rowSin M x y _ (limitOf_spec hk k1).1).1 h).2.2

theorem cos_need (h : (o_cos M x y (limitOf M k)).code = .pass) :
    |y.val - Real.cos x.val| ≤ k.val * u * |Real.cos x.val| :=
  need_of_limit hk k1 (abs_nonneg _) ((rowCos M x y _ (limitOf_spec hk k1).1).1 h).2.2

theorem tan_need (h : (o_tan M x y (limitOf M k)).code = .pass) :
    |y.val - Real.tan x.val| ≤ k.val * u * |Real.tan x.val| :=
  need_of_limit hk k1 (abs_nonneg _) ((rowTan M x y _ (limitOf_spec hk k1).1).1 h).2.2

theorem modulus_need {p q loss : Float64Val} (hl : loss.IsFin ∧ (loss.val = 0 ∨ 1 ≤ loss.val ∧ loss.val ≤ 16))
    (h : (o_modulus M p q y (limitOf M k) loss).code = .pass) :
    |y.val - Real.sqrt (p.val ^ 2 + q.val ^ 2)| ≤ k.val * u * Real.sqrt (p.val ^ 2 + q.val ^ 2) :=
  need_of_limit hk k1 (Real.sqrt_nonneg _) ((rowModulus M p q y _ loss (limitOf_spec hk k1).1 hl).1 h).2.2.2

theorem log1p_need (h : (o_log1p M x y (limitOf M k)).code = .pass) :
    |y.val - Real.log (1 + x.val)| ≤ k.val * u * |Real.log (1 + x.val)| :=
  need_of_limit hk k1 (abs_nonneg _) ((rowLog1p M x y _ (limitOf_spec hk k1).1).1 h).2.2.2

/-- For every guess `y0`. -/
theorem pow_need {p y0 : Float64Val} (h : (o_pow M x p y y0 (limitOf M k)).code = .pass) :
    |y.val - x.val ^ p.val| ≤ k.val * u * |x.val ^ p.val| :=
  need_of_limit hk k1 (abs_nonneg _) ((rowPow M x p y y0 _ (limitOf_spec hk k1).1).1 h).2.2

/-- `atan2` and `angle`; `sX`, `sY`, `sy` are the sign bits of `X`, `Y`, `y`. -/
theorem angle_need {X Y : Float64Val} {sX sY sy : Bool} (hX : SignBit sX X) (hY : SignBit sY Y) (hy : SignBit sy y)
    (h : (atan_at M X Y y (limitOf M k) sX sY sy).code = .pass) :
    |y.val - trueAngle X.val Y.val sY| ≤ k.val * u * |trueAngle X.val Y.val sY| :=
  need_of_limit hk k1 (abs_nonneg _) ((rowAngle M X Y y _ sX sY sy (limitOf_spec hk k1).1 hX hY hy).1 h).2.2.2

theorem acos_need (h : (o_acos M x y (limitOf M k)).code = .pass) :
    |y.val - Real.arccos x.val| ≤ k.val * u * Real.arccos x.val :=
  need_of_limit hk k1 (Real.arccos_nonneg _) ((rowAcos M x y _ (limitOf_spec hk k1).1).1 h).2.2.2

theorem asin_need (h : (o_asin M x y (limitOf M k)).code = .pass) :
    |y.val - Real.arcsin x.val| ≤ k.val * u * |Real.arcsin x.val| :=
  need_of_limit hk k1 (abs_nonneg _) ((rowAsin M x y _ (limitOf_spec hk k1).1).1 h).2.2.2

theorem cexp_need {a Y : ComplexF} (h : (o_cexp M a Y (limitOf M k)).code = .pass) :
    ‖Y.val - Complex.exp a.val‖ ≤ k.val * u * ‖Complex.exp a.val‖ :=
  need_of_limit hk k1 (norm_nonneg _) ((rowCexp M a Y _ (limitOf_spec hk k1).1).1 h).2.2

/-- Complex sine and cosine, against `cosh b`; `kb` is the need for `b = 0`. -/
theorem csin_need {kb : Float64Val} (hkb : kb.IsFin) (kb1 : 1 ≤ kb.val) {cosine : Bool} {a Y : ComplexF}
    (h : (o_csin M cosine a Y (limitOf M k) (limitOf M kb) false).code = .pass) :
    ‖Y.val - (if cosine then Complex.cos a.val else Complex.sin a.val)‖ ≤
      (if a.2.val = 0 then kb else k).val * u * Real.cosh a.2.val :=
  need_ite hk k1 hkb kb1 (Real.cosh_pos _).le
    (((rowCsin M cosine a Y _ _ false (limitOf_spec hk k1).1 (limitOf_spec hkb kb1).1).1 h).2.2.2.1 rfl)

theorem csqrt_need {a Y : ComplexF} {sa sy : Bool} (ha : SignBit sa a.2) (hy : SignBit sy Y.2)
    (h : (o_csqrt M a Y (limitOf M k) sa sy).code = .pass) :
    ‖Y.val - trueRoot a.val sa‖ ≤ k.val * u * ‖trueRoot a.val sa‖ :=
  need_of_limit hk k1 (norm_nonneg _) ((rowCsqrt M a Y _ sa sy (limitOf_spec hk k1).1 ha hy).1 h).2.2

/-- `kr` is the need for a real factor. -/
theorem cmul_need {kr loss : Float64Val} (hkr : kr.IsFin) (kr1 : 1 ≤ kr.val) (hl : SmallLoss loss) {acx bcx : Bool}
    {a b Y : ComplexF} (h : (o_cmul M acx bcx a b Y (limitOf M k) (limitOf M kr) loss).code = .pass) :
    ‖Y.val - a.val * b.val‖ ≤ (if acx = false ∨ bcx = false then kr else k).val * u * (‖a.val‖ * ‖b.val‖) :=
  need_ite hk k1 hkr kr1 (by positivity)
    ((rowCmul M acx bcx a b Y _ _ loss (limitOf_spec hk k1).1 (limitOf_spec hkr kr1).1 hl).1 h).2.2.2

theorem cmul_need_loss {kr loss : Float64Val} (hkr : kr.IsFin) (kr1 : 1 ≤ kr.val) (hl : SmallLoss loss)
    {acx bcx : Bool} {a b Y : ComplexF}
    (h : (o_cmul M acx bcx a b Y (limitOf M k) (limitOf M kr) loss).code = .byLoss) :
    NeedLoss loss.val (if acx = false ∨ bcx = false then kr else k).val Y.val (a.val * b.val)
      (‖a.val‖ * ‖b.val‖) := by
  have lk := (limitOf_spec (M := M) hk k1).1
  have lr := (limitOf_spec (M := M) hkr kr1).1
  obtain ⟨d, d0, d1, d2⟩ := ((rowCmul M acx bcx a b Y _ _ loss lk lr hl).2.1 h).2.2.2
  exact ⟨d, d0, d1, need_ite hk k1 hkr kr1 (by positivity) (claim_self (by split_ifs <;> assumption) d2)⟩

/-- Quotient and `1/c`; `kr` is the need for a real divisor, `kb` the need if both imaginary parts are 0. -/
theorem cdiv_need {kr kb loss : Float64Val} (hkr : kr.IsFin) (kr1 : 1 ≤ kr.val) (hkb : kb.IsFin) (kb1 : 1 ≤ kb.val)
    (hl : SmallLoss loss) {recip bcx : Bool} {a b Y : ComplexF}
    (h : (o_cdiv M recip bcx a b Y (limitOf M k) (limitOf M kr) (limitOf M kb) loss).code = .pass) :
    let z : ComplexF := if recip then (float64One, float64Zero) else a
    ‖Y.val - z.val / b.val‖ ≤ (if z.2.val = 0 ∧ b.2.val = 0 then kb else if recip = false ∧ bcx = false then kr else k).val
      * u * ‖z.val / b.val‖ := by
  intro z
  exact need_ite3 hk k1 hkr kr1 hkb kb1 (norm_nonneg _)
    ((rowCdiv M recip bcx a b Y _ _ _ loss (limitOf_spec hk k1).1 (limitOf_spec hkr kr1).1
      (limitOf_spec hkb kb1).1 hl).1 h).2.2.2.2.2

theorem cdiv_need_loss {kr kb loss : Float64Val} (hkr : kr.IsFin) (kr1 : 1 ≤ kr.val) (hkb : kb.IsFin)
    (kb1 : 1 ≤ kb.val) (hl : SmallLoss loss) {recip bcx : Bool} {a b Y : ComplexF}
    (h : (o_cdiv M recip bcx a b Y (limitOf M k) (limitOf M kr) (limitOf M kb) loss).code = .byLoss) :
    let z : ComplexF := if recip then (float64One, float64Zero) else a
    NeedLoss loss.val (if z.2.val = 0 ∧ b.2.val = 0 then kb else if recip = false ∧ bcx = false then kr else k).val
      Y.val (z.val / b.val) ‖z.val / b.val‖ := by
  intro z
  have lk := (limitOf_spec (M := M) hk k1).1
  have lr := (limitOf_spec (M := M) hkr kr1).1
  have lb := (limitOf_spec (M := M) hkb kb1).1
  obtain ⟨d, d0, d1, d2⟩ := ((rowCdiv M recip bcx a b Y _ _ _ loss lk lr lb hl).2.1 h).2.2.2.2.2.2
  exact ⟨d, d0, d1, need_ite3 hk k1 hkr kr1 hkb kb1 (norm_nonneg _) (claim_self (by split_ifs <;> assumption) d2)⟩

end

/-- The second test of the complex sine and cosine (`holds/covers.py`): its need has no `k`. -/
theorem csin_need_alt {lim limB0 : Float64Val} (hl : Lim lim) (hb : Lim limB0) {cosine : Bool} {a Y : ComplexF}
    (h : (o_csin M cosine a Y lim limB0 true).code = .pass) :
    let t := if cosine then Complex.cos a.val else Complex.sin a.val
    ‖Y.val - t‖ ≤ 9 * u * Real.cosh a.2.val + 20 * u * ‖t‖ :=
  ((rowCsin M cosine a Y _ _ true hl hb).1 h).2.2.2.2 rfl

/-- **What the check gives for `holds/covers.py:211`.** If an entry passes or is accepted, then the bound holds *if the
argument and the value are finite*. This is word for word the assumption that `torch.ccos` and `torch.csin` make in
`Audit/holds/covers.lean`. Of a value that is not finite nothing is said here; `Disc.__init__` gives such a centre a
radius that is not finite. -/
theorem csin_line211 {lim limB0 : Float64Val} (hl : Lim lim) (hb : Lim limB0) {cosine : Bool} {a Y : ComplexF}
    (h : (o_csin M cosine a Y lim limB0 true).code = .pass ∨ (o_csin M cosine a Y lim limB0 true).code = .notFinite) :
    let t := if cosine then Complex.cos a.val else Complex.sin a.val
    a.IsFin → Y.IsFin → ‖Y.val - t‖ ≤ 9 * u * Real.cosh a.2.val + 20 * u * ‖t‖ := by
  intro t fa fY
  rcases h with h | h
  · exact csin_need_alt hl hb h
  · exact absurd fY ((rowCsin M cosine a Y _ _ true hl hb).2 h fa).1

/-! ### The hypotheses can hold

One instance of each hypothesis on limits, losses and sign bits. -/

example : Lim (limitOf M float64One) := (limitOf_spec isFin_float64One val_float64One.ge).1
example : SmallLoss float64Zero := ⟨isFin_float64Zero, Or.inl val_float64Zero⟩
example : SmallLoss float64One := ⟨isFin_float64One, Or.inr (Or.inr val_float64One)⟩
example : SignBit false float64Zero ∧ SignBit true float64Zero := by
  simp only [SignBit, val_float64Zero, lt_irrefl, false_imp_iff, and_self]

end Common.FunctionCheck

#print axioms Common.FunctionCheck.rowExp
#print axioms Common.FunctionCheck.rowCosh
#print axioms Common.FunctionCheck.rowLog
#print axioms Common.FunctionCheck.rowLog2
#print axioms Common.FunctionCheck.rowSin
#print axioms Common.FunctionCheck.rowCos
#print axioms Common.FunctionCheck.rowTan
#print axioms Common.FunctionCheck.rowModulus
#print axioms Common.FunctionCheck.rowLog1p
#print axioms Common.FunctionCheck.rowPow
#print axioms Common.FunctionCheck.rowAngle
#print axioms Common.FunctionCheck.rowAcos
#print axioms Common.FunctionCheck.rowAsin
#print axioms Common.FunctionCheck.rowCexp
#print axioms Common.FunctionCheck.rowCsin
#print axioms Common.FunctionCheck.rowCsqrt
#print axioms Common.FunctionCheck.rowCmul
#print axioms Common.FunctionCheck.rowCdiv
#print axioms Common.FunctionCheck.exp_need
#print axioms Common.FunctionCheck.cosh_need
#print axioms Common.FunctionCheck.log_need
#print axioms Common.FunctionCheck.sin_need
#print axioms Common.FunctionCheck.cos_need
#print axioms Common.FunctionCheck.tan_need
#print axioms Common.FunctionCheck.modulus_need
#print axioms Common.FunctionCheck.log1p_need
#print axioms Common.FunctionCheck.pow_need
#print axioms Common.FunctionCheck.angle_need
#print axioms Common.FunctionCheck.acos_need
#print axioms Common.FunctionCheck.asin_need
#print axioms Common.FunctionCheck.cexp_need
#print axioms Common.FunctionCheck.csin_need
#print axioms Common.FunctionCheck.csin_need_alt
#print axioms Common.FunctionCheck.csin_line211
#print axioms Common.FunctionCheck.csqrt_need
#print axioms Common.FunctionCheck.cmul_need
#print axioms Common.FunctionCheck.cmul_need_loss
#print axioms Common.FunctionCheck.cdiv_need
#print axioms Common.FunctionCheck.cdiv_need_loss
