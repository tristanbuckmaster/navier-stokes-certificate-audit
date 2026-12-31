import Audit.Common.Library

/-!
# `defect/projected.py`, pieces: the sides of a cell and their held values

Page: `projected.md`, `ring_pieces`. Helpers for `ProjectedPiecesRing.lean` and `ProjectedPiecesArea.lean`.

Here: the functions of the host (Python and NumPy) with their specification, the six sides of a cell, the function
`edge` of lines 65-73, the relation of a held side to the exact side, and the fact that the difference of two sides
is monotone in the angle.

**Specification of the host functions** (L7, L10, the page allows 4u): a relative error `4u`, and an absolute error
`etaMin` for results near 0. `sin 0` is exactly 0 (IEEE and the C library). `tan` is only assumed to be finite.
`Host.nearest` shows that the specification can be satisfied.
-/

open NSOrbit NSOrbit.KitFloat Common Real

namespace defect.projected.Pieces

/-! ### Numbers -/

lemma u_hi : u ≤ 1112 / 10 ^ 19 := by unfold u; norm_num

lemma u_lo : 1110 / 10 ^ 19 ≤ u := by unfold u; norm_num

lemma ten_two (n : ℕ) : (10 : ℝ) ^ (3 * n) ≤ 2 ^ (10 * n) := by
  rw [pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) n

lemma eta_small : etaMin ≤ 1 / 10 ^ 250 := by
  unfold etaMin
  rw [zpow_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [show (1074 : ℤ) = ((1074 : ℕ) : ℤ) from rfl, zpow_natCast]
  exact (pow_le_pow_right₀ (by norm_num) (by norm_num : 250 ≤ 3 * 84)).trans
    ((ten_two 84).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))

lemma big_le : (10 : ℝ) ^ 300 ≤ omegaMax := by
  refine le_trans ?_ (two_zpow_le_omegaMax (e := 1000) (by norm_num))
  rw [show (1000 : ℤ) = ((1000 : ℕ) : ℤ) from rfl, zpow_natCast]
  exact (pow_le_pow_right₀ (by norm_num) (by norm_num : 300 ≤ 3 * 100)).trans
    ((ten_two 100).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))

lemma big_add : (10 : ℝ) ^ 250 + 1 ≤ 10 ^ 300 := by
  have h : (1 : ℝ) ≤ 10 ^ 250 := one_le_pow₀ (by norm_num)
  calc (10 : ℝ) ^ 250 + 1 ≤ 10 ^ 250 * 10 := by linarith
    _ = 10 ^ 251 := (pow_succ _ _).symm
    _ ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)

lemma litv (M : ArithModel) {x : ℝ} (hx : |x| ≤ 10 ^ 300) : (lit M x).IsFin ∧ (lit M x).val = M.rn x :=
  lit_val M (hx.trans big_le)

lemma rn_near (M : ArithModel) (x : ℝ) : |M.rn x - x| ≤ u * |x| + etaMin := by
  have h := abs_rn_sub_le M x
  have h0 := etaMin_nonneg
  linarith

lemma rn_lo (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : x * (1 - u) - etaMin ≤ M.rn x := by
  have h := (abs_le.1 (rn_near M x)).1
  rw [abs_of_nonneg hx] at h
  linarith

lemma rn_hi (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : M.rn x ≤ x * (1 + u) + etaMin := by
  have h := (abs_le.1 (rn_near M x)).2
  rw [abs_of_nonneg hx] at h
  linarith

/-- A rounded number of size at least `1/10^250`: no absolute part. -/
lemma rn_two (M : ArithModel) {x : ℝ} (hx : 1 / 10 ^ 250 ≤ x) : x * (1 - u) ≤ M.rn x ∧ M.rn x ≤ x * (1 + u) := by
  have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := by
    refine le_trans ?_ hx
    rw [zpow_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [show (1022 : ℤ) = ((1022 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact (pow_le_pow_right₀ (by norm_num) (by norm_num : 250 ≤ 3 * 84)).trans
      ((ten_two 84).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have a := rn_ge_of_normal M h
  have b := rn_le_of_normal M h
  constructor
  · linarith
  · linarith

lemma add_lit (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    M.add_rn a b = lit M (a.val + b.val) := add_rn_finite M ha hb

lemma sub_lit (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    M.sub_rn a b = lit M (a.val - b.val) := sub_rn_finite M ha hb

lemma mul_lit (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    M.mul_rn a b = lit M (a.val * b.val) := mul_rn_finite M ha hb

lemma div_lit (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : b.val ≠ 0) :
    M.div_rn a b = lit M (a.val / b.val) := div_rn_finite M ha hb h

lemma sub_posInf_left (M : ArithModel) {b : Float64Val} (hb : b.IsFin) : M.sub_rn .posInf b = .posInf := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  rw [M.sub_rn_eq]
  rfl

lemma sub_posInf_right (M : ArithModel) {a : Float64Val} (ha : a.IsFin) : M.sub_rn a .posInf = .negInf := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin ha
  rw [M.sub_rn_eq]
  rfl

lemma le_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : a.le b ↔ a.val ≤ b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact Iff.rfl

lemma not_posInf_le {b : Float64Val} (hb : b.IsFin) : ¬ Float64Val.le .posInf b := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact id

/-! ### The functions of the host -/

/-- `math.sin`, `math.cos`, `math.tan` of Python; `np.hypot`, `np.arctan2` of NumPy. -/
structure Host where
  sin : ℝ → Float64Val
  cos : ℝ → Float64Val
  tan : ℝ → Float64Val
  hyp : ℝ → ℝ → Float64Val
  atan2 : ℝ → ℝ → Float64Val

/-- The angle of the point with `ρ = a` and `z = b`: the exact `atan2(a, b)`. -/
noncomputable def angle (a b : ℝ) : ℝ := Complex.arg ⟨b, a⟩

structure HostOk (H : Host) : Prop where
  sin : ∀ x, (H.sin x).IsFin ∧ |(H.sin x).val - Real.sin x| ≤ 4 * u * |Real.sin x| + etaMin
  sin_zero : (H.sin 0).val = 0
  cos : ∀ x, (H.cos x).IsFin ∧ |(H.cos x).val - Real.cos x| ≤ 4 * u * |Real.cos x| + etaMin
  tan : ∀ x, (H.tan x).IsFin
  hyp : ∀ a b : ℝ, |a| ≤ 10 ^ 100 → |b| ≤ 10 ^ 100 → (H.hyp a b).IsFin ∧
    |(H.hyp a b).val - Real.sqrt (a ^ 2 + b ^ 2)| ≤ 4 * u * Real.sqrt (a ^ 2 + b ^ 2) + etaMin
  atan2 : ∀ a b, (H.atan2 a b).IsFin ∧ |(H.atan2 a b).val - angle a b| ≤ 4 * u * |angle a b| + etaMin

/-- The host that rounds every exact value to the nearest double. -/
noncomputable def Host.nearest (M : ArithModel) : Host where
  sin x := lit M (Real.sin x)
  cos x := lit M (Real.cos x)
  tan _ := float64One
  hyp a b := lit M (Real.sqrt (a ^ 2 + b ^ 2))
  atan2 a b := lit M (angle a b)

lemma lit_near (M : ArithModel) {y : ℝ} (hy : |y| ≤ 10 ^ 300) :
    (lit M y).IsFin ∧ |(lit M y).val - y| ≤ 4 * u * |y| + etaMin := by
  obtain ⟨f, v⟩ := litv M hy
  refine ⟨f, ?_⟩
  rw [v]
  have h := rn_near M y
  have h1 : 0 ≤ u * |y| := mul_nonneg u_nonneg (abs_nonneg _)
  linarith

theorem Host.nearest_ok (M : ArithModel) : HostOk (Host.nearest M) := by
  have one : (1 : ℝ) ≤ 10 ^ 300 := one_le_pow₀ (by norm_num)
  refine ⟨fun x => lit_near M ((Real.abs_sin_le_one x).trans one), ?_,
    fun x => lit_near M ((Real.abs_cos_le_one x).trans one), fun _ => isFin_float64One, fun a b ha hb => ?_,
    fun a b => ?_⟩
  · show (lit M (Real.sin 0)).val = 0
    rw [Real.sin_zero, (litv M (x := 0) (by simp)).2, rn_zero]
  · have h0 := Real.sqrt_nonneg (a ^ 2 + b ^ 2)
    have h1 : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
      rw [Real.sqrt_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      have := mul_nonneg (abs_nonneg a) (abs_nonneg b)
      have ea := sq_abs a
      have eb := sq_abs b
      linarith [show (|a| + |b|) ^ 2 = |a| ^ 2 + 2 * (|a| * |b|) + |b| ^ 2 by ring]
    have h2 : (10 : ℝ) ^ 100 + 10 ^ 100 ≤ 10 ^ 300 := by
      have k0 : (0 : ℝ) ≤ 10 ^ 100 := by positivity
      calc (10 : ℝ) ^ 100 + 10 ^ 100 ≤ 10 ^ 100 * 10 := by linarith
        _ = 10 ^ 101 := (pow_succ _ _).symm
        _ ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 := lit_near M (y := Real.sqrt (a ^ 2 + b ^ 2)) (by
      rw [abs_of_nonneg h0]; exact h1.trans ((add_le_add ha hb).trans h2))
    rwa [abs_of_nonneg h0] at h3
  · refine lit_near M ((Complex.abs_arg_le_pi _).trans ?_)
    have h : (4 : ℝ) ≤ 10 ^ 300 := le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num))
    exact Real.pi_le_four.trans h

/-! ### The angle of a point of the quarter plane -/

lemma angle_facts {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a ∨ 0 < b) :
    0 ≤ angle a b ∧ angle a b ≤ π / 2 ∧ Real.sin (angle a b) = a / Real.sqrt (a ^ 2 + b ^ 2) ∧
      Real.cos (angle a b) = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hz : (⟨b, a⟩ : ℂ) ≠ 0 := by
    intro e
    have h1 : b = 0 := congrArg Complex.re e
    have h2 : a = 0 := congrArg Complex.im e
    rcases h with h | h <;> linarith
  have hn : ‖(⟨b, a⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    ring
  unfold angle
  refine ⟨Complex.arg_nonneg_iff.2 ha, Complex.arg_le_pi_div_two_iff.2 (Or.inl hb), ?_, ?_⟩
  · rw [Complex.sin_arg, hn]
  · rw [Complex.cos_arg hz, hn]

/-! ### The sides -/

inductive Kind
  | const
  | rho
  | zed
  deriving DecidableEq

structure Side where
  kind : Kind
  v : Float64Val

/-- A side value that the program meets: a finite double, 0 or at least `1e-12`, at most `1e100`. -/
def RadOk (v : Float64Val) : Prop := v.IsFin ∧ (v.val = 0 ∨ 1 / 10 ^ 12 ≤ v.val) ∧ v.val ≤ 10 ^ 100

lemma RadOk.nonneg {v} (h : RadOk v) : 0 ≤ v.val := by
  rcases h.2.1 with h | h
  · exact h.symm.le
  · exact le_trans (by positivity) h

/-- The exact value of a side at an angle. (At an angle where the sine or cosine is 0 this is 0 and not `+∞`;
the statements avoid such angles.) -/
noncomputable def sv (s : Side) (θ : ℝ) : ℝ :=
  match s.kind with
  | .const => s.v.val
  | .rho => s.v.val / Real.sin θ
  | .zed => s.v.val / Real.cos θ

/-- `edge`, lines 65-73. -/
noncomputable def edge (M : ArithModel) (H : Host) (s : Side) (θ : ℝ) : Float64Val :=
  match s.kind with
  | .const => s.v
  | .rho => if 0 < (H.sin θ).val then M.div_rn s.v (H.sin θ) else .posInf
  | .zed => if (lit M (1 / 10 ^ 15)).val < (H.cos θ).val then M.div_rn s.v (H.cos θ) else .posInf

/-- The quotient of `edge`: the held divisor is near `D`, and `D` is near `D'`. -/
lemma quot_spec (M : ArithModel) {v d D D' : ℝ} (hv : v = 0 ∨ 1 / 10 ^ 12 ≤ v) (hv1 : v ≤ 10 ^ 100)
    (hD : 1 / 10 ^ 101 ≤ D) (hD1 : D ≤ 1) (dl : D * (1 - 5 * u) ≤ d) (dh : d ≤ D * (1 + 5 * u))
    (e1 : D ≤ D') (e2 : D' * (1 - 1 / 10 ^ 27) ≤ D) :
    (lit M (v / d)).IsFin ∧ (1 - 7 * u) * (v / D') ≤ (lit M (v / d)).val ∧
      (lit M (v / d)).val ≤ (1 + 7 * u) * (v / D') ∧ (lit M (v / d)).val ≤ 10 ^ 250 := by
  have hu := u_nonneg
  have hu1 := u_hi
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have D'0 : 0 < D' := lt_of_lt_of_le D0 e1
  have d_lo : D / 2 ≤ d := by
    have h : D * (1 / 2) ≤ D * (1 - 5 * u) := mul_le_mul_of_nonneg_left (by linarith) D0.le
    linarith
  have d0 : 0 < d := lt_of_lt_of_le (by linarith) d_lo
  have d_hi : d ≤ 2 := by
    have h : D * (1 + 5 * u) ≤ 1 * 2 := mul_le_mul hD1 (by linarith) (by linarith) zero_le_one
    linarith
  rcases hv with hv | hv
  · have e : (lit M (v / d)).val = 0 := by
      rw [hv, zero_div, (litv M (x := 0) (by simp)).2, rn_zero]
    have f : (lit M (v / d)).IsFin := by rw [hv, zero_div]; exact (litv M (by simp)).1
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [e, hv]; simp
    · rw [e, hv]; simp
    · rw [e]; positivity
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have q_lo : 1 / 10 ^ 12 / 2 ≤ v / d := div_le_div₀ v0.le hv d0 d_hi
  have q_hi : v / d ≤ 10 ^ 100 / (1 / 10 ^ 101 / 2) :=
    div_le_div₀ (by positivity) hv1 (by positivity) (le_trans (by linarith) d_lo)
  have q_hi' : v / d ≤ 2 * 10 ^ 201 := q_hi.trans (le_of_eq (by norm_num))
  have q0 : 0 < v / d := div_pos v0 d0
  have big : (2 : ℝ) * 10 ^ 201 * 2 ≤ 10 ^ 250 := by norm_num
  have big' : (10 : ℝ) ^ 250 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f, ev⟩ := litv M (x := v / d) (by
    rw [abs_of_pos q0]
    exact q_hi'.trans ((le_mul_of_one_le_right (by positivity) one_le_two).trans (big.trans big')))
  have r := rn_two M (x := v / d) (le_trans (by norm_num) q_lo)
  have w0 : 0 < v / D' := div_pos v0 D'0
  have eq : v / d * d = v := div_mul_cancel₀ v d0.ne'
  have eW : v / D' * D' = v := div_mul_cancel₀ v D'0.ne'
  generalize hq : v / d = q at *
  generalize hw : v / D' = w at *
  have A : w ≤ q * (1 + 5 * u) := by
    have h1 : d ≤ D' * (1 + 5 * u) := dh.trans (mul_le_mul_of_nonneg_right e1 (by linarith))
    have h2 : q * d ≤ q * (D' * (1 + 5 * u)) := mul_le_mul_of_nonneg_left h1 q0.le
    have h3 : w * D' ≤ (q * (1 + 5 * u)) * D' := by
      rw [eW, ← eq]
      linarith
    exact le_of_mul_le_mul_right h3 D'0
  have B : q * (1 - 51 / 10 * u) ≤ w := by
    have h1 : D' * (1 - 51 / 10 * u) ≤ d := by
      have h2 : D' * (1 - 51 / 10 * u) ≤ D' * ((1 - 1 / 10 ^ 27) * (1 - 5 * u)) := by
        refine mul_le_mul_of_nonneg_left ?_ D'0.le
        have h3 := u_lo
        have h4 : (1 : ℝ) / 10 ^ 27 ≤ u / 10 := le_trans (by norm_num) (div_le_div_of_nonneg_right h3 (by norm_num))
        have h5 : 0 ≤ u * (1 / 10 ^ 27) := mul_nonneg hu (by positivity)
        linarith
      have h6 : D' * (1 - 1 / 10 ^ 27) * (1 - 5 * u) ≤ D * (1 - 5 * u) :=
        mul_le_mul_of_nonneg_right e2 (by linarith)
      linarith
    have h7 : q * (D' * (1 - 51 / 10 * u)) ≤ q * d := mul_le_mul_of_nonneg_left h1 q0.le
    have h8 : (q * (1 - 51 / 10 * u)) * D' ≤ w * D' := by
      rw [eW, ← eq]
      linarith
    exact le_of_mul_le_mul_right h8 D'0
  have uu : u * u ≤ u * (1 / 10 ^ 10) := mul_le_mul_of_nonneg_left (by linarith) hu
  have vlo : (1 - 7 * u) * w ≤ (lit M q).val := by
    rw [ev]
    have h1 : (1 - 7 * u) * w ≤ (1 - 7 * u) * (q * (1 + 5 * u)) := mul_le_mul_of_nonneg_left A (by linarith)
    have h2 : q * ((1 - 7 * u) * (1 + 5 * u)) ≤ q * (1 - u) := by
      refine mul_le_mul_of_nonneg_left ?_ q0.le
      linarith [mul_nonneg hu hu]
    linarith [r.1]
  have vhi : (lit M q).val ≤ (1 + 7 * u) * w := by
    rw [ev]
    have h1 : (1 + 7 * u) * (q * (1 - 51 / 10 * u)) ≤ (1 + 7 * u) * w := mul_le_mul_of_nonneg_left B (by linarith)
    have h2 : q * (1 + u) ≤ q * ((1 + 7 * u) * (1 - 51 / 10 * u)) := by
      refine mul_le_mul_of_nonneg_left ?_ q0.le
      linarith
    linarith [r.2]
  refine ⟨f, vlo, vhi, ?_⟩
  rw [ev]
  have h1 : q * (1 + u) ≤ 2 * 10 ^ 201 * 2 := mul_le_mul q_hi' (by linarith) (by linarith) (by positivity)
  exact r.2.trans (h1.trans big)

/-- The held value of a side. It is `+∞` only for `v/sin 0` and for `v/cos` next to `π/2`; else it is finite and
within `7u` of the exact side, taken at the angle cut off at `π/2`. -/
lemma edge_spec (M : ArithModel) {H : Host} (hH : HostOk H) (s : Side) (hs : RadOk s.v) (e : ℝ)
    (he : e = 0 ∨ 1 / 10 ^ 100 ≤ e) (he1 : e ≤ π / 2 + 1 / 10 ^ 14) :
    (edge M H s e = .posInf ∧ ((s.kind = .rho ∧ e = 0) ∨ (s.kind = .zed ∧ Real.cos e ≤ 2 / 10 ^ 15))) ∨
    ((edge M H s e).IsFin ∧ (1 - 7 * u) * sv s (min e (π / 2)) ≤ (edge M H s e).val ∧
      (edge M H s e).val ≤ (1 + 7 * u) * sv s (min e (π / 2)) ∧ 0 ≤ sv s (min e (π / 2)) ∧
      (edge M H s e).val ≤ 10 ^ 250 ∧ (s.kind = .rho → 0 < e) ∧ (s.kind = .zed → e < π / 2)) := by
  have hu := u_nonneg
  have hu1 := u_hi
  have hη := eta_small
  have hη0 := etaMin_nonneg
  have e0 : 0 ≤ e := by
    rcases he with h | h
    · exact h.symm.le
    · exact le_trans (by positivity) h
  have v0 := hs.nonneg
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_lt_d2
  have m0 : 0 ≤ min e (π / 2) := le_min e0 (by linarith)
  have m1 : min e (π / 2) ≤ π / 2 := min_le_right _ _
  obtain ⟨k, v⟩ := s
  simp only at hs v0
  have vbig : v.val ≤ 10 ^ 250 := hs.2.2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  cases k
  · refine Or.inr ⟨hs.1, ?_, ?_, ?_, vbig, fun h => (by cases h), fun h => (by cases h)⟩
    · show (1 - 7 * u) * v.val ≤ v.val
      exact mul_le_of_le_one_left v0 (by linarith)
    · show v.val ≤ (1 + 7 * u) * v.val
      exact le_mul_of_one_le_left v0 (by linarith)
    · exact v0
  · rcases he with he | he
    · refine Or.inl ⟨?_, Or.inl ⟨rfl, he⟩⟩
      show (if 0 < (H.sin e).val then M.div_rn v (H.sin e) else .posInf) = .posInf
      rw [if_neg]
      rw [he, hH.sin_zero]
      exact lt_irrefl _
    have epos : 0 < e := lt_of_lt_of_le (by positivity) he
    have key : 1 / 10 ^ 101 ≤ Real.sin e ∧ Real.sin e ≤ Real.sin (min e (π / 2)) ∧
        Real.sin (min e (π / 2)) * (1 - 1 / 10 ^ 27) ≤ Real.sin e := by
      have small : (1 : ℝ) / 10 ^ 101 ≤ 2 / π * (1 / 10 ^ 100) := by
        have h1 : (1 : ℝ) / 2 ≤ 2 / π := by
          rw [le_div_iff₀ Real.pi_pos]; linarith
        refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
        norm_num
      rcases le_total e (π / 2) with h | h
      · rw [min_eq_left h]
        refine ⟨?_, le_rfl, ?_⟩
        · have h1 := Real.mul_le_sin e0 h
          exact small.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans h1)
        · have h1 : 0 ≤ Real.sin e := Real.sin_nonneg_of_nonneg_of_le_pi e0 (by linarith)
          exact mul_le_of_le_one_right h1 (by norm_num)
      · rw [min_eq_right h, Real.sin_pi_div_two, one_mul]
        have h1 : Real.sin e = Real.cos (e - π / 2) := by rw [Real.cos_sub_pi_div_two]
        have h2 : 1 - (e - π / 2) ^ 2 / 2 ≤ Real.cos (e - π / 2) := Real.one_sub_sq_div_two_le_cos
        have h3 : (e - π / 2) ^ 2 ≤ (1 / 10 ^ 14) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h4 : 1 - 1 / 10 ^ 27 ≤ Real.sin e := by
          rw [h1]
          refine le_trans ?_ h2
          have h5 : ((1 : ℝ) / 10 ^ 14) ^ 2 / 2 ≤ 1 / 10 ^ 27 := by norm_num
          linarith
        refine ⟨le_trans (by norm_num) h4, Real.sin_le_one _, h4⟩
    obtain ⟨k1, k2, k3⟩ := key
    have sp : 0 < Real.sin e := lt_of_lt_of_le (by positivity) k1
    have h := (hH.sin e).2
    rw [abs_of_pos sp] at h
    have tiny : etaMin ≤ u * Real.sin e := by
      have h1 : (1 : ℝ) / 10 ^ 250 ≤ (1110 / 10 ^ 19) * (1 / 10 ^ 101) := by norm_num
      exact hη.trans (h1.trans (mul_le_mul u_lo k1 (by positivity) hu))
    have held_lo : Real.sin e * (1 - 5 * u) ≤ (H.sin e).val := by
      have := (abs_le.1 h).1
      linarith
    have held_hi : (H.sin e).val ≤ Real.sin e * (1 + 5 * u) := by
      have := (abs_le.1 h).2
      linarith
    have held0 : 0 < (H.sin e).val := lt_of_lt_of_le (mul_pos sp (by linarith)) held_lo
    have q := quot_spec M hs.2.1 hs.2.2 k1 (Real.sin_le_one e) held_lo held_hi k2 k3
    have ed : edge M H ⟨.rho, v⟩ e = lit M (v.val / (H.sin e).val) := by
      show (if 0 < (H.sin e).val then M.div_rn v (H.sin e) else .posInf) = _
      rw [if_pos held0, div_lit M hs.1 (hH.sin e).1 held0.ne']
    refine Or.inr ?_
    rw [ed]
    exact ⟨q.1, q.2.1, q.2.2.1, div_nonneg v0 (sp.le.trans k2), q.2.2.2, fun _ => epos, fun h => (by cases h)⟩
  · have thr := litv M (x := 1 / 10 ^ 15) (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)))
    have tr := rn_two M (x := 1 / 10 ^ 15) (by norm_num)
    rw [← thr.2] at tr
    have ch := (hH.cos e).2
    have c1 := Real.abs_cos_le_one e
    by_cases hc : (lit M (1 / 10 ^ 15)).val < (H.cos e).val
    swap
    · refine Or.inl ⟨?_, Or.inr ⟨rfl, ?_⟩⟩
      · show (if (lit M (1 / 10 ^ 15)).val < (H.cos e).val then M.div_rn v (H.cos e) else .posInf) = .posInf
        rw [if_neg hc]
      · by_contra hn
        have hn' : 2 / 10 ^ 15 < Real.cos e := lt_of_not_ge hn
        have cp : 0 < Real.cos e := lt_trans (by positivity) hn'
        rw [abs_of_pos cp] at ch
        have h1 := (abs_le.1 ch).1
        have h2 : u * Real.cos e ≤ (1 / 100) * Real.cos e := mul_le_mul_of_nonneg_right (by linarith) cp.le
        have h3 : (1 : ℝ) / 10 ^ 250 ≤ 1 / 10 ^ 30 := by norm_num
        have h4 : (1 : ℝ) / 10 ^ 15 * (1 + u) ≤ 1 / 10 ^ 15 * (11 / 10) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h5 := le_of_not_gt hc
        have h6 := tr.2
        have h7 : (1 : ℝ) / 10 ^ 15 * (11 / 10) + 1 / 10 ^ 30 < 2 / 10 ^ 15 * (96 / 100) := by norm_num
        linarith
    have held0 : 9 / 10 ^ 16 < (H.cos e).val := by
      refine lt_of_le_of_lt ?_ hc
      refine le_trans ?_ tr.1
      have h1 : (1 : ℝ) / 10 ^ 15 * (99 / 100) ≤ 1 / 10 ^ 15 * (1 - u) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact le_trans (by norm_num) h1
    have cp : 8 / 10 ^ 16 < Real.cos e := by
      by_contra hn
      have hn' : Real.cos e ≤ 8 / 10 ^ 16 := le_of_not_gt hn
      have h1 := (abs_le.1 ch).2
      rcases le_total (Real.cos e) 0 with h0 | h0
      · rw [abs_of_nonpos h0] at h1
        have h2 : u * (-Real.cos e) ≤ (1 / 100) * (-Real.cos e) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h3 : (1 : ℝ) / 10 ^ 250 < 9 / 10 ^ 16 := by norm_num
        linarith
      · rw [abs_of_nonneg h0] at h1
        have h2 : u * Real.cos e ≤ (1 / 100) * Real.cos e := mul_le_mul_of_nonneg_right (by linarith) h0
        have h3 : (1 : ℝ) / 10 ^ 250 ≤ 1 / 10 ^ 30 := by norm_num
        have h4 : (8 : ℝ) / 10 ^ 16 * (105 / 100) + 1 / 10 ^ 30 < 9 / 10 ^ 16 := by norm_num
        linarith
    have c0 : 0 < Real.cos e := lt_trans (by positivity) cp
    have elt : e < π / 2 := by
      by_contra hn
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt hn) (by linarith)
      linarith
    rw [abs_of_pos c0] at ch
    have tiny : etaMin ≤ u * Real.cos e := by
      have h1 : (1 : ℝ) / 10 ^ 250 ≤ (1110 / 10 ^ 19) * (8 / 10 ^ 16) := by norm_num
      exact hη.trans (h1.trans (mul_le_mul u_lo cp.le (by positivity) hu))
    have held_lo : Real.cos e * (1 - 5 * u) ≤ (H.cos e).val := by
      have := (abs_le.1 ch).1
      linarith
    have held_hi : (H.cos e).val ≤ Real.cos e * (1 + 5 * u) := by
      have := (abs_le.1 ch).2
      linarith
    have q := quot_spec M hs.2.1 hs.2.2 (D' := Real.cos e) (le_trans (by norm_num) cp.le) (Real.cos_le_one e)
      held_lo held_hi le_rfl (mul_le_of_le_one_right c0.le (by norm_num))
    have h0 : (H.cos e).val ≠ 0 := (lt_trans (by positivity) held0).ne'
    have ed : edge M H ⟨.zed, v⟩ e = lit M (v.val / (H.cos e).val) := by
      show (if (lit M (1 / 10 ^ 15)).val < (H.cos e).val then M.div_rn v (H.cos e) else .posInf) = _
      rw [if_pos hc, div_lit M hs.1 (hH.cos e).1 h0]
    have mm : min e (π / 2) = e := min_eq_left elt.le
    refine Or.inr ?_
    rw [ed, mm]
    exact ⟨q.1, q.2.1, q.2.2.1, div_nonneg v0 c0.le, q.2.2.2, fun h => (by cases h), fun _ => elt⟩

/-! ### The difference of two sides is monotone -/

/-- On `[t0, t1]` below `π/2` the difference of two sides goes up, or it goes down. -/
lemma diff_dir (a b : Side) (ha : 0 ≤ a.v.val) (hb : 0 ≤ b.v.val) {t0 t1 : ℝ} (h0 : 0 ≤ t0) (h1 : t1 < π / 2)
    (hr : a.kind = .rho ∨ b.kind = .rho → 0 < t0) :
    (∀ x y, t0 ≤ x → x ≤ y → y ≤ t1 → sv a x - sv b x ≤ sv a y - sv b y) ∨
    (∀ x y, t0 ≤ x → x ≤ y → y ≤ t1 → sv a y - sv b y ≤ sv a x - sv b x) := by
  obtain ⟨α, β, γ, form, sign, hβ⟩ : ∃ α β γ : ℝ,
      (∀ x, sv a x - sv b x = α + β * (Real.sin x)⁻¹ + γ * (Real.cos x)⁻¹) ∧
      ((β ≤ 0 ∧ 0 ≤ γ) ∨ (0 ≤ β ∧ γ ≤ 0)) ∧ (β ≠ 0 → 0 < t0) := by
    obtain ⟨ak, av⟩ := a
    obtain ⟨bk, bv⟩ := b
    simp only at ha hb hr
    cases ak <;> cases bk
    · exact ⟨av.val - bv.val, 0, 0, fun x => by simp [sv], Or.inl ⟨le_rfl, le_rfl⟩, fun h => absurd rfl h⟩
    · exact ⟨av.val, -bv.val, 0, fun x => by simp [sv]; ring, Or.inl ⟨neg_nonpos.2 hb, le_rfl⟩,
        fun _ => hr (Or.inr rfl)⟩
    · exact ⟨av.val, 0, -bv.val, fun x => by simp [sv]; ring, Or.inr ⟨le_rfl, neg_nonpos.2 hb⟩,
        fun h => absurd rfl h⟩
    · exact ⟨-bv.val, av.val, 0, fun x => by simp [sv]; ring, Or.inr ⟨ha, le_rfl⟩, fun _ => hr (Or.inl rfl)⟩
    · refine ⟨0, av.val - bv.val, 0, fun x => by simp [sv]; ring, ?_, fun _ => hr (Or.inl rfl)⟩
      rcases le_total av.val bv.val with h | h
      · exact Or.inl ⟨sub_nonpos.2 h, le_rfl⟩
      · exact Or.inr ⟨sub_nonneg.2 h, le_rfl⟩
    · exact ⟨0, av.val, -bv.val, fun x => by simp [sv]; ring, Or.inr ⟨ha, neg_nonpos.2 hb⟩,
        fun _ => hr (Or.inl rfl)⟩
    · exact ⟨-bv.val, 0, av.val, fun x => by simp [sv]; ring, Or.inl ⟨le_rfl, ha⟩, fun h => absurd rfl h⟩
    · exact ⟨0, -bv.val, av.val, fun x => by simp [sv]; ring, Or.inl ⟨neg_nonpos.2 hb, ha⟩,
        fun _ => hr (Or.inr rfl)⟩
    · refine ⟨0, 0, av.val - bv.val, fun x => by simp [sv]; ring, ?_, fun h => absurd rfl h⟩
      rcases le_total av.val bv.val with h | h
      · exact Or.inr ⟨le_rfl, sub_nonpos.2 h⟩
      · exact Or.inl ⟨le_rfl, sub_nonneg.2 h⟩
  have pi0 := Real.pi_pos
  have q : ∀ x y, t0 ≤ x → x ≤ y → y ≤ t1 → (Real.cos x)⁻¹ ≤ (Real.cos y)⁻¹ := by
    intro x y hx hxy hy
    have cy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have c : Real.cos y ≤ Real.cos x := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hxy
    exact inv_anti₀ cy c
  have p : ∀ x y, 0 < t0 → t0 ≤ x → x ≤ y → y ≤ t1 → (Real.sin y)⁻¹ ≤ (Real.sin x)⁻¹ := by
    intro x y t hx hxy hy
    have sx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s : Real.sin x ≤ Real.sin y := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hxy
    exact inv_anti₀ sx s
  have pβ : ∀ x y, t0 ≤ x → x ≤ y → y ≤ t1 → β ≤ 0 → β * (Real.sin x)⁻¹ ≤ β * (Real.sin y)⁻¹ := by
    intro x y hx hxy hy h
    by_cases hz : β = 0
    · simp [hz]
    · exact mul_le_mul_of_nonpos_left (p x y (hβ hz) hx hxy hy) h
  have pβ' : ∀ x y, t0 ≤ x → x ≤ y → y ≤ t1 → 0 ≤ β → β * (Real.sin y)⁻¹ ≤ β * (Real.sin x)⁻¹ := by
    intro x y hx hxy hy h
    by_cases hz : β = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (p x y (hβ hz) hx hxy hy) h
  rcases sign with ⟨sb, sg⟩ | ⟨sb, sg⟩
  · refine Or.inl fun x y hx hxy hy => ?_
    rw [form, form]
    exact add_le_add (add_le_add le_rfl (pβ x y hx hxy hy sb)) (mul_le_mul_of_nonneg_left (q x y hx hxy hy) sg)
  · refine Or.inr fun x y hx hxy hy => ?_
    rw [form, form]
    exact add_le_add (add_le_add le_rfl (pβ' x y hx hxy hy sb)) (mul_le_mul_of_nonpos_left (q x y hx hxy hy) sg)

/-- So the difference is largest at an end. -/
lemma diff_le (a b : Side) (ha : 0 ≤ a.v.val) (hb : 0 ≤ b.v.val) {t0 t1 θ c : ℝ} (h0 : 0 ≤ t0) (h1 : t1 < π / 2)
    (hr : a.kind = .rho ∨ b.kind = .rho → 0 < t0) (hθ0 : t0 ≤ θ) (hθ1 : θ ≤ t1)
    (c0 : sv a t0 - sv b t0 ≤ c) (c1 : sv a t1 - sv b t1 ≤ c) : sv a θ - sv b θ ≤ c := by
  rcases diff_dir a b ha hb h0 h1 hr with h | h
  · exact (h θ t1 hθ0 hθ1 le_rfl).trans c1
  · exact (h t0 θ le_rfl hθ0 hθ1).trans c0

end defect.projected.Pieces
