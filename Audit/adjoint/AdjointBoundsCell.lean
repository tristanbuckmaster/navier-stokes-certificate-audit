import Audit.adjoint.AdjointModulus

/-!
# `adjoint/adjoint_defect.py`: `cell_bounds`, the columns THETA, PHI and FLUX

Page: `adjoint_defect.md`, section `cell_bounds`: the rows THETA, PHI, FLUX of its table. Lines 448-464.
This is NOT the contract of `cell_bounds`. In other files: the inner function `hardy` (`AdjointBoundsHardy*.lean`), the
column GROWTH (`AdjointBoundsGrowth.lean`) and the last step of ROUNDING (`AdjointBoundsRounding.lean`). REMAINDER,
VALUE, GRADIENT, SHARP, SHARP_ROUNDING and the inner functions `analysis`, `analysis_diagonal`, `add` have no
statement in Lean.

Also not in Lean: the branch where an integrand is missing in `wts` (it is exactly 0 then, `plan_cell`); that the sums
in the statement are `|Θ|²`, `|∇Φ|²`, `|f|²`; that the rule with its upper weights bounds the integral.

Per node `n`, per slot (0 to 20) and key: the program holds the ball of the amplitude of a potential as `mid`, `rad`
(from `amplitudes`), and `pair` is 1 or 2. `q`, `r` are the first numbers at the node, the three weights are the held
upper weights. `Assume.torch.sum` is a sum in some order, the division by a number is one rounded operation, `**2` is
a rounded product.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts

/-- Line 449: `((mid.abs() * (1 + 4 U) + rad) ** 2) * pair`. The number `1 + 4 U` is exact. -/
noncomputable def cell_bounds.square (M : ArithModel) (mid : ComplexF) (rad pair : Float64Val) : Prog Float64Val := do
  let m ← torch_modulus mid
  let h := M.add_rn (M.mul_rn m (lit M (1 + 4 * u))) rad
  pure (M.mul_rn (M.mul_rn h h) pair)

/-- Lines 449, the sum over the keys. -/
noncomputable def cell_bounds.sq (M : ArithModel) {K : ℕ} (mid : Fin K → ComplexF) (rad pair : Fin K → Float64Val) :
    Prog Float64Val := do
  let t ← Prog.each fun k => cell_bounds.square M (mid k) (rad k) (pair k)
  Assume.torch.sum M t

/-- Line 451: `theta2`. -/
noncomputable def cell_bounds.theta2 (M : ArithModel) (q : Float64Val) (sq : Fin 21 → Float64Val) : Float64Val :=
  M.add_rn (M.div_rn (M.mul_rn q (M.add_rn (sq 3) (sq 4))) float64Two) (sq 5)

/-- Lines 452-453: `phi2`, in the order in which Python adds. -/
noncomputable def cell_bounds.phi2 (M : ArithModel) (q r : Float64Val) (sq : Fin 21 → Float64Val) : Float64Val :=
  let a := M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.mul_rn q (M.add_rn (sq 6) (sq 7))) (sq 9)) (sq 10)) (sq 12))
    (sq 13)
  M.div_rn (M.add_rn (M.add_rn (M.div_rn a float64Two) (sq 8)) (M.mul_rn q (M.add_rn (sq 11) (sq 14))))
    (M.mul_rn r r)

/-- Line 454: `flux2`. -/
noncomputable def cell_bounds.flux2 (M : ArithModel) (q : Float64Val) (sq : Fin 21 → Float64Val) : Float64Val :=
  M.add_rn (M.add_rn (M.div_rn (M.add_rn (M.mul_rn q (M.add_rn (sq 15) (sq 16)))
      (M.mul_rn (M.mul_rn q q) (M.add_rn (sq 18) (sq 19)))) float64Two) (sq 17))
    (M.mul_rn q (sq 20))

/-- Line 457: `S += (v * wts).sum(-1)` into zeros. -/
noncomputable def cell_bounds.column (M : ArithModel) {N : ℕ} (v w : Fin N → Float64Val) : Prog Float64Val := do
  let t ← Assume.torch.sum M fun n => M.mul_rn (v n) (w n)
  pure (M.add_rn float64Zero t)

/-- The three columns of one adjoint on one cell: THETA, PHI, FLUX. -/
noncomputable def cell_bounds.theta_phi_flux (M : ArithModel) {N K : ℕ} (mid : Fin N → Fin 21 → Fin K → ComplexF)
    (rad : Fin N → Fin 21 → Fin K → Float64Val) (pair : Fin K → Float64Val) (q r wθ wφ wf : Fin N → Float64Val) :
    Prog (Float64Val × Float64Val × Float64Val) := do
  let sq ← Prog.each fun n => Prog.each fun s => cell_bounds.sq M (mid n s) (rad n s) pair
  let theta ← cell_bounds.column M (fun n => cell_bounds.theta2 M (q n) (sq n)) wθ
  let phi ← cell_bounds.column M (fun n => cell_bounds.phi2 M (q n) (r n) (sq n)) wφ
  let flux ← cell_bounds.column M (fun n => cell_bounds.flux2 M (q n) (sq n)) wf
  pure (theta, phi, flux)

/-! ### Statement -/

/-- The sum over the keys of `mult |z|^2` for the exact amplitudes `z` of one slot. -/
noncomputable def cell_bounds.exactSq {K : ℕ} (mult : Fin K → ℝ) (z : Fin K → ℂ) : ℝ := ∑ k, mult k * ‖z k‖ ^ 2

/-- "E ≲ S" of the page, with `lambda_c = 10^-110`. -/
def cell_bounds.Below (E : ℝ) (S : Float64Val) : Prop :=
  NonNegOrInf S ∧ (S.IsFin → Real.sqrt E ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * S.val) + 1 / 10 ^ 110)

open cell_bounds in
/-- With at most `10^4` nodes and 2000 keys, enclosures `mid`, `rad` of the exact amplitudes `z`, numbers `q` with exact values
`qe` in `[10^-8, 1]` and radii `R` in `[10^-4, 10^14]` that are held with relative error `2 u`, and held weights that are not below
the exact ones `Wθ, Wφ, Wf <= 1.01 10^60`: each column bounds the sum over the nodes of weight times integrand. -/
def cell_bounds.theta_phi_flux.Contract : Prop :=
  ∀ (M : ArithModel) (N K : ℕ) (mid : Fin N → Fin 21 → Fin K → ComplexF)
    (rad : Fin N → Fin 21 → Fin K → Float64Val) (z : Fin N → Fin 21 → Fin K → ℂ) (pair : Fin K → Float64Val)
    (mult : Fin K → ℝ) (q r wθ wφ wf : Fin N → Float64Val) (qe R Wθ Wφ Wf : Fin N → ℝ),
    N ≤ 10 ^ 4 → K ≤ 2000 →
    (∀ n s k, NonNegOrInf (rad n s k) ∧
      ((mid n s k).IsFin → (rad n s k).IsFin → ‖z n s k - (mid n s k).val‖ ≤ (rad n s k).val)) →
    (∀ k, (mult k = 1 ∨ mult k = 2) ∧ (pair k).IsFin ∧ (pair k).val = mult k) →
    (∀ n, (q n).IsFin ∧ 1 / 10 ^ 8 ≤ qe n ∧ qe n ≤ 1 ∧ (q n).val ≤ 1 ∧ |(q n).val - qe n| ≤ 2 * u * qe n) →
    (∀ n, (r n).IsFin ∧ 1 / 10 ^ 4 ≤ R n ∧ R n ≤ 10 ^ 14 ∧ |(r n).val - R n| ≤ 2 * u * R n) →
    (∀ (W : Fin N → ℝ) (w : Fin N → Float64Val), (W, w) = (Wθ, wθ) ∨ (W, w) = (Wφ, wφ) ∨ (W, w) = (Wf, wf) →
      ∀ n, 0 ≤ W n ∧ W n ≤ 101 / 100 * 10 ^ 60 ∧ NonNegOrInf (w n) ∧ ((w n).IsFin → W n ≤ (w n).val)) →
    ∀ S ∈ theta_phi_flux M mid rad pair q r wθ wφ wf,
      let B := fun n s => exactSq mult (z n s)
      Below (∑ n, Wθ n * (qe n * (B n 3 + B n 4) / 2 + B n 5)) S.1 ∧
      Below (∑ n, Wφ n * (((qe n * (B n 6 + B n 7) + B n 9 + B n 10 + B n 12 + B n 13) / 2 + B n 8 +
        qe n * (B n 11 + B n 14)) / R n ^ 2)) S.2.1 ∧
      Below (∑ n, Wf n * ((qe n * (B n 15 + B n 16) + qe n * qe n * (B n 18 + B n 19)) / 2 + B n 17 +
        qe n * B n 20)) S.2.2

/-! ### Proof -/

/-- `2^-n`. Kept closed, so that Lean never computes the large powers. -/
private noncomputable def tin (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

private lemma tin_nonneg (n : ℕ) : 0 ≤ tin n := by unfold tin; positivity
private lemma tin_anti {m n : ℕ} (h : m ≤ n) : tin n ≤ tin m := by
  unfold tin; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
private lemma tin_add (a b : ℕ) : tin (a + b) = tin a * tin b := by unfold tin; exact pow_add _ _ _
private lemma tin_double (n : ℕ) : tin n = 2 * tin (n + 1) := by unfold tin; rw [pow_succ]; ring
private lemma tin_mul_le {c : ℝ} {k m n : ℕ} (hc : c ≤ 2 ^ k) (h : m + k ≤ n) : c * tin n ≤ tin m := by
  have one : (2 : ℝ) ^ k * tin k = 1 := by
    unfold tin; rw [← mul_pow, mul_inv_cancel₀ (two_ne_zero), one_pow]
  have e : tin n = tin k * tin (n - k) := by rw [← tin_add, Nat.add_sub_cancel' (by omega)]
  refine (mul_le_mul_of_nonneg_right hc (tin_nonneg n)).trans ?_
  rw [e, ← mul_assoc, one, one_mul]
  exact tin_anti (by omega)
private lemma two_neg_tin (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) = tin n := by
  unfold tin; rw [zpow_neg, zpow_natCast, inv_pow]
private lemma eta_tin : etaMin = tin 1074 := by rw [etaMin_eq]; exact two_neg_tin 1074
private lemma min_normal_tin : (2 : ℝ) ^ (-1022 : ℤ) = tin 1022 := two_neg_tin 1022
private lemma u_tin : u = tin 53 := by unfold u tin; norm_num
private lemma min_normal_le {x : ℝ} (h : (1 : ℝ) / 10 ^ 18 ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := by
  rw [min_normal_tin]
  refine (tin_anti (show 60 ≤ 1022 by norm_num)).trans (le_trans ?_ h)
  unfold tin; norm_num
private lemma ten_220 : (10 : ℝ) ^ 220 ≤ 2 ^ 731 := by
  have a : (10 : ℝ) ^ 59 ≤ 2 ^ 196 := by norm_num
  have b : (10 : ℝ) ^ 43 ≤ 2 ^ 143 := by norm_num
  have c := mul_le_mul (pow_le_pow_left₀ (by positivity) a 3) b (by positivity) (by positivity)
  rwa [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at c

attribute [local irreducible] tin

private lemma nonNegOrInf_div_pos (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (bf : b.IsFin)
    (b0 : 0 < b.val) : NonNegOrInf (M.div_rn a b) := by
  cases a with
  | finite x hx =>
    have x0 : 0 ≤ x := ha.2 trivial
    rw [div_rn_finite M (a := .finite x hx) trivial bf b0.ne']
    have q0 : 0 ≤ x / b.val := div_nonneg x0 b0.le
    change NonNegOrInf (roundRNVal M.rn M.rn_mem (x / b.val))
    unfold roundRNVal
    split_ifs with h1 h2
    · exact ⟨by simp, fun _ => rn_nonneg M q0⟩
    · exact ⟨by simp, fun h => h.elim⟩
    · have h0 : x / b.val = 0 := le_antisymm (le_of_not_gt h2) q0
      rw [h0, rn_zero, abs_zero] at h1
      exact absurd omegaMax_nonneg h1
  | posInf =>
    obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin bf
    have y0 : 0 < y := b0
    rw [M.div_rn_posInf_fin_ne y hy y0.ne', if_pos y0]
    exact ⟨by simp, fun h => h.elim⟩
  | negInf => exact absurd rfl ha.1
  | nan =>
    rw [M.div_rn_nan_left]
    exact ⟨by simp, fun h => h.elim⟩

/-- `(1-u)^n` for large `n`. Kept closed: `linarith` would expand the power. -/
private noncomputable def pw (n : ℕ) : ℝ := (1 - u) ^ n

private lemma pw_eq (n : ℕ) : pw n = (1 - u) ^ n := rfl
private lemma pw_nonneg (n : ℕ) : 0 ≤ pw n := pow_nonneg one_sub_u_nonneg _
private lemma pw_anti {m n : ℕ} (h : m ≤ n) : pw n ≤ pw m :=
  pow_le_pow_of_le_one one_sub_u_nonneg one_sub_u_le_one h
private lemma pw_le_pow {m n : ℕ} (h : m ≤ n) : pw n ≤ (1 - u) ^ m := pw_anti h
private lemma pw_add (a b : ℕ) : pw (a + b) = pw a * pw b := pow_add _ _ _
private lemma pw_low (n : ℕ) : 1 - (n : ℝ) * u ≤ pw n := bernoulli_one_sub_u n

attribute [local irreducible] pw

/-- `x` is not negative, and if it is finite it is at least `(1-u)^k E - d`; `E` is not negative. -/
private structure Low (k : ℕ) (d E : ℝ) (x : Float64Val) : Prop where
  nn : NonNegOrInf x
  E0 : 0 ≤ E
  d0 : 0 ≤ d
  low : x.IsFin → pw k * E - d ≤ x.val

private lemma Low.mono {k k' : ℕ} {d d' E : ℝ} {x : Float64Val} (h : Low k d E x) (hk : k ≤ k') (hd : d ≤ d') :
    Low k' d' E x :=
  ⟨h.nn, h.E0, h.d0.trans hd, fun f => by
    have := mul_le_mul_of_nonneg_right (pw_anti hk) h.E0
    linarith [h.low f]⟩

/-- One rounded operation on an exact result that is at least `(1-u)^k E - d`. -/
private lemma step (M : ArithModel) {k : ℕ} {d E a : ℝ} (d0 : 0 ≤ d) (a0 : 0 ≤ a) (h : pw k * E - d ≤ a) :
    pw (k + 1) * E - (d + etaMin) ≤ M.rn a := by
  have l := rn_ge M a0
  have m := mul_le_mul_of_nonneg_left h one_sub_u_nonneg
  have n := mul_le_of_le_one_left d0 one_sub_u_le_one
  have e : (1 - u) * (pw k * E - d) = pw (k + 1) * E - (1 - u) * d := by rw [pw_add, pw_eq 1]; ring
  linarith [etaMin_nonneg]

private lemma Low.add (M : ArithModel) {k : ℕ} {d d' E E' : ℝ} {x y : Float64Val} (h : Low k d E x)
    (h' : Low k d' E' y) : Low (k + 1) (d + d') (E + E') (M.add_rn x y) := by
  refine ⟨nonNegOrInf_add_rn M h.nn h'.nn, add_nonneg h.E0 h'.E0, add_nonneg h.d0 h'.d0, fun f => ?_⟩
  obtain ⟨fx, fy⟩ := add_rn_isFin_args M f
  have l := one_sub_mul_le_add_rn M f (add_nonneg (h.nn.2 fx) (h'.nn.2 fy))
  have m := mul_le_mul_of_nonneg_left (add_le_add (h.low fx) (h'.low fy)) one_sub_u_nonneg
  have n := mul_le_of_le_one_left (add_nonneg h.d0 h'.d0) one_sub_u_le_one
  have e : (1 - u) * (pw k * E - d + (pw k * E' - d')) =
      pw (k + 1) * (E + E') - (1 - u) * (d + d') := by rw [pw_add, pw_eq 1]; ring
  linarith

private lemma Low.half (M : ArithModel) {k : ℕ} {d E : ℝ} {x : Float64Val} (h : Low k d E x) :
    Low (k + 1) (d + etaMin) (E / 2) (M.div_rn x float64Two) := by
  have two : NonNegOrInf float64Two := nonNegOrInf_of_fin isFin_float64Two (by rw [val_float64Two]; norm_num)
  refine ⟨nonNegOrInf_div_pos M h.nn isFin_float64Two (by rw [val_float64Two]; norm_num), div_nonneg h.E0 zero_le_two,
    add_nonneg h.d0 etaMin_nonneg, fun f => ?_⟩
  have fx := div_rn_isFin_left M f
  have x0 := h.nn.2 fx
  rw [div_rn_val M fx isFin_float64Two f, val_float64Two]
  refine step M h.d0 (div_nonneg x0 zero_le_two) ?_
  have := h.low fx
  have e : pw k * (E / 2) = pw k * E / 2 := by ring
  linarith [h.d0]

/-- Multiplication by a held factor `c` in `[0, 1]` that is at least `(1-u)^j c'`. -/
private lemma Low.scale (M : ArithModel) {k j : ℕ} {d E c' : ℝ} {c x : Float64Val} (h : Low k d E x) (cf : c.IsFin)
    (c0 : 0 ≤ c.val) (c1 : c.val ≤ 1) (c'0 : 0 ≤ c') (hc : (1 - u) ^ j * c' ≤ c.val) :
    Low (k + j + 1) (d + etaMin) (c' * E) (M.mul_rn c x) := by
  refine ⟨nonNegOrInf_mul_rn M (nonNegOrInf_of_fin cf c0) h.nn, mul_nonneg c'0 h.E0,
    add_nonneg h.d0 etaMin_nonneg, fun f => ?_⟩
  obtain ⟨-, fx⟩ := mul_rn_isFin_args M f
  have x0 := h.nn.2 fx
  rw [mul_rn_val M f]
  refine step M h.d0 (mul_nonneg c0 x0) ?_
  have h1 := mul_le_mul_of_nonneg_left (h.low fx) c0
  have h2 := mul_le_of_le_one_left h.d0 c1
  have h3 := mul_le_mul_of_nonneg_right hc (mul_nonneg (pw_nonneg k) h.E0)
  have e : pw (k + j) * (c' * E) = (1 - u) ^ j * c' * (pw k * E) := by rw [pw_add, pw_eq j]; ring
  have e' : c.val * (pw k * E - d) = c.val * (pw k * E) - c.val * d := by ring
  linarith

private lemma key_low (M : ArithModel) {mid : ComplexF} {rad pair : Float64Val} {z : ℂ} {mult : ℝ}
    (enc : NonNegOrInf rad ∧ (mid.IsFin → rad.IsFin → ‖z - mid.val‖ ≤ rad.val))
    (hp : (mult = 1 ∨ mult = 2) ∧ pair.IsFin ∧ pair.val = mult) {t : Float64Val}
    (call : t ∈ cell_bounds.square M mid rad pair) :
    NonNegOrInf t ∧ (t.IsFin → (1 - u) ^ 14 * (mult * ‖z‖ ^ 2) - tin 995 ≤ t.val) := by
    have un := u_nonneg
    have ul := u_le
    have c0 := one_sub_u_nonneg
    have c1 := one_sub_u_le_one
    have eta := etaMin_nonneg
    have m0 : 0 ≤ mult := by rcases hp.1 with h | h <;> rw [h] <;> norm_num
    unfold cell_bounds.square at call
    obtain ⟨m, hm, call⟩ := Prog.mem_bind.1 call
    have e := Prog.mem_pure.1 call
    rw [e]
    have four : NonNegOrInf (lit M (1 + 4 * u)) ∧ (lit M (1 + 4 * u)).IsFin ∧ (lit M (1 + 4 * u)).val = 1 + 4 * u := by
      have f : IsFloat64 (1 + 4 * u) := by
        have h := isFloat64Unbounded_dyadic (m := 2 ^ 51 + 1) (e := -51) (by norm_num) (by norm_num)
        have e : ((2 ^ 51 + 1 : ℤ) : ℝ) * 2 ^ (-51 : ℤ) = 1 + 4 * u := by
          unfold u; rw [zpow_neg]; norm_num
        rw [e] at h
        refine ⟨h, ?_⟩
        rw [abs_of_nonneg (by linarith)]
        refine le_trans ?_ two_le_omegaMax
        have : u ≤ 1 / 4 := ul.trans (by norm_num)
        linarith
      have v : lit M (1 + 4 * u) = .finite (1 + 4 * u) f := roundRNVal_eq_self M f
      rw [v]
      exact ⟨nonNegOrInf_of_fin trivial (show (0 : ℝ) ≤ 1 + 4 * u by linarith), trivial, rfl⟩
    set tm := M.mul_rn m (lit M (1 + 4 * u)) with htm
    set h := M.add_rn tm (rad) with hh
    set hq := M.mul_rn h h with hhq
    have tmn : NonNegOrInf tm := nonNegOrInf_mul_rn M hm.1 four.1
    have hn : NonNegOrInf h := nonNegOrInf_add_rn M tmn enc.1
    have hqn : NonNegOrInf hq := nonNegOrInf_mul_rn M hn hn
    have pn : NonNegOrInf (pair) := nonNegOrInf_of_fin hp.2.1 (hp.2.2 ▸ m0)
    refine ⟨nonNegOrInf_mul_rn M hqn pn, fun f => ?_⟩
    obtain ⟨hqf, -⟩ := mul_rn_isFin_args M f
    obtain ⟨hf, -⟩ := mul_rn_isFin_args M (hhq ▸ hqf)
    obtain ⟨tmf, rf⟩ := add_rn_isFin_args M (hh ▸ hf)
    obtain ⟨mf, -⟩ := mul_rn_isFin_args M (htm ▸ tmf)
    obtain ⟨zf, -, big, small⟩ := hm.2 mf
    set a := ‖z‖ with ha
    set c := ‖mid.val‖ with hc
    have a0 : 0 ≤ a := norm_nonneg _
    have c00 : 0 ≤ c := norm_nonneg _
    have rv0 : 0 ≤ rad.val := enc.1.2 rf
    have ac : a ≤ c + rad.val := by
      have h1 := enc.2 zf rf
      have h2 := norm_le_norm_add_norm_sub' (z) mid.val
      linarith
    have mlow : (1 - 5 * u - 4 * u ^ 2) * c - 3 * etaMin ≤ m.val := by
      rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) c with q | q
      · have := (abs_le.1 (big q)).1
        linarith
      · have := (abs_le.1 (small q)).1
        have := mul_nonneg un c00
        have := mul_nonneg (sq_nonneg u) c00
        linarith
    have m00 : 0 ≤ m.val := hm.1.2 mf
    have tv : tm.val = M.rn (m.val * (1 + 4 * u)) := by rw [htm, mul_rn_val M (htm ▸ tmf), four.2.2]
    have tlow := rn_ge M (mul_nonneg m00 (show (0 : ℝ) ≤ 1 + 4 * u by linarith))
    rw [← tv] at tlow
    have tm0 : 0 ≤ tm.val := tmn.2 tmf
    have hlow := one_sub_mul_le_add_rn M (hh ▸ hf : (M.add_rn tm (rad)).IsFin) (add_nonneg tm0 rv0)
    rw [← hh] at hlow
    have u100 : u ≤ 1 / 100 := ul.trans (by norm_num)
    have tc : (1 - 3 * u) * c - 5 * etaMin ≤ tm.val := by
      have k0 : (0 : ℝ) ≤ (1 - u) * (1 + 4 * u) := mul_nonneg c0 (by linarith)
      have h1 := mul_le_mul_of_nonneg_left mlow k0
      have h2 : (1 - 3 * u) * c ≤ (1 - u) * (1 + 4 * u) * ((1 - 5 * u - 4 * u ^ 2) * c) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ c00
        have k1 := mul_nonneg un (show (0 : ℝ) ≤ 1 - 23 * u by linarith)
        have k2 := mul_nonneg (mul_nonneg un un) un
        have k3 := mul_nonneg (mul_nonneg un un) (mul_nonneg un un)
        nlinarith only [k1, k2, k3]
      have h3 : (1 - u) * (1 + 4 * u) * (3 * etaMin) ≤ 4 * etaMin := by
        have : (1 - u) * (1 + 4 * u) ≤ 4 / 3 := by nlinarith [mul_nonneg un un]
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ 3 * etaMin by positivity)
        linarith
      have e1 : (1 - u) * (m.val * (1 + 4 * u)) = (1 - u) * (1 + 4 * u) * m.val := by ring
      have e2 : (1 - u) * (1 + 4 * u) * ((1 - 5 * u - 4 * u ^ 2) * c - 3 * etaMin) =
          (1 - u) * (1 + 4 * u) * ((1 - 5 * u - 4 * u ^ 2) * c) - (1 - u) * (1 + 4 * u) * (3 * etaMin) := by ring
      linarith
    have ha' : (1 - 4 * u) * a - 5 * etaMin ≤ h.val := by
      have h1 : (1 - 3 * u) * a - 5 * etaMin ≤ tm.val + rad.val := by
        have h2 := mul_le_mul_of_nonneg_left ac (show (0 : ℝ) ≤ 1 - 3 * u by linarith)
        have h3 := mul_le_of_le_one_left rv0 (show 1 - 3 * u ≤ 1 by linarith)
        rw [mul_add] at h2
        linarith
      have h4 := mul_le_mul_of_nonneg_left h1 c0
      have h5 : (1 - 4 * u) * a ≤ (1 - u) * ((1 - 3 * u) * a) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ a0
        nlinarith [mul_nonneg un un]
      have h6 : (1 - u) * (5 * etaMin) ≤ 5 * etaMin := mul_le_of_le_one_left (by positivity) c1
      have e : (1 - u) * ((1 - 3 * u) * a - 5 * etaMin) = (1 - u) * ((1 - 3 * u) * a) - (1 - u) * (5 * etaMin) := by
        ring
      linarith
    have h0 : 0 ≤ h.val := hn.2 hf
    have hsq : (1 - 10 * u) * a ^ 2 - tin 1000 ≤ h.val ^ 2 := by
      have k10 : (0 : ℝ) ≤ 1 - 10 * u := by
        have : u ≤ 1 / 100 := u100
        linarith
      rcases le_or_gt (tin 500) a with q | q
      · have tiny : 5 * etaMin ≤ u * a := by
          have h1 : 5 * etaMin ≤ u * tin 500 := by
            rw [eta_tin, u_tin, ← tin_add]
            exact tin_mul_le (k := 3) (by norm_num) (by norm_num)
          exact h1.trans (mul_le_mul_of_nonneg_left q un)
        have h2 : (1 - 5 * u) * a ≤ h.val := by linarith
        have h3 := pow_le_pow_left₀ (mul_nonneg (show (0 : ℝ) ≤ 1 - 5 * u by linarith) a0) h2 2
        have h4 : (1 - 10 * u) * a ^ 2 ≤ ((1 - 5 * u) * a) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg u]) (sq_nonneg a)
        have := tin_nonneg 1000
        linarith
      · have h1 := pow_le_pow_left₀ a0 q.le 2
        have e : tin 500 ^ 2 = tin 1000 := by rw [sq, ← tin_add]
        rw [e] at h1
        have h2 := mul_le_of_le_one_left (sq_nonneg a) (show 1 - 10 * u ≤ 1 by linarith)
        linarith [sq_nonneg h.val]
    have vq : hq.val = M.rn (h.val * h.val) := by rw [hhq, mul_rn_val M (hhq ▸ hqf)]
    have qlow := rn_ge M (mul_self_nonneg h.val)
    rw [← vq, ← sq] at qlow
    have q00 : 0 ≤ hq.val := hqn.2 hqf
    have vp : (M.mul_rn hq (pair)).val = M.rn (hq.val * mult) := by rw [mul_rn_val M f, hp.2.2]
    have plow := rn_ge M (mul_nonneg q00 (m0))
    rw [← vp] at plow
    have m2 : mult ≤ 2 := by rcases hp.1 with h | h <;> rw [h] <;> norm_num
    have hqlow : (1 - u) ^ 12 * a ^ 2 - tin 999 ≤ hq.val := by
      have b : (1 - u) ^ 12 ≤ (1 - u) * (1 - 10 * u) := by
        have h11 : (1 - u) ^ 11 ≤ 1 - 10 * u := by
          have u100' : u ≤ 1 / 1000 := ul.trans (by norm_num)
          have p : (1 - u) ^ 11 * (1 + 11 * u) ≤ 1 := by
            have b1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ u by linarith) 11
            push_cast at b1
            refine (mul_le_mul_of_nonneg_left b1 (pow_nonneg c0 11)).trans ?_
            rw [← mul_pow]
            have h1 : 0 ≤ (1 - u) * (1 + u) := mul_nonneg c0 (by linarith)
            have h2 : (1 - u) * (1 + u) ≤ 1 := by nlinarith [sq_nonneg u]
            exact pow_le_one₀ h1 h2
          have q : 1 ≤ (1 - 10 * u) * (1 + 11 * u) := by
            nlinarith [mul_nonneg un (show (0 : ℝ) ≤ 1 - 110 * u by linarith)]
          exact le_of_mul_le_mul_right (p.trans q) (by linarith)
        rw [show 12 = 11 + 1 from rfl, pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left h11 c0
      have h1 := mul_le_mul_of_nonneg_left hsq c0
      have h2 := mul_le_mul_of_nonneg_right b (sq_nonneg a)
      have h3 : (1 - u) * tin 1000 ≤ tin 1000 := mul_le_of_le_one_left (tin_nonneg _) c1
      have h4 : etaMin / 2 ≤ tin 1000 := by
        have := tin_anti (show 1000 ≤ 1074 by norm_num)
        rw [← eta_tin] at this
        linarith
      have e : (1 - u) * ((1 - 10 * u) * a ^ 2 - tin 1000) =
          (1 - u) * (1 - 10 * u) * a ^ 2 - (1 - u) * (tin 1000) := by ring
      have two : tin 999 = tin 1000 + tin 1000 := by rw [tin_double 999]; ring
      linarith
    have h1 := mul_le_mul_of_nonneg_right hqlow (m0)
    have h2 := mul_le_mul_of_nonneg_left h1 c0
    have h3 : (1 - u) ^ 14 * (mult * a ^ 2) ≤ (1 - u) ^ 13 * (mult * a ^ 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one c0 c1 (by norm_num)) (mul_nonneg (m0) (sq_nonneg _))
    have h4 : (1 - u) * (tin 999 * mult) ≤ tin 998 := by
      refine (mul_le_of_le_one_left (mul_nonneg (tin_nonneg _) m0) c1).trans ?_
      refine (mul_le_mul_of_nonneg_left m2 (tin_nonneg _)).trans_eq ?_
      rw [tin_double 998]; ring
    have h5 : etaMin / 2 + tin 998 ≤ tin 995 := by
      have h6 := tin_anti (show 998 ≤ 1074 by norm_num)
      rw [← eta_tin] at h6
      have h7 : 2 * tin 998 ≤ tin 995 := tin_mul_le (k := 1) (by norm_num) (by norm_num)
      linarith [tin_nonneg 998]
    have e : (1 - u) * (((1 - u) ^ 12 * a ^ 2 - tin 999) * mult) =
        (1 - u) ^ 13 * (mult * a ^ 2) - (1 - u) * (tin 999 * mult) := by
      rw [show 13 = 12 + 1 from rfl, pow_succ]; ring
    linarith

private lemma sq_low (M : ArithModel) {K : ℕ} (hK : K ≤ 2000) {mid : Fin K → ComplexF} {rad pair : Fin K → Float64Val}
    {z : Fin K → ℂ} {mult : Fin K → ℝ}
    (enc : ∀ k, NonNegOrInf (rad k) ∧ ((mid k).IsFin → (rad k).IsFin → ‖z k - (mid k).val‖ ≤ (rad k).val))
    (hp : ∀ k, (mult k = 1 ∨ mult k = 2) ∧ (pair k).IsFin ∧ (pair k).val = mult k)
    {x : Float64Val} (hx : x ∈ cell_bounds.sq M mid rad pair) :
    Low 2020 (tin 984) (cell_bounds.exactSq mult z) x := by
  unfold cell_bounds.sq at hx
  obtain ⟨t, ht, hx⟩ := Prog.mem_bind.1 hx
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have m0 : ∀ k, 0 ≤ mult k := fun k => by rcases (hp k).1 with h | h <;> rw [h] <;> norm_num
  have one := fun k => key_low M (enc k) (hp k) (ht k)
  -- the sum over the keys
  have s := Assume.torch.sum_lower M hx fun k => (one k).1
  refine ⟨s.1, Finset.sum_nonneg fun k _ => mul_nonneg (m0 k) (sq_nonneg _), tin_nonneg _, fun f => ?_⟩
  obtain ⟨tf, low⟩ := s.2 f
  have h1 : (1 - u) ^ 14 * cell_bounds.exactSq mult z - 2000 * (tin 995) ≤ ∑ k, (t k).val := by
    have h2 : ∑ k, ((1 - u) ^ 14 * (mult k * ‖z k‖ ^ 2) - tin 995) ≤ ∑ k, (t k).val :=
      Finset.sum_le_sum fun k _ => (one k).2 (tf k)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    have : (K : ℝ) * (tin 995) ≤ 2000 * (tin 995) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (tin_nonneg _)
    unfold cell_bounds.exactSq
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg c0 (K - 1))
  have h4 : pw 2020 * cell_bounds.exactSq mult z ≤
      (1 - u) ^ (K - 1) * ((1 - u) ^ 14 * cell_bounds.exactSq mult z) := by
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pw_le_pow (by omega))
      (Finset.sum_nonneg fun k _ => mul_nonneg (m0 k) (sq_nonneg _))
  have h5 : (1 - u) ^ (K - 1) * (2000 * tin 995) ≤ tin 984 := by
    refine (mul_le_of_le_one_left (mul_nonneg (by norm_num) (tin_nonneg _)) (pow_le_one₀ c0 c1)).trans ?_
    exact tin_mul_le (k := 11) (by norm_num) (by norm_num)
  have e : (1 - u) ^ (K - 1) * ((1 - u) ^ 14 * cell_bounds.exactSq mult z - 2000 * (tin 995)) =
      (1 - u) ^ (K - 1) * ((1 - u) ^ 14 * cell_bounds.exactSq mult z) -
        (1 - u) ^ (K - 1) * (2000 * (tin 995)) := by ring
  linarith

/-- One column: if each node value is large enough, the column bounds the weighted sum. -/
private lemma column_below (M : ArithModel) {N : ℕ} (hN : N ≤ 10 ^ 4) {v w : Fin N → Float64Val} {E W : Fin N → ℝ}
    {d : ℝ} (hd : d ≤ tin 947) (hv : ∀ n, Low 2050 d (E n) (v n))
    (hw : ∀ n, 0 ≤ W n ∧ W n ≤ 101 / 100 * 10 ^ 60 ∧ NonNegOrInf (w n) ∧ ((w n).IsFin → W n ≤ (w n).val))
    {S : Float64Val} (hS : S ∈ cell_bounds.column M v w) : cell_bounds.Below (∑ n, W n * E n) S := by
  unfold cell_bounds.column at hS
  obtain ⟨t, ht, hS⟩ := Prog.mem_bind.1 hS
  have e := Prog.mem_pure.1 hS
  rw [e]
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have eta := etaMin_nonneg
  have terms : ∀ n, NonNegOrInf (M.mul_rn (v n) (w n)) :=
    fun n => nonNegOrInf_mul_rn M (hv n).nn (hw n).2.2.1
  have s := Assume.torch.sum_lower M ht terms
  have zero : NonNegOrInf float64Zero := nonNegOrInf_zero
  refine ⟨nonNegOrInf_add_rn M zero s.1, fun f => ?_⟩
  obtain ⟨-, tf⟩ := add_rn_isFin_args M f
  have t0 : 0 ≤ t.val := s.1.2 tf
  have sv : (M.add_rn float64Zero t).val = t.val := by
    rw [add_rn_val M f, val_float64Zero, zero_add]
    exact rn_of_isFloat64 M (isFloat64_val tf)
  rw [sv]
  obtain ⟨pf, low⟩ := s.2 tf
  set Et := ∑ n, W n * E n with hEt
  have Et0 : 0 ≤ Et := Finset.sum_nonneg fun n _ => mul_nonneg (hw n).1 (hv n).E0
  have one : ∀ n, pw 2051 * (W n * E n) - tin 746 ≤ (M.mul_rn (v n) (w n)).val := by
    intro n
    obtain ⟨vf, wf⟩ := mul_rn_isFin_args M (pf n)
    obtain ⟨W0, Wmax, wn, wle⟩ := hw n
    have v0 := (hv n).nn.2 vf
    have w0 := wn.2 wf
    rw [mul_rn_val M (pf n)]
    have l := rn_ge M (mul_nonneg v0 w0)
    have h1 : (v n).val * W n ≤ (v n).val * (w n).val := mul_le_mul_of_nonneg_left (wle wf) v0
    have h2 := mul_le_mul_of_nonneg_right ((hv n).low vf) W0
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) c0
    have h4 : d * W n ≤ tin 747 := by
      have big : W n ≤ 2 ^ 200 := Wmax.trans (by norm_num)
      refine (mul_le_mul hd big W0 (tin_nonneg _)).trans ?_
      rw [mul_comm]
      exact tin_mul_le (k := 200) le_rfl (by norm_num)
    have h5 : (1 - u) * (d * W n) ≤ tin 747 :=
      (mul_le_of_le_one_left (mul_nonneg (hv n).d0 W0) c1).trans h4
    have h6 : etaMin / 2 ≤ tin 747 := by
      have := tin_anti (show 747 ≤ 1074 by norm_num)
      rw [← eta_tin] at this
      linarith
    have two : tin 746 = tin 747 + tin 747 := by rw [tin_double 746]; ring
    have e : (1 - u) * ((pw 2050 * E n - d) * W n) =
        pw 2051 * (W n * E n) - (1 - u) * (d * W n) := by
      rw [show 2051 = 2050 + 1 from rfl, pw_add, pw_eq 1]; ring
    linarith
  have sumlow : pw 2051 * Et - tin 732 ≤ ∑ n, (M.mul_rn (v n) (w n)).val := by
    have h2 : ∑ n, (pw 2051 * (W n * E n) - tin 746) ≤ ∑ n, (M.mul_rn (v n) (w n)).val :=
      Finset.sum_le_sum fun n _ => one n
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hEt] at h2
    have h3 : (N : ℝ) * tin 746 ≤ 10 ^ 4 * tin 746 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (tin_nonneg _)
    have h4 : (10 : ℝ) ^ 4 * tin 746 ≤ tin 732 := tin_mul_le (k := 14) (by norm_num) (by norm_num)
    linarith
  have total : pw 12050 * Et - tin 732 ≤ t.val := by
    have h1 := mul_le_mul_of_nonneg_left sumlow (pow_nonneg c0 (N - 1))
    have h2 : pw 12050 * Et ≤ (1 - u) ^ (N - 1) * (pw 2051 * Et) := by
      rw [← mul_assoc, ← pw_eq (N - 1), ← pw_add]
      exact mul_le_mul_of_nonneg_right (pw_anti (by omega)) Et0
    have h3 : (1 - u) ^ (N - 1) * (tin 732) ≤ tin 732 :=
      mul_le_of_le_one_left (tin_nonneg _) (pow_le_one₀ c0 c1)
    have e : (1 - u) ^ (N - 1) * (pw 2051 * Et - tin 732) =
        (1 - u) ^ (N - 1) * (pw 2051 * Et) - (1 - u) ^ (N - 1) * (tin 732) := by ring
    linarith
  have factor : 1 ≤ (1 + 1 / 10 ^ 9) * pw 12050 := by
    have : 1 - 1 / 10 ^ 10 ≤ pw 12050 := by
      refine le_trans ?_ (pw_low 12050)
      push_cast
      have := mul_le_mul_of_nonneg_left u_le (show (0 : ℝ) ≤ 12050 by norm_num)
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    norm_num
  have key : Et ≤ (1 + 1 / 10 ^ 9) * t.val + tin 731 := by
    have h1 := mul_le_mul_of_nonneg_left total (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 9 by norm_num)
    have h2 := le_mul_of_one_le_left Et0 factor
    have h3 : (1 + 1 / 10 ^ 9) * tin 732 ≤ tin 731 := tin_mul_le (k := 1) (by norm_num) (by norm_num)
    have e : (1 + 1 / 10 ^ 9) * (pw 12050 * Et - tin 732) =
        (1 + 1 / 10 ^ 9) * pw 12050 * Et - (1 + 1 / 10 ^ 9) * (tin 732) := by ring
    linarith
  have x0 : 0 ≤ (1 + 1 / 10 ^ 9) * t.val := mul_nonneg (by norm_num) t0
  have h1 : Real.sqrt Et ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * t.val) + Real.sqrt (tin 731) := by
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), add_sq, Real.sq_sqrt x0,
      Real.sq_sqrt (tin_nonneg 731)]
    have := mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg ((1 + 1 / 10 ^ 9) * t.val)))
      (Real.sqrt_nonneg (tin 731))
    linarith
  have h2 : Real.sqrt (tin 731) ≤ 1 / 10 ^ 110 := by
    rw [Real.sqrt_le_left (by positivity), div_pow, one_pow, ← pow_mul, one_div]
    unfold tin
    rw [inv_pow]
    exact inv_anti₀ (by positivity) ten_220
  linarith

theorem cell_bounds.theta_phi_flux.contract : cell_bounds.theta_phi_flux.Contract := by
  intro M N K mid rad z pair mult q r wθ wφ wf qe R Wθ Wφ Wf hN hK enc hp hq hr hw S hS
  unfold cell_bounds.theta_phi_flux at hS
  obtain ⟨sq, hsq, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨th, hth, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨ph, hph, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨fl, hfl, hS⟩ := Prog.mem_bind.1 hS
  have e := Prog.mem_pure.1 hS
  rw [e]
  intro B
  have un := u_nonneg
  have c0 := one_sub_u_nonneg
  have u100 : u ≤ 1 / 100 := u_le.trans (by norm_num)
  have eta := etaMin_nonneg
  have L : ∀ n s, Low 2020 (tin 984) (B n s) (sq n s) := fun n s =>
    sq_low M hK (fun k => enc n s k) hp (hsq n s)
  have qe0 : ∀ n, 0 ≤ qe n := fun n => le_trans (by norm_num) (hq n).2.1
  have qf : ∀ n, (q n).IsFin ∧ 0 ≤ (q n).val ∧ (q n).val ≤ 1 ∧ (1 - u) ^ 3 * qe n ≤ (q n).val := by
    intro n
    obtain ⟨f, -, q1, v1, err⟩ := hq n
    have q0 := qe0 n
    have h := (abs_le.1 err).1
    have low : (1 - 2 * u) * qe n ≤ (q n).val := by linarith
    have p : (1 - u) ^ 3 ≤ 1 - 2 * u := by
      have e : (1 - u) ^ 3 = 1 - 3 * u + u ^ 2 * (3 - u) := by ring
      have : u ^ 2 * (3 - u) ≤ u := by
        have h1 := mul_le_mul_of_nonneg_left (show 3 - u ≤ 3 by linarith) (sq_nonneg u)
        have h2 := mul_le_mul_of_nonneg_left (show 3 * u ≤ 1 by linarith) un
        have e : u ^ 2 * 3 = u * (3 * u) := by ring
        linarith
      linarith
    refine ⟨f, le_trans (mul_nonneg (by linarith) q0) low, v1, ?_⟩
    exact (mul_le_mul_of_nonneg_right p q0).trans low
  have eb : etaMin ≤ tin 984 := by
    rw [eta_tin]; exact tin_anti (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · refine column_below M hN (d := 20 * tin 984) (tin_mul_le (k := 5) (by norm_num) (by norm_num)) (fun n => ?_)
      (hw Wθ wθ (Or.inl rfl)) hth
    obtain ⟨f, q0, q1, ql⟩ := qf n
    have a := (L n 3).add M (L n 4)
    have b := (a.scale M f q0 q1 (qe0 n) ql).half M
    have c := ((L n 5).mono (k' := 2020 + 1 + 3 + 1 + 1) (by norm_num) le_rfl)
    have d := b.add M c
    exact d.mono (by norm_num) (by linarith [tin_nonneg 984])
  · refine column_below M hN (d := tin 947) le_rfl (fun n => ?_) (hw Wφ wφ (Or.inr (Or.inl rfl))) hph
    obtain ⟨f, q0, q1, ql⟩ := qf n
    have a1 := ((L n 6).add M (L n 7)).scale M f q0 q1 (qe0 n) ql
    have a2 := a1.add M ((L n 9).mono (k' := 2020 + 1 + 3 + 1) (by norm_num) le_rfl)
    have a3 := a2.add M ((L n 10).mono (k' := 2020 + 1 + 3 + 1 + 1) (by norm_num) le_rfl)
    have a4 := a3.add M ((L n 12).mono (k' := 2020 + 1 + 3 + 1 + 1 + 1) (by norm_num) le_rfl)
    have a5 := a4.add M ((L n 13).mono (k' := 2020 + 1 + 3 + 1 + 1 + 1 + 1) (by norm_num) le_rfl)
    have a6 := a5.half M
    have a7 := a6.add M ((L n 8).mono (k' := 2030) (by norm_num) le_rfl)
    have b1 := ((L n 11).add M (L n 14)).scale M f q0 q1 (qe0 n) ql
    have a8 := a7.add M (b1.mono (k' := 2031) (by norm_num) le_rfl)
    have num := a8.mono (k' := 2032) (d' := 100 * (tin 984)) (by norm_num) (by linarith [tin_nonneg 984])
    obtain ⟨rf, R4, R14, rerr⟩ := hr n
    have Rpos : 0 < R n := lt_of_lt_of_le (by norm_num) R4
    have h1 := (abs_le.1 rerr).1
    have h2 := (abs_le.1 rerr).2
    set rv := (r n).val with hrv
    have uR : u * R n ≤ R n / 100 := by
      have := mul_le_mul_of_nonneg_right u100 Rpos.le
      linarith
    have rvlow : R n / 2 ≤ rv := by linarith
    have rvhigh : rv ≤ 2 * R n := by linarith
    have rv0 : 0 ≤ rv := le_trans (by linarith) rvlow
    have rr2 : rv * rv ≤ 4 * R n ^ 2 := by
      have := mul_le_mul rvhigh rvhigh rv0 (by linarith)
      linarith
    have rrlow : R n ^ 2 / 4 ≤ rv * rv := by
      have := mul_le_mul rvlow rvlow (by linarith) rv0
      linarith
    have R28 : R n ^ 2 ≤ 10 ^ 28 := by
      have := pow_le_pow_left₀ Rpos.le R14 2
      exact this.trans_eq (by norm_num)
    have R8 : 1 / 10 ^ 8 ≤ R n ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) R4 2
      exact le_trans (by norm_num) this
    have rnorm : (2 : ℝ) ^ (-1022 : ℤ) ≤ rv * rv :=
      min_normal_le (le_trans (by norm_num) (le_trans (show (1 : ℝ) / 10 ^ 8 / 4 ≤ R n ^ 2 / 4 by linarith) rrlow))
    have rrfit : (M.mul_rn (r n) (r n)).IsFin := by
      rw [mul_rn_finite M rf rf, roundRNVal_isFin_iff, abs_of_nonneg (rn_nonneg M (mul_nonneg rv0 rv0))]
      refine (rn_le_of_le M (isFloat64Unbounded_zpow (show (-1074 : ℤ) ≤ 100 by norm_num)) ?_).trans
        (two_zpow_le_omegaMax (by norm_num))
      refine rr2.trans (le_trans (mul_le_mul_of_nonneg_left R28 (by norm_num)) ?_)
      norm_num
    set rr := M.mul_rn (r n) (r n) with hrr
    have rrv : rr.val = M.rn (rv * rv) := by rw [hrr, mul_rn_val M (hrr ▸ rrfit)]
    have rrup := rn_le_of_normal M rnorm
    have rrdn := rn_ge_of_normal M rnorm
    rw [← rrv] at rrup rrdn
    have rrpos : 0 < rr.val := lt_of_lt_of_le
      (mul_pos one_sub_u_pos (lt_of_lt_of_le (div_pos (pow_pos Rpos 2) (by norm_num)) rrlow)) rrdn
    have rrle : (1 - u) ^ 8 * rr.val ≤ R n ^ 2 := by
      have s1 : rv ≤ (1 + 2 * u) * R n := by linarith
      have s2 := mul_le_mul s1 s1 rv0 (mul_nonneg (by linarith) Rpos.le)
      have s3 : rr.val ≤ (1 + u) * (((1 + 2 * u) * R n) * ((1 + 2 * u) * R n)) :=
        rrup.trans (mul_le_mul_of_nonneg_left s2 (by linarith))
      have s4 := mul_le_mul_of_nonneg_left s3 (pow_nonneg c0 8)
      have k1 : (1 - u) ^ 8 * ((1 + u) * ((1 + 2 * u) * (1 + 2 * u))) ≤ 1 := by
        have a1 : (1 - u) * (1 + u) ≤ 1 := by nlinarith [sq_nonneg u]
        have a2 : (1 - u) ^ 2 * (1 + 2 * u) ≤ 1 := by
          have e : (1 - u) ^ 2 * (1 + 2 * u) = 1 - u ^ 2 * (3 - 2 * u) := by ring
          have := mul_nonneg (sq_nonneg u) (show (0 : ℝ) ≤ 3 - 2 * u by linarith)
          linarith
        have e : (1 - u) ^ 8 * ((1 + u) * ((1 + 2 * u) * (1 + 2 * u))) =
            ((1 - u) * (1 + u)) * (((1 - u) ^ 2 * (1 + 2 * u)) * ((1 - u) ^ 2 * (1 + 2 * u))) * (1 - u) ^ 3 := by
          ring
        rw [e]
        have p1 : 0 ≤ (1 - u) ^ 2 * (1 + 2 * u) := mul_nonneg (sq_nonneg _) (by linarith)
        exact mul_le_one₀ (mul_le_one₀ a1 (mul_nonneg p1 p1) (mul_le_one₀ a2 p1 a2)) (pow_nonneg c0 3)
          (pow_le_one₀ c0 one_sub_u_le_one)
      have s5 := mul_le_mul_of_nonneg_right k1 (sq_nonneg (R n))
      have e : (1 - u) ^ 8 * ((1 + u) * (((1 + 2 * u) * R n) * ((1 + 2 * u) * R n))) =
          (1 - u) ^ 8 * ((1 + u) * ((1 + 2 * u) * (1 + 2 * u))) * R n ^ 2 := by ring
      linarith
    have rrnn : NonNegOrInf rr := nonNegOrInf_of_fin rrfit rrpos.le
    refine ⟨nonNegOrInf_div_pos M num.nn rrfit rrpos, div_nonneg num.E0 (sq_nonneg _), tin_nonneg _, fun g => ?_⟩
    simp only [cell_bounds.phi2] at g ⊢
    have nf := div_rn_isFin_left M g
    have n0 := num.nn.2 nf
    rw [div_rn_val M nf rrfit g]
    refine le_trans ?_ (rn_ge M (div_nonneg n0 rrpos.le))
    set Y := (((qe n * (B n 6 + B n 7) + B n 9 + B n 10 + B n 12 + B n 13) / 2 + B n 8 +
        qe n * (B n 11 + B n 14))) with hY
    have nl : pw 2032 * Y - 100 * (tin 984) ≤ _ := num.low nf
    have Y0 : 0 ≤ Y := num.E0
    set nv := (M.add_rn (M.add_rn (M.div_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.mul_rn (q n)
      (M.add_rn (sq n 6) (sq n 7))) (sq n 9)) (sq n 10)) (sq n 12)) (sq n 13)) float64Two) (sq n 8))
      (M.mul_rn (q n) (M.add_rn (sq n 11) (sq n 14)))).val with hnv
    have quot : pw 2040 * (Y / R n ^ 2) - 100 * (tin 984) * (8 * 10 ^ 8) ≤ nv / rr.val := by
      have h3 : (pw 2032 * Y - 100 * (tin 984)) / rr.val ≤ nv / rr.val :=
        div_le_div_of_nonneg_right nl rrpos.le
      have h4 : pw 2040 * (Y / R n ^ 2) ≤ pw 2032 * Y / rr.val := by
        rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos Rpos 2) rrpos]
        have h5 := mul_le_mul_of_nonneg_left rrle (mul_nonneg (pw_nonneg 2032) Y0)
        have e : pw 2040 * Y * rr.val = pw 2032 * Y * ((1 - u) ^ 8 * rr.val) := by
          rw [show 2040 = 2032 + 8 from rfl, pw_add, pw_eq 8]; ring
        rw [e]; exact h5
      have h6 : 100 * (tin 984) / rr.val ≤ 100 * (tin 984) * (8 * 10 ^ 8) := by
        rw [div_le_iff₀ rrpos]
        have h7 : (1 : ℝ) ≤ 8 * 10 ^ 8 * rr.val := by
          have h8 : 1 / 10 ^ 8 / 8 ≤ rr.val := by
            have h9 : R n ^ 2 / 8 ≤ (1 - u) * (rv * rv) := by
              have := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - u by linarith) rrlow
                (div_nonneg (sq_nonneg _) (by norm_num)) c0
              linarith
            linarith
          have h10 : 1 / 10 ^ 8 / 4 ≤ rv * rv := le_trans (by linarith) rrlow
          have h11 := mul_le_mul_of_nonneg_left h10 one_sub_u_nonneg
          have h12 : (1 : ℝ) ≤ 8 * 10 ^ 8 * ((1 - u) * (1 / 10 ^ 8 / 4)) := by
            have e : (8 : ℝ) * 10 ^ 8 * ((1 - u) * (1 / 10 ^ 8 / 4)) = 2 * (1 - u) := by ring
            rw [e]
            linarith
          exact h12.trans (mul_le_mul_of_nonneg_left (h11.trans rrdn) (by norm_num))
        have := le_mul_of_one_le_right (show (0 : ℝ) ≤ 100 * (tin 984) from mul_nonneg (by norm_num) (tin_nonneg _)) h7
        linarith
      rw [sub_div] at h3
      linarith
    have h13 := mul_le_mul_of_nonneg_left quot c0
    have e : (1 - u) * (pw 2040 * (Y / R n ^ 2) - 100 * (tin 984) * (8 * 10 ^ 8)) =
        pw 2041 * (Y / R n ^ 2) - (1 - u) * (100 * (tin 984) * (8 * 10 ^ 8)) := by
      rw [show 2041 = 2040 + 1 from rfl, pw_add, pw_eq 1]; ring
    have h14 : (1 - u) * (100 * (tin 984) * (8 * 10 ^ 8)) ≤ 100 * (tin 984) * (8 * 10 ^ 8) :=
      mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num) (tin_nonneg _)) (by norm_num)) one_sub_u_le_one
    have h15 : 100 * tin 984 * (8 * 10 ^ 8) + etaMin / 2 ≤ tin 947 := by
      have h17 : (8 * 10 ^ 10 + 1) * tin 984 ≤ tin 947 := tin_mul_le (k := 37) (by norm_num) (by norm_num)
      linarith [tin_nonneg 984]
    have h16 := mul_le_mul_of_nonneg_right (pw_anti (show 2041 ≤ 2050 by norm_num))
      (div_nonneg Y0 (sq_nonneg (R n)))
    linarith
  · refine column_below M hN (d := 20 * tin 984) (tin_mul_le (k := 5) (by norm_num) (by norm_num)) (fun n => ?_)
      (hw Wf wf (Or.inr (Or.inr rfl))) hfl
    obtain ⟨f, q0, q1, ql⟩ := qf n
    have qqf : (M.mul_rn (q n) (q n)).IsFin ∧ 0 ≤ (M.mul_rn (q n) (q n)).val ∧ (M.mul_rn (q n) (q n)).val ≤ 1 := by
      have p0 := mul_nonneg q0 q0
      have p1 : (q n).val * (q n).val ≤ 1 := mul_le_one₀ q1 q0 q1
      have le1 : M.rn ((q n).val * (q n).val) ≤ 1 := rn_le_of_le M isFloat64Unbounded_one p1
      have fin : (M.mul_rn (q n) (q n)).IsFin := by
        rw [mul_rn_finite M f f, roundRNVal_isFin_iff, abs_of_nonneg (rn_nonneg M p0)]
        exact le1.trans one_le_omegaMax
      exact ⟨fin, by rw [mul_rn_val M fin]; exact rn_nonneg M p0, by rw [mul_rn_val M fin]; exact le1⟩
    have qql : (1 - u) ^ 7 * (qe n * qe n) ≤ (M.mul_rn (q n) (q n)).val := by
      have low : 1 / 10 ^ 8 / 2 ≤ (q n).val := by
        refine le_trans ?_ ql
        have p : (1 : ℝ) / 2 ≤ (1 - u) ^ 3 := by
          have b := bernoulli_one_sub_u 3
          push_cast at b
          have := u_le
          linarith
        have := mul_le_mul p (hq n).2.1 (by norm_num) (pow_nonneg c0 3)
        linarith
      have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ (q n).val * (q n).val := by
        have := mul_le_mul low low (by norm_num) q0
        exact min_normal_le (le_trans (by norm_num) this)
      have d := rn_ge_of_normal M normal
      rw [← mul_rn_val M qqf.1] at d
      refine le_trans ?_ d
      have s2 := mul_le_mul ql ql (mul_nonneg (pow_nonneg c0 3) (qe0 n)) q0
      have s3 := mul_le_mul_of_nonneg_left s2 c0
      have e : (1 - u) * ((1 - u) ^ 3 * qe n * ((1 - u) ^ 3 * qe n)) = (1 - u) ^ 7 * (qe n * qe n) := by ring
      linarith
    have a := ((L n 15).add M (L n 16)).scale M f q0 q1 (qe0 n) ql
    have b := ((L n 18).add M (L n 19)).scale M qqf.1 qqf.2.1 qqf.2.2 (mul_nonneg (qe0 n) (qe0 n)) qql
    have c := (a.mono (k' := 2029) (by norm_num) le_rfl).add M b
    have c' := c.half M
    have c'' := c'.add M ((L n 17).mono (k' := 2031) (by norm_num) le_rfl)
    have e1 := (L n 20).scale M f q0 q1 (qe0 n) ql
    have tot := c''.add M (e1.mono (k' := 2032) (by norm_num) le_rfl)
    exact tot.mono (k' := 2050) (d' := 20 * tin 984) (by norm_num) (by linarith [tin_nonneg 984])

/-- A result exists. -/
theorem cell_bounds.theta_phi_flux.exists_result (M : ArithModel) {N K : ℕ} (mid : Fin N → Fin 21 → Fin K → ComplexF)
    (rad : Fin N → Fin 21 → Fin K → Float64Val) (pair : Fin K → Float64Val) (q r wθ wφ wf : Fin N → Float64Val) :
    ∃ S, S ∈ cell_bounds.theta_phi_flux M mid rad pair q r wθ wφ wf := by
  have sqx : ∀ (m : Fin K → ComplexF) (r' p : Fin K → Float64Val), ∃ t, t ∈ cell_bounds.sq M m r' p := by
    intro m r' p
    unfold cell_bounds.sq
    refine Prog.exists_bind (Prog.exists_each fun k => ?_) fun _ _ => Assume.torch.exists_sum M _
    unfold cell_bounds.square
    exact Prog.exists_bind (torch_modulus.exists_result _) fun _ _ => Prog.exists_pure _
  have col : ∀ v w : Fin N → Float64Val, ∃ t, t ∈ cell_bounds.column M v w := by
    intro v w
    unfold cell_bounds.column
    exact Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ => Prog.exists_pure _
  unfold cell_bounds.theta_phi_flux
  refine Prog.exists_bind (Prog.exists_each fun n => Prog.exists_each fun s => sqx _ _ _) fun _ _ => ?_
  refine Prog.exists_bind (col _ _) fun _ _ => ?_
  refine Prog.exists_bind (col _ _) fun _ _ => ?_
  exact Prog.exists_bind (col _ _) fun _ _ => Prog.exists_pure _

/-- All hypotheses of the contract can hold together: one node and one key, amplitudes and weights 0, `q = r = 1`,
`mult = 1`; and the call has a result, to which the contract applies. -/
example (M : ArithModel) : ∃ S, S ∈ cell_bounds.theta_phi_flux M (N := 1) (K := 1)
    (fun _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero) (fun _ => float64One) (fun _ => float64One)
    (fun _ => float64One) (fun _ => float64Zero) (fun _ => float64Zero) (fun _ => float64Zero) := by
  obtain ⟨S, hS⟩ := cell_bounds.theta_phi_flux.exists_result M (N := 1) (K := 1)
    (fun _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero) (fun _ => float64One) (fun _ => float64One)
    (fun _ => float64One) (fun _ => float64Zero) (fun _ => float64Zero) (fun _ => float64Zero)
  have z : ComplexF.val (float64Zero, float64Zero) = 0 := by
    apply Complex.ext <;> simp [ComplexF.val, val_float64Zero]
  have two : (0 : ℝ) ≤ 2 * u * 1 := by
    have := u_nonneg
    positivity
  have one : |float64One.val - (1 : ℝ)| ≤ 2 * u * 1 := by rw [val_float64One, sub_self, abs_zero]; exact two
  have := cell_bounds.theta_phi_flux.contract M 1 1 _ _ (fun _ _ _ => 0) _ (fun _ => 1) _ _ _ _ _ (fun _ => 1)
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (by norm_num) (by norm_num)
    (fun _ _ _ => ⟨nonNegOrInf_zero, fun _ _ => by rw [z]; simp [val_float64Zero]⟩)
    (fun _ => ⟨Or.inl rfl, isFin_float64One, val_float64One⟩)
    (fun _ => ⟨isFin_float64One, by norm_num, le_rfl, val_float64One.le, one⟩)
    (fun _ => ⟨isFin_float64One, by norm_num, by norm_num, one⟩)
    (fun W w h _ => by
      rcases h with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
        exact ⟨le_rfl, by positivity, nonNegOrInf_zero, fun _ => val_float64Zero.ge⟩) S hS
  exact ⟨S, hS⟩

end adjoint.adjoint_defect

#print axioms adjoint.adjoint_defect.cell_bounds.theta_phi_flux.contract
