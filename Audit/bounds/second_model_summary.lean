/- Contracts for `bounds/second_model_summary.py` (page `second_model_summary.md`). -/
import Audit.Common.Library
import Audit.Common.Float
import NSOrbit.Proofs.KitFloat

open NSOrbit NSOrbit.KitFloat Common

namespace bounds.second_model_summary

/-- The factor `1 + 10⁻¹²` of line 23, as stored. -/
noncomputable def roundUp (M : ArithModel) : Float64Val := M.add_rn float64One (lit M (1 / 10 ^ 12))

/-- NumPy's next double above `p`: if it is finite, then `p` is finite and the result is larger. -/
noncomputable def numpy_nextafter_up (p : Float64Val) : Prog Float64Val :=
  Prog.any fun w => w.IsFin → p.IsFin ∧ p.val < w.val

/-- Printing `w` with 17 digits and reading the text back as an exact fraction. -/
noncomputable def digits17 (w : ℝ) : Prog ℚ := Prog.any fun q => |(q : ℝ) - w| ≤ 5 / 10 ^ 17 * |w|

/-- NumPy's maximum of an array of finite numbers: one of the entries and not below any other. -/
noncomputable def numpy_max {n m : ℕ} (v : Fin n → Fin m → Float64Val) : Prog Float64Val :=
  Prog.any fun r => (∃ i j, r = v i j) ∧ ∀ i j, (v i j).le r

/-- Lines 46-50 for one of the two arrays of bounds, with the factor of line 45 and the steps of `_round_up_17`
(lines 23-25). -/
noncomputable def summary_of (M : ArithModel) {n m : ℕ} (factor : Fin n → Float64Val)
    (bound : Fin n → Fin m → Float64Val) : Prog ℚ := do
  let v := fun (i : Fin n) (j : Fin m) => M.mul_rn (bound i j) (factor i)
  Prog.require (∀ i j, (v i j).IsFin ∧ 0 ≤ (v i j).val)
  let top ← numpy_max v
  let w ← numpy_nextafter_up (M.mul_rn top (roundUp M))
  Prog.require w.IsFin
  digits17 w.val

/-- `second_model_suprema`, lines 28-51: the tests of lines 34-39 and the lines 42-50. The outputs are `(sup_curl, sup_S, sup_S_norm)`: the two fractions and the fixed word of line 42. -/
noncomputable irreducible_def second_model_suprema (M : ArithModel) {n m : ℕ} (t : Fin (n + 1) → Float64Val)
    (x : Fin (m + 1) → Float64Val) (L0 : Float64Val) (finite : Fin n → Fin m → Bool)
    (curl_scaled strain_scaled : Fin n → Fin m → Float64Val) : Prog (ℚ × ℚ × String) := do
  Prog.require ((∀ i, (t i).IsFin) ∧ (∀ j, (x j).IsFin) ∧ (t 0).val = 0 ∧ (t (Fin.last n)).val = 1 ∧
    (x 0).val = 0 ∧ (x (Fin.last m)).val = 1 ∧ StrictMono (fun i => (t i).val) ∧ StrictMono (fun j => (x j).val))
  Prog.require (∀ i j, finite i j = true)
  let factor := fun i : Fin n =>
    let s := M.sub_rn float64One (t i.castSucc)
    M.div_rn (M.mul_rn s s) L0
  let curl ← summary_of M factor curl_scaled
  let strain ← summary_of M factor strain_scaled
  pure (curl, strain, "operator")

private lemma rn_low (M : ArithModel) {z : ℝ} (hz : 1 / 2 ^ 200 ≤ z) : (1 - u) * z ≤ M.rn z := by
  have z0 : 0 ≤ z := le_trans (by positivity) hz
  have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ z := by
    refine le_trans ?_ hz
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have h := (abs_le.1 (rn_rel_err_pos M h1)).1
  linarith

/-- A double below 1 is at most `1 - 2⁻⁵³`. -/
private lemma one_sub_ge {a : ℝ} (ha : IsFloat64Unbounded a) (a1 : a < 1) : 1 / 2 ^ 53 ≤ 1 - a := by
  obtain ⟨n, e, hn, _, h⟩ := ha
  rcases le_or_gt 0 e with he | he
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le he
    have c : a = ((n * 2 ^ k : ℤ) : ℝ) := by rw [h]; push_cast; rfl
    rw [c] at a1 ⊢
    have h1 : n * 2 ^ k < 1 := by exact_mod_cast a1
    have h2 : ((n * 2 ^ k : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show n * 2 ^ k ≤ 0 by omega)
    have : (1 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, e = -(k : ℤ) := ⟨(-e).toNat, by omega⟩
  have p : (0 : ℝ) < 2 ^ k := by positivity
  have c : a = (n : ℝ) / 2 ^ k := by rw [h, hk, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have n53 : (n : ℝ) ≤ 2 ^ 53 := by
    have : n ≤ 2 ^ 53 := (le_abs_self n).trans (hn.trans (by norm_num))
    exact_mod_cast this
  rcases le_or_gt k 53 with k53 | k53
  · have h1 : (n : ℝ) < 2 ^ k := by
      rw [c, div_lt_one p] at a1; exact a1
    have h2 : n + 1 ≤ 2 ^ k := by
      have : n < 2 ^ k := by exact_mod_cast h1
      omega
    have h3 : (n : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast h2
    have h4 : (2 : ℝ) ^ k ≤ 2 ^ 53 := pow_le_pow_right₀ one_le_two k53
    have h5 : (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ k := one_div_le_one_div_of_le p h4
    have h6 : 1 / 2 ^ k ≤ 1 - a := by
      rw [c, div_le_iff₀ p, sub_mul, div_mul_cancel₀ _ p.ne']; linarith
    exact h5.trans h6
  · have h4 : (2 : ℝ) ^ 54 ≤ 2 ^ k := pow_le_pow_right₀ one_le_two k53
    have h5 : a ≤ 1 / 2 := by
      rw [c, div_le_iff₀ p]
      have : (2 : ℝ) ^ 54 = 2 * 2 ^ 53 := by norm_num
      linarith
    have : (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 := by norm_num
    linarith

/-- Two different doubles differ by at least `2⁻¹⁰⁷⁴`. -/
private lemma gap {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) (h : a < b) :
    a + etaMin ≤ b := by
  have mult : ∀ c : ℝ, IsFloat64Unbounded c → ∃ k : ℤ, c = k * etaMin := by
    intro c ⟨n, e, _, he, hc⟩
    obtain ⟨d, hd⟩ : ∃ d : ℕ, e = -1074 + (d : ℤ) := ⟨(e + 1074).toNat, by omega⟩
    refine ⟨n * 2 ^ d, ?_⟩
    rw [hc, hd, zpow_add₀ two_ne_zero, zpow_natCast]
    unfold etaMin; push_cast; ring
  have e0 : 0 < etaMin := by unfold etaMin; exact zpow_pos two_pos _
  obtain ⟨k, hk⟩ := mult a ha
  obtain ⟨l, hl⟩ := mult b hb
  rw [hk, hl] at h ⊢
  have kl : k < l := by exact_mod_cast lt_of_mul_lt_mul_right h e0.le
  have : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
  have := mul_le_mul_of_nonneg_right this e0.le
  linarith

private lemma u_small : u ≤ 1 / 9000000000000000 ∧ 5 / 10 ^ 17 ≤ u / 2 := by
  have h : u = 1 / 9007199254740992 := by rw [u_eq]; norm_num
  rw [h]; constructor <;> norm_num

private lemma one_val : float64One.IsFin ∧ float64One.val = 1 := ⟨trivial, rfl⟩

private lemma roundUp_low (M : ArithModel) : (roundUp M).IsFin → 1 + 9006 * u ≤ (roundUp M).val := by
  intro f
  have u0 := u_pos
  have hu : u = 1 / 9007199254740992 := by rw [u_eq]; norm_num
  obtain ⟨_, fl⟩ := add_rn_isFin_args M f
  have v1 := add_rn_val M f
  have v2 : (lit M (1 / 10 ^ 12)).val = M.rn (1 / 10 ^ 12) := roundRNVal_val M fl
  rw [v2, one_val.2] at v1
  have l1 := rn_low M (z := 1 / 10 ^ 12) (by norm_num)
  have l2 : 9006 * u ≤ (1 - u) * (1 / 10 ^ 12) := by rw [hu]; norm_num
  have dbl : IsFloat64Unbounded (1 + 9006 * u) := by
    refine ⟨2 ^ 52 + 4503, -52, by norm_num, by norm_num, ?_⟩
    rw [hu, show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by rw [zpow_neg, one_div]; norm_cast]
    norm_num
  rw [show (roundUp M).val = M.rn (1 + M.rn (1 / 10 ^ 12)) from v1]
  have h := rn_mono M (x := 1 + 9006 * u) (y := 1 + M.rn (1 / 10 ^ 12)) (by linarith)
  rwa [rn_of_unbounded M dbl] at h

/-- One of the two arrays. `E i` is the exact value `(1 - t_i)²` of the factor before rounding. -/
private lemma summary_of_bound (M : ArithModel) {n m : ℕ} {factor : Fin n → Float64Val}
    {bound : Fin n → Fin m → Float64Val} {E : Fin n → ℝ} {q : ℚ} (E0 : ∀ i, 0 ≤ E i)
    (low : ∀ i, (factor i).IsFin → (1 - u) ^ 4 * E i ≤ (factor i).val)
    (returned : q ∈ summary_of M factor bound) :
    0 ≤ (q : ℝ) ∧ ∀ i j, E i * (bound i j).val ≤ q := by
  have u0 := u_pos
  have us := u_small.1
  have e0 : 0 < etaMin := by unfold etaMin; exact zpow_pos two_pos _
  unfold summary_of at returned
  obtain ⟨_, hv, top, ⟨⟨i0, j0, htop⟩, hmax⟩, w, hw, _, wf, hq⟩ := returned
  set v := fun (i : Fin n) (j : Fin m) => M.mul_rn (bound i j) (factor i) with hvdef
  obtain ⟨pf, pw⟩ := hw wf
  set V := top.val with hV
  have Vf : top.IsFin := htop ▸ (hv i0 j0).1
  have V0 : 0 ≤ V := by rw [hV, htop]; exact (hv i0 j0).2
  have pv := mul_rn_val M pf
  rw [← hV] at pv
  have cf := (mul_rn_isFin_args M pf).2
  have c1 := roundUp_low M cf
  have c0 : (0 : ℝ) ≤ (roundUp M).val := by linarith
  have pr := (abs_le.1 (abs_rn_sub_le M (V * (roundUp M).val))).1
  rw [abs_of_nonneg (mul_nonneg V0 c0), ← pv] at pr
  set p := (M.mul_rn top (roundUp M)).val with hp
  set W := w.val with hW
  have pW : p + etaMin ≤ W := gap (isFloat64Unbounded_val pf) (isFloat64Unbounded_val wf) pw
  have p0 : 0 ≤ p := by
    rw [pv]; exact rn_nonneg M (mul_nonneg V0 c0)
  have W1 : etaMin ≤ W := by linarith
  have W2 : (1 + 9004 * u) * V + etaMin / 2 ≤ W := by
    have h1 := mul_le_mul_of_nonneg_left c1 V0
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - u by linarith)
    have k : 1 + 9004 * u ≤ (1 - u) * (1 + 9006 * u) := by
      have q2 : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      have e : (1 - u) * (1 + 9006 * u) = 1 + 9005 * u - 9006 * (u * u) := by ring
      rw [e]; linarith
    have h3 := mul_le_mul_of_nonneg_left k V0
    linarith
  have W0 : 0 < W := lt_of_lt_of_le e0 W1
  have qlow : (1 - u / 2) * W ≤ (q : ℝ) := by
    change |(q : ℝ) - W| ≤ 5 / 10 ^ 17 * |W| at hq
    have h := (abs_le.1 hq).1
    rw [abs_of_pos W0] at h
    have := mul_le_mul_of_nonneg_right u_small.2 W0.le
    linarith
  have half0 : 0 ≤ 1 - u / 2 := by linarith
  have q0 : 0 ≤ (q : ℝ) := le_trans (mul_nonneg half0 W0.le) qlow
  -- the value above `(V + η/2)(1 + 6u)`
  have main : (1 + 6 * u) * (V + etaMin / 2) ≤ (q : ℝ) := by
    refine le_trans ?_ qlow
    rcases eq_or_lt_of_le V0 with hz | hz
    · have h1 := mul_le_mul_of_nonneg_left W1 half0
      rw [← hz]
      have k : 1 / 2 + 3 * u ≤ 1 - u / 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right k e0.le
      linarith
    · have Ve : etaMin ≤ V := by
        have h := gap (a := 0) (b := V) (isFloat64Unbounded_val (x := float64Zero) trivial)
          (isFloat64Unbounded_val Vf) hz
        linarith
      have h1 := mul_le_mul_of_nonneg_left W2 half0
      have h2 := mul_le_mul_of_nonneg_left Ve (show 0 ≤ 8000 * u by linarith)
      have q2 : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      have h3 : (1 + 8000 * u + 6 * u) * V ≤ (1 - u / 2) * (1 + 9004 * u) * V := by
        refine mul_le_mul_of_nonneg_right ?_ V0
        have e : (1 - u / 2) * (1 + 9004 * u) = 1 + 9004 * u - u / 2 - 9004 * (u * u) / 2 := by ring
        rw [e]; linarith
      have h4 := mul_nonneg u0.le e0.le
      linarith
  refine ⟨q0, fun i j => ?_⟩
  obtain ⟨fv, _⟩ := hv i j
  obtain ⟨bf, ff⟩ := mul_rn_isFin_args M fv
  have vv := mul_rn_val M fv
  set B := (bound i j).val with hB
  set f := (factor i).val with hf
  have fl := low i ff
  rcases le_or_gt B 0 with hB0 | hB0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (E0 i) hB0) q0
  have f0 : 0 ≤ f := le_trans (mul_nonneg (pow_nonneg (by linarith) 4) (E0 i)) fl
  have le : (v i j).val ≤ V := by
    have h := hmax i j
    obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin fv
    obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin Vf
    have e1 : (v i j).val = a := by rw [ea]; rfl
    have e2 : V = b := by rw [hV, eb]; rfl
    rw [ea, eb] at h
    rw [e1, e2]; exact h
  have r := (abs_le.1 (abs_rn_sub_le M (B * f))).1
  have Bf0 : 0 ≤ B * f := mul_nonneg hB0.le f0
  rw [abs_of_nonneg Bf0] at r
  have v2 : (v i j).val = M.rn (B * f) := vv
  have h1 : (1 - u) * (B * f) ≤ V + etaMin / 2 := by linarith
  have h2 : (1 - u) ^ 4 * E i * B ≤ B * f := by
    have := mul_le_mul_of_nonneg_left fl hB0.le
    linarith
  have h3 : (1 - u) ^ 5 * (E i * B) ≤ V + etaMin / 2 := by
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - u by linarith)
    refine le_trans (le_of_eq ?_) (h4.trans h1)
    ring
  have k : 1 ≤ (1 + 6 * u) * (1 - u) ^ 5 := by
    have h5 : 1 - 5 * u ≤ (1 - u) ^ 5 := by
      have h := one_add_mul_le_pow (a := -u) (by linarith) 5
      rw [← sub_eq_add_neg] at h
      refine le_trans (le_of_eq ?_) h
      push_cast; ring
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 + 6 * u by linarith)
    refine le_trans ?_ h6
    have q2 : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
    have e : (1 + 6 * u) * (1 - 5 * u) = 1 + u - 30 * (u * u) := by ring
    rw [e]; linarith
  have EB : 0 ≤ E i * B := mul_nonneg (E0 i) hB0.le
  calc E i * B ≤ (1 + 6 * u) * (1 - u) ^ 5 * (E i * B) := le_mul_of_one_le_left EB k
    _ = (1 + 6 * u) * ((1 - u) ^ 5 * (E i * B)) := by ring
    _ ≤ (1 + 6 * u) * (V + etaMin / 2) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ ≤ q := main

/-- Every point of `[t_0, t_n]` lies in a cell of the grid. -/
private lemma in_cell {n : ℕ} (a : Fin (n + 1) → ℝ) {z : ℝ} (h0 : a 0 ≤ z) (h1 : z ≤ a (Fin.last n))
    (hn : 0 < n) : ∃ i : Fin n, a i.castSucc ≤ z ∧ z ≤ a i.succ := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (a (Fin.last n).castSucc) z with h | h
    · exact ⟨Fin.last n, h, by rwa [Fin.succ_last]⟩
    have pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | p
      · exact absurd h0 (not_le.2 h)
      · exact p
    obtain ⟨i, c1, c2⟩ := ih (fun k => a k.castSucc) h0 h.le pos
    refine ⟨i.castSucc, c1, ?_⟩
    rw [Fin.succ_castSucc]; exact c2

/-- **Contract of `second_model_suprema`.** `L₀ ∈ [10, 100]`. At **every** point `(t, x)` of `[0,1] × [0,1]`: a number
`s` that is at most `(1-t)² B / L₀` for **every** cell of the grid that holds the point, `B` the entry of
`strain_scaled` for that cell, is at most `sup_S`. The same holds for `curl_scaled` and `sup_curl`. So the caller may
have its cell bounds at some points only, for example for `0 < t < 1`. No assumption against underflow. -/
theorem second_model_suprema.contract (M : ArithModel) {n m : ℕ} {t : Fin (n + 1) → Float64Val}
    {x : Fin (m + 1) → Float64Val} {L0 : Float64Val} {finite : Fin n → Fin m → Bool}
    {curl_scaled strain_scaled : Fin n → Fin m → Float64Val} {out : ℚ × ℚ × String}
    (L0f : L0.IsFin) (L10 : 10 ≤ L0.val) (L100 : L0.val ≤ 100)
    (returned : out ∈ second_model_suprema M t x L0 finite curl_scaled strain_scaled) :
    (∀ i j, finite i j = true) ∧ out.2.2 = "operator" ∧
    ∀ (bound : Fin n → Fin m → Float64Val) (q : ℚ),
      (bound = curl_scaled ∧ q = out.1) ∨ (bound = strain_scaled ∧ q = out.2.1) →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℝ,
      (∀ i j, τ ∈ Set.Icc (t i.castSucc).val (t i.succ).val → ξ ∈ Set.Icc (x j.castSucc).val (x j.succ).val →
        s ≤ (1 - τ) ^ 2 * (bound i j).val / L0.val) →
      s ≤ q := by
  have u0 := u_pos
  have us := u_small.1
  rw [second_model_suprema_def] at returned
  obtain ⟨_, ⟨tf, xf, t0, t1, x0, x1, tm, xm⟩, _, hfin, curl, hc, strain, hs, eo⟩ := returned
  have eo' : out = (curl, strain, "operator") := eo
  refine ⟨hfin, by rw [eo'], fun bound q which τ hτ ξ hξ val hval => ?_⟩
  set L := L0.val with hL
  have L0' : 0 < L := by linarith
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | p
    · have : (t (Fin.last 0)) = t 0 := rfl
      rw [this, t0] at t1
      exact absurd t1 (by norm_num)
    · exact p
  have m0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | p
    · have : (x (Fin.last 0)) = x 0 := rfl
      rw [this, x0] at x1
      exact absurd x1 (by norm_num)
    · exact p
  -- the grid points that start a cell
  have start : ∀ i : Fin n, 0 ≤ (t i.castSucc).val ∧ (t i.castSucc).val < 1 := by
    intro i
    constructor
    · rw [← t0]; exact tm.monotone (Fin.zero_le _)
    · rw [← t1]; exact tm (Fin.castSucc_lt_last i)
  set E : Fin n → ℝ := fun i => (1 - (t i.castSucc).val) ^ 2 / L with hE
  have E0 : ∀ i, 0 ≤ E i := fun i => div_nonneg (sq_nonneg _) L0'.le
  set factor := fun i : Fin n =>
    M.div_rn (M.mul_rn (M.sub_rn float64One (t i.castSucc)) (M.sub_rn float64One (t i.castSucc))) L0 with hfac
  have low : ∀ i, (factor i).IsFin → (1 - u) ^ 4 * E i ≤ (factor i).val := by
    intro i ff
    have sq : (M.mul_rn (M.sub_rn float64One (t i.castSucc)) (M.sub_rn float64One (t i.castSucc))).IsFin :=
      div_rn_isFin_left M ff
    have sf := (mul_rn_isFin_args M sq).1
    have v1 := sub_rn_val M sf
    rw [one_val.2] at v1
    have v2 := mul_rn_val M sq
    have v3 := div_rn_val M sq L0f ff
    set a := (t i.castSucc).val with ha
    set s := (M.sub_rn float64One (t i.castSucc)).val with hs'
    set p := (M.mul_rn (M.sub_rn float64One (t i.castSucc)) (M.sub_rn float64One (t i.castSucc))).val with hp
    have gapa : 1 / 2 ^ 53 ≤ 1 - a := one_sub_ge (isFloat64Unbounded_val (tf _)) (start i).2
    have w0 : 0 ≤ 1 - u := by linarith
    have w2 : 1 / 2 ≤ 1 - u := by linarith
    have s1 : (1 - u) * (1 - a) ≤ s := by
      rw [v1]; exact rn_low M (le_trans (by norm_num) gapa)
    have s2 : 1 / 2 ^ 54 ≤ s := by
      refine le_trans ?_ s1
      have := mul_le_mul w2 gapa (by positivity) w0
      refine le_trans (le_of_eq (by norm_num)) this
    have s0 : 0 ≤ s := le_trans (by positivity) s2
    have ss : 1 / 2 ^ 108 ≤ s * s := by
      have := mul_le_mul s2 s2 (by positivity) s0
      refine le_trans (le_of_eq (by norm_num)) this
    have p1 : (1 - u) * (s * s) ≤ p := by
      rw [v2]; exact rn_low M (le_trans (by norm_num) ss)
    have p2 : 1 / 2 ^ 109 ≤ p := by
      refine le_trans ?_ p1
      have := mul_le_mul w2 ss (by positivity) w0
      refine le_trans (le_of_eq (by norm_num)) this
    have d1 : 1 / 2 ^ 116 ≤ p / L := by
      rw [le_div_iff₀ L0']
      have h1 : 1 / 2 ^ 116 * L ≤ 1 / 2 ^ 116 * 100 := mul_le_mul_of_nonneg_left L100 (by positivity)
      have h2 : (1 : ℝ) / 2 ^ 116 * 100 ≤ 1 / 2 ^ 109 := by norm_num
      linarith
    have d2 : (1 - u) * (p / L) ≤ (factor i).val := by
      change (1 - u) * (p / L) ≤ (M.div_rn _ L0).val
      rw [v3]; exact rn_low M (le_trans (by norm_num) d1)
    refine le_trans ?_ d2
    have sq2 : ((1 - u) * (1 - a)) ^ 2 ≤ s ^ 2 := by
      refine pow_le_pow_left₀ (mul_nonneg w0 ?_) s1 2
      exact le_trans (by positivity) gapa
    have h1 : (1 - u) ^ 3 * (1 - a) ^ 2 ≤ p := by
      have h2 := mul_le_mul_of_nonneg_left sq2 w0
      rw [← pow_two] at p1
      refine le_trans (le_of_eq ?_) (h2.trans p1)
      ring
    have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 L0'.le) w0
    refine le_trans (le_of_eq ?_) h3
    simp only [hE]; ring
  have key : 0 ≤ (q : ℝ) ∧ ∀ i j, E i * (bound i j).val ≤ q := by
    rcases which with ⟨hb, hq⟩ | ⟨hb, hq⟩
    · rw [hb, hq, eo']; exact summary_of_bound M E0 low hc
    · rw [hb, hq, eo']; exact summary_of_bound M E0 low hs
  obtain ⟨i, ci1, ci2⟩ := in_cell (fun k => (t k).val) (z := τ) (by rw [t0]; exact hτ.1) (by rw [t1]; exact hτ.2) n0
  obtain ⟨j, cj1, cj2⟩ := in_cell (fun k => (x k).val) (z := ξ) (by rw [x0]; exact hξ.1) (by rw [x1]; exact hξ.2) m0
  have h := hval i j ⟨ci1, ci2⟩ ⟨cj1, cj2⟩
  refine h.trans ?_
  rcases le_or_gt (bound i j).val 0 with hb | hb
  · refine le_trans ?_ key.1
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hb) L0'.le
  refine le_trans ?_ (key.2 i j)
  have mono : (1 - τ) ^ 2 ≤ (1 - (t i.castSucc).val) ^ 2 := by
    refine pow_le_pow_left₀ (by linarith [hτ.2]) ?_ 2
    have : (t i.castSucc).val ≤ τ := ci1
    linarith
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right mono hb.le) L0'.le
  refine this.trans (le_of_eq ?_)
  simp only [hE]; ring

/-- The model has a result: with all bounds 0, `L₀ = 10` and one cell. -/
theorem second_model_suprema.exists_result (M : ArithModel) :
    ∃ out, out ∈ second_model_suprema M (n := 1) (m := 1) ![float64Zero, float64One] ![float64Zero, float64One]
      (lit M 10) (fun _ _ => true) (fun _ _ => float64Zero) (fun _ _ => float64Zero) := by
  have u0 := u_pos
  have z : float64Zero.val = 0 := rfl
  have o : float64One.val = 1 := rfl
  have zf : float64Zero.IsFin := trivial
  have big : (2 : ℝ) ^ (100 : ℤ) ≤ omegaMax := by
    have h := (isFloat64_zpow (e := 100) (by norm_num) (by norm_num)).2
    rwa [abs_of_nonneg (zpow_nonneg zero_le_two _)] at h
  have small : ∀ a : ℝ, |a| ≤ 1000 → |M.rn a| ≤ omegaMax := by
    intro a ha
    have h := abs_rn_sub_le M a
    have h1 := abs_sub_abs_le_abs_sub (M.rn a) a
    have h2 : u * |a| ≤ 1 * 1000 := by
      refine mul_le_mul ?_ ha (abs_nonneg _) zero_le_one
      rw [u_eq]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
    have h3 : etaMin ≤ 1 := by
      unfold etaMin; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
    refine le_trans ?_ big
    have h4 : (3000 : ℝ) ≤ 2 ^ (100 : ℤ) := by norm_num
    linarith [etaMin_nonneg]
  have rn1 : M.rn 1 = 1 := rn_one M
  have rn10 : M.rn 10 = 10 := by
    refine rn_of_isFloat64 M ?_
    have h : IsFloat64 (10 : ℝ) := by
      refine ⟨⟨5, 1, by norm_num, by norm_num, by norm_num⟩, ?_⟩
      refine le_trans ?_ big
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
    exact h
  have Lf : (lit M 10).IsFin := (roundRNVal_isFin_iff M).2 (small 10 (by norm_num))
  have Lv : (lit M 10).val = 10 := by
    rw [show (lit M 10).val = M.rn 10 from roundRNVal_val M Lf, rn10]
  have t0f : (M.sub_rn float64One float64Zero).IsFin :=
    (sub_rn_isFin_iff M).2 ⟨trivial, zf, small _ (by rw [o, z]; norm_num)⟩
  have s0 : (M.sub_rn float64One float64Zero).val = 1 := by
    rw [sub_rn_val M t0f, o, z, sub_zero, rn1]
  have pf : (M.mul_rn (M.sub_rn float64One float64Zero) (M.sub_rn float64One float64Zero)).IsFin :=
    (mul_rn_isFin_iff M).2 ⟨t0f, t0f, small _ (by rw [s0]; norm_num)⟩
  have pv : (M.mul_rn (M.sub_rn float64One float64Zero) (M.sub_rn float64One float64Zero)).val = 1 := by
    rw [mul_rn_val M pf, s0, one_mul, rn1]
  have Fz : ∀ fac : Float64Val, fac.IsFin → |fac.val| ≤ 1 →
      (M.mul_rn float64Zero fac).IsFin ∧ (M.mul_rn float64Zero fac).val = 0 := by
    intro fac ff _
    have h : (M.mul_rn float64Zero fac).IsFin :=
      (mul_rn_isFin_iff M).2 ⟨zf, ff, small _ (by rw [z, zero_mul]; norm_num)⟩
    exact ⟨h, by rw [mul_rn_val M h, z, zero_mul, rn_zero]⟩
  set fac := M.div_rn (M.mul_rn (M.sub_rn float64One float64Zero) (M.sub_rn float64One float64Zero)) (lit M 10)
    with hfac
  have q10 : |(1 : ℝ) / 10| ≤ 1000 := by rw [abs_of_nonneg (by norm_num)]; norm_num
  have facf : fac.IsFin := by
    rw [hfac, div_rn_finite M pf Lf (by rw [Lv]; norm_num), pv, Lv]
    exact (roundRNVal_isFin_iff M).2 (small _ q10)
  have facv : |fac.val| ≤ 1 := by
    rw [hfac, div_rn_val M pf Lf (by rw [← hfac]; exact facf), pv, Lv]
    have h1 : M.rn (1 / 10) ≤ M.rn 1 := rn_mono M (by norm_num)
    rw [rn1] at h1
    rwa [abs_of_nonneg (rn_nonneg M (by norm_num))]
  have cf : (roundUp M).IsFin := by
    have lf : (lit M (1 / 10 ^ 12)).IsFin :=
      (roundRNVal_isFin_iff M).2 (small _ (by rw [abs_of_nonneg (by positivity)]; norm_num))
    refine (add_rn_isFin_iff M).2 ⟨trivial, lf, small _ ?_⟩
    rw [o, show (lit M (1 / 10 ^ 12)).val = M.rn (1 / 10 ^ 12) from roundRNVal_val M lf]
    have h1 : M.rn (1 / 10 ^ 12) ≤ M.rn 1 := rn_mono M (by norm_num)
    rw [rn1] at h1
    have h2 := rn_nonneg M (show (0 : ℝ) ≤ 1 / 10 ^ 12 by positivity)
    rw [abs_of_nonneg (by linarith)]; linarith
  have pz := Fz _ cf
  have v := Fz fac facf facv
  set top := M.mul_rn float64Zero fac with htop
  have tz : (M.mul_rn top (roundUp M)).IsFin ∧ (M.mul_rn top (roundUp M)).val = 0 := by
    have h : (M.mul_rn top (roundUp M)).IsFin :=
      (mul_rn_isFin_iff M).2 ⟨v.1, cf, small _ (by rw [v.2, zero_mul]; norm_num)⟩
    exact ⟨h, by rw [mul_rn_val M h, v.2, zero_mul, rn_zero]⟩
  have one : (1 : ℚ) ∈ summary_of M (n := 1) (m := 1) (fun _ => fac) (fun _ _ => float64Zero) := by
    have le : top.le top := by
      obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin v.1
      rw [ea]; exact le_refl a
    unfold summary_of
    refine ⟨(), fun _ _ => ⟨v.1, le_of_eq v.2.symm⟩, top, ⟨⟨0, 0, rfl⟩, fun _ _ => le⟩, float64One,
      fun _ => ⟨tz.1, by rw [tz.2, o]; norm_num⟩, (), trivial, ?_⟩
    change |((1 : ℚ) : ℝ) - float64One.val| ≤ 5 / 10 ^ 17 * |float64One.val|
    rw [o]; norm_num
  have mono : StrictMono fun i : Fin 2 => (![float64Zero, float64One] i).val := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | (change (0 : ℝ) < 1; norm_num)
  have fin2 : ∀ i : Fin 2, (![float64Zero, float64One] i).IsFin := by
    intro i; fin_cases i <;> trivial
  have eq : (fun i : Fin 1 => M.div_rn (M.mul_rn (M.sub_rn float64One (![float64Zero, float64One] i.castSucc))
      (M.sub_rn float64One (![float64Zero, float64One] i.castSucc))) (lit M 10)) = fun _ => fac := by
    funext i; fin_cases i; rfl
  refine ⟨(1, 1, "operator"), ?_⟩
  rw [second_model_suprema_def]
  refine ⟨(), ⟨fin2, fin2, z, o, z, o, mono, mono⟩, (), fun _ _ => rfl, 1, ?_, 1, ?_, rfl⟩
  · rw [eq]; exact one
  · rw [eq]; exact one

end bounds.second_model_summary
#print axioms bounds.second_model_summary.second_model_suprema.contract
