import Audit.Common.Fields
import Audit.Common.Library
import Audit.Common.Prog
import Audit.Common.Blossom
import Audit.arith.range_monitor_numpy

/-!
# `bounds/bernstein.py`

Page: `Audit/bounds/bernstein.md`. In this order: `MidRad.upper` and, of `SplineCells.__init__`, the step for the pair
`Q`; then `MidRad.__add__`, `MidRad.__mul__`, `differenced_coefficients`, `bezier_extraction`; then `bernstein_hull`.
The exact mathematics of splines is in `Audit/Common/Blossom.lean`.
-/


open NSOrbit NSOrbit.KitFloat Common

namespace bounds.bernstein

/-! ## `MidRad.upper` (lines 90-92) -/

/-- `abs(self.mid)`. A real number: exact. A complex array: NumPy's modulus, of which only this is used: for
`x + 0i` it is exactly `|x|` (`Assumptions.md`, section 8, L7). For other complex numbers nothing is said. -/
noncomputable def MidRad.modulus : {k : Kind} → NumOf k → Prog Float64Val
  | .real, x => pure (Float64Val.abs x)
  | .complex, z => Prog.any fun f => z.2 = float64Zero → f = z.1.abs

theorem MidRad.exists_modulus : {k : Kind} → (x : NumOf k) → ∃ a, a ∈ MidRad.modulus x
  | .real, _ => Prog.exists_pure _
  | .complex, z => ⟨(z : ComplexF).1.abs, fun _ => rfl⟩

/-- `EPS4 = 2^-48`, line 18. -/
noncomputable def EPS4 (M : ArithModel) : Float64Val := lit M ((2 : ℝ) ^ (-48 : ℤ))

/-- `MidRad.upper`: `(abs(mid) + rad) * (1 + EPS4)`. -/
noncomputable def MidRad.upper (M : ArithModel) {k : Kind} (p : _root_.MidRad k) : Prog Float64Val := do
  let a ← MidRad.modulus p.1
  pure (M.mul_rn (M.add_rn a p.2) (M.add_rn float64One (EPS4 M)))

theorem MidRad.upper.exists_result (M : ArithModel) {k : Kind} (p : _root_.MidRad k) : ∃ v, v ∈ MidRad.upper M p :=
  Prog.exists_bind (MidRad.exists_modulus p.1) fun _ _ => Prog.exists_pure _

private lemma one_add_eps4 (M : ArithModel) :
    (M.add_rn float64One (EPS4 M)).IsFin ∧ (M.add_rn float64One (EPS4 M)).val = 1 + 32 * u := by
  have h48 : IsFloat64Unbounded ((2 : ℝ) ^ (-48 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
  have hsmall : |(2 : ℝ) ^ (-48 : ℤ)| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) one_le_omegaMax
  have hl := lit_val M hsmall
  have hv : (EPS4 M).val = (2 : ℝ) ^ (-48 : ℤ) := hl.2.trans (rn_of_unbounded M h48)
  have h32 : (2 : ℝ) ^ (-48 : ℤ) = 32 * u := by unfold u; norm_num
  have hsum : IsFloat64Unbounded (1 + 32 * u) := by
    have : (1 : ℝ) + 32 * u = ((2 ^ 48 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-48 : ℤ) := by
      unfold u; norm_num
    rw [this]
    exact isFloat64Unbounded_of_mul_zpow (by norm_num) (by norm_num)
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hE : (EPS4 M).IsFin := hl.1
  have hfin : (M.add_rn float64One (EPS4 M)).IsFin := by
    rw [add_rn_finite M isFin_float64One hE, val_float64One, hv, h32, roundRNVal_isFin_iff,
      rn_of_unbounded M hsum, abs_of_nonneg (by linarith [u_nonneg])]
    exact le_trans (by linarith) two_le_omegaMax
  refine ⟨hfin, ?_⟩
  rw [add_rn_val M hfin, val_float64One, hv, h32, rn_of_unbounded M hsum]

private lemma abs_eq_norm_real (x : Float64Val) : (Float64Val.abs x).val = ‖NumOf.val (k := .real) x‖ := by
  change _ = ‖((x.val : ℝ) : ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs, val_abs]

/-- `MidRad.upper`. The pair encloses `z`. At `weights/functions.py:153` the middle is stored as a complex number with
imaginary part exactly 0. The result is never `-∞`; if it is finite, middle and radius are finite and it is at least
`|m| + r ≥ |z|`, with the reserve `29 u` if `|m| + r` is in the normal range (for both kinds of middle; the page claims
`20 u` for the complex one). The page's assumption `m = 0` or `|m| ≥ 2^-1000` is not needed. -/
theorem MidRad.upper.contract (M : ArithModel) {k : Kind} (p : _root_.MidRad k) (z : ℂ)
    -- page, Assumes, first item: the pair encloses `z` (callers: `weights/functions.py`, `weights/tail.py:133`)
    (encloses : _root_.MidRad.Encloses p z)
    -- page, second item: a complex middle has the imaginary part 0 (`weights/functions.py:153`)
    (imag_zero : ∀ (h : k = .complex), ((h ▸ p.1 : NumOf .complex) : ComplexF).2 = float64Zero)
    {v : Float64Val} (call : v ∈ MidRad.upper M p) :
    v ≠ .negInf ∧ (v.IsFin → p.1.IsFin ∧ p.2.IsFin ∧ ‖z‖ ≤ ‖p.1.val‖ + p.2.val ∧ ‖p.1.val‖ + p.2.val ≤ v.val ∧
      ‖z‖ ≤ v.val ∧ ((2 : ℝ) ^ (-1022 : ℤ) ≤ ‖p.1.val‖ + p.2.val →
        (1 + 29 * u) * (‖p.1.val‖ + p.2.val) ≤ v.val)) := by
  obtain ⟨a, ha, hv⟩ := call
  have hv' : v = M.mul_rn (M.add_rn a p.2) (M.add_rn float64One (EPS4 M)) := hv
  subst hv'
  -- the modulus
  have hmod : NonNegOrInf a ∧ (a.IsFin → p.1.IsFin ∧ a.val = ‖p.1.val‖) := by
    cases k with
    | real =>
      have h : a = Float64Val.abs p.1 := ha
      subst h
      refine ⟨nonNegOrInf_abs _, fun hf => ⟨isFin_abs_iff.1 hf, ?_⟩⟩
      exact abs_eq_norm_real p.1
    | complex =>
      have him : (p.1 : ComplexF).2 = float64Zero := imag_zero rfl
      have h : a = (p.1 : ComplexF).1.abs := ha him
      subst h
      refine ⟨nonNegOrInf_abs _, fun hf => ⟨⟨isFin_abs_iff.1 hf, by rw [him]; exact isFin_float64Zero⟩, ?_⟩⟩
      change (p.1 : ComplexF).1.abs.val = ‖ComplexF.val p.1‖
      have hz : ComplexF.val p.1 = (((p.1 : ComplexF).1.val : ℝ) : ℂ) := by
        unfold ComplexF.val
        rw [him]
        apply Complex.ext <;> simp [float64Zero, Float64Val.val]
      rw [hz, val_abs, Complex.norm_real, Real.norm_eq_abs]
  have hc := one_add_eps4 M
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  refine ⟨?_, fun hf => ?_⟩
  · refine (nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M hmod.1 encloses.1) (nonNegOrInf_of_fin hc.1 ?_)).1
    rw [hc.2]; linarith
  have h1 := mul_rn_isFin_args M hf
  have h2 := add_rn_isFin_args M h1.1
  have hm := hmod.2 h2.1
  have he := encloses.2.2 h2.2
  have hr0 := encloses.1.2 h2.2
  have hz : ‖z‖ ≤ ‖p.1.val‖ + p.2.val := by
    have := norm_le_norm_add_norm_sub' z p.1.val
    linarith [he.2]
  set s := M.add_rn a p.2 with hs
  set S := ‖p.1.val‖ + p.2.val with hS
  have hS0 : 0 ≤ S := add_nonneg (norm_nonneg _) hr0
  have hav : a.val + p.2.val = S := by rw [hm.2]
  have hsv : s.val = M.rn S := by rw [hs, add_rn_val M h1.1, hav]
  have hs0 : 0 ≤ s.val := by rw [hsv]; exact rn_nonneg M hS0
  have hvv : (M.mul_rn s (M.add_rn float64One (EPS4 M))).val = M.rn (s.val * (1 + 32 * u)) := by
    rw [mul_rn_val M hf, hc.2]
  have hsU : IsFloat64Unbounded s.val := isFloat64Unbounded_val h1.1
  have hge : s.val ≤ (M.mul_rn s (M.add_rn float64One (EPS4 M))).val := by
    rw [hvv]
    exact le_rn_of_le M hsU (le_mul_of_one_le_right hs0 (by linarith))
  have hbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ S → (1 + 29 * u) * S ≤ (M.mul_rn s (M.add_rn float64One (EPS4 M))).val := by
    intro hn
    have h3 : (1 - u) * S ≤ s.val := by rw [hsv]; exact rn_ge_of_normal M hn
    have h4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ s.val := by
      rw [hsv]; exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) hn
    have h5 : (2 : ℝ) ^ (-1022 : ℤ) ≤ s.val * (1 + 32 * u) :=
      le_trans h4 (le_mul_of_one_le_right hs0 (by linarith))
    rw [hvv]
    refine le_trans ?_ (rn_ge_of_normal M h5)
    have h6 : (1 - u) * ((1 - u) * S * (1 + 32 * u)) ≤ (1 - u) * (s.val * (1 + 32 * u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by linarith)) one_sub_u_nonneg
    refine le_trans ?_ h6
    have h7 : 1 + 29 * u ≤ (1 - u) * ((1 - u) * (1 + 32 * u)) := by
      have h8 : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (le_trans hu (by norm_num)) hu0
      have h9 : 0 ≤ u * u * u := mul_nonneg (mul_nonneg hu0 hu0) hu0
      nlinarith
    have h10 := mul_le_mul_of_nonneg_right h7 hS0
    exact le_of_le_of_eq h10 (by ring)
  have hSv : S ≤ (M.mul_rn s (M.add_rn float64One (EPS4 M))).val := by
    by_cases hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ S
    · exact le_trans (le_mul_of_one_le_left hS0 (by linarith)) (hbig hn)
    -- below the normal range the sum is exact
    have hn' : S < (2 : ℝ) ^ (-1022 : ℤ) := not_le.1 hn
    have hexact : IsFloat64Unbounded S := by
      obtain ⟨i, hi⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val h2.1)
      obtain ⟨j, hj⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val h2.2)
      have hij : S = ((i + j : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
        rw [← hav, hi, hj, etaMin_eq]; push_cast; ring
      rw [hij]
      refine isFloat64Unbounded_of_mul_zpow (by norm_num) ?_
      rw [← hij, abs_of_nonneg hS0]
      exact hn'.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [hsv, rn_of_unbounded M hexact] at hge
    exact hge
  exact ⟨hm.1, h2.2, hz, hSv, hz.trans hSv, hbig⟩

/-- The assumptions of `MidRad.upper.contract` can hold together: the pair `(0, 1)` and `z = 0`. -/
example (M : ArithModel) : ∃ v, v ∈ MidRad.upper M (k := .real) (float64Zero, float64One) ∧
    _root_.MidRad.Encloses (k := .real) (float64Zero, float64One) 0 := by
  obtain ⟨v, hv⟩ := MidRad.upper.exists_result M (k := .real) (float64Zero, float64One)
  refine ⟨v, hv, nonNegOrInf_one, fun _ => Complex.zero_im, fun _ => ⟨isFin_float64Zero, ?_⟩⟩
  change ‖(0 : ℂ) - ((float64Zero.val : ℝ) : ℂ)‖ ≤ float64One.val
  rw [val_float64Zero, val_float64One, Complex.ofReal_zero, sub_zero, norm_zero]
  norm_num

/-! ## `SplineCells.__init__`: the pair `Q` (lines 203-206)

The other steps of this function call `_from_balls`, `cell_ball` and `cell_ranges`. -/

/-- `np.maximum(a, 0)`: 0 if `a` is below 0, otherwise `a` ("not a number" stays). -/
noncomputable def npMax0 (a : Float64Val) : Float64Val :=
  open Classical in if a.lt float64Zero then float64Zero else a

/-- Lines 203-206: the pair `Q` for `sqrt(1 - x^2)` from the pair `q` for `1 - x^2`. -/
noncomputable def SplineCells.__init__.Q (M : ArithModel) (q : _root_.MidRad .real) : _root_.MidRad .real :=
  let m : Float64Val := q.1
  let lo := npMax0 (M.sub_rn m q.2)
  let hi := M.add_rn m q.2
  let g := M.sqrt_rn hi
  let l := M.sqrt_rn lo
  (M.mul_rn (M.add_rn g l) (lit M (1 / 2)),
    M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) (M.add_rn float64One (lit M (1 / 10 ^ 12))))
      (lit M (1 / 10 ^ 15)))

/-- A rounded root of a float is within `u` of the root: the root is 0 or in the normal range. -/
private lemma sqrt_err (M : ArithModel) {a : Float64Val} (ha : a.IsFin) (h0 : 0 ≤ a.val) (hf : (M.sqrt_rn a).IsFin) :
    |(M.sqrt_rn a).val - Real.sqrt a.val| ≤ u * Real.sqrt a.val := by
  rw [sqrt_rn_val M hf]
  have h := rn_rel_err M (x := Real.sqrt a.val) (by
    rcases eq_or_lt_of_le h0 with hz | hp
    · exact Or.inl (by rw [← hz, Real.sqrt_zero])
    refine Or.inr ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hxmin : (2 : ℝ) ^ (-1074 : ℤ) ≤ a.val := by
      obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val ha)
      have h5 : (0 : ℝ) < n := by
        rw [hn] at hp; exact (pos_iff_pos_of_mul_pos hp).2 etaMin_pos
      have h6 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 h5 : 0 < n)
      rw [hn, ← etaMin_eq]
      exact le_mul_of_one_le_left etaMin_nonneg h6
    have h5 : (2 : ℝ) ^ (-537 : ℤ) ≤ Real.sqrt a.val := by
      refine (Real.le_sqrt (zpow_pos (by norm_num) _).le h0).2 ?_
      refine le_of_eq_of_le ?_ hxmin
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h5)
  rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at h

/-- The arithmetic of line 206: from the errors of the two roots and of the last steps. -/
private lemma sqrt_pair_bound {w g l mid rad : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hl0 : 0 ≤ l) (hlg : l ≤ g)
    (hwg : (1 - u) * ((1 - u) * w) ≤ g) (hlw : l ≤ (1 + 2 * u) * w)
    (hmid : |mid - (g + l) / 2| ≤ 1001 / 1000 * u * (g + l) + etaMin)
    (hrad : (1 + 8980 * u) * ((g - l) / 2) + 89 / 10 * u - 8 * etaMin ≤ rad) :
    |w - mid| ≤ rad := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have heta : etaMin ≤ u / 1000 := by
    have h1 : etaMin ≤ (2 : ℝ) ^ (-63 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine h1.trans ?_
    unfold u; norm_num
  have hg0 : 0 ≤ g := hl0.trans hlg
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  -- `w` lies between the two roots
  have hup : w ≤ (1 + 3 * u) * g := by
    have h1 : 1 ≤ (1 + 3 * u) * ((1 - u) * (1 - u)) := by
      have h2 : 0 ≤ u * u * u := mul_nonneg (mul_nonneg hu0 hu0) hu0
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 hw0
    rw [one_mul] at h3
    refine h3.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hwg (by linarith)))
  have hlo : l - 2 * u * l ≤ w := by
    have h1 : (1 - 2 * u) * l ≤ (1 - 2 * u) * ((1 + 2 * u) * w) := mul_le_mul_of_nonneg_left hlw (by linarith)
    have h2 : (1 - 2 * u) * ((1 + 2 * u) * w) ≤ w := by
      have h3 : 0 ≤ u * u * w := mul_nonneg (mul_nonneg hu0 hu0) hw0
      nlinarith
    linarith
  have hl1 : l ≤ 101 / 100 :=
    hlw.trans (le_trans (mul_le_mul_of_nonneg_left hw1 (by linarith)) (by linarith))
  have hug : u * l ≤ u * g := mul_le_mul_of_nonneg_left hlg hu0
  have hul : u * l ≤ u * (101 / 100) := mul_le_mul_of_nonneg_left hl1 hu0
  have huh : 0 ≤ u * (g - l) := mul_nonneg hu0 (by linarith)
  have hmain : |w - (g + l) / 2| ≤ (g - l) / 2 + 3 * u * g := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hu0 hg0]
  have htri : |w - mid| ≤ |w - (g + l) / 2| + |mid - (g + l) / 2| := by
    rw [abs_sub_comm mid]; exact abs_sub_le _ _ _
  refine htri.trans (le_trans (add_le_add hmain hmid) (le_trans ?_ hrad))
  nlinarith

private lemma rounded_ne_negInf (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : roundRNVal M.rn M.rn_mem x ≠ .negInf := by
  intro h
  unfold roundRNVal at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  have h3 : x = 0 := le_antisymm (not_lt.1 h2) hx
  exact h1 (by rw [h3, rn_zero, abs_zero]; exact omegaMax_nonneg)

private lemma sqrt_ne_negInf (M : ArithModel) (a : Float64Val) : M.sqrt_rn a ≠ .negInf := by
  intro h
  rw [M.sqrt_rn_eq] at h
  rcases a with ⟨x, hx⟩ | _ | _ | _
  · dsimp only at h
    split at h
    · exact rounded_ne_negInf M (Real.sqrt_nonneg _) h
    · cases h
  all_goals simp at h

private lemma sqrt_ne_posInf (M : ArithModel) {a : Float64Val} (ha : a ≠ .posInf) : M.sqrt_rn a ≠ .posInf := by
  intro h
  rw [M.sqrt_rn_eq] at h
  rcases a with ⟨x, hx⟩ | _ | _ | _
  · dsimp only at h
    split at h
    · unfold roundRNVal at h
      split at h
      · cases h
      rename_i h3
      refine h3 (abs_rn_le_omegaMax M ?_)
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have h4 : Real.sqrt x ≤ (2 : ℝ) ^ (512 : ℤ) := by
        rw [Real.sqrt_le_left (zpow_nonneg (by norm_num) _), ← zpow_natCast, ← zpow_mul]
        exact le_trans (le_trans (le_abs_self _) hx.2) (le_trans omegaMax_lt_two_zpow.le (le_of_eq (by norm_num)))
      exact h4.trans (two_zpow_le_omegaMax (by norm_num))
    · cases h
  · exact ha rfl
  all_goals simp at h

private lemma lower_ne_posInf (M : ArithModel) {m r : Float64Val} (hr0 : NonNegOrInf r) (hmf : r.IsFin → m.IsFin) :
    npMax0 (M.sub_rn m r) ≠ .posInf := by
  have h1 : M.sub_rn m r ≠ .posInf := by
    intro h
    rw [M.sub_rn_eq] at h
    rcases r with ⟨rv, hrv⟩ | _ | _ | _
    · have hr00 : 0 ≤ rv := hr0.2 trivial
      obtain ⟨mv, hmv, hmm⟩ := exists_finite_of_isFin (hmf trivial)
      rw [hmm] at h
      change roundRNVal M.rn M.rn_mem (mv + -rv) = .posInf at h
      have h2 : M.rn (mv + -rv) ≤ mv := rn_le_of_le M hmv.1 (by linarith)
      unfold roundRNVal at h
      split at h
      · cases h
      rename_i h3
      split at h
      · rename_i h4
        refine h3 ?_
        rw [abs_of_nonneg (rn_nonneg M h4.le)]
        exact h2.trans (le_trans (le_abs_self _) hmv.2)
      · cases h
    · rcases m with ⟨mv, hmv⟩ | _ | _ | _ <;> simp [ieeeAdd, Float64Val.neg] at h
    · exact hr0.1 rfl
    · rcases m with ⟨mv, hmv⟩ | _ | _ | _ <;> simp [ieeeAdd, Float64Val.neg] at h
  intro h
  unfold npMax0 at h
  split at h
  · cases h
  · exact h1 h

/-- The two arguments of the roots are in order. -/
private lemma lower_le_upper (M : ArithModel) {m r : Float64Val} (hr0 : NonNegOrInf r)
    (hhi : (M.add_rn m r).IsFin ∧ 0 ≤ (M.add_rn m r).val) (hlo : (npMax0 (M.sub_rn m r)).IsFin) :
    (npMax0 (M.sub_rn m r)).val ≤ (M.add_rn m r).val := by
  have hmr := add_rn_isFin_args M hhi.1
  have hr00 : 0 ≤ r.val := hr0.2 hmr.2
  by_cases hlt : (M.sub_rn m r).lt float64Zero
  · have e : npMax0 (M.sub_rn m r) = float64Zero := by unfold npMax0; rw [if_pos hlt]
    rw [e]; simpa [float64Zero, Float64Val.val] using hhi.2
  have h1 : npMax0 (M.sub_rn m r) = M.sub_rn m r := by unfold npMax0; rw [if_neg hlt]
  rw [h1] at hlo ⊢
  rw [sub_rn_val M hlo, add_rn_val M hhi.1]
  exact rn_mono M (by linarith)

/-- The difference of the two roots is not negative. -/
private lemma root_diff_nonneg (M : ArithModel) {m r : Float64Val} (hr0 : NonNegOrInf r) (hmf : r.IsFin → m.IsFin) :
    NonNegOrInf (M.sub_rn (M.sqrt_rn (M.add_rn m r)) (M.sqrt_rn (npMax0 (M.sub_rn m r)))) := by
  have hle : (M.sqrt_rn (M.add_rn m r)).IsFin → (M.sqrt_rn (npMax0 (M.sub_rn m r))).IsFin →
      (M.sqrt_rn (npMax0 (M.sub_rn m r))).val ≤ (M.sqrt_rn (M.add_rn m r)).val := by
    intro hg hl
    have hhi := sqrt_rn_isFin_args M hg
    have hlo := sqrt_rn_isFin_args M hl
    rw [sqrt_rn_val M hl, sqrt_rn_val M hg]
    exact rn_mono M (Real.sqrt_le_sqrt (lower_le_upper M hr0 hhi hlo.1))
  have hl_ne' := sqrt_ne_posInf M (lower_ne_posInf M hr0 hmf)
  have hg_ne := sqrt_ne_negInf M (M.add_rn m r)
  have hl_ne := sqrt_ne_negInf M (npMax0 (M.sub_rn m r))
  generalize M.sqrt_rn (M.add_rn m r) = g at hle hg_ne ⊢
  generalize M.sqrt_rn (npMax0 (M.sub_rn m r)) = l at hle hl_ne hl_ne' ⊢
  refine ⟨fun h => ?_, fun hf => ?_⟩
  · rw [M.sub_rn_eq] at h
    rcases g with ⟨gv, hgv⟩ | _ | _ | _
    · rcases l with ⟨lv, hlv⟩ | _ | _ | _
      · change roundRNVal M.rn M.rn_mem (gv + -lv) = .negInf at h
        have h2 : lv ≤ gv := hle trivial trivial
        exact rounded_ne_negInf M (by linarith) h
      · exact hl_ne' rfl
      · exact hl_ne rfl
      · simp [ieeeAdd, Float64Val.neg] at h
    · rcases l with ⟨lv, hlv⟩ | _ | _ | _
      · simp [ieeeAdd, Float64Val.neg] at h
      · exact hl_ne' rfl
      · exact hl_ne rfl
      · simp [ieeeAdd, Float64Val.neg] at h
    · exact hg_ne rfl
    · rcases l with ⟨lv, hlv⟩ | _ | _ | _ <;> simp [ieeeAdd, Float64Val.neg] at h
  · have hgl := sub_rn_isFin_args M hf
    rw [sub_rn_val M hf]
    exact rn_nonneg M (by linarith [hle hgl.1 hgl.2])

/-- The two constants of line 206. -/
private lemma line206_constants (M : ArithModel) :
    ((M.add_rn float64One (lit M (1 / 10 ^ 12))).IsFin ∧
      1 + 9000 * u ≤ (M.add_rn float64One (lit M (1 / 10 ^ 12))).val ∧
      (M.add_rn float64One (lit M (1 / 10 ^ 12))).val ≤ 2) ∧
    ((lit M (1 / 10 ^ 15)).IsFin ∧ 89995 / 10000 * u ≤ (lit M (1 / 10 ^ 15)).val ∧ (lit M (1 / 10 ^ 15)).val ≤ 1) := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have hlit : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (2 : ℝ) ^ (-1022 : ℤ) ≤ x →
      (lit M x).IsFin ∧ (1 - u) * x ≤ (lit M x).val ∧ (lit M x).val ≤ (1 + u) * x := by
    intro x h0 h1 hn
    have h := lit_val M (x := x) (by rw [abs_of_nonneg h0]; exact le_trans h1 one_le_omegaMax)
    exact ⟨h.1, by rw [h.2]; exact rn_ge_of_normal M hn, by rw [h.2]; exact rn_le_of_normal M hn⟩
  have h12 := hlit (1 / 10 ^ 12) (by positivity) (by norm_num)
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)) (by norm_num))
  have h15 := hlit (1 / 10 ^ 15) (by positivity) (by norm_num)
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)) (by norm_num))
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  constructor
  · generalize lit M (1 / 10 ^ 12) = y at h12 ⊢
    have hb1 := h12.2.1
    have hb2 := h12.2.2
    have hx0 : 0 ≤ y.val := le_trans (mul_nonneg one_sub_u_nonneg (by positivity)) hb1
    have hx1 : y.val ≤ 1 / 2 :=
      hb2.trans (le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 + u ≤ 2) (by positivity)) (by norm_num))
    have hsum : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 + y.val := by
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      linarith
    have hfin : (M.add_rn float64One y).IsFin := by
      rw [add_rn_finite M isFin_float64One h12.1, val_float64One, roundRNVal_isFin_iff]
      refine abs_rn_le_omegaMax M ?_
      rw [abs_of_nonneg (by linarith)]
      exact le_trans (by linarith) two_le_omegaMax
    have hv : (M.add_rn float64One y).val = M.rn (1 + y.val) := by
      rw [add_rn_val M hfin, val_float64One]
    refine ⟨hfin, ?_, ?_⟩
    · rw [hv]
      refine le_trans ?_ (rn_ge_of_normal M hsum)
      have h9 : (9007 : ℝ) * u ≤ 1 / 10 ^ 12 := by unfold u; norm_num
      have h10 : 9006 * u ≤ y.val := by
        refine le_trans ?_ hb1
        have h11 := mul_le_mul_of_nonneg_left h9 one_sub_u_nonneg
        refine le_trans ?_ h11
        nlinarith
      have h13 := mul_le_mul_of_nonneg_left (show 1 + 9006 * u ≤ 1 + y.val by linarith) one_sub_u_nonneg
      refine le_trans ?_ h13
      nlinarith
    · rw [hv]
      refine rn_le_of_le M (by
        have := isFloat64Unbounded_zpow (e := 1) (by norm_num)
        simpa using this) (by linarith)
  · refine ⟨h15.1, le_trans ?_ h15.2.1, h15.2.2.trans ?_⟩
    · have h9 : (9 : ℝ) * u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
      have h11 := mul_le_mul_of_nonneg_left h9 one_sub_u_nonneg
      refine le_trans ?_ h11
      nlinarith
    · exact le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 + u ≤ 2) (by positivity)) (by norm_num)

/-- What the two computed roots are, compared with `√v`. -/
private lemma roots_of_pair (M : ArithModel) {m r : Float64Val} {v : ℝ} (v_nonneg : 0 ≤ v) (v_le_one : v ≤ 1)
    (hr0 : NonNegOrInf r) (hvm : r.IsFin → |v - m.val| ≤ r.val)
    (hg : (M.sqrt_rn (M.add_rn m r)).IsFin) (hl : (M.sqrt_rn (npMax0 (M.sub_rn m r))).IsFin) :
    (1 - u) * ((1 - u) * Real.sqrt v) ≤ (M.sqrt_rn (M.add_rn m r)).val ∧
    0 ≤ (M.sqrt_rn (npMax0 (M.sub_rn m r))).val ∧
    (M.sqrt_rn (npMax0 (M.sub_rn m r))).val ≤ (M.sqrt_rn (M.add_rn m r)).val ∧
    (M.sqrt_rn (npMax0 (M.sub_rn m r))).val ≤ (1 + 2 * u) * Real.sqrt v ∧
    (M.sqrt_rn (M.add_rn m r)).val ≤ (2 : ℝ) ^ (600 : ℤ) := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have hhiA := sqrt_rn_isFin_args M hg
  have hloA := sqrt_rn_isFin_args M hl
  have hmr := add_rn_isFin_args M hhiA.1
  have hr0' : 0 ≤ r.val := hr0.2 hmr.2
  have hv1 := abs_le.1 (hvm hmr.2)
  have hhiv : |(M.add_rn m r).val - (m.val + r.val)| ≤ u * |m.val + r.val| := add_rn_rel_err M hhiA.1
  have hmr0 : 0 ≤ m.val + r.val := by linarith [hv1.2]
  rw [abs_of_nonneg hmr0] at hhiv
  have hhi1 := abs_le.1 hhiv
  have hhige : (1 - u) * v ≤ (M.add_rn m r).val := by
    have h1 : (1 - u) * v ≤ (1 - u) * (m.val + r.val) :=
      mul_le_mul_of_nonneg_left (by linarith [hv1.2]) one_sub_u_nonneg
    linarith [hhi1.1]
  have hle := lower_le_upper M hr0 hhiA hloA.1
  have hlov : (npMax0 (M.sub_rn m r)).val ≤ (1 + u) * v := by
    have huv : 0 ≤ (1 + u) * v := mul_nonneg one_add_u_pos.le v_nonneg
    by_cases hlt : (M.sub_rn m r).lt float64Zero
    · have e : npMax0 (M.sub_rn m r) = float64Zero := by unfold npMax0; rw [if_pos hlt]
      rw [e]; simpa [float64Zero, Float64Val.val] using huv
    have h1 : npMax0 (M.sub_rn m r) = M.sub_rn m r := by unfold npMax0; rw [if_neg hlt]
    have hsf : (M.sub_rn m r).IsFin := h1 ▸ hloA.1
    rw [h1]
    by_cases h3 : 0 ≤ m.val - r.val
    · have h4 := sub_rn_rel_err M hsf
      rw [abs_of_nonneg h3] at h4
      have h5 := (abs_le.1 h4).2
      have h6 : (1 + u) * (m.val - r.val) ≤ (1 + u) * v :=
        mul_le_mul_of_nonneg_left (by linarith [hv1.1]) one_add_u_pos.le
      linarith
    · have h4 : M.rn (m.val - r.val) ≤ 0 := by
        have := rn_mono M (le_of_lt (not_le.1 h3))
        rwa [rn_zero] at this
      rw [sub_rn_val M hsf]; exact h4.trans huv
  have hgv := sqrt_err M hhiA.1 hhiA.2 hg
  have hlv := sqrt_err M hloA.1 hloA.2 hl
  have hg1 := abs_le.1 hgv
  have hl1 := abs_le.1 hlv
  have hw0 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 - u) * Real.sqrt v ≤ Real.sqrt (M.add_rn m r).val := by
      have e : (1 - u) * Real.sqrt v = Real.sqrt ((1 - u) * (1 - u) * v) := by
        rw [Real.sqrt_mul (mul_nonneg one_sub_u_nonneg one_sub_u_nonneg), Real.sqrt_mul_self one_sub_u_nonneg]
      rw [e]
      refine Real.sqrt_le_sqrt (le_trans ?_ hhige)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left one_sub_u_nonneg one_sub_u_le_one) v_nonneg
    have h2 := mul_le_mul_of_nonneg_left h1 one_sub_u_nonneg
    linarith [hg1.1]
  · rw [sqrt_rn_val M hl]; exact rn_nonneg M (Real.sqrt_nonneg _)
  · rw [sqrt_rn_val M hl, sqrt_rn_val M hg]
    exact rn_mono M (Real.sqrt_le_sqrt hle)
  · have h1 : Real.sqrt (npMax0 (M.sub_rn m r)).val ≤ (1 + u / 2) * Real.sqrt v := by
      have h3 : (0 : ℝ) ≤ 1 + u / 2 := by linarith
      have e : (1 + u / 2) * Real.sqrt v = Real.sqrt ((1 + u / 2) * (1 + u / 2) * v) := by
        rw [Real.sqrt_mul (mul_nonneg h3 h3), Real.sqrt_mul_self h3]
      rw [e]
      refine Real.sqrt_le_sqrt (hlov.trans (mul_le_mul_of_nonneg_right ?_ v_nonneg))
      nlinarith [mul_nonneg hu0 hu0]
    have h2 : (M.sqrt_rn (npMax0 (M.sub_rn m r))).val ≤ (1 + u) * ((1 + u / 2) * Real.sqrt v) := by
      have h3 := mul_le_mul_of_nonneg_left h1 one_add_u_pos.le
      linarith [hl1.2]
    have h4 : (1 + u) * (1 + u / 2) ≤ 1 + 2 * u := by
      have : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
      nlinarith
    exact h2.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right h4 hw0))
  · have h1 : Real.sqrt (M.add_rn m r).val ≤ (2 : ℝ) ^ (512 : ℤ) := by
      rw [Real.sqrt_le_left (zpow_nonneg (by norm_num) _), ← zpow_natCast, ← zpow_mul]
      have h2 := abs_val_le_omegaMax hhiA.1
      rw [abs_of_nonneg hhiA.2] at h2
      exact h2.trans (le_trans omegaMax_lt_two_zpow.le (le_of_eq (by norm_num)))
    have h3 : (M.sqrt_rn (M.add_rn m r)).val ≤ (1 + u) * (2 : ℝ) ^ (512 : ℤ) := by
      have := mul_le_mul_of_nonneg_left h1 one_add_u_pos.le
      linarith [hg1.2]
    refine h3.trans (le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 + u ≤ 2)
      (zpow_nonneg (by norm_num) _)) ?_)
    have : (2 : ℝ) * (2 : ℝ) ^ (512 : ℤ) = (2 : ℝ) ^ (513 : ℤ) := by
      rw [show (513 : ℤ) = 1 + 512 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The computed middle `(g + l) * 0.5`. -/
private lemma middle_of_roots (M : ArithModel) {g l : Float64Val} (hg : g.IsFin) (hl : l.IsFin) (hl0 : 0 ≤ l.val)
    (hlg : l.val ≤ g.val) (hgbig : g.val ≤ (2 : ℝ) ^ (600 : ℤ)) (hh : (lit M (1 / 2)).IsFin)
    (hhv : (lit M (1 / 2)).val = 1 / 2) :
    (M.mul_rn (M.add_rn g l) (lit M (1 / 2))).IsFin ∧
    |(M.mul_rn (M.add_rn g l) (lit M (1 / 2))).val - (g.val + l.val) / 2| ≤
      1001 / 1000 * u * (g.val + l.val) + etaMin := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have h601 : (2 : ℝ) ^ (601 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
  have hsfin : (M.add_rn g l).IsFin ∧ |(M.add_rn g l).val| ≤ (2 : ℝ) ^ (601 : ℤ) := by
    have h1 : |g.val + l.val| ≤ (2 : ℝ) ^ (601 : ℤ) := by
      rw [abs_of_nonneg (by linarith)]
      have h2 : (2 : ℝ) ^ (601 : ℤ) = (2 : ℝ) ^ (600 : ℤ) + (2 : ℝ) ^ (600 : ℤ) := by
        rw [show (601 : ℤ) = 1 + 600 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, two_mul]
      exact le_of_le_of_eq (add_le_add hgbig (hlg.trans hgbig)) h2.symm
    have h3 := abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (e := 601) (by norm_num)) h1
    have h4 : (M.add_rn g l).IsFin := by
      rw [add_rn_finite M hg hl, roundRNVal_isFin_iff]; exact h3.trans h601
    exact ⟨h4, by rw [add_rn_val M h4]; exact h3⟩
  have hsv : |(M.add_rn g l).val - (g.val + l.val)| ≤ u * (g.val + l.val) := by
    have h := add_rn_rel_err M hsfin.1
    rw [abs_of_nonneg (show 0 ≤ g.val + l.val by linarith)] at h
    exact h
  have hs0 : 0 ≤ (M.add_rn g l).val := by
    rw [add_rn_val M hsfin.1]; exact rn_nonneg M (by linarith)
  generalize M.add_rn g l = s at hsfin hsv hs0 ⊢
  have hmidfin : (M.mul_rn s (lit M (1 / 2))).IsFin := by
    rw [mul_rn_finite M hsfin.1 hh, hhv, roundRNVal_isFin_iff]
    have h1 : |s.val * (1 / 2)| ≤ (2 : ℝ) ^ (601 : ℤ) := by
      rw [abs_mul]
      refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) hsfin.2
      rw [abs_of_nonneg (by norm_num)]; norm_num
    exact (abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (e := 601) (by norm_num)) h1).trans h601
  refine ⟨hmidfin, ?_⟩
  rw [mul_rn_val M hmidfin, hhv]
  have h1 := abs_rn_sub_le_of_nonneg M (x := s.val * (1 / 2)) (by linarith)
  have h2 := abs_le.1 h1
  have h3 := abs_le.1 hsv
  have h4 : u * s.val ≤ u * ((1 + u) * (g.val + l.val)) :=
    mul_le_mul_of_nonneg_left (by linarith [h3.2]) hu0
  have h5 : u * u * (g.val + l.val) ≤ u * (1 / 1000000) * (g.val + l.val) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hu0) (by linarith)
  have h6 : 0 ≤ u * (g.val + l.val) := mul_nonneg hu0 (by linarith)
  have h7 := etaMin_nonneg
  rw [abs_le]
  constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]

/-- The real arithmetic of the radius: four roundings down and one literal. -/
private lemma radius_arith {h K c A B R : ℝ} (hh0 : 0 ≤ h) (hK : 1 + 9000 * u ≤ K) (hK2 : K ≤ 2)
    (hc : 89995 / 10000 * u ≤ c) (hB : (1 - u) * ((1 - u) * h) - etaMin / 2 ≤ B)
    (hA : (1 - u) * (B * K) - etaMin / 2 ≤ A) (hR : (1 - u) * (A + c) ≤ R) :
    (1 + 8980 * u) * h + 89 / 10 * u - 8 * etaMin ≤ R := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have heta := etaMin_nonneg
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have hK0 : 0 ≤ K := le_trans (by linarith) hK
  have hA1 : (1 - u) * ((1 + 9000 * u) * ((1 - u) * ((1 - u) * h))) - 2 * etaMin ≤ A := by
    refine le_trans ?_ hA
    have h1 : (1 + 9000 * u) * ((1 - u) * ((1 - u) * h)) - etaMin ≤ B * K := by
      have h2 : (1 - u) * ((1 - u) * h) * K - etaMin / 2 * K ≤ B * K := by
        rw [← sub_mul]
        exact mul_le_mul_of_nonneg_right hB hK0
      have h3 : (1 + 9000 * u) * ((1 - u) * ((1 - u) * h)) ≤ (1 - u) * ((1 - u) * h) * K := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hK (mul_nonneg one_sub_u_nonneg (mul_nonneg one_sub_u_nonneg hh0))
      have h4 : etaMin / 2 * K ≤ etaMin := by
        have := mul_le_mul_of_nonneg_left hK2 (show 0 ≤ etaMin / 2 by linarith)
        linarith
      linarith
    have h5 := mul_le_mul_of_nonneg_left h1 one_sub_u_nonneg
    have h6 : (1 - u) * etaMin ≤ etaMin := mul_le_of_le_one_left heta one_sub_u_le_one
    rw [mul_sub] at h5
    linarith
  have hfac : 1 + 8990 * u ≤ (1 - u) * ((1 + 9000 * u) * ((1 - u) * (1 - u))) := by
    have h1 : 1 - 3 * u ≤ (1 - u) * ((1 - u) * (1 - u)) := by
      have : 0 ≤ u * u * (3 - u) := mul_nonneg (mul_nonneg hu0 hu0) (by linarith)
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + 9000 * u by linarith)
    refine le_trans ?_ (le_of_le_of_eq h2 (by ring))
    nlinarith
  have hA2 : (1 + 8990 * u) * h - 2 * etaMin ≤ A := by
    have h1 := mul_le_mul_of_nonneg_right hfac hh0
    have h2 : (1 - u) * ((1 + 9000 * u) * ((1 - u) * (1 - u))) * h
        = (1 - u) * ((1 + 9000 * u) * ((1 - u) * ((1 - u) * h))) := by ring
    linarith
  refine le_trans ?_ hR
  have h3 : (1 - u) * ((1 + 8990 * u) * h - 2 * etaMin + 89995 / 10000 * u) ≤ (1 - u) * (A + c) :=
    mul_le_mul_of_nonneg_left (add_le_add hA2 hc) one_sub_u_nonneg
  refine le_trans ?_ h3
  have h4 : 1 + 8980 * u ≤ (1 - u) * (1 + 8990 * u) := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 hh0
  have h6 : (1 - u) * etaMin ≤ etaMin := mul_le_of_le_one_left heta one_sub_u_le_one
  nlinarith

/-- The computed radius `(g - l) * 0.5 * K + c`. -/
private lemma radius_of_roots (M : ArithModel) {g l K c : Float64Val} (hlg : l.val ≤ g.val)
    (hK : 1 + 9000 * u ≤ K.val ∧ K.val ≤ 2) (hc : 89995 / 10000 * u ≤ c.val)
    (hh : (lit M (1 / 2)).IsFin) (hhv : (lit M (1 / 2)).val = 1 / 2)
    (hf : (M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) K) c).IsFin) :
    (1 + 8980 * u) * ((g.val - l.val) / 2) + 89 / 10 * u - 8 * etaMin ≤
      (M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) K) c).val := by
  have hu0 := u_nonneg
  have hAc := add_rn_isFin_args M hf
  have hBK := mul_rn_isFin_args M hAc.1
  have hdh := mul_rn_isFin_args M hBK.1
  have hdv : (M.sub_rn g l).val = M.rn (g.val - l.val) := sub_rn_val M hdh.1
  have hd0 : 0 ≤ (M.sub_rn g l).val := by rw [hdv]; exact rn_nonneg M (by linarith)
  have hdge : (1 - u) * (g.val - l.val) ≤ (M.sub_rn g l).val := by
    have h := sub_rn_rel_err M hdh.1
    rw [abs_of_nonneg (show 0 ≤ g.val - l.val by linarith)] at h
    linarith [(abs_le.1 h).1]
  generalize M.sub_rn g l = d at hf hAc hBK hd0 hdge ⊢
  have hBge : (1 - u) * (d.val * (1 / 2)) - etaMin / 2 ≤ (M.mul_rn d (lit M (1 / 2))).val := by
    have h := abs_rn_sub_le_of_nonneg M (x := d.val * (1 / 2)) (by linarith)
    rw [mul_rn_val M hBK.1, hhv]
    linarith [(abs_le.1 h).1]
  have hBnn : 0 ≤ (M.mul_rn d (lit M (1 / 2))).val := by
    rw [mul_rn_val M hBK.1, hhv]; exact rn_nonneg M (by linarith)
  generalize M.mul_rn d (lit M (1 / 2)) = B at hf hAc hBK hBge hBnn ⊢
  have hBK0 : 0 ≤ B.val * K.val := mul_nonneg hBnn (le_trans (by linarith) hK.1)
  have hAge : (1 - u) * (B.val * K.val) - etaMin / 2 ≤ (M.mul_rn B K).val := by
    have h := abs_rn_sub_le_of_nonneg M hBK0
    rw [mul_rn_val M hAc.1]
    linarith [(abs_le.1 h).1]
  have hA0 : 0 ≤ (M.mul_rn B K).val := by
    rw [mul_rn_val M hAc.1]; exact rn_nonneg M hBK0
  generalize M.mul_rn B K = A at hf hAge hA0 ⊢
  have hradv : (1 - u) * (A.val + c.val) ≤ (M.add_rn A c).val := by
    have h := add_rn_rel_err M hf
    have h0 : 0 ≤ A.val + c.val := add_nonneg hA0 (le_trans (mul_nonneg (by norm_num) hu0) hc)
    rw [abs_of_nonneg h0] at h
    linarith [(abs_le.1 h).1]
  have hh0 : 0 ≤ (g.val - l.val) / 2 := by linarith
  have hB1 : (1 - u) * ((1 - u) * ((g.val - l.val) / 2)) - etaMin / 2 ≤ B.val := by
    refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg) _) hBge
    have e : (1 - u) * ((g.val - l.val) / 2) = (1 - u) * (g.val - l.val) * (1 / 2) := by ring
    rw [e]; linarith
  exact radius_arith hh0 hK.1 hK.2 hc hB1 hAge hradv

/-- Lines 203-206. If the pair `q` encloses `v` in `[0, 1]`, then `Q` encloses `√v`; if its radius is finite, it is at
least `2^-1022` (used by `MidRad.upper` in `weights/functions.py`). (For every cell and every `x` in it, with
`v = 1 - x^2`: `q` encloses `1 - x^2` by the contract of `_from_balls`.) -/
theorem SplineCells.__init__.Q.contract (M : ArithModel) (q : _root_.MidRad .real) {v : ℝ}
    -- contract of `_from_balls` and of `cell_ball` or `cell_ranges` (lines 195-202)
    (encloses : _root_.MidRad.Encloses q (v : ℂ))
    -- the mesh in x is in [-1, 1] (`weights/tail.py:82`)
    (v_nonneg : 0 ≤ v) (v_le_one : v ≤ 1) :
    _root_.MidRad.Encloses (SplineCells.__init__.Q M q) (Real.sqrt v : ℂ) ∧
    ((SplineCells.__init__.Q M q).2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ (SplineCells.__init__.Q M q).2.val) := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have hhalf : (lit M (1 / 2)).IsFin ∧ (lit M (1 / 2)).val = 1 / 2 := by
    have h := lit_val M (x := 1 / 2) (by
      rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax)
    exact ⟨h.1, h.2.trans (rn_of_isFloat64 M isFloat64_half)⟩
  have hconst := line206_constants M
  set m : Float64Val := q.1 with hm
  set r : Float64Val := q.2 with hr
  have hr0 : NonNegOrInf r := encloses.1
  have hmf : r.IsFin → m.IsFin := fun h => (encloses.2.2 h).1
  have hvm : r.IsFin → |v - m.val| ≤ r.val := by
    intro hrf
    have h := (encloses.2.2 hrf).2
    have hcast : (v : ℂ) - NumOf.val (k := .real) q.1 = ((v - m.val : ℝ) : ℂ) := by
      change (v : ℂ) - ((m.val : ℝ) : ℂ) = _
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hdnn := root_diff_nonneg M hr0 hmf
  have hroots := roots_of_pair M v_nonneg v_le_one hr0 hvm
  set g := M.sqrt_rn (M.add_rn m r) with hg
  set l := M.sqrt_rn (npMax0 (M.sub_rn m r)) with hl
  set K := M.add_rn float64One (lit M (1 / 10 ^ 12)) with hK
  set c := lit M (1 / 10 ^ 15) with hc
  change (NonNegOrInf (M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) K) c) ∧
    (_ → (Real.sqrt v : ℂ).im = 0) ∧
    ((M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) K) c).IsFin →
      Float64Val.IsFin (M.mul_rn (M.add_rn g l) (lit M (1 / 2)))
      ∧ ‖(Real.sqrt v : ℂ) - (((M.mul_rn (M.add_rn g l) (lit M (1 / 2))).val : ℝ) : ℂ)‖
        ≤ (M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) K) c).val)) ∧
    ((M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) K) c).IsFin →
      (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) K) c).val)
  have hne : NonNegOrInf (M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) K) c) := by
    have hhalfnn : NonNegOrInf (lit M (1 / 2)) := nonNegOrInf_of_fin hhalf.1 (by rw [hhalf.2]; norm_num)
    have hKnn : NonNegOrInf K := nonNegOrInf_of_fin hconst.1.1 (le_trans (by linarith) hconst.1.2.1)
    have hcnn : NonNegOrInf c :=
      nonNegOrInf_of_fin hconst.2.1 (le_trans (mul_nonneg (by norm_num) hu0) hconst.2.2.1)
    exact nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M hdnn hhalfnn) hKnn) hcnn
  suffices key : (M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) K) c).IsFin →
      (Float64Val.IsFin (M.mul_rn (M.add_rn g l) (lit M (1 / 2)))
        ∧ ‖(Real.sqrt v : ℂ) - (((M.mul_rn (M.add_rn g l) (lit M (1 / 2))).val : ℝ) : ℂ)‖
          ≤ (M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) K) c).val)
      ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) K) c).val from
    ⟨⟨hne, fun _ => Complex.ofReal_im _, fun hf => (key hf).1⟩, fun hf => (key hf).2⟩
  intro hf
  have hgl := sub_rn_isFin_args M (mul_rn_isFin_args M (mul_rn_isFin_args M (add_rn_isFin_args M hf).1).1).1
  have hR := hroots hgl.1 hgl.2
  clear_value g l K c
  obtain ⟨hwg, hl0, hlg, hlw, hgbig⟩ := hR
  have hmid := middle_of_roots M hgl.1 hgl.2 hl0 hlg hgbig hhalf.1 hhalf.2
  have hrad := radius_of_roots M hlg ⟨hconst.1.2.1, hconst.1.2.2⟩ hconst.2.2.1 hhalf.1 hhalf.2 hf
  have hfloor : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn (M.mul_rn (M.mul_rn (M.sub_rn g l) (lit M (1 / 2))) K) c).val := by
    refine le_trans ?_ hrad
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ u := by
      unfold u
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -53)) (by norm_num)
    have h2 : etaMin ≤ u / 1000 := by
      have h3 : etaMin ≤ (2 : ℝ) ^ (-63 : ℤ) := by
        rw [etaMin_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      refine h3.trans ?_
      unfold u; norm_num
    have h4 : 0 ≤ (1 + 8980 * u) * ((g.val - l.val) / 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨⟨hmid.1, ?_⟩, hfloor⟩
  have hcast : (Real.sqrt v : ℂ) - (((M.mul_rn (M.add_rn g l) (lit M (1 / 2))).val : ℝ) : ℂ)
      = ((Real.sqrt v - (M.mul_rn (M.add_rn g l) (lit M (1 / 2))).val : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  exact sqrt_pair_bound (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 v_le_one) hl0 hlg hwg hlw hmid.2 hrad

/-- The assumptions of `SplineCells.__init__.Q.contract` can hold together: `q = (1, 0)` and `v = 1`. -/
example (M : ArithModel) := SplineCells.__init__.Q.contract M (float64One, float64Zero) (v := 1)
  ⟨nonNegOrInf_zero, fun _ => Complex.ofReal_im 1, fun _ => ⟨isFin_float64One, by
    change ‖((1 : ℝ) : ℂ) - ((float64One.val : ℝ) : ℂ)‖ ≤ float64Zero.val
    rw [val_float64One, val_float64Zero, sub_self, norm_zero]⟩⟩
  zero_le_one le_rfl

/-! ### The step of `SplineCells.__init__` under the name of the function -/

/-- `SplineCells.__init__`, only the step that `LEAN_SCOPE.md` names: lines 203-206, for one node (one cell in `x`). These
lines are wholly the pair `Q`, so the step is `SplineCells.__init__.Q` itself. The other lines of the function
(the mesh, `_from_balls`, `cell_ball`, `cell_ranges`) are not here; the pair `q` is what they give for `1 - x^2`. -/
noncomputable def SplineCells.__init__ (M : ArithModel) (q : _root_.MidRad .real) : _root_.MidRad .real :=
  SplineCells.__init__.Q M q

/-- The step of lines 203-206. If the pair `q` encloses `v` in `[0, 1]` (for every `x` of the cell, `v = 1 - x^2`),
then the new pair encloses `√v`; if its radius is finite, it is at least `2^-1022`. It follows from the contract of
`Q`, because the step is `Q`. -/
theorem SplineCells.__init__.contract (M : ArithModel) (q : _root_.MidRad .real) {v : ℝ}
    -- contract of `_from_balls` and of `cell_ball` or `cell_ranges` (lines 195-202)
    (encloses : _root_.MidRad.Encloses q (v : ℂ))
    -- the mesh in x is in [-1, 1] (`weights/tail.py:82`)
    (v_nonneg : 0 ≤ v) (v_le_one : v ≤ 1) :
    _root_.MidRad.Encloses (SplineCells.__init__ M q) (Real.sqrt v : ℂ) ∧
    ((SplineCells.__init__ M q).2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ (SplineCells.__init__ M q).2.val) :=
  SplineCells.__init__.Q.contract M q encloses v_nonneg v_le_one

/-- The assumptions of `SplineCells.__init__.contract` can hold together: `q = (1, 0)` and `v = 1`. -/
example (M : ArithModel) := SplineCells.__init__.contract M (float64One, float64Zero) (v := 1)
  ⟨nonNegOrInf_zero, fun _ => Complex.ofReal_im 1, fun _ => ⟨isFin_float64One, by
    change ‖((1 : ℝ) : ℂ) - ((float64One.val : ℝ) : ℂ)‖ ≤ float64Zero.val
    rw [val_float64One, val_float64Zero, sub_self, norm_zero]⟩⟩
  zero_le_one le_rfl

end bounds.bernstein

section

/-!
# `bounds/bernstein.py`: `MidRad.__add__`, `MidRad.__mul__`, `differenced_coefficients`, `bezier_extraction`

Page: `Audit/bounds/bernstein.md`. One entry of an array each.

The two operations on pairs are stated for real pairs. All their callers use real pairs
(`weights/functions.py:129` keeps the real part of the middle).
-/


open NSOrbit NSOrbit.KitFloat Common

namespace bounds.bernstein

/-! ## Facts on floats -/

/-- The middle of a real pair, as a float. -/
def midR (p : _root_.MidRad .real) : Float64Val := p.1

theorem encloses_real_iff (p : _root_.MidRad .real) (x : ℝ) :
    _root_.MidRad.Encloses p (x : ℂ) ↔
      NonNegOrInf p.2 ∧ (p.2.IsFin → (midR p).IsFin ∧ |x - (midR p).val| ≤ p.2.val) := by
  have h : ‖(x : ℂ) - ((Float64Val.val (midR p) : ℝ) : ℂ)‖ = |x - (midR p).val| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨h1, fun hf => ⟨(h3 hf).1, h.symm.le.trans (h3 hf).2⟩⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, fun _ => Complex.ofReal_im _, fun hf => ⟨(h3 hf).1, h.le.trans (h3 hf).2⟩⟩

lemma nonNegOrInf_round (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (roundRNVal M.rn M.rn_mem x) := by
  refine ⟨fun h => ?_, fun hf => ?_⟩
  · unfold roundRNVal at h
    split at h
    · cases h
    rename_i h1
    split at h
    · cases h
    rename_i h2
    have h3 : x = 0 := le_antisymm (not_lt.1 h2) hx
    exact h1 (by rw [h3, rn_zero, abs_zero]; exact omegaMax_nonneg)
  · rw [roundRNVal_val M hf]
    exact rn_nonneg M hx

lemma nonNegOrInf_lit (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (lit M x) := nonNegOrInf_round M hx

/-- A decimal literal in `(0, 1]` of the normal range, with its relative error. -/
lemma lit_normal (M : ArithModel) {x : ℝ} (h1 : x ≤ 1) (hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ x) :
    (lit M x).IsFin ∧ (1 - u) * x ≤ (lit M x).val ∧ (lit M x).val ≤ (1 + u) * x := by
  have h0 : 0 ≤ x := le_trans (zpow_nonneg zero_le_two _) hn
  have h := lit_val M (x := x) (by rw [abs_of_nonneg h0]; exact le_trans h1 one_le_omegaMax)
  exact ⟨h.1, by rw [h.2]; exact rn_ge_of_normal M hn, by rw [h.2]; exact rn_le_of_normal M hn⟩

/-- A power of two is stored exactly. -/
lemma lit_zpow (M : ArithModel) {e : ℤ} (h0 : -1074 ≤ e) (h1 : e ≤ 0) :
    (lit M ((2 : ℝ) ^ e)).IsFin ∧ (lit M ((2 : ℝ) ^ e)).val = (2 : ℝ) ^ e := by
  have h := lit_val M (x := (2 : ℝ) ^ e) (by
    rw [abs_of_nonneg (zpow_nonneg zero_le_two _)]
    exact le_trans (zpow_le_one_of_nonpos₀ one_le_two h1) one_le_omegaMax)
  exact ⟨h.1, h.2.trans (rn_of_unbounded M (isFloat64Unbounded_zpow h0))⟩

/-- A float times a number `>= 1`, rounded, does not go below the float. -/
lemma le_mul_rn_of_one_le (M : ArithModel) {a c : Float64Val} (hf : (M.mul_rn a c).IsFin) (ha : 0 ≤ a.val)
    (hc : 1 ≤ c.val) : a.val ≤ (M.mul_rn a c).val := by
  rw [mul_rn_val M hf]
  exact le_rn_of_le M (isFloat64Unbounded_val (mul_rn_isFin_args M hf).1) (le_mul_of_one_le_right ha hc)

/-- A sum of two floats `>= 0` does not go below either of them. -/
lemma le_add_rn_left (M : ArithModel) {a b : Float64Val} (hf : (M.add_rn a b).IsFin) (hb : 0 ≤ b.val) :
    a.val ≤ (M.add_rn a b).val := by
  rw [add_rn_val M hf]
  exact le_rn_of_le M (isFloat64Unbounded_val (add_rn_isFin_args M hf).1) (le_add_of_nonneg_right hb)

lemma le_add_rn_right (M : ArithModel) {a b : Float64Val} (hf : (M.add_rn a b).IsFin) (ha : 0 ≤ a.val) :
    b.val ≤ (M.add_rn a b).val := by
  rw [add_rn_val M hf]
  exact le_rn_of_le M (isFloat64Unbounded_val (add_rn_isFin_args M hf).2) (le_add_of_nonneg_left ha)

/-! ## Facts on polynomials in a small number (each proved alone, so that the large proofs stay cheap) -/

private lemma pf_add3 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 ≤ (1 - v) * (1 - v) * (1 - v) * (1 + 8 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_add2 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 ≤ (1 - v) * (1 - v) * (1 + 8 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_k31 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 ≤ (1 - v) * (1 - v) * (1 - v) * (1 + 32 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_k21 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 ≤ (1 - v) * (1 - v) * (1 + 32 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_k32 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : (1 - v) * (1 - v) * (1 - v) * (1 + 32 * v) ≤ 1 + 30 * v := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_cube {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 - 3 * v ≤ (1 - v) * (1 - v) * (1 - v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_k28 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 + 28 * v ≤ (1 - v) * (1 - v) * (1 - v) * (1 + 32 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_k60 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 ≤ (1 + 28 * v) * (1 - 3 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_32 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 2 * v ≤ (1 - v) * (32 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_lit1 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 9006 * v ≤ (1 - v) * (9007 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_lit2 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : (1 + v) * (9008 * v) ≤ 9009 * v := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_lit3 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 + 9000 * v ≤ (1 - v) * (1 + 9006 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_lit4 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : (1 + v) * (1 + 9009 * v) ≤ 1 + 9020 * v := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_q1 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : (1 - (2 * v + 4 * v * v)) * (1 + v) ≤ 1 - v := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_q2 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 + v ≤ (1 + (2 * v + 4 * v * v)) * (1 - v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_th {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : v + (2 * v + 4 * v * v) + v * (2 * v + 4 * v * v) ≤ 3 * v + 8 * v * v := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_four {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 - 4 * v ≤ 1 - (3 * v + 8 * v * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_nn21 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 0 ≤ 3 * v + 21 * v * v := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_21 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 3 * v + 8 * v * v ≤ (3 * v + 21 * v * v) * (1 - 4 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_two {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 ≤ (1 + 2 * v) * (1 - v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_nn4 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 0 ≤ 4 * v + 21 * v * v := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_13 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : (1 - 3 * v) * (1 + v) ≤ 1 - v := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_15 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 - 5 * v ≤ (1 - v) * (1 - v) * (1 - 3 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

lemma pf_sq {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 - 2 * v ≤ (1 - v) * (1 - v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_e1 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 - 8 * v ≤ (1 - v) * (1 - v) * (1 - 5 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_e2 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 - 8 * v ≤ (1 - v) * (1 - 2 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_8990 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 + 8990 * v ≤ (1 - v) * (1 + 9000 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_900 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 + 900 * v ≤ (1 - 8000 * v) * (1 + 8990 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_K {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : 1 + 8 * v ≤ (1 + 900 * v) * (1 - 8 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  nlinarith

private lemma pf_w1 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : (1 - 5 * v) * (1 + v) ≤ (1 - v) * (1 - 2 * v) := by
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  nlinarith

private lemma pf_w2 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) : (1 + v) * (1 + v) ≤ (1 + 5 * v) * (1 - 2 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  nlinarith

private lemma pf_final {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) :
    (4 * v + 21 * v * v) * ((1 + 2 * v) * (1 + v * v)) + v * v ≤ 4 * v * (1 + 8 * v) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  have a1 : (4 * v + 21 * v * v) * (1 + 2 * v) ≤ 4 * v + 30 * v * v := by nlinarith
  have a2 : (4 * v + 30 * v * v) * (1 + v * v) ≤ 4 * v + 31 * v * v := by nlinarith
  have a5 := mul_le_mul_of_nonneg_right a1 (show (0 : ℝ) ≤ 1 + v * v by linarith)
  have e : (4 * v + 21 * v * v) * ((1 + 2 * v) * (1 + v * v))
      = (4 * v + 21 * v * v) * (1 + 2 * v) * (1 + v * v) := by ring
  linarith

private lemma u_small : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)

/-! ## `MidRad.__add__` (lines 57-61) -/

/-- `EPS = 2^-50`, line 17. -/
noncomputable def EPS (M : ArithModel) : Float64Val := lit M ((2 : ℝ) ^ (-50 : ℤ))

/-- `MidRad.__add__`: `total = mid + mid`, `(rad + rad + EPS * abs(total)) * (1 + EPS)`. A plain number `y` as the
other operand is the pair `(y, 0)` (`MidRad.lift`, lines 35-38). -/
noncomputable def MidRad.__add__ (M : ArithModel) (a b : _root_.MidRad .real) : _root_.MidRad .real :=
  let total := M.add_rn (midR a) (midR b)
  (total, M.mul_rn (M.add_rn (M.add_rn a.2 b.2) (M.mul_rn (EPS M) total.abs)) (M.add_rn float64One (EPS M)))

private lemma one_add_eps (M : ArithModel) :
    (M.add_rn float64One (EPS M)).IsFin ∧ (M.add_rn float64One (EPS M)).val = 1 + 8 * u := by
  have hE := lit_zpow M (e := -50) (by norm_num) (by norm_num)
  have h8 : (2 : ℝ) ^ (-50 : ℤ) = 8 * u := by unfold u; norm_num
  have hsum : IsFloat64Unbounded (1 + 8 * u) := by
    have : (1 : ℝ) + 8 * u = ((2 ^ 50 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-50 : ℤ) := by unfold u; norm_num
    rw [this]
    exact isFloat64Unbounded_of_mul_zpow (by norm_num) (by norm_num)
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hfin : (M.add_rn float64One (EPS M)).IsFin := by
    unfold EPS
    rw [add_rn_finite M isFin_float64One hE.1, val_float64One, hE.2, h8, roundRNVal_isFin_iff,
      rn_of_unbounded M hsum, abs_of_nonneg (by linarith [u_nonneg])]
    exact le_trans (by linarith) two_le_omegaMax
  refine ⟨hfin, ?_⟩
  rw [add_rn_val M hfin]
  unfold EPS
  rw [val_float64One, hE.2, h8, rn_of_unbounded M hsum]

/-- The three rounded sums and the product by `1 + 8 u` do not go below the exact sum. -/
private lemma add_radius (M : ArithModel) {r1 r2 e c : Float64Val} (hc : c.val = 1 + 8 * u)
    (h : (M.mul_rn (M.add_rn (M.add_rn r1 r2) e) c).IsFin) (h1 : 0 ≤ r1.val) (h2 : 0 ≤ r2.val)
    (he : 0 ≤ e.val) : r1.val + r2.val + e.val ≤ (M.mul_rn (M.add_rn (M.add_rn r1 r2) e) c).val := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hs := (mul_rn_isFin_args M h).1
  have ht := (add_rn_isFin_args M hs).1
  have hr := add_rn_isFin_args M ht
  have ht0 : 0 ≤ (M.add_rn r1 r2).val := le_trans h1 (le_add_rn_left M ht h2)
  have hs0 : 0 ≤ (M.add_rn (M.add_rn r1 r2) e).val := le_trans ht0 (le_add_rn_left M hs he)
  by_cases hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn (M.add_rn r1 r2) e).val
  · have a1 := one_sub_mul_le_add_rn M ht (add_nonneg h1 h2)
    have a2 := one_sub_mul_le_add_rn M hs (add_nonneg ht0 he)
    have a3 : (1 - u) * ((M.add_rn (M.add_rn r1 r2) e).val * (1 + 8 * u)) ≤
        (M.mul_rn (M.add_rn (M.add_rn r1 r2) e) c).val := by
      rw [mul_rn_val M h, hc]
      exact rn_ge_of_normal M (le_trans hn (le_mul_of_one_le_right hs0 (by linarith)))
    have a4 : (1 - u) * ((1 - u) * (r1.val + r2.val) + e.val) ≤ (M.add_rn (M.add_rn r1 r2) e).val :=
      le_trans (mul_le_mul_of_nonneg_left (add_le_add a1 le_rfl) one_sub_u_nonneg) a2
    have a5 : (1 - u) * ((1 - u) * ((1 - u) * (r1.val + r2.val) + e.val) * (1 + 8 * u)) ≤
        (M.mul_rn (M.add_rn (M.add_rn r1 r2) e) c).val :=
      le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a4 (by linarith)) one_sub_u_nonneg) a3
    refine le_trans ?_ a5
    have k1 := pf_add3 u_nonneg u_small
    have k2 := pf_add2 u_nonneg u_small
    have m1 := mul_le_mul_of_nonneg_right k1 (add_nonneg h1 h2)
    have m2 := mul_le_mul_of_nonneg_right k2 he
    rw [one_mul] at m1 m2
    exact le_trans (add_le_add m1 m2) (le_of_eq (by ring))
  · have hn' := not_le.1 hn
    have e1 := add_rn_small M hs ht0 he hn'
    have ht1 : (M.add_rn r1 r2).val < (2 : ℝ) ^ (-1022 : ℤ) := lt_of_le_of_lt (le_add_rn_left M hs he) hn'
    have e2 := add_rn_small M ht h1 h2 ht1
    rw [← e2, ← e1]
    exact le_mul_rn_of_one_le M h hs0 (by rw [hc]; linarith)

/-- `MidRad.__add__`. The pair of the result encloses `x + y`. If its radius is finite, the middle and all four input
numbers are finite, and the radius is at least each of the two radii. -/
theorem MidRad.__add__.contract (M : ArithModel) (a b : _root_.MidRad .real) (x y : ℝ)
    -- page, Assumes: the two operands enclose `x` and `y`
    (a_encloses : _root_.MidRad.Encloses a (x : ℂ)) (b_encloses : _root_.MidRad.Encloses b (y : ℂ)) :
    _root_.MidRad.Encloses (MidRad.__add__ M a b) ((x + y : ℝ) : ℂ) ∧
      ((MidRad.__add__ M a b).2.IsFin →
        (midR (MidRad.__add__ M a b)).IsFin ∧ (midR a).IsFin ∧ (midR b).IsFin ∧ a.2.IsFin ∧ b.2.IsFin ∧
          a.2.val ≤ (MidRad.__add__ M a b).2.val ∧ b.2.val ≤ (MidRad.__add__ M a b).2.val) := by
  rw [encloses_real_iff] at a_encloses b_encloses
  have hc := one_add_eps M
  have hE := lit_zpow M (e := -50) (by norm_num) (by norm_num)
  have h8 : (2 : ℝ) ^ (-50 : ℤ) = 8 * u := by unfold u; norm_num
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have nn : NonNegOrInf (MidRad.__add__ M a b).2 :=
    nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M a_encloses.1 b_encloses.1)
      (nonNegOrInf_mul_rn M (nonNegOrInf_lit M (zpow_nonneg zero_le_two _)) (nonNegOrInf_abs _)))
      (nonNegOrInf_of_fin hc.1 (by rw [hc.2]; linarith))
  have main : (MidRad.__add__ M a b).2.IsFin →
      ((midR (MidRad.__add__ M a b)).IsFin ∧ (midR a).IsFin ∧ (midR b).IsFin ∧ a.2.IsFin ∧ b.2.IsFin ∧
        a.2.val ≤ (MidRad.__add__ M a b).2.val ∧ b.2.val ≤ (MidRad.__add__ M a b).2.val) ∧
      |x + y - (midR (MidRad.__add__ M a b)).val| ≤ (MidRad.__add__ M a b).2.val := by
    intro h
    have hs := (mul_rn_isFin_args M h).1
    have ht := add_rn_isFin_args M hs
    have hr := add_rn_isFin_args M ht.1
    have hm := isFin_abs_iff.1 (mul_rn_isFin_args M ht.2).2
    have hm12 := add_rn_isFin_args M hm
    have ha := a_encloses.2 hr.1
    have hb := b_encloses.2 hr.2
    have ra0 : 0 ≤ a.2.val := a_encloses.1.2 hr.1
    have rb0 : 0 ≤ b.2.val := b_encloses.1.2 hr.2
    have e0 : 0 ≤ (M.mul_rn (EPS M) (M.add_rn (midR a) (midR b)).abs).val :=
      (nonNegOrInf_mul_rn M (nonNegOrInf_lit M (zpow_nonneg zero_le_two _)) (nonNegOrInf_abs _)).2 ht.2
    have big : a.2.val + b.2.val + (M.mul_rn (EPS M) (M.add_rn (midR a) (midR b)).abs).val ≤
        (MidRad.__add__ M a b).2.val := add_radius M hc.2 h ra0 rb0 e0
    refine ⟨⟨hm, hm12.1, hm12.2, hr.1, hr.2, by linarith, by linarith⟩, ?_⟩
    -- the error of the middle is paid by the term `EPS * abs(total)`
    have mval : (M.add_rn (midR a) (midR b)).val = M.rn ((midR a).val + (midR b).val) := add_rn_val M hm
    have err := rn_add_err M (isFloat64Unbounded_val hm12.1) (isFloat64Unbounded_val hm12.2)
    have pay : |(midR a).val + (midR b).val - (M.add_rn (midR a) (midR b)).val| ≤
        (M.mul_rn (EPS M) (M.add_rn (midR a) (midR b)).abs).val := by
      rw [abs_sub_comm, mval]
      by_cases hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |M.rn ((midR a).val + (midR b).val)|
      · have ev : (M.mul_rn (EPS M) (M.add_rn (midR a) (midR b)).abs).val =
            M.rn (8 * u * |M.rn ((midR a).val + (midR b).val)|) := by
          rw [mul_rn_val M ht.2, val_abs, mval]
          unfold EPS
          rw [hE.2, h8]
        rw [ev]
        set m := M.rn ((midR a).val + (midR b).val) with hmdef
        set S := (midR a).val + (midR b).val
        have h1 : |S| - |m| ≤ |m - S| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        have h2 : |S| ≤ 2 * |m| := by
          have : u * |S| ≤ 1 / 2 * |S| :=
            mul_le_mul_of_nonneg_right (le_trans hu (by norm_num)) (abs_nonneg _)
          linarith
        have h3 : |m - S| ≤ 2 * u * |m| :=
          le_trans err (le_trans (mul_le_mul_of_nonneg_left h2 hu0) (le_of_eq (by ring)))
        have h4 := rn_ge M (x := 8 * u * |m|) (mul_nonneg (by linarith) (abs_nonneg _))
        have h5 : etaMin / 2 ≤ u * |m| := by
          rw [etaMin_half_eq_u_mul]
          exact mul_le_mul_of_nonneg_left hn hu0
        have h6 : 0 ≤ u * |m| := mul_nonneg hu0 (abs_nonneg _)
        have h7 : u * (u * |m|) ≤ 1 / 100 * (u * |m|) :=
          mul_le_mul_of_nonneg_right (le_trans hu (by norm_num)) h6
        linarith
      · -- a small sum is exact
        have hS : |(midR a).val + (midR b).val| < (2 : ℝ) ^ (-1022 : ℤ) := by
          by_contra hge
          rw [not_lt] at hge
          rcases le_total 0 ((midR a).val + (midR b).val) with h0 | h0
          · rw [abs_of_nonneg h0] at hge
            have := le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) hge
            exact hn (le_trans this (le_abs_self _))
          · rw [abs_of_nonpos h0] at hge
            have := le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) hge
            rw [rn_neg] at this
            exact hn (le_trans this (neg_le_abs _))
        have ex := isFloat64Unbounded_add_of_small (isFloat64Unbounded_val hm12.1)
          (isFloat64Unbounded_val hm12.2) hS
        rw [rn_of_unbounded M ex, sub_self, abs_zero]
        exact e0
    have tri : |x + y - (M.add_rn (midR a) (midR b)).val| ≤
        |x - (midR a).val| + |y - (midR b).val| +
          |(midR a).val + (midR b).val - (M.add_rn (midR a) (midR b)).val| := by
      have e : x + y - (M.add_rn (midR a) (midR b)).val = (x - (midR a).val) + (y - (midR b).val) +
          ((midR a).val + (midR b).val - (M.add_rn (midR a) (midR b)).val) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    exact le_trans tri (le_trans (add_le_add (add_le_add ha.2 hb.2) pay) big)
  refine ⟨(encloses_real_iff _ _).2 ⟨nn, fun h => ⟨(main h).1.1, (main h).2⟩⟩, fun h => (main h).1⟩

/-- The assumptions can hold together. -/
example : _root_.MidRad.Encloses (k := .real) (float64Zero, float64One) ((0 : ℝ) : ℂ) :=
  (encloses_real_iff _ _).2 ⟨nonNegOrInf_one, fun _ => ⟨isFin_float64Zero, by
    change |(0 : ℝ) - float64Zero.val| ≤ float64One.val
    rw [val_float64Zero, val_float64One]; norm_num⟩⟩

/-! ## `MidRad.__mul__` (lines 71-76) -/

/-- The floor `1e-300` of line 76. -/
noncomputable def floor300 (M : ArithModel) : Float64Val := lit M (1 / 10 ^ 300)

/-- `MidRad.__mul__`. `spread = abs(mid) * other.rad + abs(other.mid) * rad + rad * other.rad`, then
`(spread + EPS4 * abs(product) + 1e-300) * (1 + EPS4)`. -/
noncomputable def MidRad.__mul__ (M : ArithModel) (a b : _root_.MidRad .real) : _root_.MidRad .real :=
  let product := M.mul_rn (midR a) (midR b)
  let spread := M.add_rn (M.add_rn (M.mul_rn (midR a).abs b.2) (M.mul_rn (midR b).abs a.2)) (M.mul_rn a.2 b.2)
  (product, M.mul_rn (M.add_rn (M.add_rn spread (M.mul_rn (EPS4 M) product.abs)) (floor300 M))
    (M.add_rn float64One (EPS4 M)))

private lemma one_add_eps4' (M : ArithModel) :
    (M.add_rn float64One (EPS4 M)).IsFin ∧ (M.add_rn float64One (EPS4 M)).val = 1 + 32 * u := by
  have hE := lit_zpow M (e := -48) (by norm_num) (by norm_num)
  have h32 : (2 : ℝ) ^ (-48 : ℤ) = 32 * u := by unfold u; norm_num
  have hsum : IsFloat64Unbounded (1 + 32 * u) := by
    have : (1 : ℝ) + 32 * u = ((2 ^ 48 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-48 : ℤ) := by unfold u; norm_num
    rw [this]
    exact isFloat64Unbounded_of_mul_zpow (by norm_num) (by norm_num)
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hfin : (M.add_rn float64One (EPS4 M)).IsFin := by
    unfold EPS4
    rw [add_rn_finite M isFin_float64One hE.1, val_float64One, hE.2, h32, roundRNVal_isFin_iff,
      rn_of_unbounded M hsum, abs_of_nonneg (by linarith [u_nonneg])]
    exact le_trans (by linarith) two_le_omegaMax
  refine ⟨hfin, ?_⟩
  rw [add_rn_val M hfin]
  unfold EPS4
  rw [val_float64One, hE.2, h32, rn_of_unbounded M hsum]

private lemma floor300_facts (M : ArithModel) :
    (floor300 M).IsFin ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ (floor300 M).val := by
  have h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 ^ 300 := by
    rw [zpow_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have e1 : (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 := by rw [← pow_mul]
    have e2 : (2 : ℝ) ^ (1000 : ℤ) = (2 ^ 10) ^ 100 := by
      rw [← pow_mul]; exact zpow_natCast (2 : ℝ) 1000
    rw [e1, e2]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have h2 : (1 : ℝ) / 10 ^ 300 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have h := lit_val M (x := 1 / 10 ^ 300) (by
    rw [abs_of_nonneg (by positivity)]; exact le_trans h2 one_le_omegaMax)
  refine ⟨h.1, ?_⟩
  unfold floor300
  rw [h.2]
  exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) h1

/-- The exact error of a product of two enclosed numbers. -/
private lemma product_spread {x y m1 m2 r1 r2 : ℝ} (h1 : |x - m1| ≤ r1) (h2 : |y - m2| ≤ r2) :
    |x * y - m1 * m2| ≤ |m1| * r2 + |m2| * r1 + r1 * r2 := by
  have hr1 : 0 ≤ r1 := le_trans (abs_nonneg _) h1
  have hy : |y| ≤ |m2| + r2 := by
    have := abs_sub_abs_le_abs_sub y m2
    linarith
  have e : x * y - m1 * m2 = (x - m1) * y + m1 * (y - m2) := by ring
  rw [e]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul]
  have a := mul_le_mul h1 hy (abs_nonneg _) hr1
  have b := mul_le_mul_of_nonneg_left h2 (abs_nonneg m1)
  exact le_trans (add_le_add a b) (le_of_eq (by ring))

/-- `MidRad.__mul__`. The pair of the result encloses `x * y`. If its radius is finite, the middle and all four input
numbers are finite, and the radius is at least `RN(1e-300)`, which is at least `2^-1022`. -/
theorem MidRad.__mul__.contract (M : ArithModel) (a b : _root_.MidRad .real) (x y : ℝ)
    -- page, Assumes: the two operands enclose `x` and `y`
    (a_encloses : _root_.MidRad.Encloses a (x : ℂ)) (b_encloses : _root_.MidRad.Encloses b (y : ℂ)) :
    _root_.MidRad.Encloses (MidRad.__mul__ M a b) ((x * y : ℝ) : ℂ) ∧
      ((MidRad.__mul__ M a b).2.IsFin →
        (midR (MidRad.__mul__ M a b)).IsFin ∧ (midR a).IsFin ∧ (midR b).IsFin ∧ a.2.IsFin ∧ b.2.IsFin ∧
          (floor300 M).val ≤ (MidRad.__mul__ M a b).2.val ∧
          (2 : ℝ) ^ (-1022 : ℤ) ≤ (MidRad.__mul__ M a b).2.val) := by
  rw [encloses_real_iff] at a_encloses b_encloses
  have hc := one_add_eps4' M
  have hf := floor300_facts M
  have hE := lit_zpow M (e := -48) (by norm_num) (by norm_num)
  have h32 : (2 : ℝ) ^ (-48 : ℤ) = 32 * u := by unfold u; norm_num
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hf0 : 0 ≤ (floor300 M).val := le_trans (zpow_nonneg zero_le_two _) hf.2
  have nnA := nonNegOrInf_mul_rn M (nonNegOrInf_abs (midR a)) b_encloses.1
  have nnB := nonNegOrInf_mul_rn M (nonNegOrInf_abs (midR b)) a_encloses.1
  have nnD := nonNegOrInf_mul_rn M a_encloses.1 b_encloses.1
  have nnT := nonNegOrInf_add_rn M nnA nnB
  have nnS := nonNegOrInf_add_rn M nnT nnD
  have nnE : NonNegOrInf (M.mul_rn (EPS4 M) (M.mul_rn (midR a) (midR b)).abs) :=
    nonNegOrInf_mul_rn M (nonNegOrInf_lit M (zpow_nonneg zero_le_two _)) (nonNegOrInf_abs _)
  have nnS1 := nonNegOrInf_add_rn M nnS nnE
  have nnS2 := nonNegOrInf_add_rn M nnS1 (nonNegOrInf_of_fin hf.1 hf0)
  have nn : NonNegOrInf (MidRad.__mul__ M a b).2 :=
    nonNegOrInf_mul_rn M nnS2 (nonNegOrInf_of_fin hc.1 (by rw [hc.2]; linarith))
  have main : (MidRad.__mul__ M a b).2.IsFin →
      ((midR (MidRad.__mul__ M a b)).IsFin ∧ (midR a).IsFin ∧ (midR b).IsFin ∧ a.2.IsFin ∧ b.2.IsFin ∧
        (floor300 M).val ≤ (MidRad.__mul__ M a b).2.val ∧
        (2 : ℝ) ^ (-1022 : ℤ) ≤ (MidRad.__mul__ M a b).2.val) ∧
      |x * y - (midR (MidRad.__mul__ M a b)).val| ≤ (MidRad.__mul__ M a b).2.val := by
    intro h
    have hS2 := (mul_rn_isFin_args M h).1
    have hS1 := (add_rn_isFin_args M hS2).1
    have hS1' := add_rn_isFin_args M hS1
    have hS := add_rn_isFin_args M hS1'.1
    have hT := add_rn_isFin_args M hS.1
    have hA := mul_rn_isFin_args M hT.1
    have hB := mul_rn_isFin_args M hT.2
    have hm := isFin_abs_iff.1 (mul_rn_isFin_args M hS1'.2).2
    have hm1 := isFin_abs_iff.1 hA.1
    have hm2 := isFin_abs_iff.1 hB.1
    have ra := hA.2
    have rb := hB.2
    have ha := a_encloses.2 rb
    have hb := b_encloses.2 ra
    have ra0 : 0 ≤ a.2.val := a_encloses.1.2 rb
    have rb0 : 0 ≤ b.2.val := b_encloses.1.2 ra
    have E0 := nnE.2 hS1'.2
    have S0 := nnS.2 hS1'.1
    have S10 := nnS1.2 hS1
    have S20 := nnS2.2 hS2
    -- the radius is above the floor
    have S2f : (floor300 M).val ≤ (M.add_rn (M.add_rn
        (M.add_rn (M.add_rn (M.mul_rn (midR a).abs b.2) (M.mul_rn (midR b).abs a.2)) (M.mul_rn a.2 b.2))
        (M.mul_rn (EPS4 M) (M.mul_rn (midR a) (midR b)).abs)) (floor300 M)).val := le_add_rn_right M hS2 S10
    have Rge := le_mul_rn_of_one_le M h S20 (by rw [hc.2]; linarith)
    have floorR : (floor300 M).val ≤ (MidRad.__mul__ M a b).2.val := le_trans S2f Rge
    have n22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    refine ⟨⟨hm, hm1, hm2, rb, ra, floorR, le_trans n22 (le_trans hf.2 floorR)⟩, ?_⟩
    -- the three products, each with its absolute loss
    set A := M.mul_rn (midR a).abs b.2 with hAdef
    set B := M.mul_rn (midR b).abs a.2 with hBdef
    set D := M.mul_rn a.2 b.2 with hDdef
    set p := M.mul_rn (midR a) (midR b) with hpdef
    set E := M.mul_rn (EPS4 M) p.abs with hEdef
    have Av : (1 - u) * (|(midR a).val| * b.2.val) - etaMin / 2 ≤ A.val := by
      rw [hAdef, mul_rn_val M hT.1, val_abs]
      exact rn_ge M (mul_nonneg (abs_nonneg _) rb0)
    have Bv : (1 - u) * (|(midR b).val| * a.2.val) - etaMin / 2 ≤ B.val := by
      rw [hBdef, mul_rn_val M hT.2, val_abs]
      exact rn_ge M (mul_nonneg (abs_nonneg _) ra0)
    have Dv : (1 - u) * (a.2.val * b.2.val) - etaMin / 2 ≤ D.val := by
      rw [hDdef, mul_rn_val M hS.2]
      exact rn_ge M (mul_nonneg ra0 rb0)
    have Ev : (1 - u) * (32 * u * |p.val|) - etaMin / 2 ≤ E.val := by
      rw [hEdef, mul_rn_val M hS1'.2, val_abs]
      unfold EPS4
      rw [hE.2, h32]
      exact rn_ge M (mul_nonneg (by linarith) (abs_nonneg _))
    have A0 := nnA.2 hT.1
    have B0 := nnB.2 hT.2
    have D0 := nnD.2 hS.2
    have T0 := nnT.2 hS.1
    have Tv := one_sub_mul_le_add_rn M hS.1 (add_nonneg A0 B0)
    have Sv := one_sub_mul_le_add_rn M hS1'.1 (add_nonneg T0 D0)
    have S1v := one_sub_mul_le_add_rn M hS1 (add_nonneg S0 E0)
    have S2v := one_sub_mul_le_add_rn M hS2 (add_nonneg S10 hf0)
    set T := M.add_rn A B
    set S := M.add_rn T D
    set S1 := M.add_rn S E
    set S2 := M.add_rn S1 (floor300 M)
    set ε := (floor300 M).val with hε
    have Sq : (1 - u) * (1 - u) * (A.val + B.val + D.val) ≤ S.val := by
      have h1 : (1 - u) * (A.val + B.val) + (1 - u) * D.val ≤ T.val + D.val :=
        add_le_add Tv (mul_le_of_le_one_left D0 one_sub_u_le_one)
      have h2 := mul_le_mul_of_nonneg_left h1 one_sub_u_nonneg
      exact le_trans (le_of_eq (by ring)) (le_trans h2 Sv)
    have S2low : (1 - u) * ((1 - u) * (S.val + E.val) + ε) ≤ S2.val :=
      le_trans (mul_le_mul_of_nonneg_left (add_le_add S1v le_rfl) one_sub_u_nonneg) S2v
    have S2n : (2 : ℝ) ^ (-1022 : ℤ) ≤ S2.val := le_trans n22 (le_trans hf.2 S2f)
    have Rv : (1 - u) * (S2.val * (1 + 32 * u)) ≤ (MidRad.__mul__ M a b).2.val := by
      have e : (MidRad.__mul__ M a b).2.val = M.rn (S2.val * (1 + 32 * u)) := by
        change (M.mul_rn S2 (M.add_rn float64One (EPS4 M))).val = _
        rw [mul_rn_val M h, hc.2]
      rw [e]
      exact rn_ge_of_normal M (le_trans S2n (le_mul_of_one_le_right S20 (by linarith)))
    set R := (MidRad.__mul__ M a b).2.val with hR
    set q := |(midR a).val| * b.2.val + |(midR b).val| * a.2.val + a.2.val * b.2.val with hq
    have q0 : 0 ≤ q := add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) rb0) (mul_nonneg (abs_nonneg _) ra0))
      (mul_nonneg ra0 rb0)
    have η0 := etaMin_nonneg
    have εη : 8 * etaMin ≤ ε := by
      have h1 : 8 * etaMin = (2 : ℝ) ^ (-1071 : ℤ) := by
        rw [etaMin_eq, show (-1071 : ℤ) = 3 + -1074 by norm_num, zpow_add₀ (two_ne_zero),
          show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
      rw [h1]
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) hf.2
    have sumABD : (1 - u) * q - 3 * (etaMin / 2) ≤ A.val + B.val + D.val := by
      have e : (1 - u) * q = (1 - u) * (|(midR a).val| * b.2.val) + (1 - u) * (|(midR b).val| * a.2.val)
          + (1 - u) * (a.2.val * b.2.val) := by rw [hq]; ring
      linarith
    have uu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left (le_trans hu (by norm_num)) hu0
    have uuu : 0 ≤ u * u * u := mul_nonneg (mul_nonneg hu0 hu0) hu0
    have u1 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
    have Rlow : q + E.val + ε - 3 * etaMin ≤ R := by
      have h1 : (1 - u) * (((1 - u) * ((1 - u) * (S.val + E.val) + ε)) * (1 + 32 * u)) ≤ R :=
        le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right S2low (by linarith)) one_sub_u_nonneg) Rv
      have h2 : (1 - u) * (1 - u) * ((1 - u) * q - 3 * (etaMin / 2)) ≤ S.val :=
        le_trans (mul_le_mul_of_nonneg_left sumABD (mul_nonneg one_sub_u_nonneg one_sub_u_nonneg)) Sq
      set k3 := (1 - u) * (1 - u) * (1 - u) * (1 + 32 * u) with hk3
      set k2 := (1 - u) * (1 - u) * (1 + 32 * u) with hk2
      have h1' : k3 * S.val + k3 * E.val + k2 * ε ≤ R := le_trans (le_of_eq (by rw [hk3, hk2]; ring)) h1
      have k31 : 1 ≤ k3 := pf_k31 u_nonneg u_small
      have k21 : 1 ≤ k2 := pf_k21 u_nonneg u_small
      have k32 : k3 ≤ 1 + 30 * u := pf_k32 u_nonneg u_small
      have k60 : 1 ≤ k3 * ((1 - u) * (1 - u) * (1 - u)) := by
        have h5 := pf_cube u_nonneg u_small
        have h6 : 1 + 28 * u ≤ k3 := pf_k28 u_nonneg u_small
        have h7 := mul_le_mul h6 h5 (by linarith) (by linarith : (0 : ℝ) ≤ k3)
        exact le_trans (pf_k60 u_nonneg u_small) h7
      have h3 : k3 * ((1 - u) * (1 - u) * ((1 - u) * q - 3 * (etaMin / 2))) ≤ k3 * S.val :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : q - 2 * etaMin ≤ k3 * ((1 - u) * (1 - u) * ((1 - u) * q - 3 * (etaMin / 2))) := by
        have e : k3 * ((1 - u) * (1 - u) * ((1 - u) * q - 3 * (etaMin / 2)))
            = (k3 * ((1 - u) * (1 - u) * (1 - u))) * q - (k3 * ((1 - u) * (1 - u))) * (3 * (etaMin / 2)) := by
          ring
        rw [e]
        have h5 := mul_le_mul_of_nonneg_right k60 q0
        have h6 : (1 - u) * (1 - u) ≤ 1 := mul_le_one₀ one_sub_u_le_one one_sub_u_nonneg one_sub_u_le_one
        have h7 : k3 * ((1 - u) * (1 - u)) ≤ 1 + 30 * u :=
          le_trans (mul_le_of_le_one_right (by linarith) h6) k32
        have h8 := mul_le_mul_of_nonneg_right h7 (show (0 : ℝ) ≤ 3 * (etaMin / 2) by linarith)
        have h9 : 30 * u * etaMin ≤ 1 / 10 * etaMin :=
          mul_le_mul_of_nonneg_right (by linarith) η0
        linarith
      have h5 := mul_le_mul_of_nonneg_right k31 E0
      have h6 := mul_le_mul_of_nonneg_right k21 (le_trans (by linarith) εη : (0 : ℝ) ≤ ε)
      linarith
    have mval : p.val = M.rn ((midR a).val * (midR b).val) := mul_rn_val M hm
    have merr : |(midR a).val * (midR b).val - p.val| ≤ u * |(midR a).val * (midR b).val| + etaMin / 2 := by
      rw [abs_sub_comm, mval]
      exact abs_rn_sub_le M _
    set P := (midR a).val * (midR b).val with hP
    have Pp : |P| ≤ 2 * |p.val| + etaMin := by
      have h1 : |P| - |p.val| ≤ |P - p.val| := abs_sub_abs_le_abs_sub _ _
      have h2 : u * |P| ≤ 1 / 2 * |P| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith
    have uP : u * |P| ≤ 2 * u * |p.val| + etaMin / 4 := by
      have h1 := mul_le_mul_of_nonneg_left Pp hu0
      have h2 : u * etaMin ≤ 1 / 4 * etaMin := mul_le_mul_of_nonneg_right (by linarith) η0
      linarith
    have Ev' : 2 * u * |p.val| - etaMin / 2 ≤ E.val := by
      have h1 : 2 * u * |p.val| ≤ (1 - u) * (32 * u * |p.val|) := by
        have h2 := pf_32 u_nonneg u_small
        exact le_trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (le_of_eq (by ring))
      linarith
    have tri : |x * y - p.val| ≤ |x * y - P| + |P - p.val| := abs_sub_le _ _ _
    have sp : |x * y - P| ≤ q := product_spread ha.2 hb.2
    change |x * y - p.val| ≤ R
    linarith
  refine ⟨(encloses_real_iff _ _).2 ⟨nn, fun h => ⟨(main h).1.1, (main h).2⟩⟩, fun h => (main h).1⟩

/-! ## `differenced_coefficients` (lines 156-168) -/

/-- A sum or difference in extended precision: relative error `u` (in fact `2^-64`), also near 0, because a sum of two
numbers of a format that is below the normal range is exact (IEEE 754; page, Assumes, fourth item). It is
`Extended.op` without its absolute term. -/
def longSum (ok : Prop) (y : ℝ) : Prog Extended := Prog.any fun d => d.isFin = true → ok ∧ |d.val - y| ≤ u * |y|

theorem longSum_mem_op {ok : Prop} {y : ℝ} {d : Extended} (h : d ∈ longSum ok y) : d ∈ Extended.op ok y :=
  fun hf => ⟨(h hf).1, le_trans (h hf).2 (le_add_of_nonneg_right (zpow_nonneg zero_le_two _))⟩

theorem exists_longSum {ok : Prop} (h : ok) (y : ℝ) : (⟨y, true⟩ : Extended) ∈ longSum ok y :=
  fun _ => ⟨h, by
    change |y - y| ≤ u * |y|
    rw [sub_self, abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _)⟩

/-- `abs(d).astype(float)`: the absolute value is exact, the conversion rounds to nearest. `+∞` or "not a number" if
`d` is not finite. -/
def longAbsToDouble (M : ArithModel) (d : Extended) : Prog Float64Val := Prog.any fun f =>
  (d.isFin = true → f = roundRNVal M.rn M.rn_mem |d.val|) ∧ (d.isFin = false → NonNegOrInf f ∧ ¬ f.IsFin)

theorem exists_longAbsToDouble (M : ArithModel) (d : Extended) : ∃ f, f ∈ longAbsToDouble M d := by
  cases h : d.isFin
  · exact ⟨.posInf, fun h' => (by rw [h] at h'; cases h'), fun _ => ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩⟩
  · exact ⟨_, fun _ => rfl, fun h' => (by rw [h] at h'; cases h')⟩

theorem longAbsToDouble_nonNeg (M : ArithModel) {d : Extended} {f : Float64Val} (h : f ∈ longAbsToDouble M d) :
    NonNegOrInf f := by
  cases hd : d.isFin
  · exact (h.2 hd).1
  · rw [h.1 hd]; exact nonNegOrInf_round M (abs_nonneg _)

/-- What one entry of `differenced_coefficients` makes: the rounded difference (line 162, before the product), the
output `difference`, `abs(difference)` as a double (line 167), and the output `bound`. -/
structure differenced_coefficients.Run where
  first : Extended
  D : Extended
  absD : Float64Val
  E : Float64Val

/-- `factor = deg / gap`, lines 160-161, `gap = k1 - k0`. -/
noncomputable def differenced_coefficients.factor (M : ArithModel) (k0 k1 deg : Float64Val) : Float64Val :=
  M.div_rn deg (M.sub_rn k1 k0)

/-- `bound`, lines 166-167: `((e1 + e0) * factor + 2^-61 * size * factor + 2^-51 * absD) * (1 + 1e-12)`. -/
noncomputable def differenced_coefficients.bound (M : ArithModel) (e0 e1 F size absD : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn (M.add_rn (M.mul_rn (M.add_rn e1 e0) F)
      (M.mul_rn (M.mul_rn (lit M ((2 : ℝ) ^ (-61 : ℤ))) size) F))
    (M.mul_rn (lit M ((2 : ℝ) ^ (-51 : ℤ))) absD))
    (M.add_rn float64One (lit M (1 / 10 ^ 12)))

/-- One entry of `differenced_coefficients`: `a0 = coef[i]`, `a1 = coef[i+1]`, `e0, e1` their error bounds,
`k0 = knots[i+1]`, `k1 = knots[i+deg+1]`. -/
noncomputable def differenced_coefficients (M : ArithModel) (a0 a1 : Extended) (e0 e1 k0 k1 deg : Float64Val) :
    Prog differenced_coefficients.Run := do
  let F := differenced_coefficients.factor M k0 k1 deg
  let first ← longSum (a1.isFin = true ∧ a0.isFin = true) (a1.val - a0.val)
  let D ← Extended.op (first.isFin = true ∧ F.IsFin) (first.val * F.val)
  let S ← longSum (a1.isFin = true ∧ a0.isFin = true) (|a1.val| + |a0.val|)
  let size ← longAbsToDouble M S
  let absD ← longAbsToDouble M D
  pure ⟨first, D, absD, differenced_coefficients.bound M e0 e1 F size absD⟩

theorem differenced_coefficients.exists_result (M : ArithModel) (a0 a1 : Extended) (e0 e1 k0 k1 deg : Float64Val) :
    ∃ r, r ∈ differenced_coefficients M a0 a1 e0 e1 k0 k1 deg := by
  have sum : ∀ y, ∃ d, d ∈ longSum (a1.isFin = true ∧ a0.isFin = true) y := by
    intro y
    by_cases h : a1.isFin = true ∧ a0.isFin = true
    · exact ⟨_, exists_longSum h y⟩
    · exact ⟨⟨0, false⟩, fun h' => (by cases h')⟩
  refine Prog.exists_bind (sum _) fun first _ => ?_
  refine Prog.exists_bind ?_ fun D _ => ?_
  · by_cases h : first.isFin = true ∧ (differenced_coefficients.factor M k0 k1 deg).IsFin
    · obtain ⟨d, hd, _⟩ := Extended.exists_op h (first.val * (differenced_coefficients.factor M k0 k1 deg).val)
      exact ⟨d, hd⟩
    · exact ⟨⟨0, false⟩, fun h' => (by cases h')⟩
  refine Prog.exists_bind (sum _) fun S _ => ?_
  refine Prog.exists_bind (exists_longAbsToDouble M S) fun _ _ => ?_
  refine Prog.exists_bind (exists_longAbsToDouble M D) fun _ _ => ?_
  exact Prog.exists_pure _

/-- A watched product with no event: relative error `u`, and the result is 0 or at least `2^-1000`. -/
lemma quiet_mul (M : ArithModel) {a b : Float64Val} (quiet : Monitor.small (a.val * b.val) (M.mul_rn a b) = false)
    (hf : (M.mul_rn a b).IsFin) :
    |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val| ∧
      (a.val * b.val ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |(M.mul_rn a b).val|) := by
  have hv := mul_rn_val M hf
  have big : a.val * b.val ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |(M.mul_rn a b).val| := fun h0 =>
    le_of_not_gt fun hc => h0 ((Monitor.small_eq_false _ _).1 quiet hf hc)
  refine ⟨?_, big⟩
  by_cases h0 : a.val * b.val = 0
  · rw [hv, h0, rn_zero, sub_self, abs_zero, mul_zero]
  rw [hv]
  refine rn_rel_err_of_ge M (le_of_not_gt fun hc => ?_)
  have h1 : |M.rn (a.val * b.val)| ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
    abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) hc.le
  have h2 := big h0
  rw [hv] at h2
  exact absurd (le_trans h2 h1) (not_le.2 (zpow_lt_zpow_right₀ one_lt_two (by norm_num)))

lemma one_add_1e12 (M : ArithModel) :
    (M.add_rn float64One (lit M (1 / 10 ^ 12))).IsFin ∧
      1 + 9000 * u ≤ (M.add_rn float64One (lit M (1 / 10 ^ 12))).val ∧
      (M.add_rn float64One (lit M (1 / 10 ^ 12))).val ≤ 1 + 9020 * u := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have h12 := lit_normal M (x := 1 / 10 ^ 12) (by norm_num)
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)) (by norm_num))
  have hb1 : 9006 * u ≤ (lit M (1 / 10 ^ 12)).val := by
    refine le_trans ?_ h12.2.1
    have h9 : (9007 : ℝ) * u ≤ 1 / 10 ^ 12 := by unfold u; norm_num
    exact le_trans (pf_lit1 u_nonneg u_small) (mul_le_mul_of_nonneg_left h9 one_sub_u_nonneg)
  have hb2 : (lit M (1 / 10 ^ 12)).val ≤ 9009 * u := by
    refine h12.2.2.trans ?_
    have h9 : (1 : ℝ) / 10 ^ 12 ≤ (9008 : ℝ) * u := by unfold u; norm_num
    exact le_trans (mul_le_mul_of_nonneg_left h9 one_add_u_pos.le) (pf_lit2 u_nonneg u_small)
  set c := (lit M (1 / 10 ^ 12)).val with hc
  have hx1 : (1 : ℝ) ≤ 1 + c := by linarith
  have hfin : (M.add_rn float64One (lit M (1 / 10 ^ 12))).IsFin := by
    rw [add_rn_finite M isFin_float64One h12.1, val_float64One, ← hc, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) two_le_omegaMax
  have hv : (M.add_rn float64One (lit M (1 / 10 ^ 12))).val = M.rn (1 + c) := by
    rw [add_rn_val M hfin, val_float64One]
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 + c :=
    le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) hx1
  refine ⟨hfin, ?_, ?_⟩
  · rw [hv]
    refine le_trans ?_ (rn_ge_of_normal M hn)
    have h1 := mul_le_mul_of_nonneg_left (show 1 + 9006 * u ≤ 1 + c by linarith) one_sub_u_nonneg
    exact le_trans (pf_lit3 u_nonneg u_small) h1
  · rw [hv]
    refine le_trans (rn_le_of_normal M hn) ?_
    have h1 := mul_le_mul_of_nonneg_left (show 1 + c ≤ 1 + 9009 * u by linarith) one_add_u_pos.le
    exact le_trans h1 (pf_lit4 u_nonneg u_small)

/-- The error of the rounded difference times the rounded factor. `S` the exact difference, `φ` the exact factor. -/
private lemma difference_bound {S φ first F D τ : ℝ} (φ0 : 0 < φ) (S0 : S ≠ 0) (h1 : |first - S| ≤ u * |S|)
    (hF1 : (1 - u) * φ ≤ (1 + u) * F) (hF2 : (1 - u) * F ≤ (1 + u) * φ)
    (hD : |D - first * F| ≤ u * |first * F| + τ) (hτ : τ ≤ u * u * |D|) :
    |D - φ * S| ≤ 4 * u * (1 + 8 * u) * |D| := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have uuu : 0 ≤ u * u * u := mul_nonneg (mul_nonneg hu0 hu0) hu0
  obtain ⟨δ, hδ, e1⟩ : ∃ δ, |δ| ≤ u ∧ first = S * (1 + δ) := by
    refine ⟨(first - S) / S, ?_, by field_simp; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.2 S0)]
    exact h1
  obtain ⟨ε, hε, e2⟩ : ∃ ε, |ε| ≤ 2 * u + 4 * u * u ∧ F = φ * (1 + ε) := by
    have e : F = φ * (1 + (F / φ - 1)) := by field_simp; ring
    refine ⟨F / φ - 1, ?_, e⟩
    have low : 1 - (2 * u + 4 * u * u) ≤ F / φ := by
      rw [le_div_iff₀ φ0]
      have h2 := pf_q1 u_nonneg u_small
      have h3 := mul_le_mul_of_nonneg_right h2 φ0.le
      exact le_of_mul_le_mul_right (le_trans (le_of_eq (by ring)) (le_trans h3 (le_trans hF1 (le_of_eq (by ring)))))
        one_add_u_pos
    have up : F / φ ≤ 1 + (2 * u + 4 * u * u) := by
      rw [div_le_iff₀ φ0]
      have h2 := pf_q2 u_nonneg u_small
      have h3 := mul_le_mul_of_nonneg_right h2 φ0.le
      exact le_of_mul_le_mul_right (le_trans (le_of_eq (by ring)) (le_trans hF2 (le_trans h3 (le_of_eq (by ring)))))
        one_sub_u_pos
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  set θ := (1 + δ) * (1 + ε) - 1 with hθ
  have θb : |θ| ≤ 3 * u + 8 * u * u := by
    have e : θ = δ + ε + δ * ε := by rw [hθ]; ring
    rw [e]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
    rw [abs_mul]
    have h4 := mul_le_mul hδ hε (abs_nonneg _) hu0
    have h5 := pf_th u_nonneg u_small
    linarith
  have eP : first * F = φ * S * (1 + θ) := by rw [e1, e2, hθ]; ring
  set X := |φ * S| with hX
  set P := |first * F| with hP
  have X0 : 0 ≤ X := abs_nonneg _
  have P0 : 0 ≤ P := abs_nonneg _
  have PX : (1 - 4 * u) * X ≤ P := by
    have h2 : 1 - 4 * u ≤ |1 + θ| := by
      have h3 := (abs_le.1 θb).1
      exact le_trans (le_trans (pf_four u_nonneg u_small) (by linarith)) (le_abs_self _)
    have h4 := mul_le_mul_of_nonneg_left h2 X0
    rw [hP, eP, abs_mul, ← hX]
    linarith
  have d1 : |first * F - φ * S| ≤ (3 * u + 21 * u * u) * P := by
    have e : first * F - φ * S = φ * S * θ := by rw [eP]; ring
    rw [e, abs_mul, ← hX]
    have h2 := mul_le_mul_of_nonneg_left θb X0
    have h3 := mul_le_mul_of_nonneg_left PX (pf_nn21 u_nonneg u_small)
    have h5 := mul_le_mul_of_nonneg_left (pf_21 u_nonneg u_small) X0
    have e2 : X * ((3 * u + 21 * u * u) * (1 - 4 * u)) = (3 * u + 21 * u * u) * ((1 - 4 * u) * X) := by ring
    linarith
  have D0 : 0 ≤ |D| := abs_nonneg _
  have Pb : P ≤ (1 + 2 * u) * ((1 + u * u) * |D|) := by
    have h2 : P - |D| ≤ |D - first * F| := by
      rw [abs_sub_comm, hP]; exact abs_sub_abs_le_abs_sub _ _
    have h3 : (1 - u) * P ≤ (1 + u * u) * |D| := by
      have e1 : (1 - u) * P = P - u * P := by ring
      have e2 : (1 + u * u) * |D| = |D| + u * u * |D| := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_right (pf_two u_nonneg u_small) P0
    have h6 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
    have e : (1 + 2 * u) * (1 - u) * P = (1 + 2 * u) * ((1 - u) * P) := by ring
    linarith
  have tri : |D - φ * S| ≤ |D - first * F| + |first * F - φ * S| := abs_sub_le _ _ _
  have h7 : |D - φ * S| ≤ (4 * u + 21 * u * u) * P + u * u * |D| := by
    have e : (4 * u + 21 * u * u) * P = u * P + (3 * u + 21 * u * u) * P := by ring
    linarith
  have h8 := mul_le_mul_of_nonneg_left Pb (pf_nn4 u_nonneg u_small)
  have h10 := mul_le_mul_of_nonneg_right (pf_final u_nonneg u_small) D0
  have e : ((4 * u + 21 * u * u) * ((1 + 2 * u) * (1 + u * u)) + u * u) * |D|
      = (4 * u + 21 * u * u) * ((1 + 2 * u) * ((1 + u * u) * |D|)) + u * u * |D| := by ring
  linarith

/-- One entry of `differenced_coefficients`. The number `E` is `≥ 0`, `+∞` or "not a number". If it is finite, then
`D` is finite and within `(1 - 8000 u) E` of the coefficient `c' = deg (c1 - c0) / (k1 - k0)` of the derivative.
`D` is 0 or at least `2^-1000`. -/
theorem differenced_coefficients.contract (M : ArithModel) (a0 a1 : Extended) (e0 e1 k0 k1 deg : Float64Val)
    (c0 c1 : ℝ)
    -- page, Assumes, first item: the stored coefficient is within its bound of the exact one (callers:
    -- `weights/functions.py:131, 134, 149, 150`)
    (e0_nonneg : NonNegOrInf e0) (e1_nonneg : NonNegOrInf e1)
    (a0_near : e0.IsFin → a0.isFin = true ∧ |a0.val - c0| ≤ e0.val)
    (a1_near : e1.IsFin → a1.isFin = true ∧ |a1.val - c1| ≤ e1.val)
    -- page, second item: the gap is positive (test: `weights/functions.py:50-56`); the knots lie in `[-1, 1]` (test:
    -- lines 50-51)
    (k0_fin : k0.IsFin) (k1_fin : k1.IsFin) (gap_pos : k0.val < k1.val) (gap_le : k1.val - k0.val ≤ 2)
    -- page, third item: the degree is at least 1 (data check)
    (deg_fin : deg.IsFin) (deg_ge : 1 ≤ deg.val)
    {run : differenced_coefficients.Run} (call : run ∈ differenced_coefficients M a0 a1 e0 e1 k0 k1 deg)
    -- page, last item: range monitor, line 162. A product with a factor 0 is 0 (IEEE 754); another one is at least `T`
    (quiet_product : run.D.isFin = true →
      (run.first.val * (differenced_coefficients.factor M k0 k1 deg).val = 0 → run.D.val = 0) ∧
      (run.first.val * (differenced_coefficients.factor M k0 k1 deg).val ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |run.D.val|))
    -- range monitor, line 166: the products `(e1 + e0) * factor` and `2^-51 * abs(difference)`
    (quiet_first : Monitor.small ((M.add_rn e1 e0).val * (differenced_coefficients.factor M k0 k1 deg).val)
      (M.mul_rn (M.add_rn e1 e0) (differenced_coefficients.factor M k0 k1 deg)) = false)
    (quiet_third : Monitor.small ((lit M ((2 : ℝ) ^ (-51 : ℤ))).val * run.absD.val)
      (M.mul_rn (lit M ((2 : ℝ) ^ (-51 : ℤ))) run.absD) = false) :
    NonNegOrInf run.E ∧
      (run.E.IsFin → run.D.isFin = true ∧ a0.isFin = true ∧ a1.isFin = true ∧
        (run.D.val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ |run.D.val|) ∧
        |run.D.val - deg.val * (c1 - c0) / (k1.val - k0.val)| ≤ (1 - 8000 * u) * run.E.val) := by
  obtain ⟨first, hfirst, D, hD, S, hS, size, hsize, absD, habsD, hrun⟩ := call
  have hrun' : run = ⟨first, D, absD, differenced_coefficients.bound M e0 e1
    (differenced_coefficients.factor M k0 k1 deg) size absD⟩ := hrun
  subst hrun'
  dsimp only at quiet_product quiet_first quiet_third ⊢
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have hupos : 0 < u := by unfold u; norm_num
  set gap := k1.val - k0.val with hgapdef
  have gap0 : 0 < gap := sub_pos.2 gap_pos
  -- the rounded gap
  have gerr : |M.rn gap - gap| ≤ u * gap := by
    have h := rn_add_err M (isFloat64Unbounded_val k1_fin)
      (isFloat64Unbounded_neg (isFloat64Unbounded_val k0_fin))
    rw [← sub_eq_add_neg, ← hgapdef, abs_of_pos gap0] at h
    exact h
  have g_low : (1 - u) * gap ≤ M.rn gap := by have := (abs_le.1 gerr).1; linarith
  have g_up : M.rn gap ≤ (1 + u) * gap := by have := (abs_le.1 gerr).2; linarith
  have g_pos : 0 < M.rn gap := lt_of_lt_of_le (mul_pos one_sub_u_pos gap0) g_low
  have g_le : M.rn gap ≤ 2 := rn_le_of_le M (isFloat64_two).1 gap_le
  have gfin : (M.sub_rn k1 k0).IsFin := by
    rw [sub_rn_isFin_iff]
    refine ⟨k1_fin, k0_fin, ?_⟩
    rw [← hgapdef, abs_of_pos g_pos]
    exact le_trans g_le two_le_omegaMax
  have gval : (M.sub_rn k1 k0).val = M.rn gap := sub_rn_val M gfin
  have F_round : differenced_coefficients.factor M k0 k1 deg
      = roundRNVal M.rn M.rn_mem (deg.val / M.rn gap) := by
    unfold differenced_coefficients.factor
    obtain ⟨d, hd, rfl⟩ := exists_finite_of_isFin deg_fin
    obtain ⟨g, hg, eg⟩ := exists_finite_of_isFin gfin
    have : g = M.rn gap := by rw [← gval, eg]; rfl
    rw [eg, M.div_rn_fin _ _ _ _ (by rw [this]; exact g_pos.ne'), this]
    rfl
  have deg0 : 0 ≤ deg.val := le_trans zero_le_one deg_ge
  have Fnn : NonNegOrInf (differenced_coefficients.factor M k0 k1 deg) := by
    rw [F_round]; exact nonNegOrInf_round M (div_nonneg deg0 g_pos.le)
  set F := differenced_coefficients.factor M k0 k1 deg with hF
  have snn := nonNegOrInf_add_rn M e1_nonneg e0_nonneg
  have T1nn := nonNegOrInf_mul_rn M snn Fnn
  have sizenn := longAbsToDouble_nonNeg M hsize
  have T2nn := nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M
    (nonNegOrInf_lit M (zpow_nonneg zero_le_two (-61))) sizenn) Fnn
  have absnn := longAbsToDouble_nonNeg M habsD
  have T3nn := nonNegOrInf_mul_rn M (nonNegOrInf_lit M (zpow_nonneg zero_le_two (-51))) absnn
  have s1nn := nonNegOrInf_add_rn M T1nn T2nn
  have s2nn := nonNegOrInf_add_rn M s1nn T3nn
  have hc := one_add_1e12 M
  have cnn : NonNegOrInf (M.add_rn float64One (lit M (1 / 10 ^ 12))) :=
    nonNegOrInf_of_fin hc.1 (le_trans (by linarith) hc.2.1)
  have Enn : NonNegOrInf (differenced_coefficients.bound M e0 e1 F size absD) := nonNegOrInf_mul_rn M s2nn cnn
  refine ⟨Enn, fun Ef => ?_⟩
  have s2f := (mul_rn_isFin_args M Ef).1
  have s2a := add_rn_isFin_args M s2f
  have s1a := add_rn_isFin_args M s2a.1
  have T1a := mul_rn_isFin_args M s1a.1
  have sa := add_rn_isFin_args M T1a.1
  have Ff : F.IsFin := T1a.2
  have absf : absD.IsFin := (mul_rn_isFin_args M s2a.2).2
  have Df : D.isFin = true := by
    cases h : D.isFin
    · exact absurd absf (habsD.2 h).2
    · rfl
  have Dop := hD Df
  have firstf := Dop.1.1
  have first_near := (hfirst firstf).2
  have af := (hfirst firstf).1
  have h0 := a0_near sa.2
  have h1 := a1_near sa.1
  have Dsmall : D.val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ |D.val| := by
    by_cases hz : first.val * F.val = 0
    · exact Or.inl ((quiet_product Df).1 hz)
    · exact Or.inr ((quiet_product Df).2 hz)
  refine ⟨Df, af.2, af.1, Dsmall, ?_⟩
  -- the factor
  have Fval : F.val = M.rn (deg.val / M.rn gap) := by
    have h := Ff
    rw [F_round] at h ⊢
    exact roundRNVal_val M h
  set φ := deg.val / gap with hφ
  have φ0 : 0 < φ := div_pos (lt_of_lt_of_le zero_lt_one deg_ge) gap0
  have quot_n : (2 : ℝ) ^ (-1022 : ℤ) ≤ deg.val / M.rn gap := by
    have h2 : (1 : ℝ) / 2 ≤ deg.val / M.rn gap := by
      rw [le_div_iff₀ g_pos]; linarith
    exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -1)) (le_trans (by norm_num) h2)
  have F1 : (1 - u) * (deg.val / M.rn gap) ≤ F.val := by rw [Fval]; exact rn_ge_of_normal M quot_n
  have F2 : F.val ≤ (1 + u) * (deg.val / M.rn gap) := by rw [Fval]; exact rn_le_of_normal M quot_n
  have q0 : 0 ≤ deg.val / M.rn gap := div_nonneg deg0 g_pos.le
  have qg : deg.val / M.rn gap * M.rn gap = deg.val := div_mul_cancel₀ _ g_pos.ne'
  have φg : φ * gap = deg.val := div_mul_cancel₀ _ gap0.ne'
  have qφ1 : (1 - u) * φ ≤ (1 + u) * F.val * 1 ∧ (1 - u) * F.val ≤ (1 + u) * φ := by
    set q := deg.val / M.rn gap with hq
    have qlow : φ ≤ (1 + u) * q := by
      have h2 : φ * gap ≤ ((1 + u) * q) * gap := by
        rw [φg, ← qg]
        exact le_trans (mul_le_mul_of_nonneg_left g_up q0) (le_of_eq (by ring))
      exact le_of_mul_le_mul_right h2 gap0
    have qup : (1 - u) * q ≤ φ := by
      have h2 : ((1 - u) * q) * gap ≤ φ * gap := by
        rw [φg, ← qg]
        exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left g_low q0)
      exact le_of_mul_le_mul_right h2 gap0
    constructor
    · have h3 := mul_le_mul_of_nonneg_left qlow one_sub_u_nonneg
      have h4 := mul_le_mul_of_nonneg_left F1 one_add_u_pos.le
      refine le_trans h3 ?_
      rw [mul_one]
      exact le_trans (le_of_eq (by ring)) h4
    · have h3 := mul_le_mul_of_nonneg_left F2 one_sub_u_nonneg
      have h4 := mul_le_mul_of_nonneg_left qup one_add_u_pos.le
      exact le_trans h3 (le_trans (le_of_eq (by ring)) h4)
  have F0 : 0 < F.val := by
    have h2 : 0 < (1 - u) * (deg.val / M.rn gap) :=
      mul_pos one_sub_u_pos (div_pos (lt_of_lt_of_le zero_lt_one deg_ge) g_pos)
    linarith
  -- the error of the difference itself
  set S0 := a1.val - a0.val with hS0
  have main : |D.val - φ * S0| ≤ 4 * u * (1 + 8 * u) * |D.val| := by
    by_cases hz : S0 = 0
    · have h2 : first.val = 0 := by
        rw [hz, abs_zero, mul_zero, sub_zero] at first_near
        exact abs_nonpos_iff.1 first_near
      have h3 : D.val = 0 := (quiet_product Df).1 (by rw [h2, zero_mul])
      rw [h3, hz]; simp
    · have h2 : first.val ≠ 0 := by
        intro h3
        rw [h3, zero_sub, abs_neg] at first_near
        have h4 : u * |S0| < 1 * |S0| := mul_lt_mul_of_pos_right u_lt_one (abs_pos.2 hz)
        linarith
      have h3 := (quiet_product Df).2 (mul_ne_zero h2 F0.ne')
      have τ : (2 : ℝ) ^ (-16445 : ℤ) ≤ u * u * |D.val| := by
        have h4 : (2 : ℝ) ^ (-16445 : ℤ) ≤ u * u * (2 : ℝ) ^ (-1000 : ℤ) := by
          have e : u * u * (2 : ℝ) ^ (-1000 : ℤ) = (2 : ℝ) ^ (-1106 : ℤ) := by
            unfold u
            rw [← zpow_add₀ (two_ne_zero), ← zpow_add₀ (two_ne_zero)]
            norm_num
          rw [e]
          exact zpow_le_zpow_right₀ one_le_two (by norm_num)
        exact le_trans h4 (mul_le_mul_of_nonneg_left h3 (mul_nonneg hu0 hu0))
      exact difference_bound φ0 hz first_near (by simpa using qφ1.1) qφ1.2 Dop.2 τ
  -- the error of the inputs
  have inputs : |φ * S0 - φ * (c1 - c0)| ≤ φ * (e1.val + e0.val) := by
    rw [← mul_sub, abs_mul, abs_of_pos φ0]
    refine mul_le_mul_of_nonneg_left ?_ φ0.le
    have e : S0 - (c1 - c0) = (a1.val - c1) - (a0.val - c0) := by rw [hS0]; ring
    rw [e]
    exact le_trans (abs_sub _ _) (add_le_add h1.2 h0.2)
  have target : deg.val * (c1 - c0) / gap = φ * (c1 - c0) := by rw [hφ]; ring
  rw [target]
  have tri : |D.val - φ * (c1 - c0)| ≤ φ * (e1.val + e0.val) + 4 * u * (1 + 8 * u) * |D.val| := by
    have := abs_sub_le D.val (φ * S0) (φ * (c1 - c0))
    linarith
  refine le_trans tri ?_
  -- the rounding of the bound
  have e00 : 0 ≤ e0.val := e0_nonneg.2 sa.2
  have e10 : 0 ≤ e1.val := e1_nonneg.2 sa.1
  have s0 := snn.2 T1a.1
  have sv := one_sub_mul_le_add_rn M T1a.1 (add_nonneg e10 e00)
  have T1q := quiet_mul M quiet_first s1a.1
  have T3q := quiet_mul M quiet_third s2a.2
  have κ := lit_zpow M (e := -51) (by norm_num) (by norm_num)
  have κu : (2 : ℝ) ^ (-51 : ℤ) = 4 * u := by unfold u; norm_num
  have absval : absD.val = M.rn |D.val| := by
    have h := habsD.1 Df
    rw [h] at absf ⊢
    exact roundRNVal_val M absf
  have abs_low : (1 - u) * |D.val| ≤ absD.val := by
    rw [absval]
    rcases Dsmall with h | h
    · rw [h, abs_zero, rn_zero, mul_zero]
    · exact rn_ge_of_normal M (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) h)
  have abs0 := absnn.2 absf
  have T10 := T1nn.2 s1a.1
  have T20 := T2nn.2 s1a.2
  have T30 := T3nn.2 s2a.2
  have s10 := s1nn.2 s2a.1
  have s20 := s2nn.2 s2f
  have s1v := one_sub_mul_le_add_rn M s2a.1 (add_nonneg T10 T20)
  have s2v := one_sub_mul_le_add_rn M s2f (add_nonneg s10 T30)
  have s2T1 := le_trans (le_add_rn_left M s2a.1 T20) (le_add_rn_left M s2f T30)
  have s2T3 := le_add_rn_right M s2f s10
  set s := M.add_rn e1 e0 with hs
  set T1 := M.mul_rn s F with hT1
  set T2 := M.mul_rn (M.mul_rn (lit M ((2 : ℝ) ^ (-61 : ℤ))) size) F with hT2
  set T3 := M.mul_rn (lit M ((2 : ℝ) ^ (-51 : ℤ))) absD with hT3
  set s1 := M.add_rn T1 T2 with hs1
  set s2 := M.add_rn s1 T3 with hs2
  set c := M.add_rn float64One (lit M (1 / 10 ^ 12)) with hcdef
  have Ev : (differenced_coefficients.bound M e0 e1 F size absD) = M.mul_rn s2 c := rfl
  rw [Ev] at Ef Enn ⊢
  have T1low : (1 - u) * (s.val * F.val) ≤ T1.val := by
    have h := (abs_le.1 T1q.1).1
    rw [abs_of_nonneg (mul_nonneg s0 F0.le)] at h
    linarith
  have T3low : (1 - u) * (4 * u * absD.val) ≤ T3.val := by
    have h := (abs_le.1 T3q.1).1
    rw [κ.2, κu, abs_of_nonneg (mul_nonneg (by linarith) abs0)] at h
    linarith
  by_cases hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ s2.val
  swap
  · -- everything is 0
    have small : s2.val < (2 : ℝ) ^ (-1000 : ℤ) :=
      lt_trans (not_le.1 hn) (zpow_lt_zpow_right₀ one_lt_two (by norm_num))
    have z1 : s.val * F.val = 0 := by
      by_contra h
      have := T1q.2 h
      rw [abs_of_nonneg T10] at this
      linarith
    have z3 : (lit M ((2 : ℝ) ^ (-51 : ℤ))).val * absD.val = 0 := by
      by_contra h
      have := T3q.2 h
      rw [abs_of_nonneg T30] at this
      linarith
    have sz : s.val = 0 := (mul_eq_zero.1 z1).resolve_right F0.ne'
    have esum : e1.val + e0.val = 0 := by
      have h2 : (1 - u) * (e1.val + e0.val) ≤ 0 := by rw [← sz]; exact sv
      have h3 : 0 ≤ e1.val + e0.val := add_nonneg e10 e00
      by_contra h4
      exact absurd h2 (not_le.2 (mul_pos one_sub_u_pos (lt_of_le_of_ne h3 (Ne.symm h4))))
    have Dz : |D.val| = 0 := by
      rw [κ.2, κu] at z3
      have az : absD.val = 0 := (mul_eq_zero.1 z3).resolve_left (by positivity)
      have h2 : (1 - u) * |D.val| ≤ 0 := by rw [← az]; exact abs_low
      by_contra h4
      exact absurd h2 (not_le.2 (mul_pos one_sub_u_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h4))))
    rw [esum, Dz, mul_zero, mul_zero, add_zero]
    have E0 := Enn.2 Ef
    exact mul_nonneg (by linarith) E0
  have Elow : (1 - u) * (s2.val * (1 + 9000 * u)) ≤ (M.mul_rn s2 c).val := by
    have c1le : 1 ≤ c.val := le_trans (by linarith) hc.2.1
    rw [mul_rn_val M Ef]
    refine le_trans ?_ (rn_ge_of_normal M (le_trans hn (le_mul_of_one_le_right s20 c1le)))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc.2.1 s20) one_sub_u_nonneg
  set V := φ * (e1.val + e0.val) with hV
  set W := 4 * u * |D.val| with hW
  have V0 : 0 ≤ V := mul_nonneg φ0.le (add_nonneg e10 e00)
  have W0 : 0 ≤ W := mul_nonneg (by linarith) (abs_nonneg _)
  have T1V : (1 - 5 * u) * V ≤ T1.val := by
    have h2 : (1 - u) * ((1 - u) * (e1.val + e0.val)) * F.val ≤ (1 - u) * (s.val * F.val) := by
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sv F0.le) one_sub_u_nonneg
      exact le_trans (le_of_eq (by ring)) h3
    have h4 : (1 - 3 * u) * φ ≤ F.val := by
      have h5 := pf_13 u_nonneg u_small
      have h6 := mul_le_mul_of_nonneg_right h5 φ0.le
      have h7 := qφ1.1
      rw [mul_one] at h7
      exact le_of_mul_le_mul_left (le_trans (le_of_eq (by ring)) (le_trans h6 h7)) one_add_u_pos
    have e2 : 0 ≤ (1 - u) * ((1 - u) * (e1.val + e0.val)) :=
      mul_nonneg one_sub_u_nonneg (mul_nonneg one_sub_u_nonneg (add_nonneg e10 e00))
    have h8 := mul_le_mul_of_nonneg_left h4 e2
    have h9 := pf_15 u_nonneg u_small
    have h10 := mul_le_mul_of_nonneg_right h9 V0
    have e3 : (1 - u) * (1 - u) * (1 - 3 * u) * V = (1 - u) * ((1 - u) * (e1.val + e0.val)) * ((1 - 3 * u) * φ) := by
      rw [hV]; ring
    linarith
  have T3W : (1 - 2 * u) * W ≤ T3.val := by
    have h2 : (1 - u) * (4 * u * ((1 - u) * |D.val|)) ≤ (1 - u) * (4 * u * absD.val) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left abs_low (by linarith)) one_sub_u_nonneg
    have h3 := pf_sq u_nonneg u_small
    have h4 := mul_le_mul_of_nonneg_right h3 W0
    have e3 : (1 - u) * (1 - u) * W = (1 - u) * (4 * u * ((1 - u) * |D.val|)) := by rw [hW]; ring
    linarith
  have s2low : (1 - 8 * u) * (V + W) ≤ s2.val := by
    have h2 : (1 - u) * ((1 - u) * T1.val + T3.val) ≤ s2.val := by
      have h3 : (1 - u) * T1.val ≤ s1.val :=
        le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right T20) one_sub_u_nonneg) s1v
      exact le_trans (mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) one_sub_u_nonneg) s2v
    have h4 : (1 - u) * ((1 - u) * ((1 - 5 * u) * V) + (1 - 2 * u) * W) ≤ s2.val :=
      le_trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left T1V one_sub_u_nonneg) T3W)
        one_sub_u_nonneg) h2
    have k1 := pf_e1 u_nonneg u_small
    have k2 := pf_e2 u_nonneg u_small
    have a1 := mul_le_mul_of_nonneg_right k1 V0
    have a2 := mul_le_mul_of_nonneg_right k2 W0
    have e3 : (1 - u) * ((1 - u) * ((1 - 5 * u) * V) + (1 - 2 * u) * W)
        = (1 - u) * (1 - u) * (1 - 5 * u) * V + (1 - u) * (1 - 2 * u) * W := by ring
    linarith
  have VW : 0 ≤ V + W := add_nonneg V0 W0
  have goalW : 4 * u * (1 + 8 * u) * |D.val| = (1 + 8 * u) * W := by rw [hW]; ring
  rw [goalW]
  have K : 1 + 8 * u ≤ (1 - 8000 * u) * ((1 - u) * (1 + 9000 * u)) * (1 - 8 * u) := by
    have a1 := pf_8990 u_nonneg u_small
    have a2 := pf_900 u_nonneg u_small
    have a3 : (1 - 8000 * u) * (1 + 8990 * u) ≤ (1 - 8000 * u) * ((1 - u) * (1 + 9000 * u)) :=
      mul_le_mul_of_nonneg_left a1 (by linarith)
    have a4 := mul_le_mul_of_nonneg_right (le_trans a2 a3) (show (0 : ℝ) ≤ 1 - 8 * u by linarith)
    exact le_trans (pf_K u_nonneg u_small) a4
  have h11 := mul_le_mul_of_nonneg_right K VW
  have h12 : (1 - 8000 * u) * ((1 - u) * (1 + 9000 * u)) * ((1 - 8 * u) * (V + W))
      ≤ (1 - 8000 * u) * ((1 - u) * (1 + 9000 * u)) * s2.val :=
    mul_le_mul_of_nonneg_left s2low (mul_nonneg (by linarith) (mul_nonneg one_sub_u_nonneg (by linarith)))
  have h13 := mul_le_mul_of_nonneg_left Elow (show (0 : ℝ) ≤ 1 - 8000 * u by linarith)
  have h14 : (1 + 8 * u) * (V + W) ≤ (1 - 8000 * u) * (M.mul_rn s2 c).val := by
    refine le_trans h11 (le_trans (le_of_eq (by ring)) (le_trans h12 (le_trans (le_of_eq (by ring)) h13)))
  have h15 : V ≤ (1 + 8 * u) * V := le_mul_of_one_le_left V0 (by linarith)
  linarith

/-- The assumptions of the contract can hold together: all coefficients and bounds 0, knots 0 and 1, degree 1. -/
example (M : ArithModel) : ∃ run, run ∈ differenced_coefficients M ⟨0, true⟩ ⟨0, true⟩ float64Zero float64Zero
      float64Zero float64One float64One ∧
    (run.D.isFin = true →
      (run.first.val * (differenced_coefficients.factor M float64Zero float64One float64One).val = 0 →
        run.D.val = 0) ∧
      (run.first.val * (differenced_coefficients.factor M float64Zero float64One float64One).val ≠ 0 →
        (2 : ℝ) ^ (-1000 : ℤ) ≤ |run.D.val|)) ∧
    Monitor.small ((M.add_rn float64Zero float64Zero).val
        * (differenced_coefficients.factor M float64Zero float64One float64One).val)
      (M.mul_rn (M.add_rn float64Zero float64Zero)
        (differenced_coefficients.factor M float64Zero float64One float64One)) = false ∧
    Monitor.small ((lit M ((2 : ℝ) ^ (-51 : ℤ))).val * run.absD.val)
      (M.mul_rn (lit M ((2 : ℝ) ^ (-51 : ℤ))) run.absD) = false := by
  set F := differenced_coefficients.factor M float64Zero float64One float64One with hF
  have zz : (M.add_rn float64Zero float64Zero).val = 0 := by rw [add_rn_zero_zero]; exact val_float64Zero
  have zr : (roundRNVal M.rn M.rn_mem |(0 : ℝ)|).val = 0 := by
    rw [abs_zero, roundRNVal_eq_self M isFloat64_zero]; rfl
  have sum0 : (⟨0, true⟩ : Extended) ∈ longSum ((⟨0, true⟩ : Extended).isFin = true
      ∧ (⟨0, true⟩ : Extended).isFin = true) ((0 : ℝ) - 0) := by
    rw [sub_self]; exact exists_longSum ⟨rfl, rfl⟩ 0
  have sum1 : (⟨0, true⟩ : Extended) ∈ longSum ((⟨0, true⟩ : Extended).isFin = true
      ∧ (⟨0, true⟩ : Extended).isFin = true) (|(0 : ℝ)| + |(0 : ℝ)|) := by
    rw [abs_zero, add_zero]; exact exists_longSum ⟨rfl, rfl⟩ 0
  refine ⟨⟨⟨0, true⟩, ⟨0, true⟩, roundRNVal M.rn M.rn_mem |(0 : ℝ)|,
    differenced_coefficients.bound M float64Zero float64Zero F (roundRNVal M.rn M.rn_mem |(0 : ℝ)|)
      (roundRNVal M.rn M.rn_mem |(0 : ℝ)|)⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨0, true⟩, sum0, ⟨0, true⟩, ?_, ⟨0, true⟩, sum1, _, ⟨fun _ => rfl, fun h => (by cases h)⟩, _,
      ⟨fun _ => rfl, fun h => (by cases h)⟩, rfl⟩
    intro _
    have Ff : F.IsFin := by
      have g : M.sub_rn float64One float64Zero = float64One := by
        rw [sub_rn_finite M isFin_float64One isFin_float64Zero, val_float64One, val_float64Zero, sub_zero,
          roundRNVal_eq_self M isFloat64_one]
        rfl
      have e : F = float64One := by
        rw [hF]
        unfold differenced_coefficients.factor
        rw [g]
        change M.div_rn (.finite 1 isFloat64_one) (.finite 1 isFloat64_one) = _
        rw [M.div_rn_fin _ _ _ _ one_ne_zero, div_one, roundRNVal_eq_self M isFloat64_one]
        rfl
      rw [e]; exact isFin_float64One
    refine ⟨⟨rfl, Ff⟩, ?_⟩
    change |(0 : ℝ) - 0 * F.val| ≤ u * |0 * F.val| + _
    rw [zero_mul, sub_zero, abs_zero, mul_zero, zero_add]
    exact zpow_nonneg zero_le_two _
  · intro _
    exact ⟨fun _ => rfl, fun h => absurd (zero_mul _) h⟩
  · exact (Monitor.small_eq_false _ _).2 fun _ _ => by rw [zz, zero_mul]
  · exact (Monitor.small_eq_false _ _).2 fun _ _ => by
      change _ * (roundRNVal M.rn M.rn_mem |(0 : ℝ)|).val = 0
      rw [zr, mul_zero]

/-! ## `bezier_extraction` (lines 141-153) -/

/-- `blossom` (lines 128-138), in fractions: entry `r` of the list `points[i]` after `level` levels. -/
def blossomQ (k : ℕ → ℚ) (d mu : ℕ) (u : ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0, i, r => if i = r then 1 else 0
  | l + 1, i, r =>
      let lo := k (mu - d + i)
      let hi := k (mu + i - l)
      let w := (u l - lo) / (hi - lo)
      (1 - w) * blossomQ k d mu u l (i - 1) r + w * blossomQ k d mu u l i r

/-- The exact weight of line 151: row `j`, entry `r`. -/
def exactWeight (k : ℕ → ℚ) (d mu : ℕ) (a b : ℚ) (j r : ℕ) : ℚ :=
  blossomQ k d mu (fun l => if l < d - j then a else b) d d r

/-- The knots, as real numbers. -/
def realKnots (k : ℕ → ℚ) : ℕ → ℝ := fun n => (k n : ℝ)

lemma blossomQ_cast (k : ℕ → ℚ) (d mu : ℕ) (u : ℕ → ℚ) (r : ℕ) : ∀ m i,
    ((blossomQ k d mu u m i r : ℚ) : ℂ) = Blossom.blossomLevel (realKnots k) d mu
      (fun n => if n = mu - d + r then 1 else 0) (fun l => (u l : ℝ)) m i
  | 0, i => by
    simp only [blossomQ, Blossom.blossomLevel]
    by_cases h : i = r
    · rw [if_pos h, if_pos (by rw [h])]; simp
    · rw [if_neg h, if_neg (by omega)]; simp
  | m + 1, i => by
    simp only [blossomQ, Blossom.blossomLevel]
    rw [← blossomQ_cast k d mu u r m (i - 1), ← blossomQ_cast k d mu u r m i]
    unfold realKnots
    push_cast
    ring

/-- `float(z)` of a FLINT integer `z ≥ 0` below `2^1022` (page, Assumes, third item; L3 with L10). -/
def fmpzToDouble (M : ArithModel) (z : ℤ) : Prog Float64Val := Prog.any fun f =>
  0 ≤ z → z < 2 ^ 1022 → f.IsFin ∧ (1 - 2 * u) * (z : ℝ) ≤ f.val ∧ f.val ≤ (1 + u) * (z : ℝ)

theorem exists_fmpzToDouble (M : ArithModel) (z : ℤ) : ∃ f, f ∈ fmpzToDouble M z := by
  by_cases h : 0 ≤ z ∧ z < 2 ^ 1022
  swap
  · exact ⟨float64Zero, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  obtain ⟨h0, h1⟩ := h
  have zr : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h0
  have big : (z : ℝ) ≤ omegaMax := by
    have h2 : (z : ℝ) ≤ (2 : ℝ) ^ (1022 : ℕ) := by exact_mod_cast h1.le
    refine le_trans h2 ?_
    have h3 : (2 : ℝ) ^ (1022 : ℤ) ≤ omegaMax := by
      unfold omegaMax
      have e : (2 : ℝ) ^ (1024 : ℤ) = 4 * (2 : ℝ) ^ (1022 : ℤ) := by
        rw [show (1024 : ℤ) = 2 + 1022 by norm_num, zpow_add₀ (two_ne_zero)]
        norm_num [zpow_two]
      have q : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1022 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      have p : (0 : ℝ) < (2 : ℝ) ^ (1022 : ℤ) := zpow_pos two_pos _
      rw [e]
      generalize (2 : ℝ) ^ (971 : ℤ) = Y at q ⊢
      generalize (2 : ℝ) ^ (1022 : ℤ) = X at p q ⊢
      linarith
    exact_mod_cast h3
  refine ⟨roundRNVal M.rn M.rn_mem (z : ℝ), fun _ _ => ?_⟩
  have fin : (roundRNVal M.rn M.rn_mem (z : ℝ)).IsFin := by
    rw [roundRNVal_isFin_iff]
    exact abs_rn_le_omegaMax M (by rw [abs_of_nonneg zr]; exact big)
  refine ⟨fin, ?_⟩
  rw [roundRNVal_val M fin]
  have hu0 := u_nonneg
  rcases eq_or_lt_of_le h0 with hz | hz
  · subst hz; simp [rn_zero]
  have one : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ (z : ℝ) := le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) one
  refine ⟨le_trans ?_ (rn_ge_of_normal M n), rn_le_of_normal M n⟩
  exact mul_le_mul_of_nonneg_right (by linarith) zr

/-- What `bezier_extraction` makes for one cell: the two conversions of each weight and `W`. -/
structure bezier_extraction.Run (d : ℕ) where
  P : Fin (d + 1) → Fin (d + 1) → Float64Val
  Q : Fin (d + 1) → Fin (d + 1) → Float64Val
  W : Fin (d + 1) → Fin (d + 1) → Float64Val

/-- One cell of `bezier_extraction`: the cell is `[a, b]`, its span `mu`. -/
def bezier_extraction (M : ArithModel) (k : ℕ → ℚ) (d mu : ℕ) (a b : ℚ) : Prog (bezier_extraction.Run d) :=
  Prog.any fun run => ∀ j r : Fin (d + 1),
    run.P j r ∈ fmpzToDouble M (exactWeight k d mu a b j r).num ∧
    run.Q j r ∈ fmpzToDouble M ((exactWeight k d mu a b j r).den : ℤ) ∧
    run.W j r = M.div_rn (run.P j r) (run.Q j r)

theorem bezier_extraction.exists_result (M : ArithModel) (k : ℕ → ℚ) (d mu : ℕ) (a b : ℚ) :
    ∃ run, run ∈ bezier_extraction M k d mu a b := by
  have p := fun j r : Fin (d + 1) => exists_fmpzToDouble M (exactWeight k d mu a b j r).num
  have q := fun j r : Fin (d + 1) => exists_fmpzToDouble M ((exactWeight k d mu a b j r).den : ℤ)
  choose P hP using p
  choose Q hQ using q
  exact ⟨⟨P, Q, fun j r => M.div_rn (P j r) (Q j r)⟩, fun j r => ⟨hP j r, hQ j r, rfl⟩⟩

/-- The assumptions of `bezier_extraction` on one cell (page, Assumes, first and second item). -/
structure BezierData (k : ℕ → ℚ) (nk d mu : ℕ) (a b : ℚ) : Prop where
  -- the contract of `knot_spans` and the tests on the knots
  mono : Monotone k
  low : d ≤ mu
  high : mu + d + 2 ≤ nk
  left : k mu ≤ a
  lt : a < b
  right : b ≤ k (mu + 1)
  -- data check, `checks/data_conditions.py:1857-1858`
  size : ∀ j ≤ d, ∀ r ≤ d, (exactWeight k d mu a b j r).num < 2 ^ 1022 ∧
    ((exactWeight k d mu a b j r).den : ℤ) < 2 ^ 1022

lemma BezierData.cell {k : ℕ → ℚ} {nk d mu : ℕ} {a b : ℚ} (h : BezierData k nk d mu a b) :
    Monotone (realKnots k) ∧ realKnots k mu < realKnots k (mu + 1) ∧ (a : ℝ) < (b : ℝ) ∧
      realKnots k mu ≤ (a : ℝ) ∧ (b : ℝ) ≤ realKnots k (mu + 1) := by
  refine ⟨fun m n hmn => ?_, ?_, ?_, ?_, ?_⟩
  · exact Rat.cast_le.2 (h.mono hmn)
  · exact Rat.cast_lt.2 (lt_of_le_of_lt h.left (lt_of_lt_of_le h.lt h.right))
  · exact Rat.cast_lt.2 h.lt
  · exact Rat.cast_le.2 h.left
  · exact Rat.cast_le.2 h.right

/-- The exact weights are those of the polar form: `>= 0`, sum 1, independent of the coefficients. -/
theorem exactWeight_facts {k : ℕ → ℚ} {nk d mu : ℕ} {a b : ℚ} (data : BezierData k nk d mu a b) (j : ℕ) :
    (∀ r ≤ d, 0 ≤ (exactWeight k d mu a b j r : ℝ)) ∧
      ∑ r ∈ Finset.range (d + 1), (exactWeight k d mu a b j r : ℝ) = 1 ∧
      ∀ c : ℕ → ℂ, Blossom.blossom (realKnots k) d mu c (Blossom.rowArgs (a : ℝ) (b : ℝ) d j) =
        ∑ r ∈ Finset.range (d + 1), ((exactWeight k d mu a b j r : ℝ) : ℂ) * c (mu - d + r) := by
  obtain ⟨mono, lt, ab, la, br⟩ := data.cell
  have args : (fun l => ((if l < d - j then a else b : ℚ) : ℝ)) = Blossom.rowArgs (a : ℝ) (b : ℝ) d j := by
    funext l
    unfold Blossom.rowArgs
    split <;> rfl
  have inside : ∀ l < d, Blossom.rowArgs (a : ℝ) (b : ℝ) d j l ∈
      Set.Icc (realKnots k mu) (realKnots k (mu + 1)) := by
    intro l _
    unfold Blossom.rowArgs
    split
    · exact ⟨la, le_trans ab.le br⟩
    · exact ⟨le_trans la ab.le, br⟩
  obtain ⟨W, W0, W1, Wc⟩ := Blossom.blossomLevel_convex data.low mono lt inside d d le_rfl le_rfl
  have val : ∀ r : Fin (d + 1), (exactWeight k d mu a b j r.val : ℝ) = W r := by
    intro r
    have h := blossomQ_cast k d mu (fun l => if l < d - j then a else b) r.val d d
    rw [args, Wc] at h
    have e : ∑ s : Fin (d + 1), (W s : ℂ) * (if mu - d + s.val = mu - d + r.val then 1 else 0) = (W r : ℂ) := by
      rw [Finset.sum_eq_single r]
      · rw [if_pos rfl, mul_one]
      · intro s _ hs
        rw [if_neg, mul_zero]
        intro h'
        exact hs (Fin.ext (by omega))
      · intro h'; exact absurd (Finset.mem_univ r) h'
    rw [e] at h
    exact_mod_cast h
  refine ⟨fun r hr => ?_, ?_, fun c => ?_⟩
  · rw [val ⟨r, Nat.lt_succ_of_le hr⟩]; exact W0 _
  · rw [← Fin.sum_univ_eq_sum_range (fun r => (exactWeight k d mu a b j r : ℝ)), ← W1]
    exact Finset.sum_congr rfl fun r _ => val r
  · unfold Blossom.blossom
    rw [Wc c, ← Fin.sum_univ_eq_sum_range (fun r => ((exactWeight k d mu a b j r : ℝ) : ℂ) * c (mu - d + r))]
    exact Finset.sum_congr rfl fun r _ => by rw [val r]

/-- The quotient of the two converted numbers, rounded. -/
private lemma weight_bound (M : ArithModel) {P Q : Float64Val} {w N D : ℝ} (w0 : 0 ≤ w) (D0 : 0 < D)
    (hw : w = N / D) (w1 : w ≤ 1) (hP : P.IsFin) (hQ : Q.IsFin) (P1 : (1 - 2 * u) * N ≤ P.val)
    (P2 : P.val ≤ (1 + u) * N) (Q1 : (1 - 2 * u) * D ≤ Q.val) (Q2 : Q.val ≤ (1 + u) * D)
    (quiet : Monitor.small (P.val / Q.val) (M.div_rn P Q) = false) :
    (M.div_rn P Q).IsFin ∧ |(M.div_rn P Q).val - w| ≤ 5 * u * w ∧ ((M.div_rn P Q).val = 0 ↔ w = 0) := by
  have hu0 := u_nonneg
  have hu := u_small
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have N0 : 0 ≤ N := by
    have h : N = w * D := by rw [hw, div_mul_cancel₀ _ D0.ne']
    rw [h]; exact mul_nonneg w0 D0.le
  have c2 : 0 < 1 - 2 * u := by linarith
  have Qpos : 0 < Q.val := lt_of_lt_of_le (mul_pos c2 D0) Q1
  have P0 : 0 ≤ P.val := le_trans (mul_nonneg c2.le N0) P1
  set q := P.val / Q.val with hq
  have q0 : 0 ≤ q := div_nonneg P0 Qpos.le
  have qQ : q * Q.val = P.val := div_mul_cancel₀ _ Qpos.ne'
  have wD : w * D = N := by rw [hw, div_mul_cancel₀ _ D0.ne']
  have qlow : (1 - 2 * u) * w ≤ (1 + u) * q := by
    have h : ((1 - 2 * u) * w) * D ≤ ((1 + u) * q) * D := by
      have h1 : q * Q.val ≤ q * ((1 + u) * D) := mul_le_mul_of_nonneg_left Q2 q0
      rw [qQ] at h1
      have e1 : (1 - 2 * u) * w * D = (1 - 2 * u) * N := by rw [← wD]; ring
      have e2 : (1 + u) * q * D = q * ((1 + u) * D) := by ring
      linarith
    exact le_of_mul_le_mul_right h D0
  have qup : (1 - 2 * u) * q ≤ (1 + u) * w := by
    have h : ((1 - 2 * u) * q) * D ≤ ((1 + u) * w) * D := by
      have h1 : q * ((1 - 2 * u) * D) ≤ q * Q.val := mul_le_mul_of_nonneg_left Q1 q0
      rw [qQ] at h1
      have e1 : (1 + u) * w * D = (1 + u) * N := by rw [← wD]; ring
      have e2 : (1 - 2 * u) * q * D = q * ((1 - 2 * u) * D) := by ring
      linarith
    exact le_of_mul_le_mul_right h D0
  have q2 : q ≤ 2 := by
    have h1 : (1 + u) * w ≤ (1 + u) := mul_le_of_le_one_right one_add_u_pos.le w1
    have h2 : (1 - 2 * u) * q ≤ (1 - 2 * u) * 2 := by linarith
    exact le_of_mul_le_mul_left h2 c2
  have Qne : Q.val ≠ 0 := Qpos.ne'
  have fin : (M.div_rn P Q).IsFin := by
    obtain ⟨p, hp, ep⟩ := exists_finite_of_isFin hP
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin hQ
    have yne : y ≠ 0 := by rw [ey] at Qne; exact Qne
    have e : q = p / y := by rw [hq, ep, ey]; rfl
    rw [ep, ey, M.div_rn_fin _ _ _ _ yne, roundRNVal_isFin_iff, ← e]
    exact abs_rn_le_omegaMax M (by rw [abs_of_nonneg q0]; exact le_trans q2 two_le_omegaMax)
  have val : (M.div_rn P Q).val = M.rn q := div_rn_val M hP hQ fin
  have rel : |(M.div_rn P Q).val - q| ≤ u * q := by
    rcases eq_or_lt_of_le q0 with h | h
    · rw [val, ← h, rn_zero, sub_self, abs_zero, mul_zero]
    have big : (2 : ℝ) ^ (-1000 : ℤ) ≤ |(M.div_rn P Q).val| :=
      le_of_not_gt fun hc => h.ne' ((Monitor.small_eq_false _ _).1 quiet fin hc)
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ q := by
      refine le_of_not_gt fun hc => ?_
      have h1 : |M.rn q| ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
        abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) (by rw [abs_of_pos h]; exact hc.le)
      rw [val] at big
      exact absurd (le_trans big h1) (not_le.2 (zpow_lt_zpow_right₀ one_lt_two (by norm_num)))
    have h2 := rn_rel_err_of_ge M (x := q) (by rw [abs_of_pos h]; exact n)
    rw [val]
    rwa [abs_of_pos h] at h2
  have low : (1 - 5 * u) * w ≤ (M.div_rn P Q).val := by
    have h1 := (abs_le.1 rel).1
    have h2 : (1 - 5 * u) * (1 + u) ≤ (1 - u) * (1 - 2 * u) := pf_w1 hu0 hu
    have h3 : (1 + u) * ((1 - 5 * u) * w) ≤ (1 + u) * ((1 - u) * q) := by
      have h4 := mul_le_mul_of_nonneg_right h2 w0
      have h5 := mul_le_mul_of_nonneg_left qlow one_sub_u_nonneg
      have e1 : (1 + u) * ((1 - 5 * u) * w) = (1 - 5 * u) * (1 + u) * w := by ring
      have e2 : (1 - u) * (1 - 2 * u) * w = (1 - u) * ((1 - 2 * u) * w) := by ring
      have e3 : (1 - u) * ((1 + u) * q) = (1 + u) * ((1 - u) * q) := by ring
      linarith
    have h6 := le_of_mul_le_mul_left h3 one_add_u_pos
    have e : (1 - u) * q = q - u * q := by ring
    linarith
  have up : (M.div_rn P Q).val ≤ (1 + 5 * u) * w := by
    have h1 := (abs_le.1 rel).2
    have h2 : (1 + u) * (1 + u) ≤ (1 + 5 * u) * (1 - 2 * u) := pf_w2 hu0 hu
    have h3 : (1 - 2 * u) * ((1 + u) * q) ≤ (1 - 2 * u) * ((1 + 5 * u) * w) := by
      have h4 := mul_le_mul_of_nonneg_right h2 w0
      have h5 := mul_le_mul_of_nonneg_left qup one_add_u_pos.le
      have e1 : (1 - 2 * u) * ((1 + u) * q) = (1 + u) * ((1 - 2 * u) * q) := by ring
      have e2 : (1 + u) * ((1 + u) * w) = (1 + u) * (1 + u) * w := by ring
      have e3 : (1 + 5 * u) * (1 - 2 * u) * w = (1 - 2 * u) * ((1 + 5 * u) * w) := by ring
      linarith
    have h6 := le_of_mul_le_mul_left h3 c2
    have e : (1 + u) * q = q + u * q := by ring
    linarith
  refine ⟨fin, ?_, ?_⟩
  · rw [abs_le]
    have e1 : (1 - 5 * u) * w = w - 5 * u * w := by ring
    have e2 : (1 + 5 * u) * w = w + 5 * u * w := by ring
    exact ⟨by linarith, by linarith⟩
  · constructor
    · intro h
      rw [h] at low
      refine le_antisymm (le_of_not_gt fun hc => ?_) w0
      exact absurd low (not_le.2 (mul_pos (by linarith) hc))
    · intro h
      rw [h, mul_zero] at up low
      exact le_antisymm up low

/-- `bezier_extraction`, one cell. `w j r` is `exactWeight`. The last part gives the meaning: `p`, the polynomial of
the spline on the cell, is the average of the Bernstein coefficients `C_j = Σ_r w j r * c (mu - d + r)`. -/
theorem bezier_extraction.contract (M : ArithModel) (k : ℕ → ℚ) (nk d mu : ℕ) (a b : ℚ)
    (data : BezierData k nk d mu a b) {run : bezier_extraction.Run d} (call : run ∈ bezier_extraction M k d mu a b)
    -- page, Assumes, last item: range monitor on the quotient of line 152
    (quiet : ∀ j r, Monitor.small ((run.P j r).val / (run.Q j r).val) (run.W j r) = false) :
    (∀ j r : Fin (d + 1),
        0 ≤ (exactWeight k d mu a b j r : ℝ) ∧ (run.W j r).IsFin ∧
          |(run.W j r).val - (exactWeight k d mu a b j r : ℝ)| ≤ 5 * u * (exactWeight k d mu a b j r : ℝ) ∧
          ((run.W j r).val = 0 ↔ (exactWeight k d mu a b j r : ℝ) = 0)) ∧
      (∀ j : Fin (d + 1), ∑ r ∈ Finset.range (d + 1), (exactWeight k d mu a b j r : ℝ) = 1) ∧
      -- the second output, `f = mu - d`
      mu - d + d + 1 ≤ nk - d - 1 ∧
      -- the meaning of the weights
      ∀ (c : ℕ → ℂ) (t : ℝ),
        Blossom.poly (realKnots k) d mu c t =
            ∑ j ∈ Finset.range (d + 1), (Blossom.basis d j ((t - a) / (b - a)) : ℂ) *
              ∑ r ∈ Finset.range (d + 1), ((exactWeight k d mu a b j r : ℝ) : ℂ) * c (mu - d + r) ∧
          ((a : ℝ) ≤ t → t < b →
            ∑ i ∈ Finset.range (nk - d - 1), c i * (Blossom.bspline (realKnots k) d i t : ℂ)
              = Blossom.poly (realKnots k) d mu c t) ∧
          ((a : ℝ) ≤ t → t ≤ b → ∀ j, 0 ≤ Blossom.basis d j ((t - a) / (b - a))) ∧
          ∑ j ∈ Finset.range (d + 1), Blossom.basis d j ((t - a) / (b - a)) = 1 := by
  obtain ⟨mono, lt, ab, la, br⟩ := data.cell
  have high := data.high
  have low := data.low
  refine ⟨fun j r => ?_, fun j => (exactWeight_facts data j).2.1, by omega, fun c t => ?_⟩
  · have jd : (j : ℕ) ≤ d := Nat.le_of_lt_succ j.2
    have rd : (r : ℕ) ≤ d := Nat.le_of_lt_succ r.2
    obtain ⟨wnn, wsum, _⟩ := exactWeight_facts data j
    have w0 := wnn r rd
    have w1 : (exactWeight k d mu a b j r : ℝ) ≤ 1 := by
      rw [← wsum]
      exact Finset.single_le_sum (f := fun r => (exactWeight k d mu a b j r : ℝ))
        (fun s hs => wnn s (Nat.le_of_lt_succ (Finset.mem_range.1 hs))) (Finset.mem_range.2 r.2)
    obtain ⟨cP, cQ, cW⟩ := call j r
    have sz := data.size j jd r rd
    set w := exactWeight k d mu a b j r with hw
    have num0 : 0 ≤ w.num := Rat.num_nonneg.2 (by exact_mod_cast w0)
    have den0 : (0 : ℝ) < ((w.den : ℤ) : ℝ) := by exact_mod_cast w.den_pos
    obtain ⟨Pf, P1, P2⟩ := cP num0 sz.1
    obtain ⟨Qf, Q1, Q2⟩ := cQ (Int.natCast_nonneg _) sz.2
    have e : (w : ℝ) = (w.num : ℝ) / ((w.den : ℤ) : ℝ) := by
      rw [Rat.cast_def, Int.cast_natCast]
    have h := weight_bound M w0 den0 e w1 Pf Qf P1 P2 Q1 Q2 (by rw [← cW]; exact quiet j r)
    rw [← cW] at h
    exact ⟨w0, h⟩
  have ba : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 ab
  have te : (1 - (t - a) / (b - a)) * (a : ℝ) + (t - a) / (b - a) * b = t := by
    field_simp
    ring
  refine ⟨?_, fun h1 h2 => ?_, fun h1 h2 j => ?_, Blossom.sum_basis _ _⟩
  · have h := Blossom.poly_expand (c := c) data.low mono lt a b ((t - a) / (b - a))
    rw [te] at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ => by rw [(exactWeight_facts data j).2.2 c]
  · exact Blossom.poly_eq_spline data.low mono (by omega) ⟨le_trans la h1, lt_of_lt_of_le h2 br⟩
  · exact Blossom.basis_nonneg (div_nonneg (sub_nonneg.2 h1) ba.le)
      ((div_le_one ba).2 (by linarith))

/-- The assumptions of the contract can hold together: degree 0 on the knots 0, 1 and the cell `[0, 1]`. -/
example (M : ArithModel) :
    BezierData (fun n => if n = 0 then 0 else 1) 2 0 0 0 1 ∧
      ∃ run, run ∈ bezier_extraction M (fun n => if n = 0 then 0 else 1) 0 0 0 1 ∧
        ∀ j r, Monitor.small ((run.P j r).val / (run.Q j r).val) (run.W j r) = false := by
  have w : ∀ j r : Fin (0 + 1), exactWeight (fun n => if n = 0 then 0 else 1) 0 0 0 1 j r = 1 := by
    intro j r
    have : (r : ℕ) = 0 := by omega
    rw [this]
    rfl
  have one : M.div_rn float64One float64One = float64One := by
    change M.div_rn (.finite 1 isFloat64_one) (.finite 1 isFloat64_one) = _
    rw [M.div_rn_fin _ _ _ _ one_ne_zero, div_one, roundRNVal_eq_self M isFloat64_one]
    rfl
  have conv : float64One ∈ fmpzToDouble M 1 := by
    intro _ _
    have hu0 := u_nonneg
    refine ⟨isFin_float64One, ?_, ?_⟩ <;> rw [val_float64One, Int.cast_one] <;> linarith
  constructor
  · refine ⟨fun m n h => ?_, le_rfl, le_rfl, le_rfl, zero_lt_one, le_rfl, fun j hj r hr => ?_⟩
    · by_cases hm : m = 0
      · subst hm
        simp only [if_pos]
        split <;> norm_num
      · have hn : n ≠ 0 := by omega
        simp only [if_neg hm, if_neg hn, le_refl]
    · have e : exactWeight (fun n => if n = 0 then 0 else 1) 0 0 0 1 j r = 1 := by
        have : r = 0 := by omega
        subst this; rfl
      rw [e]
      have h : (1 : ℤ) < 2 ^ 1022 := one_lt_pow₀ one_lt_two (by norm_num)
      exact ⟨h, h⟩
  · refine ⟨⟨fun _ _ => float64One, fun _ _ => float64One, fun _ _ => float64One⟩, fun j r => ?_,
      fun j r => (Monitor.small_eq_false _ _).2 fun _ h => ?_⟩
    · rw [w j r]
      exact ⟨conv, conv, one.symm⟩
    · rw [val_float64One, abs_one] at h
      exact absurd h (not_lt.2 (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)))

end bounds.bernstein

end

section

/-!
# `bounds/bernstein.py`: `bernstein_hull` (lines 217-237)

Page: `Audit/bounds/bernstein.md`. All arrays of one call. `c` is a cell of the mesh in `t`, `n` one of the mesh in `x`,
`j` and `m` the Bernstein indices, `i` and `k` the coefficient indices in `t` and `x`.
-/

open scoped BigOperators
open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult IsMatmulComplexResult)
open arith.range_monitor_numpy (Operand _sum_of_products)
open RangeEvent (Site)

namespace bounds.bernstein

/-! ## What NumPy returns -/

/-- `abs` of a complex array, entry `a + 0i` with `a` finite: `|a|` (`Assumptions.md`, section 8, L7). Nothing else. -/
def hullModulus (z : ComplexF) : Prog Float64Val :=
  Prog.any fun f => z.1.IsFin → z.2 = float64Zero → f = z.1.abs

/-- `max` over several axes: one of the entries, not below any of them; "not a number" if one is. -/
def npMax {ι : Type} (x : ι → Float64Val) : Prog Float64Val :=
  Prog.any fun r => (∃ i, r = x i) ∧ (r = .nan ∨ ∀ i, (x i).le r)

/-- `min`, the same. -/
def npMin {ι : Type} (x : ι → Float64Val) : Prog Float64Val :=
  Prog.any fun r => (∃ i, r = x i) ∧ (r = .nan ∨ ∀ i, r.le (x i))

/-- `hypot(x, y)`. It is never negative, and it is finite only if both arguments are (`Assumptions.md`, section 8, L7:
∞ gives +∞, "not a number" never gives a finite number). For finite `x` and `y = 0` a finite result is `|x|`, up to a
relative error of `50 u` (L7 says that it is `|x|`). -/
def hypot0 (x y : Float64Val) : Prog Float64Val := Prog.any fun h =>
  NonNegOrInf h ∧ (h.IsFin → x.IsFin ∧ y.IsFin) ∧
    (x.IsFin → y.IsFin → y.val = 0 → h.IsFin → abs (h.val - |x.val|) ≤ 50 * u * |x.val|)

lemma exists_npMax {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → Float64Val) : ∃ r, r ∈ npMax x := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨r, ⟨i, hi⟩, h⟩ := Assume.torch.exists_max hn (fun i => x ((Fintype.equivFin ι).symm i))
  refine ⟨r, ⟨_, hi⟩, h.imp_right fun h k => ?_⟩
  have := h (Fintype.equivFin ι k)
  simpa using this

lemma le_neg_neg {a b : Float64Val} (h : (a.neg).le (b.neg)) : b.le a := by
  cases a <;> cases b <;> simp_all [Float64Val.neg, Float64Val.le]

lemma exists_npMin {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → Float64Val) : ∃ r, r ∈ npMin x := by
  obtain ⟨r, ⟨i, hi⟩, h⟩ := exists_npMax fun i => (x i).neg
  have nn : ∀ a : Float64Val, a.neg.neg = a := fun a => by
    cases a <;> simp [Float64Val.neg]
  refine ⟨r.neg, ⟨i, by rw [hi, nn]⟩, ?_⟩
  rcases h with h | h
  · left; rw [h]; rfl
  · right
    intro k
    apply le_neg_neg
    rw [nn]
    exact h k

lemma exists_hypot0 (x y : Float64Val) : ∃ h, h ∈ hypot0 x y := by
  by_cases hx : x.IsFin ∧ y.IsFin
  · refine ⟨x.abs, nonNegOrInf_abs _, fun _ => hx, fun _ _ _ _ => ?_⟩
    rw [val_abs, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (abs_nonneg _)
  · exact ⟨.posInf, ⟨by simp, fun h => h.elim⟩, fun h => h.elim, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩

lemma exists_dotTree : ∀ (l : List (Float64Val × Float64Val)), l ≠ [] → ∃ t : DotTree, leafPairs t = l := by
  intro l
  induction l with
  | nil => exact fun h => absurd rfl h
  | cons p l ih =>
    intro _
    by_cases hl : l = []
    · exact ⟨.prod p.1 p.2, by rw [hl]; rfl⟩
    obtain ⟨t, ht⟩ := ih hl
    exact ⟨.add (.prod p.1 p.2) t, by change [(p.1, p.2)] ++ leafPairs t = p :: l; rw [ht]; rfl⟩

lemma exists_realResult (M : ArithModel) {N : ℕ} (hN : 0 < N) (a b : Fin N → Float64Val) :
    ∃ r, IsMatmulRealResult M a b r := by
  obtain ⟨t, ht⟩ := exists_dotTree (List.ofFn fun i => (a i, b i)) (by
    rw [Ne, List.ofFn_eq_nil_iff]; omega)
  exact ⟨_, t, ht ▸ List.Perm.refl _, rfl⟩

lemma exists_complexResult (M : ArithModel) {N : ℕ} (hN : 0 < N) (a b : Fin N → ComplexF) :
    ∃ r, IsMatmulComplexResult M a b r := by
  have ne : ∀ (f g : Fin N → Float64Val × Float64Val), List.ofFn f ++ List.ofFn g ≠ [] := by
    intro f g h
    have := (List.append_eq_nil_iff.1 h).1
    rw [List.ofFn_eq_nil_iff] at this
    omega
  obtain ⟨t, ht⟩ := exists_dotTree _ (ne (fun i => ((a i).1, (b i).1)) (fun i => ((a i).2.neg, (b i).2)))
  obtain ⟨s, hs⟩ := exists_dotTree _ (ne (fun i => ((a i).1, (b i).2)) (fun i => ((a i).2, (b i).1)))
  exact ⟨(t.evalRN M, s.evalRN M), ⟨t, ht ▸ List.Perm.refl _, rfl⟩, ⟨s, hs ▸ List.Perm.refl _, rfl⟩⟩

/-! ## The function -/

/-- The cells of one direction: knots, degree, and for each cell its span (`knot_spans`) and its ends. -/
structure Axis (ncell : ℕ) where
  k : ℕ → ℚ
  nk : ℕ
  d : ℕ
  mu : Fin ncell → ℕ
  a : Fin ncell → ℚ
  b : Fin ncell → ℚ

/-- The number of coefficients, (number of knots) - degree - 1. -/
def Axis.size {ncell : ℕ} (A : Axis ncell) : ℕ := A.nk - A.d - 1

/-- `rows[cell, r] = first[cell] + r`, lines 219-222. -/
def Axis.row {ncell : ℕ} (A : Axis ncell) (c : Fin ncell) (r : ℕ) : ℕ := A.mu c - A.d + r

/-- Everything that one call of `bernstein_hull` makes. -/
structure bernstein_hull.Run {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) where
  Wt : Fin nct → bezier_extraction.Run T.d
  Wx : Fin ncx → bezier_extraction.Run X.d
  absA : ℕ → ℕ → Float64Val
  inC : Fin nct → Fin (T.d + 1) → ℕ → ComplexF
  C : Fin nct → Fin ncx → Fin (T.d + 1) → Fin (X.d + 1) → ComplexF
  inG : Fin nct → Fin (T.d + 1) → ℕ → Float64Val
  G : Fin nct → Fin ncx → Fin (T.d + 1) → Fin (X.d + 1) → Float64Val
  inH : Fin nct → Fin (T.d + 1) → ℕ → Float64Val
  H : Fin nct → Fin ncx → Fin (T.d + 1) → Fin (X.d + 1) → Float64Val
  maxB : Fin nct → Fin ncx → Float64Val
  minB : Fin nct → Fin ncx → Float64Val
  imax : Fin nct → Fin ncx → Float64Val
  imin : Fin nct → Fin ncx → Float64Val
  Gmax : Fin nct → Fin ncx → Float64Val
  Hmax : Fin nct → Fin ncx → Float64Val
  hyp : Fin nct → Fin ncx → Float64Val

/-- The number 2. -/
def float64Two : Float64Val := .finite 2 isFloat64_two

/-- `abs(coef) + err`, line 229. -/
def sizeA (M : ArithModel) (absA err : ℕ → ℕ → Float64Val) (i k : ℕ) : Float64Val := M.add_rn (absA i k) (err i k)

/-- `(real_max - real_min) / 2`, and the same for the imaginary part, line 236. -/
def halfWidth (M : ArithModel) (hi lo : Float64Val) : Float64Val := M.div_rn (M.sub_rn hi lo) float64Two

/-- `(max + min) / 2`, line 235. -/
def halfSum (M : ArithModel) (hi lo : Float64Val) : Float64Val := M.div_rn (M.add_rn hi lo) float64Two

/-- `1 + 1e-12`. -/
noncomputable def onePlus (M : ArithModel) : Float64Val := M.add_rn float64One (lit M (1 / 10 ^ 12))

/-- Line 237: `rad * (1 + 1e-12) + coefficient_error * (1 + 1e-12) + 1e-13 * size`. -/
noncomputable def hullRad (M : ArithModel) (hyp Hmax Gmax : Float64Val) : Float64Val :=
  M.add_rn (M.add_rn (M.mul_rn hyp (onePlus M)) (M.mul_rn Hmax (onePlus M))) (M.mul_rn (lit M (1 / 10 ^ 13)) Gmax)

/-- The steps of the function, one field for each. -/
structure bernstein_hull.IsRun (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (a : ℕ → ℕ → ComplexF)
    (err : ℕ → ℕ → Float64Val) (run : bernstein_hull.Run T X) : Prop where
  -- lines 219-220: `cells.extraction`
  wt : ∀ c, run.Wt c ∈ bezier_extraction M T.k T.d (T.mu c) (T.a c) (T.b c)
  wx : ∀ n, run.Wx n ∈ bezier_extraction M X.k X.d (X.mu n) (X.a n) (X.b n)
  -- line 229, `abs(coef)`
  absA : ∀ i k, run.absA i k ∈ hullModulus (a i k)
  -- line 228, `on_cells(coef)`: the weights are turned into `W + 0i`
  inC : ∀ c j l, IsMatmulComplexResult M (fun α : Fin (T.d + 1) => ((run.Wt c).W j α, float64Zero))
    (fun α => a (T.row c α) l) (run.inC c j l)
  C : ∀ c n j m, IsMatmulComplexResult M (fun β : Fin (X.d + 1) => run.inC c j (X.row n β))
    (fun β => ((run.Wx n).W m β, float64Zero)) (run.C c n j m)
  -- line 229, `on_cells(abs(coef) + err)`
  inG : ∀ c j l, IsMatmulRealResult M (fun α : Fin (T.d + 1) => (run.Wt c).W j α)
    (fun α => sizeA M run.absA err (T.row c α) l) (run.inG c j l)
  G : ∀ c n j m, IsMatmulRealResult M (fun β : Fin (X.d + 1) => run.inG c j (X.row n β))
    (fun β => (run.Wx n).W m β) (run.G c n j m)
  -- line 230, `on_cells(err)`
  inH : ∀ c j l, IsMatmulRealResult M (fun α : Fin (T.d + 1) => (run.Wt c).W j α)
    (fun α => err (T.row c α) l) (run.inH c j l)
  H : ∀ c n j m, IsMatmulRealResult M (fun β : Fin (X.d + 1) => run.inH c j (X.row n β))
    (fun β => (run.Wx n).W m β) (run.H c n j m)
  -- lines 229-234: maxima and minima over `j` and `m`
  maxB : ∀ c n, run.maxB c n ∈ npMax fun p : Fin (T.d + 1) × Fin (X.d + 1) => (run.C c n p.1 p.2).1
  minB : ∀ c n, run.minB c n ∈ npMin fun p : Fin (T.d + 1) × Fin (X.d + 1) => (run.C c n p.1 p.2).1
  imax : ∀ c n, run.imax c n ∈ npMax fun p : Fin (T.d + 1) × Fin (X.d + 1) => (run.C c n p.1 p.2).2
  imin : ∀ c n, run.imin c n ∈ npMin fun p : Fin (T.d + 1) × Fin (X.d + 1) => (run.C c n p.1 p.2).2
  Gmax : ∀ c n, run.Gmax c n ∈ npMax fun p : Fin (T.d + 1) × Fin (X.d + 1) => run.G c n p.1 p.2
  Hmax : ∀ c n, run.Hmax c n ∈ npMax fun p : Fin (T.d + 1) × Fin (X.d + 1) => run.H c n p.1 p.2
  -- line 236
  hyp : ∀ c n, run.hyp c n ∈ hypot0 (halfWidth M (run.maxB c n) (run.minB c n))
    (halfWidth M (run.imax c n) (run.imin c n))

/-- `bernstein_hull`. -/
def bernstein_hull (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (a : ℕ → ℕ → ComplexF)
    (err : ℕ → ℕ → Float64Val) : Prog (bernstein_hull.Run T X) :=
  Prog.any (bernstein_hull.IsRun M T X a err)

/-- The first output, `mid`. The real part of `1j * imag` is 0 times a number that the contract shows to be 0. -/
def bernstein_hull.mid (M : ArithModel) {nct ncx : ℕ} {T : Axis nct} {X : Axis ncx} (run : bernstein_hull.Run T X)
    (c : Fin nct) (n : Fin ncx) : ComplexF :=
  (halfSum M (run.maxB c n) (run.minB c n), halfSum M (run.imax c n) (run.imin c n))

/-- The second output, `rad`. -/
noncomputable def bernstein_hull.rad (M : ArithModel) {nct ncx : ℕ} {T : Axis nct} {X : Axis ncx}
    (run : bernstein_hull.Run T X) (c : Fin nct) (n : Fin ncx) : Float64Val :=
  hullRad M (run.hyp c n) (run.Hmax c n) (run.Gmax c n)

theorem bernstein_hull.exists_result (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx)
    (a : ℕ → ℕ → ComplexF) (err : ℕ → ℕ → Float64Val) : ∃ run, run ∈ bernstein_hull M T X a err := by
  have wt := fun c => bezier_extraction.exists_result M T.k T.d (T.mu c) (T.a c) (T.b c)
  have wx := fun n => bezier_extraction.exists_result M X.k X.d (X.mu n) (X.a n) (X.b n)
  choose Wt hWt using wt
  choose Wx hWx using wx
  have am : ∀ i k, ∃ f, f ∈ hullModulus (a i k) := fun i k => ⟨(a i k).1.abs, fun _ _ => rfl⟩
  choose absA habsA using am
  have t0 : 0 < T.d + 1 := Nat.succ_pos _
  have x0 : 0 < X.d + 1 := Nat.succ_pos _
  have h1 := fun c (j : Fin (T.d + 1)) l => exists_complexResult M t0
    (fun α : Fin (T.d + 1) => ((Wt c).W j α, float64Zero)) (fun α => a (T.row c α) l)
  choose inC hinC using h1
  have h2 := fun c n (j : Fin (T.d + 1)) (m : Fin (X.d + 1)) => exists_complexResult M x0
    (fun β : Fin (X.d + 1) => inC c j (X.row n β)) (fun β => ((Wx n).W m β, float64Zero))
  choose C hC using h2
  have h3 := fun c (j : Fin (T.d + 1)) l => exists_realResult M t0
    (fun α : Fin (T.d + 1) => (Wt c).W j α) (fun α => sizeA M absA err (T.row c α) l)
  choose inG hinG using h3
  have h4 := fun c n (j : Fin (T.d + 1)) (m : Fin (X.d + 1)) => exists_realResult M x0
    (fun β : Fin (X.d + 1) => inG c j (X.row n β)) (fun β => (Wx n).W m β)
  choose G hG using h4
  have h5 := fun c (j : Fin (T.d + 1)) l => exists_realResult M t0
    (fun α : Fin (T.d + 1) => (Wt c).W j α) (fun α => err (T.row c α) l)
  choose inH hinH using h5
  have h6 := fun c n (j : Fin (T.d + 1)) (m : Fin (X.d + 1)) => exists_realResult M x0
    (fun β : Fin (X.d + 1) => inH c j (X.row n β)) (fun β => (Wx n).W m β)
  choose H hH using h6
  have mx := fun c n => exists_npMax fun p : Fin (T.d + 1) × Fin (X.d + 1) => (C c n p.1 p.2).1
  have mn := fun c n => exists_npMin fun p : Fin (T.d + 1) × Fin (X.d + 1) => (C c n p.1 p.2).1
  have ix := fun c n => exists_npMax fun p : Fin (T.d + 1) × Fin (X.d + 1) => (C c n p.1 p.2).2
  have ih := fun c n => exists_npMin fun p : Fin (T.d + 1) × Fin (X.d + 1) => (C c n p.1 p.2).2
  have gm := fun c n => exists_npMax fun p : Fin (T.d + 1) × Fin (X.d + 1) => G c n p.1 p.2
  have hm := fun c n => exists_npMax fun p : Fin (T.d + 1) × Fin (X.d + 1) => H c n p.1 p.2
  choose maxB hmaxB using mx
  choose minB hminB using mn
  choose imax himax using ix
  choose imin himin using ih
  choose Gmax hGmax using gm
  choose Hmax hHmax using hm
  have hy := fun c n => exists_hypot0 (halfWidth M (maxB c n) (minB c n)) (halfWidth M (imax c n) (imin c n))
  choose hyp hhyp using hy
  exact ⟨⟨Wt, Wx, absA, inC, C, inG, G, inH, H, maxB, minB, imax, imin, Gmax, Hmax, hyp⟩,
    ⟨hWt, hWx, habsA, hinC, hC, hinG, hG, hinH, hH, hmaxB, hminB, himax, himin, hGmax, hHmax, hhyp⟩⟩

/-! ## What must be quiet -/

/-- A call of `einsum` with two operands in which the monitor counted nothing. -/
def QuietSum (M : ArithModel) (o₁ o₂ : Operand) : Prop :=
  ∃ (site : Site) (size : ℕ), (_sum_of_products M site "einsum" [o₁, o₂] size ()).events = 0

/-- What the monitors and NumPy's own reports guarantee when nothing was counted. `modulus` is NumPy's modulus, as the
monitor computes it. -/
structure bernstein_hull.Quiet (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (a : ℕ → ℕ → ComplexF)
    (err : ℕ → ℕ → Float64Val) (run : bernstein_hull.Run T X) (modulus : ComplexF → ℝ)
    (nonneg : ∀ z, 0 ≤ modulus z) : Prop where
  -- the quotient of line 152
  weightsT : ∀ c j r, Monitor.small (((run.Wt c).P j r).val / ((run.Wt c).Q j r).val) ((run.Wt c).W j r) = false
  weightsX : ∀ n j r, Monitor.small (((run.Wx n).P j r).val / ((run.Wx n).Q j r).val) ((run.Wx n).W j r) = false
  -- the six calls of `einsum`, lines 226 and 227 for `coef`, `abs(coef) + err` and `err`
  coef1 : QuietSum M
    (.real fun p : Fin nct × Fin (T.d + 1) × Fin (T.d + 1) => (run.Wt p.1).W p.2.1 p.2.2)
    (.complex modulus nonneg fun p : Fin nct × Fin (T.d + 1) × Fin X.size => a (T.row p.1 p.2.1) p.2.2)
  coef2 : QuietSum M
    (.complex modulus nonneg fun p : (Fin nct × Fin (T.d + 1)) × Fin ncx × Fin (X.d + 1) =>
      run.inC p.1.1 p.1.2 (X.row p.2.1 p.2.2))
    (.real fun p : Fin ncx × Fin (X.d + 1) × Fin (X.d + 1) => (run.Wx p.1).W p.2.1 p.2.2)
  size1 : QuietSum M
    (.real fun p : Fin nct × Fin (T.d + 1) × Fin (T.d + 1) => (run.Wt p.1).W p.2.1 p.2.2)
    (.real fun p : Fin nct × Fin (T.d + 1) × Fin X.size => sizeA M run.absA err (T.row p.1 p.2.1) p.2.2)
  size2 : QuietSum M
    (.real fun p : (Fin nct × Fin (T.d + 1)) × Fin ncx × Fin (X.d + 1) => run.inG p.1.1 p.1.2 (X.row p.2.1 p.2.2))
    (.real fun p : Fin ncx × Fin (X.d + 1) × Fin (X.d + 1) => (run.Wx p.1).W p.2.1 p.2.2)
  err1 : QuietSum M
    (.real fun p : Fin nct × Fin (T.d + 1) × Fin (T.d + 1) => (run.Wt p.1).W p.2.1 p.2.2)
    (.real fun p : Fin nct × Fin (T.d + 1) × Fin X.size => err (T.row p.1 p.2.1) p.2.2)
  err2 : QuietSum M
    (.real fun p : (Fin nct × Fin (T.d + 1)) × Fin ncx × Fin (X.d + 1) => run.inH p.1.1 p.1.2 (X.row p.2.1 p.2.2))
    (.real fun p : Fin ncx × Fin (X.d + 1) × Fin (X.d + 1) => (run.Wx p.1).W p.2.1 p.2.2)
  -- an overflow of `real_max - real_min` is reported by NumPy
  difference : ∀ c n, (run.maxB c n).IsFin → (run.minB c n).IsFin → (M.sub_rn (run.maxB c n) (run.minB c n)).IsFin
  -- an overflow of `real_max + real_min` is reported by NumPy
  sum : ∀ c n, (run.maxB c n).IsFin → (run.minB c n).IsFin → (M.add_rn (run.maxB c n) (run.minB c n)).IsFin
  -- the product `1e-13 * size`, line 237
  size_term : ∀ c n, Monitor.small ((lit M (1 / 10 ^ 13)).val * (run.Gmax c n).val)
    (M.mul_rn (lit M (1 / 10 ^ 13)) (run.Gmax c n)) = false

/-! ## The two sums of products -/

private lemma quiet_real {M : ArithModel} {ι κ : Type} [Fintype ι] [Fintype κ] {A : ι → Float64Val}
    {B : κ → Float64Val} (q : QuietSum M (.real A) (.real B)) :
    (∀ i, (A i).IsFin) ∧ (∀ k, (B k).IsFin) ∧
      ∀ (N : ℕ) (ia : Fin N → ι) (ib : Fin N → κ) (r : Float64Val),
        IsMatmulRealResult M (A ∘ ia) (B ∘ ib) r → r.IsFin →
          |r.val - ∑ s, (A (ia s)).val * (B (ib s)).val| ≤
            ((1 + u) ^ N - 1) * ∑ s, |(A (ia s)).val * (B (ib s)).val| := by
  obtain ⟨site, size, ev⟩ := q
  obtain ⟨_, _, _, h⟩ := arith.range_monitor_numpy._sum_of_products.contract M site "einsum"
    [.real A, .real B] size ()
  obtain ⟨fin, _, real, _⟩ := h ev
  refine ⟨fun i => ?_, fun k => ?_, fun N ia ib r hr hf => ?_⟩
  · exact fin (.real A) (List.mem_cons_self ..) i
  · exact fin (.real B) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) k
  · exact real ι κ A B rfl N ia ib r hr hf

private lemma quiet_complex {M : ArithModel} {o₁ o₂ : Operand} (f₁ : o₁.floating = true) (f₂ : o₂.floating = true)
    (q : QuietSum M o₁ o₂) :
    (∀ i, o₁.finite i) ∧ (∀ i, o₂.finite i) ∧
      ∀ (A : o₁.Index → ComplexF) (B : o₂.Index → ComplexF), o₁.ReadsAs A → o₂.ReadsAs B →
      ∀ (N : ℕ) (ia : Fin N → o₁.Index) (ib : Fin N → o₂.Index) (r : ComplexF),
        IsMatmulComplexResult M (A ∘ ia) (B ∘ ib) r →
          (r.1.IsFin → |r.1.val - ∑ s, (A (ia s)).1.val * (B (ib s)).1.val| ≤
              ((1 + u) ^ N - 1) * ∑ s, |(A (ia s)).1.val * (B (ib s)).1.val|) ∧
          r.2.IsFin ∧ r.2.val = 0 := by
  obtain ⟨site, size, ev⟩ := q
  obtain ⟨_, _, _, h⟩ := arith.range_monitor_numpy._sum_of_products.contract M site "einsum" [o₁, o₂] size ()
  obtain ⟨fin, _, _, cplx⟩ := h ev
  have e : [o₁, o₂].filter (·.floating) = [o₁, o₂] := by simp [f₁, f₂]
  rw [e] at fin
  refine ⟨fun i => ?_, fun k => ?_, fun A B hA hB N ia ib r hr => ?_⟩
  · exact fin o₁ (List.mem_cons_self ..) i
  · exact fin o₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) k
  · exact cplx o₁ o₂ e A B hA hB N ia ib r hr

private lemma pow_u {n : ℕ} (hn : n ≤ 40) : (1 + u) ^ n ≤ 1 + (n + 1) * u := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have key : ∀ m : ℕ, m ≤ 40 → (1 + u) ^ m ≤ 1 + m * u + (m : ℝ) ^ 2 * u ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have h := mul_le_mul_of_nonneg_right (ih (by omega)) one_add_u_pos.le
      rw [← pow_succ] at h
      refine le_trans h ?_
      have m40 : (m : ℝ) ≤ 40 := by exact_mod_cast (show m ≤ 40 by omega)
      have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have h1 : (m : ℝ) ^ 2 * u ≤ 1 := by
        have h2 : (m : ℝ) ^ 2 ≤ 40 ^ 2 := pow_le_pow_left₀ m0 m40 2
        exact le_trans (mul_le_mul h2 hu hu0 (by norm_num)) (by norm_num)
      have h3 : (m : ℝ) ^ 2 * u * u ^ 2 ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have h4 : 0 ≤ (m : ℝ) * u ^ 2 := mul_nonneg m0 (sq_nonneg _)
      push_cast
      have e1 : (1 + (m : ℝ) * u + (m : ℝ) ^ 2 * u ^ 2) * (1 + u)
          = 1 + ((m : ℝ) + 1) * u + (m : ℝ) * u ^ 2 + (m : ℝ) ^ 2 * u ^ 2 + (m : ℝ) ^ 2 * u * u ^ 2 := by ring
      have e2 : 1 + ((m : ℝ) + 1) * u + ((m : ℝ) + 1) ^ 2 * u ^ 2
          = 1 + ((m : ℝ) + 1) * u + (m : ℝ) ^ 2 * u ^ 2 + 2 * ((m : ℝ) * u ^ 2) + 1 * u ^ 2 := by ring
      linarith
  refine le_trans (key n hn) ?_
  have n40 : (n : ℝ) ≤ 40 := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : (n : ℝ) ^ 2 * u ≤ 1 := by
    have h2 : (n : ℝ) ^ 2 ≤ 40 ^ 2 := pow_le_pow_left₀ n0 n40 2
    exact le_trans (mul_le_mul h2 hu hu0 (by norm_num)) (by norm_num)
  have h3 : (n : ℝ) ^ 2 * u * u ≤ 1 * u := mul_le_mul_of_nonneg_right h1 hu0
  have e : (n : ℝ) ^ 2 * u ^ 2 = (n : ℝ) ^ 2 * u * u := by ring
  have e2 : ((n : ℝ) + 1) * u = n * u + 1 * u := by ring
  linarith

/-- Two sums of products one after the other, each with the relative error `γ`, with weights of relative error `5 u`. -/
private lemma nested {p q : ℕ} (w W : Fin p → ℝ) (w' W' : Fin q → ℝ) (x : Fin p → Fin q → ℝ) (I : Fin q → ℝ)
    (O γ : ℝ) (γ0 : 0 ≤ γ) (w0 : ∀ α, 0 ≤ w α) (w0' : ∀ β, 0 ≤ w' β) (hW : ∀ α, |W α - w α| ≤ 5 * u * w α)
    (hW' : ∀ β, |W' β - w' β| ≤ 5 * u * w' β)
    (h1 : ∀ β, |I β - ∑ α, W α * x α β| ≤ γ * ∑ α, |W α * x α β|)
    (h2 : |O - ∑ β, I β * W' β| ≤ γ * ∑ β, |I β * W' β|) :
    |O - ∑ α, ∑ β, w α * w' β * x α β| ≤
      ((1 + γ) ^ 2 * (1 + 5 * u) ^ 2 - 1) * ∑ α, ∑ β, w α * w' β * |x α β| := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have Wb : ∀ {r : ℕ} (w W : Fin r → ℝ), (∀ α, 0 ≤ w α) → (∀ α, |W α - w α| ≤ 5 * u * w α) →
      ∀ α, 0 ≤ W α ∧ W α ≤ (1 + 5 * u) * w α := by
    intro r w W w0 hW α
    have h := abs_le.1 (hW α)
    have h5 : 5 * u * w α ≤ 1 * w α := mul_le_mul_of_nonneg_right (by linarith) (w0 α)
    have e : (1 + 5 * u) * w α = w α + 5 * u * w α := by ring
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have B := Wb w W w0 hW
  have B' := Wb w' W' w0' hW'
  set V := ∑ α, ∑ β, w α * w' β * |x α β| with hV
  set SW := ∑ α, ∑ β, W α * W' β * |x α β| with hSW
  set J : Fin q → ℝ := fun β => ∑ α, W α * x α β with hJ
  set Qs : Fin q → ℝ := fun β => ∑ α, W α * |x α β| with hQs
  have Q0 : ∀ β, 0 ≤ Qs β := fun β => Finset.sum_nonneg fun α _ => mul_nonneg (B α).1 (abs_nonneg _)
  have absW : ∀ β, ∑ α, |W α * x α β| = Qs β := fun β =>
    Finset.sum_congr rfl fun α _ => by rw [abs_mul, abs_of_nonneg (B α).1]
  have IJ : ∀ β, |I β - J β| ≤ γ * Qs β := fun β => by rw [← absW]; exact h1 β
  have JQ : ∀ β, |J β| ≤ Qs β := fun β => by
    rw [← absW]; exact Finset.abs_sum_le_sum_abs _ _
  have IQ : ∀ β, |I β| ≤ (1 + γ) * Qs β := fun β => by
    have h := abs_sub_abs_le_abs_sub (I β) (J β)
    have e : (1 + γ) * Qs β = Qs β + γ * Qs β := by ring
    linarith [IJ β, JQ β]
  have SWQ : ∑ β, Qs β * W' β = SW := by
    rw [hSW, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hQs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by ring
  have s1 : |O - ∑ β, I β * W' β| ≤ γ * (1 + γ) * SW := by
    refine h2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ γ0
    rw [← SWQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    rw [abs_mul, abs_of_nonneg (B' β).1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (IQ β) (B' β).1
  have s2 : |∑ β, I β * W' β - ∑ β, J β * W' β| ≤ γ * SW := by
    rw [← Finset.sum_sub_distrib, ← SWQ, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (B' β).1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (IJ β) (B' β).1
  have JW : ∑ β, J β * W' β = ∑ α, ∑ β, W α * W' β * x α β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hJ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by ring
  have ww : ∀ α β, |W α * W' β - w α * w' β| ≤ ((1 + 5 * u) ^ 2 - 1) * (w α * w' β) ∧
      W α * W' β ≤ (1 + 5 * u) ^ 2 * (w α * w' β) := by
    intro α β
    have up : W α * W' β ≤ (1 + 5 * u) ^ 2 * (w α * w' β) := by
      have h := mul_le_mul (B α).2 (B' β).2 (B' β).1 (mul_nonneg (by linarith) (w0 α))
      exact h.trans (le_of_eq (by ring))
    refine ⟨?_, up⟩
    have lowa : (1 - 5 * u) * w α ≤ W α := by
      have h := (abs_le.1 (hW α)).1
      have e : (1 - 5 * u) * w α = w α - 5 * u * w α := by ring
      linarith
    have lowb : (1 - 5 * u) * w' β ≤ W' β := by
      have h := (abs_le.1 (hW' β)).1
      have e : (1 - 5 * u) * w' β = w' β - 5 * u * w' β := by ring
      linarith
    have low : (1 - 5 * u) ^ 2 * (w α * w' β) ≤ W α * W' β := by
      have h := mul_le_mul lowa lowb (mul_nonneg (by linarith) (w0' β)) (B α).1
      exact le_trans (le_of_eq (by ring)) h
    have P0 : 0 ≤ w α * w' β := mul_nonneg (w0 α) (w0' β)
    rw [abs_le]
    have e1 : (1 - 5 * u) ^ 2 * (w α * w' β)
        = w α * w' β - 10 * u * (w α * w' β) + 25 * u ^ 2 * (w α * w' β) := by ring
    have e2 : (1 + 5 * u) ^ 2 * (w α * w' β)
        = w α * w' β + 10 * u * (w α * w' β) + 25 * u ^ 2 * (w α * w' β) := by ring
    have e3 : ((1 + 5 * u) ^ 2 - 1) * (w α * w' β)
        = 10 * u * (w α * w' β) + 25 * u ^ 2 * (w α * w' β) := by ring
    have p2 : 0 ≤ 25 * u ^ 2 * (w α * w' β) := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) P0
    exact ⟨by linarith, by linarith⟩
  have s3 : |∑ β, J β * W' β - ∑ α, ∑ β, w α * w' β * x α β| ≤ ((1 + 5 * u) ^ 2 - 1) * V := by
    rw [JW, ← Finset.sum_sub_distrib, hV, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    rw [← sub_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ww α β).1 (abs_nonneg _)
  have SWV : SW ≤ (1 + 5 * u) ^ 2 * V := by
    rw [hSW, hV, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    exact le_trans (mul_le_mul_of_nonneg_right (ww α β).2 (abs_nonneg _)) (le_of_eq (by ring))
  have tri : |O - ∑ α, ∑ β, w α * w' β * x α β| ≤ |O - ∑ β, I β * W' β|
      + |∑ β, I β * W' β - ∑ β, J β * W' β| + |∑ β, J β * W' β - ∑ α, ∑ β, w α * w' β * x α β| := by
    refine le_trans (abs_sub_le _ (∑ β, J β * W' β) _) (add_le_add ?_ le_rfl)
    exact abs_sub_le _ _ _
  have k0 : 0 ≤ γ * (1 + γ) + γ := add_nonneg (mul_nonneg γ0 (by linarith)) γ0
  have h4 := mul_le_mul_of_nonneg_left SWV k0
  have e : ((1 + γ) ^ 2 * (1 + 5 * u) ^ 2 - 1) * V
      = (γ * (1 + γ) + γ) * ((1 + 5 * u) ^ 2 * V) + ((1 + 5 * u) ^ 2 - 1) * V := by ring
  have e' : (γ * (1 + γ) + γ) * SW = γ * (1 + γ) * SW + γ * SW := by ring
  linarith

/-- With at most 13 terms in each sum: relative error `37 u`. -/
private lemma nested37 {p q : ℕ} (hp : p ≤ 13) (hq : q ≤ 13) (w W : Fin p → ℝ) (w' W' : Fin q → ℝ)
    (x : Fin p → Fin q → ℝ) (I : Fin q → ℝ) (O : ℝ) (w0 : ∀ α, 0 ≤ w α) (w0' : ∀ β, 0 ≤ w' β)
    (hW : ∀ α, |W α - w α| ≤ 5 * u * w α) (hW' : ∀ β, |W' β - w' β| ≤ 5 * u * w' β)
    (h1 : ∀ β, |I β - ∑ α, W α * x α β| ≤ ((1 + u) ^ p - 1) * ∑ α, |W α * x α β|)
    (h2 : |O - ∑ β, I β * W' β| ≤ ((1 + u) ^ q - 1) * ∑ β, |I β * W' β|) :
    |O - ∑ α, ∑ β, w α * w' β * x α β| ≤ 37 * u * ∑ α, ∑ β, w α * w' β * |x α β| := by
  have hu0 := u_nonneg
  have up : ∀ n m : ℕ, n ≤ m → (1 + u) ^ n ≤ (1 + u) ^ m := fun n m h => pow_le_pow_right₀ one_le_one_add_u h
  set γ := (1 + u) ^ 13 - 1 with hγ
  have γ0 : 0 ≤ γ := sub_nonneg.2 (one_le_pow₀ one_le_one_add_u)
  have h := nested w W w' W' x I O γ γ0 w0 w0' hW hW'
    (fun β => (h1 β).trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (up _ _ hp) 1)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    (h2.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (up _ _ hq) 1)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ =>
    mul_nonneg (mul_nonneg (w0 α) (w0' β)) (abs_nonneg _)))
  have h5 : 1 + 5 * u ≤ (1 + u) ^ 5 := by
    have h := one_add_mul_le_pow (a := u) (by linarith) 5
    exact_mod_cast h
  have e1 : 1 + γ = (1 + u) ^ 13 := by rw [hγ]; ring
  have h6 : (1 + γ) ^ 2 * (1 + 5 * u) ^ 2 ≤ (1 + u) ^ 36 := by
    rw [e1, show (36 : ℕ) = 13 * 2 + 5 * 2 from rfl, pow_add, pow_mul, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h5 2) (sq_nonneg _)
  have h7 := pow_u (n := 36) (by norm_num)
  norm_num only at h7 h6 ⊢
  linarith

/-! ## The contract -/

/-- A tree of sums of products of numbers `≥ 0` gives a number `≥ 0`. -/
private lemma tree_nonneg (M : ArithModel) : ∀ t : DotTree,
    (∀ p ∈ leafPairs t, NonNegOrInf p.1 ∧ NonNegOrInf p.2) → NonNegOrInf (t.evalRN M) := by
  intro t
  induction t with
  | prod a b =>
    intro h
    have h' := h (a, b) (List.mem_singleton_self _)
    exact nonNegOrInf_mul_rn M h'.1 h'.2
  | add t s iht ihs =>
    intro h
    exact nonNegOrInf_add_rn M (iht fun p hp => h p (List.mem_append_left _ hp))
      (ihs fun p hp => h p (List.mem_append_right _ hp))
  | fma a b t ih =>
    intro h
    have h' := h (a, b) (List.mem_cons_self ..)
    exact nonNegOrInf_fma_rn M h'.1 h'.2 (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

private lemma real_nonneg (M : ArithModel) {N : ℕ} {a b : Fin N → Float64Val} {r : Float64Val}
    (h : IsMatmulRealResult M a b r) (ha : ∀ i, NonNegOrInf (a i)) (hb : ∀ i, NonNegOrInf (b i)) :
    NonNegOrInf r := by
  obtain ⟨t, perm, rfl⟩ := h
  refine tree_nonneg M t fun p hp => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hp)
  exact ⟨ha i, hb i⟩

/-- A maximum that is finite bounds the finite entries and is one of them. -/
private lemma npMax_le {ι : Type} {x : ι → Float64Val} {r : Float64Val} (h : r ∈ npMax x) (hf : r.IsFin) (i : ι) :
    x i = .negInf ∨ ((x i).IsFin ∧ (x i).val ≤ r.val) := by
  rcases h.2 with h2 | h2
  · rw [h2] at hf; exact hf.elim
  have hi := h2 i
  obtain ⟨y, hy, e⟩ := exists_finite_of_isFin hf
  rw [e] at hi ⊢
  revert hi
  cases hx : x i with
  | finite v hv => exact fun h => Or.inr ⟨trivial, h⟩
  | posInf => exact fun h => h.elim
  | negInf => exact fun _ => Or.inl rfl
  | nan => exact fun h => h.elim

private lemma npMin_le {ι : Type} {x : ι → Float64Val} {r : Float64Val} (h : r ∈ npMin x) (hf : r.IsFin) (i : ι) :
    x i = .posInf ∨ ((x i).IsFin ∧ r.val ≤ (x i).val) := by
  rcases h.2 with h2 | h2
  · rw [h2] at hf; exact hf.elim
  have hi := h2 i
  obtain ⟨y, hy, e⟩ := exists_finite_of_isFin hf
  rw [e] at hi ⊢
  revert hi
  cases hx : x i with
  | finite v hv => exact fun h => Or.inr ⟨trivial, h⟩
  | posInf => exact fun _ => Or.inl rfl
  | negInf => exact fun h => h.elim
  | nan => exact fun h => h.elim

private lemma add_rn_le (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin) (h0 : 0 ≤ a.val + b.val) :
    (M.add_rn a b).val ≤ (1 + u) * (a.val + b.val) := by
  have hab := add_rn_isFin_args M h
  rw [add_rn_val M h]
  exact rn_add_le M (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2) h0

/-! ### The rounding of lines 235-237, on real numbers -/

private lemma lit13_facts (M : ArithModel) :
    0 < (lit M (1 / 10 ^ 13)).val ∧ (lit M (1 / 10 ^ 13)).val ≤ 901 * u ∧
      900 * u ≤ (1 - u) * (lit M (1 / 10 ^ 13)).val * (1 - 39 * u) := by
  have hu0 := u_nonneg
  have hu6 : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have lit13 := lit_normal M (x := 1 / 10 ^ 13) (by norm_num)
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)) (by norm_num))
  refine ⟨lt_of_lt_of_le (mul_pos one_sub_u_pos (by positivity)) lit13.2.1, ?_, ?_⟩
  · refine lit13.2.2.trans ?_
    have h2 : (1 : ℝ) / 10 ^ 13 ≤ 9008 / 10 * u := by unfold u; norm_num
    refine le_trans (mul_le_mul_of_nonneg_left h2 one_add_u_pos.le) ?_
    have h3 : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu6 hu0
    have e : (1 + u) * (9008 / 10 * u) = 9008 / 10 * u + 9008 / 10 * (u * u) := by ring
    linarith
  · have h1 : (1 - u) * (1 / 10 ^ 13) ≤ (lit M (1 / 10 ^ 13)).val := lit13.2.1
    have h2 : (9005 : ℝ) / 10 * u ≤ 1 / 10 ^ 13 := by unfold u; norm_num
    have h3 : 900 * u ≤ (1 - u) * ((1 - u) * (9005 / 10 * u)) * (1 - 39 * u) := by
      have h5 : 1 - 41 * u ≤ (1 - u) * (1 - u) * (1 - 39 * u) := by
        have h6 : 0 ≤ u * u := mul_nonneg hu0 hu0
        have h7 : u * u * u ≤ u * u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu6 h6
        have e : (1 - u) * (1 - u) * (1 - 39 * u) = 1 - 41 * u + 79 * (u * u) - 39 * (u * u * u) := by ring
        linarith
      have h8 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 9005 / 10 * u by positivity)
      have h9 : 900 * u ≤ 9005 / 10 * u * (1 - 41 * u) := by
        have h10 : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu6 hu0
        have e : 9005 / 10 * u * (1 - 41 * u) = 9005 / 10 * u - 369205 / 10 * (u * u) := by ring
        linarith
      refine le_trans h9 (le_trans h8 (le_of_eq (by ring)))
    refine le_trans h3 ?_
    have p : 0 ≤ 1 - 39 * u := by linarith
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg) p
    exact le_trans (mul_le_mul_of_nonneg_left h2 one_sub_u_nonneg) h1

private lemma mid_bound (M : ArithModel) {mx mn S : ℝ} (fmx : IsFloat64 mx) (fmn : IsFloat64 mn) (S0 : 0 ≤ S)
    (bmx : |mx| ≤ (1 + 37 * u) * S) (bmn : |mn| ≤ (1 + 37 * u) * S) (ηS : etaMin ≤ u * S / 1000) :
    |M.rn (M.rn (mx + mn) / 2) - (mx + mn) / 2| ≤ 4 * u * S := by
  have hu0 := u_nonneg
  have hu6 : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have uS0 : 0 ≤ u * S := mul_nonneg hu0 S0
  have uuS : u * (u * S) ≤ 1 / 1000000 * (u * S) := mul_le_mul_of_nonneg_right hu6 uS0
  have msum : |M.rn (mx + mn) - (mx + mn)| ≤ u * |mx + mn| := rn_add_err M fmx.1 fmn.1
  have sumb : |mx + mn| ≤ 2 * ((1 + 37 * u) * S) := by
    have := abs_add_le mx mn
    linarith
  have sume : |M.rn (mx + mn) - (mx + mn)| ≤ 2 * (u * S) + 74 * (u * (u * S)) := by
    have h := mul_le_mul_of_nonneg_left sumb hu0
    exact msum.trans (le_trans h (le_of_eq (by ring)))
  have h1 := abs_rn_sub_le M (M.rn (mx + mn) / 2)
  have h2 : |M.rn (mx + mn) / 2| ≤ (1 + u) * ((1 + 37 * u) * S) := by
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    have h3 := abs_sub_abs_le_abs_sub (M.rn (mx + mn)) (mx + mn)
    have h4 := mul_le_mul_of_nonneg_left sumb hu0
    have e : (1 + u) * ((1 + 37 * u) * S) * 2 = 2 * ((1 + 37 * u) * S) + u * (2 * ((1 + 37 * u) * S)) := by ring
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 hu0
  have e : u * ((1 + u) * ((1 + 37 * u) * S)) = u * S + 38 * (u * (u * S)) + 37 * (u * (u * (u * S))) := by ring
  have uuuS : u * (u * (u * S)) ≤ 1 / 1000000 * (u * (u * S)) :=
    mul_le_mul_of_nonneg_right hu6 (mul_nonneg hu0 uS0)
  have h6 : |(M.rn (mx + mn) / 2) - (mx + mn) / 2| ≤ u * S + 37 * (u * (u * S)) := by
    rw [← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
    linarith
  have tri := abs_sub_le (M.rn (M.rn (mx + mn) / 2)) (M.rn (mx + mn) / 2) ((mx + mn) / 2)
  have e4 : 4 * u * S = 4 * (u * S) := by ring
  linarith

private lemma half_bound (M : ArithModel) {mx mn : ℝ} (fmx : IsFloat64 mx) (fmn : IsFloat64 mn) (le : mn ≤ mx) :
    0 ≤ M.rn (M.rn (mx - mn) / 2) ∧
      (1 - u) * ((1 - u) * (mx - mn) / 2) - etaMin / 2 ≤ M.rn (M.rn (mx - mn) / 2) ∧
      M.rn (M.rn (mx - mn) / 2) ≤ (1 + u) * ((1 + u) * (mx - mn) / 2) + etaMin / 2 := by
  set D := mx - mn with hD
  have D0 : 0 ≤ D := sub_nonneg.2 le
  have derr : |M.rn D - D| ≤ u * D := by
    have h := rn_add_err M fmx.1 (isFloat64Unbounded_neg fmn.1)
    rw [← sub_eq_add_neg, ← hD, abs_of_nonneg D0] at h
    exact h
  have rD0 : 0 ≤ M.rn D := rn_nonneg M D0
  refine ⟨rn_nonneg M (by linarith), ?_, ?_⟩
  · have h1 := rn_ge M (x := M.rn D / 2) (by linarith)
    refine le_trans ?_ h1
    have h2 : (1 - u) * D ≤ M.rn D := by
      have := (abs_le.1 derr).1
      linarith
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith) one_sub_u_nonneg) _
  · have h1 := rn_le M (x := M.rn D / 2) (by linarith)
    refine le_trans h1 ?_
    have h2 : M.rn D ≤ (1 + u) * D := by
      have := (abs_le.1 derr).2
      linarith
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) one_add_u_pos.le) le_rfl

private lemma pf_hyp {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 1000000) :
    1 + 8900 * v ≤ (1 - v) * ((1 - 50 * v) * (1 + 9000 * v)) ∧ (1 - v) * ((1 - 50 * v) * (1 + 9000 * v)) ≤ 2 ∧
      1 ≤ (1 + 8900 * v) * (1 - 2 * v) ∧ 1 ≤ (1 - v) * ((1 - 37 * v) * (1 + 9000 * v)) := by
  have h2 : v * v ≤ v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h0
  have h3 : 0 ≤ v * v := mul_nonneg h0 h0
  have h4 : v * v * v ≤ v * v * (1 / 1000000) := mul_le_mul_of_nonneg_left h1 h3
  have h5 : 0 ≤ v * v * v := mul_nonneg h3 h0
  have e1 : (1 - v) * ((1 - 50 * v) * (1 + 9000 * v))
      = 1 + 8949 * v - 458950 * (v * v) + 450000 * (v * v * v) := by ring
  have e2 : (1 + 8900 * v) * (1 - 2 * v) = 1 + 8898 * v - 17800 * (v * v) := by ring
  have e3 : (1 - v) * ((1 - 37 * v) * (1 + 9000 * v))
      = 1 + 8962 * v - 341963 * (v * v) + 333000 * (v * v * v) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma t1_low (M : ArithModel) {h hyp cv D : ℝ} (D0 : 0 ≤ D) (h0 : 0 ≤ h) (hyp0 : 0 ≤ hyp)
    (hlow : (1 - u) * ((1 - u) * D / 2) - etaMin / 2 ≤ h) (hyplow : (1 - 50 * u) * h ≤ hyp) (c1 : 1 + 9000 * u ≤ cv) :
    D / 2 - 2 * etaMin ≤ M.rn (hyp * cv) := by
  have hu0 := u_nonneg
  have hu6 : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have η0 := etaMin_nonneg
  have c0 : 0 ≤ cv := le_trans (by linarith) c1
  obtain ⟨K1, K2, K3, _⟩ := pf_hyp hu0 hu6
  have h1 := rn_ge M (x := hyp * cv) (mul_nonneg hyp0 c0)
  have h2 : (1 - 50 * u) * h * (1 + 9000 * u) ≤ hyp * cv := mul_le_mul hyplow c1 (by positivity) hyp0
  have h3 := mul_le_mul_of_nonneg_left h2 one_sub_u_nonneg
  set K := (1 - u) * ((1 - 50 * u) * (1 + 9000 * u)) with hK
  have K0 : 0 ≤ K := le_trans (by linarith) K1
  have h4 : K * h ≤ (1 - u) * (hyp * cv) := by
    refine le_trans (le_of_eq ?_) h3
    rw [hK]; ring
  have h7 := mul_le_mul_of_nonneg_left hlow K0
  have h8 : D / 2 ≤ K * ((1 - u) * ((1 - u) * D / 2)) := by
    have h9 : 1 ≤ K * ((1 - u) * (1 - u)) := by
      have h10 : 1 - 2 * u ≤ (1 - u) * (1 - u) := pf_sq hu0 hu6
      have h11 := mul_le_mul K1 h10 (by linarith) K0
      exact le_trans K3 h11
    have h12 := mul_le_mul_of_nonneg_right h9 (show (0 : ℝ) ≤ D / 2 by linarith)
    refine le_trans (le_of_eq (one_mul _).symm) (le_trans h12 (le_of_eq (by ring)))
  have h13 : K * (etaMin / 2) ≤ 2 * (etaMin / 2) := mul_le_mul_of_nonneg_right K2 (by linarith)
  have e : K * ((1 - u) * ((1 - u) * D / 2) - etaMin / 2)
      = K * ((1 - u) * ((1 - u) * D / 2)) - K * (etaMin / 2) := by ring
  linarith

private lemma t2_low (M : ArithModel) {H Q cv : ℝ} (Q0 : 0 ≤ Q) (H0 : 0 ≤ H) (Hlow : (1 - 37 * u) * Q ≤ H)
    (c1 : 1 + 9000 * u ≤ cv) : Q - etaMin ≤ M.rn (H * cv) := by
  have hu0 := u_nonneg
  have hu6 : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have η0 := etaMin_nonneg
  have c0 : 0 ≤ cv := le_trans (by linarith) c1
  have h1 := rn_ge M (x := H * cv) (mul_nonneg H0 c0)
  have h2 : (1 - 37 * u) * Q * (1 + 9000 * u) ≤ H * cv := mul_le_mul Hlow c1 (by positivity) H0
  have h3 := mul_le_mul_of_nonneg_left h2 one_sub_u_nonneg
  have h7 := mul_le_mul_of_nonneg_right (pf_hyp hu0 hu6).2.2.2 Q0
  have e : (1 - u) * ((1 - 37 * u) * (1 + 9000 * u)) * Q = (1 - u) * ((1 - 37 * u) * Q * (1 + 9000 * u)) := by
    ring
  linarith

private lemma t3_low (M : ArithModel) {l G S : ℝ} (S0 : 0 ≤ S) (l0 : 0 ≤ l) (G0 : 0 ≤ G)
    (Glow : (1 - 38 * u) * S ≤ G) (l13 : 900 * u ≤ (1 - u) * l * (1 - 39 * u)) :
    900 * u * S - etaMin ≤ M.rn (l * G) := by
  have hu0 := u_nonneg
  have η0 := etaMin_nonneg
  have h1 := rn_ge M (x := l * G) (mul_nonneg l0 G0)
  have h2 : l * ((1 - 39 * u) * S) ≤ l * G :=
    mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right (by linarith) S0) Glow) l0
  have h3 := mul_le_mul_of_nonneg_left h2 one_sub_u_nonneg
  have h4 := mul_le_mul_of_nonneg_right l13 S0
  have e : (1 - u) * l * (1 - 39 * u) * S = (1 - u) * (l * ((1 - 39 * u) * S)) := by ring
  linarith

private lemma top_term (M : ArithModel) {z cv S : ℝ} (S0 : 0 ≤ S) (z0 : 0 ≤ z) (zb : z ≤ (1 + 91 * u) * S)
    (c0 : 0 ≤ cv) (c2 : cv ≤ 1 + 9020 * u) (ηS : etaMin ≤ u * S / 1000) : M.rn (z * cv) ≤ (1 + 9200 * u) * S := by
  have hu0 := u_nonneg
  have hu6 : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have uS0 : 0 ≤ u * S := mul_nonneg hu0 S0
  have uuS : u * (u * S) ≤ 1 / 1000000 * (u * S) := mul_le_mul_of_nonneg_right hu6 uS0
  have h1 := rn_le M (x := z * cv) (mul_nonneg z0 c0)
  have h2 : z * cv ≤ (1 + 91 * u) * S * (1 + 9020 * u) := mul_le_mul zb c2 c0 (mul_nonneg (by positivity) S0)
  have h3 := mul_le_mul_of_nonneg_left h2 one_add_u_pos.le
  have e : (1 + u) * ((1 + 91 * u) * S * (1 + 9020 * u))
      = (1 + 9112 * u) * S + 829931 * (u * (u * S)) + 820820 * (u * (u * (u * S))) := by ring
  have uuuS : u * (u * (u * S)) ≤ 1 / 1000000 * (u * (u * S)) :=
    mul_le_mul_of_nonneg_right hu6 (mul_nonneg hu0 uS0)
  have e2 : (1 + 9200 * u) * S = (1 + 9112 * u) * S + 88 * (u * S) := by ring
  linarith

private lemma sum_low {t1 t2 t3 R D Q S : ℝ} (t10 : 0 ≤ t1) (t20 : 0 ≤ t2) (t30 : 0 ≤ t3) (D0 : 0 ≤ D)
    (Q0 : 0 ≤ Q) (S0 : 0 ≤ S) (QS : Q ≤ S) (DS : D / 2 ≤ (1 + 37 * u) * S) (ηS : etaMin ≤ u * S / 1000)
    (h1 : D / 2 - 2 * etaMin ≤ t1) (h2 : Q - etaMin ≤ t2) (h3 : 900 * u * S - etaMin ≤ t3)
    (rlow : (1 - u) * ((1 - u) * (t1 + t2) + t3) ≤ R) : Q + D / 2 + 894 * u * S ≤ R := by
  have hu0 := u_nonneg
  have hu6 : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have η0 := etaMin_nonneg
  have uS0 : 0 ≤ u * S := mul_nonneg hu0 S0
  have uuS : u * (u * S) ≤ 1 / 1000000 * (u * S) := mul_le_mul_of_nonneg_right hu6 uS0
  have uD : u * (D / 2) ≤ u * ((1 + 37 * u) * S) := mul_le_mul_of_nonneg_left DS hu0
  have uQ : u * Q ≤ u * S := mul_le_mul_of_nonneg_left QS hu0
  have euD : u * ((1 + 37 * u) * S) = u * S + 37 * (u * (u * S)) := by ring
  have base : D / 2 + Q + 900 * u * S - 4 * etaMin ≤ t1 + t2 + t3 := by linarith
  have low2 : (1 - 2 * u) * (t1 + t2 + t3) ≤ R := by
    refine le_trans ?_ rlow
    have h1 : (1 - 2 * u) * (t1 + t2) ≤ (1 - u) * ((1 - u) * (t1 + t2)) := by
      have h2 := mul_le_mul_of_nonneg_right (pf_sq hu0 hu6) (add_nonneg t10 t20)
      exact le_trans h2 (le_of_eq (by ring))
    have h3 : (1 - 2 * u) * t3 ≤ (1 - u) * t3 := mul_le_mul_of_nonneg_right (by linarith) t30
    have e1 : (1 - 2 * u) * (t1 + t2 + t3) = (1 - 2 * u) * (t1 + t2) + (1 - 2 * u) * t3 := by ring
    have e2 : (1 - u) * ((1 - u) * (t1 + t2) + t3) = (1 - u) * ((1 - u) * (t1 + t2)) + (1 - u) * t3 := by ring
    linarith
  have h4 := mul_le_mul_of_nonneg_left base (show (0 : ℝ) ≤ 1 - 2 * u by linarith)
  have e3 : (1 - 2 * u) * (D / 2 + Q + 900 * u * S - 4 * etaMin)
      = D / 2 + Q + 900 * (u * S) - 4 * etaMin - 2 * (u * (D / 2)) - 2 * (u * Q) - 1800 * (u * (u * S))
        + 8 * (u * etaMin) := by ring
  have uη : 0 ≤ u * etaMin := mul_nonneg hu0 η0
  have e4 : 894 * u * S = 894 * (u * S) := by ring
  linarith

private lemma sum_up {t1 t2 t3 R S : ℝ} (S0 : 0 ≤ S) (T1 : t1 ≤ (1 + 9200 * u) * S) (T2 : t2 ≤ (1 + 9200 * u) * S)
    (T3 : t3 ≤ 1001 * u * S) (rup : R ≤ (1 + u) * ((1 + u) * (t1 + t2) + t3)) : R ≤ (2 + 1 / 10 ^ 10) * S := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu6 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
  have uS0 : 0 ≤ u * S := mul_nonneg hu0 S0
  have uuS : u * (u * S) ≤ 1 / 1000000 * (u * S) := mul_le_mul_of_nonneg_right hu6 uS0
  have h1 : (1 + u) * ((1 + u) * (t1 + t2) + t3)
      ≤ (1 + u) * ((1 + u) * (2 * ((1 + 9200 * u) * S)) + 1001 * u * S) := by
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ one_add_u_pos.le) T3)
      one_add_u_pos.le
    linarith
  refine rup.trans (h1.trans ?_)
  have e : (1 + u) * ((1 + u) * (2 * ((1 + 9200 * u) * S)) + 1001 * u * S)
      = 2 * S + 19405 * (u * S) + 37803 * (u * (u * S)) + 18400 * (u * (u * (u * S))) := by ring
  have uuuS : u * (u * (u * S)) ≤ 1 / 1000000 * (u * (u * S)) :=
    mul_le_mul_of_nonneg_right hu6 (mul_nonneg hu0 uS0)
  have big : 20000 * (u * S) ≤ 1 / 10 ^ 10 * S := by
    have h2 : 20000 * u ≤ 1 / 10 ^ 10 := by
      have : (20000 : ℝ) * (1 / 10 ^ 15) ≤ 1 / 10 ^ 10 := by norm_num
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 S0
    exact le_trans (le_of_eq (by ring)) h3
  have e2 : (2 + 1 / 10 ^ 10) * S = 2 * S + 1 / 10 ^ 10 * S := by ring
  linarith

/-- If `S > 0`, the product `1e-13 * size` is not below `2^-1000`, so `S` is far above the smallest number. -/
private lemma eta_small (M : ArithModel) {l G S t3 : ℝ} (S0 : 0 ≤ S) (l0 : 0 ≤ l) (G0 : 0 ≤ G) (lup : l ≤ 901 * u)
    (Gup : G ≤ (1 + 39 * u) * S) (t3big : (2 : ℝ) ^ (-1000 : ℤ) ≤ t3) (t3v : t3 = M.rn (l * G)) :
    etaMin ≤ u * S / 1000 ∧ t3 ≤ 1001 * u * S := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu6 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
  have η0 := etaMin_nonneg
  have t3up : t3 ≤ (1 + u) * (l * G) + etaMin / 2 := by rw [t3v]; exact rn_le M (mul_nonneg l0 G0)
  have lG : (1 + u) * (l * G) ≤ 1000 * u * S := by
    have h1 := mul_le_mul lup Gup G0 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 one_add_u_pos.le
    refine le_trans h2 ?_
    have h3 : (1 + u) * (901 * u * (1 + 39 * u)) ≤ 1000 * u := by
      have h5 : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu6 hu0
      have h4 : (1 + u) * (1 + 39 * u) ≤ 1 + 41 * u := by
        have e : (1 + u) * (1 + 39 * u) = 1 + 40 * u + 39 * (u * u) := by ring
        linarith
      have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 901 * u by positivity)
      have h7 : 901 * u * (1 + 41 * u) ≤ 1000 * u := by
        have e : 901 * u * (1 + 41 * u) = 901 * u + 36941 * (u * u) := by ring
        linarith
      exact le_trans (le_of_eq (by ring)) (le_trans h6 h7)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h3 S0)
  have Sbig : (2 : ℝ) ^ (-1001 : ℤ) ≤ S := by
    have h1 : (2 : ℝ) ^ (-1000 : ℤ) = 2 * (2 : ℝ) ^ (-1001 : ℤ) := by
      rw [show (-1000 : ℤ) = 1 + -1001 by norm_num, zpow_add₀ (two_ne_zero), zpow_one]
    have h2 : etaMin ≤ (2 : ℝ) ^ (-1001 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h3 : 1000 * u * S ≤ S := by
      refine mul_le_of_le_one_left S0 ?_
      have : (1000 : ℝ) * (1 / 10 ^ 15) ≤ 1 := by norm_num
      linarith
    linarith
  have ηS : etaMin ≤ u * S / 1000 := by
    have h1 : etaMin * 1000 ≤ u * (2 : ℝ) ^ (-1001 : ℤ) := by
      have h2 : etaMin * 1000 ≤ etaMin * (2 : ℝ) ^ (10 : ℤ) := mul_le_mul_of_nonneg_left (by norm_num) η0
      refine le_trans h2 ?_
      have e : etaMin * (2 : ℝ) ^ (10 : ℤ) = (2 : ℝ) ^ (-1064 : ℤ) := by
        rw [etaMin_eq, ← zpow_add₀ (two_ne_zero)]; norm_num
      have e2 : u * (2 : ℝ) ^ (-1001 : ℤ) = (2 : ℝ) ^ (-1054 : ℤ) := by
        unfold u; rw [← zpow_add₀ (two_ne_zero)]; norm_num
      rw [e, e2]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left Sbig hu0
    linarith
  refine ⟨ηS, ?_⟩
  have e : 1001 * u * S = 1000 * u * S + u * S := by ring
  have : 0 ≤ u * S := mul_nonneg hu0 S0
  linarith

/-- `mx`, `mn` are the largest and smallest computed coefficient, `Q` the largest exact weighted error bound, `S` the
largest exact weighted `|a| + e`. -/
private lemma hull_arith (M : ArithModel) {mx mn S Q : ℝ} {hyp Hmax Gmax : Float64Val}
    (fmx : IsFloat64 mx) (fmn : IsFloat64 mn) (S0 : 0 ≤ S) (Q0 : 0 ≤ Q) (QS : Q ≤ S) (le : mn ≤ mx)
    (bmx : |mx| ≤ (1 + 37 * u) * S) (bmn : |mn| ≤ (1 + 37 * u) * S)
    (Glow : (1 - 38 * u) * S ≤ Gmax.val) (Gup : Gmax.val ≤ (1 + 39 * u) * S)
    (Hlow : (1 - 37 * u) * Q ≤ Hmax.val) (Hup : Hmax.val ≤ (1 + 37 * u) * S)
    (hyp0 : 0 ≤ hyp.val)
    (hypb : abs (hyp.val - |M.rn (M.rn (mx - mn) / 2)|) ≤ 50 * u * |M.rn (M.rn (mx - mn) / 2)|)
    (fin : (hullRad M hyp Hmax Gmax).IsFin)
    (quiet : Monitor.small ((lit M (1 / 10 ^ 13)).val * Gmax.val) (M.mul_rn (lit M (1 / 10 ^ 13)) Gmax) = false) :
    |M.rn (M.rn (mx + mn) / 2) - (mx + mn) / 2| ≤ 4 * u * S ∧
      Q + (mx - mn) / 2 + 894 * u * S ≤ (hullRad M hyp Hmax Gmax).val ∧
      (hullRad M hyp Hmax Gmax).val ≤ (2 + 1 / 10 ^ 10) * S := by
  have hu0 := u_nonneg
  have hu6 : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have c := one_add_1e12 M
  obtain ⟨lpos, l13up, l13low⟩ := lit13_facts M
  -- the parts of the radius are finite and not negative
  have f1 := add_rn_isFin_args M fin
  have f2 := add_rn_isFin_args M f1.1
  have t1f := f2.1
  have t2f := f2.2
  have t3f := f1.2
  have G0 : 0 ≤ Gmax.val := le_trans (mul_nonneg (by linarith) S0) Glow
  have H0 : 0 ≤ Hmax.val := le_trans (mul_nonneg (by linarith) Q0) Hlow
  have c1 : 1 + 9000 * u ≤ (onePlus M).val := c.2.1
  have c2 : (onePlus M).val ≤ 1 + 9020 * u := c.2.2
  have c0 : 0 ≤ (onePlus M).val := le_trans (by linarith) c1
  have t1v : (M.mul_rn hyp (onePlus M)).val = M.rn (hyp.val * (onePlus M).val) := mul_rn_val M t1f
  have t2v : (M.mul_rn Hmax (onePlus M)).val = M.rn (Hmax.val * (onePlus M).val) := mul_rn_val M t2f
  have t3v : (M.mul_rn (lit M (1 / 10 ^ 13)) Gmax).val = M.rn ((lit M (1 / 10 ^ 13)).val * Gmax.val) :=
    mul_rn_val M t3f
  have t10 : 0 ≤ (M.mul_rn hyp (onePlus M)).val := by
    rw [t1v]; exact rn_nonneg M (mul_nonneg hyp0 c0)
  have t20 : 0 ≤ (M.mul_rn Hmax (onePlus M)).val := by
    rw [t2v]; exact rn_nonneg M (mul_nonneg H0 c0)
  have t30 : 0 ≤ (M.mul_rn (lit M (1 / 10 ^ 13)) Gmax).val := by
    rw [t3v]; exact rn_nonneg M (mul_nonneg lpos.le G0)
  have s0 : 0 ≤ (M.add_rn (M.mul_rn hyp (onePlus M)) (M.mul_rn Hmax (onePlus M))).val :=
    le_trans t10 (le_add_rn_left M f1.1 t20)
  have rv1 := one_sub_mul_le_add_rn M f1.1 (add_nonneg t10 t20)
  have rv2 := one_sub_mul_le_add_rn M fin (add_nonneg s0 t30)
  have su1 := add_rn_le M f1.1 (add_nonneg t10 t20)
  have su2 := add_rn_le M fin (add_nonneg s0 t30)
  have rlow : (1 - u) * ((1 - u) * ((M.mul_rn hyp (onePlus M)).val + (M.mul_rn Hmax (onePlus M)).val)
      + (M.mul_rn (lit M (1 / 10 ^ 13)) Gmax).val) ≤ (hullRad M hyp Hmax Gmax).val :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add rv1 le_rfl) one_sub_u_nonneg) rv2
  have rup : (hullRad M hyp Hmax Gmax).val ≤ (1 + u) * ((1 + u) * ((M.mul_rn hyp (onePlus M)).val
      + (M.mul_rn Hmax (onePlus M)).val) + (M.mul_rn (lit M (1 / 10 ^ 13)) Gmax).val) :=
    le_trans su2 (mul_le_mul_of_nonneg_left (add_le_add su1 le_rfl) one_add_u_pos.le)
  -- if `S = 0`, everything is 0
  rcases eq_or_lt_of_le S0 with hS | hS
  · subst hS
    rw [mul_zero] at bmx bmn Gup Hup
    have mx0 : mx = 0 := abs_nonpos_iff.1 bmx
    have mn0 : mn = 0 := abs_nonpos_iff.1 bmn
    have Q00 : Q = 0 := le_antisymm QS Q0
    have G00 : Gmax.val = 0 := le_antisymm Gup G0
    have H00 : Hmax.val = 0 := le_antisymm Hup H0
    have h00 : hyp.val = 0 := by
      rw [mx0, mn0, sub_self, rn_zero, zero_div, rn_zero, abs_zero, mul_zero, sub_zero] at hypb
      exact abs_nonpos_iff.1 hypb
    have z1 : (M.mul_rn hyp (onePlus M)).val = 0 := by rw [t1v, h00, zero_mul, rn_zero]
    have z2 : (M.mul_rn Hmax (onePlus M)).val = 0 := by rw [t2v, H00, zero_mul, rn_zero]
    have z3 : (M.mul_rn (lit M (1 / 10 ^ 13)) Gmax).val = 0 := by rw [t3v, G00, mul_zero, rn_zero]
    simp only [z1, z2, z3, add_zero, mul_zero] at rup rlow
    have z : (hullRad M hyp Hmax Gmax).val = 0 := le_antisymm rup rlow
    rw [z, mx0, mn0, Q00]
    simp [rn_zero]
  -- otherwise `S` is far above the smallest number
  have GmaxPos : 0 < Gmax.val := lt_of_lt_of_le (mul_pos (by linarith) hS) Glow
  have t3big : (2 : ℝ) ^ (-1000 : ℤ) ≤ (M.mul_rn (lit M (1 / 10 ^ 13)) Gmax).val := by
    by_contra h
    rw [not_le] at h
    have h' := (Monitor.small_eq_false _ _).1 quiet t3f (by rwa [abs_of_nonneg t30])
    exact absurd h' (mul_pos lpos GmaxPos).ne'
  obtain ⟨ηS, T3⟩ := eta_small M S0 lpos.le G0 l13up Gup t3big t3v
  have mid := mid_bound M fmx fmn S0 bmx bmn ηS
  obtain ⟨h0, hlow, hup⟩ := half_bound M fmx fmn le
  set D := mx - mn with hD
  set h := M.rn (M.rn D / 2) with hh
  have D0 : 0 ≤ D := sub_nonneg.2 le
  have DS : D / 2 ≤ (1 + 37 * u) * S := by
    have h1 := le_abs_self mx
    have h2 := neg_le_abs mn
    linarith
  rw [abs_of_nonneg h0] at hypb
  have hyplow : (1 - 50 * u) * h ≤ hyp.val := by
    have := (abs_le.1 hypb).1
    linarith
  have hypup : hyp.val ≤ (1 + 50 * u) * h := by
    have := (abs_le.1 hypb).2
    linarith
  have t1low : D / 2 - 2 * etaMin ≤ (M.mul_rn hyp (onePlus M)).val := by
    rw [t1v]; exact t1_low M D0 h0 hyp0 hlow hyplow c1
  have t2low : Q - etaMin ≤ (M.mul_rn Hmax (onePlus M)).val := by
    rw [t2v]; exact t2_low M Q0 H0 Hlow c1
  have t3low : 900 * u * S - etaMin ≤ (M.mul_rn (lit M (1 / 10 ^ 13)) Gmax).val := by
    rw [t3v]; exact t3_low M S0 lpos.le G0 Glow l13low
  have uS0 : 0 ≤ u * S := mul_nonneg hu0 S0
  have uuS : u * (u * S) ≤ 1 / 1000000 * (u * S) := mul_le_mul_of_nonneg_right hu6 uS0
  have hS1 : h ≤ (1 + 40 * u) * S := by
    refine hup.trans ?_
    have h1 : (1 + u) * ((1 + u) * D / 2) ≤ (1 + u) * (1 + u) * ((1 + 37 * u) * S) := by
      have h2 := mul_le_mul_of_nonneg_left DS (mul_nonneg one_add_u_pos.le one_add_u_pos.le)
      exact le_trans (le_of_eq (by ring)) h2
    have h3 : (1 + u) * (1 + u) * ((1 + 37 * u) * S) ≤ (1 + 39 * u) * S + u * S / 2 := by
      have e : (1 + u) * (1 + u) * ((1 + 37 * u) * S)
          = (1 + 39 * u) * S + 75 * (u * (u * S)) + 37 * (u * (u * (u * S))) := by ring
      have uuuS : u * (u * (u * S)) ≤ 1 / 1000000 * (u * (u * S)) :=
        mul_le_mul_of_nonneg_right hu6 (mul_nonneg hu0 uS0)
      linarith
    have e : (1 + 40 * u) * S = (1 + 39 * u) * S + u * S := by ring
    linarith
  have hyp1 : hyp.val ≤ (1 + 91 * u) * S := by
    refine hypup.trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left hS1 (by positivity)) ?_
    have e : (1 + 50 * u) * ((1 + 40 * u) * S) = (1 + 90 * u) * S + 2000 * (u * (u * S)) := by ring
    have e2 : (1 + 91 * u) * S = (1 + 90 * u) * S + u * S := by ring
    linarith
  have T1 : (M.mul_rn hyp (onePlus M)).val ≤ (1 + 9200 * u) * S := by
    rw [t1v]; exact top_term M S0 hyp0 hyp1 c0 c2 ηS
  have T2 : (M.mul_rn Hmax (onePlus M)).val ≤ (1 + 9200 * u) * S := by
    rw [t2v]; exact top_term M S0 H0 (Hup.trans (mul_le_mul_of_nonneg_right (by linarith) S0)) c0 c2 ηS
  exact ⟨mid, sum_low t10 t20 t30 D0 Q0 S0 QS DS ηS t1low t2low t3low rlow, sum_up S0 T1 T2 T3 rup⟩

/-! ### The exact numbers of one cell -/

/-- The exact weight of row `j`, entry `r`, of cell `c`. -/
noncomputable def Axis.weight {ncell : ℕ} (A : Axis ncell) (c : Fin ncell) (j r : ℕ) : ℝ :=
  (exactWeight A.k A.d (A.mu c) (A.a c) (A.b c) j r : ℝ)

/-- The exact sum of products with both weights: the coefficient number `(j, m)` of the cell `(c, n)`. -/
noncomputable def cellSum {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (f : ℕ → ℕ → ℝ) (c : Fin nct) (n : Fin ncx)
    (j : Fin (T.d + 1)) (m : Fin (X.d + 1)) : ℝ :=
  ∑ α : Fin (T.d + 1), ∑ β : Fin (X.d + 1), T.weight c j α * X.weight n m β * f (T.row c α) (X.row n β)

/-- The polynomial on the cell `(c, n)` whose Bernstein coefficients are the `cellSum`s of the exact coefficients. -/
noncomputable def cellPoly {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (coef : ℕ → ℕ → ℝ) (c : Fin nct) (n : Fin ncx)
    (t x : ℝ) : ℝ :=
  ∑ j : Fin (T.d + 1), ∑ m : Fin (X.d + 1),
    Blossom.basis T.d j ((t - T.a c) / (T.b c - T.a c)) * Blossom.basis X.d m ((x - X.a n) / (X.b n - X.a n))
      * cellSum T X coef c n j m

private lemma row_lt {ncell : ℕ} {A : Axis ncell} {c : Fin ncell}
    (h : BezierData A.k A.nk A.d (A.mu c) (A.a c) (A.b c)) (α : Fin (A.d + 1)) : A.row c α < A.size := by
  have h1 := h.low
  have h2 := h.high
  have h3 := α.2
  unfold Axis.row Axis.size
  omega

/-- On the half-open cell `cellPoly` is the spline. -/
theorem cellPoly_eq_spline {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (coef : ℕ → ℕ → ℝ) (c : Fin nct) (n : Fin ncx)
    (dataT : BezierData T.k T.nk T.d (T.mu c) (T.a c) (T.b c))
    (dataX : BezierData X.k X.nk X.d (X.mu n) (X.a n) (X.b n)) {t x : ℝ} (ht : (T.a c : ℝ) ≤ t) (ht' : t < T.b c)
    (hx : (X.a n : ℝ) ≤ x) (hx' : x < X.b n) :
    ∑ i ∈ Finset.range T.size, ∑ k ∈ Finset.range X.size,
        coef i k * Blossom.bspline (realKnots T.k) T.d i t * Blossom.bspline (realKnots X.k) X.d k x
      = cellPoly T X coef c n t x := by
  obtain ⟨monoT, ltT, abT, laT, brT⟩ := dataT.cell
  obtain ⟨monoX, ltX, abX, laX, brX⟩ := dataX.cell
  have hT := dataT.high
  have hX := dataX.high
  have lowT := dataT.low
  have lowX := dataX.low
  set y := (t - (T.a c : ℝ)) / (T.b c - T.a c) with hy
  set z := (x - (X.a n : ℝ)) / (X.b n - X.a n) with hz
  -- one direction: the spline is the Bernstein average of the weighted coefficients
  have one : ∀ {ncell : ℕ} (A : Axis ncell) (e : Fin ncell)
      (data : BezierData A.k A.nk A.d (A.mu e) (A.a e) (A.b e)) (s : ℝ), (A.a e : ℝ) ≤ s → s < A.b e →
      ∀ g : ℕ → ℂ, ∑ i ∈ Finset.range A.size, g i * (Blossom.bspline (realKnots A.k) A.d i s : ℂ)
        = ∑ j : Fin (A.d + 1), (Blossom.basis A.d j ((s - A.a e) / (A.b e - A.a e)) : ℂ) *
            ∑ α : Fin (A.d + 1), (A.weight e j α : ℂ) * g (A.row e α) := by
    intro ncell A e data s h1 h2 g
    obtain ⟨mono, lt, ab, la, br⟩ := data.cell
    have high := data.high
    have low := data.low
    have sp := Blossom.poly_eq_spline (n := A.size) (c := g) (t := s) low mono
      (show A.mu e < A.size by unfold Axis.size; omega) ⟨le_trans la h1, lt_of_lt_of_le h2 br⟩
    rw [sp]
    have ex := Blossom.poly_expand (c := g) low mono lt (A.a e : ℝ) (A.b e) ((s - A.a e) / (A.b e - A.a e))
    have ba : (0 : ℝ) < (A.b e : ℝ) - A.a e := sub_pos.2 ab
    have te : (1 - (s - A.a e) / (A.b e - A.a e)) * (A.a e : ℝ) + (s - A.a e) / (A.b e - A.a e) * A.b e = s := by
      field_simp
      ring
    rw [te] at ex
    rw [ex, ← Fin.sum_univ_eq_sum_range (fun j => (Blossom.basis A.d j ((s - A.a e) / (A.b e - A.a e)) : ℂ) *
      Blossom.blossom (realKnots A.k) A.d (A.mu e) g (Blossom.rowArgs (A.a e : ℝ) (A.b e) A.d j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(exactWeight_facts data j).2.2 g, ← Fin.sum_univ_eq_sum_range
      (fun r => ((exactWeight A.k A.d (A.mu e) (A.a e) (A.b e) j r : ℝ) : ℂ) * g (A.mu e - A.d + r))]
    rfl
  have inner : ∀ i, ∑ k ∈ Finset.range X.size, (coef i k : ℂ) * (Blossom.bspline (realKnots X.k) X.d k x : ℂ)
      = ∑ m : Fin (X.d + 1), (Blossom.basis X.d m z : ℂ) *
          ∑ β : Fin (X.d + 1), (X.weight n m β : ℂ) * (coef i (X.row n β) : ℂ) :=
    fun i => one X n dataX x hx hx' fun k => (coef i k : ℂ)
  have outer := one T c dataT t ht ht' fun i =>
    ∑ k ∈ Finset.range X.size, (coef i k : ℂ) * (Blossom.bspline (realKnots X.k) X.d k x : ℂ)
  have goal : ∑ i ∈ Finset.range T.size,
        (∑ k ∈ Finset.range X.size, (coef i k : ℂ) * (Blossom.bspline (realKnots X.k) X.d k x : ℂ))
          * (Blossom.bspline (realKnots T.k) T.d i t : ℂ)
      = ((cellPoly T X coef c n t x : ℝ) : ℂ) := by
    rw [outer]
    unfold cellPoly cellSum
    rw [← hy, ← hz]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [inner, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  refine Complex.ofReal_injective (Eq.trans ?_ goal)
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### The contract -/

/-- A finite radius gives a finite real part of the middle: `hypot` is finite only for finite arguments, and an
overflow of `max + min` is reported. -/
private lemma mid_fin_of_rad_fin {M : ArithModel} {nct ncx : ℕ} {T : Axis nct} {X : Axis ncx}
    {a : ℕ → ℕ → ComplexF} {err : ℕ → ℕ → Float64Val} {run : bernstein_hull.Run T X}
    (call : run ∈ bernstein_hull M T X a err) {modulus : ComplexF → ℝ} {nonneg : ∀ z, 0 ≤ modulus z}
    (quiet : bernstein_hull.Quiet M T X a err run modulus nonneg) (c : Fin nct) (n : Fin ncx)
    (rf : (bernstein_hull.rad M run c n).IsFin) : (bernstein_hull.mid M run c n).1.IsFin := by
  have radf : (hullRad M (run.hyp c n) (run.Hmax c n) (run.Gmax c n)).IsFin := rf
  have hypf : (run.hyp c n).IsFin :=
    (mul_rn_isFin_args M (add_rn_isFin_args M (add_rn_isFin_args M radf).1).1).1
  have half : (halfWidth M (run.maxB c n) (run.minB c n)).IsFin := ((call.hyp c n).2.1 hypf).1
  have diff := sub_rn_isFin_args M (div_rn_isFin_left M half)
  have sumf := quiet.sum c n diff.1 diff.2
  change (M.div_rn (M.add_rn (run.maxB c n) (run.minB c n)) float64Two).IsFin
  have two0 : float64Two.val ≠ 0 := by show (2 : ℝ) ≠ 0; exact two_ne_zero
  rw [div_rn_finite M sumf (show float64Two.IsFin from trivial) two0, roundRNVal_isFin_iff]
  refine abs_rn_le_omegaMax M ?_
  have h := abs_val_le_omegaMax sumf
  change |(M.add_rn (run.maxB c n) (run.minB c n)).val / 2| ≤ omegaMax
  rw [abs_div, abs_two]
  have := abs_nonneg (M.add_rn (run.maxB c n) (run.minB c n)).val
  linarith

/-- `bernstein_hull`, one pair of cells `(c, n)`. `coef` are the exact coefficients of the spline, `a` the stored ones,
`err` their error bounds. `S` is the largest exact weighted `|a| + e`. The radius is never below 0, and if it is
finite, so is the middle. If the middle and the radius are finite: the middle is real, every exact Bernstein coefficient `C` of the cell is within `r - 850 u S`
of it, and so is the polynomial everywhere on the closed cell, with the reserve `2^-45 (|m| + r)` for the callers.
On the half-open cell the polynomial is the spline (`cellPoly_eq_spline`). -/
theorem bernstein_hull.contract (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (a : ℕ → ℕ → ComplexF)
    (err : ℕ → ℕ → Float64Val) (coef : ℕ → ℕ → ℝ)
    -- page, Assumes: both degrees at most 12 (data check)
    (degT : T.d ≤ 12) (degX : X.d ≤ 12)
    -- page, first item: the assumptions of `bezier_extraction` in both directions
    (dataT : ∀ c, BezierData T.k T.nk T.d (T.mu c) (T.a c) (T.b c))
    (dataX : ∀ n, BezierData X.k X.nk X.d (X.mu n) (X.a n) (X.b n))
    -- page, second item (callers: `weights/functions.py:127-128, 151`, `weights/tail.py:121`)
    (err_nonneg : ∀ i < T.size, ∀ k < X.size, NonNegOrInf (err i k))
    (a_real : ∀ i < T.size, ∀ k < X.size, (a i k).2 = float64Zero)
    (a_near : ∀ i < T.size, ∀ k < X.size, (a i k).1.IsFin → (err i k).IsFin →
      |(a i k).1.val - coef i k| ≤ (err i k).val)
    {run : bernstein_hull.Run T X} (call : run ∈ bernstein_hull M T X a err)
    -- NumPy's modulus (L7: the modulus of `x + 0i` is `|x|`)
    (modulus : ComplexF → ℝ) (nonneg : ∀ z, 0 ≤ modulus z)
    (modulus_real : ∀ z : ComplexF, z.IsFin → z.2.val = 0 → modulus z = |z.1.val|)
    -- page, last items: the monitors counted nothing
    (quiet : bernstein_hull.Quiet M T X a err run modulus nonneg)
    (c : Fin nct) (n : Fin ncx) :
    NonNegOrInf (bernstein_hull.rad M run c n) ∧
      (bernstein_hull.mid M run c n).2.IsFin ∧ (bernstein_hull.mid M run c n).2.val = 0 ∧
      ((bernstein_hull.rad M run c n).IsFin → (bernstein_hull.mid M run c n).1.IsFin) ∧
      ((bernstein_hull.mid M run c n).1.IsFin → (bernstein_hull.rad M run c n).IsFin →
        ∃ S : ℝ, 0 ≤ S ∧
          (∀ j m, cellSum T X (fun i k => |(a i k).1.val| + (err i k).val) c n j m ≤ S) ∧
          (∃ j m, S = cellSum T X (fun i k => |(a i k).1.val| + (err i k).val) c n j m) ∧
          (∀ j m, |cellSum T X coef c n j m - (bernstein_hull.mid M run c n).1.val|
              ≤ (bernstein_hull.rad M run c n).val - 850 * u * S) ∧
          |(bernstein_hull.mid M run c n).1.val| ≤ (1 + 50 * u) * S ∧
          (bernstein_hull.rad M run c n).val ≤ (2 + 1 / 10 ^ 10) * S ∧
          ∀ t x : ℝ, (T.a c : ℝ) ≤ t → t ≤ T.b c → (X.a n : ℝ) ≤ x → x ≤ X.b n →
            |cellPoly T X coef c n t x - (bernstein_hull.mid M run c n).1.val| ≤
                (bernstein_hull.rad M run c n).val - 850 * u * S ∧
              |cellPoly T X coef c n t x - (bernstein_hull.mid M run c n).1.val| ≤
                (bernstein_hull.rad M run c n).val - (2 : ℝ) ^ (-45 : ℤ) *
                  (|(bernstein_hull.mid M run c n).1.val| + (bernstein_hull.rad M run c n).val)) := by
  have hu0 := u_nonneg
  have hu6 : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  -- the weights
  have bt := fun c => bezier_extraction.contract M T.k T.nk T.d (T.mu c) (T.a c) (T.b c) (dataT c) (call.wt c)
    (quiet.weightsT c)
  have bx := fun n => bezier_extraction.contract M X.k X.nk X.d (X.mu n) (X.a n) (X.b n) (dataX n) (call.wx n)
    (quiet.weightsX n)
  have wT0 : ∀ c (j α : Fin (T.d + 1)), 0 ≤ T.weight c j α := fun c j α => ((bt c).1 j α).1
  have wX0 : ∀ n (m β : Fin (X.d + 1)), 0 ≤ X.weight n m β := fun n m β => ((bx n).1 m β).1
  have WTf : ∀ c (j α : Fin (T.d + 1)), ((run.Wt c).W j α).IsFin := fun c j α => ((bt c).1 j α).2.1
  have WXf : ∀ n (m β : Fin (X.d + 1)), ((run.Wx n).W m β).IsFin := fun n m β => ((bx n).1 m β).2.1
  have WTe : ∀ c (j α : Fin (T.d + 1)), |((run.Wt c).W j α).val - T.weight c j α| ≤ 5 * u * T.weight c j α :=
    fun c j α => ((bt c).1 j α).2.2.1
  have WXe : ∀ n (m β : Fin (X.d + 1)), |((run.Wx n).W m β).val - X.weight n m β| ≤ 5 * u * X.weight n m β :=
    fun n m β => ((bx n).1 m β).2.2.1
  have pos : ∀ {W w : ℝ}, 0 ≤ w → |W - w| ≤ 5 * u * w → 0 ≤ W := by
    intro W w w0 h
    have h1 := (abs_le.1 h).1
    have h2 : 5 * u * w ≤ 1 * w := mul_le_mul_of_nonneg_right (by linarith) w0
    linarith
  have WTnn : ∀ c (j α : Fin (T.d + 1)), NonNegOrInf ((run.Wt c).W j α) := fun c j α =>
    nonNegOrInf_of_fin (WTf c j α) (pos (wT0 c j α) (WTe c j α))
  have WXnn : ∀ n (m β : Fin (X.d + 1)), NonNegOrInf ((run.Wx n).W m β) := fun n m β =>
    nonNegOrInf_of_fin (WXf n m β) (pos (wX0 n m β) (WXe n m β))
  -- what the six quiet calls give
  obtain ⟨_, afin, c1⟩ := quiet_complex rfl rfl quiet.coef1
  obtain ⟨incfin, _, c2⟩ := quiet_complex rfl rfl quiet.coef2
  obtain ⟨_, szfin, g1⟩ := quiet_real quiet.size1
  obtain ⟨ingfin, _, g2⟩ := quiet_real quiet.size2
  obtain ⟨_, erfin, h1⟩ := quiet_real quiet.err1
  obtain ⟨inhfin, _, h2⟩ := quiet_real quiet.err2
  have rowT := fun c α => row_lt (A := T) (dataT c) α
  have rowX := fun n β => row_lt (A := X) (dataX n) β
  -- the entries of the coefficient arrays that are used
  have entry : ∀ c (α : Fin (T.d + 1)) n (β : Fin (X.d + 1)),
      let i := T.row c α
      let k := X.row n β
      (a i k).IsFin ∧ (err i k).IsFin ∧ 0 ≤ (err i k).val ∧ (sizeA M run.absA err i k).IsFin ∧
        (1 - u) * (|(a i k).1.val| + (err i k).val) ≤ (sizeA M run.absA err i k).val ∧
        (sizeA M run.absA err i k).val ≤ (1 + u) * (|(a i k).1.val| + (err i k).val) ∧
        |(a i k).1.val - coef i k| ≤ (err i k).val := by
    intro c α n β i k
    have ka : k < X.size := rowX n β
    have af : (a i k).IsFin := afin (c, α, ⟨k, ka⟩)
    have ef : (err i k).IsFin := erfin (c, α, ⟨k, ka⟩)
    have sf : (sizeA M run.absA err i k).IsFin := szfin (c, α, ⟨k, ka⟩)
    have e0 : 0 ≤ (err i k).val := (err_nonneg i (rowT c α) k ka).2 ef
    have ab : run.absA i k = (a i k).1.abs := call.absA i k af.1 (a_real i (rowT c α) k ka)
    have abv : (run.absA i k).val = |(a i k).1.val| := by rw [ab, val_abs]
    have s0 : 0 ≤ (run.absA i k).val + (err i k).val := by rw [abv]; exact add_nonneg (abs_nonneg _) e0
    have low := one_sub_mul_le_add_rn M sf s0
    have hab := add_rn_isFin_args M sf
    have up : (sizeA M run.absA err i k).val ≤ (1 + u) * ((run.absA i k).val + (err i k).val) := by
      have e : (sizeA M run.absA err i k).val = M.rn ((run.absA i k).val + (err i k).val) := add_rn_val M sf
      rw [e]
      exact rn_add_le M (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2) s0
    rw [abv] at low up
    exact ⟨af, ef, e0, sf, low, up, a_near i (rowT c α) k ka af.1 ef⟩
  -- the first sums
  have inC_spec : ∀ c (j : Fin (T.d + 1)) n (β : Fin (X.d + 1)),
      |(run.inC c j (X.row n β)).1.val - ∑ α : Fin (T.d + 1), ((run.Wt c).W j α).val * (a (T.row c α) (X.row n β)).1.val|
          ≤ ((1 + u) ^ (T.d + 1) - 1) *
            ∑ α : Fin (T.d + 1), |((run.Wt c).W j α).val * (a (T.row c α) (X.row n β)).1.val| ∧
        (run.inC c j (X.row n β)).2.IsFin ∧ (run.inC c j (X.row n β)).2.val = 0 := by
    intro c j n β
    have ka : X.row n β < X.size := rowX n β
    have h := c1 (fun p => ((run.Wt p.1).W p.2.1 p.2.2, float64Zero))
      (fun p => a (T.row p.1 p.2.1) p.2.2) (Operand.readsAs_real _)
      (Operand.readsAs_complex modulus nonneg _ modulus_real fun p => by
        rw [a_real _ (rowT p.1 p.2.1) _ p.2.2.2]; exact val_float64Zero)
      (T.d + 1) (fun α => (c, j, α)) (fun α => (c, α, ⟨X.row n β, ka⟩)) (run.inC c j (X.row n β))
      (call.inC c j (X.row n β))
    have f : (run.inC c j (X.row n β)).IsFin := incfin ((c, j), n, β)
    exact ⟨h.1 f.1, h.2⟩
  have inG_spec : ∀ c (j : Fin (T.d + 1)) n (β : Fin (X.d + 1)),
      (run.inG c j (X.row n β)).IsFin ∧
      |(run.inG c j (X.row n β)).val -
          ∑ α : Fin (T.d + 1), ((run.Wt c).W j α).val * (sizeA M run.absA err (T.row c α) (X.row n β)).val|
          ≤ ((1 + u) ^ (T.d + 1) - 1) *
            ∑ α : Fin (T.d + 1), |((run.Wt c).W j α).val * (sizeA M run.absA err (T.row c α) (X.row n β)).val| := by
    intro c j n β
    have ka : X.row n β < X.size := rowX n β
    have f : (run.inG c j (X.row n β)).IsFin := ingfin ((c, j), n, β)
    exact ⟨f, g1 (T.d + 1) (fun α => (c, j, α)) (fun α => (c, α, ⟨X.row n β, ka⟩)) _ (call.inG c j (X.row n β)) f⟩
  have inH_spec : ∀ c (j : Fin (T.d + 1)) n (β : Fin (X.d + 1)),
      (run.inH c j (X.row n β)).IsFin ∧
      |(run.inH c j (X.row n β)).val -
          ∑ α : Fin (T.d + 1), ((run.Wt c).W j α).val * (err (T.row c α) (X.row n β)).val|
          ≤ ((1 + u) ^ (T.d + 1) - 1) *
            ∑ α : Fin (T.d + 1), |((run.Wt c).W j α).val * (err (T.row c α) (X.row n β)).val| := by
    intro c j n β
    have ka : X.row n β < X.size := rowX n β
    have f : (run.inH c j (X.row n β)).IsFin := inhfin ((c, j), n, β)
    exact ⟨f, h1 (T.d + 1) (fun α => (c, j, α)) (fun α => (c, α, ⟨X.row n β, ka⟩)) _ (call.inH c j (X.row n β)) f⟩
  have inGnn : ∀ (j : Fin (T.d + 1)) (β : Fin (X.d + 1)), NonNegOrInf (run.inG c j (X.row n β)) := fun j β =>
    real_nonneg M (call.inG c j (X.row n β)) (fun α => WTnn c j α) (fun α => by
      have e := entry c α n β
      exact nonNegOrInf_of_fin e.2.2.2.1 (le_trans (mul_nonneg one_sub_u_nonneg
        (add_nonneg (abs_nonneg _) e.2.2.1)) e.2.2.2.2.1))
  have inHnn : ∀ (j : Fin (T.d + 1)) (β : Fin (X.d + 1)), NonNegOrInf (run.inH c j (X.row n β)) := fun j β =>
    real_nonneg M (call.inH c j (X.row n β)) (fun α => WTnn c j α) (fun α => by
      have e := entry c α n β
      exact nonNegOrInf_of_fin e.2.1 e.2.2.1)
  have Gnn : ∀ j m, NonNegOrInf (run.G c n j m) := fun j m =>
    real_nonneg M (call.G c n j m) (fun β => inGnn j β) (fun β => WXnn n m β)
  have Hnn : ∀ j m, NonNegOrInf (run.H c n j m) := fun j m =>
    real_nonneg M (call.H c n j m) (fun β => inHnn j β) (fun β => WXnn n m β)
  have Gmnn : NonNegOrInf (run.Gmax c n) := by
    obtain ⟨p, hp⟩ := (call.Gmax c n).1
    rw [hp]; exact Gnn _ _
  have Hmnn : NonNegOrInf (run.Hmax c n) := by
    obtain ⟨p, hp⟩ := (call.Hmax c n).1
    rw [hp]; exact Hnn _ _
  have hypm := call.hyp c n
  have onenn : NonNegOrInf (onePlus M) :=
    nonNegOrInf_of_fin (one_add_1e12 M).1 (le_trans (by linarith) (one_add_1e12 M).2.1)
  have radnn : NonNegOrInf (bernstein_hull.rad M run c n) :=
    nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M hypm.1 onenn) (nonNegOrInf_mul_rn M Hmnn onenn))
      (nonNegOrInf_mul_rn M (nonNegOrInf_lit M (by positivity)) Gmnn)
  -- the imaginary part of every coefficient is 0, and so is that of the middle, whatever the real part is
  have two0 : float64Two.val ≠ 0 := by show (2 : ℝ) ≠ 0; exact two_ne_zero
  have twof : float64Two.IsFin := trivial
  have Cim : ∀ j m, (run.C c n j m).2.IsFin ∧ (run.C c n j m).2.val = 0 := by
    intro j m
    have h := c2 (fun p => run.inC p.1.1 p.1.2 (X.row p.2.1 p.2.2))
      (fun p => ((run.Wx p.1).W p.2.1 p.2.2, float64Zero))
      (Operand.readsAs_complex modulus nonneg _ modulus_real fun p => (inC_spec p.1.1 p.1.2 p.2.1 p.2.2).2.2)
      (Operand.readsAs_real _)
      (X.d + 1) (fun β => ((c, j), n, β)) (fun β => (n, m, β)) (run.C c n j m) (call.C c n j m)
    exact h.2
  have izero : (halfWidth M (run.imax c n) (run.imin c n)).IsFin ∧
      (halfWidth M (run.imax c n) (run.imin c n)).val = 0 ∧
      (halfSum M (run.imax c n) (run.imin c n)).IsFin ∧ (halfSum M (run.imax c n) (run.imin c n)).val = 0 := by
    have ix : (run.imax c n).IsFin ∧ (run.imax c n).val = 0 := by
      obtain ⟨p, hp⟩ := (call.imax c n).1
      rw [hp]; exact Cim _ _
    have iy : (run.imin c n).IsFin ∧ (run.imin c n).val = 0 := by
      obtain ⟨p, hp⟩ := (call.imin c n).1
      rw [hp]; exact Cim _ _
    have z0 : (roundRNVal M.rn M.rn_mem 0).IsFin ∧ (roundRNVal M.rn M.rn_mem 0).val = 0 := by
      rw [roundRNVal_eq_self M isFloat64_zero]; exact ⟨trivial, rfl⟩
    have s : (M.sub_rn (run.imax c n) (run.imin c n)).IsFin ∧ (M.sub_rn (run.imax c n) (run.imin c n)).val = 0 := by
      rw [sub_rn_finite M ix.1 iy.1, ix.2, iy.2, sub_zero]; exact z0
    have t : (M.add_rn (run.imax c n) (run.imin c n)).IsFin ∧ (M.add_rn (run.imax c n) (run.imin c n)).val = 0 := by
      rw [add_rn_finite M ix.1 iy.1, ix.2, iy.2, add_zero]; exact z0
    have d : ∀ y : Float64Val, y.IsFin → y.val = 0 → (M.div_rn y float64Two).IsFin ∧ (M.div_rn y float64Two).val = 0 := by
      intro y yf y0
      rw [div_rn_finite M yf twof two0, y0, zero_div]; exact z0
    exact ⟨(d _ s.1 s.2).1, (d _ s.1 s.2).2, (d _ t.1 t.2).1, (d _ t.1 t.2).2⟩
  refine ⟨radnn, izero.2.2.1, izero.2.2.2, mid_fin_of_rad_fin call quiet c n, fun mfin rfin => ?_⟩
  -- the middle and the half width
  have msumf : (M.add_rn (run.maxB c n) (run.minB c n)).IsFin := div_rn_isFin_left M mfin
  have mxf := (add_rn_isFin_args M msumf).1
  have mnf := (add_rn_isFin_args M msumf).2
  set mx := (run.maxB c n).val with hmx
  set mn := (run.minB c n).val with hmn
  have mval : (bernstein_hull.mid M run c n).1.val = M.rn (M.rn (mx + mn) / 2) := by
    change (M.div_rn (M.add_rn (run.maxB c n) (run.minB c n)) float64Two).val = _
    rw [div_rn_val M msumf twof mfin, add_rn_val M msumf]
    rfl
  -- the largest and smallest coefficient bound all of them
  have Cf : ∀ j m, (run.C c n j m).1.IsFin ∧ mn ≤ (run.C c n j m).1.val ∧ (run.C c n j m).1.val ≤ mx := by
    intro j m
    rcases npMax_le (call.maxB c n) mxf (j, m) with h | ⟨hf, hle⟩
    · rcases npMin_le (call.minB c n) mnf (j, m) with h' | ⟨hf', _⟩
      · change (run.C c n j m).1 = .negInf at h
        change (run.C c n j m).1 = .posInf at h'
        rw [h] at h'; cases h'
      · change (run.C c n j m).1 = .negInf at h
        change (run.C c n j m).1.IsFin at hf'
        rw [h] at hf'; exact hf'.elim
    rcases npMin_le (call.minB c n) mnf (j, m) with h' | ⟨_, hge⟩
    · change (run.C c n j m).1 = .posInf at h'
      change (run.C c n j m).1.IsFin at hf
      rw [h'] at hf; exact hf.elim
    exact ⟨hf, hge, hle⟩
  -- the exact numbers
  set Sf : Fin (T.d + 1) × Fin (X.d + 1) → ℝ := fun p =>
    cellSum T X (fun i k => |(a i k).1.val| + (err i k).val) c n p.1 p.2 with hSf
  set Ef : Fin (T.d + 1) × Fin (X.d + 1) → ℝ := fun p =>
    cellSum T X (fun i k => (err i k).val) c n p.1 p.2 with hEf
  obtain ⟨pS, _, maxS⟩ := Finset.exists_max_image Finset.univ Sf Finset.univ_nonempty
  obtain ⟨pE, _, maxE⟩ := Finset.exists_max_image Finset.univ Ef Finset.univ_nonempty
  set S := Sf pS with hS
  set Q := Ef pE with hQ
  have ww0 : ∀ (j : Fin (T.d + 1)) (m : Fin (X.d + 1)) (α : Fin (T.d + 1)) (β : Fin (X.d + 1)), 0 ≤ T.weight c j α * X.weight n m β :=
    fun j m α β => mul_nonneg (wT0 c j α) (wX0 n m β)
  have mono : ∀ (f g : ℕ → ℕ → ℝ) j m, (∀ (α : Fin (T.d + 1)) (β : Fin (X.d + 1)),
      f (T.row c α) (X.row n β) ≤ g (T.row c α) (X.row n β)) → cellSum T X f c n j m ≤ cellSum T X g c n j m :=
    fun f g j m h => Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ =>
      mul_le_mul_of_nonneg_left (h α β) (ww0 j m α β)
  have zero_le : ∀ (f : ℕ → ℕ → ℝ) j m, (∀ (α : Fin (T.d + 1)) (β : Fin (X.d + 1)),
      0 ≤ f (T.row c α) (X.row n β)) → 0 ≤ cellSum T X f c n j m :=
    fun f j m h => Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => mul_nonneg (ww0 j m α β) (h α β)
  have scale : ∀ (z : ℝ) (f : ℕ → ℕ → ℝ) j m, cellSum T X (fun i k => z * f i k) c n j m = z * cellSum T X f c n j m := by
    intro z f j m
    unfold cellSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  have S0 : 0 ≤ S := zero_le _ _ _ fun α β => add_nonneg (abs_nonneg _) (entry c α n β).2.2.1
  have Q0 : 0 ≤ Q := zero_le _ _ _ fun α β => (entry c α n β).2.2.1
  have QS : Q ≤ S := by
    refine le_trans ?_ (maxS pE (Finset.mem_univ _))
    exact mono _ _ _ _ fun α β => le_add_of_nonneg_left (abs_nonneg _)
  have dT : T.d + 1 ≤ 13 := by omega
  have dX : X.d + 1 ≤ 13 := by omega
  -- the error of `B`, `G`, `H`
  have Berr : ∀ j m, |(run.C c n j m).1.val - cellSum T X (fun i k => (a i k).1.val) c n j m| ≤ 37 * u * S := by
    intro j m
    have h := c2 (fun p => run.inC p.1.1 p.1.2 (X.row p.2.1 p.2.2))
      (fun p => ((run.Wx p.1).W p.2.1 p.2.2, float64Zero))
      (Operand.readsAs_complex modulus nonneg _ modulus_real fun p => (inC_spec p.1.1 p.1.2 p.2.1 p.2.2).2.2)
      (Operand.readsAs_real _)
      (X.d + 1) (fun β => ((c, j), n, β)) (fun β => (n, m, β)) (run.C c n j m) (call.C c n j m)
    have e2 := h.1 (Cf j m).1
    have key := nested37 dT dX (fun α : Fin (T.d + 1) => T.weight c j α) (fun α => ((run.Wt c).W j α).val)
      (fun β : Fin (X.d + 1) => X.weight n m β) (fun β => ((run.Wx n).W m β).val)
      (fun α β => (a (T.row c α) (X.row n β)).1.val) (fun β => (run.inC c j (X.row n β)).1.val)
      (run.C c n j m).1.val (fun α => wT0 c j α) (fun β => wX0 n m β) (fun α => WTe c j α) (fun β => WXe n m β)
      (fun β => (inC_spec c j n β).1) e2
    refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_trans ?_ (maxS (j, m) (Finset.mem_univ _))
    exact mono (fun i k => |(a i k).1.val|) _ _ _ fun α β => le_add_of_nonneg_right (entry c α n β).2.2.1
  have Gerr : ∀ j m, (run.G c n j m).IsFin →
      |(run.G c n j m).val - cellSum T X (fun i k => (sizeA M run.absA err i k).val) c n j m|
        ≤ 37 * u * cellSum T X (fun i k => |(sizeA M run.absA err i k).val|) c n j m := by
    intro j m Gf
    have e2 := g2 (X.d + 1) (fun β => ((c, j), n, β)) (fun β => (n, m, β)) _ (call.G c n j m) Gf
    exact nested37 dT dX (fun α : Fin (T.d + 1) => T.weight c j α) (fun α => ((run.Wt c).W j α).val)
      (fun β : Fin (X.d + 1) => X.weight n m β) (fun β => ((run.Wx n).W m β).val)
      (fun α β => (sizeA M run.absA err (T.row c α) (X.row n β)).val) (fun β => (run.inG c j (X.row n β)).val)
      (run.G c n j m).val (fun α => wT0 c j α) (fun β => wX0 n m β) (fun α => WTe c j α) (fun β => WXe n m β)
      (fun β => (inG_spec c j n β).2) e2
  have Herr : ∀ j m, (run.H c n j m).IsFin →
      |(run.H c n j m).val - cellSum T X (fun i k => (err i k).val) c n j m|
        ≤ 37 * u * cellSum T X (fun i k => |(err i k).val|) c n j m := by
    intro j m Hf
    have e2 := h2 (X.d + 1) (fun β => ((c, j), n, β)) (fun β => (n, m, β)) _ (call.H c n j m) Hf
    exact nested37 dT dX (fun α : Fin (T.d + 1) => T.weight c j α) (fun α => ((run.Wt c).W j α).val)
      (fun β : Fin (X.d + 1) => X.weight n m β) (fun β => ((run.Wx n).W m β).val)
      (fun α β => (err (T.row c α) (X.row n β)).val) (fun β => (run.inH c j (X.row n β)).val)
      (run.H c n j m).val (fun α => wT0 c j α) (fun β => wX0 n m β) (fun α => WTe c j α) (fun β => WXe n m β)
      (fun β => (inH_spec c j n β).2) e2
  have Gsize : ∀ j m, (run.G c n j m).IsFin →
      (1 - 38 * u) * Sf (j, m) ≤ (run.G c n j m).val ∧ (run.G c n j m).val ≤ (1 + 39 * u) * Sf (j, m) := by
    intro j m Gf
    set W := cellSum T X (fun i k => (sizeA M run.absA err i k).val) c n j m with hW
    have nnz : ∀ (α : Fin (T.d + 1)) (β : Fin (X.d + 1)), 0 ≤ (sizeA M run.absA err (T.row c α) (X.row n β)).val :=
      fun α β => le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg (abs_nonneg _) (entry c α n β).2.2.1))
        (entry c α n β).2.2.2.2.1
    have eabs : cellSum T X (fun i k => |(sizeA M run.absA err i k).val|) c n j m = W :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        dsimp only
        rw [abs_of_nonneg (nnz α β)]
    have W0 : 0 ≤ W := zero_le _ _ _ nnz
    have lowW : (1 - u) * Sf (j, m) ≤ W := by
      have h := mono (fun i k => (1 - u) * (|(a i k).1.val| + (err i k).val))
        (fun i k => (sizeA M run.absA err i k).val) j m fun α β => (entry c α n β).2.2.2.2.1
      rwa [scale] at h
    have upW : W ≤ (1 + u) * Sf (j, m) := by
      have h := mono (fun i k => (sizeA M run.absA err i k).val)
        (fun i k => (1 + u) * (|(a i k).1.val| + (err i k).val)) j m fun α β => (entry c α n β).2.2.2.2.2.1
      rwa [scale] at h
    have Sj0 : 0 ≤ Sf (j, m) := zero_le _ _ _ fun α β => add_nonneg (abs_nonneg _) (entry c α n β).2.2.1
    have e := abs_le.1 (Gerr j m Gf)
    rw [eabs, ← hW] at e
    have uS0 : 0 ≤ u * Sf (j, m) := mul_nonneg hu0 Sj0
    have uuS : u * (u * Sf (j, m)) ≤ 1 / 1000000 * (u * Sf (j, m)) := mul_le_mul_of_nonneg_right hu6 uS0
    constructor
    · have h1 : (1 - 37 * u) * ((1 - u) * Sf (j, m)) ≤ (1 - 37 * u) * W :=
        mul_le_mul_of_nonneg_left lowW (by linarith)
      have e1 : (1 - 37 * u) * ((1 - u) * Sf (j, m)) = (1 - 38 * u) * Sf (j, m) + 37 * (u * (u * Sf (j, m))) := by
        ring
      have e2 : (1 - 37 * u) * W = W - 37 * u * W := by ring
      have p : 0 ≤ u * (u * Sf (j, m)) := mul_nonneg hu0 uS0
      linarith [e.1]
    · have h1 : (1 + 37 * u) * W ≤ (1 + 37 * u) * ((1 + u) * Sf (j, m)) :=
        mul_le_mul_of_nonneg_left upW (by linarith)
      have e1 : (1 + 37 * u) * ((1 + u) * Sf (j, m)) = (1 + 38 * u) * Sf (j, m) + 37 * (u * (u * Sf (j, m))) := by
        ring
      have e2 : (1 + 37 * u) * W = W + 37 * u * W := by ring
      have e3 : (1 + 39 * u) * Sf (j, m) = (1 + 38 * u) * Sf (j, m) + u * Sf (j, m) := by ring
      linarith [e.2]
  have Hsize : ∀ j m, (run.H c n j m).IsFin →
      (1 - 37 * u) * Ef (j, m) ≤ (run.H c n j m).val ∧ (run.H c n j m).val ≤ (1 + 37 * u) * Ef (j, m) := by
    intro j m Hf
    have eabs : cellSum T X (fun i k => |(err i k).val|) c n j m = Ef (j, m) :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        dsimp only
        rw [abs_of_nonneg (entry c α n β).2.2.1]
    have e := abs_le.1 (Herr j m Hf)
    rw [eabs] at e
    change -(37 * u * Ef (j, m)) ≤ (run.H c n j m).val - Ef (j, m) ∧
      (run.H c n j m).val - Ef (j, m) ≤ 37 * u * Ef (j, m) at e
    have e1 : (1 - 37 * u) * Ef (j, m) = Ef (j, m) - 37 * u * Ef (j, m) := by ring
    have e2 : (1 + 37 * u) * Ef (j, m) = Ef (j, m) + 37 * u * Ef (j, m) := by ring
    exact ⟨by linarith [e.1], by linarith [e.2]⟩
  -- the radius is finite, so are its parts
  have radf : (hullRad M (run.hyp c n) (run.Hmax c n) (run.Gmax c n)).IsFin := rfin
  have r1 := add_rn_isFin_args M radf
  have r2 := add_rn_isFin_args M r1.1
  have hypf : (run.hyp c n).IsFin := (mul_rn_isFin_args M r2.1).1
  have Hmf : (run.Hmax c n).IsFin := (mul_rn_isFin_args M r2.2).1
  have Gmf : (run.Gmax c n).IsFin := (mul_rn_isFin_args M r1.2).2
  have finmax : ∀ (F : Fin (T.d + 1) × Fin (X.d + 1) → Float64Val) (r : Float64Val), r ∈ npMax F → r.IsFin →
      (∀ p, NonNegOrInf (F p)) → ∀ p, (F p).IsFin ∧ (F p).val ≤ r.val := by
    intro F r h hf nn p
    rcases npMax_le h hf p with h1 | h1
    · exact absurd h1 (nn p).1
    · exact h1
  have Gall := finmax _ _ (call.Gmax c n) Gmf fun p => Gnn p.1 p.2
  have Hall := finmax _ _ (call.Hmax c n) Hmf fun p => Hnn p.1 p.2
  have Glow : (1 - 38 * u) * S ≤ (run.Gmax c n).val :=
    le_trans (Gsize pS.1 pS.2 (Gall pS).1).1 (Gall pS).2
  have Gup : (run.Gmax c n).val ≤ (1 + 39 * u) * S := by
    obtain ⟨p, hp⟩ := (call.Gmax c n).1
    rw [hp]
    exact le_trans (Gsize p.1 p.2 (Gall p).1).2
      (mul_le_mul_of_nonneg_left (maxS p (Finset.mem_univ _)) (by linarith))
  have Hlow : (1 - 37 * u) * Q ≤ (run.Hmax c n).val :=
    le_trans (Hsize pE.1 pE.2 (Hall pE).1).1 (Hall pE).2
  have Hup : (run.Hmax c n).val ≤ (1 + 37 * u) * S := by
    obtain ⟨p, hp⟩ := (call.Hmax c n).1
    rw [hp]
    refine le_trans (Hsize p.1 p.2 (Hall p).1).2 (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact le_trans (maxE p (Finset.mem_univ _)) QS
  -- the computed coefficients are at most `(1 + 37 u) S`
  have Bb : ∀ j m, |(run.C c n j m).1.val| ≤ (1 + 37 * u) * S := by
    intro j m
    have h1 := Berr j m
    have h2 : |cellSum T X (fun i k => (a i k).1.val) c n j m| ≤ S := by
      refine le_trans ?_ (maxS (j, m) (Finset.mem_univ _))
      unfold cellSum
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      rw [abs_mul, abs_of_nonneg (ww0 j m α β)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (entry c α n β).2.2.1) (ww0 j m α β)
    have h3 := abs_sub_abs_le_abs_sub (run.C c n j m).1.val (cellSum T X (fun i k => (a i k).1.val) c n j m)
    have e : (1 + 37 * u) * S = S + 37 * u * S := by ring
    linarith
  have maxat : ∃ p : Fin (T.d + 1) × Fin (X.d + 1), mx = (run.C c n p.1 p.2).1.val := by
    obtain ⟨p, hp⟩ := (call.maxB c n).1
    exact ⟨p, by rw [hmx, hp]⟩
  have minat : ∃ p : Fin (T.d + 1) × Fin (X.d + 1), mn = (run.C c n p.1 p.2).1.val := by
    obtain ⟨p, hp⟩ := (call.minB c n).1
    exact ⟨p, by rw [hmn, hp]⟩
  have bmx : |mx| ≤ (1 + 37 * u) * S := by
    obtain ⟨p, hp⟩ := maxat
    rw [hp]; exact Bb _ _
  have bmn : |mn| ≤ (1 + 37 * u) * S := by
    obtain ⟨p, hp⟩ := minat
    rw [hp]; exact Bb _ _
  have mnmx : mn ≤ mx := by
    obtain ⟨p, hp⟩ := maxat
    rw [hp]; exact (Cf p.1 p.2).2.1
  -- the half width of the real part and of the imaginary part
  have dfin : (M.sub_rn (run.maxB c n) (run.minB c n)).IsFin := quiet.difference c n mxf mnf
  have dval : (M.sub_rn (run.maxB c n) (run.minB c n)).val = M.rn (mx - mn) := sub_rn_val M dfin
  have hfin : (halfWidth M (run.maxB c n) (run.minB c n)).IsFin := by
    unfold halfWidth
    rw [div_rn_finite M dfin twof two0, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    have h := abs_val_le_omegaMax dfin
    change |(M.sub_rn (run.maxB c n) (run.minB c n)).val / 2| ≤ omegaMax
    rw [abs_div, abs_two]
    have := abs_nonneg (M.sub_rn (run.maxB c n) (run.minB c n)).val
    linarith
  have hval : (halfWidth M (run.maxB c n) (run.minB c n)).val = M.rn (M.rn (mx - mn) / 2) := by
    unfold halfWidth at hfin ⊢
    rw [div_rn_val M dfin twof hfin, dval]
    rfl
  have hypb : abs ((run.hyp c n).val - |M.rn (M.rn (mx - mn) / 2)|) ≤ 50 * u * |M.rn (M.rn (mx - mn) / 2)| := by
    have h := hypm.2.2 hfin izero.1 izero.2.1 hypf
    rwa [hval] at h
  have arith := hull_arith M (mx := mx) (mn := mn) (S := S) (Q := Q) (isFloat64_val mxf) (isFloat64_val mnf) S0 Q0 QS
    mnmx bmx bmn Glow Gup Hlow Hup (hypm.1.2 hypf) hypb radf (quiet.size_term c n)
  obtain ⟨mid_err, rlow, rup⟩ := arith
  change Q + (mx - mn) / 2 + 894 * u * S ≤ (bernstein_hull.rad M run c n).val at rlow
  change (bernstein_hull.rad M run c n).val ≤ (2 + 1 / 10 ^ 10) * S at rup
  rw [← mval] at mid_err
  set m := (bernstein_hull.mid M run c n).1.val with hm
  set r := (bernstein_hull.rad M run c n).val with hr
  have uS0 : 0 ≤ u * S := mul_nonneg hu0 S0
  have mb : |m| ≤ (1 + 50 * u) * S := by
    have h1 : |(mx + mn) / 2| ≤ (1 + 37 * u) * S := by
      rw [abs_div, abs_two, div_le_iff₀ two_pos]
      have := abs_add_le mx mn
      linarith
    have h2 := abs_sub_abs_le_abs_sub m ((mx + mn) / 2)
    have e : (1 + 50 * u) * S = (1 + 37 * u) * S + 4 * u * S + 9 * (u * S) := by ring
    linarith
  have Cstar : ∀ j m', |cellSum T X coef c n j m' - m| ≤ r - 850 * u * S := by
    intro j m'
    have h1 : |cellSum T X coef c n j m' - cellSum T X (fun i k => (a i k).1.val) c n j m'| ≤ Q := by
      refine le_trans ?_ (maxE (j, m') (Finset.mem_univ _))
      change _ ≤ cellSum T X (fun i k => (err i k).val) c n j m'
      unfold cellSum
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (ww0 j m' α β)]
      refine mul_le_mul_of_nonneg_left ?_ (ww0 j m' α β)
      rw [abs_sub_comm]
      exact (entry c α n β).2.2.2.2.2.2
    have h2 := Berr j m'
    rw [abs_sub_comm] at h2
    have h3 : |(run.C c n j m').1.val - (mx + mn) / 2| ≤ (mx - mn) / 2 := by
      rw [abs_le]
      exact ⟨by linarith [(Cf j m').2.1], by linarith [(Cf j m').2.2]⟩
    have h4 : |(mx + mn) / 2 - m| ≤ 4 * u * S := by rw [abs_sub_comm]; exact mid_err
    have t1 := abs_sub_le (cellSum T X coef c n j m') (cellSum T X (fun i k => (a i k).1.val) c n j m') m
    have t2 := abs_sub_le (cellSum T X (fun i k => (a i k).1.val) c n j m') (run.C c n j m').1.val m
    have t3 := abs_sub_le (run.C c n j m').1.val ((mx + mn) / 2) m
    have e1 : 37 * u * S = 37 * (u * S) := by ring
    have e2 : 4 * u * S = 4 * (u * S) := by ring
    have e3 : 894 * u * S = 894 * (u * S) := by ring
    have e4 : 850 * u * S = 850 * (u * S) := by ring
    linarith
  refine ⟨S, S0, fun j m' => maxS (j, m') (Finset.mem_univ _), ⟨pS.1, pS.2, rfl⟩,
    Cstar, mb, rup, fun t x t1 t2 x1 x2 => ?_⟩
  -- the polynomial is an average of the coefficients
  have res : (2 : ℝ) ^ (-45 : ℤ) * (|m| + r) ≤ 850 * u * S := by
    have e : (2 : ℝ) ^ (-45 : ℤ) = 256 * u := by unfold u; norm_num
    rw [e]
    have h1 : |m| + r ≤ 31 / 10 * S := by
      have h2 : (1 + 50 * u) * S + (2 + 1 / 10 ^ 10) * S ≤ 31 / 10 * S := by
        have h3 : 50 * u ≤ 1 / 100 := by linarith
        have e2 : (1 + 50 * u) * S + (2 + 1 / 10 ^ 10) * S = (3 + 1 / 10 ^ 10 + 50 * u) * S := by ring
        rw [e2]
        exact mul_le_mul_of_nonneg_right (by linarith) S0
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 256 * u by positivity)
    have e3 : 256 * u * (31 / 10 * S) = 7936 / 10 * (u * S) := by ring
    have e4 : 850 * u * S = 850 * (u * S) := by ring
    linarith
  have r850 : 0 ≤ r - 850 * u * S := le_trans (abs_nonneg _) (Cstar pS.1 pS.2)
  obtain ⟨_, _, abT, _, _⟩ := (dataT c).cell
  obtain ⟨_, _, abX, _, _⟩ := (dataX n).cell
  set y := (t - (T.a c : ℝ)) / (T.b c - T.a c) with hy
  set z := (x - (X.a n : ℝ)) / (X.b n - X.a n) with hz
  have y0 : 0 ≤ y := div_nonneg (sub_nonneg.2 t1) (sub_pos.2 abT).le
  have y1 : y ≤ 1 := (div_le_one (sub_pos.2 abT)).2 (by linarith)
  have z0 : 0 ≤ z := div_nonneg (sub_nonneg.2 x1) (sub_pos.2 abX).le
  have z1 : z ≤ 1 := (div_le_one (sub_pos.2 abX)).2 (by linarith)
  have sumB : ∀ (d : ℕ) (y : ℝ), ∑ j : Fin (d + 1), Blossom.basis d j y = 1 := fun d y => by
    rw [Fin.sum_univ_eq_sum_range (fun j => Blossom.basis d j y)]; exact Blossom.sum_basis d y
  have one : ∑ j : Fin (T.d + 1), ∑ m' : Fin (X.d + 1), Blossom.basis T.d j y * Blossom.basis X.d m' z = 1 := by
    rw [← Finset.sum_mul_sum, sumB, sumB, mul_one]
  have diff : cellPoly T X coef c n t x - m = ∑ j : Fin (T.d + 1), ∑ m' : Fin (X.d + 1),
      Blossom.basis T.d j y * Blossom.basis X.d m' z * (cellSum T X coef c n j m' - m) := by
    have e : m = ∑ j : Fin (T.d + 1), ∑ m' : Fin (X.d + 1), Blossom.basis T.d j y * Blossom.basis X.d m' z * m := by
      simp only [← Finset.sum_mul]
      rw [one, one_mul]
    unfold cellPoly
    rw [← hy, ← hz]
    conv_lhs => arg 2; rw [e]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m' _ => by ring
  have bound : |cellPoly T X coef c n t x - m| ≤ r - 850 * u * S := by
    rw [diff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h : ∑ j : Fin (T.d + 1), |∑ m' : Fin (X.d + 1),
          Blossom.basis T.d j y * Blossom.basis X.d m' z * (cellSum T X coef c n j m' - m)|
        ≤ ∑ j : Fin (T.d + 1), ∑ m' : Fin (X.d + 1),
          Blossom.basis T.d j y * Blossom.basis X.d m' z * (r - 850 * u * S) := by
      refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun m' _ => ?_)
      have p := mul_nonneg (Blossom.basis_nonneg (d := T.d) (j := j) y0 y1)
        (Blossom.basis_nonneg (d := X.d) (j := m') z0 z1)
      rw [abs_mul, abs_of_nonneg p]
      exact mul_le_mul_of_nonneg_left (Cstar j m') p
    refine h.trans (le_of_eq ?_)
    simp only [← Finset.sum_mul]
    rw [one, one_mul]
  exact ⟨bound, by linarith⟩

/-! ## The assumptions can be met: one cell, degree 0, all coefficients 0 -/

/-- One cell `[0, 1]`, degree 0, knots 0 and 1. -/
def oneCell : Axis 1 := ⟨fun n => if n = 0 then 0 else 1, 2, 0, fun _ => 0, fun _ => 0, fun _ => 1⟩

lemma oneCell_data (c : Fin 1) :
    BezierData oneCell.k oneCell.nk oneCell.d (oneCell.mu c) (oneCell.a c) (oneCell.b c) := by
  change BezierData (fun n => if n = 0 then 0 else 1) 2 0 0 0 1
  refine ⟨fun m n h => ?_, le_rfl, le_rfl, le_rfl, zero_lt_one, le_rfl, fun j hj r hr => ?_⟩
  · by_cases hm : m = 0
    · subst hm
      simp only [if_pos]
      split <;> norm_num
    · have hn : n ≠ 0 := by omega
      simp only [if_neg hm, if_neg hn, le_refl]
  · have e : exactWeight (fun n => if n = 0 then 0 else 1) 0 0 0 1 j r = 1 := by
      have : r = 0 := by omega
      subst this; rfl
    rw [e]
    have h : (1 : ℤ) < 2 ^ 1022 := one_lt_pow₀ one_lt_two (by norm_num)
    exact ⟨h, h⟩

/-- The weights of that cell: all 1. -/
private def oneWeights : bezier_extraction.Run 0 :=
  ⟨fun _ _ => float64One, fun _ _ => float64One, fun _ _ => float64One⟩

private lemma oneWeights_call (M : ArithModel) :
    oneWeights ∈ bezier_extraction M (fun n => if n = 0 then 0 else 1) 0 0 0 1 := by
  intro j r
  have w : exactWeight (fun n => if n = 0 then 0 else 1) 0 0 0 1 j r = 1 := by
    have : (r : ℕ) = 0 := by omega
    rw [this]
    rfl
  have one : M.div_rn float64One float64One = float64One := by
    change M.div_rn (.finite 1 isFloat64_one) (.finite 1 isFloat64_one) = _
    rw [M.div_rn_fin _ _ _ _ one_ne_zero, div_one, roundRNVal_eq_self M isFloat64_one]
    rfl
  have conv : float64One ∈ fmpzToDouble M 1 := by
    intro _ _
    have hu0 := u_nonneg
    refine ⟨isFin_float64One, ?_, ?_⟩ <;> rw [val_float64One, Int.cast_one] <;> linarith
  rw [w]
  exact ⟨conv, conv, one.symm⟩

lemma mul_rn_zero_of (M : ArithModel) {x y : Float64Val} (hx : x.IsFin) (hy : y.IsFin) (h : x.val * y.val = 0) :
    M.mul_rn x y = float64Zero := by
  rw [mul_rn_finite M hx hy, h]
  exact roundRNVal_eq_self M isFloat64_zero

private lemma add_rn_zero_zero (M : ArithModel) : M.add_rn float64Zero float64Zero = float64Zero := by
  rw [add_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, add_zero]
  exact roundRNVal_eq_self M isFloat64_zero

private lemma leaves (a b c d : Float64Val) :
    leafPairs (.add (.prod a b) (.prod c d)) = [(a, b)] ++ [(c, d)] := by simp [leafPairs]

private lemma complex_one (M : ArithModel) (a b : ComplexF) (ar : a.IsFin) (br : b.IsFin)
    (z1 : a.1.val * b.1.val = 0) (z2 : a.2.val = 0) (z3 : b.2.val = 0) (z4 : a.1.val * b.2.val = 0) :
    IsMatmulComplexResult M (fun _ : Fin (0 + 1) => a) (fun _ => b) (float64Zero, float64Zero) := by
  have nf : a.2.neg.IsFin := by
    have h := ar.2
    revert h
    cases a.2 <;> simp [Float64Val.neg, Float64Val.IsFin]
  have nv : a.2.neg.val = 0 := by
    have h := ar.2
    revert h z2
    cases a.2 <;> simp [Float64Val.neg, Float64Val.IsFin, Float64Val.val]
  have r : (DotTree.add (.prod a.1 b.1) (.prod a.2.neg b.2)).evalRN M = float64Zero := by
    change M.add_rn (M.mul_rn a.1 b.1) (M.mul_rn a.2.neg b.2) = _
    rw [mul_rn_zero_of M ar.1 br.1 z1, mul_rn_zero_of M nf br.2 (by rw [nv, zero_mul]), add_rn_zero_zero]
  have i : (DotTree.add (.prod a.1 b.2) (.prod a.2 b.1)).evalRN M = float64Zero := by
    change M.add_rn (M.mul_rn a.1 b.2) (M.mul_rn a.2 b.1) = _
    rw [mul_rn_zero_of M ar.1 br.2 z4, mul_rn_zero_of M ar.2 br.1 (by rw [z2, zero_mul]), add_rn_zero_zero]
  refine ⟨⟨.add (.prod a.1 b.1) (.prod a.2.neg b.2), ?_, ?_⟩, ⟨.add (.prod a.1 b.2) (.prod a.2 b.1), ?_, ?_⟩⟩
  · rw [leaves]; simp
  · first
      | exact r
      | exact r.symm
  · rw [leaves]; simp
  · first
      | exact i
      | exact i.symm

private lemma real_one (M : ArithModel) (a b : Float64Val) (ha : a.IsFin) (hb : b.IsFin) (z : a.val * b.val = 0) :
    IsMatmulRealResult M (fun _ : Fin (0 + 1) => a) (fun _ => b) float64Zero := by
  have r : (DotTree.prod a b).evalRN M = float64Zero := by
    change M.mul_rn a b = _
    exact mul_rn_zero_of M ha hb z
  refine ⟨.prod a b, by simp [leafPairs], ?_⟩
  first
    | exact r
    | exact r.symm

/-- Finite operands whose moduli are 0 or 1 count no event. -/
private lemma quiet_zero_one (M : ArithModel) (o₁ o₂ : Operand)
    (h₁ : (∀ i, o₁.finite i) ∧ ∀ i, o₁.abs i = 0 ∨ o₁.abs i = 1)
    (h₂ : (∀ i, o₂.finite i) ∧ ∀ i, o₂.abs i = 0 ∨ o₂.abs i = 1) : QuietSum M o₁ o₂ := by
  classical
  refine ⟨⟨"", 0⟩, 0, ?_⟩
  have both : ∀ o ∈ [o₁, o₂], (∀ i, o.finite i) ∧ ∀ i, o.abs i = 0 ∨ o.abs i = 1 := by
    intro o ho
    rcases List.mem_pair.1 ho with rfl | rfl
    · exact h₁
    · exact h₂
  have one : M.mul_rn float64One float64One = float64One := by
    rw [mul_rn_finite M isFin_float64One isFin_float64One, val_float64One, mul_one]
    exact roundRNVal_eq_self M isFloat64_one
  have factor : ∀ o ∈ [o₁, o₂],
      arith.range_monitor_numpy.pymin (RangeEvent.smallestNonzero M o.abs) float64One
        = float64One := by
    intro o ho
    rcases RangeEvent.smallestNonzero_cases M o.abs o.abs_nonneg with ⟨_, e⟩ | ⟨i, ne, _, e⟩
    · rw [e]; unfold arith.range_monitor_numpy.pymin; exact if_pos trivial
    · have h1 : o.abs i = 1 := ((both o ho).2 i).resolve_left ne
      rw [e, h1, roundRNVal_eq_self M isFloat64_one]
      unfold arith.range_monitor_numpy.pymin; exact if_neg (lt_irrefl (1 : ℝ))
  have product : ∀ l : List Operand, (∀ o ∈ l, o ∈ [o₁, o₂]) →
      l.foldl (fun p o => M.mul_rn p
        (arith.range_monitor_numpy.pymin (RangeEvent.smallestNonzero M o.abs) float64One)) float64One
        = float64One := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons o l ih =>
      intro sub
      rw [List.foldl_cons, factor o (sub o List.mem_cons_self), one]
      exact ih fun x hx => sub x (List.mem_cons_of_mem _ hx)
  have small : ¬ Float64Val.lt float64One RangeEvent.TINY := fun h => by
    have h' : (1 : ℝ) < RangeEvent.tiny := h
    linarith [RangeEvent.tiny_lt_one]
  rw [arith.range_monitor_numpy._sum_of_products_def]
  dsimp only
  rw [arith.range_monitor_numpy._event_eq_zero, arith.range_monitor_numpy._event_eq_zero]
  refine ⟨⟨rfl, List.countP_eq_zero.2 fun o ho => ?_⟩, ?_⟩
  · rw [decide_eq_true_eq, not_not]
    exact (both o (List.mem_filter.1 ho).1).1
  · rw [product _ fun o ho => (List.mem_filter.1 ho).1]
    exact if_neg small

private lemma op_real {ι : Type} [Fintype ι] (x : ι → Float64Val) (h : ∀ i, x i = float64One ∨ x i = float64Zero) :
    (∀ i, (Operand.real x).finite i) ∧ ∀ i, (Operand.real x).abs i = 0 ∨ (Operand.real x).abs i = 1 := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · change (x i).IsFin
    rcases h i with e | e <;> rw [e]
    · exact isFin_float64One
    · exact isFin_float64Zero
  · change |(x i).val| = 0 ∨ |(x i).val| = 1
    rcases h i with e | e <;> rw [e]
    · exact Or.inr (by rw [val_float64One, abs_one])
    · exact Or.inl (by rw [val_float64Zero, abs_zero])

private lemma op_complex {ι : Type} [Fintype ι] (A : ι → ComplexF) (h : ∀ i, A i = (float64Zero, float64Zero)) :
    (∀ i, (Operand.complex (fun z => |z.1.val|) (fun _ => abs_nonneg _) A).finite i) ∧
      ∀ i, (Operand.complex (fun z => |z.1.val|) (fun _ => abs_nonneg _) A).abs i = 0 ∨
        (Operand.complex (fun z => |z.1.val|) (fun _ => abs_nonneg _) A).abs i = 1 := by
  have fin : ∀ i, (A i).IsFin := fun i => by rw [h i]; exact ⟨isFin_float64Zero, isFin_float64Zero⟩
  refine ⟨fin, fun i => Or.inl ?_⟩
  refine (if_pos (fin i)).trans ?_
  change |(A i).1.val| = 0
  rw [h i, val_float64Zero, abs_zero]

/-- A run of `bernstein_hull` on zero data in which everything is quiet. -/
lemma zero_run (M : ArithModel) : ∃ run : bernstein_hull.Run oneCell oneCell,
    run ∈ bernstein_hull M oneCell oneCell (fun _ _ => (float64Zero, float64Zero)) (fun _ _ => float64Zero) ∧
    bernstein_hull.Quiet M oneCell oneCell (fun _ _ => (float64Zero, float64Zero)) (fun _ _ => float64Zero) run
      (fun z => |z.1.val|) (fun _ => abs_nonneg _) := by
  let O : Float64Val := float64Zero
  let run : bernstein_hull.Run oneCell oneCell :=
    ⟨fun _ => oneWeights, fun _ => oneWeights, fun _ _ => O, fun _ _ _ => (O, O), fun _ _ _ _ => (O, O),
      fun _ _ _ => O, fun _ _ _ _ => O, fun _ _ _ => O, fun _ _ _ _ => O, fun _ _ => O, fun _ _ => O,
      fun _ _ => O, fun _ _ => O, fun _ _ => O, fun _ _ => O, fun _ _ => O⟩
  have zf : float64Zero.IsFin := isFin_float64Zero
  have of : float64One.IsFin := isFin_float64One
  have zz : ComplexF.IsFin (float64Zero, float64Zero) := ⟨zf, zf⟩
  have oz : ComplexF.IsFin (float64One, float64Zero) := ⟨of, zf⟩
  have sz : ∀ i k, sizeA M run.absA (fun _ _ => float64Zero) i k = float64Zero := fun _ _ => add_rn_zero_zero M
  have two0 : float64Two.val ≠ 0 := by change (2 : ℝ) ≠ 0; exact two_ne_zero
  have sub0 : M.sub_rn float64Zero float64Zero = float64Zero := by
    rw [sub_rn_finite M zf zf, val_float64Zero, sub_zero]
    exact roundRNVal_eq_self M isFloat64_zero
  have half : halfWidth M float64Zero float64Zero = float64Zero := by
    unfold halfWidth
    rw [sub0, div_rn_finite M zf (show float64Two.IsFin from trivial) two0, val_float64Zero, zero_div]
    exact roundRNVal_eq_self M isFloat64_zero
  have zmax : ∀ (ι : Type) [Nonempty ι], float64Zero ∈ npMax (fun _ : ι => float64Zero) := by
    intro ι h
    obtain ⟨i⟩ := h
    exact ⟨⟨i, rfl⟩, Or.inr fun _ => le_refl (0 : ℝ)⟩
  have zmin : ∀ (ι : Type) [Nonempty ι], float64Zero ∈ npMin (fun _ : ι => float64Zero) := by
    intro ι h
    obtain ⟨i⟩ := h
    exact ⟨⟨i, rfl⟩, Or.inr fun _ => le_refl (0 : ℝ)⟩
  have ne : Nonempty (Fin (oneCell.d + 1) × Fin (oneCell.d + 1)) := ⟨(0, 0)⟩
  have call : run ∈ bernstein_hull M oneCell oneCell (fun _ _ => (float64Zero, float64Zero))
      (fun _ _ => float64Zero) := by
    refine
      { wt := fun _ => oneWeights_call M
        wx := fun _ => oneWeights_call M
        absA := fun _ _ => ?_
        inC := fun _ _ _ => ?_
        C := fun _ _ _ _ => ?_
        inG := fun _ _ _ => ?_
        G := fun _ _ _ _ => ?_
        inH := fun _ _ _ => ?_
        H := fun _ _ _ _ => ?_
        maxB := fun _ _ => zmax _
        minB := fun _ _ => zmin _
        imax := fun _ _ => zmax _
        imin := fun _ _ => zmin _
        Gmax := fun _ _ => zmax _
        Hmax := fun _ _ => zmax _
        hyp := fun _ _ => ?_ }
    · intro _ _
      change float64Zero = Float64Val.abs float64Zero
      simp [float64Zero, Float64Val.abs]
    · exact complex_one M (float64One, float64Zero) (float64Zero, float64Zero) oz zz
        (by simp [val_float64Zero]) val_float64Zero val_float64Zero (by simp [val_float64Zero])
    · exact complex_one M (float64Zero, float64Zero) (float64One, float64Zero) zz oz
        (by simp [val_float64Zero]) val_float64Zero val_float64Zero (by simp [val_float64Zero])
    · have h := real_one M float64One float64Zero of zf (by simp [val_float64Zero])
      simp only [sz]
      exact h
    · exact real_one M float64Zero float64One zf of (by simp [val_float64Zero])
    · exact real_one M float64One float64Zero of zf (by simp [val_float64Zero])
    · exact real_one M float64Zero float64One zf of (by simp [val_float64Zero])
    · change float64Zero ∈ hypot0 (halfWidth M float64Zero float64Zero) (halfWidth M float64Zero float64Zero)
      rw [half]
      refine ⟨nonNegOrInf_zero, fun _ => ⟨zf, zf⟩, fun _ _ _ _ => ?_⟩
      simp [val_float64Zero]
  have w1 : ∀ i : Float64Val, i = float64One → i = float64One ∨ i = float64Zero := fun _ h => Or.inl h
  have quot : Monitor.small (float64One.val / float64One.val) float64One = false :=
    (Monitor.small_eq_false _ _).2 fun _ h => by
      rw [val_float64One, abs_one] at h
      exact absurd h (not_lt.2 (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)))
  refine ⟨run, call, ?_⟩
  exact
    { weightsT := fun _ _ _ => quot
      weightsX := fun _ _ _ => quot
      coef1 := quiet_zero_one M _ _ (op_real _ fun _ => Or.inl rfl) (op_complex _ fun _ => rfl)
      coef2 := quiet_zero_one M _ _ (op_complex _ fun _ => rfl) (op_real _ fun _ => Or.inl rfl)
      size1 := quiet_zero_one M _ _ (op_real _ fun _ => Or.inl rfl) (op_real _ fun _ => Or.inr (sz _ _))
      size2 := quiet_zero_one M _ _ (op_real _ fun _ => Or.inr rfl) (op_real _ fun _ => Or.inl rfl)
      err1 := quiet_zero_one M _ _ (op_real _ fun _ => Or.inl rfl) (op_real _ fun _ => Or.inr rfl)
      err2 := quiet_zero_one M _ _ (op_real _ fun _ => Or.inr rfl) (op_real _ fun _ => Or.inl rfl)
      difference := fun _ _ _ _ => by
        change (M.sub_rn float64Zero float64Zero).IsFin
        rw [sub0]; exact zf
      sum := fun _ _ _ _ => by
        change (M.add_rn float64Zero float64Zero).IsFin
        rw [add_rn_zero_zero]; exact zf
      size_term := fun _ _ => (Monitor.small_eq_false _ _).2 fun _ _ => by
        change _ * float64Zero.val = 0
        rw [val_float64Zero, mul_zero] }

/-- All assumptions of `bernstein_hull.contract` at once. -/
example (M : ArithModel) :
    oneCell.d ≤ 12 ∧ (∀ c, BezierData oneCell.k oneCell.nk oneCell.d (oneCell.mu c) (oneCell.a c) (oneCell.b c)) ∧
    NonNegOrInf float64Zero ∧
    (float64Zero.IsFin → float64Zero.IsFin → |float64Zero.val - (0 : ℝ)| ≤ float64Zero.val) ∧
    (∀ z : ComplexF, z.IsFin → z.2.val = 0 → (fun w : ComplexF => |w.1.val|) z = |z.1.val|) ∧
    ∃ run : bernstein_hull.Run oneCell oneCell,
      run ∈ bernstein_hull M oneCell oneCell (fun _ _ => (float64Zero, float64Zero)) (fun _ _ => float64Zero) ∧
      bernstein_hull.Quiet M oneCell oneCell (fun _ _ => (float64Zero, float64Zero)) (fun _ _ => float64Zero) run
        (fun z => |z.1.val|) (fun _ => abs_nonneg _) :=
  ⟨Nat.zero_le _, oneCell_data, nonNegOrInf_zero, fun _ _ => by simp [val_float64Zero], fun _ _ _ => rfl, zero_run M⟩

end bounds.bernstein

end
