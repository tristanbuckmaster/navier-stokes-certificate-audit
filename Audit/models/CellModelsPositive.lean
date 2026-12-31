import Audit.models.cell_models

/-!
# `models/cell_models.py`, `enclose`: a positive `Q'` at a node is not below `10^-300`

Page: `cell_models.md`, section `amplitudes`. Line 228 puts `10^-300` in place of a smaller `Q'`.

`enclose` makes `Q'` in one place (lines 673-675, with `param_map`, `holds/covers.py`). There are three ways.
* Pieces of kind 2: `Q' = cos v'`, the cosine of the card at the node `v'` of the angle.
* Pieces of kind 1: `Q' = rho' / r'`, where `rho' = v'` is the node of the outer variable.
* Pieces of kind 0: `Q' = rho' / r'`, where `rho' = lo + (hi - lo) y'` lies between two curves.

A node is `v' = s' (b - a)/2 + (b + a)/2`, all rounded.

The idea. Call a number *floored* if it is 0 or not smaller than a fixed power of two. A sum of two floored doubles
is floored again, because both are multiples of one power of two. Products, quotients and roots keep the property.
So every number on the way to `rho'` is floored. For the cosine: no double is nearer to `π/2` than about
`6·10^-17`.

A value that is not finite has `val = 0`. So the statements claim nothing for it.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

namespace positive

/-! ### Floored numbers -/

/-- `x` is 0 or of size at least `2^-k`. -/
def Floor (k : ℕ) (x : ℝ) : Prop := x = 0 ∨ (2 : ℝ) ^ (-(k : ℤ)) ≤ |x|

lemma Floor.mono {k l : ℕ} {x : ℝ} (h : Floor k x) (kl : k ≤ l) : Floor l x :=
  h.imp_right fun h => (zpow_le_zpow_right₀ one_le_two (by omega)).trans h

lemma val_nf {x : Float64Val} (h : ¬x.IsFin) : x.val = 0 := by
  cases x with
  | finite y hy => exact absurd trivial h
  | posInf => rfl
  | negInf => rfl
  | nan => rfl

lemma unb_val (x : Float64Val) : IsFloat64Unbounded x.val := by
  by_cases h : x.IsFin
  · exact isFloat64Unbounded_val h
  · rw [val_nf h]; exact isFloat64Unbounded_zero

/-- Rounding keeps the floor. -/
lemma floor_rn (M : ArithModel) {k : ℕ} {x : ℝ} (hk : k ≤ 1074) (h : Floor k x) : Floor k (M.rn x) := by
  rcases h with rfl | h
  · exact Or.inl (rn_zero M)
  · right
    rw [← rn_abs]
    exact le_rn_of_le M (isFloat64Unbounded_zpow (by omega)) h

/-- A floored double has a large exponent. -/
lemma exp_ge {k : ℕ} {m e : ℤ} (hm : |m| ≤ 2 ^ 53 - 1) (h : (2 : ℝ) ^ (-(k : ℤ)) ≤ |(m : ℝ) * (2 : ℝ) ^ e|) :
    -((k : ℤ) + 52) ≤ e := by
  by_contra hc
  have e1 : 53 + e ≤ -(k : ℤ) := by omega
  have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
    have : |m| < 2 ^ 53 := by omega
    exact_mod_cast this
  have e2 : |(m : ℝ) * (2 : ℝ) ^ e| < (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [abs_mul, abs_of_pos (zpow_pos (two_pos (α := ℝ)) e)]
    calc |(m : ℝ)| * (2 : ℝ) ^ e < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e :=
          mul_lt_mul_of_pos_right hm' (zpow_pos two_pos e)
      _ = (2 : ℝ) ^ (53 + e) := (zpow_add₀ two_ne_zero _ _).symm
      _ ≤ _ := zpow_le_zpow_right₀ one_le_two e1
  exact absurd h (not_le.2 e2)

/-- A floored double is a multiple of a power of two. -/
lemma multiple {k : ℕ} {y : ℝ} (hy : IsFloat64Unbounded y) (h : Floor k y) :
    ∃ n : ℤ, y = (n : ℝ) * (2 : ℝ) ^ (-((k + 52 : ℕ) : ℤ)) := by
  obtain ⟨m, e, hm, _, rfl⟩ := hy
  rcases h with h | h
  · exact ⟨0, by rw [h]; simp⟩
  · have he := exp_ge hm h
    refine ⟨m * 2 ^ (e + ((k + 52 : ℕ) : ℤ)).toNat, ?_⟩
    push_cast
    rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (two_ne_zero (α := ℝ))]
    congr 2
    omega

lemma floor_int_mul (n : ℤ) (k : ℕ) : Floor k ((n : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) := by
  by_cases h : n = 0
  · left; simp [h]
  · right
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos two_pos _
    rw [abs_mul, abs_of_pos h2]
    exact le_mul_of_one_le_left h2.le h1

lemma floor_add_real {k : ℕ} {x y : ℝ} (hx : IsFloat64Unbounded x) (hy : IsFloat64Unbounded y)
    (fx : Floor k x) (fy : Floor k y) : Floor (k + 52) (x + y) := by
  obtain ⟨n, hn⟩ := multiple hx fx
  obtain ⟨m, hm⟩ := multiple hy fy
  have h := floor_int_mul (n + m) (k + 52)
  rw [Int.cast_add, add_mul, ← hn, ← hm] at h
  exact h

lemma floor_neg {k : ℕ} {x : ℝ} (h : Floor k x) : Floor k (-x) := by
  unfold Floor at *
  rwa [neg_eq_zero, abs_neg]

/-! ### The operations -/

lemma floor_add (M : ArithModel) {k : ℕ} {a b : Float64Val} (hk : k + 52 ≤ 1074) (fa : Floor k a.val)
    (fb : Floor k b.val) : Floor (k + 52) (M.add_rn a b).val := by
  by_cases f : (M.add_rn a b).IsFin
  · rw [add_rn_val M f]
    exact floor_rn M hk (floor_add_real (unb_val a) (unb_val b) fa fb)
  · exact Or.inl (val_nf f)

lemma floor_sub (M : ArithModel) {k : ℕ} {a b : Float64Val} (hk : k + 52 ≤ 1074) (fa : Floor k a.val)
    (fb : Floor k b.val) : Floor (k + 52) (M.sub_rn a b).val := by
  by_cases f : (M.sub_rn a b).IsFin
  · rw [sub_rn_val M f, sub_eq_add_neg]
    exact floor_rn M hk (floor_add_real (unb_val a) (isFloat64Unbounded_neg (unb_val b)) fa (floor_neg fb))
  · exact Or.inl (val_nf f)

lemma floor_mul (M : ArithModel) {k l : ℕ} {a b : Float64Val} (hk : k + l ≤ 1074) (fa : Floor k a.val)
    (fb : Floor l b.val) : Floor (k + l) (M.mul_rn a b).val := by
  by_cases f : (M.mul_rn a b).IsFin
  · rw [mul_rn_val M f]
    refine floor_rn M hk ?_
    rcases fa with h | h
    · left; rw [h, zero_mul]
    rcases fb with h' | h'
    · left; rw [h', mul_zero]
    right
    rw [abs_mul, show (-((k + l : ℕ) : ℤ)) = -(k : ℤ) + -(l : ℤ) by push_cast; ring, zpow_add₀ two_ne_zero]
    exact mul_le_mul h h' (zpow_nonneg zero_le_two _) (abs_nonneg _)
  · exact Or.inl (val_nf f)

lemma floor_sqrt (M : ArithModel) {k : ℕ} {a : Float64Val} (hk : k ≤ 1074) (fa : Floor (2 * k) a.val) :
    Floor k (M.sqrt_rn a).val := by
  by_cases f : (M.sqrt_rn a).IsFin
  · rw [sqrt_rn_val M f]
    refine floor_rn M hk ?_
    have a0 := (sqrt_rn_isFin_args M f).2
    rcases fa with h | h
    · left; rw [h, Real.sqrt_zero]
    right
    rw [abs_of_nonneg a0] at h
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h)
    rw [sq, ← zpow_add₀ (two_ne_zero (α := ℝ))]
    congr 1
    push_cast; ring
  · exact Or.inl (val_nf f)

/-- A quotient with a divisor of size at most `2^l`. -/
lemma floor_div (M : ArithModel) {k l : ℕ} {a b : Float64Val} (hk : k + l ≤ 1074) (fa : Floor k a.val)
    (bl : |b.val| ≤ (2 : ℝ) ^ (l : ℤ)) : Floor (k + l) (M.div_rn a b).val := by
  by_cases f : (M.div_rn a b).IsFin
  swap
  · exact Or.inl (val_nf f)
  have af := div_rn_isFin_left M f
  by_cases bf : b.IsFin
  · rw [div_rn_val M af bf f]
    refine floor_rn M hk ?_
    have b0 := div_rn_ne_zero M af bf f
    rcases fa with h | h
    · left; rw [h, zero_div]
    right
    rw [abs_div, show (-((k + l : ℕ) : ℤ)) = -(k : ℤ) - (l : ℤ) by push_cast; ring, zpow_sub₀ two_ne_zero]
    exact div_le_div₀ (abs_nonneg _) h (abs_pos.2 b0) bl
  · left
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin af
    cases b with
    | finite y hy => exact absurd trivial bf
    | posInf => rw [M.div_rn_fin_posInf]; rfl
    | negInf => rw [M.div_rn_fin_negInf]; rfl
    | nan => rw [M.div_rn_nan_right]; rfl

/-! ### The node of an interval -/

/-- Half of a number (line `(col(4) - col(3)) / 2` of `param_map`). -/
noncomputable def half (M : ArithModel) (x : Float64Val) : Float64Val := M.div_rn x float64Two

/-- `s * ((b - a) / 2) + (b + a) / 2`, the node of `[a, b]` for the number `s` in `[-1, 1]`. -/
noncomputable def node (M : ArithModel) (s a b : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn s (half M (M.sub_rn b a))) (half M (M.add_rn b a))

lemma floor_half (M : ArithModel) {k : ℕ} {x : Float64Val} (hk : k + 1 ≤ 1074) (fx : Floor k x.val) :
    Floor (k + 1) (half M x).val :=
  floor_div M hk fx (by rw [val_float64Two]; norm_num)

/-- Half of a floored double is a double. -/
lemma unb_half {k : ℕ} {x : ℝ} (hx : IsFloat64Unbounded x) (fx : Floor k x) (hk : k ≤ 1000) :
    IsFloat64Unbounded (x / 2) := by
  obtain ⟨m, e, hm, _, rfl⟩ := hx
  rcases fx with h | h
  · rw [h, zero_div]; exact isFloat64Unbounded_zero
  · have he := exp_ge hm h
    refine ⟨m, e - 1, hm, by omega, ?_⟩
    rw [zpow_sub_one₀ (two_ne_zero (α := ℝ))]
    ring

/-- For `0 <= a <= b` the node is floored, whatever the number `s` is. No property of the cosine of NumPy that makes
`s` is used. -/
lemma floor_node (M : ArithModel) {k : ℕ} {a b : Float64Val} (hk : k + 106 ≤ 1000) (a0 : 0 ≤ a.val)
    (ab : a.val ≤ b.val) (fa : Floor k a.val) (fb : Floor k b.val) (s : Float64Val) :
    Floor (k + 106) (node M s a b).val := by
  have fh : Floor (k + 52 + 1) (half M (M.sub_rn b a)).val :=
    floor_half M (by omega) (floor_sub M (by omega) fb fa)
  have fm : Floor (k + 52 + 1) (half M (M.add_rn b a)).val :=
    floor_half M (by omega) (floor_add M (by omega) fb fa)
  unfold node
  rcases le_total (1 / 2 : ℝ) |s.val| with big | small
  · have fs : Floor 1 s.val := Or.inr (le_trans (by norm_num) big)
    have fp := floor_mul M (by omega) fs fh
    exact (floor_add M (k := k + 54) (by omega) (fp.mono (by omega)) (fm.mono (by omega))).mono (by omega)
  · by_cases f : (M.add_rn (M.mul_rn s (half M (M.sub_rn b a))) (half M (M.add_rn b a))).IsFin
    swap
    · exact Or.inl (val_nf f)
    have args := add_rn_isFin_args M f
    have hf := (mul_rn_isFin_args M args.1).2
    have mf := args.2
    have subf : (M.sub_rn b a).IsFin := div_rn_isFin_left M hf
    have addf : (M.add_rn b a).IsFin := div_rn_isFin_left M mf
    have hv : (half M (M.sub_rn b a)).val = M.rn (M.rn (b.val - a.val) / 2) := by
      unfold half at hf ⊢
      rw [div_rn_val M subf isFin_float64Two hf, val_float64Two, sub_rn_val M subf]
    have mv : (half M (M.add_rn b a)).val = M.rn (M.rn (b.val + a.val) / 2) := by
      unfold half at mf ⊢
      rw [div_rn_val M addf isFin_float64Two mf, val_float64Two, add_rn_val M addf]
    have h0 : 0 ≤ (half M (M.sub_rn b a)).val := by
      rw [hv]; exact rn_nonneg M (div_nonneg (rn_nonneg M (by linarith)) zero_le_two)
    have m0 : 0 ≤ (half M (M.add_rn b a)).val := by
      rw [mv]; exact rn_nonneg M (div_nonneg (rn_nonneg M (by linarith)) zero_le_two)
    have hm : (half M (M.sub_rn b a)).val ≤ (half M (M.add_rn b a)).val := by
      rw [hv, mv]
      exact rn_mono M (div_le_div_of_nonneg_right (rn_mono M (by linarith)) zero_le_two)
    have um : IsFloat64Unbounded ((half M (M.add_rn b a)).val / 2) :=
      unb_half (unb_val _) fm (by omega)
    have pb : |(M.mul_rn s (half M (M.sub_rn b a))).val| ≤ (half M (M.add_rn b a)).val / 2 := by
      rw [mul_rn_val M args.1]
      refine abs_rn_le_of_abs_le M um ?_
      rw [abs_mul, abs_of_nonneg h0]
      have := mul_le_mul small hm h0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have low : (half M (M.add_rn b a)).val / 2 ≤
        (M.add_rn (M.mul_rn s (half M (M.sub_rn b a))) (half M (M.add_rn b a))).val := by
      rw [add_rn_val M f]
      refine le_rn_of_le M um ?_
      have := (abs_le.1 pb).1
      linarith
    rcases fm with z | big
    · left
      have hz : (half M (M.sub_rn b a)).val = 0 := le_antisymm (hm.trans_eq z) h0
      have pz : (M.mul_rn s (half M (M.sub_rn b a))).val = 0 := by
        rw [mul_rn_val M args.1, hz, mul_zero, rn_zero]
      rw [add_rn_val M f, pz, z, add_zero, rn_zero]
    · right
      rw [abs_of_nonneg m0] at big
      refine le_trans ?_ (le_trans low (le_abs_self _))
      refine le_trans (zpow_le_zpow_right₀ one_le_two
        (show -((k + 106 : ℕ) : ℤ) ≤ -((k + 52 + 1 : ℕ) : ℤ) - 1 by omega)) ?_
      rw [zpow_sub_one₀ (two_ne_zero (α := ℝ)), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right big zero_le_two

/-- The ends of a piece after a halving (`_halves`): the middle lies between them and keeps a floor. So the two
halves are intervals as before, with a floor one step lower. -/
lemma floor_mid (M : ArithModel) {k : ℕ} {a b : Float64Val} (hk : k + 1 ≤ 1000) (a0 : 0 ≤ a.val)
    (ab : a.val ≤ b.val) (fb : Floor k b.val) (f : (half M (M.add_rn a b)).IsFin) :
    a.val ≤ (half M (M.add_rn a b)).val ∧ (half M (M.add_rn a b)).val ≤ b.val ∧
      Floor (k + 1) (half M (M.add_rn a b)).val := by
  have addf : (M.add_rn a b).IsFin := div_rn_isFin_left M f
  have mv : (half M (M.add_rn a b)).val = M.rn (M.rn (a.val + b.val) / 2) := by
    unfold half at f ⊢
    rw [div_rn_val M addf isFin_float64Two f, val_float64Two, add_rn_val M addf]
  have dbl : ∀ x : Float64Val, IsFloat64Unbounded (2 * x.val) := by
    intro x
    obtain ⟨m, e, hm, he, hx⟩ := unb_val x
    refine ⟨m, e + 1, hm, by omega, ?_⟩
    rw [hx, zpow_add_one₀ (two_ne_zero (α := ℝ))]; ring
  have lo : 2 * a.val ≤ M.rn (a.val + b.val) := le_rn_of_le M (dbl a) (by linarith)
  have hi : M.rn (a.val + b.val) ≤ 2 * b.val := rn_le_of_le M (dbl b) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [mv]; exact le_rn_of_le M (unb_val a) (by linarith)
  · rw [mv]; exact rn_le_of_le M (unb_val b) (by linarith)
  · rcases fb with z | big
    · left
      have az : a.val = 0 := le_antisymm (ab.trans_eq z) a0
      rw [mv, z, az, add_zero, rn_zero, zero_div, rn_zero]
    · right
      have b0 : 0 ≤ b.val := a0.trans ab
      rw [abs_of_nonneg b0] at big
      have um : IsFloat64Unbounded (b.val / 2) := unb_half (unb_val b) (Or.inr (by rwa [abs_of_nonneg b0])) (by omega)
      have bs : b.val ≤ M.rn (a.val + b.val) := le_rn_of_le M (unb_val b) (by linarith)
      have low : b.val / 2 ≤ (half M (M.add_rn a b)).val := by
        rw [mv]; exact le_rn_of_le M um (by linarith)
      refine le_trans ?_ (le_trans low (le_abs_self _))
      rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega, zpow_sub_one₀ (two_ne_zero (α := ℝ)),
        ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right big zero_le_two

/-! ### Pieces of kind 2: the cosine -/

/-- No double is nearer to `π/2` than `6·10^-17`. -/
lemma pi_gap {v : ℝ} (hv : IsFloat64Unbounded v) (h1 : 1 ≤ v) : 6 / 10 ^ 17 ≤ |Real.pi / 2 - v| := by
  obtain ⟨n, hn⟩ := multiple (k := 0) hv (Or.inr (by rw [abs_of_nonneg (by linarith)]; simpa using h1))
  have e : (2 : ℝ) ^ (-((0 + 52 : ℕ) : ℤ)) = 1 / 4503599627370496 := by norm_num
  rw [e] at hn
  have lo := Real.pi_gt_d20
  have hi := Real.pi_lt_d20
  rcases le_or_gt n 7074237752028440 with h | h
  · have h' : (n : ℝ) ≤ 7074237752028440 := by exact_mod_cast h
    have : v ≤ 7074237752028440 * (1 / 4503599627370496) := by
      rw [hn]; exact mul_le_mul_of_nonneg_right h' (by norm_num)
    refine le_trans ?_ (le_abs_self _)
    norm_num at this lo ⊢
    linarith
  · have h' : (7074237752028441 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (7074237752028441 : ℤ) ≤ n by omega)
    have : 7074237752028441 * (1 / 4503599627370496) ≤ v := by
      rw [hn]; exact mul_le_mul_of_nonneg_right h' (by norm_num)
    refine le_trans ?_ (neg_le_abs _)
    norm_num at this hi ⊢
    linarith

/-- The cosine of a double of size at most 4 is not small. -/
lemma cos_floor {v : ℝ} (hv : IsFloat64Unbounded v) (h4 : |v| ≤ 4) : 3 / 10 ^ 17 ≤ |Real.cos v| := by
  have hw := isFloat64Unbounded_abs hv
  rw [← Real.cos_abs]
  set w := |v| with hwdef
  have w0 : 0 ≤ w := abs_nonneg v
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_d2
  rcases le_total w 1 with h1 | h1
  · have c := Real.one_sub_sq_div_two_le_cos (x := w)
    have : w ^ 2 ≤ 1 := pow_le_one₀ w0 h1
    refine le_trans ?_ (le_abs_self _)
    have : (3 : ℝ) / 10 ^ 17 ≤ 1 / 2 := by norm_num
    linarith
  rcases le_total w Real.pi with h2 | h2
  · have gap := pi_gap hw h1
    rw [← Real.sin_pi_div_two_sub]
    have key : ∀ d : ℝ, 0 ≤ d → d ≤ Real.pi / 2 → 6 / 10 ^ 17 ≤ d → 3 / 10 ^ 17 ≤ Real.sin d := by
      intro d d0 d1 d2
      refine le_trans ?_ (Real.mul_le_sin d0 d1)
      have : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith
      have := mul_le_mul this d2 (by norm_num) (div_nonneg zero_le_two Real.pi_pos.le)
      refine le_trans (le_of_eq ?_) this
      ring
    rcases le_total 0 (Real.pi / 2 - w) with s | s
    · rw [abs_of_nonneg s] at gap
      exact le_trans (key _ s (by linarith) gap) (le_abs_self _)
    · rw [abs_of_nonpos s] at gap
      refine le_trans (key _ (neg_nonneg.2 s) (by linarith) gap) ?_
      rw [Real.sin_neg]; exact neg_le_abs _
  · have c := Real.one_sub_sq_div_two_le_cos (x := w - Real.pi)
    rw [Real.cos_sub_pi] at c
    have : (w - Real.pi) ^ 2 ≤ (43 / 50) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by have := Real.pi_gt_d2; norm_num at this ⊢; linarith) 2
    refine le_trans ?_ (neg_le_abs _)
    have : (3 : ℝ) / 10 ^ 17 ≤ 1 - (43 / 50) ^ 2 / 2 := by norm_num
    linarith

lemma round_bound (M : ArithModel) {x B : ℝ} (hB : IsFloat64 B) (h : |x| ≤ B) :
    (roundRNVal M.rn M.rn_mem x).IsFin ∧ |(roundRNVal M.rn M.rn_mem x).val| ≤ B := by
  have r := abs_rn_le_of_abs_le M hB.1 h
  have f : (roundRNVal M.rn M.rn_mem x).IsFin :=
    (roundRNVal_isFin_iff M).2 (r.trans ((le_abs_self B).trans hB.2))
  exact ⟨f, by rw [roundRNVal_val M f]; exact r⟩

lemma double_of (m e : ℤ) (hm : |m| ≤ 2 ^ 53 - 1) (lo : -1074 ≤ e) (hi : e ≤ 971) {x : ℝ}
    (h : x = (m : ℝ) * (2 : ℝ) ^ e) : IsFloat64 x := h ▸ isFloat64_dyadic hm lo hi

/-- The node of an angle is small. -/
lemma node_small (M : ArithModel) {s a b : Float64Val} (sf : s.IsFin) (s1 : |s.val| ≤ 9 / 8) (af : a.IsFin)
    (a1 : |a.val| ≤ 8 / 5) (bf : b.IsFin) (b1 : |b.val| ≤ 8 / 5) :
    (node M s a b).IsFin ∧ |(node M s a b).val| ≤ 4 := by
  have d134 : IsFloat64 (13 / 4 : ℝ) := double_of 13 (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d138 : IsFloat64 (13 / 8 : ℝ) := double_of 13 (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d117 : IsFloat64 (117 / 64 : ℝ) := double_of 117 (-6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d4 : IsFloat64 (4 : ℝ) := double_of 4 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have halve : ∀ x : Float64Val, x.IsFin → |x.val| ≤ 13 / 4 →
      (half M x).IsFin ∧ |(half M x).val| ≤ 13 / 8 := by
    intro x xf x1
    unfold half
    rw [div_rn_finite M xf isFin_float64Two (by rw [val_float64Two]; norm_num), val_float64Two]
    refine round_bound M d138 ?_
    rw [abs_div, abs_two]; linarith
  have sub : (M.sub_rn b a).IsFin ∧ |(M.sub_rn b a).val| ≤ 13 / 4 := by
    rw [sub_rn_finite M bf af]
    refine round_bound M d134 ((abs_sub _ _).trans ?_)
    linarith
  have add : (M.add_rn b a).IsFin ∧ |(M.add_rn b a).val| ≤ 13 / 4 := by
    rw [add_rn_finite M bf af]
    refine round_bound M d134 ((abs_add_le _ _).trans ?_)
    linarith
  have h := halve _ sub.1 sub.2
  have m := halve _ add.1 add.2
  have p : (M.mul_rn s (half M (M.sub_rn b a))).IsFin ∧ |(M.mul_rn s (half M (M.sub_rn b a))).val| ≤ 117 / 64 := by
    rw [mul_rn_finite M sf h.1]
    refine round_bound M d117 ?_
    rw [abs_mul]
    exact (mul_le_mul s1 h.2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  unfold node
  rw [add_rn_finite M p.1 m.1]
  refine round_bound M d4 ((abs_add_le _ _).trans ?_)
  linarith [p.2, m.2]

/-- `torch.cos` on the card: a relative error `e` (N11: 2 units in the last place, so `e = 6 u` is enough). -/
def card_cos (e : ℝ) (x : Float64Val) : Prog Float64Val := Lib.rel x.IsFin e (Real.cos x.val)

lemma exists_card_cos {e : ℝ} (he : u ≤ e) (x : Float64Val) : ∃ r, r ∈ card_cos e x := Lib.exists_rel he

/-- Pieces of kind 2: a positive cosine of the node is at least `10^-17`. -/
theorem polar_Q (M : ArithModel) {s a b q : Float64Val} (sf : s.IsFin) (s1 : |s.val| ≤ 9 / 8) (af : a.IsFin)
    (a1 : |a.val| ≤ 8 / 5) (bf : b.IsFin) (b1 : |b.val| ≤ 8 / 5) {e : ℝ} (_e0 : 0 ≤ e) (e1 : e ≤ 1 / 2)
    (call : q ∈ card_cos e (node M s a b)) : q.IsFin ∧ (0 < q.val → 1 / 10 ^ 17 ≤ q.val) := by
  have n := node_small M sf s1 af a1 bf b1
  have c := cos_floor (unb_val (node M s a b)) n.2
  set y := Real.cos (node M s a b).val with hy
  have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ 3 / 10 ^ 17 :=
    (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -60 by norm_num)).trans (by norm_num)
  have big : |y| ≤ omegaMax / 2 := by
    have h1 := Real.abs_cos_le_one (node M s a b).val
    have h2 := two_le_omegaMax
    rw [← hy] at h1
    linarith
  obtain ⟨qf, err⟩ := call n.1 (Or.inr (tiny.trans c)) big
  refine ⟨qf, fun q0 => ?_⟩
  have err' : |q.val - y| ≤ 1 / 2 * |y| := err.trans (mul_le_mul_of_nonneg_right e1 (abs_nonneg _))
  have h := abs_le.1 err'
  have num : (1 : ℝ) / 10 ^ 17 ≤ 1 / 2 * (3 / 10 ^ 17) := by norm_num
  rcases le_total 0 y with y0 | y0
  · rw [abs_of_nonneg y0] at h c
    linarith [h.1]
  · rw [abs_of_nonpos y0] at h
    linarith [h.2]

/-! ### Pieces of kind 0 and 1: the quotient -/

/-- `curve(kind, c)` of `param_map` at `v`, for the kinds 0 (constant), 1 (line) and 2 (circle). -/
noncomputable def curve (M : ArithModel) (kind : ℕ) (c v : Float64Val) : Float64Val :=
  if kind = 0 then M.add_rn (M.mul_rn v float64Zero) c
  else if kind = 1 then M.mul_rn v c
  else M.sqrt_rn (M.sub_rn (M.add_rn (M.mul_rn v float64Zero) (M.mul_rn c c)) (M.mul_rn v v))

/-- `lo + (hi - lo) * inner`. -/
noncomputable def width (M : ArithModel) (lo hi y : Float64Val) : Float64Val :=
  M.add_rn lo (M.mul_rn (M.sub_rn hi lo) y)

/-- `sqrt(rho * rho + z * z)`. -/
noncomputable def radius (M : ArithModel) (rho z : Float64Val) : Float64Val :=
  M.sqrt_rn (M.add_rn (M.mul_rn rho rho) (M.mul_rn z z))

/-- `rho / r`. -/
noncomputable def Q_cart (M : ArithModel) (rho z : Float64Val) : Float64Val := M.div_rn rho (radius M rho z)

/-- `outer * 0 + c` is `c`. -/
lemma floor_const (M : ArithModel) {k : ℕ} (hk : k ≤ 1074) (v : Float64Val) {c : Float64Val} (fc : Floor k c.val) :
    Floor k (M.add_rn (M.mul_rn v float64Zero) c).val := by
  by_cases f : (M.add_rn (M.mul_rn v float64Zero) c).IsFin
  swap
  · exact Or.inl (val_nf f)
  have z : (M.mul_rn v float64Zero).val = 0 := by
    have g := (add_rn_isFin_args M f).1
    rw [mul_rn_val M g, val_float64Zero, mul_zero, rn_zero]
  rw [add_rn_val M f, z, zero_add]
  exact floor_rn M hk fc

lemma floor_curve (M : ArithModel) (kind : ℕ) {c v : Float64Val} (fc : Floor 200 c.val) (fv : Floor 406 v.val) :
    Floor 632 (curve M kind c v).val := by
  unfold curve
  split_ifs
  · exact (floor_const M (by norm_num) v fc).mono (by norm_num)
  · exact (floor_mul M (by norm_num) fv fc).mono (by norm_num)
  · have cc : Floor 812 (M.add_rn (M.mul_rn v float64Zero) (M.mul_rn c c)).val :=
      (floor_const M (by norm_num) v (floor_mul M (by norm_num) fc fc)).mono (by norm_num)
    have vv : Floor 812 (M.mul_rn v v).val := floor_mul M (by norm_num) fv fv
    exact (floor_sqrt M (k := 432) (by norm_num) (floor_sub M (by norm_num) cc vv)).mono (by norm_num)

/-- A quotient `rho / r` with `rho` floored and `r <= 2^100`: if it is positive, it is at least `10^-300`. -/
lemma cart_Q (M : ArithModel) {rho z : Float64Val} (frho : Floor 855 rho.val)
    (rb : (radius M rho z).val ≤ 2 ^ 100) (q0 : 0 < (Q_cart M rho z).val) :
    1 / 10 ^ 300 ≤ (Q_cart M rho z).val := by
  have r0 : 0 ≤ (radius M rho z).val := by
    unfold radius
    by_cases f : (M.sqrt_rn (M.add_rn (M.mul_rn rho rho) (M.mul_rn z z))).IsFin
    · rw [sqrt_rn_val M f]; exact rn_nonneg M (Real.sqrt_nonneg _)
    · rw [val_nf f]
  have fq : Floor (855 + 100) (Q_cart M rho z).val := by
    refine floor_div M (by norm_num) frho ?_
    rw [abs_of_nonneg r0, zpow_natCast]; exact rb
  rcases fq with h | h
  · exact absurd h q0.ne'
  rw [abs_of_pos q0] at h
  refine le_trans ?_ h
  rw [zpow_neg, zpow_natCast, ← one_div]
  refine one_div_le_one_div_of_le (pow_pos two_pos _) ?_
  calc (2 : ℝ) ^ (855 + 100) ≤ (2 : ℝ) ^ (33 * 30) := pow_le_pow_right₀ one_le_two (by norm_num)
    _ = ((2 : ℝ) ^ 33) ^ 30 := pow_mul _ _ _
    _ ≤ ((10 : ℝ) ^ 10) ^ 30 := pow_le_pow_left₀ (pow_nonneg zero_le_two _) (by norm_num) _
    _ = (10 : ℝ) ^ 300 := (pow_mul _ _ _).symm

/-! ### All three ways -/

/-- The ends of a row: `0 <= a <= b`, and each is 0 or at least `2^-300`. -/
structure Ends (a b : Float64Val) : Prop where
  nonneg : 0 ≤ a.val
  le : a.val ≤ b.val
  floor_a : Floor 300 a.val
  floor_b : Floor 300 b.val

/-- `q` is a `Q'` that `enclose` can make: the three ways. `s`, `s2` are the Chebyshev zeros, any doubles (for
kind 2 of size at most `9/8`); `a`, `b` the ends of the outer variable; `u0`, `u1` those of the inner variable;
`clo`, `chi` the numbers of the two curves. The bound `r' <= 2^100` is item 8 of "Why" of `enclose`. -/
def NodeQ (M : ArithModel) (q : Float64Val) : Prop :=
  (∃ s a b : Float64Val, ∃ e : ℝ, (s.IsFin ∧ |s.val| ≤ 9 / 8) ∧ (a.IsFin ∧ |a.val| ≤ 8 / 5) ∧
      (b.IsFin ∧ |b.val| ≤ 8 / 5) ∧ (0 ≤ e ∧ e ≤ 1 / 2) ∧ q ∈ card_cos e (node M s a b)) ∨
  (∃ s a b z : Float64Val, Ends a b ∧ (radius M (node M s a b) z).val ≤ 2 ^ 100 ∧ q = Q_cart M (node M s a b) z) ∨
  (∃ s a b s2 u0 u1 clo chi : Float64Val, ∃ klo khi : ℕ, Ends a b ∧
      (0 ≤ u0.val ∧ u0.val ≤ u1.val ∧ Floor 13 u0.val ∧ Floor 13 u1.val) ∧ Floor 200 clo.val ∧ Floor 200 chi.val ∧
      (radius M (width M (curve M klo clo (node M s a b)) (curve M khi chi (node M s a b)) (node M s2 u0 u1))
        (node M s a b)).val ≤ 2 ^ 100 ∧
      q = Q_cart M (width M (curve M klo clo (node M s a b)) (curve M khi chi (node M s a b)) (node M s2 u0 u1))
        (node M s a b))

/-- **A positive `Q'` of `enclose` is not below `10^-300`.** -/
theorem enclose_Q (M : ArithModel) {q : Float64Val} (h : NodeQ M q) (q0 : 0 < q.val) : 1 / 10 ^ 300 ≤ q.val := by
  rcases h with ⟨s, a, b, e, hs, ha, hb, he, call⟩ | ⟨s, a, b, z, E, rb, rfl⟩ |
    ⟨s, a, b, s2, u0, u1, clo, chi, klo, khi, E, hu, fclo, fchi, rb, rfl⟩
  · have h := (polar_Q M hs.1 hs.2 ha.1 ha.2 hb.1 hb.2 he.1 he.2 call).2 q0
    exact le_trans (one_div_le_one_div_of_le (pow_pos (by norm_num) _)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 17 ≤ 300))) h
  · have fv : Floor 406 (node M s a b).val :=
      floor_node M (by norm_num) E.nonneg E.le E.floor_a E.floor_b s
    exact cart_Q M (fv.mono (by norm_num)) rb q0
  · have fv : Floor 406 (node M s a b).val :=
      floor_node M (by norm_num) E.nonneg E.le E.floor_a E.floor_b s
    have fy : Floor 119 (node M s2 u0 u1).val :=
      floor_node M (by norm_num) hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 s2
    have flo := floor_curve M klo fclo fv
    have fhi := floor_curve M khi fchi fv
    have fp : Floor 803 (M.mul_rn (M.sub_rn (curve M khi chi (node M s a b)) (curve M klo clo (node M s a b)))
        (node M s2 u0 u1)).val :=
      floor_mul M (k := 684) (l := 119) (by norm_num) (floor_sub M (by norm_num) fhi flo) fy
    refine cart_Q M ?_ rb q0
    exact floor_add M (k := 803) (by norm_num) (flo.mono (by norm_num)) fp

end positive

open positive in
/-- `amplitudes.contract` for a `Q'` of `enclose`: the assumption `Q' >= 10^-300` is gone. What is left is `Q > 0`
and `Q' > 0`. -/
theorem amplitudes.contract_node (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (F : G.CellFacts i j)
    (rt_le : G.rho_t i ≤ 201 * 10 ^ 4) (rx_le : G.rho_x j ≤ 72 * 10 ^ 6) {ι : Type} {h nc nt nx : ℕ}
    (nt_le : nt ≤ 100) (nx_le : nx ≤ 100) (size : nt * nx ≤ 2500) {rc : Float64Val} (cf : rc.IsFin)
    (c10 : 10 ≤ rc.val) (c200 : rc.val ≤ 200) (ex : Fin h → Fin nc → Fin 4 → Float64Val)
    (al : Fin h → Fin nc → Float64Val) (C : Fin h → Fin nc → Fin nt → Fin nx → ComplexF)
    (pt ps : Fin h → Fin nc → ℤ) (pd nq : Fin h → Fin nc → ℕ)
    (coef : Fin h → Fin nc → Fin nt → Fin nx → ℂ)
    (ex_ok : ∀ a c, (∀ m, (ex a c m).IsFin) ∧ (ex a c 0).val = pt a c ∧ (ex a c 1).val = ps a c ∧
      (ex a c 2).val = pd a c ∧ (ex a c 3).val = (nq a c : ℝ) / 2 ∧
      |(pt a c : ℝ)| + |(ps a c : ℝ)| + pd a c + nq a c ≤ 147)
    (C_ok : ∀ a c k l, (C a c k l).IsFin ∧ ‖(C a c k l).val‖ ≤ 2 ^ (403 : ℤ))
    (al_ok : ∀ a c, ∃ e : ℝ, 0 ≤ e ∧ AtLeast (al a c) (max (1 / 10 ^ 100)
        (e + ∑ k : Fin nt, ∑ l : Fin nx, ‖(C a c k l).val‖ * gamma (G.rho_t i) (G.rho_x j) k.val l.val)) ∧
      ∑ k : Fin nt, ∑ l : Fin nx, ‖(C a c k l).val - coef a c k l‖ ≤ e)
    (r x Q : ι → Float64Val) {out : (ι → Fin h → Fin nc → ComplexF) × (ι → Fin h → Fin nc → Float64Val)}
    (call : out ∈ amplitudes M G i j rc ex al C r x Q) (p : ι) (rR xR QR : ℝ)
    (rf : (r p).IsFin) (rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ (r p).val) (rhi : (r p).val ≤ 2 ^ (1000 : ℤ))
    (xf : (x p).IsFin) (x2 : |(x p).val| ≤ 2) (Qf : (Q p).IsFin) (Q2 : (Q p).val ≤ 2)
    (re : |(r p).val - rR| ≤ 24 * u * rR) (xe : |(x p).val - xR| ≤ 46 * u * |xR|) (a : Fin h) (c : Fin nc)
    (made : nq a c ≠ 0 → NodeQ M (Q p)) (Qpos : nq a c ≠ 0 → 0 < QR ∧ 0 < (Q p).val) :
    let A := amp_exact G i j rc.val (pt a c) (ps a c) (pd a c) (nq a c) (coef a c) rR xR QR
    let lam := (nq a c : ℝ) * |Real.log ((Q p).val / QR)|
    (out.1 p a c).IsFin ∧ NonNegOrInf (out.2 p a c) ∧ ((out.2 p a c).IsFin → 1 / 10 ^ 140 ≤ (out.2 p a c).val) ∧
      (lam ≤ 46 * u * (nq a c : ℝ) → (out.2 p a c).IsFin → ‖(out.1 p a c).val - A‖ ≤ 102 / 100 * (out.2 p a c).val) ∧
      (lam ≤ 164 / 10 ^ 13 → (out.2 p a c).IsFin → ‖(out.1 p a c).val - A‖ ≤ 2 * (out.2 p a c).val) :=
  amplitudes.contract M G i j F rt_le rx_le nt_le nx_le size cf c10 c200 ex al C pt ps pd nq coef ex_ok C_ok al_ok
    r x Q call p rR xR QR rf rlo rhi xf x2 Qf Q2 re xe a c
    (fun hn => ⟨(Qpos hn).1, enclose_Q M (made hn) (Qpos hn).2⟩)

end models.cell_models

#print axioms models.cell_models.positive.enclose_Q
#print axioms models.cell_models.amplitudes.contract_node
