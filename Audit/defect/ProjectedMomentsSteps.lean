import Audit.defect.projected
import Audit.checks.data_conditions_log2

/-!
# `defect/projected.py`, `piece_moments`: the rounded steps at one node

Page: `projected.md`, `piece_moments`, *Why*, steps 1 to 5: the angle, the sides, the radius, `t`, the arguments of the
polynomials, the slope of the Legendre polynomials and the phase. The constants are a little larger than on the page,
because every rounding is counted with the bound of the number that is rounded.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd4a Common Real
open private poly_chebyshev_growth growth_factor_le legPoly legPoly_eval legPoly_natDegree_le
  legendreExact_bound_closed legPoly_deriv_pair from NSOrbit.Proofs.Rnd330Main

namespace defect.projected.piece_moments

open Pieces

/-! ### One rounding -/

lemma eta_small' : etaMin ≤ 1 / 10 ^ 250 := eta_small

lemma eta_u {B : ℝ} (hB : 1 / 10 ^ 30 ≤ B) : etaMin ≤ 1 / 10 ^ 100 * u * B := by
  have h1 : etaMin ≤ 1 / 10 ^ 250 := eta_small
  have h2 : (1 : ℝ) / 10 ^ 250 ≤ 1 / 10 ^ 200 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h3 : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 100 * u * (1 / 10 ^ 30) := by unfold u; norm_num
  have h4 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 1 / 10 ^ 100 * u from mul_nonneg (by positivity) u_nonneg)
  linarith

/-- One rounding of a number of size at most `B`. -/
lemma rnd (M : ArithModel) {x B : ℝ} (h : |x| ≤ B) (lo : 1 / 10 ^ 30 ≤ B) (hi : B ≤ 10 ^ 300) :
    (lit M x).IsFin ∧ |(lit M x).val - x| ≤ 1001 / 1000 * u * B := by
  have a := litv M (h.trans hi)
  refine ⟨a.1, ?_⟩
  rw [a.2]
  have b := rn_near M x
  have c := mul_le_mul_of_nonneg_left h u_nonneg
  have d := eta_u lo
  have e : 1 / 10 ^ 100 * u * B ≤ 1 / 1000 * u * B := by
    have B0 : 0 ≤ B := (abs_nonneg _).trans h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) u_nonneg) B0
  linarith

/-- Half of a double. -/
lemma halved (M : ArithModel) {d : Float64Val} (hd : d.IsFin) (h : |d.val| ≤ 10 ^ 300) :
    (M.div_rn d float64Two).IsFin ∧ |(M.div_rn d float64Two).val - d.val / 2| ≤ u * (1 / 10 ^ 250) := by
  have two : float64Two.val ≠ 0 := by rw [val_float64Two]; norm_num
  rw [div_lit M hd isFin_float64Two two, val_float64Two]
  have a := litv M (x := d.val / 2) (by
    rw [abs_div, abs_two]
    exact (half_le_self (abs_nonneg _)).trans h)
  rw [a.2]
  exact ⟨a.1, checks.data_conditions.half_exact M (isFloat64Unbounded_val hd)⟩

/-! ### The slope of the Legendre polynomials -/

lemma legendre_room {n : ℕ} {δ : ℝ} (δ0 : 0 ≤ δ) (n1 : 1 ≤ n) (h : (n : ℝ) ^ 2 * δ ≤ 12 / 10 ^ 6) :
    (n : ℝ) * (δ + √(2 * δ + δ ^ 2)) ≤ 1 / 150 := by
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have n0 : (0 : ℝ) ≤ n := by linarith
  have a : (n : ℝ) * δ ≤ 12 / 10 ^ 6 := by
    refine le_trans ?_ h
    have := mul_le_mul_of_nonneg_right n1' (mul_nonneg n0 δ0)
    linarith [sq (n : ℝ)]
  have b : (n : ℝ) * √(2 * δ + δ ^ 2) ≤ 495 / 10 ^ 5 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [mul_pow, sq_sqrt (by positivity)]
    have c := mul_le_mul a a (mul_nonneg n0 δ0) (by norm_num)
    calc (n : ℝ) ^ 2 * (2 * δ + δ ^ 2) = 2 * ((n : ℝ) ^ 2 * δ) + n * δ * (n * δ) := by ring
      _ ≤ 2 * (12 / 10 ^ 6) + 12 / 10 ^ 6 * (12 / 10 ^ 6) := by linarith
      _ ≤ _ := by norm_num
  rw [mul_add]
  linarith

lemma legendre_size {n : ℕ} {δ x : ℝ} (δ0 : 0 ≤ δ) (h : (n : ℝ) ^ 2 * δ ≤ 12 / 10 ^ 6) (hx : |x| ≤ 1 + δ) {j : ℕ}
    (hj : j ≤ n) : |legendreExact x j| ≤ 10067 / 10000 := by
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · simp [legendreExact]; norm_num
  have n1 : 1 ≤ n := by omega
  have growth := growth_factor_le δ0 (legendre_room δ0 n1 h)
  have p := pow_le_pow_right₀ (a := 1 + δ + √(2 * δ + δ ^ 2)) (by linarith [sqrt_nonneg (2 * δ + δ ^ 2)]) hj
  rw [← legPoly_eval]
  have hcheb := poly_chebyshev_growth j0 (legPoly_natDegree_le j)
    zero_le_one δ0 (fun y hy => by rw [legPoly_eval]; exact legendreExact_bound_closed j hy) hx
  linarith

lemma legendre_slope {n : ℕ} {δ x : ℝ} (δ0 : 0 ≤ δ) (h : (n : ℝ) ^ 2 * δ ≤ 12 / 10 ^ 6) (hx : |x| ≤ 1 + δ) :
    ∀ j : ℕ, j ≤ n → |(Polynomial.derivative (legPoly j)).eval x| ≤ 10067 / 10000 * (j * (j + 1) / 2)
  | 0, _ => by simp [legPoly]
  | 1, _ => by simp [legPoly]; norm_num
  | j + 2, hj => by
    have ih := legendre_slope δ0 h hx j (by omega)
    obtain ⟨a, b⟩ := legPoly_deriv_pair x (j + 1)
    obtain ⟨-, b'⟩ := legPoly_deriv_pair x j
    have e : (Polynomial.derivative (legPoly (j + 2))).eval x =
        (Polynomial.derivative (legPoly j)).eval x + (2 * j + 3) * (legPoly (j + 1)).eval x := by
      push_cast at a b'
      linear_combination a + b'
    have s := legendre_size δ0 h hx (j := j + 1) (by omega)
    rw [← legPoly_eval] at s
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * j + 3 by positivity)]
    have := mul_le_mul_of_nonneg_left s (show (0 : ℝ) ≤ 2 * j + 3 by positivity)
    push_cast
    linarith

lemma legendre_move {n : ℕ} {δ x y : ℝ} (δ0 : 0 ≤ δ) (h : (n : ℝ) ^ 2 * δ ≤ 12 / 10 ^ 6) (hx : |x| ≤ 1 + δ)
    (hy : |y| ≤ 1 + δ) {j : ℕ} (hj : j ≤ n) :
    |legendreExact x j - legendreExact y j| ≤ 10067 / 10000 * (j * (j + 1) / 2) * |x - y| := by
  rw [← legPoly_eval, ← legPoly_eval]
  have := (convex_Icc (-(1 + δ)) (1 + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s => (legPoly j).eval s) (f' := fun s => (Polynomial.derivative (legPoly j)).eval s)
    (C := 10067 / 10000 * (j * (j + 1) / 2))
    (fun s _ => ((legPoly j).hasDerivAt s).hasDerivWithinAt)
    (fun s hs => legendre_slope δ0 h (abs_le.2 hs) j hj) (abs_le.1 hy) (abs_le.1 hx)
  exact this

/-! ### An argument `(v - middle) / half` -/

lemma argument (M : ArithModel) {v m h : Float64Val} {v' m' h' g : ℝ} (vf : v.IsFin) (mf : m.IsFin) (hf : h.IsFin)
    (h0 : 1 / 10 ^ 20 ≤ h') (h1 : h' ≤ 10 ^ 20) (hh : |h.val - h'| ≤ u * h') (hg : |v.val - v'| + |m.val - m'| ≤ g)
    (gs : g ≤ 1 / 10 ^ 6 * h') (inside : |v' - m'| ≤ 1001 / 1000 * h') :
    (M.div_rn (M.sub_rn v m) h).IsFin ∧
      |(M.div_rn (M.sub_rn v m) h).val - (v' - m') / h'| ≤ 100001 / 100000 * (g / h') + 31 / 10 * u := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have p : 0 < h' := lt_of_lt_of_le (by positivity) h0
  have g0 : 0 ≤ g := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) hg
  set d := v.val - m.val with hd
  have dd : |d - (v' - m')| ≤ g := by
    rw [hd, show v.val - m.val - (v' - m') = (v.val - v') - (m.val - m') by ring]
    exact (abs_sub _ _).trans hg
  have ds : |d| ≤ 1002 / 1000 * h' := by
    have := abs_sub_abs_le_abs_sub d (v' - m')
    linarith
  obtain ⟨f1, e1⟩ := rnd M ds (by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by norm_num)); norm_num) (by
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    exact le_trans (by norm_num : (1002 / 1000 * 10 ^ 20 : ℝ) ≤ 10 ^ 30) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [sub_lit M vf mf, ← hd]
  set s := (lit M d).val
  have uh : u * h' ≤ 1 / 10 ^ 15 * h' := mul_le_mul_of_nonneg_right us p.le
  have hb := abs_le.1 hh
  have hp : 0 < h.val := by linarith
  rw [div_lit M f1 hf hp.ne']
  have sd : |s - (v' - m')| ≤ g + 10031 / 10000 * u * h' := by
    have := abs_sub_le s d (v' - m')
    linarith
  -- the exact quotient
  have q : |s / h.val - (v' - m') / h'| ≤ 1000001 / 1000000 * (g / h') + 2006 / 1000 * u := by
    have e : s / h.val - (v' - m') / h' = ((s - (v' - m')) * h' - (v' - m') * (h.val - h')) / (h.val * h') := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos hp p), div_le_iff₀ (mul_pos hp p)]
    have a1 : |(s - (v' - m')) * h' - (v' - m') * (h.val - h')| ≤
        (g + 10031 / 10000 * u * h') * h' + 1001 / 1000 * h' * (u * h') := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos p]
        exact mul_le_mul_of_nonneg_right sd p.le
      · rw [abs_mul]
        exact mul_le_mul inside hh (abs_nonneg _) (by positivity)
    refine a1.trans ?_
    have c : (1000001 / 1000000 * (g / h') + 2006 / 1000 * u) * (h.val * h') =
        (1000001 / 1000000 * g + 2006 / 1000 * u * h') * h.val := by field_simp
    rw [c]
    have low : (1 - 1 / 10 ^ 15) * h' ≤ h.val := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
    have gh := mul_nonneg g0 p.le
    have uhh := mul_nonneg (mul_nonneg hu p.le) p.le
    linarith
  have qs : |s / h.val| ≤ 1002 / 1000 := by
    have a := abs_sub_abs_le_abs_sub (s / h.val) ((v' - m') / h')
    have b : |(v' - m') / h'| ≤ 1001 / 1000 := by
      rw [abs_div, abs_of_pos p, div_le_iff₀ p]; exact inside
    have c : g / h' ≤ 1 / 10 ^ 6 := by rw [div_le_iff₀ p]; exact gs
    have d : 2006 / 1000 * u ≤ 1 / 10 ^ 6 := by linarith
    linarith
  obtain ⟨f2, e2⟩ := rnd M qs (by norm_num) (le_trans (by norm_num : (1002 / 1000 : ℝ) ≤ 10 ^ 1)
    (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  refine ⟨f2, ?_⟩
  have := abs_sub_le (lit M (s / h.val)).val (s / h.val) ((v' - m') / h')
  have gh0 : 0 ≤ g / h' := div_nonneg g0 p.le
  linarith

/-! ### Step 1: the angle -/

lemma angle_step (M : ArithModel) {t0 t1 x : Float64Val} (f0 : t0.IsFin) (f1 : t1.IsFin) (lt : t0.val < t1.val)
    (s0 : t0.val = 0 ∨ 1 / 10 ^ 12 ≤ t0.val) (s1 : t1.val ≤ 15708 / 10000) (big : 1 / 10 ^ 12 ≤ t1.val)
    (xf : x.IsFin) {η : ℝ} (hη : |η| ≤ 1) (hx : |x.val - η| ≤ 2 * u) (x1 : |x.val| ≤ 1) :
    let half := (centre_half M t0 t1).2
    let θ := M.add_rn (centre_half M t0 t1).1 (M.mul_rn half x)
    (half.IsFin ∧ |half.val - (t1.val - t0.val) / 2| ≤ u * ((t1.val - t0.val) / 2)) ∧
      θ.IsFin ∧ |θ.val - ((t0.val + t1.val) / 2 + (t1.val - t0.val) / 2 * η)| ≤ 63 / 10 * u := by
  intro half θ
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have t00 : 0 ≤ t0.val := by
    rcases s0 with h | h
    · exact h.ge
    · exact le_trans (by positivity) h
  have c := centre_half.contract M f0 f1 lt
    (s0.imp id fun h => by rw [abs_of_nonneg t00]; exact ⟨h, by linarith [show (15708 / 10000 : ℝ) ≤ 10 ^ 12 by norm_num]⟩)
    (Or.inr (by rw [abs_of_nonneg (by linarith)]; exact ⟨big, by linarith [show (15708 / 10000 : ℝ) ≤ 10 ^ 12 by norm_num]⟩))
  obtain ⟨mf, hf, em, eh, h0⟩ := c
  rw [abs_of_nonneg (by linarith : 0 ≤ t0.val + t1.val)] at em
  change half.IsFin at hf
  change |half.val - _| ≤ _ at eh
  change 0 < half.val at h0
  have eh' : |half.val - (t1.val - t0.val) / 2| ≤ u * ((t1.val - t0.val) / 2) := by rw [← mul_div_assoc]; exact eh
  refine ⟨⟨hf, eh'⟩, ?_⟩
  have d1 : (t1.val - t0.val) / 2 ≤ 7854 / 10000 := by linarith
  have d0 : 0 ≤ (t1.val - t0.val) / 2 := by linarith
  have eh2 : |half.val - (t1.val - t0.val) / 2| ≤ 7854 / 10000 * u := by
    refine eh'.trans ?_
    have := mul_le_mul_of_nonneg_left d1 hu
    linarith
  have em2 : |(centre_half M t0 t1).1.val - (t0.val + t1.val) / 2| ≤ 15708 / 10000 * u := by
    refine em.trans ?_
    have := mul_le_mul_of_nonneg_left (show (t0.val + t1.val) / 2 ≤ 15708 / 10000 by linarith) hu
    linarith
  have hs : |half.val| ≤ 7855 / 10000 := by
    rw [abs_of_pos h0]
    have := (abs_le.1 eh2).2
    linarith
  have p : |half.val * x.val| ≤ 7855 / 10000 := by
    rw [abs_mul]
    have := mul_le_mul hs x1 (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨pf, pe⟩ := rnd M p (by norm_num) (le_trans (by norm_num) (one_le_pow₀ (by norm_num)))
  have pd : |half.val * x.val - (t1.val - t0.val) / 2 * η| ≤ 23563 / 10000 * u := by
    rw [show half.val * x.val - (t1.val - t0.val) / 2 * η = (half.val - (t1.val - t0.val) / 2) * x.val +
      (t1.val - t0.val) / 2 * (x.val - η) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg d0]
    have a := mul_le_mul eh2 x1 (abs_nonneg _) (by positivity)
    have b := mul_le_mul d1 hx (abs_nonneg _) (by norm_num)
    linarith
  have eθ : θ = lit M ((centre_half M t0 t1).1.val + (lit M (half.val * x.val)).val) := by
    change M.add_rn _ (M.mul_rn half x) = _
    rw [mul_lit M hf xf, add_lit M mf pf]
  set P := (lit M (half.val * x.val)).val
  set A := (centre_half M t0 t1).1.val
  have ex : |(t0.val + t1.val) / 2 + (t1.val - t0.val) / 2 * η| ≤ 15708 / 10000 := by
    have := abs_le.1 hη
    have a := mul_le_mul_of_nonneg_left this.1 d0
    have b := mul_le_mul_of_nonneg_left this.2 d0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have dif : |A + P - ((t0.val + t1.val) / 2 + (t1.val - t0.val) / 2 * η)| ≤ 4714 / 1000 * u := by
    rw [show A + P - ((t0.val + t1.val) / 2 + (t1.val - t0.val) / 2 * η) = (A - (t0.val + t1.val) / 2) +
      ((P - half.val * x.val) + (half.val * x.val - (t1.val - t0.val) / 2 * η)) by ring]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (P - half.val * x.val) (half.val * x.val - (t1.val - t0.val) / 2 * η)
    linarith
  have s2 : |A + P| ≤ 15709 / 10000 := by
    have := abs_sub_abs_le_abs_sub (A + P) ((t0.val + t1.val) / 2 + (t1.val - t0.val) / 2 * η)
    linarith
  obtain ⟨tf, te⟩ := rnd M s2 (by norm_num) (le_trans (by norm_num : (15709 / 10000 : ℝ) ≤ 10 ^ 1)
    (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [eθ]
  refine ⟨tf, ?_⟩
  have := abs_sub_le (lit M (A + P)).val (A + P) ((t0.val + t1.val) / 2 + (t1.val - t0.val) / 2 * η)
  linarith

/-- The stored sine or cosine. `f` is `sin` or `cos`. -/
lemma trig_step {f : ℝ → ℝ} (f1 : ∀ x, |f x| ≤ 1) (lip : ∀ x y, |f x - f y| ≤ |x - y|) {s : Float64Val} {θ' θ : ℝ}
    (hs : |s.val - f θ'| ≤ 5 * u * |f θ'| + etaMin) (hθ : |θ' - θ| ≤ 63 / 10 * u) : |s.val - f θ| ≤ 1131 / 100 * u := by
  have hu := u_nonneg
  have a := abs_sub_le s.val (f θ') (f θ)
  have b := (lip θ' θ).trans hθ
  have c := mul_le_mul_of_nonneg_left (f1 θ') (show 0 ≤ 5 * u by linarith)
  have d := eta_u (B := 1) (by norm_num)
  have e : 1 / 10 ^ 100 * u * 1 ≤ 1 / 100 * u := by
    rw [mul_one]; exact mul_le_mul_of_nonneg_right (by norm_num) hu
  linarith

/-! ### Step 2: the sides -/

/-- How `sin` changes, relative to itself, where `cot θ ≤ K`; for `cos` take `π/2 - θ`. -/
lemma sin_change {K θ δ e : ℝ} (hc : |cos θ| ≤ K * sin θ) (s0 : 0 ≤ sin θ) (hδ : |δ| ≤ e) (e1 : e ≤ 1 / 10 ^ 12) :
    |sin (θ + δ) - sin θ| ≤ (K + 1 / 10 ^ 10) * e * sin θ := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans hδ
  have a : |cos δ - 1| ≤ 1 / 10 ^ 10 * e := by
    have h := one_sub_sq_div_two_le_cos (x := δ)
    have h2 := cos_le_one δ
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have h3 : δ ^ 2 ≤ e * (1 / 10 ^ 12) := by
      rw [← sq_abs, sq]
      exact mul_le_mul hδ (hδ.trans e1) (abs_nonneg _) e0
    linarith
  have b : |sin δ| ≤ e := (abs_sin_le_abs).trans hδ
  rw [sin_add, show sin θ * cos δ + cos θ * sin δ - sin θ = sin θ * (cos δ - 1) + cos θ * sin δ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg s0]
  have c := mul_le_mul_of_nonneg_left a s0
  have d := mul_le_mul hc b (abs_nonneg _) ((abs_nonneg _).trans hc)
  linarith

/-- A side of kind 1 or 2: `v` over the stored sine or cosine. `H = v / s`. -/
lemma side_step (M : ArithModel) {v s : Float64Val} (vf : v.IsFin) (sf : s.IsFin) (v0 : 0 ≤ v.val) {S S' K F : ℝ}
    (K0 : 0 ≤ K) (K1 : K ≤ 4000) (S0 : 1 / 10 ^ 4 ≤ S) (hS : |S' - S| ≤ (K + 1 / 10 ^ 10) * (63 / 10 * u) * S)
    (hs : |s.val - S'| ≤ 5 * u * |S'| + etaMin) (F0 : 1 ≤ F) (F1 : F ≤ 10 ^ 6) (hF : v.val / S ≤ 100001 / 100000 * F) :
    (M.div_rn v s).IsFin ∧ |(M.div_rn v s).val - v.val / S| ≤ (6301 / 1000 * K + 61 / 10) * u * F := by
  have hu := u_nonneg
  have us : u ≤ 1112 / 10 ^ 19 := u_hi
  have Sp : 0 < S := lt_of_lt_of_le (by norm_num) S0
  have uK : u * K ≤ 1112 / 10 ^ 19 * 4000 := mul_le_mul us K1 K0 (by norm_num)
  have uK0 : 0 ≤ u * K := mul_nonneg hu K0
  have η : etaMin ≤ 1 / 100 * u * S := by
    have a := eta_u (B := S) (le_trans (by norm_num) S0)
    have b : 1 / 10 ^ 100 * u * S ≤ 1 / 100 * u * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hu) Sp.le
    linarith
  -- the relative error of the stored sine
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 63 / 10 * (u * K) + 502 / 100 * u := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have ρ1 : ρ ≤ 1 / 10 ^ 11 := by rw [hρ]; linarith
  have hS2 : |S'| ≤ 1001 / 1000 * S := by
    have a := abs_sub_abs_le_abs_sub S' S
    rw [abs_of_pos Sp] at a
    have b : (K + 1 / 10 ^ 10) * (63 / 10 * u) ≤ 1 / 1000 := by linarith
    have c := mul_le_mul_of_nonneg_right b Sp.le
    linarith
  have near : |s.val - S| ≤ ρ * S := by
    have a := abs_sub_le s.val S' S
    have b := mul_le_mul_of_nonneg_left hS2 (show 0 ≤ 5 * u by linarith)
    have c : (K + 1 / 10 ^ 10) * (63 / 10 * u) * S + 5 * u * (1001 / 1000 * S) + 1 / 100 * u * S ≤ ρ * S := by
      rw [hρ]
      have := mul_nonneg hu Sp.le
      linarith
    linarith
  have sb := abs_le.1 near
  have ρS := mul_le_mul_of_nonneg_right ρ1 Sp.le
  have sp : 0 < s.val := by linarith
  set H := v.val / S
  have H0 : 0 ≤ H := div_nonneg v0 Sp.le
  have F00 : 0 ≤ F := by linarith
  have q : |v.val / s.val - H| ≤ 100001 / 100000 * ρ * H := by
    have e : v.val / s.val - H = H * ((S - s.val) / s.val) := by simp only [H]; field_simp
    rw [e, abs_mul, abs_of_nonneg H0, abs_div, abs_of_pos sp, abs_sub_comm]
    have : |s.val - S| / s.val ≤ 100001 / 100000 * ρ := by
      rw [div_le_iff₀ sp]
      have a : (1 - 1 / 10 ^ 11) * S ≤ s.val := by linarith
      have b := mul_le_mul_of_nonneg_left a (show 0 ≤ 100001 / 100000 * ρ by positivity)
      have c := mul_nonneg ρ0 Sp.le
      linarith
    have := mul_le_mul_of_nonneg_left this H0
    linarith
  have q2 : 100001 / 100000 * ρ * H ≤ 100003 / 100000 * ρ * F := by
    have := mul_le_mul_of_nonneg_left hF (show 0 ≤ 100001 / 100000 * ρ by positivity)
    have := mul_nonneg ρ0 F00
    linarith
  have size : |v.val / s.val| ≤ 100002 / 100000 * F := by
    have a := abs_sub_abs_le_abs_sub (v.val / s.val) H
    rw [abs_of_nonneg H0] at a
    have b := mul_le_mul_of_nonneg_right ρ1 F00
    linarith
  rw [div_lit M vf sf sp.ne']
  obtain ⟨f, e⟩ := rnd M size (by linarith) (by
    refine le_trans (show 100002 / 100000 * F ≤ 10 ^ 7 by linarith) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  refine ⟨f, ?_⟩
  have a := abs_sub_le (lit M (v.val / s.val)).val (v.val / s.val) H
  have b : 100003 / 100000 * ρ * F ≤ (63008 / 10000 * K + 5021 / 1000) * u * F := by
    refine mul_le_mul_of_nonneg_right ?_ F00
    rw [hρ]; linarith
  have c := mul_nonneg hu F00
  have d := mul_nonneg uK0 F00
  linarith

/-! ### Step 3: the radius and `t` -/

lemma radius_step (M : ArithModel) {lo hi x : Float64Val} (lf : lo.IsFin) (hf : hi.IsFin) (xf : x.IsFin)
    {l h ξ a F : ℝ} (F0 : 1 ≤ F) (F1 : F ≤ 10 ^ 6) (hl : |lo.val - l| ≤ a) (hh : |hi.val - h| ≤ a) (a1 : a ≤ 1 / 10 ^ 6 * F)
    (l0 : 0 ≤ l) (h0 : 0 ≤ h) (l1 : l ≤ 100001 / 100000 * F) (h1 : h ≤ 100001 / 100000 * F) (hξ : |ξ| ≤ 1)
    (hx : |x.val - ξ| ≤ 2 * u) :
    let w := M.sub_rn hi lo
    let r := M.add_rn lo (M.div_rn (M.mul_rn w (M.add_rn float64One x)) float64Two)
    (w.IsFin ∧ |w.val - (h - l)| ≤ 2 * a + 1002 / 1000 * u * F) ∧
      r.IsFin ∧ |r.val - (l + (h - l) * ((1 + ξ) / 2))| ≤ a + 504 / 100 * u * F := by
  intro w r
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have F00 : 0 ≤ F := by linarith
  have uF := mul_nonneg hu F00
  have uF1 := mul_le_mul_of_nonneg_right us F00
  have big : (10 : ℝ) ^ 8 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have dl := abs_le.1 hl
  have dh := abs_le.1 hh
  have dξ := abs_le.1 hξ
  have dx := abs_le.1 hx
  -- the width
  have ws : |hi.val - lo.val| ≤ 100002 / 100000 * F := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨wf, we⟩ := rnd M ws (by linarith) (big.trans' (by linarith))
  have ew : w = lit M (hi.val - lo.val) := sub_lit M hf lf
  rw [← ew] at wf we
  have we' : |w.val - (hi.val - lo.val)| ≤ 1002 / 1000 * u * F := by linarith
  have wb := abs_le.1 we'
  refine ⟨⟨wf, abs_le.2 ⟨by linarith, by linarith⟩⟩, ?_⟩
  -- `1 + x`
  have ps : |1 + x.val| ≤ 2001 / 1000 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨pf, pe⟩ := rnd M ps (by norm_num) (big.trans' (by norm_num))
  have ep : M.add_rn float64One x = lit M (1 + x.val) := by rw [add_lit M isFin_float64One xf, val_float64One]
  rw [← ep] at pf pe
  set p := M.add_rn float64One x
  obtain ⟨e, he⟩ : ∃ e, e = p.val - (1 + ξ) := ⟨_, rfl⟩
  have eb : |e| ≤ 4004 / 1000 * u := by
    have a := abs_sub_le p.val (1 + x.val) (1 + ξ)
    rw [show 1 + x.val - (1 + ξ) = x.val - ξ by ring, ← he] at a
    linarith
  have pv : p.val = 1 + ξ + e := by rw [he]; ring
  have pb : |p.val| ≤ 2001 / 1000 := by
    have := abs_le.1 eb
    rw [pv]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have wv : |w.val| ≤ 100003 / 100000 * F := by
    have := abs_le.1 ws
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have qs : |w.val * p.val| ≤ 20012 / 10000 * F := by
    rw [abs_mul]
    have := mul_le_mul wv pb (abs_nonneg _) (by linarith)
    linarith
  obtain ⟨qf, qe⟩ := rnd M qs (by linarith) (big.trans' (by linarith))
  have eq' : M.mul_rn w p = lit M (w.val * p.val) := mul_lit M wf pf
  rw [← eq'] at qf qe
  set q := M.mul_rn w p
  have qb : |q.val| ≤ 10 ^ 8 := by
    have := abs_sub_abs_le_abs_sub q.val (w.val * p.val)
    linarith
  obtain ⟨gf, ge⟩ := halved M qf (qb.trans big)
  set g := M.div_rn q float64Two
  have tiny : u * (1 / 10 ^ 250) ≤ 1 / 1000 * u * F := by
    have a : (1 : ℝ) / 10 ^ 250 ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (1000 : ℝ) ≤ 10 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have b := mul_le_mul_of_nonneg_left a hu
    have c := mul_le_mul_of_nonneg_left F0 (show 0 ≤ 1 / 1000 * u by linarith)
    linarith
  -- the exact value from the stored sides
  have ge' : |g.val - w.val * p.val / 2| ≤ 10028 / 10000 * u * F := by
    have a := abs_sub_le g.val (q.val / 2) (w.val * p.val / 2)
    rw [show q.val / 2 - w.val * p.val / 2 = (q.val - w.val * p.val) / 2 by ring, abs_div, abs_two] at a
    linarith
  have mean : |lo.val + w.val * p.val / 2 - (l + (h - l) * ((1 + ξ) / 2))| ≤ a + 30065 / 10000 * u * F := by
    have id : lo.val + w.val * p.val / 2 - (l + (h - l) * ((1 + ξ) / 2)) =
        ((lo.val - l) * ((1 - ξ) / 2) + (hi.val - h) * ((1 + ξ) / 2)) + ((w.val - (hi.val - lo.val)) * (p.val / 2) +
          (hi.val - lo.val) * (e / 2)) := by rw [pv]; ring
    rw [id]
    refine (abs_add_le _ _).trans ?_
    have m1 : |(lo.val - l) * ((1 - ξ) / 2) + (hi.val - h) * ((1 + ξ) / 2)| ≤ a := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (1 - ξ) / 2 by linarith), abs_of_nonneg (show 0 ≤ (1 + ξ) / 2 by linarith)]
      have a1 := mul_le_mul_of_nonneg_right hl (show 0 ≤ (1 - ξ) / 2 by linarith)
      have a2 := mul_le_mul_of_nonneg_right hh (show 0 ≤ (1 + ξ) / 2 by linarith)
      linarith
    have m2 := abs_add_le ((w.val - (hi.val - lo.val)) * (p.val / 2)) ((hi.val - lo.val) * (e / 2))
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_two] at m2
    have m3 := mul_le_mul we' (show |p.val| / 2 ≤ 2001 / 2000 by linarith) (by positivity) (by linarith)
    have m4 := mul_le_mul ws (show |e| / 2 ≤ 2002 / 1000 * u by linarith) (by positivity) (by linarith)
    linarith
  have er : r = lit M (lo.val + g.val) := add_lit M lf gf
  have tot : |lo.val + g.val - (l + (h - l) * ((1 + ξ) / 2))| ≤ a + 40094 / 10000 * u * F := by
    have a := abs_sub_le (lo.val + g.val) (lo.val + w.val * p.val / 2) (l + (h - l) * ((1 + ξ) / 2))
    rw [show lo.val + g.val - (lo.val + w.val * p.val / 2) = g.val - w.val * p.val / 2 by ring] at a
    linarith
  have Rb : |l + (h - l) * ((1 + ξ) / 2)| ≤ 100001 / 100000 * F := by
    have e : l + (h - l) * ((1 + ξ) / 2) = l * ((1 - ξ) / 2) + h * ((1 + ξ) / 2) := by ring
    rw [e, abs_of_nonneg (add_nonneg (mul_nonneg l0 (by linarith)) (mul_nonneg h0 (by linarith)))]
    have a1 := mul_le_mul_of_nonneg_right l1 (show 0 ≤ (1 - ξ) / 2 by linarith)
    have a2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1 + ξ) / 2 by linarith)
    linarith
  have rs : |lo.val + g.val| ≤ 100002 / 100000 * F := by
    have := abs_sub_abs_le_abs_sub (lo.val + g.val) (l + (h - l) * ((1 + ξ) / 2))
    linarith
  obtain ⟨rf, re⟩ := rnd M rs (by linarith) (big.trans' (by linarith))
  rw [← er] at rf re
  refine ⟨rf, ?_⟩
  have := abs_sub_le r.val (lo.val + g.val) (l + (h - l) * ((1 + ξ) / 2))
  linarith

/-- `t = r / (r + L0)`. `m` is `R_n + L0` of the page. -/
lemma t_step (M : ArithModel) {r L0 : Float64Val} (rf : r.IsFin) (Lf : L0.IsFin) (L1 : 10 ≤ L0.val) (L2 : L0.val ≤ 100)
    {R m D : ℝ} (R0 : 0 ≤ R) (R1 : R ≤ 10 ^ 7) (hr : |r.val - R| ≤ D) (D1 : D ≤ 1 / 10 ^ 6) (m0 : 10 ≤ m)
    (hm : (1 - 1 / 10 ^ 6) * m ≤ R + L0.val) :
    (M.div_rn r (M.add_rn r L0)).IsFin ∧
      |(M.div_rn r (M.add_rn r L0)).val - R / (R + L0.val)| ≤ 100001 / 100000 * (D * L0.val / m ^ 2) + 201 / 100 * u := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have D0 : 0 ≤ D := (abs_nonneg _).trans hr
  have d := abs_le.1 hr
  have big : (10 : ℝ) ^ 8 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  set A := r.val + L0.val with hA
  have A0 : 9 ≤ A := by linarith
  have As : |A| ≤ A := (abs_of_nonneg (by linarith)).le
  obtain ⟨sf, se⟩ := rnd M As (by linarith) (big.trans' (by linarith))
  have es : M.add_rn r L0 = lit M A := add_lit M rf Lf
  rw [← es] at sf se
  set s := M.add_rn r L0
  have sb := abs_le.1 se
  have uA := mul_le_mul_of_nonneg_right us (show 0 ≤ A by linarith)
  have sp : 0 < s.val := by linarith
  have q1 : |r.val / s.val - r.val / A| ≤ 1002 / 1000 * u := by
    have e : r.val / s.val - r.val / A = r.val / A * ((A - s.val) / s.val) := by
      have : A ≠ 0 := by linarith
      field_simp
    have a1 : |r.val / A| ≤ 1 + 1 / 10 ^ 6 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < A), div_le_iff₀ (by linarith)]
      refine abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |(A - s.val) / s.val| ≤ 10015 / 10000 * u := by
      rw [abs_div, abs_of_pos sp, div_le_iff₀ sp, abs_sub_comm]
      have : (1 - 1 / 10 ^ 10) * A ≤ s.val := by linarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 10015 / 10000 * u by linarith)
      have := mul_nonneg hu (show 0 ≤ A by linarith)
      linarith
    rw [e, abs_mul]
    have := mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)
    linarith
  have q2 : |r.val / A - R / (R + L0.val)| ≤ 100001 / 100000 * (D * L0.val / m ^ 2) := by
    have B0 : 0 < R + L0.val := by linarith
    have e : r.val / A - R / (R + L0.val) = L0.val * (r.val - R) / (A * (R + L0.val)) := by
      have : A ≠ 0 := by linarith
      rw [hA] at this ⊢
      field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ L0.val), abs_of_pos (mul_pos (by linarith) B0),
      div_le_iff₀ (mul_pos (by linarith) B0)]
    have k1 : (1 - 2 / 10 ^ 6) * m ≤ A := by linarith
    have k := mul_le_mul k1 hm (by positivity) (by linarith)
    have m2 : 0 < m ^ 2 := by positivity
    have c : 1 ≤ 100001 / 100000 / m ^ 2 * (A * (R + L0.val)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ m2]
      have : (1 - 2 / 10 ^ 6) * m * ((1 - 1 / 10 ^ 6) * m) = (1 - 2 / 10 ^ 6) * (1 - 1 / 10 ^ 6) * m ^ 2 := by ring
      rw [this] at k
      linarith
    have k3 := mul_le_mul_of_nonneg_left hr (show 0 ≤ L0.val by linarith)
    have k4 := mul_le_mul_of_nonneg_left c (mul_nonneg D0 (show 0 ≤ L0.val by linarith))
    calc L0.val * |r.val - R| ≤ D * L0.val * 1 := by linarith
      _ ≤ _ := k4
      _ = _ := by ring
  have small : D * L0.val / m ^ 2 ≤ 1 / 10 ^ 6 := by
    rw [div_le_iff₀ (by positivity)]
    have a := mul_le_mul D1 L2 (by linarith) (by norm_num)
    have b := pow_le_pow_left₀ (by norm_num) m0 2
    linarith
  have t1 : |R / (R + L0.val)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg R0 (by linarith)), div_le_one (by linarith)]
    linarith
  have tot : |r.val / s.val - R / (R + L0.val)| ≤ 100001 / 100000 * (D * L0.val / m ^ 2) + 1002 / 1000 * u := by
    have := abs_sub_le (r.val / s.val) (r.val / A) (R / (R + L0.val))
    linarith
  have size : |r.val / s.val| ≤ 1001 / 1000 := by
    have := abs_sub_abs_le_abs_sub (r.val / s.val) (R / (R + L0.val))
    linarith
  rw [div_lit M rf sf sp.ne']
  obtain ⟨f, e⟩ := rnd M size (by norm_num) (big.trans' (by norm_num))
  refine ⟨f, ?_⟩
  have := abs_sub_le (lit M (r.val / s.val)).val (r.val / s.val) (R / (R + L0.val))
  linarith

end defect.projected.piece_moments
