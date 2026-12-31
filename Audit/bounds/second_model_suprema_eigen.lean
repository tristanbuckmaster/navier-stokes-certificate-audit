import Mathlib
import Audit.Common.Library

/-!
# Helpers for `extreme_eigenvalues` (`bounds/second_model_suprema.py`, lines 196-213)

Three parts: the eigenvalues of a real symmetric 3×3 matrix by the cosine formula; the rounded steps of the program;
what these steps give, for finite values and for values that are not finite. The function and its theorem are in
`second_model_suprema.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Polynomial

namespace bounds.second_model_suprema.eig

theorem eta_323 : etaMin ≤ 1 / 10 ^ 323 := by
  have a : (2 : ℝ) * 1000 ^ 30 ≤ 1024 ^ 30 := by norm_num
  have b : (8 : ℝ) * 1000 ^ 107 ≤ 1024 ^ 107 := by
    have h3 := pow_le_pow_left₀ (by positivity) a 3
    have h17 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1000 by norm_num) (show (1000 : ℝ) ≤ 1024 by norm_num) 17
    have e1 : (8 : ℝ) * 1000 ^ 107 = (2 * 1000 ^ 30) ^ 3 * 1000 ^ 17 := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]; norm_num
    have e2 : (1024 : ℝ) ^ 107 = (1024 ^ 30) ^ 3 * 1024 ^ 17 := by rw [← pow_mul, ← pow_add]
    rw [e1, e2]
    exact mul_le_mul h3 h17 (by positivity) (by positivity)
  have e3 : (10 : ℝ) ^ (3 * 107 + 2) = 100 * (10 ^ 3) ^ 107 := by rw [pow_add, pow_mul, mul_comm]; norm_num
  have e4 : (2 : ℝ) ^ (10 * 107 + 4) = 16 * (2 ^ 10) ^ 107 := by rw [pow_add, pow_mul, mul_comm]; norm_num
  have c : (10 : ℝ) ^ (3 * 107 + 2) ≤ 2 ^ (10 * 107 + 4) := by
    rw [e3, e4, show (10 : ℝ) ^ 3 = 1000 by norm_num, show (2 : ℝ) ^ 10 = 1024 by norm_num]
    have h0 : (0 : ℝ) ≤ 1000 ^ 107 := by positivity
    have h1 := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 16 by norm_num)
    linarith
  have e : etaMin = 1 / 2 ^ (10 * 107 + 4) := by
    unfold etaMin
    rw [show (-1074 : ℤ) = -((10 * 107 + 4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  have f : etaMin ≤ 1 / 10 ^ (3 * 107 + 2) := by
    rw [e]; exact one_div_le_one_div_of_le (by positivity) c
  exact f

theorem eta_ten {k : ℕ} (hk : k ≤ 323) : etaMin ≤ 1 / 10 ^ k :=
  eta_323.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk))


/-! ## The eigenvalues -/

/-- The symmetric matrix with these six entries. -/
def sym (a11 a12 a13 a22 a23 a33 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![a11, a12, a13; a12, a22, a23; a13, a23, a33]

/-- The eigenvalues of a matrix, as the zeros of `det (t - A)`. -/
def eigenvalues (A : Matrix (Fin 3) (Fin 3) ℝ) : Set ℝ := {t | (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det = 0}

theorem det_shift (a11 a12 a13 a22 a23 a33 t : ℝ) :
    (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - sym a11 a12 a13 a22 a23 a33).det
      = (t - a11) * ((t - a22) * (t - a33) - a23 ^ 2) - a12 * (a12 * (t - a33) + a23 * a13)
        - a13 * (a12 * a23 + (t - a22) * a13) := by
  rw [Matrix.det_fin_three]
  simp [sym, Matrix.one_apply]
  ring

theorem hermitian (a11 a12 a13 a22 a23 a33 : ℝ) : (sym a11 a12 a13 a22 a23 a33).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym]

/-- `det (t - A)` factors over the eigenvalues of the spectral theorem. -/
theorem det_factor {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det
      = (t - hA.eigenvalues 0) * (t - hA.eigenvalues 1) * (t - hA.eigenvalues 2) := by
  have h := Matrix.eval_charpoly A t
  have e : Matrix.scalar (Fin 3) t = t • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [e, hA.charpoly_eq] at h
  rw [← h]
  simp [eval_prod, Fin.prod_univ_three]

/-- A diagonal entry is a mean of the eigenvalues. -/
theorem diag_le {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) {M : ℝ} (h : ∀ k, |hA.eigenvalues k| ≤ M)
    (i : Fin 3) : |A i i| ≤ M := by
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hA.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) with hU
  have s := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at s
  have entry : A i i = ∑ k, U i k ^ 2 * hA.eigenvalues k := by
    conv_lhs => rw [s]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, ← hU]
    simp [sq]
    ring
  have one : ∑ k, U i k ^ 2 = 1 := by
    have u1 : U * star U = 1 := by
      rw [hU]; exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have u2 := congrFun (congrFun u1 i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at u2
    rw [← u2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.star_apply]
    simp [sq]
  rw [entry]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k, |U i k ^ 2 * hA.eigenvalues k| ≤ U i k ^ 2 * M := by
    intro k
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h k) (sq_nonneg _)
  refine (Finset.sum_le_sum fun k _ => this k).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, one, one_mul]

/-- A traceless symmetric matrix with `tr B² = 6` has a determinant of size at most 2. -/
theorem det_le_two {b11 b12 b13 b22 b23 b33 : ℝ} (tr : b11 + b22 + b33 = 0)
    (sq6 : b11 ^ 2 + b22 ^ 2 + b33 ^ 2 + 2 * (b12 ^ 2 + b13 ^ 2 + b23 ^ 2) = 6) :
    |(sym b11 b12 b13 b22 b23 b33).det| ≤ 2 := by
  set B := sym b11 b12 b13 b22 b23 b33 with hB
  have H := hermitian b11 b12 b13 b22 b23 b33
  rw [← hB] at H
  set d := B.det with hd
  have cubic : ∀ t : ℝ, (t - H.eigenvalues 0) * (t - H.eigenvalues 1) * (t - H.eigenvalues 2)
      = t ^ 3 - 3 * t - d := by
    intro t
    rw [← det_factor H t, hd, hB, det_shift]
    have e : (sym b11 b12 b13 b22 b23 b33).det
        = b11 * (b22 * b33 - b23 ^ 2) - b12 * (b12 * b33 - b23 * b13) + b13 * (b12 * b23 - b22 * b13) := by
      rw [Matrix.det_fin_three]; simp [sym]; ring
    rw [e]
    have e3 : b33 = -b11 - b22 := by linarith
    subst e3
    linear_combination (-(t / 2)) * sq6
  set x := H.eigenvalues 0
  set y := H.eigenvalues 1
  set z := H.eigenvalues 2
  have c0 := cubic 0
  have c1 := cubic 1
  have c2 := cubic (-1)
  have p : x * y * z = d := by linear_combination -c0
  have e2 : x * y + y * z + z * x = -3 := by linear_combination (c1 - c2) / 2
  have e1 : x + y + z = 0 := by linear_combination -(c1 + c2) / 2 + c0
  have x4 : x ^ 2 ≤ 4 := by
    have zz : z = -x - y := by linarith
    have q : x ^ 2 + y ^ 2 + z ^ 2 = 6 := by
      have s : (x + y + z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 2 * (x * y + y * z + z * x) := by ring
      rw [e1, e2] at s
      linarith
    rw [zz] at q
    nlinarith [sq_nonneg (x + 2 * y)]
  have x2 : |x| ≤ 2 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have x2' := abs_le.1 x2
  have r : d = x ^ 3 - 3 * x := by
    have := cubic x
    rw [sub_self, zero_mul, zero_mul] at this
    linarith
  rw [r, abs_le]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ x + 2 by linarith [x2'.1])]
  · nlinarith [mul_nonneg (sq_nonneg (x + 1)) (show 0 ≤ 2 - x by linarith [x2'.2])]

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- The three roots of `v³ - 3v - 2 cos 3φ`. -/
theorem cubic_factor (φ v : ℝ) :
    (v - 2 * Real.cos φ) * (v - 2 * Real.cos (φ + 2 * Real.pi / 3)) * (v - 2 * Real.cos (φ - 2 * Real.pi / 3))
      = v ^ 3 - 3 * v - 2 * Real.cos (3 * φ) := by
  rw [Real.cos_add, Real.cos_sub, Real.cos_three_mul, cos_two_pi_div_three, sin_two_pi_div_three]
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have sc := Real.sin_sq_add_cos_sq φ
  set c := Real.cos φ
  set s := Real.sin φ
  set r := Real.sqrt 3
  linear_combination (-(v - 2 * c) * s ^ 2) * s3 + (-3 * (v - 2 * c)) * sc

/-- What the cosine formula needs of `φ ∈ [0, π/3]`. -/
theorem order {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi / 3) :
    Real.cos (φ + 2 * Real.pi / 3) ≤ Real.cos (φ - 2 * Real.pi / 3) ∧
    Real.cos (φ - 2 * Real.pi / 3) ≤ Real.cos φ ∧ 3 / 2 ≤ Real.cos φ - Real.cos (φ + 2 * Real.pi / 3) := by
  have pi0 := Real.pi_pos
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have s0 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have c2 : 1 / 2 ≤ Real.cos φ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  have c1 := Real.cos_le_one φ
  have sc := Real.sin_sq_add_cos_sq φ
  rw [Real.cos_add, Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three]
  set c := Real.cos φ
  set s := Real.sin φ
  set r := Real.sqrt 3
  have k : 3 * (1 - c) ≤ r * s := by
    refine le_of_sq_le_sq ?_ (mul_nonneg r0 s0)
    have e : (r * s) ^ 2 = 3 * (1 - c ^ 2) := by
      rw [mul_pow, s3]; congr 1; linarith
    rw [e]
    nlinarith [mul_nonneg (show 0 ≤ 1 - c by linarith) (show 0 ≤ 2 * c - 1 by linarith)]
  have k2 : r * s ≤ 3 * c := by
    refine le_of_sq_le_sq ?_ (by linarith)
    have e : (r * s) ^ 2 = 3 * (1 - c ^ 2) := by
      rw [mul_pow, s3]; congr 1; linarith
    rw [e]
    nlinarith
  have rs : 0 ≤ r * s := mul_nonneg r0 s0
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-- The data of the cosine formula for the symmetric matrix with the entries `aᵢⱼ`: the mean `μ` of the diagonal,
`p`, the angle `φ`, the largest and the smallest eigenvalue. -/
structure Spectrum (a11 a12 a13 a22 a23 a33 μ p φ top bot : ℝ) : Prop where
  mean : μ = (a11 + a22 + a33) / 3
  p0 : 0 ≤ p
  psq : p ^ 2 = ((a11 - μ) ^ 2 + (a22 - μ) ^ 2 + (a33 - μ) ^ 2 + 2 * (a12 ^ 2 + a13 ^ 2 + a23 ^ 2)) / 6
  greatest : IsGreatest (eigenvalues (sym a11 a12 a13 a22 a23 a33)) top
  least : IsLeast (eigenvalues (sym a11 a12 a13 a22 a23 a33)) bot
  phi0 : 0 ≤ φ
  phi1 : φ ≤ Real.pi / 3
  top_eq : top = μ + 2 * p * Real.cos φ
  bot_eq : bot = μ + 2 * p * Real.cos (φ + 2 * Real.pi / 3)
  angle : 0 < p → Real.cos (3 * φ)
      = (sym ((a11 - μ) / p) (a12 / p) (a13 / p) ((a22 - μ) / p) (a23 / p) ((a33 - μ) / p)).det / 2
  d1 : |a11| ≤ max |top| |bot|
  d2 : |a22| ≤ max |top| |bot|
  d3 : |a33| ≤ max |top| |bot|
  mu : |μ| ≤ max |top| |bot|
  pM : p ≤ 2 * max |top| |bot| / 3

private lemma abs_between {x lo hi : ℝ} (h0 : lo ≤ x) (h1 : x ≤ hi) : |x| ≤ max |hi| |lo| := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have := neg_abs_le lo
    have := le_max_right |hi| |lo|
    linarith
  · exact h1.trans ((le_abs_self hi).trans (le_max_left _ _))

theorem spectrum (a11 a12 a13 a22 a23 a33 : ℝ) :
    ∃ μ p φ top bot, Spectrum a11 a12 a13 a22 a23 a33 μ p φ top bot := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (a11 + a22 + a33) / 3 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = Real.sqrt (((a11 - μ) ^ 2 + (a22 - μ) ^ 2 + (a33 - μ) ^ 2
      + 2 * (a12 ^ 2 + a13 ^ 2 + a23 ^ 2)) / 6) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ Real.sqrt_nonneg _
  have psq : p ^ 2 = ((a11 - μ) ^ 2 + (a22 - μ) ^ 2 + (a33 - μ) ^ 2 + 2 * (a12 ^ 2 + a13 ^ 2 + a23 ^ 2)) / 6 := by
    rw [hp, Real.sq_sqrt (by positivity)]
  have H := hermitian a11 a12 a13 a22 a23 a33
  -- the angle
  obtain ⟨φ, f0, f1, ang, set_eq⟩ : ∃ φ, 0 ≤ φ ∧ φ ≤ Real.pi / 3 ∧
      (0 < p → Real.cos (3 * φ)
        = (sym ((a11 - μ) / p) (a12 / p) (a13 / p) ((a22 - μ) / p) (a23 / p) ((a33 - μ) / p)).det / 2) ∧
      ∀ t, (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - sym a11 a12 a13 a22 a23 a33).det
        = (t - (μ + 2 * p * Real.cos φ)) * (t - (μ + 2 * p * Real.cos (φ + 2 * Real.pi / 3)))
          * (t - (μ + 2 * p * Real.cos (φ - 2 * Real.pi / 3))) := by
    rcases eq_or_lt_of_le p0 with pz | pp
    · have z : (a11 - μ) ^ 2 + (a22 - μ) ^ 2 + (a33 - μ) ^ 2 + 2 * (a12 ^ 2 + a13 ^ 2 + a23 ^ 2) = 0 := by
        rw [← pz] at psq; linarith
      have q1 := sq_nonneg (a11 - μ)
      have q2 := sq_nonneg (a22 - μ)
      have q3 := sq_nonneg (a33 - μ)
      have q4 := sq_nonneg a12
      have q5 := sq_nonneg a13
      have q6 := sq_nonneg a23
      have z1 : a11 = μ := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
      have z2 : a22 = μ := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
      have z3 : a33 = μ := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
      have z4 : a12 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have z5 : a13 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have z6 : a23 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      refine ⟨0, le_rfl, by positivity, fun h => absurd pz (ne_of_lt h), fun t => ?_⟩
      rw [det_shift, z1, z2, z3, z4, z5, z6, ← pz]
      ring
    · have pn : p ≠ 0 := pp.ne'
      set b11 := (a11 - μ) / p with h11
      set b22 := (a22 - μ) / p with h22
      set b33 := (a33 - μ) / p with h33
      set b12 := a12 / p with h12
      set b13 := a13 / p with h13
      set b23 := a23 / p with h23
      have e11 : a11 = μ + p * b11 := by rw [h11]; field_simp; ring
      have e22 : a22 = μ + p * b22 := by rw [h22]; field_simp; ring
      have e33 : a33 = μ + p * b33 := by rw [h33]; field_simp; ring
      have e12 : a12 = p * b12 := by rw [h12]; field_simp
      have e13 : a13 = p * b13 := by rw [h13]; field_simp
      have e23 : a23 = p * b23 := by rw [h23]; field_simp
      have tr : b11 + b22 + b33 = 0 := by
        have : p * (b11 + b22 + b33) = 0 := by
          have s : a11 + a22 + a33 = 3 * μ := by rw [hμ]; ring
          rw [e11, e22, e33] at s
          linear_combination s
        exact (mul_eq_zero.1 this).resolve_left pn
      have sq6 : b11 ^ 2 + b22 ^ 2 + b33 ^ 2 + 2 * (b12 ^ 2 + b13 ^ 2 + b23 ^ 2) = 6 := by
        have e : p ^ 2 * (b11 ^ 2 + b22 ^ 2 + b33 ^ 2 + 2 * (b12 ^ 2 + b13 ^ 2 + b23 ^ 2)) = p ^ 2 * 6 := by
          have s := psq
          have c1 : a11 - μ = p * b11 := by linarith
          have c2 : a22 - μ = p * b22 := by linarith
          have c3 : a33 - μ = p * b33 := by linarith
          rw [c1, c2, c3, e12, e13, e23] at s
          linear_combination (-6) * s
        exact mul_left_cancel₀ (pow_ne_zero 2 pn) e
      have dl := det_le_two tr sq6
      set d := (sym b11 b12 b13 b22 b23 b33).det with hd
      have dl' := abs_le.1 dl
      have d2l : -1 ≤ d / 2 := by linarith [dl'.1]
      have d2u : d / 2 ≤ 1 := by linarith [dl'.2]
      have c3 : Real.cos (3 * (Real.arccos (d / 2) / 3)) = d / 2 := by
        have e : 3 * (Real.arccos (d / 2) / 3) = Real.arccos (d / 2) := by ring
        rw [e, Real.cos_arccos d2l d2u]
      refine ⟨Real.arccos (d / 2) / 3, div_nonneg (Real.arccos_nonneg _) (by norm_num),
        div_le_div_of_nonneg_right (Real.arccos_le_pi _) (by norm_num), fun _ => c3, fun t => ?_⟩
      have dv : d = b11 * (b22 * b33 - b23 ^ 2) - b12 * (b12 * b33 - b23 * b13)
          + b13 * (b12 * b23 - b22 * b13) := by
        rw [hd, Matrix.det_fin_three]; simp [sym]; ring
      obtain ⟨v, hv⟩ : ∃ v, v = (t - μ) / p := ⟨_, rfl⟩
      have tv : t = μ + p * v := by rw [hv]; field_simp; ring
      have f := cubic_factor (Real.arccos (d / 2) / 3) v
      rw [c3] at f
      have lhs : (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - sym a11 a12 a13 a22 a23 a33).det
          = p ^ 3 * (v ^ 3 - 3 * v - d) := by
        rw [det_shift, tv, e11, e22, e33, e12, e13, e23, dv]
        have e3 : b33 = -b11 - b22 := by linarith
        rw [e3] at sq6 ⊢
        linear_combination (-(p ^ 3 * v / 2)) * sq6
      have e2 : d = 2 * (d / 2) := by ring
      rw [lhs, tv]
      conv_lhs => rw [e2]
      rw [← f]
      ring
  obtain ⟨o1, o2, o3⟩ := order f0 f1
  set x := μ + 2 * p * Real.cos φ with hx
  set y := μ + 2 * p * Real.cos (φ + 2 * Real.pi / 3) with hy
  set w := μ + 2 * p * Real.cos (φ - 2 * Real.pi / 3) with hw
  have p2 : 0 ≤ 2 * p := by linarith
  have yw : y ≤ w := add_le_add le_rfl (mul_le_mul_of_nonneg_left o1 p2)
  have wx : w ≤ x := add_le_add le_rfl (mul_le_mul_of_nonneg_left o2 p2)
  have mem : ∀ t, t ∈ eigenvalues (sym a11 a12 a13 a22 a23 a33) ↔ t = x ∨ t = y ∨ t = w := by
    intro t
    change _ = 0 ↔ _
    rw [set_eq t, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]
  have greatest : IsGreatest (eigenvalues (sym a11 a12 a13 a22 a23 a33)) x := by
    refine ⟨(mem x).2 (Or.inl rfl), fun t ht => ?_⟩
    rcases (mem t).1 ht with h | h | h <;> rw [h]
    · exact yw.trans wx
    · exact wx
  have least : IsLeast (eigenvalues (sym a11 a12 a13 a22 a23 a33)) y := by
    refine ⟨(mem y).2 (Or.inr (Or.inl rfl)), fun t ht => ?_⟩
    rcases (mem t).1 ht with h | h | h <;> rw [h]
    · exact yw.trans wx
    · exact yw
  have eig : ∀ k, |H.eigenvalues k| ≤ max |x| |y| := by
    intro k
    have m : H.eigenvalues k ∈ eigenvalues (sym a11 a12 a13 a22 a23 a33) := by
      change _ = 0
      rw [det_factor H]
      fin_cases k <;> simp
    exact abs_between (least.2 m) (greatest.2 m)
  have sum0 : Real.cos φ + Real.cos (φ + 2 * Real.pi / 3) + Real.cos (φ - 2 * Real.pi / 3) = 0 := by
    rw [Real.cos_add, Real.cos_sub, cos_two_pi_div_three]
    ring
  have three : x + y + w = 3 * μ := by
    rw [hx, hy, hw]
    linear_combination (2 * p) * sum0
  have muy : y ≤ μ := by linarith
  have mux : μ ≤ x := by linarith
  have mub := abs_between muy mux
  have pM : p ≤ 2 * max |x| |y| / 3 := by
    have h1 : 3 * p ≤ x - y := by
      have h := mul_le_mul_of_nonneg_left o3 p2
      have e : x - y = 2 * p * (Real.cos φ - Real.cos (φ + 2 * Real.pi / 3)) := by rw [hx, hy]; ring
      rw [e]; linarith
    have h2 : x ≤ max |x| |y| := (le_abs_self x).trans (le_max_left _ _)
    have h3 : -max |x| |y| ≤ y := by
      have := neg_abs_le y
      have := le_max_right |x| |y|
      linarith
    linarith
  exact ⟨μ, p, φ, x, y, hμ, p0, psq, greatest, least, f0, f1, hx, hy, ang,
    diag_le H eig 0, diag_le H eig 1, diag_le H eig 2, mub, pM⟩

/-! ## The rounded steps of the program -/

/-- An array divided by a number: rounded twice, the reciprocal of the number and then the product. -/
noncomputable def divBy (M : ArithModel) (x : Float64Val) (c : ℝ) : Float64Val :=
  M.mul_rn x (M.div_rn float64One (lit M c))

/-- Lines 203-204: `m` and the three differences are formed from it. -/
noncomputable def mean (M : ArithModel) (s11 s22 s33 : Float64Val) : Float64Val :=
  divBy M (M.add_rn (M.add_rn s11 s22) s33) 3

/-- Line 205. -/
noncomputable def off (M : ArithModel) (s12 s13 s23 : Float64Val) : Float64Val :=
  M.add_rn (M.add_rn (M.mul_rn s12 s12) (M.mul_rn s13 s13)) (M.mul_rn s23 s23)

open Classical in
/-- `clamp_min`: "not a number" is handed on. -/
noncomputable def clamp_min (x lo : Float64Val) : Float64Val :=
  if x = .nan then .nan else if Float64Val.lt x lo then lo else x

/-- Line 206. -/
noncomputable def scale (M : ArithModel) (e11 e22 e33 o : Float64Val) : Float64Val :=
  clamp_min (M.sqrt_rn (divBy M (M.add_rn (M.add_rn (M.add_rn (M.mul_rn e11 e11) (M.mul_rn e22 e22))
    (M.mul_rn e33 e33)) (M.mul_rn (lit M 2) o)) 6)) (lit M (1 / 10 ^ 300))

/-- Line 210. -/
noncomputable def det (M : ArithModel) (b11 b22 b33 b12 b13 b23 : Float64Val) : Float64Val :=
  M.add_rn
    (M.sub_rn (M.mul_rn b11 (M.sub_rn (M.mul_rn b22 b33) (M.mul_rn b23 b23)))
      (M.mul_rn b12 (M.sub_rn (M.mul_rn b12 b33) (M.mul_rn b23 b13))))
    (M.mul_rn b13 (M.sub_rn (M.mul_rn b12 b23) (M.mul_rn b22 b13)))

open Classical in
/-- `clamp(x, -1, 1)`: "not a number" is handed on. -/
noncomputable def clamp (x : Float64Val) : Float64Val :=
  if x = .nan then .nan else if Float64Val.lt x float64One.neg then float64One.neg
  else if Float64Val.lt float64One x then float64One else x

/-- `arccos` on the card: at most 2 units in the last place, that is a relative error `≤ 5u`. -/
noncomputable def acos (y : Float64Val) : Prog Float64Val := Prog.any fun r =>
  (y = .nan → r = .nan) ∧
  (y.IsFin → |y.val| ≤ 1 → r.IsFin ∧ |r.val - Real.arccos y.val| ≤ 5 * u * Real.arccos y.val + etaMin)

/-- `cos` on the card, the same accuracy. -/
noncomputable def cos (y : Float64Val) : Prog Float64Val := Prog.any fun r =>
  (¬ y.IsFin → r = .nan) ∧
  (y.IsFin → |y.val| ≤ 10 → r.IsFin ∧ |r.val - Real.cos y.val| ≤ 5 * u * |Real.cos y.val| + etaMin)

/-- `2 * math.pi / 3`, two operations on numbers of Python. -/
noncomputable def turn (M : ArithModel) : Float64Val :=
  M.div_rn (M.mul_rn (lit M 2) (lit M Real.pi)) (lit M 3)

/-- Line 213, one of the two: `m + two_p * v`. -/
noncomputable def value (M : ArithModel) (m p v : Float64Val) : Float64Val :=
  M.add_rn m (M.mul_rn (M.mul_rn (lit M 2) p) v)

theorem exists_acos (M : ArithModel) (y : Float64Val) : ∃ r, r ∈ acos y := by
  by_cases h : y.IsFin
  swap
  · exact ⟨.nan, fun _ => rfl, fun a _ => absurd a h⟩
  have hom : (0 : ℝ) ≤ omegaMax := omegaMax_nonneg
  have b : |Real.arccos y.val| ≤ omegaMax := by
    rw [abs_of_nonneg (Real.arccos_nonneg _)]
    refine (Real.arccos_le_pi _).trans (Real.pi_le_four.trans ?_)
    exact le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℤ)) (two_zpow_le_omegaMax (by norm_num))
  obtain ⟨f, v⟩ := lit_val M b
  refine ⟨lit M (Real.arccos y.val), fun e => ?_, fun _ _ => ⟨f, ?_⟩⟩
  · rw [e] at h; exact h.elim
  rw [v]
  refine (abs_rn_sub_le M _).trans ?_
  rw [abs_of_nonneg (Real.arccos_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_right (show u ≤ 5 * u by linarith [u_nonneg]) (Real.arccos_nonneg y.val)
  linarith [etaMin_nonneg]

theorem exists_cos (M : ArithModel) (y : Float64Val) : ∃ r, r ∈ cos y := by
  by_cases h : y.IsFin
  swap
  · exact ⟨.nan, fun _ => rfl, fun a _ => absurd a h⟩
  have b : |Real.cos y.val| ≤ omegaMax := by
    refine (Real.abs_cos_le_one _).trans ?_
    exact le_trans (by norm_num : (1 : ℝ) ≤ 2 ^ (0 : ℤ)) (two_zpow_le_omegaMax (by norm_num))
  obtain ⟨f, v⟩ := lit_val M b
  refine ⟨lit M (Real.cos y.val), fun e => absurd h e, fun _ _ => ⟨f, ?_⟩⟩
  rw [v]
  refine (abs_rn_sub_le M _).trans ?_
  have h1 := mul_le_mul_of_nonneg_right (show u ≤ 5 * u by linarith [u_nonneg]) (abs_nonneg (Real.cos y.val))
  linarith [etaMin_nonneg]

/-! ## Values that are not finite -/

/-- `+∞` or "not a number". -/
def Big (x : Float64Val) : Prop := x = .posInf ∨ x = .nan

theorem add_nan_left (M : ArithModel) (x : Float64Val) : M.add_rn .nan x = .nan := by
  rw [M.add_rn_eq]; cases x <;> rfl

theorem add_nan_right (M : ArithModel) (x : Float64Val) : M.add_rn x .nan = .nan := by
  rw [M.add_rn_eq]; cases x <;> rfl

theorem sub_nan_left (M : ArithModel) (x : Float64Val) : M.sub_rn .nan x = .nan := by
  rw [M.sub_rn_eq]; cases x <;> rfl

theorem sub_nan_right (M : ArithModel) (x : Float64Val) : M.sub_rn x .nan = .nan := by
  rw [M.sub_rn_eq]; cases x <;> rfl

theorem mul_nan_left (M : ArithModel) (x : Float64Val) : M.mul_rn .nan x = .nan := by
  rw [M.mul_rn_eq]; cases x <;> rfl

theorem mul_nan_right (M : ArithModel) (x : Float64Val) : M.mul_rn x .nan = .nan := by
  rw [M.mul_rn_eq]; cases x <;> rfl

theorem sqrt_nan (M : ArithModel) : M.sqrt_rn .nan = .nan := by rw [M.sqrt_rn_eq]

theorem sqrt_inf (M : ArithModel) : M.sqrt_rn .posInf = .posInf := by rw [M.sqrt_rn_eq]

/-- A positive finite number. -/
def Pos (x : Float64Val) : Prop := x.IsFin ∧ 0 < x.val

theorem mul_inf_pos (M : ArithModel) {x : Float64Val} (h : Pos x) :
    M.mul_rn .posInf x = .posInf ∧ M.mul_rn x .posInf = .posInf := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin h.1
  have p : 0 < y := h.2
  constructor <;> rw [M.mul_rn_eq] <;> simp [ieeeMul, p.ne', p]

theorem mul_inf_neg (M : ArithModel) {x : Float64Val} (f : x.IsFin) (h : x.val < 0) :
    M.mul_rn .posInf x = .negInf := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin f
  have p : y < 0 := h
  rw [M.mul_rn_eq]; simp [ieeeMul, p.ne, not_lt.2 p.le]

theorem sub_big (M : ArithModel) {s m : Float64Val} (hm : ¬ m.IsFin) :
    M.sub_rn s m = .posInf ∨ M.sub_rn s m = .negInf ∨ M.sub_rn s m = .nan := by
  rw [M.sub_rn_eq]
  cases m with
  | finite v h => exact absurd trivial hm
  | posInf => cases s <;> simp [ieeeAdd, Float64Val.neg]
  | negInf => cases s <;> simp [ieeeAdd, Float64Val.neg]
  | nan => cases s <;> simp [ieeeAdd, Float64Val.neg]

theorem sq_big (M : ArithModel) {e : Float64Val} (h : e = .posInf ∨ e = .negInf ∨ e = .nan) :
    Big (M.mul_rn e e) := by
  rcases h with h | h | h <;> rw [h, M.mul_rn_eq]
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem add_big (M : ArithModel) {a b : Float64Val} (ha : Big a) (hb : Big b) : Big (M.add_rn a b) := by
  rcases ha with h | h <;> rcases hb with k | k <;> rw [h, k, M.add_rn_eq]
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

/-- A number that is not negative, `+∞` included. -/
def NonNeg (x : Float64Val) : Prop := (x.IsFin ∧ 0 ≤ x.val) ∨ Big x

theorem mul_self_nonneg (M : ArithModel) (x : Float64Val) : NonNeg (M.mul_rn x x) := by
  cases x with
  | finite v h =>
    rw [M.mul_rn_eq]
    change NonNeg (roundRNVal M.rn M.rn_mem (v * v))
    have v0 : 0 ≤ v * v := _root_.mul_self_nonneg v
    unfold roundRNVal
    split_ifs with h1 h2
    · exact Or.inl ⟨trivial, rn_nonneg M v0⟩
    · exact Or.inr (Or.inl rfl)
    · exfalso
      have z : v * v = 0 := le_antisymm (not_lt.1 h2) v0
      rw [z, rn_zero, abs_zero] at h1
      exact h1 omegaMax_nonneg
  | posInf => rw [M.mul_rn_eq]; exact Or.inr (Or.inl rfl)
  | negInf => rw [M.mul_rn_eq]; exact Or.inr (Or.inl rfl)
  | nan => exact Or.inr (Or.inr (mul_nan_left M _))

/-- One rounding of a real number `≥ 0`. -/
theorem round_nonneg (M : ArithModel) {y : ℝ} (y0 : 0 ≤ y) : NonNeg (roundRNVal M.rn M.rn_mem y) := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact Or.inl ⟨trivial, rn_nonneg M y0⟩
  · exact Or.inr (Or.inl rfl)
  · exfalso
    have z : y = 0 := le_antisymm (not_lt.1 h2) y0
    rw [z, rn_zero, abs_zero] at h1
    exact h1 omegaMax_nonneg

theorem add_nonneg' (M : ArithModel) {a b : Float64Val} (ha : NonNeg a) (hb : NonNeg b) : NonNeg (M.add_rn a b) := by
  rcases ha with ⟨af, a0⟩ | ha
  · rcases hb with ⟨bf, b0⟩ | hb
    · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin af
      obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin bf
      rw [M.add_rn_eq]
      exact round_nonneg M (_root_.add_nonneg a0 b0)
    · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin af
      rcases hb with rfl | rfl <;> rw [M.add_rn_eq]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rcases hb with ⟨bf, b0⟩ | hb
    · obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin bf
      rcases ha with rfl | rfl <;> rw [M.add_rn_eq]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inr (add_big M ha hb)

theorem add_big_nonneg (M : ArithModel) {a b : Float64Val} (ha : Big a) (hb : NonNeg b) :
    Big (M.add_rn a b) ∧ Big (M.add_rn b a) := by
  rcases hb with ⟨bf, -⟩ | hb
  swap
  · exact ⟨add_big M ha hb, add_big M hb ha⟩
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin bf
  rcases ha with rfl | rfl <;> constructor <;> rw [M.add_rn_eq]
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

theorem mul_big_pos (M : ArithModel) {a r : Float64Val} (ha : Big a) (hr : Pos r) :
    Big (M.mul_rn a r) ∧ Big (M.mul_rn r a) := by
  rcases ha with rfl | rfl
  · exact ⟨Or.inl (mul_inf_pos M hr).1, Or.inl (mul_inf_pos M hr).2⟩
  · exact ⟨Or.inr (mul_nan_left M _), Or.inr (mul_nan_right M _)⟩

/-- Twice a number that is not negative. -/
theorem mul_pos_nonneg (M : ArithModel) {r a : Float64Val} (hr : Pos r) (ha : NonNeg a) :
    NonNeg (M.mul_rn r a) := by
  rcases ha with ⟨af, a0⟩ | ha
  · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin af
    obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hr.1
    rw [M.mul_rn_eq]
    exact round_nonneg M (mul_nonneg hr.2.le a0)
  · exact Or.inr (mul_big_pos M ha hr).2

theorem big_not_fin {x : Float64Val} (h : Big x) : ¬ x.IsFin := by
  rcases h with rfl | rfl <;> exact fun f => f

theorem sqrt_big (M : ArithModel) {a : Float64Val} (h : Big a) : Big (M.sqrt_rn a) := by
  rcases h with rfl | rfl
  · exact Or.inl (sqrt_inf M)
  · exact Or.inr (sqrt_nan M)

theorem clamp_min_big {x lo : Float64Val} (h : Big x) (lf : lo.IsFin) : Big (clamp_min x lo) := by
  classical
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin lf
  rcases h with rfl | rfl
  · left
    unfold clamp_min
    rw [if_neg (by simp), if_neg (by simp [Float64Val.lt])]
  · right
    unfold clamp_min
    rw [if_pos rfl]

theorem det_nan (M : ArithModel) {b11 b22 b33 b12 b13 b23 : Float64Val}
    (h : b11 = .nan ∨ b22 = .nan ∨ b33 = .nan ∨ b12 = .nan ∨ b13 = .nan ∨ b23 = .nan) :
    det M b11 b22 b33 b12 b13 b23 = .nan := by
  unfold det
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_nan_left, mul_nan_right, sub_nan_left, sub_nan_right, add_nan_left, add_nan_right]

end bounds.second_model_suprema.eig

/-!
# Helpers for `extreme_eigenvalues`: the rounding errors

The steps 1-6 of the page, and the values that are not finite. The function and its theorem are in
`second_model_suprema.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace bounds.second_model_suprema.eig

/-! ## Facts of analysis -/

/-- Two arguments of `arccos` at distance `d ≤ 0.0057` have values at distance `≤ 1.001 √(2d)`. -/
theorem arccos_close {y z d : ℝ} (y1 : |y| ≤ 1) (z1 : |z| ≤ 1) (h : |y - z| ≤ d) (d1 : d ≤ 57 / 10000) :
    |Real.arccos y - Real.arccos z| ≤ 1001 / 1000 * Real.sqrt (2 * d) := by
  wlog le : z ≤ y generalizing y z with H
  · rw [abs_sub_comm]
    exact H z1 y1 (by rwa [abs_sub_comm]) (le_of_not_ge le)
  have y' := abs_le.1 y1
  have z' := abs_le.1 z1
  have d0 : 0 ≤ d := (abs_nonneg _).trans h
  set α := Real.arccos y with hα
  set β := Real.arccos z with hβ
  have αβ : α ≤ β := Real.arccos_le_arccos le
  have α0 : 0 ≤ α := Real.arccos_nonneg _
  have βp : β ≤ Real.pi := Real.arccos_le_pi _
  have ca : Real.cos α = y := Real.cos_arccos y'.1 y'.2
  have cb : Real.cos β = z := Real.cos_arccos z'.1 z'.2
  set m := (α + β) / 2 with hm
  set k := (β - α) / 2 with hk
  have k0 : 0 ≤ k := by rw [hk]; linarith
  have k1 : k ≤ Real.pi / 2 := by rw [hk]; linarith
  have diff : Real.cos α - Real.cos β = 2 * Real.sin m * Real.sin k := by
    have a : α = m - k := by rw [hm, hk]; ring
    have b : β = m + k := by rw [hm, hk]; ring
    rw [a, b, Real.cos_sub, Real.cos_add]; ring
  have sk0 : 0 ≤ Real.sin k := Real.sin_nonneg_of_nonneg_of_le_pi k0 (by linarith [Real.pi_pos])
  have sm : Real.sin k ≤ Real.sin m := by
    rcases le_total m (Real.pi / 2) with c | c
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) c (by rw [hm, hk]; linarith)
    · rw [← Real.sin_pi_sub m]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by rw [hm, hk]; linarith)
  have sq : Real.sin k ^ 2 ≤ d / 2 := by
    have h1 := mul_le_mul_of_nonneg_right sm sk0
    have h2 : y - z ≤ d := (le_abs_self _).trans h
    rw [ca, cb] at diff
    nlinarith
  set s := Real.sqrt (d / 2) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ks : Real.sin k ≤ s := Real.le_sqrt_of_sq_le sq
  have s1 : s ≤ 54 / 1000 := by
    rw [hs, Real.sqrt_le_left (by norm_num)]
    norm_num
    linarith
  have key : k ≤ 1001 / 1000 * s := by
    rcases eq_or_lt_of_le s0 with z0 | sp
    · have : Real.sin k = 0 := le_antisymm (by rw [← z0] at ks; exact ks) sk0
      have : k = 0 := by
        rcases eq_or_lt_of_le k0 with e | kp
        · exact e.symm
        exact absurd this (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi kp (by linarith [Real.pi_pos])))
      rw [this, ← z0, mul_zero]
    set x := 1001 / 1000 * s with hx
    have x0 : 0 < x := by positivity
    have x1 : x ≤ 1 := by rw [hx]; linarith
    have sx : s ≤ Real.sin x := by
      have h1 := Real.sin_gt_sub_cube x0
      have h2 : x ^ 3 / 4 ≤ s / 1000 := by
        have e : x ^ 3 = (1001 / 1000) ^ 3 * s ^ 2 * s := by rw [hx]; ring
        have s2 : s ^ 2 ≤ 3 / 1000 := by
          have := mul_le_mul s1 s1 s0 (by norm_num)
          rw [← pow_two] at this
          exact this.trans (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left s2 (show (0 : ℝ) ≤ (1001 / 1000) ^ 3 by positivity)
        have h4 := mul_le_mul_of_nonneg_right h3 s0
        have h5 : (1001 / 1000 : ℝ) ^ 3 * (3 / 1000) / 4 ≤ 1 / 1000 := by norm_num
        have h6 := mul_le_mul_of_nonneg_right h5 s0
        rw [e]; linarith
      have e : x = s + s / 1000 := by rw [hx]; ring
      linarith
    by_contra c
    have c' : x < k := not_le.1 c
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ x) k1 c'
    linarith
  have r : Real.sqrt (2 * d) = 2 * s := by
    have e : 2 * d = 2 ^ 2 * (d / 2) := by ring
    rw [hs, e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 αβ), r]
  have : β - α = 2 * k := by rw [hk]; ring
  linarith

/-- Where `|sin| ≤ K`, `cos` has the Lipschitz constant `K`. -/
theorem cos_lip {a b lo hi K : ℝ} (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi)
    (s : ∀ x ∈ Set.Icc lo hi, |Real.sin x| ≤ K) : |Real.cos a - Real.cos b| ≤ K * |a - b| := by
  have m : (a + b) / 2 ∈ Set.Icc lo hi := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have K0 : 0 ≤ K := (abs_nonneg _).trans (s _ m)
  have e : Real.cos a - Real.cos b = -2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2) :=
    Real.cos_sub_cos a b
  rw [e, abs_mul, abs_mul, abs_neg, abs_two]
  have h := Real.abs_sin_le_abs (x := (a - b) / 2)
  rw [abs_div, abs_two] at h
  have h2 := mul_le_mul (s _ m) h (abs_nonneg _) K0
  linarith

private lemma sin_third : Real.sin (Real.pi / 3) ≤ 8661 / 10000 := by
  rw [Real.sin_pi_div_three]
  have : Real.sqrt 3 ≤ 17322 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

theorem sin_low {x : ℝ} (h : x ∈ Set.Icc 0 (Real.pi / 3)) : |Real.sin x| ≤ 8661 / 10000 := by
  have pi0 := Real.pi_pos
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2]))]
  exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.1]) (by linarith) h.2).trans sin_third

theorem sin_high {x : ℝ} (h : x ∈ Set.Icc (2 * Real.pi / 3) Real.pi) : |Real.sin x| ≤ 8661 / 10000 := by
  rw [← Real.sin_pi_sub]
  exact sin_low ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma amgm3 (X Y Z : ℝ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (Z0 : 0 ≤ Z) : X * Y * Z ≤ ((X + Y + Z) / 3) ^ 3 := by
  nlinarith [mul_nonneg X0 (sq_nonneg (Y - Z)), mul_nonneg Y0 (sq_nonneg (Z - X)),
    mul_nonneg Z0 (sq_nonneg (X - Y)), mul_nonneg (add_nonneg (add_nonneg X0 Y0) Z0) (sq_nonneg (X - Y)),
    mul_nonneg (add_nonneg (add_nonneg X0 Y0) Z0) (sq_nonneg (Y - Z)),
    mul_nonneg (add_nonneg (add_nonneg X0 Y0) Z0) (sq_nonneg (Z - X))]

private lemma product3 (p q r : ℝ) (p0 : 0 ≤ p) (q0 : 0 ≤ q) (r0 : 0 ≤ r) :
    p * q * r ≤ Real.sqrt ((p ^ 2 + q ^ 2 + r ^ 2) / 3) ^ 3 := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt ((p ^ 2 + q ^ 2 + r ^ 2) / 3) := ⟨_, rfl⟩
  rw [← hs]
  have s0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have s2 : s ^ 2 = (p ^ 2 + q ^ 2 + r ^ 2) / 3 := by rw [hs]; exact Real.sq_sqrt (by positivity)
  have k : (p * q * r) ^ 2 ≤ (s ^ 3) ^ 2 := by
    have e : (s ^ 3) ^ 2 = (s ^ 2) ^ 3 := by ring
    have e2 : (p * q * r) ^ 2 = p ^ 2 * q ^ 2 * r ^ 2 := by ring
    rw [e, s2, e2]
    exact amgm3 _ _ _ (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  exact le_of_sq_le_sq k (pow_nonneg s0 3)

private lemma moduli_end {A O : ℝ} (A0 : 0 ≤ A) (O0 : 0 ≤ O) (six : A ^ 2 + 2 * O ^ 2 = 6) :
    (A / Real.sqrt 3) ^ 3 + A * O ^ 2 + 2 * (O / Real.sqrt 3) ^ 3 ≤ 566 / 100 := by
  have r2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have r30 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have r2l : 14142 / 10000 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have r2u : Real.sqrt 2 ≤ 14143 / 10000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have r3l : 17320 / 10000 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  -- `A = √6 p`, `O = √3 q` with `p² + q² = 1`
  obtain ⟨p, hp⟩ : ∃ p, p = A / (Real.sqrt 2 * Real.sqrt 3) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = O / Real.sqrt 3 := ⟨_, rfl⟩
  have r2p : 0 < Real.sqrt 2 := lt_of_lt_of_le (by norm_num) r2l
  have Ap : A = Real.sqrt 2 * Real.sqrt 3 * p := by rw [hp]; field_simp
  have Oq : O = Real.sqrt 3 * q := by rw [hq]; field_simp
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have pq : p ^ 2 + q ^ 2 = 1 := by
    have s := six
    rw [Ap, Oq, mul_pow, mul_pow, mul_pow, r2, r3] at s
    linarith
  have e1 : (A / Real.sqrt 3) ^ 3 = 2 * Real.sqrt 2 * p ^ 3 := by
    have : A / Real.sqrt 3 = Real.sqrt 2 * p := by rw [Ap]; field_simp
    rw [this, mul_pow, pow_succ (Real.sqrt 2), r2]
  have e2 : (O / Real.sqrt 3) ^ 3 = q ^ 3 := by rw [hq]
  have e3 : A * O ^ 2 = 3 * (Real.sqrt 2 * Real.sqrt 3) * (p * q ^ 2) := by
    rw [Ap, Oq, mul_pow, r3]; ring
  rw [e1, e2, e3]
  have p1 : p ≤ 1 := by nlinarith [sq_nonneg q]
  have q1 : q ≤ 1 := by nlinarith [sq_nonneg p]
  have cubes : p ^ 3 + q ^ 3 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left p1 (sq_nonneg p)
    have h2 := mul_le_mul_of_nonneg_left q1 (sq_nonneg q)
    have e4 : p ^ 3 = p ^ 2 * p := by ring
    have e5 : q ^ 3 = q ^ 2 * q := by ring
    linarith
  have pq2 : p * q ^ 2 ≤ 385 / 1000 := by
    have e4 : q ^ 2 = 1 - p ^ 2 := by linarith
    rw [e4]
    nlinarith [mul_nonneg (sq_nonneg (p - 5774 / 10000)) (show 0 ≤ p + 11548 / 10000 by linarith)]
  have q3 : 0 ≤ q ^ 3 := pow_nonneg q0 3
  have p3 : 0 ≤ p ^ 3 := pow_nonneg p0 3
  have first : 2 * Real.sqrt 2 * p ^ 3 + 2 * q ^ 3 ≤ 28286 / 10000 := by
    have h1 := mul_le_mul_of_nonneg_right (show 2 * Real.sqrt 2 ≤ 28286 / 10000 by linarith) p3
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 28286 / 10000 by norm_num) q3
    have h3 := mul_le_mul_of_nonneg_left cubes (show (0 : ℝ) ≤ 28286 / 10000 by norm_num)
    linarith
  have second : 3 * (Real.sqrt 2 * Real.sqrt 3) * (p * q ^ 2) ≤ 28300 / 10000 := by
    have r3u : Real.sqrt 3 ≤ 17321 / 10000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h1 := mul_le_mul r2u r3u r30.le (by norm_num)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 by norm_num)) pq2
      (mul_nonneg p0 (sq_nonneg q)) (by positivity)
    exact h2.trans (by norm_num)
  linarith

/-- The six products of the determinant of a matrix with `|a|² + 2|o|² = 6` have moduli of sum `≤ 5.66`. -/
theorem moduli {a b c x y z : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + 2 * (x ^ 2 + y ^ 2 + z ^ 2) = 6) :
    |a| * |b| * |c| + |a| * z ^ 2 + |c| * x ^ 2 + |b| * y ^ 2 + 2 * (|x| * |y| * |z|) ≤ 566 / 100 := by
  have am := product3
  set A := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) with hA
  set O := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) with hO
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  have O0 : 0 ≤ O := Real.sqrt_nonneg _
  have A2 : A ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have O2 : O ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have r2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have r30 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have r2l : 14142 / 10000 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have r2u : Real.sqrt 2 ≤ 14143 / 10000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have r3l : 17320 / 10000 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have abs3 : |a| * |b| * |c| ≤ Real.sqrt (A ^ 2 / 3) ^ 3 := by
    have := am |a| |b| |c| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    rwa [sq_abs, sq_abs, sq_abs, ← A2] at this
  have off3 : |x| * |y| * |z| ≤ Real.sqrt (O ^ 2 / 3) ^ 3 := by
    have := am |x| |y| |z| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    rwa [sq_abs, sq_abs, sq_abs, ← O2] at this
  have sq3 : ∀ t : ℝ, 0 ≤ t → Real.sqrt (t ^ 2 / 3) = t / Real.sqrt 3 := by
    intro t t0
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq t0]
  rw [sq3 A A0] at abs3
  rw [sq3 O O0] at off3
  have mid : |a| * z ^ 2 + |c| * x ^ 2 + |b| * y ^ 2 ≤ A * O ^ 2 := by
    have le : ∀ t : ℝ, t ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 → |t| ≤ A := by
      intro t ht
      exact Real.abs_le_sqrt ht
    have h1 := mul_le_mul_of_nonneg_right (le a (by nlinarith [sq_nonneg b, sq_nonneg c])) (sq_nonneg z)
    have h2 := mul_le_mul_of_nonneg_right (le c (by nlinarith [sq_nonneg b, sq_nonneg a])) (sq_nonneg x)
    have h3 := mul_le_mul_of_nonneg_right (le b (by nlinarith [sq_nonneg a, sq_nonneg c])) (sq_nonneg y)
    have e : A * O ^ 2 = A * z ^ 2 + A * x ^ 2 + A * y ^ 2 := by rw [O2]; ring
    linarith
  have six : A ^ 2 + 2 * O ^ 2 = 6 := by rw [A2, O2]; linarith
  have last := moduli_end A0 O0 six
  linarith

/-- The determinant of `(S - μ' I)/p₀` against that of `(S - μ I)/p`, where `x = μ - μ'`, `p₀² = p² + x²/2`. -/
theorem wrong_mean {p p0 x D : ℝ} (pp : 0 < p) (p00 : 0 < p0) (sq : p0 ^ 2 = p ^ 2 + x ^ 2 / 2)
    (small : |x| ≤ 38 / 10000 * p) (D2 : |D| ≤ 2) :
    |(x ^ 3 - 3 * p ^ 2 * x + D * p ^ 3) / p0 ^ 3 - D| ≤ 302 / 100 * (|x| / p) := by
  obtain ⟨X, hX⟩ : ∃ X, X = x / p := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = p / p0 := ⟨_, rfl⟩
  have e : (x ^ 3 - 3 * p ^ 2 * x + D * p ^ 3) / p0 ^ 3 - D = r ^ 3 * (X ^ 3 - 3 * X) - (1 - r ^ 3) * D := by
    rw [hr, hX]; field_simp; ring
  have aX : |x| / p = |X| := by rw [hX, abs_div, abs_of_pos pp]
  have X38 : |X| ≤ 38 / 10000 := by rw [← aX, div_le_iff₀ pp]; exact small
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r1 : r ≤ 1 := by
    rw [hr, div_le_one p00]
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg x]) p00.le
  have r31 : r ^ 3 ≤ 1 := pow_le_one₀ r0 r1
  have r30 : 0 ≤ r ^ 3 := pow_nonneg r0 3
  have one : 1 - r ^ 3 ≤ 3 / 4 * X ^ 2 := by
    have h1 : 1 - r ^ 3 ≤ 3 / 2 * (1 - r ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg (1 - r)) (show 0 ≤ 2 * r + 1 by linarith)]
    have h2 : 1 - r ^ 2 ≤ X ^ 2 / 2 := by
      have e2 : 1 - r ^ 2 = x ^ 2 / 2 / p0 ^ 2 := by
        rw [hr]; field_simp; rw [sq]; ring
      have e3 : X ^ 2 / 2 = x ^ 2 / 2 / p ^ 2 := by rw [hX]; field_simp
      rw [e2, e3]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg x])
    linarith
  have X0 := abs_nonneg X
  have t1 : |r ^ 3 * (X ^ 3 - 3 * X)| ≤ |X| ^ 3 + 3 * |X| := by
    rw [abs_mul, abs_of_nonneg r30]
    refine (mul_le_of_le_one_left (abs_nonneg _) r31).trans ((abs_sub _ _).trans (le_of_eq ?_))
    rw [abs_pow, abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3)]
  have t2 : |(1 - r ^ 3) * D| ≤ 3 / 2 * |X| ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 r31)]
    have h := mul_le_mul one D2 (abs_nonneg _) (by positivity)
    rw [sq_abs]
    linarith
  rw [e, aX]
  refine (abs_sub _ _).trans ?_
  have h2 := mul_le_mul_of_nonneg_left X38 X0
  have h3 := mul_le_mul h2 X38 X0 (mul_nonneg X0 (by norm_num))
  have e4 : |X| ^ 2 = |X| * |X| := by ring
  have e5 : |X| ^ 3 = |X| * |X| * |X| := by ring
  have e6 : |X| * (38 / 10000) * (38 / 10000) ≤ |X| * (1 / 10000) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) X0
  linarith

/-! ## Rounding -/

theorem rn_err (M : ArithModel) (x : ℝ) : |M.rn x - x| ≤ u * |x| + etaMin := by
  refine (abs_rn_sub_le M x).trans (add_le_add le_rfl ?_)
  linarith [etaMin_nonneg]

/-- `x` is within `k u y + t` of `y`. -/
def Near (k t y x : ℝ) : Prop := (1 - k * u) * y - t ≤ x ∧ x ≤ (1 + k * u) * y + t

private lemma ku {k : ℝ} (k100 : k ≤ 100) : k * u ≤ 1 / 100 := by
  have h := mul_le_mul_of_nonneg_right k100 u_nonneg
  have : (100 : ℝ) * u ≤ 1 / 100 := by unfold u; norm_num
  linarith

theorem near_rn (M : ArithModel) {k t y x : ℝ} (h : Near k t y x) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (k0 : 0 ≤ k)
    (k100 : k ≤ 100) (t0 : 0 ≤ t) : Near (k + 11 / 10) (2 * t + etaMin) y (M.rn x) ∧ 0 ≤ M.rn x := by
  have u0 := u_nonneg
  have e := abs_le.1 (rn_err M x)
  rw [abs_of_nonneg x0] at e
  have h1 := ku k100
  have u1 : u ≤ 1 / 100 := by unfold u; norm_num
  have kk : k * u * u ≤ 1 / 10 * u := by
    have := mul_le_mul_of_nonneg_right (h1.trans (by norm_num : (1 : ℝ) / 100 ≤ 1 / 10)) u0
    linarith
  refine ⟨⟨?_, ?_⟩, rn_nonneg M x0⟩
  · have h2 := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ 1 - u by linarith)
    have h3 : (1 - (k + 11 / 10) * u) * y ≤ (1 - u) * ((1 - k * u) * y) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ y0
      have : 0 ≤ k * u * u := mul_nonneg (mul_nonneg k0 u0) u0
      nlinarith
    have h4 := mul_nonneg u0 t0
    linarith [e.1, etaMin_nonneg]
  · have h2 := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ 1 + u by linarith)
    have h3 : (1 + u) * ((1 + k * u) * y) ≤ (1 + (k + 11 / 10) * u) * y := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ y0
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right u1 t0
    linarith [e.2]

theorem near_add {k t1 t2 y1 y2 x1 x2 : ℝ} (h1 : Near k t1 y1 x1) (h2 : Near k t2 y2 x2) :
    Near k (t1 + t2) (y1 + y2) (x1 + x2) := by
  constructor
  · have e : (1 - k * u) * (y1 + y2) = (1 - k * u) * y1 + (1 - k * u) * y2 := by ring
    linarith [h1.1, h2.1]
  · have e : (1 + k * u) * (y1 + y2) = (1 + k * u) * y1 + (1 + k * u) * y2 := by ring
    linarith [h1.2, h2.2]

theorem near_mono {k k' t t' y x : ℝ} (h : Near k t y x) (kk : k ≤ k') (tt : t ≤ t') (y0 : 0 ≤ y) :
    Near k' t' y x := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kk u_nonneg) y0
  constructor
  · have e : (1 - k' * u) * y = y - k' * u * y := by ring
    have e2 : (1 - k * u) * y = y - k * u * y := by ring
    linarith [h.1]
  · have e : (1 + k' * u) * y = y + k' * u * y := by ring
    have e2 : (1 + k * u) * y = y + k * u * y := by ring
    linarith [h.2]

/-- The square of a rounded difference. -/
theorem near_square (M : ArithModel) {c e : ℝ} (h : |e - c| ≤ u * |c| + etaMin) :
    Near (31 / 10) (5 * etaMin) (c ^ 2) (M.rn (e ^ 2)) ∧ 0 ≤ M.rn (e ^ 2) := by
  have u0 := u_nonneg
  have η0 := etaMin_nonneg
  have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
  have η1 : etaMin ≤ u / 1000 := (eta_ten (k := 30) (by norm_num)).trans (by unfold u; norm_num)
  have d := abs_sub_abs_le_abs_sub e c
  have d' := abs_sub_abs_le_abs_sub c e
  rw [abs_sub_comm c e] at d'
  have c0 := abs_nonneg c
  have e0 := abs_nonneg e
  have cc : |c| ≤ (c ^ 2 + 1) / 2 := by
    have := two_mul_le_add_sq |c| 1
    rw [sq_abs] at this
    linarith
  have up : e ^ 2 ≤ c ^ 2 * ((1 + u) ^ 2 + 2 * etaMin) + 3 * etaMin := by
    have h1 : |e| ≤ (1 + u) * |c| + etaMin := by linarith
    have h2 := mul_le_mul h1 h1 e0 (by positivity)
    rw [← pow_two, ← pow_two, sq_abs] at h2
    have h3 : ((1 + u) * |c| + etaMin) ^ 2 = (1 + u) ^ 2 * c ^ 2 + 2 * etaMin * (1 + u) * |c| + etaMin ^ 2 := by
      rw [← sq_abs c]; ring
    have h4 := mul_le_mul_of_nonneg_left cc (show 0 ≤ 2 * etaMin * (1 + u) by positivity)
    have h5 : etaMin * (1 + u) ≤ etaMin * (1001 / 1000) := mul_le_mul_of_nonneg_left (by linarith) η0
    have h6 : etaMin ^ 2 ≤ etaMin * 1 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (by linarith) η0
    have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ c ^ 2 + 1 by positivity)
    have h8 := mul_nonneg η0 (sq_nonneg c)
    linarith
  have lo : c ^ 2 * ((1 - u) ^ 2 - 2 * etaMin) - 2 * etaMin ≤ e ^ 2 := by
    by_cases s : (1 - u) * |c| - etaMin ≤ 0
    · have h1 : (1 - u) * |c| ≤ etaMin := by linarith
      have h2 : |c| ≤ 2 * etaMin := by
        have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - u by linarith) c0
        linarith
      have h3 : c ^ 2 ≤ etaMin := by
        have h4 := mul_le_mul h2 h2 c0 (by positivity)
        rw [← pow_two, ← pow_two, sq_abs] at h4
        have h5 : (2 * etaMin) ^ 2 ≤ etaMin := by
          have e2 : (2 * etaMin) ^ 2 = etaMin * (4 * etaMin) := by ring
          rw [e2]
          exact mul_le_of_le_one_right η0 (by linarith)
        linarith
      have h6 : (1 - u) ^ 2 - 2 * etaMin ≤ 1 := by
        have : (1 - u) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg c)
      linarith [sq_nonneg e]
    · have h1 : (1 - u) * |c| - etaMin ≤ |e| := by linarith
      have h2 := mul_le_mul h1 h1 (le_of_not_ge s) e0
      rw [← pow_two, ← pow_two, sq_abs] at h2
      have h3 : ((1 - u) * |c| - etaMin) ^ 2 = (1 - u) ^ 2 * c ^ 2 - 2 * etaMin * (1 - u) * |c| + etaMin ^ 2 := by
        rw [← sq_abs c]; ring
      have h4 := mul_le_mul_of_nonneg_left cc (show 0 ≤ 2 * etaMin * (1 - u) by
        exact mul_nonneg (by positivity) (by linarith))
      have h5 : etaMin * (1 - u) ≤ etaMin * 1 := mul_le_mul_of_nonneg_left (by linarith) η0
      have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ c ^ 2 + 1 by positivity)
      linarith [sq_nonneg etaMin, mul_nonneg η0 (sq_nonneg c)]
  have r := abs_le.1 (rn_err M (e ^ 2))
  rw [abs_of_nonneg (sq_nonneg e)] at r
  have c20 := sq_nonneg c
  refine ⟨⟨?_, ?_⟩, rn_nonneg M (sq_nonneg e)⟩
  · have h1 := mul_le_mul_of_nonneg_left lo (show 0 ≤ 1 - u by linarith)
    have h2 : (1 - 31 / 10 * u) * c ^ 2 ≤ (1 - u) * ((1 - u) ^ 2 - 2 * etaMin) * c ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ c20
      have a : 1 - 201 / 100 * u ≤ (1 - u) ^ 2 - 2 * etaMin := by
        have : (1 - u) ^ 2 = 1 - 2 * u + u ^ 2 := by ring
        linarith [sq_nonneg u]
      have b := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - u by linarith)
      have : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left u1 u0
      nlinarith
    have h3 : (1 - u) * (c ^ 2 * ((1 - u) ^ 2 - 2 * etaMin) - 2 * etaMin)
        = (1 - u) * ((1 - u) ^ 2 - 2 * etaMin) * c ^ 2 - (1 - u) * (2 * etaMin) := by ring
    have h4 : (1 - u) * (2 * etaMin) ≤ 1 * (2 * etaMin) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [r.1]
  · have h1 := mul_le_mul_of_nonneg_left up (show 0 ≤ 1 + u by linarith)
    have h2 : (1 + u) * ((1 + u) ^ 2 + 2 * etaMin) * c ^ 2 ≤ (1 + 31 / 10 * u) * c ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ c20
      have a : (1 + u) ^ 2 + 2 * etaMin ≤ 1 + 202 / 100 * u := by
        have e2 : (1 + u) ^ 2 = 1 + 2 * u + u * u := by ring
        have : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left u1 u0
        linarith
      have b := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 + u by linarith)
      have : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left u1 u0
      nlinarith
    have h3 : (1 + u) * (c ^ 2 * ((1 + u) ^ 2 + 2 * etaMin) + 3 * etaMin)
        = (1 + u) * ((1 + u) ^ 2 + 2 * etaMin) * c ^ 2 + (1 + u) * (3 * etaMin) := by ring
    have h4 : (1 + u) * (3 * etaMin) ≤ 4 / 3 * (3 * etaMin) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [r.2]

/-! ## Step 1: the mean and `p` -/

/-- The computed mean of three diagonal entries of size `≤ B`. -/
theorem mean_err (M : ArithModel) {a b c B r : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B)
    (hr : |r - 1 / 3| ≤ u / 3 + etaMin) :
    |M.rn (M.rn (M.rn (a + b) + c) * r) - (a + b + c) / 3| ≤ 37 / 10 * u * B + 1 / 10 ^ 300 := by
  have u0 := u_nonneg
  have η0 := etaMin_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have ηu : etaMin ≤ u / 10 ^ 6 := (eta_ten (k := 30) (by norm_num)).trans (by unfold u; norm_num)
  have η3 : 20 * etaMin ≤ 1 / 10 ^ 300 := by
    have h := eta_ten (k := 300 + 2) (by norm_num)
    rw [pow_add] at h
    have h2 : (1 : ℝ) / (10 ^ 300 * 10 ^ 2) = 1 / 10 ^ 300 / 100 := by rw [div_div]; norm_num
    have h3 : (0 : ℝ) ≤ 1 / 10 ^ 300 := by positivity
    linarith
  have B0 : 0 ≤ B := (abs_nonneg _).trans ha
  have s1 : |a + b| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
  have e1 := rn_err M (a + b)
  have e1' := e1.trans (add_le_add (mul_le_mul_of_nonneg_left s1 u0) le_rfl)
  obtain ⟨s, hs⟩ : ∃ s, s = M.rn (a + b) := ⟨_, rfl⟩
  rw [← hs] at e1' ⊢
  have sb : |s| ≤ (1 + u) * (2 * B) + etaMin := by
    have := abs_sub_abs_le_abs_sub s (a + b)
    linarith
  have s2 : |s + c| ≤ (3 + 2 * u) * B + etaMin := by
    refine (abs_add_le _ _).trans ?_
    linarith
  have e2 := (rn_err M (s + c)).trans (add_le_add (mul_le_mul_of_nonneg_left s2 u0) le_rfl)
  obtain ⟨t, ht⟩ : ∃ t, t = M.rn (s + c) := ⟨_, rfl⟩
  rw [← ht] at e2 ⊢
  have uB : 0 ≤ u * B := mul_nonneg u0 B0
  have uuB : u * u * B ≤ u * B / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right u1 uB
    linarith
  have uη : u * etaMin ≤ etaMin := mul_le_of_le_one_left η0 (by linarith)
  have dt : |t - (a + b + c)| ≤ 501 / 100 * (u * B) + 3 * etaMin := by
    have h := abs_sub_le t (s + c) (a + b + c)
    have e : s + c - (a + b + c) = s - (a + b) := by ring
    rw [e] at h
    have e3 : u * ((3 + 2 * u) * B + etaMin) = 3 * (u * B) + 2 * (u * u * B) + u * etaMin := by ring
    have e4 : u * (2 * B) = 2 * (u * B) := by ring
    linarith
  have sum3 : |a + b + c| ≤ 3 * B := (abs_add_three _ _ _).trans (by linarith)
  have r1 : |r| ≤ 334 / 1000 := by
    have := abs_sub_abs_le_abs_sub r (1 / 3)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at this
    linarith
  have dv : |t * r - (a + b + c) / 3| ≤ 268 / 100 * (u * B) + 5 * etaMin + 3 * B * etaMin := by
    have e : t * r - (a + b + c) / 3 = (t - (a + b + c)) * r + (a + b + c) * (r - 1 / 3) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have rr : |r| ≤ 1 / 3 * (1 + u) + etaMin := by
      have := abs_sub_abs_le_abs_sub r (1 / 3)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at this
      linarith
    have h1 := mul_le_mul dt rr (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul sum3 hr (abs_nonneg _) (by linarith)
    have e3 : (501 / 100 * (u * B) + 3 * etaMin) * (1 / 3 * (1 + u) + etaMin)
        = 167 / 100 * (u * B) + 167 / 100 * (u * u * B) + 501 / 100 * (u * B * etaMin) + etaMin + u * etaMin
          + 3 * (etaMin * etaMin) := by ring
    have h3 : u * B * etaMin ≤ u * B * (1 / 10 ^ 6) :=
      mul_le_mul_of_nonneg_left (by linarith) uB
    have h4 : etaMin * etaMin ≤ etaMin := mul_le_of_le_one_left η0 (by linarith)
    have e4 : 3 * B * (u / 3 + etaMin) = u * B + 3 * B * etaMin := by ring
    linarith
  have tr : |t * r| ≤ B * (1 + 3 * u) + 5 * etaMin + 3 * B * etaMin := by
    have h := abs_sub_abs_le_abs_sub (t * r) ((a + b + c) / 3)
    have h2 : |(a + b + c) / 3| ≤ B := by
      rw [abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]; linarith
    linarith
  have e5 := (rn_err M (t * r)).trans (add_le_add (mul_le_mul_of_nonneg_left tr u0) le_rfl)
  have h := abs_sub_le (M.rn (t * r)) (t * r) ((a + b + c) / 3)
  have Bη : B * etaMin ≤ u * B / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_left ηu B0
    linarith
  have e6 : u * (B * (1 + 3 * u) + 5 * etaMin + 3 * B * etaMin)
      = u * B + 3 * (u * u * B) + 5 * (u * etaMin) + 3 * (u * (B * etaMin)) := by ring
  have h7 : u * (B * etaMin) ≤ B * etaMin := mul_le_of_le_one_left (mul_nonneg B0 η0) (by linarith)
  linarith

/-- The last steps of line 206: the product with the rounded `1/6`, the root. -/
theorem spread_tail (M : ArithModel) {p0 r T : ℝ} (p00 : 0 ≤ p0) (T0 : 0 ≤ T)
    (TN : Near (75 / 10) (1000 * etaMin) (6 * p0 ^ 2) T) (hr : |r - 1 / 6| ≤ u / 6 + etaMin) :
    0 ≤ T * r ∧ |M.rn (Real.sqrt (M.rn (T * r))) - p0| ≤ 7 * u * p0 + 1 / 10 ^ 158 := by
  have u0 := u_nonneg
  have η0 := etaMin_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have ηu : etaMin ≤ u / 10 ^ 6 := (eta_ten (k := 30) (by norm_num)).trans (by unfold u; norm_num)
  have rl := abs_le.1 hr
  have r0 : 0 ≤ r := by linarith [rl.1]
  have Tr : Near (86 / 10) (200 * etaMin) (p0 ^ 2) (T * r) := by
    have p20 := sq_nonneg p0
    have up : r ≤ 1 / 6 * (1 + u) + etaMin := by linarith [rl.2]
    have lo : 1 / 6 * (1 - u) - etaMin ≤ r := by linarith [rl.1]
    constructor
    · by_cases s : (1 - 75 / 10 * u) * (6 * p0 ^ 2) - 1000 * etaMin ≤ 0
      · refine le_trans ?_ (mul_nonneg T0 r0)
        have h1 : (1 - 86 / 10 * u) * p0 ^ 2 ≤ (1 - 75 / 10 * u) * p0 ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) p20
        have e : (1 - 75 / 10 * u) * (6 * p0 ^ 2) = 6 * ((1 - 75 / 10 * u) * p0 ^ 2) := by ring
        linarith
      have h := mul_le_mul TN.1 lo (by linarith) T0
      refine le_trans ?_ h
      have e : ((1 - 75 / 10 * u) * (6 * p0 ^ 2) - 1000 * etaMin) * (1 / 6 * (1 - u) - etaMin)
          = (1 - 75 / 10 * u) * (1 - u) * p0 ^ 2 - 6 * (1 - 75 / 10 * u) * p0 ^ 2 * etaMin
            - 1000 / 6 * etaMin * (1 - u) + 1000 * etaMin * etaMin := by ring
      have h1 : (1 - 851 / 100 * u) * p0 ^ 2 ≤ (1 - 75 / 10 * u) * (1 - u) * p0 ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ p20
        nlinarith [mul_nonneg u0 u0]
      have h2 : 6 * (1 - 75 / 10 * u) * p0 ^ 2 * etaMin ≤ 6 / 10 ^ 6 * u * p0 ^ 2 := by
        have a1 : (1 - 75 / 10 * u) * etaMin ≤ 1 * etaMin := mul_le_mul_of_nonneg_right (by linarith) η0
        have a2 := mul_le_mul_of_nonneg_right (a1.trans (by linarith : 1 * etaMin ≤ u / 10 ^ 6))
          (show 0 ≤ 6 * p0 ^ 2 by positivity)
        linarith
      have h3 : 1000 / 6 * etaMin * (1 - u) ≤ 1000 / 6 * etaMin * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 := mul_nonneg u0 p20
      linarith [mul_nonneg η0 η0]
    · have h := mul_le_mul TN.2 up r0 (by
        refine add_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
      refine h.trans ?_
      have e : ((1 + 75 / 10 * u) * (6 * p0 ^ 2) + 1000 * etaMin) * (1 / 6 * (1 + u) + etaMin)
          = (1 + 75 / 10 * u) * (1 + u) * p0 ^ 2 + 6 * (1 + 75 / 10 * u) * p0 ^ 2 * etaMin
            + 1000 / 6 * etaMin * (1 + u) + 1000 * (etaMin * etaMin) := by ring
      have h1 : (1 + 75 / 10 * u) * (1 + u) * p0 ^ 2 ≤ (1 + 851 / 100 * u) * p0 ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ p20
        have : u * u ≤ u * (1 / 10 ^ 6) := mul_le_mul_of_nonneg_left u1 u0
        nlinarith
      have h2 : 6 * (1 + 75 / 10 * u) * p0 ^ 2 * etaMin ≤ 7 / 10 ^ 6 * u * p0 ^ 2 := by
        have a1 : (1 + 75 / 10 * u) * etaMin ≤ 7 / 6 * etaMin := mul_le_mul_of_nonneg_right (by linarith) η0
        have a2 := mul_le_mul_of_nonneg_right
          (a1.trans (by linarith : 7 / 6 * etaMin ≤ 7 / 6 * (u / 10 ^ 6))) (show 0 ≤ 6 * p0 ^ 2 by positivity)
        linarith
      have h3 : 1000 / 6 * etaMin * (1 + u) ≤ 1000 / 6 * etaMin * (11 / 10) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : etaMin * etaMin ≤ etaMin * (1 / 10 ^ 6) := mul_le_mul_of_nonneg_left (by linarith) η0
      have h5 := mul_nonneg u0 p20
      linarith
  have Tr0 : 0 ≤ T * r := mul_nonneg T0 r0
  refine ⟨Tr0, ?_⟩
  have V := near_rn M Tr Tr0 (sq_nonneg p0) (by norm_num) (by norm_num) (by positivity)
  obtain ⟨⟨Vl, Vu⟩, V0⟩ := V
  obtain ⟨v, hv⟩ : ∃ v, v = M.rn (T * r) := ⟨_, rfl⟩
  rw [← hv] at Vl Vu V0 ⊢
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / 10 ^ 160 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have tt : 2 * (200 * etaMin) + etaMin ≤ t ^ 2 := by
    have h := eta_ten (k := 160 * 2 + 3) (by norm_num)
    rw [pow_add] at h
    have h2 : (1 : ℝ) / (10 ^ (160 * 2) * 10 ^ 3) = 1 / 10 ^ (160 * 2) / 1000 := by rw [div_div]; norm_num
    have h3 : (0 : ℝ) ≤ 1 / 10 ^ (160 * 2) := by positivity
    rw [ht, div_pow, one_pow, ← pow_mul]
    linarith
  have su : Real.sqrt v ≤ (1 + 5 * u) * p0 + t := by
    have h0 : 0 ≤ (1 + 5 * u) * p0 + t := add_nonneg (mul_nonneg (by linarith) p00) t0
    rw [Real.sqrt_le_left h0]
    have h1 : (1 + (86 / 10 + 11 / 10) * u) * p0 ^ 2 ≤ ((1 + 5 * u) * p0) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [mul_nonneg u0 u0]
    have h2 := mul_nonneg (mul_nonneg (show 0 ≤ 1 + 5 * u by linarith) p00) t0
    have e : ((1 + 5 * u) * p0 + t) ^ 2
        = ((1 + 5 * u) * p0) ^ 2 + 2 * ((1 + 5 * u) * p0 * t) + t ^ 2 := by ring
    linarith
  have sl : (1 - 5 * u) * p0 - t ≤ Real.sqrt v := by
    by_cases s : (1 - 5 * u) * p0 - t ≤ 0
    · exact s.trans (Real.sqrt_nonneg _)
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : ((1 - 5 * u) * p0) ^ 2 ≤ (1 - (86 / 10 + 11 / 10) * u) * p0 ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have : u * u ≤ u * (1 / 10 ^ 6) := mul_le_mul_of_nonneg_left u1 u0
      nlinarith
    have h2 : t * t ≤ (1 - 5 * u) * p0 * t := mul_le_mul_of_nonneg_right (by linarith) t0
    have e : ((1 - 5 * u) * p0 - t) ^ 2
        = ((1 - 5 * u) * p0) ^ 2 - 2 * ((1 - 5 * u) * p0 * t) + t * t := by ring
    have e2 : t ^ 2 = t * t := by ring
    linarith
  have s0 := Real.sqrt_nonneg v
  have e := abs_le.1 (rn_err M (Real.sqrt v))
  rw [abs_of_nonneg s0] at e
  have ts : 2 * t + etaMin ≤ 1 / 10 ^ 158 := by
    have h1 : etaMin ≤ t := by rw [ht]; exact eta_ten (by norm_num)
    have h2 : t = 1 / 10 ^ 158 / 100 := by
      rw [ht, show (160 : ℕ) = 158 + 2 from rfl, pow_add, div_div]; norm_num
    have h3 : (0 : ℝ) ≤ 1 / 10 ^ 158 := by positivity
    linarith
  have up0 : u * Real.sqrt v ≤ u * ((1 + 5 * u) * p0 + t) := mul_le_mul_of_nonneg_left su u0
  have e2 : u * ((1 + 5 * u) * p0 + t) = u * p0 + 5 * (u * u * p0) + u * t := by ring
  have h5 : u * u * p0 ≤ u * p0 / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right u1 (mul_nonneg u0 p00)
    linarith
  have h6 : u * t ≤ t := mul_le_of_le_one_left t0 (by linarith)
  have h7 := mul_nonneg u0 p00
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [e.1]
  · linarith [e.2]

/-- The computed `p` of a matrix whose stored differences are `cᵢ` up to one rounding. -/
theorem spread_err (M : ArithModel) {c1 c2 c3 a b d e1 e2 e3 r p0 : ℝ} (h1 : |e1 - c1| ≤ u * |c1| + etaMin)
    (h2 : |e2 - c2| ≤ u * |c2| + etaMin) (h3 : |e3 - c3| ≤ u * |c3| + etaMin)
    (hr : |r - 1 / 6| ≤ u / 6 + etaMin) (p00 : 0 ≤ p0)
    (psq : p0 ^ 2 = (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + 2 * (a ^ 2 + b ^ 2 + d ^ 2)) / 6) :
    let o := M.rn (M.rn (M.rn (a ^ 2) + M.rn (b ^ 2)) + M.rn (d ^ 2))
    let T := M.rn (M.rn (M.rn (M.rn (e1 ^ 2) + M.rn (e2 ^ 2)) + M.rn (e3 ^ 2)) + M.rn (2 * o))
    0 ≤ T * r ∧ |M.rn (Real.sqrt (M.rn (T * r))) - p0| ≤ 7 * u * p0 + 1 / 10 ^ 158 := by
  intro o T
  have u0 := u_nonneg
  have η0 := etaMin_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have ηu : etaMin ≤ u / 10 ^ 6 := (eta_ten (k := 30) (by norm_num)).trans (by unfold u; norm_num)
  have sq0 : ∀ x : ℝ, |x - x| ≤ u * |x| + etaMin := by
    intro x
    rw [sub_self, abs_zero]
    exact add_nonneg (mul_nonneg u0 (abs_nonneg _)) η0
  have q1 := near_square M h1
  have q2 := near_square M h2
  have q3 := near_square M h3
  have w1 := near_square M (sq0 a)
  have w2 := near_square M (sq0 b)
  have w3 := near_square M (sq0 d)
  -- the off-diagonal sum
  have o1 := near_rn M (near_add w1.1 w2.1) (add_nonneg w1.2 w2.2) (by positivity) (by norm_num) (by norm_num)
    (by positivity)
  have o2 := near_rn M (near_add o1.1 (near_mono w3.1 (by norm_num) le_rfl (sq_nonneg d)))
    (add_nonneg o1.2 w3.2) (by positivity) (by norm_num) (by norm_num) (by positivity)
  have o3 := near_rn M (k := 31 / 10 + 11 / 10 + 11 / 10) (y := 2 * (a ^ 2 + b ^ 2 + d ^ 2))
    (t := 2 * (2 * (2 * (5 * etaMin + 5 * etaMin) + etaMin + 5 * etaMin) + etaMin)) (x := 2 * o)
    ⟨by have := o2.1.1; change _ ≤ 2 * M.rn _; linarith,
      by have := o2.1.2; change 2 * M.rn _ ≤ _; linarith⟩
    (mul_nonneg zero_le_two o2.2) (by positivity) (by norm_num) (by norm_num) (by positivity)
  -- the sum of the squares
  have s1 := near_rn M (near_add q1.1 q2.1) (add_nonneg q1.2 q2.2) (by positivity) (by norm_num) (by norm_num)
    (by positivity)
  have s2 := near_rn M (near_add s1.1 (near_mono q3.1 (by norm_num) le_rfl (sq_nonneg c3)))
    (add_nonneg s1.2 q3.2) (by positivity) (by norm_num) (by norm_num) (by positivity)
  have s3 := near_rn M (near_add (near_mono s2.1 (show (31 / 10 + 11 / 10 + 11 / 10 : ℝ)
      ≤ 31 / 10 + 11 / 10 + 11 / 10 + 11 / 10 by norm_num) le_rfl (by positivity)) (near_mono o3.1
      (show (31 / 10 + 11 / 10 + 11 / 10 + 11 / 10 : ℝ) ≤ 31 / 10 + 11 / 10 + 11 / 10 + 11 / 10 by norm_num)
      le_rfl (by positivity)))
    (add_nonneg s2.2 o3.2) (by positivity) (by norm_num) (by norm_num) (by positivity)
  have six : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + 2 * (a ^ 2 + b ^ 2 + d ^ 2) = 6 * p0 ^ 2 := by rw [psq]; ring
  have TN : Near (75 / 10) (1000 * etaMin) (6 * p0 ^ 2) T := by
    have h := s3.1
    rw [six] at h
    refine near_mono h (by norm_num) ?_ (by positivity)
    linarith
  have T0 : 0 ≤ T := s3.2
  clear_value T
  exact spread_tail M p00 T0 TN hr

end bounds.second_model_suprema.eig

/-!
# Helpers for `extreme_eigenvalues`: the whole run

The determinant, the angles, the two values, and all cases of values that are not finite.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace bounds.second_model_suprema.eig

/-! ## Finite operations -/

theorem rn_fin (M : ArithModel) {x : ℝ} (h : |x| ≤ 2 ^ 1022) : |M.rn x| ≤ omegaMax := by
  have h1 := rn_err M x
  have h2 := abs_sub_abs_le_abs_sub (M.rn x) x
  have h3 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 2 by unfold u; norm_num) (abs_nonneg x)
  have e : etaMin ≤ 1 := (eta_ten (k := 0) (by norm_num)).trans (by norm_num)
  have h4 : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax le_rfl
  have h5 : (3 : ℝ) / 2 * 2 ^ 1022 + 1 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ 1022 by
      rw [show (1023 : ℤ) = ((1022 + 1 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_succ']]
    have : (2 : ℝ) ≤ 2 ^ 1022 := le_self_pow₀ one_le_two (by norm_num)
    generalize (2 : ℝ) ^ 1022 = X at this ⊢
    linarith
  generalize (2 : ℝ) ^ (1023 : ℤ) = Y at h4 h5
  generalize (2 : ℝ) ^ 1022 = X at h h5
  linarith

private lemma big {x : ℝ} {n : ℕ} (h : |x| ≤ 2 ^ n) (hn : n ≤ 1022) : |x| ≤ 2 ^ 1022 :=
  h.trans (pow_le_pow_right₀ one_le_two hn)

theorem add_of (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : |a.val + b.val| ≤ 2 ^ 1022) :
    (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  have f := (add_rn_isFin_iff M).2 ⟨ha, hb, rn_fin M h⟩
  exact ⟨f, add_rn_val M f⟩

theorem mul_of (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : |a.val * b.val| ≤ 2 ^ 1022) :
    (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  have f := (mul_rn_isFin_iff M).2 ⟨ha, hb, rn_fin M h⟩
  exact ⟨f, mul_rn_val M f⟩

theorem sub_of (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : |a.val - b.val| ≤ 2 ^ 1022) :
    (M.sub_rn a b).IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  have e : M.sub_rn (.finite x hx) (.finite y hy) = roundRNVal M.rn M.rn_mem (x - y) := by
    rw [M.sub_rn_eq, sub_eq_add_neg]; rfl
  have f : (M.sub_rn (.finite x hx) (.finite y hy)).IsFin := by
    rw [e, roundRNVal_isFin_iff]; exact rn_fin M h
  exact ⟨f, sub_rn_val M f⟩

theorem div_of (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (b0 : b.val ≠ 0)
    (h : |a.val / b.val| ≤ 2 ^ 1022) : (M.div_rn a b).IsFin ∧ (M.div_rn a b).val = M.rn (a.val / b.val) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  have e : M.div_rn (.finite x hx) (.finite y hy) = roundRNVal M.rn M.rn_mem (x / y) := M.div_rn_fin x hx y hy b0
  have f : (M.div_rn (.finite x hx) (.finite y hy)).IsFin := by
    rw [e, roundRNVal_isFin_iff]; exact rn_fin M h
  refine ⟨f, ?_⟩
  rw [e] at f ⊢
  exact roundRNVal_val M f

theorem fin_abs_le {x : Float64Val} (h : x.IsFin) : |x.val| ≤ omegaMax := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin h
  exact hy.2

theorem omega_le : omegaMax ≤ 2 ^ 1024 := by
  unfold omegaMax
  have : (0 : ℝ) ≤ 2 ^ (971 : ℤ) := zpow_nonneg zero_le_two _
  have e : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by
    rw [show (1024 : ℤ) = ((1024 : ℕ) : ℤ) by norm_num, zpow_natCast]
  rw [e]
  exact sub_le_self _ this

theorem lit_nat (M : ArithModel) (n : ℤ) (h : |n| ≤ 100) : (lit M (n : ℝ)).IsFin ∧ (lit M (n : ℝ)).val = n := by
  have b : |(n : ℝ)| ≤ 100 := by exact_mod_cast h
  obtain ⟨f, v⟩ := lit_val M (x := (n : ℝ)) (b.trans (le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ (7 : ℤ))
    (two_zpow_le_omegaMax (by norm_num))))
  refine ⟨f, v.trans (rn_of_unbounded M ⟨n, 0, le_trans h (by norm_num), by norm_num, by simp⟩)⟩

theorem lit_two (M : ArithModel) : (lit M 2).IsFin ∧ (lit M 2).val = 2 := by
  have h := lit_nat M 2 (by norm_num)
  simpa using h

theorem lit_three (M : ArithModel) : (lit M 3).IsFin ∧ (lit M 3).val = 3 := by
  have h := lit_nat M 3 (by norm_num)
  simpa using h

theorem lit_six (M : ArithModel) : (lit M 6).IsFin ∧ (lit M 6).val = 6 := by
  have h := lit_nat M 6 (by norm_num)
  simpa using h

theorem lit_tiny (M : ArithModel) : (lit M (1 / 10 ^ 300)).IsFin ∧ 1 / 10 ^ 301 ≤ (lit M (1 / 10 ^ 300)).val ∧
    (lit M (1 / 10 ^ 300)).val ≤ 2 / 10 ^ 300 := by
  have b : |(1 : ℝ) / 10 ^ 300| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    exact ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))).trans
      (le_trans (by norm_num : (1 : ℝ) ≤ 2 ^ (0 : ℤ)) (two_zpow_le_omegaMax (by norm_num)))
  obtain ⟨f, v⟩ := lit_val M b
  have e := abs_le.1 (rn_err M (1 / 10 ^ 300))
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 300)] at e
  have hu : u ≤ 1 / 100 := by unfold u; norm_num
  have hη : etaMin ≤ 1 / 10 ^ 300 / 100 := by
    have h := eta_ten (k := 300 + 2) (by norm_num)
    rw [pow_add] at h
    exact h.trans (le_of_eq (by rw [div_div]; norm_num))
  have hu2 : u * (1 / 10 ^ 300) ≤ 1 / 100 * (1 / 10 ^ 300) := mul_le_mul_of_nonneg_right hu (by positivity)
  have h10 : (1 : ℝ) / 10 ^ (300 + 1) = 1 / 10 ^ 300 / 10 := by rw [pow_add, div_div, pow_one]
  have h0 : (0 : ℝ) ≤ 1 / 10 ^ 300 := by positivity
  have k : 1 / 10 ^ 301 ≤ 1 / 10 ^ 300 - (u * (1 / 10 ^ 300) + etaMin) := by
    change (1 : ℝ) / 10 ^ (300 + 1) ≤ _
    rw [h10]; linarith
  have k2 : 1 / 10 ^ 300 + (u * (1 / 10 ^ 300) + etaMin) ≤ 2 / 10 ^ 300 := by
    rw [show (2 : ℝ) / 10 ^ 300 = 2 * (1 / 10 ^ 300) by rw [mul_one_div]]
    linarith
  refine ⟨f, ?_, ?_⟩ <;> rw [v]
  · linarith [e.1]
  · linarith [e.2]

/-- The reciprocal of a small natural number. -/
theorem recip (M : ArithModel) {c : ℝ} (cf : (lit M c).IsFin) (cv : (lit M c).val = c) (c1 : 1 ≤ c) :
    (M.div_rn float64One (lit M c)).IsFin ∧ (M.div_rn float64One (lit M c)).val = M.rn (1 / c) ∧
      |(M.div_rn float64One (lit M c)).val - 1 / c| ≤ u / c + etaMin := by
  have c0 : 0 < c := lt_of_lt_of_le one_pos c1
  have one : float64One.IsFin ∧ float64One.val = 1 := ⟨trivial, rfl⟩
  have q : |float64One.val / (lit M c).val| ≤ 2 ^ 1022 := by
    rw [one.2, cv, abs_of_nonneg (by positivity)]
    exact ((div_le_one c0).2 c1).trans (one_le_pow₀ one_le_two)
  obtain ⟨f, v⟩ := div_of M one.1 cf (by rw [cv]; exact c0.ne') q
  rw [one.2, cv] at v
  refine ⟨f, v, ?_⟩
  rw [v]
  refine (rn_err M _).trans (le_of_eq ?_)
  rw [abs_of_nonneg (by positivity), mul_one_div]

/-! ## The determinant -/

private lemma term (M : ArithModel) {b c d e f : Float64Val} (bf : b.IsFin) (cf : c.IsFin) (df : d.IsFin)
    (ef : e.IsFin) (ff : f.IsFin) (bb : |b.val| ≤ 3) (cb : |c.val| ≤ 3) (db : |d.val| ≤ 3) (eb : |e.val| ≤ 3)
    (fb : |f.val| ≤ 3) :
    let t := M.mul_rn b (M.sub_rn (M.mul_rn c d) (M.mul_rn e f))
    let W := |b.val| * (|c.val * d.val| + |e.val * f.val|)
    t.IsFin ∧ |t.val - b.val * (c.val * d.val - e.val * f.val)| ≤ 301 / 100 * u * W + 40 * etaMin ∧
      W ≤ 54 := by
  intro t W
  have u0 := u_nonneg
  have η0 := etaMin_nonneg
  have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
  have η1 : etaMin ≤ 1 / 1000 := (eta_ten (k := 3) (by norm_num)).trans (by norm_num)
  have p9 : ∀ {x y : ℝ}, |x| ≤ 3 → |y| ≤ 3 → |x * y| ≤ 9 := by
    intro x y hx hy
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have toB : ∀ {x : ℝ}, |x| ≤ 1000 → |x| ≤ 2 ^ 1022 := fun h =>
    big (h.trans (by norm_num : (1000 : ℝ) ≤ 2 ^ 10)) (by norm_num)
  have y1 := p9 cb db
  have y2 := p9 eb fb
  obtain ⟨P1f, P1v⟩ := mul_of M cf df (toB (y1.trans (by norm_num)))
  obtain ⟨P2f, P2v⟩ := mul_of M ef ff (toB (y2.trans (by norm_num)))
  have r1 := rn_err M (c.val * d.val)
  have r2 := rn_err M (e.val * f.val)
  rw [← P1v] at r1
  rw [← P2v] at r2
  set y := c.val * d.val with hy
  set z := e.val * f.val with hz
  set Y := |y| + |z| with hY
  have Y0 : 0 ≤ Y := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have Y18 : Y ≤ 18 := by linarith
  have P12 : |(M.mul_rn c d).val - (M.mul_rn e f).val| ≤ (1 + u) * Y + 2 * etaMin := by
    have h1 := abs_sub_abs_le_abs_sub (M.mul_rn c d).val y
    have h2 := abs_sub_abs_le_abs_sub (M.mul_rn e f).val z
    refine (abs_sub _ _).trans ?_
    have e : (1 + u) * Y = |y| + |z| + u * |y| + u * |z| := by rw [hY]; ring
    linarith
  have uY : u * Y ≤ Y / 1000 := by
    have := mul_le_mul_of_nonneg_right u1 Y0
    linarith
  obtain ⟨Df, Dv⟩ := sub_of M P1f P2f (toB (P12.trans (by
    have e : (1 + u) * Y = Y + u * Y := by ring
    linarith)))
  have r3 := (rn_err M ((M.mul_rn c d).val - (M.mul_rn e f).val)).trans
    (add_le_add (mul_le_mul_of_nonneg_left P12 u0) le_rfl)
  rw [← Dv] at r3
  have D : |(M.sub_rn (M.mul_rn c d) (M.mul_rn e f)).val - (y - z)| ≤ (2 * u + u * u) * Y + 4 * etaMin := by
    have h := abs_sub_le (M.sub_rn (M.mul_rn c d) (M.mul_rn e f)).val
      ((M.mul_rn c d).val - (M.mul_rn e f).val) (y - z)
    have h2 : |(M.mul_rn c d).val - (M.mul_rn e f).val - (y - z)| ≤ u * |y| + u * |z| + 2 * etaMin := by
      have e : (M.mul_rn c d).val - (M.mul_rn e f).val - (y - z)
          = ((M.mul_rn c d).val - y) - ((M.mul_rn e f).val - z) := by ring
      rw [e]
      exact (abs_sub _ _).trans (by linarith)
    have e1 : (2 * u + u * u) * Y = u * ((1 + u) * Y) + u * |y| + u * |z| := by rw [hY]; ring
    have h3 : u * (2 * etaMin) ≤ etaMin := by
      have := mul_le_mul_of_nonneg_right (show u * 2 ≤ 1 by linarith) η0
      linarith
    have e2 : u * ((1 + u) * Y + 2 * etaMin) = u * ((1 + u) * Y) + u * (2 * etaMin) := by ring
    linarith
  have ht : t = M.mul_rn b (M.sub_rn (M.mul_rn c d) (M.mul_rn e f)) := rfl
  rw [ht]
  generalize M.sub_rn (M.mul_rn c d) (M.mul_rn e f) = Dd at D Df ⊢
  have yz : |y - z| ≤ Y := abs_sub _ _
  have Db : |Dd.val| ≤ (1 + 2 * u + u * u) * Y + 4 * etaMin := by
    have := abs_sub_abs_le_abs_sub Dd.val (y - z)
    have e : (1 + 2 * u + u * u) * Y = Y + (2 * u + u * u) * Y := by ring
    linarith
  have uu : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left u1 u0
  have Db2 : |Dd.val| ≤ 20 := by
    refine Db.trans ?_
    have := mul_le_mul (show 1 + 2 * u + u * u ≤ 101 / 100 by linarith) Y18 Y0 (by norm_num)
    linarith
  have bD : |b.val * Dd.val| ≤ 60 := by
    rw [abs_mul]
    exact (mul_le_mul bb Db2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨tf, tv⟩ := mul_of M bf Df (toB (bD.trans (by norm_num)))
  have W0 : 0 ≤ W := mul_nonneg (abs_nonneg _) Y0
  have W54 : W ≤ 54 := (mul_le_mul bb Y18 Y0 (by norm_num)).trans (by norm_num)
  refine ⟨tf, ?_, W54⟩
  have A : |b.val * Dd.val - b.val * (y - z)| ≤ (2 * u + u * u) * W + 12 * etaMin := by
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left D (abs_nonneg _)).trans ?_
    have e : |b.val| * ((2 * u + u * u) * Y + 4 * etaMin) = (2 * u + u * u) * W + |b.val| * (4 * etaMin) := by
      change _ = (2 * u + u * u) * (|b.val| * Y) + _
      ring
    have := mul_le_mul_of_nonneg_right bb (show 0 ≤ 4 * etaMin by positivity)
    linarith
  have B : |b.val * Dd.val| ≤ (1 + 2 * u + u * u) * W + 12 * etaMin := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left Db (abs_nonneg _)).trans ?_
    have e : |b.val| * ((1 + 2 * u + u * u) * Y + 4 * etaMin)
        = (1 + 2 * u + u * u) * W + |b.val| * (4 * etaMin) := by
      change _ = (1 + 2 * u + u * u) * (|b.val| * Y) + _
      ring
    have := mul_le_mul_of_nonneg_right bb (show 0 ≤ 4 * etaMin by positivity)
    linarith
  have r4 := (rn_err M (b.val * Dd.val)).trans (add_le_add (mul_le_mul_of_nonneg_left B u0) le_rfl)
  change |(M.mul_rn b Dd).val - b.val * (y - z)| ≤ _
  rw [tv]
  have h := abs_sub_le (M.rn (b.val * Dd.val)) (b.val * Dd.val) (b.val * (y - z))
  have e1 : u * ((1 + 2 * u + u * u) * W + 12 * etaMin) = (u * (1 + 2 * u + u * u)) * W + u * (12 * etaMin) := by
    ring
  have h3 : u * (12 * etaMin) ≤ etaMin := by
    have := mul_le_mul_of_nonneg_right (show u * 12 ≤ 1 by linarith) η0
    linarith
  have k : u * (1 + 2 * u + u * u) + (2 * u + u * u) ≤ 301 / 100 * u := by
    have : u * u * u ≤ u * u * 1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg u0 u0)
    have e : u * (1 + 2 * u + u * u) + (2 * u + u * u) = 3 * u + 3 * (u * u) + u * u * u := by ring
    linarith
  have h4 := mul_le_mul_of_nonneg_right k W0
  have e5 : (u * (1 + 2 * u + u * u) + (2 * u + u * u)) * W
      = (u * (1 + 2 * u + u * u)) * W + (2 * u + u * u) * W := by ring
  linarith

/-- The determinant of the program against the exact one of the stored numbers. -/
theorem det_err (M : ArithModel) {b11 b22 b33 b12 b13 b23 : Float64Val} (f11 : b11.IsFin) (f22 : b22.IsFin)
    (f33 : b33.IsFin) (f12 : b12.IsFin) (f13 : b13.IsFin) (f23 : b23.IsFin) (h11 : |b11.val| ≤ 3)
    (h22 : |b22.val| ≤ 3) (h33 : |b33.val| ≤ 3) (h12 : |b12.val| ≤ 3) (h13 : |b13.val| ≤ 3)
    (h23 : |b23.val| ≤ 3) :
    (det M b11 b22 b33 b12 b13 b23).IsFin ∧
    |(det M b11 b22 b33 b12 b13 b23).val
      - (b11.val * (b22.val * b33.val - b23.val * b23.val) - b12.val * (b12.val * b33.val - b23.val * b13.val)
        + b13.val * (b12.val * b23.val - b22.val * b13.val))|
      ≤ 502 / 100 * u * (|b11.val| * (|b22.val * b33.val| + |b23.val * b23.val|)
        + |b12.val| * (|b12.val * b33.val| + |b23.val * b13.val|)
        + |b13.val| * (|b12.val * b23.val| + |b22.val * b13.val|)) + 200 * etaMin := by
  have u0 := u_nonneg
  have η0 := etaMin_nonneg
  have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
  obtain ⟨t1f, t1e, W1⟩ := term M f11 f22 f33 f23 f23 h11 h22 h33 h23 h23
  obtain ⟨t2f, t2e, W2⟩ := term M f12 f12 f33 f23 f13 h12 h12 h33 h23 h13
  obtain ⟨t3f, t3e, W3⟩ := term M f13 f12 f23 f22 f13 h13 h12 h23 h22 h13
  unfold det
  set T1 := M.mul_rn b11 (M.sub_rn (M.mul_rn b22 b33) (M.mul_rn b23 b23)) with hT1
  set T2 := M.mul_rn b12 (M.sub_rn (M.mul_rn b12 b33) (M.mul_rn b23 b13)) with hT2
  set T3 := M.mul_rn b13 (M.sub_rn (M.mul_rn b12 b23) (M.mul_rn b22 b13)) with hT3
  set y1 := b11.val * (b22.val * b33.val - b23.val * b23.val) with hy1
  set y2 := b12.val * (b12.val * b33.val - b23.val * b13.val) with hy2
  set y3 := b13.val * (b12.val * b23.val - b22.val * b13.val) with hy3
  set V1 := |b11.val| * (|b22.val * b33.val| + |b23.val * b23.val|) with hV1
  set V2 := |b12.val| * (|b12.val * b33.val| + |b23.val * b13.val|) with hV2
  set V3 := |b13.val| * (|b12.val * b23.val| + |b22.val * b13.val|) with hV3
  have yV : ∀ b c d : ℝ, |b * (c - d)| ≤ |b| * (|c| + |d|) := by
    intro b c d
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
  have a1 : |y1| ≤ V1 := yV _ _ _
  have a2 : |y2| ≤ V2 := yV _ _ _
  have a3 : |y3| ≤ V3 := yV _ _ _
  have V10 : 0 ≤ V1 := (abs_nonneg _).trans a1
  have V20 : 0 ≤ V2 := (abs_nonneg _).trans a2
  have V30 : 0 ≤ V3 := (abs_nonneg _).trans a3
  have η1 : etaMin ≤ 1 / 1000 := (eta_ten (k := 3) (by norm_num)).trans (by norm_num)
  have Tb : ∀ {T : Float64Val} {y V : ℝ}, |T.val - y| ≤ 301 / 100 * u * V + 40 * etaMin → |y| ≤ V → 0 ≤ V →
      |T.val| ≤ (1 + 301 / 100 * u) * V + 40 * etaMin := by
    intro T y V h a V0
    have := abs_sub_abs_le_abs_sub T.val y
    have e : (1 + 301 / 100 * u) * V = V + 301 / 100 * u * V := by ring
    linarith
  have b1 := Tb t1e a1 V10
  have b2 := Tb t2e a2 V20
  have b3 := Tb t3e a3 V30
  have small : ∀ {V : ℝ}, 0 ≤ V → V ≤ 54 → (1 + 301 / 100 * u) * V + 40 * etaMin ≤ 56 := by
    intro V V0 V54
    have := mul_le_mul (show 1 + 301 / 100 * u ≤ 101 / 100 by linarith) V54 V0 (by norm_num)
    linarith
  have c1 := b1.trans (small V10 W1)
  have c2 := b2.trans (small V20 W2)
  have c3 := b3.trans (small V30 W3)
  have toB : ∀ {x : ℝ}, |x| ≤ 1000 → |x| ≤ 2 ^ 1022 := fun h =>
    big (h.trans (by norm_num : (1000 : ℝ) ≤ 2 ^ 10)) (by norm_num)
  have d12 : |T1.val - T2.val| ≤ 112 := (abs_sub _ _).trans (by linarith)
  obtain ⟨Sf, Sv⟩ := sub_of M t1f t2f (toB (d12.trans (by norm_num)))
  have r1 := rn_err M (T1.val - T2.val)
  rw [← Sv] at r1
  have Sb : |(M.sub_rn T1 T2).val| ≤ (1 + u) * |T1.val - T2.val| + etaMin := by
    have := abs_sub_abs_le_abs_sub (M.sub_rn T1 T2).val (T1.val - T2.val)
    have e : (1 + u) * |T1.val - T2.val| = |T1.val - T2.val| + u * |T1.val - T2.val| := by ring
    linarith
  have Sb2 : |(M.sub_rn T1 T2).val| ≤ 113 := by
    refine Sb.trans ?_
    have := mul_le_mul (show 1 + u ≤ 1001 / 1000 by linarith) d12 (abs_nonneg _) (by norm_num)
    linarith
  generalize M.sub_rn T1 T2 = S at r1 Sb Sb2 Sf
  have d3 : |S.val + T3.val| ≤ 170 := (abs_add_le _ _).trans (by linarith)
  obtain ⟨Rf, Rv⟩ := add_of M Sf t3f (toB (d3.trans (by norm_num)))
  have r2 := rn_err M (S.val + T3.val)
  rw [← Rv] at r2
  generalize M.add_rn S T3 = R at r2 Rf ⊢
  refine ⟨Rf, ?_⟩
  set V := V1 + V2 + V3 with hV
  have V0 : 0 ≤ V := add_nonneg (add_nonneg V10 V20) V30
  have uV := mul_nonneg u0 V0
  have uη : u * etaMin ≤ etaMin := mul_le_of_le_one_left η0 (by linarith)
  have uuV : u * (u * V) ≤ u * V / 1000 := by
    have := mul_le_mul_of_nonneg_right u1 uV
    linarith
  have T12 : |T1.val - T2.val| ≤ (1 + 301 / 100 * u) * (V1 + V2) + 80 * etaMin := by
    refine (abs_sub _ _).trans ?_
    have e : (1 + 301 / 100 * u) * (V1 + V2) = (1 + 301 / 100 * u) * V1 + (1 + 301 / 100 * u) * V2 := by ring
    linarith
  have T12' : |T1.val - T2.val| ≤ (1 + 301 / 100 * u) * V + 80 * etaMin := by
    refine T12.trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) le_rfl)
  have uT := mul_le_mul_of_nonneg_left T12' u0
  have eT : u * ((1 + 301 / 100 * u) * V + 80 * etaMin) = u * V + 301 / 100 * (u * (u * V)) + 80 * (u * etaMin) := by
    ring
  have ST : |S.val + T3.val| ≤ (1 + u) * |T1.val - T2.val| + etaMin + |T3.val| :=
    (abs_add_le _ _).trans (add_le_add Sb le_rfl)
  have ST' : |S.val + T3.val| ≤ 10011 / 10000 * V + 130 * etaMin := by
    refine ST.trans ?_
    have e : (1 + u) * |T1.val - T2.val| = |T1.val - T2.val| + u * |T1.val - T2.val| := by ring
    have h3 : (1 + 301 / 100 * u) * (V1 + V2) + (1 + 301 / 100 * u) * V3 = (1 + 301 / 100 * u) * V := by
      rw [hV]; ring
    have e4 : (1 + 301 / 100 * u) * V = V + 301 / 100 * (u * V) := by ring
    have u80' : 80 * (u * etaMin) ≤ etaMin := by
      have := mul_le_mul_of_nonneg_right (show u * 80 ≤ 1 by unfold u; norm_num) η0
      linarith
    have h5 : u * V ≤ V / 10 ^ 6 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 6 by unfold u; norm_num) V0
      linarith
    linarith
  have uS := mul_le_mul_of_nonneg_left ST' u0
  have eS : u * (10011 / 10000 * V + 130 * etaMin) = 10011 / 10000 * (u * V) + 130 * (u * etaMin) := by ring
  have h1 := abs_sub_le R.val (S.val + T3.val) (y1 - y2 + y3)
  have h2 : |S.val + T3.val - (y1 - y2 + y3)| ≤ |S.val - (T1.val - T2.val)| + |T1.val - y1| + |T2.val - y2|
      + |T3.val - y3| := by
    have e : S.val + T3.val - (y1 - y2 + y3)
        = (S.val - (T1.val - T2.val)) + (T1.val - y1) - (T2.val - y2) + (T3.val - y3) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have e3 : 301 / 100 * u * V1 + 301 / 100 * u * V2 + 301 / 100 * u * V3 = 301 / 100 * (u * V) := by
    rw [hV]; ring
  have e6 : 502 / 100 * u * V = 502 / 100 * (u * V) := by ring
  have u80 : 80 * (u * etaMin) ≤ etaMin := by
    have := mul_le_mul_of_nonneg_right (show u * 80 ≤ 1 by unfold u; norm_num) η0
    linarith
  have u130 : 130 * (u * etaMin) ≤ etaMin := by
    have := mul_le_mul_of_nonneg_right (show u * 130 ≤ 1 by unfold u; norm_num) η0
    linarith
  linarith

/-- A product of three factors that are each `κ βᵢ` up to `2.01 u` and `τ`. -/
private lemma prod3 {κ τ x y z a b c : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ ≤ 101 / 100) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1 / 100)
    (hx : |x| ≤ 3) (hy : |y| ≤ 3) (hz : |z| ≤ 3) (ha : |a - κ * x| ≤ 201 / 100 * u * |κ * x| + τ)
    (hb : |b - κ * y| ≤ 201 / 100 * u * |κ * y| + τ) (hc : |c - κ * z| ≤ 201 / 100 * u * |κ * z| + τ) :
    |a * b * c - κ ^ 3 * (x * y * z)| ≤ 61 / 10 * u * κ ^ 3 * |x * y * z| + 100 * τ := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  obtain ⟨X, hX⟩ : ∃ X, X = κ * x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = κ * y := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = κ * z := ⟨_, rfl⟩
  rw [← hX] at ha
  rw [← hY] at hb
  rw [← hZ] at hc
  have bnd : ∀ {w W : ℝ}, |w| ≤ 3 → W = κ * w → |W| ≤ 304 / 100 := by
    intro w W hw h
    rw [h, abs_mul, abs_of_nonneg κ0]
    exact (mul_le_mul κ1 hw (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have X3 := bnd hx hX
  have Y3 := bnd hy hY
  have Z3 := bnd hz hZ
  set k := 201 / 100 * u with hk
  have k0 : 0 ≤ k := by positivity
  have k1 : k ≤ 1 / 10 ^ 5 := by rw [hk]; linarith
  have big : ∀ {w W : ℝ}, |w - W| ≤ k * |W| + τ → |w| ≤ (1 + k) * |W| + τ := by
    intro w W h
    have := abs_sub_abs_le_abs_sub w W
    have e : (1 + k) * |W| = |W| + k * |W| := by ring
    linarith
  have a1 := big ha
  have b1 := big hb
  have small : ∀ {W : ℝ}, |W| ≤ 304 / 100 → (1 + k) * |W| + τ ≤ 31 / 10 := by
    intro W h
    have := mul_le_mul (show 1 + k ≤ 100001 / 100000 by linarith) h (abs_nonneg _) (by norm_num)
    linarith
  have a2 := a1.trans (small X3)
  have b2 := b1.trans (small Y3)
  have split : a * b * c - κ ^ 3 * (x * y * z)
      = (a - X) * Y * Z + a * (b - Y) * Z + a * b * (c - Z) := by rw [hX, hY, hZ]; ring
  have t1 : |(a - X) * Y * Z| ≤ k * (|X| * |Y| * |Z|) + 10 * τ := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (abs_nonneg Y)) (abs_nonneg Z)
    refine h.trans ?_
    have e : (k * |X| + τ) * |Y| * |Z| = k * (|X| * |Y| * |Z|) + τ * (|Y| * |Z|) := by ring
    have := mul_le_mul_of_nonneg_left (mul_le_mul Y3 Z3 (abs_nonneg _) (by norm_num)) τ0
    linarith
  have t2 : |a * (b - Y) * Z| ≤ (1 + k) * k * (|X| * |Y| * |Z|) + 20 * τ := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul a1 hb (abs_nonneg _) (by positivity)) (abs_nonneg Z)
    refine h.trans ?_
    have e : ((1 + k) * |X| + τ) * (k * |Y| + τ) * |Z|
        = (1 + k) * k * (|X| * |Y| * |Z|) + τ * (((1 + k) * |X| + τ) * |Z|) + τ * (k * (|Y| * |Z|)) := by ring
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul (small X3) Z3 (abs_nonneg _) (by norm_num)) τ0
    have h2 : k * (|Y| * |Z|) ≤ 1 := by
      have := mul_le_mul k1 (mul_le_mul Y3 Z3 (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
      exact this.trans (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 τ0
    linarith
  have t3 : |a * b * (c - Z)| ≤ (1 + k) * (1 + k) * k * (|X| * |Y| * |Z|) + 30 * τ := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul (mul_le_mul a1 b1 (abs_nonneg _) (by positivity)) hc (abs_nonneg _) (by positivity)
    refine h.trans ?_
    have e : ((1 + k) * |X| + τ) * ((1 + k) * |Y| + τ) * (k * |Z| + τ)
        = (1 + k) * (1 + k) * k * (|X| * |Y| * |Z|) + τ * (((1 + k) * |X| + τ) * ((1 + k) * |Y| + τ))
          + τ * (k * |Z| * ((1 + k) * |X|)) + τ * (k * |Z| * ((1 + k) * |Y|)) + τ * (τ * (k * |Z|)) := by
      ring
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul (small X3) (small Y3) (by positivity) (by norm_num)) τ0
    have kz : k * |Z| ≤ 1 / 1000 := by
      have := mul_le_mul k1 Z3 (abs_nonneg _) (by norm_num)
      exact this.trans (by norm_num)
    have s' : ∀ {W : ℝ}, |W| ≤ 304 / 100 → (1 + k) * |W| ≤ 31 / 10 := fun h => by
      have := small h; linarith
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul kz (s' X3) (by positivity) (by norm_num)) τ0
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul kz (s' Y3) (by positivity) (by norm_num)) τ0
    have h4 := mul_le_mul_of_nonneg_left
      (mul_le_mul τ1 kz (by positivity) (by norm_num)) τ0
    linarith
  have XYZ : |X| * |Y| * |Z| = κ ^ 3 * |x * y * z| := by
    rw [hX, hY, hZ, abs_mul κ x, abs_mul κ y, abs_mul κ z, abs_mul (x * y) z, abs_mul x y, abs_of_nonneg κ0]
    ring
  have N0 : 0 ≤ |X| * |Y| * |Z| := by positivity
  have coef : k + (1 + k) * k + (1 + k) * (1 + k) * k ≤ 61 / 10 * u := by
    have e : k + (1 + k) * k + (1 + k) * (1 + k) * k = k * (3 + 3 * k + k ^ 2) := by ring
    have h1 : k ^ 2 ≤ 1 / 10 ^ 5 := by
      have := mul_le_mul k1 k1 k0 (by norm_num)
      rw [← pow_two] at this
      exact this.trans (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (show 3 + 3 * k + k ^ 2 ≤ 3001 / 1000 by linarith) k0
    rw [e, hk] at *
    linarith
  have h := mul_le_mul_of_nonneg_right coef N0
  rw [split]
  refine (abs_add_three _ _ _).trans ?_
  have e : 61 / 10 * u * κ ^ 3 * |x * y * z| = 61 / 10 * u * (|X| * |Y| * |Z|) := by rw [XYZ]; ring
  have e2 : (k + (1 + k) * k + (1 + k) * (1 + k) * k) * (|X| * |Y| * |Z|)
      = k * (|X| * |Y| * |Z|) + (1 + k) * k * (|X| * |Y| * |Z|) + (1 + k) * (1 + k) * k * (|X| * |Y| * |Z|) := by
    ring
  rw [← XYZ] at *
  linarith

private lemma sum_main {b11 b22 b33 b12 b13 b23 β11 β22 β33 β12 β13 β23 k τ : ℝ}
    (p1 : |b11 * b22 * b33 - k * (β11 * β22 * β33)| ≤ 61 / 10 * u * k * |β11 * β22 * β33| + 100 * τ)
    (p2 : |b11 * b23 * b23 - k * (β11 * β23 * β23)| ≤ 61 / 10 * u * k * |β11 * β23 * β23| + 100 * τ)
    (p3 : |b12 * b12 * b33 - k * (β12 * β12 * β33)| ≤ 61 / 10 * u * k * |β12 * β12 * β33| + 100 * τ)
    (p4 : |b12 * b23 * b13 - k * (β12 * β23 * β13)| ≤ 61 / 10 * u * k * |β12 * β23 * β13| + 100 * τ)
    (p5 : |b13 * b12 * b23 - k * (β13 * β12 * β23)| ≤ 61 / 10 * u * k * |β13 * β12 * β23| + 100 * τ)
    (p6 : |b13 * b22 * b13 - k * (β13 * β22 * β13)| ≤ 61 / 10 * u * k * |β13 * β22 * β13| + 100 * τ) :
    |(b11 * (b22 * b33 - b23 * b23) - b12 * (b12 * b33 - b23 * b13) + b13 * (b12 * b23 - b22 * b13))
      - k * (β11 * (β22 * β33 - β23 * β23) - β12 * (β12 * β33 - β23 * β13) + β13 * (β12 * β23 - β22 * β13))|
      ≤ 61 / 10 * u * k * (|β11 * β22 * β33| + |β11 * β23 * β23| + |β12 * β12 * β33| + |β12 * β23 * β13|
        + |β13 * β12 * β23| + |β13 * β22 * β13|) + 600 * τ := by
  have tri : ∀ x1 x2 x3 x4 x5 x6 : ℝ, |x1 - x2 - x3 + x4 + x5 - x6|
      ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| := by
    intro x1 x2 x3 x4 x5 x6
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have t := tri (b11 * b22 * b33 - k * (β11 * β22 * β33)) (b11 * b23 * b23 - k * (β11 * β23 * β23))
    (b12 * b12 * b33 - k * (β12 * β12 * β33)) (b12 * b23 * b13 - k * (β12 * β23 * β13))
    (b13 * b12 * b23 - k * (β13 * β12 * β23)) (b13 * b22 * b13 - k * (β13 * β22 * β13))
  have s := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add p1 p2) p3) p4) p5) p6
  refine le_trans (le_of_eq (congrArg abs (by ring))) (t.trans (s.trans (le_of_eq (by ring))))

private lemma sum_mod {b11 b22 b33 b12 b13 b23 β11 β22 β33 β12 β13 β23 k τ : ℝ} (k0 : 0 ≤ k)
    (p1 : |b11 * b22 * b33 - k * (β11 * β22 * β33)| ≤ 61 / 10 * u * k * |β11 * β22 * β33| + 100 * τ)
    (p2 : |b11 * b23 * b23 - k * (β11 * β23 * β23)| ≤ 61 / 10 * u * k * |β11 * β23 * β23| + 100 * τ)
    (p3 : |b12 * b12 * b33 - k * (β12 * β12 * β33)| ≤ 61 / 10 * u * k * |β12 * β12 * β33| + 100 * τ)
    (p4 : |b12 * b23 * b13 - k * (β12 * β23 * β13)| ≤ 61 / 10 * u * k * |β12 * β23 * β13| + 100 * τ)
    (p5 : |b13 * b12 * b23 - k * (β13 * β12 * β23)| ≤ 61 / 10 * u * k * |β13 * β12 * β23| + 100 * τ)
    (p6 : |b13 * b22 * b13 - k * (β13 * β22 * β13)| ≤ 61 / 10 * u * k * |β13 * β22 * β13| + 100 * τ) :
    |b11| * (|b22 * b33| + |b23 * b23|) + |b12| * (|b12 * b33| + |b23 * b13|)
      + |b13| * (|b12 * b23| + |b22 * b13|)
      ≤ (1 + 61 / 10 * u) * k * (|β11 * β22 * β33| + |β11 * β23 * β23| + |β12 * β12 * β33| + |β12 * β23 * β13|
        + |β13 * β12 * β23| + |β13 * β22 * β13|) + 600 * τ := by
  have one : ∀ {a b c x y z : ℝ}, |a * b * c - k * (x * y * z)| ≤ 61 / 10 * u * k * |x * y * z| + 100 * τ →
      |a * b * c| ≤ (1 + 61 / 10 * u) * k * |x * y * z| + 100 * τ := by
    intro a b c x y z h
    have t := abs_sub_abs_le_abs_sub (a * b * c) (k * (x * y * z))
    rw [abs_mul k, abs_of_nonneg k0] at t
    have e : (1 + 61 / 10 * u) * k * |x * y * z| = k * |x * y * z| + 61 / 10 * u * k * |x * y * z| := by ring
    linarith
  have s := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (one p1) (one p2)) (one p3)) (one p4))
    (one p5)) (one p6)
  have e : |b11| * (|b22 * b33| + |b23 * b23|) + |b12| * (|b12 * b33| + |b23 * b13|)
      + |b13| * (|b12 * b23| + |b22 * b13|) = |b11 * b22 * b33| + |b11 * b23 * b23| + |b12 * b12 * b33|
        + |b12 * b23 * b13| + |b13 * b12 * b23| + |b13 * b22 * b13| := by
    simp only [abs_mul]; ring
  rw [e]
  exact s.trans (le_of_eq (by ring))

private lemma det_end {k N D' Db S' τ : ℝ} (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1 / 10 ^ 100) (kN : k * N ≤ 5667 / 1000)
    (kN0 : 0 ≤ k * N) (k3l : 1 - 22 * u ≤ k) (k3u : k ≤ 1 + 22 * u)
    (main : |Db - k * S'| ≤ 61 / 10 * u * k * N + 600 * τ)
    (A : |D' - Db| ≤ 502 / 100 * u * ((1 + 61 / 10 * u) * (k * N) + 600 * τ) + 1 / 10 ^ 90)
    (S2 : |S'| ≤ 202 / 100) : |D' - S'| ≤ 110 * u := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have τ3 : 3000 * τ + 1 / 10 ^ 90 + 3000 * τ ≤ u := by
    have h1 : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 ^ 90 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h2 : (6001 : ℝ) * (1 / 10 ^ 90) ≤ u := by unfold u; norm_num
    linarith
  have A2 : |D' - Db| ≤ 29 * u + 3000 * τ + 1 / 10 ^ 90 := by
    refine A.trans ?_
    have h1 : (1 + 61 / 10 * u) * (k * N) ≤ 5668 / 1000 := by
      have := mul_le_mul (show 1 + 61 / 10 * u ≤ 100001 / 100000 by linarith) kN kN0 (by norm_num)
      exact this.trans (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 502 / 100 * u by positivity)
    have h3 : 502 / 100 * u * (600 * τ) ≤ 3000 * τ := by
      have := mul_le_mul_of_nonneg_right (show 502 / 100 * u * 600 ≤ 3000 by linarith) τ0
      linarith
    have e : 502 / 100 * u * ((1 + 61 / 10 * u) * (k * N) + 600 * τ)
        = 502 / 100 * u * ((1 + 61 / 10 * u) * (k * N)) + 502 / 100 * u * (600 * τ) := by ring
    linarith
  have B : |Db - k * S'| ≤ 35 * u + 600 * τ := by
    refine main.trans (add_le_add ?_ le_rfl)
    have := mul_le_mul_of_nonneg_left kN (show (0 : ℝ) ≤ 61 / 10 * u by positivity)
    have e : 61 / 10 * u * k * N = 61 / 10 * u * (k * N) := by ring
    linarith
  have C : |k * S' - S'| ≤ 45 * u := by
    have e : k * S' - S' = (k - 1) * S' := by ring
    rw [e, abs_mul]
    have h1 : |k - 1| ≤ 22 * u := abs_le.2 ⟨by linarith, by linarith⟩
    have := mul_le_mul h1 S2 (abs_nonneg _) (by positivity)
    linarith
  have t1 := abs_sub_le D' Db S'
  have t2 := abs_sub_le Db (k * S') S'
  linarith only [t1, t2, A2, B, C, τ3, τ0]

private lemma cube_bounds {κ : ℝ} (κl : 1 - 72 / 10 * u ≤ κ) (κu : κ ≤ 1 + 72 / 10 * u) :
    0 ≤ κ ^ 3 ∧ 1 - 22 * u ≤ κ ^ 3 ∧ κ ^ 3 ≤ 1 + 22 * u := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have κ0 : 0 ≤ κ := by linarith
  have k3 : 0 ≤ κ ^ 3 := pow_nonneg κ0 3
  have k3l : 1 - 22 * u ≤ κ ^ 3 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - 72 / 10 * u) κl 3
    refine le_trans ?_ h
    have : u * u * u ≤ u * u * 1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg u0 u0)
    nlinarith [mul_nonneg u0 u0]
  have k3u : κ ^ 3 ≤ 1 + 22 * u := by
    have h := pow_le_pow_left₀ κ0 κu 3
    refine h.trans ?_
    have uu : u * u ≤ u * (1 / 10 ^ 6) := mul_le_mul_of_nonneg_left u1 u0
    have : u * u * u ≤ u * u * 1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg u0 u0)
    nlinarith
  exact ⟨k3, k3l, k3u⟩

private lemma moduli_sum {β11 β22 β33 β12 β13 β23 : ℝ}
    (fro : β11 ^ 2 + β22 ^ 2 + β33 ^ 2 + 2 * (β12 ^ 2 + β13 ^ 2 + β23 ^ 2) = 6) :
    |β11 * β22 * β33| + |β11 * β23 * β23| + |β12 * β12 * β33| + |β12 * β23 * β13| + |β13 * β12 * β23|
      + |β13 * β22 * β13| ≤ 566 / 100 := by
  refine le_trans (le_of_eq ?_) (moduli (a := β11) (b := β22) (c := β33) (x := β12) (y := β13) (z := β23) fro)
  have sq : ∀ x : ℝ, |x| * |x| = x ^ 2 := fun x => by rw [← pow_two, sq_abs]
  have s23 := sq β23
  have s12 := sq β12
  have s13 := sq β13
  simp only [abs_mul]
  linear_combination |β11| * s23 + |β33| * s12 + |β22| * s13

/-- The computed determinant against the exact one of `B₀ = (S - μ' I)/p₀`. -/
theorem det_close {κ τ D' S' b11 b22 b33 b12 b13 b23 β11 β22 β33 β12 β13 β23 : ℝ} (κl : 1 - 72 / 10 * u ≤ κ)
    (κu : κ ≤ 1 + 72 / 10 * u) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1 / 10 ^ 100)
    (fro : β11 ^ 2 + β22 ^ 2 + β33 ^ 2 + 2 * (β12 ^ 2 + β13 ^ 2 + β23 ^ 2) = 6)
    (h11 : |b11 - κ * β11| ≤ 201 / 100 * u * |κ * β11| + τ) (h22 : |b22 - κ * β22| ≤ 201 / 100 * u * |κ * β22| + τ)
    (h33 : |b33 - κ * β33| ≤ 201 / 100 * u * |κ * β33| + τ) (h12 : |b12 - κ * β12| ≤ 201 / 100 * u * |κ * β12| + τ)
    (h13 : |b13 - κ * β13| ≤ 201 / 100 * u * |κ * β13| + τ) (h23 : |b23 - κ * β23| ≤ 201 / 100 * u * |κ * β23| + τ)
    (hD : |D' - (b11 * (b22 * b33 - b23 * b23) - b12 * (b12 * b33 - b23 * b13)
        + b13 * (b12 * b23 - b22 * b13))|
      ≤ 502 / 100 * u * (|b11| * (|b22 * b33| + |b23 * b23|) + |b12| * (|b12 * b33| + |b23 * b13|)
        + |b13| * (|b12 * b23| + |b22 * b13|)) + 1 / 10 ^ 90)
    (hS : S' = β11 * (β22 * β33 - β23 * β23) - β12 * (β12 * β33 - β23 * β13) + β13 * (β12 * β23 - β22 * β13))
    (S2 : |S'| ≤ 202 / 100) : |D' - S'| ≤ 110 * u := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have κ0 : 0 ≤ κ := by linarith
  have κ1 : κ ≤ 101 / 100 := by linarith
  have τ2 : τ ≤ 1 / 100 := τ1.trans (le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num) : (10 : ℝ) ^ 2 ≤ 10 ^ 100)) (by norm_num))
  have le3 : ∀ {x : ℝ}, x ^ 2 ≤ 6 → |x| ≤ 3 := fun h =>
    abs_le_of_sq_le_sq (h.trans (by norm_num)) (by norm_num)
  have q1 := sq_nonneg β11
  have q2 := sq_nonneg β22
  have q3 := sq_nonneg β33
  have q4 := sq_nonneg β12
  have q5 := sq_nonneg β13
  have q6 := sq_nonneg β23
  have a11 := le3 (x := β11) (by linarith)
  have a22 := le3 (x := β22) (by linarith)
  have a33 := le3 (x := β33) (by linarith)
  have a12 := le3 (x := β12) (by linarith)
  have a13 := le3 (x := β13) (by linarith)
  have a23 := le3 (x := β23) (by linarith)
  have p1 := prod3 κ0 κ1 τ0 τ2 a11 a22 a33 h11 h22 h33
  have p2 := prod3 κ0 κ1 τ0 τ2 a11 a23 a23 h11 h23 h23
  have p3 := prod3 κ0 κ1 τ0 τ2 a12 a12 a33 h12 h12 h33
  have p4 := prod3 κ0 κ1 τ0 τ2 a12 a23 a13 h12 h23 h13
  have p5 := prod3 κ0 κ1 τ0 τ2 a13 a12 a23 h13 h12 h23
  have p6 := prod3 κ0 κ1 τ0 τ2 a13 a22 a13 h13 h22 h13
  obtain ⟨N, hN⟩ : ∃ N, N = |β11 * β22 * β33| + |β11 * β23 * β23| + |β12 * β12 * β33| + |β12 * β23 * β13| + |β13 * β12 * β23|
      + |β13 * β22 * β13| := ⟨_, rfl⟩
  have N5 : N ≤ 566 / 100 := hN ▸ moduli_sum fro
  have N0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨k3, k3l, k3u⟩ := cube_bounds κl κu
  have k32 : κ ^ 3 ≤ 1001 / 1000 := k3u.trans (by linarith)
  -- the exact determinant of the stored numbers
  generalize κ ^ 3 = k at p1 p2 p3 p4 p5 p6 k3 k3l k3u k32
  set Db := b11 * (b22 * b33 - b23 * b23) - b12 * (b12 * b33 - b23 * b13) + b13 * (b12 * b23 - b22 * b13) with hDb
  have main : |Db - k * S'| ≤ 61 / 10 * u * k * N + 600 * τ := by
    rw [hDb, hS, hN]; exact sum_main p1 p2 p3 p4 p5 p6
  have mod : |b11| * (|b22 * b33| + |b23 * b23|) + |b12| * (|b12 * b33| + |b23 * b13|)
      + |b13| * (|b12 * b23| + |b22 * b13|) ≤ (1 + 61 / 10 * u) * k * N + 600 * τ := by
    rw [hN]; exact sum_mod k3 p1 p2 p3 p4 p5 p6
  have kN : k * N ≤ 5667 / 1000 :=
    (mul_le_mul k32 N5 N0 (by norm_num)).trans (by norm_num)
  have kN0 : 0 ≤ k * N := mul_nonneg k3 N0
  have A : |D' - Db| ≤ 502 / 100 * u * ((1 + 61 / 10 * u) * (k * N) + 600 * τ) + 1 / 10 ^ 90 := by
    refine hD.trans (add_le_add (mul_le_mul_of_nonneg_left (mod.trans (le_of_eq (by ring))) (by positivity)) le_rfl)
  exact det_end τ0 τ1 kN kN0 k3l k3u main A S2

/-! ## The angles and the values -/

/-- From `y` to the two cosines. -/
theorem angles (M : ArithModel) {y a v1 v2 : Float64Val} (yf : y.IsFin) (y1 : |y.val| ≤ 1) (ha : a ∈ acos y)
    (h1 : v1 ∈ cos (divBy M a 3)) (h2 : v2 ∈ cos (M.add_rn (divBy M a 3) (turn M))) :
    v1.IsFin ∧ v2.IsFin ∧ |v1.val| ≤ 101 / 100 ∧ |v2.val| ≤ 101 / 100 ∧
    |v1.val - Real.cos (Real.arccos y.val / 3)| ≤ 13 * u ∧
    |v2.val - Real.cos (Real.arccos y.val / 3 + 2 * Real.pi / 3)| ≤ 26 * u := by
  have u0 := u_nonneg
  have η0 := etaMin_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have ηu : etaMin ≤ u / 10 ^ 6 := (eta_ten (k := 30) (by norm_num)).trans (by unfold u; norm_num)
  have pi0 := Real.pi_pos
  have pi4 : Real.pi ≤ 31416 / 10000 := by
    have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have pi3 := Real.pi_gt_three
  have toB : ∀ {x : ℝ}, |x| ≤ 1000 → |x| ≤ 2 ^ 1022 := fun h =>
    big (h.trans (by norm_num : (1000 : ℝ) ≤ 2 ^ 10)) (by norm_num)
  obtain ⟨af, ae⟩ := ha.2 yf y1
  have ac0 := Real.arccos_nonneg y.val
  have acp := Real.arccos_le_pi y.val
  obtain ⟨c, hc⟩ : ∃ c, c = Real.arccos y.val := ⟨_, rfl⟩
  rw [← hc] at ae ac0 acp ⊢
  have ae2 : |a.val - c| ≤ 16 * u := by
    refine ae.trans ?_
    have := mul_le_mul_of_nonneg_left (acp.trans pi4) (show 0 ≤ 5 * u by positivity)
    linarith
  have aa : |a.val| ≤ 315 / 100 := by
    have := abs_sub_abs_le_abs_sub a.val c
    rw [abs_of_nonneg ac0] at this
    linarith
  obtain ⟨r3f, -, r3e⟩ := recip M (c := 3) (lit_three M).1 (lit_three M).2 (by norm_num)
  set r3 := M.div_rn float64One (lit M 3) with hr3
  have r3e' := abs_le.1 r3e
  have r3b : |r3.val| ≤ 334 / 1000 := abs_le.2 ⟨by linarith [r3e'.1], by linarith [r3e'.2]⟩
  have ar : |a.val * r3.val| ≤ 106 / 100 := by
    rw [abs_mul]
    exact (mul_le_mul aa r3b (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨φf, φv⟩ := mul_of M af r3f (toB (ar.trans (by norm_num)))
  have φover : divBy M a 3 = M.mul_rn a r3 := rfl
  rw [← φover] at φf φv
  have φe : |(divBy M a 3).val - c / 3| ≤ 74 / 10 * u := by
    have e : a.val * r3.val - c / 3 = (a.val - c) * r3.val + c * (r3.val - 1 / 3) := by ring
    have h3 : |a.val * r3.val - c / 3| ≤ (5 * u * c + etaMin) * (334 / 1000) + c * (u / 3 + etaMin) := by
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ac0]
      exact add_le_add (mul_le_mul ae r3b (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left r3e ac0)
    have h4 : |a.val * r3.val - c / 3| ≤ 63 / 10 * u := by
      refine h3.trans ?_
      have c4 := acp.trans pi4
      have m1 := mul_le_mul_of_nonneg_left c4 u0
      have m2 := mul_le_mul_of_nonneg_right c4 η0
      linarith
    have h5 := (rn_err M (a.val * r3.val)).trans (add_le_add (mul_le_mul_of_nonneg_left ar u0) le_rfl)
    rw [← φv] at h5
    have h6 := abs_sub_le (divBy M a 3).val (a.val * r3.val) (c / 3)
    linarith
  generalize divBy M a 3 = φ at φf φe h1 h2
  have φb : |φ.val| ≤ 11 / 10 := by
    have := abs_sub_abs_le_abs_sub φ.val (c / 3)
    rw [abs_of_nonneg (show 0 ≤ c / 3 by positivity)] at this
    linarith
  -- `2π/3`
  obtain ⟨pf, pv⟩ := lit_val M (x := Real.pi) (by
    rw [abs_of_pos pi0]
    exact Real.pi_le_four.trans (le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℤ)) (two_zpow_le_omegaMax (by norm_num))))
  have pe := rn_err M Real.pi
  rw [← pv, abs_of_pos pi0] at pe
  have pe' : |(lit M Real.pi).val - Real.pi| ≤ 32 / 10 * u := by
    refine pe.trans ?_
    have := mul_le_mul_of_nonneg_left pi4 u0
    linarith
  have pb : |(lit M Real.pi).val| ≤ 315 / 100 := by
    have := abs_sub_abs_le_abs_sub (lit M Real.pi).val Real.pi
    rw [abs_of_pos pi0] at this
    linarith
  have two := lit_two M
  have tp : |(lit M 2).val * (lit M Real.pi).val| ≤ 63 / 10 := by
    rw [two.2, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  obtain ⟨mf, mv⟩ := mul_of M two.1 pf (toB (tp.trans (by norm_num)))
  have me : |(M.mul_rn (lit M 2) (lit M Real.pi)).val - 2 * Real.pi| ≤ 128 / 10 * u := by
    have h3 := (rn_err M ((lit M 2).val * (lit M Real.pi).val)).trans
      (add_le_add (mul_le_mul_of_nonneg_left tp u0) le_rfl)
    rw [← mv] at h3
    have h4 : |(lit M 2).val * (lit M Real.pi).val - 2 * Real.pi| ≤ 64 / 10 * u := by
      rw [two.2, ← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    have h5 := abs_sub_le (M.mul_rn (lit M 2) (lit M Real.pi)).val ((lit M 2).val * (lit M Real.pi).val)
      (2 * Real.pi)
    linarith
  have three := lit_three M
  have tq : |(M.mul_rn (lit M 2) (lit M Real.pi)).val / (lit M 3).val| ≤ 2101 / 1000 := by
    rw [three.2, abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3), div_le_iff₀ three_pos]
    have := abs_sub_abs_le_abs_sub (M.mul_rn (lit M 2) (lit M Real.pi)).val (2 * Real.pi)
    rw [abs_of_pos (mul_pos two_pos pi0)] at this
    linarith
  obtain ⟨tf, tv⟩ := div_of M mf three.1 (by rw [three.2]; norm_num) (toB (tq.trans (by norm_num)))
  have te : |(turn M).val - 2 * Real.pi / 3| ≤ 7 * u := by
    have h3 := (rn_err M ((M.mul_rn (lit M 2) (lit M Real.pi)).val / (lit M 3).val)).trans
      (add_le_add (mul_le_mul_of_nonneg_left tq u0) le_rfl)
    rw [← tv] at h3
    have h4 : |(M.mul_rn (lit M 2) (lit M Real.pi)).val / (lit M 3).val - 2 * Real.pi / 3| ≤ 43 / 10 * u := by
      rw [three.2, ← sub_div, abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3), div_le_iff₀ three_pos]
      linarith
    have h5 := abs_sub_le (turn M).val ((M.mul_rn (lit M 2) (lit M Real.pi)).val / (lit M 3).val)
      (2 * Real.pi / 3)
    change |(turn M).val - (M.mul_rn (lit M 2) (lit M Real.pi)).val / (lit M 3).val| ≤ _ at h3
    linarith
  have tfin : (turn M).IsFin := tf
  generalize turn M = w at tfin te h2
  have wb : |w.val| ≤ 211 / 100 := by
    have := abs_sub_abs_le_abs_sub w.val (2 * Real.pi / 3)
    rw [abs_of_pos (show 0 < 2 * Real.pi / 3 by positivity)] at this
    linarith
  have sb : |φ.val + w.val| ≤ 33 / 10 := (abs_add_le _ _).trans (by linarith)
  obtain ⟨ψf, ψv⟩ := add_of M φf tfin (toB (sb.trans (by norm_num)))
  have ψe : |(M.add_rn φ w).val - (c / 3 + 2 * Real.pi / 3)| ≤ 18 * u := by
    have h3 := (rn_err M (φ.val + w.val)).trans (add_le_add (mul_le_mul_of_nonneg_left sb u0) le_rfl)
    rw [← ψv] at h3
    have h4 : |φ.val + w.val - (c / 3 + 2 * Real.pi / 3)| ≤ 144 / 10 * u := by
      have e : φ.val + w.val - (c / 3 + 2 * Real.pi / 3) = (φ.val - c / 3) + (w.val - 2 * Real.pi / 3) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (by linarith)
    have h5 := abs_sub_le (M.add_rn φ w).val (φ.val + w.val) (c / 3 + 2 * Real.pi / 3)
    linarith
  generalize M.add_rn φ w = ψ at ψf ψe h2
  have ψb : |ψ.val| ≤ 10 := by
    have := abs_sub_abs_le_abs_sub ψ.val (c / 3 + 2 * Real.pi / 3)
    rw [abs_of_nonneg (show 0 ≤ c / 3 + 2 * Real.pi / 3 by positivity)] at this
    linarith
  obtain ⟨v1f, v1e⟩ := h1.2 φf (φb.trans (by norm_num))
  obtain ⟨v2f, v2e⟩ := h2.2 ψf ψb
  have cv : ∀ {v x z : ℝ} {k : ℝ}, |v - Real.cos x| ≤ 5 * u * |Real.cos x| + etaMin → |x - z| ≤ k * u →
      |v - Real.cos z| ≤ (k + 51 / 10) * u := by
    intro v x z k h hx
    have c1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (show 0 ≤ 5 * u by positivity)
    have t := abs_sub_le v (Real.cos x) (Real.cos z)
    have l := (Real.abs_cos_sub_cos_le x z).trans hx
    have e : (k + 51 / 10) * u = k * u + 51 / 10 * u := by ring
    linarith
  have c1 : |v1.val - Real.cos (c / 3)| ≤ 13 * u :=
    (cv v1e φe).trans (mul_le_mul_of_nonneg_right (by norm_num) u0)
  have c2 : |v2.val - Real.cos (c / 3 + 2 * Real.pi / 3)| ≤ 26 * u :=
    (cv v2e ψe).trans (mul_le_mul_of_nonneg_right (by norm_num) u0)
  have vb : ∀ {v z : ℝ}, |v - Real.cos z| ≤ 26 * u → |v| ≤ 101 / 100 := by
    intro v z h
    have := abs_sub_abs_le_abs_sub v (Real.cos z)
    have := Real.abs_cos_le_one z
    linarith
  exact ⟨v1f, v2f, vb (c1.trans (mul_le_mul_of_nonneg_right (by norm_num) u0)), vb c2, c1, c2⟩

/-- The last two operations of line 213. -/
theorem value_err (M : ArithModel) {m p v : Float64Val} (mf : m.IsFin) (mb : |m.val| ≤ 7 / 10 * 2 ^ 1023)
    (pf : p.IsFin) (p0 : 0 ≤ p.val) (pb : p.val ≤ 2 ^ 600) (vf : v.IsFin) (vb : |v.val| ≤ 2) :
    (value M m p v).IsFin ∧
    |(value M m p v).val - (m.val + 2 * p.val * v.val)| ≤ u * |m.val| + 16 * u * p.val + 8 * etaMin := by
  have u0 := u_nonneg
  have η0 := etaMin_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have η1 : etaMin ≤ 1 / 10 ^ 6 := (eta_ten (k := 6) (by norm_num)).trans (by norm_num)
  have two := lit_two M
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ 600 := ⟨_, rfl⟩
  have P1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ one_le_two
  have pP : p.val ≤ P := by rw [hP]; exact pb
  have h603 : (2 : ℝ) ^ 603 = 8 * P := by rw [hP, show 603 = 3 + 600 from rfl, pow_add 2 3 600]; norm_num
  have QP : 80 * P ≤ 2 ^ 1023 := by
    have h3 : (10 : ℝ) ≤ 2 ^ 420 :=
      le_trans (by norm_num : (10 : ℝ) ≤ 2 ^ 4) (pow_le_pow_right₀ one_le_two (by norm_num))
    have k : (10 : ℝ) * 2 ^ 603 ≤ 2 ^ 1023 := by
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
      rw [← pow_add 2 420 603]
    rw [h603] at k
    refine le_trans (le_of_eq ?_) k
    ring
  have p2 : |(lit M 2).val * p.val| ≤ 2 ^ 601 := by
    rw [two.2, abs_of_nonneg (mul_nonneg zero_le_two p0), pow_succ']
    exact mul_le_mul_of_nonneg_left pb zero_le_two
  obtain ⟨tf, tv⟩ := mul_of M two.1 pf (big p2 (by norm_num))
  have t1 := rn_err M ((lit M 2).val * p.val)
  rw [← tv, two.2, abs_of_nonneg (mul_nonneg zero_le_two p0)] at t1
  set t := M.mul_rn (lit M 2) p with ht
  have tb : |t.val| ≤ (1 + u) * (2 * p.val) + etaMin := by
    have := abs_sub_abs_le_abs_sub t.val (2 * p.val)
    rw [abs_of_nonneg (mul_nonneg zero_le_two p0)] at this
    have e : (1 + u) * (2 * p.val) = 2 * p.val + u * (2 * p.val) := by ring
    linarith
  have tb3 : |t.val| ≤ 3 * p.val + etaMin := by
    have h := mul_le_mul_of_nonneg_right (show (1 + u) * 2 ≤ 3 by linarith) p0
    have e : (1 + u) * 2 * p.val = (1 + u) * (2 * p.val) := by ring
    linarith
  have tv2 : |t.val * v.val| ≤ 6 * p.val + 2 * etaMin := by
    rw [abs_mul]
    refine (mul_le_mul tb3 vb (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have pbig : 6 * p.val + 2 * etaMin ≤ 2 ^ 603 := by rw [h603]; linarith only [pP, P1, η1]
  obtain ⟨qf, qv⟩ := mul_of M tf vf (big (tv2.trans pbig) (by norm_num))
  have q1 := (rn_err M (t.val * v.val)).trans (add_le_add (mul_le_mul_of_nonneg_left tv2 u0) le_rfl)
  rw [← qv] at q1
  set q := M.mul_rn t v with hq
  have uη : u * etaMin ≤ etaMin := mul_le_of_le_one_left η0 (by linarith)
  have qe : |q.val - 2 * p.val * v.val| ≤ 11 * u * p.val + 6 * etaMin := by
    have h1 := abs_sub_le q.val (t.val * v.val) (2 * p.val * v.val)
    have h2 : |t.val * v.val - 2 * p.val * v.val| ≤ (u * (2 * p.val) + etaMin) * 2 := by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul t1 vb (abs_nonneg _) (by positivity)
    have e1 : u * (6 * p.val + 2 * etaMin) = 6 * (u * p.val) + 2 * (u * etaMin) := by ring
    have e2 : (u * (2 * p.val) + etaMin) * 2 = 4 * (u * p.val) + 2 * etaMin := by ring
    have e3 : 11 * u * p.val = 11 * (u * p.val) := by ring
    have up := mul_nonneg u0 p0
    linarith
  have qb : |q.val| ≤ 5 * p.val + 8 * etaMin := by
    have h1 := abs_sub_abs_le_abs_sub q.val (2 * p.val * v.val)
    have h5 : |2 * p.val * v.val| ≤ 2 * p.val * 2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two p0)]
      exact mul_le_mul_of_nonneg_left vb (mul_nonneg zero_le_two p0)
    have h6 := mul_le_mul_of_nonneg_right (show 11 * u ≤ 1 by linarith) p0
    linarith
  have mq : |m.val + q.val| ≤ |m.val| + 5 * p.val + 8 * etaMin := (abs_add_le _ _).trans (by linarith)
  have h4 : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax le_rfl
  have h5 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
  rw [h5] at h4
  have h22 : (2 : ℝ) ^ 1023 = 2 ^ 1022 * 2 := pow_succ 2 1022
  obtain ⟨mqb, mq2, res⟩ : |m.val + q.val| ≤ 8 / 10 * 2 ^ 1023 ∧ |m.val + q.val| ≤ 2 ^ 1022 * 2 ∧
      |M.rn (m.val + q.val)| ≤ omegaMax := by
    rw [← h22]
    have h1 := rn_err M (m.val + q.val)
    have h2 := abs_sub_abs_le_abs_sub (M.rn (m.val + q.val)) (m.val + q.val)
    have h3 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith) (abs_nonneg (m.val + q.val))
    generalize (2 : ℝ) ^ 1023 = Q at mb QP h4 ⊢
    have a : |m.val + q.val| ≤ 8 / 10 * Q := by linarith only [mq, mb, pP, P1, η1, QP]
    exact ⟨a, by linarith only [a, QP, P1], by linarith only [h1, h2, h3, a, h4, QP, P1, η1]⟩
  have rf : (M.add_rn m q).IsFin := (add_rn_isFin_iff M).2 ⟨mf, qf, res⟩
  have rv := add_rn_val M rf
  have vdef : value M m p v = M.add_rn m q := rfl
  rw [vdef]
  refine ⟨rf, ?_⟩
  have r1 := (rn_err M (m.val + q.val)).trans (add_le_add (mul_le_mul_of_nonneg_left mq u0) le_rfl)
  rw [← rv] at r1
  have h1 := abs_sub_le (M.add_rn m q).val (m.val + q.val) (m.val + 2 * p.val * v.val)
  have e : m.val + q.val - (m.val + 2 * p.val * v.val) = q.val - 2 * p.val * v.val := by ring
  rw [e] at h1
  have e1 : u * (|m.val| + 5 * p.val + 8 * etaMin) = u * |m.val| + 5 * (u * p.val) + 8 * (u * etaMin) := by ring
  have e2 : 16 * u * p.val = 16 * (u * p.val) := by ring
  have e3 : 11 * u * p.val = 11 * (u * p.val) := by ring
  have h8 : 8 * (u * etaMin) ≤ etaMin := by
    have := mul_le_mul_of_nonneg_right (show u * 8 ≤ 1 by linarith) η0
    linarith
  have up := mul_nonneg u0 p0
  linarith only [h1, r1, qe, e1, e2, e3, h8, up]

end bounds.second_model_suprema.eig

/-!
# Helpers for `extreme_eigenvalues`: all cases

`run` is what the theorem of `second_model_suprema.lean` states, about the program written out.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace bounds.second_model_suprema.eig

/-- `m` of line 203, `p` of line 206, and the argument of `arccos` in line 211. -/
noncomputable def mOf (M : ArithModel) (s11 s22 s33 : Float64Val) : Float64Val := mean M s11 s22 s33

noncomputable def pOf (M : ArithModel) (s11 s12 s13 s22 s23 s33 : Float64Val) : Float64Val :=
  scale M (M.sub_rn s11 (mOf M s11 s22 s33)) (M.sub_rn s22 (mOf M s11 s22 s33))
    (M.sub_rn s33 (mOf M s11 s22 s33)) (off M s12 s13 s23)

noncomputable def detOf (M : ArithModel) (s11 s12 s13 s22 s23 s33 : Float64Val) : Float64Val :=
  det M (M.div_rn (M.sub_rn s11 (mOf M s11 s22 s33)) (pOf M s11 s12 s13 s22 s23 s33))
    (M.div_rn (M.sub_rn s22 (mOf M s11 s22 s33)) (pOf M s11 s12 s13 s22 s23 s33))
    (M.div_rn (M.sub_rn s33 (mOf M s11 s22 s33)) (pOf M s11 s12 s13 s22 s23 s33))
    (M.div_rn s12 (pOf M s11 s12 s13 s22 s23 s33)) (M.div_rn s13 (pOf M s11 s12 s13 s22 s23 s33))
    (M.div_rn s23 (pOf M s11 s12 s13 s22 s23 s33))

noncomputable def yOf (M : ArithModel) (s11 s12 s13 s22 s23 s33 : Float64Val) : Float64Val :=
  clamp (divBy M (detOf M s11 s12 s13 s22 s23 s33) 2)

/-- What `extreme_eigenvalues` claims about its two results. -/
structure Concl (s11 s12 s13 s22 s23 s33 top1 bot1 : Float64Val) : Prop where
  nan : s11 = .nan ∨ s12 = .nan ∨ s13 = .nan ∨ s22 = .nan ∨ s23 = .nan ∨ s33 = .nan → top1 = .nan ∧ bot1 = .nan
  both : top1.IsFin ↔ bot1.IsFin
  notFin : ¬ top1.IsFin → (top1 = .posInf ∨ top1 = .nan) ∧ (bot1 = .negInf ∨ bot1 = .nan)
  fin : top1.IsFin → (s11.IsFin ∧ s12.IsFin ∧ s13.IsFin ∧ s22.IsFin ∧ s23.IsFin ∧ s33.IsFin) ∧
    ∃ top bot : ℝ,
      IsGreatest (eigenvalues (sym s11.val s12.val s13.val s22.val s23.val s33.val)) top ∧
      IsLeast (eigenvalues (sym s11.val s12.val s13.val s22.val s23.val s33.val)) bot ∧
      |top1.val - top| ≤ 53 / 10 ^ 9 * max |top| |bot| + 1 / 10 ^ 139 ∧
      |bot1.val - bot| ≤ 53 / 10 ^ 9 * max |top| |bot| + 1 / 10 ^ 139

/-! ## Values that are not finite -/

theorem divBy_nan (M : ArithModel) (c : ℝ) : divBy M .nan c = .nan := mul_nan_left M _

theorem clamp_nan : clamp .nan = .nan := by unfold clamp; rw [if_pos rfl]

theorem y_nan_of_det (M : ArithModel) {s11 s12 s13 s22 s23 s33 : Float64Val}
    (h : detOf M s11 s12 s13 s22 s23 s33 = .nan) : yOf M s11 s12 s13 s22 s23 s33 = .nan := by
  unfold yOf; rw [h, divBy_nan, clamp_nan]

/-- If the argument of `arccos` is "not a number", so are both results. -/
theorem after_nan (M : ArithModel) {m p a v1 v2 y : Float64Val} (hy : y = .nan) (ha : a ∈ acos y)
    (h1 : v1 ∈ cos (divBy M a 3)) (h2 : v2 ∈ cos (M.add_rn (divBy M a 3) (turn M))) :
    value M m p v1 = .nan ∧ value M m p v2 = .nan := by
  have an : a = .nan := ha.1 hy
  rw [an, divBy_nan] at h1 h2
  rw [add_nan_left] at h2
  have e1 : v1 = .nan := h1.1 (fun f => f)
  have e2 : v2 = .nan := h2.1 (fun f => f)
  unfold value
  rw [e1, e2, mul_nan_right, add_nan_right]
  exact ⟨rfl, rfl⟩

theorem div_nan_of_p (M : ArithModel) (s11 s12 s13 s22 s23 s33 : Float64Val)
    (h : M.div_rn (M.sub_rn s11 (mOf M s11 s22 s33)) (pOf M s11 s12 s13 s22 s23 s33) = .nan) :
    yOf M s11 s12 s13 s22 s23 s33 = .nan := by
  refine y_nan_of_det M ?_
  unfold detOf
  exact det_nan M (Or.inl h)

theorem y_nan_of_p_nan (M : ArithModel) {s11 s12 s13 s22 s23 s33 : Float64Val}
    (h : pOf M s11 s12 s13 s22 s23 s33 = .nan) : yOf M s11 s12 s13 s22 s23 s33 = .nan :=
  div_nan_of_p M _ _ _ _ _ _ (by rw [h]; exact M.div_rn_nan_right _)

theorem pos_recip (M : ArithModel) {c : ℝ} (cf : (lit M c).IsFin) (cv : (lit M c).val = c) (c1 : 1 ≤ c)
    (c6 : c ≤ 6) : Pos (M.div_rn float64One (lit M c)) := by
  obtain ⟨f, -, e⟩ := recip M cf cv c1
  refine ⟨f, ?_⟩
  have h := (abs_le.1 e).1
  have c0 : 0 < c := lt_of_lt_of_le one_pos c1
  have k : u / c + etaMin < 1 / c := by
    have h1 : u / c ≤ 1 / 100 / c := div_le_div_of_nonneg_right (by unfold u; norm_num) c0.le
    have h2 : etaMin < 1 / 100 := lt_of_le_of_lt (eta_ten (k := 6) (by norm_num)) (by norm_num)
    have h3 : (1 : ℝ) / 6 ≤ 1 / c := one_div_le_one_div_of_le c0 c6
    have h4 : 1 / 100 / c = 1 / 100 * (1 / c) := by ring
    linarith
  linarith

/-- A mean that is not finite makes the argument of `arccos` "not a number". -/
theorem y_nan_of_mean (M : ArithModel) {s11 s12 s13 s22 s23 s33 : Float64Val}
    (h : ¬ (mOf M s11 s22 s33).IsFin) : yOf M s11 s12 s13 s22 s23 s33 = .nan := by
  have two : Pos (lit M 2) := ⟨(lit_two M).1, by rw [(lit_two M).2]; norm_num⟩
  have r6 := pos_recip M (c := 6) (lit_six M).1 (lit_six M).2 (by norm_num) le_rfl
  have e1 := sub_big M (s := s11) h
  have pb : Big (pOf M s11 s12 s13 s22 s23 s33) := by
    have q1 := sq_big M (sub_big M (s := s11) h)
    have q2 := sq_big M (sub_big M (s := s22) h)
    have q3 := sq_big M (sub_big M (s := s33) h)
    have o : NonNeg (off M s12 s13 s23) :=
      add_nonneg' M (add_nonneg' M (mul_self_nonneg M _) (mul_self_nonneg M _)) (mul_self_nonneg M _)
    have w := mul_pos_nonneg M two o
    have T := (add_big_nonneg M (add_big M (add_big M q1 q2) q3) w).1
    have V := (mul_big_pos M T r6).1
    unfold pOf scale
    exact clamp_min_big (sqrt_big M V) (lit_tiny M).1
  refine div_nan_of_p M _ _ _ _ _ _ ?_
  generalize pOf M s11 s12 s13 s22 s23 s33 = p at pb
  generalize M.sub_rn s11 (mOf M s11 s22 s33) = e at e1
  rcases pb with rfl | rfl
  · rcases e1 with rfl | rfl | rfl
    · exact M.div_rn_posInf_posInf
    · exact M.div_rn_negInf_posInf
    · exact M.div_rn_nan_left _
  · exact M.div_rn_nan_right _

theorem y_nan_of_entry (M : ArithModel) {s11 s12 s13 s22 s23 s33 : Float64Val}
    (h : s11 = .nan ∨ s12 = .nan ∨ s13 = .nan ∨ s22 = .nan ∨ s23 = .nan ∨ s33 = .nan) :
    yOf M s11 s12 s13 s22 s23 s33 = .nan := by
  have diag : s11 = .nan ∨ s22 = .nan ∨ s33 = .nan → yOf M s11 s12 s13 s22 s23 s33 = .nan := by
    intro d
    refine y_nan_of_mean M ?_
    have e : mOf M s11 s22 s33 = .nan := by
      unfold mOf mean divBy
      rcases d with rfl | rfl | rfl <;> simp only [add_nan_left, add_nan_right, mul_nan_left]
    rw [e]; exact fun f => f
  have offd : s12 = .nan ∨ s13 = .nan ∨ s23 = .nan → yOf M s11 s12 s13 s22 s23 s33 = .nan := by
    intro d
    refine y_nan_of_p_nan M ?_
    have o : off M s12 s13 s23 = .nan := by
      unfold off
      rcases d with rfl | rfl | rfl <;> simp only [add_nan_left, add_nan_right, mul_nan_left]
    unfold pOf scale divBy
    rw [o, mul_nan_right, add_nan_right, mul_nan_left, sqrt_nan]
    unfold clamp_min
    rw [if_pos rfl]
  rcases h with h | h | h | h | h | h
  · exact diag (Or.inl h)
  · exact offd (Or.inl h)
  · exact offd (Or.inr (Or.inl h))
  · exact diag (Or.inr (Or.inl h))
  · exact offd (Or.inr (Or.inr h))
  · exact diag (Or.inr (Or.inr h))

private lemma ext_zero {x : Float64Val} (f : x.IsFin) (h : x.val = 0) : x = float64Zero := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin f
  have e : y = 0 := h
  subst e
  rfl

private lemma zero_fin' : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨trivial, rfl⟩

private lemma zz (M : ArithModel) : M.mul_rn float64Zero float64Zero = float64Zero ∧
    M.sub_rn float64Zero float64Zero = float64Zero ∧ M.add_rn float64Zero float64Zero = float64Zero := by
  have z := zero_fin'
  have s : |float64Zero.val * float64Zero.val| ≤ 2 ^ 1022 := by
    rw [z.2, mul_zero, abs_zero]; positivity
  have d : |float64Zero.val - float64Zero.val| ≤ 2 ^ 1022 := by rw [sub_self, abs_zero]; positivity
  have a : |float64Zero.val + float64Zero.val| ≤ 2 ^ 1022 := by
    rw [z.2, add_zero, abs_zero]; positivity
  obtain ⟨mf, mv⟩ := mul_of M z.1 z.1 s
  obtain ⟨sf, sv⟩ := sub_of M z.1 z.1 d
  obtain ⟨af, av⟩ := add_of M z.1 z.1 a
  refine ⟨ext_zero mf ?_, ext_zero sf ?_, ext_zero af ?_⟩
  · rw [mv, z.2, mul_zero, rn_zero]
  · rw [sv, sub_self, rn_zero]
  · rw [av, z.2, add_zero, rn_zero]

/-- A number divided by `+∞` is 0 or "not a number". -/
private lemma div_inf (M : ArithModel) (x : Float64Val) :
    M.div_rn x .posInf = float64Zero ∨ M.div_rn x .posInf = .nan := by
  cases x with
  | finite v h => exact Or.inl (M.div_rn_fin_posInf v h)
  | posInf => exact Or.inr M.div_rn_posInf_posInf
  | negInf => exact Or.inr M.div_rn_negInf_posInf
  | nan => exact Or.inr (M.div_rn_nan_left _)

/-- With `p = +∞` the argument of `arccos` is 0 or "not a number". -/
theorem y_of_p_inf (M : ArithModel) {s11 s12 s13 s22 s23 s33 : Float64Val}
    (h : pOf M s11 s12 s13 s22 s23 s33 = .posInf) :
    yOf M s11 s12 s13 s22 s23 s33 = .nan ∨ yOf M s11 s12 s13 s22 s23 s33 = float64Zero := by
  by_cases n : detOf M s11 s12 s13 s22 s23 s33 = .nan
  · exact Or.inl (y_nan_of_det M n)
  right
  have zero : ∀ x : Float64Val, M.div_rn x .posInf ≠ .nan → M.div_rn x .posInf = float64Zero :=
    fun x hx => (div_inf M x).resolve_right hx
  have d : detOf M s11 s12 s13 s22 s23 s33 = float64Zero := by
    unfold detOf at n ⊢
    rw [h] at n ⊢
    rw [zero _ (fun e => n (det_nan M (Or.inl e))), zero _ (fun e => n (det_nan M (Or.inr (Or.inl e)))),
      zero _ (fun e => n (det_nan M (Or.inr (Or.inr (Or.inl e))))),
      zero _ (fun e => n (det_nan M (Or.inr (Or.inr (Or.inr (Or.inl e)))))),
      zero _ (fun e => n (det_nan M (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))),
      zero _ (fun e => n (det_nan M (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))))]
    unfold det
    rw [(zz M).1, (zz M).2.1, (zz M).1, (zz M).2.1, (zz M).2.2]
  have z := zero_fin'
  have r2 := pos_recip M (c := 2) (lit_two M).1 (lit_two M).2 (by norm_num) (by norm_num)
  have o : divBy M float64Zero 2 = float64Zero := by
    have s : |float64Zero.val * (M.div_rn float64One (lit M 2)).val| ≤ 2 ^ 1022 := by
      rw [z.2, zero_mul, abs_zero]; positivity
    obtain ⟨f, v⟩ := mul_of M z.1 r2.1 s
    exact ext_zero f (by change (M.mul_rn _ _).val = 0; rw [v, z.2, zero_mul, rn_zero])
  unfold yOf
  rw [d, o]
  unfold clamp
  have n1 : ¬ Float64Val.lt float64Zero float64One.neg := by
    change ¬ ((0 : ℝ) < -1); norm_num
  have n2 : ¬ Float64Val.lt float64One float64Zero := by
    change ¬ ((1 : ℝ) < 0); norm_num
  rw [if_neg (by simp [float64Zero]), if_neg n1, if_neg n2]

/-- With `p = +∞` and a finite mean the results are `+∞` and `-∞`, or "not a number". -/
theorem after_p_inf (M : ArithModel) {s11 s12 s13 s22 s23 s33 a v1 v2 : Float64Val}
    (mf : (mOf M s11 s22 s33).IsFin) (h : pOf M s11 s12 s13 s22 s23 s33 = .posInf)
    (ha : a ∈ acos (yOf M s11 s12 s13 s22 s23 s33)) (h1 : v1 ∈ cos (divBy M a 3))
    (h2 : v2 ∈ cos (M.add_rn (divBy M a 3) (turn M))) :
    (value M (mOf M s11 s22 s33) .posInf v1 = .posInf ∨ value M (mOf M s11 s22 s33) .posInf v1 = .nan) ∧
    (value M (mOf M s11 s22 s33) .posInf v2 = .negInf ∨ value M (mOf M s11 s22 s33) .posInf v2 = .nan) := by
  rcases y_of_p_inf M h with n | z
  · obtain ⟨e1, e2⟩ := after_nan M (m := mOf M s11 s22 s33) (p := .posInf) n ha h1 h2
    exact ⟨Or.inr e1, Or.inr e2⟩
  rw [z] at ha
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  obtain ⟨v1f, v2f, -, -, c1, c2⟩ := angles M zero_fin'.1 (by rw [zero_fin'.2]; norm_num) ha h1 h2
  rw [zero_fin'.2, Real.arccos_zero] at c1 c2
  have pi0 := Real.pi_pos
  have e6 : Real.pi / 2 / 3 = Real.pi / 6 := by ring
  have e5 : Real.pi / 6 + 2 * Real.pi / 3 = Real.pi - Real.pi / 6 := by ring
  rw [e6] at c1 c2
  rw [e5, Real.cos_pi_sub] at c2
  have c6 : 8 / 10 ≤ Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]
    have : 17 / 10 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have v1p : Pos v1 := ⟨v1f, by
    have := (abs_le.1 c1).1
    linarith⟩
  have v2n : v2.val < 0 := by
    have := (abs_le.1 c2).2
    linarith
  have two : Pos (lit M 2) := ⟨(lit_two M).1, by rw [(lit_two M).2]; norm_num⟩
  have tp : M.mul_rn (lit M 2) .posInf = .posInf := (mul_inf_pos M two).2
  generalize mOf M s11 s22 s33 = m at mf
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin mf
  unfold value
  rw [tp, (mul_inf_pos M v1p).1, mul_inf_neg M v2f v2n, M.add_rn_eq, M.add_rn_eq]
  exact ⟨Or.inl rfl, Or.inl rfl⟩

/-! ## Finite `m` and `p` -/

private lemma sqrt_ne_negInf (M : ArithModel) (a : Float64Val) : M.sqrt_rn a ≠ .negInf := by
  rw [M.sqrt_rn_eq]
  cases a with
  | finite v h =>
    simp only
    split_ifs with v0
    · unfold roundRNVal
      split_ifs with h1 h2
      · simp
      · simp
      · have z : Real.sqrt v = 0 := le_antisymm (not_lt.1 h2) (Real.sqrt_nonneg _)
        rw [z, rn_zero, abs_zero] at h1
        exact absurd omegaMax_nonneg h1
    · simp
  | posInf => simp
  | negInf => simp
  | nan => simp

private lemma sqrt_fin_arg (M : ArithModel) {a : Float64Val} (h : (M.sqrt_rn a).IsFin) : a.IsFin ∧ 0 ≤ a.val := by
  rw [M.sqrt_rn_eq] at h
  cases a with
  | finite v hv =>
    refine ⟨trivial, ?_⟩
    by_contra c
    have c' : ¬ 0 ≤ v := c
    simp only [if_neg c'] at h
    exact h
  | posInf => exact h.elim
  | negInf => exact h.elim
  | nan => exact h.elim

private lemma add_args (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) :=
  ⟨((add_rn_isFin_iff M).1 h).1, ((add_rn_isFin_iff M).1 h).2.1, add_rn_val M h⟩

private lemma mul_args (M : ArithModel) {a b : Float64Val} (h : (M.mul_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) :=
  ⟨((mul_rn_isFin_iff M).1 h).1, ((mul_rn_isFin_iff M).1 h).2.1, mul_rn_val M h⟩

/-- What finite `m` and `p` say about the entries and about `m` and `p`. -/
structure Data (M : ArithModel) (s11 s12 s13 s22 s23 s33 : Float64Val) (p0 : ℝ) : Prop where
  fin : s11.IsFin ∧ s12.IsFin ∧ s13.IsFin ∧ s22.IsFin ∧ s23.IsFin ∧ s33.IsFin
  mb : |(mOf M s11 s22 s33).val| ≤ 7 / 10 * 2 ^ 1023
  meq : (mOf M s11 s22 s33).val
    = M.rn (M.rn (M.rn (s11.val + s22.val) + s33.val) * (M.div_rn float64One (lit M 3)).val)
  p00 : 0 ≤ p0
  psq : p0 ^ 2 = ((s11.val - (mOf M s11 s22 s33).val) ^ 2 + (s22.val - (mOf M s11 s22 s33).val) ^ 2
    + (s33.val - (mOf M s11 s22 s33).val) ^ 2 + 2 * (s12.val ^ 2 + s13.val ^ 2 + s23.val ^ 2)) / 6
  plow : 1 / 10 ^ 301 ≤ (pOf M s11 s12 s13 s22 s23 s33).val
  pup : (pOf M s11 s12 s13 s22 s23 s33).val ≤ 2 ^ 600
  pe : |(pOf M s11 s12 s13 s22 s23 s33).val - p0| ≤ 7 * u * p0 + 2 / 10 ^ 158
  e1 : (M.sub_rn s11 (mOf M s11 s22 s33)).IsFin ∧
    (M.sub_rn s11 (mOf M s11 s22 s33)).val = M.rn (s11.val - (mOf M s11 s22 s33).val)
  e2 : (M.sub_rn s22 (mOf M s11 s22 s33)).IsFin ∧
    (M.sub_rn s22 (mOf M s11 s22 s33)).val = M.rn (s22.val - (mOf M s11 s22 s33).val)
  e3 : (M.sub_rn s33 (mOf M s11 s22 s33)).IsFin ∧
    (M.sub_rn s33 (mOf M s11 s22 s33)).val = M.rn (s33.val - (mOf M s11 s22 s33).val)

private lemma clamp_fin {x lo : Float64Val} (h : (clamp_min x lo).IsFin) (lf : lo.IsFin) (n : x ≠ .negInf)
    (x0 : x.IsFin → 0 ≤ x.val) (l0 : 0 ≤ lo.val) :
    x.IsFin ∧ lo.val ≤ (clamp_min x lo).val ∧ x.val ≤ (clamp_min x lo).val ∧
      (clamp_min x lo).val ≤ x.val + lo.val := by
  classical
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin lf
  have xf : x.IsFin := by
    cases x with
    | finite v hv => trivial
    | posInf =>
      unfold clamp_min at h
      rw [if_neg (by simp), if_neg (by simp [Float64Val.lt])] at h
      exact h.elim
    | negInf => exact absurd rfl n
    | nan =>
      unfold clamp_min at h
      rw [if_pos rfl] at h
      exact h.elim
  obtain ⟨z, hz, rfl⟩ := exists_finite_of_isFin xf
  have z0 : 0 ≤ z := x0 xf
  have y0 : 0 ≤ y := l0
  refine ⟨trivial, ?_⟩
  unfold clamp_min
  rw [if_neg (by simp)]
  by_cases c : z < y
  · rw [if_pos (show Float64Val.lt (.finite z hz) (.finite y hy) from c)]
    change y ≤ y ∧ z ≤ y ∧ y ≤ z + y
    exact ⟨le_rfl, c.le, by linarith⟩
  · rw [if_neg (show ¬ Float64Val.lt (.finite z hz) (.finite y hy) from c)]
    change y ≤ z ∧ z ≤ z ∧ z ≤ z + y
    exact ⟨not_lt.1 c, le_rfl, by linarith⟩

private lemma mean_bound (M : ArithModel) {s r : Float64Val} (sf : s.IsFin) (hr : |r.val| ≤ 334 / 1000) :
    |M.rn (s.val * r.val)| ≤ 7 / 10 * 2 ^ 1023 := by
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have sb := (fin_abs_le sf).trans omega_le
  have e : (2 : ℝ) ^ 1024 = 2 * 2 ^ 1023 := pow_succ' 2 1023
  have h1 : |s.val * r.val| ≤ 668 / 1000 * 2 ^ 1023 := by
    rw [abs_mul]
    refine (mul_le_mul sb hr (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [e]; ring
  have h2 := rn_err M (s.val * r.val)
  have h3 := abs_sub_abs_le_abs_sub (M.rn (s.val * r.val)) (s.val * r.val)
  have h4 := mul_le_mul_of_nonneg_right u1 (abs_nonneg (s.val * r.val))
  have h5 : etaMin ≤ 1 := (eta_ten (k := 0) (by norm_num)).trans (by norm_num)
  have h6 : (1000 : ℝ) ≤ 2 ^ 1023 :=
    le_trans (by norm_num : (1000 : ℝ) ≤ 2 ^ 10) (pow_le_pow_right₀ one_le_two (by norm_num))
  generalize (2 : ℝ) ^ 1023 = Q at h1 h3 h4 h6 ⊢
  linarith only [h1, h2, h3, h4, h5, h6]

private lemma two_tiny : (2 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 158 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : (2 : ℝ) * 10 ^ 158 ≤ 10 ^ 159 := by
    have e : (10 : ℝ) ^ 159 = 10 * 10 ^ 158 := by rw [← pow_succ']
    rw [e]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact h1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- A finite `V` of line 205: what is finite and what its value is. -/
private lemma spread_val (M : ArithModel) {d1 d2 d3 s12 s13 s23 : Float64Val}
    (Vf : (divBy M (M.add_rn (M.add_rn (M.add_rn (M.mul_rn d1 d1) (M.mul_rn d2 d2)) (M.mul_rn d3 d3))
      (M.mul_rn (lit M 2) (off M s12 s13 s23))) 6).IsFin) :
    d1.IsFin ∧ d2.IsFin ∧ d3.IsFin ∧ s12.IsFin ∧ s13.IsFin ∧ s23.IsFin ∧
    (divBy M (M.add_rn (M.add_rn (M.add_rn (M.mul_rn d1 d1) (M.mul_rn d2 d2)) (M.mul_rn d3 d3))
      (M.mul_rn (lit M 2) (off M s12 s13 s23))) 6).val
      = M.rn (M.rn (M.rn (M.rn (M.rn (d1.val ^ 2) + M.rn (d2.val ^ 2)) + M.rn (d3.val ^ 2))
          + M.rn (2 * M.rn (M.rn (M.rn (s12.val ^ 2) + M.rn (s13.val ^ 2)) + M.rn (s23.val ^ 2))))
        * (M.div_rn float64One (lit M 6)).val) := by
  have VV := mul_args M Vf
  have TT := add_args M VV.1
  have T2 := add_args M TT.1
  have T1 := add_args M T2.1
  have q1 := mul_args M T1.1
  have q2 := mul_args M T1.2.1
  have q3 := mul_args M T2.2.1
  have ww := mul_args M TT.2.1
  have oo := add_args M ww.2.1
  have oo1 := add_args M oo.1
  have a2 := mul_args M oo1.1
  have b2 := mul_args M oo1.2.1
  have d2' := mul_args M oo.2.1
  have sq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (pow_two x).symm
  refine ⟨q1.1, q2.1, q3.1, a2.1, b2.1, d2'.1, ?_⟩
  have ov : (off M s12 s13 s23).val
      = M.rn (M.rn (M.rn (s12.val ^ 2) + M.rn (s13.val ^ 2)) + M.rn (s23.val ^ 2)) := by
    have h := oo.2.2
    rw [oo1.2.2, a2.2.2, b2.2.2, d2'.2.2, sq, sq, sq] at h
    exact h
  have h := VV.2.2
  rw [TT.2.2, T2.2.2, T1.2.2, q1.2.2, q2.2.2, q3.2.2, ww.2.2, (lit_two M).2, ov, sq, sq, sq] at h
  exact h

/-- A finite square root leaves `p` below `2^600`. -/
private lemma p_upper (M : ArithModel) {V P : Float64Val} (Vf : V.IsFin) (Rf : (M.sqrt_rn V).IsFin)
    (pR : P.val ≤ (M.sqrt_rn V).val + (lit M (1 / 10 ^ 300)).val)
    (lt : (lit M (1 / 10 ^ 300)).val ≤ 2 / 10 ^ 300) : P.val ≤ 2 ^ 600 := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have Vb := (le_abs_self _).trans ((fin_abs_le Vf).trans omega_le)
  have s5 : Real.sqrt V.val ≤ 2 ^ 512 := by
    rw [Real.sqrt_le_left (by positivity), ← pow_mul]
    exact Vb
  have h1 := rn_err M (Real.sqrt V.val)
  rw [← sqrt_rn_val M Rf, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
  have h2 := (abs_le.1 h1).2
  have h3 := mul_le_mul u1 s5 (Real.sqrt_nonneg _) (by positivity)
  have h4 : (lit M (1 / 10 ^ 300)).val ≤ 1 := lt.trans (two_tiny.trans (by norm_num))
  have h5 : etaMin ≤ 1 := (eta_ten (k := 0) (by norm_num)).trans (by norm_num)
  have h6 : (2 : ℝ) * 2 ^ 512 + 2 ≤ 2 ^ 600 := by
    have a : (2 : ℝ) ^ 600 = 2 ^ 512 * 2 ^ 88 := by rw [← pow_add]
    have b : (4 : ℝ) ≤ 2 ^ 88 :=
      le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ one_le_two (by norm_num))
    have c := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 2 ^ 512 by positivity)
    have d : (1 : ℝ) ≤ 2 ^ 512 := one_le_pow₀ one_le_two
    rw [a]
    generalize (2 : ℝ) ^ 512 = R at c d ⊢
    generalize (2 : ℝ) ^ 88 = S at c ⊢
    linarith only [c, d]
  have h7 : (1 : ℝ) / 10 ^ 6 * 2 ^ 512 ≤ 2 ^ 512 := mul_le_of_le_one_left (by positivity) (by norm_num)
  refine le_trans pR ?_
  generalize (2 : ℝ) ^ 512 = R at s5 h3 h6 h7
  generalize (2 : ℝ) ^ 600 = P at h6 ⊢
  linarith only [h2, h3, h4, h5, h6, h7, s5]

theorem data (M : ArithModel) {s11 s12 s13 s22 s23 s33 : Float64Val} (mf : (mOf M s11 s22 s33).IsFin)
    (pf : (pOf M s11 s12 s13 s22 s23 s33).IsFin) : ∃ p0, Data M s11 s12 s13 s22 s23 s33 p0 := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have mm := mul_args M mf
  have sig := add_args M mm.1
  have sig1 := add_args M sig.1
  have f11 := sig1.1
  have f22 := sig1.2.1
  have f33 := sig.2.1
  have lt := lit_tiny M
  have l0 : 0 ≤ (lit M (1 / 10 ^ 300)).val := le_trans (by positivity) lt.2.1
  have R0 : ∀ a : Float64Val, (M.sqrt_rn a).IsFin → 0 ≤ (M.sqrt_rn a).val := by
    intro a h
    rw [sqrt_rn_val M h]
    exact rn_nonneg M (Real.sqrt_nonneg _)
  have pf' : (clamp_min (M.sqrt_rn (divBy M (M.add_rn (M.add_rn (M.add_rn
      (M.mul_rn (M.sub_rn s11 (mOf M s11 s22 s33)) (M.sub_rn s11 (mOf M s11 s22 s33)))
      (M.mul_rn (M.sub_rn s22 (mOf M s11 s22 s33)) (M.sub_rn s22 (mOf M s11 s22 s33))))
      (M.mul_rn (M.sub_rn s33 (mOf M s11 s22 s33)) (M.sub_rn s33 (mOf M s11 s22 s33))))
      (M.mul_rn (lit M 2) (off M s12 s13 s23))) 6)) (lit M (1 / 10 ^ 300))).IsFin := pf
  obtain ⟨Rf, lop, Rp, pR⟩ := clamp_fin pf' lt.1 (sqrt_ne_negInf M _) (R0 _) l0
  obtain ⟨Vf, V0⟩ := sqrt_fin_arg M Rf
  obtain ⟨d1f, d2f, d3f, f12, f13, f23, Ve⟩ := spread_val M Vf
  have ev1 := sub_rn_val M d1f
  have ev2 := sub_rn_val M d2f
  have ev3 := sub_rn_val M d3f
  set μ := (mOf M s11 s22 s33).val with hμ
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = Real.sqrt (((s11.val - μ) ^ 2 + (s22.val - μ) ^ 2 + (s33.val - μ) ^ 2
      + 2 * (s12.val ^ 2 + s13.val ^ 2 + s23.val ^ 2)) / 6) := ⟨_, rfl⟩
  have p00 : 0 ≤ p0 := hp0 ▸ Real.sqrt_nonneg _
  have psq : p0 ^ 2 = ((s11.val - μ) ^ 2 + (s22.val - μ) ^ 2 + (s33.val - μ) ^ 2
      + 2 * (s12.val ^ 2 + s13.val ^ 2 + s23.val ^ 2)) / 6 := by rw [hp0, Real.sq_sqrt (by positivity)]
  have r3 := recip M (c := 3) (lit_three M).1 (lit_three M).2 (by norm_num)
  have r6 := recip M (c := 6) (lit_six M).1 (lit_six M).2 (by norm_num)
  have r3b : |(M.div_rn float64One (lit M 3)).val| ≤ 334 / 1000 := by
    have h := abs_le.1 r3.2.2
    have e : etaMin ≤ 1 / 10 ^ 6 := eta_ten (by norm_num)
    exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have meq : μ = M.rn (M.rn (M.rn (s11.val + s22.val) + s33.val) * (M.div_rn float64One (lit M 3)).val) := by
    rw [hμ]
    have h := mm.2.2
    rw [sig.2.2, sig1.2.2] at h
    exact h
  have mb : |μ| ≤ 7 / 10 * 2 ^ 1023 := by
    have h := mean_bound M mm.1 r3b
    have e : μ = M.rn ((M.add_rn (M.add_rn s11 s22) s33).val * (M.div_rn float64One (lit M 3)).val) := mm.2.2
    rw [e]; exact h
  have sq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (pow_two x).symm
  have se := spread_err M (c1 := s11.val - μ) (c2 := s22.val - μ) (c3 := s33.val - μ) (a := s12.val)
    (b := s13.val) (d := s23.val) (r := (M.div_rn float64One (lit M 6)).val) (p0 := p0)
    (e1 := (M.sub_rn s11 (mOf M s11 s22 s33)).val) (e2 := (M.sub_rn s22 (mOf M s11 s22 s33)).val)
    (e3 := (M.sub_rn s33 (mOf M s11 s22 s33)).val)
    (by rw [ev1]; exact rn_err M _) (by rw [ev2]; exact rn_err M _) (by rw [ev3]; exact rn_err M _)
    r6.2.2 p00 psq
  have Re := sqrt_rn_val M Rf
  rw [Ve] at Re
  have close := se.2
  rw [← Re] at close
  have plow : 1 / 10 ^ 301 ≤ (pOf M s11 s12 s13 s22 s23 s33).val := lt.2.1.trans lop
  have Rn := R0 _ Rf
  have pe : |(pOf M s11 s12 s13 s22 s23 s33).val - p0| ≤ 7 * u * p0 + 2 / 10 ^ 158 := by
    have a := abs_le.1 close
    have lb : (lit M (1 / 10 ^ 300)).val ≤ 1 / 10 ^ 158 := lt.2.2.trans two_tiny
    have e : (2 : ℝ) / 10 ^ 158 = 1 / 10 ^ 158 + 1 / 10 ^ 158 := by ring
    have lo : (M.sqrt_rn _).val ≤ (pOf M s11 s12 s13 s22 s23 s33).val := Rp
    have hi : (pOf M s11 s12 s13 s22 s23 s33).val ≤ (M.sqrt_rn _).val + (lit M (1 / 10 ^ 300)).val := pR
    have z : (0 : ℝ) ≤ 1 / 10 ^ 158 := by positivity
    exact abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩
  have pup : (pOf M s11 s12 s13 s22 s23 s33).val ≤ 2 ^ 600 := p_upper M Vf Rf pR lt.2.2
  exact ⟨p0, ⟨⟨f11, f12, f13, f22, f23, f33⟩, mb, meq, p00, psq, plow, pup, pe,
    ⟨d1f, ev1⟩, ⟨d2f, ev2⟩, ⟨d3f, ev3⟩⟩⟩

/-! ## The errors -/

private lemma clamp_range {x : Float64Val} (h : clamp x ≠ .nan) : (clamp x).IsFin ∧ |(clamp x).val| ≤ 1 := by
  classical
  have m1 : float64One.neg.IsFin ∧ float64One.neg.val = -1 := ⟨trivial, rfl⟩
  have p1 : float64One.IsFin ∧ float64One.val = 1 := ⟨trivial, rfl⟩
  have xn : x ≠ .nan := by
    intro e; rw [e, clamp_nan] at h; exact h rfl
  unfold clamp
  rw [if_neg xn]
  split_ifs with a b
  · exact ⟨m1.1, by rw [m1.2]; norm_num⟩
  · exact ⟨p1.1, by rw [p1.2]; norm_num⟩
  · cases x with
    | finite v hv =>
      refine ⟨trivial, abs_le.2 ⟨?_, ?_⟩⟩
      · exact not_lt.1 (show ¬ v < -1 from a)
      · exact not_lt.1 (show ¬ (1 : ℝ) < v from b)
    | posInf => exact absurd (show Float64Val.lt float64One .posInf from trivial) b
    | negInf => exact absurd (show Float64Val.lt .negInf float64One.neg from trivial) a
    | nan => exact absurd rfl xn

/-- `clamp` of a finite number does not move it away from a number of `[-1, 1]`. -/
private lemma clamp_close {x : Float64Val} (xf : x.IsFin) {t : ℝ} (t1 : |t| ≤ 1) :
    |(clamp x).val - t| ≤ |x.val - t| := by
  classical
  have t' := abs_le.1 t1
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin xf
  unfold clamp
  rw [if_neg (by simp)]
  split_ifs with a b
  · have a' : v < -1 := a
    change |(-1 : ℝ) - t| ≤ |v - t|
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have b' : (1 : ℝ) < v := b
    change |(1 : ℝ) - t| ≤ |v - t|
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · exact le_rfl

/-- One entry of `B`: the rounded quotient of the rounded difference. -/
private lemma entry (M : ArithModel) {c e p : ℝ} (pp : 0 < p) (plow : 1 / 10 ^ 141 ≤ p)
    (he : |e - c| ≤ u * |c| + etaMin) :
    |M.rn (e / p) - c / p| ≤ 201 / 100 * u * |c / p| + 1 / 10 ^ 150 := by
  have u0 := u_nonneg
  have η0 := etaMin_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have d : |e / p - c / p| ≤ u * |c / p| + etaMin / p := by
    rw [← sub_div, abs_div, abs_div, abs_of_pos pp]
    refine (div_le_div_of_nonneg_right he pp.le).trans (le_of_eq ?_)
    ring
  have ηp : etaMin / p ≤ 1 / 10 ^ 180 := by
    rw [div_le_iff₀ pp]
    have h1 := mul_le_mul_of_nonneg_left plow (show (0 : ℝ) ≤ 1 / 10 ^ 180 by positivity)
    have h2 : etaMin ≤ 1 / 10 ^ 180 * (1 / 10 ^ 141) := by
      rw [div_mul_div_comm, one_mul, ← pow_add]; exact eta_ten (by norm_num)
    exact h2.trans h1
  have ηp0 : 0 ≤ etaMin / p := div_nonneg η0 pp.le
  have b : |e / p| ≤ (1 + u) * |c / p| + etaMin / p := by
    have := abs_sub_abs_le_abs_sub (e / p) (c / p)
    have e' : (1 + u) * |c / p| = |c / p| + u * |c / p| := by ring
    linarith
  have r := (rn_err M (e / p)).trans (add_le_add (mul_le_mul_of_nonneg_left b u0) le_rfl)
  have t := abs_sub_le (M.rn (e / p)) (e / p) (c / p)
  have cp := abs_nonneg (c / p)
  have h3 : u * (etaMin / p) ≤ etaMin / p := mul_le_of_le_one_left ηp0 (by linarith)
  have h4 : u * u * |c / p| ≤ u * |c / p| / 100 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 100 by linarith) (mul_nonneg u0 cp)
    linarith
  have h5 : 2 * (1 / 10 ^ 180) + etaMin ≤ (1 : ℝ) / 10 ^ 150 := by
    have h := eta_ten (k := 150 + 30) (by norm_num)
    change 2 * (1 / 10 ^ (150 + 30)) + etaMin ≤ (1 : ℝ) / 10 ^ 150
    have e : (1 : ℝ) / 10 ^ (150 + 30) = 1 / 10 ^ 150 * (1 / 10 ^ 30) := by rw [pow_add, one_div_mul_one_div]
    have s : (1 : ℝ) / 10 ^ 30 ≤ 1 / 3 := by norm_num
    have m := mul_le_mul_of_nonneg_left s (show (0 : ℝ) ≤ 1 / 10 ^ 150 by positivity)
    rw [e] at h ⊢
    linarith
  have e2 : u * ((1 + u) * |c / p| + etaMin / p) = u * |c / p| + u * u * |c / p| + u * (etaMin / p) := by ring
  linarith

private lemma main_part {p d M W : ℝ} (p0 : 0 ≤ p) (M0 : 0 ≤ M) (pM : p ≤ 2 * M / 3) (W2 : W ^ 2 = 2 * d)
    (W0 : 0 ≤ W) (dp : d * p ≤ u * (70 * p + 561 / 100 * M)) :
    2 * p * (8661 / 10000 * (1001 / 1000 * W / 3)) ≤ 52 / 10 ^ 9 * M := by
  have u0 := u_nonneg
  have r : (0 : ℝ) ≤ 52 / 10 ^ 9 * M := mul_nonneg (by positivity) M0
  refine le_of_sq_le_sq ?_ r
  have e : (2 * p * (8661 / 10000 * (1001 / 1000 * W / 3))) ^ 2
      = 8 * (8661 / 10000 * (1001 / 1000) / 3) ^ 2 * (p * (d * p)) := by
    have : (2 * p * (8661 / 10000 * (1001 / 1000 * W / 3))) ^ 2
        = 4 * (8661 / 10000 * (1001 / 1000) / 3) ^ 2 * p ^ 2 * W ^ 2 := by ring
    rw [this, W2]; ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left dp p0
  have h2 : p * (u * (70 * p + 561 / 100 * M)) ≤ u * (3486 / 100 * M ^ 2) := by
    have a := mul_le_mul pM pM p0 (by positivity)
    have b := mul_le_mul_of_nonneg_right pM M0
    have e2 : p * (u * (70 * p + 561 / 100 * M)) = u * (70 * (p * p) + 561 / 100 * (p * M)) := by ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ u0
    have e3 : (2 * M / 3) * (2 * M / 3) = 4 / 9 * M ^ 2 := by ring
    have e4 : 2 * M / 3 * M = 2 / 3 * M ^ 2 := by ring
    linarith [sq_nonneg M]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2)
    (show (0 : ℝ) ≤ 8 * (8661 / 10000 * (1001 / 1000) / 3) ^ 2 by positivity)
  refine h3.trans ?_
  have k : 8 * (8661 / 10000 * (1001 / 1000) / 3) ^ 2 * (u * (3486 / 100)) ≤ (52 / 10 ^ 9) ^ 2 := by
    unfold u; norm_num
  have h4 := mul_le_mul_of_nonneg_right k (sq_nonneg M)
  have e5 : (52 / 10 ^ 9 * M) ^ 2 = (52 / 10 ^ 9) ^ 2 * M ^ 2 := by ring
  rw [e5]
  refine le_trans (le_of_eq (by ring)) h4

private lemma kappa_bounds {p0 p' κ : ℝ} (p00 : 0 < p0) (p'p : 0 < p') (p'e : |p' - p0| ≤ 71 / 10 * u * p0)
    (hκ : κ = p0 / p') : 1 - 72 / 10 * u ≤ κ ∧ κ ≤ 1 + 72 / 10 * u := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have pe := abs_le.1 p'e
  have κl : 1 - 72 / 10 * u ≤ κ := by
    rw [hκ, le_div_iff₀ p'p]
    have h := mul_le_mul_of_nonneg_left (show p' ≤ (1 + 71 / 10 * u) * p0 by linarith [pe.2])
      (show 0 ≤ 1 - 72 / 10 * u by linarith)
    refine h.trans ?_
    have k : (1 - 72 / 10 * u) * (1 + 71 / 10 * u) ≤ 1 := by nlinarith [mul_nonneg u0 u0]
    rw [← mul_assoc]
    exact mul_le_of_le_one_left p00.le k
  have κu : κ ≤ 1 + 72 / 10 * u := by
    rw [hκ, div_le_iff₀ p'p]
    have h := mul_le_mul_of_nonneg_left (show (1 - 71 / 10 * u) * p0 ≤ p' by linarith [pe.1])
      (show 0 ≤ 1 + 72 / 10 * u by linarith)
    refine le_trans ?_ h
    have k : 1 ≤ (1 + 72 / 10 * u) * (1 - 71 / 10 * u) := by
      have : u * u ≤ u * (1 / 10 ^ 6) := mul_le_mul_of_nonneg_left u1 u0
      nlinarith
    rw [← mul_assoc]
    exact le_mul_of_one_le_left p00.le k
  exact ⟨κl, κu⟩

private lemma entry_le {κ β x : ℝ} (κl : 1 - 72 / 10 * u ≤ κ) (κu : κ ≤ 1 + 72 / 10 * u) (β6 : β ^ 2 ≤ 6)
    (h : |x - κ * β| ≤ 201 / 100 * u * |κ * β| + 1 / 10 ^ 150) : |x| ≤ 3 := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have βb : |β| ≤ 245 / 100 := abs_le_of_sq_le_sq (β6.trans (by norm_num)) (by norm_num)
  have κ0 : 0 ≤ κ := by linarith
  have κβb : |κ * β| ≤ 246 / 100 := by
    rw [abs_mul, abs_of_nonneg κ0]
    exact (mul_le_mul (show κ ≤ 1001 / 1000 by linarith) βb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have t := abs_sub_abs_le_abs_sub x (κ * β)
  have h2 := mul_le_mul (show 201 / 100 * u ≤ 1 / 1000 by linarith) κβb (abs_nonneg _) (by norm_num)
  have h3 : (1 : ℝ) / 10 ^ 150 ≤ 1 / 1000 := one_div_le_one_div_of_le (by positivity)
    (le_trans (by norm_num : (1000 : ℝ) ≤ 10 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  linarith

/-- The exact determinant of `B₀` in terms of `x = μ - μ'` and `cos 3φ`. -/
private lemma exact_det {a11 a12 a13 a22 a23 a33 μ μ' p p0 φ x Dt : ℝ} (mean : μ = (a11 + a22 + a33) / 3)
    (psq : p ^ 2 = ((a11 - μ) ^ 2 + (a22 - μ) ^ 2 + (a33 - μ) ^ 2 + 2 * (a12 ^ 2 + a13 ^ 2 + a23 ^ 2)) / 6)
    (angle : 0 < p → Real.cos (3 * φ)
      = (sym ((a11 - μ) / p) (a12 / p) (a13 / p) ((a22 - μ) / p) (a23 / p) ((a33 - μ) / p)).det / 2)
    (p0sq : p0 ^ 2 = ((a11 - μ') ^ 2 + (a22 - μ') ^ 2 + (a33 - μ') ^ 2 + 2 * (a12 ^ 2 + a13 ^ 2 + a23 ^ 2)) / 6)
    (pp : 0 < p) (p00 : 0 < p0) (hx : x = μ - μ') (x2 : |μ - μ'| ≤ 38 / 10000 * p) (hDt : Dt = Real.cos (3 * φ)) :
    (a11 - μ') / p0 * ((a22 - μ') / p0 * ((a33 - μ') / p0) - a23 / p0 * (a23 / p0))
      - a12 / p0 * (a12 / p0 * ((a33 - μ') / p0) - a23 / p0 * (a13 / p0))
      + a13 / p0 * (a12 / p0 * (a23 / p0) - (a22 - μ') / p0 * (a13 / p0))
      = (x ^ 3 - 3 * p ^ 2 * x + 2 * Dt * p ^ 3) / p0 ^ 3 ∧
    |(x ^ 3 - 3 * p ^ 2 * x + 2 * Dt * p ^ 3) / p0 ^ 3 - 2 * Dt| ≤ 302 / 100 * (|x| / p) ∧
    |(x ^ 3 - 3 * p ^ 2 * x + 2 * Dt * p ^ 3) / p0 ^ 3| ≤ 202 / 100 := by
  have Dt1 : |Dt| ≤ 1 := hDt ▸ Real.abs_cos_le_one _
  rw [← hx] at x2
  rw [← hDt] at angle
  have eS : (a11 - μ') / p0 * ((a22 - μ') / p0 * ((a33 - μ') / p0) - a23 / p0 * (a23 / p0))
      - a12 / p0 * (a12 / p0 * ((a33 - μ') / p0) - a23 / p0 * (a13 / p0))
      + a13 / p0 * (a12 / p0 * (a23 / p0) - (a22 - μ') / p0 * (a13 / p0))
      = (x ^ 3 - 3 * p ^ 2 * x + 2 * Dt * p ^ 3) / p0 ^ 3 := by
    have pn := pp.ne'
    have D2 : 2 * Dt * p ^ 3 = (a11 - μ) * ((a22 - μ) * (a33 - μ) - a23 * a23)
        - a12 * (a12 * (a33 - μ) - a23 * a13) + a13 * (a12 * a23 - (a22 - μ) * a13) := by
      rw [angle pp]
      rw [Matrix.det_fin_three]
      simp [sym]
      field_simp
      ring
    have tr : (a11 - μ) + (a22 - μ) + (a33 - μ) = 0 := by rw [mean]; ring
    have e33 : a33 - μ = -(a11 - μ) - (a22 - μ) := by linarith
    have m1 : a11 - μ' = (a11 - μ) + x := by rw [hx]; ring
    have m2 : a22 - μ' = (a22 - μ) + x := by rw [hx]; ring
    have m3 : a33 - μ' = (a33 - μ) + x := by rw [hx]; ring
    rw [D2, m1, m2, m3]
    rw [e33] at psq ⊢
    field_simp
    linear_combination (3 * x) * psq
  have S2 : |(x ^ 3 - 3 * p ^ 2 * x + 2 * Dt * p ^ 3) / p0 ^ 3 - 2 * Dt| ≤ 302 / 100 * (|x| / p) := by
    refine wrong_mean pp p00 ?_ x2 (by rw [abs_mul, abs_two]; linarith)
    have tr : (a11 - μ) + (a22 - μ) + (a33 - μ) = 0 := by rw [mean]; ring
    have m1 : a11 - μ' = (a11 - μ) + x := by rw [hx]; ring
    have m2 : a22 - μ' = (a22 - μ) + x := by rw [hx]; ring
    have m3 : a33 - μ' = (a33 - μ) + x := by rw [hx]; ring
    rw [m1, m2, m3] at p0sq
    rw [p0sq, psq]
    linear_combination (x / 3) * tr
  have xp : |x| / p ≤ 38 / 10000 := by rw [div_le_iff₀ pp]; exact x2
  have S22 : |(x ^ 3 - 3 * p ^ 2 * x + 2 * Dt * p ^ 3) / p0 ^ 3| ≤ 202 / 100 := by
    have t := abs_sub_abs_le_abs_sub ((x ^ 3 - 3 * p ^ 2 * x + 2 * Dt * p ^ 3) / p0 ^ 3) (2 * Dt)
    have d : |2 * Dt| ≤ 2 := by rw [abs_mul, abs_two]; linarith
    linarith
  exact ⟨eS, S2, S22⟩

/-- `det_B / 2.0` and that its `clamp` is a number. -/
private lemma halve (M : ArithModel) {D' : Float64Val} (Df : D'.IsFin) (D3 : |D'.val| ≤ 21 / 10) :
    (divBy M D' 2).IsFin ∧ |(divBy M D' 2).val - D'.val / 2| ≤ 2 * u ∧ clamp (divBy M D' 2) ≠ .nan := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  -- the halving
  have r2v : (M.div_rn float64One (lit M 2)).IsFin ∧ (M.div_rn float64One (lit M 2)).val = 1 / 2 := by
    obtain ⟨f, v, -⟩ := recip M (c := 2) (lit_two M).1 (lit_two M).2 (by norm_num)
    exact ⟨f, v.trans (rn_of_unbounded M ⟨1, -1, by norm_num, by norm_num, by norm_num⟩)⟩
  have h2b : |D'.val * (M.div_rn float64One (lit M 2)).val| ≤ 11 / 10 := by
    rw [r2v.2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  obtain ⟨of, ov⟩ := mul_of M Df r2v.1 (h2b.trans (le_trans (by norm_num : (11 : ℝ) / 10 ≤ 2 ^ 1)
    (pow_le_pow_right₀ one_le_two (by norm_num))))
  have of' : (divBy M D' 2).IsFin := of
  have oe : |(divBy M D' 2).val - D'.val / 2| ≤ 2 * u := by
    change |(M.mul_rn D' (M.div_rn float64One (lit M 2))).val - D'.val / 2| ≤ _
    rw [ov]
    have h := (rn_err M (D'.val * (M.div_rn float64One (lit M 2)).val)).trans
      (add_le_add (mul_le_mul_of_nonneg_left h2b u0) le_rfl)
    have e : D'.val * (M.div_rn float64One (lit M 2)).val = D'.val / 2 := by rw [r2v.2]; ring
    rw [e] at h ⊢
    have η : etaMin ≤ u / 10 := (eta_ten (k := 30) (by norm_num)).trans (by unfold u; norm_num)
    linarith
  have nn : clamp (divBy M D' 2) ≠ .nan := by
    intro e
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin of'
    rw [ev] at e
    unfold clamp at e
    rw [if_neg (by simp)] at e
    split_ifs at e <;> simp [float64One, Float64Val.neg] at e
  exact ⟨of', oe, nn⟩

/-- Large `p₀`: the argument of `arccos` is close to the exact one. -/
private lemma argument (M : ArithModel) {s11 s12 s13 s22 s23 s33 : Float64Val} {a11 a12 a13 a22 a23 a33 μ μ' p p0
    Mx φ : ℝ} (mean : μ = (a11 + a22 + a33) / 3)
    (psq : p ^ 2 = ((a11 - μ) ^ 2 + (a22 - μ) ^ 2 + (a33 - μ) ^ 2 + 2 * (a12 ^ 2 + a13 ^ 2 + a23 ^ 2)) / 6)
    (angle : 0 < p → Real.cos (3 * φ)
      = (sym ((a11 - μ) / p) (a12 / p) (a13 / p) ((a22 - μ) / p) (a23 / p) ((a33 - μ) / p)).det / 2)
    (p0sq : p0 ^ 2 = ((a11 - μ') ^ 2 + (a22 - μ') ^ 2 + (a33 - μ') ^ 2 + 2 * (a12 ^ 2 + a13 ^ 2 + a23 ^ 2)) / 6)
    (pp : 0 < p) (p00 : 0 < p0) (x1 : |μ - μ'| ≤ 371 / 100 * (u * Mx)) (x2 : |μ - μ'| ≤ 38 / 10000 * p)
    {p' : ℝ} (p'l : 1 / 10 ^ 141 ≤ p') (p'e : |p' - p0| ≤ 71 / 10 * u * p0)
    {e1 e2 e3 : ℝ} (h1 : |e1 - (a11 - μ')| ≤ u * |a11 - μ'| + etaMin)
    (h2 : |e2 - (a22 - μ')| ≤ u * |a22 - μ'| + etaMin) (h3 : |e3 - (a33 - μ')| ≤ u * |a33 - μ'| + etaMin)
    {b11 b22 b33 b12 b13 b23 : Float64Val} (f11 : b11.IsFin) (f22 : b22.IsFin) (f33 : b33.IsFin)
    (f12 : b12.IsFin) (f13 : b13.IsFin) (f23 : b23.IsFin) (v11 : b11.val = M.rn (e1 / p'))
    (v22 : b22.val = M.rn (e2 / p')) (v33 : b33.val = M.rn (e3 / p')) (v12 : b12.val = M.rn (a12 / p'))
    (v13 : b13.val = M.rn (a13 / p')) (v23 : b23.val = M.rn (a23 / p')) :
    |(clamp (divBy M (det M b11 b22 b33 b12 b13 b23) 2)).val - Real.cos (3 * φ)|
      ≤ 57 * u + 151 / 100 * (|μ - μ'| / p) ∧
    (clamp (divBy M (det M b11 b22 b33 b12 b13 b23) 2)).IsFin := by
  have u0 := u_nonneg
  have η0 := etaMin_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have p'p : 0 < p' := lt_of_lt_of_le (by positivity) p'l
  have pe := abs_le.1 p'e
  have p'lo : 99 / 100 * p0 ≤ p' := by
    have := mul_le_mul_of_nonneg_right (show 71 / 10 * u ≤ 1 / 100 by linarith) p00.le
    linarith [pe.1]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = p0 / p' := ⟨_, rfl⟩
  obtain ⟨κl, κu⟩ := kappa_bounds p00 p'p p'e hκ
  have κβ : ∀ c : ℝ, κ * (c / p0) = c / p' := by
    intro c; rw [hκ]; field_simp
  have sq0 : ∀ x : ℝ, |x - x| ≤ u * |x| + etaMin := by
    intro x
    rw [sub_self, abs_zero]
    exact add_nonneg (mul_nonneg u0 (abs_nonneg _)) η0
  have ent : ∀ {c e : ℝ} {b : Float64Val}, |e - c| ≤ u * |c| + etaMin → b.val = M.rn (e / p') →
      |b.val - κ * (c / p0)| ≤ 201 / 100 * u * |κ * (c / p0)| + 1 / 10 ^ 150 := by
    intro c e b h v
    rw [κβ, v]
    exact entry M p'p p'l h
  have g11 := ent h1 v11
  have g22 := ent h2 v22
  have g33 := ent h3 v33
  have g12 := ent (sq0 a12) v12
  have g13 := ent (sq0 a13) v13
  have g23 := ent (sq0 a23) v23
  have fro : ((a11 - μ') / p0) ^ 2 + ((a22 - μ') / p0) ^ 2 + ((a33 - μ') / p0) ^ 2
      + 2 * ((a12 / p0) ^ 2 + (a13 / p0) ^ 2 + (a23 / p0) ^ 2) = 6 := by
    have e : ((a11 - μ') / p0) ^ 2 + ((a22 - μ') / p0) ^ 2 + ((a33 - μ') / p0) ^ 2
        + 2 * ((a12 / p0) ^ 2 + (a13 / p0) ^ 2 + (a23 / p0) ^ 2)
        = ((a11 - μ') ^ 2 + (a22 - μ') ^ 2 + (a33 - μ') ^ 2 + 2 * (a12 ^ 2 + a13 ^ 2 + a23 ^ 2)) / p0 ^ 2 := by
      field_simp
    rw [e, div_eq_iff (by positivity)]
    linarith
  have b3 : ∀ {β : ℝ} {b : Float64Val}, β ^ 2 ≤ 6 →
      |b.val - κ * β| ≤ 201 / 100 * u * |κ * β| + 1 / 10 ^ 150 → |b.val| ≤ 3 :=
    fun β6 h => entry_le κl κu β6 h
  have q1 := sq_nonneg ((a11 - μ') / p0)
  have q2 := sq_nonneg ((a22 - μ') / p0)
  have q3 := sq_nonneg ((a33 - μ') / p0)
  have q4 := sq_nonneg (a12 / p0)
  have q5 := sq_nonneg (a13 / p0)
  have q6 := sq_nonneg (a23 / p0)
  have h11 := b3 (by linarith) g11
  have h22 := b3 (by linarith) g22
  have h33 := b3 (by linarith) g33
  have h12 := b3 (by linarith) g12
  have h13 := b3 (by linarith) g13
  have h23 := b3 (by linarith) g23
  obtain ⟨Df, De⟩ := det_err M f11 f22 f33 f12 f13 f23 h11 h22 h33 h12 h13 h23
  generalize det M b11 b22 b33 b12 b13 b23 = D' at Df De ⊢
  -- the exact determinant of `B₀`
  set x := μ - μ' with hx
  set Dt := Real.cos (3 * φ) with hDt
  have Dt1 : |Dt| ≤ 1 := Real.abs_cos_le_one _
  obtain ⟨eS, S2, S22⟩ := exact_det (φ := φ) mean psq angle p0sq pp p00 hx x2 hDt
  have De' : |D'.val - (b11.val * (b22.val * b33.val - b23.val * b23.val)
      - b12.val * (b12.val * b33.val - b23.val * b13.val) + b13.val * (b12.val * b23.val - b22.val * b13.val))|
      ≤ 502 / 100 * u * (|b11.val| * (|b22.val * b33.val| + |b23.val * b23.val|)
        + |b12.val| * (|b12.val * b33.val| + |b23.val * b13.val|)
        + |b13.val| * (|b12.val * b23.val| + |b22.val * b13.val|)) + 1 / 10 ^ 90 :=
    De.trans (add_le_add le_rfl (by
      have h := eta_ten (k := 90 + 3) (by norm_num)
      rw [pow_add] at h
      have h2 : (1 : ℝ) / (10 ^ 90 * 10 ^ 3) = 1 / 10 ^ 90 / 1000 := by rw [div_div]; norm_num
      have h3 : (0 : ℝ) ≤ 1 / 10 ^ 90 := by positivity
      linarith))
  have dc := det_close (S' := (x ^ 3 - 3 * p ^ 2 * x + 2 * Dt * p ^ 3) / p0 ^ 3) κl κu
    (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 150)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num) :
      (10 : ℝ) ^ 100 ≤ 10 ^ 150)) fro g11 g22 g33 g12 g13 g23 De' eS.symm S22
  have D3 : |D'.val| ≤ 21 / 10 := by
    have t := abs_sub_abs_le_abs_sub D'.val ((x ^ 3 - 3 * p ^ 2 * x + 2 * Dt * p ^ 3) / p0 ^ 3)
    linarith
  obtain ⟨of', oe, nn⟩ := halve M Df D3
  refine ⟨?_, (clamp_range nn).1⟩
  refine (clamp_close of' Dt1).trans ?_
  have t1 := abs_sub_le (divBy M D' 2).val (D'.val / 2) Dt
  have t2 : |D'.val / 2 - Dt| ≤ 55 * u + 151 / 100 * (|x| / p) := by
    have e : D'.val / 2 - Dt = (D'.val - 2 * Dt) / 2 := by ring
    rw [e, abs_div, abs_two]
    have t := abs_sub_le D'.val ((x ^ 3 - 3 * p ^ 2 * x + 2 * Dt * p ^ 3) / p0 ^ 3) (2 * Dt)
    linarith
  linarith

/-- Small `p₀`: both results are within the bound whatever the two cosines are. -/
private lemma small_case {Mx μ μ' p p' p0 φ o1 o2 v1 v2 : ℝ} (M0 : 0 ≤ Mx) (p'0 : 0 ≤ p') (pp : 0 ≤ p)
    (p00 : 0 ≤ p0) (ple : p ≤ p0) (pe : p' - p0 ≤ 7 * u * p0 + 2 / 10 ^ 158) (m'b : |μ'| ≤ Mx + |μ - μ'|)
    (xM : |μ - μ'| ≤ 37 / 10 * (u * Mx) + 1 / 10 ^ 300)
    (o1e : |o1 - (μ' + 2 * p' * v1)| ≤ u * |μ'| + 16 * u * p' + 8 * etaMin) (v1b : |v1| ≤ 101 / 100)
    (o2e : |o2 - (μ' + 2 * p' * v2)| ≤ u * |μ'| + 16 * u * p' + 8 * etaMin) (v2b : |v2| ≤ 101 / 100)
    (tiny : (2 : ℝ) / 10 ^ 158 ≤ 1 / 10 ^ 140 / 10 ^ 16 ∧ 8 * etaMin ≤ 1 / 10 ^ 141 ∧
      (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 141)
    (small : p0 ≤ 1000 * (u * Mx) + 1 / 10 ^ 140) :
    |o1 - (μ + 2 * p * Real.cos φ)| ≤ 53 / 10 ^ 9 * Mx + 1 / 10 ^ 139 ∧
    |o2 - (μ + 2 * p * Real.cos (φ + 2 * Real.pi / 3))| ≤ 53 / 10 ^ 9 * Mx + 1 / 10 ^ 139 := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have uM := mul_nonneg u0 M0
  have t139 : (1 : ℝ) / 10 ^ 139 = 10 * (1 / 10 ^ 140) := by
    rw [pow_succ (10 : ℝ) 139]; field_simp
  have t141 : (1 : ℝ) / 10 ^ 140 = 10 * (1 / 10 ^ 141) := by
    rw [pow_succ (10 : ℝ) 140]; field_simp
  have z141 : (0 : ℝ) ≤ 1 / 10 ^ 141 := by positivity
  have big53 : 5 / 10 ^ 13 * Mx ≤ 53 / 10 ^ 9 * Mx := mul_le_mul_of_nonneg_right (by norm_num) M0
  have uM' : 4100 * (u * Mx) ≤ 5 / 10 ^ 13 * Mx := by
    have k : 4100 * u ≤ 5 / 10 ^ 13 := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right k M0
    linarith
  have one : ∀ {o v c : ℝ}, |o - (μ' + 2 * p' * v)| ≤ u * |μ'| + 16 * u * p' + 8 * etaMin → |v| ≤ 101 / 100 →
      |c| ≤ 1 → |o - (μ + 2 * p * c)| ≤ 53 / 10 ^ 9 * Mx + 1 / 10 ^ 139 := by
    intro o v c he hv hc
    have p'u : p' ≤ (1 + 7 * u) * p0 + 2 / 10 ^ 158 := by linarith [pe]
    have a1 : |2 * p' * v| ≤ 202 / 100 * p' := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two p'0)]
      have := mul_le_mul_of_nonneg_left hv (mul_nonneg zero_le_two p'0)
      linarith
    have a2 : |2 * p * c| ≤ 2 * p := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two pp)]
      exact mul_le_of_le_one_right (mul_nonneg zero_le_two pp) hc
    have e : o - (μ + 2 * p * c) = (o - (μ' + 2 * p' * v)) - (μ - μ') + (2 * p' * v - 2 * p * c) := by ring
    have t : |o - (μ + 2 * p * c)| ≤ |o - (μ' + 2 * p' * v)| + |μ - μ'| + (|2 * p' * v| + |2 * p * c|) := by
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
    have p'5 : p' ≤ 1001 / 1000 * p0 + 2 / 10 ^ 158 := by
      have := mul_le_mul_of_nonneg_right (show 1 + 7 * u ≤ 1001 / 1000 by linarith) p00
      linarith
    have um' : u * |μ'| ≤ u * Mx + |μ - μ'| / 1000 := by
      have h := mul_le_mul_of_nonneg_left m'b u0
      have h' := mul_le_mul_of_nonneg_right (show u ≤ 1 / 1000 by linarith) (abs_nonneg (μ - μ'))
      linarith
    have up' : 16 * u * p' ≤ p' / 1000 := by
      have := mul_le_mul_of_nonneg_right (show 16 * u ≤ 1 / 1000 by linarith) p'0
      linarith
    have e158 : (2 : ℝ) / 10 ^ 158 ≤ 1 / 10 ^ 141 := by norm_num
    linarith [tiny.2.1, tiny.2.2]
  exact ⟨one o1e v1b (Real.abs_cos_le_one _), one o2e v2b (Real.abs_cos_le_one _)⟩

/-- Large `p₀`: from the argument of `arccos` to the two values. -/
private lemma large_end {Mx μ μ' p p' p0 φ o1 o2 v1 v2 y : ℝ} (M0 : 0 ≤ Mx) (pp : 0 ≤ p) (p00 : 0 ≤ p0)
    (ple : p ≤ p0) (pM : p ≤ 2 * Mx / 3) (pp' : 0 < p) (p0p : 0 < p0) (p0le : p0 ≤ p + |μ - μ'|)
    (pp0 : p0 ^ 2 = p ^ 2 + (μ - μ') ^ 2 / 2) (m'b : |μ'| ≤ Mx + |μ - μ'|)
    (x1 : |μ - μ'| ≤ 371 / 100 * (u * Mx)) (x2 : |μ - μ'| ≤ 38 / 10000 * p) (p996 : 996 * (u * Mx) ≤ p)
    (p'e : |p' - p0| ≤ 71 / 10 * u * p0) (y1 : |y| ≤ 1) (phi0 : 0 ≤ φ) (phi1 : φ ≤ Real.pi / 3)
    (yclose : |y - Real.cos (3 * φ)| ≤ 57 * u + 151 / 100 * (|μ - μ'| / p))
    (o1e : |o1 - (μ' + 2 * p' * v1)| ≤ u * |μ'| + 16 * u * p' + 8 * etaMin) (v1b : |v1| ≤ 101 / 100)
    (c1 : |v1 - Real.cos (Real.arccos y / 3)| ≤ 13 * u)
    (o2e : |o2 - (μ' + 2 * p' * v2)| ≤ u * |μ'| + 16 * u * p' + 8 * etaMin) (v2b : |v2| ≤ 101 / 100)
    (c2 : |v2 - Real.cos (Real.arccos y / 3 + 2 * Real.pi / 3)| ≤ 26 * u)
    (tiny : (2 : ℝ) / 10 ^ 158 ≤ 1 / 10 ^ 140 / 10 ^ 16 ∧ 8 * etaMin ≤ 1 / 10 ^ 141 ∧
      (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 141) :
    |o1 - (μ + 2 * p * Real.cos φ)| ≤ 53 / 10 ^ 9 * Mx + 1 / 10 ^ 139 ∧
    |o2 - (μ + 2 * p * Real.cos (φ + 2 * Real.pi / 3))| ≤ 53 / 10 ^ 9 * Mx + 1 / 10 ^ 139 := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have pi0 := Real.pi_pos
  have uM := mul_nonneg u0 M0
  -- `arccos`
  obtain ⟨d, hd⟩ : ∃ d, d = 70 * u + 561 / 100 * (u * Mx) / p := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by
    rw [hd]; exact add_nonneg (mul_nonneg (by norm_num) u0) (div_nonneg (mul_nonneg (by norm_num) uM) pp)
  have dclose : |y - Real.cos (3 * φ)| ≤ d := by
    refine yclose.trans ?_
    have h : 151 / 100 * (|μ - μ'| / p) ≤ 561 / 100 * (u * Mx) / p := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) pp
    rw [hd]; linarith
  have d57 : d ≤ 57 / 10000 := by
    have h : 561 / 100 * (u * Mx) / p ≤ 5633 / 1000000 := by
      rw [div_le_iff₀ pp']; linarith
    rw [hd]
    have : 70 * u ≤ 1 / 100000 := by unfold u; norm_num
    linarith
  have ac := arccos_close y1 (Real.abs_cos_le_one (3 * φ)) dclose d57
  have φ3 : Real.arccos (Real.cos (3 * φ)) = 3 * φ :=
    Real.arccos_cos (by linarith [phi0]) (by linarith [phi1])
  rw [φ3] at ac
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.arccos y / 3 := ⟨_, rfl⟩
  rw [← hθ] at c1 c2
  obtain ⟨W, hW⟩ : ∃ W, W = Real.sqrt (2 * d) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := hW ▸ Real.sqrt_nonneg _
  have W2 : W ^ 2 = 2 * d := by rw [hW, Real.sq_sqrt (by linarith)]
  rw [← hW] at ac
  have θφ : |θ - φ| ≤ 1001 / 1000 * W / 3 := by
    have e : θ - φ = (Real.arccos y - 3 * φ) / 3 := by rw [hθ]; ring
    rw [e, abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]
    exact div_le_div_of_nonneg_right ac (by norm_num)
  have θ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have θ1 : θ ≤ Real.pi / 3 := by rw [hθ]; exact div_le_div_of_nonneg_right (Real.arccos_le_pi _) (by norm_num)
  have l1 : |Real.cos θ - Real.cos φ| ≤ 8661 / 10000 * (1001 / 1000 * W / 3) := by
    refine (cos_lip (lo := 0) (hi := Real.pi / 3) ⟨θ0, θ1⟩ ⟨phi0, phi1⟩ fun x hx => sin_low hx).trans ?_
    exact mul_le_mul_of_nonneg_left θφ (by norm_num)
  have l2 : |Real.cos (θ + 2 * Real.pi / 3) - Real.cos (φ + 2 * Real.pi / 3)|
      ≤ 8661 / 10000 * (1001 / 1000 * W / 3) := by
    have mem : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 3 →
        t + 2 * Real.pi / 3 ∈ Set.Icc (2 * Real.pi / 3) Real.pi :=
      fun t a b => ⟨by linarith, by linarith⟩
    refine (cos_lip (mem θ θ0 θ1) (mem φ phi0 phi1) fun x hx => sin_high hx).trans ?_
    have e : θ + 2 * Real.pi / 3 - (φ + 2 * Real.pi / 3) = θ - φ := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left θφ (by norm_num)
  have dp : d * p ≤ u * (70 * p + 561 / 100 * Mx) := by
    have e : d * p = u * (70 * p + 561 / 100 * Mx) := by rw [hd]; field_simp
    exact le_of_eq e
  have main := main_part pp M0 pM W2 W0 dp
  have p0M : p0 ≤ 67 / 100 * Mx := by
    have h := mul_le_mul_of_nonneg_right u1 M0
    linarith [p0le, x1, pM]
  have p'p0 : |p' - p| ≤ 48 / 10 * (u * Mx) := by
    have gap : p0 - p ≤ |μ - μ'| / 1000 := by
      have e : (p0 - p) * (p0 + p) = |μ - μ'| * |μ - μ'| / 2 := by
        rw [← pow_two, sq_abs]
        have : (p0 - p) * (p0 + p) = p0 ^ 2 - p ^ 2 := by ring
        rw [this, pp0]; ring
      have h1 : |μ - μ'| * |μ - μ'| / 2 ≤ |μ - μ'| / 1000 * (p0 + p) := by
        have a := mul_le_mul_of_nonneg_left (x2.trans (show 38 / 10000 * p ≤ (p0 + p) / 500 by linarith))
          (abs_nonneg (μ - μ'))
        linarith
      rw [← e] at h1
      exact le_of_mul_le_mul_right h1 (add_pos p0p pp')
    have t := abs_sub_le p' p0 p
    rw [abs_of_nonneg (sub_nonneg.2 ple)] at t
    have h1 := mul_le_mul_of_nonneg_left p0M (show 0 ≤ 71 / 10 * u by linarith)
    linarith
  have p'M : p' ≤ 68 / 100 * Mx := by
    have h := abs_le.1 p'p0
    have h1 := mul_le_mul_of_nonneg_right (show 48 / 10 * u ≤ 1 / 1000 by linarith) M0
    linarith [h.2]
  have one : ∀ {o v c c' : ℝ}, |o - (μ' + 2 * p' * v)| ≤ u * |μ'| + 16 * u * p' + 8 * etaMin → |v| ≤ 101 / 100 →
      |v - c'| ≤ 26 * u → |c' - c| ≤ 8661 / 10000 * (1001 / 1000 * W / 3) →
      |o - (μ + 2 * p * c)| ≤ 53 / 10 ^ 9 * Mx + 1 / 10 ^ 139 := by
    intro o v c c' he hv hvc hcc
    have e : o - (μ + 2 * p * c)
        = (o - (μ' + 2 * p' * v)) - (μ - μ') + 2 * (p' - p) * v + 2 * p * (v - c') + 2 * p * (c' - c) := by ring
    have t : |o - (μ + 2 * p * c)| ≤ |o - (μ' + 2 * p' * v)| + |μ - μ'| + |2 * (p' - p) * v|
        + |2 * p * (v - c')| + |2 * p * (c' - c)| := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have p2 := mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) pp
    have a1 : |2 * (p' - p) * v| ≤ 97 / 10 * (u * Mx) := by
      rw [abs_mul, abs_mul, abs_two]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left p'p0 (zero_le_two : (0 : ℝ) ≤ 2)) hv (abs_nonneg _)
        (by positivity)
      linarith
    have a2 : |2 * p * (v - c')| ≤ 35 * (u * Mx) := by
      rw [abs_mul, abs_of_nonneg p2]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left pM (zero_le_two : (0 : ℝ) ≤ 2)) hvc (abs_nonneg _)
        (by positivity)
      linarith
    have a3 : |2 * p * (c' - c)| ≤ 52 / 10 ^ 9 * Mx := by
      rw [abs_mul, abs_of_nonneg p2]
      exact (mul_le_mul_of_nonneg_left hcc p2).trans main
    have a4 : u * |μ'| + 16 * u * p' ≤ 130 / 10 * (u * Mx) := by
      have h1 := mul_le_mul_of_nonneg_left m'b u0
      have h2 := mul_le_mul_of_nonneg_left p'M (show 0 ≤ 16 * u by linarith)
      have h3 := mul_le_mul_of_nonneg_left x1 u0
      have h4 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 1000 by linarith) uM
      linarith
    have last : 70 * (u * Mx) ≤ 1 / 10 ^ 9 * Mx := by
      have k : 70 * u ≤ 1 / 10 ^ 9 := by unfold u; norm_num
      have := mul_le_mul_of_nonneg_right k M0
      linarith
    have split : 53 / 10 ^ 9 * Mx = 52 / 10 ^ 9 * Mx + 1 / 10 ^ 9 * Mx := by ring
    linarith [tiny.2.1]
  exact ⟨one o1e v1b (c1.trans (mul_le_mul_of_nonneg_right (by norm_num) u0)) l1, one o2e v2b c2 l2⟩

/-- The two results for finite `m` and `p` and a finite argument of `arccos`. -/
theorem finite (M : ArithModel) {s11 s12 s13 s22 s23 s33 a v1 v2 : Float64Val}
    (mf : (mOf M s11 s22 s33).IsFin) (pf : (pOf M s11 s12 s13 s22 s23 s33).IsFin)
    (yn : yOf M s11 s12 s13 s22 s23 s33 ≠ .nan) (ha : a ∈ acos (yOf M s11 s12 s13 s22 s23 s33))
    (h1 : v1 ∈ cos (divBy M a 3)) (h2 : v2 ∈ cos (M.add_rn (divBy M a 3) (turn M))) :
    (value M (mOf M s11 s22 s33) (pOf M s11 s12 s13 s22 s23 s33) v1).IsFin ∧
    (value M (mOf M s11 s22 s33) (pOf M s11 s12 s13 s22 s23 s33) v2).IsFin ∧
    (s11.IsFin ∧ s12.IsFin ∧ s13.IsFin ∧ s22.IsFin ∧ s23.IsFin ∧ s33.IsFin) ∧
    ∃ top bot : ℝ,
      IsGreatest (eigenvalues (sym s11.val s12.val s13.val s22.val s23.val s33.val)) top ∧
      IsLeast (eigenvalues (sym s11.val s12.val s13.val s22.val s23.val s33.val)) bot ∧
      |(value M (mOf M s11 s22 s33) (pOf M s11 s12 s13 s22 s23 s33) v1).val - top|
        ≤ 53 / 10 ^ 9 * max |top| |bot| + 1 / 10 ^ 139 ∧
      |(value M (mOf M s11 s22 s33) (pOf M s11 s12 s13 s22 s23 s33) v2).val - bot|
        ≤ 53 / 10 ^ 9 * max |top| |bot| + 1 / 10 ^ 139 := by
  have u0 := u_nonneg
  have η0 := etaMin_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have pi0 := Real.pi_pos
  obtain ⟨p0, D⟩ := data M mf pf
  obtain ⟨yf, y1⟩ : (yOf M s11 s12 s13 s22 s23 s33).IsFin ∧ |(yOf M s11 s12 s13 s22 s23 s33).val| ≤ 1 :=
    clamp_range yn
  obtain ⟨v1f, v2f, v1b, v2b, c1, c2⟩ := angles M yf y1 ha h1 h2
  have p'0 : 0 ≤ (pOf M s11 s12 s13 s22 s23 s33).val := le_trans (by positivity) D.plow
  obtain ⟨o1f, o1e⟩ := value_err M mf D.mb pf p'0 D.pup v1f (v1b.trans (by norm_num))
  obtain ⟨o2f, o2e⟩ := value_err M mf D.mb pf p'0 D.pup v2f (v2b.trans (by norm_num))
  obtain ⟨μ, p, φ, top, bot, S⟩ := spectrum s11.val s12.val s13.val s22.val s23.val s33.val
  refine ⟨o1f, o2f, D.fin, top, bot, S.greatest, S.least, ?_⟩
  obtain ⟨Mx, hMx⟩ : ∃ Mx, Mx = max |top| |bot| := ⟨_, rfl⟩
  have d1 := S.d1
  have d2 := S.d2
  have d3 := S.d3
  have mu := S.mu
  have pM := S.pM
  rw [← hMx] at d1 d2 d3 mu pM ⊢
  have M0 : 0 ≤ Mx := (abs_nonneg _).trans mu
  have uM := mul_nonneg u0 M0
  -- the mean
  have r3 := recip M (c := 3) (lit_three M).1 (lit_three M).2 (by norm_num)
  have me := mean_err M d1 d2 d3 r3.2.2
  rw [← D.meq, ← S.mean] at me
  set μ' := (mOf M s11 s22 s33).val with hμ'
  set p' := (pOf M s11 s12 s13 s22 s23 s33).val with hp'
  have xM : |μ - μ'| ≤ 37 / 10 * (u * Mx) + 1 / 10 ^ 300 := by
    rw [abs_sub_comm]; refine me.trans (le_of_eq (by ring))
  have pp0 : p0 ^ 2 = p ^ 2 + (μ - μ') ^ 2 / 2 := by
    rw [D.psq, S.psq]
    have tr : (s11.val - μ) + (s22.val - μ) + (s33.val - μ) = 0 := by rw [S.mean]; ring
    linear_combination ((μ - μ') / 3) * tr
  have p00 := D.p00
  have pp := S.p0
  have ple : p ≤ p0 := le_of_sq_le_sq (by rw [pp0]; linarith [sq_nonneg (μ - μ')]) p00
  have p0le : p0 ≤ p + |μ - μ'| := by
    refine le_of_sq_le_sq ?_ (add_nonneg pp (abs_nonneg _))
    have e : (p + |μ - μ'|) ^ 2 = p ^ 2 + 2 * (p * |μ - μ'|) + (μ - μ') ^ 2 := by
      rw [← sq_abs (μ - μ')]; ring
    have := mul_nonneg pp (abs_nonneg (μ - μ'))
    rw [pp0, e]; linarith [sq_nonneg (μ - μ')]
  have m'b : |μ'| ≤ Mx + |μ - μ'| := by
    have := abs_sub_abs_le_abs_sub μ' μ
    rw [abs_sub_comm μ' μ] at this
    linarith
  have pe := abs_le.1 D.pe
  have tiny : (2 : ℝ) / 10 ^ 158 ≤ 1 / 10 ^ 140 / 10 ^ 16 ∧ 8 * etaMin ≤ 1 / 10 ^ 141 ∧
      (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 141 := by
    have t2 : 8 * etaMin ≤ 1 / 10 ^ 141 := by
      have h := eta_ten (k := 141 + 1) (by norm_num)
      rw [pow_add] at h
      have h2 : (1 : ℝ) / (10 ^ 141 * 10 ^ 1) = 1 / 10 ^ 141 / 10 := by rw [div_div, pow_one]
      have h3 : (0 : ℝ) ≤ 1 / 10 ^ 141 := by positivity
      linarith
    refine ⟨by norm_num, t2, ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t139 : (1 : ℝ) / 10 ^ 139 = 10 * (1 / 10 ^ 140) := by
    rw [pow_succ (10 : ℝ) 139]; field_simp
  have t141 : (1 : ℝ) / 10 ^ 140 = 10 * (1 / 10 ^ 141) := by
    rw [pow_succ (10 : ℝ) 140]; field_simp
  have z141 : (0 : ℝ) ≤ 1 / 10 ^ 141 := by positivity
  have big53 : 5 / 10 ^ 13 * Mx ≤ 53 / 10 ^ 9 * Mx := mul_le_mul_of_nonneg_right (by norm_num) M0
  by_cases small : p0 ≤ 1000 * (u * Mx) + 1 / 10 ^ 140
  · rw [S.top_eq, S.bot_eq]
    exact small_case M0 p'0 pp p00 ple (by linarith [pe.2]) m'b xM o1e v1b o2e v2b tiny small
  have large : 1000 * (u * Mx) + 1 / 10 ^ 140 < p0 := not_le.1 small
  have p0p : 0 < p0 := lt_of_le_of_lt (add_nonneg (mul_nonneg (by norm_num) uM) (by positivity)) large
  have Mbig : 1 / 10 ^ 141 ≤ Mx := by
    have h := mul_le_mul_of_nonneg_right u1 M0
    linarith [tiny.2.2]
  have x300 : (1 : ℝ) / 10 ^ 300 ≤ u * Mx / 100 := by
    have h1 := mul_le_mul_of_nonneg_left Mbig u0
    have h2 : (1 : ℝ) / 10 ^ 300 ≤ u * (1 / 10 ^ 141) / 100 := by
      have a : (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 200 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have b : (1 : ℝ) / 10 ^ 200 ≤ u * (1 / 10 ^ 141) / 100 := by unfold u; norm_num
      exact a.trans b
    linarith
  have x1 : |μ - μ'| ≤ 371 / 100 * (u * Mx) := by linarith
  have pl : 99 / 100 * p0 ≤ p := by linarith
  have pp' : 0 < p := lt_of_lt_of_le (by positivity) pl
  have p996 : 996 * (u * Mx) ≤ p := by linarith [tiny.2.2]
  have x2 : |μ - μ'| ≤ 38 / 10000 * p := by linarith
  have p'e : |p' - p0| ≤ 71 / 10 * u * p0 := by
    refine D.pe.trans ?_
    have h1 : (2 : ℝ) / 10 ^ 158 ≤ u * (1 / 10 ^ 140) / 10 := by unfold u; norm_num
    have h2 := mul_le_mul_of_nonneg_left (show 1 / 10 ^ 140 ≤ p0 by linarith) u0
    linarith
  have p'l : 1 / 10 ^ 141 ≤ p' := by
    have h := abs_le.1 p'e
    have h2 := mul_le_mul_of_nonneg_right (show 71 / 10 * u ≤ 1 / 100 by linarith) p00
    linarith [h.1]
  have p'p : 0 < p' := lt_of_lt_of_le (by positivity) p'l
  -- the entries of `B`
  have cb : ∀ c : ℝ, c ^ 2 ≤ 6 * p0 ^ 2 → |c| ≤ 245 / 100 * p0 := by
    intro c h
    refine abs_le_of_sq_le_sq (h.trans ?_) (mul_nonneg (by norm_num) p00)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have six : (s11.val - μ') ^ 2 + (s22.val - μ') ^ 2 + (s33.val - μ') ^ 2
      + 2 * (s12.val ^ 2 + s13.val ^ 2 + s23.val ^ 2) = 6 * p0 ^ 2 := by rw [D.psq]; ring
  have q1 := sq_nonneg (s11.val - μ')
  have q2 := sq_nonneg (s22.val - μ')
  have q3 := sq_nonneg (s33.val - μ')
  have q4 := sq_nonneg s12.val
  have q5 := sq_nonneg s13.val
  have q6 := sq_nonneg s23.val
  have c11 := cb (s11.val - μ') (by linarith)
  have c22 := cb (s22.val - μ') (by linarith)
  have c33 := cb (s33.val - μ') (by linarith)
  have c12 := cb s12.val (by linarith)
  have c13 := cb s13.val (by linarith)
  have c23 := cb s23.val (by linarith)
  have p'lo : 99 / 100 * p0 ≤ p' := by
    have h := abs_le.1 p'e
    have h2 := mul_le_mul_of_nonneg_right (show 71 / 10 * u ≤ 1 / 100 by linarith) p00
    linarith [h.1]
  have quo : ∀ {e : Float64Val}, e.IsFin → |e.val| ≤ 25 / 10 * p0 →
      (M.div_rn e (pOf M s11 s12 s13 s22 s23 s33)).IsFin ∧
      (M.div_rn e (pOf M s11 s12 s13 s22 s23 s33)).val = M.rn (e.val / p') := by
    intro e ef eb
    refine div_of M ef pf p'p.ne' ?_
    change |e.val / p'| ≤ 2 ^ 1022
    rw [abs_div, abs_of_pos p'p, div_le_iff₀ p'p]
    refine eb.trans ?_
    have h1 : (25 : ℝ) / 10 * p0 ≤ 3 * p' := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (3 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ one_le_two (by norm_num))) p'p.le)
  have eb : ∀ {e : Float64Val} {c : ℝ}, e.val = M.rn c → |c| ≤ 245 / 100 * p0 →
      |e.val - c| ≤ u * |c| + etaMin ∧ |e.val| ≤ 25 / 10 * p0 := by
    intro e c ev hc
    have h : |e.val - c| ≤ u * |c| + etaMin := by rw [ev]; exact rn_err M c
    refine ⟨h, ?_⟩
    have t := abs_sub_abs_le_abs_sub e.val c
    have h2 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 1000 by linarith) (abs_nonneg c)
    have h3 : etaMin ≤ p0 / 1000 := by
      have : etaMin ≤ 1 / 10 ^ 140 / 1000 := by
        have h := eta_ten (k := 140 + 3) (by norm_num)
        rw [pow_add] at h
        exact h.trans (le_of_eq (by rw [div_div]; norm_num))
      linarith
    linarith
  obtain ⟨E1, E1b⟩ := eb D.e1.2 c11
  obtain ⟨E2, E2b⟩ := eb D.e2.2 c22
  obtain ⟨E3, E3b⟩ := eb D.e3.2 c33
  have w25 : ∀ {x : ℝ}, |x| ≤ 245 / 100 * p0 → |x| ≤ 25 / 10 * p0 := fun h =>
    h.trans (mul_le_mul_of_nonneg_right (by norm_num) p00)
  obtain ⟨b1f, b1v⟩ := quo D.e1.1 E1b
  obtain ⟨b2f, b2v⟩ := quo D.e2.1 E2b
  obtain ⟨b3f, b3v⟩ := quo D.e3.1 E3b
  obtain ⟨b4f, b4v⟩ := quo D.fin.2.1 (w25 c12)
  obtain ⟨b5f, b5v⟩ := quo D.fin.2.2.1 (w25 c13)
  obtain ⟨b6f, b6v⟩ := quo D.fin.2.2.2.2.1 (w25 c23)
  have arg := argument (M := M) (s11 := s11) (s12 := s12) (s13 := s13) (s22 := s22) (s23 := s23) (s33 := s33)
    S.mean S.psq S.angle D.psq pp' p0p x1 x2 p'l p'e E1 E2 E3 b1f b2f b3f b4f b5f b6f b1v b2v b3v b4v b5v b6v
  have yclose : |(yOf M s11 s12 s13 s22 s23 s33).val - Real.cos (3 * φ)|
      ≤ 57 * u + 151 / 100 * (|μ - μ'| / p) := arg.1
  rw [S.top_eq, S.bot_eq]
  exact large_end M0 pp p00 ple pM pp' p0p p0le pp0 m'b x1 x2 p996 p'e y1 S.phi0 S.phi1 yclose o1e v1b c1 o2e v2b c2 tiny

/-! ## All cases -/

theorem run (M : ArithModel) {s11 s12 s13 s22 s23 s33 a v1 v2 : Float64Val}
    (ha : a ∈ acos (yOf M s11 s12 s13 s22 s23 s33)) (h1 : v1 ∈ cos (divBy M a 3))
    (h2 : v2 ∈ cos (M.add_rn (divBy M a 3) (turn M))) :
    Concl s11 s12 s13 s22 s23 s33
      (value M (mOf M s11 s22 s33) (pOf M s11 s12 s13 s22 s23 s33) v1)
      (value M (mOf M s11 s22 s33) (pOf M s11 s12 s13 s22 s23 s33) v2) := by
  have nanIn : s11 = .nan ∨ s12 = .nan ∨ s13 = .nan ∨ s22 = .nan ∨ s23 = .nan ∨ s33 = .nan →
      value M (mOf M s11 s22 s33) (pOf M s11 s12 s13 s22 s23 s33) v1 = .nan ∧
      value M (mOf M s11 s22 s33) (pOf M s11 s12 s13 s22 s23 s33) v2 = .nan :=
    fun h => after_nan M (y_nan_of_entry M h) ha h1 h2
  -- results that are not finite
  have inf : ∀ {x y : Float64Val}, (x = .posInf ∨ x = .nan) → (y = .negInf ∨ y = .nan) →
      (s11 = .nan ∨ s12 = .nan ∨ s13 = .nan ∨ s22 = .nan ∨ s23 = .nan ∨ s33 = .nan → x = .nan ∧ y = .nan) →
      Concl s11 s12 s13 s22 s23 s33 x y := by
    intro x y hx hy hn
    have xn : ¬ x.IsFin := by rcases hx with rfl | rfl <;> exact fun f => f
    have yn : ¬ y.IsFin := by rcases hy with rfl | rfl <;> exact fun f => f
    exact ⟨hn, ⟨fun f => absurd f xn, fun f => absurd f yn⟩, fun _ => ⟨hx, hy⟩, fun f => absurd f xn⟩
  have nans : yOf M s11 s12 s13 s22 s23 s33 = .nan → Concl s11 s12 s13 s22 s23 s33
      (value M (mOf M s11 s22 s33) (pOf M s11 s12 s13 s22 s23 s33) v1)
      (value M (mOf M s11 s22 s33) (pOf M s11 s12 s13 s22 s23 s33) v2) := by
    intro n
    obtain ⟨e1, e2⟩ := after_nan M (m := mOf M s11 s22 s33) (p := pOf M s11 s12 s13 s22 s23 s33) n ha h1 h2
    exact inf (Or.inr e1) (Or.inr e2) nanIn
  by_cases yn : yOf M s11 s12 s13 s22 s23 s33 = .nan
  · exact nans yn
  have mf : (mOf M s11 s22 s33).IsFin := by
    by_contra c
    exact yn (y_nan_of_mean M c)
  by_cases pf : (pOf M s11 s12 s13 s22 s23 s33).IsFin
  · obtain ⟨o1, o2, fins, rest⟩ := finite M mf pf yn ha h1 h2
    refine ⟨nanIn, ⟨fun _ => o2, fun _ => o1⟩, fun c => absurd o1 c, fun _ => ⟨fins, rest⟩⟩
  have pinf : pOf M s11 s12 s13 s22 s23 s33 = .posInf := by
    have nn : pOf M s11 s12 s13 s22 s23 s33 ≠ .nan := fun e => yn (y_nan_of_p_nan M e)
    have ni : pOf M s11 s12 s13 s22 s23 s33 ≠ .negInf := by
      classical
      unfold pOf scale clamp_min
      split_ifs with a b
      · simp
      · have lf := (lit_tiny M).1
        intro e; rw [e] at lf; exact lf
      · exact sqrt_ne_negInf M _
    generalize pOf M s11 s12 s13 s22 s23 s33 = p at pf nn ni ⊢
    cases p with
    | finite v h => exact absurd trivial pf
    | posInf => rfl
    | negInf => exact absurd rfl ni
    | nan => exact absurd rfl nn
  obtain ⟨o1, o2⟩ := after_p_inf M mf pinf ha h1 h2
  have n' := nanIn
  rw [pinf] at n' ⊢
  exact inf o1 o2 n'

end bounds.second_model_suprema.eig
