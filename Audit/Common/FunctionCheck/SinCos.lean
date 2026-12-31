import Audit.Common.FunctionCheck.Kernel

/-!
# Theorem SC: the reference of the function check for `sin x` and `cos x`

`theoremSC` is the statement `TheoremSC` of `Kernel.lean`, for every rounded arithmetic `M`.

* `pio2_near`: the four stored numbers for `π/2` add up to it within `2^-152` (Machin's formula and the series of the
  arc tangent, 34 and 10 terms).
* `reduce_ok`: the reduction by `n π/2` for `n ≠ 0`. The first steps have no error.
* `sin_near`, `cos_near`: the rests of the two series.
* `series_ok`: the pairs for sine and cosine of the reduced argument, from the lemmas of `Pairs.lean`.
* `small_ok`: the branch `|x| < 2^-32`.

Errors are counted in `u² = 1/2^106`; the claimed `2^-100` is `64 u²`.
-/

open NSOrbit NSOrbit.KitFloat

namespace Common.FunctionCheck

variable {M : ArithModel}

/-! ### Small tools -/

private lemma hu : u = 1 / 2 ^ 53 := by unfold u; norm_num

private lemma hu2 : u ^ 2 = 1 / 2 ^ 106 := by unfold u; norm_num

private lemma eta_small : etaMin ≤ 1 / 2 ^ 200 := by
  have h : (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (-200 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e : (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 := by norm_num
  rw [e] at h; exact h

private lemma tsub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

private lemma tdiff (x y : ℝ) : |x| ≤ |x - y| + |y| := by simpa using abs_add_le (x - y) y

private lemma lt_iff {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : a.lt b ↔ a.val < b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact Iff.rfl

private lemma moderate {x : ℝ} (h : x ≤ 2 ^ 100) : x < omegaMax := by
  refine lt_of_lt_of_le (lt_of_le_of_lt h ?_) ten_pow_100_le_omegaMax
  exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)

/-! ### Alternating series -/

/-- The rest of an alternating series with falling terms is at most the first term left out. -/
private lemma alt_near {f : ℕ → ℝ} {T : ℝ} (f0 : ∀ i, 0 ≤ f i) (anti : ∀ i, f (i + 1) ≤ f i)
    (hs : HasSum (fun i => (-1) ^ i * f i) T) (n : ℕ) :
    |T - ∑ i ∈ Finset.range n, (-1) ^ i * f i| ≤ f n := by
  have sf : Summable f := (summable_congr fun i => by
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (f0 i)]).1 hs.summable.abs
  rw [← hs.tsum_eq]
  exact alternating_series_error_bound f (antitone_nat_of_succ_le anti) sf n

private lemma arctan_near {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) (n : ℕ) :
    |Real.arctan x - ∑ i ∈ Finset.range n, (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))| ≤
      x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) := by
  refine alt_near (f := fun i => x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) (fun i => by positivity) (fun i => ?_) ?_ n
  · refine div_le_div₀ (by positivity) (pow_le_pow_of_le_one x0 x1.le (by omega)) (by positivity) ?_
    exact_mod_cast (by omega : 2 * i + 1 ≤ 2 * (i + 1) + 1)
  · have h := Real.hasSum_arctan (x := x) (by rwa [Real.norm_of_nonneg x0])
    have e : (fun i : ℕ => (-1) ^ i * x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
        = fun i : ℕ => (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
      funext i; rw [mul_div_assoc]
    rw [e] at h; exact h

/-- The sine: `r` times a series in `r²`. -/
theorem sin_near {r : ℝ} (r0 : r ≠ 0) (r1 : r * r ≤ 1) (n : ℕ) :
    |Real.sin r - r * ∑ i ∈ Finset.range n, (-1) ^ i * ((r * r) ^ i / ((2 * i + 1).factorial : ℝ))| ≤
      |r| * ((r * r) ^ n / ((2 * n + 1).factorial : ℝ)) := by
  have z0 : 0 ≤ r * r := mul_self_nonneg r
  have h := alt_near (f := fun i => (r * r) ^ i / ((2 * i + 1).factorial : ℝ)) (T := r⁻¹ * Real.sin r)
    (fun i => by positivity) (fun i => by
      refine div_le_div₀ (by positivity) (pow_le_pow_of_le_one z0 r1 (by omega)) (by positivity) ?_
      exact_mod_cast Nat.factorial_le (by omega : 2 * i + 1 ≤ 2 * (i + 1) + 1)) (by
      have h := (Real.hasSum_sin r).mul_left r⁻¹
      have e : (fun i : ℕ => r⁻¹ * ((-1) ^ i * r ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)))
          = fun i : ℕ => (-1) ^ i * ((r * r) ^ i / ((2 * i + 1).factorial : ℝ)) := by
        funext i
        have p : r ^ (2 * i + 1) = r * (r * r) ^ i := by rw [pow_succ, pow_mul, sq, mul_comm]
        rw [p]; field_simp
      rw [e] at h; exact h) n
  have e : ∀ S : ℝ, Real.sin r - r * S = r * (r⁻¹ * Real.sin r - S) := fun S => by field_simp
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg r)

theorem cos_near {r : ℝ} (r1 : r * r ≤ 1) (n : ℕ) :
    |Real.cos r - ∑ i ∈ Finset.range n, (-1) ^ i * ((r * r) ^ i / ((2 * i).factorial : ℝ))| ≤
      (r * r) ^ n / ((2 * n).factorial : ℝ) := by
  have z0 : 0 ≤ r * r := mul_self_nonneg r
  refine alt_near (f := fun i => (r * r) ^ i / ((2 * i).factorial : ℝ))
    (fun i => by positivity) (fun i => ?_) ?_ n
  · refine div_le_div₀ (by positivity) (pow_le_pow_of_le_one z0 r1 (by omega)) (by positivity) ?_
    exact_mod_cast Nat.factorial_le (by omega : 2 * i ≤ 2 * (i + 1))
  · have h := Real.hasSum_cos r
    have e : (fun i : ℕ => (-1) ^ i * r ^ (2 * i) / ((2 * i).factorial : ℝ))
        = fun i : ℕ => (-1) ^ i * ((r * r) ^ i / ((2 * i).factorial : ℝ)) := by
      funext i; rw [pow_mul, sq, mul_div_assoc]
    rw [e] at h; exact h

/-! ### `π/2` -/

/-- **The stored `π/2`**: the four numbers of the script add up to `π/2` within `2^-152`. -/
theorem pio2_near : |((1686629713 : ℝ) / 2 ^ 30 + 2242054355 / 2 ^ 65 + 160220439 / 2 ^ 96 +
    7744522442262977 / 2 ^ 156) - Real.pi / 2| ≤ 1 / 2 ^ 152 := by
  have h1 := abs_le.1 (arctan_near (x := 5⁻¹) (by norm_num) (by norm_num) 34)
  have h2 := abs_le.1 (arctan_near (x := 239⁻¹) (by norm_num) (by norm_num) 10)
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have t1 : (5⁻¹ : ℝ) ^ (2 * 34 + 1) / ((2 * 34 + 1 : ℕ) : ℝ) ≤ 1 / 2 ^ 160 := by norm_num
  have t2 : (239⁻¹ : ℝ) ^ (2 * 10 + 1) / ((2 * 10 + 1 : ℕ) : ℝ) ≤ 1 / 2 ^ 160 := by norm_num
  have s1 : |∑ i ∈ Finset.range 34, (-1 : ℝ) ^ i * ((5⁻¹ : ℝ) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
      - 295417788336589792673182566489409560594543695439650 / 2 ^ 170| ≤ 1 / 2 ^ 170 := by
    rw [abs_le]; constructor <;> norm_num [Finset.sum_range_succ]
  have s2 : |∑ i ∈ Finset.range 10, (-1 : ℝ) ^ i * ((239⁻¹ : ℝ) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
      - 6261794742015126818220134823350593493911095507600 / 2 ^ 170| ≤ 1 / 2 ^ 170 := by
    rw [abs_le]; constructor <;> norm_num [Finset.sum_range_succ]
  have s1 := abs_le.1 s1
  have s2 := abs_le.1 s2
  generalize ∑ i ∈ Finset.range 34, (-1 : ℝ) ^ i * ((5⁻¹ : ℝ) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) = a at h1 s1
  generalize ∑ i ∈ Finset.range 10, (-1 : ℝ) ^ i * ((239⁻¹ : ℝ) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) = b at h2 s2
  generalize (5⁻¹ : ℝ) ^ (2 * 34 + 1) / ((2 * 34 + 1 : ℕ) : ℝ) = e1 at h1 t1
  generalize (239⁻¹ : ℝ) ^ (2 * 10 + 1) / ((2 * 10 + 1 : ℕ) : ℝ) = e2 at h2 t2
  generalize Real.arctan 5⁻¹ = A at h1 hm
  generalize Real.arctan 239⁻¹ = B at h2 hm
  generalize Real.pi = p at hm ⊢
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  obtain ⟨s1a, s1b⟩ := s1
  obtain ⟨s2a, s2b⟩ := s2
  rw [abs_le]; constructor <;> linarith

/-- The stored `2/π`. -/
private lemma inv_near : |(5734161139222659 / 2 ^ 53 : ℝ) * (Real.pi / 2) - 1| ≤ 1 / 2 ^ 50 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_le]; constructor <;> linarith

/-! ### The coefficients -/

private lemma abs_le_of_sq {a b : ℝ} (b0 : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ b := by
  have := sq_le_sq.1 h; rwa [abs_of_nonneg b0] at this

private lemma near {m e m' e' : ℤ} {g : ℝ} (h1 : -(2 ^ 53 - 1) ≤ m ∧ m ≤ 2 ^ 53 - 1 ∧ -1074 ≤ e ∧ e ≤ 971)
    (h2 : -(2 ^ 53 - 1) ≤ m' ∧ m' ≤ 2 ^ 53 - 1 ∧ -1074 ≤ e' ∧ e' ≤ 971)
    (h3 : ((m' : ℝ) * (2 : ℝ) ^ e') ^ 2 ≤ (1 / 2 ^ 53 * ((m : ℝ) * (2 : ℝ) ^ e)) ^ 2)
    (h4 : ((m : ℝ) * (2 : ℝ) ^ e + (m' : ℝ) * (2 : ℝ) ^ e' - g) ^ 2 ≤ (1 / 2 ^ 106 * g) ^ 2)
    (h5 : (1 / 2 ^ 100 : ℝ) ^ 2 ≤ g ^ 2) (h6 : g ^ 2 ≤ 1 ^ 2) : Near ⟨dbl M (m, e), dbl M (m', e')⟩ g := by
  obtain ⟨f, v⟩ := dbl_exact (M := M) (q := (m, e)) (abs_le.2 ⟨h1.1, h1.2.1⟩) h1.2.2.1 h1.2.2.2
  obtain ⟨f', v'⟩ := dbl_exact (M := M) (q := (m', e')) (abs_le.2 ⟨h2.1, h2.2.1⟩) h2.2.2.1 h2.2.2.2
  refine ⟨⟨f, f', ?_⟩, ?_, ?_, abs_le_of_sq (by norm_num) h6⟩
  · change |(dbl M (m', e')).val| ≤ u * |(dbl M (m, e)).val|
    rw [v, v', hu]
    have := sq_le_sq.1 h3
    rwa [abs_mul (1 / 2 ^ 53 : ℝ), abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 53)] at this
  · change |(dbl M (m, e)).val + (dbl M (m', e')).val - g| ≤ u ^ 2 * |g|
    rw [v, v', hu2]
    have := sq_le_sq.1 h4
    rwa [abs_mul (1 / 2 ^ 106 : ℝ), abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 106)] at this
  · have h := sq_le_sq.1 h5
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 100)] at h
    exact le_trans (by norm_num) h

private lemma ratio {ρ g g' : ℝ} (hρ : 0 ≤ ρ) (h : g' ^ 2 ≤ (ρ * g) ^ 2) : |g'| ≤ ρ * |g| := by
  have := sq_le_sq.1 h; rwa [abs_mul, abs_of_nonneg hρ] at this

/-- `(-1)^j/(2j+1)!`. -/
noncomputable def gSin : List ℝ := [1, -1 / 6, 1 / 120, -1 / 5040,
  1 / 362880, -1 / 39916800, 1 / 6227020800, -1 / 1307674368000,
  1 / 355687428096000, -1 / 121645100408832000, 1 / 51090942171709440000, -1 / 25852016738884976640000,
  1 / 15511210043330985984000000]

/-- `(-1)^j/(2j)!`. -/
noncomputable def gCos : List ℝ := [1, -1 / 2, 1 / 24, -1 / 720,
  1 / 40320, -1 / 3628800, 1 / 479001600, -1 / 87178291200,
  1 / 20922789888000, -1 / 6402373705728000, 1 / 2432902008176640000, -1 / 1124000727777607680000,
  1 / 620448401733239439360000, -1 / 403291461126605635584000000]

theorem coef_sin : Coef (1 / 6) (coefs M cSin) gSin := by
  unfold cSin gSin
  simp only [coefs, List.map]
  repeat (refine Coef.cons (near (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) (ratio (by norm_num) (by norm_num)) ?_)
  exact Coef.last (near (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem coef_cos : Coef (1 / 2) (coefs M cCos) gCos := by
  unfold cCos gCos
  simp only [coefs, List.map]
  repeat (refine Coef.cons (near (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) (ratio (by norm_num) (by norm_num)) ?_)
  exact Coef.last (near (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

private lemma poly_sin (z : ℝ) :
    ∑ i ∈ Finset.range 13, (-1) ^ i * (z ^ i / ((2 * i + 1).factorial : ℝ)) = poly gSin z := by
  simp only [gSin, poly, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

private lemma poly_cos (z : ℝ) :
    ∑ i ∈ Finset.range 14, (-1) ^ i * (z ^ i / ((2 * i).factorial : ℝ)) = poly gCos z := by
  simp only [gCos, poly, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

/-! ### The series of the reduced argument -/

/-- `|r| ≤ 1.12 |sin r|` for the reduced argument. -/
private lemma le_sin {r : ℝ} (hi : |r| ≤ 0.7856) : |r| ≤ 1.12 * |Real.sin r| := by
  have h := Real.sin_bound (x := r) (by linarith)
  have r0 := abs_nonneg r
  have a2 : |r| ^ 2 ≤ 0.6172 := by
    have := pow_le_pow_left₀ r0 hi 2; norm_num at this ⊢; linarith
  have a3 : |r| ^ 3 ≤ 0.6172 * |r| := by
    have := mul_le_mul_of_nonneg_right a2 r0; calc |r| ^ 3 = |r| ^ 2 * |r| := by ring
      _ ≤ _ := this
  have a5 : |r| ^ 5 ≤ 0.6172 * (0.6172 * |r|) := by
    have b := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ |r| ^ 3)
    have : |r| ^ 5 = |r| ^ 2 * |r| ^ 3 := by ring
    rw [this]; linarith
  have t1 := abs_sub_abs_le_abs_sub (r - r ^ 3 / 6) (Real.sin r)
  rw [abs_sub_comm (r - r ^ 3 / 6) (Real.sin r)] at t1
  have t2 := abs_sub_abs_le_abs_sub r (r ^ 3 / 6)
  have t3 : |r ^ 3 / 6| = |r| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
  rw [t3] at t2
  linarith

private lemma le_cos {r : ℝ} (hi : |r| ≤ 0.7856) : 0.69 ≤ Real.cos r := by
  have h := Real.one_sub_sq_div_two_le_cos (x := r)
  have := pow_le_pow_left₀ (abs_nonneg r) hi 2
  rw [sq_abs] at this
  norm_num at this ⊢; linarith

/-- **The two series** at a pair `r` with `2^-70 ≤ |r| ≤ 0.7856`: relative errors of at most `36 u²`. -/
theorem series_ok {r : Pr} (hr : r.Ok) (lo : 1 / 2 ^ 70 ≤ |r.val|) (hi : |r.val| ≤ 0.7856) :
    (pmul M r (horner M (coefs M cSin) (pmul M r r))).Ok ∧ (horner M (coefs M cCos) (pmul M r r)).Ok ∧
    |(pmul M r (horner M (coefs M cSin) (pmul M r r))).val - Real.sin r.val| ≤ 36 / 2 ^ 106 * |Real.sin r.val| ∧
    |(horner M (coefs M cCos) (pmul M r r)).val - Real.cos r.val| ≤ 36 / 2 ^ 106 * |Real.cos r.val| := by
  have η := eta_small
  have η0 := etaMin_pos
  have B := one_le_big
  have rh : |r.h.val| ≤ 1 := by linarith [Pr.abs_h_le_val hr.small]
  have x0 := abs_nonneg r.val
  have rr0 : 0 ≤ r.val * r.val := mul_self_nonneg _
  have rr : r.val * r.val ≤ 0.61717 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hi hi x0 (by norm_num); linarith
  -- the square
  obtain ⟨zok, zerr⟩ := pmul_ok (M := M) hr hr (by
    rw [abs_mul]
    have := mul_le_mul rh rh (abs_nonneg _) (by norm_num); linarith)
  rw [abs_of_nonneg rr0, hu2] at zerr
  set z := pmul M r r
  have zs : |z.val| ≤ 0.6172 := by
    have := tdiff z.val (r.val * r.val)
    rw [abs_of_nonneg rr0] at this; linarith
  have rs : |r.val * r.val| ≤ 0.6172 := by rw [abs_of_nonneg rr0]; linarith
  -- sine
  obtain ⟨qok, qerr⟩ := horner_ok (M := M) (K := 7.3) (G := 1.12) coef_sin zok zs (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have pc := abs_poly_sub_le (G := 1.12) (L := 0.21) (coef_sin (M := M)) (by norm_num) (by norm_num) (by norm_num)
    zs rs (by norm_num) (by norm_num) (by norm_num)
  have ps := abs_poly_le (G := 1.12) (coef_sin (M := M)) (by norm_num) (by norm_num) rs (by norm_num) (by norm_num)
  have g1 : |gSin.headI| = 1 := by simp [gSin]
  rw [g1, hu2] at qerr
  rw [g1] at pc ps
  set q := horner M (coefs M cSin) z
  have r0 : r.val ≠ 0 := by
    intro h; rw [h, abs_zero] at lo; norm_num at lo
  have T := sin_near r0 (by linarith) 13
  rw [poly_sin] at T
  have T1 : (r.val * r.val) ^ 13 / ((2 * 13 + 1).factorial : ℝ) ≤ 14.2 / 2 ^ 106 := by
    have := pow_le_pow_left₀ rr0 rr 13
    refine le_trans (div_le_div_of_nonneg_right this (by positivity)) ?_
    norm_num [Nat.factorial]
  -- cosine
  obtain ⟨cok, cerr⟩ := horner_ok (M := M) (K := 15.3) (G := 1.45) coef_cos zok zs (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have cc := abs_poly_sub_le (G := 1.45) (L := 1.05) (coef_cos (M := M)) (by norm_num) (by norm_num) (by norm_num)
    zs rs (by norm_num) (by norm_num) (by norm_num)
  have g2 : |gCos.headI| = 1 := by simp [gCos]
  rw [g2, hu2] at cerr
  rw [g2] at cc
  set c := horner M (coefs M cCos) z
  have C := cos_near (r := r.val) (by linarith) 14
  rw [poly_cos] at C
  have C1 : (r.val * r.val) ^ 14 / ((2 * 14).factorial : ℝ) ≤ 1 / 2 ^ 106 := by
    have := pow_le_pow_left₀ rr0 rr 14
    refine le_trans (div_le_div_of_nonneg_right this (by positivity)) ?_
    norm_num [Nat.factorial]
  have cl := le_cos hi
  have sl := le_sin hi
  -- the last product
  have q1 : |q.val - poly gSin (r.val * r.val)| ≤ 8.5 / 2 ^ 106 := by
    have := abs_sub_le q.val (poly gSin z.val) (poly gSin (r.val * r.val)); linarith
  have q2 : |q.val| ≤ 1.13 := by have := tdiff q.val (poly gSin (r.val * r.val)); linarith
  have qh : |q.h.val| ≤ 1.2 := by linarith [Pr.abs_h_le_val qok.small]
  obtain ⟨sok, serr⟩ := pmul_ok (M := M) hr qok (by
    rw [abs_mul]
    have b : 2 ≤ big := by
      have h : (2 : ℝ) ^ (1 : ℤ) ≤ big := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rwa [zpow_one] at h
    have := mul_le_mul rh qh (abs_nonneg _) (by norm_num); linarith)
  rw [hu2] at serr
  refine ⟨sok, cok, ?_, ?_⟩
  · set s := pmul M r q
    have a1 : |r.val * q.val| ≤ 1.13 * |r.val| := by
      rw [abs_mul]; have := mul_le_mul_of_nonneg_left q2 x0; linarith
    have a2 : |r.val * q.val - r.val * poly gSin (r.val * r.val)| ≤ 8.5 / 2 ^ 106 * |r.val| := by
      rw [← mul_sub, abs_mul]; have := mul_le_mul_of_nonneg_left q1 x0; linarith
    have a3 := mul_le_mul_of_nonneg_left T1 x0
    have a4 := abs_sub_le s.val (r.val * q.val) (r.val * poly gSin (r.val * r.val))
    have a5 := abs_sub_le s.val (r.val * poly gSin (r.val * r.val)) (Real.sin r.val)
    rw [abs_sub_comm (r.val * poly gSin (r.val * r.val)) (Real.sin r.val)] at a5
    linarith
  · have a1 := abs_sub_le c.val (poly gCos z.val) (poly gCos (r.val * r.val))
    have a2 := abs_sub_le c.val (poly gCos (r.val * r.val)) (Real.cos r.val)
    rw [abs_sub_comm (poly gCos (r.val * r.val)) (Real.cos r.val)] at a2
    rw [abs_of_pos (by linarith : 0 < Real.cos r.val)]
    linarith

/-! ### The number `n` -/

/-- `n` for `|x| ≤ 2^20`: a whole number of at most 20 bits, and `|x - n π/2| ≤ 0.7855`. -/
private lemma turns {x : Float64Val} (hx : x.IsFin) (h : |x.val| ≤ 2 ^ 20) {n : Float64Val}
    (hn : n = rint M (M.mul_rn x (dbl M INV_PIO2))) :
    n.IsFin ∧ n.val = toInt n ∧ |(toInt n : ℝ)| ≤ 667546 ∧ |x.val - toInt n * (Real.pi / 2)| ≤ 0.7855 ∧
      (|x.val| ≤ 785 / 1000 → toInt n = 0) ∧ (toInt n ≠ 0 → 1 / 2 ≤ |x.val|) := by
  obtain ⟨fc, vc⟩ := dbl_exact (M := M) (q := INV_PIO2) (by norm_num [INV_PIO2]) (by norm_num [INV_PIO2])
    (by norm_num [INV_PIO2])
  have vc' : (dbl M INV_PIO2).val = 5734161139222659 / 2 ^ 53 := by rw [vc]; norm_num [INV_PIO2]
  have η := eta_small
  have p : |x.val * (dbl M INV_PIO2).val| = 5734161139222659 / 2 ^ 53 * |x.val| := by
    rw [vc', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 2 ^ 53), mul_comm]
  have fm : (M.mul_rn x (dbl M INV_PIO2)).IsFin := mul_fin hx fc (by
    rw [p]; exact (moderate (by linarith)).le)
  have em := mul_rn_abs_err M fm
  rw [p, hu] at em
  have p' : |x.val * (5734161139222659 / 2 ^ 53)| = 5734161139222659 / 2 ^ 53 * |x.val| := by rw [← p, vc']
  rw [vc'] at em
  set v := M.mul_rn x (dbl M INV_PIO2)
  have vs : |v.val| ≤ 1 / 2 ^ 180 + (5734161139222659 / 2 ^ 53 * (1 + 1 / 2 ^ 53)) * |x.val| := by
    have := tdiff v.val (x.val * (5734161139222659 / 2 ^ 53))
    rw [p'] at this; linarith
  obtain ⟨fn, vn, -, near'⟩ := rint_spec (M := M) fm (by linarith)
  rw [← hn] at fn vn near'
  set N := toInt n
  have Ns := tdiff (N : ℝ) v.val
  rw [abs_sub_comm] at Ns
  refine ⟨fn, vn, by linarith, ?_, ?_, ?_⟩
  · have pi1 := Real.pi_pos
    have pi2 := Real.pi_lt_d20
    have e : x.val - N * (Real.pi / 2) = Real.pi / 2 * ((v.val - N) - (v.val - x.val * (5734161139222659 / 2 ^ 53)))
        - x.val * (5734161139222659 / 2 ^ 53 * (Real.pi / 2) - 1) := by ring
    rw [e]
    have a1 := tsub (Real.pi / 2 * ((v.val - N) - (v.val - x.val * (5734161139222659 / 2 ^ 53))))
      (x.val * (5734161139222659 / 2 ^ 53 * (Real.pi / 2) - 1))
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < Real.pi / 2)] at a1
    have a2 := tsub (v.val - N) (v.val - x.val * (5734161139222659 / 2 ^ 53))
    have a3 := mul_le_mul h inv_near (abs_nonneg _) (by norm_num)
    have a4 : |v.val - N - (v.val - x.val * (5734161139222659 / 2 ^ 53))| ≤ 0.50000001 := by linarith
    have a5 := mul_le_mul (by linarith : Real.pi / 2 ≤ 1.57079633) a4 (abs_nonneg _) (by norm_num)
    linarith
  · intro hs
    have : |(N : ℝ)| < 1 := by linarith
    have : |N| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.1 this
  · intro h0
    have : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    linarith

/-! ### The reduction -/

/-- The pair `r` of the kernel for `n ≠ 0`. -/
private noncomputable def reduced (M : ArithModel) (x n : Float64Val) : Pr :=
  let s1 := M.sub_rn x (M.mul_rn n (dbl M PIO2_1))
  let a := fc_sum M s1 (M.mul_rn n (dbl M PIO2_2)).neg
  let b := fc_sum M a.h (M.mul_rn n (dbl M PIO2_3)).neg
  fc_sum M b.h (M.sub_rn (M.add_rn a.l b.l) (M.mul_rn n (dbl M PIO2_4)))

/-- `n P` without rounding, for the first three parts. -/
private lemma mul_whole {n p : Float64Val} {N m e : ℤ} (fn : n.IsFin) (fp : p.IsFin) (hn : n.val = N)
    (hp : p.val = (m : ℝ) * (2 : ℝ) ^ e) (hN : |N| ≤ 667546) (hm : |m| ≤ 2 ^ 32) (lo : -1074 ≤ e) (hi : e ≤ 971) :
    (M.mul_rn n p).IsFin ∧ (M.mul_rn n p).val = N * p.val := by
  have key : IsFloat64 (n.val * p.val) := by
    rw [hn, hp, show (N : ℝ) * ((m : ℝ) * (2 : ℝ) ^ e) = ((N * m : ℤ) : ℝ) * (2 : ℝ) ^ e by push_cast; ring]
    refine isFloat64_dyadic ?_ lo hi
    rw [abs_mul]
    exact (mul_le_mul hN hm (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [mul_rn_of_exact M fn fp key]
  exact ⟨trivial, by rw [val_finite, hn]⟩

/-- A double of at least 1/2 is a multiple of `2^-53`. -/
private lemma multiple {x : ℝ} (hx : IsFloat64Unbounded x) (h : 1 / 2 ≤ |x|) :
    ∃ k : ℤ, x = (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  obtain ⟨m, e, hm, -, rfl⟩ := hx
  by_cases he : -53 ≤ e
  · refine ⟨m * 2 ^ (e + 53).toNat, ?_⟩
    have h1 : ((e + 53).toNat : ℤ) = e + 53 := Int.toNat_of_nonneg (by omega)
    push_cast
    rw [mul_assoc, ← zpow_natCast, h1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; ring
  · exfalso
    have h1 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |(m : ℝ)| ≤ 2 ^ 53 - 1 := by exact_mod_cast hm
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ e)] at h
    have h3 := h.trans (mul_le_mul h2 h1 (by positivity) (by norm_num))
    have h4 : ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-54 : ℤ) < 1 / 2 := by norm_num
    exact absurd h3 (not_le.2 h4)

/-- The error of the reduction, on numbers. -/
private lemma reduce_core {x N s1 ah al bh bl g m t : ℝ} (hN : |N| ≤ 667546)
    (e1 : s1 = x - N * (1686629713 / 2 ^ 30)) (e2 : ah + al = s1 - N * (2242054355 / 2 ^ 65))
    (e3 : bh + bl = ah - N * (160220439 / 2 ^ 96)) (ha : |al| ≤ 1 / 2 ^ 53 * |ah|) (hb : |bl| ≤ 1 / 2 ^ 53 * |bh|)
    (hg : |g - (al + bl)| ≤ 1 / 2 ^ 53 * |al + bl|)
    (hm : |m - N * (7744522442262977 / 2 ^ 156)| ≤ 1 / 2 ^ 53 * |N * (7744522442262977 / 2 ^ 156)| + 1 / 2 ^ 200)
    (ht : |t - (g - m)| ≤ 1 / 2 ^ 53 * |g - m|) :
    |bh + t - (x - N * (Real.pi / 2))| ≤ 5 / 2 ^ 106 * |bh + t| + 1 / 2 ^ 131 := by
  have p3 : |N * (160220439 / 2 ^ 96)| = |N| * (160220439 / 2 ^ 96) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 160220439 / 2 ^ 96)]
  have p4 : |N * (7744522442262977 / 2 ^ 156)| = |N| * (7744522442262977 / 2 ^ 156) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7744522442262977 / 2 ^ 156)]
  rw [p4] at hm
  have a1 : |ah| ≤ |bh| + |bl| + |N| * (160220439 / 2 ^ 96) := by
    rw [show ah = bh + bl + N * (160220439 / 2 ^ 96) by linarith, ← p3]
    exact (abs_add_le _ _).trans (by linarith [abs_add_le bh bl])
  have a2 := abs_add_le al bl
  have a3 := tdiff g (al + bl)
  have a4 := tdiff m (N * (7744522442262977 / 2 ^ 156))
  rw [p4] at a4
  have a5 := tsub g m
  have a6 := tdiff t (g - m)
  have a7 := tsub (bh + t) t
  rw [add_sub_cancel_right] at a7
  have a8 := abs_nonneg (bh + t)
  have rest : |N * (((1686629713 : ℝ) / 2 ^ 30 + 2242054355 / 2 ^ 65 + 160220439 / 2 ^ 96 +
      7744522442262977 / 2 ^ 156) - Real.pi / 2)| ≤ 667546 / 2 ^ 152 := by
    rw [abs_mul]
    have := mul_le_mul hN pio2_near (abs_nonneg _) (by norm_num); linarith
  have split : bh + t - (x - N * (Real.pi / 2)) = (g - (al + bl)) - (m - N * (7744522442262977 / 2 ^ 156))
      + (t - (g - m)) - N * (((1686629713 : ℝ) / 2 ^ 30 + 2242054355 / 2 ^ 65 + 160220439 / 2 ^ 96 +
      7744522442262977 / 2 ^ 156) - Real.pi / 2) := by linear_combination e1 + e2 + e3
  rw [split]
  generalize N * (((1686629713 : ℝ) / 2 ^ 30 + 2242054355 / 2 ^ 65 + 160220439 / 2 ^ 96 +
      7744522442262977 / 2 ^ 156) - Real.pi / 2) = ω at rest ⊢
  have b1 := tsub ((g - (al + bl)) - (m - N * (7744522442262977 / 2 ^ 156)) + (t - (g - m))) ω
  have b2 := abs_add_le ((g - (al + bl)) - (m - N * (7744522442262977 / 2 ^ 156))) (t - (g - m))
  have b3 := tsub (g - (al + bl)) (m - N * (7744522442262977 / 2 ^ 156))
  clear e1 e2 e3 split p3 p4
  linarith

/-- **The reduction** for `n ≠ 0`. -/
private lemma reduce_ok {x n : Float64Val} {N : ℤ} (hx : x.IsFin) (fn : n.IsFin) (hn : n.val = N)
    (hN : |(N : ℝ)| ≤ 667546) (x1 : 1 / 2 ≤ |x.val|) (near' : |x.val - N * (Real.pi / 2)| ≤ 0.7855) :
    (reduced M x n).Ok ∧
      |(reduced M x n).val - (x.val - N * (Real.pi / 2))| ≤ 5 / 2 ^ 106 * |(reduced M x n).val| + 1 / 2 ^ 131 := by
  have hN' : |N| ≤ 667546 := by exact_mod_cast hN
  have η := eta_small
  have η0 := etaMin_pos
  obtain ⟨f1, v1⟩ := dbl_exact (M := M) (q := PIO2_1) (by norm_num [PIO2_1]) (by norm_num [PIO2_1])
    (by norm_num [PIO2_1])
  obtain ⟨f2, v2⟩ := dbl_exact (M := M) (q := PIO2_2) (by norm_num [PIO2_2]) (by norm_num [PIO2_2])
    (by norm_num [PIO2_2])
  obtain ⟨f3, v3⟩ := dbl_exact (M := M) (q := PIO2_3) (by norm_num [PIO2_3]) (by norm_num [PIO2_3])
    (by norm_num [PIO2_3])
  obtain ⟨f4, v4⟩ := dbl_exact (M := M) (q := PIO2_4) (by norm_num [PIO2_4]) (by norm_num [PIO2_4])
    (by norm_num [PIO2_4])
  obtain ⟨g1, w1⟩ := mul_whole (M := M) fn f1 hn v1 hN' (by norm_num [PIO2_1]) (by norm_num [PIO2_1])
    (by norm_num [PIO2_1])
  obtain ⟨g2, w2⟩ := mul_whole (M := M) fn f2 hn v2 hN' (by norm_num [PIO2_2]) (by norm_num [PIO2_2])
    (by norm_num [PIO2_2])
  obtain ⟨g3, w3⟩ := mul_whole (M := M) fn f3 hn v3 hN' (by norm_num [PIO2_3]) (by norm_num [PIO2_3])
    (by norm_num [PIO2_3])
  rw [show (dbl M PIO2_1).val = 1686629713 / 2 ^ 30 by rw [v1]; norm_num [PIO2_1]] at w1
  rw [show (dbl M PIO2_2).val = 2242054355 / 2 ^ 65 by rw [v2]; norm_num [PIO2_2]] at w2
  rw [show (dbl M PIO2_3).val = 160220439 / 2 ^ 96 by rw [v3]; norm_num [PIO2_3]] at w3
  have v4' : (dbl M PIO2_4).val = 7744522442262977 / 2 ^ 156 := by rw [v4]; norm_num [PIO2_4]
  have sz : ∀ p : ℝ, 0 < p → |(N : ℝ) * p| ≤ 667546 * p := fun p hp => by
    rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_right hN hp.le
  have z2 := sz (2242054355 / 2 ^ 65) (by norm_num)
  have z3 := sz (160220439 / 2 ^ 96) (by norm_num)
  have z4 := sz (7744522442262977 / 2 ^ 156) (by norm_num)
  -- `x - n P1` without rounding
  have near1 : |x.val - N * (1686629713 / 2 ^ 30)| ≤ 1 := by
    have a1 := abs_le.1 pio2_near
    have a2 : |(N : ℝ) * (Real.pi / 2 - 1686629713 / 2 ^ 30)| ≤ 667546 * (1 / 2 ^ 33) := by
      rw [abs_mul]
      refine mul_le_mul hN ?_ (abs_nonneg _) (by norm_num)
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2]
    have a3 := abs_add_le (x.val - N * (Real.pi / 2)) ((N : ℝ) * (Real.pi / 2 - 1686629713 / 2 ^ 30))
    rw [show x.val - N * (Real.pi / 2) + (N : ℝ) * (Real.pi / 2 - 1686629713 / 2 ^ 30)
      = x.val - N * (1686629713 / 2 ^ 30) by ring] at a3
    linarith
  have ex : IsFloat64 (x.val - N * (1686629713 / 2 ^ 30)) := by
    refine ⟨?_, near1.trans one_le_omegaMax⟩
    obtain ⟨k, hk⟩ := multiple (isFloat64Unbounded_val hx) x1
    have e : x.val - N * (1686629713 / 2 ^ 30) = ((k - N * 1686629713 * 2 ^ 23 : ℤ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
      rw [hk]; push_cast; norm_num; ring
    rw [e] at near1 ⊢
    exact isFloat64Unbounded_of_mul_zpow (by norm_num) (near1.trans (by norm_num))
  have fs : (M.sub_rn x (M.mul_rn n (dbl M PIO2_1))).IsFin :=
    sub_fin hx g1 (by rw [w1]; exact near1.trans one_le_omegaMax)
  have vs := sub_rn_val M fs
  rw [w1, rn_of_isFloat64 M ex] at vs
  -- the two exact sums
  obtain ⟨aok, av⟩ := fc_sum_ok (M := M) fs (isFin_neg_iff.2 g2)
    (by rw [val_neg, w2, vs, ← sub_eq_add_neg]
        exact (moderate (by linarith [tsub (x.val - N * (1686629713 / 2 ^ 30)) (N * (2242054355 / 2 ^ 65))])).le)
    (by rw [val_neg, abs_neg, w2]; exact moderate (by linarith))
  rw [val_neg, w2, ← sub_eq_add_neg] at av
  have as : |(fc_sum M (M.sub_rn x (M.mul_rn n (dbl M PIO2_1))) (M.mul_rn n (dbl M PIO2_2)).neg).h.val| ≤ 2 := by
    have := Pr.abs_h_le_val aok.small
    rw [av, vs] at this
    linarith [tsub (x.val - N * (1686629713 / 2 ^ 30)) (N * (2242054355 / 2 ^ 65))]
  obtain ⟨bok, bv⟩ := fc_sum_ok (M := M) aok.fh (isFin_neg_iff.2 g3)
    (by rw [val_neg, w3, ← sub_eq_add_neg]
        exact (moderate (by linarith [tsub (fc_sum M (M.sub_rn x (M.mul_rn n (dbl M PIO2_1)))
          (M.mul_rn n (dbl M PIO2_2)).neg).h.val (N * (160220439 / 2 ^ 96))])).le)
    (by rw [val_neg, abs_neg, w3]; exact moderate (by linarith))
  rw [val_neg, w3, ← sub_eq_add_neg] at bv
  change (fc_sum M _ _).Ok ∧ |(fc_sum M _ _).val - _| ≤ 5 / 2 ^ 106 * |(fc_sum M _ _).val| + 1 / 2 ^ 131
  set s1 := M.sub_rn x (M.mul_rn n (dbl M PIO2_1))
  set a := fc_sum M s1 (M.mul_rn n (dbl M PIO2_2)).neg
  set b := fc_sum M a.h (M.mul_rn n (dbl M PIO2_3)).neg
  have bs : |b.h.val| ≤ 3 := by
    have := Pr.abs_h_le_val bok.small
    rw [bv] at this
    linarith [tsub a.h.val (N * (160220439 / 2 ^ 96))]
  have al := aok.small
  have bl := bok.small
  rw [hu] at al bl
  -- the rest
  have fg : (M.add_rn a.l b.l).IsFin :=
    add_fin aok.fl bok.fl (moderate (by linarith [abs_add_le a.l.val b.l.val])).le
  have eg := add_rn_rel_err M fg
  have fm : (M.mul_rn n (dbl M PIO2_4)).IsFin := mul_fin fn f4 (by
    rw [hn, v4']; exact (moderate (by linarith)).le)
  have em := mul_rn_abs_err M fm
  rw [hn, v4', hu] at em
  rw [hu] at eg
  have gs := tdiff (M.add_rn a.l b.l).val (a.l.val + b.l.val)
  have gs' := abs_add_le a.l.val b.l.val
  have ms := tdiff (M.mul_rn n (dbl M PIO2_4)).val (N * (7744522442262977 / 2 ^ 156))
  have gm := tsub (M.add_rn a.l b.l).val (M.mul_rn n (dbl M PIO2_4)).val
  have ft : (M.sub_rn (M.add_rn a.l b.l) (M.mul_rn n (dbl M PIO2_4))).IsFin :=
    sub_fin fg fm (moderate (by linarith)).le
  have et := sub_rn_rel_err M ft
  rw [hu] at et
  have ts := tdiff (M.sub_rn (M.add_rn a.l b.l) (M.mul_rn n (dbl M PIO2_4))).val
    ((M.add_rn a.l b.l).val - (M.mul_rn n (dbl M PIO2_4)).val)
  set t := M.sub_rn (M.add_rn a.l b.l) (M.mul_rn n (dbl M PIO2_4))
  have t1 : |t.val| ≤ 1 := by linarith
  obtain ⟨rok, rv⟩ := fc_sum_ok (M := M) bok.fh ft
    (moderate (by linarith [abs_add_le b.h.val t.val])).le (moderate (by linarith))
  refine ⟨rok, ?_⟩
  rw [rv]
  exact reduce_core hN vs av bv al bl eg (by linarith) et

/-! ### From the reduced argument to `x` -/

/-- `V` stands for `f` with an error of at most `64 u² |f| + 2 d`, and `f` is at least `β`. -/
private structure Good (V : Pr) (f d β : ℝ) : Prop where
  ok : V.Ok
  err : |V.val - f| ≤ 64 / 2 ^ 106 * |f| + 2 * d
  lo : β ≤ |f|

private lemma Good.neg {V : Pr} {f d β : ℝ} (h : Good V f d β) : Good (pneg V) (-f) d β :=
  ⟨pneg_ok h.ok, by
    rw [pneg_val, show -V.val - -f = -(V.val - f) by ring, abs_neg, abs_neg]; exact h.err,
    by rw [abs_neg]; exact h.lo⟩

/-- The error of the series and the error of the argument together. -/
private lemma carry {v f F d : ℝ} (d0 : 0 ≤ d) (h1 : |v - f| ≤ 36 / 2 ^ 106 * |f|)
    (h2 : |f - F| ≤ 6 / 2 ^ 106 * |f| + d) : |v - F| ≤ 64 / 2 ^ 106 * |F| + 2 * d := by
  have a1 := abs_sub_le v f F
  have a2 := tdiff f F
  linarith [abs_nonneg F]

/-- Turning by `n` quarters. -/
private lemma quarter (R : ℝ) (N : ℤ) :
    (N % 4 = 0 ∧ Real.sin (R + N * (Real.pi / 2)) = Real.sin R ∧ Real.cos (R + N * (Real.pi / 2)) = Real.cos R) ∨
    (N % 4 = 1 ∧ Real.sin (R + N * (Real.pi / 2)) = Real.cos R ∧ Real.cos (R + N * (Real.pi / 2)) = -Real.sin R) ∨
    (N % 4 = 2 ∧ Real.sin (R + N * (Real.pi / 2)) = -Real.sin R ∧ Real.cos (R + N * (Real.pi / 2)) = -Real.cos R) ∨
    (N % 4 = 3 ∧ Real.sin (R + N * (Real.pi / 2)) = -Real.cos R ∧ Real.cos (R + N * (Real.pi / 2)) = Real.sin R) := by
  have h := Int.emod_add_mul_ediv N 4
  have h0 := Int.emod_nonneg N (by norm_num : (4 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos N (by norm_num : (0 : ℤ) < 4)
  generalize N % 4 = j at h h0 h1 ⊢
  generalize N / 4 = k at h
  subst h
  have e : R + ((j + 4 * k : ℤ) : ℝ) * (Real.pi / 2) = R + j * (Real.pi / 2) + k * (2 * Real.pi) := by
    push_cast; ring
  rw [e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases c with rfl | rfl | rfl | rfl
  · left; simp
  · right; left
    refine ⟨rfl, ?_, ?_⟩
    · rw [Int.cast_one, one_mul, Real.sin_add_pi_div_two]
    · rw [Int.cast_one, one_mul, Real.cos_add_pi_div_two]
  · right; right; left
    have e : R + ((2 : ℤ) : ℝ) * (Real.pi / 2) = R + Real.pi := by push_cast; ring
    rw [e]
    exact ⟨rfl, Real.sin_add_pi R, Real.cos_add_pi R⟩
  · right; right; right
    have e : R + ((3 : ℤ) : ℝ) * (Real.pi / 2) = R + Real.pi + Real.pi / 2 := by push_cast; ring
    rw [e, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_add_pi, Real.cos_add_pi, neg_neg]
    exact ⟨rfl, rfl, rfl⟩

/-- **The series and the exchange**, for a pair `r` near `x - N π/2`. -/
private lemma turned {r : Pr} {x d β : ℝ} {N : ℤ} (hr : r.Ok) (d0 : 0 ≤ d) (lo : 1 / 2 ^ 70 ≤ |r.val|)
    (hi : |r.val| ≤ 0.7856) (near' : |r.val - (x - N * (Real.pi / 2))| ≤ 5 / 2 ^ 106 * |r.val| + d)
    (β1 : β ≤ |Real.sin (x - N * (Real.pi / 2))|) (β2 : β ≤ |Real.cos (x - N * (Real.pi / 2))|) :
    Good (fc_SC_series M N r).1 (Real.sin x) d β ∧ Good (fc_SC_series M N r).2 (Real.cos x) d β := by
  obtain ⟨sok, cok, serr, cerr⟩ := series_ok (M := M) hr lo hi
  have sl := le_sin hi
  have cl := le_cos hi
  set R := x - N * (Real.pi / 2) with hR
  have gs : Good (pmul M r (horner M (coefs M cSin) (pmul M r r))) (Real.sin R) d β :=
    ⟨sok, carry d0 serr (by linarith [Real.abs_sin_sub_sin_le r.val R]), β1⟩
  have gc : Good (horner M (coefs M cCos) (pmul M r r)) (Real.cos R) d β :=
    ⟨cok, carry d0 cerr (by
      rw [abs_of_pos (by linarith : 0 < Real.cos r.val)]
      linarith [Real.abs_cos_sub_cos_le r.val R]), β2⟩
  have ex : x = R + N * (Real.pi / 2) := by rw [hR]; ring
  have q : (N % 4 + 4) % 4 = N % 4 := by omega
  unfold fc_SC_series
  simp only [q]
  rw [ex]
  rcases quarter R N with ⟨j, e1, e2⟩ | ⟨j, e1, e2⟩ | ⟨j, e1, e2⟩ | ⟨j, e1, e2⟩ <;> rw [e1, e2, j]
  · exact ⟨gs, gc⟩
  · exact ⟨gc, gs.neg⟩
  · exact ⟨gs.neg, gc.neg⟩
  · exact ⟨gc.neg, gs⟩

/-! ### Small arguments -/

private lemma rn_tiny {y : ℝ} (h : |y| < etaMin / 2) : M.rn y = 0 := by
  have h1 := M.rn_nearest y 0 isFloat64Unbounded_zero
  rw [zero_sub, abs_neg] at h1
  have h2 := tdiff (M.rn y) y
  obtain ⟨k, hk⟩ := exists_int_mul_etaMin (M.rn_mem y)
  have η0 := etaMin_pos
  have h3 : |(k : ℝ)| * etaMin < 1 * etaMin := by
    rw [hk, abs_mul, abs_of_pos η0] at h2; rw [hk] at h1; linarith
  have h4 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right h3 η0.le
  have h5 : |k| < 1 := by exact_mod_cast h4
  rw [hk, Int.abs_lt_one_iff.1 h5]; simp

private lemma fc_sum_zero {x : Float64Val} (hx : x.IsFin) : fc_sum M x float64Zero = Pr.of x := by
  have key : ∀ p : Pr, p.h = x → p.l = float64Zero → p = Pr.of x := by
    rintro ⟨h, l⟩ rfl rfl; rfl
  obtain ⟨ok, v⟩ := fc_sum_ok (M := M) hx isFin_float64Zero
    (by rw [val_float64Zero, add_zero]; exact abs_val_le_omegaMax hx)
    (by rw [val_float64Zero, abs_zero]; exact omegaMax_pos)
  rw [val_float64Zero, add_zero] at v
  have hh : (fc_sum M x float64Zero).h.val = x.val := by
    have f := ok.fh
    rw [fc_sum_h] at f ⊢
    rw [add_rn_val M f, val_float64Zero, add_zero, rn_of_isFloat64 M (isFloat64_val hx)]
  have hl : (fc_sum M x float64Zero).l.val = 0 := by unfold Pr.val at v; linarith
  exact key _ (eq_of_isFin_val ok.fh hx hh) (eq_of_isFin_val ok.fl isFin_float64Zero hl)

private lemma six : (lit M 6).IsFin ∧ (lit M 6).val = 6 := by
  have h := lit_int (M := M) (n := 6) (by norm_num)
  norm_num at h; exact h

/-- Below `2^-600` the square is rounded to 0, and the pairs are `(x, 0)` and `(1, 0)`. -/
private lemma tiny_eq {x : Float64Val} (hx : x.IsFin) (h : |x.val| ≤ (2 : ℝ) ^ (-600 : ℤ)) :
    fc_sum M x (M.div_rn (M.mul_rn (M.mul_rn x x) x).neg (lit M 6)) = Pr.of x ∧
    fc_sum M float64One (M.div_rn (M.mul_rn x x).neg float64Two) = Pr.of float64One := by
  have small : |x.val * x.val| < etaMin / 2 := by
    rw [abs_mul, etaMin_half_eq]
    refine lt_of_le_of_lt (mul_le_mul h h (abs_nonneg _) (by positivity)) ?_
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have fq : (M.mul_rn x x).IsFin :=
    (mul_rn_isFin_iff M).2 ⟨hx, hx, by rw [rn_tiny small, abs_zero]; exact omegaMax_nonneg⟩
  have q0 : M.mul_rn x x = float64Zero :=
    eq_of_isFin_val fq isFin_float64Zero (by rw [mul_rn_val M fq, rn_tiny small, val_float64Zero])
  have nz : float64Zero.neg = float64Zero :=
    eq_of_isFin_val (isFin_neg_iff.2 isFin_float64Zero) isFin_float64Zero (by rw [val_neg, val_float64Zero, neg_zero])
  have dz : ∀ d : Float64Val, d.IsFin → d.val ≠ 0 → M.div_rn float64Zero d = float64Zero := fun d fd d0 => by
    have f : (M.div_rn float64Zero d).IsFin := div_fin isFin_float64Zero fd d0 (by
      rw [val_float64Zero, zero_div, abs_zero]; exact omegaMax_nonneg)
    exact eq_of_isFin_val f isFin_float64Zero (by
      rw [div_rn_val M isFin_float64Zero fd f, val_float64Zero, zero_div, rn_zero])
  rw [q0, mul_rn_zero_left M hx, nz, dz _ six.1 (by rw [six.2]; norm_num),
    dz _ isFin_float64Two (by rw [val_float64Two]; norm_num)]
  exact ⟨fc_sum_zero hx, fc_sum_zero isFin_float64One⟩

/-- The powers of a small `x`. -/
private lemma powers {x : ℝ} (h : |x| ≤ 1 / 2 ^ 32) :
    x * x ≤ 1 / 2 ^ 64 ∧ |x ^ 3| ≤ 1 / 2 ^ 64 * |x| ∧ |x| ^ 5 ≤ 1 / 2 ^ 128 * |x| ∧ |x| ^ 4 ≤ 1 / 2 ^ 128 := by
  have x0 := abs_nonneg x
  have a2 : |x| ^ 2 ≤ 1 / 2 ^ 64 := (pow_le_pow_left₀ x0 h 2).trans (by norm_num)
  have a4 : |x| ^ 4 ≤ 1 / 2 ^ 128 := (pow_le_pow_left₀ x0 h 4).trans (by norm_num)
  refine ⟨?_, ?_, ?_, a4⟩
  · rw [← abs_mul_abs_self, ← sq]; exact a2
  · rw [abs_pow, show |x| ^ 3 = |x| ^ 2 * |x| by ring]; exact mul_le_mul_of_nonneg_right a2 x0
  · rw [show |x| ^ 5 = |x| ^ 4 * |x| by ring]; exact mul_le_mul_of_nonneg_right a4 x0

/-- The sine for `2^-600 < |x| < 2^-32`, on numbers. -/
private lemma small_sin {x q w y η : ℝ} (h : |x| ≤ 1 / 2 ^ 32) (η0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 200 * |x|)
    (hq : |q - x * x| ≤ 1 / 2 ^ 53 * |x * x| + η / 2) (hw : |w - q * x| ≤ 1 / 2 ^ 53 * |q * x| + η / 2)
    (hy : |y - -w / 6| ≤ 1 / 2 ^ 53 * |-w / 6| + η / 2) :
    |x + y - Real.sin x| ≤ 64 / 2 ^ 106 * |Real.sin x| := by
  obtain ⟨p2, p3, p5, -⟩ := powers h
  have x0 := abs_nonneg x
  have sl := le_sin (r := x) (h.trans (by norm_num))
  have sb := Real.sin_bound (x := x) (h.trans (by norm_num))
  have c1 : |q * x - x ^ 3| ≤ 1 / 2 ^ 53 * |x ^ 3| + η / 2 := by
    rw [show q * x - x ^ 3 = (q - x * x) * x by ring, abs_mul]
    have a1 := mul_le_mul_of_nonneg_right hq x0
    have a2 : |x * x| * |x| = |x ^ 3| := by rw [← abs_mul]; congr 1; ring
    have a3 := mul_le_mul_of_nonneg_left (h.trans (by norm_num : (1 : ℝ) / 2 ^ 32 ≤ 1)) (by linarith : 0 ≤ η / 2)
    rw [add_mul, mul_assoc, a2] at a1
    linarith
  have c2 := tdiff (q * x) (x ^ 3)
  have c3 := abs_sub_le w (q * x) (x ^ 3)
  have c4 := tdiff w (x ^ 3)
  have c5 : |-w / 6| = |w| / 6 := by rw [abs_div, abs_neg]; norm_num
  rw [c5] at hy
  have c6 : |(w - x ^ 3) / 6| = |w - x ^ 3| / 6 := by rw [abs_div]; norm_num
  have split : x + y - Real.sin x = (y - -w / 6) - (w - x ^ 3) / 6 - (Real.sin x - (x - x ^ 3 / 6)) := by ring
  rw [split]
  have t1 := tsub ((y - -w / 6) - (w - x ^ 3) / 6) (Real.sin x - (x - x ^ 3 / 6))
  have t2 := tsub (y - -w / 6) ((w - x ^ 3) / 6)
  rw [c6] at t2
  linarith

private lemma small_cos {x q y η : ℝ} (h : |x| ≤ 1 / 2 ^ 32) (hη : η ≤ 1 / 2 ^ 200)
    (hq : |q - x * x| ≤ 1 / 2 ^ 53 * |x * x| + η / 2) (hy : |y - -q / 2| ≤ 1 / 2 ^ 53 * |-q / 2| + η / 2) :
    |1 + y - Real.cos x| ≤ 64 / 2 ^ 106 * |Real.cos x| := by
  obtain ⟨p2, -, -, p4⟩ := powers h
  have cl := le_cos (r := x) (h.trans (by norm_num))
  have cb := Real.cos_bound (x := x) (h.trans (by norm_num))
  rw [abs_of_nonneg (mul_self_nonneg x)] at hq
  have c1 := tdiff q (x * x)
  rw [abs_of_nonneg (mul_self_nonneg x)] at c1
  have c5 : |-q / 2| = |q| / 2 := by rw [abs_div, abs_neg]; norm_num
  rw [c5] at hy
  have c6 : |(q - x * x) / 2| = |q - x * x| / 2 := by rw [abs_div]; norm_num
  have split : 1 + y - Real.cos x = (y - -q / 2) - (q - x * x) / 2 - (Real.cos x - (1 - x ^ 2 / 2)) := by ring
  rw [split, abs_of_pos (by linarith : 0 < Real.cos x)]
  have t1 := tsub ((y - -q / 2) - (q - x * x) / 2) (Real.cos x - (1 - x ^ 2 / 2))
  have t2 := tsub (y - -q / 2) ((q - x * x) / 2)
  rw [c6] at t2
  linarith

/-- **The branch `|x| < 2^-32`.** -/
private lemma small_ok {x : Float64Val} (hx : x.IsFin) (h : |x.val| ≤ 1 / 2 ^ 32) :
    Good (fc_sum M x (M.div_rn (M.mul_rn (M.mul_rn x x) x).neg (lit M 6))) (Real.sin x.val) 0 0 ∧
    Good (fc_sum M float64One (M.div_rn (M.mul_rn x x).neg float64Two)) (Real.cos x.val) 0 0 := by
  have x0 := abs_nonneg x.val
  have η0 := etaMin_pos
  have η := eta_small
  by_cases c : |x.val| ≤ (2 : ℝ) ^ (-600 : ℤ)
  · obtain ⟨e1, e2⟩ := tiny_eq (M := M) hx c
    rw [e1, e2]
    refine ⟨⟨Pr.ok_of hx, ?_, abs_nonneg _⟩, ⟨Pr.ok_of isFin_float64One, ?_, abs_nonneg _⟩⟩
    · have c' : |x.val| ≤ 1 / 2 ^ 100 := by
        have a : (2 : ℝ) ^ (-600 : ℤ) ≤ (2 : ℝ) ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have b : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
        rw [b] at a; exact c.trans a
      have sl := le_sin (r := x.val) (h.trans (by norm_num))
      have sb := Real.sin_bound (x := x.val) (h.trans (by norm_num))
      have p5 := (powers h).2.2.1
      have p3 : |x.val ^ 3| ≤ 1 / 2 ^ 200 * |x.val| := by
        rw [abs_pow, show |x.val| ^ 3 = |x.val| ^ 2 * |x.val| by ring]
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ x0 c' 2).trans (by norm_num)) x0
      have p6 : |x.val ^ 3 / 6| = |x.val ^ 3| / 6 := by rw [abs_div]; norm_num
      rw [Pr.val_of, show x.val - Real.sin x.val
        = x.val ^ 3 / 6 - (Real.sin x.val - (x.val - x.val ^ 3 / 6)) by ring]
      have := tsub (x.val ^ 3 / 6) (Real.sin x.val - (x.val - x.val ^ 3 / 6))
      rw [p6] at this
      linarith
    · have cl := le_cos (r := x.val) (h.trans (by norm_num))
      have c' : |x.val| ≤ 1 / 2 ^ 100 := by
        have a : (2 : ℝ) ^ (-600 : ℤ) ≤ (2 : ℝ) ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have b : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
        rw [b] at a; exact c.trans a
      have p : x.val ^ 2 ≤ 1 / 2 ^ 200 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ x0 c' 2).trans (by norm_num)
      have l := Real.one_sub_sq_div_two_le_cos (x := x.val)
      have m := Real.cos_le_one x.val
      rw [Pr.val_of, val_float64One, abs_of_pos (by linarith : 0 < Real.cos x.val), abs_of_nonneg (by linarith)]
      linarith
  · have big' : etaMin ≤ 1 / 2 ^ 200 * |x.val| := by
      have a := (not_le.1 c).le
      have b : etaMin = (2 : ℝ) ^ (-474 : ℤ) * (2 : ℝ) ^ (-600 : ℤ) := by
        unfold etaMin; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have d : (2 : ℝ) ^ (-474 : ℤ) ≤ (2 : ℝ) ^ (-200 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have e : (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 := by norm_num
      rw [e] at d
      rw [b]
      exact mul_le_mul d a (by positivity) (by positivity)
    clear c
    obtain ⟨p2, p3, -, -⟩ := powers h
    have xx := abs_of_nonneg (mul_self_nonneg x.val)
    have fq : (M.mul_rn x x).IsFin := mul_fin hx hx (moderate (by rw [xx]; linarith)).le
    have eq := mul_rn_abs_err M fq
    rw [hu] at eq
    have qs : |(M.mul_rn x x).val| ≤ 1 := by
      have := tdiff (M.mul_rn x x).val (x.val * x.val); rw [xx] at this eq; linarith
    have qx : |(M.mul_rn x x).val * x.val| ≤ 1 := by
      rw [abs_mul]
      have := mul_le_mul qs (h.trans (by norm_num : (1 : ℝ) / 2 ^ 32 ≤ 1)) x0 (by norm_num); linarith
    have fw : (M.mul_rn (M.mul_rn x x) x).IsFin := mul_fin fq hx (moderate (by linarith)).le
    have ew := mul_rn_abs_err M fw
    rw [hu] at ew
    have ws : |(M.mul_rn (M.mul_rn x x) x).val| ≤ 2 := by
      have := tdiff (M.mul_rn (M.mul_rn x x) x).val ((M.mul_rn x x).val * x.val); linarith
    set q := M.mul_rn x x
    set w := M.mul_rn q x
    have d6 : |w.neg.val / (lit M 6).val| ≤ 1 := by
      rw [six.2, val_neg, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
    have fy : (M.div_rn w.neg (lit M 6)).IsFin :=
      div_fin (isFin_neg_iff.2 fw) six.1 (by rw [six.2]; norm_num) (moderate (by linarith)).le
    have ey := div_err (isFin_neg_iff.2 fw) six.1 fy
    have ys := tdiff (M.div_rn w.neg (lit M 6)).val (w.neg.val / (lit M 6).val)
    rw [hu] at ey
    have d2 : |q.neg.val / float64Two.val| ≤ 1 := by
      rw [val_float64Two, val_neg, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have fc : (M.div_rn q.neg float64Two).IsFin :=
      div_fin (isFin_neg_iff.2 fq) isFin_float64Two (by rw [val_float64Two]; norm_num) (moderate (by linarith)).le
    have ec := div_err (isFin_neg_iff.2 fq) isFin_float64Two fc
    have cs := tdiff (M.div_rn q.neg float64Two).val (q.neg.val / float64Two.val)
    rw [hu] at ec
    have x1 : |x.val| ≤ 1 := h.trans (by norm_num)
    have y1 : |(M.div_rn w.neg (lit M 6)).val| ≤ 2 := by linarith
    have c1 : |(M.div_rn q.neg float64Two).val| ≤ 2 := by linarith
    obtain ⟨sok, sv⟩ := fc_sum_ok (M := M) hx fy
      (moderate (by linarith [abs_add_le x.val (M.div_rn w.neg (lit M 6)).val])).le (moderate (by linarith))
    obtain ⟨cok, cv⟩ := fc_sum_ok (M := M) isFin_float64One fc
      (moderate (by
        have := abs_add_le float64One.val (M.div_rn q.neg float64Two).val
        rw [val_float64One] at this ⊢
        rw [abs_one] at this; linarith)).le (moderate (by linarith))
    rw [six.2, val_neg] at ey
    rw [val_float64Two, val_neg] at ec
    refine ⟨⟨sok, ?_, abs_nonneg _⟩, ⟨cok, ?_, abs_nonneg _⟩⟩
    · rw [sv, mul_zero, add_zero]
      exact small_sin h η0.le big' eq ew ey
    · rw [cv, val_float64One, mul_zero, add_zero]
      exact small_cos h η eq ec

/-! ### Sine and cosine of a double are not 0 -/

private lemma rational {x : Float64Val} (hx : x.IsFin) : ∃ q : ℚ, (q : ℝ) = x.val := by
  obtain ⟨m, e, -, -, h⟩ := isFloat64Unbounded_val hx
  exact ⟨(m : ℚ) * (2 : ℚ) ^ e, by rw [h]; push_cast; ring⟩

private lemma sin_ne {x : Float64Val} (hx : x.IsFin) (h : x.val ≠ 0) : Real.sin x.val ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
  obtain ⟨q, hq⟩ := rational hx
  have n0 : (n : ℝ) ≠ 0 := by rintro e; rw [e, zero_mul] at hn; exact h hn.symm
  refine irrational_pi ⟨q / n, ?_⟩
  push_cast
  rw [hq, ← hn]; field_simp

private lemma cos_ne {x : Float64Val} (hx : x.IsFin) : Real.cos x.val ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 h0
  obtain ⟨q, hq⟩ := rational hx
  have n0 : (2 * n + 1 : ℝ) ≠ 0 := by
    have : (2 * n + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  refine irrational_pi ⟨2 * q / (2 * n + 1), ?_⟩
  push_cast
  rw [hq, hn]; field_simp

/-! ### The theorem -/

/-- The error bounds of the theorem from `Good`. -/
private lemma bounds {V : Pr} {f d β : ℝ} (h : Good V f d β) (hd : d = 0 ∨ d = 1 / 2 ^ 131 ∧ β = 1.1 / 2 ^ 62) :
    |V.val - f| ≤ (2 : ℝ) ^ (-100 : ℤ) * |f| + (2 : ℝ) ^ (-130 : ℤ) ∧ |V.val - f| ≤ (2 : ℝ) ^ (-68 : ℤ) * |f| := by
  have e1 : (2 : ℝ) ^ (-100 : ℤ) = 64 / 2 ^ 106 := by norm_num
  have e2 : (2 : ℝ) ^ (-130 : ℤ) = 1 / 2 ^ 130 := by norm_num
  have e3 : (2 : ℝ) ^ (-68 : ℤ) = 1 / 2 ^ 68 := by norm_num
  rw [e1, e2, e3]
  have a := h.err
  have b := h.lo
  have f0 := abs_nonneg f
  rcases hd with rfl | ⟨rfl, rfl⟩ <;> constructor <;> linarith

private lemma sharp {V : Pr} {f β : ℝ} (h : Good V f 0 β) : |V.val - f| ≤ (2 : ℝ) ^ (-100 : ℤ) * |f| := by
  have e1 : (2 : ℝ) ^ (-100 : ℤ) = 64 / 2 ^ 106 := by norm_num
  rw [e1]; have := h.err; linarith

open Classical in
/-- **Theorem SC.** -/
theorem theoremSC (M : ArithModel) : TheoremSC M := by
  intro x hx hs S C h
  suffices H : (∃ d β : ℝ, (d = 0 ∨ d = 1 / 2 ^ 131 ∧ β = 1.1 / 2 ^ 62) ∧ (|x.val| ≤ 785 / 1000 → d = 0) ∧
      Good S (Real.sin x.val) d β ∧ Good C (Real.cos x.val) d β) ∧
      (|x.val| < (2 : ℝ) ^ (-900 : ℤ) → S = Pr.of x ∧ C = Pr.of float64One) by
    obtain ⟨⟨d, β, hd, hd', gs, gc⟩, last⟩ := H
    refine ⟨gs.ok, gc.ok, (bounds gs hd).1, (bounds gc hd).1, (bounds gs hd).2, (bounds gc hd).2, fun hx1 => ?_,
      sin_ne hx, cos_ne hx, last⟩
    obtain rfl := hd' hx1
    exact ⟨sharp gs, sharp gc⟩
  obtain ⟨f32, v32⟩ := fc_pow2_exact (M := M) (n := -32) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) ^ (-32 : ℤ) = 1 / 2 ^ 32 by norm_num] at v32
  have T := lt_iff (isFin_abs_iff.2 hx) f32
  rw [val_abs, v32] at T
  unfold fc_SC at h
  by_cases c : x.abs.lt (fc_pow2 M (-32))
  · rw [if_pos c] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨gs, gc⟩ := small_ok (M := M) hx (T.1 c).le
    exact ⟨⟨0, 0, Or.inl rfl, fun _ => rfl, gs, gc⟩, fun hh => tiny_eq hx
      (hh.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))⟩
  · rw [if_neg c] at h
    have x32 : 1 / 2 ^ 32 ≤ |x.val| := not_lt.1 fun hh => c (T.2 hh)
    have no : ¬ |x.val| < (2 : ℝ) ^ (-900 : ℤ) := by
      have a : (2 : ℝ) ^ (-900 : ℤ) ≤ (2 : ℝ) ^ (-32 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [show (2 : ℝ) ^ (-32 : ℤ) = 1 / 2 ^ 32 by norm_num] at a
      exact not_lt.2 (a.trans x32)
    refine ⟨?_, fun hh => absurd hh no⟩
    clear no
    obtain ⟨n, hn⟩ : ∃ n, n = rint M (M.mul_rn x (dbl M INV_PIO2)) := ⟨_, rfl⟩
    obtain ⟨fn, vn, Ns, near', n0, n1⟩ := turns (M := M) hx hs hn
    change (if feq (rint M (M.mul_rn x (dbl M INV_PIO2))) float64Zero then
        some (fc_SC_series M (toInt (rint M (M.mul_rn x (dbl M INV_PIO2)))) (Pr.of x)) else
        if (reduced M x (rint M (M.mul_rn x (dbl M INV_PIO2)))).h.abs.lt (fc_pow2 M (-61)) then none else
        some (fc_SC_series M (toInt (rint M (M.mul_rn x (dbl M INV_PIO2))))
          (reduced M x (rint M (M.mul_rn x (dbl M INV_PIO2)))))) = some (S, C) at h
    rw [← hn] at h
    clear hn
    by_cases z : feq n float64Zero
    · rw [if_pos z, Option.some.injEq] at h
      have N0 : toInt n = 0 := by
        have := (feq_zero_iff.1 z).2
        rw [vn] at this; exact_mod_cast this
      rw [N0] at h near'
      have e : x.val - ((0 : ℤ) : ℝ) * (Real.pi / 2) = x.val := by simp
      rw [e] at near'
      have g := turned (M := M) (r := Pr.of x) (x := x.val) (d := 0) (β := 0) (N := 0) (Pr.ok_of hx) le_rfl
        (by rw [Pr.val_of]; exact le_trans (by norm_num) x32) (by rw [Pr.val_of]; linarith)
        (by rw [Pr.val_of, e, sub_self, abs_zero]; positivity) (abs_nonneg _) (abs_nonneg _)
      rw [h] at g
      exact ⟨0, 0, Or.inl rfl, fun _ => rfl, g.1, g.2⟩
    · rw [if_neg z] at h
      have N0 : toInt n ≠ 0 := fun e => z (feq_zero_iff.2 ⟨fn, by rw [vn, e, Int.cast_zero]⟩)
      obtain ⟨rok, rerr⟩ := reduce_ok (M := M) hx fn vn Ns (n1 N0) near'
      set r := reduced M x n
      by_cases t : r.h.abs.lt (fc_pow2 M (-61))
      · rw [if_pos t] at h; exact absurd h (by simp)
      · rw [if_neg t, Option.some.injEq] at h
        obtain ⟨f61, v61⟩ := fc_pow2_exact (M := M) (n := -61) (by norm_num) (by norm_num)
        rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num] at v61
        have T' := lt_iff (isFin_abs_iff.2 rok.fh) f61
        rw [val_abs, v61] at T'
        have rh : 1 / 2 ^ 61 ≤ |r.h.val| := not_lt.1 fun hh => t (T'.2 hh)
        have rl := Pr.abs_h_le_val rok.small
        have rs := tdiff r.val (x.val - toInt n * (Real.pi / 2))
        have hi : |r.val| ≤ 0.7856 := by linarith
        have b1 : 1.1 / 2 ^ 62 ≤ |Real.sin (x.val - toInt n * (Real.pi / 2))| := by
          have a1 := le_sin hi
          have a2 := Real.abs_sin_sub_sin_le r.val (x.val - toInt n * (Real.pi / 2))
          have a3 := tdiff (Real.sin r.val) (Real.sin (x.val - toInt n * (Real.pi / 2)))
          linarith
        have b2 : 1.1 / 2 ^ 62 ≤ |Real.cos (x.val - toInt n * (Real.pi / 2))| := by
          have a1 := le_cos (r := x.val - toInt n * (Real.pi / 2)) (by linarith)
          exact le_trans (le_trans (by norm_num) a1) (le_abs_self _)
        have g := turned (M := M) (r := r) (x := x.val) (d := 1 / 2 ^ 131) rok (by positivity) (by linarith) hi rerr b1 b2
        rw [h] at g
        exact ⟨1 / 2 ^ 131, 1.1 / 2 ^ 62, Or.inr ⟨rfl, rfl⟩, fun hh => absurd (n0 hh) N0, g.1, g.2⟩

end Common.FunctionCheck

#print axioms Common.FunctionCheck.pio2_near
#print axioms Common.FunctionCheck.theoremSC
