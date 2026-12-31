import Mathlib
import NSOrbit.Statements.Rnd3bA
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd250Main

open scoped BigOperators Classical
open Polynomial NSOrbit.Rnd3a NSOrbit.Rnd3b NSOrbit.Rnd3bA

namespace NSOrbit.Rnd251Main

private lemma u_eq_zpow : u = (2 : ℝ) ^ (-53 : ℤ) := rfl

private lemma u_pos : (0 : ℝ) < u := by
  unfold u; exact zpow_pos (by norm_num) _

private lemma u_le : u ≤ 1.12 / 10 ^ 16 := by
  rw [u_eq_zpow]; norm_num

private lemma etaMin_half_le_u_mul : etaMin / 2 ≤ u * (1 / 10 ^ 10) := by
  unfold etaMin u
  have h1 : (2 : ℝ) ^ (-1074 : ℤ) / 2 = (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (-1022 : ℤ) := by
    rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-40 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  have h3 : (2 : ℝ) ^ (-40 : ℤ) ≤ (1 : ℝ) / 10 ^ 10 := by norm_num
  rw [h1]
  exact mul_le_mul_of_nonneg_left (le_trans h2 h3) (zpow_pos (by norm_num) _).le

private lemma rn_err_le (M : ArithModel) (z : ℝ) :
    |M.rn z - z| ≤ u * (|z| + 1 / 10 ^ 10) := by
  have h := (rnd_01 M).2.2.2.1 z |>.2
  have hmax : max (u * |z|) (etaMin / 2) ≤ u * |z| + etaMin / 2 :=
    max_le (le_add_of_nonneg_right (by unfold etaMin; positivity))
      (le_add_of_nonneg_left (mul_nonneg u_pos.le (abs_nonneg z)))
  linarith [etaMin_half_le_u_mul]

private lemma rn_err_normal (M : ArithModel) {z : ℝ} (hz : (2 : ℝ) ^ (-1022 : ℤ) ≤ |z|) :
    |M.rn z - z| ≤ u * |z| :=
  ((rnd_01 M).2.2.2.1 z).1 (Or.inl hz)

private lemma omegaMax_ge : (10000 : ℝ) ≤ omegaMax := by
  unfold omegaMax
  have h1 : (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) =
      (2 : ℝ) ^ (971 : ℤ) * ((2 : ℝ) ^ (53 : ℤ) - 1) := by
    rw [mul_sub, mul_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (971 : ℤ) :=
    one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  have h3 : (10000 : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by norm_num
  rw [h1]
  exact le_trans h3 (le_mul_of_one_le_left (by norm_num) h2)

private lemma isFloat64_nat (n : ℕ) (hn : n ≤ 1000) : IsFloat64 (n : ℝ) := by
  refine ⟨⟨(n : ℤ), 0, ?_, by norm_num, by simp⟩, ?_⟩
  · rw [abs_of_nonneg (Int.natCast_nonneg n)]
    have hn' : (n : ℤ) ≤ 1000 := by exact_mod_cast hn
    omega
  · rw [abs_of_nonneg (Nat.cast_nonneg n)]
    have hn' : (n : ℝ) ≤ 10000 := by exact_mod_cast (le_trans hn (by omega : 1000 ≤ 10000))
    exact le_trans hn' omegaMax_ge

private lemma toFloat_nat (M : ArithModel) (n : ℕ) (hn : n ≤ 1000) :
    toFloat M (n : ℝ) = .finite (n : ℝ) (isFloat64_nat n hn) := by
  have hF := isFloat64_nat n hn
  have hrn : M.rn (n : ℝ) = (n : ℝ) := (rnd_01 M).1.2.2.1 (n : ℝ) hF.1
  unfold toFloat roundRNVal
  have hle : |M.rn (n : ℝ)| ≤ omegaMax := by rw [hrn]; exact hF.2
  rw [dif_pos hle]; congr 1

private lemma toFloat_fin_of_abs_le (M : ArithModel) {z : ℝ} (hz : |z| ≤ 5000) :
    (toFloat M z).IsFin ∧ (toFloat M z).val = M.rn z := by
  have herr := rn_err_le M z
  have hle : |M.rn z| ≤ omegaMax := by
    have htri : |M.rn z| ≤ |z| + |M.rn z - z| := by
      calc |M.rn z| = |z + (M.rn z - z)| := by ring_nf
        _ ≤ |z| + |M.rn z - z| := abs_add_le _ _
    have hu := u_le
    have hup := u_pos
    have hznn : 0 ≤ |z| := abs_nonneg z
    have h1 : u * (|z| + 1 / 10 ^ 10) ≤ (1.12 / 10 ^ 16) * (5000 + 1 / 10 ^ 10) :=
      mul_le_mul hu (by linarith) (by positivity) (by norm_num)
    linarith [omegaMax_ge]
  unfold toFloat roundRNVal
  rw [dif_pos hle]
  exact ⟨trivial, rfl⟩

private lemma mul_rn_fin_val (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hbd : |a.val * b.val| ≤ 5000) :
    (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  cases a with
  | finite av ah =>
    cases b with
    | finite bv bh =>
      rw [M.mul_rn_eq]; exact toFloat_fin_of_abs_le M hbd
    | posInf | negInf | nan => cases hb
  | posInf | negInf | nan => cases ha

private lemma sub_rn_fin_val (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hbd : |a.val - b.val| ≤ 5000) :
    (M.sub_rn a b).IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  cases a with
  | finite av ah =>
    cases b with
    | finite bv bh =>
      rw [M.sub_rn_eq]
      change (toFloat M (av + -bv)).IsFin ∧ (toFloat M (av + -bv)).val = M.rn (av - bv)
      rw [show av + -bv = av - bv by ring]
      exact toFloat_fin_of_abs_le M hbd
    | posInf | negInf | nan => cases hb
  | posInf | negInf | nan => cases ha

private lemma div_rn_fin_val (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0) (hbd : |a.val / b.val| ≤ 5000) :
    (M.div_rn a b).IsFin ∧ (M.div_rn a b).val = M.rn (a.val / b.val) := by
  cases a with
  | finite av ah =>
    cases b with
    | finite bv bh =>
      rw [M.div_rn_fin av ah bv bh hb0]
      exact toFloat_fin_of_abs_le M hbd
    | posInf | negInf | nan => cases hb
  | posInf | negInf | nan => cases ha

private lemma isFloat64_two_mul {x : ℝ} (hx : IsFloat64 x) (hbd : |x| ≤ 2) :
    IsFloat64 (2 * x) := by
  rcases hx.1 with ⟨m, e, hm, he, rfl⟩
  refine ⟨⟨m, e + 1, hm, by omega, ?_⟩, ?_⟩
  · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [omegaMax_ge]

private lemma mul_rn_two_exact (M : ArithModel) {x : Float64Val}
    (hx : x.IsFin) (hbd : |x.val| ≤ 2) :
    (M.mul_rn float64Two x).IsFin ∧ (M.mul_rn float64Two x).val = 2 * x.val := by
  cases x with
  | finite xv xh =>
    have h2x := isFloat64_two_mul xh hbd
    have hmul := mul_rn_fin_val M (a := float64Two) (b := .finite xv xh) trivial trivial
      (by simp only [float64Two, Float64Val.val] at hbd ⊢
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    refine ⟨hmul.1, ?_⟩
    rw [hmul.2]
    change M.rn (2 * xv) = 2 * xv
    exact (rnd_01 M).1.2.2.1 (2 * xv) h2x.1
  | posInf | negInf | nan => cases hx

private lemma poly_eval_growth {k : ℕ} {y : ℝ} (hy : 0 ≤ y) (hk : k ≤ 100)
    (p : ℝ[X]) (hdeg : p.natDegree ≤ k) (A : ℝ) (hA : 0 ≤ A)
    (hbd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ A) :
    ∀ x : ℝ, |x| ≤ 1 + y → |p.eval x| ≤ chebGrowthC 100 y * A := by
  intro x hx
  let c : Fin 101 → ℂ := fun j => (p.coeff j.val : ℂ)
  have heval : ∀ t : ℝ, (∑ j : Fin 101, ((t : ℂ) ^ j.val) • c j) = ((p.eval t : ℝ) : ℂ) := by
    intro t
    have hdeg100 : p.natDegree < 101 := by omega
    have hev : p.eval t = ∑ i ∈ Finset.range 101, p.coeff i * t ^ i :=
      Polynomial.eval_eq_sum_range' hdeg100 t
    rw [hev, Complex.ofReal_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((p.coeff i * t ^ i : ℝ) : ℂ)) 101]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [c, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
  have h1 := (rnd_250.1 100 y hy ℂ c A hA (fun t ht => by
    dsimp only; rw [heval t, Complex.norm_real, Real.norm_eq_abs]; exact hbd t ht)).1 x hx
  dsimp only at h1
  rw [heval x, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1

private lemma chebGrowthC_le_121 {y : ℝ} (_hy0 : 0 ≤ y) (hy : y ≤ 2 / 10 ^ 5) :
    chebGrowthC 100 y ≤ 1.21 := by
  have h1 : chebGrowthC 100 y ≤ chebGrowthC 100 (2 / 10 ^ 5) := by
    unfold chebGrowthC
    have hs : Real.sqrt (2 * y) ≤ Real.sqrt (2 * (2 / 10 ^ 5)) :=
      Real.sqrt_le_sqrt (by linarith)
    have harg : (100 : ℝ) * Real.sqrt (2 * y) ≤ (100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    have hnn : 0 ≤ (100 : ℝ) * Real.sqrt (2 * y) := by positivity
    rw [Real.cosh_eq, Real.cosh_eq]
    have hexp_mono : Real.exp ((100 : ℝ) * Real.sqrt (2 * y)) ≤
        Real.exp ((100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5))) := Real.exp_le_exp.mpr harg

    have hsub : Real.exp ((100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5))) +
        Real.exp (-((100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5)))) -
        (Real.exp ((100 : ℝ) * Real.sqrt (2 * y)) + Real.exp (-((100 : ℝ) * Real.sqrt (2 * y)))) =
        (Real.exp ((100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5))) - Real.exp ((100 : ℝ) * Real.sqrt (2 * y))) *
        (1 - Real.exp (-((100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5)) + (100 : ℝ) * Real.sqrt (2 * y)))) := by
      rw [mul_sub, mul_one, sub_mul, ← Real.exp_add, ← Real.exp_add]
      have ha : (100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5)) +
          -((100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5)) + (100 : ℝ) * Real.sqrt (2 * y)) =
          -((100 : ℝ) * Real.sqrt (2 * y)) := by ring
      have hb : (100 : ℝ) * Real.sqrt (2 * y) +
          -((100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5)) + (100 : ℝ) * Real.sqrt (2 * y)) =
          -((100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5))) := by ring
      rw [ha, hb]; ring
    have hprod_nn : 0 ≤ (Real.exp ((100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5))) -
        Real.exp ((100 : ℝ) * Real.sqrt (2 * y))) *
        (1 - Real.exp (-((100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5)) + (100 : ℝ) * Real.sqrt (2 * y)))) := by
      apply mul_nonneg (sub_nonneg.mpr hexp_mono)
      have : Real.exp (-((100 : ℝ) * Real.sqrt (2 * (2 / 10 ^ 5)) + (100 : ℝ) * Real.sqrt (2 * y))) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      linarith
    linarith
  exact le_trans h1 rnd_250.2.2.2

private lemma one_le_chebGrowthC (k : ℕ) (y : ℝ) : 1 ≤ chebGrowthC k y :=
  Real.one_le_cosh _

private lemma abs_T_le_one (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t| ≤ 1 := by
  have hcos : Real.cos (Real.arccos t) = t := Real.cos_arccos ht.1 ht.2
  rw [← hcos]
  have hT := Polynomial.Chebyshev.T_real_cos (Real.arccos t) (k : ℤ)
  rw [hT]
  exact Real.abs_cos_le_one _

private lemma T_natDegree_le (k : ℕ) : (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have hrec : Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
          2 * X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ (m : ℤ) := by
        simp [Nat.cast_add, Polynomial.Chebyshev.T_add_two]
      rw [hrec]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans (ih m (by omega)) (by omega)))
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      have h2X : (2 * (X : ℝ[X])).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_mul_le) ?_
        have : (2 : ℝ[X]).natDegree = 0 := by
          rw [show (2 : ℝ[X]) = C 2 from (map_ofNat C 2).symm]; exact Polynomial.natDegree_C 2
        rw [this, Polynomial.natDegree_X]
      have := ih (m + 1) (by omega)
      omega

private lemma abs_T_growth {k : ℕ} {y : ℝ} (hy : 0 ≤ y) (hk : k ≤ 100)
    {x : ℝ} (hx : |x| ≤ 1 + y) :
    |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval x| ≤ chebGrowthC 100 y := by
  simpa using poly_eval_growth hy hk _ (T_natDegree_le k) 1 (by norm_num)
    (fun _ ht => abs_T_le_one k ht) x hx

private lemma abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) :
    |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [show ((n : ℝ) + 1) * θ = (n : ℝ) * θ + θ by ring, Real.sin_add]
    calc |Real.sin ((n : ℝ) * θ) * Real.cos θ + Real.cos ((n : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((n : ℝ) * θ) * Real.cos θ| + |Real.cos ((n : ℝ) * θ) * Real.sin θ| :=
          abs_add_le _ _
      _ = |Real.sin ((n : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((n : ℝ) * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((n : ℝ) * θ)| * 1 + 1 * |Real.sin θ| :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ ≤ (n : ℝ) * |Real.sin θ| + |Real.sin θ| := by linarith
      _ = ((n : ℝ) + 1) * |Real.sin θ| := by ring

private lemma abs_U_le_succ (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval t| ≤ (n + 1 : ℝ) := by
  by_cases h1 : t = 1
  · subst h1
    suffices ∀ m : ℕ, (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval 1 = (m + 1 : ℝ) by
      rw [this n, abs_of_nonneg (by positivity)]
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m with
      | 0 => simp
      | 1 => norm_num
      | k + 2 =>
        have hrec : Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ) =
            2 * X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.U ℝ (k : ℤ) := by
          simp [Nat.cast_add, Polynomial.Chebyshev.U_add_two]
        rw [hrec]; simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
        rw [ih (k + 1) (by omega), ih k (by omega)]; push_cast; ring
  · by_cases hm1 : t = -1
    · subst hm1
      suffices ∀ m : ℕ, (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (-1) = (-1 : ℝ) ^ m * (m + 1 : ℝ) by
        rw [this n, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        match m with
        | 0 => simp
        | 1 => norm_num
        | k + 2 =>
          have hrec : Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ) =
              2 * X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.U ℝ (k : ℤ) := by
            simp [Nat.cast_add, Polynomial.Chebyshev.U_add_two]
          rw [hrec]; simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
          rw [ih (k + 1) (by omega), ih k (by omega)]; push_cast; ring
    · set θ := Real.arccos t
      have hcos : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
      have hsin_pos : 0 < Real.sin θ := by
        rw [Real.sin_arccos]
        apply Real.sqrt_pos.mpr
        have hlt1 : -1 < t := lt_of_le_of_ne ht.1 (Ne.symm hm1)
        have hlt2 : t < 1 := lt_of_le_of_ne ht.2 h1
        nlinarith
      have hU : (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval t * Real.sin θ =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
        rw [← hcos, show ((n + 1 : ℕ) : ℝ) = ((n : ℤ) + 1 : ℝ) by push_cast; rfl]
        exact Polynomial.Chebyshev.U_real_cos θ (n : ℤ)
      have habs : |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval t| * Real.sin θ ≤
          ((n + 1 : ℕ) : ℝ) * Real.sin θ := by
        calc |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval t| * Real.sin θ
            = |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval t * Real.sin θ| := by
              rw [abs_mul, abs_of_pos hsin_pos]
          _ = |Real.sin (((n + 1 : ℕ) : ℝ) * θ)| := by rw [hU]
          _ ≤ ((n + 1 : ℕ) : ℝ) * |Real.sin θ| := abs_sin_nat_mul_le (n + 1) θ
          _ = ((n + 1 : ℕ) : ℝ) * Real.sin θ := by rw [abs_of_pos hsin_pos]
      push_cast at habs
      exact le_of_mul_le_mul_right habs hsin_pos

private lemma U_natDegree_le (n : ℕ) : (Polynomial.Chebyshev.U ℝ (n : ℤ)).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 =>
      have : (Polynomial.Chebyshev.U ℝ 1).natDegree ≤ (2 * (X : ℝ[X])).natDegree := by simp
      refine le_trans this ?_
      refine le_trans Polynomial.natDegree_mul_le ?_
      have h2 : (2 : ℝ[X]).natDegree = 0 := by
        rw [show (2 : ℝ[X]) = C 2 from (map_ofNat C 2).symm]; exact Polynomial.natDegree_C 2
      rw [h2, Polynomial.natDegree_X]
    | m + 2 =>
      have hrec : Polynomial.Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) =
          2 * X * Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.U ℝ (m : ℤ) := by
        simp [Nat.cast_add, Polynomial.Chebyshev.U_add_two]
      rw [hrec]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans (ih m (by omega)) (by omega)))
      refine le_trans Polynomial.natDegree_mul_le ?_
      have h2X : (2 * (X : ℝ[X])).natDegree ≤ 1 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        have h2 : (2 : ℝ[X]).natDegree = 0 := by
          rw [show (2 : ℝ[X]) = C 2 from (map_ofNat C 2).symm]; exact Polynomial.natDegree_C 2
        rw [h2, Polynomial.natDegree_X]
      have := ih (m + 1) (by omega)
      omega

private lemma abs_U_growth {n : ℕ} {y : ℝ} (hy : 0 ≤ y) (hn : n ≤ 100)
    {x : ℝ} (hx : |x| ≤ 1 + y) :
    |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| ≤ (n + 1 : ℝ) * chebGrowthC 100 y := by
  have := poly_eval_growth hy hn _ (U_natDegree_le n) (n + 1 : ℝ) (by positivity)
    (fun _ ht => abs_U_le_succ n ht) x hx
  linarith

private lemma sum_Ico_one_sub (k : ℕ) :
    2 * ∑ j ∈ Finset.Ico 1 k, (k - j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hshift : ∑ j ∈ Finset.Ico 1 (m + 1), ((m + 2 : ℕ) - j : ℝ) =
          (∑ j ∈ Finset.Ico 1 (m + 1), ((m + 1 : ℕ) - j : ℝ)) + (m : ℝ) := by
        have hcard : (Finset.Ico 1 (m + 1)).card = m := by simp
        calc ∑ j ∈ Finset.Ico 1 (m + 1), ((m + 2 : ℕ) - j : ℝ)
            = ∑ j ∈ Finset.Ico 1 (m + 1), (((m + 1 : ℕ) - j : ℝ) + 1) := by
              refine Finset.sum_congr rfl fun j _ => by push_cast; ring
          _ = (∑ j ∈ Finset.Ico 1 (m + 1), ((m + 1 : ℕ) - j : ℝ)) +
              (Finset.Ico 1 (m + 1)).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = _ := by rw [hcard]
      rw [hshift]
      push_cast at ih ⊢
      linarith

private lemma chebyshev_bound (M : ArithModel) (x' : Float64Val) (y : ℝ)
    (hx' : x'.IsFin) (hy0 : 0 ≤ y) (hy : y ≤ 2 / 10 ^ 5) (hxb : |x'.val| ≤ 1 + y) :
    ∀ k : ℕ, k ≤ 100 →
      (chebyshevValues M x' k).IsFin ∧
      |(chebyshevValues M x' k).val - (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval x'.val| ≤
        1.52 * (chebGrowthC 100 y) ^ 2 * u * (k : ℝ) ^ 2 := by
  set x := x'.val
  set C := chebGrowthC 100 y
  have hC1 : 1 ≤ C := one_le_chebGrowthC 100 y
  have hC121 : C ≤ 1.21 := chebGrowthC_le_121 hy0 hy
  have hx10 : |x| ≤ 1 + 2 / 10 ^ 5 := le_trans hxb (by linarith)
  have hu := u_le
  have hup := u_pos

  let stepErr : ℕ → ℝ := fun j =>
    (chebyshevValues M x' (j + 1)).val -
      (2 * x * (chebyshevValues M x' j).val - (chebyshevValues M x' (j - 1)).val)
  have h2x := mul_rn_two_exact M hx' (by linarith)
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      simp only [chebyshevValues, float64One, Float64Val.IsFin, Float64Val.val,
        Nat.cast_zero, Polynomial.Chebyshev.T_zero, eval_one, sub_self, abs_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact ⟨trivial, le_rfl⟩
    | 1 =>
      simp only [chebyshevValues, Nat.cast_one, Polynomial.Chebyshev.T_one, eval_X,
        one_pow, mul_one]
      exact ⟨hx', by rw [sub_self, abs_zero]; exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C)) hup.le⟩
    | m + 2 =>

      have hprev : ∀ j ≤ m + 1, (chebyshevValues M x' j).IsFin ∧
          |(chebyshevValues M x' j).val - (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x| ≤
            1.52 * C ^ 2 * u * (j : ℝ) ^ 2 :=
        fun j hj => ih j (by omega) (by omega)

      have hTval_bd : ∀ j ≤ m + 1, |(chebyshevValues M x' j).val| ≤ 1.0001 * C := by
        intro j hj
        have h1 := (hprev j hj).2
        have h2 := abs_T_growth hy0 (by omega : j ≤ 100) hxb
        have hjr : (j : ℝ) ≤ 100 := by exact_mod_cast (show j ≤ 100 by omega)
        have herr_sm : 1.52 * C ^ 2 * u * (j : ℝ) ^ 2 ≤ 0.0001 * C := by
          have hj2 : (j : ℝ) ^ 2 ≤ 10000 := by nlinarith
          have hC2 : C ^ 2 ≤ 1.21 * C := by nlinarith
          calc 1.52 * C ^ 2 * u * (j : ℝ) ^ 2
              ≤ 1.52 * (1.21 * C) * u * 10000 := by
                have h1 : 1.52 * C ^ 2 * u ≤ 1.52 * (1.21 * C) * u :=
                  mul_le_mul_of_nonneg_right (by linarith) hup.le
                exact mul_le_mul h1 hj2 (sq_nonneg _) (by positivity)
            _ = (15200 * 1.21 * C) * u := by ring
            _ ≤ (15200 * 1.21 * C) * (1.12 / 10 ^ 16) :=
                mul_le_mul_of_nonneg_left hu (by positivity)
            _ ≤ 0.0001 * C := by linarith
        have htri : |(chebyshevValues M x' j).val| ≤
            |(Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x| +
            |(chebyshevValues M x' j).val - (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x| := by
          calc |(chebyshevValues M x' j).val|
              = |(Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x +
                  ((chebyshevValues M x' j).val - (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        linarith
      have hp_bd : |(M.mul_rn float64Two x').val * (chebyshevValues M x' (m + 1)).val| ≤ 5000 := by
        rw [h2x.2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        change 2 * |x| * |(chebyshevValues M x' (m + 1)).val| ≤ 5000
        have hm := mul_le_mul (show 2 * |x| ≤ 2 * (1 + 2 / 10 ^ 5) by linarith)
          (hTval_bd (m + 1) (by omega)) (abs_nonneg _) (by norm_num)
        linarith
      have hp := mul_rn_fin_val M h2x.1 (hprev (m + 1) (by omega)).1 hp_bd
      have hp_err : |(M.mul_rn (M.mul_rn float64Two x') (chebyshevValues M x' (m + 1))).val -
          2 * x * (chebyshevValues M x' (m + 1)).val| ≤ u * (2.0003 * C + 1 / 10 ^ 10) := by
        rw [hp.2, h2x.2]
        have h := rn_err_le M (2 * x * (chebyshevValues M x' (m + 1)).val)
        have harg : |2 * x * (chebyshevValues M x' (m + 1)).val| ≤ 2.0003 * C := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hm := mul_le_mul (show 2 * |x| ≤ 2 * (1 + 2 / 10 ^ 5) by linarith)
            (hTval_bd (m + 1) (by omega)) (abs_nonneg _) (by norm_num)
          linarith
        exact le_trans h (mul_le_mul_of_nonneg_left (by linarith) hup.le)
      have hs_bd : |(M.mul_rn (M.mul_rn float64Two x') (chebyshevValues M x' (m + 1))).val -
          (chebyshevValues M x' m).val| ≤ 5000 := by
        have htri : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
        have ha : |(M.mul_rn (M.mul_rn float64Two x') (chebyshevValues M x' (m + 1))).val| ≤ 10 := by
          have ht2 : |(M.mul_rn (M.mul_rn float64Two x') (chebyshevValues M x' (m + 1))).val| ≤
              |2 * x * (chebyshevValues M x' (m + 1)).val| +
              |(M.mul_rn (M.mul_rn float64Two x') (chebyshevValues M x' (m + 1))).val -
                2 * x * (chebyshevValues M x' (m + 1)).val| := by
            calc _ = |2 * x * (chebyshevValues M x' (m + 1)).val +
                  ((M.mul_rn (M.mul_rn float64Two x') (chebyshevValues M x' (m + 1))).val -
                    2 * x * (chebyshevValues M x' (m + 1)).val)| := by ring_nf
              _ ≤ _ := abs_add_le _ _
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht2
          have hm := mul_le_mul (show 2 * |x| ≤ 2 * (1 + 2 / 10 ^ 5) by linarith)
            (hTval_bd (m + 1) (by omega)) (abs_nonneg _) (by norm_num)
          have hpe : u * (2.0003 * C + 1 / 10 ^ 10) ≤ (1.12 / 10 ^ 16) * (2.0003 * 1.21 + 1 / 10 ^ 10) :=
            mul_le_mul hu (by linarith) (by positivity) (by norm_num)
          linarith
        have hb := hTval_bd m (by omega)
        linarith [htri (M.mul_rn (M.mul_rn float64Two x') (chebyshevValues M x' (m + 1))).val
          (chebyshevValues M x' m).val]
      have hfin := sub_rn_fin_val M hp.1 (hprev m (by omega)).1 hs_bd
      refine ⟨hfin.1, ?_⟩

      have hstep_bd : ∀ j, 1 ≤ j → j ≤ m + 1 → |stepErr j| ≤ 3.004 * C * u := by
        intro j hj1 hjm
        have hT1 := hTval_bd j (by omega)
        have hT0 := hTval_bd (j - 1) (by omega)
        have hTj_err := (hprev j (by omega)).2
        have hTjm_err := (hprev (j - 1) (by omega)).2
        have hTnext : |(Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ)).eval x| ≤ C :=
          abs_T_growth hy0 (by omega : j + 1 ≤ 100) hxb
        have hTrec : (Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ)).eval x =
            2 * x * (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x -
            (Polynomial.Chebyshev.T ℝ ((j - 1 : ℕ) : ℤ)).eval x := by
          obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
          have : Polynomial.Chebyshev.T ℝ ((r + 2 : ℕ) : ℤ) =
              2 * X * Polynomial.Chebyshev.T ℝ ((r + 1 : ℕ) : ℤ) -
              Polynomial.Chebyshev.T ℝ (r : ℤ) := by
            simp [Nat.cast_add, Polynomial.Chebyshev.T_add_two]
          rw [this]; simp
        have harg_bd : |2 * x * (chebyshevValues M x' j).val| ≤ 2.0003 * C := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hm := mul_le_mul (show 2 * |x| ≤ 2 * (1 + 2 / 10 ^ 5) by linarith)
            hT1 (abs_nonneg _) (by norm_num)
          linarith
        have hjp_bd : |(M.mul_rn float64Two x').val * (chebyshevValues M x' j).val| ≤ 5000 := by
          rw [h2x.2]; linarith
        have hjp := mul_rn_fin_val M h2x.1 (hprev j (by omega)).1 hjp_bd
        have hjp_err : |(M.mul_rn (M.mul_rn float64Two x') (chebyshevValues M x' j)).val -
            2 * x * (chebyshevValues M x' j).val| ≤ u * (2.0003 * C + 1 / 10 ^ 10) := by
          rw [hjp.2, h2x.2]
          exact le_trans (rn_err_le M (2 * x * (chebyshevValues M x' j).val))
            (mul_le_mul_of_nonneg_left (by linarith) hup.le)
        have hdiff_bd : |(M.mul_rn (M.mul_rn float64Two x') (chebyshevValues M x' j)).val -
            (chebyshevValues M x' (j - 1)).val| ≤ 1.0001 * C := by
          set pj := (M.mul_rn (M.mul_rn float64Two x') (chebyshevValues M x' j)).val
          have hdecomp : pj - (chebyshevValues M x' (j - 1)).val =
              (Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ)).eval x +
              (pj - 2 * x * (chebyshevValues M x' j).val) +
              2 * x * ((chebyshevValues M x' j).val - (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x) -
              ((chebyshevValues M x' (j - 1)).val - (Polynomial.Chebyshev.T ℝ ((j - 1 : ℕ) : ℤ)).eval x) := by
            rw [hTrec]; ring
          have herr_C : ∀ q : ℕ, q ≤ 100 → 1.52 * C ^ 2 * u * (q : ℝ) ^ 2 ≤ 0.000003 * C := by
            intro q hq
            have hqr : (q : ℝ) ≤ 100 := by exact_mod_cast hq
            have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
            have hq2 : (q : ℝ) ^ 2 ≤ 10000 := by nlinarith only [hqr, hq_nn]
            have hC2 : C ^ 2 ≤ 1.21 * C := by nlinarith only [hC1, hC121]
            have ha : 1.52 * C ^ 2 * u ≤ 1.52 * (1.21 * C) * u :=
              mul_le_mul_of_nonneg_right (by linarith only [hC2]) hup.le
            have hb : 1.52 * C ^ 2 * u * (q : ℝ) ^ 2 ≤ (15200 * 1.21 * C) * u := by
              have := mul_le_mul ha hq2 (sq_nonneg (q : ℝ))
                (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hC1])) hup.le)
              linarith only [this]
            have hc := mul_le_mul_of_nonneg_left hu (by linarith only [hC1] : 0 ≤ 15200 * 1.21 * C)
            linarith only [hb, hc, hC1]
          have hbd_e1 : |2 * x * ((chebyshevValues M x' j).val -
              (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x)| ≤ 0.00001 * C := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h2 := mul_le_mul (show 2 * |x| ≤ 2 * (1 + 2 / 10 ^ 5) by linarith only [hx10])
              (le_trans hTj_err (herr_C j (by omega))) (abs_nonneg _) (by norm_num)
            linarith only [h2, hC1]
          have hbd_e0 : |(chebyshevValues M x' (j - 1)).val -
              (Polynomial.Chebyshev.T ℝ ((j - 1 : ℕ) : ℤ)).eval x| ≤ 0.00001 * C := by
            linarith only [hTjm_err, herr_C (j - 1) (by omega), hC1]
          have hbd_pe : |pj - 2 * x * (chebyshevValues M x' j).val| ≤ 0.00001 * C := by
            have h1 := mul_le_mul hu (show 2.0003 * C + 1 / 10 ^ 10 ≤ 2.0003 * 1.21 + 1 / 10 ^ 10 by linarith only [hC121])
              (by linarith only [hC1] : 0 ≤ 2.0003 * C + 1 / 10 ^ 10) (by norm_num)
            linarith only [hjp_err, h1, hC1]
          rw [hdecomp]
          calc |(Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ)).eval x +
                  (pj - 2 * x * (chebyshevValues M x' j).val) +
                  2 * x * ((chebyshevValues M x' j).val - (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x) -
                  ((chebyshevValues M x' (j - 1)).val - (Polynomial.Chebyshev.T ℝ ((j - 1 : ℕ) : ℤ)).eval x)|
              ≤ |(Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ)).eval x +
                  (pj - 2 * x * (chebyshevValues M x' j).val) +
                  2 * x * ((chebyshevValues M x' j).val - (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x)| +
                |(chebyshevValues M x' (j - 1)).val - (Polynomial.Chebyshev.T ℝ ((j - 1 : ℕ) : ℤ)).eval x| :=
                abs_sub _ _
            _ ≤ |(Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ)).eval x| +
                |pj - 2 * x * (chebyshevValues M x' j).val| +
                |2 * x * ((chebyshevValues M x' j).val - (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x)| +
                |(chebyshevValues M x' (j - 1)).val - (Polynomial.Chebyshev.T ℝ ((j - 1 : ℕ) : ℤ)).eval x| := by
                have := abs_add_le
                  ((Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ)).eval x +
                    (pj - 2 * x * (chebyshevValues M x' j).val))
                  (2 * x * ((chebyshevValues M x' j).val - (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x))
                have := abs_add_le ((Polynomial.Chebyshev.T ℝ ((j + 1 : ℕ) : ℤ)).eval x)
                  (pj - 2 * x * (chebyshevValues M x' j).val)
                linarith
            _ ≤ 1.0001 * C := by linarith
        have hcheb_eq : chebyshevValues M x' (j + 1) =
            M.sub_rn (M.mul_rn (M.mul_rn float64Two x') (chebyshevValues M x' j))
              (chebyshevValues M x' (j - 1)) := by
          obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
          rfl
        have hjs := sub_rn_fin_val M hjp.1 (hprev (j - 1) (by omega)).1 (by linarith only [hdiff_bd, hC121])
        set pjVal := (M.mul_rn (M.mul_rn float64Two x') (chebyshevValues M x' j)).val
        set tpVal := (chebyshevValues M x' (j - 1)).val
        set tnVal := (chebyshevValues M x' (j + 1)).val
        set tjVal := (chebyshevValues M x' j).val
        have hjs_err : |tnVal - (pjVal - tpVal)| ≤ u * (1.0001 * C + 1 / 10 ^ 10) := by
          change |(chebyshevValues M x' (j + 1)).val - (pjVal - tpVal)| ≤ _
          rw [hcheb_eq, hjs.2]
          exact le_trans (rn_err_le M (pjVal - tpVal))
            (mul_le_mul_of_nonneg_left (by linarith only [hdiff_bd]) hup.le)
        have hstep_tri : |stepErr j| ≤ |tnVal - (pjVal - tpVal)| + |pjVal - 2 * x * tjVal| := by
          change |tnVal - (2 * x * tjVal - tpVal)| ≤ _
          calc |tnVal - (2 * x * tjVal - tpVal)|
              = |(tnVal - (pjVal - tpVal)) + (pjVal - 2 * x * tjVal)| := by ring_nf
            _ ≤ |tnVal - (pjVal - tpVal)| + |pjVal - 2 * x * tjVal| := abs_add_le _ _
        have hsum_u : u * (1.0001 * C + 1 / 10 ^ 10) + u * (2.0003 * C + 1 / 10 ^ 10) =
            u * (3.0004 * C + 2 / 10 ^ 10) := by ring
        have hfin_u : u * (3.0004 * C + 2 / 10 ^ 10) ≤ u * (3.004 * C) :=
          mul_le_mul_of_nonneg_left (by linarith only [hC1]) hup.le
        linarith only [hstep_tri, hjs_err, hjp_err, hsum_u, hfin_u]

      let e : ℕ → ℝ := fun j => (chebyshevValues M x' j).val - (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x
      let d : ℕ → ℝ := fun j => if j ≤ m + 1 then stepErr j else 0
      have he_rec : ∀ j, 1 ≤ j → (j ≤ m + 1 → e (j + 1) = 2 * x * e j - e (j - 1) + d j) := by
        intro j hj1 hjm
        obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
        have hTrec : Polynomial.Chebyshev.T ℝ ((r + 2 : ℕ) : ℤ) =
            2 * X * Polynomial.Chebyshev.T ℝ ((r + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (r : ℤ) := by
          simp [Nat.cast_add, Polynomial.Chebyshev.T_add_two]
        dsimp only [e, d, stepErr]
        rw [if_pos hjm, hTrec]
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X, Nat.add_sub_cancel]
        ring
      have hdecomp : ∀ n, n ≤ m + 2 →
          e n = ∑ j ∈ Finset.Ico 1 n,
            (Polynomial.Chebyshev.U ℝ ((n - 1 - j : ℕ) : ℤ)).eval x * stepErr j := by
        intro n hn
        induction n using Nat.strong_induction_on with
        | _ n ihn =>
          match n with
          | 0 => simp [e, chebyshevValues, float64One, Float64Val.val]
          | 1 => simp [e, chebyshevValues, x]
          | 2 =>
            rw [he_rec 1 le_rfl (by omega)]
            simp [e, d, chebyshevValues, float64One, Float64Val.val, x]
          | r + 3 =>
            rw [he_rec (r + 2) (by omega) (by omega)]
            simp only [show r + 2 - 1 = r + 1 from rfl]
            rw [ihn (r + 2) (by omega) (by omega), ihn (r + 1) (by omega) (by omega)]
            dsimp only [d]; rw [if_pos (by omega)]
            have h1 : Finset.Ico 1 (r + 3) = insert (r + 2) (Finset.Ico 1 (r + 2)) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            have h2 : Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            have hU0 : (Polynomial.Chebyshev.U ℝ ((r + 3 - 1 - (r + 2) : ℕ) : ℤ)).eval x = 1 := by simp
            have hU1 : (Polynomial.Chebyshev.U ℝ ((r + 3 - 1 - (r + 1) : ℕ) : ℤ)).eval x = 2 * x := by
              have : r + 3 - 1 - (r + 1) = 1 := by omega
              rw [this]; norm_num
            have hU0' : (Polynomial.Chebyshev.U ℝ ((r + 2 - 1 - (r + 1) : ℕ) : ℤ)).eval x = 1 := by simp
            rw [h1, Finset.sum_insert (by simp), hU0, one_mul]
            rw [h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hU1, hU0', one_mul]
            rw [mul_add, Finset.mul_sum]
            have hsum : ∑ j ∈ Finset.Ico 1 (r + 1),
                (2 * x * ((Polynomial.Chebyshev.U ℝ ((r + 2 - 1 - j : ℕ) : ℤ)).eval x * stepErr j) -
                  (Polynomial.Chebyshev.U ℝ ((r + 1 - 1 - j : ℕ) : ℤ)).eval x * stepErr j) =
                ∑ j ∈ Finset.Ico 1 (r + 1),
                  (Polynomial.Chebyshev.U ℝ ((r + 3 - 1 - j : ℕ) : ℤ)).eval x * stepErr j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hlt : j < r + 1 := (Finset.mem_Ico.mp hj).2
              set q := r + 1 - 1 - j
              have hq1 : r + 2 - 1 - j = q + 1 := by omega
              have hq2 : r + 3 - 1 - j = q + 2 := by omega
              rw [hq1, hq2]
              have hUrec : Polynomial.Chebyshev.U ℝ ((q + 2 : ℕ) : ℤ) =
                  2 * X * Polynomial.Chebyshev.U ℝ ((q + 1 : ℕ) : ℤ) -
                  Polynomial.Chebyshev.U ℝ (q : ℤ) := by
                simp [Nat.cast_add, Polynomial.Chebyshev.U_add_two]
              rw [hUrec]
              simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
              ring
            have hsub := Finset.sum_sub_distrib (s := Finset.Ico 1 (r + 1))
              (f := fun j => 2 * x * ((Polynomial.Chebyshev.U ℝ ((r + 2 - 1 - j : ℕ) : ℤ)).eval x * stepErr j))
              (g := fun j => (Polynomial.Chebyshev.U ℝ ((r + 1 - 1 - j : ℕ) : ℤ)).eval x * stepErr j)
            linarith only [hsum, hsub]
      change |e (m + 2)| ≤ 1.52 * C ^ 2 * u * ((m + 2 : ℕ) : ℝ) ^ 2
      rw [hdecomp (m + 2) le_rfl]
      calc |∑ j ∈ Finset.Ico 1 (m + 2),
              (Polynomial.Chebyshev.U ℝ ((m + 2 - 1 - j : ℕ) : ℤ)).eval x * stepErr j|
          ≤ ∑ j ∈ Finset.Ico 1 (m + 2),
              |(Polynomial.Chebyshev.U ℝ ((m + 2 - 1 - j : ℕ) : ℤ)).eval x| * |stepErr j| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
            refine Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j ∈ Finset.Ico 1 (m + 2),
              (((m + 2 : ℕ) - j : ℝ) * C) * (3.004 * C * u) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
            have hU := abs_U_growth hy0 (by omega : m + 2 - 1 - j ≤ 100) hxb
            have hcast : ((m + 2 - 1 - j : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) - j : ℝ) := by
              have hnat : ((m + 2 - 1 - j : ℕ) : ℝ) + 1 = ((m + 2 - j : ℕ) : ℝ) := by
                exact_mod_cast (show m + 2 - 1 - j + 1 = m + 2 - j by omega)
              rw [Nat.cast_sub hj2.le] at hnat
              exact hnat
            rw [hcast] at hU
            exact mul_le_mul hU (hstep_bd j hj1 (by omega)) (abs_nonneg _) (by
              have hjr : (j : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast hj2.le
              exact mul_nonneg (by linarith only [hjr]) (by linarith only [hC1]))
        _ = (3.004 * C ^ 2 * u) * ∑ j ∈ Finset.Ico 1 (m + 2), ((m + 2 : ℕ) - j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = (1.502 * C ^ 2 * u) * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) := by
            linear_combination (1.502 * C ^ 2 * u) * sum_Ico_one_sub (m + 2)
        _ ≤ 1.52 * C ^ 2 * u * ((m + 2 : ℕ) : ℝ) ^ 2 := by
            have hn : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
            have hpos_cu : 0 ≤ C ^ 2 * u := mul_nonneg (sq_nonneg C) hup.le
            have hquad : 1.502 * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) ≤
                1.52 * ((m + 2 : ℕ) : ℝ) ^ 2 := by nlinarith only [hn]
            calc (1.502 * C ^ 2 * u) * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))
                = (C ^ 2 * u) * (1.502 * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))) := by ring
              _ ≤ (C ^ 2 * u) * (1.52 * ((m + 2 : ℕ) : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left hquad hpos_cu
              _ = 1.52 * C ^ 2 * u * ((m + 2 : ℕ) : ℝ) ^ 2 := by ring

private noncomputable def laplaceW (x θ : ℝ) : ℂ :=
  (x : ℂ) + Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.cos θ : ℂ)

private lemma laplace_integral_eq_legendreExact {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ k : ℕ, (1 / (Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..Real.pi, (laplaceW x θ) ^ k =
      (legendreExact x k : ℂ) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs_sq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  have hs_sqC : ((Real.sqrt (1 - x ^ 2) : ℂ)) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    exact_mod_cast hs_sq
  have hcontW : Continuous (laplaceW x) :=
    continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos))
  have hderivW : ∀ θ : ℝ, HasDerivAt (laplaceW x)
      (-Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sin θ : ℂ)) θ := by
    intro θ
    have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
      simpa using (Real.hasDerivAt_cos θ).ofReal_comp
    have h := (hcos.const_mul (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ))).const_add (x : ℂ)
    exact h.congr_deriv (by ring)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      simp only [pow_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
        mul_one, legendreExact, Complex.ofReal_one]
      field_simp
    | 1 =>
      simp only [pow_one, legendreExact]
      have hcos_int : ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ : ℂ) = 0 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => (Real.sin t : ℂ)) (f' := fun t : ℝ => (Real.cos t : ℂ))
          (fun θ _ => (Real.hasDerivAt_sin θ).ofReal_comp)
          ((Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable 0 Real.pi)
        simpa [Real.sin_pi, Real.sin_zero] using h
      have hsplit : ∫ θ in (0 : ℝ)..Real.pi, laplaceW x θ =
          (∫ _ in (0 : ℝ)..Real.pi, (x : ℂ)) +
          (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) * ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ : ℂ) := by
        have h1 := intervalIntegral.integral_add (μ := MeasureTheory.volume)
          (f := fun _ : ℝ => (x : ℂ))
          (g := fun θ : ℝ => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.cos θ : ℂ))
          ((continuous_const : Continuous fun _ : ℝ => (x : ℂ)).intervalIntegrable 0 Real.pi)
          ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos)).intervalIntegrable 0 Real.pi)
        have h2 := intervalIntegral.integral_const_mul (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := Real.pi)
          (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) (fun θ : ℝ => (Real.cos θ : ℂ))
        change ∫ θ in (0 : ℝ)..Real.pi, (x : ℂ) + Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.cos θ : ℂ) = _
        rw [h1, h2]
      rw [hsplit, hcos_int, mul_zero, add_zero, intervalIntegral.integral_const,
        sub_zero, Complex.real_smul]
      field_simp
    | m + 2 =>
      set s : ℂ := (Real.sqrt (1 - x ^ 2) : ℂ)
      let F : ℝ → ℂ := fun θ => Complex.I * s * (Real.sin θ : ℂ) * (laplaceW x θ) ^ (m + 1)
      let F' : ℝ → ℂ := fun θ =>
        ((m + 2 : ℕ) : ℂ) * (laplaceW x θ) ^ (m + 2) -
        ((2 * (m + 2) - 1 : ℕ) : ℂ) * (x : ℂ) * (laplaceW x θ) ^ (m + 1) +
        ((m + 1 : ℕ) : ℂ) * (laplaceW x θ) ^ m
      have hderivF : ∀ θ : ℝ, HasDerivAt F (F' θ) θ := by
        intro θ
        have h1 : HasDerivAt (fun t : ℝ => Complex.I * s * (Real.sin t : ℂ))
            (Complex.I * s * (Real.cos θ : ℂ)) θ :=
          ((Real.hasDerivAt_sin θ).ofReal_comp).const_mul _
        have h2 : HasDerivAt (fun t : ℝ => (laplaceW x t) ^ (m + 1))
            (((m + 1 : ℕ) : ℂ) * (laplaceW x θ) ^ m * (-Complex.I * s * (Real.sin θ : ℂ))) θ :=
          (hderivW θ).pow (m + 1)
        refine (h1.mul h2).congr_deriv ?_
        have hcos_eq : Complex.I * s * (Real.cos θ : ℂ) = laplaceW x θ - (x : ℂ) := by
          unfold laplaceW; ring
        have hsin_sq : (Real.sin θ : ℂ) ^ 2 = 1 - (Real.cos θ : ℂ) ^ 2 := by
          have := Real.sin_sq_add_cos_sq θ
          exact_mod_cast (by linarith : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2)
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        have hs_sin : s ^ 2 * (Real.sin θ : ℂ) ^ 2 = 1 - 2 * (x : ℂ) * laplaceW x θ + (laplaceW x θ) ^ 2 := by
          have hcos2 : s ^ 2 * (Real.cos θ : ℂ) ^ 2 = -((laplaceW x θ - (x : ℂ)) ^ 2) := by
            calc s ^ 2 * (Real.cos θ : ℂ) ^ 2
                = -(Complex.I ^ 2 * s ^ 2 * (Real.cos θ : ℂ) ^ 2) := by rw [hI2]; ring
              _ = -((Complex.I * s * (Real.cos θ : ℂ)) ^ 2) := by ring
              _ = -((laplaceW x θ - (x : ℂ)) ^ 2) := by rw [hcos_eq]
          calc s ^ 2 * (Real.sin θ : ℂ) ^ 2
              = s ^ 2 * (1 - (Real.cos θ : ℂ) ^ 2) := by rw [hsin_sq]
            _ = s ^ 2 - s ^ 2 * (Real.cos θ : ℂ) ^ 2 := by ring
            _ = (1 - (x : ℂ) ^ 2) - -((laplaceW x θ - (x : ℂ)) ^ 2) := by rw [hcos2, hs_sqC]
            _ = 1 - 2 * (x : ℂ) * laplaceW x θ + (laplaceW x θ) ^ 2 := by ring
        have hstep : (Complex.I * s * (Real.sin θ : ℂ)) * (-Complex.I * s * (Real.sin θ : ℂ)) =
            s ^ 2 * (Real.sin θ : ℂ) ^ 2 := by
          linear_combination -s ^ 2 * (Real.sin θ : ℂ) ^ 2 * hI2
        dsimp only [F']
        have hcast : ((2 * (m + 2) - 1 : ℕ) : ℂ) = 2 * ((m + 1 : ℕ) : ℂ) + 1 := by
          have : 2 * (m + 2) - 1 = 2 * (m + 1) + 1 := by omega
          exact_mod_cast this
        rw [hcast]
        calc Complex.I * s * (Real.cos θ : ℂ) * (laplaceW x θ) ^ (m + 1) +
              Complex.I * s * (Real.sin θ : ℂ) *
                (((m + 1 : ℕ) : ℂ) * (laplaceW x θ) ^ m * (-Complex.I * s * (Real.sin θ : ℂ)))
            = (laplaceW x θ - (x : ℂ)) * (laplaceW x θ) ^ (m + 1) +
              ((m + 1 : ℕ) : ℂ) * (laplaceW x θ) ^ m *
                ((Complex.I * s * (Real.sin θ : ℂ)) * (-Complex.I * s * (Real.sin θ : ℂ))) := by
              rw [hcos_eq]; ring
          _ = (laplaceW x θ - (x : ℂ)) * (laplaceW x θ) ^ (m + 1) +
              ((m + 1 : ℕ) : ℂ) * (laplaceW x θ) ^ m * (1 - 2 * (x : ℂ) * laplaceW x θ + (laplaceW x θ) ^ 2) := by
              rw [hstep, hs_sin]
          _ = _ := by push_cast; ring
      have hcontF' : Continuous F' :=
        ((continuous_const.mul (hcontW.pow (m + 2))).sub
          (continuous_const.mul (hcontW.pow (m + 1)))).add
          (continuous_const.mul (hcontW.pow m))
      have hint0 : ∫ θ in (0 : ℝ)..Real.pi, F' θ = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderivF θ)
          (hcontF'.intervalIntegrable 0 Real.pi)]
        simp [F]
      have hlin : ((m + 2 : ℕ) : ℂ) * (∫ θ in (0 : ℝ)..Real.pi, (laplaceW x θ) ^ (m + 2)) -
          ((2 * (m + 2) - 1 : ℕ) : ℂ) * (x : ℂ) * (∫ θ in (0 : ℝ)..Real.pi, (laplaceW x θ) ^ (m + 1)) +
          ((m + 1 : ℕ) : ℂ) * (∫ θ in (0 : ℝ)..Real.pi, (laplaceW x θ) ^ m) = 0 := by
        have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume)
          (f := fun θ : ℝ => ((m + 2 : ℕ) : ℂ) * (laplaceW x θ) ^ (m + 2) -
            ((2 * (m + 2) - 1 : ℕ) : ℂ) * (x : ℂ) * (laplaceW x θ) ^ (m + 1))
          (g := fun θ : ℝ => ((m + 1 : ℕ) : ℂ) * (laplaceW x θ) ^ m)
          (((continuous_const.mul (hcontW.pow (m + 2))).sub
            (continuous_const.mul (hcontW.pow (m + 1)))).intervalIntegrable 0 Real.pi)
          ((continuous_const.mul (hcontW.pow m)).intervalIntegrable 0 Real.pi)
        have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
          (f := fun θ : ℝ => ((m + 2 : ℕ) : ℂ) * (laplaceW x θ) ^ (m + 2))
          (g := fun θ : ℝ => ((2 * (m + 2) - 1 : ℕ) : ℂ) * (x : ℂ) * (laplaceW x θ) ^ (m + 1))
          ((continuous_const.mul (hcontW.pow (m + 2))).intervalIntegrable 0 Real.pi)
          ((continuous_const.mul (hcontW.pow (m + 1))).intervalIntegrable 0 Real.pi)
        have hm1 := intervalIntegral.integral_const_mul (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := Real.pi)
          ((m + 2 : ℕ) : ℂ) (fun θ : ℝ => (laplaceW x θ) ^ (m + 2))
        have hm2 := intervalIntegral.integral_const_mul (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := Real.pi)
          (((2 * (m + 2) - 1 : ℕ) : ℂ) * (x : ℂ)) (fun θ : ℝ => (laplaceW x θ) ^ (m + 1))
        have hm3 := intervalIntegral.integral_const_mul (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := Real.pi)
          ((m + 1 : ℕ) : ℂ) (fun θ : ℝ => (laplaceW x θ) ^ m)
        change ∫ θ in (0 : ℝ)..Real.pi, _ = 0 at hint0
        rw [hadd, hsub, hm1, hm2, hm3] at hint0
        exact hint0
      have hmul_pi : ((m + 2 : ℕ) : ℂ) * ((1 / (Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..Real.pi, (laplaceW x θ) ^ (m + 2)) =
          ((2 * (m + 2) - 1 : ℕ) : ℂ) * (x : ℂ) * (legendreExact x (m + 1) : ℂ) -
          ((m + 1 : ℕ) : ℂ) * (legendreExact x m : ℂ) := by
        have h := congr_arg (fun z => (1 / (Real.pi : ℂ)) * z) hlin
        rw [mul_zero] at h
        rw [← ih (m + 1) (by omega), ← ih m (by omega)]
        linear_combination h
      have hm2_ne : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
      rw [show (1 / (Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..Real.pi, (laplaceW x θ) ^ (m + 2) =
          (((2 * (m + 2) - 1 : ℕ) : ℂ) * (x : ℂ) * (legendreExact x (m + 1) : ℂ) -
            ((m + 1 : ℕ) : ℂ) * (legendreExact x m : ℂ)) / ((m + 2 : ℕ) : ℂ) by
          rw [← hmul_pi]; field_simp [hm2_ne]]
      simp [legendreExact]

private lemma abs_legendreExact_le_one (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |legendreExact t k| ≤ 1 := by
  have hnormW : ∀ θ : ℝ, ‖laplaceW t θ‖ ≤ 1 := by
    intro θ
    have hsq : ‖laplaceW t θ‖ ^ 2 = t ^ 2 + (1 - t ^ 2) * Real.cos θ ^ 2 := by
      have hre : (laplaceW t θ).re = t := by simp [laplaceW]
      have him : (laplaceW t θ).im = Real.sqrt (1 - t ^ 2) * Real.cos θ := by
        simp only [laplaceW, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, one_mul, zero_add, mul_zero]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq, mul_pow,
        Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
    have hle1 : ‖laplaceW t θ‖ ^ 2 ≤ 1 := by
      rw [hsq]
      have hcos2 : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith [ht2, hcos2]
    nlinarith [norm_nonneg (laplaceW t θ)]
  have h := laplace_integral_eq_legendreExact ht k
  calc |legendreExact t k|
      = ‖(legendreExact t k : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(1 / (Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..Real.pi, (laplaceW t θ) ^ k‖ := by rw [h]
    _ = (1 / Real.pi) * ‖∫ θ in (0 : ℝ)..Real.pi, (laplaceW t θ) ^ k‖ := by
        rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, one_div]
    _ ≤ (1 / Real.pi) * (1 * |Real.pi - 0|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hnormW θ)
    _ = 1 := by
        rw [sub_zero, one_mul, abs_of_pos Real.pi_pos]
        field_simp [Real.pi_ne_zero.symm]

private noncomputable def legendrePoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | k + 2 =>
      C (((2 * (k + 2) - 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * X * legendrePoly (k + 1) -
      C (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * legendrePoly k

private lemma legendrePoly_eval (k : ℕ) (x : ℝ) :
    (legendrePoly k).eval x = legendreExact x k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [legendrePoly, legendreExact]
    | 1 => simp [legendrePoly, legendreExact]
    | m + 2 =>
      simp only [legendrePoly, legendreExact, eval_sub, eval_mul, eval_C, eval_X]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

private lemma legendrePoly_natDegree_le (k : ℕ) : (legendrePoly k).natDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [legendrePoly]
    | 1 => simp [legendrePoly]
    | m + 2 =>
      simp only [legendrePoly]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have hCX : (C (((2 * (m + 2) - 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * X).natDegree ≤ 1 := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
        have := ih (m + 1) (by omega); omega
      · refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C]; have := ih m (by omega); omega

private lemma abs_legendreExact_growth {k : ℕ} {y : ℝ} (hy : 0 ≤ y) (hk : k ≤ 100)
    {x : ℝ} (hx : |x| ≤ 1 + y) :
    |legendreExact x k| ≤ chebGrowthC 100 y := by
  rw [← legendrePoly_eval]
  simpa using poly_eval_growth hy hk (legendrePoly k) (legendrePoly_natDegree_le k) 1 (by norm_num)
    (fun _ ht => by rw [legendrePoly_eval]; exact abs_legendreExact_le_one k ht) x hx

private noncomputable def legGreen (x : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => ((2 * (j + 1) - 1 : ℕ) : ℝ) * x / ((j + 1 : ℕ) : ℝ)
  | d + 2 =>
      (((2 * (j + d + 2) - 1 : ℕ) : ℝ) * x * legGreen x j (d + 1) -
        ((j + d + 1 : ℕ) : ℝ) * legGreen x j d) / ((j + d + 2 : ℕ) : ℝ)

private noncomputable def legGreenPoly (j : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (((2 * (j + 1) - 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * X
  | d + 2 =>
      C (((2 * (j + d + 2) - 1 : ℕ) : ℝ) / ((j + d + 2 : ℕ) : ℝ)) * X * legGreenPoly j (d + 1) -
      C (((j + d + 1 : ℕ) : ℝ) / ((j + d + 2 : ℕ) : ℝ)) * legGreenPoly j d

private lemma legGreenPoly_eval (j d : ℕ) (x : ℝ) :
    (legGreenPoly j d).eval x = legGreen x j d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d with
    | 0 => simp [legGreenPoly, legGreen]
    | 1 => simp [legGreenPoly, legGreen]; ring
    | r + 2 =>
      simp only [legGreenPoly, legGreen, eval_sub, eval_mul, eval_C, eval_X]
      rw [ih (r + 1) (by omega), ih r (by omega)]; ring

private lemma legGreenPoly_natDegree_le (j d : ℕ) : (legGreenPoly j d).natDegree ≤ d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d with
    | 0 => simp [legGreenPoly]
    | 1 =>
      simp only [legGreenPoly]
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
    | r + 2 =>
      simp only [legGreenPoly]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have hCX : (C (((2 * (j + r + 2) - 1 : ℕ) : ℝ) / ((j + r + 2 : ℕ) : ℝ)) * X).natDegree ≤ 1 := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
        have := ih (r + 1) (by omega); omega
      · refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C]; have := ih r (by omega); omega

private lemma abs_legGreen_le_on_Icc (j : ℕ) (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ d : ℕ, |legGreen t j d| ≤ (d + 1 : ℝ) := by
  set s := Real.sqrt (1 - t ^ 2)
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
  let h : ℕ → ℝ := fun d => if d = 0 then 1 else legGreen t j d - t * legGreen t j (d - 1)
  let a : ℕ → ℝ := fun d => if d = 0 then 0 else s * legGreen t j (d - 1)
  have hrot : ∀ d : ℕ, a d ^ 2 + h d ^ 2 ≤ 1 := by
    intro d
    induction d with
    | zero => simp [a, h]
    | succ d ih =>
      set m : ℝ := ((j + d + 1 : ℕ) : ℝ)
      have hm_pos : 0 < m := by positivity
      set rho : ℝ := ((j + d : ℕ) : ℝ) / m
      have hrho_bd : 0 ≤ rho ∧ rho ≤ 1 := by
        constructor
        · positivity
        · exact (div_le_one hm_pos).mpr (by dsimp only [m]; exact_mod_cast (show j + d ≤ j + d + 1 by omega))
      have ha_rec : a (d + 1) = s * h d + t * a d := by
        cases d with
        | zero => simp [a, h, legGreen]
        | succ r =>
          simp only [a, h, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          ring
      have hh_rec : h (d + 1) = rho * (t * h d - s * a d) := by
        cases d with
        | zero =>
          simp only [a, h, rho, m, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, legGreen, mul_zero, sub_zero, mul_one, Nat.add_zero]
          have hnum : ((2 * (j + 1) - 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + (j : ℝ) := by
            have : 2 * (j + 1) - 1 = (j + 1) + j := by omega
            exact_mod_cast this
          have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hnum]; field_simp [hj1_ne]; ring
        | succ r =>
          simp only [a, h, rho, m, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, legGreen]
          have hnum : ((2 * (j + r + 2) - 1 : ℕ) : ℝ) =
              ((j + r + 2 : ℕ) : ℝ) + ((j + r + 1 : ℕ) : ℝ) := by
            have : 2 * (j + r + 2) - 1 = (j + r + 2) + (j + r + 1) := by omega
            exact_mod_cast this
          have hm_ne : ((j + r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have h1 : t * (legGreen t j (r + 1) - t * legGreen t j r) - s * (s * legGreen t j r) =
              t * legGreen t j (r + 1) - legGreen t j r := by
            linear_combination -legGreen t j r * hs2
          rw [h1, hnum, show j + (r + 1) = j + r + 1 by omega]
          field_simp [hm_ne]; ring
      have hrho2 : rho ^ 2 ≤ 1 := by nlinarith [hrho_bd.1, hrho_bd.2]
      rw [ha_rec, hh_rec]
      calc (s * h d + t * a d) ^ 2 + (rho * (t * h d - s * a d)) ^ 2
          = (s * h d + t * a d) ^ 2 + rho ^ 2 * (t * h d - s * a d) ^ 2 := by ring
        _ ≤ (s * h d + t * a d) ^ 2 + 1 * (t * h d - s * a d) ^ 2 := by
            nlinarith [sq_nonneg (t * h d - s * a d)]
        _ = (s ^ 2 + t ^ 2) * (a d ^ 2 + h d ^ 2) := by ring
        _ = a d ^ 2 + h d ^ 2 := by rw [hs2]; ring
        _ ≤ 1 := ih
  intro d
  induction d with
  | zero => simp [legGreen]
  | succ d ih =>
    have hh_bd : |h (d + 1)| ≤ 1 := by
      have := hrot (d + 1)
      have hsq : h (d + 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a (d + 1))]
      nlinarith [abs_nonneg (h (d + 1)), sq_abs (h (d + 1))]
    have heq : legGreen t j (d + 1) = h (d + 1) + t * legGreen t j d := by
      simp only [h, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring
    rw [heq]
    have ht1 : |t| ≤ 1 := abs_le.mpr ht
    calc |h (d + 1) + t * legGreen t j d|
        ≤ |h (d + 1)| + |t| * |legGreen t j d| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 + 1 * (d + 1 : ℝ) := add_le_add hh_bd (mul_le_mul ht1 ih (abs_nonneg _) (by norm_num))
      _ = ((d + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

private lemma abs_legGreen_growth {j d : ℕ} {y : ℝ} (hy : 0 ≤ y) (hj : 1 ≤ j) (hd : d ≤ 100)
    {x : ℝ} (hx : |x| ≤ 1 + y) :
    |legGreen x j d| ≤ (d + 1 : ℝ) * chebGrowthC 100 y := by
  rw [← legGreenPoly_eval]
  have := poly_eval_growth hy hd (legGreenPoly j d) (legGreenPoly_natDegree_le j d) (d + 1 : ℝ)
    (by positivity) (fun _ ht => by rw [legGreenPoly_eval]; exact abs_legGreen_le_on_Icc j hj ht d) x hx
  linarith

private lemma legendre_bound (M : ArithModel) (L : ArithLibsV5) (x' : Float64Val) (y : ℝ)
    (hx' : x'.IsFin) (hy0 : 0 ≤ y) (hy : y ≤ 2 / 10 ^ 5) (hxb : |x'.val| ≤ 1 + y)
    (hdiv : ∀ a b, L.divCardScalar a b = M.mul_rn a (M.div_rn OutsideFactsV2.oneFloat64 b)) :
    ∀ k : ℕ, k ≤ 100 →
      (legendreValues M L x' k).IsFin ∧
      |(legendreValues M L x' k).val - legendreExact x'.val k| ≤
        4.01 * (chebGrowthC 100 y) ^ 2 * u * (k : ℝ) ^ 2 := by
  set x := x'.val
  set C := chebGrowthC 100 y
  have hC1 : 1 ≤ C := one_le_chebGrowthC 100 y
  have hC121 : C ≤ 1.21 := chebGrowthC_le_121 hy0 hy
  have hx10 : |x| ≤ 1 + 2 / 10 ^ 5 := le_trans hxb (by linarith)
  have hu := u_le
  have hup := u_pos

  let legStepErr : ℕ → ℝ := fun m =>
    (legendreValues M L x' m).val -
      (((2 * m - 1 : ℕ) : ℝ) * x * (legendreValues M L x' (m - 1)).val -
        ((m - 1 : ℕ) : ℝ) * (legendreValues M L x' (m - 2)).val) / (m : ℝ)
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      simp only [legendreValues, float64One, Float64Val.IsFin, Float64Val.val,
        legendreExact, sub_self, abs_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
      exact ⟨trivial, le_rfl⟩
    | 1 =>
      simp only [legendreValues, legendreExact, Nat.cast_one, one_pow, mul_one]
      exact ⟨hx', by rw [sub_self, abs_zero]; exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C)) hup.le⟩
    | r + 2 =>
      have hC2 : C ^ 2 ≤ 1.21 * C := by nlinarith only [hC1, hC121]
      have herr_tiny : ∀ j : ℕ, j ≤ 100 → 4.01 * C ^ 2 * u * (j : ℝ) ^ 2 ≤ 0.00000001 * C := by
        intro j hj
        have hjr : (j : ℝ) ≤ 100 := by exact_mod_cast hj
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have hj2 : (j : ℝ) ^ 2 ≤ 10000 := by nlinarith only [hjr, hj_nn]
        have ha : 4.01 * C ^ 2 * u ≤ 4.01 * (1.21 * C) * u :=
          mul_le_mul_of_nonneg_right (by linarith only [hC2]) hup.le
        have hb := mul_le_mul ha hj2 (sq_nonneg (j : ℝ))
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hC1])) hup.le)
        have hc := mul_le_mul_of_nonneg_left hu (by linarith only [hC1] : 0 ≤ 40100 * 1.21 * C)
        linarith only [hb, hc, hC1]
      have hprev : ∀ j ≤ r + 1, (legendreValues M L x' j).IsFin ∧
          |(legendreValues M L x' j).val - legendreExact x j| ≤
            4.01 * C ^ 2 * u * (j : ℝ) ^ 2 :=
        fun j hj => ih j (by omega) (by omega)
      have hPval_bd : ∀ j ≤ r + 1, |(legendreValues M L x' j).val| ≤ 1.00001 * C := by
        intro j hj
        have h1 := (hprev j hj).2
        have h2 := abs_legendreExact_growth hy0 (by omega : j ≤ 100) hxb
        have herr_sm := herr_tiny j (by omega)
        have htri : |(legendreValues M L x' j).val| ≤
            |legendreExact x j| + |(legendreValues M L x' j).val - legendreExact x j| := by
          calc _ = |legendreExact x j + ((legendreValues M L x' j).val - legendreExact x j)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        linarith only [h1, h2, herr_sm, htri, hC1]

      have hstep : ∀ m, 2 ≤ m → m ≤ r + 2 →
          (legendreValues M L x' m).IsFin ∧ |legStepErr m| ≤ 8.001 * C * u := by
        intro m hm2 hmle
        obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
        set n := q + 2
        have hn_le100 : n ≤ 100 := by omega
        have hnr : (n : ℝ) ≤ 100 := by exact_mod_cast hn_le100
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        have h2nm1_le : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          exact_mod_cast (show 2 * n - 1 ≤ 2 * n by omega)
        have hnm1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show n - 1 ≤ n by omega)
        have h2nm1_nn : (0 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hnm1_nn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hc1 := toFloat_nat M (2 * n - 1) (by omega)
        have hc2 := toFloat_nat M (n - 1) (by omega)
        have hc3 := toFloat_nat M n (by omega)
        have hP1 := hprev (q + 1) (by omega)
        have hP0 := hprev q (by omega)
        have hP1_bd := hPval_bd (q + 1) (by omega)
        have hP0_bd := hPval_bd q (by omega)
        have hnC_nn : 0 ≤ (n : ℝ) * C := mul_nonneg hn_pos.le (by linarith only [hC1])
        have hnC_ge2 : 2 ≤ (n : ℝ) * C := by nlinarith only [hn_ge2, hC1]

        have ha_arg : |((2 * n - 1 : ℕ) : ℝ) * x| ≤ 2.00004 * (n : ℝ) := by
          rw [abs_mul, abs_of_nonneg h2nm1_nn]
          have hm := mul_le_mul h2nm1_le hx10 (abs_nonneg x) (by linarith only [hn_pos])
          linarith only [hm]
        have ha := mul_rn_fin_val M (a := toFloat M ((2 * n - 1 : ℕ) : ℝ)) (b := x')
          (by rw [hc1]; trivial) hx' (by rw [hc1]; change |((2 * n - 1 : ℕ) : ℝ) * x| ≤ 5000; linarith only [ha_arg, hnr])
        set aF := M.mul_rn (toFloat M ((2 * n - 1 : ℕ) : ℝ)) x'
        have ha_val : aF.val = M.rn (((2 * n - 1 : ℕ) : ℝ) * x) := by
          rw [ha.2, hc1]; rfl
        have ha_err : |aF.val - ((2 * n - 1 : ℕ) : ℝ) * x| ≤ u * (2.00004 * (n : ℝ) + 1 / 10 ^ 10) := by
          rw [ha_val]
          exact le_trans (rn_err_le M (((2 * n - 1 : ℕ) : ℝ) * x))
            (mul_le_mul_of_nonneg_left (by linarith only [ha_arg]) hup.le)
        have ha_bd : |aF.val| ≤ 2.00005 * (n : ℝ) := by
          have ht : |aF.val| ≤ |((2 * n - 1 : ℕ) : ℝ) * x| + |aF.val - ((2 * n - 1 : ℕ) : ℝ) * x| := by
            calc _ = |((2 * n - 1 : ℕ) : ℝ) * x + (aF.val - ((2 * n - 1 : ℕ) : ℝ) * x)| := by ring_nf
              _ ≤ _ := abs_add_le _ _
          have hu_a := mul_le_mul hu (show 2.00004 * (n : ℝ) + 1 / 10 ^ 10 ≤ 2.00004 * (n : ℝ) + (n : ℝ) by linarith only [hn_ge2])
            (by linarith only [hn_pos]) (by norm_num)
          linarith only [ht, ha_arg, ha_err, hu_a, hn_pos]

        set t1F := M.mul_rn aF (legendreValues M L x' (q + 1))
        have ht1_arg : |aF.val * (legendreValues M L x' (q + 1)).val| ≤ 2.00008 * (n : ℝ) * C := by
          rw [abs_mul]
          have hm := mul_le_mul ha_bd hP1_bd (abs_nonneg _) (by linarith only [hn_pos])
          linarith only [hm, hnC_nn]
        have ht1_5000 : |aF.val * (legendreValues M L x' (q + 1)).val| ≤ 5000 := by
          have hm := mul_le_mul hnr hC121 (by linarith only [hC1]) (by norm_num)
          linarith only [ht1_arg, hm]
        have ht1 := mul_rn_fin_val M ha.1 hP1.1 ht1_5000
        have ht1_err : |t1F.val - aF.val * (legendreValues M L x' (q + 1)).val| ≤
            u * (2.00008 * (n : ℝ) * C + 1 / 10 ^ 10) := by
          rw [ht1.2]
          exact le_trans (rn_err_le M (aF.val * (legendreValues M L x' (q + 1)).val))
            (mul_le_mul_of_nonneg_left (by linarith only [ht1_arg]) hup.le)
        have ht1_tot : |t1F.val - ((2 * n - 1 : ℕ) : ℝ) * x * (legendreValues M L x' (q + 1)).val| ≤
            4.0002 * (n : ℝ) * C * u := by
          set p1v := (legendreValues M L x' (q + 1)).val
          have htri : |t1F.val - ((2 * n - 1 : ℕ) : ℝ) * x * p1v| ≤
              |t1F.val - aF.val * p1v| + |aF.val - ((2 * n - 1 : ℕ) : ℝ) * x| * |p1v| := by
            rw [← abs_mul]
            calc _ = |(t1F.val - aF.val * p1v) + (aF.val - ((2 * n - 1 : ℕ) : ℝ) * x) * p1v| := by ring_nf
              _ ≤ _ := abs_add_le _ _
          have h1 : |aF.val - ((2 * n - 1 : ℕ) : ℝ) * x| * |p1v| ≤
              u * (2.00004 * (n : ℝ) + 1 / 10 ^ 10) * (1.00001 * C) :=
            mul_le_mul ha_err hP1_bd (abs_nonneg _) (mul_nonneg hup.le (by linarith only [hn_pos]))
          have hlin1 : 1.00001 * (2.00004 * (n : ℝ) + 1 / 10 ^ 10) * C + (2.00008 * (n : ℝ) * C + 1 / 10 ^ 10) ≤
              4.0002 * (n : ℝ) * C := by linarith only [hnC_ge2, hC1, hC121, hnC_nn]
          have hlin2 := mul_le_mul_of_nonneg_left hlin1 hup.le
          linarith only [htri, ht1_err, h1, hlin2]

        set t2F := M.mul_rn (toFloat M ((n - 1 : ℕ) : ℝ)) (legendreValues M L x' q)
        have ht2_arg : |((n - 1 : ℕ) : ℝ) * (legendreValues M L x' q).val| ≤ 1.00001 * (n : ℝ) * C := by
          rw [abs_mul, abs_of_nonneg hnm1_nn]
          have hm := mul_le_mul hnm1_le hP0_bd (abs_nonneg _) hn_pos.le
          linarith only [hm]
        have ht2_5000 : |((n - 1 : ℕ) : ℝ) * (legendreValues M L x' q).val| ≤ 5000 := by
          have hm := mul_le_mul hnr hC121 (by linarith only [hC1]) (by norm_num)
          linarith only [ht2_arg, hm]
        have ht2 := mul_rn_fin_val M (a := toFloat M ((n - 1 : ℕ) : ℝ)) (b := legendreValues M L x' q)
          (by rw [hc2]; trivial) hP0.1 (by rw [hc2]; exact ht2_5000)
        have ht2_err : |t2F.val - ((n - 1 : ℕ) : ℝ) * (legendreValues M L x' q).val| ≤
            1.00002 * (n : ℝ) * C * u := by
          rw [ht2.2, hc2]
          have h := rn_err_le M (((n - 1 : ℕ) : ℝ) * (legendreValues M L x' q).val)
          have hlin := mul_le_mul_of_nonneg_left
            (show |((n - 1 : ℕ) : ℝ) * (legendreValues M L x' q).val| + 1 / 10 ^ 10 ≤ 1.00002 * (n : ℝ) * C by
              linarith only [ht2_arg, hnC_ge2]) hup.le
          exact le_trans h (by linarith only [hlin])

        set numF := M.sub_rn t1F t2F
        have hPn_bd : |legendreExact x n| ≤ C := abs_legendreExact_growth hy0 hn_le100 hxb
        have hPn_rec : (n : ℝ) * legendreExact x n =
            ((2 * n - 1 : ℕ) : ℝ) * x * legendreExact x (q + 1) -
            ((n - 1 : ℕ) : ℝ) * legendreExact x q := by
          dsimp only [n, legendreExact]
          have hne : ((q + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]; rw [show q + 2 - 1 = q + 1 from rfl]; ring
        have hnum_arg : |t1F.val - t2F.val| ≤ 1.00001 * (n : ℝ) * C := by
          set p1v := (legendreValues M L x' (q + 1)).val
          set p0v := (legendreValues M L x' q).val
          have hdecomp : t1F.val - t2F.val =
              (n : ℝ) * legendreExact x n +
              (t1F.val - ((2 * n - 1 : ℕ) : ℝ) * x * p1v) -
              (t2F.val - ((n - 1 : ℕ) : ℝ) * p0v) +
              ((2 * n - 1 : ℕ) : ℝ) * x * (p1v - legendreExact x (q + 1)) -
              ((n - 1 : ℕ) : ℝ) * (p0v - legendreExact x q) := by
            rw [hPn_rec]; ring
          have he1 : |((2 * n - 1 : ℕ) : ℝ) * x * (p1v - legendreExact x (q + 1))| ≤
              0.000001 * (n : ℝ) * C := by
            rw [abs_mul]
            have hm := mul_le_mul ha_arg (le_trans hP1.2 (herr_tiny (q + 1) (by omega)))
              (abs_nonneg _) (by linarith only [hn_pos])
            linarith only [hm, hnC_nn]
          have he0 : |((n - 1 : ℕ) : ℝ) * (p0v - legendreExact x q)| ≤ 0.000001 * (n : ℝ) * C := by
            rw [abs_mul, abs_of_nonneg hnm1_nn]
            have hm := mul_le_mul hnm1_le (le_trans hP0.2 (herr_tiny q (by omega)))
              (abs_nonneg _) hn_pos.le
            linarith only [hm, hnC_nn]
          have h0 : |(n : ℝ) * legendreExact x n| ≤ (n : ℝ) * C := by
            rw [abs_mul, abs_of_pos hn_pos]
            exact mul_le_mul_of_nonneg_left hPn_bd hn_pos.le
          have ht1_sm : |t1F.val - ((2 * n - 1 : ℕ) : ℝ) * x * p1v| ≤ 0.000001 * (n : ℝ) * C := by
            have := mul_le_mul_of_nonneg_left hu (by linarith only [hnC_nn] : 0 ≤ 4.0002 * (n : ℝ) * C)
            linarith only [ht1_tot, this, hnC_nn]
          have ht2_sm : |t2F.val - ((n - 1 : ℕ) : ℝ) * p0v| ≤ 0.000001 * (n : ℝ) * C := by
            have := mul_le_mul_of_nonneg_left hu (by linarith only [hnC_nn] : 0 ≤ 1.00002 * (n : ℝ) * C)
            linarith only [ht2_err, this, hnC_nn]
          rw [hdecomp]
          calc _ ≤ |(n : ℝ) * legendreExact x n| +
                  |t1F.val - ((2 * n - 1 : ℕ) : ℝ) * x * p1v| +
                  |t2F.val - ((n - 1 : ℕ) : ℝ) * p0v| +
                  |((2 * n - 1 : ℕ) : ℝ) * x * (p1v - legendreExact x (q + 1))| +
                  |((n - 1 : ℕ) : ℝ) * (p0v - legendreExact x q)| := by
                have ha1 := abs_sub ((n : ℝ) * legendreExact x n +
                  (t1F.val - ((2 * n - 1 : ℕ) : ℝ) * x * p1v) -
                  (t2F.val - ((n - 1 : ℕ) : ℝ) * p0v) +
                  ((2 * n - 1 : ℕ) : ℝ) * x * (p1v - legendreExact x (q + 1)))
                  (((n - 1 : ℕ) : ℝ) * (p0v - legendreExact x q))
                have ha2 := abs_add_le ((n : ℝ) * legendreExact x n +
                  (t1F.val - ((2 * n - 1 : ℕ) : ℝ) * x * p1v) -
                  (t2F.val - ((n - 1 : ℕ) : ℝ) * p0v))
                  (((2 * n - 1 : ℕ) : ℝ) * x * (p1v - legendreExact x (q + 1)))
                have ha3 := abs_sub ((n : ℝ) * legendreExact x n +
                  (t1F.val - ((2 * n - 1 : ℕ) : ℝ) * x * p1v))
                  (t2F.val - ((n - 1 : ℕ) : ℝ) * p0v)
                have ha4 := abs_add_le ((n : ℝ) * legendreExact x n)
                  (t1F.val - ((2 * n - 1 : ℕ) : ℝ) * x * p1v)
                linarith only [ha1, ha2, ha3, ha4]
            _ ≤ 1.00001 * (n : ℝ) * C := by linarith only [h0, ht1_sm, ht2_sm, he1, he0, hnC_nn]
        have hnum_5000 : |t1F.val - t2F.val| ≤ 5000 := by
          have hm := mul_le_mul hnr hC121 (by linarith only [hC1]) (by norm_num)
          linarith only [hnum_arg, hm]
        have hnum := sub_rn_fin_val M ht1.1 ht2.1 hnum_5000
        have hnum_err : |numF.val - (t1F.val - t2F.val)| ≤ 1.00002 * (n : ℝ) * C * u := by
          rw [hnum.2]
          have h := rn_err_le M (t1F.val - t2F.val)
          have hlin := mul_le_mul_of_nonneg_left
            (show |t1F.val - t2F.val| + 1 / 10 ^ 10 ≤ 1.00002 * (n : ℝ) * C by
              linarith only [hnum_arg, hnC_ge2]) hup.le
          exact le_trans h (by linarith only [hlin])
        have hnum_bd : |numF.val| ≤ 1.00002 * (n : ℝ) * C := by
          have ht : |numF.val| ≤ |t1F.val - t2F.val| + |numF.val - (t1F.val - t2F.val)| := by
            calc _ = |(t1F.val - t2F.val) + (numF.val - (t1F.val - t2F.val))| := by ring_nf
              _ ≤ _ := abs_add_le _ _
          have hsm := mul_le_mul_of_nonneg_left hu (by linarith only [hnC_nn] : 0 ≤ 1.00002 * (n : ℝ) * C)
          linarith only [ht, hnum_arg, hnum_err, hsm, hnC_nn]

        have hinv := div_rn_fin_val M (a := OutsideFactsV2.oneFloat64)
          (b := toFloat M (n : ℝ)) trivial (by rw [hc3]; trivial)
          (by rw [hc3]; change (n : ℝ) ≠ 0; exact hn_pos.ne')
          (by rw [hc3]; change |1 / (n : ℝ)| ≤ 5000; rw [abs_of_pos (div_pos one_pos hn_pos)]
              exact le_trans ((div_le_one hn_pos).mpr (by linarith only [hn_ge2])) (by norm_num))
        set invF := M.div_rn OutsideFactsV2.oneFloat64 (toFloat M (n : ℝ))
        have hinv_norm : (2 : ℝ) ^ (-1022 : ℤ) ≤ |1 / (n : ℝ)| := by
          rw [abs_of_pos (div_pos one_pos hn_pos)]
          calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-10 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
            _ ≤ 1 / 100 := by norm_num
            _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_left (by norm_num) hn_pos hnr
        have hinv_err : |invF.val - 1 / (n : ℝ)| ≤ u * (1 / (n : ℝ)) := by
          rw [hinv.2, hc3]
          have h := rn_err_normal M hinv_norm
          rw [abs_of_pos (div_pos one_pos hn_pos)] at h
          exact h
        have hinv_bd : |invF.val| ≤ (1 + u) / (n : ℝ) := by
          have ht : |invF.val| ≤ |1 / (n : ℝ)| + |invF.val - 1 / (n : ℝ)| := by
            calc _ = |1 / (n : ℝ) + (invF.val - 1 / (n : ℝ))| := by ring_nf
              _ ≤ _ := abs_add_le _ _
          rw [abs_of_pos (div_pos one_pos hn_pos)] at ht
          have : (1 + u) / (n : ℝ) = 1 / (n : ℝ) + u * (1 / (n : ℝ)) := by ring
          linarith only [ht, hinv_err, this]
        have hprod_arg : |numF.val * invF.val| ≤ 1.00003 * C := by
          rw [abs_mul]
          have hsimp : 1.00002 * (n : ℝ) * C * ((1 + u) / (n : ℝ)) = 1.00002 * (1 + u) * C := by
            field_simp [hn_pos.ne']
          have hm := mul_le_mul hnum_bd hinv_bd (abs_nonneg _) (by linarith only [hnC_nn])
          have huC := mul_le_mul_of_nonneg_left hu (by linarith only [hC1] : 0 ≤ 1.00002 * C)
          linarith only [hm, hsimp, huC, hC1]
        have hfin_m := mul_rn_fin_val M hnum.1 hinv.1 (by linarith only [hprod_arg, hC121])
        have heq_m : legendreValues M L x' (q + 2) = M.mul_rn numF invF := by
          change L.divCardScalar numF (toFloat M (n : ℝ)) = M.mul_rn numF invF
          exact hdiv numF (toFloat M (n : ℝ))
        refine ⟨by rw [heq_m]; exact hfin_m.1, ?_⟩
        have hprod_err : |(legendreValues M L x' n).val - numF.val * invF.val| ≤
            u * (1.00003 * C + 1 / 10 ^ 10) := by
          rw [heq_m, hfin_m.2]
          exact le_trans (rn_err_le M (numF.val * invF.val))
            (mul_le_mul_of_nonneg_left (by linarith only [hprod_arg]) hup.le)
        have hdiv_err : |numF.val * invF.val - numF.val / (n : ℝ)| ≤ 1.00002 * C * u := by
          rw [show numF.val * invF.val - numF.val / (n : ℝ) =
            numF.val * (invF.val - 1 / (n : ℝ)) by ring, abs_mul]
          have hm := mul_le_mul hnum_bd hinv_err (abs_nonneg _) (by linarith only [hnC_nn])
          have hsimp : 1.00002 * (n : ℝ) * C * (u * (1 / (n : ℝ))) = 1.00002 * C * u := by
            field_simp [hn_pos.ne']
          linarith only [hm, hsimp]
        have hnum_tot : |numF.val / (n : ℝ) -
            (((2 * n - 1 : ℕ) : ℝ) * x * (legendreValues M L x' (q + 1)).val -
              ((n - 1 : ℕ) : ℝ) * (legendreValues M L x' q).val) / (n : ℝ)| ≤
            6.0005 * C * u := by
          rw [← sub_div, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
          set p1v := (legendreValues M L x' (q + 1)).val
          set p0v := (legendreValues M L x' q).val
          have hdecomp : numF.val -
              (((2 * n - 1 : ℕ) : ℝ) * x * p1v - ((n - 1 : ℕ) : ℝ) * p0v) =
              (numF.val - (t1F.val - t2F.val)) +
              (t1F.val - ((2 * n - 1 : ℕ) : ℝ) * x * p1v) -
              (t2F.val - ((n - 1 : ℕ) : ℝ) * p0v) := by ring
          rw [hdecomp]
          have h1 := abs_sub
            ((numF.val - (t1F.val - t2F.val)) + (t1F.val - ((2 * n - 1 : ℕ) : ℝ) * x * p1v))
            (t2F.val - ((n - 1 : ℕ) : ℝ) * p0v)
          have h2 := abs_add_le (numF.val - (t1F.val - t2F.val))
            (t1F.val - ((2 * n - 1 : ℕ) : ℝ) * x * p1v)
          have hCu_nn : 0 ≤ (n : ℝ) * C * u := mul_nonneg hnC_nn hup.le
          linarith only [h1, h2, hnum_err, ht1_tot, ht2_err, hCu_nn]
        change |(legendreValues M L x' n).val -
            (((2 * n - 1 : ℕ) : ℝ) * x * (legendreValues M L x' (q + 1)).val -
              ((n - 1 : ℕ) : ℝ) * (legendreValues M L x' q).val) / (n : ℝ)| ≤ 8.001 * C * u
        have htri1 := abs_add_le ((legendreValues M L x' n).val - numF.val * invF.val)
          (numF.val * invF.val - numF.val / (n : ℝ))
        have htri2 := abs_add_le ((legendreValues M L x' n).val - numF.val / (n : ℝ))
          (numF.val / (n : ℝ) -
            (((2 * n - 1 : ℕ) : ℝ) * x * (legendreValues M L x' (q + 1)).val -
              ((n - 1 : ℕ) : ℝ) * (legendreValues M L x' q).val) / (n : ℝ))
        have hrew1 : ((legendreValues M L x' n).val - numF.val * invF.val) +
            (numF.val * invF.val - numF.val / (n : ℝ)) =
            (legendreValues M L x' n).val - numF.val / (n : ℝ) := by ring
        have hrew2 : ((legendreValues M L x' n).val - numF.val / (n : ℝ)) +
            (numF.val / (n : ℝ) -
              (((2 * n - 1 : ℕ) : ℝ) * x * (legendreValues M L x' (q + 1)).val -
                ((n - 1 : ℕ) : ℝ) * (legendreValues M L x' q).val) / (n : ℝ)) =
            (legendreValues M L x' n).val -
              (((2 * n - 1 : ℕ) : ℝ) * x * (legendreValues M L x' (q + 1)).val -
                ((n - 1 : ℕ) : ℝ) * (legendreValues M L x' q).val) / (n : ℝ) := by ring
        rw [hrew1] at htri1; rw [hrew2] at htri2
        have hfin_u := mul_le_mul_of_nonneg_left
          (show 1.00003 * C + 1 / 10 ^ 10 + 1.00002 * C + 6.0005 * C ≤ 8.001 * C by
            linarith only [hC1]) hup.le
        linarith only [htri1, htri2, hprod_err, hdiv_err, hnum_tot, hfin_u]
      refine ⟨(hstep (r + 2) (by omega) le_rfl).1, ?_⟩

      let e : ℕ → ℝ := fun n => (legendreValues M L x' n).val - legendreExact x n
      have hdecomp : ∀ n, n ≤ r + 2 →
          e n = ∑ j ∈ Finset.Icc 2 n, legStepErr j * legGreen x j (n - j) := by
        intro n hn
        induction n using Nat.strong_induction_on with
        | _ n ihn =>
          match n with
          | 0 => simp [e, legendreValues, float64One, Float64Val.val, legendreExact]
          | 1 => simp [e, legendreValues, legendreExact, x]
          | 2 =>
            simp [e, legStepErr, legGreen, legendreValues, float64One, Float64Val.val, legendreExact, x]
          | q + 3 =>
            have he_rec : e (q + 3) =
                (((2 * (q + 3) - 1 : ℕ) : ℝ) * x * e (q + 2) -
                  ((q + 2 : ℕ) : ℝ) * e (q + 1)) / ((q + 3 : ℕ) : ℝ) + legStepErr (q + 3) := by
              dsimp only [e, legStepErr, legendreExact]
              rw [show q + 3 - 1 = q + 2 from rfl, show q + 3 - 2 = q + 1 from rfl]
              ring_nf
            rw [he_rec, ihn (q + 2) (by omega) (by omega), ihn (q + 1) (by omega) (by omega)]
            have h1 : Finset.Icc 2 (q + 3) = insert (q + 3) (Finset.Icc 2 (q + 2)) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have h2 : Finset.Icc 2 (q + 2) = insert (q + 2) (Finset.Icc 2 (q + 1)) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [h1, Finset.sum_insert (by simp)]
            rw [h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
            simp only [Nat.sub_self, show q + 3 - (q + 2) = 1 by omega, legGreen, mul_one]
            have hsum_eq :
                (((2 * (q + 3) - 1 : ℕ) : ℝ) * x *
                    (∑ j ∈ Finset.Icc 2 (q + 1), legStepErr j * legGreen x j (q + 2 - j)) -
                  ((q + 2 : ℕ) : ℝ) *
                    (∑ j ∈ Finset.Icc 2 (q + 1), legStepErr j * legGreen x j (q + 1 - j))) /
                  ((q + 3 : ℕ) : ℝ) =
                ∑ j ∈ Finset.Icc 2 (q + 1), legStepErr j * legGreen x j (q + 3 - j) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hle : j ≤ q + 1 := (Finset.mem_Icc.mp hj).2
              set d := q + 1 - j
              have hd1 : q + 2 - j = d + 1 := by omega
              have hd2 : q + 3 - j = d + 2 := by omega
              have hj1 : j + d + 1 = q + 2 := by omega
              have hj2 : j + d + 2 = q + 3 := by omega
              rw [hd1, hd2]
              simp only [legGreen, hj1, hj2]
              ring
            have hq2_term : ((2 * (q + 3) - 1 : ℕ) : ℝ) * x * legStepErr (q + 2) / ((q + 3 : ℕ) : ℝ) =
                legStepErr (q + 2) * (((2 * (q + 2 + 1) - 1 : ℕ) : ℝ) * x / ((q + 2 + 1 : ℕ) : ℝ)) := by
              ring
            have hne : ((q + 3 : ℕ) : ℝ) ≠ 0 := by positivity
            have hsplit : (((2 * (q + 3) - 1 : ℕ) : ℝ) * x *
                (legStepErr (q + 2) + ∑ j ∈ Finset.Icc 2 (q + 1), legStepErr j * legGreen x j (q + 2 - j)) -
                ((q + 2 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 2 (q + 1), legStepErr j * legGreen x j (q + 1 - j)) /
                ((q + 3 : ℕ) : ℝ) =
                ((2 * (q + 3) - 1 : ℕ) : ℝ) * x * legStepErr (q + 2) / ((q + 3 : ℕ) : ℝ) +
                (((2 * (q + 3) - 1 : ℕ) : ℝ) * x *
                    (∑ j ∈ Finset.Icc 2 (q + 1), legStepErr j * legGreen x j (q + 2 - j)) -
                  ((q + 2 : ℕ) : ℝ) *
                    (∑ j ∈ Finset.Icc 2 (q + 1), legStepErr j * legGreen x j (q + 1 - j))) /
                  ((q + 3 : ℕ) : ℝ) := by ring
            rw [hsplit, hsum_eq, hq2_term]; ring
      change |e (r + 2)| ≤ 4.01 * C ^ 2 * u * ((r + 2 : ℕ) : ℝ) ^ 2
      rw [hdecomp (r + 2) le_rfl]
      have hsum_tri : 2 * ∑ j ∈ Finset.Icc 2 (r + 2), ((r + 2 - j + 1 : ℕ) : ℝ) =
          ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) := by
        have hbij : ∑ j ∈ Finset.Icc 2 (r + 2), ((r + 2 - j + 1 : ℕ) : ℝ) =
            ∑ j ∈ Finset.Ico 1 (r + 2), ((r + 2 : ℕ) - j : ℝ) := by
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_Ico]; omega
          · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro i hi; simp only [Finset.mem_Ico] at hi
            exact ⟨i + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro j hj; simp only [Finset.mem_Icc] at hj
            have h1 : r + 2 - j + 1 = r + 2 - (j - 1) := by omega
            rw [h1]; push_cast [Nat.cast_sub (show j - 1 ≤ r + 2 by omega)]; rfl
        rw [hbij]; exact sum_Ico_one_sub (r + 2)
      calc |∑ j ∈ Finset.Icc 2 (r + 2), legStepErr j * legGreen x j (r + 2 - j)|
          ≤ ∑ j ∈ Finset.Icc 2 (r + 2), |legStepErr j| * |legGreen x j (r + 2 - j)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
            refine Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j ∈ Finset.Icc 2 (r + 2),
              (8.001 * C * u) * (((r + 2 - j + 1 : ℕ) : ℝ) * C) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have ⟨hj2, hjr⟩ := Finset.mem_Icc.mp hj
            have hG := abs_legGreen_growth hy0 (by omega : 1 ≤ j) (by omega : r + 2 - j ≤ 100) hxb
            have hcast : ((r + 2 - j : ℕ) : ℝ) + 1 = ((r + 2 - j + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [hcast] at hG
            exact mul_le_mul (hstep j hj2 hjr).2 hG (abs_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hC1])) hup.le)
        _ = (8.001 * C ^ 2 * u) * ∑ j ∈ Finset.Icc 2 (r + 2), ((r + 2 - j + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = (4.0005 * C ^ 2 * u) * (((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1)) := by
            linear_combination (4.0005 * C ^ 2 * u) * hsum_tri
        _ ≤ 4.01 * C ^ 2 * u * ((r + 2 : ℕ) : ℝ) ^ 2 := by
            have hn : (0 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
            have hpos_cu : 0 ≤ C ^ 2 * u := mul_nonneg (sq_nonneg C) hup.le
            have hquad : 4.0005 * (((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1)) ≤
                4.01 * ((r + 2 : ℕ) : ℝ) ^ 2 := by nlinarith only [hn]
            calc (4.0005 * C ^ 2 * u) * (((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1))
                = (C ^ 2 * u) * (4.0005 * (((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1))) := by ring
              _ ≤ (C ^ 2 * u) * (4.01 * ((r + 2 : ℕ) : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left hquad hpos_cu
              _ = 4.01 * C ^ 2 * u * ((r + 2 : ℕ) : ℝ) ^ 2 := by ring

end NSOrbit.Rnd251Main

namespace NSOrbit

theorem rnd_251 : RND_251 := by
  intro M L x' k y hk hx' hy0 hy hxb hdiv
  have hT := Rnd251Main.chebyshev_bound M x' y hx' hy0 hy hxb k hk
  have hP := Rnd251Main.legendre_bound M L x' y hx' hy0 hy hxb hdiv k hk
  exact ⟨hT.1, hP.1, hT.2, hP.2⟩

end NSOrbit
