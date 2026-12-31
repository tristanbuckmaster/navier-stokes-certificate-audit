import Audit.Common.Lengths.Parts

/-!
# Part A, third statement: `analyse_samples` upwards (`AnalyseStatement`)

Page `Common/Lengths.md`. Upper sides for what `analyse_samples` (`orbit/box.py:519-527`) computes: the coefficients
(the product `y[0] @ D`, then the quotient by `nS`) and the number `err2`. `analyse_upper` asks for the bound of the
matrix only at the entries that are finite, since this is all that the test of `test_field_analysis` gives; an entry of
`amp` is bounded if it is finite (and `val` of a word that is not finite is 0).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.box

namespace Common.Lengths

/-- A quotient by the number 0 of Python is never finite. -/
private lemma div_zero_not_fin (M : ArithModel) {x q : Float64Val}
    (h : q ∈ torch_div_number M x (lit M ((0 : ℕ) : ℝ))) : ¬q.IsFin := by
  have z : lit M ((0 : ℕ) : ℝ) = float64Zero := by
    have e := lit_exact M (x := ((0 : ℕ) : ℝ)) (isFloat64_natCast (by norm_num))
    exact eq_of_isFin_val e.1 (by trivial) (by rw [e.2, Nat.cast_zero]; rfl)
  have d : ∀ a : Float64Val, ¬(M.div_rn a float64Zero).IsFin := by
    intro a f
    obtain ⟨w, hw, ez⟩ := exists_finite_of_isFin (show float64Zero.IsFin from trivial)
    have w0 : w = 0 := by
      have h : float64Zero.val = 0 := rfl
      rw [ez] at h
      exact h
    subst w0
    rw [ez] at f
    cases a with
    | finite v hv =>
      by_cases v0 : v = 0
      · subst v0
        rw [M.div_rn_fin_zero_zero] at f
        exact f
      · rcases M.div_rn_fin_zero_ne v hv hw v0 with e | e <;> (rw [e] at f; exact f)
    | posInf =>
      rcases M.div_rn_posInf_zero hw with e | e <;> (rw [e] at f; exact f)
    | negInf =>
      rcases M.div_rn_negInf_zero hw with e | e <;> (rw [e] at f; exact f)
    | nan => rw [M.div_rn_nan_left] at f; exact f
  intro f
  rcases h with rfl | rfl
  · rw [z] at f
    exact d _ (mul_rn_isFin_args M f).2
  · rw [z] at f
    exact d _ f

/-- The root of the mean of the squares of `nS` numbers of size at most `E`, as the program computes it. -/
private lemma root_mean (M : ArithModel) {nS R : ℕ} (n0 : 0 < nS) (small : nS ≤ 2 * 10 ^ 8)
    {rows : Fin R → Fin nS → Float64Val} {s : Fin R → Float64Val} (hs : s ∈ row_square M rows) (ν : Fin R)
    {q : Float64Val} (hq : q ∈ torch_div_number M (s ν) (lit M nS)) {E : ℝ} (E1 : 1 ≤ E)
    (bound : ∀ k, (rows ν k).IsFin → |(rows ν k).val| ≤ E) (f : (M.sqrt_rn q).IsFin) :
    |(M.sqrt_rn q).val| ≤ 1001 / 1000 * E := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have e0 := etaMin_pos
  have e1 : etaMin ≤ 1 / 10 ^ 15 := by
    refine le_trans (b := (2 : ℝ) ^ (-60 : ℤ)) (zpow_le_zpow_right₀ one_le_two (by norm_num)) ?_
    rw [zpow_neg]; norm_num
  have qf := (sqrt_rn_isFin_args M f).1
  obtain ⟨sf, dq⟩ := div_number M n0 (small.trans (by norm_num)) hq qf
  obtain ⟨-, con⟩ := row_square.contract M hs small ν
  obtain ⟨rf, err, -⟩ := con sf
  have nR : (0 : ℝ) < nS := by exact_mod_cast n0
  have nR1 : (1 : ℝ) ≤ nS := by exact_mod_cast n0
  have nR2 : (nS : ℝ) ≤ 2 * 10 ^ 8 := by exact_mod_cast small
  set X := ∑ k, (rows ν k).val ^ 2 with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have E0 : 0 ≤ E := zero_le_one.trans E1
  have E2 : 1 ≤ E ^ 2 := one_le_pow₀ E1
  have XE : X ≤ nS * E ^ 2 := by
    have h : X ≤ ∑ _k : Fin nS, E ^ 2 := Finset.sum_le_sum fun k _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (bound k (rf k)) 2
    simpa using h
  have pw : (1 + u) ^ nS - 1 ≤ 1 / 10 ^ 6 := by
    have h1 : (1 + u) ^ nS ≤ Real.exp (nS * u) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) nS
    have nu : (nS : ℝ) * u ≤ 1 / 10 ^ 7 :=
      (mul_le_mul_of_nonneg_right nR2 u0).trans (by unfold u; norm_num)
    have nu0 : 0 ≤ (nS : ℝ) * u := mul_nonneg nR.le u0
    have h2 := Real.abs_exp_sub_one_le (x := nS * u) (by rw [abs_of_nonneg nu0]; linarith)
    rw [abs_of_nonneg nu0] at h2
    have h3 := le_abs_self (Real.exp (nS * u) - 1)
    linarith
  have tail : 101 / 100 * (nS : ℝ) * 2 ^ (-1075 : ℤ) ≤ nS / 10 ^ 7 := by
    have h : (101 / 100 : ℝ) * 2 ^ (-1075 : ℤ) ≤ 1 / 10 ^ 7 := by
      have h' : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-30 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      have h'' : (101 / 100 : ℝ) * 2 ^ (-30 : ℤ) ≤ 1 / 10 ^ 7 := by rw [zpow_neg]; norm_num
      exact (mul_le_mul_of_nonneg_left h' (by norm_num)).trans h''
    have := mul_le_mul_of_nonneg_left h nR.le
    linarith
  have sv : (s ν).val ≤ nS * (E ^ 2 * (1 + 1 / 10 ^ 5)) := by
    have h1 := (abs_le.1 err).2
    have h2 := mul_le_mul pw XE X0 (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 6)
    have h3 : (nS : ℝ) * 1 ≤ nS * E ^ 2 := mul_le_mul_of_nonneg_left E2 nR.le
    have nE : 0 ≤ (nS : ℝ) * E ^ 2 := mul_nonneg nR.le (sq_nonneg _)
    linarith only [h1, h2, h3, tail, XE, nE]
  have sa : |(s ν).val / nS| ≤ E ^ 2 * (1 + 1 / 10 ^ 4) - 1 / 10 ^ 6 := by
    have sn : NonNegOrInf (s ν) := (row_square.contract M hs small ν).1
    have s0 := sn.2 sf
    rw [abs_of_nonneg (div_nonneg s0 nR.le), div_le_iff₀ nR]
    have h : E ^ 2 * (1 + 1 / 10 ^ 5) ≤ E ^ 2 * (1 + 1 / 10 ^ 4) - 1 / 10 ^ 6 := by linarith only [E2]
    have := mul_le_mul_of_nonneg_left h nR.le
    linarith only [sv, this]
  have qv : q.val ≤ (E * (1 + 1 / 10 ^ 4)) ^ 2 := by
    have h1 := abs_sub_abs_le_abs_sub q.val ((s ν).val / nS)
    have h2 : (2 * u + u ^ 2) ≤ 1 / 10 ^ 9 := by unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg ((s ν).val / nS))
    have h4 := le_abs_self q.val
    have e : (E * (1 + 1 / 10 ^ 4)) ^ 2 = E ^ 2 * (1 + 1 / 10 ^ 4) ^ 2 := by ring
    have e' : E ^ 2 * (1 + 1 / 10 ^ 4) * (1 + 1 / 10 ^ 9) ≤ E ^ 2 * (1 + 1 / 10 ^ 4) ^ 2 := by
      have : (1 + 1 / 10 ^ 4 : ℝ) * (1 + 1 / 10 ^ 9) ≤ (1 + 1 / 10 ^ 4) ^ 2 := by norm_num
      have := mul_le_mul_of_nonneg_left this (sq_nonneg E)
      linarith only [this]
    rw [e]
    have a0 := abs_nonneg ((s ν).val / nS)
    linarith only [h1, h3, h4, dq, sa, e', e1, E2, a0]
  have rv : (M.sqrt_rn q).val = M.rn (Real.sqrt q.val) := sqrt_rn_val M f
  have sq : Real.sqrt q.val ≤ E * (1 + 1 / 10 ^ 4) := by
    rw [Real.sqrt_le_left (by positivity)]; exact qv
  rw [rv]
  refine (rn_abs_le M _).trans ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := mul_le_mul (show 1 + u ≤ 1 + 1 / 10 ^ 9 by linarith) sq (Real.sqrt_nonneg _) (by norm_num)
  linarith only [h, e1, E1]

/-- The allowance of line 525 is small. -/
private lemma allowance_hi (M : ArithModel) {pw al : Float64Val} {nS K : ℕ} (small : nS ≤ 2 * 10 ^ 8)
    (Ks : K ≤ 40401) (hpw : pw ∈ Lib.rel True (2 * u) (Real.sqrt ((K * 2 : ℕ) : ℝ)))
    (hal : al = M.mul_rn (M.mul_rn pw (M.add_rn (M.mul_rn (lit M (101 / 100)) (lit M nS)) (lit M 4)))
      (lit M (2 ^ (-53 : ℤ)))) :
    |al.val| ≤ 1 / 10 ^ 4 := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have e0 := etaMin_pos
  have e1 : etaMin ≤ 1 / 10 ^ 30 := by
    refine le_trans (b := (2 : ℝ) ^ (-100 : ℤ)) (zpow_le_zpow_right₀ one_le_two (by norm_num)) ?_
    rw [zpow_neg]; norm_num
  have KR : (K : ℝ) ≤ 40401 := by exact_mod_cast Ks
  have nR : (nS : ℝ) ≤ 2 * 10 ^ 8 := by exact_mod_cast small
  have big40 : (10 : ℝ) ^ 40 ≤ big := by
    unfold big
    calc (10 : ℝ) ^ 40 ≤ (2 ^ 4) ^ 40 := pow_le_pow_left₀ (by norm_num) (by norm_num) 40
      _ = 2 ^ 160 := (pow_mul 2 4 40).symm
      _ ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (2 : ℝ) ^ (1000 : ℤ) := (zpow_natCast 2 1000).symm
  have root : Real.sqrt ((K * 2 : ℕ) : ℝ) ≤ 285 := by
    rw [Real.sqrt_le_left (by norm_num)]; push_cast; linarith
  have r0 := Real.sqrt_nonneg ((K * 2 : ℕ) : ℝ)
  have pwv : pw.IsFin ∧ |pw.val - Real.sqrt ((K * 2 : ℕ) : ℝ)| ≤ 2 * u * |Real.sqrt ((K * 2 : ℕ) : ℝ)| := by
    refine hpw trivial ?_ ?_
    · rcases Nat.eq_zero_or_pos K with h | h
      · exact Or.inl (by rw [h]; simp)
      · refine Or.inr (le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) ?_)
        rw [abs_of_nonneg r0]
        refine Real.le_sqrt_of_sq_le ?_
        have : (1 : ℝ) ≤ K := by exact_mod_cast h
        push_cast; linarith
    · rw [abs_of_nonneg r0]
      refine root.trans ?_
      have := le_omegaMax_of_le (x := 2 * 285)
        (le_trans (by norm_num : (2 : ℝ) * 285 ≤ 2 ^ (12 : ℤ)) (pow2_le (by norm_num)))
      linarith
  have P : Le pw 286 := by
    refine ⟨pwv.1, ?_⟩
    have h1 := abs_sub_abs_le_abs_sub pw.val (Real.sqrt ((K * 2 : ℕ) : ℝ))
    have h2 := pwv.2
    rw [abs_of_nonneg r0] at h1 h2
    have h3 := mul_le_mul (show 2 * u ≤ 1 / 1000 by linarith) root r0 (by norm_num)
    linarith
  have lits : ∀ x B : ℝ, |x| ≤ B → B ≤ 10 → Le (lit M x) (B + 1 / 100) := by
    intro x B hx hB
    have h10 : (10 : ℝ) ≤ omegaMax := by
      have h := le_omegaMax_of_le (x := 10) (le_trans (by norm_num : (10 : ℝ) ≤ 2 ^ (4 : ℤ)) (pow2_le (by norm_num)))
      exact h
    obtain ⟨f, v⟩ := lit_val M (x := x) (hx.trans (hB.trans h10))
    refine ⟨f, ?_⟩
    rw [v]
    refine (rn_abs_le M x).trans ?_
    have := mul_le_mul (show 1 + u ≤ 1 + 1 / 10 ^ 9 by linarith) hx (abs_nonneg _) (by norm_num)
    linarith
  have c1 : Le (lit M (101 / 100)) (102 / 100) :=
    (lits (101 / 100) (101 / 100) (by rw [abs_of_nonneg (by norm_num)]) (by norm_num)).mono (by norm_num)
  have c4 : Le (lit M 4) (401 / 100) :=
    (lits 4 4 (by rw [abs_of_nonneg (by norm_num)]) (by norm_num)).mono (by norm_num)
  have c53 : Le (lit M (2 ^ (-53 : ℤ))) (2 ^ (-53 : ℤ)) := by
    have l := lit_exact M (x := (2 : ℝ) ^ (-53 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num))
    exact ⟨l.1, by rw [l.2, abs_of_nonneg (by positivity)]⟩
  have cn : Le (lit M nS) (2 * 10 ^ 8) := by
    have l := lit_exact M (x := (nS : ℝ)) (isFloat64_natCast (by omega))
    exact ⟨l.1, by rw [l.2, abs_of_nonneg (Nat.cast_nonneg _)]; exact nR⟩
  have m1 := (mul_rn_le M c1 cn (le_trans (by norm_num) big40)).mono
    (show (1 + u) * (102 / 100 * (2 * 10 ^ 8)) + etaMin ≤ 205 * 10 ^ 6 by
      have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 1 + 1 / 10 ^ 9 by linarith)
        (show (0 : ℝ) ≤ 102 / 100 * (2 * 10 ^ 8) by norm_num)
      linarith)
  have m2 := (add_rn_le M m1 c4 (le_trans (by norm_num) big40)).1.mono
    (show (1 + u) * (205 * 10 ^ 6 + 401 / 100) ≤ 206 * 10 ^ 6 by
      have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 1 + 1 / 10 ^ 9 by linarith)
        (show (0 : ℝ) ≤ 205 * 10 ^ 6 + 401 / 100 by norm_num)
      linarith)
  have m3 := (mul_rn_le M P m2 (le_trans (by norm_num) big40)).mono
    (show (1 + u) * (286 * (206 * 10 ^ 6)) + etaMin ≤ 6 * 10 ^ 10 by
      have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 1 + 1 / 10 ^ 9 by linarith)
        (show (0 : ℝ) ≤ 286 * (206 * 10 ^ 6) by norm_num)
      linarith)
  have q53 : (6 * 10 ^ 10 : ℝ) * 2 ^ (-53 : ℤ) ≤ 8 / 10 ^ 6 := by rw [zpow_neg]; norm_num
  have q530 : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) := by positivity
  have m4 := mul_rn_le M m3 c53 (le_trans (q53.trans (by norm_num)) (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 40) big40))
  rw [hal]
  refine m4.2.trans ?_
  have := mul_le_mul (show 1 + u ≤ 1 + 1 / 10 ^ 9 by linarith) q53 (mul_nonneg (by norm_num) q530)
    (by norm_num : (0 : ℝ) ≤ 1 + 1 / 10 ^ 9)
  linarith

/-- **`analyse_samples` upwards.** -/
theorem analyse_upper (M M0 : ArithModel) (lastError : List Bool → Prog ℤ)
    (last : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    {R nS K : ℕ} (y : Fin R → Fin nS → RealBall) (D : Fin nS → Fin (K * 2) → Float64Val)
    (amp : Fin R → Fin (K * 2) → Float64Val) (e : Fin R → Float64Val) (B : ℝ) (small : nS ≤ 2 * 10 ^ 8)
    (Ks : K ≤ 40401) (B1 : 1 ≤ B) (BT : B ≤ 10 ^ 90) (hy : ∀ ν s, BoundR (y ν s) B)
    (hD : ∀ s t, (D s t).IsFin → |(D s t).val| ≤ 102 / 100) (result : (amp, e) ∈ analyse_samples M M0 lastError y D) :
    (∀ ν t, (amp ν t).IsFin → |(amp ν t).val| ≤ 11 / 10 * B) ∧
      ∀ ν, NonNegOrInf (e ν) ∧ ((e ν).IsFin → (e ν).val ≤ (102 / 100 * B) ^ 2) := by
  rw [analyse_samples_def] at result
  obtain ⟨P, hP, result⟩ := Prog.mem_bind.1 result
  obtain ⟨amp', hamp, result⟩ := Prog.mem_bind.1 result
  obtain ⟨sr, hsr, result⟩ := Prog.mem_bind.1 result
  obtain ⟨qr, hqr, result⟩ := Prog.mem_bind.1 result
  obtain ⟨sh, hsh, result⟩ := Prog.mem_bind.1 result
  obtain ⟨qh, hqh, result⟩ := Prog.mem_bind.1 result
  obtain ⟨pw, hpw, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  obtain ⟨rfl, rfl⟩ := result
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have e0 := etaMin_pos
  have e1 : etaMin ≤ 1 / 10 ^ 30 := by
    refine le_trans (b := (2 : ℝ) ^ (-100 : ℤ)) (zpow_le_zpow_right₀ one_le_two (by norm_num)) ?_
    rw [zpow_neg]; norm_num
  have B0 : 0 ≤ B := zero_le_one.trans B1
  refine ⟨fun ν t f => ?_, fun ν => ?_⟩
  · rcases Nat.eq_zero_or_pos nS with n0 | n0
    · subst n0
      exact absurd f (div_zero_not_fin M (hamp ν t))
    have nR : (0 : ℝ) < nS := by exact_mod_cast n0
    have nR2 : (nS : ℝ) ≤ 2 * 10 ^ 8 := by exact_mod_cast small
    let Q : Fin R → Fin (K * 2) → Float64Val := P
    obtain ⟨Pf, dv⟩ : (Q ν t).IsFin ∧
        |(amp ν t).val - (Q ν t).val / nS| ≤ (2 * u + u ^ 2) * |(Q ν t).val / nS| + etaMin :=
      div_number M n0 (small.trans (by norm_num)) (hamp ν t) f
    have prod := arith.fma_products.product.contract M0 lastError hP (show nS < 2 ^ 50 by omega) last kept
    have b := prod ν t 0 (by simp [arith.kernels.fma_product.width, arith.fma_products.is_complex_of])
    have Df : ∀ s, (D s t).IsFin := fun s => ((b.finite Pf s).2).1
    have one := b.one_real (fun s => Or.inl (by
      simp [arith.fma_products.as_complex, float64Zero, Float64Val.val])) Pf
    have e1' : arith.fma_products.size_sum false 0
        (fun q => arith.fma_products.as_complex (k := .real) ((y ν q).hi : Float64Val))
        (fun q => arith.fma_products.as_complex (k := .real) (D q t)) = ∑ s, |(y ν s).hi.val * (D s t).val| := by
      simp [arith.fma_products.size_sum, arith.kernels.fma_product.width, arith.kernels.fma_product.term,
        arith.kernels.fma_product.factors, arith.fma_products.as_complex]
    have e2' : arith.fma_products.exact_sum false 0
        (fun q => arith.fma_products.as_complex (k := .real) ((y ν q).hi : Float64Val))
        (fun q => arith.fma_products.as_complex (k := .real) (D q t)) = ∑ s, (y ν s).hi.val * (D s t).val := by
      rw [arith.fma_products.exact_sum_real]; rfl
    have Perr : |(Q ν t).val - ∑ s, (y ν s).hi.val * (D s t).val|
        ≤ arith.fma_products.gamma nS * ∑ s, |(y ν s).hi.val * (D s t).val| + 2 * (nS : ℕ) * etaMin := by
      rw [← e1', ← e2']
      exact one
    set S := ∑ s, |(y ν s).hi.val * (D s t).val| with hS
    have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have SB : S ≤ nS * (B * (102 / 100)) := by
      have h : S ≤ ∑ _s : Fin nS, B * (102 / 100) := Finset.sum_le_sum fun s _ => by
        rw [abs_mul]
        obtain ⟨-, -, -, r0, size⟩ := hy ν s
        unfold sizeR at size
        refine mul_le_mul ?_ (hD s t (Df s)) (abs_nonneg _) B0
        linarith [abs_nonneg (y ν s).lo.val]
      simpa using h
    have g : arith.fma_products.gamma nS ≤ 1 / 10 ^ 6 := by
      unfold arith.fma_products.gamma
      have nu : (nS : ℝ) * u ≤ 1 / 10 ^ 7 :=
        (mul_le_mul_of_nonneg_right nR2 u0).trans (by unfold u; norm_num)
      rw [div_le_iff₀ (by linarith)]
      linarith
    have sumle : |∑ s, (y ν s).hi.val * (D s t).val| ≤ S := Finset.abs_sum_le_sum_abs _ _
    have Pb : |(Q ν t).val| ≤ nS * (103 / 100 * B) := by
      have h1 := abs_sub_abs_le_abs_sub (Q ν t).val (∑ s, (y ν s).hi.val * (D s t).val)
      have h2 := mul_le_mul_of_nonneg_right g S0
      have nB : (nS : ℝ) * 1 ≤ nS * B := mul_le_mul_of_nonneg_left B1 nR.le
      have ne : (nS : ℝ) * etaMin ≤ nS * (1 / 10 ^ 30) := mul_le_mul_of_nonneg_left e1 nR.le
      have nB0 : 0 ≤ (nS : ℝ) * B := mul_nonneg nR.le B0
      linarith only [h1, h2, Perr, sumle, SB, nB, ne, nB0]
    have Pq : |(Q ν t).val / nS| ≤ 103 / 100 * B := by
      rw [abs_div, abs_of_pos nR, div_le_iff₀ nR, mul_comm (103 / 100 * B)]
      exact Pb
    have h1 := abs_sub_abs_le_abs_sub (amp ν t).val ((Q ν t).val / nS)
    have h2 : (2 * u + u ^ 2) ≤ 1 / 10 ^ 9 := by unfold u; norm_num
    have h3 := mul_le_mul h2 Pq (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 9)
    linarith only [h1, h3, dv, Pq, e1, B1]
  · dsimp only
    obtain ⟨al, hal⟩ : ∃ al, al = M.mul_rn (M.mul_rn pw (M.add_rn (M.mul_rn (lit M (101 / 100)) (lit M nS))
      (lit M 4))) (lit M (2 ^ (-53 : ℤ))) := ⟨_, rfl⟩
    rw [← hal]
    obtain ⟨z, hz⟩ : ∃ z, z = M.add_rn (M.sqrt_rn (qr ν)) (M.mul_rn (M.sqrt_rn (qh ν)) al) := ⟨_, rfl⟩
    rw [← hz]
    refine ⟨nonNegOrInf_sq M z, fun ef => ?_⟩
    have zf := (mul_rn_isFin_args M ef).1
    have zf' := zf
    rw [hz] at zf'
    have h1 := add_rn_isFin_args M zf'
    have h2 := mul_rn_isFin_args M h1.2
    rcases Nat.eq_zero_or_pos nS with n0 | n0
    · subst n0
      exact absurd (sqrt_rn_isFin_args M h1.1).1 (div_zero_not_fin M (hqr ν))
    have rr : |(M.sqrt_rn (qr ν)).val| ≤ 1001 / 1000 * (B * (1 + 1 / 10 ^ 6)) := by
      refine root_mean M n0 small hsr ν (hqr ν) (le_trans B1 (le_mul_of_one_le_right B0 (by norm_num))) ?_ h1.1
      intro s f
      obtain ⟨-, -, -, r0, size⟩ := hy ν s
      unfold sizeR at size
      have a := add_rn_isFin_args M f
      rw [add_rn_val M f]
      refine (rn_abs_le M _).trans ?_
      have lv : (y ν s).lo.abs.val = |(y ν s).lo.val| := val_abs _
      rw [lv]
      have h : |(|(y ν s).lo.val| + (y ν s).rad.val)| ≤ B := by
        rw [abs_of_nonneg (add_nonneg (abs_nonneg _) r0)]
        linarith [abs_nonneg (y ν s).hi.val]
      have := mul_le_mul (show 1 + u ≤ 1 + 1 / 10 ^ 9 by linarith) h (abs_nonneg _) (by norm_num)
      linarith only [this, e1, B1]
    have rh : |(M.sqrt_rn (qh ν)).val| ≤ 1001 / 1000 * B := by
      refine root_mean M n0 small hsh ν (hqh ν) B1 (fun s _ => ?_) h2.1
      obtain ⟨-, -, -, r0, size⟩ := hy ν s
      unfold sizeR at size
      linarith [abs_nonneg (y ν s).lo.val]
    have av := allowance_hi M small Ks hpw hal
    have big100 : (10 : ℝ) ^ 100 ≤ big := by
      unfold big
      calc (10 : ℝ) ^ 100 ≤ (2 ^ 4) ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
        _ = 2 ^ 400 := (pow_mul 2 4 100).symm
        _ ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ (1000 : ℤ) := (zpow_natCast 2 1000).symm
    have B90 : 2 * B ≤ 10 ^ 100 := le_trans (by linarith) (show 2 * (10 : ℝ) ^ 90 ≤ 10 ^ 100 by norm_num)
    have w := mul_rn_le M (a := M.sqrt_rn (qh ν)) (b := al) ⟨h2.1, rh⟩ ⟨h2.2, av⟩ (by
      refine le_trans ?_ big100
      linarith)
    have w' : Le (M.mul_rn (M.sqrt_rn (qh ν)) al) (B / 1000) := by
      refine w.mono ?_
      have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 1 + 1 / 10 ^ 9 by linarith)
        (show 0 ≤ 1001 / 1000 * B * (1 / 10 ^ 4) by positivity)
      linarith only [this, e1, B1]
    have zz := (add_rn_le M ⟨h1.1, rr⟩ w' (by
      refine le_trans ?_ big100
      linarith)).1
    have zv : |z.val| ≤ 1005 / 1000 * B := by
      rw [hz]
      refine zz.2.trans ?_
      have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 1 + 1 / 10 ^ 9 by linarith)
        (show 0 ≤ 1001 / 1000 * (B * (1 + 1 / 10 ^ 6)) + B / 1000 by positivity)
      linarith only [this, B1]
    rw [mul_rn_val M ef]
    refine (le_abs_self _).trans ((rn_abs_le M _).trans ?_)
    rw [abs_mul]
    have sq := mul_le_mul zv zv (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 1005 / 1000 * B)
    have := mul_le_mul (show 1 + u ≤ 1 + 1 / 10 ^ 9 by linarith) sq (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by norm_num : (0 : ℝ) ≤ 1 + 1 / 10 ^ 9)
    have B2 : 1 ≤ B ^ 2 := one_le_pow₀ B1
    have e : (102 / 100 * B) ^ 2 = (102 / 100) ^ 2 * B ^ 2 := by ring
    have e' : (1005 / 1000 * B) * (1005 / 1000 * B) = (1005 / 1000) ^ 2 * B ^ 2 := by ring
    rw [e]
    rw [e'] at this
    linarith only [this, B2, e1]

/-- **A3.** -/
theorem analyse : AnalyseStatement := by
  intro M M0 lastError last kept R nS K y D amp e B small Ks B1 BT hy hD result
  exact analyse_upper M M0 lastError last kept y D amp e B small Ks B1 BT hy (fun s t _ => (hD s t).2) result

end Common.Lengths
