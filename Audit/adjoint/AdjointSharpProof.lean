import Audit.adjoint.AdjointSharpSteps

/-!
The proof of `cell_bounds.sharp.contract` (statement in `AdjointSharp.lean`).
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra arith.fma_products arith.kernels.fma_product


open cell_bounds in
theorem cell_bounds.sharp.contract : cell_bounds.sharp.Contract := by
  intro M lastError N1 N2 J T m nn smp fz x q A e Az ez rho diag2 diag1 h0 g wt w z xe qe W ρe N14 N24 hJ1 hJ2 hm hT
    hnn hb2 hb1 rep kept hx hq sW sZ A80 Az80 hρ hh0 hW gn hg r hr
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  unfold cell_bounds.sharp at hr
  obtain ⟨h, hh, hr⟩ := Prog.mem_bind.1 hr
  obtain ⟨s, hs, hr⟩ := Prog.mem_bind.1 hr
  have hr := Prog.mem_pure.1 hr
  have r1 : r.1 = cell_bounds.tangent_sum M rho h := by rw [hr]
  have r2 : r.2 = cell_bounds.tangent_sum M rho s := by rw [hr]
  -- one block of SHARP
  have terms := fun t => Prog.mem_bind.1 (Prog.mem_each.1 hh t)
  choose G hG hH using terms
  have J1 : J + 1 ≤ 80401 := by omega
  have half : ∀ d : Fin (J + 1), 0 < (diagKey d).1 + (diagKey d).2 ∨
      ((diagKey d).1 + (diagKey d).2 = 0 ∧ 0 ≤ (diagKey d).1) := fun d =>
    Or.inr ⟨by simp [diagKey], by simp [diagKey]⟩
  have hh := fun d : Fin (J + 1) => hExact_le hm (half d)
  have xe1 : ∀ t n, |xe t n| ≤ 1 := fun t n => by
    rw [abs_of_nonneg (hx t n).2.1]; exact (hx t n).2.2.1
  have hx' : ∀ t n, (x t n).IsFin ∧ |xe t n| ≤ 1 ∧ |(x t n).val - xe t n| ≤ 2 * u * |xe t n| := fun t n =>
    ⟨(hx t n).1, xe1 t n, by rw [abs_of_nonneg (hx t n).2.1]; exact (hx t n).2.2.2⟩
  have qe1 : ∀ t n, qe t n ≤ 1 := fun t n => by
    rw [(hq t n).2.2.1]; linarith [sq_nonneg (xe t n)]
  have hq' : ∀ t n, (q t n).IsFin ∧ 0 ≤ qe t n ∧ qe t n ≤ 1 ∧ |(q t n).val - qe t n| ≤ 2 * u * qe t n := fun t n =>
    ⟨(hq t n).1, (hq t n).2.1, qe1 t n, (hq t n).2.2.2⟩
  have zf : NonNegOrInf float64Zero := nonNegOrInf_zero
  have W'0 : ∀ t n, 0 ≤ (1 + 5 / 10 ^ 10) * W t n := fun t n => mul_nonneg (by norm_num) (hW t n).1
  have H := fun t => cell_bounds.hardy.contract M (nn t) (J + 1) (x t) (q t) (fun c n d => G t c n d)
    (fun _ _ _ => float64Zero) (fun _ => false) (fun _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero)
    h0 (wt t) (xe t) (qe t) (fun n => (1 + 5 / 10 ^ 10) * W t n) (fun c n d => (G t c n d).val) (fun _ _ _ => 0)
    (fun c d => hExact m (diagKey d) c) (hnn t) J1 (hx' t) (hq' t)
    (fun _ _ _ => ⟨zf, fun _ _ => by rw [sub_self, norm_zero, val_float64Zero]; linarith⟩)
    (fun _ _ _ pk => by simp at pk)
    (fun c d => ⟨(hh0 c d).1, ((hh d).1 c).1, ((hh d).1 c).2, (hh0 c d).2⟩)
    (fun n => ⟨W'0 t n, by
      have := (hW t n).2.1
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 + 5 / 10 ^ 10 by norm_num)
      exact this.trans (by norm_num), (hW t n).2.2.1, fun f => by
      refine le_trans ?_ ((hW t n).2.2.2 f)
      exact mul_le_of_le_one_left (W'0 t n) (pow_le_one₀ one_sub_u_nonneg one_sub_u_le_one)⟩)
    (h t) (hH t)
  -- one block of SHARP_ROUNDING
  have R := fun t => sharp_rounding_facts M (W := W t) (hnn t) (fun s n => ((sW t).1 s n).1)
    (fun s n => ((sW t).1 s n).2) (fun s n => ((sZ t).1 s n).1) (fun s n => ((sZ t).1 s n).2) gn
    (fun f => (hg f).2)
    (fun n => ⟨(hW t n).1, (hW t n).2.1, (hW t n).2.2.1, fun f => le_trans
      (le_mul_of_one_le_left (hW t n).1 (by norm_num)) ((hW t n).2.2.2 f)⟩)
    (Prog.mem_each.1 hs t)
  -- the two columns
  have low : ∀ v : Fin T → Float64Val, (∀ t, NonNegOrInf (v t)) → NonNegOrInf (cell_bounds.tangent_sum M rho v) :=
    fun v hv => (fold_low M (List.ofFn fun t => M.mul_rn (rho t) (v t)) (fun y hy => by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hy
      exact nonNegOrInf_mul_rn M (hρ t).2.1 (hv t))).1
  refine ⟨r1 ▸ low h (fun t => (H t).1), r2 ▸ low s (fun t => (R t).1), fun f1 f2 => ?_⟩
  rw [r1] at f1 ⊢
  rw [r2] at f2 ⊢
  obtain ⟨S1n, S1t, S1l⟩ := tangent_sum_low M rho h (fun t => (hρ t).2.1) (fun t => (H t).1) f1
  obtain ⟨S2n, S2t, S2l⟩ := tangent_sum_low M rho s (fun t => (hρ t).2.1) (fun t => (R t).1) f2
  have hfin : ∀ t, (h t).IsFin := fun t => (S1t t).2.1
  have sfin : ∀ t, (s t).IsFin := fun t => (S2t t).2.1
  have ρfin : ∀ t, (rho t).IsFin := fun t => (S1t t).1
  have h_nn : ∀ t, 0 ≤ (h t).val := fun t => (H t).1.2 (hfin t)
  have s_nn : ∀ t, 0 ≤ (s t).val := fun t => (R t).1.2 (sfin t)
  have Gfin : ∀ t c n d, (G t c n d).IsFin := fun t c n d =>
    (hardy_fin M (qe := qe t) (hx' t) (hq' t) (fun _ _ _ => zf) (fun _ _ _ pk => by simp at pk)
      (fun c d => (hh0 c d).1) (fun n => (hW t n).2.2.1) (hH t) (hfin t) c n d).1
  have diag := fun t c n => analysis_diagonal_bound M lastError (sharpSample M (smp t) (fz t) (x t) (q t) c) diag2
    diag1 N14 N24 hJ1 hJ2 hb2 hb1 rep kept (G t c) (Prog.mem_each.1 (hG t) c) n (fun d => Gfin t c n d)
  -- the sizes at a node
  set AV : (t : Fin T) → Fin (nn t) → ℝ := fun t n => ∑ j, (Az t j n).val with hAV
  set EV : (t : Fin T) → Fin (nn t) → ℝ := fun t n => ∑ j, (ez t j n).val with hEV
  set AA : (t : Fin T) → Fin (nn t) → ℝ := fun t n => ∑ s, (A t s n).val with hAA
  set EA : (t : Fin T) → Fin (nn t) → ℝ := fun t n => ∑ s, (e t s n).val with hEA
  have fins := fun t n => ((R t).2 (sfin t)).1 n
  have A0 : ∀ t s n, 0 ≤ (A t s n).val := fun t s n => ((sW t).1 s n).1.2 ((fins t n).1 s).1
  have e0 : ∀ t s n, 0 ≤ (e t s n).val := fun t s n => ((sW t).1 s n).2.2 ((fins t n).1 s).2
  have Az0 : ∀ t j n, 0 ≤ (Az t j n).val := fun t j n => ((sZ t).1 j n).1.2 ((fins t n).2.1 j).1
  have ez0 : ∀ t j n, 0 ≤ (ez t j n).val := fun t j n => ((sZ t).1 j n).2.2 ((fins t n).2.1 j).2
  have AV0 : ∀ t n, 0 ≤ AV t n := fun t n => Finset.sum_nonneg fun j _ => Az0 t j n
  have EV0 : ∀ t n, 0 ≤ EV t n := fun t n => Finset.sum_nonneg fun j _ => ez0 t j n
  have AA0 : ∀ t n, 0 ≤ AA t n := fun t n => Finset.sum_nonneg fun j _ => A0 t j n
  have EA0 : ∀ t n, 0 ≤ EA t n := fun t n => Finset.sum_nonneg fun j _ => e0 t j n
  have AVb : ∀ t n, AV t n ≤ 3 * 10 ^ 80 := fun t n => by
    have := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => Az80 t j n ((fins t n).2.1 j).1
    simpa using this
  have AAb : ∀ t n, AA t n ≤ 16 * 10 ^ 80 := fun t n => by
    have := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => A80 t j n ((fins t n).1 j).1
    simpa using this
  set Z : (t : Fin T) → Fin (nn t) → ℝ := fun t n => max 0 (g.val * AV t n - etaMin) with hZ
  set X : (t : Fin T) → Fin (nn t) → ℝ := fun t n => AV t n * EA t n + EV t n * AA t n + Z t n * AA t n with hX
  have X0 : ∀ t n, 0 ≤ X t n := fun t n =>
    add_nonneg (add_nonneg (mul_nonneg (AV0 t n) (EA0 t n)) (mul_nonneg (EV0 t n) (AA0 t n)))
      (mul_nonneg (le_max_left _ _) (AA0 t n))
  set τ : ℝ := 1 / 10 ^ 200 with hτ
  have τ0 : 0 ≤ τ := by positivity
  set η' : (t : Fin T) → Fin (nn t) → ℝ := fun t n => (1 + 1 / 10 ^ 10) * X t n + 2 * τ with hη'
  have η'0 : ∀ t n, 0 ≤ η' t n := fun t n => by
    have := X0 t n
    simp only [hη']; positivity
  -- the errors of the modes
  set mult : Fin (J + 1) → ℝ := fun d => if diagKey d = 0 then 1 else 2 with hmult
  have mult0 : ∀ d, 0 ≤ mult d := fun d => by simp only [hmult]; split_ifs <;> norm_num
  have box : ∀ d : Fin (J + 1), |(diagKey d).1| ≤ (J : ℤ) ∧ |(diagKey d).2| ≤ (J : ℤ) := by
    intro d
    have := d.isLt
    simp only [diagKey, abs_neg, Nat.abs_cast]
    constructor <;> exact_mod_cast (show (d : ℕ) ≤ J by omega)
  have inj : Function.Injective (diagKey (J := J)) := fun a b h => by
    have := congrArg Prod.fst h
    simp only [diagKey] at this
    exact Fin.ext (by exact_mod_cast this)
  set ε : (t : Fin T) → Fin 3 → Fin (nn t) → Fin (J + 1) → ℂ := fun t c n d =>
    gdiag (w t) (z t) (xe t) (qe t) c n d - (G t c n d).val with hε
  have epsb : ∀ t c n, ∑ d, mult d * ‖ε t c n d‖ ^ 2 ≤ η' t n ^ 2 := by
    intro t c n
    have gf : g.IsFin := (fins t n).2.2
    have gA := hg gf
    have gAb := gA_bounds (N1 := N1) (N2 := N2) N14 N24
    set D := AV t n * EA t n + EV t n * AA t n + 9 * u * (AV t n * AA t n) + 4 * etaMin * (1 + AV t n) with hD
    set Y := AV t n * AA t n + D with hY
    have D0 : 0 ≤ D := by
      have := AV0 t n; have := EV0 t n; have := AA0 t n; have := EA0 t n
      simp only [hD]; positivity
    have Y0 : 0 ≤ Y := by
      have := AV0 t n; have := AA0 t n
      simp only [hY]; positivity
    set ex : Fin N1 → Fin N2 → ℝ := fun n1 n2 =>
      gradient_transpose_exact (fun s => w t s n1 n n2) (fun j => z t j n1 n n2) (xe t n) (qe t n) c with hex
    set he : Fin N1 → Fin N2 → ℝ := fun n1 n2 => (sharpSample M (smp t) (fz t) (x t) (q t) c n1 n n2).val with hhe
    have each : ∀ n1 n2, |ex n1 n2 - he n1 n2| ≤ D ∧ |he n1 n2| ≤ Y := by
      intro n1 n2
      have samp := fun s => (sW t).2 s n ((fins t n).1 s).1 ((fins t n).1 s).2 n1 n2
      have sampz := fun j => (sZ t).2 j n ((fins t n).2.1 j).1 ((fins t n).2.1 j).2 n1 n2
      have s2 : Real.sqrt (qe t n) ^ 2 = qe t n := Real.sq_sqrt (hq t n).2.1
      have ct := gradient_transpose.contract M (wh := fun s => smp t s n1 n n2) (zh := fun j => fz t j n1 n n2)
        (xh := x t n) (qh := q t n) (w := fun s => w t s n1 n n2) (eW := fun s => (e t s n).val)
        (AW := fun s => (A t s n).val) (z := fun j => z t j n1 n n2) (eZ := fun j => (ez t j n).val)
        (AZ := fun j => (Az t j n).val) (x := xe t n) (q := qe t n) (s := Real.sqrt (qe t n)) (hx t n).2.1
        (hx t n).2.2.1 (hq t n).2.1 (qe1 t n) s2 (hx t n).2.2.2 (hq t n).2.2.2 (fun s f => (samp s).2.2 f)
        (fun s => (samp s).1) (fun s => (samp s).2.1) (fun j f => (sampz j).2.2 f) (fun j => (sampz j).1)
        (fun j => (sampz j).2.1) (fun s => e0 t s n) (fun j => ez0 t j n)
      have fin : (gradient_transpose M (fun s => smp t s n1 n n2) (fun j => fz t j n1 n n2) (x t n) (q t n)
          c).IsFin := (diag t c n).1 n1 n2
      have err := (ct.2 c fin).2
      have tw : ∀ v : Fin 16 → ℝ, (∀ i, 0 ≤ v i) → twelve v ≤ ∑ i, v i := by
        intro v v0
        unfold twelve
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        have e1 : (Fin.succ 0 : Fin 16) = 1 := rfl
        simp only [← add_assoc]
        change v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 10 + v 11 + v 15 ≤
          v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 + v 12 + v 13 + v 14 + v 15
        linarith only [v0 9, v0 12, v0 13, v0 14]
      have twA : twelve (fun s => (A t s n).val) ≤ AA t n := tw _ fun s => A0 t s n
      have twe : twelve (fun s => (e t s n).val) ≤ EA t n := tw _ fun s => e0 t s n
      have AVs : (Az t 0 n).val + (Az t 1 n).val + (Az t 2 n).val = AV t n := by
        simp only [hAV, Fin.sum_univ_three]
      have EVs : (ez t 0 n).val + (ez t 1 n).val + (ez t 2 n).val = EV t n := by
        simp only [hEV, Fin.sum_univ_three]
      have eta72 : (2 : ℝ) ^ (-1072 : ℤ) = 4 * etaMin := by
        rw [etaMin_eq, show (-1072 : ℤ) = 2 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
          show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
      rw [AVs, EVs, eta72] at err
      have d : |he n1 n2 - ex n1 n2| ≤ D := by
        refine err.trans ?_
        have h1 := mul_le_mul_of_nonneg_left twe (AV0 t n)
        have h2 := mul_le_mul_of_nonneg_left twA (EV0 t n)
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left twA (AV0 t n))
          (show 0 ≤ 9 * u by linarith)
        simp only [hD]
        linarith only [h1, h2, h3]
      have size : |ex n1 n2| ≤ AV t n * AA t n := by
        have h := exact_size (AW := fun s => (A t s n).val) (AZ := fun j => (Az t j n).val) (hx t n).2.1
          (hx t n).2.2.1 (hq t n).2.1 (qe1 t n) (fun s => (samp s).1) (fun j => (sampz j).1) c
        rw [AVs] at h
        exact h.trans (mul_le_mul_of_nonneg_left twA (AV0 t n))
      refine ⟨by rw [abs_sub_comm]; exact d, ?_⟩
      have := abs_sub_abs_le_abs_sub (he n1 n2) (ex n1 n2)
      simp only [hY]
      linarith
    set c0 : Fin (J + 1) → ℂ := fun d => TwoStep.coeff he (diagKey d).1 (diagKey d).2 with hc0
    set u1 : Fin (J + 1) → ℂ := fun d => TwoStep.coeff ex (diagKey d).1 (diagKey d).2 - c0 d with hu1
    set u2 : Fin (J + 1) → ℂ := fun d => (G t c n d).val - c0 d with hu2
    set nrm : (Fin (J + 1) → ℂ) → ℝ := fun v => Real.sqrt (∑ d, mult d * ‖v d‖ ^ 2) with hnrm
    have n1' : nrm u1 ≤ D := by
      have e : ∀ d, u1 d = TwoStep.coeff (fun n1 n2 => ex n1 n2 - he n1 n2) (diagKey d).1 (diagKey d).2 :=
        fun d => by simp only [hu1, hc0]; rw [coeff_sub]
      simp only [hnrm, e, hmult]
      exact modes_fin hJ1 hJ2 _ D D0 (fun n1 n2 => (each n1 n2).1) diagKey inj box half
    have n2' : nrm u2 ≤ (cell_bounds.gA N1 N2 - 66 * u) * Y + diagTiny :=
      (diag t c n).2 Y Y0 (fun n1 n2 => (each n1 n2).2)
    have n12 : nrm (ε t c n) ≤ nrm u1 + nrm u2 :=
      mink_norm mult u1 u2 (ε t c n) mult0 (fun d => by
        have e : ε t c n d = u1 d - u2 d := by
          simp only [hε, hu1, hu2]
          change TwoStep.coeff ex (diagKey d).1 (diagKey d).2 - (G t c n d).val = _
          ring
        rw [e]; exact norm_sub_le _ _)
    have total : nrm (ε t c n) ≤ η' t n := by
      refine n12.trans ((add_le_add n1' n2').trans ?_)
      set a := cell_bounds.gA N1 N2 with ha
      have a0 : 0 ≤ a := le_trans (by positivity) gAb.1
      have AN0 : 0 ≤ AV t n * AA t n := mul_nonneg (AV0 t n) (AA0 t n)
      have E00 : 0 ≤ AV t n * EA t n + EV t n * AA t n :=
        add_nonneg (mul_nonneg (AV0 t n) (EA0 t n)) (mul_nonneg (EV0 t n) (AA0 t n))
      set E0 := AV t n * EA t n + EV t n * AA t n with hE0
      set AN := AV t n * AA t n with hAN
      set L := 4 * etaMin * (1 + AV t n) with hL
      have L0 : 0 ≤ L := by
        have := AV0 t n
        simp only [hL]; positivity
      have eta3 : etaMin ≤ 1 / 10 ^ 321 := eta_321
      have Lb : L ≤ 1 / 10 ^ 230 := by
        have h1 : 1 + AV t n ≤ 4 * 10 ^ 80 := by
          have := AVb t n
          have : (1 : ℝ) ≤ 10 ^ 80 := one_le_pow₀ (by norm_num)
          linarith
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left eta3 (show (0 : ℝ) ≤ 4 by norm_num)) h1
          (by have := AV0 t n; positivity) (by positivity)
        refine h2.trans (le_trans (le_of_eq (show 4 * (1 / 10 ^ 321) * (4 * 10 ^ 80) =
          (16 * 10 ^ 80 : ℝ) * (1 / 10 ^ 321) by ring)) (tiny_le _ 82 321 230 (by norm_num) (by omega)))
      have tiny : diagTiny ≤ 1 / 10 ^ 290 := by
        unfold diagTiny
        have t1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 ^ 300 := by
          have t : (10 : ℝ) ^ 300 ≤ 2 ^ 1000 := by
            have h : ((10 : ℝ) ^ 3) ^ 100 ≤ (2 ^ 10) ^ 100 := pow_le_pow_left₀ (by positivity) (by norm_num) 100
            rwa [← pow_mul, ← pow_mul] at h
          rw [zpow_neg, show (1000 : ℤ) = ((1000 : ℕ) : ℤ) by norm_num, zpow_natCast, inv_eq_one_div]
          exact one_div_le_one_div_of_le (pow_pos (by norm_num) _) t
        have a1 : (10 : ℝ) ^ 7 * etaMin ≤ 1 / 10 ^ 295 :=
          (mul_le_mul_of_nonneg_left eta3 (by positivity)).trans (tiny_le _ 7 321 295 le_rfl (by omega))
        have a2 : (10 : ℝ) ^ 5 * (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 ^ 295 :=
          (mul_le_mul_of_nonneg_left t1 (by positivity)).trans (tiny_le _ 5 300 295 le_rfl (by omega))
        have a3 : (2 : ℝ) * (1 / 10 ^ 295) ≤ 1 / 10 ^ 290 := tiny_le _ 1 295 290 (by norm_num) (by omega)
        linarith only [a1, a2, a3]
      have eD : D = E0 + 9 * u * AN + L := rfl
      have k0 : a - 66 * u ≤ 1 / 10 ^ 10 := by linarith [gAb.2]
      have k1 : 0 ≤ a - 66 * u := by linarith [gAb.1]
      have m1 : (1 + (a - 66 * u)) * E0 ≤ (1 + 1 / 10 ^ 10) * E0 :=
        mul_le_mul_of_nonneg_right (by linarith) E00
      have m2 : (9 * u * (1 + (a - 66 * u)) + (a - 66 * u)) * AN ≤ a * AN := by
        refine mul_le_mul_of_nonneg_right ?_ AN0
        have := mul_le_mul_of_nonneg_left (show 1 + (a - 66 * u) ≤ 2 by
          have : (1 : ℝ) / 10 ^ 10 ≤ 1 := by norm_num
          linarith) (show 0 ≤ 9 * u by linarith)
        linarith
      have m3 : (1 + (a - 66 * u)) * L ≤ 2 * L :=
        mul_le_mul_of_nonneg_right (by
          have : (1 : ℝ) / 10 ^ 10 ≤ 1 := by norm_num
          linarith) L0
      have split : D + ((a - 66 * u) * Y + diagTiny) = (1 + (a - 66 * u)) * E0 +
          (9 * u * (1 + (a - 66 * u)) + (a - 66 * u)) * AN + (1 + (a - 66 * u)) * L + diagTiny := by
        rw [show Y = AN + D from rfl, eD]; ring
      have gg : a * AN ≤ Z t n * AA t n + etaMin * AA t n := by
        have h1 : g.val * AV t n - etaMin ≤ Z t n := le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_right h1 (AA0 t n)
        have h3 := mul_le_mul_of_nonneg_right gA.1 AN0
        have e : (g.val * AV t n - etaMin) * AA t n = g.val * AN - etaMin * AA t n := by rw [hAN]; ring
        linarith only [h2, h3, e]
      have gg' : etaMin * AA t n ≤ 1 / 10 ^ 230 := by
        have h1 := mul_le_mul eta3 (AAb t n) (AA0 t n) (by positivity)
        exact h1.trans (le_trans (le_of_eq (mul_comm _ _)) (tiny_le _ 82 321 230 (by norm_num) (by omega)))
      have ZA : 0 ≤ Z t n * AA t n := mul_nonneg (le_max_left _ _) (AA0 t n)
      have small : 2 * (1 / 10 ^ 230) + 1 / 10 ^ 290 + 1 / 10 ^ 230 ≤ 2 * τ := by
        have a1 : (1 : ℝ) / 10 ^ 290 ≤ 1 / 10 ^ 230 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
        have a2 : (4 : ℝ) * (1 / 10 ^ 230) ≤ 1 / 10 ^ 200 := tiny_le _ 1 230 200 (by norm_num) (by omega)
        linarith only [a1, a2, τ0, hτ]
      have eX : (1 + 1 / 10 ^ 10) * X t n = (1 + 1 / 10 ^ 10) * E0 + (1 + 1 / 10 ^ 10) * (Z t n * AA t n) := by
        rw [show X t n = E0 + Z t n * AA t n from rfl]; ring
      have ZA' : Z t n * AA t n ≤ (1 + 1 / 10 ^ 10) * (Z t n * AA t n) :=
        le_mul_of_one_le_left ZA (by norm_num)
      rw [split]
      simp only [hη']
      linarith only [m1, m2, m3, gg, gg', Lb, tiny, small, eX, ZA']
    have S0 : 0 ≤ ∑ d, mult d * ‖ε t c n d‖ ^ 2 := Finset.sum_nonneg fun d _ => mul_nonneg (mult0 d) (sq_nonneg _)
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) total 2
    rwa [Real.sq_sqrt S0] at this
  -- the weighted forms of a node
  set held : (t : Fin T) → Fin (nn t) → Fin (J + 1) → Fin 3 → ℂ := fun t n d =>
    cell_bounds.Cart (xe t n) (qe t n) (fun c => (G t c n d).val) 0 with hheld
  set errv : (t : Fin T) → Fin (nn t) → Fin (J + 1) → Fin 3 → ℂ := fun t n d =>
    cell_bounds.Cart (xe t n) (qe t n) (fun c => ε t c n d) 0 with herrv
  set F : (t : Fin T) → Fin (nn t) → (Fin (J + 1) → Fin 3 → ℂ) → ℝ := fun t n C =>
    ∑ d, cell_bounds.form (qe t n) (hExact m (diagKey d)) (C d) with hF
  set E : Fin T → ℝ := fun t => ∑ n, W t n * F t n (held t n) with hE
  set Re : Fin T → ℝ := fun t => ∑ n, W t n * F t n (errv t n) with hRe
  have form0 : ∀ t n (d : Fin (J + 1)) (C : Fin 3 → ℂ), 0 ≤ cell_bounds.form (qe t n) (hExact m (diagKey d)) C := by
    intro t n d C
    unfold cell_bounds.form
    have a := ((hh d).1 0).1
    have b := ((hh d).1 1).1
    have c := ((hh d).1 2).1
    have := (hq t n).2.1
    positivity
  have E0 : ∀ t, 0 ≤ E t := fun t => Finset.sum_nonneg fun n _ =>
    mul_nonneg (hW t n).1 (Finset.sum_nonneg fun d _ => form0 t n d _)
  have Re0 : ∀ t, 0 ≤ Re t := fun t => Finset.sum_nonneg fun n _ =>
    mul_nonneg (hW t n).1 (Finset.sum_nonneg fun d _ => form0 t n d _)
  have hEt : ∀ t, Real.sqrt ((1 + 5 / 10 ^ 10) * E t) ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * (h t).val) + 1 / 10 ^ 110 := by
    intro t
    have b := (H t).2 (hfin t)
    have e : (∑ n, (1 + 5 / 10 ^ 10) * W t n * ∑ d, cell_bounds.form (qe t n) (fun c => hExact m (diagKey d) c)
        (cell_bounds.Cart (xe t n) (qe t n) (fun i => (G t i n d).val)
          (fun c => if false = true then (0 : ℂ) else 0))) = (1 + 5 / 10 ^ 10) * E t := by
      simp only [hE, Finset.mul_sum, hF, hheld, mul_assoc]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun d _ => ?_
      have z0 : (fun c : Fin 3 => if false = true then (0 : ℂ) else 0) = 0 := by
        funext c; simp
      rw [z0]
    rw [e] at b
    exact b
  have hRt : ∀ t, Re t ≤ (1 + 300000 * u) * (s t).val + 10 ^ 98 * etaMin := by
    intro t
    have node : ∀ n, F t n (errv t n) ≤ 12 * X t n ^ 2 + 1 / 10 ^ 390 := by
      intro n
      have hb := ModeBounds.form_le (Fin (J + 1)) mult (fun d => hExact m (diagKey d) 0)
        (fun d => hExact m (diagKey d) 1) (fun d => hExact m (diagKey d) 2) (ε t 0 n) (ε t 1 n) (ε t 2 n) (xe t n)
        (qe t n) (η' t n) mult0 (fun d => ⟨((hh d).1 0).1, (hh d).2.1⟩) (fun d => ⟨((hh d).1 1).1, (hh d).2.2.1⟩)
        (fun d => ⟨((hh d).1 2).1, (hh d).2.2.2⟩) (xe1 t n) (hq t n).2.2.1 (η'0 t n) (epsb t 0 n) (epsb t 1 n)
        (epsb t 2 n)
      have a : F t n (errv t n) ≤ 9 * η' t n ^ 2 := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_)) hb
        simp only [herrv, cell_bounds.form, cell_bounds.Cart, Pi.zero_apply, add_zero]
      exact a.trans (sharp_node_bound (X t n))
    exact sharp_rest_sum (hnn t) (W t) (fun n => ⟨(hW t n).1, (hW t n).2.1⟩) (fun n => F t n (errv t n)) (X t)
      (s t).val node ((R t).2 (sfin t)).2 (s_nn t)
  have ρ0 : ∀ t, 0 ≤ ρe t := fun t => (hρ t).1
  have ρ1 : ∀ t, ρe t ≤ (rho t).val := fun t => ((hρ t).2.2 (ρfin t)).1
  have ρ2 : ∀ t, (rho t).val ≤ 2 := fun t => ((hρ t).2.2 (ρfin t)).2
  have uv : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have eta300 : etaMin ≤ 1 / 10 ^ 300 := eta_321.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have eta320 : etaMin ≤ 1 / 10 ^ 320 := eta_321.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have B1 := BlockSums.blocks_root T hT ρe (fun t => (rho t).val) E (fun t => (h t).val)
    (fun t => (M.mul_rn (rho t) (h t)).val) (cell_bounds.tangent_sum M rho h).val u etaMin un uu uv eta eta300 ρ0 ρ1
    ρ2 E0 h_nn hEt (fun t => (S1t t).2.2) S1l S1n
  have B2 := BlockSums.blocks_plain T hT ρe (fun t => (rho t).val) Re (fun t => (s t).val)
    (fun t => (M.mul_rn (rho t) (s t)).val) (cell_bounds.tangent_sum M rho s).val u etaMin un uu uv eta eta320 ρ0 ρ1
    ρ2 Re0 s_nn hRt (fun t => (S2t t).2.2) S2l S2n
  -- the same with the larger weights
  set FL : (t : Fin T) → Fin (nn t) → (Fin (J + 1) → Fin 3 → ℂ) → ℝ := fun t n C =>
    ∑ d, cell_bounds.form (qe t n) (cell_bounds.hLarge m (diagKey d)) (C d) with hFL
  set ReL : Fin T → ℝ := fun t => ∑ n, W t n * FL t n (errv t n) with hReL
  have formL0 : ∀ t n (d : Fin (J + 1)) (C : Fin 3 → ℂ),
      0 ≤ cell_bounds.form (qe t n) (cell_bounds.hLarge m (diagKey d)) C := by
    intro t n d C
    unfold cell_bounds.form
    have a := (cell_bounds.hLarge_le hm (half d)).1.1
    have b := (cell_bounds.hLarge_le hm (half d)).2.1.1
    have c := (cell_bounds.hLarge_le hm (half d)).2.2.1
    have := (hq t n).2.1
    positivity
  have ReL0 : ∀ t, 0 ≤ ReL t := fun t => Finset.sum_nonneg fun n _ =>
    mul_nonneg (hW t n).1 (Finset.sum_nonneg fun d _ => formL0 t n d _)
  have hRtL : ∀ t, ReL t ≤ (1 + 300000 * u) * (s t).val + 10 ^ 98 * etaMin := by
    intro t
    have node : ∀ n, FL t n (errv t n) ≤ 12 * X t n ^ 2 + 1 / 10 ^ 390 := by
      intro n
      have hl := fun d : Fin (J + 1) => cell_bounds.hLarge_le hm (half d)
      have hb := CellMath.form_le_large (Fin (J + 1)) mult (fun d => cell_bounds.hLarge m (diagKey d) 0)
        (fun d => cell_bounds.hLarge m (diagKey d) 1) (fun d => cell_bounds.hLarge m (diagKey d) 2) (ε t 0 n)
        (ε t 1 n) (ε t 2 n) (xe t n) (qe t n) (η' t n) mult0 (fun d => (hl d).1) (fun d => (hl d).2.1)
        (fun d => (hl d).2.2) (xe1 t n) (hq t n).2.2.1 (η'0 t n) (epsb t 0 n) (epsb t 1 n) (epsb t 2 n)
      have a : FL t n (errv t n) ≤ 9 * η' t n ^ 2 := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_)) hb
        simp only [herrv, cell_bounds.form, cell_bounds.Cart, Pi.zero_apply, add_zero]
      exact a.trans (sharp_node_bound (X t n))
    exact sharp_rest_sum (hnn t) (W t) (fun n => ⟨(hW t n).1, (hW t n).2.1⟩) (fun n => FL t n (errv t n)) (X t)
      (s t).val node ((R t).2 (sfin t)).2 (s_nn t)
  have B2L := BlockSums.blocks_plain T hT ρe (fun t => (rho t).val) ReL (fun t => (s t).val)
    (fun t => (M.mul_rn (rho t) (s t)).val) (cell_bounds.tangent_sum M rho s).val u etaMin un uu uv eta eta320 ρ0 ρ1
    ρ2 ReL0 s_nn hRtL (fun t => (S2t t).2.2) S2l S2n
  -- Minkowski over blocks, nodes, keys and the three parts
  set ι := (t : Fin T) × (Fin (nn t) × Fin (J + 1) × Fin 3) with hι
  set wgt : ι → ℝ := fun i => ρe i.1 * W i.1 i.2.1 *
    (if i.2.2.2 = 2 then hExact m (diagKey i.2.2.1) 2 else qe i.1 i.2.1 * hExact m (diagKey i.2.2.1) i.2.2.2) with hwgt
  have wgt0 : ∀ i, 0 ≤ wgt i := fun i => by
    simp only [hwgt]
    refine mul_nonneg (mul_nonneg (ρ0 _) (hW _ _).1) ?_
    split_ifs
    · exact ((hh _).1 2).1
    · exact mul_nonneg (hq _ _).2.1 ((hh _).1 _).1
  have asSum : ∀ C : (t : Fin T) → Fin (nn t) → Fin (J + 1) → Fin 3 → ℂ,
      ∑ t, ρe t * ∑ n, W t n * F t n (C t n) = ∑ i : ι, wgt i * ‖C i.1 i.2.1 i.2.2.1 i.2.2.2‖ ^ 2 := by
    intro C
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hF]
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.sum_univ_three]
    simp only [hwgt, cell_bounds.form, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, if_false,
      if_true]
    ring
  set full : (t : Fin T) → Fin (nn t) → Fin (J + 1) → Fin 3 → ℂ := fun t n d =>
    cell_bounds.Cart (xe t n) (qe t n) (fun c => gdiag (w t) (z t) (xe t) (qe t) c n d) 0 with hfull
  have split : ∀ t n d c, full t n d c = held t n d c + errv t n d c := by
    intro t n d c
    have e : (fun c => gdiag (w t) (z t) (xe t) (qe t) c n d) = fun i => (G t i n d).val + ε t i n d := by
      funext i
      simp only [hε]
      ring
    simp only [hfull, hheld, herrv]
    rw [e]
    exact Cart_add _ _ _ _ _ _
  have M1 := mink_norm wgt (fun i => held i.1 i.2.1 i.2.2.1 i.2.2.2) (fun i => errv i.1 i.2.1 i.2.2.1 i.2.2.2)
    (fun i => full i.1 i.2.1 i.2.2.1 i.2.2.2) wgt0 (fun i => by rw [split]; exact norm_add_le _ _)
  rw [← asSum full, ← asSum held, ← asSum errv] at M1
  have goal : cell_bounds.sharpExact (J := J) m ρe w z xe qe W = ∑ t, ρe t * ∑ n, W t n * F t n (full t n) := rfl
  rw [goal]
  have tiny : (1 : ℝ) / 10 ^ 101 + 1 / 10 ^ 101 ≤ 1 / 10 ^ 100 := by norm_num
  have M2 : Real.sqrt (∑ t, ρe t * ∑ n, W t n * F t n (full t n)) ≤
      Real.sqrt (∑ t, ρe t * E t) + Real.sqrt (∑ t, ρe t * Re t) := M1
  have t101 : (1 : ℝ) / 10 ^ 101 ≤ 1 / 10 ^ 100 := by norm_num
  refine ⟨by linarith only [M2, B1, B2, tiny], fun t c n d => (G t c n d).val, ?_⟩
  dsimp only
  have ev : ∀ t c n d, cell_bounds.gdiag (w t) (z t) (xe t) (qe t) c n d - (G t c n d).val = ε t c n d :=
    fun t c n d => by simp only [hε]
  have sh : cell_bounds.sharpForm ρe xe qe W (fun d : Fin (J + 1) => hExact m (diagKey d))
      (fun t c n d => (G t c n d).val) = ∑ t, ρe t * E t := rfl
  have se : cell_bounds.sharpForm ρe xe qe W (fun d : Fin (J + 1) => hExact m (diagKey d))
      (fun t c n d => cell_bounds.gdiag (w t) (z t) (xe t) (qe t) c n d - (G t c n d).val) = ∑ t, ρe t * Re t := by
    simp only [ev]
    rfl
  have sl : cell_bounds.sharpForm ρe xe qe W (fun d : Fin (J + 1) => cell_bounds.hLarge m (diagKey d))
      (fun t c n d => cell_bounds.gdiag (w t) (z t) (xe t) (qe t) c n d - (G t c n d).val) = ∑ t, ρe t * ReL t := by
    simp only [ev]
    rfl
  rw [sh, se, sl]
  refine ⟨Finset.sum_nonneg fun t _ => mul_nonneg (ρ0 t) (E0 t), Finset.sum_nonneg fun t _ => mul_nonneg (ρ0 t) (Re0 t),
    M2, B1.trans (add_le_add le_rfl t101), B2.trans (add_le_add le_rfl t101), B2L.trans (add_le_add le_rfl t101)⟩

/-- A result exists, if the launches of the products succeed. -/
theorem cell_bounds.sharp.exists_result (M : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true])
    {N1 N2 J T : ℕ} {nn : Fin T → ℕ}
    (room2 : ∀ t, arith.fma_products.ceil_div (N1 * nn t) 64 *
      arith.fma_products.ceil_div ((J + 1) * 2) 64 < 2 ^ 31)
    (smp : (t : Fin T) → Fin 16 → Fin N1 → Fin (nn t) → Fin N2 → Float64Val)
    (fz : (t : Fin T) → Fin 3 → Fin N1 → Fin (nn t) → Fin N2 → Float64Val)
    (x q : (t : Fin T) → Fin (nn t) → Float64Val) (A e : (t : Fin T) → Fin 16 → Fin (nn t) → Float64Val)
    (Az ez : (t : Fin T) → Fin 3 → Fin (nn t) → Float64Val) (rho : Fin T → Float64Val)
    (diag2 : Fin N2 → Fin (J + 1) → Fin 2 → Float64Val) (diag1 : Fin N1 → Fin (J + 1) → ComplexF)
    (h0 : Fin 3 → Fin (J + 1) → Float64Val) (g : Float64Val) (wt : (t : Fin T) → Fin (nn t) → Float64Val) :
    ∃ r, r ∈ cell_bounds.sharp M lastError smp fz x q A e Az ez rho diag2 diag1 h0 g wt := by
  unfold cell_bounds.sharp
  refine Prog.exists_bind (Prog.exists_each fun t => ?_) fun _ _ =>
    Prog.exists_bind (Prog.exists_each fun t => ?_) fun _ _ => Prog.exists_pure _
  · unfold cell_bounds.sharp_term
    refine Prog.exists_bind (Prog.exists_each fun c => ?_) fun _ _ => cell_bounds.hardy.exists_result M _ _ _ _ _ _ _ _ _
    unfold cell_bounds.analysis_diagonal
    refine Prog.exists_bind (arith.fma_products.exists_product M one two _ _ (room2 t)) fun _ _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
      ⟨(.nan, .nan), fun f => f.1.elim⟩) fun _ _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun _ _ => ?_
    exact Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun _ _ =>
      Prog.exists_pure _
  · unfold cell_bounds.sharp_rounding_term
    have s : ∀ {k : ℕ} (f : Fin (nn t) → Fin k → Float64Val),
        ∃ r, r ∈ Prog.each fun n => Assume.torch.sum M (f n) := fun _ =>
      Prog.exists_each fun _ => Assume.torch.exists_sum M _
    exact Prog.exists_bind (s _) fun _ _ => Prog.exists_bind (s _) fun _ _ => Prog.exists_bind (s _) fun _ _ =>
      Prog.exists_bind (s _) fun _ _ => Assume.torch.exists_sum M _

private lemma drop_vectors {A B C D E F : Prop} (k : A ∧ B ∧ (C → D → E ∧ F)) : A ∧ B ∧ (C → D → E) :=
  ⟨k.1, k.2.1, fun a b => (k.2.2 a b).1⟩

/-- The hypotheses of the contract can hold together: one block, one node, the key `(0, 0)`, `N1 = N2 = 1`, all fields
0, `lastError` always reporting 1. -/
example (M : ArithModel) : ∀ r ∈ cell_bounds.sharp M (fun _ => pure 1) (N1 := 1) (N2 := 1) (J := 0) (T := 1)
    (nn := fun _ => 1) (fun _ _ _ _ _ => float64Zero) (fun _ _ _ _ _ => float64Zero) (fun _ _ => float64Zero)
    (fun _ _ => float64One) (fun _ _ _ => float64Zero) (fun _ _ _ => float64Zero) (fun _ _ _ => float64Zero)
    (fun _ _ _ => float64Zero) (fun _ => float64Zero) (fun _ _ p => if p = 0 then float64One else float64Zero)
    (fun _ _ => (float64One, float64Zero)) (fun _ _ => lit M 8) float64One (fun _ _ => float64Zero),
    NonNegOrInf r.1 ∧ NonNegOrInf r.2 ∧ (r.1.IsFin → r.2.IsFin →
    Real.sqrt (cell_bounds.sharpExact (J := 0) (N1 := 1) (N2 := 1) (nn := fun _ : Fin 1 => 1) 3 (fun _ => 0)
      (fun _ _ _ _ _ => 0) (fun _ _ _ _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)) ≤
      Real.sqrt ((1 + 1 / 10 ^ 9) * r.1.val) + Real.sqrt ((1 + 1 / 10 ^ 9) * r.2.val) + 1 / 10 ^ 100) := by
  have un := u_nonneg
  have zf : NonNegOrInf float64Zero := nonNegOrInf_zero
  have one1 : float64One.IsFin ∧ float64One.val = 1 := by
    exact ⟨trivial, rfl⟩
  have samp : ∀ (S : ℕ), cell_bounds.Sampled (N1 := 1) (nn := 1) (N2 := 1) (fun (_ : Fin S) _ _ _ => float64Zero)
      (fun _ _ _ _ => 0) (fun _ _ => float64Zero) (fun _ _ => float64Zero) := fun S =>
    ⟨fun _ _ => ⟨zf, zf⟩, fun _ _ _ _ _ _ => by simp [val_float64Zero]⟩
  have l8 : (lit M 8).IsFin ∧ (lit M 8).val = 8 := by
    have h := cell_bounds.int_lit M (m := 8) (by norm_num)
    simpa using h
  have rootv : ∀ N a, a = 0 → TwoStep.rt N a = 1 := fun N a h => by rw [h]; exact TwoStep.rt_zero N
  have tb : (0 : ℝ) ≤ 40001 / 10000 * u / ((1 : ℕ) : ℝ) := by positivity
  have gA := cell_bounds.gA_bounds (N1 := 1) (N2 := 1) (by norm_num) (by norm_num)
  intro r hr
  refine drop_vectors (cell_bounds.sharp.contract M (fun _ => pure 1) 1 1 0 1 3 (fun _ => 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ _ _ _ _ => 0) (fun _ _ _ _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ => 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (fun _ => by norm_num)
    (fun n d => ?_) (fun n d => ?_) (fun l s h => ?_) (fun s h => ?_) (fun _ _ => ?_) (fun _ _ => ?_)
    (fun _ => samp 16) (fun _ => samp 3) (fun _ _ _ _ => by simp [val_float64Zero])
    (fun _ _ _ _ => by simp [val_float64Zero]) (fun _ => ?_) (fun c d => ?_) (fun _ _ => ?_) ?_ (fun _ => ?_) r hr)
  · have d0 : (d : ℕ) = 0 := by omega
    refine ⟨one1.1, trivial, ?_⟩
    simp only [if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
    rw [rootv 1 _ (by rw [d0]; simp)]
    have e : (⟨float64One.val, float64Zero.val⟩ : ℂ) = 1 := Complex.ext one1.2 val_float64Zero
    rw [e, Nat.cast_one, div_one, sub_self, norm_zero]
    positivity
  · have d0 : (d : ℕ) = 0 := by omega
    refine ⟨⟨one1.1, trivial⟩, ?_⟩
    rw [rootv 1 _ (by rw [d0]; simp)]
    have e : ComplexF.val (float64One, float64Zero) = 1 := Complex.ext one1.2 val_float64Zero
    rw [e, Nat.cast_one, div_one, sub_self, norm_zero]
    positivity
  · have := Prog.mem_pure.1 h; omega
  · have := Prog.mem_pure.1 h; omega
  · exact ⟨trivial, le_rfl, zero_le_one, by simp [val_float64Zero]⟩
  · refine ⟨one1.1, zero_le_one, by norm_num, ?_⟩
    rw [one1.2, sub_self, abs_zero]; linarith only [un]
  · exact ⟨le_rfl, zf, fun _ => by simp [val_float64Zero]⟩
  · refine ⟨nonNegOrInf_of_fin l8.1 (by rw [l8.2]; norm_num), fun _ => ?_⟩
    have half : 0 < (cell_bounds.diagKey d).1 + (cell_bounds.diagKey d).2 ∨
        ((cell_bounds.diagKey d).1 + (cell_bounds.diagKey d).2 = 0 ∧ 0 ≤ (cell_bounds.diagKey d).1) :=
      Or.inr ⟨by simp [cell_bounds.diagKey], by simp [cell_bounds.diagKey]⟩
    have h := (cell_bounds.hExact_le (m := 3) le_rfl half).1 c
    rw [l8.2]
    exact (mul_le_of_le_one_left h.1 one_sub_u_le_one).trans h.2
  · exact ⟨le_rfl, by norm_num, zf, fun _ => by simp [val_float64Zero]⟩
  · exact nonNegOrInf_of_fin one1.1 (by rw [one1.2]; norm_num)
  · rw [one1.2]
    exact ⟨gA.2.trans (by norm_num), le_rfl⟩

#print axioms adjoint.adjoint_defect.cell_bounds.sharp.contract
#print axioms adjoint.adjoint_defect.cell_bounds.sharp.exists_result

end adjoint.adjoint_defect
