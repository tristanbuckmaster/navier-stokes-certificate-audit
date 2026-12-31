import Audit.defect.ProjectedBoundPairSteps

/-!
# `projected_bound`, one pair

`defect/projected.py:857-870`: for one pair (cell, label) the stored number `kept` bounds the projected norm of the moments.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)
open scoped ComplexConjugate

namespace defect.projected.Bound

/-- `projected_bound`, lines 852-870, one pair. `C` is the exact matrix `C^H`, `μ` the exact moments of the fit. -/
theorem pairKept.contract (M : ArithModel) {q : ℕ} (q10 : q ≤ 10)
    {L : (i : Fin 3) → Fin (gOrd q i) → Fin (gOrd q i) → Float64Val} {ch : Al q → Jc q → CF}
    {size defect em : Float64Val} {mhat : Al q → CF} {y : Jc q → CF} {kept : Float64Val}
    (out : kept ∈ pairKept M q L ch size defect em mhat y)
    {C : Al q → Jc q → ℂ} {r0 r1 : ℝ} {μ : Al q → ℂ}
    (slow : 1 / 1000 ≤ size.val) (shigh : size.val ≤ 900)
    (dfin : defect.IsFin) (d0 : 0 ≤ defect.val) (d1 : defect.val < 1 / 10 ^ 6)
    (spec : ∀ i (y : Fin (gOrd q i) → ℝ), ∑ a, (∑ b, (L i a b).val * y b) ^ 2 ≤ size.val ^ 2 * ∑ b, y b ^ 2)
    (dfc : ∀ i, ∑ a, ∑ b, defectEntry (fun a b => (L i a b).val) (gammaExact r0 r1 (gOrd q i)) a b ^ 2
      ≤ defect.val ^ 2)
    (det : ∀ i, (Matrix.of fun a b => (L i a b).val).det ≠ 0)
    (near : ∀ s j, CFin (ch s j) → ‖cv (ch s j) - C s j‖ ≤ 40 * u * ‖C s j‖ + 1 / (10 ^ 140) ^ 2)
    (one : 1 ≤ n2 (fun p : Al q × Jc q => C p.1 p.2))
    (big : n2 (fun p : Al q × Jc q => C p.1 p.2) ≤ 10 ^ 11)
    (data : em.IsFin → 0 ≤ em.val ∧ ∃ mm, 0 ≤ mm ∧ (∀ s, CFin (mhat s)) ∧ (∀ s, ‖cv (mhat s)‖ ≤ mm) ∧
      ∀ s, ‖μ s - cv (mhat s)‖ + 9 / 10 ^ 13 * mm ≤ (1 + 10 * u) * em.val + 1 / 10 ^ 190)
    (fin : kept.IsFin) :
    em.IsFin ∧ 0 ≤ kept.val ∧
      projNorm C (Gk q r0 r1) μ ≤ (1 + 30 * u) * Real.sqrt kept.val + 1 / 10 ^ 148 := by
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100000 := by norm_num
  have us : u ≤ 1 / 100000 := um.trans small
  have s0 : 0 ≤ size.val := le_trans (by norm_num) slow
  unfold pairKept at out
  simp only [Prog.mem_bind] at out
  obtain ⟨v, hv, A, hA, w, hw, normv, hnv, normr, hnr, normy, hny, ck, hck, csq, hsq, tot, htot, last⟩ := out
  set r : Al q → CF := fun s => (M.sub_rn (v s).1 (w s).1, M.sub_rn (v s).2 (w s).2) with hr_def
  set N : ℕ := Fintype.card (Al q) with hN
  set sq := M.sqrt_rn (lit M (N : ℝ)) with hsqd
  set up := M.add_rn float64One (lit M (1 / 10 ^ 9)) with hup
  set e0 := M.mul_rn (M.mul_rn size em) sq with he0
  obtain ⟨upf, uplo, -⟩ := up_facts M
  rw [← hup] at upf uplo
  have N341 : N ≤ 341 := card_Al_le q10
  have N1 : 1 ≤ N := Fintype.card_pos_iff.2 ⟨⟨1, (⟨0, Nat.succ_pos q⟩, ⟨0, Nat.succ_pos q⟩)⟩⟩
  set B := Real.sqrt (N : ℝ) with hB
  have Nr : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have B1 : 1 ≤ B := Real.le_sqrt_of_sq_le (by simpa using Nr)
  have B0 : 0 ≤ B := le_trans zero_le_one B1
  have B19 : B ≤ 19 := (Real.sqrt_le_left (by norm_num)).2
    (by exact_mod_cast le_trans N341 (by norm_num : 341 ≤ 19 ^ 2))
  have cardB : (Fintype.card (Al q) : ℝ) ≤ B ^ 2 := by rw [hB, Real.sq_sqrt (Nat.cast_nonneg _)]
  -- the part that both branches share
  have first : e0.IsFin → (∀ s, CFin (v s)) → em.IsFin ∧ 0 ≤ e0.val ∧
      n2 (fun s => app (Lk L) μ s - cv (v s)) ≤ (1 + 16 * u) * e0.val + 1 / 10 ^ 157 :=
    fun e0f vf => pair_first M q10 s0 shigh spec data hv e0f vf
  have zero : n2 (fun _ : Al q => (0 : ℂ)) = 0 := by simp [n2]
  have hsurj : ∀ i (x : Idx q i → ℂ), ∃ d : Idx q i → ℂ, ∀ s, x s = ∑ t, (Lk L i t s : ℂ) * d t :=
    fun i x => kron_surj (fun a b => (L i a b).val) (det i) x
  have hlow : ∀ i (d : Idx q i → ℂ), (1 - defect.val) * ∑ s, ‖d s‖ ^ 2 ≤
      ∑ s, ∑ t, Gk q r0 r1 i s t * ((∑ a, (Lk L i a s : ℂ) * d a) * conj (∑ a, (Lk L i a t : ℂ) * d a)).re :=
    fun i d => kron_low (fun a b => (L i a b).val) (gammaExact r0 r1 (gOrd q i)) d0 (dfc i) d
  have d1' : defect.val < 1 := lt_of_lt_of_le d1 (by norm_num)
  have bound := projNorm_le C (Gk q r0 r1) (Lk L) d1' hsurj hlow μ
  have nv : normv.IsFin → (∀ j, CFin (v j)) ∧ 0 ≤ normv.val ∧
      |normv.val - n2 (fun j => cv (v j))| ≤ 500 * u * n2 (fun j => cv (v j)) + 1 / 10 ^ 158 := hnv
  have nr : normr.IsFin → (∀ j, CFin (r j)) ∧ 0 ≤ normr.val ∧
      |normr.val - n2 (fun j => cv (r j))| ≤ 500 * u * n2 (fun j => cv (r j)) + 1 / 10 ^ 158 := hnr
  have ny : normy.IsFin → (∀ j, CFin (y j)) ∧ 0 ≤ normy.val ∧
      |normy.val - n2 (fun j => cv (y j))| ≤ 500 * u * n2 (fun j => cv (y j)) + 1 / 10 ^ 158 := hny
  have mem : kept = M.div_rn (M.mul_rn (M.add_rn (M.mul_rn normv up) e0) (M.add_rn (M.mul_rn normv up) e0))
        (M.sub_rn float64One defect) ∨
      kept = M.div_rn (M.mul_rn
        (M.add_rn (M.add_rn (M.mul_rn normr up) e0)
          (M.mul_rn (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 12)) size) (M.sqrt_rn tot)) normy))
        (M.add_rn (M.add_rn (M.mul_rn normr up) e0)
          (M.mul_rn (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 12)) size) (M.sqrt_rn tot)) normy)))
        (M.sub_rn float64One defect) ∨ kept = .nan := last
  -- the two branches
  have plain : ∀ X, X = M.add_rn (M.mul_rn normv up) e0 → X.IsFin →
      em.IsFin ∧ 0 ≤ X.val ∧ n2 (app (Lk L) μ) ≤ (1 + 20 * u) * X.val + 1 / 10 ^ 149 := by
    intro X eX Xf
    rw [eX] at Xf ⊢
    have a := add_rn_isFin_args M Xf
    have nvf := (mul_rn_isFin_args M a.1).1
    obtain ⟨vf, n0, nb⟩ := nv nvf
    obtain ⟨emf, e00, h⟩ := first a.2 vf
    obtain ⟨ml, m0⟩ := up_mul M normv a.1 n0
    obtain ⟨sl, s0'⟩ := add_low M Xf m0 e00
    refine ⟨emf, s0', ?_⟩
    have nvle := undo_norm _ _ (n2_nonneg _) nb
    have tri := n2_add_le (fun s => app (Lk L) μ s - cv (v s)) (fun s => cv (v s))
    simp only [sub_add_cancel] at tri
    refine (tri.trans (add_le_add h nvle)).trans ?_
    set m := (M.mul_rn normv up).val with hm
    have c : (1 + 18 * u) * (m + e0.val) ≤ (1 + 20 * u) * (M.add_rn (M.mul_rn normv up) e0).val := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left sl (show (0 : ℝ) ≤ 1 + 20 * u by linarith only [u0]))
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg m0 e00)
      have e : (1 + 20 * u) * (1 - u) = 1 + 18 * u + u * (1 - 20 * u) := by ring
      rw [e]
      exact le_add_of_nonneg_right (mul_nonneg u0 (by linarith only [us]))
    have c1 : (1 + 16 * u) * e0.val ≤ (1 + 18 * u) * e0.val :=
      mul_le_mul_of_nonneg_right (by linarith only [u0]) e00
    have c2 : (1 + 501 * u) * normv.val ≤ (1 + 18 * u) * m + 2 / (10 ^ 150) ^ 2 := by
      have k : (1 + 501 * u) * normv.val ≤ (1 + 800000 * u) * normv.val :=
        mul_le_mul_of_nonneg_right (by linarith only [u0]) n0
      have k2 : m ≤ (1 + 18 * u) * m := le_mul_of_one_le_left m0 (by linarith only [u0])
      have t : (0 : ℝ) ≤ 1 / (10 ^ 150) ^ 2 := by positivity
      linarith only [k, k2, ml, t]
    have tt : (1 : ℝ) / 10 ^ 157 + 2 / 10 ^ 158 + 2 / (10 ^ 150) ^ 2 ≤ 1 / 10 ^ 149 := by norm_num
    rw [mul_add] at c
    linarith only [c, c1, c2, tt]
  have red : ∀ X, X = M.add_rn (M.add_rn (M.mul_rn normr up) e0)
        (M.mul_rn (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 12)) size) (M.sqrt_rn tot)) normy) → X.IsFin →
      em.IsFin ∧ 0 ≤ X.val ∧
      n2 (fun s => app (Lk L) μ s - ∑ j, app (Lk L) (fun t => C t j) s * cv (y j))
        ≤ (1 + 20 * u) * X.val + 1 / 10 ^ 149 := by
    intro X eX Xf
    rw [eX] at Xf ⊢
    set extra := M.mul_rn (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 12)) size) (M.sqrt_rn tot)) normy with hex
    have a := add_rn_isFin_args M Xf
    have b := add_rn_isFin_args M a.1
    have nrf := (mul_rn_isFin_args M b.1).1
    have x1 := mul_rn_isFin_args M a.2
    have x2 := mul_rn_isFin_args M x1.1
    have x3 := mul_rn_isFin_args M x2.1
    have nyf := x1.2
    have cnf := x2.2
    obtain ⟨rf, nr0, nrb⟩ := nr nrf
    obtain ⟨yf, ny0, nyb⟩ := ny nyf
    obtain ⟨chf, cnl⟩ := cnorm_low M hck hsq htot cnf near one big q10
    have subs := fun s => sub_close M (a := v s) (b := w s) (rf s)
    have vf : ∀ s, CFin (v s) := fun s => (subs s).1.1
    have wf : ∀ s, CFin (w s) := fun s => (subs s).1.2
    obtain ⟨emf, e00, h1⟩ := first b.2 vf
    have wb : ∀ s, (∀ j, CFin (A s j) ∧ CFin (y j)) ∧
        ‖cv (w s) - ∑ j, cv (A s j) * cv (y j)‖ ≤ 1200 * u * ∑ j, ‖cv (A s j)‖ * ‖cv (y j)‖ + 1 / (10 ^ 145) ^ 2 := by
      intro s
      have h : CFin (w s) → (∀ j, CFin (A s j) ∧ CFin (y j)) ∧
          ‖cv (w s) - ∑ j, cv (A s j) * cv (y j)‖ ≤ 1200 * u * ∑ j, ‖cv (A s j)‖ * ‖cv (y j)‖ + 1 / (10 ^ 145) ^ 2 :=
        hw s
      exact h (wf s)
    set As : Al q → Jc q → ℂ := fun s j => app (Lk L) (fun t => C t j) s with hAs
    set CC := n2 (fun p : Al q × Jc q => C p.1 p.2) with hCC
    set P : Al q → Jc q → ℝ := fun s j => ∑ a', |(L s.1 s.2.1 a').val| * ‖C ⟨s.1, (a', s.2.2)⟩ j‖ with hP
    have P0 : ∀ s j, 0 ≤ P s j := fun s j =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
    set E : Al q → Jc q → ℂ := fun s j => cv (A s j) - As s j with hE
    have Ee : ∀ s j, ‖E s j‖ ≤ 141 * u * P s j + 1 / (10 ^ 55) ^ 5 := by
      intro s j
      have h : CFin (A s j) → (∀ a', (L s.1 s.2.1 a').IsFin ∧ CFin (ch ⟨s.1, (a', s.2.2)⟩ j)) ∧
          ‖cv (A s j) - ∑ a', ((L s.1 s.2.1 a').val : ℂ) * cv (ch ⟨s.1, (a', s.2.2)⟩ j)‖
            ≤ 100 * u * ∑ a', |(L s.1 s.2.1 a').val| * ‖cv (ch ⟨s.1, (a', s.2.2)⟩ j)‖ + 1 / (10 ^ 145) ^ 2 := hA s j
      have h2 := (h ((wb s).1 j).1).2
      set R := ∑ a', |(L s.1 s.2.1 a').val| with hR
      have R0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have Rle : R ≤ 3600 := by
        refine (row_abs_le (le_trans (gOrd_le q s.1) (by omega)) (fun a b => (L s.1 a b).val) s0
          (spec s.1) s.2.1).trans ?_
        linarith only [shigh]
      have s1 : ∑ a', |(L s.1 s.2.1 a').val| * ‖cv (ch ⟨s.1, (a', s.2.2)⟩ j)‖
          ≤ (1 + 40 * u) * P s j + R * (1 / (10 ^ 140) ^ 2) := by
        simp only [hP, hR, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a' _ => ?_
        have n := near _ j (chf ⟨s.1, (a', s.2.2)⟩ j)
        have t := norm_sub_norm_le (cv (ch ⟨s.1, (a', s.2.2)⟩ j)) (C ⟨s.1, (a', s.2.2)⟩ j)
        have le : ‖cv (ch ⟨s.1, (a', s.2.2)⟩ j)‖
            ≤ (1 + 40 * u) * ‖C ⟨s.1, (a', s.2.2)⟩ j‖ + 1 / (10 ^ 140) ^ 2 := by linarith only [n, t]
        refine (mul_le_mul_of_nonneg_left le (abs_nonneg _)).trans (le_of_eq ?_)
        ring
      have s2 : ‖∑ a', ((L s.1 s.2.1 a').val : ℂ) * cv (ch ⟨s.1, (a', s.2.2)⟩ j) - As s j‖
          ≤ 40 * u * P s j + R * (1 / (10 ^ 140) ^ 2) := by
        have e : As s j = ∑ a', ((L s.1 s.2.1 a').val : ℂ) * C ⟨s.1, (a', s.2.2)⟩ j := app_Lk L _ s
        rw [e, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        simp only [hP, hR, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a' _ => ?_
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (near _ j (chf ⟨s.1, (a', s.2.2)⟩ j)) (abs_nonneg _)).trans
          (le_of_eq ?_)
        ring
      have tri := norm_sub_le_norm_sub_add_norm_sub (cv (A s j))
        (∑ a', ((L s.1 s.2.1 a').val : ℂ) * cv (ch ⟨s.1, (a', s.2.2)⟩ j)) (As s j)
      have m := mul_le_mul_of_nonneg_left s1 (show (0 : ℝ) ≤ 100 * u by linarith only [u0])
      have k : 100 * u * (1 + 40 * u) * P s j ≤ 101 * u * P s j := by
        refine mul_le_mul_of_nonneg_right ?_ (P0 s j)
        have e : 100 * u * (1 + 40 * u) = 100 * u + u * (4000 * u) := by ring
        have : u * (4000 * u) ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith only [us]) u0
        linarith only [e, this]
      have t1 : R * (1 / (10 ^ 140) ^ 2) ≤ 3600 / (10 ^ 140) ^ 2 := by
        refine (mul_le_mul_of_nonneg_right Rle (by positivity)).trans (le_of_eq ?_)
        ring
      have t2 : 100 * u * (R * (1 / (10 ^ 140) ^ 2)) ≤ 3600 / (10 ^ 140) ^ 2 := by
        refine le_trans ?_ t1
        exact mul_le_of_le_one_left (mul_nonneg R0 (by positivity)) (by linarith only [us])
      have tt : (3600 : ℝ) / (10 ^ 140) ^ 2 + 3600 / (10 ^ 140) ^ 2 + 1 / (10 ^ 145) ^ 2 ≤ 1 / (10 ^ 55) ^ 5 := by norm_num
      have e : 100 * u * ((1 + 40 * u) * P s j + R * (1 / (10 ^ 140) ^ 2))
          = 100 * u * (1 + 40 * u) * P s j + 100 * u * (R * (1 / (10 ^ 140) ^ 2)) := by ring
      change ‖cv (A s j) - As s j‖ ≤ _
      linarith only [tri, h2, s2, m, e, k, t1, t2, tt]
    have PF : n2 (fun p : Al q × Jc q => (P p.1 p.2 : ℂ)) ≤ 4 * size.val * CC := by
      have h : ∑ s, ∑ j, P s j ^ 2 ≤ (4 * size.val) ^ 2 * ∑ s, ∑ j, ‖C s j‖ ^ 2 := by
        rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        set x : Fin (gOrd q i) → Fin (bOrder q i) → Jc q → ℝ := fun a b j => ‖C ⟨i, (a, b)⟩ j‖ with hx
        set T := ∑ a, ∑ b, ∑ j, x a b j ^ 2 with hT
        have T0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have rhs : ∑ s : Idx q i, ∑ j, ‖C ⟨i, s⟩ j‖ ^ 2 = T := Fintype.sum_prod_type _
        rw [rhs, Fintype.sum_prod_type]
        have one_row : ∀ a, ∑ b, ∑ j, P ⟨i, (a, b)⟩ j ^ 2 ≤ size.val ^ 2 * T := by
          intro a
          have h : ∀ b j, P ⟨i, (a, b)⟩ j ^ 2 ≤ size.val ^ 2 * ∑ a', x a' b j ^ 2 := by
            intro b j
            refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            simp only [sq_abs]
            exact row_sq_le (fun a b => (L i a b).val) (spec i) a
          refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ => h b j).trans (le_of_eq ?_)
          simp only [← Finset.mul_sum]
          congr 1
          rw [hT]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
        refine (Finset.sum_le_sum fun a _ => one_row a).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have n11 : ((gOrd q i : ℕ) : ℝ) ≤ 16 := by
          exact_mod_cast le_trans (gOrd_le q i) (by omega : q + 1 ≤ 16)
        refine (mul_le_mul_of_nonneg_right n11 (mul_nonneg (sq_nonneg _) T0)).trans (le_of_eq ?_)
        ring
      have C0 : 0 ≤ CC := n2_nonneg _
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (mul_nonneg (by norm_num) s0) C0) ?_
      rw [mul_pow, hCC, sq_n2F (fun s j => ((P s j : ℝ) : ℂ)), sq_n2F]
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
    have cardle : (Fintype.card (Al q × Jc q) : ℝ) ≤ 250 ^ 2 := by
      rw [Fintype.card_prod]
      have hb : Fintype.card (Jc q) ≤ 121 := by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact Nat.mul_le_mul (show q + 1 ≤ 11 by omega) (show q + 1 ≤ 11 by omega)
      have := Nat.mul_le_mul N341 hb
      exact_mod_cast le_trans this (by norm_num : 341 * 121 ≤ 250 ^ 2)
    have EF : n2 (fun p : Al q × Jc q => E p.1 p.2) ≤ 600 * u * size.val * CC + 250 * (1 / (10 ^ 55) ^ 5) := by
      have h : ∀ p : Al q × Jc q, ‖E p.1 p.2‖ ≤ 141 * u * P p.1 p.2 + 1 / (10 ^ 55) ^ 5 := fun p => Ee _ _
      refine (n2_le_rn2 h).trans ((rn2_add_le _ _).trans (add_le_add ?_ ?_))
      · rw [rn2_smul (mul_nonneg (by norm_num) u0)]
        have e : rn2 (fun p : Al q × Jc q => P p.1 p.2) = n2 (fun p : Al q × Jc q => (P p.1 p.2 : ℂ)) := by
          unfold rn2 n2
          simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [e]
        refine (mul_le_mul_of_nonneg_left PF (mul_nonneg (by norm_num) u0)).trans ?_
        have z : 0 ≤ u * (size.val * CC) := mul_nonneg u0 (mul_nonneg s0 (n2_nonneg _))
        linarith only [z]
      · rw [rn2_const (by positivity)]
        exact mul_le_mul_of_nonneg_right
          ((Real.sqrt_le_sqrt cardle).trans_eq (Real.sqrt_sq (by norm_num))) (by positivity)
    have AsF : n2 (fun p : Al q × Jc q => As p.1 p.2) ≤ size.val * CC := by
      have h : ∑ s, ∑ j, ‖As s j‖ ^ 2 ≤ size.val ^ 2 * ∑ s, ∑ j, ‖C s j‖ ^ 2 := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h := pow_le_pow_left₀ (n2_nonneg _) (n2_app_le s0 spec (fun t => C t j)) 2
        rwa [mul_pow, n2_sq, n2_sq] at h
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg s0 (n2_nonneg _)) ?_
      rw [mul_pow, hCC, sq_n2F, sq_n2F]
      exact h
    have AF : n2 (fun p : Al q × Jc q => cv (A p.1 p.2))
        ≤ size.val * CC + (600 * u * size.val * CC + 250 * (1 / (10 ^ 55) ^ 5)) := by
      have t := n2_add_le (fun p : Al q × Jc q => As p.1 p.2) (fun p => E p.1 p.2)
      simp only [hE, add_sub_cancel] at t
      exact t.trans (add_le_add AsF EF)
    set ny2 := n2 (fun j => cv (y j)) with hny2
    have ny20 : 0 ≤ ny2 := n2_nonneg _
    have p3 : n2 (fun s => cv (w s) - ∑ j, cv (A s j) * cv (y j))
        ≤ 1200 * u * (n2 (fun p : Al q × Jc q => cv (A p.1 p.2)) * ny2) + B * (1 / (10 ^ 145) ^ 2) := by
      refine (n2_le_rn2 fun s => (wb s).2).trans ((rn2_add_le _ _).trans (add_le_add ?_ ?_))
      · rw [rn2_smul (mul_nonneg (by norm_num) u0)]
        exact mul_le_mul_of_nonneg_left (mat_vec_le (fun s j => cv (A s j)) (fun j => cv (y j)))
          (mul_nonneg (by norm_num) u0)
      · rw [rn2_const (by positivity)]
    have p4 : n2 (fun s => (∑ j, cv (A s j) * cv (y j)) - ∑ j, As s j * cv (y j))
        ≤ n2 (fun p : Al q × Jc q => E p.1 p.2) * ny2 := by
      have h : ∀ s, ‖(∑ j, cv (A s j) * cv (y j)) - ∑ j, As s j * cv (y j)‖ ≤ ∑ j, ‖E s j‖ * ‖cv (y j)‖ := by
        intro s
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        rw [← sub_mul, norm_mul]
      exact (n2_le_rn2 h).trans (mat_vec_le E (fun j => cv (y j)))
    have p2 : n2 (fun s => cv (v s) - cv (w s)) ≤ (1 + 504 * u) * normr.val + 3 / 10 ^ 158 := by
      have h : ∀ s, ‖cv (v s) - cv (w s)‖ ≤ (1 + 2 * u) * ‖cv (r s)‖ := by
        intro s
        have c2 : ‖cv (r s) - (cv (v s) - cv (w s))‖ ≤ u * ‖cv (v s) - cv (w s)‖ := (subs s).2
        have t := norm_sub_norm_le (cv (v s) - cv (w s)) (cv (r s))
        rw [norm_sub_rev (cv (v s) - cv (w s))] at t
        have c' : (1 - u) * ‖cv (v s) - cv (w s)‖ ≤ ‖cv (r s)‖ := by
          have e : (1 - u) * ‖cv (v s) - cv (w s)‖ = ‖cv (v s) - cv (w s)‖ - u * ‖cv (v s) - cv (w s)‖ := by ring
          linarith only [c2, t, e]
        have k : 1 ≤ (1 + 2 * u) * (1 - u) := by
          have e : (1 + 2 * u) * (1 - u) = 1 + u * (1 - 2 * u) := by ring
          rw [e]
          exact le_add_of_nonneg_right (mul_nonneg u0 (by linarith only [us]))
        have m := mul_le_mul_of_nonneg_left c' (show (0 : ℝ) ≤ 1 + 2 * u by linarith only [u0])
        have m2 := mul_le_mul_of_nonneg_right k (norm_nonneg (cv (v s) - cv (w s)))
        linarith only [m, m2]
      have a1 := (n2_le_rn2 h).trans_eq (rn2_smul (show (0 : ℝ) ≤ 1 + 2 * u by linarith only [u0]) _)
      rw [rn2_norm] at a1
      have a2 := undo_norm _ _ (n2_nonneg _) nrb
      refine a1.trans ((mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ 1 + 2 * u by linarith only [u0])).trans ?_)
      rw [mul_add, ← mul_assoc]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ nr0) ?_
      · have e : (1 + 2 * u) * (1 + 501 * u) = 1 + 503 * u + u * (1002 * u) := by ring
        have : u * (1002 * u) ≤ u * 1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left um (by norm_num : (0 : ℝ) ≤ 1002)).trans
      (by norm_num)) u0
        linarith only [e, this]
      · have : 1 + 2 * u ≤ 3 / 2 := by linarith only [us]
        refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
        ring
    -- the term that pays for the two products
    have cnlo : (999 : ℝ) / 1000 ≤ (M.sqrt_rn tot).val := by
      refine le_trans ?_ cnl
      have a : (999 : ℝ) / 1000 ≤ 1 - 600 * u := by rw [u_eq]; norm_num
      exact a.trans (le_mul_of_one_le_right (by linarith only [us]) one)
    set cn := (M.sqrt_rn tot).val with hcn
    have cn0 : 0 ≤ cn := le_trans (by norm_num) cnlo
    have ex : (1 - 620 * u) * (1 / 10 ^ 12) * (size.val * cn * normy.val) - 1 / (10 ^ 145) ^ 2 ≤ extra.val ∧
        0 ≤ extra.val := by
      have om : |(1 : ℝ) / 10 ^ 12| ≤ omegaMax := by
        rw [abs_of_nonneg (by positivity)]
        exact le_trans (by norm_num) (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
      obtain ⟨-, lv⟩ := lit_val M om
      have ll : (1 - u) * (1 / 10 ^ 12) ≤ (lit M (1 / 10 ^ 12)).val := by
        rw [lv]
        refine rn_ge_of_normal M (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -60)) ?_)
        norm_num
      have l0 : 0 ≤ (lit M (1 / 10 ^ 12)).val := by rw [lv]; exact rn_nonneg M (by positivity)
      obtain ⟨a1, a10⟩ := mul_low M x2.1 l0 s0
      obtain ⟨a2, a20⟩ := mul_low M x1.1 a10 cn0
      obtain ⟨a3, a30⟩ := mul_low M a.2 a20 ny0
      rw [← hex] at a3 a30
      refine ⟨?_, a30⟩
      set l := (lit M (1 / 10 ^ 12)).val with hl
      set m1 := (M.mul_rn (lit M (1 / 10 ^ 12)) size).val with hm1
      set m2 := (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 12)) size) (M.sqrt_rn tot)).val with hm2
      have b1 : (1 - 3 * u) * (1 / 10 ^ 12) * size.val ≤ m1 := by
        refine le_trans ?_ a1
        have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ll s0)
          (show (0 : ℝ) ≤ 1 - u by linarith only [us])
        have t : (1 : ℝ) / (10 ^ 150) ^ 2 ≤ u * (1 / 10 ^ 12) * size.val := by
          have a : (1 : ℝ) / (10 ^ 150) ^ 2 ≤ u * (1 / 10 ^ 12) * (1 / 1000) := by rw [u_eq]; norm_num
          exact a.trans (mul_le_mul_of_nonneg_left slow (mul_nonneg u0 (by positivity)))
        have e : (1 - u) * ((1 - u) * (1 / 10 ^ 12) * size.val)
            = (1 - 3 * u) * (1 / 10 ^ 12) * size.val + u * (1 / 10 ^ 12) * size.val
              + u * u * ((1 / 10 ^ 12) * size.val) := by ring
        have z : 0 ≤ u * u * ((1 / 10 ^ 12) * size.val) :=
          mul_nonneg (mul_nonneg u0 u0) (mul_nonneg (by positivity) s0)
        linarith only [c, t, e, z]
      have b2 : (1 - 5 * u) * (1 / 10 ^ 12) * (size.val * cn) ≤ m2 := by
        refine le_trans ?_ a2
        have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b1 cn0)
          (show (0 : ℝ) ≤ 1 - u by linarith only [us])
        have t : (1 : ℝ) / (10 ^ 150) ^ 2 ≤ u * (1 / 10 ^ 12) * (size.val * cn) := by
          have a : (1 : ℝ) / (10 ^ 150) ^ 2 ≤ u * (1 / 10 ^ 12) * (1 / 1000 * (999 / 1000)) := by rw [u_eq]; norm_num
          exact a.trans (mul_le_mul_of_nonneg_left (mul_le_mul slow cnlo (by norm_num) s0)
            (mul_nonneg u0 (by positivity)))
        have e : (1 - u) * ((1 - 3 * u) * (1 / 10 ^ 12) * size.val * cn)
            = (1 - 5 * u) * (1 / 10 ^ 12) * (size.val * cn) + u * (1 / 10 ^ 12) * (size.val * cn)
              + 3 * (u * u) * ((1 / 10 ^ 12) * (size.val * cn)) := by ring
        have z : 0 ≤ 3 * (u * u) * ((1 / 10 ^ 12) * (size.val * cn)) :=
          mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg u0 u0))
            (mul_nonneg (by positivity) (mul_nonneg s0 cn0))
        linarith only [c, t, e, z]
      have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b2 ny0)
        (show (0 : ℝ) ≤ 1 - u by linarith only [us])
      have k : (1 - 620 * u) ≤ (1 - u) * (1 - 5 * u) := by
        have e : (1 - u) * (1 - 5 * u) = 1 - 6 * u + 5 * (u * u) := by ring
        have := mul_nonneg u0 u0
        linarith only [e, this, u0]
      have z : 0 ≤ (1 / 10 ^ 12) * (size.val * cn * normy.val) :=
        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg s0 cn0) ny0)
      have d := mul_le_mul_of_nonneg_right k z
      have t : (1 : ℝ) / (10 ^ 150) ^ 2 ≤ 1 / (10 ^ 145) ^ 2 := by norm_num
      have e : (1 - u) * ((1 - 5 * u) * (1 / 10 ^ 12) * (size.val * cn) * normy.val)
          = (1 - u) * (1 - 5 * u) * ((1 / 10 ^ 12) * (size.val * cn * normy.val)) := by ring
      have e2 : (1 - 620 * u) * (1 / 10 ^ 12) * (size.val * cn * normy.val)
          = (1 - 620 * u) * ((1 / 10 ^ 12) * (size.val * cn * normy.val)) := by ring
      linarith only [a3, c, d, t, e, e2]
    have CC0 : 0 ≤ CC := n2_nonneg _
    have pay : (1200 * u * n2 (fun p : Al q × Jc q => cv (A p.1 p.2))
        + n2 (fun p : Al q × Jc q => E p.1 p.2)) * ny2 ≤ extra.val + 1 / 10 ^ 150 := by
      have sC : (1 : ℝ) / 1000 ≤ size.val * CC := by
        refine le_trans ?_ (mul_le_mul slow one zero_le_one s0)
        rw [mul_one]
      have sC0 : 0 ≤ size.val * CC := mul_nonneg s0 CC0
      have t0 : (250 : ℝ) * (1 / (10 ^ 55) ^ 5) ≤ u * (size.val * CC) := by
        have a : (250 : ℝ) * (1 / (10 ^ 55) ^ 5) ≤ u * (1 / 1000) := by rw [u_eq]; norm_num
        exact a.trans (mul_le_mul_of_nonneg_left sC u0)
      have c1 : 1200 * u * n2 (fun p : Al q × Jc q => cv (A p.1 p.2))
          + n2 (fun p : Al q × Jc q => E p.1 p.2) ≤ 1820 * u * (size.val * CC) := by
        have a := mul_le_mul_of_nonneg_left AF (show (0 : ℝ) ≤ 1200 * u by linarith only [u0])
        have uS : 0 ≤ u * (size.val * CC) := mul_nonneg u0 sC0
        have b : u * (u * (size.val * CC)) ≤ 1 / 100000 * (u * (size.val * CC)) :=
          mul_le_mul_of_nonneg_right us uS
        have d : u * (250 * (1 / (10 ^ 55) ^ 5)) ≤ 1 / 100000 * (250 * (1 / (10 ^ 55) ^ 5)) :=
          mul_le_mul_of_nonneg_right us (by positivity)
        have e : 1200 * u * (size.val * CC + (600 * u * size.val * CC + 250 * (1 / (10 ^ 55) ^ 5)))
            = 1200 * (u * (size.val * CC)) + 720000 * (u * (u * (size.val * CC)))
              + 1200 * (u * (250 * (1 / (10 ^ 55) ^ 5))) := by ring
        have f : 600 * u * size.val * CC = 600 * (u * (size.val * CC)) := by ring
        linarith only [a, b, d, e, f, EF, t0, uS]
      set s' := size.val * CC with hs'
      have snC : (1 - 600 * u) * s' ≤ size.val * cn := by
        have := mul_le_mul_of_nonneg_left cnl s0
        refine le_trans (le_of_eq ?_) this
        rw [hs']; ring
      have yle := undo_norm _ _ ny20 nyb
      have a := mul_le_mul c1 yle ny20 (mul_nonneg (by linarith only [u0]) sC0)
      refine (a.trans ?_)
      have s'big : s' ≤ 10 ^ 14 := by
        refine (mul_le_mul shigh big CC0 (by norm_num)).trans ?_
        norm_num
      have tiny : 1820 * u * s' * (2 / 10 ^ 158) ≤ 1 / 10 ^ 151 := by
        have h1 : 1820 * u * s' ≤ 1820 * (1 / 10 ^ 15) * 10 ^ 14 :=
          mul_le_mul (mul_le_mul_of_nonneg_left um (by norm_num)) s'big sC0 (by positivity)
        refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
        norm_num
      have main : 1820 * u * s' * ((1 + 501 * u) * normy.val)
          ≤ (1 - 620 * u) * (1 / 10 ^ 12) * (size.val * cn * normy.val) := by
        have k : 1820 * u * (1 + 501 * u) ≤ (1 - 620 * u) * (1 / 10 ^ 12) * (1 - 600 * u) := by
          rw [u_eq]; norm_num
        have z : 0 ≤ s' * normy.val := mul_nonneg sC0 ny0
        have h1 := mul_le_mul_of_nonneg_right k z
        have c0 : (0 : ℝ) ≤ (1 - 620 * u) * (1 / 10 ^ 12) :=
          mul_nonneg (by linarith only [us]) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right snC ny0) c0
        refine le_trans (le_of_eq (by ring)) (h1.trans (le_trans (le_of_eq (by ring)) h2))
      have t : (1 : ℝ) / (10 ^ 145) ^ 2 + 1 / 10 ^ 151 ≤ 1 / 10 ^ 150 := by norm_num
      have e : 1820 * u * s' * ((1 + 501 * u) * normy.val + 2 / 10 ^ 158)
          = 1820 * u * s' * ((1 + 501 * u) * normy.val) + 1820 * u * s' * (2 / 10 ^ 158) := by ring
      linarith only [e, main, tiny, ex.1, t]
    have total : n2 (fun s => app (Lk L) μ s - ∑ j, As s j * cv (y j))
        ≤ (1 + 16 * u) * e0.val + (1 + 504 * u) * normr.val + extra.val + 2 / 10 ^ 150 := by
      have t1 := n2_sub_le (fun s => app (Lk L) μ s) (fun s => cv (v s)) (fun s => ∑ j, As s j * cv (y j))
      have t2 := n2_sub_le (fun s => cv (v s)) (fun s => cv (w s)) (fun s => ∑ j, As s j * cv (y j))
      have t3 := n2_sub_le (fun s => cv (w s)) (fun s => ∑ j, cv (A s j) * cv (y j))
        (fun s => ∑ j, As s j * cv (y j))
      have Bt : B * (1 / (10 ^ 145) ^ 2) ≤ 1 / (10 ^ 140) ^ 2 :=
        (mul_le_mul_of_nonneg_right B19 (by positivity)).trans (by norm_num)
      have e : (1200 * u * n2 (fun p : Al q × Jc q => cv (A p.1 p.2))
            + n2 (fun p : Al q × Jc q => E p.1 p.2)) * ny2
          = 1200 * u * (n2 (fun p : Al q × Jc q => cv (A p.1 p.2)) * ny2)
            + n2 (fun p : Al q × Jc q => E p.1 p.2) * ny2 := by ring
      have tt : (1 : ℝ) / 10 ^ 157 + 3 / 10 ^ 158 + 1 / (10 ^ 140) ^ 2 + 1 / 10 ^ 150 ≤ 2 / 10 ^ 150 := by norm_num
      linarith only [t1, t2, t3, h1, p2, p3, p4, pay, e, Bt, tt]
    obtain ⟨ml, m0⟩ := up_mul M normr b.1 nr0
    obtain ⟨sl, s0'⟩ := add_low M a.1 m0 e00
    obtain ⟨tl, t0'⟩ := add_low M Xf s0' ex.2
    refine ⟨emf, t0', total.trans ?_⟩
    set m := (M.mul_rn normr up).val with hm
    set s1 := (M.add_rn (M.mul_rn normr up) e0).val with hs1
    have c : (1 + 17 * u) * (m + e0.val + extra.val)
        ≤ (1 + 20 * u) * (M.add_rn (M.add_rn (M.mul_rn normr up) e0) extra).val := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left tl (show (0 : ℝ) ≤ 1 + 20 * u by linarith only [u0]))
      have h1 : (1 - u) * (m + e0.val + extra.val) ≤ s1 + extra.val := by
        have z : 0 ≤ u * extra.val := mul_nonneg u0 ex.2
        have e : (1 - u) * (m + e0.val + extra.val) = (1 - u) * (m + e0.val) + extra.val - u * extra.val := by ring
        linarith only [sl, z, e]
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (1 + 20 * u) * (1 - u) from
        mul_nonneg (by linarith only [u0]) (by linarith only [us]))
      have k : 1 + 17 * u ≤ (1 + 20 * u) * (1 - u) * (1 - u) := by
        have e : (1 + 20 * u) * (1 - u) * (1 - u) = 1 + 18 * u - u * (39 * u) + 20 * (u * u * u) := by ring
        have a : u * (39 * u) ≤ u * 1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left um (by norm_num : (0 : ℝ) ≤ 39)).trans
      (by norm_num)) u0
        have z : 0 ≤ u * u * u := mul_nonneg (mul_nonneg u0 u0) u0
        linarith only [e, a, z]
      have z : 0 ≤ m + e0.val + extra.val := add_nonneg (add_nonneg m0 e00) ex.2
      have h3 := mul_le_mul_of_nonneg_right k z
      refine h3.trans (le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring))))
    have c1 : (1 + 16 * u) * e0.val ≤ (1 + 17 * u) * e0.val :=
      mul_le_mul_of_nonneg_right (by linarith only [u0]) e00
    have c2 : (1 + 504 * u) * normr.val ≤ (1 + 17 * u) * m + 2 / (10 ^ 150) ^ 2 := by
      have k : (1 + 504 * u) * normr.val ≤ (1 + 800000 * u) * normr.val :=
        mul_le_mul_of_nonneg_right (by linarith only [u0]) nr0
      have k2 : m ≤ (1 + 17 * u) * m := le_mul_of_one_le_left m0 (by linarith only [u0])
      have t : (0 : ℝ) ≤ 1 / (10 ^ 150) ^ 2 := by positivity
      linarith only [k, k2, ml, t]
    have c3 : extra.val + 2 / (10 ^ 150) ^ 2 ≤ (1 + 17 * u) * extra.val + 2 / (10 ^ 150) ^ 2 :=
      add_le_add (le_mul_of_one_le_left ex.2 (by linarith only [u0])) le_rfl
    rw [mul_add, mul_add] at c
    have c4 : extra.val ≤ (1 + 17 * u) * extra.val := le_mul_of_one_le_left ex.2 (by linarith only [u0])
    have t3 : (2 : ℝ) / 10 ^ 150 + 2 / (10 ^ 150) ^ 2 ≤ 1 / 10 ^ 149 := by norm_num
    linarith only [c, c1, c2, c4, t3]
  -- the result
  rcases mem with h | h | h
  · obtain ⟨Xf, q0, pn⟩ := pair_last M dfin d0 d1 fin h (a := n2 (app (Lk L) μ)) (fun Xf => (plain _ rfl Xf).2.1) (fun Xf => by
      refine ⟨?_, (plain _ rfl Xf).2.2⟩
      have b := projNorm_le C (Gk q r0 r1) (Lk L) d1' hsurj hlow μ (fun _ => 0)
      simpa only [mul_zero, Finset.sum_const_zero, sub_zero] using b)
    exact ⟨(plain _ rfl Xf).1, q0, pn⟩
  · obtain ⟨Xf, q0, pn⟩ := pair_last M dfin d0 d1 fin h
      (a := n2 (fun s => app (Lk L) μ s - ∑ j, app (Lk L) (fun t => C t j) s * cv (y j))) (fun Xf => (red _ rfl Xf).2.1) (fun Xf =>
        ⟨projNorm_le C (Gk q r0 r1) (Lk L) d1' hsurj hlow μ (fun j => cv (y j)), (red _ rfl Xf).2.2⟩)
    exact ⟨(red _ rfl Xf).1, q0, pn⟩
  · rw [h] at fin
    exact fin.elim

end defect.projected.Bound
