import Audit.defect.ProjectedBoundRun

/-!
# `projected_bound`, one pair: the steps

Lemmas for `pairKept.contract` (`ProjectedBoundPair.lean`), `defect/projected.py:857-870`.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)
open scoped ComplexConjugate

namespace defect.projected.Bound


/-! ### Small steps -/

lemma sq_n2F {α β : Type} [Fintype α] [Fintype β] (X : α → β → ℂ) :
    n2 (fun p : α × β => X p.1 p.2) ^ 2 = ∑ s, ∑ j, ‖X s j‖ ^ 2 := by
  rw [n2_sq, Fintype.sum_prod_type]

lemma mat_vec_le {α β : Type} [Fintype α] [Fintype β] (X : α → β → ℂ) (y : β → ℂ) :
    rn2 (fun s => ∑ j, ‖X s j‖ * ‖y j‖) ≤ n2 (fun p : α × β => X p.1 p.2) * n2 y := by
  have h : ∑ s, (∑ j, ‖X s j‖ * ‖y j‖) ^ 2 ≤ (∑ s, ∑ j, ‖X s j‖ ^ 2) * ∑ j, ‖y j‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), ← sq_n2F,
    Real.sqrt_sq (n2_nonneg _)]
  rfl

lemma sub_close (M : ArithModel) {a b : CF} (h : CFin (M.sub_rn a.1 b.1, M.sub_rn a.2 b.2)) :
    (CFin a ∧ CFin b) ∧ ‖cv (M.sub_rn a.1 b.1, M.sub_rn a.2 b.2) - (cv a - cv b)‖ ≤ u * ‖cv a - cv b‖ := by
  have h1 := sub_rn_isFin_args M h.1
  have h2 := sub_rn_isFin_args M h.2
  refine ⟨⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩, ?_⟩
  have r1 := sub_rn_rel_err M h.1
  have r2 := sub_rn_rel_err M h.2
  have sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg u_nonneg (norm_nonneg _)) ?_
  rw [mul_pow, sq, sq, mul_add, ← mul_pow, ← mul_pow]
  refine add_le_add ?_ ?_
  · have := pow_le_pow_left₀ (abs_nonneg _) r1 2
    rw [sq_abs, mul_pow, sq_abs, ← mul_pow] at this
    simpa [cv] using this
  · have := pow_le_pow_left₀ (abs_nonneg _) r2 2
    rw [sq_abs, mul_pow, sq_abs, ← mul_pow] at this
    simpa [cv] using this

/-- A computed norm, from above for the exact one. -/
lemma undo_norm (f n : ℝ) (n0 : 0 ≤ n) (h : |f - n| ≤ 500 * u * n + 1 / 10 ^ 158) :
    n ≤ (1 + 501 * u) * f + 2 / 10 ^ 158 := by
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100000 := by norm_num
  have us : u ≤ 1 / 100000 := um.trans small
  have a := (abs_le.1 h).1
  have k : 1 ≤ (1 + 501 * u) * (1 - 500 * u) := by
    have e : (1 + 501 * u) * (1 - 500 * u) = 1 + u * (1 - 250500 * u) := by ring
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg u0 (sub_nonneg.2 ((mul_le_mul_of_nonneg_left um (by norm_num : (0 : ℝ) ≤ 250500)).trans
      (by norm_num))))
  have b : (1 - 500 * u) * n ≤ f + 1 / 10 ^ 158 := by
    have e : (1 - 500 * u) * n = n - 500 * u * n := by ring
    linarith only [a, e]
  have c := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 1 + 501 * u by linarith only [u0])
  have d := mul_le_mul_of_nonneg_right k n0
  have t : (1 + 501 * u) * (1 / 10 ^ 158) ≤ 2 / 10 ^ 158 := by
    have : 1 + 501 * u ≤ 2 := by linarith only [us]
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
    ring
  rw [mul_add] at c
  linarith only [c, d, t]

/-- A product with `UP = 1 + 1e-9`. -/
lemma up_mul (M : ArithModel) (f : Float64Val) (ff : (M.mul_rn f (M.add_rn float64One (lit M (1 / 10 ^ 9)))).IsFin)
    (f0 : 0 ≤ f.val) :
    (1 + 800000 * u) * f.val - 1 / (10 ^ 150) ^ 2 ≤ (M.mul_rn f (M.add_rn float64One (lit M (1 / 10 ^ 9)))).val ∧
      0 ≤ (M.mul_rn f (M.add_rn float64One (lit M (1 / 10 ^ 9)))).val := by
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100000 := by norm_num
  have us : u ≤ 1 / 100000 := um.trans small
  obtain ⟨upf, uplo, -⟩ := up_facts M
  set up := M.add_rn float64One (lit M (1 / 10 ^ 9)) with hup
  obtain ⟨a, b⟩ := mul_low M ff f0 (le_trans (by positivity) uplo)
  refine ⟨le_trans (sub_le_sub_right ?_ _) a, b⟩
  have k : 1 + 800000 * u ≤ (1 - u) * up.val := by
    have h : 1 + 800000 * u ≤ (1 - u) * (1 + 9 / 10 ^ 10) := by rw [u_eq]; norm_num
    exact h.trans (mul_le_mul_of_nonneg_left uplo (by linarith only [us]))
  refine (mul_le_mul_of_nonneg_right k f0).trans (le_of_eq ?_)
  ring

/-- The part of one pair that both branches share. -/
lemma pair_first (M : ArithModel) {q : ℕ} (q10 : q ≤ 10)
    {L : (i : Fin 3) → Fin (gOrd q i) → Fin (gOrd q i) → Float64Val}
    {size em : Float64Val} {mhat v : Al q → CF} {μ : Al q → ℂ}
    (s0 : 0 ≤ size.val) (shigh : size.val ≤ 900)
    (spec : ∀ i (y : Fin (gOrd q i) → ℝ), ∑ a, (∑ b, (L i a b).val * y b) ^ 2 ≤ size.val ^ 2 * ∑ b, y b ^ 2)
    (data : em.IsFin → 0 ≤ em.val ∧ ∃ mm, 0 ≤ mm ∧ (∀ s, CFin (mhat s)) ∧ (∀ s, ‖cv (mhat s)‖ ≤ mm) ∧
      ∀ s, ‖μ s - cv (mhat s)‖ + 9 / 10 ^ 13 * mm ≤ (1 + 10 * u) * em.val + 1 / 10 ^ 190)
    (hv : ∀ s : Al q, CFin (v s) → (∀ a', (L s.1 s.2.1 a').IsFin ∧ CFin (mhat ⟨s.1, (a', s.2.2)⟩)) ∧
      ‖cv (v s) - ∑ a', ((L s.1 s.2.1 a').val : ℂ) * cv (mhat ⟨s.1, (a', s.2.2)⟩)‖
        ≤ 100 * u * ∑ a', |(L s.1 s.2.1 a').val| * ‖cv (mhat ⟨s.1, (a', s.2.2)⟩)‖ + 1 / (10 ^ 145) ^ 2)
    (e0f : (M.mul_rn (M.mul_rn size em) (M.sqrt_rn (lit M (Fintype.card (Al q) : ℝ)))).IsFin)
    (vf : ∀ s, CFin (v s)) :
    em.IsFin ∧ 0 ≤ (M.mul_rn (M.mul_rn size em) (M.sqrt_rn (lit M (Fintype.card (Al q) : ℝ)))).val ∧
      n2 (fun s => app (Lk L) μ s - cv (v s))
        ≤ (1 + 16 * u) * (M.mul_rn (M.mul_rn size em) (M.sqrt_rn (lit M (Fintype.card (Al q) : ℝ)))).val
          + 1 / 10 ^ 157 := by
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100000 := by norm_num
  have us : u ≤ 1 / 100000 := um.trans small
  set N : ℕ := Fintype.card (Al q) with hN
  set sq := M.sqrt_rn (lit M (N : ℝ)) with hsqd
  set e0 := M.mul_rn (M.mul_rn size em) sq with he0
  have N341 : N ≤ 341 := card_Al_le q10
  have N1 : 1 ≤ N := Fintype.card_pos_iff.2 ⟨⟨1, (⟨0, Nat.succ_pos q⟩, ⟨0, Nat.succ_pos q⟩)⟩⟩
  set B := Real.sqrt (N : ℝ) with hB
  have Nr : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have B1 : 1 ≤ B := Real.le_sqrt_of_sq_le (by simpa using Nr)
  have B0 : 0 ≤ B := le_trans zero_le_one B1
  have B19 : B ≤ 19 := (Real.sqrt_le_left (by norm_num)).2
    (by exact_mod_cast le_trans N341 (by norm_num : 341 ≤ 19 ^ 2))
  have cardB : (Fintype.card (Al q) : ℝ) ≤ B ^ 2 := by rw [hB, Real.sq_sqrt (Nat.cast_nonneg _)]
  have a1 := mul_rn_isFin_args M e0f
  have a2 := mul_rn_isFin_args M a1.1
  have emf := a2.2
  obtain ⟨em0, mm, mm0, mf, mmax, close⟩ := data emf
  have nl := Rel.natLit M (n := N) (le_trans N341 (by norm_num))
  have sqv : sq.val = M.rn B := by rw [hsqd, sqrt_rn_val M a1.2, nl.2]
  have sqlo : (1 - 2 * u) * B ≤ sq.val := by
    rw [sqv]
    refine le_trans ?_ (rn_low M B0)
    have t : (1 : ℝ) / (10 ^ 150) ^ 2 ≤ u * B := by
      have a : (1 : ℝ) / (10 ^ 150) ^ 2 ≤ u := by rw [u_eq]; norm_num
      exact a.trans (le_mul_of_one_le_right u0 B1)
    linarith only [t]
  obtain ⟨m1l, m10⟩ := mul_low M a1.1 s0 em0
  obtain ⟨e0l, e00⟩ := mul_low M e0f m10 (by rw [sqv]; exact rn_nonneg M B0)
  rw [← he0] at e0l e00
  refine ⟨emf, e00, ?_⟩
  set se := size.val * em.val with hse
  have se0 : 0 ≤ se := mul_nonneg s0 em0
  have seB : B * se ≤ (1 + 5 * u) * e0.val + 1 / (10 ^ 145) ^ 2 := by
    have p0 : (0 : ℝ) ≤ (1 - 2 * u) * B := mul_nonneg (by linarith only [us]) B0
    have h1 : ((1 - u) * se - 1 / (10 ^ 150) ^ 2) * ((1 - 2 * u) * B) ≤ (M.mul_rn size em).val * sq.val := by
      rcases le_or_gt 0 ((1 - u) * se - 1 / (10 ^ 150) ^ 2) with c | c
      · exact mul_le_mul m1l sqlo p0 m10
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg c.le p0)
          (mul_nonneg m10 (by rw [sqv]; exact rn_nonneg M B0))
    have h2 := le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by
      linarith only [us])) (1 / (10 ^ 150) ^ 2)) e0l
    have c4 : 1 - 4 * u ≤ (1 - u) * ((1 - u) * (1 - 2 * u)) := by
      have e : (1 - u) * ((1 - u) * (1 - 2 * u)) = 1 - 4 * u + u * u * (5 - 2 * u) := by ring
      rw [e]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg u0 u0) (by linarith only [us]))
    have h3 : (1 - 4 * u) * (B * se) ≤ e0.val + 40 * (1 / (10 ^ 150) ^ 2) := by
      have a := mul_le_mul_of_nonneg_right c4 (mul_nonneg B0 se0)
      have b : (1 - u) * ((1 - 2 * u) * B * (1 / (10 ^ 150) ^ 2)) ≤ 19 * (1 / (10 ^ 150) ^ 2) := by
        refine (mul_le_of_le_one_left (mul_nonneg p0 (by positivity)) (by linarith only [u0])).trans ?_
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left B0 (by linarith only [u0])).trans B19) (by positivity)
      have e : (1 - u) * (((1 - u) * se - 1 / (10 ^ 150) ^ 2) * ((1 - 2 * u) * B))
          = (1 - u) * ((1 - u) * (1 - 2 * u)) * (B * se) - (1 - u) * ((1 - 2 * u) * B * (1 / (10 ^ 150) ^ 2)) := by ring
      have t : (0 : ℝ) ≤ 1 / (10 ^ 150) ^ 2 := by positivity
      linarith only [a, b, e, h2, t]
    have k : 1 ≤ (1 + 5 * u) * (1 - 4 * u) := by
      have e : (1 + 5 * u) * (1 - 4 * u) = 1 + u * (1 - 20 * u) := by ring
      rw [e]
      exact le_add_of_nonneg_right (mul_nonneg u0 (by linarith only [us]))
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + 5 * u by linarith only [u0])
    have h5 := mul_le_mul_of_nonneg_right k (mul_nonneg B0 se0)
    have t : (1 + 5 * u) * (40 * (1 / (10 ^ 150) ^ 2)) ≤ 1 / (10 ^ 145) ^ 2 := by
      have : 1 + 5 * u ≤ 2 := by linarith only [us]
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      norm_num
    linarith only [h4, h5, t]
  -- the moments
  set D := (1 + 10 * u) * em.val + 1 / 10 ^ 190 - 9 / 10 ^ 13 * mm with hD
  have D0 : 0 ≤ D := by
    have h := close ⟨1, (⟨0, Nat.succ_pos q⟩, ⟨0, Nat.succ_pos q⟩)⟩
    have := norm_nonneg (μ ⟨1, (⟨0, Nat.succ_pos q⟩, ⟨0, Nat.succ_pos q⟩)⟩
      - cv (mhat ⟨1, (⟨0, Nat.succ_pos q⟩, ⟨0, Nat.succ_pos q⟩)⟩))
    linarith only [h, this, hD]
  have p1 : n2 (fun s => app (Lk L) μ s - app (Lk L) (fun t => cv (mhat t)) s) ≤ size.val * (B * D) := by
    have e : (fun s => app (Lk L) μ s - app (Lk L) (fun t => cv (mhat t)) s)
        = app (Lk L) (fun t => μ t - cv (mhat t)) := by
      funext s
      unfold app
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => (mul_sub _ _ _).symm
    rw [e]
    refine (n2_app_le s0 spec _).trans (mul_le_mul_of_nonneg_left ?_ s0)
    exact n2_le_card D0 B0 cardB fun s => by linarith only [close s, hD]
  have p2 : n2 (fun s => app (Lk L) (fun t => cv (mhat t)) s - cv (v s))
      ≤ B * (400 * u * size.val * mm + 1 / (10 ^ 145) ^ 2) := by
    refine n2_le_card (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) u0) s0) mm0)
      (by positivity)) B0 cardB fun s => ?_
    have h : CFin (v s) → (∀ a', (L s.1 s.2.1 a').IsFin ∧ CFin (mhat ⟨s.1, (a', s.2.2)⟩)) ∧
        ‖cv (v s) - ∑ a', ((L s.1 s.2.1 a').val : ℂ) * cv (mhat ⟨s.1, (a', s.2.2)⟩)‖
          ≤ 100 * u * ∑ a', |(L s.1 s.2.1 a').val| * ‖cv (mhat ⟨s.1, (a', s.2.2)⟩)‖ + 1 / (10 ^ 145) ^ 2 := hv s
    have h2 := (h (vf s)).2
    rw [app_Lk, norm_sub_rev]
    refine h2.trans (add_le_add ?_ le_rfl)
    have s1 : ∑ a', |(L s.1 s.2.1 a').val| * ‖cv (mhat ⟨s.1, (a', s.2.2)⟩)‖ ≤ 4 * size.val * mm := by
      refine le_trans (Finset.sum_le_sum fun a' _ => mul_le_mul_of_nonneg_left (mmax _) (abs_nonneg _)) ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ mm0
      exact row_abs_le (le_trans (gOrd_le q s.1) (by omega)) (fun a b => (L s.1 a b).val) s0
        (spec s.1) s.2.1
    refine (mul_le_mul_of_nonneg_left s1 (mul_nonneg (by norm_num) u0)).trans (le_of_eq ?_)
    ring
  have tri := n2_sub_le (fun s => app (Lk L) μ s) (fun s => app (Lk L) (fun t => cv (mhat t)) s)
    (fun s => cv (v s))
  refine tri.trans ((add_le_add p1 p2).trans ?_)
  have z : size.val * mm * (400 * u - 9 / 10 ^ 13) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg s0 mm0) (by rw [u_eq]; norm_num)
  have zB := mul_nonpos_of_nonneg_of_nonpos B0 z
  have t1 : size.val * (B * (1 / 10 ^ 190)) ≤ 1 / 10 ^ 180 := by
    refine (mul_le_mul shigh (mul_le_mul_of_nonneg_right B19 (by positivity))
      (mul_nonneg B0 (by positivity)) (by norm_num)).trans ?_
    norm_num
  have t2 : B * (1 / (10 ^ 145) ^ 2) ≤ 1 / (10 ^ 140) ^ 2 :=
    (mul_le_mul_of_nonneg_right B19 (by positivity)).trans (by norm_num)
  have eq : size.val * (B * D) + B * (400 * u * size.val * mm + 1 / (10 ^ 145) ^ 2)
      = (1 + 10 * u) * (B * se) + size.val * (B * (1 / 10 ^ 190))
        + B * (size.val * mm * (400 * u - 9 / 10 ^ 13)) + B * (1 / (10 ^ 145) ^ 2) := by
    rw [hD, hse]; ring
  have m := mul_le_mul_of_nonneg_left seB (show (0 : ℝ) ≤ 1 + 10 * u by linarith only [u0])
  have k : (1 + 10 * u) * ((1 + 5 * u) * e0.val + 1 / (10 ^ 145) ^ 2)
      ≤ (1 + 16 * u) * e0.val + 1 / (10 ^ 140) ^ 2 := by
    have c : (1 + 10 * u) * (1 + 5 * u) ≤ 1 + 16 * u := by
      have e : (1 + 10 * u) * (1 + 5 * u) = 1 + 15 * u + u * (50 * u) := by ring
      have : u * (50 * u) ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith only [us]) u0
      linarith only [e, this]
    have a := mul_le_mul_of_nonneg_right c e00
    have b : (1 + 10 * u) * (1 / (10 ^ 145) ^ 2) ≤ 1 / (10 ^ 140) ^ 2 := by
      have : 1 + 10 * u ≤ 2 := by linarith only [us]
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      norm_num
    rw [mul_add, ← mul_assoc]
    exact add_le_add a b
  have tt : (1 : ℝ) / 10 ^ 180 + 1 / (10 ^ 140) ^ 2 + 1 / (10 ^ 140) ^ 2 ≤ 1 / 10 ^ 157 := by norm_num
  linarith only [eq, zB, t1, t2, m, k, tt]

/-- From `X` to `kept`. -/
lemma pair_last (M : ArithModel) {defect kept X : Float64Val} {a P : ℝ}
    (dfin : defect.IsFin) (d0 : 0 ≤ defect.val) (d1 : defect.val < 1 / 10 ^ 6) (fin : kept.IsFin)
    (ek : kept = M.div_rn (M.mul_rn X X) (M.sub_rn float64One defect)) (X0 : X.IsFin → 0 ≤ X.val)
    (hX : X.IsFin → P ≤ a / Real.sqrt (1 - defect.val) ∧ a ≤ (1 + 20 * u) * X.val + 1 / 10 ^ 149) :
    X.IsFin ∧ 0 ≤ kept.val ∧ P ≤ (1 + 30 * u) * Real.sqrt kept.val + 1 / 10 ^ 148 := by
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100000 := by norm_num
  have us : u ≤ 1 / 100000 := um.trans small
  have qfin : (M.div_rn (M.mul_rn X X) (M.sub_rn float64One defect)).IsFin := ek ▸ fin
  have Xf : X.IsFin := by
    have h1d : (1 : ℝ) / 2 ≤ 1 - defect.val := by
      have : (1 : ℝ) / 10 ^ 6 ≤ 1 / 2 := by norm_num
      linarith only [d1, this]
    have om : |1 - defect.val| ≤ omegaMax := by
      rw [abs_of_nonneg (by linarith only [h1d])]
      exact le_trans (by linarith only [d0]) (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
    have ode : M.sub_rn float64One defect = lit M (1 - defect.val) := by
      rw [sub_rn_finite M isFin_float64One dfin, val_float64One]
      rfl
    have odf : (M.sub_rn float64One defect).IsFin := ode ▸ (lit_val M om).1
    have od0 : (M.sub_rn float64One defect).val ≠ 0 := by
      rw [ode, (lit_val M om).2]
      have : (1 : ℝ) / 2 ≤ M.rn (1 - defect.val) :=
        le_rn_of_le M (f := 1 / 2) ⟨1, -1, by norm_num, by norm_num, by norm_num⟩ h1d
      exact (lt_of_lt_of_le (by norm_num) this).ne'
    exact (mul_rn_isFin_args M (div_dividend_fin M odf od0 qfin)).1
  have x0 := X0 Xf
  obtain ⟨-, q0, f⟩ := finish M dfin d0 d1 x0 qfin
  rw [← ek] at q0 f
  refine ⟨Xf, q0, ?_⟩
  obtain ⟨p, al⟩ := hX Xf
  set R := Real.sqrt (1 - defect.val) with hR
  have R9 : 99 / 100 ≤ R := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (1 : ℝ) / 10 ^ 6 ≤ 1 - (99 / 100) ^ 2 := by norm_num
    linarith only [d1, this]
  have R0 : 0 < R := lt_of_lt_of_le (by norm_num) R9
  refine p.trans ?_
  refine (div_le_div_of_nonneg_right al R0.le).trans ?_
  rw [add_div, mul_div_assoc]
  have t : (1 : ℝ) / 10 ^ 149 / R ≤ 2 / 10 ^ 149 := by
    rw [div_le_iff₀ R0]
    have := mul_le_mul_of_nonneg_left R9 (show (0 : ℝ) ≤ 2 / 10 ^ 149 by positivity)
    refine le_trans ?_ this
    norm_num
  have m := mul_le_mul_of_nonneg_left f (show (0 : ℝ) ≤ 1 + 20 * u by linarith only [u0])
  have c : (1 + 20 * u) * (1 + 4 * u) ≤ 1 + 30 * u := by
    have e : (1 + 20 * u) * (1 + 4 * u) = 1 + 24 * u + u * (80 * u) := by ring
    have : u * (80 * u) ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith only [us]) u0
    linarith only [e, this, u0]
  have c2 := mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg kept.val)
  have t2 : (1 + 20 * u) * (1 / 10 ^ 149) ≤ 2 / 10 ^ 149 := by
    have : 1 + 20 * u ≤ 2 := by linarith only [us]
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
    ring
  have tt : (2 : ℝ) / 10 ^ 149 + 2 / 10 ^ 149 ≤ 1 / 10 ^ 148 := by norm_num
  rw [mul_add, ← mul_assoc] at m
  linarith only [m, c2, t, t2, tt]

end defect.projected.Bound
