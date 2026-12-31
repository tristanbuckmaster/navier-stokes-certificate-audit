import Audit.adjoint.AdjointCellAnalysis

/-!
The proof of `cell_bounds.analysis.contract` (statement in `AdjointCellAnalysis.lean`).
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts arith.fma_products arith.kernels.fma_product

open cell_bounds in
theorem cell_bounds.analysis.contract : cell_bounds.analysis.Contract := by
  intro M lastError N1 nn N2 J1 J2 K F back2 back1 src neg keys N14 N24 hJ1 hJ2 inj half hneg hsrc h2 h1 rep kept G hG
    nd Y Y0 hY fin
  have u0 := u_nonneg
  have eta := etaMin_nonneg
  have N1p : 1 ≤ N1 := by omega
  have N2p : 1 ≤ N2 := by omega
  unfold cell_bounds.analysis at hG
  obtain ⟨P, hP, hG⟩ := Prog.mem_bind.1 hG
  obtain ⟨Q, hQ, hG⟩ := Prog.mem_bind.1 hG
  have hG := Prog.mem_pure.1 hG
  have c1 := product.contract M lastError hP (show N2 < 2 ^ 50 from lt_of_le_of_lt N24 (by norm_num)) rep kept
  have c2 := product.contract M lastError hQ (show N1 < 2 ^ 50 from lt_of_le_of_lt N14 (by norm_num)) rep kept
  set y : Fin N1 → Fin N2 → ℝ := fun n1 n2 => (F n1 nd n2).val with hy
  -- the held entry of the second product that a key reads, finite
  have Qfin : ∀ k, (Q (src k).1 (finProdFinEquiv (nd, (src k).2)) : ComplexF).IsFin := fun k => by
    have f := fin k
    rw [hG] at f
    dsimp only at f
    cases h : neg k <;> simp only [h, Bool.false_eq_true, if_false, if_true] at f
    · exact f
    · exact ⟨f.1, isFin_neg_iff.1 f.2⟩
  -- the two bounds (P) at a key
  have P2 : ∀ (k : Fin K) (part : ℕ), part < 2 → _ := fun k part hp =>
    c2 (src k).1 (finProdFinEquiv (nd, (src k).2)) part hp
  have Pfin : ∀ (k : Fin K) (n1 : Fin N1) (p : Fin 2),
      (P (finProdFinEquiv (n1, nd)) (finProdFinEquiv ((src k).2, p)) : Float64Val).IsFin := by
    intro k n1 p
    have f := ((P2 k 0 (by norm_num)).finite (by exact (Qfin k).1) n1).2
    simp only [as_complex, Equiv.symm_apply_apply] at f
    fin_cases p
    · exact f.1
    · exact f.2
  have P1 : ∀ (k : Fin K) (n1 : Fin N1) (p : Fin 2), _ := fun k n1 p =>
    c1 (finProdFinEquiv (n1, nd)) (finProdFinEquiv ((src k).2, p)) 0 (by simp [width, is_complex_of])
  have Ffin : ∀ (k : Fin K) (n1 : Fin N1) (n2 : Fin N2), (F n1 nd n2).IsFin := by
    intro k n1 n2
    have f := ((P1 k n1 0).finite (by exact Pfin k n1 0) n2).1
    simp only [as_complex, Equiv.symm_apply_apply] at f
    exact f.1
  refine ⟨fun ⟨k⟩ n1 n2 => Ffin k n1 n2, ?_⟩
  -- the first transform, exact where a key does not use it
  classical
  set R2 : ℕ → Fin N2 → ℂ := fun k n => TwoStep.rt N2 (-((k : ℤ) * ((n : ℕ) : ℤ))) with hR2
  set A : Fin N1 → ℕ → ℂ := fun n1 k =>
    if h : ∃ kk : Fin K, ((src kk).2 : ℕ) = k then
      ⟨Float64Val.val (P (finProdFinEquiv (n1, nd)) (finProdFinEquiv ((src h.choose).2, 0))),
        Float64Val.val (P (finProdFinEquiv (n1, nd)) (finProdFinEquiv ((src h.choose).2, 1)))⟩
    else TwoStep.part1 y n1 (k : ℤ) with hA
  have Akey : ∀ (n1 : Fin N1) (kk : Fin K), A n1 ((src kk).2 : ℕ) =
      ⟨Float64Val.val (P (finProdFinEquiv (n1, nd)) (finProdFinEquiv ((src kk).2, 0))),
        Float64Val.val (P (finProdFinEquiv (n1, nd)) (finProdFinEquiv ((src kk).2, 1)))⟩ := by
    intro n1 kk
    have h : ∃ k' : Fin K, ((src k').2 : ℕ) = ((src kk).2 : ℕ) := ⟨kk, rfl⟩
    have e : (src h.choose).2 = (src kk).2 := Fin.ext h.choose_spec
    simp only [hA, dif_pos h, e]
  set b := (1002 / 1000 * (N2 : ℝ) + 41 / 10) * u * Y + 4 * N2 * etaMin with hb
  have b0 : 0 ≤ b := by positivity
  have hAb : ∀ n1 k, k ≤ J2 → ‖A n1 k - TwoStep.part1 y n1 (k : ℤ)‖ ≤ b := by
    intro n1 k hk
    by_cases h : ∃ kk : Fin K, ((src kk).2 : ℕ) = k
    swap
    · simp only [hA, dif_neg h, sub_self, norm_zero]; exact b0
    obtain ⟨kk, rfl⟩ := h
    rw [Akey]
    set T : Fin N2 → ℂ := fun n => ⟨(back2 n (src kk).2 0).val, (back2 n (src kk).2 1).val⟩ with hT
    have part : ∀ p : Fin 2,
        |Float64Val.val (P (finProdFinEquiv (n1, nd)) (finProdFinEquiv ((src kk).2, p))) -
            ∑ n, y n1 n * (back2 n (src kk).2 p).val| ≤
          gamma N2 * (∑ n, |y n1 n| * |(back2 n (src kk).2 p).val|) + 2 * N2 * etaMin := by
      intro p
      have e := (P1 kk n1 p).error (by exact Pfin kk n1 p)
      simp only [width, is_complex_of, Bool.false_eq_true, if_false, one_mul] at e
      have es : exact_sum false 0 (fun q => as_complex (k := .real) (F n1 nd q))
          (fun q => as_complex (k := .real) (back2 q (src kk).2 p)) = ∑ n, y n1 n * (back2 n (src kk).2 p).val := by
        rw [exact_sum_real]; rfl
      have ss : size_sum false 0 (fun q => as_complex (k := .real) (F n1 nd q))
          (fun q => as_complex (k := .real) (back2 q (src kk).2 p)) =
            ∑ n, |y n1 n| * |(back2 n (src kk).2 p).val| := by
        unfold size_sum
        refine Finset.sum_congr rfl fun q _ => ?_
        simp [width, term, factors, as_complex, abs_mul, hy]
      simp only [Equiv.symm_apply_apply] at e
      rw [es, ss] at e
      exact e
    have F1 := first_step N2p N24 (fun n => y n1 n) T (R2 ((src kk).2 : ℕ))
      ⟨Float64Val.val (P (finProdFinEquiv (n1, nd)) (finProdFinEquiv ((src kk).2, 0))),
        Float64Val.val (P (finProdFinEquiv (n1, nd)) (finProdFinEquiv ((src kk).2, 1)))⟩
      Y Y0 (fun n => hY n1 n) (fun n => rt_norm _ _) (fun n => (h2 n (src kk).2).2.2) (part 0) (part 1)
    exact F1
  -- the second transform
  set R1 : ℤ → Fin N1 → ℂ := fun h n => TwoStep.rt N1 (-(h * ((n : ℕ) : ℤ))) with hR1
  set h1of : Fin K → ℤ := fun k => (((src k).1 : ℕ) : ℤ) - (J1 : ℤ) with hh1
  set ex : ℤ → ℕ → ℂ := fun h k => (N1 : ℂ)⁻¹ * ∑ n1, R1 h n1 * A n1 k with hex
  set α := (285 / 100 * (N1 : ℝ) + 41 / 10) * u with hα
  set ε := 6 * (N1 : ℝ) * etaMin with hε
  have α0 : 0 ≤ α := by positivity
  have ε0 : 0 ≤ ε := by positivity
  set pk : ℕ → ℝ := fun k => Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1, ‖A n1 k‖ ^ 2) with hpk
  have held : ∀ kk : Fin K, ‖(Q (src kk).1 (finProdFinEquiv (nd, (src kk).2)) : ComplexF).val -
      ex (h1of kk) ((src kk).2 : ℕ)‖ ≤ α * pk ((src kk).2 : ℕ) + ε := by
    intro kk
    set w : ComplexF := Q (src kk).1 (finProdFinEquiv (nd, (src kk).2)) with hw
    set T : Fin N1 → ℂ := fun n => (back1 (src kk).1 n).val with hT
    set Ak : Fin N1 → ℂ := fun n => A n ((src kk).2 : ℕ) with hAk
    have entry : ∀ q : Fin N1,
        (Float64Val.val (P (finProdFinEquiv (q, nd)) (finProdFinEquiv ((src kk).2, 0))) = (Ak q).re) ∧
        (Float64Val.val (P (finProdFinEquiv (q, nd)) (finProdFinEquiv ((src kk).2, 1))) = (Ak q).im) := by
      intro q
      simp only [hAk, Akey]
      exact ⟨trivial, trivial⟩
    have part : ∀ p : ℕ, p < 2 → |(if p = 0 then w.val.re else w.val.im) -
        (if p = 0 then (∑ n, T n * Ak n).re else (∑ n, T n * Ak n).im)| ≤
          gamma (2 * N1) * (∑ n, ‖T n‖ * ‖Ak n‖) + 4 * N1 * etaMin := by
      intro p hp
      have wf : (part_of (as_complex (k := .complex) w) p).IsFin := by
        unfold part_of; split_ifs
        exacts [(Qfin kk).1, (Qfin kk).2]
      have e := (P2 kk p hp).error wf
      simp only [width, is_complex_of, if_true, as_complex, Equiv.symm_apply_apply] at e
      set X : Fin N1 → ComplexF := fun q => back1 (src kk).1 q with hX
      set Z : Fin N1 → ComplexF := fun q =>
        ((P (finProdFinEquiv (q, nd)) (finProdFinEquiv ((src kk).2, 0)) : Float64Val),
          (P (finProdFinEquiv (q, nd)) (finProdFinEquiv ((src kk).2, 1)) : Float64Val)) with hZ
      have Xv : ∀ q, (X q).1.val = (T q).re ∧ (X q).2.val = (T q).im := fun q => ⟨rfl, rfl⟩
      have Zv : ∀ q, (Z q).1.val = (Ak q).re ∧ (Z q).2.val = (Ak q).im := fun q => entry q
      have es : exact_sum true p X Z = if p = 0 then (∑ n, T n * Ak n).re else (∑ n, T n * Ak n).im := by
        interval_cases p
        · rw [exact_sum_re, if_pos rfl, Complex.re_sum]
          exact Finset.sum_congr rfl fun q _ => by
            rw [(Xv q).1, (Xv q).2, (Zv q).1, (Zv q).2, Complex.mul_re]
        · rw [exact_sum_im, if_neg one_ne_zero, Complex.im_sum]
          exact Finset.sum_congr rfl fun q _ => by
            rw [(Xv q).1, (Xv q).2, (Zv q).1, (Zv q).2, Complex.mul_im]
      have ss : size_sum true p X Z ≤ ∑ n, ‖T n‖ * ‖Ak n‖ := by
        unfold size_sum
        refine Finset.sum_le_sum fun q _ => ?_
        have two : ∀ a b c d : ℝ, |a * c| + |b * d| ≤ ‖(⟨a, b⟩ : ℂ)‖ * ‖(⟨c, d⟩ : ℂ)‖ := by
          intro a b c d
          rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_mk,
            ← Real.sqrt_mul (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
          refine Real.le_sqrt_of_sq_le ?_
          rw [abs_mul, abs_mul, ← abs_mul_abs_self a, ← abs_mul_abs_self b, ← abs_mul_abs_self c,
            ← abs_mul_abs_self d]
          nlinarith [sq_nonneg (|a| * |d| - |b| * |c|)]
        interval_cases p
        · have := two (T q).re (T q).im (Ak q).re (Ak q).im
          rw [Complex.eta, Complex.eta] at this
          simpa [width, term, factors, Finset.sum_range_succ, val_neg, (Xv q).1, (Xv q).2, (Zv q).1, (Zv q).2,
            abs_neg, abs_mul] using this
        · have := two (T q).re (T q).im (Ak q).im (Ak q).re
          rw [Complex.eta] at this
          have sw : ‖(⟨(Ak q).im, (Ak q).re⟩ : ℂ)‖ = ‖Ak q‖ := by
            rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_apply, add_comm]
          rw [sw] at this
          simpa [width, term, factors, Finset.sum_range_succ, (Xv q).1, (Xv q).2, (Zv q).1, (Zv q).2,
            abs_mul] using this
      have pv : (part_of w p).val = if p = 0 then w.val.re else w.val.im := by
        unfold part_of; split_ifs <;> rfl
      rw [pv, es] at e
      refine e.trans ?_
      have g0 := (gamma_small (show 2 * N1 ≤ 806 by omega)).1
      have m := mul_le_mul_of_nonneg_left ss g0
      push_cast
      linarith
    have S := second_step N1p N14 T (R1 (h1of kk)) Ak w.val (fun n => rt_norm _ _)
      (fun n => (h1 (src kk).1 n).2) (by simpa using part 0 (by norm_num)) (by simpa using part 1 (by norm_num))
    exact S
  -- the weights
  set m : ℤ → ℕ → ℝ := fun h k =>
    ∑ kk ∈ Finset.univ.filter (fun kk : Fin K => h1of kk = h ∧ ((src kk).2 : ℕ) = k),
      (if keys kk = 0 then (1 : ℝ) else 2) with hm
  have keyinj : ∀ a c : Fin K, h1of a = h1of c → ((src a).2 : ℕ) = ((src c).2 : ℕ) → a = c := by
    intro a c e1 e2
    apply inj
    have a1 := (hsrc a).1
    have a2 := (hsrc a).2
    have c1' := (hsrc c).1
    have c2' := (hsrc c).2
    have ha := half a
    have hc := half c
    have s1 : (if (keys a).2 < 0 then -(keys a).1 else (keys a).1) =
        (if (keys c).2 < 0 then -(keys c).1 else (keys c).1) := by
      rw [← a1, ← c1']; exact e1
    have s2 : |(keys a).2| = |(keys c).2| := by rw [← a2, ← c2', e2]
    refine Prod.ext ?_ ?_ <;>
    · rcases abs_cases (keys a).2 with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;> rcases abs_cases (keys c).2 with ⟨x2, y2⟩ | ⟨x2, y2⟩ <;>
        split_ifs at s1 <;> omega
  have one : ∀ (h : ℤ) (k : ℕ), (Finset.univ.filter (fun kk : Fin K => h1of kk = h ∧ ((src kk).2 : ℕ) = k)) = ∅ ∨
      ∃ a, (Finset.univ.filter (fun kk : Fin K => h1of kk = h ∧ ((src kk).2 : ℕ) = k)) = {a} ∧
        h1of a = h ∧ ((src a).2 : ℕ) = k := by
    intro h k
    rcases (Finset.univ.filter (fun kk : Fin K => h1of kk = h ∧ ((src kk).2 : ℕ) = k)).eq_empty_or_nonempty with
      e | ⟨a, ha⟩
    · exact Or.inl e
    have ha' := (Finset.mem_filter.1 ha).2
    refine Or.inr ⟨a, Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun c hc => ?_⟩, ha'⟩
    have hc' := (Finset.mem_filter.1 hc).2
    exact keyinj c a (hc'.1.trans ha'.1.symm) (hc'.2.trans ha'.2.symm)
  have m0 : ∀ h k, 0 ≤ m h k := fun h k => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have m2 : ∀ h k, m h k ≤ 2 := by
    intro h k
    rcases one h k with e | ⟨a, e, -⟩
    · simp only [hm, e, Finset.sum_empty]; norm_num
    · simp only [hm, e, Finset.sum_singleton]; split_ifs <;> norm_num
  have mneg : ∀ h : ℤ, h < 0 → m h 0 = 0 := by
    intro h hh
    rcases one h 0 with e | ⟨a, -, e1, e2⟩
    · simp only [hm, e, Finset.sum_empty]
    exfalso
    have a1 := (hsrc a).1
    have a2 := (hsrc a).2
    rw [e2] at a2
    have z : (keys a).2 = 0 := abs_eq_zero.1 (by rw [← a2]; rfl)
    have ha := half a
    rw [z] at a1 ha
    simp only [lt_irrefl, if_false] at a1
    change h1of a = (keys a).1 at a1
    omega
  have m00 : m 0 0 ≤ 1 := by
    rcases one 0 0 with e | ⟨a, e, e1, e2⟩
    · simp only [hm, e, Finset.sum_empty]; norm_num
    have a1 := (hsrc a).1
    have a2 := (hsrc a).2
    rw [e2] at a2
    have z : (keys a).2 = 0 := abs_eq_zero.1 (by rw [← a2]; rfl)
    rw [z] at a1
    simp only [lt_irrefl, if_false] at a1
    change h1of a = (keys a).1 at a1
    have z1 : (keys a).1 = 0 := by omega
    have : keys a = 0 := Prod.ext z1 z
    simp only [hm, e, Finset.sum_singleton, if_pos this, le_refl]
  -- a second transform with the relative bound only
  set B : ℤ → ℕ → ℂ := fun h k =>
    if hh : ∃ kk : Fin K, h1of kk = h ∧ ((src kk).2 : ℕ) = k then
      (Q (src hh.choose).1 (finProdFinEquiv (nd, (src hh.choose).2)) : ComplexF).val
    else ex h k with hB
  have Bkey : ∀ kk, B (h1of kk) ((src kk).2 : ℕ) =
      (Q (src kk).1 (finProdFinEquiv (nd, (src kk).2)) : ComplexF).val := by
    intro kk
    have hh : ∃ a : Fin K, h1of a = h1of kk ∧ ((src a).2 : ℕ) = ((src kk).2 : ℕ) := ⟨kk, rfl, rfl⟩
    have e : hh.choose = kk := keyinj _ _ hh.choose_spec.1 hh.choose_spec.2
    simp only [hB, dif_pos hh, e]
  have clip : ∀ h k, ∃ b0 : ℂ, ‖b0 - ex h k‖ ≤ α * pk k ∧ ‖B h k - b0‖ ≤ ε := by
    intro h k
    have ap : 0 ≤ α * pk k := mul_nonneg α0 (Real.sqrt_nonneg _)
    by_cases hh : ∃ kk : Fin K, h1of kk = h ∧ ((src kk).2 : ℕ) = k
    swap
    · refine ⟨ex h k, by rw [sub_self, norm_zero]; exact ap, ?_⟩
      simp only [hB, dif_neg hh, sub_self, norm_zero]; exact ε0
    obtain ⟨kk, rfl, rfl⟩ := hh
    rw [Bkey]
    set w := (Q (src kk).1 (finProdFinEquiv (nd, (src kk).2)) : ComplexF).val with hw
    set s := ex (h1of kk) ((src kk).2 : ℕ) with hs
    set r := α * pk ((src kk).2 : ℕ) with hr
    have d : ‖w - s‖ ≤ r + ε := held kk
    rcases le_or_gt ‖w - s‖ r with c | c
    · exact ⟨w, c, by rw [sub_self, norm_zero]; exact ε0⟩
    have dp : 0 < ‖w - s‖ := lt_of_le_of_lt ap c
    set t := r / ‖w - s‖ with ht
    have t0 : 0 ≤ t := div_nonneg ap dp.le
    have t1 : t ≤ 1 := (div_le_one dp).2 c.le
    have td : t * ‖w - s‖ = r := div_mul_cancel₀ _ dp.ne'
    refine ⟨s + (t : ℂ) * (w - s), ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg t0, td]
    · have e : w - (s + (t : ℂ) * (w - s)) = ((1 - t : ℝ) : ℂ) * (w - s) := by push_cast; ring
      rw [e, norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 t1), sub_mul, one_mul, td]
      linarith
  choose B0 B0a B0b using clip
  have main := TwoStep.two_step_error N1 N2 J1 J2 hJ1 hJ2 y Y b α hY Y0 b0 α0 A hAb B0
    (fun h _ k _ => B0a h k) m m0 m2 mneg m00
  -- the norm over the keys is the norm over the pairs
  set I := Finset.range (J2 + 1) ×ˢ Finset.Icc (-(J1 : ℤ)) J1 with hI
  have inI : ∀ kk : Fin K, (((src kk).2 : ℕ), h1of kk) ∈ I := by
    intro kk
    have a := (src kk).2.isLt
    have c := (src kk).1.isLt
    rw [hI, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    refine ⟨a, ?_, ?_⟩ <;> simp only [hh1] <;> omega
  have regroup : ∀ g : ℕ → ℤ → ℝ, ∑ p ∈ I, m p.2 p.1 * g p.1 p.2 =
      ∑ kk, (if keys kk = 0 then (1 : ℝ) else 2) * g ((src kk).2 : ℕ) (h1of kk) := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun kk : Fin K => (((src kk).2 : ℕ), h1of kk)) (t := I)
      (fun kk _ => inI kk)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : Finset.univ.filter (fun kk : Fin K => (((src kk).2 : ℕ), h1of kk) = p) =
        Finset.univ.filter (fun kk : Fin K => h1of kk = p.2 ∧ ((src kk).2 : ℕ) = p.1) := by
      refine Finset.filter_congr fun kk _ => ?_
      rw [Prod.ext_iff, and_comm]
    rw [e]
    simp only [hm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kk hkk => ?_
    obtain ⟨q1, q2⟩ := (Finset.mem_filter.1 hkk).2
    rw [q1, q2]
  have term : ∀ kk : Fin K, ‖(G nd kk).val - TwoStep.coeff y (keys kk).1 (keys kk).2‖ ≤
      ‖B0 (h1of kk) ((src kk).2 : ℕ) - TwoStep.coeff y (h1of kk) (((src kk).2 : ℕ) : ℤ)‖ + ε := by
    intro kk
    have a1 := (hsrc kk).1
    have a2 := (hsrc kk).2
    have same : ‖(G nd kk).val - TwoStep.coeff y (keys kk).1 (keys kk).2‖ =
        ‖B (h1of kk) ((src kk).2 : ℕ) - TwoStep.coeff y (h1of kk) (((src kk).2 : ℕ) : ℤ)‖ := by
      rw [Bkey]
      set w : ComplexF := Q (src kk).1 (finProdFinEquiv (nd, (src kk).2)) with hw
      have gv : G nd kk = if neg kk = true then (w.1, w.2.neg) else w := by rw [hG]
      by_cases c : (keys kk).2 < 0
      · have gp : G nd kk = (w.1, w.2.neg) := gv.trans (if_pos (by rw [hneg kk]; exact decide_eq_true c))
        rw [gp]
        rw [if_pos c] at a1
        have k1 : (keys kk).1 = -(h1of kk) := by simp only [hh1]; omega
        have k2 : (keys kk).2 = -(((src kk).2 : ℕ) : ℤ) := by rw [a2, abs_of_neg c, neg_neg]
        rw [k1, k2, coeff_neg]
        have cj : ComplexF.val (w.1, w.2.neg) = starRingEnd ℂ w.val := by
          rw [Complex.ext_iff]
          refine ⟨rfl, ?_⟩
          rw [Complex.conj_im]; exact val_neg _
        rw [cj, ← map_sub, Complex.norm_conj]
        try rfl
      · have gn : G nd kk = w := gv.trans (if_neg (by rw [hneg kk, decide_eq_true_eq]; exact c))
        rw [gn]
        rw [if_neg c] at a1
        have k1 : (keys kk).1 = h1of kk := by simp only [hh1]; omega
        have k2 : (keys kk).2 = (((src kk).2 : ℕ) : ℤ) := by rw [a2, abs_of_nonneg (not_lt.1 c)]
        rw [k1, k2]
        try rfl
    rw [same]
    have tri := norm_sub_le_norm_sub_add_norm_sub (B (h1of kk) ((src kk).2 : ℕ)) (B0 (h1of kk) ((src kk).2 : ℕ))
      (TwoStep.coeff y (h1of kk) (((src kk).2 : ℕ) : ℤ))
    linarith [B0b (h1of kk) ((src kk).2 : ℕ)]
  -- Minkowski over the keys
  have mink : ∀ (w a : Fin K → ℝ) (c : ℝ), (∀ k, 0 ≤ w k) → (∀ k, 0 ≤ a k) → 0 ≤ c →
      Real.sqrt (∑ k, w k * (a k + c) ^ 2) ≤ Real.sqrt (∑ k, w k * a k ^ 2) + c * Real.sqrt (∑ k, w k) := by
    intro w a c w0 a0 c0
    set S := ∑ k, w k * a k ^ 2 with hS
    set W := ∑ k, w k with hW
    have S0 : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (w0 k) (sq_nonneg _)
    have W0 : 0 ≤ W := Finset.sum_nonneg fun k _ => w0 k
    have cs : ∑ k, w k * a k ≤ Real.sqrt S * Real.sqrt W := by
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ (r := fun k => w k * a k)
        (f := fun k => w k * a k ^ 2) (g := w) (fun k _ => mul_nonneg (w0 k) (sq_nonneg _)) (fun k _ => w0 k)
        (fun k _ => by ring)
      rw [← Real.sqrt_mul S0]
      exact Real.le_sqrt_of_sq_le h
    have e : ∑ k, w k * (a k + c) ^ 2 = S + 2 * c * (∑ k, w k * a k) + c ^ 2 * W := by
      rw [hS, hW, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    refine (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg c0 (Real.sqrt_nonneg _)))).2 ?_
    have q : (Real.sqrt S + c * Real.sqrt W) ^ 2 =
        Real.sqrt S ^ 2 + 2 * c * (Real.sqrt S * Real.sqrt W) + c ^ 2 * Real.sqrt W ^ 2 := by ring
    rw [e, q, Real.sq_sqrt S0, Real.sq_sqrt W0]
    have := mul_le_mul_of_nonneg_left cs (show 0 ≤ 2 * c by linarith)
    linarith
  set w : Fin K → ℝ := fun kk => if keys kk = 0 then (1 : ℝ) else 2 with hwdef
  set a : Fin K → ℝ := fun kk =>
    ‖B0 (h1of kk) ((src kk).2 : ℕ) - TwoStep.coeff y (h1of kk) (((src kk).2 : ℕ) : ℤ)‖ with hadef
  have w0 : ∀ kk, 0 ≤ w kk := fun kk => by simp only [hwdef]; split_ifs <;> norm_num
  have a0 : ∀ kk, 0 ≤ a kk := fun kk => norm_nonneg _
  have s1 : Real.sqrt (∑ kk, w kk * ‖(G nd kk).val - TwoStep.coeff y (keys kk).1 (keys kk).2‖ ^ 2) ≤
      Real.sqrt (∑ kk, w kk * (a kk + ε) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun kk _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (term kk) 2) (w0 kk))
  have s2 := mink w a ε w0 a0 ε0
  have s3 : ∑ kk, w kk * a kk ^ 2 = ∑ k ∈ Finset.range (J2 + 1), ∑ h ∈ Finset.Icc (-(J1 : ℤ)) J1,
      m h k * ‖B0 h k - TwoStep.coeff y h (k : ℤ)‖ ^ 2 := by
    rw [← Finset.sum_product' (f := fun (k : ℕ) (h : ℤ) => m h k * ‖B0 h k - TwoStep.coeff y h (k : ℤ)‖ ^ 2),
      ← hI]
    exact (regroup (fun k h => ‖B0 h k - TwoStep.coeff y h (k : ℤ)‖ ^ 2)).symm
  have s4 : ∑ kk, w kk ≤ 2 * (2 * J1 + 1) * (J2 + 1) := by
    have e : ∑ kk, w kk = ∑ p ∈ I, m p.2 p.1 := by
      have := regroup (fun _ _ => 1)
      simp only [mul_one] at this
      rw [this]
    rw [e]
    refine (Finset.sum_le_sum fun p _ => m2 p.2 p.1).trans (le_of_eq ?_)
    rw [Finset.sum_const, hI, Finset.card_product, Finset.card_range, Int.card_Icc, nsmul_eq_mul,
      show ((J1 : ℤ) + 1 - -(J1 : ℤ)).toNat = 2 * J1 + 1 by omega]
    push_cast; ring
  rw [← s3] at main
  have s5 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt s4) ε0
  have C := constants N1p N2p N14 N24 hJ1 hJ2 Y Y0
  change Real.sqrt (∑ kk, w kk * ‖(G nd kk).val - TwoStep.coeff y (keys kk).1 (keys kk).2‖ ^ 2) ≤ _
  rw [mul_comm ε] at s2 s5
  simp only [hb, hα, hε] at main s1 s2 s5
  linarith

#print axioms adjoint.adjoint_defect.cell_bounds.analysis.contract

end adjoint.adjoint_defect
