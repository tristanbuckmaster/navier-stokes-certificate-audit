import Audit.adjoint.AdjointCellValueFactors

/-!
The proof of `cell_bounds.value_gradient.contract`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra orbit.box

namespace cell_bounds

private lemma sum16 (g : Fin 16 → ℝ) : ∑ k, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 +
    g 10 + g 11 + g 12 + g 13 + g 14 + g 15 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- **The columns VALUE and GRADIENT.** -/
theorem value_gradient.contract : cell_bounds.value_gradient.Contract := by
  intro M c T N1 nn N2 smp e A rho zs ez Az x q wt w z rhoe xe qe W Y hnn hT N11 N12 N21 N22 hx hq hrho hsmp
    hzs Y0 Y1 hPY hZY hW S hS
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  unfold pairColumn at hS
  obtain ⟨terr, hterr, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨aerr, haerr, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨t, ht, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨r, hr, hS⟩ := Prog.mem_bind.1 hS
  have eS := Prog.mem_pure.1 hS
  have terr' : ∀ i nd, terr i nd ∈ tangentError M (fun k => e i k nd) (fun k => A i k nd) (rho i) :=
    fun i nd => Prog.mem_each.1 (Prog.mem_each.1 hterr i) nd
  have aerr' : ∀ nd, aerr nd ∈ adjointError M (fun k => ez k nd) (fun k => Az k nd) :=
    fun nd => Prog.mem_each.1 haerr nd
  have te := fun i nd => tangentError_low M (fun k => ((hsmp i).1 k nd).2) (fun k => ((hsmp i).1 k nd).1)
    (hrho i).1 (hrho i).2.1 (hrho i).2.2.1 (hrho i).2.2.2 (terr' i nd)
  have qn : ∀ nd, NonNegOrInf (q nd) := fun nd => by
    obtain ⟨qf, q0, -, qc⟩ := hq nd
    refine nonNegOrInf_of_fin qf ?_
    have a := (abs_le.1 qc).1
    have b := mul_nonneg (show (0 : ℝ) ≤ 1 - 2 * u by linarith) q0.le
    linarith
  have qe1 : ∀ nd, qe nd ≤ 1 := fun nd => by
    rw [(hq nd).2.2.1]
    linarith [sq_nonneg (xe nd)]
  obtain ⟨-, big_v, big_n⟩ := lit_nat M (m := 1100000) (by norm_num)
  norm_num only [Nat.cast_ofNat] at big_v big_n
  have an : ∀ nd, NonNegOrInf (aerr nd) := fun nd => by
    have h := aerr' nd
    unfold adjointError at h
    obtain ⟨s, -, h⟩ := Prog.mem_bind.1 h
    rw [Prog.mem_pure.1 h]
    exact nonNegOrInf_mul_rn M big_n (sq_nn M _)
  -- the held sample norms
  set v : Fin T → Fin nn → Fin N1 → Fin N2 → Float64Val := fun i nd n1 n2 =>
    ![square_norm M (fun k => smp i k n1 nd n2) (q nd), gradient_square M (fun k => smp i k n1 nd n2) (x nd) (q nd)] c
    with hv
  have vn : ∀ i nd n1 n2, NonNegOrInf (v i nd n1 n2) := by
    intro i nd n1 n2
    have key : ∀ j : Fin 2, NonNegOrInf (![square_norm M (fun k => smp i k n1 nd n2) (q nd),
        gradient_square M (fun k => smp i k n1 nd n2) (x nd) (q nd)] j) :=
      Fin.forall_fin_two.2 ⟨square_norm_nn M (fun k => smp i k n1 nd n2) (qn nd),
        gradient_square_nn M (fun k => smp i k n1 nd n2) (x nd) (qn nd)⟩
    exact key c
  -- the two factors at one sample
  set N := N1 * N2 with hN
  set F : Fin nn → Fin N → Float64Val := fun nd p =>
    M.add_rn (M.mul_rn (overTangents M fun i =>
        M.mul_rn (v i nd (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) (rho i)) (oneMore M))
      (M.mul_rn (lit M 1100000) (overTangents M fun i => terr i nd)) with hF
  set G : Fin nn → Fin N → Float64Val := fun nd p =>
    M.add_rn (M.mul_rn (square_norm M (fun k => zs k (finProdFinEquiv.symm p).1 nd (finProdFinEquiv.symm p).2) (q nd))
      (oneMore M)) (aerr nd) with hG
  have Fn : ∀ nd p, NonNegOrInf (F nd p) := fun nd p =>
    nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M (overTangents_near M hT _ fun i =>
      nonNegOrInf_mul_rn M (vn _ _ _ _) (hrho i).2.2.1).1 (oneMore_nn M))
      (nonNegOrInf_mul_rn M big_n (overTangents_near M hT _ fun i => (te i nd).1).1)
  have Gn : ∀ nd p, NonNegOrInf (G nd p) := fun nd p =>
    nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M (square_norm_nn M _ (qn nd)) (oneMore_nn M)) (an nd)
  have NN1 : 1 ≤ N := Nat.mul_le_mul N11 N21
  have NN4 : N ≤ 200000 := le_trans (Nat.mul_le_mul N12 N22) (by norm_num)
  -- one node
  have node : ∀ nd, NonNegOrInf (t nd) ∧ ((t nd).IsFin → ∃ s d : Float64Val,
      s ∈ Assume.torch.sum M (fun p => M.mul_rn (F nd p) (G nd p)) ∧ d ∈ torch_div_number M s (lit M (N : ℝ)) ∧
        t nd = M.mul_rn d (wt nd)) := by
    intro nd
    have h := Prog.mem_each.1 ht nd
    obtain ⟨s, hs, h⟩ := Prog.mem_bind.1 h
    obtain ⟨d, hd, h⟩ := Prog.mem_bind.1 h
    have et := Prog.mem_pure.1 h
    have es : s ∈ Assume.torch.sum M (fun p => M.mul_rn (F nd p) (G nd p)) := by
      have same : ∀ p : Fin N, ∀ i, tangentSample M c (fun k => smp i k (finProdFinEquiv.symm p).1 nd
          (finProdFinEquiv.symm p).2) (x nd) (q nd) (rho i) =
          M.mul_rn (v i nd (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) (rho i) := fun _ _ => rfl
      exact hs
    have sn := (sum_near M NN4 es fun p => nonNegOrInf_mul_rn M (Fn nd p) (Gn nd p)).1
    have dn := (div_low M NN1 NN4 sn hd).1
    rw [et]
    exact ⟨nonNegOrInf_mul_rn M dn (hW nd).2.2.1, fun _ => ⟨s, d, es, hd, rfl⟩⟩
  have tsum := sum_near M (le_trans hnn (by norm_num)) hr fun nd => (node nd).1
  have zn : NonNegOrInf float64Zero := nonNegOrInf_zero
  refine ⟨by rw [eS]; exact nonNegOrInf_add_rn M zn tsum.1, fun Sf => ?_⟩
  rw [eS] at Sf
  obtain ⟨-, rf, -, r0, Slow⟩ := add_low M zn tsum.1 Sf
  rw [← eS, val_float64Zero, zero_add] at Slow
  obtain ⟨tf, rlow⟩ := tsum.2 rf
  -- the sum at one node, and the factors
  set H : Fin nn → ℝ := fun nd => ∑ p, (F nd p).val * (G nd p).val with hH
  have at_node : ∀ nd, (∀ p, (F nd p).IsFin ∧ (G nd p).IsFin) ∧
      (1 - 6 / 10 ^ 11) * (W nd / N * H nd) - etaMin * (W nd + 1) ≤ (t nd).val := by
    intro nd
    obtain ⟨s, d, hs, hd, et⟩ := (node nd).2 (tf nd)
    have pn := fun p => nonNegOrInf_mul_rn M (Fn nd p) (Gn nd p)
    have sm := sum_near M NN4 hs pn
    have dm := div_low M NN1 NN4 sm.1 hd
    have f := tf nd
    rw [et] at f
    obtain ⟨df, wf, d0, wt0, -, tlow⟩ := mul_low M dm.1 (hW nd).2.2.1 f
    rw [← et] at tlow
    obtain ⟨sf, dlow⟩ := dm.2 df
    obtain ⟨pf, slow⟩ := sm.2 sf
    have FG : ∀ p, (F nd p).IsFin ∧ (G nd p).IsFin := fun p => mul_rn_isFin_args M (pf p)
    refine ⟨FG, ?_⟩
    have H0 : 0 ≤ H nd := Finset.sum_nonneg fun p _ => mul_nonneg ((Fn nd p).2 (FG p).1) ((Gn nd p).2 (FG p).2)
    have Np : (0 : ℝ) < N := by exact_mod_cast NN1
    have psum : (1 - u) * H nd - (N : ℝ) * (etaMin / 2) ≤ ∑ p, (M.mul_rn (F nd p) (G nd p)).val := by
      have h : ∀ p, (1 - u) * ((F nd p).val * (G nd p).val) - etaMin / 2 ≤ (M.mul_rn (F nd p) (G nd p)).val :=
        fun p => (mul_low M (Fn nd p) (Gn nd p) (pf p)).2.2.2.2.2
      have s := Finset.sum_le_sum (s := Finset.univ) fun p (_ : p ∈ Finset.univ) => h p
      rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at s
    have sl : (1 - 4 / 10 ^ 11) * H nd - (N : ℝ) * (etaMin / 2) ≤ s.val := by
      have a := mul_le_mul_of_nonneg_left psum (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 11 by norm_num)
      have b : (1 - 4 / 10 ^ 11 : ℝ) ≤ (1 - 3 / 10 ^ 11) * (1 - u) := by
        have := mul_le_mul_of_nonneg_left (show 1 - 1 / 10 ^ 15 ≤ 1 - u by linarith)
          (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 11 by norm_num)
        exact le_trans (by norm_num) this
      have c' := mul_le_mul_of_nonneg_right b H0
      have d' : (1 - 3 / 10 ^ 11) * ((N : ℝ) * (etaMin / 2)) ≤ (N : ℝ) * (etaMin / 2) :=
        mul_le_of_le_one_left (by positivity) (by norm_num)
      have q' : (1 - 3 / 10 ^ 11) * ((1 - u) * H nd - (N : ℝ) * (etaMin / 2)) =
          (1 - 3 / 10 ^ 11) * (1 - u) * H nd - (1 - 3 / 10 ^ 11) * ((N : ℝ) * (etaMin / 2)) := by ring
      linarith
    have sdiv : (1 - 4 / 10 ^ 11) * (H nd / N) - etaMin / 2 ≤ s.val / N := by
      have a := div_le_div_of_nonneg_right sl Np.le
      rwa [sub_div, mul_div_assoc, mul_div_cancel_left₀ _ Np.ne'] at a
    set h := H nd / N with hh
    have h0 : 0 ≤ h := div_nonneg H0 Np.le
    have dl : (1 - 5 / 10 ^ 11) * h - etaMin ≤ d.val := by
      have a := mul_le_mul_of_nonneg_left sdiv (show (0 : ℝ) ≤ 1 - 2 * u by linarith)
      have b : (1 - 5 / 10 ^ 11 : ℝ) ≤ (1 - 2 * u) * (1 - 4 / 10 ^ 11) := by
        have := mul_le_mul_of_nonneg_right (show 1 - 2 * (1 / 10 ^ 15) ≤ 1 - 2 * u by linarith)
          (show (0 : ℝ) ≤ 1 - 4 / 10 ^ 11 by norm_num)
        exact le_trans (by norm_num) this
      have c' := mul_le_mul_of_nonneg_right b h0
      have d' : (1 - 2 * u) * (etaMin / 2) ≤ etaMin / 2 :=
        mul_le_of_le_one_left (by positivity) (by linarith)
      have q' : (1 - 2 * u) * ((1 - 4 / 10 ^ 11) * h - etaMin / 2) =
          (1 - 2 * u) * (1 - 4 / 10 ^ 11) * h - (1 - 2 * u) * (etaMin / 2) := by ring
      linarith
    have Wn := (hW nd).1
    have a := mul_le_mul_of_nonneg_left ((hW nd).2.2.2 wf) d0
    have b := mul_le_mul_of_nonneg_right dl Wn
    have c' := mul_le_mul_of_nonneg_left (b.trans a) one_sub_u_nonneg
    have k : (1 - 6 / 10 ^ 11 : ℝ) ≤ (1 - u) * (1 - 5 / 10 ^ 11) := by
      have := mul_le_mul_of_nonneg_right (show 1 - 1 / 10 ^ 15 ≤ 1 - u by linarith)
        (show (0 : ℝ) ≤ 1 - 5 / 10 ^ 11 by norm_num)
      exact le_trans (by norm_num) this
    have k' := mul_le_mul_of_nonneg_right k (mul_nonneg h0 Wn)
    have g : (1 - u) * (etaMin * W nd) ≤ etaMin * W nd :=
      mul_le_of_le_one_left (mul_nonneg eta Wn) one_sub_u_le_one
    have q' : (1 - u) * (((1 - 5 / 10 ^ 11) * h - etaMin) * W nd) =
        (1 - u) * (1 - 5 / 10 ^ 11) * (h * W nd) - (1 - u) * (etaMin * W nd) := by ring
    have e1 : W nd / N * H nd = h * W nd := by rw [hh]; ring
    have e2 : etaMin * (W nd + 1) = etaMin * W nd + etaMin := by ring
    have X0 : 0 ≤ h * W nd := mul_nonneg h0 Wn
    rw [e1, e2]
    have g2 : 0 ≤ etaMin / 2 := by positivity
    linarith
  -- the factors against the exact ones
  have facts : ∀ nd p,
      let n1 := (finProdFinEquiv.symm p).1
      let n2 := (finProdFinEquiv.symm p).2
      let P := ∑ i, rhoe i * exactOf c (fun k => w i k n1 nd n2) (xe nd) (qe nd)
      let Z := square_norm_exact (fun k => z k n1 nd n2) (qe nd)
      0 ≤ P ∧ 0 ≤ Z ∧ (1 - 2 / 10 ^ 12) * (P * Z) ≤ (F nd p).val * (G nd p).val + 5 / 10 ^ 301 * Y ^ 2 := by
    intro nd p n1 n2 P Z
    have q0 := (hq nd).2.1
    have E0 : ∀ i, 0 ≤ exactOf c (fun k => w i k n1 nd n2) (xe nd) (qe nd) := fun i => exactOf_nonneg _ _ _ q0.le
    have P0 : 0 ≤ P := Finset.sum_nonneg fun i _ => mul_nonneg (hrho i).1 (E0 i)
    have Z0 : 0 ≤ Z := by
      change 0 ≤ square_norm_exact (fun k => z k n1 nd n2) (qe nd)
      unfold square_norm_exact
      exact add_nonneg (mul_self_nonneg _)
        (mul_nonneg q0.le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))
    have ff := (at_node nd).1 p
    have PY : P ≤ 1000 * Y ^ 2 := by
      have h : ∀ i ∈ Finset.univ, rhoe i * exactOf c (fun k => w i k n1 nd n2) (xe nd) (qe nd) ≤ Y ^ 2 := fun i _ =>
        le_trans (mul_le_of_le_one_left (E0 i) (hrho i).2.1) (hPY i n1 nd n2)
      have s := Finset.sum_le_sum h
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
      exact s.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (sq_nonneg _))
    -- the tangents
    set l : ℝ := if c = 0 then (2 : ℝ) ^ (-536 : ℤ) else (2 : ℝ) ^ (-535 : ℤ) with hl
    have l0 : 0 ≤ l := by rw [hl]; split_ifs <;> positivity
    have l1 : l ^ 2 ≤ 16 * etaMin := by
      have h' : (16 : ℝ) * etaMin = (2 : ℝ) ^ (-1070 : ℤ) := by
        unfold etaMin
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
        norm_num
      have sq : ∀ m : ℤ, ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (2 * m) := fun m => by
        rw [two_mul, zpow_add₀ two_ne_zero, pow_two]
      rw [h', hl]
      split_ifs
      · rw [sq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      · rw [sq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    set X : Fin T → ℝ := fun i => ∑ k, ((e i k nd).val + 30 * u * (A i k nd).val) with hX
    have tl : ∀ i, (terr i nd).IsFin → 0 ≤ X i ∧ (rho i).IsFin ∧
        16 * (1 - 3 / 10 ^ 10) * X i ^ 2 * rhoe i - 2 * etaMin ≤ (terr i nd).val := by
      intro i f
      obtain ⟨rf', eAf, low⟩ := (te i nd).2 f
      refine ⟨Finset.sum_nonneg fun k _ => add_nonneg (((hsmp i).1 k nd).2.2 (eAf k).1)
        (mul_nonneg (by positivity) (((hsmp i).1 k nd).1.2 (eAf k).2)), rf', low⟩
    have roots : ∀ i, (terr i nd).IsFin → (v i nd n1 n2).IsFin → ∃ D : ℝ, 0 ≤ D ∧
        (if c = 0 then (4 : ℝ) else 4 / Real.sqrt 2) * D ≤ 4 * X i ∧
        Real.sqrt (exactOf c (fun k => w i k n1 nd n2) (xe nd) (qe nd)) ≤
          Real.sqrt (v i nd n1 n2).val * (1 + 7 * u) + D + l := by
      intro i f vf
      obtain ⟨-, eAf, -⟩ := (te i nd).2 f
      have samp := fun k => (hsmp i).2 k nd (eAf k).2 (eAf k).1 n1 n2
      have e0 : ∀ k, 0 ≤ (e i k nd).val := fun k => ((hsmp i).1 k nd).2.2 (eAf k).1
      have A0 : ∀ k, 0 ≤ (A i k nd).val := fun k => ((hsmp i).1 k nd).1.2 (eAf k).2
      have X1 : ∑ k, (e i k nd).val ≤ X i := Finset.sum_le_sum fun k _ =>
        le_add_of_nonneg_right (mul_nonneg (by positivity) (A0 k))
      have we : ∀ k, (smp i k n1 nd n2).IsFin → |(smp i k n1 nd n2).val - w i k n1 nd n2| ≤ (e i k nd).val :=
        fun k => (samp k).2.2
      have xq := hx nd
      have qq := hq nd
      rcases (show c = 0 ∨ c = 1 by omega) with hc | hc
      · have ve : v i nd n1 n2 = square_norm M (fun k => smp i k n1 nd n2) (q nd) := by rw [hv, hc]; rfl
        have le : l = (2 : ℝ) ^ (-536 : ℤ) := by rw [hl, if_pos hc]
        rw [ve] at vf
        obtain ⟨-, v0, root⟩ := square_norm.contract M (w := fun k => w i k n1 nd n2)
          (eW := fun k => (e i k nd).val) qq.2.1.le (qe1 nd) qq.2.2.2 we vf
        refine ⟨three (fun k => (e i k nd).val), add_nonneg (add_nonneg (e0 0) (e0 3)) (e0 6), ?_, ?_⟩
        · rw [if_pos hc]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ X1) (by norm_num)
          unfold three
          rw [sum16]
          linarith [e0 1, e0 2, e0 4, e0 5, e0 7, e0 8, e0 9, e0 10, e0 11, e0 12, e0 13, e0 14, e0 15]
        · rw [hc, le, ve]
          change Real.sqrt (square_norm_exact (fun k => w i k n1 nd n2) (qe nd)) ≤ _
          refine root.trans ?_
          have := mul_le_mul_of_nonneg_left (show 1 + 4 * u ≤ 1 + 7 * u by linarith)
            (Real.sqrt_nonneg (square_norm M (fun k => smp i k n1 nd n2) (q nd)).val)
          linarith
      · have ve : v i nd n1 n2 = gradient_square M (fun k => smp i k n1 nd n2) (x nd) (q nd) := by rw [hv, hc]; rfl
        have le : l = (2 : ℝ) ^ (-535 : ℤ) := by rw [hl, hc]; rfl
        rw [ve] at vf
        have G := gradient_square.contract M (wh := fun k => smp i k n1 nd n2) (xh := x nd) (qh := q nd)
          (w := fun k => w i k n1 nd n2) (eW := fun k => (e i k nd).val) (AW := fun k => (A i k nd).val)
          (s := Real.sqrt (qe nd)) xq.2.1 xq.2.2.1 qq.2.2.1 (Real.sqrt_nonneg _) (Real.sq_sqrt qq.2.1.le)
          xq.2.2.2 qq.2.2.2 we (fun k => (samp k).2.1)
        obtain ⟨-, v0, root⟩ := G.2 vf
        have tw0 : 0 ≤ twelve (fun k => (e i k nd).val) := by
          unfold twelve
          linarith [e0 0, e0 1, e0 2, e0 3, e0 4, e0 5, e0 6, e0 7, e0 8, e0 10, e0 11, e0 15]
        have twA : 0 ≤ twelve (fun k => (A i k nd).val) := by
          unfold twelve
          linarith [A0 0, A0 1, A0 2, A0 3, A0 4, A0 5, A0 6, A0 7, A0 8, A0 10, A0 11, A0 15]
        have two0 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
        refine ⟨Real.sqrt 2 * (twelve (fun k => (e i k nd).val) + 6 * u * twelve (fun k => (A i k nd).val)),
          mul_nonneg two0.le (add_nonneg tw0 (mul_nonneg (by positivity) twA)), ?_, ?_⟩
        · have nc : ¬ c = 0 := by rw [hc]; decide
          rw [if_neg nc]
          have q' : 4 / Real.sqrt 2 * (Real.sqrt 2 * (twelve (fun k => (e i k nd).val) +
              6 * u * twelve (fun k => (A i k nd).val))) =
              4 * (twelve (fun k => (e i k nd).val) + 6 * u * twelve (fun k => (A i k nd).val)) := by
            rw [← mul_assoc, div_mul_cancel₀ _ two0.ne']
          rw [q']
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have sub : ∀ g : Fin 16 → ℝ, (∀ k, 0 ≤ g k) → twelve g ≤ ∑ k, g k := by
            intro g g0
            rw [sum16]
            unfold twelve
            linarith [g0 9, g0 12, g0 13, g0 14]
          have a := sub _ e0
          have b := sub _ A0
          have cA := mul_le_mul (show 6 * u ≤ 30 * u by linarith) b twA (by positivity)
          have e' : X i = (∑ k, (e i k nd).val) + 30 * u * ∑ k, (A i k nd).val := by
            rw [hX]
            dsimp only
            rw [Finset.sum_add_distrib, Finset.mul_sum]
          linarith
        · rw [le, ve, hc]
          change Real.sqrt (gradient_square_exact (fun k => w i k n1 nd n2) (xe nd) (qe nd)) ≤ _
          have id := G.1
          rw [id] at root
          exact root
    choose! D hD using roots
    have k2 : (2 : ℝ) ≤ if c = 0 then (4 : ℝ) else 4 / Real.sqrt 2 := by
      split_ifs
      · norm_num
      · have two0 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
        have s2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by norm_num)
        rw [le_div_iff₀ two0]
        linarith
    have FA := factor_tangents M hT (fun i => v i nd n1 n2) rho (fun i => terr i nd) rhoe
      (fun i => exactOf c (fun k => w i k n1 nd n2) (xe nd) (qe nd)) D X
      (if c = 0 then (4 : ℝ) else 4 / Real.sqrt 2) (7 * u) l hrho (fun i => vn i nd n1 n2)
      (fun i => (te i nd).1) E0 tl (by positivity) (le_trans (mul_le_mul_of_nonneg_left uu (by norm_num))
      (by norm_num)) l0 l1 k2 hD ff.1
    have GA := factor_adjoint M (zs := fun k => zs k n1 nd n2) (qh := q nd) (z := fun k => z k n1 nd n2)
      (ez := fun k => (ez k nd).val) (Az := fun k => (Az k nd).val) (qe := qe nd) (e := fun k => ez k nd)
      (A := fun k => Az k nd) (aerr := aerr nd) q0 (qe1 nd) (qn nd) (hq nd).2.2.2
      (fun k => (hzs.1 k nd).2) (fun k => (hzs.1 k nd).1) (fun fin k kf => by
        split_ifs with h
        · have : ∃ v : Fin 3, vals (by norm_num : 7 ≤ 16) v = k := by
            rcases h with h | h | h
            · exact ⟨0, by rw [h]; rfl⟩
            · exact ⟨1, by rw [h]; rfl⟩
            · exact ⟨2, by rw [h]; rfl⟩
          obtain ⟨v', hv'⟩ := this
          have f := fin v'
          rw [hv'] at f
          exact (hzs.2 k nd f.2 f.1 n1 n2).2.2 kf
        · exact le_rfl) (aerr' nd) ff.2
    exact ⟨P0, Z0, LostProducts.lost_product P0 Z0 PY (hZY n1 nd n2) FA.1 GA.1 FA.2 GA.2⟩
  -- the sum
  set Wp : Fin nn × Fin N → ℝ := fun i => W i.1 / N with hWp
  have Np : (0 : ℝ) < N := by exact_mod_cast NN1
  have W0 : ∀ i ∈ Finset.univ, 0 ≤ Wp i := fun i _ => div_nonneg (hW i.1).1 Np.le
  have split : ∀ f : Fin nn → Fin N → ℝ, ∑ i : Fin nn × Fin N, Wp i * f i.1 i.2 = ∑ nd, W nd / N * ∑ p, f nd p := by
    intro f
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun nd _ => by rw [hWp, Finset.mul_sum]
  have sumW : ∑ i : Fin nn × Fin N, Wp i ≤ 101 / 100 * 10 ^ 64 := by
    have h := split fun _ _ => 1
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [h]
    have each : ∀ nd ∈ Finset.univ, W nd / N * (N : ℝ) ≤ 101 / 100 * 10 ^ 60 := fun nd _ => by
      rw [div_mul_cancel₀ _ Np.ne']; exact (hW nd).2.1
    have s := Finset.sum_le_sum each
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    have n4 : (nn : ℝ) ≤ 10 ^ 4 := by exact_mod_cast hnn
    have m := mul_le_mul_of_nonneg_right n4 (show (0 : ℝ) ≤ 101 / 100 * 10 ^ 60 by positivity)
    refine s.trans (m.trans (le_of_eq ?_))
    rw [show (64 : ℕ) = 4 + 60 by norm_num, pow_add]; ring
  have total : (1 - 2 / 10 ^ 10) * ∑ i : Fin nn × Fin N, Wp i * ((F i.1 i.2).val * (G i.1 i.2).val) ≤
      S.val + 1 / 10 ^ 150 := by
    rw [split fun nd p => (F nd p).val * (G nd p).val]
    set Sig0 := ∑ nd, W nd / N * H nd with hSig
    have Sig00 : 0 ≤ Sig0 := Finset.sum_nonneg fun nd _ => mul_nonneg (div_nonneg (hW nd).1 Np.le)
      (Finset.sum_nonneg fun p _ => mul_nonneg ((Fn nd p).2 ((at_node nd).1 p).1) ((Gn nd p).2 ((at_node nd).1 p).2))
    have tl : (1 - 6 / 10 ^ 11) * Sig0 - etaMin * (102 / 100 * 10 ^ 64) ≤ ∑ nd, (t nd).val := by
      have s := Finset.sum_le_sum (s := Finset.univ) fun nd (_ : nd ∈ Finset.univ) => (at_node nd).2
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at s
      have each : ∀ nd ∈ Finset.univ, W nd + 1 ≤ 102 / 100 * 10 ^ 60 := fun nd _ => by
        have a := (hW nd).2.1
        have b : (1 : ℝ) ≤ 1 / 100 * 10 ^ 60 := by norm_num
        linarith
      have w := Finset.sum_le_sum each
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w
      have n4 : (nn : ℝ) ≤ 10 ^ 4 := by exact_mod_cast hnn
      have m := mul_le_mul_of_nonneg_right n4 (show (0 : ℝ) ≤ 102 / 100 * 10 ^ 60 by positivity)
      have m' : ∑ nd, (W nd + 1) ≤ 102 / 100 * 10 ^ 64 := by
        refine w.trans (m.trans (le_of_eq ?_))
        rw [show (64 : ℕ) = 4 + 60 by norm_num, pow_add]; ring
      have := mul_le_mul_of_nonneg_left m' eta
      linarith
    have small : etaMin * (102 / 100 * 10 ^ 64) ≤ 1 / 10 ^ 150 := by
      have a := mul_le_mul_of_nonneg_right eta_321 (show (0 : ℝ) ≤ 102 / 100 * 10 ^ 64 by positivity)
      refine a.trans ?_
      rw [show (321 : ℕ) = 150 + 171 by norm_num, pow_add, one_div_mul_eq_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have b : (102 / 100 * 10 ^ 64 : ℝ) ≤ 10 ^ 171 := by
        refine le_trans (show (102 / 100 * 10 ^ 64 : ℝ) ≤ 10 ^ 65 by
          rw [pow_succ (10 : ℝ) 64, mul_comm]
          exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have := mul_le_mul_of_nonneg_right b (show (0 : ℝ) ≤ 10 ^ 150 by positivity)
      linarith
    have r1 := mul_le_mul_of_nonneg_left tl (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 11 by norm_num)
    have r2 := r1.trans rlow
    have s2 := mul_le_mul_of_nonneg_left r2 one_sub_u_nonneg
    have s3 := s2.trans Slow
    have k : (1 - 2 / 10 ^ 10 : ℝ) ≤ (1 - u) * ((1 - 3 / 10 ^ 11) * (1 - 6 / 10 ^ 11)) := by
      have := mul_le_mul_of_nonneg_right (show 1 - 1 / 10 ^ 15 ≤ 1 - u by linarith)
        (show (0 : ℝ) ≤ (1 - 3 / 10 ^ 11) * (1 - 6 / 10 ^ 11) by norm_num)
      exact le_trans (by norm_num) this
    have k' := mul_le_mul_of_nonneg_right k Sig00
    have g : (1 - u) * ((1 - 3 / 10 ^ 11) * (etaMin * (102 / 100 * 10 ^ 64))) ≤
        etaMin * (102 / 100 * 10 ^ 64) := by
      have a : (1 - u) * (1 - 3 / 10 ^ 11) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right one_sub_u_le_one (by norm_num)) (by norm_num)
      have := mul_le_mul_of_nonneg_right a (show 0 ≤ etaMin * (102 / 100 * 10 ^ 64) by positivity)
      rw [one_mul, mul_assoc] at this
      exact this
    have q' : (1 - u) * ((1 - 3 / 10 ^ 11) * ((1 - 6 / 10 ^ 11) * Sig0 - etaMin * (102 / 100 * 10 ^ 64))) =
        (1 - u) * ((1 - 3 / 10 ^ 11) * (1 - 6 / 10 ^ 11)) * Sig0 -
          (1 - u) * ((1 - 3 / 10 ^ 11) * (etaMin * (102 / 100 * 10 ^ 64))) := by ring
    linarith
  have S0 : 0 ≤ S.val := by
    have a := Finset.sum_nonneg (s := Finset.univ) fun nd (_ : nd ∈ Finset.univ) => (node nd).1.2 (tf nd)
    have b := mul_nonneg (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 11 by norm_num) a
    exact le_trans (mul_nonneg one_sub_u_nonneg (b.trans rlow)) Slow
  set Pe : Fin nn × Fin N → ℝ := fun i => ∑ i', rhoe i' * exactOf c (fun k => w i' k (finProdFinEquiv.symm i.2).1 i.1
    (finProdFinEquiv.symm i.2).2) (xe i.1) (qe i.1) with hPe
  set Ze : Fin nn × Fin N → ℝ := fun i => square_norm_exact (fun k => z k (finProdFinEquiv.symm i.2).1 i.1
    (finProdFinEquiv.symm i.2).2) (qe i.1) with hZe
  have root := CellMath.root_of_weighted (Finset.univ : Finset (Fin nn × Fin N)) Wp Pe Ze
    (fun i => (F i.1 i.2).val) (fun i => (G i.1 i.2).val) (fun i => (F i.1 i.2).val * (G i.1 i.2).val) Y S.val
    (1 / 10 ^ 150) 0 Y0 Y1 W0 sumW (fun i _ => (facts i.1 i.2).1) (fun i _ => (facts i.1 i.2).2.1)
    (fun i _ => mul_nonneg ((Fn i.1 i.2).2 ((at_node i.1).1 i.2).1) ((Gn i.1 i.2).2 ((at_node i.1).1 i.2).2))
    (fun i _ => (facts i.1 i.2).2.2) (fun i _ => (add_zero _).ge) le_rfl (by positivity) S0 (by positivity)
    le_rfl total
  have same : ∑ i : Fin nn × Fin N, Wp i * (Pe i * Ze i) = ∑ nd, W nd * ((∑ n1, ∑ n2,
      (∑ i, rhoe i * exactOf c (fun k => w i k n1 nd n2) (xe nd) (qe nd)) *
        square_norm_exact (fun k => z k n1 nd n2) (qe nd)) / ((N1 * N2 : ℕ) : ℝ)) := by
    rw [split fun nd p => Pe (nd, p) * Ze (nd, p)]
    refine Finset.sum_congr rfl fun nd _ => ?_
    have h : ∑ p, Pe (nd, p) * Ze (nd, p) = ∑ n1, ∑ n2,
        (∑ i, rhoe i * exactOf c (fun k => w i k n1 nd n2) (xe nd) (qe nd)) *
          square_norm_exact (fun k => z k n1 nd n2) (qe nd) := by
      rw [← Fintype.sum_prod_type']
      exact Equiv.sum_comp finProdFinEquiv.symm (fun a : Fin N1 × Fin N2 =>
        (∑ i, rhoe i * exactOf c (fun k => w i k a.1 nd a.2) (xe nd) (qe nd)) *
          square_norm_exact (fun k => z k a.1 nd a.2) (qe nd))
    rw [h, ← hN]
    ring
  rw [same] at root
  exact root

/-- The hypotheses of `value_gradient.contract` can hold together, with numbers that are not all zero: one tangent, one
node, one sample, the radial slot 1 and the other slots 0, `x = 0`, `q = 1`, all weights 1, `Y = 2`. -/
example (M : ArithModel) (c : Fin 2) :
    ∀ S ∈ cell_bounds.pairColumn M c (T := 1) (N1 := 1) (nn := 1) (N2 := 1)
        (fun _ k _ _ _ => if k = 0 then float64One else float64Zero) (fun _ _ _ => float64Zero)
        (fun _ _ _ => float64One) (fun _ => float64One)
        (fun k _ _ _ => if k = 0 then float64One else float64Zero) (fun _ _ => float64Zero) (fun _ _ => float64One)
        (fun _ => float64Zero) (fun _ => float64One) (fun _ => float64One),
      NonNegOrInf S := by
  have one : NonNegOrInf float64One := nonNegOrInf_of_fin isFin_float64One (by rw [val_float64One]; norm_num)
  have zero : NonNegOrInf float64Zero := nonNegOrInf_zero
  have sampled : ∀ N : ℕ, cell_bounds.Sampled (S := N) (N1 := 1) (nn := 1) (N2 := 1)
      (fun k _ _ _ => if k.val = 0 then float64One else float64Zero) (fun k _ _ _ => if k.val = 0 then (1 : ℝ) else 0)
      (fun _ _ => float64One) (fun _ _ => float64Zero) := by
    intro N
    refine ⟨fun _ _ => ⟨one, zero⟩, fun k _ _ _ _ _ => ?_⟩
    dsimp only
    split_ifs <;> simp [val_float64One, val_float64Zero]
  have s16 := sampled 16
  simp only [Fin.val_eq_zero_iff] at s16
  have ex : ∀ d : Fin 2, cell_bounds.exactOf d (fun k : Fin 16 => if k = 0 then (1 : ℝ) else 0) 0 1 ≤ 2 ^ 2 := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · change square_norm_exact (fun k : Fin 16 => if k = 0 then (1 : ℝ) else 0) 1 ≤ 2 ^ 2
      norm_num [square_norm_exact, Fin.ext_iff]
    · change gradient_square_exact (fun k : Fin 16 => if k = 0 then (1 : ℝ) else 0) 0 1 ≤ 2 ^ 2
      norm_num [gradient_square_exact, Fin.ext_iff]
  intro S hS
  refine (cell_bounds.value_gradient.contract M c 1 1 1 1 _ _ _ _ _ _ _ _ _ _
    (fun _ k _ _ _ => if k = 0 then (1 : ℝ) else 0) (fun k _ _ _ => if k = 0 then (1 : ℝ) else 0)
    (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) 2
    (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
    (fun _ => ⟨isFin_float64Zero, le_rfl, zero_le_one, by simp [val_float64Zero]⟩)
    (fun _ => ⟨isFin_float64One, one_pos, by norm_num, by
      rw [val_float64One, sub_self, abs_zero]; exact mul_nonneg (mul_nonneg zero_le_two u_nonneg) zero_le_one⟩)
    (fun _ => ⟨zero_le_one, le_rfl, one, fun _ => by rw [val_float64One]⟩)
    (fun _ => s16) s16 (by norm_num) (by norm_num) (fun _ _ _ _ => ex c) (fun _ _ _ => by
      simp [square_norm_exact, show (3 : Fin 16) ≠ 0 by decide, show (6 : Fin 16) ≠ 0 by decide])
    (fun _ => ⟨zero_le_one, by norm_num, one, fun _ => by rw [val_float64One]⟩) S hS).1

#print axioms adjoint.adjoint_defect.cell_bounds.value_gradient.contract

end cell_bounds

end adjoint.adjoint_defect
