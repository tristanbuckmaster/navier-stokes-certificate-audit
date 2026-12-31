import Audit.bounds.SubCellExampleLabel

/-!
# `_sub_cell_suprema`: an example that meets all hypotheses of the partial contract

Page: `second_model_suprema.md`, section `_sub_cell_suprema`. In every model of the arithmetic: one label `(0,0)`,
coefficients 0 with the stored error bound `e = 1`, powers that cancel those of `SCALING`, so the exact amplitude is 0.
The sub-cell is `t ∈ [1/4, 3/4]`, `θ ∈ [1/2, 3/2]` in the mesh cell `[0,1] × [0,1]`, and `L0 = rc = a = 1`.
`C` and `T` are results of `coefs` and `tables`, `L` is a result of `label`. The values of the field at the samples
are 0. So `Run`, `FirstRun` and `Ok` can hold together. The second example does this for `noLabel_speed`.

The example does not meet the data limits `10 ≤ L0`, `10 ≤ rc` of the page; the contract does not assume them.
Parts: `SubCellExample.lean` (numbers between powers of 2), `SubCellExampleData.lean`, `SubCellExampleLabel.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open NSOrbit.OutsideFactsV2 (leafPairs)

namespace bounds.second_model_suprema.SubCell.Ex

open bounds.second_model_suprema bounds.second_model_suprema.SubCell

variable (M : ArithModel)

/-! ## The whole run -/

lemma weighted_one (l : Float64Val) (S : Finset (Fin 1)) (hS : S = Finset.univ) {v : Fin 1 → Float64Val}
    {c : Float64Val} (cf : c.IsFin) (h : ∀ i, v i = c) : c ∈ weighted M (dat M l) S v := by
  unfold weighted
  have e : (fun k : Fin S.card => M.mul_rn (v (S.equivFin.symm k).1) (weight (dat M l) (S.equivFin.symm k).1))
      = fun _ => c := by
    funext k
    have wt : weight (dat M l) (S.equivFin.symm k).1 = float64One := if_pos rfl
    rw [h, wt, mul_one_right M cf]
  rw [e]
  exact one_sum M (by rw [hS]; rfl) c

lemma field_zero {nh nct ncx : ℕ} (D : Data nh nct ncx) (S : Finset (Fin nh)) (p : Fin 4) (α1 α2 : ℝ) :
    field D S p (fun _ _ => 0) α1 α2 = 0 := by
  unfold field
  ext i
  simp

lemma first_run {zt zx : Float64Val} (hzt : P zt 0 3) (hzx : P zx 0 2)
    {czT : Fin (nodeCount 4) → Float64Val} {hn : Fin (nodeCount 4) → Float64Val}
    {L : Label (nodeCount 4) (nodeCount 4)} {rn rr : Fin 4 → Float64Val} (d : LabelData M zt zx L rn rr)
    (p : Fin 4) (keep : Fin 1 → Prop) [DecidablePred keep] :
    FirstRun (P := ⟨4, 4, Finset.univ⟩) M (dat M float64One) czT hn (fun _ => L) (fun _ _ _ _ => 0) zt zx
      Finset.univ 0 0 p keep (L.boundH p) := by
  have prn := (d.rnd p).2
  have prr := (d.rst p).2.2
  have c1 := (chain M hzt hzx prn prr)
  have rnf := prn.1
  have z9 : (M.add_rn float64One (lit M (1 / 10 ^ 9))).IsFin :=
    (P_add M one_P (P_lit M (r := 1 / 10 ^ 9) (a := -30) (b := -29) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (by decide) (by decide) (by decide) (by decide)).1
  have z11 : (M.add_rn float64One (lit M (1 / 10 ^ 11))).IsFin :=
    (P_add M one_P (P_lit M (r := 1 / 10 ^ 11) (a := -37) (b := -36) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (by decide) (by decide) (by decide) (by decide)).1
  have s11 : M.sub_rn float64One float64One = float64Zero := sub_self_zero M (x := float64One) trivial
  have a9 : M.add_rn (M.mul_rn float64Zero (M.add_rn float64One (lit M (1 / 10 ^ 9)))) (rn p) = rn p := by
    rw [mul_zero_left M z9, add_zero_left M rnf]
  have ea : errA2 M float64One float64Zero (rn p) = float64Zero := by
    unfold errA2
    rw [s11, a9, mul_zero_left M rnf]
  have a00 : M.add_rn float64Zero float64Zero = float64Zero := add_zero_left M (y := float64Zero) trivial
  have sa : sampledArg M float64One float64One float64Zero float64Zero (rn p) = rn p := by
    unfold sampledArg
    rw [ea, a00, mul_zero_left M z11, add_zero_left M rnf, mul_one_left M rnf]
  have bf : (L.boundH p).IsFin ∧ L.boundH p = M.mul_rn (M.add_rn (M.mul_rn zt (M.add_rn (M.add_rn
      (M.mul_rn zx (M.add_rn (rn p) (rr p))) (rr p)) (rr p))) (rr p)) (ru1 M) := by
    have e : L.boundH p = M.mul_rn (M.add_rn (M.mul_rn zt (M.add_rn (M.add_rn
        (M.mul_rn zx (M.add_rn (rn p) (rr p))) (rr p)) (rr p))) (rr p)) (ru1 M) := by
      rw [d.boundH p]
      unfold ez
      rw [add_zero_left M rnf]
    exact ⟨e ▸ c1.2.2.2.1, e⟩
  have run : L.boundH p = fieldFirst M zt zx float64One float64One float64Zero float64Zero (rn p) (rr p) (rr p)
      float64Zero := by
    have e : ez M zt zx (rn p) float64Zero (rr p) (rr p) = L.boundH p := by
      rw [bf.2]
      unfold ez
      rw [add_zero_right M rnf]
    unfold fieldFirst
    rw [sa, e, add_zero_right M bf.1]
  have nonempty : 0 < Fintype.card (Sample (angleCount 24 0) (angleCount 10 0) (nodeCount 4) (nodeCount 4)) :=
    Fintype.card_pos_iff.2 ⟨(⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)⟩
  have peak : float64Zero ∈ peakRss M (fun (_ : Sample (angleCount 24 0) (angleCount 10 0) (nodeCount 4)
      (nodeCount 4)) (_ : Fin (partSize p)) => float64Zero) := by
    unfold peakRss
    simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each]
    refine ⟨fun _ => float64Zero, fun _ => ?_, float64Zero, const_max nonempty trivial, (sqrt_zero M).symm⟩
    have e : (fun _ : Fin (partSize p) => M.mul_rn float64Zero float64Zero) = fun _ => float64Zero := by
      funext _; exact mul_zero_left M (y := float64Zero) trivial
    rw [e]
    exact zero_sum M _
  have fac : ∀ N, float64One ∈ angFac M 0 N := by
    intro N
    unfold angFac
    rw [if_pos rfl, Prog.mem_pure]
  have out : float64Zero ∈ weighted M (dat M float64One) (Finset.univ : Finset (Fin 1))ᶜ
      (fun _ => L.boundH p) := by
    rw [Finset.compl_univ]
    exact Or.inr ⟨rfl, rfl⟩
  have kz : ∀ x : ℝ, Kept (0 * x) := fun x => Or.inl (zero_mul x)
  have vz : (WithLp.toLp 2 fun _ : Fin (partSize p) => (float64Zero : Float64Val).val) =
      (0 : EuclideanSpace ℝ (Fin (partSize p))) := by
    ext i; rfl
  have r0 : 0 ≤ (rn p).val := val_nonneg prn
  refine ⟨float64One, float64One, float64Zero, float64Zero, rn p, rr p, rr p, float64Zero,
    fun _ _ => float64Zero, fun _ _ => float64Zero, fac _, fac _, ⟨trivial, by rw [val_float64One]⟩,
    ⟨trivial, by rw [val_float64One]⟩, peak, peak,
    weighted_one M _ _ rfl rnf (fun _ => (d.rnd p).1),
    weighted_one M _ _ rfl prr.1 (fun _ => (d.rst p).1),
    weighted_one M _ _ rfl prr.1 (fun _ => (d.rst p).2.1), out, run,
    fun _ _ => by rw [zero_val]; exact kz _, fun _ _ => by rw [zero_val]; exact kz _, fun _ s => ?_,
    ⟨fun _ _ _ => 0, fun _ s => ?_⟩, ?_⟩
  · simp only [field_zero]
    rw [vz, sub_zero, norm_zero]
    exact mul_nonneg (by norm_num) r0
  · simp only [field_zero]
    rw [vz, sub_zero, sub_zero, norm_zero]
    exact mul_nonneg (by norm_num) r0
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [zero_val]; exact kz _
    · rw [s11, zero_val]; exact kz _
    · rw [ea, a00, zero_val]; exact kz _
    · rw [ea, a00, mul_zero_left M z11, add_zero_left M rnf, val_float64One]
      have := kept one_P prn (by norm_num)
      rwa [val_float64One] at this
    · rw [sa, add_zero_right M rnf]
      exact c1.1
    · rw [sa, add_zero_right M rnf]
      exact c1.2.1
    · rw [sa, add_zero_right M rnf]
      exact c1.2.2.1

/-- **All hypotheses of `partial_contract` hold together**, for the data `dat M float64One`, with `C`, `T` and `L`
results of `coefs`, `tables` and `label`. -/
theorem hypotheses_hold : ∃ (Pr : Proposals 1) (T : Tables) (C : Coefs 1 1 1) (zt zx : Float64Val)
    (czT : Fin (nodeCount Pr.nt) → Float64Val) (czX : Fin (nodeCount Pr.nx) → Float64Val)
    (hn : Fin (nodeCount Pr.nx) → Float64Val) (L : Fin 1 → Label (nodeCount Pr.nt) (nodeCount Pr.nx))
    (a : Fin 1 → Fin 24 → ℝ → ℝ → ℂ) (S : Finset (Fin 1)) (J Lm : ℕ) (q : Pot),
    C ∈ coefs M (dat M float64One) ∧ T ∈ tables M (dat M float64One) ∧
    Run M (dat M float64One) Pr T C zt zx czT czX hn L a ∧ 1 ≤ 1200 ∧
    Function.Injective (dat M float64One).beta ∧ (∀ h, (dat M float64One).beta h = (0, 0) → h ∈ S) ∧
    J ≤ 200 ∧ Lm ≤ 100 ∧
    (∀ h ∈ S, (((dat M float64One).beta h).1 - ((dat M float64One).beta h).2).natAbs ≤ J) ∧
    (∀ h ∈ S, ((dat M float64One).beta h).2.natAbs ≤ Lm) ∧
    FirstRun M (dat M float64One) czT hn L a zt zx S J Lm 1 (fun _ => True) q.omega_sup ∧
    FirstRun M (dat M float64One) czT hn L a zt zx S J Lm 3 (fun _ => True) q.gradomega_sup ∧
    FirstRun M (dat M float64One) czT hn L a zt zx S J Lm 3 (fun h => (dat M float64One).beta h ≠ (0, 0))
      q.gradomega_nonmean_sup ∧
    q.g0 ∈ weighted M (dat M float64One) (S.filter fun h => (dat M float64One).beta h = (0, 0))
      (fun h => (L h).boundH 3) ∧
    (∃ fb, FirstRun M (dat M float64One) czT hn L a zt zx S J Lm 0 (fun _ => True) fb ∧
      q.W_sup = M.mul_rn fb (w1 M (dat M float64One).ta (dat M float64One).tb) ∧
      Kept (fb.val * (w1 M (dat M float64One).ta (dat M float64One).tb).val)) ∧
    Ok q := by
  obtain ⟨t, ht⟩ := t_bounds.exists_result M (dat M float64One).ta (dat M float64One).tb (dat M float64One).t0
    (dat M float64One).t1 (dat M float64One).L0 (dat M float64One).rc
  obtain ⟨x, hx⟩ := theta_bounds.exists_result M (dat M float64One).ha (dat M float64One).hb (dat M float64One).x0
    (dat M float64One).x1
  set T : Tables := { et := t.1, st := t.2, ex := x.1, sx := x.2 } with hT
  have Tm : T ∈ tables M (dat M float64One) := by
    unfold tables
    simp only [Prog.mem_bind, Prog.mem_pure]
    exact ⟨t, ht, x, hx, hT⟩
  obtain ⟨zt, zx, hzt, hzx, pzt, pzx, kap⟩ := factors M
  obtain ⟨cz, hcz⟩ := chebyshev_zeros.exists_result M (nodeCount 4)
  have czb : ∀ i, (cz i).IsFin ∧ |(cz i).val| ≤ 1 := by
    intro i
    obtain ⟨h, -, -⟩ := chebyshev_zeros.contract M (by decide : nodeCount 4 ≤ 513) hcz
    exact ⟨(h i).1, (h i).2.2.le⟩
  obtain ⟨hn, hhn, hh⟩ := h_node M float64One czb
  have tn := t_node M float64One czb
  have tn1 : ∀ p, P (M.sub_rn float64One (tNodes M (dat M float64One) cz p)) (-2) 0 := by
    intro p
    obtain ⟨⟨cf, cv⟩, ⟨hf, hv⟩, -, -⟩ := centres M
    have q : 1 / 4 ≤ (tNodes M (dat M float64One) cz p).val ∧ (tNodes M (dat M float64One) cz p).val ≤ 3 / 4 := by
      unfold tNodes
      dsimp only [dat]
      obtain ⟨-, a, b⟩ := node_in M cf hf (czb p).1 (czb p).2 (by rw [hv]; norm_num)
        (by rw [cv, hv]; have := dyad1 (-2) (by norm_num); norm_num at this ⊢; exact this)
        (by
          rw [cv, hv]
          have := dyad 3 (-2) (by norm_num) (by norm_num)
          norm_num at this ⊢; exact this)
        (by rw [hv]; have := dyad (-1) (-2) (by norm_num) (by norm_num); norm_num at this ⊢; exact this)
        (by rw [cv, hv, abs_of_pos] <;> norm_num)
      rw [cv, hv] at a b
      exact ⟨le_trans (by norm_num) a, le_trans b (by norm_num)⟩
    have s : |float64One.val - (tNodes M (dat M float64One) cz p).val| ≤ 10 ^ 30 := by
      rw [val_float64One, abs_of_nonneg (by linarith [q.2])]
      exact le_trans (by linarith [q.1] : _ ≤ (1 : ℝ)) (by norm_num)
    obtain ⟨f, v⟩ := sub_ok M (a := float64One) trivial (tn p).1 s
    refine ⟨f, ?_⟩
    rw [v, val_float64One]
    exact rn_between M (by norm_num) (by norm_num) (le_trans (by norm_num) (show (1 : ℝ) / 4 ≤ _ by linarith [q.2]))
      (le_trans (show _ ≤ (1 : ℝ) by linarith [q.1]) (by norm_num))
  obtain ⟨L, rn, rr, hL, d⟩ := label_mem M pzt pzx T tn tn1 hh
  have H : Run M (dat M float64One) ⟨4, 4, Finset.univ⟩ T (co M float64One) zt zx cz cz hn (fun _ => L)
      (fun _ _ _ _ => 0) := by
    have s1 : ∀ (maj : Fin 24 → Fin 7 → Float64Val) (seg : Fin 24 → Float64Val),
        Step1 M (fun _ _ _ => 0) maj seg := fun maj seg c j _ _ η _ =>
      ⟨Set.univ, fun _ => 0, isOpen_univ, Set.subset_univ _, analyticOnNhd_const,
        fun z _ => by rw [norm_zero]; exact abs_nonneg _, fun _ _ => rfl⟩
    refine ⟨cell_ok M _, le_rfl, (by norm_num), le_rfl, (by norm_num), hzt, hzx,
      ⟨pzt.1, by simpa using pzt.2.1⟩, ⟨pzx.1, by simpa using pzx.2.1⟩, kap, hcz, hcz, hhn, fun h => ?_,
      fun _ => s1 _ _, fun _ => s1 _ _, fun _ p _ r s => ?_, fun _ => d.noloss⟩
    · have : h = 0 := Subsingleton.elim _ _
      rw [this]; exact hL
    · have z : ∀ i, ((L.amp (comp p i)).amp r s).val = 0 := by
        intro i; rw [d.amp]; exact val_zero_pair
      simp only [z, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, Real.sqrt_zero, mul_zero, add_zero]
      rw [(d.rnd p).1]
      exact mul_nonneg (by norm_num) (val_nonneg (d.rnd p).2)
  have run := first_run (czT := cz) (hn := hn) M pzt pzx d
  have w := w1_low M (dat M float64One) (cell_ok M float64One)
  have wlo : 3 / 16 ≤ (w1 M (dat M float64One).ta (dat M float64One).tb).val := by
    have h := w.2 (1 / 4) ⟨by
        have e : (dat M float64One).ta.val = 1 / 4 := (ex_ta M).2
        rw [e], by
        have e : (dat M float64One).tb.val = 3 / 4 := (ex_tb M).2
        rw [e]; norm_num⟩
    norm_num at h ⊢; exact h
  have bf : ∀ p, (L.boundH p).IsFin ∧ 1 ≤ (L.boundH p).val := by
    intro p
    have c := (chain M pzt pzx (d.rnd p).2 (d.rst p).2.2).2.2.2
    have e : L.boundH p = M.mul_rn (M.add_rn (M.mul_rn zt (M.add_rn (M.add_rn
        (M.mul_rn zx (M.add_rn (rn p) (rr p))) (rr p)) (rr p))) (rr p)) (ru1 M) := by
      rw [d.boundH p]
      unfold ez
      rw [add_zero_left M (d.rnd p).2.1]
    rw [e]
    exact ⟨c.1, by simpa using c.2.1⟩
  have all : (Finset.univ.filter fun h => (dat M float64One).beta h = (0, 0)) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ => rfl
  refine ⟨⟨4, 4, Finset.univ⟩, T, co M float64One, zt, zx, cz, cz, hn, fun _ => L, fun _ _ _ _ => 0,
    Finset.univ, 0, 0,
    ⟨L.boundH 1, L.boundH 3, L.boundH 3, L.boundH 3, float64Zero, float64Zero,
      M.mul_rn (L.boundH 0) (w1 M (dat M float64One).ta (dat M float64One).tb), float64Zero, float64Zero,
      float64Zero⟩,
    co_mem M _, Tm, H, by norm_num, fun _ _ _ => Subsingleton.elim _ _, fun _ _ => Finset.mem_univ _,
    by norm_num, by norm_num, fun _ _ => by simp [dat], fun _ _ => by simp [dat],
    run 1 _, run 3 _, run 3 _, weighted_one M _ _ all (bf 3).1 (fun _ => rfl),
    ⟨L.boundH 0, run 0 _, rfl, ?_⟩,
    ⟨trivial, (bf 1).1, (bf 3).1, (bf 3).1, (bf 3).1, trivial, trivial⟩⟩
  right
  have h := mul_le_mul (bf 0).2 wlo (by norm_num) (le_trans zero_le_one (bf 0).2)
  refine le_trans ?_ (le_abs_self _)
  refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -3)) (le_trans (by norm_num) h)

/-- The list above is that of the contract: the contract applies to the example. -/
theorem contract_applies : ∃ (a : Fin 1 → Fin 24 → ℝ → ℝ → ℂ) (boundH : Fin 1 → Fin 4 → Float64Val) (q : Pot),
    Concludes (dat M float64One) a boundH q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, a, S, J, Lm, q, -, -, H, many, distinct, zero, J2, L2, hJ, hLm, omega, grad,
    nonmean, g0, wsup, ok⟩ := hypotheses_hold M
  exact ⟨a, _, q, _sub_cell_suprema.partial_contract M (dat M float64One) H many distinct S zero J Lm J2 L2 hJ hLm q
    omega grad nonmean g0 wsup ok⟩

/-- **All hypotheses of `noLabel_speed` hold together.** -/
theorem speed_hypotheses_hold : SubCellOk M (dat M (lit M 10)) ∧ (dat M (lit M 10)).L0.IsFin ∧
    10 ≤ (dat M (lit M 10)).L0.val ∧ (dat M (lit M 10)).L0.val ≤ 100 ∧ (dat M (lit M 10)).a.IsFin ∧
    0 ≤ (dat M (lit M 10)).a.val ∧ (dat M (lit M 10)).a.val ≤ 7 ∧ (frameSpeed M (dat M (lit M 10))).IsFin := by
  obtain ⟨lf, lv⟩ := lit_ex M 10 0 (r := 10) (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_pos] <;> norm_num)
  have e : (dat M (lit M 10)).L0 = lit M 10 := rfl
  have ea : (dat M (lit M 10)).a = float64One := rfl
  refine ⟨cell_ok M _, e ▸ lf, by rw [e, lv], by rw [e, lv]; norm_num, ea ▸ trivial,
    by rw [ea, val_float64One]; norm_num, by rw [ea, val_float64One]; norm_num, ?_⟩
  have l := P_lit M (r := 10) (a := 3) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have tb := P_lit M (r := 3 / 4) (a := -1) (b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have q := P_lit M (r := 1 / 4) (a := -2) (b := -2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have s := P_add M q (P_mul M one_P one_P (by decide) (by decide) (by decide)) (by decide)
    (by decide) (by decide) (by decide)
  have r := sqrt_P M (P_mono s (a' := 2 * 0) (b' := 2 * 1) (by decide) (by decide)) (by norm_num)
    (by norm_num) (by norm_num)
  have p := P_mul M l tb (by decide) (by decide) (by decide)
  have p2 := P_mul M p r (by decide) (by decide) (by decide)
  have p3 := P_mul M p2 (ru1_P M) (by decide) (by decide) (by decide)
  exact p3.1

#print axioms hypotheses_hold
#print axioms contract_applies
#print axioms speed_hypotheses_hold

end bounds.second_model_suprema.SubCell.Ex
