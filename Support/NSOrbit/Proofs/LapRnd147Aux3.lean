import NSOrbit.Statements.Rnd2bB
import NSOrbit.Proofs.Rnd111Main
import NSOrbit.Proofs.LapRnd147Aux1

open scoped BigOperators Classical
open NSOrbit.Rnd2bDefs
open NSOrbit.Rnd2aDefs (f64 sumFactor fLt absSumsRow absSumsCol weightOr1)

namespace NSOrbit.LapRnd147Aux3

lemma mul_fin (M : ArithModel) (a b : Float64Val) (h : (M.mul_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  rw [M.mul_rn_eq] at h ⊢
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy => exact ⟨trivial, trivial, NSOrbit.LapRnd147Aux1.rv_fin M _ h⟩
    | posInf =>
      refine absurd h ?_
      simp only [ieeeMul]
      split_ifs <;> simp [Float64Val.IsFin]
    | negInf =>
      refine absurd h ?_
      simp only [ieeeMul]
      split_ifs <;> simp [Float64Val.IsFin]
    | nan => exact absurd h (by simp [ieeeMul, Float64Val.IsFin])
  | posInf =>
    cases b with
    | finite y hy =>
      refine absurd h ?_
      simp only [ieeeMul]
      split_ifs <;> simp [Float64Val.IsFin]
    | posInf => exact absurd h (by simp [ieeeMul, Float64Val.IsFin])
    | negInf => exact absurd h (by simp [ieeeMul, Float64Val.IsFin])
    | nan => exact absurd h (by simp [ieeeMul, Float64Val.IsFin])
  | negInf =>
    cases b with
    | finite y hy =>
      refine absurd h ?_
      simp only [ieeeMul]
      split_ifs <;> simp [Float64Val.IsFin]
    | posInf => exact absurd h (by simp [ieeeMul, Float64Val.IsFin])
    | negInf => exact absurd h (by simp [ieeeMul, Float64Val.IsFin])
    | nan => exact absurd h (by simp [ieeeMul, Float64Val.IsFin])
  | nan => cases b <;> exact absurd h (by simp [ieeeMul, Float64Val.IsFin])

noncomputable def cr : ℝ := (4112 : ℝ) / (2 : ℝ) ^ (101 : ℕ)

lemma crBlock0_eq : crBlock0.IsFin ∧ crBlock0.val = cr := by
  have h : IsFloat64 cr := by
    have h1 := NSOrbit.Rnd2aDefs.isFloat64_dyadic 257 (-97) (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((257 : ℤ) : ℝ) * (2 : ℝ) ^ (-97 : ℤ) = cr := by
      unfold cr; norm_num
    rwa [h2] at h1
  have h3 : crBlock0 = .finite cr h := dif_pos h
  rw [h3]; exact ⟨trivial, rfl⟩

lemma sumFactor_eq : sumFactor.IsFin ∧ sumFactor.val = 1 + (2 : ℝ) ^ (-30 : ℤ) := by
  have h : IsFloat64 (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
    have h1 := NSOrbit.Rnd2aDefs.isFloat64_dyadic (2 ^ 30 + 1) (-30) (by norm_num) (by norm_num)
      (by norm_num)
    have h2 : ((2 ^ 30 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-30 : ℤ) = 1 + (2 : ℝ) ^ (-30 : ℤ) := by
      norm_num
    rwa [h2] at h1
  have h3 : sumFactor = .finite _ h := dif_pos h
  rw [h3]; exact ⟨trivial, rfl⟩

lemma w_spec (pc : RealLeafPiece) {r : ℕ} (hr : r < pc.nR) :
    ∃ e : ℤ, -1022 ≤ e ∧ e ≤ 1023 ∧ (pc.w r).IsFin ∧ (pc.w r).val = (2 : ℝ) ^ e := by
  obtain ⟨e, h1, h2, h3⟩ := pc.hw_pow2 r hr
  have hF : IsFloat64 ((2 : ℝ) ^ e) := RoundingBallsAux.isFloat64_zpow e (by omega) h2
  have h4 : exactPow2 e = .finite _ hF := by
    unfold exactPow2
    rw [if_neg (by omega), if_pos (by omega)]
    exact dif_pos hF
  refine ⟨e, h1, h2, ?_, ?_⟩ <;> rw [h3, h4]
  · exact trivial
  · rfl

lemma w_pos (pc : RealLeafPiece) {r : ℕ} (hr : r < pc.nR) : 0 < (pc.w r).val := by
  obtain ⟨e, _, _, _, h⟩ := w_spec pc hr
  rw [h]; positivity

lemma iw_spec (M : ArithModel) (pc : RealLeafPiece) {r : ℕ} (hr : r < pc.nR) :
    (M.div_rn float64One (pc.w r)).IsFin ∧
      (M.div_rn float64One (pc.w r)).val = ((pc.w r).val)⁻¹ := by
  obtain ⟨e, h1, h2, h3, h4⟩ := w_spec pc hr
  have hpos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hF : IsFloat64 ((2 : ℝ) ^ (-e)) :=
    RoundingBallsAux.isFloat64_zpow (-e) (by omega) (by omega)
  cases hw : pc.w r with
  | posInf => rw [hw] at h3; exact h3.elim
  | negInf => rw [hw] at h3; exact h3.elim
  | nan => rw [hw] at h3; exact h3.elim
  | finite x hx =>
    rw [hw] at h4
    have hx0 : x = (2 : ℝ) ^ e := h4
    have hne : x ≠ 0 := by rw [hx0]; exact hpos.ne'
    have hd : M.div_rn float64One (.finite x hx) = roundRNVal M.rn M.rn_mem (1 / x) :=
      M.div_rn_fin 1 _ x hx hne
    have hq : (1 : ℝ) / x = (2 : ℝ) ^ (-e) := by rw [hx0, zpow_neg, one_div]
    obtain ⟨⟨_, _, hexact, _⟩, _⟩ := NSOrbit.rnd_01 M
    have h5 : M.rn ((2 : ℝ) ^ (-e)) = (2 : ℝ) ^ (-e) := hexact _ hF.1
    have h6 : |M.rn ((2 : ℝ) ^ (-e))| ≤ omegaMax := by rw [h5]; exact hF.2
    rw [hd, hq]
    unfold roundRNVal
    rw [dif_pos h6]
    refine ⟨trivial, ?_⟩
    show M.rn ((2 : ℝ) ^ (-e)) = x⁻¹
    rw [h5, hx0, zpow_neg]

noncomputable def sig (pc : RealLeafPiece) (r : ℕ) : ℝ :=
  ∑ r2 ∈ Finset.range pc.nR,
    (|(pc.S.hi r r2 0).val| + |(pc.S.hi r r2 1).val|) / (pc.w r2).val

lemma sig_nonneg (pc : RealLeafPiece) (r : ℕ) : 0 ≤ sig pc r := by
  refine Finset.sum_nonneg fun r2 hr2 => ?_
  exact div_nonneg (by positivity) (w_pos pc (Finset.mem_range.mp hr2)).le

lemma two_products (M : ArithModel) {w s σ : ℝ} (hw : 0 < w) (hσ : σ ≤ s) (hσ0 : 0 ≤ σ)
    (hbig : 1 < w → 1 / 4 ≤ σ) :
    cr * (1 - u) ^ 2 * w * σ - etaMin ≤ M.rn (w * M.rn (s * cr)) := by
  obtain ⟨⟨hmono, _, hexact, _⟩, _, _, herr, _⟩ := NSOrbit.rnd_01 M
  have hu0 : (0 : ℝ) < u := by unfold u; positivity
  have hu1 : 0 ≤ 1 - u := by unfold u; norm_num
  have hcr : 0 < cr := by unfold cr; positivity
  have hs0 : 0 ≤ s := hσ0.trans hσ
  have hη : 0 < etaMin := by unfold etaMin; positivity
  have hr0 : M.rn 0 = 0 := hexact 0 (RoundingBallsAux.isFloat64_zero).1
  have low : ∀ x : ℝ, 0 ≤ x → x * (1 - u) - etaMin / 2 ≤ M.rn x := by
    intro x hx
    have h := (herr x).2
    rw [abs_of_nonneg hx] at h
    have h1 : max (u * x) (etaMin / 2) ≤ u * x + etaMin / 2 :=
      max_le (by linarith) (le_add_of_nonneg_left (mul_nonneg hu0.le hx))
    have h2 := (abs_le.mp (h.trans h1)).1
    nlinarith
  have rel : ∀ x : ℝ, (2 : ℝ) ^ (-1022 : ℤ) ≤ x → x * (1 - u) ≤ M.rn x := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans (by positivity) hx
    have h := (herr x).1 (Or.inl (by rwa [abs_of_nonneg hx0]))
    rw [abs_of_nonneg hx0] at h
    have h2 := (abs_le.mp h).1
    nlinarith
  have hp0 : 0 ≤ s * cr := mul_nonneg hs0 hcr.le
  have hy0 : 0 ≤ M.rn (s * cr) := by
    have := hmono hp0
    rwa [hr0] at this
  have hwy : 0 ≤ w * M.rn (s * cr) := mul_nonneg hw.le hy0
  have hσs : cr * (1 - u) ^ 2 * w * σ ≤ cr * (1 - u) ^ 2 * w * s :=
    mul_le_mul_of_nonneg_left hσ (mul_nonneg (mul_nonneg hcr.le (sq_nonneg _)) hw.le)
  refine le_trans (sub_le_sub_right hσs _) ?_
  by_cases hw1 : w ≤ 1
  · have h1 := low _ hp0
    have h2 := low _ hwy
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hw.le hu1)
    have h4 : w * (1 - u) * (etaMin / 2) ≤ etaMin / 2 := by
      have h5 : w * (1 - u) ≤ 1 := mul_le_one₀ hw1 hu1 (by linarith)
      exact mul_le_of_le_one_left (by linarith) h5
    nlinarith
  · have hw1' : 1 < w := not_le.mp hw1
    have hs4 : 1 / 4 ≤ s := (hbig hw1').trans hσ
    have hbigp : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 * cr * (1 - u) := by
      have e1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-200 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have e2 : (2 : ℝ) ^ (-200 : ℤ) ≤ 1 / 4 * cr * (1 - u) := by
        unfold cr u; norm_num
      exact e1.trans e2
    have hp1 : 1 / 4 * cr ≤ s * cr := mul_le_mul_of_nonneg_right hs4 hcr.le
    have hsmall : 1 / 4 * cr * (1 - u) ≤ 1 / 4 * cr :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    have h1 := rel _ (hbigp.trans (hsmall.trans hp1))
    have h6 : (2 : ℝ) ^ (-1022 : ℤ) ≤ w * M.rn (s * cr) := by
      refine hbigp.trans (le_trans ?_ (le_mul_of_one_le_left hy0 hw1'.le))
      exact le_trans (mul_le_mul_of_nonneg_right hp1 hu1) h1
    have h2 := rel _ h6
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hw.le hu1)
    nlinarith

lemma loss_lower (M : ArithModel) (pc : RealLeafPiece) (hn : pc.nR + 256 < 2 ^ 32)
    {r : ℕ} (hr : r < pc.nR) (hL : (schurLossPiece M pc r).IsFin) :
    cr * (1 - u) ^ 2 * (pc.w r).val * sig pc r - etaMin ≤ (schurLossPiece M pc r).val := by
  obtain ⟨⟨hmono, _, hexact, _⟩, _⟩ := NSOrbit.rnd_01 M
  set iw := fun i => M.div_rn float64One (pc.w i) with hiw
  set sR := absSumsRow M true pc.S.hi (some pc.S.lo) pc.nR (some iw) none float64Zero r with hsR
  set sC := absSumsCol M true pc.S.hi (some pc.S.lo) pc.nR pc.nR (some iw) none float64Zero r with hsC
  set qa := M.mul_rn (pc.w r) (M.mul_rn sR crBlock0) with hqa
  set qb := M.mul_rn (pc.w r) (M.mul_rn sC crBlock0) with hqb
  set a := M.mul_rn qa sumFactor with ha
  set b := M.mul_rn qb sumFactor with hb
  have heq : schurLossPiece M pc r = M.mul_rn (M.add_rn a b) sumFactor := rfl
  rw [heq] at hL ⊢
  obtain ⟨hab, _, hLval⟩ := mul_fin M _ _ hL
  obtain ⟨haf, hbf, habval⟩ := NSOrbit.LapRnd147Aux1.add_fin M _ _ hab
  obtain ⟨hqaf, _, haval⟩ := mul_fin M qa sumFactor haf
  obtain ⟨hqbf, _, hbval⟩ := mul_fin M qb sumFactor hbf
  obtain ⟨_, hpaf, hqaval⟩ := mul_fin M _ _ hqaf
  obtain ⟨_, hpbf, hqbval⟩ := mul_fin M _ _ hqbf
  obtain ⟨hsRf, _, hpaval⟩ := mul_fin M _ _ hpaf
  obtain ⟨hsCf, _, hpbval⟩ := mul_fin M _ _ hpbf

  have hwit : ∀ vf, some iw = some vf → ∀ i < pc.nR, (vf i).IsFin ∧ 0 ≤ (vf i).val := by
    intro vf h i hi
    obtain rfl := Option.some.inj h
    have h1 := iw_spec M pc hi
    refine ⟨h1.1, ?_⟩
    show 0 ≤ (M.div_rn float64One (pc.w i)).val
    rw [h1.2]
    exact inv_nonneg.mpr (w_pos pc hi).le
  have hz : ∀ i < pc.nR, (float64Zero).IsFin ∧ 0 ≤ (float64Zero).val :=
    fun _ _ => ⟨trivial, le_refl (0 : ℝ)⟩
  have h111 := NSOrbit.rnd_111.1 M true pc.nR pc.nR pc.S.hi (some pc.S.lo) (some iw) (some iw)
    (fun _ => float64Zero) (fun _ => float64Zero) (by omega) hn hwit hwit hz hz
  have hR := h111.1 r hr hsRf
  have hC := h111.2 r hr hsCf
  have hz0 : (float64Zero).val = 0 := rfl
  have hent : ∀ i j : ℕ, |(pc.S.hi i j 0).val| + |(pc.S.hi i j 1).val| ≤
      NSOrbit.Rnd2aA.entryWordSum true pc.S.hi (some pc.S.lo) i j := by
    intro i j
    have e : NSOrbit.Rnd2aA.entryWordSum true pc.S.hi (some pc.S.lo) i j =
        |(pc.S.hi i j 0).val| + |(pc.S.hi i j 1).val| +
          (|(pc.S.lo i j 0).val| + |(pc.S.lo i j 1).val|) := by
      simp [NSOrbit.Rnd2aA.entryWordSum]
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  have hwt : ∀ j < pc.nR, (weightOr1 (some iw) j).val = ((pc.w j).val)⁻¹ :=
    fun j hj => (iw_spec M pc hj).2
  have hsig : sig pc r ≤ sR.val := by
    rw [hz0, zero_add] at hR
    refine le_trans ?_ hR
    unfold sig
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [hwt j hj', div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hent r j) (inv_nonneg.mpr (w_pos pc hj').le)
  have hsC0 : 0 ≤ sC.val := by
    rw [hz0, zero_add] at hC
    refine le_trans ?_ hC
    refine Finset.sum_nonneg fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [hwt i hi']
    exact mul_nonneg (le_trans (by positivity) (hent i r)) (inv_nonneg.mpr (w_pos pc hi').le)

  have hw0 := w_pos pc hr
  have hcr0 : 0 ≤ cr := by unfold cr; positivity
  have hsf : (1 : ℝ) ≤ sumFactor.val := by
    rw [sumFactor_eq.2]; exact le_add_of_nonneg_right (by positivity)
  have hr0 : M.rn 0 = 0 := hexact 0 (RoundingBallsAux.isFloat64_zero).1
  have rn0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ M.rn x := by
    intro x hx
    have := hmono hx
    rwa [hr0] at this
  have grow : ∀ x : Float64Val, x.IsFin → 0 ≤ x.val → x.val ≤ M.rn (x.val * sumFactor.val) := by
    intro x hx hx0
    have h1 := hexact x.val (NSOrbit.LapRnd147Aux1.val_float64 hx).1
    have h2 := hmono (le_mul_of_one_le_right hx0 hsf)
    rwa [h1] at h2
  have hpa0 : 0 ≤ (M.mul_rn sR crBlock0).val := by
    rw [hpaval, crBlock0_eq.2]
    exact rn0 _ (mul_nonneg ((sig_nonneg pc r).trans hsig) hcr0)
  have hpb0 : 0 ≤ (M.mul_rn sC crBlock0).val := by
    rw [hpbval, crBlock0_eq.2]
    exact rn0 _ (mul_nonneg hsC0 hcr0)
  have hqa0 : 0 ≤ qa.val := by
    rw [hqaval]; exact rn0 _ (mul_nonneg hw0.le hpa0)
  have hqb0 : 0 ≤ qb.val := by
    rw [hqbval]; exact rn0 _ (mul_nonneg hw0.le hpb0)
  have haq : qa.val ≤ a.val := by
    rw [haval]; exact grow qa hqaf hqa0
  have hbq : qb.val ≤ b.val := by
    rw [hbval]; exact grow qb hqbf hqb0
  have ha0 : 0 ≤ a.val := hqa0.trans haq
  have hb0 : 0 ≤ b.val := hqb0.trans hbq
  have hsum : a.val ≤ (M.add_rn a b).val := by
    have h1 := hexact a.val (NSOrbit.LapRnd147Aux1.val_float64 haf).1
    have h2 := hmono (le_add_of_nonneg_right hb0 : a.val ≤ a.val + b.val)
    rw [h1] at h2
    rwa [habval]
  have hfinal : (M.add_rn a b).val ≤ (M.mul_rn (M.add_rn a b) sumFactor).val := by
    rw [hLval]; exact grow _ hab (ha0.trans hsum)
  have hqaL : qa.val ≤ (M.mul_rn (M.add_rn a b) sumFactor).val := haq.trans (hsum.trans hfinal)
  refine le_trans ?_ hqaL
  have hqa_eq : qa.val = M.rn ((pc.w r).val * M.rn (sR.val * cr)) := by
    rw [hqaval, hpaval, crBlock0_eq.2]
  rw [hqa_eq]
  refine two_products M hw0 hsig (sig_nonneg pc r) ?_
  intro hw1
  have hb1 := pc.hw_bound r hr hw1
  have hsq : (pc.w r).val ^ 2 ≤ 4 * |(pc.S.hi r r 0).val| := by
    have h1 := pow_le_pow_left₀ hw0.le hb1 2
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)] at h1
    linarith
  have hterm : |(pc.S.hi r r 0).val| / (pc.w r).val ≤ sig pc r := by
    refine le_trans ?_ (Finset.single_le_sum (fun j hj =>
      div_nonneg (by positivity) (w_pos pc (Finset.mem_range.mp hj)).le) (Finset.mem_range.mpr hr))
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hw0.le
  refine le_trans ?_ hterm
  rw [le_div_iff₀ hw0]
  have h2 : (pc.w r).val ≤ (pc.w r).val ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_left hw0.le hw1.le
  linarith

lemma fold_add (M : ArithModel) (l : List Float64Val) (hl : ∀ t ∈ l, t.IsFin ∧ 0 ≤ t.val) :
    (l.foldl (fun acc t => M.add_rn acc t) float64Zero) = .posInf ∨
      ((l.foldl (fun acc t => M.add_rn acc t) float64Zero).IsFin ∧
        0 ≤ (l.foldl (fun acc t => M.add_rn acc t) float64Zero).val ∧
        (1 - u) ^ l.length * (l.map Float64Val.val).sum ≤
          (l.foldl (fun acc t => M.add_rn acc t) float64Zero).val) := by
  obtain ⟨⟨hmono, _, hexact, _⟩, _⟩ := NSOrbit.rnd_01 M
  have hu0 : (0 : ℝ) < u := by unfold u; positivity
  have hu1 : 0 ≤ 1 - u := by unfold u; norm_num
  induction l using List.reverseRecOn with
  | nil =>
    refine Or.inr ⟨trivial, le_refl (0 : ℝ), ?_⟩
    simp [float64Zero, Float64Val.val]
  | append_singleton l x ih =>
    have hx := hl x (by simp)
    have hl' : ∀ t ∈ l, t.IsFin ∧ 0 ≤ t.val := fun t ht => hl t (by simp [ht])
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set v := l.foldl (fun acc t => M.add_rn acc t) float64Zero with hv
    have hxF := NSOrbit.LapRnd147Aux1.val_float64 hx.1
    cases x with
    | posInf => exact hx.1.elim
    | negInf => exact hx.1.elim
    | nan => exact hx.1.elim
    | finite y hy =>
      rcases ih hl' with h | ⟨h1, h2, h3⟩
      · left
        rw [h, M.add_rn_eq]; rfl
      · cases hvv : v with
        | posInf => rw [hvv] at h1; exact h1.elim
        | negInf => rw [hvv] at h1; exact h1.elim
        | nan => rw [hvv] at h1; exact h1.elim
        | finite z hz =>
          rw [hvv] at h2 h3
          have h2' : 0 ≤ z := h2
          have h3' : (1 - u) ^ l.length * (l.map Float64Val.val).sum ≤ z := h3
          have hy0 : 0 ≤ y := hx.2
          have hr0 : M.rn 0 = 0 := hexact 0 (RoundingBallsAux.isFloat64_zero).1
          have hzy : 0 ≤ z + y := add_nonneg h2' hy0
          have hrn0 : 0 ≤ M.rn (z + y) := by
            have := hmono hzy
            rwa [hr0] at this
          have hadd : M.add_rn (.finite z hz) (.finite y hy) =
              roundRNVal M.rn M.rn_mem (z + y) := by
            rw [M.add_rn_eq]; rfl
          rw [hadd]
          unfold roundRNVal
          split_ifs with hbig hpos
          · refine Or.inr ⟨trivial, hrn0, ?_⟩
            show _ ≤ M.rn (z + y)
            have herr := NSOrbit.LapRnd147Aux1.rn_add_err M hz hy
            rw [abs_of_nonneg hzy] at herr
            have h4 := (abs_le.mp herr).1
            have h5 : (1 - u) * (z + y) ≤ M.rn (z + y) := by nlinarith
            refine le_trans ?_ h5
            have hS : 0 ≤ (l.map Float64Val.val).sum := List.sum_nonneg (by
              intro a ha
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
              exact (hl' t ht).2)
            have hp1 : (1 - u) ^ l.length ≤ 1 := pow_le_one₀ hu1 (by linarith)
            have h6 : (1 - u) ^ l.length * y ≤ y := mul_le_of_le_one_left hy0 hp1
            have h7 : (1 - u) ^ l.length * (((l ++ [Float64Val.finite y hy]).map Float64Val.val).sum)
                ≤ z + y := by
              have h8 : ((l ++ [Float64Val.finite y hy]).map Float64Val.val).sum =
                  (l.map Float64Val.val).sum + y := by
                simp [Float64Val.val]
              rw [h8, mul_add]
              exact add_le_add h3' h6
            have h9 := mul_le_mul_of_nonneg_left h7 hu1
            have hlen : (l ++ [Float64Val.finite y hy]).length = l.length + 1 := by simp
            rw [hlen, pow_succ]
            nlinarith [h9]
          · exact Or.inl rfl
          · refine absurd hzy (fun h0 => ?_)
            have hz0 : z + y = 0 := le_antisymm (not_lt.mp hpos) h0
            rw [hz0, hr0, abs_zero] at hbig
            exact hbig (le_trans (abs_nonneg _) hz.2)

lemma perIdx_lower (M : ArithModel) (terms permTerms : List Float64Val)
    (hperm : permTerms.Perm terms) (hlen : terms.length ≤ 4)
    (hpos : ∀ t ∈ terms, t.IsFin ∧ 0 ≤ t.val)
    (hfin : (fClampMin pow2Neg600 (M.mul_rn (permTerms.foldl (fun acc t => M.add_rn acc t)
      float64Zero) sumFactor)).IsFin) :
    (2 : ℝ) ^ (-600 : ℤ) ≤ (fClampMin pow2Neg600 (M.mul_rn (permTerms.foldl
        (fun acc t => M.add_rn acc t) float64Zero) sumFactor)).val ∧
      (1 - u) ^ 4 * (terms.map Float64Val.val).sum ≤
        (fClampMin pow2Neg600 (M.mul_rn (permTerms.foldl (fun acc t => M.add_rn acc t)
          float64Zero) sumFactor)).val := by
  obtain ⟨⟨hmono, _, hexact, _⟩, _⟩ := NSOrbit.rnd_01 M
  have hu0 : (0 : ℝ) < u := by unfold u; positivity
  have hu1 : 0 ≤ 1 - u := by unfold u; norm_num
  have h600 : IsFloat64 ((2 : ℝ) ^ (-600 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow (-600) (by norm_num) (by norm_num)
  have hlo : pow2Neg600 = .finite _ h600 := dif_pos h600
  have hsf := sumFactor_eq
  have hpos' : ∀ t ∈ permTerms, t.IsFin ∧ 0 ≤ t.val := fun t ht => hpos t (hperm.mem_iff.mp ht)
  have hsum : (permTerms.map Float64Val.val).sum = (terms.map Float64Val.val).sum :=
    (hperm.map _).sum_eq
  have hS : 0 ≤ (terms.map Float64Val.val).sum := List.sum_nonneg (by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact (hpos t ht).2)
  have hfa := fold_add M permTerms hpos'
  rw [hsum, hperm.length_eq] at hfa
  set v := permTerms.foldl (fun acc t => M.add_rn acc t) float64Zero with hv
  cases hsfv : sumFactor with
  | posInf => rw [hsfv] at hsf; exact hsf.1.elim
  | negInf => rw [hsfv] at hsf; exact hsf.1.elim
  | nan => rw [hsfv] at hsf; exact hsf.1.elim
  | finite f hf =>
    rw [hsfv] at hsf hfin
    have hf1 : (1 : ℝ) ≤ f := by
      have h1 : f = 1 + (2 : ℝ) ^ (-30 : ℤ) := hsf.2
      rw [h1]; exact le_add_of_nonneg_right (by positivity)
    have hf0 : (0 : ℝ) < f := lt_of_lt_of_le one_pos hf1
    have hr0 : M.rn 0 = 0 := hexact 0 (RoundingBallsAux.isFloat64_zero).1
    have hinf : ¬ (fClampMin pow2Neg600 .posInf).IsFin := by
      rw [hlo]; exact fun h => h
    have hmulinf : M.mul_rn .posInf (.finite f hf) = .posInf := by
      rw [M.mul_rn_eq]
      show (if f = 0 then Float64Val.nan else if 0 < f then .posInf else .negInf) = .posInf
      rw [if_neg hf0.ne', if_pos hf0]
    rcases hfa with h | ⟨h1, h2, h3⟩
    · rw [h, hmulinf] at hfin
      exact absurd hfin hinf
    cases hvv : v with
    | posInf => rw [hvv] at h1; exact h1.elim
    | negInf => rw [hvv] at h1; exact h1.elim
    | nan => rw [hvv] at h1; exact h1.elim
    | finite z hz =>
      rw [hvv] at h2 h3 hfin
      have h2' : 0 ≤ z := h2
      have h3' : (1 - u) ^ terms.length * (terms.map Float64Val.val).sum ≤ z := h3
      have hzf : z ≤ z * f := le_mul_of_one_le_right h2' hf1
      have hzr : z ≤ M.rn (z * f) := by
        have h4 := hmono hzf
        rwa [hexact z hz.1] at h4
      have h4u : (1 - u) ^ 4 * (terms.map Float64Val.val).sum ≤ z :=
        le_trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hu1 (by linarith) hlen) hS) h3'
      have hmul : M.mul_rn (.finite z hz) (.finite f hf) = roundRNVal M.rn M.rn_mem (z * f) := by
        rw [M.mul_rn_eq]; rfl
      rw [hmul] at hfin ⊢
      unfold roundRNVal at hfin ⊢
      split_ifs at hfin ⊢ with hbig hposz
      · rw [hlo] at hfin ⊢
        unfold fClampMin fMax at hfin ⊢
        dsimp only at hfin ⊢
        split_ifs with hle
        · exact ⟨hle, h4u.trans hzr⟩
        · exact ⟨le_refl ((2 : ℝ) ^ (-600 : ℤ)), h4u.trans (hzr.trans (le_of_lt (not_le.mp hle)))⟩
      · exact absurd hfin hinf
      · have hz0 : z * f = 0 :=
          le_antisymm (not_lt.mp hposz) (mul_nonneg h2' hf0.le)
        rw [hz0, hr0, abs_zero] at hbig
        exact absurd (le_trans (abs_nonneg _) hz.2) hbig

lemma enough {Q L lp : ℝ} (hQ : 0 ≤ Q) (h1 : (2 : ℝ) ^ (-600 : ℤ) ≤ lp)
    (h2 : (1 - u) ^ 4 * L ≤ lp) (h3 : cr * (1 - u) ^ 2 * Q - 4 * etaMin ≤ L) :
    41 * u ^ 2 * Q ≤ lp := by
  have hu0 : (0 : ℝ) < u := by unfold u; positivity
  have hu1 : 0 ≤ 1 - u := by unfold u; norm_num
  by_cases h : 41 * u ^ 2 * Q ≤ (2 : ℝ) ^ (-600 : ℤ)
  · exact h.trans h1
  have h' := not_le.mp h
  have h4 : 82 * u ^ 2 ≤ cr * (1 - u) ^ 2 * (1 - u) ^ 4 := by unfold cr u; norm_num
  have h5 : 4 * etaMin ≤ (2 : ℝ) ^ (-600 : ℤ) := by
    have e1 : 4 * etaMin = (2 : ℝ) ^ (-1072 : ℤ) := by
      have e2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
      unfold etaMin
      rw [e2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rfl
    rw [e1]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h6 : 0 ≤ etaMin := by unfold etaMin; positivity
  have h7 : (1 - u) ^ 4 ≤ 1 := pow_le_one₀ hu1 (by linarith)
  have h8 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hu1 4)
  have h9 := mul_le_mul_of_nonneg_right h4 hQ
  have h10 : (1 - u) ^ 4 * (4 * etaMin) ≤ 4 * etaMin :=
    mul_le_of_le_one_left (by linarith) h7
  have h11 : (1 - u) ^ 4 * (cr * (1 - u) ^ 2 * Q - 4 * etaMin) =
      cr * (1 - u) ^ 2 * (1 - u) ^ 4 * Q - (1 - u) ^ 4 * (4 * etaMin) := by ring
  have h12 : 82 * u ^ 2 * Q = 41 * u ^ 2 * Q + 41 * u ^ 2 * Q := by ring
  linarith

end NSOrbit.LapRnd147Aux3
