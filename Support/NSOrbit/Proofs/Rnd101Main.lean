import NSOrbit.Statements.Rnd2aA

namespace NSOrbit.Rnd101Main

open NSOrbit NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA

def NonnegD (d : Float64Val) : Prop :=
  match d with
  | .finite x _ => 0 ≤ x
  | .posInf => True
  | .nan => True
  | .negInf => False

lemma nonnegD_zero : NonnegD float64Zero := by
  simp [float64Zero, NonnegD]

lemma nonnegD_abs (d : Float64Val) : NonnegD d.abs := by
  cases d <;> simp [Float64Val.abs, NonnegD]

lemma roundRUVal_nonneg_ge (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) :
    NonnegD (roundRUVal M.ru M.ru_mem x) ∧
    ∀ v hv, roundRUVal M.ru M.ru_mem x = .finite v hv → x ≤ v := by
  unfold roundRUVal
  have hx_le : x ≤ M.ru x := M.ru_ge x
  have hru_nn : 0 ≤ M.ru x := le_trans hx hx_le
  have homega_nn : 0 ≤ omegaMax :=
    sub_nonneg.mpr (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1024))
  split_ifs with h1 h2
  · refine ⟨hru_nn, fun v hv heq => by cases heq; exact hx_le⟩
  · exact ⟨trivial, fun _ _ heq => by cases heq⟩
  · exfalso
    apply h1
    rw [abs_of_nonneg hru_nn]
    have homega_mem : IsFloat64Unbounded omegaMax := by
      unfold omegaMax
      refine ⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by norm_num, ?_⟩
      have h1024 : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rw [h1024]
      have h53 : (2 : ℝ) ^ (53 : ℤ) = ((2 : ℤ) ^ 53 : ℝ) := by norm_cast
      rw [h53]
      push_cast
      ring
    exact M.ru_least x omegaMax homega_mem (not_lt.mp h2)

lemma add_ru_nonneg (M : ArithModel) {a b : Float64Val}
    (ha : NonnegD a) (hb : NonnegD b) : NonnegD (M.add_ru a b) := by
  rw [M.add_ru_eq]
  cases a <;> cases b <;> simp [NonnegD, ieeeAdd] at ha hb ⊢
  exact (roundRUVal_nonneg_ge M (add_nonneg ha hb)).1

lemma add_ru_fin (M : ArithModel) {a b : Float64Val}
    (ha : NonnegD a) (hb : NonnegD b) (hfin : (M.add_ru a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ a.val + b.val ≤ (M.add_ru a b).val := by
  rw [M.add_ru_eq] at hfin ⊢
  cases ea : a <;> cases eb : b <;>
    simp [ea, eb, NonnegD, ieeeAdd, Float64Val.IsFin] at ha hb hfin ⊢
  have hge := (roundRUVal_nonneg_ge M (add_nonneg ha hb)).2
  cases er : roundRUVal M.ru M.ru_mem (_ + _) with
  | finite v hv => exact hge v hv er
  | posInf => simp [er] at hfin
  | negInf => simp [er] at hfin
  | nan => simp [er] at hfin

lemma mul_ru_nonneg (M : ArithModel) {a : Float64Val} {cv : ℝ} {hcv : IsFloat64 cv}
    (ha : NonnegD a) (hc_pos : 0 < cv) : NonnegD (M.mul_ru a (.finite cv hcv)) := by
  rw [M.mul_ru_eq]
  cases a <;> simp [NonnegD, ieeeMul] at ha ⊢
  · exact (roundRUVal_nonneg_ge M (mul_nonneg ha (le_of_lt hc_pos))).1
  · simp [ne_of_gt hc_pos, hc_pos]

lemma mul_ru_fin (M : ArithModel) {a : Float64Val} {cv : ℝ} {hcv : IsFloat64 cv}
    (ha : NonnegD a) (hc_pos : 0 < cv) (hfin : (M.mul_ru a (.finite cv hcv)).IsFin) :
    a.IsFin ∧ a.val * cv ≤ (M.mul_ru a (.finite cv hcv)).val := by
  rw [M.mul_ru_eq] at hfin ⊢
  cases ea : a <;> simp [ea, NonnegD, ieeeMul, Float64Val.IsFin, ne_of_gt hc_pos, hc_pos] at ha hfin ⊢
  have hge := (roundRUVal_nonneg_ge M (mul_nonneg ha (le_of_lt hc_pos))).2
  cases er : roundRUVal M.ru M.ru_mem (_ * cv) with
  | finite v hv => exact hge v hv er
  | posInf => simp [er] at hfin
  | negInf => simp [er] at hfin
  | nan => simp [er] at hfin

lemma fma_ru_sq_nonneg (M : ArithModel) {a sq : Float64Val}
    (ha : NonnegD a) (hsq : NonnegD sq) : NonnegD (M.fma_ru a a sq) := by
  rw [M.fma_ru_eq]
  cases a <;> cases sq <;> simp [NonnegD, ieeeFma, ieeeAdd, ieeeMul] at ha hsq ⊢
  exact (roundRUVal_nonneg_ge M (add_nonneg (mul_nonneg ha ha) hsq)).1

lemma fma_ru_sq_fin (M : ArithModel) {a sq : Float64Val}
    (ha : NonnegD a) (hsq : NonnegD sq) (hfin : (M.fma_ru a a sq).IsFin) :
    a.IsFin ∧ sq.IsFin ∧ a.val ^ 2 + sq.val ≤ (M.fma_ru a a sq).val := by
  rw [M.fma_ru_eq] at hfin ⊢
  cases ea : a <;> cases es : sq <;>
    simp [ea, es, NonnegD, ieeeFma, ieeeAdd, ieeeMul, Float64Val.IsFin] at ha hsq hfin ⊢
  rename_i av hav sqv hsqv
  have hge := (roundRUVal_nonneg_ge M (add_nonneg (mul_self_nonneg av) hsq)).2
  cases er : roundRUVal M.ru M.ru_mem (av * av + sqv) with
  | finite v hv =>
    have := hge v hv er
    simpa [pow_two, Float64Val.val] using this
  | posInf => simp [er] at hfin
  | negInf => simp [er] at hfin
  | nan => simp [er] at hfin

def loAbs (R : Row) (a : ℕ) : ℝ :=
  match R.lo with | none => 0 | some l => |(l a).val|

lemma rowSize_shift_bound (R : Row)
    (hsg : R.innerSign = 1 ∨ R.innerSign = -1)
    (hexp : ∀ p, R.innerExp = some p → ∀ k < R.inner, |p k| ≤ 1022)
    {a : ℕ} (ha : a < R.nVals) :
    (-1022 : ℤ) ≤ R.shift a ∧ R.shift a ≤ 1022 := by
  cases he : R.innerExp with
  | none =>
    simp [Row.shift, he]
  | some p =>
    have hparts_pos : 0 < nParts R.cx := by cases R.cx <;> decide
    have hk : a / nParts R.cx < R.inner := Nat.div_lt_of_lt_mul (by simpa [Row.nVals, mul_comm] using ha)
    have hp := hexp p he (a / nParts R.cx) hk
    simp only [Row.shift, he]
    rcases hsg with hs | hs <;> rw [hs] <;>
      exact ⟨by linarith [(abs_le.mp hp).1, (abs_le.mp hp).2],
             by linarith [(abs_le.mp hp).1, (abs_le.mp hp).2]⟩

lemma rowSize_nonneg (M : ArithModel) (R : Row)
    (hsg : R.innerSign = 1 ∨ R.innerSign = -1)
    (hexp : ∀ p, R.innerExp = some p → ∀ k < R.inner, |p k| ≤ 1022)
    {a : ℕ} (ha : a < R.nVals) :
    NonnegD (rowSize M R a) := by
  unfold rowSize
  have hs1 : NonnegD (match R.lo with | none => (R.hi a).abs | some l => M.add_ru (R.hi a).abs (l a).abs) := by
    cases R.lo with
    | none => exact nonnegD_abs _
    | some l => exact add_ru_nonneg M (nonnegD_abs _) (nonnegD_abs _)
  cases R.innerExp with
  | none => exact hs1
  | some p =>
    have hb := rowSize_shift_bound R hsg hexp ha
    rw [pow2i_eq (R.shift a) hb.1 (by omega)]
    exact mul_ru_nonneg M hs1 (zpow_pos (by norm_num : (0 : ℝ) < 2) _)

lemma rowSize_fin (M : ArithModel) (R : Row)
    (hsg : R.innerSign = 1 ∨ R.innerSign = -1)
    (hexp : ∀ p, R.innerExp = some p → ∀ k < R.inner, |p k| ≤ 1022)
    {a : ℕ} (ha : a < R.nVals) (hfin : (rowSize M R a).IsFin) :
    (R.hi a).IsFin ∧ (∀ l, R.lo = some l → (l a).IsFin) ∧
    (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a) ≤ (rowSize M R a).val ^ 2 := by
  have habs_fin : ∀ d : Float64Val, d.abs.IsFin → d.IsFin := by
    intro d hd; cases d <;> simp [Float64Val.abs, Float64Val.IsFin] at hd ⊢
  have habs_val : ∀ d : Float64Val, d.abs.val = |d.val| := by
    intro d; cases d <;> simp [Float64Val.abs, Float64Val.val]
  let size1 := match R.lo with | none => (R.hi a).abs | some l => M.add_ru (R.hi a).abs (l a).abs
  have hs1_nn : NonnegD size1 := by
    dsimp only [size1]
    cases R.lo with
    | none => exact nonnegD_abs _
    | some l => exact add_ru_nonneg M (nonnegD_abs _) (nonnegD_abs _)
  have hs1_fin_of : size1.IsFin →
      (R.hi a).IsFin ∧ (∀ l, R.lo = some l → (l a).IsFin) ∧
      |(R.hi a).val| + loAbs R a ≤ size1.val := by
    intro hs1f
    dsimp only [size1, loAbs] at hs1f ⊢
    cases hl : R.lo with
    | none =>
      simp only [hl] at hs1f ⊢
      refine ⟨habs_fin _ hs1f, ?_, ?_⟩
      · intro _ h; cases h
      · rw [habs_val]; linarith
    | some l =>
      simp only [hl] at hs1f ⊢
      have hadd := add_ru_fin M (nonnegD_abs (R.hi a)) (nonnegD_abs (l a)) hs1f
      refine ⟨habs_fin _ hadd.1, fun l' h => by cases h; exact habs_fin _ hadd.2.1, ?_⟩
      rw [habs_val, habs_val] at hadd
      exact hadd.2.2
  have hl_nn : 0 ≤ |(R.hi a).val| + loAbs R a := by
    have : 0 ≤ loAbs R a := by unfold loAbs; cases R.lo <;> positivity
    positivity
  unfold rowSize at hfin ⊢
  cases he : R.innerExp with
  | none =>
    simp only [he] at hfin ⊢
    obtain ⟨hh, hlo, hle⟩ := hs1_fin_of hfin
    have hshift0 : R.shift a = 0 := by simp [Row.shift, he]
    refine ⟨hh, hlo, ?_⟩
    rw [hshift0, zpow_zero, mul_one]
    exact pow_le_pow_left₀ hl_nn hle 2
  | some p =>
    have hb := rowSize_shift_bound R hsg hexp ha
    have hpow := pow2i_eq (R.shift a) hb.1 (by omega)
    have hpos : 0 < (2 : ℝ) ^ (R.shift a) := zpow_pos (by norm_num : (0 : ℝ) < 2) _
    simp only [he, hpow] at hfin ⊢
    have hmul := mul_ru_fin M hs1_nn hpos hfin
    obtain ⟨hh, hlo, hle⟩ := hs1_fin_of hmul.1
    refine ⟨hh, hlo, ?_⟩
    have hlin : (|(R.hi a).val| + loAbs R a) * (2 : ℝ) ^ (R.shift a) ≤
        (M.mul_ru size1 (.finite ((2 : ℝ) ^ R.shift a)
          (RoundingBallsAux.isFloat64_zpow (R.shift a) (by omega) (by omega)))).val :=
      le_trans (mul_le_mul_of_nonneg_right hle (le_of_lt hpos)) hmul.2
    have hsq := pow_le_pow_left₀ (mul_nonneg hl_nn (le_of_lt hpos)) hlin 2
    have h4 : ((2 : ℝ) ^ (R.shift a)) ^ 2 = (4 : ℝ) ^ (R.shift a) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      norm_num
    rw [mul_pow, h4] at hsq
    exact hsq

lemma foldSq_nonneg (M : ArithModel) (R : Row)
    (hsg : R.innerSign = 1 ∨ R.innerSign = -1)
    (hexp : ∀ p, R.innerExp = some p → ∀ k < R.inner, |p k| ≤ 1022) :
    ∀ (L : List ℕ) (init : Float64Val),
      NonnegD init → (∀ a ∈ L, a < R.nVals) →
      NonnegD (L.foldl (fun sq a => M.fma_ru (rowSize M R a) (rowSize M R a) sq) init)
  | [], init, hinit, _ => hinit
  | a :: rest, init, hinit, hmem => by
    apply foldSq_nonneg M R hsg hexp rest
    · exact fma_ru_sq_nonneg M
        (rowSize_nonneg M R hsg hexp (hmem a (by simp))) hinit
    · intro b hb; exact hmem b (by simp [hb])

lemma foldSq_fin (M : ArithModel) (R : Row)
    (hsg : R.innerSign = 1 ∨ R.innerSign = -1)
    (hexp : ∀ p, R.innerExp = some p → ∀ k < R.inner, |p k| ≤ 1022) :
    ∀ (L : List ℕ) (init : Float64Val),
      NonnegD init → (∀ a ∈ L, a < R.nVals) →
      (L.foldl (fun sq a => M.fma_ru (rowSize M R a) (rowSize M R a) sq) init).IsFin →
      init.IsFin ∧
      (∀ a ∈ L, (R.hi a).IsFin ∧ (∀ l, R.lo = some l → (l a).IsFin)) ∧
      init.val + (L.map (fun a => (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a))).sum ≤
        (L.foldl (fun sq a => M.fma_ru (rowSize M R a) (rowSize M R a) sq) init).val
  | [], init, _, _, hfin => ⟨hfin, fun _ h => (List.not_mem_nil h).elim, by simp⟩
  | a :: rest, init, hinit, hmem, hfin => by
    have ha_lt : a < R.nVals := hmem a (by simp)
    have hrest_lt : ∀ b ∈ rest, b < R.nVals := fun b hb => hmem b (by simp [hb])
    let next := M.fma_ru (rowSize M R a) (rowSize M R a) init
    have hnext_nn : NonnegD next :=
      fma_ru_sq_nonneg M (rowSize_nonneg M R hsg hexp ha_lt) hinit
    have ih := foldSq_fin M R hsg hexp rest next hnext_nn hrest_lt hfin
    have hstep := fma_ru_sq_fin M (rowSize_nonneg M R hsg hexp ha_lt) hinit ih.1
    have hsz := rowSize_fin M R hsg hexp ha_lt hstep.1
    refine ⟨hstep.2.1, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hbr
      · exact ⟨hsz.1, hsz.2.1⟩
      · exact ih.2.1 b hbr
    · simp only [List.map_cons, List.sum_cons, List.foldl_cons] at ih ⊢
      linarith [hsz.2.2, hstep.2.2, ih.2.2]

lemma rowSquareSum_nonneg (M : ArithModel) (R : Row)
    (hsg : R.innerSign = 1 ∨ R.innerSign = -1)
    (hexp : ∀ p, R.innerExp = some p → ∀ k < R.inner, |p k| ≤ 1022)
    (first step : ℕ) : NonnegD (rowSquareSum M R first step) := by
  unfold rowSquareSum
  apply foldSq_nonneg M R hsg hexp _ float64Zero nonnegD_zero
  intro a ha
  exact List.mem_range.mp (List.mem_filter.mp ha).1

lemma rowSquareSum_fin (M : ArithModel) (R : Row)
    (hsg : R.innerSign = 1 ∨ R.innerSign = -1)
    (hexp : ∀ p, R.innerExp = some p → ∀ k < R.inner, |p k| ≤ 1022)
    (first step : ℕ) (hfin : (rowSquareSum M R first step).IsFin) :
    (∀ a < R.nVals, a % step = first → (R.hi a).IsFin ∧ (∀ l, R.lo = some l → (l a).IsFin)) ∧
    ∑ a ∈ (Finset.range R.nVals).filter (fun a => a % step = first),
      (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a) ≤
      (rowSquareSum M R first step).val := by
  unfold rowSquareSum at hfin ⊢
  let L := (List.range R.nVals).filter (fun a => a % step = first)
  have hmem : ∀ a ∈ L, a < R.nVals := fun a ha => List.mem_range.mp (List.mem_filter.mp ha).1
  have hf := foldSq_fin M R hsg hexp L float64Zero nonnegD_zero hmem hfin
  refine ⟨?_, ?_⟩
  · intro a ha hmod
    exact hf.2.1 a (List.mem_filter.mpr ⟨List.mem_range.mpr ha, by simpa using hmod⟩)
  · have hnd : L.Nodup := (List.nodup_range).filter _
    have hto : L.toFinset = (Finset.range R.nVals).filter (fun a => a % step = first) := by
      ext a
      simp [L]
    have hsum : ∑ a ∈ (Finset.range R.nVals).filter (fun a => a % step = first),
        (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a) =
        (L.map (fun a => (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a))).sum := by
      rw [← hto, List.sum_toFinset _ hnd]
    rw [hsum]
    have h0 : float64Zero.val = 0 := by simp [float64Zero, Float64Val.val]
    linarith [hf.2.2]

lemma warpStep_nonneg (M : ArithModel) (stride : ℕ) {s : ℕ → Float64Val}
    (hs : ∀ k, NonnegD (s k)) : ∀ k, NonnegD (warpStep M stride s k) :=
  fun k => add_ru_nonneg M (hs k) (hs (k ^^^ stride))

lemma warpStep_range_fin (M : ArithModel) {s : ℕ → Float64Val}
    (hs : ∀ k, NonnegD (s k)) (r : ℕ) (hxor : ∀ k < 2 ^ r, k ^^^ 2 ^ r = k + 2 ^ r)
    (hfin : ∀ k < 2 ^ r, (warpStep M (2 ^ r) s k).IsFin) :
    (∀ k < 2 ^ (r + 1), (s k).IsFin) ∧
    ∑ k ∈ Finset.range (2 ^ (r + 1)), (s k).val ≤
      ∑ k ∈ Finset.range (2 ^ r), (warpStep M (2 ^ r) s k).val := by
  have hstep : ∀ k < 2 ^ r, (s k).IsFin ∧ (s (k + 2 ^ r)).IsFin ∧
      (s k).val + (s (k + 2 ^ r)).val ≤ (warpStep M (2 ^ r) s k).val := by
    intro k hk
    have h := add_ru_fin M (hs k) (hs (k ^^^ 2 ^ r)) (hfin k hk)
    rw [hxor k hk] at h
    exact ⟨h.1, h.2.1, by simpa [warpStep, hxor k hk] using h.2.2⟩
  refine ⟨?_, ?_⟩
  · intro k hk
    by_cases hlt : k < 2 ^ r
    · exact (hstep k hlt).1
    · have hk' : k - 2 ^ r < 2 ^ r := by rw [pow_succ] at hk; omega
      have heq : k - 2 ^ r + 2 ^ r = k := by omega
      rw [← heq]
      exact (hstep (k - 2 ^ r) hk').2.1
  · have hsplit : ∑ k ∈ Finset.range (2 ^ (r + 1)), (s k).val =
        ∑ k ∈ Finset.range (2 ^ r), ((s k).val + (s (k + 2 ^ r)).val) := by
      rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by ring, Finset.sum_range_add,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hsplit]
    apply Finset.sum_le_sum; intro k hk
    exact (hstep k (Finset.mem_range.mp hk)).2.2

lemma warpSumRU_nonneg (M : ArithModel) {s : ℕ → Float64Val}
    (hs : ∀ k, NonnegD (s k)) : ∀ k, NonnegD (warpSumRU M s k) := by
  unfold warpSumRU
  exact warpStep_nonneg M 1 (warpStep_nonneg M 2 (warpStep_nonneg M 4
    (warpStep_nonneg M 8 (warpStep_nonneg M 16 hs))))

lemma warpSumRU_fin (M : ArithModel) {s : ℕ → Float64Val}
    (hs : ∀ k, NonnegD (s k)) (hfin : (warpSumRU M s 0).IsFin) :
    (∀ k < 32, (s k).IsFin) ∧
    ∑ k ∈ Finset.range 32, (s k).val ≤ (warpSumRU M s 0).val := by
  have hs16 := warpStep_nonneg M 16 hs
  have hs8 := warpStep_nonneg M 8 hs16
  have hs4 := warpStep_nonneg M 4 hs8
  have hs2 := warpStep_nonneg M 2 hs4
  have h1 := warpStep_range_fin M hs2 0 (by decide) (fun k hk => by
    have : k = 0 := by omega
    subst this; exact hfin)
  have h2 := warpStep_range_fin M hs4 1 (by decide) (fun k hk => h1.1 k hk)
  have h3 := warpStep_range_fin M hs8 2 (by decide) (fun k hk => h2.1 k hk)
  have h4 := warpStep_range_fin M hs16 3 (by decide) (fun k hk => h3.1 k hk)
  have h5 := warpStep_range_fin M hs 4 (by decide) (fun k hk => h4.1 k hk)
  refine ⟨h5.1, ?_⟩
  have h0 : (warpStep M 1 (warpStep M 2 (warpStep M 4 (warpStep M 8 (warpStep M 16 s)))) 0).val =
      (warpSumRU M s 0).val := rfl
  norm_num at h1 h2 h3 h4 h5
  linarith [h5.2, h4.2, h3.2, h2.2, h1.2, h0]

lemma blockSumRU_nonneg (M : ArithModel) {s : ℕ → Float64Val}
    (hs : ∀ k, NonnegD (s k)) : NonnegD (blockSumRU M s) := by
  unfold blockSumRU
  apply warpSumRU_nonneg
  intro k
  split_ifs
  · exact warpSumRU_nonneg M (fun lane => hs (32 * k + lane)) 0
  · exact nonnegD_zero

lemma blockSumRU_fin (M : ArithModel) {s : ℕ → Float64Val}
    (hs : ∀ k, NonnegD (s k)) (hfin : (blockSumRU M s).IsFin) :
    (∀ t < 256, (s t).IsFin) ∧
    ∑ t ∈ Finset.range 256, (s t).val ≤ (blockSumRU M s).val := by
  unfold blockSumRU at hfin ⊢
  let perWarp : ℕ → Float64Val := fun w => warpSumRU M (fun lane => s (32 * w + lane)) 0
  let wArr : ℕ → Float64Val := fun k => if k < 8 then perWarp k else float64Zero
  have hw_nn : ∀ k, NonnegD (wArr k) := by
    intro k; dsimp only [wArr]; split_ifs
    · exact warpSumRU_nonneg M (fun lane => hs (32 * k + lane)) 0
    · exact nonnegD_zero
  have hw := warpSumRU_fin M hw_nn hfin
  have hpw : ∀ w < 8, (∀ lane < 32, (s (32 * w + lane)).IsFin) ∧
      ∑ lane ∈ Finset.range 32, (s (32 * w + lane)).val ≤ (perWarp w).val := by
    intro w hw8
    have hwf : (perWarp w).IsFin := by
      have := hw.1 w (by omega)
      simpa [wArr, hw8] using this
    exact warpSumRU_fin M (fun lane => hs (32 * w + lane)) hwf
  refine ⟨?_, ?_⟩
  · intro t ht
    have hdiv : t / 32 < 8 := by omega
    have hmod : t % 32 < 32 := Nat.mod_lt _ (by decide)
    have heq : 32 * (t / 32) + t % 32 = t := Nat.div_add_mod t 32
    rw [← heq]
    exact (hpw (t / 32) hdiv).1 (t % 32) hmod
  · have hsum_eq : ∑ t ∈ Finset.range 256, (s t).val =
        ∑ w ∈ Finset.range 8, ∑ lane ∈ Finset.range 32, (s (32 * w + lane)).val := by
      rw [← Finset.sum_product']
      apply Finset.sum_nbij (fun t => (t / 32, t % 32))
      · intro t ht
        have := Finset.mem_range.mp ht
        simp only [Finset.mem_product, Finset.mem_range]
        omega
      · intro t₁ _ t₂ _ heq
        have h1 := congr_arg Prod.fst heq
        have h2 := congr_arg Prod.snd heq
        dsimp at h1 h2
        omega
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨32 * p.1 + p.2, Finset.mem_range.mpr (by omega), ?_⟩
        ext <;> dsimp <;> omega
      · intro t _
        rw [Nat.div_add_mod]
    have hle1 : ∑ w ∈ Finset.range 8, ∑ lane ∈ Finset.range 32, (s (32 * w + lane)).val ≤
        ∑ w ∈ Finset.range 8, (wArr w).val := by
      apply Finset.sum_le_sum; intro w hw8
      have hwlt := Finset.mem_range.mp hw8
      simpa [wArr, hwlt] using (hpw w hwlt).2
    have hle2 : ∑ w ∈ Finset.range 8, (wArr w).val ≤ ∑ w ∈ Finset.range 32, (wArr w).val := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by decide : 8 ≤ 32))
      intro w _ _
      have := hw_nn w
      cases ew : wArr w <;> simp [ew, NonnegD, Float64Val.val] at this ⊢
      exact this
    linarith [hsum_eq, hle1, hle2, hw.2]

lemma sqrt_ru_fin_of_moderate {M : ArithModel} {Lb : ArithLibsV5}
    (hO : OutsideFactsV5 M Lb) {S : Float64Val} (hS : NonnegD S)
    (hmod : NormModerate M (Lb.sqrt_ru S)) :
    S.IsFin ∧ (Lb.sqrt_ru S).IsFin ∧ 0 ≤ (Lb.sqrt_ru S).val ∧ S.val ≤ (Lb.sqrt_ru S).val ^ 2 := by
  have hsq := hO.out1_card.1 S
  cases eS : S with
  | finite sv hsv =>
    simp only [eS, NonnegD] at hS
    rw [eS] at hsq
    dsimp only at hsq
    rw [if_pos hS] at hsq
    unfold NormModerate at hmod
    rw [eS, hsq] at hmod
    rw [hsq]
    cases er : roundRUVal M.ru M.ru_mem (Real.sqrt sv) with
    | finite nv hnv =>
      have hge := (roundRUVal_nonneg_ge M (Real.sqrt_nonneg sv)).2 nv hnv er
      have hnv_nn : 0 ≤ nv := le_trans (Real.sqrt_nonneg sv) hge
      have hsv_le : sv ≤ nv ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg sv) hge 2
        rwa [Real.sq_sqrt hS] at this
      exact ⟨by simp [Float64Val.IsFin], by simp [Float64Val.IsFin], hnv_nn, hsv_le⟩
    | posInf => rw [er] at hmod; cases lit M ((10 : ℝ) ^ (105 : ℕ)) <;> simp [fLt] at hmod
    | negInf =>
      have := (roundRUVal_nonneg_ge M (Real.sqrt_nonneg sv)).1
      simp [er, NonnegD] at this
    | nan => rw [er] at hmod; cases lit M ((10 : ℝ) ^ (105 : ℕ)) <;> simp [fLt] at hmod
  | posInf =>
    unfold NormModerate at hmod
    rw [eS] at hsq hmod
    dsimp only at hsq
    rw [hsq] at hmod
    cases lit M ((10 : ℝ) ^ (105 : ℕ)) <;> simp [fLt] at hmod
  | negInf => simp [eS, NonnegD] at hS
  | nan =>
    unfold NormModerate at hmod
    rw [eS] at hsq hmod
    dsimp only at hsq
    rw [hsq] at hmod
    cases lit M ((10 : ℝ) ^ (105 : ℕ)) <;> simp [fLt] at hmod

end NSOrbit.Rnd101Main

namespace NSOrbit

open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.Rnd101Main

theorem rnd_101 : RND_101 := by
  intro M Lb R hO hsg hexp norm hmod
  have hcombine : ∀ (step : ℕ) (hstep : 0 < step),
      (∀ k < step, (rowSquareSum M R k step).IsFin) →
      (∀ a < R.nVals, (R.hi a).IsFin ∧ (∀ l, R.lo = some l → (l a).IsFin)) ∧
      ∑ a ∈ Finset.range R.nVals,
        (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a) ≤
        ∑ k ∈ Finset.range step, (rowSquareSum M R k step).val := by
    intro step hstep hfin
    refine ⟨?_, ?_⟩
    · intro a ha
      exact (rowSquareSum_fin M R hsg hexp (a % step) step (hfin (a % step) (Nat.mod_lt a hstep))).1 a ha rfl
    · have hfib : ∑ a ∈ Finset.range R.nVals,
          (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a) =
          ∑ k ∈ Finset.range step,
            ∑ a ∈ (Finset.range R.nVals).filter (fun a => a % step = k),
              (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (fun a _ => Finset.mem_range.mpr (Nat.mod_lt a hstep)) _
      rw [hfib]
      apply Finset.sum_le_sum; intro k hk
      exact (rowSquareSum_fin M R hsg hexp k step (hfin k (Finset.mem_range.mp hk))).2
  dsimp only [norm] at hmod ⊢
  unfold rowNorm at hmod ⊢
  by_cases hle : R.nVals ≤ 2048
  · simp only [hle, ↓reduceIte] at hmod ⊢
    have hs_nn : ∀ lane, NonnegD (rowSquareSum M R lane 32) :=
      fun lane => rowSquareSum_nonneg M R hsg hexp lane 32
    have hS_nn := warpSumRU_nonneg M hs_nn 0
    have hsq := sqrt_ru_fin_of_moderate hO hS_nn hmod
    have hw := warpSumRU_fin M hs_nn hsq.1
    have hc := hcombine 32 (by decide) hw.1
    refine ⟨hsq.2.1, hsq.2.2.1, hc.1, ?_⟩
    calc ∑ a ∈ Finset.range R.nVals,
            (|(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 *
              (4 : ℝ) ^ (R.shift a)
        = ∑ a ∈ Finset.range R.nVals, (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a) := rfl
      _ ≤ ∑ k ∈ Finset.range 32, (rowSquareSum M R k 32).val := hc.2
      _ ≤ (warpSumRU M (fun lane => rowSquareSum M R lane 32) 0).val := hw.2
      _ ≤ (Lb.sqrt_ru (warpSumRU M (fun lane => rowSquareSum M R lane 32) 0)).val ^ 2 := hsq.2.2.2
  · simp only [hle, ↓reduceIte] at hmod ⊢
    have hs_nn : ∀ t, NonnegD (rowSquareSum M R t 256) :=
      fun t => rowSquareSum_nonneg M R hsg hexp t 256
    have hS_nn := blockSumRU_nonneg M hs_nn
    have hsq := sqrt_ru_fin_of_moderate hO hS_nn hmod
    have hb := blockSumRU_fin M hs_nn hsq.1
    have hc := hcombine 256 (by decide) hb.1
    refine ⟨hsq.2.1, hsq.2.2.1, hc.1, ?_⟩
    calc ∑ a ∈ Finset.range R.nVals,
            (|(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 *
              (4 : ℝ) ^ (R.shift a)
        = ∑ a ∈ Finset.range R.nVals, (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a) := rfl
      _ ≤ ∑ k ∈ Finset.range 256, (rowSquareSum M R k 256).val := hc.2
      _ ≤ (blockSumRU M (fun t => rowSquareSum M R t 256)).val := hb.2
      _ ≤ (Lb.sqrt_ru (blockSumRU M (fun t => rowSquareSum M R t 256))).val ^ 2 := hsq.2.2.2

end NSOrbit
