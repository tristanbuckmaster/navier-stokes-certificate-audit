import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd100Main
import NSOrbit.Proofs.Rnd101Main

open scoped BigOperators Classical
open NSOrbit NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.Rnd101Main

namespace NSOrbit.Rnd102Main

private lemma isFloat64_zpow_pos {e : ℤ} (h1 : (-1074 : ℤ) ≤ e) (h2 : e ≤ 1023) :
    f64 ((2 : ℝ) ^ e) = .finite ((2 : ℝ) ^ e) (RoundingBallsAux.isFloat64_zpow e h1 h2) :=
  dif_pos _

lemma shift_bound_500 (R : Row)
    (hsg : R.innerSign = 1 ∨ R.innerSign = -1)
    (hexp : match R.innerExp with | none => True | some p => ∀ k < R.inner, |p k| ≤ 500)
    {a : ℕ} (ha : a < R.nVals) :
    (-500 : ℤ) ≤ R.shift a ∧ R.shift a ≤ 500 := by
  cases he : R.innerExp with
  | none => simp [Row.shift, he]
  | some p =>
    rw [he] at hexp
    have hparts_pos : 0 < nParts R.cx := by cases R.cx <;> decide
    have hk : a / nParts R.cx < R.inner :=
      Nat.div_lt_of_lt_mul (by simpa [Row.nVals, mul_comm] using ha)
    have hp := hexp (a / nParts R.cx) hk
    simp only [Row.shift, he]
    rcases hsg with hs | hs <;> rw [hs] <;>
      exact ⟨by linarith [(abs_le.mp hp).1, (abs_le.mp hp).2],
             by linarith [(abs_le.mp hp).1, (abs_le.mp hp).2]⟩

private lemma foldRest_nonneg (M : ArithModel) (R : Row) (s : ℤ) (L : List ℕ)
    (init : Float64Val) (hinit : NonnegD init) :
    NonnegD (L.foldl (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) init) := by
  induction L generalizing init with
  | nil => exact hinit
  | cons a L ih =>
    simp only [List.foldl_cons]
    have ha : NonnegD (rowRestEntry M R s a) :=
      add_ru_nonneg M (nonnegD_abs _) (nonnegD_abs _)
    exact ih _ (fma_ru_sq_nonneg M ha hinit)

private lemma foldRest_fin (M : ArithModel) (R : Row) (s : ℤ) (L : List ℕ)
    (init : Float64Val) (hinit : NonnegD init)
    (hfin : (L.foldl (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) init).IsFin) :
    init.IsFin ∧
    (∀ a ∈ L, (rowRestEntry M R s a).IsFin) ∧
    init.val + (L.map (fun a => (rowRestEntry M R s a).val ^ 2)).sum ≤
      (L.foldl (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) init).val := by
  induction L generalizing init with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero] at hfin ⊢
    exact ⟨hfin, by simp, le_rfl⟩
  | cons a L ih =>
    simp only [List.foldl_cons] at hfin ⊢
    have ha_nn : NonnegD (rowRestEntry M R s a) :=
      add_ru_nonneg M (nonnegD_abs _) (nonnegD_abs _)
    have ih' := ih _ (fma_ru_sq_nonneg M ha_nn hinit) hfin
    have hstep := fma_ru_sq_fin M ha_nn hinit ih'.1
    refine ⟨hstep.2.1, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hbr
      · exact hstep.1
      · exact ih'.2.1 b hbr
    · simp only [List.map_cons, List.sum_cons]
      linarith [hstep.2.2, ih'.2.2]

lemma foldAdd_nonneg (M : ArithModel) (f : ℕ → Float64Val) (hf : ∀ k, NonnegD (f k))
    (L : List ℕ) (init : Float64Val) (hinit : NonnegD init) :
    NonnegD (L.foldl (fun acc k => M.add_ru acc (f k)) init) := by
  induction L generalizing init with
  | nil => exact hinit
  | cons k L ih =>
    exact ih _ (add_ru_nonneg M hinit (hf k))

private lemma foldAdd_fin (M : ArithModel) (f : ℕ → Float64Val) (hf : ∀ k, NonnegD (f k))
    (L : List ℕ) (init : Float64Val) (hinit : NonnegD init)
    (hfin : (L.foldl (fun acc k => M.add_ru acc (f k)) init).IsFin) :
    init.IsFin ∧ (∀ k ∈ L, (f k).IsFin) ∧
    init.val + (L.map (fun k => (f k).val)).sum ≤
      (L.foldl (fun acc k => M.add_ru acc (f k)) init).val := by
  induction L generalizing init with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero] at hfin ⊢
    exact ⟨hfin, by simp, le_rfl⟩
  | cons k L ih =>
    simp only [List.foldl_cons] at hfin ⊢
    have ih' := ih _ (add_ru_nonneg M hinit (hf k)) hfin
    have hstep := add_ru_fin M hinit (hf k) ih'.1
    refine ⟨hstep.1, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hjr
      · exact hstep.2.1
      · exact ih'.2.1 j hjr
    · simp only [List.map_cons, List.sum_cons]
      linarith [hstep.2.2, ih'.2.2]

lemma rowPartial_nonneg (M : ArithModel) (R : Row) (s : ℤ) (blk : ℕ) :
    NonnegD (rowPartial M R s blk) := by
  unfold rowPartial
  apply warpSumRU_nonneg
  intro lane
  exact foldRest_nonneg M R s _ float64Zero nonnegD_zero

private def partialList (R : Row) (blk lane : ℕ) : List ℕ :=
  (((List.range 4).flatMap fun seg => (List.range 4).flatMap fun e =>
    (List.range (nParts R.cx)).map fun c =>
      (((blk * 4 + seg) * 32 + lane) * 4 + e) * nParts R.cx + c).filter fun a => a < R.nVals)

private lemma slot_encode_inj {p : ℕ} (hp : 0 < p)
    {blk1 seg1 lane1 e1 c1 blk2 seg2 lane2 e2 c2 : ℕ}
    (hs1 : seg1 < 4) (hl1 : lane1 < 32) (he1 : e1 < 4) (hc1 : c1 < p)
    (hs2 : seg2 < 4) (hl2 : lane2 < 32) (he2 : e2 < 4) (hc2 : c2 < p)
    (h : (((blk1 * 4 + seg1) * 32 + lane1) * 4 + e1) * p + c1 =
         (((blk2 * 4 + seg2) * 32 + lane2) * 4 + e2) * p + c2) :
    blk1 = blk2 ∧ seg1 = seg2 ∧ lane1 = lane2 ∧ e1 = e2 ∧ c1 = c2 := by
  have hc : c1 = c2 := by
    have := congrArg (· % p) h
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] using this
  have hdiv : ((blk1 * 4 + seg1) * 32 + lane1) * 4 + e1 =
              ((blk2 * 4 + seg2) * 32 + lane2) * 4 + e2 := by
    have := congrArg (· / p) h
    rw [mul_comm _ p, Nat.mul_add_div hp, Nat.div_eq_of_lt hc1, add_zero,
        mul_comm _ p, Nat.mul_add_div hp, Nat.div_eq_of_lt hc2, add_zero] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, hc⟩ <;> omega

private lemma partialList_mem_iff (R : Row) (blk lane a : ℕ) :
    a ∈ partialList R blk lane ↔
      a < R.nVals ∧ ∃ seg < 4, ∃ e < 4, ∃ c < nParts R.cx,
        a = (((blk * 4 + seg) * 32 + lane) * 4 + e) * nParts R.cx + c := by
  simp only [partialList, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    decide_eq_true_eq]
  exact ⟨fun ⟨⟨seg, hs, e, he, c, hc, heq⟩, ha⟩ => ⟨ha, seg, hs, e, he, c, hc, heq.symm⟩,
         fun ⟨ha, seg, hs, e, he, c, hc, heq⟩ => ⟨⟨seg, hs, e, he, c, hc, heq.symm⟩, ha⟩⟩

private lemma partialList_nodup (R : Row) (blk lane : ℕ) (hlane : lane < 32) :
    (partialList R blk lane).Nodup := by
  have hp : 0 < nParts R.cx := by cases R.cx <;> decide
  refine List.Nodup.filter _ ?_
  rw [List.nodup_flatMap]
  refine ⟨fun seg hs => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun e he => ?_, ?_⟩
    · refine List.Nodup.map ?_ List.nodup_range
      intro c1 c2 heq; dsimp only at heq; omega
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro e1 e2 he1 he2 hne a ha1 ha2
      simp only [List.mem_map, List.mem_range] at ha1 ha2
      obtain ⟨c1, hc1, rfl⟩ := ha1
      obtain ⟨c2, hc2, hEq⟩ := ha2
      have := slot_encode_inj hp (List.mem_range.mp hs) hlane (List.mem_range.mp he1) hc1
        (List.mem_range.mp hs) hlane (List.mem_range.mp he2) hc2 hEq.symm
      exact hne this.2.2.2.1
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro s1 s2 hs1 hs2 hne a ha1 ha2
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ha1 ha2
    obtain ⟨e1, he1, c1, hc1, rfl⟩ := ha1
    obtain ⟨e2, he2, c2, hc2, hEq⟩ := ha2
    have := slot_encode_inj hp (List.mem_range.mp hs1) hlane he1 hc1
      (List.mem_range.mp hs2) hlane he2 hc2 hEq.symm
    exact hne this.2.1

private lemma partialList_disjoint (R : Row) {blk1 lane1 blk2 lane2 : ℕ}
    (hl1 : lane1 < 32) (hl2 : lane2 < 32) (hne : (blk1, lane1) ≠ (blk2, lane2)) :
    Disjoint (partialList R blk1 lane1).toFinset (partialList R blk2 lane2).toFinset := by
  have hp : 0 < nParts R.cx := by cases R.cx <;> decide
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  rw [List.mem_toFinset, partialList_mem_iff] at ha1 ha2
  obtain ⟨_, s1, hs1, e1, he1, c1, hc1, h1⟩ := ha1
  obtain ⟨_, s2, hs2, e2, he2, c2, hc2, h2⟩ := ha2
  have hinj := slot_encode_inj hp hs1 hl1 he1 hc1 hs2 hl2 he2 hc2 (h1.symm.trans h2)
  exact hne (Prod.ext hinj.1 hinj.2.2.1)

private lemma partialList_cover (R : Row) {a : ℕ} (ha : a < R.nVals) :
    let K := ceilDiv (padded128 R.inner) 512
    ∃ blk ∈ Finset.range K, ∃ lane ∈ Finset.range 32, a ∈ (partialList R blk lane).toFinset := by
  intro K
  have hp : 0 < nParts R.cx := by cases R.cx <;> decide
  have hinner_le_pad : R.inner ≤ padded128 R.inner := by
    unfold padded128 ceilDiv
    have := Nat.div_add_mod (R.inner + 128 - 1) 128
    have := Nat.mod_lt (R.inner + 128 - 1) (by decide : 0 < 128)
    omega
  have hpad_le_K : padded128 R.inner ≤ K * 512 := by
    change padded128 R.inner ≤ ceilDiv (padded128 R.inner) 512 * 512
    unfold ceilDiv
    have := Nat.div_add_mod (padded128 R.inner + 512 - 1) 512
    have := Nat.mod_lt (padded128 R.inner + 512 - 1) (by decide : 0 < 512)
    omega
  let p := nParts R.cx
  let c := a % p
  let i := a / p
  let e := i % 4
  let q1 := i / 4
  let lane := q1 % 32
  let q2 := q1 / 32
  let seg := q2 % 4
  let blk := q2 / 4
  have hi : i < R.inner := Nat.div_lt_of_lt_mul (by simpa [Row.nVals, mul_comm] using ha)
  have hblk : blk < K := by omega
  have hlane : lane < 32 := by omega
  have hseg : seg < 4 := by omega
  have he : e < 4 := by omega
  have hc : c < p := Nat.mod_lt a hp
  have haeq : a = (((blk * 4 + seg) * 32 + lane) * 4 + e) * p + c := by
    have hq2 : blk * 4 + seg = q2 := by omega
    have hq1 : q2 * 32 + lane = q1 := by omega
    have hi_eq : q1 * 4 + e = i := by omega
    rw [hq2, hq1, hi_eq]
    have hdiv : p * i + c = a := Nat.div_add_mod a p
    rw [mul_comm] at hdiv; exact hdiv.symm
  refine ⟨blk, Finset.mem_range.mpr hblk, lane, Finset.mem_range.mpr hlane, ?_⟩
  rw [List.mem_toFinset, partialList_mem_iff]
  exact ⟨ha, seg, hseg, e, he, c, hc, haeq⟩

lemma sqrt_ru_nonneg (M : ArithModel) (Lb : ArithLibsV5) (hOF : OutsideFactsV5 M Lb)
    {x : Float64Val} (hx : NonnegD x) : NonnegD (Lb.sqrt_ru x) := by
  rw [hOF.out1_card.1]
  cases ex : x with
  | finite v hv =>
    rw [ex] at hx; dsimp only [NonnegD] at hx ⊢
    rw [if_pos hx]; exact (roundRUVal_nonneg_ge M (Real.sqrt_nonneg v)).1
  | posInf => exact trivial
  | negInf => rw [ex] at hx; exact hx.elim
  | nan => exact trivial

lemma f500_nonneg_val (c : Prop) [Decidable c] :
    NonnegD (if c then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero) ∧
    0 ≤ (if c then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero).val := by
  by_cases hc : c
  · rw [if_pos hc, isFloat64_zpow_pos (by norm_num) (by norm_num)]
    exact ⟨zpow_nonneg (by norm_num) (-500), zpow_nonneg (by norm_num) (-500)⟩
  · rw [if_neg hc]; exact ⟨nonnegD_zero, by simp [float64Zero, Float64Val.val]⟩

private lemma rowRho_S_bound (M : ArithModel) (Lb : ArithLibsV5) (R : Row) (s : ℤ)
    (norm : Float64Val) (hOF : OutsideFactsV5 M Lb)
    (hfin : (rowRho M Lb R s norm).IsFin) :
    let K := ceilDiv (padded128 R.inner) 512
    let S := (List.range K).foldl (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero
    S.IsFin ∧ 0 ≤ S.val ∧ S.val ≤ (rowRho M Lb R s norm).val ^ 2 := by
  intro K S
  have hS_nn : NonnegD S := foldAdd_nonneg M (rowPartial M R s) (rowPartial_nonneg M R s) _ _ nonnegD_zero
  change (if fLt float64Zero S ∨ fLt float64Zero norm then
      M.add_ru (Lb.sqrt_ru S) (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero)
    else S).IsFin at hfin
  change S.IsFin ∧ 0 ≤ S.val ∧
    S.val ≤ (if fLt float64Zero S ∨ fLt float64Zero norm then
      M.add_ru (Lb.sqrt_ru S) (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero)
    else S).val ^ 2
  by_cases hcond : fLt float64Zero S ∨ fLt float64Zero norm
  · rw [if_pos hcond] at hfin ⊢
    have hf500 := f500_nonneg_val (fLt float64Zero S)
    have hsqrt_nn : NonnegD (Lb.sqrt_ru S) := sqrt_ru_nonneg M Lb hOF hS_nn
    have hadd := add_ru_fin M hsqrt_nn hf500.1 hfin
    cases eS : S with
    | finite v hv =>
      rw [eS] at hS_nn
      dsimp only [NonnegD] at hS_nn
      have hsq_eq : Lb.sqrt_ru S = roundRUVal M.ru M.ru_mem (Real.sqrt v) := by
        rw [hOF.out1_card.1, eS]; dsimp only; rw [if_pos hS_nn]
      have hsqf : (roundRUVal M.ru M.ru_mem (Real.sqrt v)).IsFin := hsq_eq ▸ hadd.1
      cases er : roundRUVal M.ru M.ru_mem (Real.sqrt v) with
      | finite rv hrv =>
        have hge := (roundRUVal_nonneg_ge M (Real.sqrt_nonneg v)).2 rv hrv er
        have hrv_le : Real.sqrt v ≤ (M.add_ru (Lb.sqrt_ru S)
            (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero)).val := by
          have : (Lb.sqrt_ru S).val = rv := by rw [hsq_eq, er]; rfl
          linarith [hadd.2.2, hge, hf500.2]
        have hv_le : v ≤ (M.add_ru (Lb.sqrt_ru S)
            (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero)).val ^ 2 := by
          calc v = (Real.sqrt v) ^ 2 := (Real.sq_sqrt hS_nn).symm
            _ ≤ _ ^ 2 := by nlinarith [Real.sqrt_nonneg v, hrv_le]
        rw [eS] at hv_le
        exact ⟨trivial, hS_nn, hv_le⟩
      | posInf => rw [er] at hsqf; simp [Float64Val.IsFin] at hsqf
      | negInf => rw [er] at hsqf; simp [Float64Val.IsFin] at hsqf
      | nan => rw [er] at hsqf; simp [Float64Val.IsFin] at hsqf
    | posInf =>
      have := hadd.1; rw [hOF.out1_card.1, eS] at this; simp [Float64Val.IsFin] at this
    | negInf => rw [eS] at hS_nn; exact hS_nn.elim
    | nan =>
      have := hadd.1; rw [hOF.out1_card.1, eS] at this; simp [Float64Val.IsFin] at this
  · rw [if_neg hcond] at hfin ⊢
    push Not at hcond
    cases eS : S with
    | finite v hv =>
      rw [eS] at hS_nn
      dsimp only [NonnegD] at hS_nn
      have hnv : ¬ (0 < v) := by simpa [eS, float64Zero, fLt] using hcond.1
      have hv0 : v = 0 := le_antisymm (not_lt.mp hnv) hS_nn
      refine ⟨trivial, ?_, ?_⟩ <;> simp [Float64Val.val, hv0]
    | posInf => exfalso; exact hcond.1 (by simp [eS, float64Zero, fLt])
    | negInf => rw [eS] at hS_nn; exact hS_nn.elim
    | nan => rw [eS] at hfin; simp [Float64Val.IsFin] at hfin

lemma rowRho_zero_S_zero (M : ArithModel) (Lb : ArithLibsV5) (R : Row) (s : ℤ)
    (norm : Float64Val) (hOF : OutsideFactsV5 M Lb)
    (hfin : (rowRho M Lb R s norm).IsFin) (hzero : (rowRho M Lb R s norm).val = 0) :
    let K := ceilDiv (padded128 R.inner) 512
    let S := (List.range K).foldl (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero
    S.IsFin ∧ S.val = 0 := by
  intro K S
  have hS := rowRho_S_bound M Lb R s norm hOF hfin
  refine ⟨hS.1, ?_⟩
  rw [hzero] at hS
  linarith [hS.2.1, hS.2.2]

lemma sum_restEntry_sq_le_rho_sq (M : ArithModel) (Lb : ArithLibsV5) (R : Row) (s : ℤ)
    (norm : Float64Val) (hOF : OutsideFactsV5 M Lb)
    (hfin : (rowRho M Lb R s norm).IsFin) :
    (∀ a < R.nVals, (rowRestEntry M R s a).IsFin) ∧
    (∑ a ∈ Finset.range R.nVals, (rowRestEntry M R s a).val ^ 2) ≤ (rowRho M Lb R s norm).val ^ 2 := by
  let K := ceilDiv (padded128 R.inner) 512
  let S := (List.range K).foldl (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero
  have hS := rowRho_S_bound M Lb R s norm hOF hfin
  have hfa := foldAdd_fin M (rowPartial M R s) (rowPartial_nonneg M R s) (List.range K)
    float64Zero nonnegD_zero hS.1
  have hpart : ∀ blk < K, ∀ lane < 32,
      (∀ a ∈ partialList R blk lane, (rowRestEntry M R s a).IsFin) ∧
      (∑ a ∈ (partialList R blk lane).toFinset, (rowRestEntry M R s a).val ^ 2) ≤
        ((partialList R blk lane).foldl
          (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) float64Zero).val := by
    intro blk hblk lane hlane
    have hpf : (rowPartial M R s blk).IsFin := hfa.2.1 blk (List.mem_range.mpr hblk)
    have hwf := warpSumRU_fin M (fun l => foldRest_nonneg M R s (partialList R blk l) float64Zero nonnegD_zero) hpf
    have hfr := foldRest_fin M R s (partialList R blk lane) float64Zero nonnegD_zero (hwf.1 lane hlane)
    refine ⟨hfr.2.1, ?_⟩
    have hnd := partialList_nodup R blk lane hlane
    rw [List.sum_toFinset _ hnd]
    have h0 : float64Zero.val = 0 := by simp [float64Zero, Float64Val.val]
    linarith [hfr.2.2]
  have hsum_blk : ∀ blk < K,
      (∑ lane ∈ Finset.range 32,
        ∑ a ∈ (partialList R blk lane).toFinset, (rowRestEntry M R s a).val ^ 2) ≤
      (rowPartial M R s blk).val := by
    intro blk hblk
    have hpf : (rowPartial M R s blk).IsFin := hfa.2.1 blk (List.mem_range.mpr hblk)
    have hwf := warpSumRU_fin M (fun l => foldRest_nonneg M R s (partialList R blk l) float64Zero nonnegD_zero) hpf
    calc ∑ lane ∈ Finset.range 32,
            ∑ a ∈ (partialList R blk lane).toFinset, (rowRestEntry M R s a).val ^ 2
        ≤ ∑ lane ∈ Finset.range 32,
            ((partialList R blk lane).foldl
              (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) float64Zero).val :=
          Finset.sum_le_sum fun lane hl => (hpart blk hblk lane (Finset.mem_range.mp hl)).2
      _ ≤ (rowPartial M R s blk).val := hwf.2
  have hunion : Finset.range R.nVals =
      (Finset.range K ×ˢ Finset.range 32).biUnion (fun p => (partialList R p.1 p.2).toFinset) := by
    ext a; constructor
    · intro ha
      obtain ⟨blk, hblk, lane, hlane, hmem⟩ := partialList_cover R (Finset.mem_range.mp ha)
      exact Finset.mem_biUnion.mpr ⟨(blk, lane), Finset.mem_product.mpr ⟨hblk, hlane⟩, hmem⟩
    · intro ha
      obtain ⟨⟨blk, lane⟩, _, hmem⟩ := Finset.mem_biUnion.mp ha
      rw [List.mem_toFinset, partialList_mem_iff] at hmem
      exact Finset.mem_range.mpr hmem.1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K ×ˢ Finset.range 32) : Set (ℕ × ℕ))
      (fun p => (partialList R p.1 p.2).toFinset) := by
    intro p1 hp1 p2 hp2 hne
    have hl1 : p1.2 < 32 := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
    have hl2 : p2.2 < 32 := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
    exact partialList_disjoint R hl1 hl2 hne
  refine ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨blk, hblk, lane, hlane, hmem⟩ := partialList_cover R ha
    exact (hpart blk (Finset.mem_range.mp hblk) lane (Finset.mem_range.mp hlane)).1 a
      (List.mem_toFinset.mp hmem)
  · calc ∑ a ∈ Finset.range R.nVals, (rowRestEntry M R s a).val ^ 2
        = ∑ p ∈ Finset.range K ×ˢ Finset.range 32,
            ∑ a ∈ (partialList R p.1 p.2).toFinset, (rowRestEntry M R s a).val ^ 2 := by
            rw [hunion, Finset.sum_biUnion hdisj]
      _ = ∑ blk ∈ Finset.range K, ∑ lane ∈ Finset.range 32,
            ∑ a ∈ (partialList R blk lane).toFinset, (rowRestEntry M R s a).val ^ 2 :=
            Finset.sum_product _ _ _
      _ ≤ ∑ blk ∈ Finset.range K, (rowPartial M R s blk).val :=
            Finset.sum_le_sum fun blk hblk => hsum_blk blk (Finset.mem_range.mp hblk)
      _ ≤ S.val := by
            have hsum_eq : ∑ blk ∈ Finset.range K, (rowPartial M R s blk).val =
                ((List.range K).map (fun blk => (rowPartial M R s blk).val)).sum := by
              rw [← List.sum_toFinset _ List.nodup_range]
              congr 1; ext k; simp
            rw [hsum_eq]
            have h0 : float64Zero.val = 0 := by simp [float64Zero, Float64Val.val]
            linarith [hfa.2.2]
      _ ≤ (rowRho M Lb R s norm).val ^ 2 := hS.2.2

lemma sum_restEntry_sq_le_S (M : ArithModel) (Lb : ArithLibsV5) (R : Row) (s : ℤ)
    (norm : Float64Val) (hOF : OutsideFactsV5 M Lb)
    (hfin : (rowRho M Lb R s norm).IsFin) :
    (∑ a ∈ Finset.range R.nVals, (rowRestEntry M R s a).val ^ 2) ≤
      ((List.range (ceilDiv (padded128 R.inner) 512)).foldl
        (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero).val := by
  let K := ceilDiv (padded128 R.inner) 512
  let S := (List.range K).foldl (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero
  have hS := rowRho_S_bound M Lb R s norm hOF hfin
  have hfa := foldAdd_fin M (rowPartial M R s) (rowPartial_nonneg M R s) (List.range K)
    float64Zero nonnegD_zero hS.1
  have hsum_blk : ∀ blk < K,
      (∑ lane ∈ Finset.range 32,
        ∑ a ∈ (partialList R blk lane).toFinset, (rowRestEntry M R s a).val ^ 2) ≤
      (rowPartial M R s blk).val := by
    intro blk hblk
    have hpf : (rowPartial M R s blk).IsFin := hfa.2.1 blk (List.mem_range.mpr hblk)
    have hwf := warpSumRU_fin M (fun l => foldRest_nonneg M R s (partialList R blk l) float64Zero nonnegD_zero) hpf
    calc ∑ lane ∈ Finset.range 32,
            ∑ a ∈ (partialList R blk lane).toFinset, (rowRestEntry M R s a).val ^ 2
        ≤ ∑ lane ∈ Finset.range 32,
            ((partialList R blk lane).foldl
              (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) float64Zero).val := by
          apply Finset.sum_le_sum; intro lane hl
          have hfr := foldRest_fin M R s (partialList R blk lane) float64Zero nonnegD_zero
            (hwf.1 lane (Finset.mem_range.mp hl))
          rw [List.sum_toFinset _ (partialList_nodup R blk lane (Finset.mem_range.mp hl))]
          have h0 : float64Zero.val = 0 := by simp [float64Zero, Float64Val.val]
          linarith [hfr.2.2]
      _ ≤ (rowPartial M R s blk).val := hwf.2
  have hunion : Finset.range R.nVals =
      (Finset.range K ×ˢ Finset.range 32).biUnion (fun p => (partialList R p.1 p.2).toFinset) := by
    ext a; constructor
    · intro ha
      obtain ⟨blk, hblk, lane, hlane, hmem⟩ := partialList_cover R (Finset.mem_range.mp ha)
      exact Finset.mem_biUnion.mpr ⟨(blk, lane), Finset.mem_product.mpr ⟨hblk, hlane⟩, hmem⟩
    · intro ha
      obtain ⟨⟨blk, lane⟩, _, hmem⟩ := Finset.mem_biUnion.mp ha
      rw [List.mem_toFinset, partialList_mem_iff] at hmem
      exact Finset.mem_range.mpr hmem.1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K ×ˢ Finset.range 32) : Set (ℕ × ℕ))
      (fun p => (partialList R p.1 p.2).toFinset) := by
    intro p1 hp1 p2 hp2 hne
    exact partialList_disjoint R (Finset.mem_range.mp (Finset.mem_product.mp hp1).2)
      (Finset.mem_range.mp (Finset.mem_product.mp hp2).2) hne
  calc ∑ a ∈ Finset.range R.nVals, (rowRestEntry M R s a).val ^ 2
      = ∑ p ∈ Finset.range K ×ˢ Finset.range 32,
          ∑ a ∈ (partialList R p.1 p.2).toFinset, (rowRestEntry M R s a).val ^ 2 := by
          rw [hunion, Finset.sum_biUnion hdisj]
    _ = ∑ blk ∈ Finset.range K, ∑ lane ∈ Finset.range 32,
          ∑ a ∈ (partialList R blk lane).toFinset, (rowRestEntry M R s a).val ^ 2 :=
          Finset.sum_product _ _ _
    _ ≤ ∑ blk ∈ Finset.range K, (rowPartial M R s blk).val :=
          Finset.sum_le_sum fun blk hblk => hsum_blk blk (Finset.mem_range.mp hblk)
    _ ≤ S.val := by
          have hsum_eq : ∑ blk ∈ Finset.range K, (rowPartial M R s blk).val =
              ((List.range K).map (fun blk => (rowPartial M R s blk).val)).sum := by
            rw [← List.sum_toFinset _ List.nodup_range]
            congr 1; ext k; simp
          rw [hsum_eq]
          have h0 : float64Zero.val = 0 := by simp [float64Zero, Float64Val.val]
          linarith [hfa.2.2]

lemma u128_rowWordV_eq (M : ArithModel) (R : Row) (s : ℤ) (conj : Bool) (a : ℕ)
    (hv_hi : (rowNearHi M R s a).v = u128 (rowNearHi M R s a).n)
    (hv_lo : (rowNearLo M R s a).v = u128 (rowNearLo M R s a).n) :
    let n := (rowNearHi M R s a).n + (rowNearLo M R s a).n
    let z : ℤ := if a < R.nVals then (if R.cx ∧ a % 2 = 1 ∧ conj then -n else n) else 0
    u128 (rowWordV M R s conj a) = u128 z := by
  intro n z
  simp only [rowWordV, z]
  by_cases ha : a < R.nVals
  · simp only [if_pos ha, hv_hi, hv_lo, u128]
    by_cases hc : R.cx ∧ a % 2 = 1 ∧ conj
    · simp only [if_pos hc]
      rw [Int.emod_emod]
      have hadd : ((rowNearHi M R s a).n % (2 : ℤ) ^ 128 + (rowNearLo M R s a).n % (2 : ℤ) ^ 128) %
          (2 : ℤ) ^ 128 = ((rowNearHi M R s a).n + (rowNearLo M R s a).n) % (2 : ℤ) ^ 128 := by
        rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
      rw [hadd]
      have hsub : -(((rowNearHi M R s a).n + (rowNearLo M R s a).n) % (2 : ℤ) ^ 128) ≡
          -((rowNearHi M R s a).n + (rowNearLo M R s a).n) [ZMOD (2 : ℤ) ^ 128] :=
        (Int.mod_modEq _ _).neg
      exact hsub
    · simp only [if_neg hc]
      rw [Int.emod_emod, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  · simp [ha, u128]

end NSOrbit.Rnd102Main

namespace NSOrbit

open NSOrbit.Rnd102Main

theorem rnd_102 : RND_102 := by
  intro M Lb R bits given quantise conj hOF hsg hNR
  dsimp only
  set norm := rowNorm M Lb R with hnorm_def
  set s := rowExpOf M bits norm given with hs_def
  set rho := rowRho M Lb R s norm with hrho_def
  set A := toIntegers M Lb R bits given quantise conj with hA_def
  set W := nWords bits with hW_def
  obtain ⟨hb1, hb2, hexp500, hmod, hs_hi, hs_lo, hint_le⟩ := hNR
  rw [← hnorm_def, ← hs_def] at hs_hi hs_lo hint_le
  rw [← hrho_def] at hint_le
  have hexp1022 : ∀ p, R.innerExp = some p → ∀ k < R.inner, |p k| ≤ 1022 := by
    intro p hp k hk
    rw [hp] at hexp500
    exact (hexp500 k hk).trans (by norm_num)
  obtain ⟨hnorm_fin, hnorm_nn, hwords_fin, hnorm_sq⟩ := rnd_101 M Lb R hOF hsg hexp1022 hmod
  rw [← hnorm_def] at hnorm_fin hnorm_nn hnorm_sq
  have hnorm_e : ∃ nv hnv, norm = .finite nv hnv := by
    cases e : norm with
    | finite nv hnv => exact ⟨nv, hnv, rfl⟩
    | posInf => rw [e] at hnorm_fin; simp [Float64Val.IsFin] at hnorm_fin
    | negInf => rw [e] at hnorm_fin; simp [Float64Val.IsFin] at hnorm_fin
    | nan => rw [e] at hnorm_fin; simp [Float64Val.IsFin] at hnorm_fin
  obtain ⟨nv, hnv, hnorm_eq⟩ := hnorm_e
  have hnv_nn : 0 ≤ nv := by simpa [hnorm_eq, Float64Val.val] using hnorm_nn
  have hpow_s := pow2i_eq s (by omega) (by omega)
  have hpow_ns := pow2i_eq (-s) (by omega) (by omega)
  have hpow_b := pow2i_eq (bits : ℤ) (by omega) (by omega)
  have hpow_b_val : (2 : ℝ) ^ (bits : ℤ) = (2 : ℝ) ^ bits := zpow_natCast 2 bits
  have hrho_nn : NonnegD rho := by
    set S := (List.range (ceilDiv (padded128 R.inner) 512)).foldl
      (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero
    have hS_nn : NonnegD S := foldAdd_nonneg M (rowPartial M R s) (rowPartial_nonneg M R s) _ _ nonnegD_zero
    have hr_eq : rho = if fLt float64Zero S ∨ fLt float64Zero norm then
        M.add_ru (Lb.sqrt_ru S) (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero)
      else S := rfl
    rw [hr_eq]
    by_cases hcond : fLt float64Zero S ∨ fLt float64Zero norm
    · rw [if_pos hcond]
      exact add_ru_nonneg M (sqrt_ru_nonneg M Lb hOF hS_nn) (f500_nonneg_val (fLt float64Zero S)).1
    · rw [if_neg hcond]; exact hS_nn
  have hnorm_nnD : NonnegD norm := by rw [hnorm_eq]; exact hnv_nn
  have hnScaled_nn : NonnegD (M.mul_ru norm (pow2i s)) := by
    rw [hpow_s]; exact mul_ru_nonneg M hnorm_nnD (zpow_pos (by norm_num) s)
  have hint_nnD : NonnegD (M.add_ru (M.mul_ru norm (pow2i s)) rho) :=
    add_ru_nonneg M hnScaled_nn hrho_nn
  have hint_fin : A.intNorm.IsFin ∧ A.intNorm.val ≤ (2 : ℝ) ^ bits := by
    have : A.intNorm = M.add_ru (M.mul_ru norm (pow2i s)) rho := rfl
    rw [this]; rw [hpow_b] at hint_le
    cases eI : M.add_ru (M.mul_ru norm (pow2i s)) rho with
    | finite iv hiv =>
      rw [eI] at hint_le
      exact ⟨trivial, by simpa [fLe, hpow_b_val, Float64Val.val] using hint_le⟩
    | posInf => rw [eI] at hint_le; simp [fLe] at hint_le
    | negInf => rw [eI] at hint_nnD; simp [NonnegD] at hint_nnD
    | nan => rw [eI] at hint_le; simp [fLe] at hint_le
  have hint_nn : 0 ≤ A.intNorm.val := by
    have : A.intNorm = M.add_ru (M.mul_ru norm (pow2i s)) rho := rfl
    rw [this] at hint_fin ⊢
    cases eI : M.add_ru (M.mul_ru norm (pow2i s)) rho with
    | finite iv hiv => rw [eI] at hint_nnD; exact hint_nnD
    | posInf => simp [eI, Float64Val.IsFin] at hint_fin
    | negInf => simp [eI, Float64Val.IsFin] at hint_fin
    | nan => simp [eI, Float64Val.IsFin] at hint_fin
  have hadd_int := add_ru_fin M hnScaled_nn hrho_nn hint_fin.1
  have hrho_fin : rho.IsFin := hadd_int.2.1
  have hrho_val_nn : 0 ≤ rho.val := by
    cases er : rho with
    | finite rv hrv => rw [er] at hrho_nn; exact hrho_nn
    | posInf => simp [er, Float64Val.IsFin] at hrho_fin
    | negInf => simp [er, Float64Val.IsFin] at hrho_fin
    | nan => simp [er, Float64Val.IsFin] at hrho_fin
  have hmul_int : norm.val * (2 : ℝ) ^ s ≤ (M.mul_ru norm (pow2i s)).val := by
    have hfin1 := hadd_int.1
    rw [hpow_s] at hfin1 ⊢
    exact (mul_ru_fin M hnorm_nnD (zpow_pos (by norm_num) s) hfin1).2
  have hnorm_rho_le : norm.val * (2 : ℝ) ^ s + rho.val ≤ A.intNorm.val := by
    have : A.intNorm = M.add_ru (M.mul_ru norm (pow2i s)) rho := rfl
    rw [this]; linarith [hadd_int.2.2, hmul_int]
  have hrest_prod_le : rho.val * (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (604 : ℤ) := by
    have hb_le : (2 : ℝ) ^ bits ≤ (2 : ℝ) ^ (124 : ℤ) := by
      rw [← hpow_b_val]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hns_le : (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (480 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hrho_le124 : rho.val ≤ (2 : ℝ) ^ (124 : ℤ) := by
      have : 0 ≤ norm.val * (2 : ℝ) ^ s := mul_nonneg hnorm_nn (zpow_nonneg (by norm_num) s)
      linarith [hnorm_rho_le, hint_fin.2, hb_le]
    calc rho.val * (2 : ℝ) ^ (-s)
        ≤ (2 : ℝ) ^ (124 : ℤ) * (2 : ℝ) ^ (480 : ℤ) :=
          mul_le_mul hrho_le124 hns_le (zpow_nonneg (by norm_num) _) (zpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (604 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hrest_info : A.restBefore.IsFin ∧ 0 ≤ A.restBefore.val ∧
      rho.val * (2 : ℝ) ^ (-s) ≤ A.restBefore.val := by
    have hrb : A.restBefore = M.mul_ru rho (pow2i (-s)) := rfl
    rw [hrb, hpow_ns, M.mul_ru_eq]
    cases er : rho with
    | finite rv hrv =>
      simp only [ieeeMul]
      have hrv_nn : 0 ≤ rv := by simpa [er, Float64Val.val] using hrho_val_nn
      have hprod_nn : 0 ≤ rv * (2 : ℝ) ^ (-s) := mul_nonneg hrv_nn (zpow_nonneg (by norm_num) _)
      have hru_ge : rv * (2 : ℝ) ^ (-s) ≤ M.ru (rv * (2 : ℝ) ^ (-s)) := M.ru_ge _
      have hru_nn : 0 ≤ M.ru (rv * (2 : ℝ) ^ (-s)) := le_trans hprod_nn hru_ge
      have hru_le604 : M.ru (rv * (2 : ℝ) ^ (-s)) ≤ (2 : ℝ) ^ (604 : ℤ) := by
        apply M.ru_least
        · exact (RoundingBallsAux.isFloat64_zpow 604 (by norm_num) (by norm_num)).1
        · simpa [er, Float64Val.val] using hrest_prod_le
      have h604_le_om : (2 : ℝ) ^ (604 : ℤ) ≤ omegaMax := by
        have h := (RoundingBallsAux.isFloat64_zpow 604 (by norm_num) (by norm_num)).2
        rwa [abs_of_nonneg (zpow_nonneg (by norm_num) _)] at h
      have habs : |M.ru (rv * (2 : ℝ) ^ (-s))| ≤ omegaMax := by
        rw [abs_of_nonneg hru_nn]; exact le_trans hru_le604 h604_le_om
      unfold roundRUVal
      rw [dif_pos habs]
      exact ⟨trivial, hru_nn, hru_ge⟩
    | posInf => simp [er, Float64Val.IsFin] at hrho_fin
    | negInf => simp [er, Float64Val.IsFin] at hrho_fin
    | nan => simp [er, Float64Val.IsFin] at hrho_fin
  have hslot_bd : ∀ a < R.nVals,
      (|(R.hi a).val| + loAbs R a) * (2 : ℝ) ^ (R.ex s a) ≤ (2 : ℝ) ^ bits ∧
      (-1022 : ℤ) ≤ R.ex s a ∧ R.ex s a ≤ 1023 := by
    intro a ha
    have hsh := shift_bound_500 R hsg hexp500 ha
    have hex1 : (-1022 : ℤ) ≤ R.ex s a := by unfold Row.ex; omega
    have hex2 : R.ex s a ≤ 1023 := by unfold Row.ex; omega
    have hterm_le : (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a) ≤ norm.val ^ 2 := by
      have hmem : a ∈ Finset.range R.nVals := Finset.mem_range.mpr ha
      have hnn : ∀ b ∈ Finset.range R.nVals,
          0 ≤ (|(R.hi b).val| + loAbs R b) ^ 2 * (4 : ℝ) ^ (R.shift b) := fun b _ =>
        mul_nonneg (sq_nonneg _) (zpow_nonneg (by norm_num) _)
      exact le_trans (Finset.single_le_sum hnn hmem) hnorm_sq
    have h4eq : (4 : ℝ) ^ (R.shift a) = ((2 : ℝ) ^ (R.shift a)) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul,
          mul_comm, zpow_mul, zpow_natCast]
    have hsq : ((|(R.hi a).val| + loAbs R a) * (2 : ℝ) ^ (R.shift a)) ^ 2 ≤ norm.val ^ 2 := by
      calc ((|(R.hi a).val| + loAbs R a) * (2 : ℝ) ^ (R.shift a)) ^ 2
          = (|(R.hi a).val| + loAbs R a) ^ 2 * ((2 : ℝ) ^ (R.shift a)) ^ 2 := by ring
        _ = (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a) := by rw [← h4eq]
        _ ≤ norm.val ^ 2 := hterm_le
    have hnn_l : 0 ≤ (|(R.hi a).val| + loAbs R a) * (2 : ℝ) ^ (R.shift a) :=
      mul_nonneg (add_nonneg (abs_nonneg _) (by unfold loAbs; cases R.lo <;> simp)) (zpow_nonneg (by norm_num) _)
    have hlin : (|(R.hi a).val| + loAbs R a) * (2 : ℝ) ^ (R.shift a) ≤ norm.val := by
      nlinarith [hsq, hnn_l, hnorm_nn]
    have hmul : (|(R.hi a).val| + loAbs R a) * (2 : ℝ) ^ (R.ex s a) ≤ norm.val * (2 : ℝ) ^ s := by
      unfold Row.ex
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (2 : ℝ) ^ s * (2 : ℝ) ^ R.shift a =
        (2 : ℝ) ^ R.shift a * (2 : ℝ) ^ s by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlin (zpow_nonneg (by norm_num) _)
    exact ⟨le_trans hmul (by linarith [hnorm_rho_le, hrho_val_nn, hint_fin.2]), hex1, hex2⟩
  have h100_hi : ∀ a < R.nVals,
      (rowNearHi M R s a).v = u128 (rowNearHi M R s a).n ∧
      |(R.hi a).val * (2 : ℝ) ^ (R.ex s a) - ((rowNearHi M R s a).n : ℝ)| ≤
        |(rowNearHi M R s a).rest.val| ∧
      ((rowNearHi M R s a).rest.val = 0 →
        (R.hi a).val * (2 : ℝ) ^ (R.ex s a) = ((rowNearHi M R s a).n : ℝ)) := by
    intro a ha
    have ⟨hbd, hex1, hex2⟩ := hslot_bd a ha
    have hb_le : (2 : ℝ) ^ bits ≤ (2 : ℝ) ^ (124 : ℤ) := by
      rw [← hpow_b_val]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hlo_nn : 0 ≤ loAbs R a := by unfold loAbs; cases R.lo <;> simp
    have hhi_bd : |(R.hi a).val * (2 : ℝ) ^ (R.ex s a)| ≤ (2 : ℝ) ^ (124 : ℤ) := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (R.ex s a))]
      have : |(R.hi a).val| * (2 : ℝ) ^ (R.ex s a) ≤ (|(R.hi a).val| + loAbs R a) * (2 : ℝ) ^ (R.ex s a) :=
        mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg (by norm_num) _)
      linarith
    have hr := rnd_100 M (R.hi a) (R.ex s a) (hwords_fin a ha).1 hex1 hex2 hhi_bd
    exact ⟨hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩
  have h100_lo : ∀ a < R.nVals,
      (rowNearLo M R s a).v = u128 (rowNearLo M R s a).n ∧
      |(match R.lo with | none => (0 : ℝ) | some l => (l a).val) * (2 : ℝ) ^ (R.ex s a) -
          ((rowNearLo M R s a).n : ℝ)| ≤ |(rowNearLo M R s a).rest.val| ∧
      ((rowNearLo M R s a).rest.val = 0 →
        (match R.lo with | none => (0 : ℝ) | some l => (l a).val) * (2 : ℝ) ^ (R.ex s a) =
          ((rowNearLo M R s a).n : ℝ)) := by
    intro a ha
    cases el : R.lo with
    | none =>
      simp [rowNearLo, el, nearestNone, u128, float64Zero, Float64Val.val]
    | some l =>
      have ⟨hbd, hex1, hex2⟩ := hslot_bd a ha
      have hb_le : (2 : ℝ) ^ bits ≤ (2 : ℝ) ^ (124 : ℤ) := by
        rw [← hpow_b_val]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hlo_bd : |(l a).val * (2 : ℝ) ^ (R.ex s a)| ≤ (2 : ℝ) ^ (124 : ℤ) := by
        rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (R.ex s a))]
        have : |(l a).val| * (2 : ℝ) ^ (R.ex s a) ≤ (|(R.hi a).val| + loAbs R a) * (2 : ℝ) ^ (R.ex s a) := by
          apply mul_le_mul_of_nonneg_right _ (zpow_nonneg (by norm_num) _)
          simp only [loAbs, el]; linarith [abs_nonneg (R.hi a).val]
        linarith
      have hr := rnd_100 M (l a) (R.ex s a) ((hwords_fin a ha).2 l el) hex1 hex2 hlo_bd
      simp only [rowNearLo, el]
      exact ⟨hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩
  have hrest_all := NSOrbit.Rnd102Main.sum_restEntry_sq_le_rho_sq M Lb R s norm hOF hrho_fin
  have hdiff_le_rest : ∀ a < R.nVals,
      |R.exact a * (2 : ℝ) ^ (R.ex s a) - (A.n a : ℝ)| ≤ (rowRestEntry M R s a).val := by
    intro a ha
    have hhi := (h100_hi a ha).2.1
    have hlo := (h100_lo a ha).2.1
    have hadd := add_ru_fin M (nonnegD_abs (rowNearHi M R s a).rest)
      (nonnegD_abs (rowNearLo M R s a).rest) (hrest_all.1 a ha)
    have htri : |R.exact a * (2 : ℝ) ^ (R.ex s a) - (A.n a : ℝ)| ≤
        |(R.hi a).val * (2 : ℝ) ^ (R.ex s a) - ((rowNearHi M R s a).n : ℝ)| +
        |(match R.lo with | none => (0 : ℝ) | some l => (l a).val) * (2 : ℝ) ^ (R.ex s a) -
          ((rowNearLo M R s a).n : ℝ)| := by
      have heq : R.exact a * (2 : ℝ) ^ (R.ex s a) - (A.n a : ℝ) =
          ((R.hi a).val * (2 : ℝ) ^ (R.ex s a) - ((rowNearHi M R s a).n : ℝ)) +
          ((match R.lo with | none => (0 : ℝ) | some l => (l a).val) * (2 : ℝ) ^ (R.ex s a) -
            ((rowNearLo M R s a).n : ℝ)) := by
        have hAn : (A.n a : ℝ) = ((rowNearHi M R s a).n : ℝ) + ((rowNearLo M R s a).n : ℝ) := by
          simp [hA_def, toIntegers, ← hnorm_def, ← hs_def]
        rw [hAn, Row.exact]; cases R.lo <;> ring
      rw [heq]; exact abs_add_le _ _
    have habs_val : ∀ x : Float64Val, x.IsFin → x.abs.val = |x.val| := by
      intro x hx; cases x <;> simp [Float64Val.IsFin, Float64Val.abs, Float64Val.val] at hx ⊢
    have hrf_hi : (rowNearHi M R s a).rest.IsFin := by
      cases e : (rowNearHi M R s a).rest <;>
        simp [e, Float64Val.abs, Float64Val.IsFin] at hadd ⊢
    have hrf_lo : (rowNearLo M R s a).rest.IsFin := by
      cases e : (rowNearLo M R s a).rest <;>
        simp [e, Float64Val.abs, Float64Val.IsFin] at hadd ⊢
    have hadd_le : |(rowNearHi M R s a).rest.val| + |(rowNearLo M R s a).rest.val| ≤
        (rowRestEntry M R s a).val := by
      have := hadd.2.2
      rwa [habs_val _ hrf_hi, habs_val _ hrf_lo] at this
    linarith
  have hres_sq : (∑ a ∈ Finset.range R.nVals,
      (R.exact a * (2 : ℝ) ^ (R.ex s a) - (A.n a : ℝ)) ^ 2) ≤ rho.val ^ 2 := by
    calc ∑ a ∈ Finset.range R.nVals, (R.exact a * (2 : ℝ) ^ (R.ex s a) - (A.n a : ℝ)) ^ 2
        ≤ ∑ a ∈ Finset.range R.nVals, (rowRestEntry M R s a).val ^ 2 := by
          apply Finset.sum_le_sum; intro a ha
          have hd := hdiff_le_rest a (Finset.mem_range.mp ha)
          calc (R.exact a * (2 : ℝ) ^ (R.ex s a) - (A.n a : ℝ)) ^ 2
              = |R.exact a * (2 : ℝ) ^ (R.ex s a) - (A.n a : ℝ)| ^ 2 := (sq_abs _).symm
            _ ≤ (rowRestEntry M R s a).val ^ 2 := by
                nlinarith [hd, abs_nonneg (R.exact a * (2 : ℝ) ^ (R.ex s a) - (A.n a : ℝ))]
      _ ≤ rho.val ^ 2 := hrest_all.2
  have hex_sq : (∑ a ∈ Finset.range R.nVals,
      (R.exact a * (2 : ℝ) ^ (R.ex s a)) ^ 2) ≤ (norm.val * (2 : ℝ) ^ s) ^ 2 := by
    have hsum_le : (∑ a ∈ Finset.range R.nVals, (R.exact a * (2 : ℝ) ^ (R.ex s a)) ^ 2) ≤
        (2 : ℝ) ^ (2 * s) * ∑ a ∈ Finset.range R.nVals,
          (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro a _
      have hex_abs : |R.exact a| ≤ |(R.hi a).val| + loAbs R a := by
        simp only [Row.exact, loAbs]; cases R.lo <;> simp [abs_add_le]
      have h4_eq : (2 : ℝ) ^ (2 * s) * (4 : ℝ) ^ (R.shift a) = ((2 : ℝ) ^ (R.ex s a)) ^ 2 := by
        unfold Row.ex
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sq,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact congrArg (fun k : ℤ => (2 : ℝ) ^ k) (by omega)
      have h1 : (R.exact a) ^ 2 ≤ (|(R.hi a).val| + loAbs R a) ^ 2 := by
        calc (R.exact a) ^ 2 = |R.exact a| ^ 2 := (sq_abs _).symm
          _ ≤ (|(R.hi a).val| + loAbs R a) ^ 2 := by nlinarith [hex_abs, abs_nonneg (R.exact a)]
      calc (R.exact a * (2 : ℝ) ^ (R.ex s a)) ^ 2
          = (R.exact a) ^ 2 * ((2 : ℝ) ^ (R.ex s a)) ^ 2 := by ring
        _ ≤ (|(R.hi a).val| + loAbs R a) ^ 2 * ((2 : ℝ) ^ (R.ex s a)) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (2 : ℝ) ^ (2 * s) * ((|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a)) := by
            rw [← h4_eq]; ring
    have h2s_sq : (2 : ℝ) ^ (2 * s) * norm.val ^ 2 = (norm.val * (2 : ℝ) ^ s) ^ 2 := by
      have : (2 : ℝ) ^ (2 * s) = ((2 : ℝ) ^ s) ^ 2 := by
        rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact congrArg (fun k : ℤ => (2 : ℝ) ^ k) (by omega)
      rw [this]; ring
    calc ∑ a ∈ Finset.range R.nVals, (R.exact a * (2 : ℝ) ^ (R.ex s a)) ^ 2
        ≤ (2 : ℝ) ^ (2 * s) * ∑ a ∈ Finset.range R.nVals,
            (|(R.hi a).val| + loAbs R a) ^ 2 * (4 : ℝ) ^ (R.shift a) := hsum_le
      _ ≤ (2 : ℝ) ^ (2 * s) * norm.val ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_sq (zpow_nonneg (by norm_num) _)
      _ = (norm.val * (2 : ℝ) ^ s) ^ 2 := h2s_sq
  have hn_sq : (∑ a ∈ Finset.range R.nVals, ((A.n a : ℝ)) ^ 2) ≤ A.intNorm.val ^ 2 := by
    let x : ℕ → ℝ := fun a => R.exact a * (2 : ℝ) ^ (R.ex s a)
    let d : ℕ → ℝ := fun a => (A.n a : ℝ) - x a
    have hd_sq : (∑ a ∈ Finset.range R.nVals, d a ^ 2) ≤ rho.val ^ 2 := by
      have : ∀ a, d a ^ 2 = (x a - (A.n a : ℝ)) ^ 2 := fun a => by dsimp only [d]; ring
      simpa only [this] using hres_sq
    have hcs : (∑ a ∈ Finset.range R.nVals, x a * d a) ^ 2 ≤
        (norm.val * (2 : ℝ) ^ s) ^ 2 * rho.val ^ 2 := by
      calc (∑ a ∈ Finset.range R.nVals, x a * d a) ^ 2
          ≤ (∑ a ∈ Finset.range R.nVals, x a ^ 2) * (∑ a ∈ Finset.range R.nVals, d a ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.range R.nVals) x d
        _ ≤ (norm.val * (2 : ℝ) ^ s) ^ 2 * rho.val ^ 2 :=
            mul_le_mul hex_sq hd_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    have hprod_nn : 0 ≤ norm.val * (2 : ℝ) ^ s * rho.val :=
      mul_nonneg (mul_nonneg hnorm_nn (zpow_nonneg (by norm_num) _)) hrho_val_nn
    have hcross : ∑ a ∈ Finset.range R.nVals, x a * d a ≤ norm.val * (2 : ℝ) ^ s * rho.val := by
      nlinarith [hcs, hprod_nn]
    have hexpand : ∑ a ∈ Finset.range R.nVals, ((A.n a : ℝ)) ^ 2 =
        (∑ a ∈ Finset.range R.nVals, x a ^ 2) +
        2 * (∑ a ∈ Finset.range R.nVals, x a * d a) +
        (∑ a ∈ Finset.range R.nVals, d a ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _; dsimp only [d]; ring
    rw [hexpand]
    have hns_nn : 0 ≤ norm.val * (2 : ℝ) ^ s := mul_nonneg hnorm_nn (zpow_nonneg (by norm_num) s)
    calc (∑ a ∈ Finset.range R.nVals, x a ^ 2) +
            2 * (∑ a ∈ Finset.range R.nVals, x a * d a) +
            (∑ a ∈ Finset.range R.nVals, d a ^ 2)
        ≤ (norm.val * (2 : ℝ) ^ s + rho.val) ^ 2 := by nlinarith [hex_sq, hd_sq, hcross]
      _ ≤ A.intNorm.val ^ 2 := by nlinarith [hnorm_rho_le, hns_nn, hrho_val_nn]
  have h4_bits : ((2 : ℝ) ^ bits) ^ 2 = (4 : ℝ) ^ bits := by
    rw [sq, ← mul_pow]; norm_num
  have hint_sq : A.intNorm.val ^ 2 ≤ (4 : ℝ) ^ bits := by
    rw [← h4_bits]; nlinarith only [hint_nn, hint_fin.2]
  have hzero_exact : A.restBefore.val = 0 →
      ∀ a < R.nVals, (A.n a : ℝ) = R.exact a * (2 : ℝ) ^ (R.ex s a) := by
    intro hrb0 a ha
    have hrho0 : rho.val = 0 := by
      have h1 : rho.val * (2 : ℝ) ^ (-s) ≤ 0 := by linarith only [hrest_info.2.2, hrb0]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-s) := zpow_pos (by norm_num) _
      nlinarith only [h1, hpos, hrho_val_nn]
    have hS0 := rowRho_zero_S_zero M Lb R s norm hOF hrho_fin hrho0
    have hsum_le0 := sum_restEntry_sq_le_S M Lb R s norm hOF hrho_fin
    have hterm_le0 : (rowRestEntry M R s a).val ^ 2 ≤ 0 := by
      have hmem : a ∈ Finset.range R.nVals := Finset.mem_range.mpr ha
      have hle := Finset.single_le_sum (f := fun b => (rowRestEntry M R s b).val ^ 2)
        (fun b _ => sq_nonneg _) hmem
      linarith only [hle, hsum_le0, hS0.2]
    have hr0 : (rowRestEntry M R s a).val = 0 := by nlinarith only [hterm_le0]
    have hadd := add_ru_fin M (nonnegD_abs (rowNearHi M R s a).rest)
      (nonnegD_abs (rowNearLo M R s a).rest) (hrest_all.1 a ha)
    have hrf_hi : (rowNearHi M R s a).rest.IsFin := by
      cases e : (rowNearHi M R s a).rest <;>
        simp [e, Float64Val.abs, Float64Val.IsFin] at hadd ⊢
    have hrf_lo : (rowNearLo M R s a).rest.IsFin := by
      cases e : (rowNearLo M R s a).rest <;>
        simp [e, Float64Val.abs, Float64Val.IsFin] at hadd ⊢
    have habs_val : ∀ x : Float64Val, x.IsFin → x.abs.val = |x.val| := by
      intro x hx; cases x <;> simp [Float64Val.IsFin, Float64Val.abs, Float64Val.val] at hx ⊢
    have hsum0 : |(rowNearHi M R s a).rest.val| + |(rowNearLo M R s a).rest.val| ≤ 0 := by
      have h1 := hadd.2.2
      rw [habs_val _ hrf_hi, habs_val _ hrf_lo] at h1
      change _ ≤ (rowRestEntry M R s a).val at h1
      linarith only [h1, hr0]
    have hrhi0 : (rowNearHi M R s a).rest.val = 0 :=
      abs_eq_zero.mp (le_antisymm (by linarith only [hsum0, abs_nonneg (rowNearLo M R s a).rest.val]) (abs_nonneg _))
    have hrlo0 : (rowNearLo M R s a).rest.val = 0 :=
      abs_eq_zero.mp (le_antisymm (by linarith only [hsum0, abs_nonneg (rowNearHi M R s a).rest.val]) (abs_nonneg _))
    have heq_hi := (h100_hi a ha).2.2 hrhi0
    have heq_lo := (h100_lo a ha).2.2 hrlo0
    have hAn : (A.n a : ℝ) = ((rowNearHi M R s a).n : ℝ) + ((rowNearLo M R s a).n : ℝ) := by
      simp [hA_def, toIntegers, ← hnorm_def, ← hs_def]
    rw [hAn, Row.exact]
    cases el : R.lo with
    | none =>
      simp only [el, zero_mul] at heq_lo
      simp only [add_zero]
      linarith only [heq_hi, heq_lo]
    | some l =>
      simp only [el] at heq_lo ⊢
      linarith only [heq_hi, heq_lo]
  have hW_eq : W = (if bits ≤ 62 then 2 else ceilDiv (bits + 2) 32) := by
    rw [hW_def]; unfold nWords; split_ifs <;> omega
  have hW_le : W ≤ 4 := by
    rw [hW_eq]; unfold ceilDiv; split_ifs <;> omega
  have hW_ge : 2 ≤ W := by
    rw [hW_eq]; unfold ceilDiv; split_ifs <;> omega
  have hbits_le_W : bits + 2 ≤ 32 * W := by
    rw [hW_eq]; unfold ceilDiv; split_ifs <;> omega
  have hAn_le_bits : ∀ a < R.nVals, |A.n a| ≤ (2 : ℤ) ^ bits := by
    intro a ha
    have hmem : a ∈ Finset.range R.nVals := Finset.mem_range.mpr ha
    have hle := Finset.single_le_sum (f := fun b => ((A.n b : ℝ)) ^ 2)
      (fun _ _ => sq_nonneg _) hmem
    have hsq1 : ((A.n a : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ bits) ^ 2 := by
      linarith only [hle, hn_sq, hint_sq, h4_bits]
    have habs_r : |(A.n a : ℝ)| ≤ (2 : ℝ) ^ bits := by
      have hp : 0 ≤ (2 : ℝ) ^ bits := pow_nonneg (by norm_num) bits
      nlinarith only [hsq1, sq_abs (A.n a : ℝ), abs_nonneg (A.n a : ℝ), hp]
    exact_mod_cast (by simpa [Int.cast_abs] using habs_r :
      ((|A.n a| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ bits : ℤ) : ℝ))
  have hwords_out : ∀ a t, t < W →
      let z : ℤ := if a < R.nVals then (if R.cx ∧ a % 2 = 1 ∧ conj then -A.n a else A.n a) else 0
      0 < z + (2 : ℤ) ^ (32 * W - 1) ∧
        z + (2 : ℤ) ^ (32 * W - 1) < (2 : ℤ) ^ (32 * W) ∧
        (A.word a t : ℤ) = (z + (2 : ℤ) ^ (32 * W - 1)) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32 := by
    intro a t ht z
    have hpow_ge : (2 : ℤ) ^ bits ≤ (2 : ℤ) ^ (32 * W - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_lt : (2 : ℤ) ^ (32 * W - 2) < (2 : ℤ) ^ (32 * W - 1) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hpow_dbl : (2 : ℤ) ^ (32 * W) = 2 * (2 : ℤ) ^ (32 * W - 1) := by
      conv_lhs => rw [show 32 * W = (32 * W - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have hz_abs : |z| < (2 : ℤ) ^ (32 * W - 1) := by
      dsimp only [z]
      split_ifs with ha hc
      · rw [abs_neg]; exact lt_of_le_of_lt (hAn_le_bits a ha) (lt_of_le_of_lt hpow_ge hpow_lt)
      · exact lt_of_le_of_lt (hAn_le_bits a ha) (lt_of_le_of_lt hpow_ge hpow_lt)
      · simp only [abs_zero]; exact pow_pos (by norm_num) _
    have hlo_pos : 0 < z + (2 : ℤ) ^ (32 * W - 1) := by linarith only [(abs_lt.mp hz_abs).1]
    have hhi_lt : z + (2 : ℤ) ^ (32 * W - 1) < (2 : ℤ) ^ (32 * W) := by
      linarith only [(abs_lt.mp hz_abs).2, hpow_dbl]
    have hword_eq : (A.word a t : ℤ) = (z + (2 : ℤ) ^ (32 * W - 1)) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32 := by
      have hu_eq : u128 (rowWordV M R s conj a + (2 : ℤ) ^ (32 * W - 1)) =
          z + (2 : ℤ) ^ (32 * W - 1) := by
        have hmod_v : u128 (rowWordV M R s conj a) = u128 z := by
          by_cases ha : a < R.nVals
          · exact u128_rowWordV_eq M R s conj a (h100_hi a ha).1 (h100_lo a ha).1
          · simp [rowWordV, z, ha, u128]
        unfold u128 at hmod_v ⊢
        rw [Int.add_emod, hmod_v, ← Int.add_emod]
        exact Int.emod_eq_of_lt hlo_pos.le (lt_of_lt_of_le hhi_lt
          (pow_le_pow_right₀ (by norm_num) (by omega)))
      have hnn_d : 0 ≤ (z + (2 : ℤ) ^ (32 * W - 1)) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32 :=
        Int.emod_nonneg _ (by positivity)
      rw [show A.word a t = offsetWord W (rowWordV M R s conj a) t by
        simp [hA_def, toIntegers, ← hnorm_def, ← hs_def, ← hW_def]]
      unfold offsetWord
      rw [hu_eq, Int.toNat_of_nonneg hnn_d]
    exact ⟨hlo_pos, hhi_lt, hword_eq⟩
  exact ⟨hrho_fin, hrho_val_nn, hrest_info.1, hrest_info.2.1, hint_fin.1, hint_nn, hint_fin.2,
    hres_sq, hrest_info.2.2, hn_sq, hint_sq, hzero_exact, hW_eq, hW_le, hwords_out⟩

end NSOrbit
