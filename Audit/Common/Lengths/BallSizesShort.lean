import Audit.Common.Lengths.BallSizesBand

/-!
# Sizes: the short products

`Common/Lengths.md`, section 3, "a sum of products", for the product without tables (`shortBall`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b arith.kernels.balls

namespace Common.Lengths

private lemma mag_C_up1 (M : ArithModel) {a : ComplexBall} (h1 : a.hi.IsFin) (h2 : a.ihi.IsFin)
    (h : |a.hi.val| + |a.ihi.val| ≤ P990) :
    Up (mag_C M a) ((1 + 2 * u) * (|a.hi.val| + |a.ihi.val|)) := by
  rw [mag_C_def]
  exact add_ru_up0 M (up_abs (le_self h1)) (up_abs (le_self h2)) (h.trans P990_le_big)

private lemma sum_keptTerms_le (M : ArithModel) (K : ℕ) (a : ℕ → ComplexBall) (f : ℕ → ℝ) (f0 : ∀ k < K, 0 ≤ f k) :
    ((keptTerms M (List.range K) a).map f).sum ≤ ∑ k ∈ Finset.range K, f k := by
  rw [← list_sum_range]
  refine List.Sublist.sum_le_sum (List.Sublist.map f ?_) fun x hx => ?_
  · unfold keptTerms; exact List.filter_sublist
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact f0 k (List.mem_range.1 hk)

private lemma len_flatMap {α β : Type} (g : α → List β) (hg : ∀ k, (g k).length ≤ 2) (ks : List α) :
    (ks.flatMap g).length ≤ 2 * ks.length := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have := hg k
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private lemma sum_flatMap' {α β : Type} (g : α → List β) (f : β → ℝ) (ks : List α) :
    ((ks.flatMap g).map f).sum = (ks.map fun k => ((g k).map f).sum).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp [List.flatMap_cons, ih]

/-- **A short product** (`shortBall`, one entry): the sum of the products of the sizes. -/
lemma short_size (M : ArithModel) (ca cb : Bool) {K : ℕ} (hK : K ≤ 2047) {a c : ℕ → ComplexBall}
    {c_rel : Float64Val} {A C : ℕ → ℝ}
    (ha : ∀ k < K, BoundC (a k) (A k) ∧ SmallWords (a k)) (hc : ∀ k < K, BoundC (c k) (C k) ∧ SmallWords (c k))
    (hA : ∀ k < K, A k ≤ P400) (hC : ∀ k < K, C k ≤ P400) (hcr : Up c_rel (2 ^ (-50 : ℤ))) :
    BoundC (shortBall M ca cb K a c c_rel)
      (wide * (∑ k ∈ Finset.range K, A k * C k)
        + tiny * (1 + (∑ k ∈ Finset.range K, A k) + ∑ k ∈ Finset.range K, C k)) := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have p400 := P400_pos
  have p800 := P800_pos
  have p900 := P900_pos
  have p9big := P900_le_big
  have e89 : 100000 * P800 ≤ P900 := zpow_mul_le 17 800 900 (by norm_num) (by norm_num)
  have e8 : 100 * etaMin ≤ P800 := zpow_mul_le 7 (-1074) 800 (by norm_num) (by norm_num)
  have e45 : 4 * P400 ≤ P500 := four_P400_le_P500
  set k2 := 1 + 2 * u with hk2
  have k1 : 1 ≤ k2 := by linarith only [hk2, u0]
  have kk0 : 0 ≤ k2 := zero_le_one.trans k1
  have k22 : k2 ≤ 2 := by linarith only [hk2, u1]
  set Pa := fun k => |(a k).hi.val| + |(a k).ihi.val| + |(a k).lo.val| + |(a k).ilo.val| with hPa
  set Pc := fun k => |(c k).hi.val| + |(c k).ihi.val| + |(c k).lo.val| + |(c k).ilo.val| with hPc
  have Pa0 : ∀ k, 0 ≤ Pa k := fun k => by rw [hPa]; positivity
  have Pc0 : ∀ k, 0 ≤ Pc k := fun k => by rw [hPc]; positivity
  have ra0 : ∀ k < K, 0 ≤ (a k).rad.val := fun k hk => (ha k hk).1.2.2.2.2.2.1
  have rc0 : ∀ k < K, 0 ≤ (c k).rad.val := fun k hk => (hc k hk).1.2.2.2.2.2.1
  have A0 : ∀ k < K, 0 ≤ A k := fun k hk => (ha k hk).1.nonneg
  have C0 : ∀ k < K, 0 ≤ C k := fun k hk => (hc k hk).1.nonneg
  have PaA : ∀ k < K, Pa k + (a k).rad.val ≤ A k := fun k hk => (ha k hk).1.2.2.2.2.2.2
  have PcC : ∀ k < K, Pc k + (c k).rad.val ≤ C k := fun k hk => (hc k hk).1.2.2.2.2.2.2
  have mem : ∀ k ∈ Finset.range K, k < K := fun k hk => Finset.mem_range.1 hk
  have KR : (K : ℝ) ≤ 2047 := by exact_mod_cast hK
  set ks := keptTerms M (List.range K) a with hks
  have ksK : ∀ k ∈ ks, k < K := fun k hk => List.mem_range.1 (List.mem_of_mem_filter hk)
  have kslen : ks.length ≤ K := by
    have h : ks.Sublist (List.range K) := by rw [hks]; unfold keptTerms; exact List.filter_sublist
    exact h.length_le.trans_eq List.length_range
  have lenR : (ks.length : ℝ) ≤ 2047 := le_trans (by exact_mod_cast kslen) KR
  have lenη : (ks.length : ℝ) * etaMin ≤ 2047 * etaMin := mul_le_mul_of_nonneg_right lenR η0.le
  set SAC := ∑ k ∈ Finset.range K, A k * C k with hSAC
  set SA := ∑ k ∈ Finset.range K, A k with hSA
  set SC := ∑ k ∈ Finset.range K, C k with hSC
  have SA0 : 0 ≤ SA := Finset.sum_nonneg fun k hk => A0 k (mem k hk)
  have SC0 : 0 ≤ SC := Finset.sum_nonneg fun k hk => C0 k (mem k hk)
  have SAC0 : 0 ≤ SAC := Finset.sum_nonneg fun k hk => mul_nonneg (A0 k (mem k hk)) (C0 k (mem k hk))
  set SPP := (ks.map fun k => Pa k * Pc k).sum with hSPP
  set SR := (ks.map fun k => Pa k * (c k).rad.val + (a k).rad.val * Pc k + (a k).rad.val * (c k).rad.val).sum
    with hSR
  have mapnn : ∀ f : ℕ → ℝ, (∀ k < K, 0 ≤ f k) → 0 ≤ (ks.map f).sum := fun f f0 =>
    List.sum_nonneg fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      exact f0 k (ksK k hk)
  have SPP0 : 0 ≤ SPP := mapnn _ fun k _ => mul_nonneg (Pa0 k) (Pc0 k)
  have SR0 : 0 ≤ SR := mapnn _ fun k hk => add_nonneg (add_nonneg (mul_nonneg (Pa0 k) (rc0 k hk))
    (mul_nonneg (ra0 k hk) (Pc0 k))) (mul_nonneg (ra0 k hk) (rc0 k hk))
  have SPR : SPP + SR ≤ SAC := by
    rw [hSPP, hSR, ← List.sum_map_add]
    refine le_trans (sum_keptTerms_le M K a _ fun k hk => ?_) (Finset.sum_le_sum fun k hk => ?_)
    · exact add_nonneg (mul_nonneg (Pa0 k) (Pc0 k)) (add_nonneg (add_nonneg (mul_nonneg (Pa0 k) (rc0 k hk))
        (mul_nonneg (ra0 k hk) (Pc0 k))) (mul_nonneg (ra0 k hk) (rc0 k hk)))
    · have h := mul_le_mul (PaA k (mem k hk)) (PcC k (mem k hk)) (add_nonneg (Pc0 k) (rc0 k (mem k hk)))
        (A0 k (mem k hk))
      linarith only [h, show (Pa k + (a k).rad.val) * (Pc k + (c k).rad.val)
        = Pa k * Pc k + (Pa k * (c k).rad.val + (a k).rad.val * Pc k + (a k).rad.val * (c k).rad.val) by ring]
  have SAC8 : SAC ≤ 2047 * P800 := by
    have h := Finset.sum_le_card_nsmul (Finset.range K) (fun k => A k * C k) P800 fun k hk => by
      rw [← P400_sq]
      exact mul_le_mul (hA k (mem k hk)) (hC k (mem k hk)) (C0 k (mem k hk)) p400.le
    rw [Finset.card_range, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right KR p800.le)
  have SA4 : SA ≤ 2047 * P400 := by
    have h := Finset.sum_le_card_nsmul (Finset.range K) A P400 fun k hk => hA k (mem k hk)
    rw [Finset.card_range, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right KR p400.le)
  have SC4 : SC ≤ 2047 * P400 := by
    have h := Finset.sum_le_card_nsmul (Finset.range K) C P400 fun k hk => hC k (mem k hk)
    rw [Finset.card_range, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right KR p400.le)
  -- magnitudes of the two factors
  have mags : ∀ (b : ComplexBall) (B : ℝ), BoundC b B → B ≤ P400 →
      Up (mag_C M b) (k2 * (|b.hi.val| + |b.ihi.val|)) ∧ |b.hi.val| + |b.ihi.val| ≤ B ∧
        k2 * (|b.hi.val| + |b.ihi.val|) ≤ 2 * P400 := by
    intro b B hb hB
    obtain ⟨f1, -, f3, -, -, r0, hs⟩ := hb
    unfold sizeC at hs
    have le : |b.hi.val| + |b.ihi.val| ≤ B := by
      linarith only [hs, r0, abs_nonneg b.lo.val, abs_nonneg b.ilo.val]
    exact ⟨mag_C_up1 M f1 f3 (le.trans (hB.trans P400_le_P990)), le,
      mul_le_mul k22 (le.trans hB) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)⟩
  have hiP : ∀ b : ComplexBall, |b.hi.val| + |b.ihi.val| ≤ |b.hi.val| + |b.ihi.val| + |b.lo.val| + |b.ilo.val| :=
    fun b => by linarith only [abs_nonneg b.lo.val, abs_nonneg b.ilo.val]
  have PaP : ∀ k < K, Pa k ≤ P400 := fun k hk => by linarith only [PaA k hk, ra0 k hk, hA k hk]
  have PcP : ∀ k < K, Pc k ≤ P400 := fun k hk => by linarith only [PcC k hk, rc0 k hk, hC k hk]
  -- the loops
  have loop : ∀ (g : ℕ → List arith.kernels.balls.Term) (w : ℕ → ℝ), (∀ k, (g k).length ≤ 2) →
      (∀ k < K, ∀ t ∈ g k, t.Fin ∧ t.Low ∧ termWeight t ≤ P800) → (∀ k < K, ((g k).map termWeight).sum ≤ w k) →
      let r := arith.kernels.exact_arith.sum_exact M (pair_fma_loop M (ks.flatMap g)).1
        (pair_fma_loop M (ks.flatMap g)).2
      r.1.IsFin ∧ r.2.IsFin ∧ |r.1.val| + |r.2.val| ≤ (1 + 5 * u) * (ks.map w).sum + Q1000 := by
    intro g w g2 gt gw
    have len : (ks.flatMap g).length ≤ 4095 := by
      have := len_flatMap g g2 ks
      omega
    have mt : ∀ t ∈ ks.flatMap g, t.Fin ∧ t.Low ∧ termWeight t ≤ P800 := fun t ht => by
      obtain ⟨k, hk, htk⟩ := List.mem_flatMap.1 ht
      exact gt k (ksK k hk) t htk
    obtain ⟨x, y, z⟩ := loop_size M len (fun t ht => ⟨(mt t ht).1, (mt t ht).2.2⟩) (fun t ht => (mt t ht).2.1)
    refine ⟨x, y, z.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith only [u0])) le_rfl)⟩
    rw [sum_flatMap']
    exact List.sum_le_sum fun k hk => gw k (ksK k hk)
  -- the terms of one `k`
  have term : ∀ k < K, ∀ (xh xl yh yl : Float64Val) (X Y : ℝ), xh.IsFin → xl.IsFin → yh.IsFin → yl.IsFin →
      |xl.val| ≤ 2 * u * |xh.val| → |yl.val| ≤ 2 * u * |yh.val| → |xh.val| + |xl.val| = X → |yh.val| + |yl.val| = Y →
      X ≤ Pa k → Y ≤ Pc k →
      (⟨xh, xl, yh, yl⟩ : arith.kernels.balls.Term).Fin ∧ (⟨xh, xl, yh, yl⟩ : arith.kernels.balls.Term).Low ∧
        termWeight ⟨xh, xl, yh, yl⟩ ≤ P800 := by
    intro k hk xh xl yh yl X Y f1 f2 f3 f4 l1 l2 eX eY hX hY
    refine ⟨⟨f1, f2, f3, f4⟩, ⟨fun _ _ => l1, fun _ _ => l2⟩, ?_⟩
    unfold termWeight
    dsimp only
    rw [eX, eY, ← P400_sq]
    exact mul_le_mul (hX.trans (PaP k hk)) (hY.trans (PcP k hk))
      (eY ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)) p400.le
  have neg : ∀ x : Float64Val, x.IsFin → x.neg.IsFin ∧ |x.neg.val| = |x.val| := fun x hx =>
    ⟨isFin_neg_iff.2 hx, by rw [val_neg, abs_neg]⟩
  set p1 := fun k => |(a k).hi.val| + |(a k).lo.val| with hp1
  set p2 := fun k => |(a k).ihi.val| + |(a k).ilo.val| with hp2
  set q1 := fun k => |(c k).hi.val| + |(c k).lo.val| with hq1
  set q2 := fun k => |(c k).ihi.val| + |(c k).ilo.val| with hq2
  have pp : ∀ k, p1 k + p2 k = Pa k := fun k => by rw [hp1, hp2, hPa]; ring
  have qq : ∀ k, q1 k + q2 k = Pc k := fun k => by rw [hq1, hq2, hPc]; ring
  have p10 : ∀ k, 0 ≤ p1 k := fun k => by rw [hp1]; positivity
  have p20 : ∀ k, 0 ≤ p2 k := fun k => by rw [hp2]; positivity
  have q10 : ∀ k, 0 ≤ q1 k := fun k => by rw [hq1]; positivity
  have q20 : ∀ k, 0 ≤ q2 k := fun k => by rw [hq2]; positivity
  have reL := loop (fun k => reTerms ca cb (a k) (c k)) (fun k => p1 k * q1 k + p2 k * q2 k)
    (fun k => by unfold reTerms; cases ca <;> cases cb <;> simp)
    (fun k hk t ht => by
      obtain ⟨⟨f1, f2, f3, f4, -⟩, s1, s2⟩ := ha k hk
      obtain ⟨⟨g1, g2, g3, g4, -⟩, t1, t2⟩ := hc k hk
      have first := term k hk _ _ _ _ (p1 k) (q1 k) f1 f2 g1 g2 s1 t1 rfl rfl
        (by linarith only [pp k, p20 k]) (by linarith only [qq k, q20 k])
      unfold reTerms at ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact first
      split_ifs at ht
      · obtain rfl := List.mem_singleton.1 ht
        exact term k hk _ _ _ _ (p2 k) (q2 k) (neg _ f3).1 (neg _ f4).1 g3 g4
          (by rw [(neg _ f3).2, (neg _ f4).2]; exact s2) t2 (by rw [(neg _ f3).2, (neg _ f4).2]) rfl
          (by linarith only [pp k, p10 k]) (by linarith only [qq k, q10 k])
      · cases ht)
    (fun k hk => by
      have x := mul_nonneg (p20 k) (q20 k)
      obtain ⟨⟨-, -, f3, f4, -⟩, -⟩ := ha k hk
      unfold reTerms
      split_ifs <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      · unfold termWeight
        dsimp only
        rw [(neg _ f3).2, (neg _ f4).2]
      · unfold termWeight
        dsimp only
        linarith only [x, hp1, hq1])
  have imL := loop (fun k => imTerms ca cb (a k) (c k)) (fun k => p1 k * q2 k + p2 k * q1 k)
    (fun k => by unfold imTerms; cases ca <;> cases cb <;> simp)
    (fun k hk t ht => by
      obtain ⟨⟨f1, f2, f3, f4, -⟩, s1, s2⟩ := ha k hk
      obtain ⟨⟨g1, g2, g3, g4, -⟩, t1, t2⟩ := hc k hk
      unfold imTerms at ht
      rcases List.mem_append.1 ht with ht | ht <;> split_ifs at ht
      · obtain rfl := List.mem_singleton.1 ht
        exact term k hk _ _ _ _ (p1 k) (q2 k) f1 f2 g3 g4 s1 t2 rfl rfl
          (by linarith only [pp k, p20 k]) (by linarith only [qq k, q10 k])
      · cases ht
      · obtain rfl := List.mem_singleton.1 ht
        exact term k hk _ _ _ _ (p2 k) (q1 k) f3 f4 g1 g2 s2 t1 rfl rfl
          (by linarith only [pp k, p10 k]) (by linarith only [qq k, q20 k])
      · cases ht)
    (fun k _ => by
      have x := mul_nonneg (p10 k) (q20 k)
      have y := mul_nonneg (p20 k) (q10 k)
      have e1 : termWeight ⟨(a k).hi, (a k).lo, (c k).ihi, (c k).ilo⟩ = p1 k * q2 k := rfl
      have e2 : termWeight ⟨(a k).ihi, (a k).ilo, (c k).hi, (c k).lo⟩ = p2 k * q1 k := rfl
      unfold imTerms
      split_ifs <;> simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, zero_add, e1, e2] <;> linarith only [x, y])
  have weights : (ks.map fun k => p1 k * q1 k + p2 k * q2 k).sum + (ks.map fun k => p1 k * q2 k + p2 k * q1 k).sum
      = SPP := by
    rw [hSPP, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    rw [← pp k, ← qq k]; ring
  dsimp only at reL imL
  -- the sum of the magnitudes
  have magfold : Up (ks.foldl (magStep M a c) float64Zero)
      ((k2) ^ ks.length * (0 + (ks.map fun k => k2 * k2 * (Pa k * Pc k)).sum + ks.length * etaMin)) := by
    have W0 : ∀ k ∈ ks, 0 ≤ k2 * k2 * (Pa k * Pc k) := fun k _ =>
      mul_nonneg (mul_nonneg kk0 kk0) (mul_nonneg (Pa0 k) (Pc0 k))
    have sm : (ks.map fun k => k2 * k2 * (Pa k * Pc k)).sum = k2 * k2 * SPP := by
      rw [hSPP, List.sum_map_mul_left]
    have kn : k2 ^ ks.length ≤ 2 := (pow_two_u_le (by omega)).trans (by
      have : (2 : ℝ) ^ (-34 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      linarith)
    refine foldl_up (magStep M a c) (fun k => k2 * k2 * (Pa k * Pc k)) (c := k2) (e := etaMin) (L := P900) k1 η0.le
      ks float64Zero 0 W0 (fun k hk t S hS hL => ?_) up_zero ?_
    · obtain ⟨ma, -, -⟩ := mags (a k) (A k) (ha k (ksK k hk)).1 (hA k (ksK k hk))
      obtain ⟨mc, -, -⟩ := mags (c k) (C k) (hc k (ksK k hk)).1 (hC k (ksK k hk))
      have h1 := mul_le_mul_of_nonneg_left (hiP (a k)) kk0
      have h2 := mul_le_mul_of_nonneg_left (hiP (c k)) kk0
      have le : k2 * (|(a k).hi.val| + |(a k).ihi.val|) * (k2 * (|(c k).hi.val| + |(c k).ihi.val|))
          ≤ k2 * k2 * (Pa k * Pc k) := by
        refine (mul_le_mul h1 h2 (mul_nonneg kk0 (add_nonneg (abs_nonneg _) (abs_nonneg _)))
          (mul_nonneg kk0 (Pa0 k))).trans (le_of_eq ?_)
        rw [hPa, hPc]; ring
      have big' : k2 * (|(a k).hi.val| + |(a k).ihi.val|) * (k2 * (|(c k).hi.val| + |(c k).ihi.val|)) + S ≤ big := by
        linarith only [le, hL, p9big]
      have r := (fma_ru_up M ma mc hS big').1
      rw [← hk2] at r
      exact r.mono (add_le_add (mul_le_mul_of_nonneg_left (by linarith only [le]) kk0) le_rfl)
    · rw [zero_add, sm]
      have h1 : k2 * k2 * SPP ≤ 2 * 2 * (2047 * P800) :=
        mul_le_mul (mul_le_mul k22 k22 kk0 (by norm_num)) (by linarith only [SPR, SR0, SAC8]) SPP0 (by norm_num)
      have h2 : k2 * k2 * SPP + ks.length * etaMin ≤ 10000 * P800 := by
        linarith only [h1, lenη, e8, p800]
      have h0 : 0 ≤ k2 * k2 * SPP + ks.length * etaMin :=
        add_nonneg (mul_nonneg (mul_nonneg kk0 kk0) SPP0) (mul_nonneg (Nat.cast_nonneg _) η0.le)
      have := mul_le_mul kn h2 h0 (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [this, e89, p800]
  -- the sum of the radii
  set w := fun k => (Pa k * (c k).rad.val + (a k).rad.val * Pc k + (a k).rad.val * (c k).rad.val) * (1 + 20 * u)
    + 8 * etaMin * (A k + C k) with hw
  have radfold : Up (ks.foldl (radStep M a c) float64Zero)
      ((k2 * k2) ^ ks.length * (0 + (ks.map w).sum + ks.length * (3 * etaMin))) ∧
      (ks.map w).sum ≤ (1 + 20 * u) * SR + 8 * etaMin * (SA + SC) := by
    have W0 : ∀ k ∈ ks, 0 ≤ w k := fun k hk => by
      have h := ksK k hk
      rw [hw]
      exact add_nonneg (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (Pa0 k) (rc0 k h))
        (mul_nonneg (ra0 k h) (Pc0 k))) (mul_nonneg (ra0 k h) (rc0 k h))) (by linarith only [u0]))
        (mul_nonneg (by linarith only [η0]) (add_nonneg (A0 k h) (C0 k h)))
    have sm : (ks.map w).sum ≤ (1 + 20 * u) * SR + 8 * etaMin * (SA + SC) := by
      have e : (ks.map w).sum = (1 + 20 * u) * SR + 8 * etaMin * (ks.map fun k => A k + C k).sum := by
        rw [hSR, hw, List.sum_map_add, List.sum_map_mul_right, List.sum_map_mul_left, mul_comm (1 + 20 * u)]
      rw [e]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by linarith only [η0]))
      rw [hSA, hSC, ← Finset.sum_add_distrib]
      exact sum_keptTerms_le M K a _ fun k hk => add_nonneg (A0 k hk) (C0 k hk)
    refine ⟨?_, sm⟩
    have k41 : 1 ≤ k2 * k2 := one_le_mul_of_one_le_of_one_le k1 k1
    have kn : (k2 * k2) ^ ks.length ≤ 2 := by
      rw [← pow_two, ← pow_mul]
      exact (pow_two_u_le (by omega)).trans (by
        have : (2 : ℝ) ^ (-34 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
        linarith)
    have SW0 : 0 ≤ (ks.map w).sum := List.sum_nonneg fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      exact W0 k hk
    have SW9 : (ks.map w).sum ≤ 10000 * P800 := by
      have h1 : (1 + 20 * u) * SR ≤ 2 * (2047 * P800) :=
        mul_le_mul (by linarith only [u1]) (by linarith only [SPR, SPP0, SAC8]) SR0 (by norm_num)
      have h2 : 8 * etaMin * (SA + SC) ≤ P800 := by
        have a1 : 8 * etaMin * (SA + SC) ≤ 8 * etaMin * (4094 * P400) :=
          mul_le_mul_of_nonneg_left (by linarith only [SA4, SC4]) (by linarith only [η0])
        have a2 : 32752 * etaMin ≤ 1 := zpow_mul_le 15 (-1074) 0 (by norm_num) (by norm_num) |>.trans_eq (by norm_num)
        have a3 := mul_le_mul_of_nonneg_right a2 p400.le
        linarith only [a1, a3, P400_le_P800]
      linarith only [sm, h1, h2, p800]
    refine foldl_up (radStep M a c) w (c := k2 * k2) (e := 3 * etaMin) (L := P900) k41 (by linarith only [η0])
      ks float64Zero 0 W0 (fun k hk t S hS hL => ?_) up_zero ?_
    · have h := ksK k hk
      obtain ⟨ma, mal, map⟩ := mags (a k) (A k) (ha k h).1 (hA k h)
      obtain ⟨mc, mcl, mcp⟩ := mags (c k) (C k) (hc k h).1 (hC k h)
      have fa : (a k).rad.IsFin := (ha k h).1.2.2.2.2.1
      have fc : (c k).rad.IsFin := (hc k h).1.2.2.2.2.1
      have rau := up_self fa (ra0 k h)
      have rcu := up_self fc (rc0 k h)
      have na := mid_bound_le M ma (map.trans (by linarith only [e45, p400]))
      have nc := mid_bound_le M mc (mcp.trans (by linarith only [e45, p400]))
      have nle : ∀ (x P : ℝ), 0 ≤ x → x ≤ P → (1 + 5 * u) * (k2 * x + etaMin) ≤ (1 + 8 * u) * P + 2 * etaMin := by
        intro x P x0 xP
        have k : (1 + 5 * u) * k2 ≤ 1 + 8 * u := by rw [hk2]; nlinarith only [u0, u1]
        have a1 := mul_le_mul_of_nonneg_right k x0
        have a2 := mul_le_mul_of_nonneg_left xP (show 0 ≤ 1 + 8 * u by linarith only [u0])
        have a3 : (1 + 5 * u) * etaMin ≤ 2 * etaMin := mul_le_mul_of_nonneg_right (by linarith only [u1]) η0.le
        linarith only [a1, a2, a3, show (1 + 5 * u) * (k2 * x + etaMin)
          = (1 + 5 * u) * k2 * x + (1 + 5 * u) * etaMin by ring]
      have naP := na.mono (nle _ (Pa k) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hiP (a k)))
      have ncP := nc.mono (nle _ (Pc k) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hiP (c k)))
      set Na := (1 + 8 * u) * Pa k + 2 * etaMin with hNa
      set Nc := (1 + 8 * u) * Pc k + 2 * etaMin with hNc
      have Na4 : Na ≤ 2 * P400 + P400 := by
        have := mul_le_mul (show 1 + 8 * u ≤ 2 by linarith only [u1]) (PaP k h) (Pa0 k) (by norm_num : (0 : ℝ) ≤ 2)
        have e : 100 * etaMin ≤ P400 := zpow_mul_le 7 (-1074) 400 (by norm_num) (by norm_num)
        linarith only [this, e, η0, hNa]
      have Nc4 : Nc ≤ 2 * P400 + P400 := by
        have := mul_le_mul (show 1 + 8 * u ≤ 2 by linarith only [u1]) (PcP k h) (Pc0 k) (by norm_num : (0 : ℝ) ≤ 2)
        have e : 100 * etaMin ≤ P400 := zpow_mul_le 7 (-1074) 400 (by norm_num) (by norm_num)
        linarith only [this, e, η0, hNc]
      have rcP : (c k).rad.val ≤ P400 := by linarith only [PcC k h, Pc0 k, hC k h]
      have raP : (a k).rad.val ≤ P400 := by linarith only [PaA k h, Pa0 k, hA k h]
      have P45 : 10 * P400 ≤ big := by
        linarith only [e45, p400, show 10 * P500 ≤ big from zpow_mul_le 4 500 1000 (by norm_num) (by norm_num)]
      have ncr := add_ru_up0 M ncP rcu (show Nc + (c k).rad.val ≤ big by linarith only [Nc4, rcP, P45, p400])
      rw [← hk2] at ncr
      set Q := k2 * (Nc + (c k).rad.val) with hQ
      have Q0 := ncr.nonneg
      have Q4 : Q ≤ 8 * P400 := by
        have := mul_le_mul k22 (show Nc + (c k).rad.val ≤ 4 * P400 by linarith only [Nc4, rcP])
          (add_nonneg ncP.nonneg (rc0 k h)) (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [this, hQ]
      have raQ : (a k).rad.val * Q ≤ 8 * P800 := by
        have := mul_le_mul raP Q4 Q0 p400.le
        rwa [show P400 * (8 * P400) = 8 * P800 by rw [← P400_sq]; ring] at this
      have Narc : Na * (c k).rad.val ≤ 3 * P800 := by
        have := mul_le_mul (show Na ≤ 3 * P400 by linarith only [Na4]) rcP (rc0 k h)
          (by linarith only [p400] : (0 : ℝ) ≤ 3 * P400)
        rwa [mul_assoc, P400_sq] at this
      have S9 : S ≤ P900 := by linarith only [hL, W0 k hk]
      have inner := (fma_ru_up M rau ncr hS (show (a k).rad.val * Q + S ≤ big by
        linarith only [raQ, hL, W0 k hk, p9big,
          show 100 * P900 ≤ big from zpow_mul_le 7 900 1000 (by norm_num) (by norm_num), e89, p900,
          show 10 * P900 ≤ big from zpow_mul_le 4 900 1000 (by norm_num) (by norm_num)])).1
      rw [← hk2] at inner
      set I := k2 * ((a k).rad.val * Q + S) + etaMin with hI
      have I9 : I ≤ 5 * P900 := by
        have := mul_le_mul k22 (show (a k).rad.val * Q + S ≤ P900 + P900 by linarith only [raQ, S9, e89, p800])
          (add_nonneg (mul_nonneg (ra0 k h) Q0) hS.nonneg) (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [this, hI, show etaMin ≤ P900 by
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)]
      have outer := (fma_ru_up M naP rcu inner (show Na * (c k).rad.val + I ≤ big by
        linarith only [Narc, I9, e89, p800, p900,
          show 10 * P900 ≤ big from zpow_mul_le 4 900 1000 (by norm_num) (by norm_num)])).1
      rw [← hk2] at outer
      refine outer.mono ?_
      have x0 := mul_nonneg naP.nonneg (rc0 k h)
      have y0 := mul_nonneg (ra0 k h) Q0
      have core : Na * (c k).rad.val + (a k).rad.val * Q ≤ w k := by
        have PcCk := PcC k h
        have PaAk := PaA k h
        have q : Q ≤ (1 + 20 * u) * (Pc k + (c k).rad.val) + 8 * etaMin := by
          have e : Q = k2 * (1 + 8 * u) * Pc k + k2 * (c k).rad.val + k2 * (2 * etaMin) := by rw [hQ, hNc]; ring
          have a1 : k2 * (1 + 8 * u) * Pc k ≤ (1 + 20 * u) * Pc k :=
            mul_le_mul_of_nonneg_right (by rw [hk2]; nlinarith only [u0, u1]) (Pc0 k)
          have a2 : k2 * (c k).rad.val ≤ (1 + 20 * u) * (c k).rad.val :=
            mul_le_mul_of_nonneg_right (by linarith only [hk2, u0]) (rc0 k h)
          have a3 : k2 * (2 * etaMin) ≤ 2 * (2 * etaMin) :=
            mul_le_mul_of_nonneg_right k22 (by linarith only [η0])
          linarith only [e, a1, a2, a3, η0]
        have m1 := mul_le_mul_of_nonneg_left q (ra0 k h)
        have m2 : Na * (c k).rad.val ≤ (1 + 20 * u) * (Pa k * (c k).rad.val) + 2 * etaMin * (c k).rad.val := by
          have a1 := mul_le_mul_of_nonneg_right (show 1 + 8 * u ≤ 1 + 20 * u by linarith only [u0])
            (mul_nonneg (Pa0 k) (rc0 k h))
          linarith only [a1, show Na * (c k).rad.val
            = (1 + 8 * u) * (Pa k * (c k).rad.val) + 2 * etaMin * (c k).rad.val by rw [hNa]; ring]
        have ηa := mul_le_mul_of_nonneg_left (show (a k).rad.val ≤ A k by linarith only [PaAk, Pa0 k])
          (show 0 ≤ 8 * etaMin by linarith only [η0])
        have ηc := mul_le_mul_of_nonneg_left (show (c k).rad.val ≤ C k by linarith only [PcCk, Pc0 k])
          (show 0 ≤ 2 * etaMin by linarith only [η0])
        have ηC := mul_le_mul_of_nonneg_right (show 2 * etaMin ≤ 8 * etaMin by linarith only [η0]) (C0 k h)
        rw [hw]
        dsimp only
        linarith only [m1, m2, ηa, ηc, ηC, show (a k).rad.val * ((1 + 20 * u) * (Pc k + (c k).rad.val) + 8 * etaMin)
            = (1 + 20 * u) * ((a k).rad.val * Pc k + (a k).rad.val * (c k).rad.val) + 8 * etaMin * (a k).rad.val
              by ring,
          show (Pa k * (c k).rad.val + (a k).rad.val * Pc k + (a k).rad.val * (c k).rad.val) * (1 + 20 * u)
            = (1 + 20 * u) * (Pa k * (c k).rad.val)
              + (1 + 20 * u) * ((a k).rad.val * Pc k + (a k).rad.val * (c k).rad.val) by ring,
          show 8 * etaMin * (A k + C k) = 8 * etaMin * A k + 8 * etaMin * C k by ring]
      have e : k2 * (Na * (c k).rad.val + I) + etaMin
          = k2 * (Na * (c k).rad.val) + k2 * k2 * ((a k).rad.val * Q) + k2 * k2 * S + (k2 * etaMin + etaMin) := by
        rw [hI]; ring
      have a1 : k2 * (Na * (c k).rad.val) ≤ k2 * k2 * (Na * (c k).rad.val) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left kk0 k1) x0
      have a2 : k2 * etaMin ≤ 2 * etaMin := mul_le_mul_of_nonneg_right k22 η0.le
      have a3 := mul_le_mul_of_nonneg_left core (mul_nonneg kk0 kk0)
      linarith only [e, a1, a2, a3, show k2 * k2 * (S + w k)
        = k2 * k2 * S + k2 * k2 * w k by ring,
        show k2 * k2 * (Na * (c k).rad.val + (a k).rad.val * Q)
        = k2 * k2 * (Na * (c k).rad.val) + k2 * k2 * ((a k).rad.val * Q) by ring]
    · rw [zero_add]
      have h2 : (ks.map w).sum + ks.length * (3 * etaMin) ≤ 20000 * P800 := by
        linarith only [SW9, lenη, e8, p800]
      have h0 : 0 ≤ (ks.map w).sum + ks.length * (3 * etaMin) :=
        add_nonneg SW0 (mul_nonneg (Nat.cast_nonneg _) (by linarith only [η0]))
      have := mul_le_mul kn h2 h0 (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [this, e89, p800]
  obtain ⟨radf, sw⟩ := radfold
  -- the radius of the entry
  set mg := ks.foldl (magStep M a c) float64Zero with hmg
  set rd := ks.foldl (radStep M a c) float64Zero with hrd
  have sm : (ks.map fun k => k2 * k2 * (Pa k * Pc k)).sum = k2 * k2 * SPP := by
    rw [hSPP, List.sum_map_mul_left]
  rw [zero_add, sm] at magfold
  rw [zero_add] at radf
  set MG := k2 ^ ks.length * (k2 * k2 * SPP + ks.length * etaMin) with hMG
  set RD := (k2 * k2) ^ ks.length * ((ks.map w).sum + ks.length * (3 * etaMin)) with hRD
  have q34 : (2 : ℝ) ^ (-34 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have q50 : (2 : ℝ) ^ (-50 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have q500 : (0 : ℝ) ≤ 2 ^ (-50 : ℤ) := by positivity
  have MG0 := magfold.nonneg
  have RD0 := radf.nonneg
  have SW0 : 0 ≤ (ks.map w).sum := List.sum_nonneg fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have h := ksK k hk
    rw [hw]
    exact add_nonneg (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (Pa0 k) (rc0 k h))
      (mul_nonneg (ra0 k h) (Pc0 k))) (mul_nonneg (ra0 k h) (rc0 k h))) (by linarith only [u0]))
      (mul_nonneg (by linarith only [η0]) (add_nonneg (A0 k h) (C0 k h)))
  have MGle : MG ≤ 3 * SPP + 8192 * etaMin := by
    have h1 : k2 ^ ks.length * (k2 * k2) ≤ 3 := by
      have e : k2 ^ ks.length * (k2 * k2) = k2 ^ (ks.length + 2) := by rw [pow_add, pow_two]
      rw [e]
      exact (pow_two_u_le (by omega)).trans (by linarith only [q34])
    have h2 : k2 ^ ks.length ≤ 2 := (pow_two_u_le (by omega)).trans (by linarith only [q34])
    have h3 := mul_le_mul_of_nonneg_right h1 SPP0
    have h4 := mul_le_mul h2 lenη (mul_nonneg (Nat.cast_nonneg _) η0.le) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h3, h4, η0, hMG, show k2 ^ ks.length * (k2 * k2 * SPP + ks.length * etaMin)
      = k2 ^ ks.length * (k2 * k2) * SPP + k2 ^ ks.length * (ks.length * etaMin) by ring]
  have kpow : (k2 * k2) ^ ks.length * (k2 * k2) ≤ 1 + 2 ^ (-34 : ℤ) := by
    have e : (k2 * k2) ^ ks.length * (k2 * k2) = k2 ^ (2 * ks.length + 2) := by
      rw [pow_add, pow_mul, pow_two]
    rw [e]
    exact pow_two_u_le (by omega)
  have RDk : k2 * k2 * RD ≤ (1 + 2 ^ (-34 : ℤ)) * (ks.map w).sum + 20000 * etaMin := by
    have e : k2 * k2 * RD = (k2 * k2) ^ ks.length * (k2 * k2) * ((ks.map w).sum + ks.length * (3 * etaMin)) := by
      rw [hRD]; ring
    have h0 : 0 ≤ (ks.map w).sum + ks.length * (3 * etaMin) :=
      add_nonneg SW0 (mul_nonneg (Nat.cast_nonneg _) (by linarith only [η0]))
    have h1 := mul_le_mul_of_nonneg_right kpow h0
    have h2 := mul_le_mul (show 1 + (2 : ℝ) ^ (-34 : ℤ) ≤ 2 by linarith only [q34])
      (show ks.length * (3 * etaMin) ≤ 2047 * (3 * etaMin) from
        mul_le_mul_of_nonneg_right lenR (by linarith only [η0]))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith only [η0])) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [e, h1, h2, η0, show (1 + (2 : ℝ) ^ (-34 : ℤ)) * ((ks.map w).sum + ks.length * (3 * etaMin))
      = (1 + 2 ^ (-34 : ℤ)) * (ks.map w).sum + (1 + 2 ^ (-34 : ℤ)) * (ks.length * (3 * etaMin)) by ring]
  have SPP8 : SPP ≤ 2047 * P800 := by linarith only [SPR, SR0, SAC8]
  have MG9 : MG ≤ 10000 * P800 := by linarith only [MGle, SPP8, e8, p800]
  have RD9 : RD ≤ 40000 * P800 := by
    have SW9 : (ks.map w).sum ≤ 10000 * P800 := by
      have h1 : (1 + 20 * u) * SR ≤ 2 * (2047 * P800) :=
        mul_le_mul (by linarith only [u1]) (by linarith only [SPR, SPP0, SAC8]) SR0 (by norm_num)
      have h2 : 8 * etaMin * (SA + SC) ≤ P800 := by
        have a1 : 8 * etaMin * (SA + SC) ≤ 8 * etaMin * (4094 * P400) :=
          mul_le_mul_of_nonneg_left (by linarith only [SA4, SC4]) (by linarith only [η0])
        have a2 : 32752 * etaMin ≤ 1 := zpow_mul_le 15 (-1074) 0 (by norm_num) (by norm_num) |>.trans_eq (by norm_num)
        have a3 := mul_le_mul_of_nonneg_right a2 p400.le
        linarith only [a1, a3, P400_le_P800]
      linarith only [sw, h1, h2, p800]
    have h1 : RD ≤ k2 * k2 * RD := le_mul_of_one_le_left RD0 (one_le_mul_of_one_le_of_one_le k1 k1)
    have h2 := mul_le_mul_of_nonneg_right (show 1 + (2 : ℝ) ^ (-34 : ℤ) ≤ 2 by linarith only [q34]) SW0
    linarith only [h1, h2, RDk, SW9, e8, p800]
  have rad : Up (shortRadius M mg rd c_rel)
      (k2 * (MG * 2 ^ (-50 : ℤ) + k2 * (RD + Q1000)) + etaMin) := by
    have c1000 : Up float64Pow2Neg1000 Q1000 := ⟨trivial, Q1000_pos.le, le_rfl⟩
    have inner := add_ru_up0 M radf c1000 (show RD + Q1000 ≤ big by
      linarith only [RD9, Q1000_le_one, show (1 : ℝ) ≤ P800 from one_le_P400.trans P400_le_P800, e89, p900, p9big,
        show 10 * P900 ≤ big from zpow_mul_le 4 900 1000 (by norm_num) (by norm_num), p800])
    rw [← hk2] at inner
    have Pbig : 1000000 * P800 ≤ big := by
      have : 1000000 * P800 ≤ P900 := zpow_mul_le 20 800 900 (by norm_num) (by norm_num)
      linarith only [this, p9big]
    have MGc : MG * 2 ^ (-50 : ℤ) ≤ 10000 * P800 := by
      have := mul_le_mul_of_nonneg_left q50 MG0
      linarith only [this, MG9]
    have inner9 : k2 * (RD + Q1000) ≤ 100000 * P800 := by
      have := mul_le_mul k22 (show RD + Q1000 ≤ 50000 * P800 by
        linarith only [RD9, Q1000_le_one, show (1 : ℝ) ≤ P800 from one_le_P400.trans P400_le_P800])
        (add_nonneg RD0 Q1000_pos.le) (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [this]
    have out := (fma_ru_up M magfold hcr inner (by linarith only [MGc, inner9, Pbig, p800])).1
    rw [← hk2] at out
    unfold shortRadius
    split_ifs
    · exact up_zero.mono (le_trans out.nonneg le_rfl)
    · exact out
  -- the result
  rw [shortBall, finish_eq, ← hks, ← hmg, ← hrd]
  refine ⟨reL.1, reL.2.1, imL.1, imL.2.1, rad.1, rad.2.1, ?_⟩
  unfold sizeC
  dsimp only
  have radle := rad.2.2
  have radsum : k2 * (MG * 2 ^ (-50 : ℤ) + k2 * (RD + Q1000)) + etaMin
      ≤ k2 * k2 * RD + 2 * MG * 2 ^ (-50 : ℤ) + 8 * Q1000 + etaMin := by
    have a1 : k2 * (MG * 2 ^ (-50 : ℤ)) ≤ 2 * (MG * 2 ^ (-50 : ℤ)) :=
      mul_le_mul_of_nonneg_right k22 (mul_nonneg MG0 q500)
    have a2 : k2 * k2 * Q1000 ≤ 4 * Q1000 :=
      mul_le_mul_of_nonneg_right (by
        have := mul_le_mul k22 k22 kk0 (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [this]) Q1000_pos.le
    linarith only [a1, a2, Q1000_pos, show k2 * (MG * 2 ^ (-50 : ℤ) + k2 * (RD + Q1000))
      = k2 * (MG * 2 ^ (-50 : ℤ)) + k2 * k2 * RD + k2 * k2 * Q1000 by ring]
  have mgle : 2 * MG * 2 ^ (-50 : ℤ) ≤ 2 ^ (-47 : ℤ) * SPP + etaMin := by
    have h1 := mul_le_mul_of_nonneg_right MGle q500
    have e : (2 : ℝ) ^ (-47 : ℤ) = 8 * 2 ^ (-50 : ℤ) := by
      rw [show (-47 : ℤ) = 3 + -50 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have h2 : 16384 * etaMin * (2 : ℝ) ^ (-50 : ℤ) ≤ etaMin := by
      have : 16384 * (2 : ℝ) ^ (-50 : ℤ) ≤ 1 := by norm_num
      have := mul_le_mul_of_nonneg_right this η0.le
      linarith only [this]
    have h3 := mul_nonneg q500 SPP0
    rw [e]
    linarith only [h1, h2, h3]
  -- the relative errors
  have swle : (1 + 2 ^ (-34 : ℤ)) * (ks.map w).sum ≤ (1 + 2 ^ (-31 : ℤ)) * SR + 16 * etaMin * (SA + SC) := by
    have h1 := mul_le_mul_of_nonneg_left sw (show (0 : ℝ) ≤ 1 + 2 ^ (-34 : ℤ) by positivity)
    have k : (1 + (2 : ℝ) ^ (-34 : ℤ)) * (1 + 20 * u) ≤ 1 + 2 ^ (-31 : ℤ) := by unfold u; norm_num
    have h2 := mul_le_mul_of_nonneg_right k SR0
    have h3 := mul_le_mul_of_nonneg_right (show 1 + (2 : ℝ) ^ (-34 : ℤ) ≤ 2 by linarith only [q34])
      (show 0 ≤ 8 * etaMin * (SA + SC) from mul_nonneg (by linarith only [η0]) (add_nonneg SA0 SC0))
    linarith only [h1, h2, h3, show (1 + (2 : ℝ) ^ (-34 : ℤ)) * ((1 + 20 * u) * SR + 8 * etaMin * (SA + SC))
      = (1 + 2 ^ (-34 : ℤ)) * (1 + 20 * u) * SR + (1 + 2 ^ (-34 : ℤ)) * (8 * etaMin * (SA + SC)) by ring]
  have midle : (1 + 5 * u) * SPP + 2 ^ (-47 : ℤ) * SPP ≤ (1 + 2 ^ (-31 : ℤ)) * SPP := by
    have k : (1 + 5 * u) + (2 : ℝ) ^ (-47 : ℤ) ≤ 1 + 2 ^ (-31 : ℤ) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right k SPP0
    linarith only [this]
  have q31 : (1 + (2 : ℝ) ^ (-31 : ℤ)) ≤ wide := by
    unfold wide
    exact add_le_add le_rfl (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have final : (1 + (2 : ℝ) ^ (-31 : ℤ)) * (SPP + SR) ≤ wide * SAC :=
    mul_le_mul q31 SPR (add_nonneg SPP0 SR0) wide_pos.le
  have tt : 100000 * etaMin + 100 * Q1000 ≤ tiny := by
    have h1 : 100000 * etaMin ≤ Q1000 := zpow_mul_le 17 (-1074) (-1000) (by norm_num) (by norm_num)
    have h2 : 101 * Q1000 ≤ tiny := zpow_mul_le 7 (-1000) (-990) (by norm_num) (by norm_num)
    linarith only [h1, h2]
  have t16 : 16 * etaMin * (SA + SC) ≤ tiny * (SA + SC) :=
    mul_le_mul_of_nonneg_right (by linarith only [tt, η0, Q1000_pos]) (add_nonneg SA0 SC0)
  have e3 : (1 + 5 * u) * (ks.map fun k => p1 k * q1 k + p2 k * q2 k).sum
      + (1 + 5 * u) * (ks.map fun k => p1 k * q2 k + p2 k * q1 k).sum = (1 + 5 * u) * SPP := by
    rw [← mul_add, weights]
  linarith only [reL.2.2, imL.2.2, radle, radsum, RDk, mgle, swle, midle, final, tt, t16, e3, η0, Q1000_pos,
    show (1 + (2 : ℝ) ^ (-31 : ℤ)) * (SPP + SR) = (1 + 2 ^ (-31 : ℤ)) * SPP + (1 + 2 ^ (-31 : ℤ)) * SR by ring,
    show tiny * (1 + SA + SC) = tiny + tiny * (SA + SC) by ring]

end Common.Lengths
