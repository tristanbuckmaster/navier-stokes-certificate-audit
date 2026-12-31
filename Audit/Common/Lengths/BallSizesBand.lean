import Audit.Common.Lengths.BallSizesSums

/-!
# Sizes: `band_apply` and the short products

`Common/Lengths.md`, section 3, "a sum of products".
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b arith.kernels.balls

namespace Common.Lengths

private lemma kappa34 {n : ℕ} (hn : n ≤ 2 ^ 17) : (1 + 2 * u) ^ n ≤ 2 := by
  refine (pow_two_u_le hn).trans ?_
  have : (2 : ℝ) ^ (-34 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  linarith

private lemma h800900 : 100000 * P800 ≤ P900 := zpow_mul_le 17 800 900 (by norm_num) (by norm_num)

private lemma eta800 : 100 * etaMin ≤ P800 := zpow_mul_le 7 (-1074) 800 (by norm_num) (by norm_num)

private lemma small_tiny : 100000 * etaMin + 100 * Q1000 ≤ tiny := by
  have h1 : 100000 * etaMin ≤ Q1000 := zpow_mul_le 17 (-1074) (-1000) (by norm_num) (by norm_num)
  have h2 : 101 * Q1000 ≤ tiny := zpow_mul_le 7 (-1000) (-990) (by norm_num) (by norm_num)
  linarith

/-- The words of a ball with small low words. -/
def SmallWords (a : ComplexBall) : Prop := |a.lo.val| ≤ 2 * u * |a.hi.val| ∧ |a.ilo.val| ≤ 2 * u * |a.ihi.val|

lemma finish_eq (M : ArithModel) (re im : Float64Val × Float64Val) (r : Float64Val) :
    finish M re im r = ⟨(arith.kernels.exact_arith.sum_exact M re.1 re.2).1,
      (arith.kernels.exact_arith.sum_exact M re.1 re.2).2, (arith.kernels.exact_arith.sum_exact M im.1 im.2).1,
      (arith.kernels.exact_arith.sum_exact M im.1 im.2).2, r⟩ := rfl

/-- `mag` of a complex ball without the absolute term. -/
private lemma mag_C_up0 (M : ArithModel) {a : ComplexBall} (h1 : a.hi.IsFin) (h2 : a.ihi.IsFin)
    (h : |a.hi.val| + |a.ihi.val| ≤ P990) :
    Up (mag_C M a) ((1 + 2 * u) * (|a.hi.val| + |a.ihi.val|)) := by
  rw [mag_C_def]
  exact add_ru_up0 M (up_abs (le_self h1)) (up_abs (le_self h2)) (h.trans P990_le_big)

/-- **`band_apply`** (one entry, `bandBall`): the sum of the products of the sizes, plus `eta` times the sum of the
sizes of the coefficients. `T k` bounds the two words of the table, `B k` the size of the coefficient ball. -/
lemma band_size (M : ArithModel) {n : ℕ} (hn : n ≤ 4095) {th tl : ℕ → Float64Val} {c : ℕ → ComplexBall}
    {c_rel c_rad eta : Float64Val} {T B : ℕ → ℝ} {E : ℝ}
    (ht : ∀ k < n, (th k).IsFin ∧ (tl k).IsFin ∧ |(tl k).val| ≤ 2 * u * |(th k).val| ∧
      |(th k).val| + |(tl k).val| ≤ T k)
    (hc : ∀ k < n, BoundC (c k) (B k) ∧ SmallWords (c k)) (hT : ∀ k < n, T k ≤ P400) (hB : ∀ k < n, B k ≤ P400)
    (hcr : Up c_rel (2 ^ (-50 : ℤ))) (hcd : Up c_rad (1 + 2 ^ (-50 : ℤ))) (he : Up eta E) (hE : E ≤ P400) :
    BoundC (bandBall M n th tl c c_rel c_rad eta)
      (wide * ((∑ k ∈ Finset.range n, T k * B k) + E * ∑ k ∈ Finset.range n, B k) + tiny) := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have p400 := P400_pos
  have p800 := P800_pos
  have p900 := P900_pos
  have E0 := he.nonneg
  have T0 : ∀ k < n, 0 ≤ T k := fun k hk => le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) (ht k hk).2.2.2
  have B0 : ∀ k < n, 0 ≤ B k := fun k hk => (hc k hk).1.nonneg
  set k2 := 1 + 2 * u with hk2
  have k1 : 1 ≤ k2 := by linarith only [hk2, u0]
  have kk0 : 0 ≤ k2 := zero_le_one.trans k1
  -- the sums
  set STB := ∑ k ∈ Finset.range n, T k * B k with hSTB
  set SB := ∑ k ∈ Finset.range n, B k with hSB
  set X := fun k => (c k) with hX
  set Pw := fun k => |(c k).hi.val| + |(c k).ihi.val| + |(c k).lo.val| + |(c k).ilo.val| with hPw
  set rc := fun k => (c k).rad.val with hrc
  set SP := ∑ k ∈ Finset.range n, T k * Pw k with hSP
  set SR := ∑ k ∈ Finset.range n, T k * rc k with hSR
  have mem : ∀ k ∈ Finset.range n, k < n := fun k hk => Finset.mem_range.1 hk
  have Pw0 : ∀ k, 0 ≤ Pw k := fun k => by rw [hPw]; positivity
  have rc0 : ∀ k < n, 0 ≤ rc k := fun k hk => (hc k hk).1.2.2.2.2.2.1
  have PrB : ∀ k < n, Pw k + rc k ≤ B k := fun k hk => (hc k hk).1.2.2.2.2.2.2
  have PwB : ∀ k < n, Pw k ≤ B k := fun k hk => by linarith only [PrB k hk, rc0 k hk]
  have rcB : ∀ k < n, rc k ≤ B k := fun k hk => by linarith only [PrB k hk, Pw0 k]
  have SPR : SP + SR ≤ STB := by
    rw [hSP, hSR, hSTB, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (PrB k (mem k hk)) (T0 k (mem k hk))
  have SP0 : 0 ≤ SP := Finset.sum_nonneg fun k hk => mul_nonneg (T0 k (mem k hk)) (Pw0 k)
  have SR0 : 0 ≤ SR := Finset.sum_nonneg fun k hk => mul_nonneg (T0 k (mem k hk)) (rc0 k (mem k hk))
  have SB0 : 0 ≤ SB := Finset.sum_nonneg fun k hk => B0 k (mem k hk)
  have nR : (n : ℝ) ≤ 4095 := by exact_mod_cast hn
  have STB8 : STB ≤ 4095 * P800 := by
    have h := Finset.sum_le_card_nsmul (Finset.range n) (fun k => T k * B k) P800 fun k hk => by
      rw [← P400_sq]
      exact mul_le_mul (hT k (mem k hk)) (hB k (mem k hk)) (B0 k (mem k hk)) p400.le
    rw [Finset.card_range, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right nR p800.le)
  have SB4 : SB ≤ 4095 * P400 := by
    have h := Finset.sum_le_card_nsmul (Finset.range n) B P400 fun k hk => hB k (mem k hk)
    rw [Finset.card_range, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right nR p400.le)
  have e89 := h800900
  have e8 := eta800
  have c900 : ∀ k < n, |(c k).hi.val| + |(c k).ihi.val| ≤ B k := fun k hk => by
    have h := PwB k hk
    rw [hPw] at h
    dsimp only at h
    linarith only [h, abs_nonneg (c k).lo.val, abs_nonneg (c k).ilo.val]
  have mags : ∀ k < n, Up (mag_C M (c k)) (k2 * (|(c k).hi.val| + |(c k).ihi.val|)) := fun k hk => by
    obtain ⟨⟨f1, -, f3, -⟩, -⟩ := hc k hk
    exact mag_C_up0 M f1 f3 ((c900 k hk).trans ((hB k hk).trans P400_le_P990))
  have kn : k2 ^ n ≤ 1 + 2 ^ (-34 : ℤ) := pow_two_u_le (le_trans hn (by norm_num))
  have kn2 : k2 ^ n ≤ 2 := kappa34 (le_trans hn (by norm_num))
  have kn0 : 0 ≤ k2 ^ n := pow_nonneg kk0 _
  have klen : (List.range n).length = n := List.length_range
  -- a running sum of products with the table
  have fold : ∀ (f : ℕ → Float64Val) (w : ℕ → ℝ), (∀ k < n, Up (f k) (w k)) →
      (∑ k ∈ Finset.range n, |(th k).val| * w k) ≤ 2 * (4095 * P800) →
      Up ((List.range n).foldl (fun s k => M.fma_ru (th k).abs (f k) s) float64Zero)
        (k2 ^ n * ((∑ k ∈ Finset.range n, |(th k).val| * w k) + n * etaMin)) := by
    intro f w hf hsum
    have W0 : ∀ k ∈ List.range n, 0 ≤ |(th k).val| * w k := fun k hk =>
      mul_nonneg (abs_nonneg _) (hf k (List.mem_range.1 hk)).nonneg
    have lim : k2 ^ n * ((∑ k ∈ Finset.range n, |(th k).val| * w k) + n * etaMin) ≤ P900 := by
      have a : (n : ℝ) * etaMin ≤ 4095 * etaMin := mul_le_mul_of_nonneg_right nR η0.le
      have b : (∑ k ∈ Finset.range n, |(th k).val| * w k) + n * etaMin ≤ 9000 * P800 := by
        linarith only [hsum, a, e8, p800]
      have c0 : 0 ≤ (∑ k ∈ Finset.range n, |(th k).val| * w k) + n * etaMin :=
        add_nonneg (Finset.sum_nonneg fun k hk => W0 k (List.mem_range.2 (mem k hk)))
          (mul_nonneg (Nat.cast_nonneg _) η0.le)
      have := mul_le_mul kn2 b c0 (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [this, e89, p800]
    have r := foldl_up (fun s k => M.fma_ru (th k).abs (f k) s) (fun k => |(th k).val| * w k) (c := k2) (e := etaMin)
      (L := P900) k1 η0.le (List.range n) float64Zero 0 W0 (by
        intro k hk t S hS hL
        have hk' := List.mem_range.1 hk
        have a := up_abs (le_self (ht k hk').1)
        have le : |(th k).val| * w k + S ≤ big := by linarith only [hL, P900_le_big]
        have r := (fma_ru_up M a (hf k hk') hS le).1
        rwa [← hk2, add_comm (|(th k).val| * w k)] at r) up_zero
      (by rw [klen, zero_add, list_sum_range]; exact lim)
    rwa [klen, zero_add, list_sum_range] at r
  have thT : ∀ k < n, |(th k).val| ≤ T k := fun k hk => by
    linarith only [(ht k hk).2.2.2, abs_nonneg (tl k).val]
  have sumP : (∑ k ∈ Finset.range n, |(th k).val| * (k2 * (|(c k).hi.val| + |(c k).ihi.val|))) ≤ k2 * SP := by
    rw [hSP, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have h1 : |(c k).hi.val| + |(c k).ihi.val| ≤ Pw k := by
      rw [hPw]; dsimp only; linarith only [abs_nonneg (c k).lo.val, abs_nonneg (c k).ilo.val]
    have := mul_le_mul (thT k (mem k hk)) (mul_le_mul_of_nonneg_left h1 kk0)
      (mul_nonneg kk0 (add_nonneg (abs_nonneg _) (abs_nonneg _))) (T0 k (mem k hk))
    linarith only [this, show T k * (k2 * Pw k) = k2 * (T k * Pw k) by ring]
  have sumR : (∑ k ∈ Finset.range n, |(th k).val| * rc k) ≤ SR :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (thT k (mem k hk)) (rc0 k (mem k hk))
  have k22 : k2 ≤ 2 := by linarith only [hk2, u1]
  have mg := fold (fun k => mag_C M (c k)) _ mags (by
    refine sumP.trans (mul_le_mul k22 ?_ SP0 (by norm_num))
    linarith only [SPR, SR0, STB8])
  have rd := fold (fun k => (c k).rad) rc (fun k hk => by
    obtain ⟨⟨-, -, -, -, f5, r0, -⟩, -⟩ := hc k hk
    exact up_self f5 r0) (by
    refine sumR.trans ?_
    linarith only [SPR, SP0, STB8, p800])
  -- the running sum of the sizes of the coefficients
  have sz : Up ((List.range n).foldl (fun s k => M.add_ru s (M.add_ru (mag_C M (c k)) (c k).rad)) float64Zero)
      (k2 ^ n * (k2 * k2 * SB)) := by
    have W0 : ∀ k ∈ List.range n, 0 ≤ k2 * k2 * B k := fun k hk =>
      mul_nonneg (mul_nonneg kk0 kk0) (B0 k (List.mem_range.1 hk))
    have lim : k2 ^ n * (k2 * k2 * SB) ≤ P900 := by
      have a : k2 * k2 * SB ≤ 2 * 2 * (4095 * P400) :=
        mul_le_mul (mul_le_mul k22 k22 kk0 (by norm_num)) SB4 SB0 (by norm_num)
      have := mul_le_mul kn2 a (mul_nonneg (mul_nonneg kk0 kk0) SB0) (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [this, e89, P400_le_P800, p800]
    have sm : ((List.range n).map fun k => k2 * k2 * B k).sum = k2 * k2 * SB := by
      rw [list_sum_range, hSB, Finset.mul_sum]
    have r := foldl_up (fun s k => M.add_ru s (M.add_ru (mag_C M (c k)) (c k).rad)) (fun k => k2 * k2 * B k) (c := k2)
      (e := 0) (L := P900) k1 le_rfl (List.range n) float64Zero 0 W0 (by
        intro k hk t S hS hL
        have hk' := List.mem_range.1 hk
        obtain ⟨⟨-, -, -, -, f5, r0, -⟩, -⟩ := hc k hk'
        have mr : (mag_C M (c k)).val + (c k).rad.val ≤ big → Up (M.add_ru (mag_C M (c k)) (c k).rad)
            (k2 * (k2 * (|(c k).hi.val| + |(c k).ihi.val|) + rc k)) := fun _ => by
          refine add_ru_up0 M (mags k hk') (up_self f5 r0) ?_
          have a : k2 * (|(c k).hi.val| + |(c k).ihi.val|) ≤ 2 * P400 :=
            mul_le_mul k22 ((c900 k hk').trans (hB k hk')) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
          have b := (rcB k hk').trans (hB k hk')
          rw [hrc] at b
          dsimp only at b ⊢
          linarith only [a, b, P400_le_P800, e89, p800, P900_le_big]
        have mle : (mag_C M (c k)).val + (c k).rad.val ≤ big := by
          have a := (mags k hk').2.2
          have b : k2 * (|(c k).hi.val| + |(c k).ihi.val|) ≤ 2 * P400 :=
            mul_le_mul k22 ((c900 k hk').trans (hB k hk')) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
          have d := (rcB k hk').trans (hB k hk')
          rw [hrc] at d
          dsimp only at d
          linarith only [a, b, d, P400_le_P800, e89, p800, P900_le_big]
        have inner := mr mle
        have small : k2 * (k2 * (|(c k).hi.val| + |(c k).ihi.val|) + rc k) ≤ k2 * k2 * B k := by
          have h1 : |(c k).hi.val| + |(c k).ihi.val| ≤ Pw k := by
            rw [hPw]; dsimp only; linarith only [abs_nonneg (c k).lo.val, abs_nonneg (c k).ilo.val]
          have h2 : k2 * (|(c k).hi.val| + |(c k).ihi.val|) + rc k ≤ k2 * (Pw k + rc k) := by
            have a := mul_le_mul_of_nonneg_left h1 kk0
            have b := le_mul_of_one_le_left (rc0 k hk') k1
            linarith only [a, b, show k2 * (Pw k + rc k) = k2 * Pw k + k2 * rc k by ring]
          have h3 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (PrB k hk') kk0)) kk0
          linarith only [h3, show k2 * (k2 * B k) = k2 * k2 * B k by ring]
        have le : S + k2 * k2 * B k ≤ big := by linarith only [hL, P900_le_big]
        have r := add_ru_up0 M hS (inner.mono small) le
        rw [← hk2] at r
        rwa [add_zero]) up_zero
      (by rw [klen, mul_zero, add_zero, zero_add, sm]; exact lim)
    rwa [klen, mul_zero, add_zero, zero_add, sm] at r
  -- the loops of the middle
  have terms : ∀ (bh bl : ℕ → Float64Val), (∀ k < n, (bh k).IsFin ∧ (bl k).IsFin ∧
        |(bl k).val| ≤ 2 * u * |(bh k).val| ∧ |(bh k).val| + |(bl k).val| ≤ B k) →
      let r := arith.kernels.exact_arith.sum_exact M
        (pair_fma_loop M ((List.range n).map fun k => ⟨th k, tl k, bh k, bl k⟩)).1
        (pair_fma_loop M ((List.range n).map fun k => ⟨th k, tl k, bh k, bl k⟩)).2
      r.1.IsFin ∧ r.2.IsFin ∧ |r.1.val| + |r.2.val| ≤
        (1 + 5 * u) * (∑ k ∈ Finset.range n, T k * (|(bh k).val| + |(bl k).val|)) + Q1000 := by
    intro bh bl hb
    have tw : ∀ k < n, termWeight ⟨th k, tl k, bh k, bl k⟩ ≤ T k * (|(bh k).val| + |(bl k).val|) := fun k hk =>
      mul_le_mul_of_nonneg_right (ht k hk).2.2.2 (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have l := loop_size M (terms := (List.range n).map fun k => ⟨th k, tl k, bh k, bl k⟩)
      (by rwa [List.length_map, klen])
      (fun t htm => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 htm
        have hk' := List.mem_range.1 hk
        refine ⟨⟨(ht k hk').1, (ht k hk').2.1, (hb k hk').1, (hb k hk').2.1⟩, (tw k hk').trans ?_⟩
        rw [← P400_sq]
        exact mul_le_mul (hT k hk') ((hb k hk').2.2.2.trans (hB k hk'))
          (add_nonneg (abs_nonneg _) (abs_nonneg _)) p400.le)
      (fun t htm => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 htm
        have hk' := List.mem_range.1 hk
        exact ⟨fun _ _ => (ht k hk').2.2.1, fun _ _ => (hb k hk').2.2.1⟩)
    obtain ⟨a, b, d⟩ := l
    refine ⟨a, b, d.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith only [u0])) le_rfl)⟩
    rw [List.map_map, list_sum_range]
    exact Finset.sum_le_sum fun k hk => tw k (mem k hk)
  have reT := terms (fun k => (c k).hi) (fun k => (c k).lo) (fun k hk => by
    obtain ⟨⟨f1, f2, -⟩, s⟩ := hc k hk
    refine ⟨f1, f2, s.1, le_trans ?_ (PwB k hk)⟩
    rw [hPw]; dsimp only; linarith only [abs_nonneg (c k).ihi.val, abs_nonneg (c k).ilo.val])
  have imT := terms (fun k => (c k).ihi) (fun k => (c k).ilo) (fun k hk => by
    obtain ⟨⟨-, -, f3, f4, -⟩, s⟩ := hc k hk
    refine ⟨f3, f4, s.2, le_trans ?_ (PwB k hk)⟩
    rw [hPw]; dsimp only; linarith only [abs_nonneg (c k).hi.val, abs_nonneg (c k).lo.val])
  dsimp only at reT imT
  have reim : (∑ k ∈ Finset.range n, T k * (|(c k).hi.val| + |(c k).lo.val|))
      + (∑ k ∈ Finset.range n, T k * (|(c k).ihi.val| + |(c k).ilo.val|)) = SP := by
    rw [hSP, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hPw]; ring
  -- the radius
  set mags_ := (List.range n).foldl (fun s k => M.fma_ru (th k).abs (mag_C M (c k)) s) float64Zero with hmags
  set rads_ := (List.range n).foldl (fun s k => M.fma_ru (th k).abs (c k).rad s) float64Zero with hrads
  set size_ := (List.range n).foldl (fun s k => M.add_ru s (M.add_ru (mag_C M (c k)) (c k).rad)) float64Zero
    with hsize
  set MG := k2 ^ n * ((∑ k ∈ Finset.range n, |(th k).val| * (k2 * (|(c k).hi.val| + |(c k).ihi.val|))) + n * etaMin)
    with hMG
  set RD := k2 ^ n * ((∑ k ∈ Finset.range n, |(th k).val| * rc k) + n * etaMin) with hRD
  set SZ := k2 ^ n * (k2 * k2 * SB) with hSZ
  have ne : (n : ℝ) * etaMin ≤ 4095 * etaMin := mul_le_mul_of_nonneg_right nR η0.le
  have MG0 := mg.nonneg
  have RD0 := rd.nonneg
  have SZ0 := sz.nonneg
  have MGle : MG ≤ 3 * SP + 8192 * etaMin := by
    have a : (∑ k ∈ Finset.range n, |(th k).val| * (k2 * (|(c k).hi.val| + |(c k).ihi.val|))) + n * etaMin
        ≤ k2 * SP + 4095 * etaMin := add_le_add sumP ne
    have z : 0 ≤ (∑ k ∈ Finset.range n, |(th k).val| * (k2 * (|(c k).hi.val| + |(c k).ihi.val|))) + n * etaMin :=
      add_nonneg (Finset.sum_nonneg fun k hk => mul_nonneg (abs_nonneg _) (mags k (mem k hk)).nonneg)
        (mul_nonneg (Nat.cast_nonneg _) η0.le)
    refine (mul_le_mul_of_nonneg_left a kn0).trans ?_
    have b : k2 ^ n * k2 ≤ 3 := by
      have : k2 ^ n * k2 = k2 ^ (n + 1) := (pow_succ _ _).symm
      rw [this]
      exact (kappa34 (by omega)).trans (by norm_num)
    have c' := mul_le_mul_of_nonneg_right b SP0
    have d := mul_le_mul_of_nonneg_right kn2 (show 0 ≤ 4095 * etaMin by linarith only [η0])
    linarith only [c', d, η0, show k2 ^ n * (k2 * SP + 4095 * etaMin) = k2 ^ n * k2 * SP + k2 ^ n * (4095 * etaMin)
      by ring]
  have RDle : RD ≤ (1 + 2 ^ (-34 : ℤ)) * SR + 8192 * etaMin := by
    have a : (∑ k ∈ Finset.range n, |(th k).val| * rc k) + n * etaMin ≤ SR + 4095 * etaMin := add_le_add sumR ne
    refine (mul_le_mul_of_nonneg_left a kn0).trans ?_
    have c' := mul_le_mul_of_nonneg_right kn SR0
    have d := mul_le_mul_of_nonneg_right kn2 (show 0 ≤ 4095 * etaMin by linarith only [η0])
    linarith only [c', d, η0, show k2 ^ n * (SR + 4095 * etaMin) = k2 ^ n * SR + k2 ^ n * (4095 * etaMin) by ring]
  have SZle : SZ ≤ (1 + 2 ^ (-33 : ℤ)) * SB := by
    have e : SZ = k2 ^ (n + 2) * SB := by rw [hSZ, pow_add, pow_two]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ((pow_two_u_le (by omega)).trans ?_) SB0
    exact add_le_add le_rfl (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have SP8 : SP ≤ 4095 * P800 := by linarith only [SPR, SR0, STB8]
  have SR8 : SR ≤ 4095 * P800 := by linarith only [SPR, SP0, STB8]
  have MG9 : MG ≤ 20000 * P800 := by linarith only [MGle, SP8, e8, p800]
  have q34 : (2 : ℝ) ^ (-34 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have q33 : (2 : ℝ) ^ (-33 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have RD9 : RD ≤ 10000 * P800 := by
    have := mul_le_mul_of_nonneg_right (show 1 + (2 : ℝ) ^ (-34 : ℤ) ≤ 2 by linarith only [q34]) SR0
    linarith only [RDle, this, SR8, e8, p800]
  have SZ4 : SZ ≤ 10000 * P400 := by
    have := mul_le_mul_of_nonneg_right (show 1 + (2 : ℝ) ^ (-33 : ℤ) ≤ 2 by linarith only [q33]) SB0
    linarith only [SZle, this, SB4, p400]
  have SZE : SZ * E ≤ 10000 * P800 := by
    have := mul_le_mul SZ4 hE E0 (by linarith only [p400] : (0 : ℝ) ≤ 10000 * P400)
    linarith only [this, show 10000 * P400 * P400 = 10000 * P800 by rw [mul_assoc, P400_sq]]
  have c1000 : Up float64Pow2Neg1000 Q1000 := ⟨trivial, Q1000_pos.le, le_rfl⟩
  have q1 := Q1000_le_one
  have one8 : (1 : ℝ) ≤ P800 := one_le_P400.trans P400_le_P800
  have p9big := P900_le_big
  have inner := (fma_ru_up M sz he c1000 (by linarith only [SZE, q1, one8, e89, p800, p9big])).1
  set IN := k2 * (SZ * E + Q1000) + etaMin with hIN
  have SZE0 : 0 ≤ SZ * E := mul_nonneg SZ0 E0
  have IN9 : IN ≤ 30000 * P800 := by
    have a : k2 * (SZ * E + Q1000) ≤ 2 * (10001 * P800) :=
      mul_le_mul k22 (by linarith only [SZE, q1, one8]) (add_nonneg SZE0 Q1000_pos.le) (by norm_num)
    linarith only [hIN, a, e8, p800, η0]
  have IN0 := inner.nonneg
  have q50 : (2 : ℝ) ^ (-50 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have q500 : (0 : ℝ) ≤ 2 ^ (-50 : ℤ) := by positivity
  have RDcd : RD * (1 + 2 ^ (-50 : ℤ)) ≤ 20000 * P800 := by
    have := mul_le_mul_of_nonneg_left (show 1 + (2 : ℝ) ^ (-50 : ℤ) ≤ 2 by linarith only [q50]) RD0
    linarith only [this, RD9]
  have mid := (fma_ru_up M rd hcd inner (by linarith only [RDcd, IN9, e89, p800, p9big])).1
  set MI := k2 * (RD * (1 + 2 ^ (-50 : ℤ)) + IN) + etaMin with hMI
  have MI9 : MI ≤ 110000 * P800 := by
    have a : k2 * (RD * (1 + 2 ^ (-50 : ℤ)) + IN) ≤ 2 * (50000 * P800) :=
      mul_le_mul k22 (by linarith only [RDcd, IN9])
        (add_nonneg (mul_nonneg RD0 (by linarith only [q500])) IN0) (by norm_num)
    linarith only [hMI, a, e8, p800, η0]
  have MGcr : MG * 2 ^ (-50 : ℤ) ≤ 20000 * P800 := by
    have := mul_le_mul_of_nonneg_left q50 MG0
    linarith only [this, MG9]
  have h9' : 200000 * P800 ≤ big := by
    have : 200000 * P800 ≤ P900 := zpow_mul_le 18 800 900 (by norm_num) (by norm_num)
    linarith only [this, p9big]
  have out := (fma_ru_up M mg hcr mid (by linarith only [MGcr, MI9, h9', p800])).1
  rw [← hk2] at out
  -- the result
  rw [bandBall, finish_eq, ← hmags, ← hrads, ← hsize]
  refine ⟨reT.1, reT.2.1, imT.1, imT.2.1, out.1, out.2.1, ?_⟩
  unfold sizeC
  dsimp only
  have radle := out.2.2
  have q4950 : k2 * k2 * k2 ≤ 1 + 2 ^ (-33 : ℤ) := by
    have e : k2 * k2 * k2 = k2 ^ 3 := by ring
    rw [e]
    exact (pow_two_u_le (by norm_num)).trans (add_le_add le_rfl (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have q4950' : k2 * k2 * k2 ≤ 2 := q4950.trans (by linarith only [q33])
  -- unfold the three roundings
  have radsum : k2 * (MG * 2 ^ (-50 : ℤ) + MI) + etaMin
      ≤ (k2 * k2 * k2) * (RD * (1 + 2 ^ (-50 : ℤ)) + SZ * E) + 2 * MG * 2 ^ (-50 : ℤ) + 8 * Q1000 + 8 * etaMin := by
    have e : k2 * (MG * 2 ^ (-50 : ℤ) + MI) + etaMin
        = k2 * (MG * 2 ^ (-50 : ℤ)) + k2 * k2 * (RD * (1 + 2 ^ (-50 : ℤ))) + k2 * k2 * k2 * (SZ * E)
          + (k2 * k2 * k2 * Q1000 + k2 * k2 * etaMin + k2 * etaMin + etaMin) := by rw [hMI, hIN]; ring
    have a : k2 * (MG * 2 ^ (-50 : ℤ)) ≤ 2 * (MG * 2 ^ (-50 : ℤ)) :=
      mul_le_mul_of_nonneg_right k22 (mul_nonneg MG0 q500)
    have b : k2 * k2 * (RD * (1 + 2 ^ (-50 : ℤ))) ≤ k2 * k2 * k2 * (RD * (1 + 2 ^ (-50 : ℤ))) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg kk0 kk0) k1)
        (mul_nonneg RD0 (by linarith only [q500]))
    have c' : k2 * k2 * k2 * Q1000 ≤ 2 * Q1000 := mul_le_mul_of_nonneg_right q4950' Q1000_pos.le
    have d : k2 * k2 * etaMin ≤ 4 * etaMin :=
      mul_le_mul_of_nonneg_right (by
        have := mul_le_mul k22 k22 kk0 (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [this]) η0.le
    have f : k2 * etaMin ≤ 2 * etaMin := mul_le_mul_of_nonneg_right k22 η0.le
    linarith only [e, a, b, c', d, f, Q1000_pos, η0,
      show k2 * k2 * k2 * (RD * (1 + 2 ^ (-50 : ℤ)) + SZ * E)
        = k2 * k2 * k2 * (RD * (1 + 2 ^ (-50 : ℤ))) + k2 * k2 * k2 * (SZ * E) by ring]
  -- the relative errors
  have rdle : (k2 * k2 * k2) * (RD * (1 + 2 ^ (-50 : ℤ))) ≤ (1 + 2 ^ (-31 : ℤ)) * SR + 40000 * etaMin := by
    have a : RD * (1 + 2 ^ (-50 : ℤ)) ≤ (1 + 2 ^ (-34 : ℤ)) * (1 + 2 ^ (-50 : ℤ)) * SR + 16384 * etaMin := by
      have h1 := mul_le_mul_of_nonneg_right RDle (show (0 : ℝ) ≤ 1 + 2 ^ (-50 : ℤ) by linarith only [q500])
      have h2 := mul_le_mul_of_nonneg_left (show 1 + (2 : ℝ) ^ (-50 : ℤ) ≤ 2 by linarith only [q50])
        (show 0 ≤ 8192 * etaMin by linarith only [η0])
      linarith only [h1, h2, show ((1 + 2 ^ (-34 : ℤ)) * SR + 8192 * etaMin) * (1 + 2 ^ (-50 : ℤ))
        = (1 + 2 ^ (-34 : ℤ)) * (1 + 2 ^ (-50 : ℤ)) * SR + 8192 * etaMin * (1 + 2 ^ (-50 : ℤ)) by ring]
    refine (mul_le_mul q4950 a (mul_nonneg RD0 (by linarith only [q500])) (by positivity)).trans ?_
    have k : (1 + (2 : ℝ) ^ (-33 : ℤ)) * ((1 + 2 ^ (-34 : ℤ)) * (1 + 2 ^ (-50 : ℤ))) ≤ 1 + 2 ^ (-31 : ℤ) := by
      norm_num
    have h1 := mul_le_mul_of_nonneg_right k SR0
    have h2 := mul_le_mul_of_nonneg_right (show 1 + (2 : ℝ) ^ (-33 : ℤ) ≤ 2 by linarith only [q33])
      (show 0 ≤ 16384 * etaMin by linarith only [η0])
    linarith only [h1, h2, η0, show (1 + (2 : ℝ) ^ (-33 : ℤ))
        * ((1 + 2 ^ (-34 : ℤ)) * (1 + 2 ^ (-50 : ℤ)) * SR + 16384 * etaMin)
      = (1 + 2 ^ (-33 : ℤ)) * ((1 + 2 ^ (-34 : ℤ)) * (1 + 2 ^ (-50 : ℤ))) * SR
        + (1 + 2 ^ (-33 : ℤ)) * (16384 * etaMin) by ring]
  have szle : (k2 * k2 * k2) * (SZ * E) ≤ (1 + 2 ^ (-31 : ℤ)) * (E * SB) := by
    have a : SZ * E ≤ (1 + 2 ^ (-33 : ℤ)) * SB * E := mul_le_mul_of_nonneg_right SZle E0
    refine (mul_le_mul q4950 a SZE0 (by positivity)).trans ?_
    have k : (1 + (2 : ℝ) ^ (-33 : ℤ)) * (1 + 2 ^ (-33 : ℤ)) ≤ 1 + 2 ^ (-31 : ℤ) := by norm_num
    have h1 := mul_le_mul_of_nonneg_right k (mul_nonneg E0 SB0)
    linarith only [h1, show (1 + (2 : ℝ) ^ (-33 : ℤ)) * ((1 + 2 ^ (-33 : ℤ)) * SB * E)
      = (1 + 2 ^ (-33 : ℤ)) * (1 + 2 ^ (-33 : ℤ)) * (E * SB) by ring]
  have mgle : 2 * MG * 2 ^ (-50 : ℤ) ≤ 2 ^ (-47 : ℤ) * SP + etaMin := by
    have h1 := mul_le_mul_of_nonneg_right MGle q500
    have e : (2 : ℝ) ^ (-47 : ℤ) = 8 * 2 ^ (-50 : ℤ) := by
      rw [show (-47 : ℤ) = 3 + -50 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have h2 : 16384 * etaMin * (2 : ℝ) ^ (-50 : ℤ) ≤ etaMin := by
      have : 16384 * (2 : ℝ) ^ (-50 : ℤ) ≤ 1 := by norm_num
      have := mul_le_mul_of_nonneg_right this η0.le
      linarith only [this]
    have h3 := mul_nonneg q500 SP0
    rw [e]
    linarith only [h1, h2, h3]
  have k5 : 1 + 5 * u ≤ 1 + 2 ^ (-48 : ℤ) := by
    have : 5 * u ≤ 2 ^ (-48 : ℤ) := by unfold u; norm_num
    linarith only [this]
  have midle : (1 + 5 * u) * SP ≤ (1 + 2 ^ (-48 : ℤ)) * SP := mul_le_mul_of_nonneg_right k5 SP0
  have SPw : (1 + 2 ^ (-48 : ℤ)) * SP + 2 ^ (-47 : ℤ) * SP ≤ (1 + 2 ^ (-31 : ℤ)) * SP := by
    have k : (1 + (2 : ℝ) ^ (-48 : ℤ)) + 2 ^ (-47 : ℤ) ≤ 1 + 2 ^ (-31 : ℤ) := by norm_num
    have := mul_le_mul_of_nonneg_right k SP0
    linarith only [this]
  have q31 : (1 + (2 : ℝ) ^ (-31 : ℤ)) ≤ wide := by
    unfold wide
    exact add_le_add le_rfl (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have final : (1 + (2 : ℝ) ^ (-31 : ℤ)) * (SP + SR + E * SB) ≤ wide * (STB + E * SB) :=
    mul_le_mul q31 (by linarith only [SPR]) (add_nonneg (add_nonneg SP0 SR0) (mul_nonneg E0 SB0)) wide_pos.le
  have tt := small_tiny
  have e1 : (1 + (2 : ℝ) ^ (-31 : ℤ)) * (SP + SR + E * SB)
      = (1 + 2 ^ (-31 : ℤ)) * SP + (1 + 2 ^ (-31 : ℤ)) * SR + (1 + 2 ^ (-31 : ℤ)) * (E * SB) := by ring
  have e2 : (k2 * k2 * k2) * (RD * (1 + 2 ^ (-50 : ℤ)) + SZ * E)
      = (k2 * k2 * k2) * (RD * (1 + 2 ^ (-50 : ℤ))) + (k2 * k2 * k2) * (SZ * E) := by ring
  have e3 : (1 + 5 * u) * (∑ k ∈ Finset.range n, T k * (|(c k).hi.val| + |(c k).lo.val|))
      + (1 + 5 * u) * (∑ k ∈ Finset.range n, T k * (|(c k).ihi.val| + |(c k).ilo.val|)) = (1 + 5 * u) * SP := by
    rw [← mul_add, reim]
  linarith only [reT.2.2, imT.2.2, radle, radsum, rdle, szle, mgle, midle, SPw, final, tt, e1, e2, e3, η0, Q1000_pos]

end Common.Lengths
