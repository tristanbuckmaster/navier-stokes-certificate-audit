import Mathlib
import NSOrbit.Statements.Rnd1bA
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd03Main
import NSOrbit.Proofs.Rnd31Main

open NSOrbit.Rnd1b

namespace NSOrbit.LapRnd32Main

lemma above_two_zpow (f : ℝ) (e : ℤ) (hf : IsFloat64Unbounded f) (h : (2 : ℝ) ^ e < f) :
    (2 : ℝ) ^ e + (2 : ℝ) ^ (e - 52) ≤ f := by
  obtain ⟨m, k, hm, _, rfl⟩ := hf
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  by_cases hk : e - 52 ≤ k
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = e - 52 + n := ⟨(k - (e - 52)).toNat, by omega⟩
    have hstep : (0 : ℝ) < (2 : ℝ) ^ (e - 52) := by positivity
    have hf : (m : ℝ) * (2 : ℝ) ^ k = ((m * 2 ^ n : ℤ) : ℝ) * (2 : ℝ) ^ (e - 52) := by
      rw [hn, zpow_add₀ h2, zpow_natCast]; push_cast; ring
    have he : (2 : ℝ) ^ e = ((2 ^ 52 : ℤ) : ℝ) * (2 : ℝ) ^ (e - 52) := by
      have : (2 : ℝ) ^ e = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (e - 52) := by
        rw [← zpow_add₀ h2]; congr 1; ring
      rw [this]; norm_num
    rw [hf, he] at h
    have hlt : (2 ^ 52 : ℤ) < m * 2 ^ n := by exact_mod_cast lt_of_mul_lt_mul_right h hstep.le
    have hle : ((2 ^ 52 + 1 : ℤ) : ℝ) ≤ ((m * 2 ^ n : ℤ) : ℝ) := by
      exact_mod_cast (show (2 ^ 52 + 1 : ℤ) ≤ m * 2 ^ n by omega)
    have := mul_le_mul_of_nonneg_right hle hstep.le
    rw [hf, he]
    push_cast at this ⊢
    linarith
  · exfalso
    have hk' : k ≤ e - 53 := by omega
    have hm' : (m : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by
      have : m ≤ 2 ^ 53 := by
        have := (abs_le.mp hm).2
        omega
      have h3 : (m : ℝ) ≤ ((2 ^ 53 : ℤ) : ℝ) := by exact_mod_cast this
      exact le_trans h3 (by norm_num)
    have h1 : (m : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 53) :=
      le_trans (mul_le_mul_of_nonneg_right hm' (by positivity))
        (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hk') (by positivity))
    rw [← zpow_add₀ h2, show (53 : ℤ) + (e - 53) = e by ring] at h1
    linarith

lemma two_zpow_unb (e : ℤ) (he : (-1074 : ℤ) ≤ e) : IsFloat64Unbounded ((2 : ℝ) ^ e) :=
  ⟨1, e, by norm_num, he, by simp⟩

lemma rn_le_two_zpow (M : ArithModel) (e : ℤ) (he : (-1074 : ℤ) ≤ e) (x : ℝ)
    (hx : |x| ≤ (2 : ℝ) ^ e * (1 + (2 : ℝ) ^ (-299 : ℤ))) :
    |M.rn x| ≤ (2 : ℝ) ^ e := by
  obtain ⟨⟨hmono, hodd, _, hnear⟩, _⟩ := rnd_01 M
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  set y : ℝ := (2 : ℝ) ^ e * (1 + (2 : ℝ) ^ (-299 : ℤ)) with hy
  have hstep : (2 : ℝ) ^ e * (2 : ℝ) ^ (-299 : ℤ) = (2 : ℝ) ^ (e - 299) := by
    rw [← zpow_add₀ h2, ← sub_eq_add_neg]
  have hysum : y = (2 : ℝ) ^ e + (2 : ℝ) ^ (e - 299) := by
    rw [hy, mul_add, mul_one, hstep]
  have hry : M.rn y ≤ (2 : ℝ) ^ e := by
    by_contra hcon
    push Not at hcon
    have h1 := above_two_zpow _ e (M.rn_mem y) hcon
    have h3 := hnear y _ (two_zpow_unb e he)
    have h4 : |(2 : ℝ) ^ e - y| = (2 : ℝ) ^ (e - 299) := by
      rw [hysum, sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
    rw [h4] at h3
    have h5 := (abs_le.mp h3).2
    have h6 : (2 : ℝ) ^ (e - 52) = (2 : ℝ) ^ (e - 299) * (2 : ℝ) ^ (247 : ℤ) := by
      rw [← zpow_add₀ h2]; congr 1; ring
    have h7 : (4 : ℝ) ≤ (2 : ℝ) ^ (247 : ℤ) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
        _ ≤ (2 : ℝ) ^ (247 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h8 : (0 : ℝ) < (2 : ℝ) ^ (e - 299) := by positivity
    have h9 := mul_le_mul_of_nonneg_left h7 h8.le
    rw [← h6] at h9
    linarith
  have hxy := abs_le.mp hx
  rw [abs_le]
  constructor
  · have := hmono hxy.1
    rw [hodd] at this
    linarith
  · exact le_trans (hmono hxy.2) hry

lemma heldOfReal_fin (x : ℝ) (h : (heldOfReal x).IsFin) :
    ∃ hx : IsFloat64 x, heldOfReal x = .finite x hx := by
  by_cases hx : IsFloat64 x
  · exact ⟨hx, by unfold heldOfReal; rw [dif_pos hx]⟩
  · exfalso
    unfold heldOfReal at h
    rw [dif_neg hx] at h
    split_ifs at h <;> exact h

lemma part_a (M : ArithModel) (hi lo : Float64Val) (hhi : hi.IsFin)
    (ht : NormalisedTest M hi lo) :
    lo.IsFin ∧
      (|lo.val| ≤ u * |hi.val| ∨
        (|hi.val| < (2 : ℝ) ^ (-969 : ℤ) ∧ |lo.val| ≤ u * |hi.val| + etaMin / 2)) := by
  rcases hi with ⟨h, hh⟩ | _ | _ | _
  · obtain ⟨⟨hmono, hodd, hfix, _⟩, _, _, hrel, _⟩ := rnd_01 M
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have hu : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
    have hupos : 0 < u := by rw [hu]; positivity
    have hu1 : u ≤ 1 := by rw [hu]; norm_num
    have hmem : IsFloat64Unbounded |h| := by
      obtain ⟨m, k, hm, hk, he⟩ := hh.1
      refine ⟨|m|, k, by rwa [abs_abs], hk, ?_⟩
      rw [he, abs_mul, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ k by positivity), Int.cast_abs]
    have hux : 0 ≤ u * |h| := mul_nonneg hupos.le (abs_nonneg _)
    have huxle : u * |h| ≤ |h| := mul_le_of_le_one_left (abs_nonneg _) hu1
    have h0 : M.rn 0 = 0 := by
      have := hodd 0
      rw [neg_zero] at this
      linarith
    have hr0 : 0 ≤ M.rn (u * |h|) := h0 ▸ hmono hux
    have hr1 : M.rn (u * |h|) ≤ |h| := by
      have := hmono huxle
      rwa [hfix _ hmem] at this
    have hrabs : |M.rn (u * |h|)| ≤ omegaMax := by
      rw [abs_of_nonneg hr0]
      exact le_trans hr1 hh.2
    have hmul : M.mul_rn float64Pow2Neg53 (Float64Val.abs (.finite h hh))
        = .finite (M.rn (u * |h|)) ⟨M.rn_mem _, hrabs⟩ := by
      rw [M.mul_rn_eq]
      simp only [float64Pow2Neg53, Float64Val.abs, ieeeMul, roundRNVal, ← hu]
      rw [dif_pos hrabs]
    unfold NormalisedTest at ht
    rw [hmul] at ht
    rcases lo with ⟨l, hl⟩ | _ | _ | _
    · have hle : |l| ≤ M.rn (u * |h|) := ht
      refine ⟨trivial, ?_⟩
      show |l| ≤ u * |h| ∨ (|h| < (2 : ℝ) ^ (-969 : ℤ) ∧ |l| ≤ u * |h| + etaMin / 2)
      by_cases hbig : (2 : ℝ) ^ (-969 : ℤ) ≤ |h|
      · left
        have hex : M.rn (u * |h|) = u * |h| := by
          have h3 := rnd_03 M |h| (-53) hmem (Or.inr (by
            rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
            have : (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (-969 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by
              rw [← zpow_add₀ h2]; norm_num
            rw [this]
            exact mul_le_mul_of_nonneg_right hbig (by positivity)))
          rw [hu, mul_comm]
          exact h3.2
        rwa [hex] at hle
      · push Not at hbig
        right
        refine ⟨hbig, ?_⟩
        have h3 := (hrel (u * |h|)).2
        rw [abs_of_nonneg hux] at h3
        have h4 : u * (u * |h|) ≤ etaMin / 2 := by
          have h5 : u * (u * (2 : ℝ) ^ (-969 : ℤ)) = etaMin / 2 := by
            have h6 : etaMin / 2 = (2 : ℝ) ^ (-1075 : ℤ) := by
              unfold etaMin
              rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ h2]
              ring
            rw [h6, hu, ← zpow_add₀ h2, ← zpow_add₀ h2]
            norm_num
          rw [← h5]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbig.le hupos.le) hupos.le
        have heta : 0 ≤ etaMin / 2 := by unfold etaMin; positivity
        have h7 := (abs_le.mp (le_trans h3 (max_le h4 le_rfl))).2
        linarith
    · exact ht.elim
    · exact ht.elim
    · exact ht.elim
  · exact hhi.elim
  · exact hhi.elim
  · exact hhi.elim

lemma part_b (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (prec : ℕ)
    (v : ArbBall) (x : ℝ) (hi lo : Float64Val)
    (hup : ∀ mid rad : ℝ, 0 ≤ rad → ∀ t : ℝ, |t - mid| ≤ rad → t ≤ L.arbUpper (mid, rad))
    (hflt : ∀ y : ℝ,
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |y| → |L.arbFloat y - y| ≤ 2 * u * |y|) ∧
      (|y| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat y - y| ≤ etaMin))
    (hA : ArbOpsContain A) (hmem : ArbMem x v) (hhi : hi.IsFin) (hlo : lo.IsFin) :
    let rad := arbPairRad M L A prec v hi lo
    (∀ rv hrv, rad = .finite rv hrv → |x - hi.val - lo.val| ≤ rv) ∧
    (|lo.val| ≤ 2 * u * |hi.val| → WeakValidReal ⟨hi, lo, rad⟩ x) := by
  intro rad
  have heta : 0 ≤ etaMin := by unfold etaMin; positivity
  have key : ∀ rv hrv, rad = .finite rv hrv → |x - hi.val - lo.val| ≤ rv := by
    intro rv hrv hr
    have := rnd_31 M L A prec v x hi lo rv hrv hup hflt hA hmem hhi hlo hr
    linarith
  refine ⟨key, fun h2 => ?_⟩
  unfold WeakValidReal
  rcases hr : rad with ⟨rv, hrv⟩ | _ | _ | _
  · have h1 := key rv hrv hr
    rcases hi with ⟨h, hh⟩ | _ | _ | _
    · rcases lo with ⟨l, hl⟩ | _ | _ | _
      · refine ⟨le_trans (abs_nonneg _) h1, ⟨l, hl, rfl, h2⟩, ?_⟩
        show |x - (h + l)| ≤ rv
        rw [← sub_sub]
        exact h1
      · exact hlo.elim
      · exact hlo.elim
      · exact hlo.elim
    · exact hhi.elim
    · exact hhi.elim
    · exact hhi.elim
  · trivial
  · trivial
  · trivial

lemma part_c (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (v : ArbBall)
    (hsub : ArbSubMidRounded A) (hget : ∀ m : ℝ, L.arfGetD m = M.rn m)
    (hv : v.1 = 0 ∨ (2 : ℝ) ^ (-1021 : ℤ) ≤ |v.1|) :
    let b := arbToBall M L A 300 v
    b.hi.IsFin → b.lo.IsFin → |b.lo.val| ≤ u * |b.hi.val| := by
  intro b hbhi hblo
  obtain ⟨⟨hmono, hodd, hfix, _⟩, _, hulp, _, _⟩ := rnd_01 M
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hu : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
  have hhi_eq : b.hi = heldOfReal (M.rn v.1) := by
    show heldOfReal (L.arfGetD v.1) = _
    rw [hget]
  rw [hhi_eq] at hbhi
  obtain ⟨hf, hheld⟩ := heldOfReal_fin _ hbhi
  have hbhi_val : b.hi = .finite (M.rn v.1) hf := hhi_eq.trans hheld
  have hlo_eq : b.lo = heldOfReal (M.rn (A.subFloat 300 v (M.rn v.1)).1) := by
    show (match heldOfReal (L.arfGetD v.1) with
      | .finite h _ => heldOfReal (L.arfGetD (A.subFloat 300 v h).1)
      | _ => .nan) = _
    rw [hget v.1, hheld]
    show heldOfReal (L.arfGetD (A.subFloat 300 v (M.rn v.1)).1) = _
    rw [hget]
  rw [hlo_eq] at hblo
  obtain ⟨hg, hheld2⟩ := heldOfReal_fin _ hblo
  rw [hlo_eq, hheld2, hbhi_val]
  show |M.rn (A.subFloat 300 v (M.rn v.1)).1| ≤ u * |M.rn v.1|
  have hmid := hsub 300 v (M.rn v.1) (by norm_num)
  rw [show (1 : ℤ) - ((300 : ℕ) : ℤ) = -299 by norm_num] at hmid
  set m := (A.subFloat 300 v (M.rn v.1)).1 with hm
  have h0 : M.rn 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linarith
  rcases hv with hv0 | hvbig
  · rw [hv0, h0] at hmid ⊢
    rw [sub_zero, abs_zero, mul_zero, sub_zero] at hmid
    have : m = 0 := abs_nonpos_iff.mp hmid
    rw [this, h0, abs_zero, mul_zero]
  · have hvpos : 0 < |v.1| := lt_of_lt_of_le (by positivity) hvbig
    set j : ℤ := Int.log 2 |v.1| with hj
    have hj1 : (2 : ℝ) ^ j ≤ |v.1| := by
      have := Int.zpow_log_le_self (b := 2) (by norm_num) hvpos
      exact_mod_cast this
    have hj2 : |v.1| < (2 : ℝ) ^ (j + 1) := by
      have := Int.lt_zpow_succ_log_self (b := 2) (R := ℝ) (by norm_num) |v.1|
      exact_mod_cast this
    have hjlow : (-1021 : ℤ) ≤ j := by
      by_contra hcon
      have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (-1021 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    have hue : u * (2 : ℝ) ^ j = (2 : ℝ) ^ (j - 53) := by
      rw [hu, ← zpow_add₀ h2]; congr 1; ring
    have hd : |v.1 - M.rn v.1| ≤ (2 : ℝ) ^ (j - 53) := by
      rw [← hue, abs_sub_comm]
      exact hulp j v.1 (by omega) hj2.le
    have hmabs : |m| ≤ (2 : ℝ) ^ (j - 53) * (1 + (2 : ℝ) ^ (-299 : ℤ)) := by
      have h3 := abs_sub_abs_le_abs_sub m (v.1 - M.rn v.1)
      have hk : (0 : ℝ) ≤ (2 : ℝ) ^ (-299 : ℤ) := by positivity
      have h4 := mul_le_mul_of_nonneg_left hd hk
      rw [mul_add, mul_one, mul_comm ((2 : ℝ) ^ (j - 53))]
      linarith
    have hr := rn_le_two_zpow M (j - 53) (by omega) m hmabs
    have hhige : (2 : ℝ) ^ j ≤ |M.rn v.1| := by
      have h3 : M.rn ((2 : ℝ) ^ j) = (2 : ℝ) ^ j := hfix _ (two_zpow_unb j (by omega))
      rcases le_total 0 v.1 with hs | hs
      · rw [abs_of_nonneg hs] at hj1
        have h4 := hmono hj1
        rw [h3] at h4
        exact le_trans h4 (le_abs_self _)
      · rw [abs_of_nonpos hs] at hj1
        have h4 := hmono hj1
        rw [h3, hodd] at h4
        exact le_trans h4 (neg_le_abs _)
    rw [← hue] at hr
    have hupos : 0 ≤ u := by rw [hu]; positivity
    exact le_trans hr (mul_le_mul_of_nonneg_left hhige hupos)

end NSOrbit.LapRnd32Main

namespace NSOrbit

theorem rnd_32 : RND_32 :=
  ⟨fun M hi lo hhi ht => LapRnd32Main.part_a M hi lo hhi ht,
    fun M L A prec v x hi lo hup hflt hA hmem hhi hlo =>
      LapRnd32Main.part_b M L A prec v x hi lo hup hflt hA hmem hhi hlo,
    fun M L A v _ hsub hget hv => LapRnd32Main.part_c M L A v hsub hget hv⟩

end NSOrbit
