import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd04Main
import NSOrbit.Proofs.Rnd109Main

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs
open NSOrbit.Rnd109Main (PushInv)

namespace NSOrbit.LapRnd118A

lemma exists_finite_of_isFin {x : Float64Val} (hx : x.IsFin) :
    ∃ v hv, x = .finite v hv := by
  cases x with
  | finite v hv => exact ⟨v, hv, rfl⟩
  | posInf => exact False.elim hx
  | negInf => exact False.elim hx
  | nan => exact False.elim hx

lemma abs_val_le_omega {x : Float64Val} (hx : x.IsFin) : |x.val| ≤ omegaMax := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hx
  exact hv.2

lemma isUnb_val {x : Float64Val} (hx : x.IsFin) : IsFloat64Unbounded x.val := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hx
  exact hv.1

noncomputable def tw (k : ℤ) : ℝ := (2 : ℝ) ^ k

lemma tw_le {a b : ℤ} (h : a ≤ b) : tw a ≤ tw b := zpow_le_zpow_right₀ (by norm_num) h

lemma tw_lt {a b : ℤ} (h : a < b) : tw a < tw b := zpow_lt_zpow_right₀ (by norm_num) h

lemma tw_pos (a : ℤ) : 0 < tw a := zpow_pos (by norm_num) a

lemma tw_nn (a : ℤ) : 0 ≤ tw a := (tw_pos a).le

lemma tw_add (a b : ℤ) : tw (a + b) = tw a * tw b := by
  unfold tw; exact zpow_add₀ (by norm_num) a b

lemma tw_double (a : ℤ) : tw (a + 1) = 2 * tw a := by
  rw [tw_add, show tw 1 = 2 by unfold tw; exact zpow_one 2, mul_comm]

lemma u_mul_tw (a : ℤ) : u * tw a = tw (a - 53) := by
  rw [show a - 53 = -53 + a by ring, tw_add]; rfl

lemma omega_split : omegaMax + 2 * tw 970 = tw 1024 := by
  have h : 2 * tw 970 = tw 971 := (tw_double 970).symm
  have h' : omegaMax = tw 1024 - tw 971 := rfl
  rw [h, h']; ring

lemma tw_le_omega {k : ℤ} (hk : k ≤ 1023) : tw k ≤ omegaMax := by
  have h1 : tw k ≤ tw 1023 := tw_le hk
  have h2 : tw 1024 = 2 * tw 1023 := tw_double 1023
  have h3 : tw 971 ≤ tw 1023 := tw_le (by norm_num)
  have h4 : omegaMax = tw 1024 - tw 971 := rfl
  linarith

lemma unb_le_omega {y : ℝ} (hy : IsFloat64Unbounded y) (h : |y| < (tw 1024)) :
    |y| ≤ omegaMax := by
  obtain ⟨m, e, hm, _, rfl⟩ := hy
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hm' : |(m : ℝ)| ≤ (2 : ℝ) ^ (53 : ℕ) - 1 := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)] at h ⊢
  have hOm : ((2 : ℝ) ^ (53 : ℕ) - 1) * (tw 971) = omegaMax := by
    unfold omegaMax tw
    rw [sub_mul, one_mul, ← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ h2]; norm_num
  by_cases hle : e ≤ 971
  · exact (mul_le_mul hm' (tw_le hle) (tw_nn e) (by norm_num)).trans_eq hOm
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, e = 972 + (d : ℤ) := ⟨(e - 972).toNat, by omega⟩
    rw [zpow_add₀ h2, zpow_natCast] at h ⊢
    have h52 : |m| * 2 ^ d < 2 ^ 52 := by
      have h1 : (|(m : ℝ)| * 2 ^ d) * (tw 972) < (2 : ℝ) ^ (52 : ℕ) * (tw 972) := by
        calc (|(m : ℝ)| * 2 ^ d) * (tw 972)
            = |(m : ℝ)| * ((tw 972) * 2 ^ d) := by ring
          _ < (tw 1024) := h
          _ = (2 : ℝ) ^ (52 : ℕ) * (tw 972) := by
              unfold tw
              rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ h2]; norm_num
      exact_mod_cast lt_of_mul_lt_mul_right h1 (tw_nn _)
    have h53 : |m| * 2 ^ d * 2 ≤ 2 ^ 53 - 1 := by omega
    have h53r : |(m : ℝ)| * 2 ^ d * 2 ≤ (2 : ℝ) ^ (53 : ℕ) - 1 := by exact_mod_cast h53
    calc |(m : ℝ)| * ((tw 972) * 2 ^ d)
        = (|(m : ℝ)| * 2 ^ d * 2) * (tw 971) := by
          rw [show (972 : ℤ) = 971 + 1 by norm_num, tw_double]; ring
      _ ≤ ((2 : ℝ) ^ (53 : ℕ) - 1) * (tw 971) :=
          mul_le_mul_of_nonneg_right h53r (tw_nn _)
      _ = omegaMax := hOm

lemma rn_le_omega (M : ArithModel) {x : ℝ} (hx : |x| < omegaMax + (tw 970)) :
    |M.rn x| ≤ omegaMax := by
  have h01 := (rnd_01 M).1
  suffices H : ∀ y : ℝ, 0 ≤ y → y < omegaMax + (tw 970) → |M.rn y| ≤ omegaMax by
    rcases le_total 0 x with h0 | h0
    · exact H x h0 (by rwa [abs_of_nonneg h0] at hx)
    · have := H (-x) (neg_nonneg.mpr h0) (by rwa [abs_of_nonpos h0] at hx)
      rwa [h01.2.1, abs_neg] at this
  intro y hy0 hy
  have hUO : IsFloat64Unbounded omegaMax := RoundingBallsAux.isFloat64_omegaMax.1
  have hOm : M.rn omegaMax = omegaMax := h01.2.2.1 _ hUO
  have h0 : M.rn 0 = 0 := h01.2.2.1 0 RoundingBallsAux.isFloat64_zero.1
  have hnn : 0 ≤ M.rn y := h0 ▸ h01.1 hy0
  rw [abs_of_nonneg hnn]
  by_cases hle : y ≤ omegaMax
  · exact hOm ▸ h01.1 hle
  · push Not at hle
    have hn := M.rn_nearest y omegaMax hUO
    rw [abs_sub_comm omegaMax, abs_of_nonneg (by linarith : 0 ≤ y - omegaMax)] at hn
    have h1 : M.rn y < (tw 1024) := by
      have h2 := (le_abs_self _).trans hn
      have h3 := omega_split
      linarith
    have := unb_le_omega (M.rn_mem y) (by rwa [abs_of_nonneg hnn])
    rwa [abs_of_nonneg hnn] at this

lemma round_fin (M : ArithModel) {x : ℝ} (hx : |x| < omegaMax + (tw 970)) :
    ∃ hv, roundRNVal M.rn M.rn_mem x = .finite (M.rn x) hv := by
  have h := rn_le_omega M hx
  exact ⟨⟨M.rn_mem x, h⟩, by simp [roundRNVal, h]⟩

lemma add_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val + b.val| < omegaMax + (tw 970)) :
    (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  obtain ⟨av, hav, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨bv, hbv, rfl⟩ := exists_finite_of_isFin hb
  obtain ⟨hv, he⟩ := round_fin M h
  have : M.add_rn (.finite av hav) (.finite bv hbv) = .finite _ hv := by
    rw [M.add_rn_eq]; exact he
  rw [this]; exact ⟨trivial, rfl⟩

lemma sub_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val - b.val| < omegaMax + (tw 970)) :
    (M.sub_rn a b).IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  obtain ⟨av, hav, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨bv, hbv, rfl⟩ := exists_finite_of_isFin hb
  have h' : |av + -bv| < omegaMax + (tw 970) := by rwa [← sub_eq_add_neg]
  obtain ⟨hv, he⟩ := round_fin M h'
  have : M.sub_rn (.finite av hav) (.finite bv hbv) = .finite _ hv := by
    rw [M.sub_rn_eq]; exact he
  rw [this]; refine ⟨trivial, ?_⟩
  show M.rn (av + -bv) = M.rn (av - bv)
  rw [← sub_eq_add_neg]

lemma rn_abs_le_zpow (M : ArithModel) {x : ℝ} {k : ℤ} (hk : -1074 ≤ k) (hk' : k ≤ 1023)
    (hx : |x| ≤ (2 : ℝ) ^ k) : |M.rn x| ≤ (2 : ℝ) ^ k := by
  have h01 := (rnd_01 M).1
  have hf : M.rn ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
    h01.2.2.1 _ (RoundingBallsAux.isFloat64_zpow k hk hk').1
  rw [abs_le]
  constructor
  · have := h01.1 (neg_le_of_abs_le hx)
    rwa [h01.2.1, hf] at this
  · have := h01.1 (le_of_abs_le hx)
    rwa [hf] at this

theorem sumExact_big (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (hab : |a.val + b.val| < omegaMax + (tw 970))
    (hside : |b.val| ≤ (tw 1000) ∨ |a.val| ≤ (tw 969) ∨
      |a.val| + |b.val| < omegaMax + (tw 970)) :
    (sumExact M a b).1.IsFin ∧ (sumExact M a b).2.IsFin ∧
      (sumExact M a b).1.val = M.rn (a.val + b.val) ∧
      (sumExact M a b).1.val + (sumExact M a b).2.val = a.val + b.val ∧
      |(sumExact M a b).2.val| ≤ u * |a.val + b.val| ∧
      |(sumExact M a b).2.val| ≤ u * |(sumExact M a b).1.val| ∧
      |(sumExact M a b).2.val| ≤ |a.val| ∧ |(sumExact M a b).2.val| ≤ |b.val| := by
  have haU := isUnb_val ha
  have hbU := isUnb_val hb
  have haO := abs_val_le_omega ha
  have h01 := (rnd_01 M).1
  obtain ⟨_, hdmin, hdu, hdr, _⟩ := (rnd_01 M).2.2.2.2 a.val b.val haU hbU
  set d := a.val + b.val - M.rn (a.val + b.val) with hd
  have hda : |d| ≤ |a.val| := hdmin.trans (min_le_left _ _)
  have hdb : |d| ≤ |b.val| := hdmin.trans (min_le_right _ _)
  have h970 := tw_double (969 : ℤ)
  have h971 := tw_double (970 : ℤ)
  have h972 := tw_double (971 : ℤ)
  have h973 := tw_double (972 : ℤ)
  have h1001 := tw_double (1000 : ℤ)
  norm_num only at h970 h971 h972 h973 h1001
  have hp969 := tw_nn (969 : ℤ)
  have hbig : (tw 1001) ≤ omegaMax := tw_le_omega (by norm_num)
  have hsplit := omega_split
  have p969 : (0 : ℝ) < (tw 969) := tw_pos _
  have h971le : (tw 971) ≤ (tw 1000) := tw_le (by norm_num)
  have p1000 : (0 : ℝ) < (tw 1000) := tw_pos _
  have hdsmall : |d| ≤ (tw 971) := by
    refine hdu.trans ?_
    have h1 : |a.val + b.val| ≤ (tw 1024) := by
      have := tw_nn (970 : ℤ); linarith
    have h2 : u * (tw 1024) = (tw 971) := u_mul_tw 1024
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h1 (by unfold u; positivity)

  obtain ⟨hs_fin, hs_val⟩ := add_fin M ha hb hab
  set s := M.add_rn a b with hs
  have hsO := abs_val_le_omega hs_fin
  have hsa : s.val - a.val = b.val - d := by rw [hs_val, hd]; ring
  have hbv_in : |s.val - a.val| < omegaMax + (tw 970) := by
    have h1 : |s.val - a.val| ≤ |s.val| + |a.val| := abs_sub _ _
    have h2 : |b.val - d| ≤ |b.val| + |d| := abs_sub _ _
    rw [hsa] at h1 ⊢
    rcases hside with h | h | h
    · linarith
    · linarith
    · linarith
  obtain ⟨hbv_fin, hbv_val⟩ := sub_fin M hs_fin ha hbv_in
  set bv := M.sub_rn s a with hbv

  set e1 := bv.val - (b.val - d) with he1
  have he1d : |e1| ≤ |d| := by
    have := M.rn_nearest (b.val - d) b.val hbU
    rw [he1, hbv_val, hsa]
    simpa using this
  have hsbv : s.val - bv.val = a.val - e1 := by
    rw [he1, hs_val, hd]; ring
  have hav_in : |s.val - bv.val| < omegaMax + (tw 970) := by
    have h1 : |a.val - e1| ≤ |a.val| + |e1| := abs_sub _ _
    rw [hsbv]
    rcases hside with h | h | h
    · have h2 : |e1| ≤ (tw 969) := by
        have h3 : |b.val - d| ≤ (tw 1001) := by
          have h2' : |b.val - d| ≤ |b.val| + |d| := abs_sub _ _
          linarith
        have h5 : |e1| ≤ max (u * |b.val - d|) (etaMin / 2) := by
          rw [he1, hbv_val, hsa]
          exact ((rnd_01 M).2.2.2.1 (b.val - d)).2
        refine h5.trans (max_le ?_ ?_)
        · have h6 : u * (tw 1001) = (tw 948) := u_mul_tw 1001
          exact ((mul_le_mul_of_nonneg_left h3 (by unfold u; positivity)).trans_eq h6).trans
            (tw_le (by norm_num))
        · have h7 : etaMin ≤ (tw 969) := tw_le (by norm_num)
          have h8 : 0 ≤ etaMin := tw_nn _
          linarith
      linarith
    · linarith
    · linarith
  obtain ⟨hav_fin, hav_val⟩ := sub_fin M hs_fin hbv_fin hav_in
  set av := M.sub_rn s bv with hav
  have haav : |a.val - av.val| ≤ 2 * |d| := by
    have h1 : |av.val - (a.val - e1)| ≤ |e1| := by
      have := M.rn_nearest (a.val - e1) a.val haU
      rw [hav_val, hsbv]
      simpa using this
    have h2 : a.val - av.val = e1 - (av.val - (a.val - e1)) := by ring
    have h3 : |e1 - (av.val - (a.val - e1))| ≤ |e1| + |av.val - (a.val - e1)| := abs_sub _ _
    rw [h2]; linarith
  have hbbv : |b.val - bv.val| ≤ 2 * |d| := by
    have h2 : b.val - bv.val = d - e1 := by rw [he1]; ring
    have h3 : |d - e1| ≤ |d| + |e1| := abs_sub _ _
    rw [h2]; linarith
  have h972O : (tw 973) ≤ omegaMax := tw_le_omega (by norm_num)
  have hp972 := tw_nn (972 : ℤ)
  have hp970 := tw_nn (970 : ℤ)
  have hain : |a.val - av.val| ≤ (tw 972) := by linarith
  have hbin : |b.val - bv.val| ≤ (tw 972) := by linarith
  obtain ⟨hda_fin, hda_val⟩ := sub_fin M ha hav_fin (by linarith)
  obtain ⟨hdb_fin, hdb_val⟩ := sub_fin M hb hbv_fin (by linarith)
  have hdaB : |(M.sub_rn a av).val| ≤ (tw 972) := by
    rw [hda_val]; exact rn_abs_le_zpow M (by norm_num) (by norm_num) hain
  have hdbB : |(M.sub_rn b bv).val| ≤ (tw 972) := by
    rw [hdb_val]; exact rn_abs_le_zpow M (by norm_num) (by norm_num) hbin
  have he_in : |(M.sub_rn a av).val + (M.sub_rn b bv).val| < omegaMax + (tw 970) := by
    have h1 : |(M.sub_rn a av).val + (M.sub_rn b bv).val| ≤
        |(M.sub_rn a av).val| + |(M.sub_rn b bv).val| := abs_add_le _ _
    have h2 := tw_nn (970 : ℤ)
    have h3 : (0 : ℝ) < (tw 970) := tw_pos _
    linarith
  obtain ⟨he_fin, _⟩ := add_fin M hda_fin hdb_fin he_in
  have hp1 : (sumExact M a b).1 = s := rfl
  have hp2 : (sumExact M a b).2 = M.add_rn (M.sub_rn a av) (M.sub_rn b bv) := rfl
  have hfin1 : (sumExact M a b).1.IsFin := hp1 ▸ hs_fin
  have hfin2 : (sumExact M a b).2.IsFin := hp2 ▸ he_fin
  obtain ⟨sv, hsv, hseq⟩ := exists_finite_of_isFin hfin1
  obtain ⟨ev, hev, heeq⟩ := exists_finite_of_isFin hfin2
  obtain ⟨av', _, bv', _, haeq', hbeq', _, hsex, _⟩ :=
    ((rnd_04 M a b).1).2.1 sv hsv ev hev (Prod.ext hseq heeq)
  have hav' : a.val = av' := by rw [haeq']; rfl
  have hbv' : b.val = bv' := by rw [hbeq']; rfl
  have hsum : (sumExact M a b).1.val + (sumExact M a b).2.val = a.val + b.val := by
    rw [hseq, heeq, hav', hbv']; exact hsex
  have hval1 : (sumExact M a b).1.val = M.rn (a.val + b.val) := hp1 ▸ hs_val
  have hval2 : (sumExact M a b).2.val = d := by rw [hd]; linarith
  refine ⟨hfin1, hfin2, hval1, hsum, ?_, ?_, ?_, ?_⟩
  · rw [hval2]; exact hdu
  · rw [hval2, hval1]; exact hdr
  · rw [hval2]; exact hda
  · rw [hval2]; exact hdb

lemma isFloat64Unbounded_neg {x : ℝ} (hx : IsFloat64Unbounded x) :
    IsFloat64Unbounded (-x) := by
  obtain ⟨m, e, hm, he, hval⟩ := hx
  refine ⟨-m, e, ?_, he, ?_⟩
  · simpa using hm
  · rw [hval]; push_cast; ring

lemma isFloat64_int_of_ge_pow52 {x : ℝ} (hx : IsFloat64Unbounded x)
    (hge : (2 : ℝ) ^ (52 : ℤ) ≤ |x|) : ∃ n : ℤ, x = (n : ℝ) := by
  obtain ⟨m, e, hm, _, rfl⟩ := hx
  by_cases he : 0 ≤ e
  · refine ⟨m * (2 : ℤ) ^ e.toNat, ?_⟩
    push_cast
    congr 1
    rw [← zpow_natCast (2 : ℝ) e.toNat, Int.toNat_of_nonneg he]
  · exfalso
    have he' : e ≤ -1 := by omega
    have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
      have : ((|m| : ℤ) : ℝ) < (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by
        exact_mod_cast (show |m| < (2 : ℤ) ^ 53 by omega)
      rw [Int.cast_abs] at this
      exact this.trans_eq (by norm_num)
    have hpow : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he'
    have hlt : |(m : ℝ) * (2 : ℝ) ^ e| < (2 : ℝ) ^ (52 : ℤ) := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      calc |(m : ℝ)| * (2 : ℝ) ^ e
          ≤ |(m : ℝ)| * (2 : ℝ) ^ (-1 : ℤ) := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) :=
            mul_lt_mul_of_pos_right hm' (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
        _ = (2 : ℝ) ^ (52 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    linarith

lemma rn_int_is_int (M : ArithModel) (z : ℤ) : ∃ w : ℤ, M.rn (z : ℝ) = (w : ℝ) := by
  by_cases hsmall : |z| ≤ (2 : ℤ) ^ 53 - 1
  · have hzf : IsFloat64 (z : ℝ) := by
      simpa using isFloat64_dyadic z 0 hsmall (by norm_num) (by norm_num)
    exact ⟨z, (rnd_01 M).1.2.2.1 (z : ℝ) hzf.1⟩
  · have hge_int : (2 : ℤ) ^ 52 ≤ |z| := by omega
    have hge : (2 : ℝ) ^ (52 : ℤ) ≤ |(z : ℝ)| := by
      have : (((2 : ℤ) ^ 52 : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast hge_int
      rw [Int.cast_abs] at this
      rwa [show (((2 : ℤ) ^ 52 : ℤ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) by norm_num] at this
    have hp52 : IsFloat64 ((2 : ℝ) ^ (52 : ℤ)) :=
      RoundingBallsAux.isFloat64_zpow 52 (by norm_num) (by norm_num)
    have hrn_ge : (2 : ℝ) ^ (52 : ℤ) ≤ |M.rn (z : ℝ)| := by
      rcases le_or_gt 0 (z : ℝ) with hz0 | hz0
      · rw [abs_of_nonneg hz0] at hge
        have : (2 : ℝ) ^ (52 : ℤ) ≤ M.rn (z : ℝ) := by
          calc (2 : ℝ) ^ (52 : ℤ) = M.rn ((2 : ℝ) ^ (52 : ℤ)) :=
                ((rnd_01 M).1.2.2.1 _ hp52.1).symm
            _ ≤ M.rn (z : ℝ) := (rnd_01 M).1.1 hge
        exact this.trans (le_abs_self _)
      · rw [abs_of_neg hz0] at hge
        have : M.rn (z : ℝ) ≤ -(2 : ℝ) ^ (52 : ℤ) := by
          calc M.rn (z : ℝ) ≤ M.rn (-((2 : ℝ) ^ (52 : ℤ))) := (rnd_01 M).1.1 (by linarith)
            _ = -((2 : ℝ) ^ (52 : ℤ)) := (rnd_01 M).1.2.2.1 _ (isFloat64Unbounded_neg hp52.1)
        have hneg : (2 : ℝ) ^ (52 : ℤ) ≤ -M.rn (z : ℝ) := by linarith
        exact hneg.trans (neg_le_abs _)
    exact isFloat64_int_of_ge_pow52 (M.rn_mem (z : ℝ)) hrn_ge

lemma pushInv_h_bd {A : ℝ} {i : ℕ} {h m r : Float64Val} {X eSum fSum gSum E F G : ℝ}
    (hinv : PushInv A i h m r X eSum fSum gSum E F G) (hA : 0 ≤ A) (hX : |X| ≤ A) :
    |h.val| ≤ (101 / 100 : ℝ) * A := by
  have h1 : |h.val| ≤ |X| + |eSum| := by
    have : h.val = X - eSum := by linarith [hinv.h_eq]
    rw [this]; exact abs_sub _ _
  have hE_le : E ≤ (1 / 100 : ℝ) * A := by
    have hi : (i : ℝ) ≤ 8 := by exact_mod_cast hinv.hi_le
    have hc : (8 : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) ≤ 1 / 100 := by unfold u; norm_num
    have hcoeff : (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) ≤ 1 / 100 := by
      have hpos : 0 ≤ u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by unfold u; norm_num
      calc (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))
          = (i : ℝ) * (u * (1 + (2 : ℝ) ^ (-49 : ℤ))) := by ring
        _ ≤ 8 * (u * (1 + (2 : ℝ) ^ (-49 : ℤ))) := mul_le_mul_of_nonneg_right hi hpos
        _ = 8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by ring
        _ ≤ 1 / 100 := hc
    exact hinv.E_bd.trans (mul_le_mul_of_nonneg_right hcoeff hA)
  linarith [hinv.e_abs]

lemma pushInv_m_bd {A : ℝ} {i : ℕ} {h m r : Float64Val} {X eSum fSum gSum E F G : ℝ}
    (hinv : PushInv A i h m r X eSum fSum gSum E F G) (hA : 0 ≤ A) :
    |m.val| ≤ (801 / 100 : ℝ) * u * A := by
  have hi : (i : ℝ) ≤ 8 := by exact_mod_cast hinv.hi_le
  have h1 : |m.val| ≤ |eSum| + |fSum| := by
    have : m.val = eSum - fSum := by linarith [hinv.m_eq]
    rw [this]; exact abs_sub _ _
  have hE1 : E ≤ 8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A := by
    have hpos : 0 ≤ u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A := by unfold u; positivity
    exact hinv.E_bd.trans (by
      calc (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A
          = (i : ℝ) * (u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A) := by ring
        _ ≤ 8 * (u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A) := mul_le_mul_of_nonneg_right hi hpos
        _ = 8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A := by ring)
  have hF1 : F ≤ 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by
    have hnat : ((i * (i + 1) : ℕ) : ℝ) / 2 ≤ 36 := by
      have : i * (i + 1) ≤ 72 := by nlinarith [hinv.hi_le]
      have hr : ((i * (i + 1) : ℕ) : ℝ) ≤ 72 := by exact_mod_cast this
      linarith
    have hpos : 0 ≤ u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by unfold u; positivity
    exact hinv.F_bd.trans (by
      calc ((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A
          = (((i * (i + 1) : ℕ) : ℝ) / 2) * (u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) := by ring
        _ ≤ 36 * (u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) := mul_le_mul_of_nonneg_right hnat hpos
        _ = 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by ring)
  have hc : 8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) + 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) ≤
      (801 / 100 : ℝ) * u := by unfold u; norm_num
  have hEF : E + F ≤ (801 / 100 : ℝ) * u * A := by
    calc E + F ≤ (8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) + 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) * A := by
          linarith
      _ ≤ ((801 / 100 : ℝ) * u) * A := mul_le_mul_of_nonneg_right hc hA
      _ = (801 / 100 : ℝ) * u * A := by ring
  linarith [hinv.e_abs, hinv.f_abs]

lemma pushInv_r_bd {A : ℝ} {i : ℕ} {h m r : Float64Val} {X eSum fSum gSum E F G : ℝ}
    (hinv : PushInv A i h m r X eSum fSum gSum E F G) (hA : 0 ≤ A) :
    |r.val| ≤ 37 * u ^ 2 * A := by
  have h1 : |r.val| ≤ |fSum| + |gSum| := by
    have : r.val = fSum - gSum := by linarith [hinv.r_eq]
    rw [this]; exact abs_sub _ _
  have hF1 : F ≤ 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by
    have hnat : ((i * (i + 1) : ℕ) : ℝ) / 2 ≤ 36 := by
      have : i * (i + 1) ≤ 72 := by nlinarith [hinv.hi_le]
      have hr : ((i * (i + 1) : ℕ) : ℝ) ≤ 72 := by exact_mod_cast this
      linarith
    have hpos : 0 ≤ u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by unfold u; positivity
    exact hinv.F_bd.trans (by
      calc ((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A
          = (((i * (i + 1) : ℕ) : ℝ) / 2) * (u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) := by ring
        _ ≤ 36 * (u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) := mul_le_mul_of_nonneg_right hnat hpos
        _ = 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by ring)
  have hG1 : G ≤ 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A := by
    have hnat : ((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 ≤ 120 := by
      have hi := hinv.hi_le
      have h1 : i * (i + 1) ≤ 72 := by nlinarith
      have : i * (i + 1) * (i + 2) ≤ 720 := by nlinarith
      have hr : ((i * (i + 1) * (i + 2) : ℕ) : ℝ) ≤ 720 := by exact_mod_cast this
      linarith
    have hpos : 0 ≤ u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A := by unfold u; positivity
    exact hinv.G_bd.trans (by
      calc ((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A
          = (((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6) * (u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A) := by ring
        _ ≤ 120 * (u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A) := mul_le_mul_of_nonneg_right hnat hpos
        _ = 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A := by ring)
  have hc : 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) + 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) ≤
      37 * u ^ 2 := by unfold u; norm_num
  have hFG : F + G ≤ 37 * u ^ 2 * A := by
    calc F + G ≤ (36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) + 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))) * A := by
          linarith
      _ ≤ (37 * u ^ 2) * A := mul_le_mul_of_nonneg_right hc hA
      _ = 37 * u ^ 2 * A := by ring
  linarith [hinv.f_abs, hinv.g_abs]

lemma pushInv_E_step {A E : ℝ} {i : ℕ} (hi_lt : i < 8) (hA_nn : 0 ≤ A)
    (hE_bd : E ≤ (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A) :
    E + u * (A + E) ≤ ((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A := by
  have hi : (i : ℝ) ≤ 7 := by exact_mod_cast (show i ≤ 7 by omega)
  have hu : 0 ≤ u := by unfold u; positivity
  have hpos : 0 ≤ u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by unfold u; norm_num
  have h7 : 7 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) ≤ (2 : ℝ) ^ (-49 : ℤ) := by unfold u; norm_num
  have hc : (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) ≤ (2 : ℝ) ^ (-49 : ℤ) := by
    calc (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))
        = (i : ℝ) * (u * (1 + (2 : ℝ) ^ (-49 : ℤ))) := by ring
      _ ≤ 7 * (u * (1 + (2 : ℝ) ^ (-49 : ℤ))) := mul_le_mul_of_nonneg_right hi hpos
      _ = 7 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by ring
      _ ≤ (2 : ℝ) ^ (-49 : ℤ) := h7
  have hmul : u * ((i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))) ≤ u * (2 : ℝ) ^ (-49 : ℤ) :=
    mul_le_mul_of_nonneg_left hc hu
  have hcoeff : (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) +
      u * (1 + (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))) ≤
      ((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by push_cast; linarith
  calc E + u * (A + E) = (1 + u) * E + u * A := by ring
    _ ≤ (1 + u) * ((i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A) + u * A :=
        add_le_add (mul_le_mul_of_nonneg_left hE_bd (by linarith : 0 ≤ 1 + u)) le_rfl
    _ = ((i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) +
          u * (1 + (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)))) * A := by ring
    _ ≤ (((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))) * A :=
        mul_le_mul_of_nonneg_right hcoeff hA_nn
    _ = ((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A := by ring

lemma pushInv_F_step {A E' F : ℝ} {i : ℕ} (hi_lt : i < 8) (hA_nn : 0 ≤ A)
    (hE'_bd : E' ≤ ((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A)
    (hF_bd : F ≤ ((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) :
    F + u * (E' + F) ≤ (((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by
  have hi : (i : ℝ) ≤ 7 := by exact_mod_cast (show i ≤ 7 by omega)
  have hu : 0 ≤ u := by unfold u; positivity
  have hstep2 : (1 + u) * F + u * E' ≤
      ((1 + u) * (((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) +
        u * (((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)))) * A := by
    have ha := mul_le_mul_of_nonneg_left hF_bd (by linarith : 0 ≤ 1 + u)
    have hb := mul_le_mul_of_nonneg_left hE'_bd hu
    calc (1 + u) * F + u * E'
        ≤ (1 + u) * (((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) +
          u * (((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A) := add_le_add ha hb
      _ = ((1 + u) * (((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) +
          u * (((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)))) * A := by ring
  have hc : (i : ℝ) * u * (1 + (2 : ℝ) ^ (-47 : ℤ)) + 2 * (2 : ℝ) ^ (-49 : ℤ) ≤
      2 * (2 : ℝ) ^ (-47 : ℤ) := by
    have h7 : 7 * u * (1 + (2 : ℝ) ^ (-47 : ℤ)) + 2 * (2 : ℝ) ^ (-49 : ℤ) ≤
        2 * (2 : ℝ) ^ (-47 : ℤ) := by unfold u; norm_num
    have hpos : 0 ≤ u * (1 + (2 : ℝ) ^ (-47 : ℤ)) := by unfold u; norm_num
    have hmul : (i : ℝ) * (u * (1 + (2 : ℝ) ^ (-47 : ℤ))) ≤
        7 * (u * (1 + (2 : ℝ) ^ (-47 : ℤ))) := mul_le_mul_of_nonneg_right hi hpos
    linarith
  have hpoly : (1 + u) * (((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) +
      u * (((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))) ≤
      (((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) := by
    have hfac : 0 ≤ ((i : ℝ) + 1) / 2 * u ^ 2 := by positivity
    have hdiff := mul_le_mul_of_nonneg_left hc hfac
    push_cast
    have hsub : (((i : ℝ) + 1) * ((i : ℝ) + 2)) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) -
        ((1 + u) * (((i : ℝ) * ((i : ℝ) + 1)) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) +
          u * (((i : ℝ) + 1) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)))) =
        ((i : ℝ) + 1) / 2 * u ^ 2 * (2 * (2 : ℝ) ^ (-47 : ℤ) -
          ((i : ℝ) * u * (1 + (2 : ℝ) ^ (-47 : ℤ)) + 2 * (2 : ℝ) ^ (-49 : ℤ))) := by ring
    linarith
  calc F + u * (E' + F) = (1 + u) * F + u * E' := by ring
    _ ≤ _ := hstep2.trans (mul_le_mul_of_nonneg_right hpoly hA_nn)

lemma pushInv_G_step {A F' G : ℝ} {i : ℕ} (hi_lt : i < 8) (hA_nn : 0 ≤ A)
    (hF'_bd : F' ≤ (((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A)
    (hG_bd : G ≤ ((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A) :
    G + u * (F' + G) ≤
      (((i + 1) * (i + 2) * (i + 3) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A := by
  have hi : (i : ℝ) ≤ 7 := by exact_mod_cast (show i ≤ 7 by omega)
  have hu : 0 ≤ u := by unfold u; positivity
  have hstep2 : (1 + u) * G + u * F' ≤
      ((1 + u) * (((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))) +
        u * ((((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)))) * A := by
    have ha := mul_le_mul_of_nonneg_left hG_bd (by linarith : 0 ≤ 1 + u)
    have hb := mul_le_mul_of_nonneg_left hF'_bd hu
    calc (1 + u) * G + u * F'
        ≤ (1 + u) * (((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A) +
          u * ((((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) := add_le_add ha hb
      _ = ((1 + u) * (((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))) +
          u * ((((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)))) * A := by ring
  have hc : (i : ℝ) * u * (1 + (2 : ℝ) ^ (-46 : ℤ)) + 3 * (2 : ℝ) ^ (-47 : ℤ) ≤
      3 * (2 : ℝ) ^ (-46 : ℤ) := by
    have h7 : 7 * u * (1 + (2 : ℝ) ^ (-46 : ℤ)) + 3 * (2 : ℝ) ^ (-47 : ℤ) ≤
        3 * (2 : ℝ) ^ (-46 : ℤ) := by unfold u; norm_num
    have hpos : 0 ≤ u * (1 + (2 : ℝ) ^ (-46 : ℤ)) := by unfold u; norm_num
    have hmul : (i : ℝ) * (u * (1 + (2 : ℝ) ^ (-46 : ℤ))) ≤
        7 * (u * (1 + (2 : ℝ) ^ (-46 : ℤ))) := mul_le_mul_of_nonneg_right hi hpos
    linarith
  have hpoly : (1 + u) * (((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))) +
      u * ((((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) ≤
      (((i + 1) * (i + 2) * (i + 3) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) := by
    have hfac : 0 ≤ ((i : ℝ) + 1) * ((i : ℝ) + 2) / 6 * u ^ 3 := by positivity
    have hdiff := mul_le_mul_of_nonneg_left hc hfac
    push_cast
    have hsub : (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) / 6 * u ^ 3 *
          (1 + (2 : ℝ) ^ (-46 : ℤ)) -
        ((1 + u) * (((i : ℝ) * ((i : ℝ) + 1) * ((i : ℝ) + 2)) / 6 * u ^ 3 *
            (1 + (2 : ℝ) ^ (-46 : ℤ))) +
          u * ((((i : ℝ) + 1) * ((i : ℝ) + 2)) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)))) =
        ((i : ℝ) + 1) * ((i : ℝ) + 2) / 6 * u ^ 3 * (3 * (2 : ℝ) ^ (-46 : ℤ) -
          ((i : ℝ) * u * (1 + (2 : ℝ) ^ (-46 : ℤ)) + 3 * (2 : ℝ) ^ (-47 : ℤ))) := by ring
    linarith
  calc G + u * (F' + G) = (1 + u) * G + u * F' := by ring
    _ ≤ _ := hstep2.trans (mul_le_mul_of_nonneg_right hpoly hA_nn)

lemma pushInv_EFG_small {A : ℝ} {j : ℕ} (hj : j ≤ 8) (hA_nn : 0 ≤ A) :
    ((j : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A ≤ (1 / 100 : ℝ) * A) ∧
    (((j * (j + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A ≤ (1 / 100 : ℝ) * A) ∧
    (((j * (j + 1) * (j + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A ≤ (1 / 100 : ℝ) * A) := by
  have hjr : (j : ℝ) ≤ 8 := by exact_mod_cast hj
  refine ⟨?_, ?_, ?_⟩
  · have hc : 8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) ≤ 1 / 100 := by unfold u; norm_num
    have hpos : 0 ≤ u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by unfold u; norm_num
    exact mul_le_mul_of_nonneg_right (by
      calc (j : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))
          = (j : ℝ) * (u * (1 + (2 : ℝ) ^ (-49 : ℤ))) := by ring
        _ ≤ 8 * (u * (1 + (2 : ℝ) ^ (-49 : ℤ))) := mul_le_mul_of_nonneg_right hjr hpos
        _ = 8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by ring
        _ ≤ 1 / 100 := hc) hA_nn
  · have hnat : ((j * (j + 1) : ℕ) : ℝ) / 2 ≤ 36 := by
      have : j * (j + 1) ≤ 72 := by nlinarith
      have hr : ((j * (j + 1) : ℕ) : ℝ) ≤ 72 := by exact_mod_cast this
      linarith
    have hc : 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) ≤ 1 / 100 := by unfold u; norm_num
    have hpos : 0 ≤ u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) := by unfold u; positivity
    exact mul_le_mul_of_nonneg_right (by
      calc ((j * (j + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))
          = (((j * (j + 1) : ℕ) : ℝ) / 2) * (u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) := by ring
        _ ≤ 36 * (u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) := mul_le_mul_of_nonneg_right hnat hpos
        _ = 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) := by ring
        _ ≤ 1 / 100 := hc) hA_nn
  · have hnat : ((j * (j + 1) * (j + 2) : ℕ) : ℝ) / 6 ≤ 120 := by
      have h1 : j * (j + 1) ≤ 72 := by nlinarith
      have : j * (j + 1) * (j + 2) ≤ 720 := by nlinarith
      have hr : ((j * (j + 1) * (j + 2) : ℕ) : ℝ) ≤ 720 := by exact_mod_cast this
      linarith
    have hc : 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) ≤ 1 / 100 := by unfold u; norm_num
    have hpos : 0 ≤ u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) := by unfold u; positivity
    exact mul_le_mul_of_nonneg_right (by
      calc ((j * (j + 1) * (j + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))
          = (((j * (j + 1) * (j + 2) : ℕ) : ℝ) / 6) * (u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))) := by ring
        _ ≤ 120 * (u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))) := mul_le_mul_of_nonneg_right hnat hpos
        _ = 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) := by ring
        _ ≤ 1 / 100 := hc) hA_nn

lemma pushInv_step_big (M : ArithModel) {A : ℝ} {i : ℕ}
    {x h m r : Float64Val} {X eSum fSum gSum E F G : ℝ}
    (hinv : PushInv A i h m r X eSum fSum gSum E F G)
    (hi_lt : i < 8) (hA_nn : 0 ≤ A) (hA_hi : A ≤ (tw 1026))
    (hx_fin : x.IsFin)
    (hsum : |h.val + x.val| < omegaMax + (tw 970))
    (hside : |x.val| ≤ (tw 1000) ∨ |h.val| ≤ (tw 969) ∨
      |h.val| + |x.val| < omegaMax + (tw 970))
    (hX'_bd : |X + x.val| ≤ A) :
    let w := JoinSec5B.pushTriple M x h m r
    ∃ eSum' fSum' gSum' E' F' G' : ℝ,
      PushInv A (i + 1) w.1 w.2.1 w.2.2 (X + x.val) eSum' fSum' gSum' E' F' G' ∧
      ((∃ zh zm zr zx : ℤ, h.val = zh ∧ m.val = zm ∧ r.val = zr ∧ x.val = zx) →
        ∃ zh' zm' zr' : ℤ, w.1.val = zh' ∧ w.2.1.val = zm' ∧ w.2.2.val = zr') := by
  intro w
  have hu : 0 ≤ u := by unfold u; positivity
  have hE_le_A : E ≤ (1 / 100 : ℝ) * A := hinv.E_bd.trans (pushInv_EFG_small hinv.hi_le hA_nn).1
  have hF_le_A : F ≤ (1 / 100 : ℝ) * A := hinv.F_bd.trans (pushInv_EFG_small hinv.hi_le hA_nn).2.1
  have hG_le_A : G ≤ (1 / 100 : ℝ) * A := hinv.G_bd.trans (pushInv_EFG_small hinv.hi_le hA_nn).2.2

  have hsum_h_bd : |h.val + x.val| ≤ A + E := by
    have : h.val + x.val = (X + x.val) - eSum := by linarith [hinv.h_eq]
    rw [this]; exact (abs_sub _ _).trans (add_le_add hX'_bd hinv.e_abs)
  obtain ⟨hh1_fin, he_fin, hh1_rn, hh1_ex, he_bd_raw, _, _, _⟩ :=
    sumExact_big M hinv.h_fin hx_fin hsum hside
  set ev := (sumExact M h x).2.val
  have he_abs : |ev| ≤ u * (A + E) := he_bd_raw.trans (mul_le_mul_of_nonneg_left hsum_h_bd hu)
  set E' := E + u * (A + E)
  have hE'_eq : E' ≤ ((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A :=
    pushInv_E_step hi_lt hA_nn hinv.E_bd
  have hE'_le_A : E' ≤ (1 / 100 : ℝ) * A :=
    hE'_eq.trans (pushInv_EFG_small (by omega : i + 1 ≤ 8) hA_nn).1
  have hA50 : (1 / 50 : ℝ) * A < omegaMax + (tw 970) := by
    have h1 : (tw 1026) = 8 * tw 1023 := by
      rw [show (1026 : ℤ) = 1023 + 1 + 1 + 1 by norm_num, tw_double, tw_double, tw_double]; ring
    have h2 : tw 1023 ≤ omegaMax := tw_le_omega le_rfl
    have h3 : (0 : ℝ) < (tw 970) := tw_pos _
    have h4 : (0 : ℝ) ≤ tw 1023 := tw_nn _
    linarith
  have he_small : |ev| ≤ (tw 1000) := by
    have h1 : |ev| ≤ u * (2 * (tw 1026)) :=
      he_abs.trans (mul_le_mul_of_nonneg_left (by linarith [hinv.e_abs, abs_nonneg eSum]) hu)
    have h2 : u * (2 * (tw 1026)) = (tw 974) := by
      rw [← tw_double, u_mul_tw]; rfl
    rw [h2] at h1
    exact h1.trans (tw_le (by norm_num))

  have hsum_m_bd : |m.val + ev| ≤ E' + F := by
    have : m.val + ev = (eSum + ev) - fSum := by linarith [hinv.m_eq]
    rw [this]
    exact (abs_sub _ _).trans (by linarith [abs_add_le eSum ev, hinv.e_abs, he_abs, hinv.f_abs])
  obtain ⟨hm1_fin, hf_fin, hm1_rn, hm1_ex, hf_bd_raw, _, _, _⟩ :=
    sumExact_big M hinv.m_fin he_fin
      (lt_of_le_of_lt (hsum_m_bd.trans (by linarith : E' + F ≤ (1 / 50 : ℝ) * A)) hA50)
      (Or.inl he_small)
  set fv := (sumExact M m (sumExact M h x).2).2.val
  have hf_abs : |fv| ≤ u * (E' + F) := hf_bd_raw.trans (mul_le_mul_of_nonneg_left hsum_m_bd hu)
  set F' := F + u * (E' + F)
  have hF'_bd : F' ≤ (((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A :=
    pushInv_F_step hi_lt hA_nn hE'_eq hinv.F_bd
  have hF'_le_A : F' ≤ (1 / 100 : ℝ) * A :=
    hF'_bd.trans (pushInv_EFG_small (by omega : i + 1 ≤ 8) hA_nn).2.1

  have hsum_r_bd : |r.val + fv| ≤ F' + G := by
    have : r.val + fv = (fSum + fv) - gSum := by linarith [hinv.r_eq]
    rw [this]
    exact (abs_sub _ _).trans (by linarith [abs_add_le fSum fv, hinv.f_abs, hf_abs, hinv.g_abs])
  obtain ⟨rv, hrv, hreq⟩ := exists_finite_of_isFin hinv.r_fin
  obtain ⟨fv', hfv', hfeq⟩ := exists_finite_of_isFin hf_fin
  have hfv_eq : fv' = fv := by dsimp only [fv]; rw [hfeq]; rfl
  have hrv_eq : rv = r.val := by rw [hreq]; rfl
  have hr_in : |rv + fv'| < omegaMax + (tw 970) := by
    rw [hrv_eq, hfv_eq]
    exact lt_of_le_of_lt (hsum_r_bd.trans (by linarith : F' + G ≤ (1 / 50 : ℝ) * A)) hA50
  obtain ⟨r1v, hr1v, hr1_eq, hr1_rn⟩ : ∃ y hy,
      roundRNVal M.rn M.rn_mem (rv + fv') = .finite y hy ∧ y = M.rn (rv + fv') :=
    ⟨_, (round_fin M hr_in).choose, (round_fin M hr_in).choose_spec, rfl⟩
  have hr'_eq : w.2.2 = .finite r1v hr1v := by
    change M.add_rn r (sumExact M m (sumExact M h x).2).2 = _
    rw [hreq, hfeq, M.add_rn_eq]; dsimp only [ieeeAdd]; exact hr1_eq
  have hr1_val_rn : w.2.2.val = M.rn (r.val + fv) := by
    rw [hr'_eq]; show r1v = M.rn (r.val + fv); rw [hr1_rn, hrv_eq, hfv_eq]
  set gv := r.val + fv - w.2.2.val
  have hg_abs : |gv| ≤ u * (F' + G) := by
    have hbd := ((rnd_01 M).2.2.2.2 rv fv' hrv.1 hfv'.1).2.2.1
    rw [hrv_eq, hfv_eq, ← hr1_val_rn] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hsum_r_bd hu)
  set G' := G + u * (F' + G)
  have hG'_bd : G' ≤ (((i + 1) * (i + 2) * (i + 3) : ℕ) : ℝ) / 6 * u ^ 3 *
      (1 + (2 : ℝ) ^ (-46 : ℤ)) * A :=
    pushInv_G_step hi_lt hA_nn hF'_bd hinv.G_bd
  have hw1_eq : w.1 = (sumExact M h x).1 := rfl
  have hw2_eq : w.2.1 = (sumExact M m (sumExact M h x).2).1 := rfl
  refine ⟨eSum + ev, fSum + fv, gSum + gv, E', F', G', ?_, ?_⟩
  · exact
      { hi_le := by omega
        h_fin := hw1_eq ▸ hh1_fin
        m_fin := hw2_eq ▸ hm1_fin
        r_fin := by rw [hr'_eq]; trivial
        h_eq := by rw [hw1_eq]; linarith [hh1_ex, hinv.h_eq]
        m_eq := by rw [hw2_eq]; linarith [hm1_ex, hinv.m_eq]
        r_eq := by dsimp only [gv]; linarith [hinv.r_eq]
        e_abs := (abs_add_le _ _).trans (by linarith [hinv.e_abs, he_abs])
        f_abs := (abs_add_le _ _).trans (by linarith [hinv.f_abs, hf_abs])
        g_abs := (abs_add_le _ _).trans (by linarith [hinv.g_abs, hg_abs])
        E_bd := hE'_eq
        F_bd := hF'_bd
        G_bd := hG'_bd }
  · rintro ⟨zh, zm, zr, zx, hh_z, hm_z, hr_z, hx_z⟩
    obtain ⟨zh', hzh'⟩ := rn_int_is_int M (zh + zx)
    have hh1_z : w.1.val = (zh' : ℝ) := by
      rw [hw1_eq, hh1_rn, hh_z, hx_z, ← Int.cast_add]; exact hzh'
    set ze : ℤ := zh + zx - zh'
    have hev_z : ev = (ze : ℝ) := by
      have hcz : (ze : ℝ) = (zh : ℝ) + (zx : ℝ) - (zh' : ℝ) := by
        dsimp only [ze]; rw [Int.cast_sub, Int.cast_add]
      linarith [hw1_eq ▸ hh1_z, hw1_eq ▸ hh1_ex, hh_z, hx_z, hcz]
    obtain ⟨zm', hzm'⟩ := rn_int_is_int M (zm + ze)
    have hm1_z : w.2.1.val = (zm' : ℝ) := by
      rw [hw2_eq, hm1_rn, hm_z, show (sumExact M h x).2.val = ev from rfl, hev_z, ← Int.cast_add]
      exact hzm'
    set zf : ℤ := zm + ze - zm'
    have hfv_z : fv = (zf : ℝ) := by
      have hcz : (zf : ℝ) = (zm : ℝ) + (ze : ℝ) - (zm' : ℝ) := by
        dsimp only [zf]; rw [Int.cast_sub, Int.cast_add]
      linarith [hw2_eq ▸ hm1_z, hw2_eq ▸ hm1_ex, hm_z, hev_z, hcz]
    obtain ⟨zr', hzr'⟩ := rn_int_is_int M (zr + zf)
    have hr1_z : w.2.2.val = (zr' : ℝ) := by
      rw [hr1_val_rn, hr_z, hfv_z, ← Int.cast_add]; exact hzr'
    exact ⟨zh', zm', zr', hh1_z, hm1_z, hr1_z⟩

lemma finish_four_big (M : ArithModel) (h m r : Float64Val)
    {A X g2 : ℝ} (hA_nn : 0 ≤ A) (hA_hi : A ≤ (tw 1026))
    (hX : |X| ≤ omegaMax + tw 970 - tw 940 + 16)
    (hh_fin : h.IsFin) (hm_fin : m.IsFin) (hr_fin : r.IsFin)
    (hsum : h.val + m.val + r.val = X - g2)
    (hg2_bd : |g2| ≤ 121 * u ^ 3 * A)
    (hh_bd : |h.val| ≤ (101 / 100 : ℝ) * A)
    (hm_bd : |m.val| ≤ (801 / 100 : ℝ) * u * A)
    (hr_bd : |r.val| ≤ 37 * u ^ 2 * A) :
    let mt := sumExact M m r
    let ht := sumExact M h mt.1
    let lt := sumExact M ht.2 mt.2
    let o := sumExact M ht.1 lt.1
    o.1.IsFin ∧ o.2.IsFin ∧ lt.2.IsFin ∧
      |o.1.val + o.2.val + lt.2.val - X| ≤ 121 * u ^ 3 * A ∧
      |o.1.val + o.2.val - X| ≤ (6 / 5 : ℝ) * u ^ 2 * |o.1.val| + (2 : ℝ) ^ (-151 : ℤ) * A ∧
      |o.2.val| ≤ u * |o.1.val| := by
  intro mt ht lt o
  have hXb : |X| + (tw 932) < omegaMax + (tw 970) := by
    have h3 : (16 : ℝ) < (tw 932) := by
      have : (2 : ℝ) ^ (5 : ℤ) ≤ (tw 932) := tw_le (by norm_num)
      norm_num only at this
      linarith
    have h4 : (2 : ℝ) * (tw 932) < (tw 940) := by
      rw [← tw_double]; exact tw_lt (by norm_num)
    linarith
  have hbigO : (tw 1001) ≤ omegaMax := tw_le_omega (by norm_num)
  have hp970 := tw_nn (970 : ℤ)
  have hlt_of : ∀ {y : ℝ}, |y| ≤ (tw 1000) → |y| < omegaMax + (tw 970) := by
    intro y hy
    have h1 : (tw 1000) < (tw 1001) := tw_lt (by norm_num)
    linarith
  have huA : ∀ {c : ℝ} (k : ℕ) (e : ℤ), c * u ^ k ≤ (2 : ℝ) ^ e → 0 ≤ c * u ^ k →
      c * u ^ k * A ≤ (2 : ℝ) ^ (e + 1026) := by
    intro c k e h h0
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_mul h hA_hi hA_nn (tw_nn _)

  have hmt_sum_bd : |m.val + r.val| ≤ (802 / 100 : ℝ) * u * A := by
    have hc : (801 / 100 : ℝ) * u + 37 * u ^ 2 ≤ (802 / 100 : ℝ) * u := by unfold u; norm_num
    calc |m.val + r.val| ≤ |m.val| + |r.val| := abs_add_le _ _
      _ ≤ ((801 / 100 : ℝ) * u + 37 * u ^ 2) * A := by linarith [hm_bd, hr_bd]
      _ ≤ ((802 / 100 : ℝ) * u) * A := mul_le_mul_of_nonneg_right hc hA_nn
      _ = (802 / 100 : ℝ) * u * A := by ring
  have hr_small : |r.val| ≤ (tw 1000) := by
    have h1 := huA (c := 37) 2 (-100) (by unfold u; norm_num) (by unfold u; positivity)
    exact hr_bd.trans (h1.trans (tw_le (by norm_num)))
  have hmt_small : |m.val + r.val| ≤ (tw 977) := by
    have h1 := huA (c := 802 / 100) 1 (-49) (by unfold u; norm_num) (by unfold u; positivity)
    rw [pow_one] at h1
    exact hmt_sum_bd.trans (h1.trans (tw_le (by norm_num)))
  obtain ⟨hmt1_fin, hmt2_fin, hmt1_rn, hmt_ex, _, hmt2_bd, _, _⟩ :=
    sumExact_big M hm_fin hr_fin (hlt_of (hmt_small.trans (tw_le (by norm_num)))) (Or.inl hr_small)
  have hm'_bd : |mt.1.val| ≤ (803 / 100 : ℝ) * u * A := by
    have hd : |m.val + r.val - mt.1.val| ≤ u * |m.val + r.val| := by
      rw [hmt1_rn]
      obtain ⟨av, hav, haeq⟩ := exists_finite_of_isFin hm_fin
      obtain ⟨bv, hbv, hbeq⟩ := exists_finite_of_isFin hr_fin
      rw [haeq, hbeq]
      exact ((rnd_01 M).2.2.2.2 av bv hav.1 hbv.1).2.2.1
    have htri : |mt.1.val| ≤ (1 + u) * |m.val + r.val| := by
      have h1 : |mt.1.val| ≤ |m.val + r.val| + |m.val + r.val - mt.1.val| := by
        have heq : mt.1.val = (m.val + r.val) - (m.val + r.val - mt.1.val) := by ring
        calc |mt.1.val| = |(m.val + r.val) - (m.val + r.val - mt.1.val)| := congrArg abs heq
          _ ≤ |m.val + r.val| + |m.val + r.val - mt.1.val| := abs_sub _ _
      linarith
    have hc : (1 + u) * ((802 / 100 : ℝ) * u) ≤ (803 / 100 : ℝ) * u := by unfold u; norm_num
    calc |mt.1.val| ≤ (1 + u) * ((802 / 100 : ℝ) * u * A) :=
          htri.trans (mul_le_mul_of_nonneg_left hmt_sum_bd (by unfold u; positivity))
      _ = ((1 + u) * ((802 / 100 : ℝ) * u)) * A := by ring
      _ ≤ ((803 / 100 : ℝ) * u) * A := mul_le_mul_of_nonneg_right hc hA_nn
      _ = (803 / 100 : ℝ) * u * A := by ring

  have hm'_le_A : |mt.1.val| ≤ A := by
    have hc : (803 / 100 : ℝ) * u ≤ 1 := by unfold u; norm_num
    exact hm'_bd.trans ((mul_le_mul_of_nonneg_right hc hA_nn).trans_eq (one_mul A))
  have hmt1_small : |mt.1.val| ≤ (tw 977) := by
    have h1 := huA (c := 803 / 100) 1 (-49) (by unfold u; norm_num) (by unfold u; positivity)
    rw [pow_one] at h1
    exact hm'_bd.trans (h1.trans (tw_le (by norm_num)))
  have hmt2_small : |mt.2.val| ≤ (tw 924) := by
    have h1 : u * (tw 977) = (tw 924) := u_mul_tw 977
    rw [← h1]; exact hmt2_bd.trans (mul_le_mul_of_nonneg_left hmt1_small (by unfold u; positivity))
  have hg2_small : |g2| ≤ (tw 900) := by
    have h1 := huA (c := 121) 3 (-150) (by unfold u; norm_num) (by unfold u; positivity)
    exact hg2_bd.trans (h1.trans (tw_le (by norm_num)))
  have h960 : (tw 924) + (tw 900) + (tw 930) ≤ (tw 932) := by
    have h1 : (tw 924) ≤ (tw 930) := tw_le (by norm_num)
    have h2 : (tw 900) ≤ (tw 930) := tw_le (by norm_num)
    have h3 : (tw 932) = 2 * (2 * tw 930) := by
      rw [show (932 : ℤ) = 930 + 1 + 1 by norm_num, tw_double, tw_double]
    have h5 := tw_nn (930 : ℤ)
    linarith
  have hht_in : |h.val + mt.1.val| < omegaMax + (tw 970) := by
    have h1 : h.val + mt.1.val = X - g2 - mt.2.val := by linarith [hmt_ex, hsum]
    have h2 : |X - g2 - mt.2.val| ≤ |X| + |g2| + |mt.2.val| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have h3 := tw_nn (930 : ℤ)
    rw [h1]; linarith
  obtain ⟨hht1_fin, hht2_fin, hht1_rn, hht_ex, _, hht2_bd, _, _⟩ :=
    sumExact_big M hh_fin hmt1_fin hht_in (Or.inl (hmt1_small.trans (tw_le (by norm_num))))
  have hh'_le_4A : |ht.1.val| ≤ 4 * A := by
    have hd : |h.val + mt.1.val - ht.1.val| ≤ u * |h.val + mt.1.val| := by
      rw [hht1_rn]
      obtain ⟨av, hav, haeq⟩ := exists_finite_of_isFin hh_fin
      obtain ⟨bv, hbv, hbeq⟩ := exists_finite_of_isFin hmt1_fin
      rw [haeq, hbeq]
      exact ((rnd_01 M).2.2.2.2 av bv hav.1 hbv.1).2.2.1
    have htri : |ht.1.val| ≤ (1 + u) * |h.val + mt.1.val| := by
      have h1 : |ht.1.val| ≤ |h.val + mt.1.val| + |h.val + mt.1.val - ht.1.val| := by
        have heq : ht.1.val = (h.val + mt.1.val) - (h.val + mt.1.val - ht.1.val) := by ring
        calc |ht.1.val| = |(h.val + mt.1.val) - (h.val + mt.1.val - ht.1.val)| := congrArg abs heq
          _ ≤ |h.val + mt.1.val| + |h.val + mt.1.val - ht.1.val| := abs_sub _ _
      linarith
    have hsum_hmt : |h.val + mt.1.val| ≤ 3 * A :=
      (abs_add_le _ _).trans (by linarith [hh_bd, hm'_le_A])
    have hu : (1 + u) * 3 ≤ 4 := by unfold u; norm_num
    calc |ht.1.val| ≤ (1 + u) * (3 * A) :=
          htri.trans (mul_le_mul_of_nonneg_left hsum_hmt (by unfold u; positivity))
      _ = ((1 + u) * 3) * A := by ring
      _ ≤ 4 * A := mul_le_mul_of_nonneg_right hu hA_nn

  have ht1_le_A : |mt.2.val| ≤ A := by
    have hc : u ≤ 1 := by unfold u; norm_num
    exact hmt2_bd.trans ((mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (by linarith [hm'_le_A]))
  have ht2_le_A : |ht.2.val| ≤ A := by
    have hc : 4 * u ≤ 1 := by unfold u; norm_num
    calc |ht.2.val| ≤ u * |ht.1.val| := hht2_bd
      _ ≤ u * (4 * A) := mul_le_mul_of_nonneg_left hh'_le_4A (by unfold u; positivity)
      _ = (4 * u) * A := by ring
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right hc hA_nn
      _ = A := one_mul A
  have hht2_small : |ht.2.val| ≤ (tw 971) := by
    have h1 : |ht.1.val| ≤ (tw 1024) := by
      have h2 := abs_val_le_omega hht1_fin
      have h3 := omega_split
      linarith
    have h4 : u * (tw 1024) = (tw 971) := u_mul_tw 1024
    rw [← h4]
    exact hht2_bd.trans (mul_le_mul_of_nonneg_left h1 (by unfold u; positivity))
  have hlt_sum_small : |ht.2.val + mt.2.val| ≤ (tw 972) := by
    have h1 : (tw 924) ≤ (tw 971) := tw_le (by norm_num)
    have h2 : (2 : ℝ) * (tw 971) = (tw 972) := by rw [← tw_double]; norm_num
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨hlt1_fin, hlt2_fin, _, hlt_ex, hlt2_bd, _, _, _⟩ :=
    sumExact_big M hht2_fin hmt2_fin (hlt_of (hlt_sum_small.trans (tw_le (by norm_num))))
      (Or.inl (hmt2_small.trans (tw_le (by norm_num))))

  have hlo'_bd : |lt.1.val| ≤ (1 + u) * (|ht.2.val| + |mt.2.val|) := by
    have h1 : |lt.1.val| ≤ |ht.2.val + mt.2.val| + |lt.2.val| := by
      have heq : lt.1.val = (ht.2.val + mt.2.val) - lt.2.val := by linarith [hlt_ex]
      calc |lt.1.val| = |(ht.2.val + mt.2.val) - lt.2.val| := by rw [heq]
        _ ≤ |ht.2.val + mt.2.val| + |lt.2.val| := abs_sub _ _
    have h2 : |ht.2.val + mt.2.val| ≤ |ht.2.val| + |mt.2.val| := abs_add_le _ _
    have h3 : |lt.2.val| ≤ u * (|ht.2.val| + |mt.2.val|) :=
      hlt2_bd.trans (mul_le_mul_of_nonneg_left h2 (by unfold u; positivity))
    linarith
  have hlo'_le_3A : |lt.1.val| ≤ 3 * A := by
    have hu : (1 + u) * 2 ≤ 3 := by unfold u; norm_num
    calc |lt.1.val| ≤ (1 + u) * (2 * A) :=
          hlo'_bd.trans (mul_le_mul_of_nonneg_left (by linarith [ht1_le_A, ht2_le_A]) (by unfold u; positivity))
      _ = ((1 + u) * 2) * A := by ring
      _ ≤ 3 * A := mul_le_mul_of_nonneg_right hu hA_nn
  have hlt2_small : |lt.2.val| ≤ (tw 930) := by
    have h1 : u * (tw 972) = (tw 919) := u_mul_tw 972
    have h2 : |lt.2.val| ≤ tw 919 := by
      rw [← h1]
      exact hlt2_bd.trans (mul_le_mul_of_nonneg_left hlt_sum_small (by unfold u; positivity))
    exact h2.trans (tw_le (by norm_num))
  have hlt1_small : |lt.1.val| ≤ (tw 1000) := by
    have h1 : lt.1.val = (ht.2.val + mt.2.val) - lt.2.val := by linarith [hlt_ex]
    have h2 : (tw 930) ≤ (tw 972) := tw_le (by norm_num)
    have h3 : (2 : ℝ) * (tw 972) = (tw 973) := by rw [← tw_double]; norm_num
    have h4 : |lt.1.val| ≤ (tw 973) := by
      rw [h1]; exact (abs_sub _ _).trans (by linarith)
    exact h4.trans (tw_le (by norm_num))
  have ho_in : |ht.1.val + lt.1.val| < omegaMax + (tw 970) := by
    have h1 : ht.1.val + lt.1.val = X - g2 - lt.2.val := by linarith [hmt_ex, hht_ex, hlt_ex, hsum]
    have h2 : |X - g2 - lt.2.val| ≤ |X| + |g2| + |lt.2.val| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have h3 := tw_nn (924 : ℤ)
    rw [h1]; linarith
  obtain ⟨ho1_fin, ho2_fin, _, ho_ex, _, ho2_bd, _, _⟩ :=
    sumExact_big M hht1_fin hlt1_fin ho_in (Or.inl hlt1_small)
  have hexact3 : o.1.val + o.2.val + lt.2.val = h.val + m.val + r.val := by
    linarith [ho_ex, hlt_ex, hht_ex, hmt_ex]
  have hclaim1 : |o.1.val + o.2.val + lt.2.val - X| ≤ 121 * u ^ 3 * A := by
    have hdiff : o.1.val + o.2.val + lt.2.val - X = -g2 := by linarith [hexact3, hsum]
    rw [hdiff, abs_neg]; exact hg2_bd
  have ho3_bd : |lt.2.val| ≤ u ^ 2 * (|ht.1.val| + |mt.1.val|) := by
    have h1 : |lt.2.val| ≤ u * (|ht.2.val| + |mt.2.val|) :=
      hlt2_bd.trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by unfold u; positivity))
    have h2 : |ht.2.val| + |mt.2.val| ≤ u * (|ht.1.val| + |mt.1.val|) := by linarith [hht2_bd, hmt2_bd]
    exact h1.trans (by
      calc u * (|ht.2.val| + |mt.2.val|) ≤ u * (u * (|ht.1.val| + |mt.1.val|)) :=
            mul_le_mul_of_nonneg_left h2 (by unfold u; positivity)
        _ = u ^ 2 * (|ht.1.val| + |mt.1.val|) := by ring)
  have hclaim2 : |o.1.val + o.2.val - X| ≤
      (6 / 5 : ℝ) * u ^ 2 * |o.1.val| + (2 : ℝ) ^ (-151 : ℤ) * A := by
    have hsplit : |o.1.val + o.2.val - X| ≤ |o.1.val + o.2.val + lt.2.val - X| + |lt.2.val| := by
      have heq : o.1.val + o.2.val - X = (o.1.val + o.2.val + lt.2.val - X) - lt.2.val := by ring
      calc |o.1.val + o.2.val - X| = |(o.1.val + o.2.val + lt.2.val - X) - lt.2.val| := by rw [heq]
        _ ≤ |o.1.val + o.2.val + lt.2.val - X| + |lt.2.val| := abs_sub _ _
    have hu2 : 0 ≤ u ^ 2 := by unfold u; positivity
    by_cases hcase : |mt.1.val| ≤ |ht.1.val| / 8
    · have ho3_h : |lt.2.val| ≤ (9 / 8 : ℝ) * u ^ 2 * |ht.1.val| := by
        calc |lt.2.val| ≤ u ^ 2 * (|ht.1.val| + |mt.1.val|) := ho3_bd
          _ ≤ u ^ 2 * ((9 / 8 : ℝ) * |ht.1.val|) := mul_le_mul_of_nonneg_left (by linarith) hu2
          _ = (9 / 8 : ℝ) * u ^ 2 * |ht.1.val| := by ring
      have hlo'_h : |lt.1.val| ≤ 2 * u * |ht.1.val| := by
        have h2 : |ht.2.val| + |mt.2.val| ≤ (9 / 8 : ℝ) * u * |ht.1.val| := by
          calc |ht.2.val| + |mt.2.val| ≤ u * (|ht.1.val| + |mt.1.val|) := by linarith [hht2_bd, hmt2_bd]
            _ ≤ u * ((9 / 8 : ℝ) * |ht.1.val|) := mul_le_mul_of_nonneg_left (by linarith) (by unfold u; positivity)
            _ = (9 / 8 : ℝ) * u * |ht.1.val| := by ring
        have hc : (1 + u) * ((9 / 8 : ℝ) * u) ≤ 2 * u := by unfold u; norm_num
        calc |lt.1.val| ≤ (1 + u) * (|ht.2.val| + |mt.2.val|) := hlo'_bd
          _ ≤ (1 + u) * ((9 / 8 : ℝ) * u * |ht.1.val|) := mul_le_mul_of_nonneg_left h2 (by unfold u; positivity)
          _ = ((1 + u) * ((9 / 8 : ℝ) * u)) * |ht.1.val| := by ring
          _ ≤ (2 * u) * |ht.1.val| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
          _ = 2 * u * |ht.1.val| := by ring
      have hhi_lo : (1 - 2 * u) * |ht.1.val| ≤ (1 + u) * |o.1.val| := by
        have h1 : |ht.1.val| - |lt.1.val| ≤ |ht.1.val + lt.1.val| := by
          have := abs_sub_abs_le_abs_sub ht.1.val (-lt.1.val)
          simpa using this
        have h2 : |ht.1.val + lt.1.val| ≤ |o.1.val| + |o.2.val| := by
          rw [← ho_ex]; exact abs_add_le _ _
        linarith [ho2_bd]
      have h98_le : (9 / 8 : ℝ) * |ht.1.val| ≤ (6 / 5 : ℝ) * |o.1.val| := by
        have hc : (9 / 8 : ℝ) * (1 + u) ≤ (6 / 5 : ℝ) * (1 - 2 * u) := by unfold u; norm_num
        have h1u : (0 : ℝ) < 1 + u := by unfold u; norm_num
        have hmul : (9 / 8 : ℝ) * (1 + u) * |ht.1.val| ≤ (6 / 5 : ℝ) * (1 + u) * |o.1.val| := by
          calc (9 / 8 : ℝ) * (1 + u) * |ht.1.val|
              ≤ (6 / 5 : ℝ) * (1 - 2 * u) * |ht.1.val| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
            _ = (6 / 5 : ℝ) * ((1 - 2 * u) * |ht.1.val|) := by ring
            _ ≤ (6 / 5 : ℝ) * ((1 + u) * |o.1.val|) := mul_le_mul_of_nonneg_left hhi_lo (by norm_num)
            _ = (6 / 5 : ℝ) * (1 + u) * |o.1.val| := by ring
        have : (1 + u) * ((9 / 8 : ℝ) * |ht.1.val|) ≤ (1 + u) * ((6 / 5 : ℝ) * |o.1.val|) := by linarith
        exact le_of_mul_le_mul_left this h1u
      have ho3_out : |lt.2.val| ≤ (6 / 5 : ℝ) * u ^ 2 * |o.1.val| := by
        calc |lt.2.val| ≤ u ^ 2 * ((9 / 8 : ℝ) * |ht.1.val|) := by linarith [ho3_h]
          _ ≤ u ^ 2 * ((6 / 5 : ℝ) * |o.1.val|) := mul_le_mul_of_nonneg_left h98_le hu2
          _ = (6 / 5 : ℝ) * u ^ 2 * |o.1.val| := by ring
      have h121 : 121 * u ^ 3 ≤ (2 : ℝ) ^ (-151 : ℤ) := by unfold u; norm_num
      have h121A : 121 * u ^ 3 * A ≤ (2 : ℝ) ^ (-151 : ℤ) * A := mul_le_mul_of_nonneg_right h121 hA_nn
      calc |o.1.val + o.2.val - X|
          ≤ |o.1.val + o.2.val + lt.2.val - X| + |lt.2.val| := hsplit
        _ ≤ (2 : ℝ) ^ (-151 : ℤ) * A + (6 / 5 : ℝ) * u ^ 2 * |o.1.val| :=
            add_le_add (hclaim1.trans h121A) ho3_out
        _ = (6 / 5 : ℝ) * u ^ 2 * |o.1.val| + (2 : ℝ) ^ (-151 : ℤ) * A := add_comm _ _
    · push Not at hcase
      have hsum_mh : |ht.1.val| + |mt.1.val| ≤ 73 * u * A := by
        have hc : (9 : ℝ) * ((803 / 100 : ℝ) * u) ≤ 73 * u := by unfold u; norm_num
        calc |ht.1.val| + |mt.1.val| ≤ 9 * |mt.1.val| := by linarith
          _ ≤ 9 * ((803 / 100 : ℝ) * u * A) := by linarith [hm'_bd]
          _ = (9 * ((803 / 100 : ℝ) * u)) * A := by ring
          _ ≤ (73 * u) * A := mul_le_mul_of_nonneg_right hc hA_nn
          _ = 73 * u * A := by ring
      have ho3_A : |lt.2.val| ≤ 73 * u ^ 3 * A := by
        calc |lt.2.val| ≤ u ^ 2 * (73 * u * A) := ho3_bd.trans (mul_le_mul_of_nonneg_left hsum_mh hu2)
          _ = 73 * u ^ 3 * A := by ring
      have h194 : 194 * u ^ 3 ≤ (2 : ℝ) ^ (-151 : ℤ) := by unfold u; norm_num
      have h194A : 194 * u ^ 3 * A ≤ (2 : ℝ) ^ (-151 : ℤ) * A := mul_le_mul_of_nonneg_right h194 hA_nn
      have hnonneg : 0 ≤ (6 / 5 : ℝ) * u ^ 2 * |o.1.val| := by positivity
      calc |o.1.val + o.2.val - X|
          ≤ |o.1.val + o.2.val + lt.2.val - X| + |lt.2.val| := hsplit
        _ ≤ 121 * u ^ 3 * A + 73 * u ^ 3 * A := add_le_add hclaim1 ho3_A
        _ = 194 * u ^ 3 * A := by ring
        _ ≤ (2 : ℝ) ^ (-151 : ℤ) * A := h194A
        _ ≤ (6 / 5 : ℝ) * u ^ 2 * |o.1.val| + (2 : ℝ) ^ (-151 : ℤ) * A := le_add_of_nonneg_left hnonneg
  exact ⟨ho1_fin, ho2_fin, hlt2_fin, hclaim1, hclaim2, ho2_bd⟩

end NSOrbit.LapRnd118A
