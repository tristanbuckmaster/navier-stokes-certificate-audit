import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd114Main
import NSOrbit.Proofs.LapRnd118A
import NSOrbit.Proofs.LapRnd123Chain

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.OutsideFactsV2
open NSOrbit.LapRnd121Float (u_pos u_le)
open NSOrbit.LapRnd118A (tw tw_le tw_nn tw_pos tw_add)

namespace NSOrbit.LapRnd123Asm

lemma tw_le_omega {k : ℤ} (h : k ≤ 970) : tw k ≤ omegaMax := LapRnd118A.tw_le_omega (by omega)

lemma isF64_tw {k : ℤ} (h1 : -1074 ≤ k) (h2 : k ≤ 970) : IsFloat64 (tw k) := by
  have h := isFloat64_dyadic 1 k (by norm_num) h1 h2
  simpa [tw] using h

lemma sum_mod (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) {A : ℝ}
    (h1 : |a.val| ≤ A) (h2 : |b.val| ≤ A) (hA : A ≤ tw 900) :
    (sumExact M a b).1.IsFin ∧ (sumExact M a b).2.IsFin ∧
      |(sumExact M a b).1.val| ≤ 3 * A ∧ |(sumExact M a b).2.val| ≤ 3 * A ∧
      |(sumExact M a b).2.val| ≤ u * |(sumExact M a b).1.val| := by
  have hu := u_le
  have hu0 := u_pos
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) h1
  have hs : |a.val + b.val| ≤ 2 * A := le_trans (abs_add_le _ _) (by linarith)
  have h900 : 2 * tw 900 ≤ tw 969 := by
    have h := LapRnd118A.tw_double 900
    have h' := tw_le (show (900 + 1 : ℤ) ≤ 969 by norm_num)
    linarith only [h, h']
  have h969 : tw 969 < omegaMax + tw 970 := by
    have h := tw_le_omega (show (969 : ℤ) ≤ 970 by norm_num)
    have h' := tw_pos 970
    linarith
  have hab : |a.val + b.val| < omegaMax + tw 970 := by linarith
  have hside : |b.val| ≤ tw 1000 := by
    have := tw_le (show (900 : ℤ) ≤ 1000 by norm_num)
    linarith
  obtain ⟨f1, f2, e1, e2⟩ := LapRnd118A.sumExact_big M ha hb hab (Or.inl hside)
  have herr : |M.rn (a.val + b.val) - (a.val + b.val)| ≤ u * |a.val + b.val| := by
    obtain ⟨_, _, _, _, htwo⟩ := NSOrbit.rnd_01 M
    have h := (htwo a.val b.val (LapRnd123Chain.val_isFloat ha).1
      (LapRnd123Chain.val_isFloat hb).1).2.2.1
    rw [abs_sub_comm]
    exact h
  have ho1 : |(sumExact M a b).1.val| ≤ (1 + u) * |a.val + b.val| := by
    rw [e1]
    have := abs_add_le (M.rn (a.val + b.val) - (a.val + b.val)) (a.val + b.val)
    rw [sub_add_cancel] at this
    linarith
  have ho2 : |(sumExact M a b).2.val| ≤ u * |a.val + b.val| := by
    have e3 : (sumExact M a b).2.val = -(M.rn (a.val + b.val) - (a.val + b.val)) := by
      rw [← e1]; linarith only [e2.1]
    rw [e3, abs_neg]; exact herr
  have ho3 : |(sumExact M a b).2.val| ≤ u * |(sumExact M a b).1.val| := e2.2.2.1
  have h0 : 0 ≤ |a.val + b.val| := abs_nonneg _
  refine ⟨f1, f2, ?_, ?_, ho3⟩
  · refine le_trans ho1 ?_
    have : (1 + u) * |a.val + b.val| ≤ (1 + 1 / 1000000) * (2 * A) :=
      mul_le_mul (by linarith) hs h0 (by norm_num)
    linarith
  · refine le_trans ho2 ?_
    have : u * |a.val + b.val| ≤ (1 / 1000000) * (2 * A) := mul_le_mul hu hs h0 (by norm_num)
    linarith

lemma add_mod (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) {A : ℝ}
    (h1 : |a.val| ≤ A) (h2 : |b.val| ≤ A) (hA : A ≤ tw 900) :
    (M.add_rn a b).IsFin ∧ |(M.add_rn a b).val| ≤ 3 * A := by
  have h := sum_mod M ha hb h1 h2 hA
  have e : (sumExact M a b).1 = M.add_rn a b := rfl
  rw [e] at h
  exact ⟨h.1, h.2.2.1⟩

lemma extend_mod (M : ArithModel) {h l x y : Float64Val} (hh : h.IsFin) (hl : l.IsFin)
    (hx : x.IsFin) (hy : y.IsFin) (hlh : |l.val| ≤ u * |h.val|) (hyx : |y.val| ≤ u * |x.val|)
    (hb : |h.val| ≤ tw 800) (hxb : |x.val| ≤ tw 800) :
    (extendAdd M h l x y).1.IsFin ∧ (extendAdd M h l x y).2.IsFin ∧
      |(extendAdd M h l x y).1.val + (extendAdd M h l x y).2.val -
          (h.val + l.val + x.val + y.val)| ≤ 3 * u ^ 2 * (1 + 2 * u) * (|h.val| + |x.val|) ∧
      |(extendAdd M h l x y).2.val| ≤ u * |(extendAdd M h l x y).1.val| := by
  have hu := u_le
  have hu0 := u_pos
  set A := tw 800 with hA
  have hA0 : 0 ≤ A := tw_nn _
  have hlb : |l.val| ≤ A := by
    have : u * |h.val| ≤ 1 * A := mul_le_mul (by linarith) hb (abs_nonneg _) (by norm_num)
    linarith
  have hyb : |y.val| ≤ A := by
    have : u * |x.val| ≤ 1 * A := mul_le_mul (by linarith) hxb (abs_nonneg _) (by norm_num)
    linarith
  have h1000 : 2000 * A ≤ tw 900 := by
    have h1 : (2000 : ℝ) ≤ tw 100 := by unfold tw; norm_num
    have h2 : tw 100 * tw 800 = tw 900 := by rw [← tw_add]; norm_num
    rw [← h2]
    exact mul_le_mul_of_nonneg_right h1 hA0
  have hA9 : A ≤ tw 900 := by linarith
  obtain ⟨s1, s2, sb1, sb2, _⟩ := sum_mod M hh hx hb hxb hA9
  obtain ⟨t1, t2, tb1, tb2, _⟩ := sum_mod M hl hy hlb hyb hA9
  have h3A : 3 * A ≤ tw 900 := by linarith
  obtain ⟨e1, eb⟩ := add_mod M s2 t1 sb2 tb1 h3A
  have h9A : 9 * A ≤ tw 900 := by linarith
  have eb' : |(M.add_rn (sumExact M h x).2 (sumExact M l y).1).val| ≤ 9 * A := by linarith
  obtain ⟨v1, v2, vb1, vb2, _⟩ := sum_mod M s1 e1 (by linarith : _ ≤ 9 * A) eb' h9A
  have t2' : |(sumExact M l y).2.val| ≤ 27 * A := by linarith
  have v2' : |(sumExact M (sumExact M h x).1
      (M.add_rn (sumExact M h x).2 (sumExact M l y).1)).2.val| ≤ 27 * A := by linarith
  have h27 : 27 * A ≤ tw 900 := by linarith
  obtain ⟨w1, wb⟩ := add_mod M v2 t2 v2' t2' h27
  have h81 : 81 * A ≤ tw 900 := by linarith
  have vb1' : |(sumExact M (sumExact M h x).1
      (M.add_rn (sumExact M h x).2 (sumExact M l y).1)).1.val| ≤ 81 * A := by linarith
  have wb' := le_trans wb (show 3 * (27 * A) ≤ 81 * A by linarith)
  obtain ⟨o1, o2, _, _, _⟩ := sum_mod M v1 w1 vb1' wb' h81
  have f1 : (extendAdd M h l x y).1.IsFin := o1
  have f2 : (extendAdd M h l x y).2.IsFin := o2
  have r := rnd_114 M h l x y hh hl hx hy hlh hyx f1 f2
  exact ⟨f1, f2, r.1, r.2⟩

lemma add_ru_mod (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (ha0 : 0 ≤ a.val) (hb0 : 0 ≤ b.val) {k : ℤ} (h1 : -1074 ≤ k) (h2 : k ≤ 970)
    (h : a.val + b.val ≤ tw k) :
    (M.add_ru a b).IsFin ∧ a.val + b.val ≤ (M.add_ru a b).val ∧ (M.add_ru a b).val ≤ tw k := by
  obtain ⟨av, hav, rfl⟩ : ∃ v hv, a = .finite v hv := by
    cases a with
    | finite v hv => exact ⟨v, hv, rfl⟩
    | posInf => exact ha.elim
    | negInf => exact ha.elim
    | nan => exact ha.elim
  obtain ⟨bv, hbv, rfl⟩ : ∃ v hv, b = .finite v hv := by
    cases b with
    | finite v hv => exact ⟨v, hv, rfl⟩
    | posInf => exact hb.elim
    | negInf => exact hb.elim
    | nan => exact hb.elim
  change 0 ≤ av at ha0
  change 0 ≤ bv at hb0
  change av + bv ≤ tw k at h
  have hge : av + bv ≤ M.ru (av + bv) := M.ru_ge _
  have hle : M.ru (av + bv) ≤ tw k := M.ru_least _ _ (isF64_tw h1 h2).1 h
  have hin : |M.ru (av + bv)| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith)]
    exact le_trans hle (tw_le_omega h2)
  have e : M.add_ru (.finite av hav) (.finite bv hbv) =
      .finite (M.ru (av + bv)) ⟨M.ru_mem _, hin⟩ := by
    rw [M.add_ru_eq]
    change roundRUVal M.ru M.ru_mem (av + bv) = _
    unfold roundRUVal
    rw [dif_pos hin]
  rw [e]
  exact ⟨trivial, hge, hle⟩

lemma int_repr {x : ℝ} (hx : IsFloat64 x) {z : ℤ} (hz : x = z) :
    ∃ m k : ℤ, |m| ≤ (2 : ℤ) ^ 53 - 1 ∧ 0 ≤ k ∧ x = (m : ℝ) * (2 : ℝ) ^ k := by
  obtain ⟨⟨m, k, hm, _, he⟩, _⟩ := hx
  by_cases hk : 0 ≤ k
  · exact ⟨m, k, hm, hk, he⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
  have h2 : m = z * 2 ^ n := by
    have h3 : (m : ℝ) = (z : ℝ) * (2 : ℝ) ^ n := by
      have h4 : (z : ℝ) = (m : ℝ) * (2 : ℝ) ^ k := by rw [← hz]; exact he
      rw [h4, hn, zpow_neg, zpow_natCast, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), mul_one]
    exact_mod_cast h3
  refine ⟨z, 0, le_trans ?_ hm, le_refl _, by rw [zpow_zero, mul_one, hz]⟩
  rw [h2, abs_mul]
  refine le_mul_of_one_le_right (abs_nonneg _) ?_
  rw [abs_of_nonneg (by positivity)]
  exact one_le_pow₀ (by norm_num)

lemma scale_int (M : ArithModel) {x : Float64Val} (hx : x.IsFin) {z : ℤ} (hz : x.val = z)
    (hb : |x.val| ≤ tw 96) {E : ℤ} (h1 : -700 ≤ E) (h2 : E ≤ 600) :
    (M.mul_rn x (pow2i E)).IsFin ∧ (M.mul_rn x (pow2i E)).val = x.val * (2 : ℝ) ^ E := by
  have hf := LapRnd123Chain.val_isFloat hx
  obtain ⟨m, k, hm, hk, he⟩ := int_repr hf hz
  have hF : IsFloat64 (x.val * (2 : ℝ) ^ E) := by
    by_cases hm0 : m = 0
    · rw [he, hm0]
      have h := isFloat64_dyadic 0 0 (by norm_num) (by norm_num) (by norm_num)
      simpa using h
    have hk96 : k ≤ 96 := by
      by_contra hc
      have h3 : tw 97 ≤ |x.val| := by
        rw [he, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0:ℝ) < 2) k)]
        have h4 : (1 : ℝ) ≤ |(m : ℝ)| := by
          have h5 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
          rw [← Int.cast_abs]; exact_mod_cast h5
        refine le_trans (tw_le (show (97 : ℤ) ≤ k by omega)) ?_
        exact le_mul_of_one_le_left (tw_nn k) h4
      exact absurd (le_trans h3 hb) (not_le.mpr (LapRnd118A.tw_lt (by norm_num)))
    have e : x.val * (2 : ℝ) ^ E = (m : ℝ) * (2 : ℝ) ^ (k + E) := by
      rw [he, mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    rw [e]
    exact isFloat64_dyadic m (k + E) hm (by omega) (by omega)
  have hp := pow2i_eq E (by omega) (by omega)
  obtain ⟨v, hv, rfl⟩ : ∃ v hv, x = .finite v hv := by
    cases x with
    | finite v hv => exact ⟨v, hv, rfl⟩
    | posInf => exact hx.elim
    | negInf => exact hx.elim
    | nan => exact hx.elim
  change IsFloat64 (v * (2 : ℝ) ^ E) at hF
  have hr : M.rn (v * (2 : ℝ) ^ E) = v * (2 : ℝ) ^ E := LapRnd123Chain.rn_float M hF
  have hin : |M.rn (v * (2 : ℝ) ^ E)| ≤ omegaMax := by rw [hr]; exact hF.2
  have hm' : M.mul_rn (.finite v hv) (pow2i E) =
      .finite (M.rn (v * (2 : ℝ) ^ E)) ⟨M.rn_mem _, hin⟩ := by
    rw [hp, M.mul_rn_eq]
    change roundRNVal M.rn M.rn_mem (v * (2 : ℝ) ^ E) = _
    unfold roundRNVal
    rw [dif_pos hin]
  rw [hm']
  exact ⟨trivial, hr⟩

lemma words_spec (M : ArithModel) (N : ℤ) (hN : |N| ≤ (2 : ℤ) ^ 95) :
    (wordsToPair M N).1.IsFin ∧ (wordsToPair M N).2.IsFin ∧
      (wordsToPair M N).1.val + (wordsToPair M N).2.val = (N : ℝ) ∧
      |(wordsToPair M N).2.val| ≤ u * |(wordsToPair M N).1.val| ∧
      |(wordsToPair M N).1.val| ≤ tw 96 ∧
      (∃ z1 z2 : ℤ, (wordsToPair M N).1.val = z1 ∧ (wordsToPair M N).2.val = z2) := by
  have hu := u_le
  have hu0 := u_pos
  set q : ℤ := N / (2 : ℤ) ^ 32 with hq
  set H : ℤ := q / (2 : ℤ) ^ 11 with hH
  set R : ℤ := (q % (2 : ℤ) ^ 11) * (2 : ℤ) ^ 32 + N % (2 : ℤ) ^ 32 with hR
  have hN' := abs_le.mp hN
  have hsum : H * 2 ^ 43 + R = N := by
    rw [hR, hH, hq]; omega
  have hR0 : 0 ≤ R := by rw [hR]; omega
  have hR1 : R < 2 ^ 43 := by rw [hR]; omega
  have hHb : |H| ≤ 2 ^ 53 - 1 := by
    rw [abs_le]; rw [hH, hq]; omega
  have hHF : IsFloat64 (H : ℝ) := by
    have h := isFloat64_dyadic H 0 hHb (by norm_num) (by norm_num)
    simpa using h
  have hH43 : IsFloat64 ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) :=
    isFloat64_dyadic H 43 hHb (by norm_num) (by norm_num)
  have hRF : IsFloat64 (R : ℝ) := by
    have h := isFloat64_dyadic R 0 (by rw [abs_of_nonneg hR0]; omega) (by norm_num) (by norm_num)
    simpa using h
  have hp := pow2i_eq 43 (by norm_num) (by norm_num)
  have hfH : f64 (H : ℝ) = .finite (H : ℝ) hHF := by unfold f64; rw [dif_pos hHF]
  have hfR : f64 (R : ℝ) = .finite (R : ℝ) hRF := by unfold f64; rw [dif_pos hRF]
  have hm : M.mul_rn (f64 (H : ℝ)) (pow2i 43) = .finite ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) hH43 := by
    have hr : M.rn ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) = (H : ℝ) * (2 : ℝ) ^ (43 : ℤ) :=
      LapRnd123Chain.rn_float M hH43
    have hin : |M.rn ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ))| ≤ omegaMax := by rw [hr]; exact hH43.2
    rw [hfH, hp, M.mul_rn_eq]
    change roundRNVal M.rn M.rn_mem ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) = _
    unfold roundRNVal
    rw [dif_pos hin]
    simp only [hr]
  have hw : wordsToPair M N = sumExact M (.finite ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) hH43)
      (.finite (R : ℝ) hRF) := by
    have e : wordsToPair M N = sumExact M (M.mul_rn (f64 (H : ℝ)) (pow2i 43)) (f64 (R : ℝ)) := rfl
    rw [e, hm, hfR]
  have hval : (H : ℝ) * (2 : ℝ) ^ (43 : ℤ) + (R : ℝ) = (N : ℝ) := by
    have h : ((H * 2 ^ 43 + R : ℤ) : ℝ) = (N : ℝ) := by rw [hsum]
    push_cast at h
    rw [show (2 : ℝ) ^ (43 : ℤ) = 8796093022208 by norm_num]
    norm_num at h
    exact h
  have hNr : |(N : ℝ)| ≤ tw 95 := by
    have h : ((|N| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 95 : ℤ) : ℝ) := by exact_mod_cast hN
    rw [Int.cast_abs] at h
    refine le_trans h (le_of_eq ?_)
    unfold tw; norm_num
  have h95 : (2 : ℝ) * tw 95 = tw 96 := by
    have h := LapRnd118A.tw_double 95
    rw [show (95 : ℤ) + 1 = 96 by norm_num] at h
    linarith
  have h95o : tw 96 < omegaMax + tw 970 := by
    have h := tw_le_omega (show (96 : ℤ) ≤ 970 by norm_num)
    have h' := tw_pos 970
    linarith
  have hab : |(H : ℝ) * (2 : ℝ) ^ (43 : ℤ) + (R : ℝ)| < omegaMax + tw 970 := by
    rw [hval]
    have := tw_le (show (95 : ℤ) ≤ 96 by norm_num)
    linarith
  have hside : |(R : ℝ)| ≤ tw 1000 := by
    have h1 : (R : ℝ) ≤ tw 43 := by
      have h : (R : ℝ) ≤ (((2 : ℤ) ^ 43 : ℤ) : ℝ) := by exact_mod_cast hR1.le
      refine le_trans h (le_of_eq ?_)
      unfold tw; norm_num
    rw [abs_of_nonneg (by exact_mod_cast hR0)]
    exact le_trans h1 (tw_le (by norm_num))
  obtain ⟨f1, f2, e1, e2⟩ := LapRnd118A.sumExact_big M
    (a := .finite ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) hH43) (b := .finite (R : ℝ) hRF)
    trivial trivial hab (Or.inl hside)
  change (sumExact M _ _).1.val = M.rn ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ) + (R : ℝ)) at e1
  have e2a : (sumExact M (.finite ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) hH43)
      (.finite (R : ℝ) hRF)).1.val + (sumExact M (.finite ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) hH43)
      (.finite (R : ℝ) hRF)).2.val = (N : ℝ) := by
    rw [← hval]; exact e2.1
  rw [hval] at e1
  rw [hw]
  set o := sumExact M (.finite ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) hH43) (.finite (R : ℝ) hRF) with ho

  have hint : ∃ z1 : ℤ, o.1.val = z1 := by
    rw [e1]
    by_cases hs : |N| ≤ 2 ^ 53 - 1
    · have hNF : IsFloat64 (N : ℝ) := by
        have h := isFloat64_dyadic N 0 hs (by norm_num) (by norm_num)
        simpa using h
      exact ⟨N, LapRnd123Chain.rn_float M hNF⟩
    obtain ⟨m, k, hm1, _, hme⟩ := M.rn_mem (N : ℝ)
    by_cases hk : 0 ≤ k
    · refine ⟨m * 2 ^ k.toNat, ?_⟩
      rw [hme]
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg hk]
    exfalso
    have h52 : |M.rn (N : ℝ)| ≤ (2 : ℝ) ^ 52 := by
      rw [hme, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0:ℝ) < 2) k)]
      have h1 : |(m : ℝ)| ≤ (2 : ℝ) ^ 53 := by
        have h : ((|m| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by
          exact_mod_cast (show |m| ≤ 2 ^ 53 by omega)
        rw [Int.cast_abs] at h
        exact le_trans h (le_of_eq (by norm_num))
      have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      refine le_trans (mul_le_mul h1 h2 (zpow_nonneg (by norm_num) k) (by positivity)) ?_
      norm_num
    have hN53 : (2 : ℝ) ^ 53 ≤ |(N : ℝ)| := by
      have h : (((2 : ℤ) ^ 53 : ℤ) : ℝ) ≤ ((|N| : ℤ) : ℝ) := by
        exact_mod_cast (show (2 : ℤ) ^ 53 ≤ |N| by omega)
      rw [Int.cast_abs] at h
      refine le_trans (le_of_eq (by norm_num)) h
    have h52F : IsFloat64 ((2 : ℝ) ^ (52 : ℤ)) := isF64_tw (by norm_num) (by norm_num)
    have h52N : IsFloat64 (-(2 : ℝ) ^ (52 : ℤ)) := by
      have h := isFloat64_dyadic (-1) 52 (by norm_num) (by norm_num) (by norm_num)
      simpa using h
    have e52 : (2 : ℝ) ^ (52 : ℤ) = (2 : ℝ) ^ 52 := by norm_num
    have r52 := abs_le.mp h52
    rcases le_abs.mp hN53 with hp53 | hn53
    · have h := M.rn_nearest (N : ℝ) _ h52F.1
      have h1 : |(2 : ℝ) ^ (52 : ℤ) - (N : ℝ)| = (N : ℝ) - (2 : ℝ) ^ 52 := by
        rw [abs_sub_comm, e52, abs_of_nonneg]
        have : (2 : ℝ) ^ 52 ≤ (2 : ℝ) ^ 53 := by norm_num
        linarith
      have h2 : (N : ℝ) - M.rn (N : ℝ) ≤ |M.rn (N : ℝ) - N| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have h3 : M.rn (N : ℝ) = (2 : ℝ) ^ 52 := by
        have := r52.2; linarith
      have h4 : (N : ℝ) - (2 : ℝ) ^ 52 ≤ |M.rn (N : ℝ) - N| := by rw [← h3]; exact h2
      exact absurd h3 (by
        intro h5
        exact hk (by
          rw [h5] at hme
          by_contra _
          have h6 : |(m : ℝ) * (2 : ℝ) ^ k| ≤ (2 : ℝ) ^ 52 := by
            rw [← hme, abs_of_nonneg (by positivity)]
          have h7 : |(m : ℝ)| ≤ (2 : ℝ) ^ 53 - 1 := by
            have h : ((|m| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast hm1
            rw [Int.cast_abs] at h
            exact le_trans h (le_of_eq (by norm_num))
          have h8 : (2 : ℝ) ^ 52 = |(m : ℝ) * (2 : ℝ) ^ k| := by
            rw [← hme, abs_of_nonneg (by positivity)]
          have h9 : |(m : ℝ) * (2 : ℝ) ^ k| ≤ ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-1 : ℤ) := by
            rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0:ℝ) < 2) k)]
            exact mul_le_mul h7 (zpow_le_zpow_right₀ (by norm_num) (by omega))
              (zpow_nonneg (by norm_num) k) (by norm_num)
          rw [← h8] at h9
          norm_num at h9))
    · have h := M.rn_nearest (N : ℝ) _ h52N.1
      have h1 : |-(2 : ℝ) ^ (52 : ℤ) - (N : ℝ)| = -(N : ℝ) - (2 : ℝ) ^ 52 := by
        rw [e52, abs_of_nonneg]
        · ring
        have : (2 : ℝ) ^ 52 ≤ (2 : ℝ) ^ 53 := by norm_num
        linarith
      have h2 : M.rn (N : ℝ) - (N : ℝ) ≤ |M.rn (N : ℝ) - N| := le_abs_self _
      have h3 : M.rn (N : ℝ) = -(2 : ℝ) ^ 52 := by
        have := r52.1; linarith
      have h7 : |(m : ℝ)| ≤ (2 : ℝ) ^ 53 - 1 := by
        have h : ((|m| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast hm1
        rw [Int.cast_abs] at h
        exact le_trans h (le_of_eq (by norm_num))
      have h9 : |(m : ℝ) * (2 : ℝ) ^ k| ≤ ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-1 : ℤ) := by
        rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0:ℝ) < 2) k)]
        exact mul_le_mul h7 (zpow_le_zpow_right₀ (by norm_num) (by omega))
          (zpow_nonneg (by norm_num) k) (by norm_num)
      rw [← hme, h3, abs_neg, abs_of_nonneg (by positivity)] at h9
      norm_num at h9
  obtain ⟨z1, hz1⟩ := hint
  refine ⟨f1, f2, e2a, e2.2.2.1, ?_, z1, N - z1, hz1, ?_⟩
  · rw [e1]
    refine M.rn_nearest (N : ℝ) (tw 96) (isF64_tw (by norm_num) (by norm_num)).1 |>
      fun h => ?_
    have h96 := isF64_tw (k := 96) (by norm_num) (by norm_num)
    have h96n : IsFloat64 (-tw 96) := by
      have h := isFloat64_dyadic (-1) 96 (by norm_num) (by norm_num) (by norm_num)
      simpa [tw] using h
    have h' := M.rn_nearest (N : ℝ) _ h96n.1
    have hNa := abs_le.mp hNr
    have a1 : |tw 96 - (N : ℝ)| = tw 96 - N := abs_of_nonneg (by
      have := tw_le (show (95 : ℤ) ≤ 96 by norm_num); linarith)
    have a2 : |-tw 96 - (N : ℝ)| = tw 96 + N := by
      rw [abs_of_nonpos (by have := tw_le (show (95 : ℤ) ≤ 96 by norm_num); linarith)]; ring
    rw [a1] at h
    rw [a2] at h'
    have b1 := abs_le.mp h
    have b2 := abs_le.mp h'
    rw [abs_le]
    exact ⟨by linarith [b2.1], by linarith [b1.2]⟩
  · push_cast
    linarith only [e2a, hz1]

lemma pair_spec (M : ArithModel) (S : StoredForm) (e : ℕ → ℤ) (r s c : ℕ)
    (hN : |S.N r s c| ≤ (2 : ℤ) ^ 95) :
    (S.pair M e r s c).1.IsFin ∧ (S.pair M e r s c).2.IsFin ∧
      |(S.pair M e r s c).1.val| ≤ tw 696 ∧
      |(S.pair M e r s c).2.val| ≤ u * |(S.pair M e r s c).1.val| ∧
      (S.N r s c = 0 → (S.pair M e r s c).1.val = 0 ∧ (S.pair M e r s c).2.val = 0) ∧
      ((S.N r s c ≠ 0 → -700 ≤ S.exponent e r s ∧ S.exponent e r s ≤ 600) →
        (S.pair M e r s c).1.val + (S.pair M e r s c).2.val =
          (S.N r s c : ℝ) * (2 : ℝ) ^ (S.exponent e r s)) := by
  set E' : ℤ := if S.exponent e r s < -700 ∨ S.exponent e r s > 600 then 0 else S.exponent e r s
    with hE'
  have hE1 : -700 ≤ E' ∧ E' ≤ 600 := by rw [hE']; split_ifs <;> omega
  obtain ⟨w1, w2, wsum, wu, wb, z1, z2, hz1, hz2⟩ := words_spec M (S.N r s c) hN
  have wb2 : |(wordsToPair M (S.N r s c)).2.val| ≤ tw 96 := by
    refine le_trans wu (le_trans ?_ wb)
    exact mul_le_of_le_one_left (abs_nonneg _) (by have := u_le; linarith)
  obtain ⟨f1, v1⟩ := scale_int M w1 hz1 wb hE1.1 hE1.2
  obtain ⟨f2, v2⟩ := scale_int M w2 hz2 wb2 hE1.1 hE1.2
  have e1 : (S.pair M e r s c).1 = M.mul_rn (wordsToPair M (S.N r s c)).1 (pow2i E') := rfl
  have e2 : (S.pair M e r s c).2 = M.mul_rn (wordsToPair M (S.N r s c)).2 (pow2i E') := rfl
  rw [e1, e2, v1, v2]
  have hp : (0 : ℝ) < (2 : ℝ) ^ E' := zpow_pos (by norm_num) _
  refine ⟨f1, f2, ?_, ?_, fun h0 => ?_, fun hex => ?_⟩
  · rw [abs_mul, abs_of_pos hp]
    have h : (2 : ℝ) ^ E' ≤ tw 600 := tw_le hE1.2
    refine le_trans (mul_le_mul wb h hp.le (tw_nn _)) (le_of_eq ?_)
    rw [← tw_add]; norm_num
  · rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right wu (abs_nonneg _)
  · rw [h0] at wsum wu ⊢
    have hu := u_le
    have hu0 := u_pos
    have h1 : |(wordsToPair M 0).1.val| = 0 := by
      have e : (wordsToPair M 0).2.val = -(wordsToPair M 0).1.val := by
        have := wsum
        push_cast at this
        linarith
      rw [e, abs_neg] at wu
      have h2 : u * |(wordsToPair M 0).1.val| ≤ (1 / 1000000) * |(wordsToPair M 0).1.val| :=
        mul_le_mul_of_nonneg_right hu (abs_nonneg _)
      have h3 := abs_nonneg (wordsToPair M 0).1.val
      linarith
    have h2 : (wordsToPair M 0).1.val = 0 := abs_eq_zero.mp h1
    have h3 : (wordsToPair M 0).2.val = 0 := by
      have := wsum
      push_cast at this
      linarith
    rw [h2, h3, zero_mul]
    exact ⟨rfl, rfl⟩
  · by_cases h0 : S.N r s c = 0
    · rw [← add_mul, wsum, h0]; simp
    · have h := hex h0
      have : E' = S.exponent e r s := by rw [hE', if_neg (by omega)]
      rw [← add_mul, wsum, this]

end NSOrbit.LapRnd123Asm
