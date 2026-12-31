import Mathlib
import NSOrbit.Statements.Rnd4aC
import NSOrbit.Proofs.Rnd01Main

open scoped BigOperators Classical
open NSOrbit NSOrbit.Rnd4a

namespace NSOrbit.Rnd330Main

private lemma u_pos : 0 < u := by
  unfold u; exact zpow_pos (by norm_num) _

private lemma u_le : u ≤ (1 : ℝ) / 10 ^ 15 := by
  unfold u
  rw [zpow_neg, show (2 : ℝ) ^ (53 : ℤ) = (2 : ℝ) ^ (53 : ℕ) by norm_cast, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10 ^ 15) (by norm_num : (10 : ℝ) ^ 15 ≤ 2 ^ 53)

private lemma isFloat64_nat {m : ℕ} (hm : m ≤ 200) : IsFloat64 (m : ℝ) := by
  refine ⟨⟨(m : ℤ), 0, ?_, by norm_num, by simp⟩, ?_⟩
  · rw [abs_of_nonneg (Int.natCast_nonneg m)]; omega
  · rw [abs_of_nonneg (Nat.cast_nonneg m)]
    unfold omegaMax
    have h1 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) := by
      have : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rw [this]
      have hpos : 0 ≤ (2 : ℝ) ^ (971 : ℤ) := zpow_nonneg (by norm_num) _
      have h53 : (2 : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right h53 hpos
      calc (2 : ℝ) ^ (971 : ℤ) = 2 * (2 : ℝ) ^ (971 : ℤ) - (2 : ℝ) ^ (971 : ℤ) := by ring
        _ ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) - (2 : ℝ) ^ (971 : ℤ) :=
            sub_le_sub_right hmul _
    have h2 : (m : ℝ) ≤ 200 := by exact_mod_cast hm
    have h3 : (200 : ℝ) ≤ (2 : ℝ) ^ (971 : ℤ) := by
      calc (200 : ℝ) ≤ (2 : ℝ) ^ (8 : ℤ) := by norm_num
        _ ≤ (2 : ℝ) ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact h2.trans (h3.trans h1)

private lemma heldReal_nat_eq {m : ℕ} (hm : m ≤ 200) :
    heldReal (m : ℝ) = .finite (m : ℝ) (isFloat64_nat hm) := by
  unfold heldReal; exact dif_pos (isFloat64_nat hm)

private lemma oneFloat64_val : OutsideFactsV2.oneFloat64.val = 1 := by
  unfold OutsideFactsV2.oneFloat64
  simp [Float64Val.val]

private lemma oneFloat64_isFin : OutsideFactsV2.oneFloat64.IsFin := by
  unfold OutsideFactsV2.oneFloat64
  simp [Float64Val.IsFin]

private lemma roundRNVal_fin_eq (M : ArithModel) {x : ℝ} {r : Float64Val}
    (hr : r = roundRNVal M.rn M.rn_mem x) (hfin : r.IsFin) : r.val = M.rn x := by
  rw [hr] at hfin ⊢
  unfold roundRNVal at hfin ⊢
  split_ifs at hfin ⊢ with h
  · simp [Float64Val.val]
  · simp [Float64Val.IsFin] at hfin
  · simp [Float64Val.IsFin] at hfin

private lemma exists_delta_of_rn_noUF (M : ArithModel) {x : ℝ} (hn : NormalOrZero x) :
    ∃ d : ℝ, |d| ≤ u ∧ M.rn x = x * (1 + d) := by
  by_cases hx : x = 0
  · refine ⟨0, by simpa using u_pos.le, ?_⟩
    rw [hx, zero_mul]
    exact (rnd_01 M).1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
  · have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x| := hn.resolve_left hx
    have herr := ((rnd_01 M).2.2.2.1 x).1 (Or.inl hge)
    refine ⟨(M.rn x - x) / x, ?_, by field_simp [hx]; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
    exact herr

private lemma isFloat64Unbounded_sub_of_small {a b : ℝ} (ha : IsFloat64 a) (hb : IsFloat64 b)
    (hsmall : |a - b| ≤ (2 : ℝ) ^ (-1021 : ℤ)) : IsFloat64Unbounded (a - b) := by
  rcases ha.1 with ⟨Ma, ea, hMa, hea, rfl⟩
  rcases hb.1 with ⟨Mb, eb, hMb, heb, rfl⟩
  let k : ℤ := -1074
  have hrep : ∀ (M e : ℤ), (-1074 : ℤ) ≤ e → ∃ N : ℤ, (M : ℝ) * (2 : ℝ) ^ e = (N : ℝ) * (2 : ℝ) ^ k := by
    intro M e he
    refine ⟨M * 2 ^ (e - k).toNat, ?_⟩
    have heq : (e - k).toNat = (e - k) := Int.toNat_of_nonneg (by omega)
    push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ), heq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; omega
  obtain ⟨Na, hNa⟩ := hrep Ma ea hea
  obtain ⟨Nb, hNb⟩ := hrep Mb eb heb
  have hdiff : (Ma : ℝ) * (2 : ℝ) ^ ea - (Mb : ℝ) * (2 : ℝ) ^ eb = ((Na - Nb : ℤ) : ℝ) * (2 : ℝ) ^ k := by
    rw [hNa, hNb]; push_cast; ring
  rw [hdiff]
  have hpow_le : |((Na - Nb : ℤ) : ℝ) * (2 : ℝ) ^ k| ≤ (2 : ℝ) ^ (k + 53) := by
    rw [← hdiff]
    have : k + 53 = -1021 := by omega
    rw [this]; exact hsmall
  have habs : |Na - Nb| ≤ (2 : ℤ) ^ 53 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
    rw [abs_mul, abs_of_pos hpos] at hpow_le
    have h1 : |((Na - Nb : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := by
      have hmul : (2 : ℝ) ^ (k + 53) = (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ k := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
      rw [hmul] at hpow_le
      exact le_of_mul_le_mul_right hpow_le hpos
    exact_mod_cast h1
  by_cases hfull : |Na - Nb| = (2 : ℤ) ^ 53
  · rcases eq_or_eq_neg_of_abs_eq hfull with hpos | hneg
    · refine ⟨(2 : ℤ) ^ 52, k + 1, by norm_num, by omega, ?_⟩
      rw [hpos]; push_cast
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    · refine ⟨-((2 : ℤ) ^ 52), k + 1, by norm_num, by omega, ?_⟩
      rw [hneg]; push_cast
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  · refine ⟨Na - Nb, k, by omega, le_rfl, rfl⟩

private lemma exists_delta_of_rn_sub (M : ArithModel) {a b : ℝ} (ha : IsFloat64 a) (hb : IsFloat64 b) :
    ∃ d : ℝ, |d| ≤ u ∧ M.rn (a - b) = (a - b) * (1 + d) := by
  by_cases hsmall : |a - b| ≤ (2 : ℝ) ^ (-1022 : ℤ)
  · refine ⟨0, by simpa using u_pos.le, ?_⟩
    have hf := isFloat64Unbounded_sub_of_small ha hb
      (hsmall.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    rw [add_zero, mul_one, (rnd_01 M).1.2.2.1 (a - b) hf]
  · push Not at hsmall
    exact exists_delta_of_rn_noUF M (Or.inr hsmall.le)

private lemma mul_rn_fin_val (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (hfin : (M.mul_rn a b).IsFin) : (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy =>
      have heq : M.mul_rn (.finite x hx) (.finite y hy) = roundRNVal M.rn M.rn_mem (x * y) := by
        rw [M.mul_rn_eq]; rfl
      exact roundRNVal_fin_eq M heq hfin
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma sub_rn_fin_val (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (hfin : (M.sub_rn a b).IsFin) : (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy =>
      have heq : M.sub_rn (.finite x hx) (.finite y hy) = roundRNVal M.rn M.rn_mem (x - y) := by
        rw [M.sub_rn_eq, sub_eq_add_neg]; rfl
      exact roundRNVal_fin_eq M heq hfin
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma div_rn_fin_val (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (hne : b.val ≠ 0) (hfin : (M.div_rn a b).IsFin) : (M.div_rn a b).val = M.rn (a.val / b.val) := by
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy =>
      have heq : M.div_rn (.finite x hx) (.finite y hy) = roundRNVal M.rn M.rn_mem (x / y) :=
        M.div_rn_fin x hx y hy hne
      exact roundRNVal_fin_eq M heq hfin
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma legendreStep_six_deltas (M : ArithModel) (z : Float64Val) (k : ℕ)
    (pkm1 pk : Float64Val) (hk : k ≤ 60)
    (hgood : (Rnd4aC.legendreStepExpr z k pkm1 pk).Good M) :
    ∃ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ,
      |d₁| ≤ u ∧ |d₂| ≤ u ∧ |d₃| ≤ u ∧ |d₄| ≤ u ∧ |d₅| ≤ u ∧ |d₆| ≤ u ∧
      ((k + 1 : ℕ) : ℝ) * (legendreStep M z k pkm1 pk).val =
        (((2 * k + 1 : ℕ) : ℝ) * z.val * pk.val * (1 + d₁) * (1 + d₂) -
          (k : ℝ) * pkm1.val * (1 + d₃)) * ((1 + d₄) * (1 + d₅) * (1 + d₆)) := by
  set c1 : Float64Val := heldReal ((2 * k + 1 : ℕ) : ℝ)
  set c2 : Float64Val := heldReal (k : ℝ)
  set c3 : Float64Val := heldReal ((k + 1 : ℕ) : ℝ)
  have hc1_eq : c1 = .finite ((2 * k + 1 : ℕ) : ℝ) (isFloat64_nat (by omega)) := heldReal_nat_eq (by omega)
  have hc2_eq : c2 = .finite (k : ℝ) (isFloat64_nat (by omega)) := heldReal_nat_eq (by omega)
  have hc3_eq : c3 = .finite ((k + 1 : ℕ) : ℝ) (isFloat64_nat (by omega)) := heldReal_nat_eq (by omega)
  have hc1_val : c1.val = ((2 * k + 1 : ℕ) : ℝ) := by rw [hc1_eq]; rfl
  have hc2_val : c2.val = (k : ℝ) := by rw [hc2_eq]; rfl
  have hc3_val : c3.val = ((k + 1 : ℕ) : ℝ) := by rw [hc3_eq]; rfl
  have hc1_fin : c1.IsFin := by rw [hc1_eq]; trivial
  have hc2_fin : c2.IsFin := by rw [hc2_eq]; trivial
  have hc3_fin : c3.IsFin := by rw [hc3_eq]; trivial
  rcases hgood with ⟨hfin, hnuf⟩
  dsimp only [Rnd4aC.legendreStepExpr, FExpr.AllFin, FExpr.NoUF, FExpr.eval, FExpr.cst] at hfin hnuf
  set t1 : Float64Val := M.mul_rn c1 z
  set t2 : Float64Val := M.mul_rn t1 pk
  set t3 : Float64Val := M.mul_rn c2 pkm1
  set t4 : Float64Val := M.sub_rn t2 t3
  set t5 : Float64Val := M.div_rn OutsideFactsV2.oneFloat64 c3
  set out : Float64Val := M.mul_rn t4 t5
  have ht1_f : t1.IsFin := hfin.1.1.1.2.2
  have ht2_f : t2.IsFin := hfin.1.1.2.2
  have ht3_f : t3.IsFin := hfin.1.2.1.2.2
  have ht4_f : t4.IsFin := hfin.1.2.2
  have ht5_f : t5.IsFin := hfin.2.2.2
  have hout_f : out.IsFin := hfin.2.2.1
  have hz_f : z.IsFin := hfin.1.1.1.2.1
  have hpk_f : pk.IsFin := hfin.1.1.2.1
  have hpkm1_f : pkm1.IsFin := hfin.1.2.1.2.1
  have ht2_isF : IsFloat64 t2.val := by
    cases ht2 : t2 with
    | finite _ h => exact h
    | _ => rw [ht2] at ht2_f; simp [Float64Val.IsFin] at ht2_f
  have ht3_isF : IsFloat64 t3.val := by
    cases ht3 : t3 with
    | finite _ h => exact h
    | _ => rw [ht3] at ht3_f; simp [Float64Val.IsFin] at ht3_f
  have h1 := exists_delta_of_rn_noUF M hnuf.1.1.1.2.2
  have h2 := exists_delta_of_rn_noUF M hnuf.1.1.2.2
  have h3 := exists_delta_of_rn_noUF M hnuf.1.2.2.2
  have h4 := exists_delta_of_rn_sub M ht2_isF ht3_isF
  have h5 := exists_delta_of_rn_noUF M hnuf.2.2.1
  have h6 := exists_delta_of_rn_noUF M hnuf.2.2.2
  obtain ⟨d₁, hd₁, e1⟩ := h1
  obtain ⟨d₂, hd₂, e2⟩ := h2
  obtain ⟨d₃, hd₃, e3⟩ := h3
  obtain ⟨d₄, hd₄, e4⟩ := h4
  obtain ⟨d₅, hd₅, e5⟩ := h5
  obtain ⟨d₆, hd₆, e6⟩ := h6
  have v1 : t1.val = ((2 * k + 1 : ℕ) : ℝ) * z.val * (1 + d₁) := by
    rw [mul_rn_fin_val M hc1_fin hz_f ht1_f, ← hc1_val]; exact e1
  have v2 : t2.val = t1.val * pk.val * (1 + d₂) := by
    rw [mul_rn_fin_val M ht1_f hpk_f ht2_f]; exact e2
  have v3 : t3.val = (k : ℝ) * pkm1.val * (1 + d₃) := by
    rw [mul_rn_fin_val M hc2_fin hpkm1_f ht3_f, ← hc2_val]; exact e3
  have v4 : t4.val = (t2.val - t3.val) * (1 + d₄) := by
    rw [sub_rn_fin_val M ht2_f ht3_f ht4_f]; exact e4
  have v5 : t5.val = (1 / ((k + 1 : ℕ) : ℝ)) * (1 + d₅) := by
    rw [div_rn_fin_val M oneFloat64_isFin hc3_fin (by rw [hc3_val]; positivity) ht5_f,
      oneFloat64_val, ← hc3_val]; exact e5
  have v6 : out.val = t4.val * t5.val * (1 + d₆) := by
    rw [mul_rn_fin_val M ht4_f ht5_f hout_f]; exact e6
  refine ⟨d₁, d₂, d₃, d₄, d₅, d₆, hd₁, hd₂, hd₃, hd₄, hd₅, hd₆, ?_⟩
  change ((k + 1 : ℕ) : ℝ) * out.val = _
  rw [v6, v4, v5, v2, v3, v1]
  have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

private noncomputable def chebT : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 => 2 * Polynomial.X * chebT (k + 1) - chebT k

private lemma chebT_natDegree_le : ∀ n : ℕ, (chebT n).natDegree ≤ n
  | 0 => by simp [chebT]
  | 1 => by simp [chebT]
  | k + 2 => by
      dsimp only [chebT]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ((chebT_natDegree_le k).trans (by omega)))
      calc (2 * Polynomial.X * chebT (k + 1)).natDegree
          ≤ (2 * Polynomial.X).natDegree + (chebT (k + 1)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + (k + 1) := add_le_add (by
            refine Polynomial.natDegree_mul_le.trans ?_
            have h2 : ((2 : Polynomial ℝ)).natDegree = 0 := by
              rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
              exact Polynomial.natDegree_C 2
            simp) (chebT_natDegree_le (k + 1))
        _ = k + 2 := by omega

private lemma chebT_eval_cos (θ : ℝ) : ∀ n : ℕ, (chebT n).eval (Real.cos θ) = Real.cos (n * θ)
  | 0 => by simp [chebT]
  | 1 => by simp [chebT]
  | k + 2 => by
      simp only [chebT, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, chebT_eval_cos θ (k + 1), chebT_eval_cos θ k]
      have h1 := Real.cos_add ((k + 1 : ℕ) * θ) θ
      have h2 := Real.cos_sub ((k + 1 : ℕ) * θ) θ
      have ha : ((k + 1 : ℕ) : ℝ) * θ + θ = ((k + 2 : ℕ) : ℝ) * θ := by push_cast; ring
      have hb : ((k + 1 : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ := by push_cast; ring
      rw [ha] at h1; rw [hb] at h2
      linarith

private lemma chebT_eval_joukowsky {r : ℝ} (hr : r ≠ 0) :
    ∀ n : ℕ, (chebT n).eval ((r + r⁻¹) / 2) = (r ^ n + (r⁻¹) ^ n) / 2
  | 0 => by simp [chebT]
  | 1 => by simp [chebT]
  | k + 2 => by
      simp only [chebT, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, chebT_eval_joukowsky hr (k + 1), chebT_eval_joukowsky hr k]
      have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
      calc 2 * ((r + r⁻¹) / 2) * ((r ^ (k + 1) + (r⁻¹) ^ (k + 1)) / 2) - (r ^ k + (r⁻¹) ^ k) / 2
          = (r ^ (k + 2) + (r⁻¹) ^ (k + 2) + (r * r⁻¹) * (r ^ k + (r⁻¹) ^ k)) / 2 -
              (r ^ k + (r⁻¹) ^ k) / 2 := by ring
        _ = (r ^ (k + 2) + (r⁻¹) ^ (k + 2)) / 2 := by rw [hmul]; ring

private lemma chebT_eval_neg (x : ℝ) : ∀ n : ℕ, (chebT n).eval (-x) = (-1) ^ n * (chebT n).eval x
  | 0 => by simp [chebT]
  | 1 => by simp [chebT]
  | k + 2 => by
      simp only [chebT, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, chebT_eval_neg x (k + 1), chebT_eval_neg x k]
      ring

private lemma poly_chebyshev_growth {n : ℕ} (hn : 1 ≤ n) {Q : Polynomial ℝ}
    (hdeg : Q.natDegree ≤ n) {A del : ℝ} (hA : 0 ≤ A) (hdel : 0 ≤ del)
    (hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ A) {x₀ : ℝ} (hx₀ : |x₀| ≤ 1 + del) :
    |Q.eval x₀| ≤ A * (1 + del + Real.sqrt (2 * del + del ^ 2)) ^ n := by
  set r : ℝ := 1 + del + Real.sqrt (2 * del + del ^ 2)
  have hr_ge1 : 1 ≤ r := by dsimp [r]; linarith [Real.sqrt_nonneg (2 * del + del ^ 2)]
  have hpow_ge1 : 1 ≤ r ^ n := one_le_pow₀ hr_ge1
  by_cases hin : |x₀| ≤ 1
  · exact (hbd x₀ (abs_le.mp hin)).trans (by nlinarith)
  · push Not at hin
    set s : ℝ := |x₀|
    have hs_gt1 : 1 < s := hin
    set r₀ : ℝ := s + Real.sqrt (s ^ 2 - 1)
    have hr₀_gt1 : 1 < r₀ := by dsimp [r₀]; linarith [Real.sqrt_nonneg (s ^ 2 - 1)]
    have hr₀_le_r : r₀ ≤ r := by
      dsimp [r₀, r]
      refine add_le_add hx₀ (Real.sqrt_le_sqrt ?_)
      nlinarith [hx₀, hs_gt1]
    have hs_eq : s = (r₀ + r₀⁻¹) / 2 := by
      have hsq : Real.sqrt (s ^ 2 - 1) ^ 2 = s ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
      have hprod : r₀ * (s - Real.sqrt (s ^ 2 - 1)) = 1 := by dsimp [r₀]; nlinarith
      have hinv : r₀⁻¹ = s - Real.sqrt (s ^ 2 - 1) :=
        inv_eq_of_mul_eq_one_right hprod
      rw [hinv]; dsimp [r₀]; ring
    have hTs_ge1 : 1 ≤ (chebT n).eval s := by
      rw [hs_eq, chebT_eval_joukowsky (by linarith : r₀ ≠ 0)]
      have hsum : 2 ≤ r₀ ^ n + (r₀⁻¹) ^ n := by
        have hrp : 1 ≤ r₀ ^ n := one_le_pow₀ hr₀_gt1.le
        have hpos : 0 < r₀ ^ n := by positivity
        have : (r₀⁻¹) ^ n = (r₀ ^ n)⁻¹ := inv_pow r₀ n
        rw [this]
        have hsq : 0 ≤ (r₀ ^ n - 1) ^ 2 := sq_nonneg _
        have hmul : r₀ ^ n * (r₀ ^ n)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
        have := mul_le_mul_of_nonneg_right (show 2 * r₀ ^ n ≤ r₀ ^ n * r₀ ^ n + 1 by linarith) (inv_nonneg.mpr hpos.le)
        calc 2 = 2 * r₀ ^ n * (r₀ ^ n)⁻¹ := by rw [mul_assoc, hmul, mul_one]
          _ ≤ (r₀ ^ n * r₀ ^ n + 1) * (r₀ ^ n)⁻¹ := this
          _ = r₀ ^ n + (r₀ ^ n)⁻¹ := by rw [add_mul, mul_assoc, hmul, mul_one, one_mul]
      linarith
    have hTs_le_rn : (chebT n).eval s ≤ r ^ n := by
      rw [hs_eq, chebT_eval_joukowsky (by linarith : r₀ ≠ 0)]
      have h1 : (r₀⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr₀_gt1.le)
      have h2 : 1 ≤ r₀ ^ n := one_le_pow₀ hr₀_gt1.le
      have h3 : r₀ ^ n ≤ r ^ n := pow_le_pow_left₀ (by linarith) hr₀_le_r n
      linarith
    have hTx_abs : |(chebT n).eval x₀| = (chebT n).eval s := by
      rcases le_or_gt 0 x₀ with hpos | hneg
      · have : s = x₀ := abs_of_nonneg hpos
        rw [this, abs_of_nonneg (by linarith [this ▸ hTs_ge1])]
      · have : x₀ = -s := by rw [show s = -x₀ from abs_of_neg hneg]; ring
        rw [this, chebT_eval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by linarith)]
    by_contra hgt; push Not at hgt
    have hTx_ne : (chebT n).eval x₀ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hTx_abs; linarith
    set c : ℝ := Q.eval x₀ / (chebT n).eval x₀
    have hc_gt : A < |c| := by
      dsimp [c]; rw [abs_div, hTx_abs]
      refine (lt_div_iff₀ (by linarith)).mpr ?_
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hTs_le_rn hA) hgt
    let R : Polynomial ℝ := Q - Polynomial.C c * chebT n
    have hR_deg : R.natDegree ≤ n := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg ?_)
      exact Polynomial.natDegree_C_mul_le c (chebT n) |>.trans (chebT_natDegree_le n)
    have hR_x0 : R.eval x₀ = 0 := by
      simp [R, c, div_mul_cancel₀ _ hTx_ne]
    let xpt : ℕ → ℝ := fun j => Real.cos ((j : ℝ) * Real.pi / (n : ℝ))
    have hsign : ∀ j : ℕ, j ≤ n →
        (0 < c → (-1 : ℝ) ^ j * R.eval (xpt j) < 0) ∧
        (c < 0 → 0 < (-1 : ℝ) ^ j * R.eval (xpt j)) := by
      intro j _
      have hTj : (chebT n).eval (xpt j) = (-1 : ℝ) ^ j := by
        dsimp [xpt]; rw [chebT_eval_cos]
        have : (n : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) = (j : ℝ) * Real.pi := by
          field_simp [(Nat.cast_ne_zero.mpr (by omega : n ≠ 0))]
        rw [this, Real.cos_nat_mul_pi]
      have hRj : (-1 : ℝ) ^ j * R.eval (xpt j) = (-1 : ℝ) ^ j * Q.eval (xpt j) - c := by
        simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hTj]
        have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc (-1 : ℝ) ^ j * (Q.eval (xpt j) - c * (-1 : ℝ) ^ j)
            = (-1 : ℝ) ^ j * Q.eval (xpt j) - c * ((-1 : ℝ) ^ j) ^ 2 := by ring
          _ = (-1 : ℝ) ^ j * Q.eval (xpt j) - c := by rw [hsq, mul_one]
      have hQj : |(-1 : ℝ) ^ j * Q.eval (xpt j)| ≤ A := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hbd (xpt j) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      constructor
      · intro hc; rw [hRj]; rw [abs_of_pos hc] at hc_gt; linarith [(abs_le.mp hQj).2]
      · intro hc; rw [hRj]; rw [abs_of_neg hc] at hc_gt; linarith [(abs_le.mp hQj).1]
    have hc_ne : c ≠ 0 := fun h0 => by rw [h0, abs_zero] at hc_gt; linarith
    have hR_ne : R ≠ 0 := by
      intro h0
      have h00 : R.eval (xpt 0) = 0 := by rw [h0, Polynomial.eval_zero]
      rcases lt_or_gt_of_ne hc_ne with hneg | hpos
      · have := (hsign 0 (Nat.zero_le n)).2 hneg; simp [h00] at this
      · have := (hsign 0 (Nat.zero_le n)).1 hpos; simp [h00] at this

    have hroot_ex : ∀ j : Fin n, ∃ ρ ∈ Set.Ioo (xpt (j.1 + 1)) (xpt j.1), R.eval ρ = 0 := by
      intro j
      have hlt_x : xpt (j.1 + 1) < xpt j.1 := by
        apply Real.strictAntiOn_cos
        · exact ⟨by positivity, by
            have : ((j.1 : ℝ) * Real.pi) / (n : ℝ) ≤ ((n : ℝ) * Real.pi) / (n : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by exact_mod_cast j.2.le) Real.pi_pos.le) (by positivity)
            simpa [mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by positivity)] using this⟩
        · exact ⟨by positivity, by
            have : (((j.1 + 1 : ℕ) : ℝ) * Real.pi) / (n : ℝ) ≤ ((n : ℝ) * Real.pi) / (n : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by exact_mod_cast j.2) Real.pi_pos.le) (by positivity)
            simpa [mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by positivity)] using this⟩
        · refine div_lt_div_of_pos_right ?_ (by positivity)
          exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self j.1) Real.pi_pos
      have hopp : R.eval (xpt (j.1 + 1)) * R.eval (xpt j.1) < 0 := by
        have hp : ((-1 : ℝ) ^ (j.1 + 1) * R.eval (xpt (j.1 + 1))) *
            ((-1 : ℝ) ^ j.1 * R.eval (xpt j.1)) > 0 := by
          rcases lt_or_gt_of_ne hc_ne with hneg | hpos
          · exact mul_pos ((hsign (j.1 + 1) j.2).2 hneg) ((hsign j.1 j.2.le).2 hneg)
          · exact mul_pos_of_neg_of_neg ((hsign (j.1 + 1) j.2).1 hpos) ((hsign j.1 j.2.le).1 hpos)
        have hpow : (-1 : ℝ) ^ (j.1 + 1) * (-1 : ℝ) ^ j.1 = -1 := by
          calc (-1 : ℝ) ^ (j.1 + 1) * (-1 : ℝ) ^ j.1 = -(((-1 : ℝ) ^ j.1) ^ 2) := by
                rw [pow_succ]; ring
            _ = -1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith
      have hcont : ContinuousOn (fun x => R.eval x) (Set.Icc (xpt (j.1 + 1)) (xpt j.1)) :=
        R.continuous.continuousOn
      rcases lt_or_gt_of_ne (show R.eval (xpt (j.1 + 1)) ≠ 0 from
          fun h0 => by rw [h0, zero_mul] at hopp; exact lt_irrefl 0 hopp) with h1 | h1
      · have h2 : 0 < R.eval (xpt j.1) := by nlinarith
        obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc hlt_x.le hcont ⟨h1.le, h2.le⟩
        refine ⟨ρ, ⟨lt_of_le_of_ne hρ_mem.1 fun heq => by linarith [heq ▸ hρ_eq],
          lt_of_le_of_ne hρ_mem.2 fun heq => by linarith [heq ▸ hρ_eq]⟩, hρ_eq⟩
      · have h2 : R.eval (xpt j.1) < 0 := by nlinarith
        obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc' hlt_x.le hcont ⟨h2.le, h1.le⟩
        refine ⟨ρ, ⟨lt_of_le_of_ne hρ_mem.1 fun heq => by linarith [heq ▸ hρ_eq],
          lt_of_le_of_ne hρ_mem.2 fun heq => by linarith [heq ▸ hρ_eq]⟩, hρ_eq⟩
    choose ρ hρ_mem hρ_eq using hroot_ex
    have hρ_inj : Function.Injective ρ := by
      intro a b hab
      by_contra hne
      have hanti : ∀ i j : ℕ, i < j → j ≤ n → xpt j < xpt i := fun i j hij hjn => by
        apply Real.strictAntiOn_cos
        · exact ⟨by positivity, by
            have : ((i : ℝ) * Real.pi) / (n : ℝ) ≤ ((n : ℝ) * Real.pi) / (n : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by exact_mod_cast (hij.le.trans hjn)) Real.pi_pos.le) (by positivity)
            simpa [mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by positivity)] using this⟩
        · exact ⟨by positivity, by
            have : ((j : ℝ) * Real.pi) / (n : ℝ) ≤ ((n : ℝ) * Real.pi) / (n : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) Real.pi_pos.le) (by positivity)
            simpa [mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by positivity)] using this⟩
        · refine div_lt_div_of_pos_right ?_ (by positivity)
          exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : xpt b.1 ≤ xpt (a.1 + 1) := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
          · rw [show a.1 + 1 = b.1 from heq]
          · exact (hanti (a.1 + 1) b.1 hlt' b.2.le).le
        linarith [(hρ_mem a).1, (hρ_mem b).2, hab]
      · have hle : xpt a.1 ≤ xpt (b.1 + 1) := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
          · rw [show b.1 + 1 = a.1 from heq]
          · exact (hanti (b.1 + 1) a.1 hlt' a.2.le).le
        linarith [(hρ_mem b).1, (hρ_mem a).2, hab]
    have hx0_not_mem : x₀ ∉ Finset.univ.image ρ := by
      intro hm
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      have h1 := (hρ_mem j).1
      have h2 := (hρ_mem j).2
      have hlo : -1 ≤ xpt (j.1 + 1) := Real.neg_one_le_cos _
      have hhi : xpt j.1 ≤ 1 := Real.cos_le_one _
      have : |x₀| < 1 := abs_lt.mpr ⟨by linarith [hj], by linarith [hj]⟩
      linarith
    let S : Finset ℝ := insert x₀ (Finset.univ.image ρ)
    have hcard : S.card = n + 1 := by
      rw [Finset.card_insert_of_notMem hx0_not_mem, Finset.card_image_of_injective _ hρ_inj,
        Finset.card_fin]
    have hsub : S.val ≤ R.roots := by
      refine (Multiset.le_iff_subset S.nodup).mpr fun r hr => ?_
      rw [Polynomial.mem_roots hR_ne]
      have hr' : r ∈ insert x₀ (Finset.univ.image ρ) := hr
      rcases Finset.mem_insert.mp hr' with rfl | hmem
      · exact hR_x0
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
        exact hρ_eq j
    have hle_deg : S.card ≤ R.natDegree :=
      (Multiset.card_le_card hsub).trans (Polynomial.card_roots' R)
    omega

private lemma exp_one_div_150_le : Real.exp ((1 : ℝ) / 150) ≤ 10067 / 10000 := by
  have hb := Real.exp_bound (x := (1 : ℝ) / 150) (n := 3) (by norm_num) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, ((1 : ℝ) / 150) ^ m / (Nat.factorial m : ℝ) =
      1 + 1 / 150 + 1 / 45000 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hsum] at hb
  have h1 := (abs_le.mp hb).2
  have hnum : (1 : ℝ) + 1 / 150 + 1 / 45000 +
      |(1 : ℝ) / 150| ^ 3 * ((3 + 1 : ℕ) / ((Nat.factorial 3 : ℝ) * 3)) ≤ 10067 / 10000 := by
    simp [Nat.factorial]; norm_num
  linarith

private lemma growth_factor_le {n : ℕ} {del : ℝ} (hdel : 0 ≤ del)
    (h2 : (n : ℝ) * (del + Real.sqrt (2 * del + del ^ 2)) ≤ 1 / 150) :
    (1 + del + Real.sqrt (2 * del + del ^ 2)) ^ n ≤ 10067 / 10000 := by
  have h1 : 1 + del + Real.sqrt (2 * del + del ^ 2) ≤ Real.exp (del + Real.sqrt (2 * del + del ^ 2)) := by
    linarith [Real.add_one_le_exp (del + Real.sqrt (2 * del + del ^ 2))]
  calc (1 + del + Real.sqrt (2 * del + del ^ 2)) ^ n
      ≤ (Real.exp (del + Real.sqrt (2 * del + del ^ 2))) ^ n :=
        pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg (2 * del + del ^ 2)]) h1 n
    _ = Real.exp ((n : ℝ) * (del + Real.sqrt (2 * del + del ^ 2))) := by
        rw [← Real.exp_nat_mul]
    _ ≤ Real.exp ((1 : ℝ) / 150) := Real.exp_le_exp.mpr h2
    _ ≤ 10067 / 10000 := exp_one_div_150_le

private noncomputable def legPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 => Polynomial.C (1 / ((k + 2 : ℕ) : ℝ)) *
      (Polynomial.C ((2 * (k + 1) + 1 : ℕ) : ℝ) * Polynomial.X * legPoly (k + 1) -
        Polynomial.C ((k + 1 : ℕ) : ℝ) * legPoly k)

private lemma legPoly_eval (x : ℝ) : ∀ n : ℕ, (legPoly n).eval x = legendreExact x n
  | 0 => by simp [legPoly, legendreExact]
  | 1 => by simp [legPoly, legendreExact]
  | k + 2 => by
      simp only [legPoly, legendreExact, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, legPoly_eval x (k + 1), legPoly_eval x k]
      ring

private lemma legPoly_natDegree_le : ∀ n : ℕ, (legPoly n).natDegree ≤ n
  | 0 => by simp [legPoly]
  | 1 => by simp [legPoly]
  | k + 2 => by
      dsimp only [legPoly]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · calc (Polynomial.C ((2 * (k + 1) + 1 : ℕ) : ℝ) * Polynomial.X * legPoly (k + 1)).natDegree
            ≤ (Polynomial.C ((2 * (k + 1) + 1 : ℕ) : ℝ) * Polynomial.X).natDegree +
                (legPoly (k + 1)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + (k + 1) := add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
                (legPoly_natDegree_le (k + 1))
          _ = k + 2 := by omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans ((legPoly_natDegree_le k).trans (by omega))

private noncomputable def respShift (k : ℕ) : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => Polynomial.C (1 / ((k + 1 : ℕ) : ℝ))
  | d + 2 => Polynomial.C (1 / ((k + d + 2 : ℕ) : ℝ)) *
      (Polynomial.C ((2 * (k + d + 1) + 1 : ℕ) : ℝ) * Polynomial.X * respShift k (d + 1) -
        Polynomial.C ((k + d + 1 : ℕ) : ℝ) * respShift k d)

private lemma respShift_natDegree_le (k : ℕ) : ∀ d : ℕ, (respShift k d).natDegree ≤ d
  | 0 => by simp [respShift]
  | 1 => by simp [respShift]
  | d + 2 => by
      dsimp only [respShift]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · calc (Polynomial.C ((2 * (k + d + 1) + 1 : ℕ) : ℝ) * Polynomial.X * respShift k (d + 1)).natDegree
            ≤ (Polynomial.C ((2 * (k + d + 1) + 1 : ℕ) : ℝ) * Polynomial.X).natDegree +
                (respShift k (d + 1)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + (d + 1) := add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
                (respShift_natDegree_le k (d + 1))
          _ = d + 2 := by omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans ((respShift_natDegree_le k d).trans (by omega))

private lemma resp_bound_open (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    ∀ d : ℕ, |(respShift k d).eval x| ≤ (d : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  set s : ℝ := Real.sqrt (1 - x ^ 2)
  have hxsq : x ^ 2 < 1 := by rw [← sq_abs x]; nlinarith [hx, abs_nonneg x]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  let y : ℕ → ℝ := fun d => (respShift k d).eval x
  let b : ℕ → ℝ := fun d => (x * y (d + 1) - y d) / s
  have hstep : ∀ d : ℕ,
      let j : ℝ := ((k + d + 1 : ℕ) : ℝ)
      y (d + 2) = x * y (d + 1) + (j / (j + 1)) * (s * b d) ∧
      b (d + 1) = -s * y (d + 1) + (j / (j + 1)) * (x * b d) := by
    intro d j
    have hy : y (d + 2) = ((2 * j + 1) * x * y (d + 1) - j * y d) / (j + 1) := by
      dsimp only [y, respShift, j]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      push_cast; ring
    have hsbd : s * b d = x * y (d + 1) - y d := by dsimp [b]; field_simp [hs_pos.ne']
    have hjp : j + 1 ≠ 0 := by dsimp [j]; positivity
    constructor
    · rw [hy, hsbd]; field_simp [hjp]; ring
    · dsimp only [b]; rw [hy]; field_simp [hs_pos.ne', hjp]
      calc x * (x * (2 * j + 1) * y (d + 1) - j * y d) - y (d + 1) * (j + 1)
          = (j + 1) * (x ^ 2 - 1) * y (d + 1) + j * x * (x * y (d + 1) - y d) := by ring
        _ = (j + 1) * (-s ^ 2) * y (d + 1) + j * x * (x * y (d + 1) - y d) := by
            rw [show x ^ 2 - 1 = -s ^ 2 by linarith]
        _ = -(y (d + 1) * (j + 1) * s ^ 2) + x * j * (x * y (d + 1) - y d) := by ring
  have hnorm_le : ∀ d : ℕ, y (d + 1) ^ 2 + b d ^ 2 ≤ 1 / (s * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
    intro d
    induction d with
    | zero =>
        have hy0 : y 0 = 0 := by simp [y, respShift]
        have hy1 : y 1 = 1 / ((k + 1 : ℕ) : ℝ) := by simp [y, respShift]
        have hb0 : b 0 = x / (s * ((k + 1 : ℕ) : ℝ)) := by
          dsimp [b]; rw [hy0, hy1]; field_simp [hs_pos.ne']; ring
        rw [hy1, hb0]
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hs_pos.ne', hkpos]; linarith [hs_sq]
    | succ d ih =>
        obtain ⟨hy', hb'⟩ := hstep d
        set j : ℝ := ((k + d + 1 : ℕ) : ℝ)
        have hfrac : (j / (j + 1)) ^ 2 ≤ 1 := by
          have hj_nn : 0 ≤ j := by dsimp [j]; positivity
          have : j / (j + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          exact pow_le_one₀ (by positivity) this
        have hrot : y (d + 2) ^ 2 + b (d + 1) ^ 2 =
            y (d + 1) ^ 2 + (j / (j + 1)) ^ 2 * b d ^ 2 := by
          rw [hy', hb']
          calc (x * y (d + 1) + j / (j + 1) * (s * b d)) ^ 2 +
                (-s * y (d + 1) + j / (j + 1) * (x * b d)) ^ 2
              = (x ^ 2 + s ^ 2) * (y (d + 1) ^ 2 + (j / (j + 1)) ^ 2 * b d ^ 2) := by ring
            _ = y (d + 1) ^ 2 + (j / (j + 1)) ^ 2 * b d ^ 2 := by rw [show x ^ 2 + s ^ 2 = 1 by linarith]; ring
        rw [hrot]
        calc y (d + 1) ^ 2 + (j / (j + 1)) ^ 2 * b d ^ 2
            ≤ y (d + 1) ^ 2 + 1 * b d ^ 2 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _))
          _ = y (d + 1) ^ 2 + b d ^ 2 := by ring
          _ ≤ 1 / (s * ((k + 1 : ℕ) : ℝ)) ^ 2 := ih
  have hsb_le : ∀ d : ℕ, |s * b d| ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro d
    have hsq : (s * b d) ^ 2 ≤ (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 := by
      have h1 : b d ^ 2 ≤ 1 / (s * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
        linarith [hnorm_le d, sq_nonneg (y (d + 1))]
      calc (s * b d) ^ 2 = s ^ 2 * b d ^ 2 := by ring
        _ ≤ s ^ 2 * (1 / (s * ((k + 1 : ℕ) : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
        _ = (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 := by
            have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hs_pos.ne', hkpos]
    rw [← sq_abs (s * b d)] at hsq
    exact le_of_sq_le_sq hsq (by positivity)
  have hbd_all : ∀ d : ℕ, |y d| ≤ (d : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      match d with
      | 0 => simp [y, respShift]
      | 1 =>
          simp only [y, respShift, Polynomial.eval_C, one_div, Nat.cast_one]
          rw [abs_inv, abs_of_pos (by positivity)]
      | d + 2 =>
          obtain ⟨hy', _⟩ := hstep d
          set j : ℝ := ((k + d + 1 : ℕ) : ℝ)
          have hfrac_le : |j / (j + 1)| ≤ 1 := by
            have hj_nn : 0 ≤ j := by dsimp [j]; positivity
            rw [abs_of_nonneg (by positivity)]
            exact (div_le_one (by linarith)).mpr (by linarith)
          calc |y (d + 2)|
              = |x * y (d + 1) + j / (j + 1) * (s * b d)| := by rw [hy']
            _ ≤ |x * y (d + 1)| + |j / (j + 1) * (s * b d)| := abs_add_le _ _
            _ = |x| * |y (d + 1)| + |j / (j + 1)| * |s * b d| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * |y (d + 1)| + 1 * (1 / ((k + 1 : ℕ) : ℝ)) :=
                add_le_add (mul_le_mul_of_nonneg_right hx.le (abs_nonneg _))
                  (mul_le_mul hfrac_le (hsb_le d) (abs_nonneg _) zero_le_one)
            _ ≤ ((d + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) := by
                linarith [ih (d + 1) (by omega)]
            _ = ((d + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  exact hbd_all

private lemma resp_bound_closed (k d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(respShift k d).eval x| ≤ (d : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  by_cases hlt : |x| < 1
  · exact resp_bound_open k hlt d
  · have hcont : Continuous (fun t : ℝ => |(respShift k d).eval t|) :=
      (respShift k d).continuous.abs
    let seq : ℕ → ℝ := fun m => x * (1 - 1 / ((m + 2 : ℕ) : ℝ))
    have htend_seq : Filter.Tendsto seq Filter.atTop (nhds x) := by
      have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
        refine h.congr fun m => ?_
        dsimp only [Function.comp_apply]; push_cast; ring_nf
      simpa [seq] using (h1.const_sub 1).const_mul x
    have htend : Filter.Tendsto (fun m => |(respShift k d).eval (seq m)|) Filter.atTop
        (nhds |(respShift k d).eval x|) := (hcont.tendsto x).comp htend_seq
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun m => ?_)
    refine resp_bound_open k ?_ d
    have hx_abs : |x| = 1 := le_antisymm (abs_le.mpr hx) (not_lt.mp hlt)
    have hpos : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
    have hlt1 : 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < m + 2)
    rw [show seq m = x * (1 - 1 / ((m + 2 : ℕ) : ℝ)) from rfl, abs_mul, hx_abs, one_mul,
      abs_of_pos (by linarith)]
    linarith

private lemma legPoly_eval_one : ∀ n : ℕ, (legPoly n).eval 1 = 1
  | 0 => by simp [legPoly]
  | 1 => by simp [legPoly]
  | k + 2 => by
      simp only [legPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, legPoly_eval_one (k + 1), legPoly_eval_one k]
      have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]; push_cast; ring

private lemma legPoly_eval_neg (x : ℝ) : ∀ n : ℕ, (legPoly n).eval (-x) = (-1) ^ n * (legPoly n).eval x
  | 0 => by simp [legPoly]
  | 1 => by simp [legPoly]
  | k + 2 => by
      simp only [legPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, legPoly_eval_neg x (k + 1), legPoly_eval_neg x k]
      ring

private lemma legPoly_deriv_pair (x : ℝ) : ∀ n : ℕ,
    (Polynomial.derivative (legPoly (n + 1))).eval x =
      x * (Polynomial.derivative (legPoly n)).eval x + ((n + 1 : ℕ) : ℝ) * (legPoly n).eval x ∧
    x * (Polynomial.derivative (legPoly (n + 1))).eval x -
      (Polynomial.derivative (legPoly n)).eval x =
      ((n + 1 : ℕ) : ℝ) * (legPoly (n + 1)).eval x
  | 0 => by simp [legPoly]
  | n + 1 => by
      obtain ⟨hA, hB⟩ := legPoly_deriv_pair x n
      have hbon : ((n + 2 : ℕ) : ℝ) * (legPoly (n + 2)).eval x =
          ((2 * (n + 1) + 1 : ℕ) : ℝ) * x * (legPoly (n + 1)).eval x -
            ((n + 1 : ℕ) : ℝ) * (legPoly n).eval x := by
        simp only [legPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
        have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      have hbon_d : ((n + 2 : ℕ) : ℝ) * (Polynomial.derivative (legPoly (n + 2))).eval x =
          ((2 * (n + 1) + 1 : ℕ) : ℝ) * ((legPoly (n + 1)).eval x +
              x * (Polynomial.derivative (legPoly (n + 1))).eval x) -
            ((n + 1 : ℕ) : ℝ) * (Polynomial.derivative (legPoly n)).eval x := by
        have hpoly : Polynomial.derivative (legPoly (n + 2)) =
            Polynomial.C (1 / ((n + 2 : ℕ) : ℝ)) *
              (Polynomial.C ((2 * (n + 1) + 1 : ℕ) : ℝ) *
                  (legPoly (n + 1) + Polynomial.X * Polynomial.derivative (legPoly (n + 1))) -
                Polynomial.C ((n + 1 : ℕ) : ℝ) * Polynomial.derivative (legPoly n)) := by
          dsimp only [legPoly]
          rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
            Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X,
            Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
          ring
        rw [hpoly]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_add, Polynomial.eval_X]
        have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      have hA' : (Polynomial.derivative (legPoly (n + 2))).eval x =
          x * (Polynomial.derivative (legPoly (n + 1))).eval x +
            ((n + 2 : ℕ) : ℝ) * (legPoly (n + 1)).eval x := by
        have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmul : ((n + 2 : ℕ) : ℝ) * (Polynomial.derivative (legPoly (n + 2))).eval x =
            ((n + 2 : ℕ) : ℝ) * (x * (Polynomial.derivative (legPoly (n + 1))).eval x +
              ((n + 2 : ℕ) : ℝ) * (legPoly (n + 1)).eval x) := by
          push_cast at hB hbon_d ⊢; linear_combination hbon_d + ((n : ℝ) + 1) * hB
        exact mul_left_cancel₀ hne hmul
      have hC : (1 - x ^ 2) * (Polynomial.derivative (legPoly (n + 1))).eval x =
          ((n + 1 : ℕ) : ℝ) * ((legPoly n).eval x - x * (legPoly (n + 1)).eval x) := by
        push_cast at hA hB ⊢; linear_combination hA - x * hB
      have hB' : x * (Polynomial.derivative (legPoly (n + 2))).eval x -
          (Polynomial.derivative (legPoly (n + 1))).eval x =
          ((n + 2 : ℕ) : ℝ) * (legPoly (n + 2)).eval x := by
        push_cast at hA' hC hbon ⊢; linear_combination x * hA' - hC - hbon
      exact ⟨hA', hB'⟩

private lemma legendreExact_bound_closed : ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
    |legendreExact x n| ≤ 1
  | 0, _, _ => by simp [legendreExact]
  | n + 1, x, hx => by
      have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(legPoly (n + 1)).eval t| ≤ 1 := by
        intro t ht
        set P := legPoly (n + 1)
        set dP := Polynomial.derivative P
        set d2P := Polynomial.derivative dP
        set k : ℝ := ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)
        have hk_pos : 0 < k := by dsimp [k]; positivity
        let Q : ℝ → ℝ := fun s => (P.eval s) ^ 2 + (1 - s ^ 2) / k * (dP.eval s) ^ 2
        have hode : ∀ s : ℝ, (1 - s ^ 2) * d2P.eval s - 2 * s * dP.eval s + k * P.eval s = 0 := by
          intro s
          have hC : ∀ u : ℝ, (1 - u ^ 2) * dP.eval u =
              ((n + 1 : ℕ) : ℝ) * ((legPoly n).eval u - u * P.eval u) := fun u => by
            obtain ⟨hA, hB⟩ := legPoly_deriv_pair u n
            dsimp [P, dP]; push_cast at hA hB ⊢; linear_combination hA - u * hB
          have hdL : HasDerivAt (fun u => (1 - u ^ 2) * dP.eval u)
              (-2 * s * dP.eval s + (1 - s ^ 2) * d2P.eval s) s := by
            have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * s) s :=
              ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)).congr_deriv (by ring)
            exact h1.mul (dP.hasDerivAt s)
          have hdR : HasDerivAt (fun u => ((n + 1 : ℕ) : ℝ) * ((legPoly n).eval u - u * P.eval u))
              (((n + 1 : ℕ) : ℝ) * ((Polynomial.derivative (legPoly n)).eval s -
                (P.eval s + s * dP.eval s))) s := by
            have h1 := ((legPoly n).hasDerivAt s).sub ((hasDerivAt_id s).mul (P.hasDerivAt s))
            exact (h1.const_mul ((n + 1 : ℕ) : ℝ)).congr_deriv (by dsimp [P, dP]; ring)
          have heq_f : (fun u => (1 - u ^ 2) * dP.eval u) =
              fun u => ((n + 1 : ℕ) : ℝ) * ((legPoly n).eval u - u * P.eval u) := funext hC
          have hdeq := (heq_f ▸ hdL).unique hdR
          have hB := (legPoly_deriv_pair s n).2
          dsimp [k, P, dP] at hdeq ⊢
          push_cast at hB hdeq ⊢; linear_combination hdeq - ((n : ℝ) + 1) * hB
        have hQ_deriv : ∀ s : ℝ, HasDerivAt Q (2 * s / k * (dP.eval s) ^ 2) s := by
          intro s
          have h1 : HasDerivAt (fun u => (P.eval u) ^ 2) (2 * P.eval s * dP.eval s) s :=
            ((P.hasDerivAt s).pow 2).congr_deriv (by dsimp [dP]; ring)
          have h2a : HasDerivAt (fun u : ℝ => (1 - u ^ 2) / k) (-2 * s / k) s :=
            (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)).div_const k).congr_deriv (by ring)
          have h2b : HasDerivAt (fun u => (dP.eval u) ^ 2) (2 * dP.eval s * d2P.eval s) s :=
            ((dP.hasDerivAt s).pow 2).congr_deriv (by dsimp [d2P]; ring)
          refine (h1.add (h2a.mul h2b)).congr_deriv ?_
          have ho := hode s
          field_simp [hk_pos.ne']
          dsimp only [k] at ho ⊢
          push_cast at ho ⊢
          linear_combination dP.eval s * ho
        have hQ_mono : MonotoneOn Q (Set.Icc 0 1) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
            (fun s _ => (hQ_deriv s).continuousAt.continuousWithinAt)
            (fun s _ => (hQ_deriv s).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [(hQ_deriv s).deriv]
              rw [interior_Icc] at hs
              exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hs.1.le) hk_pos.le)
                (sq_nonneg _))
        have hle1 : Q t ≤ Q 1 := hQ_mono ht ⟨zero_le_one, le_rfl⟩ ht.2
        have hQ1 : Q 1 = 1 := by simp [Q, P, legPoly_eval_one]
        have hsq : (P.eval t) ^ 2 ≤ 1 := by
          have hnn : 0 ≤ (1 - t ^ 2) / k * (dP.eval t) ^ 2 :=
            mul_nonneg (div_nonneg (by nlinarith [ht.1, ht.2]) hk_pos.le) (sq_nonneg _)
          linarith
        exact le_of_sq_le_sq (by simpa [sq_abs] using hsq) zero_le_one
      rw [← legPoly_eval]
      rcases le_or_gt 0 x with hpos | hneg
      · exact hnonneg x ⟨hpos, hx.2⟩
      · have heq : (legPoly (n + 1)).eval x = (-1) ^ (n + 1) * (legPoly (n + 1)).eval (-x) := by
          have := legPoly_eval_neg (-x) (n + 1)
          simpa using this
        rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hnonneg (-x) ⟨by linarith, by linarith [hx.1]⟩

private lemma error_eq_sum_resp (x : ℝ) (e s : ℕ → ℝ) (he0 : e 0 = 0) (he1 : e 1 = 0)
    (hrec : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) * e (k + 1) =
        ((2 * k + 1 : ℕ) : ℝ) * x * e k - (k : ℝ) * e (k - 1) + s k) :
    ∀ m : ℕ, e m = ∑ k ∈ Finset.Ico 1 m, s k * (respShift k (m - k)).eval x := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [he0]
    | 1 => simp [he1]
    | m + 2 =>
        have hstep := hrec (m + 1) (by omega)
        have hstep' : ((m + 2 : ℕ) : ℝ) * e (m + 2) =
            ((2 * (m + 1) + 1 : ℕ) : ℝ) * x * e (m + 1) - ((m + 1 : ℕ) : ℝ) * e m + s (m + 1) := by
          simpa only [Nat.add_sub_cancel] using hstep
        have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have he_eq : e (m + 2) =
            (((2 * (m + 1) + 1 : ℕ) : ℝ) * x * e (m + 1) - ((m + 1 : ℕ) : ℝ) * e m + s (m + 1)) /
              ((m + 2 : ℕ) : ℝ) := by
          field_simp [hne]; linarith [hstep']
        rw [he_eq, ih (m + 1) (by omega), ih m (by omega)]
        rw [show Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        have hterm_last : s (m + 1) * (respShift (m + 1) (m + 2 - (m + 1))).eval x =
            s (m + 1) / ((m + 2 : ℕ) : ℝ) := by
          rw [show m + 2 - (m + 1) = 1 by omega]; simp [respShift]; ring
        rw [hterm_last]
        have hsplit : ∑ k ∈ Finset.Ico 1 m, s k * (respShift k (m - k)).eval x =
            ∑ k ∈ Finset.Ico 1 (m + 1), s k * (respShift k (m - k)).eval x := by
          by_cases hm0 : m = 0
          · subst hm0; simp
          · rw [show Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp)]
            simp [respShift]
        rw [hsplit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, add_div, Finset.sum_div]
        have hsum_eq : ∑ k ∈ Finset.Ico 1 (m + 1), s k * (respShift k (m + 2 - k)).eval x =
            ∑ k ∈ Finset.Ico 1 (m + 1),
              (((2 * (m + 1) + 1 : ℕ) : ℝ) * x * (s k * (respShift k (m + 1 - k)).eval x) -
                ((m + 1 : ℕ) : ℝ) * (s k * (respShift k (m - k)).eval x)) / ((m + 2 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k ≤ m := by simp only [Finset.mem_Ico] at hk; omega
          have hd1 : m + 1 - k = (m - k) + 1 := by omega
          have hd2 : m + 2 - k = (m - k) + 2 := by omega
          have hkadd : k + (m - k) + 1 = m + 1 := by omega
          have hkadd2 : k + (m - k) + 2 = m + 2 := by omega
          rw [hd2, hd1]
          simp only [respShift, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
            Polynomial.eval_X, hkadd, hkadd2]
          ring
        rw [hsum_eq, add_comm]

private lemma float64One_val : float64One.val = 1 := by
  unfold float64One; simp [Float64Val.val]

private lemma prod_delta_step {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hA : 0 ≤ A) :
    |(1 + a) * (1 + b) - 1| ≤ (1 + A) * (1 + B) - 1 := by
  rw [show (1 + a) * (1 + b) - 1 = a + b + a * b by ring]
  have hab : |a * b| ≤ A * B := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hA
  linarith [abs_add_le (a + b) (a * b), abs_add_le a b]

private lemma prod_delta_step_lin {a b A B : ℝ} (ha : |a| ≤ A * u) (hb : |b| ≤ B * u)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A * B ≤ 10 ^ 12) :
    |(1 + a) * (1 + b) - 1| ≤ (A + B + 1 / 1000) * u := by
  have hu0 := u_pos.le
  have hu1 := u_le
  have h := prod_delta_step ha hb (mul_nonneg hA hu0)
  have hsq : A * B * u ^ 2 ≤ (1 / 1000) * u := by
    have : A * B * u ≤ 1 / 1000 := calc
      A * B * u ≤ 10 ^ 12 * (1 / 10 ^ 15) :=
        mul_le_mul hAB hu1 hu0 (by norm_num)
      _ = 1 / 1000 := by norm_num
    calc A * B * u ^ 2 = (A * B * u) * u := by ring
      _ ≤ (1 / 1000) * u := mul_le_mul_of_nonneg_right this hu0
  calc |(1 + a) * (1 + b) - 1|
      ≤ (1 + A * u) * (1 + B * u) - 1 := h
    _ = (A + B) * u + A * B * u ^ 2 := by ring
    _ ≤ (A + B) * u + (1 / 1000) * u := add_le_add le_rfl hsq
    _ = (A + B + 1 / 1000) * u := by ring

private lemma prod_delta_2 {d₁ d₂ : ℝ} (h1 : |d₁| ≤ u) (h2 : |d₂| ≤ u) :
    |(1 + d₁) * (1 + d₂) - 1| ≤ (2001 / 1000) * u := by
  have h := prod_delta_step_lin (A := 1) (B := 1) (by simpa using h1) (by simpa using h2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

private lemma prod_delta_3 {d₁ d₂ d₃ : ℝ} (h1 : |d₁| ≤ u) (h2 : |d₂| ≤ u) (h3 : |d₃| ≤ u) :
    |(1 + d₁) * (1 + d₂) * (1 + d₃) - 1| ≤ (3002 / 1000) * u := by
  have h12 := prod_delta_2 h1 h2
  have h123 := prod_delta_step_lin (A := 2001 / 1000) (B := 1) h12 (by simpa using h3)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h123
  linarith only [h123]

private lemma prod_delta_4 {d₁ d₂ d₃ d₄ : ℝ} (h1 : |d₁| ≤ u) (h2 : |d₂| ≤ u)
    (h3 : |d₃| ≤ u) (h4 : |d₄| ≤ u) :
    |(1 + d₁) * ((1 + d₂) * (1 + d₃) * (1 + d₄)) - 1| ≤ (4003 / 1000) * u := by
  have h234 := prod_delta_3 h2 h3 h4
  have h := prod_delta_step_lin (A := 1) (B := 3002 / 1000) (by simpa using h1) h234
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith only [h]

private lemma prod_delta_5 {d₁ d₂ d₃ d₄ d₅ : ℝ} (h1 : |d₁| ≤ u) (h2 : |d₂| ≤ u)
    (h3 : |d₃| ≤ u) (h4 : |d₄| ≤ u) (h5 : |d₅| ≤ u) :
    |(1 + d₁) * (1 + d₂) * ((1 + d₃) * (1 + d₄) * (1 + d₅)) - 1| ≤ (5004 / 1000) * u := by
  have h12 := prod_delta_2 h1 h2
  have h345 := prod_delta_3 h3 h4 h5
  have h := prod_delta_step_lin (A := 2001 / 1000) (B := 3002 / 1000) h12 h345
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith only [h]

private lemma source_crude_bound {k : ℕ} {del zval pkm1 pk pkp1 M0 : ℝ}
    {d₁ d₂ d₃ d₄ d₅ d₆ : ℝ}
    (hk60 : k ≤ 60) (hdel : 0 ≤ del) (hdel_le : del ≤ 1 / 180000) (hM0 : 0 ≤ M0)
    (hz : |zval| ≤ 1 + del) (hpkm1 : |pkm1| ≤ M0) (hpk : |pk| ≤ M0)
    (hd₁ : |d₁| ≤ u) (hd₂ : |d₂| ≤ u) (hd₃ : |d₃| ≤ u)
    (hd₄ : |d₄| ≤ u) (hd₅ : |d₅| ≤ u) (hd₆ : |d₆| ≤ u)
    (heq : ((k + 1 : ℕ) : ℝ) * pkp1 =
      (((2 * k + 1 : ℕ) : ℝ) * zval * pk * (1 + d₁) * (1 + d₂) -
        (k : ℝ) * pkm1 * (1 + d₃)) * ((1 + d₄) * (1 + d₅) * (1 + d₆))) :
    |((k + 1 : ℕ) : ℝ) * pkp1 - (((2 * k + 1 : ℕ) : ℝ) * zval * pk - (k : ℝ) * pkm1)| ≤
      14 * ((k + 1 : ℕ) : ℝ) * u * M0 := by
  have hsk : ((k + 1 : ℕ) : ℝ) * pkp1 - (((2 * k + 1 : ℕ) : ℝ) * zval * pk - (k : ℝ) * pkm1) =
      ((2 * k + 1 : ℕ) : ℝ) * zval * pk *
        ((1 + d₁) * (1 + d₂) * ((1 + d₄) * (1 + d₅) * (1 + d₆)) - 1) -
      (k : ℝ) * pkm1 * ((1 + d₃) * ((1 + d₄) * (1 + d₅) * (1 + d₆)) - 1) := by
    rw [heq]; ring
  have hfac5 := prod_delta_5 hd₁ hd₂ hd₄ hd₅ hd₆
  have hfac4 := prod_delta_4 hd₃ hd₄ hd₅ hd₆
  have hcoef_lin : ((2 * k + 1 : ℕ) : ℝ) * (1 + del) * (5004 / 1000) +
      (k : ℝ) * (4003 / 1000) ≤ 14 * ((k + 1 : ℕ) : ℝ) := by
    have hk_le_60 : (k : ℝ) ≤ 60 := by exact_mod_cast hk60
    have hstep1 : ((2 * k + 1 : ℕ) : ℝ) * (1 + del) * (5004 / 1000) ≤
        ((2 * k + 1 : ℕ) : ℝ) * (180001 / 180000) * (5004 / 1000) := by
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith only [hdel_le]) (Nat.cast_nonneg _)
    push_cast at hstep1 ⊢
    linarith only [hk_le_60, hstep1]
  have hcoef : ((2 * k + 1 : ℕ) : ℝ) * (1 + del) * ((5004 / 1000) * u) +
      (k : ℝ) * ((4003 / 1000) * u) ≤ 14 * ((k + 1 : ℕ) : ℝ) * u := by
    calc ((2 * k + 1 : ℕ) : ℝ) * (1 + del) * ((5004 / 1000) * u) +
            (k : ℝ) * ((4003 / 1000) * u)
        = (((2 * k + 1 : ℕ) : ℝ) * (1 + del) * (5004 / 1000) +
            (k : ℝ) * (4003 / 1000)) * u := by ring
      _ ≤ 14 * ((k + 1 : ℕ) : ℝ) * u := mul_le_mul_of_nonneg_right hcoef_lin u_pos.le
  calc |((k + 1 : ℕ) : ℝ) * pkp1 - (((2 * k + 1 : ℕ) : ℝ) * zval * pk - (k : ℝ) * pkm1)|
      ≤ |((2 * k + 1 : ℕ) : ℝ) * zval * pk *
            ((1 + d₁) * (1 + d₂) * ((1 + d₄) * (1 + d₅) * (1 + d₆)) - 1)| +
          |(k : ℝ) * pkm1 * ((1 + d₃) * ((1 + d₄) * (1 + d₅) * (1 + d₆)) - 1)| := by
        rw [hsk]; exact abs_sub _ _
    _ ≤ ((2 * k + 1 : ℕ) : ℝ) * (1 + del) * M0 * ((5004 / 1000) * u) +
          (k : ℝ) * M0 * ((4003 / 1000) * u) := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
            hpk (abs_nonneg _) (by positivity)) hfac5 (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpkm1 (Nat.cast_nonneg _))
            hfac4 (abs_nonneg _) (by positivity)
    _ = (((2 * k + 1 : ℕ) : ℝ) * (1 + del) * ((5004 / 1000) * u) +
          (k : ℝ) * ((4003 / 1000) * u)) * M0 := by ring
    _ ≤ 14 * ((k + 1 : ℕ) : ℝ) * u * M0 := mul_le_mul_of_nonneg_right hcoef hM0

private lemma source_sharp_bound {k : ℕ} {del zval pkm1 pk pkp1 M0 : ℝ}
    {d₁ d₂ d₃ d₄ d₅ d₆ : ℝ}
    (hk1 : 1 ≤ k) (hdel : 0 ≤ del) (hdel_le : del ≤ 1 / 180000) (hM0 : 0 ≤ M0)
    (hz : |zval| ≤ 1 + del) (hpkm1 : |pkm1| ≤ M0) (hpk : |pk| ≤ M0) (hpkp1 : |pkp1| ≤ M0)
    (hd₁ : |d₁| ≤ u) (hd₂ : |d₂| ≤ u) (hd₃ : |d₃| ≤ u)
    (hd₄ : |d₄| ≤ u) (hd₅ : |d₅| ≤ u) (hd₆ : |d₆| ≤ u)
    (heq : ((k + 1 : ℕ) : ℝ) * pkp1 =
      (((2 * k + 1 : ℕ) : ℝ) * zval * pk * (1 + d₁) * (1 + d₂) -
        (k : ℝ) * pkm1 * (1 + d₃)) * ((1 + d₄) * (1 + d₅) * (1 + d₆))) :
    |((k + 1 : ℕ) : ℝ) * pkp1 - (((2 * k + 1 : ℕ) : ℝ) * zval * pk - (k : ℝ) * pkm1)| ≤
      11 * ((k + 1 : ℕ) : ℝ) * u * M0 := by
  set D : ℝ := (1 + d₄) * (1 + d₅) * (1 + d₆)
  have hu0 := u_pos.le
  have hu1 := u_le
  have h1u : 0 ≤ 1 - u := by linarith only [hu1]
  have hd4_lo : 1 - u ≤ 1 + d₄ := by linarith only [(abs_le.mp hd₄).1]
  have hd5_lo : 1 - u ≤ 1 + d₅ := by linarith only [(abs_le.mp hd₅).1]
  have hd6_lo : 1 - u ≤ 1 + d₆ := by linarith only [(abs_le.mp hd₆).1]
  have hD_lo : (1 - u) ^ 3 ≤ D := by
    have h45 : (1 - u) * (1 - u) ≤ (1 + d₄) * (1 + d₅) :=
      mul_le_mul hd4_lo hd5_lo h1u (h1u.trans hd4_lo)
    calc (1 - u) ^ 3 = (1 - u) * (1 - u) * (1 - u) := by ring
      _ ≤ (1 + d₄) * (1 + d₅) * (1 + d₆) :=
          mul_le_mul h45 hd6_lo h1u ((mul_nonneg h1u h1u).trans h45)
  have hD_ge : (999 / 1000 : ℝ) ≤ (1 - u) ^ 3 := by
    have hu3 : u ^ 3 ≤ u := by
      have hu2 : u ^ 2 ≤ 1 := by
        calc u ^ 2 = u * u := by ring
          _ ≤ (1 / 10 ^ 15) * (1 / 10 ^ 15) := mul_le_mul hu1 hu1 hu0 (by norm_num)
          _ ≤ 1 := by norm_num
      calc u ^ 3 = u ^ 2 * u := by ring
        _ ≤ 1 * u := mul_le_mul_of_nonneg_right hu2 hu0
        _ = u := one_mul u
    calc (999 / 1000 : ℝ) ≤ 1 - 4 * u := by linarith only [hu1]
      _ ≤ 1 - 3 * u - u ^ 3 := by linarith only [hu3]
      _ ≤ 1 - 3 * u + 3 * u ^ 2 - u ^ 3 := by linarith only [sq_nonneg u]
      _ = (1 - u) ^ 3 := by ring
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) (hD_ge.trans hD_lo)
  have hD_diff := prod_delta_3 hd₄ hd₅ hd₆
  have hinvD : |1 - 1 / D| ≤ (301 / 100 : ℝ) * u := by
    rw [show 1 - 1 / D = (D - 1) / D by field_simp [hD_pos.ne'], abs_div, abs_of_pos hD_pos,
      div_le_iff₀ hD_pos]
    calc |D - 1| ≤ (3002 / 1000) * u := hD_diff
      _ ≤ (301 / 100) * u * (999 / 1000) := by linarith only [hu0]
      _ ≤ (301 / 100) * u * D := mul_le_mul_of_nonneg_left (hD_ge.trans hD_lo) (by positivity)
  have h12 : |(1 + d₁) * (1 + d₂) - 1| ≤ (201 / 100 : ℝ) * u := by
    have := prod_delta_2 hd₁ hd₂
    linarith only [this, hu0]
  have hsk_eq : ((k + 1 : ℕ) : ℝ) * pkp1 - (((2 * k + 1 : ℕ) : ℝ) * zval * pk - (k : ℝ) * pkm1) =
      ((k + 1 : ℕ) : ℝ) * pkp1 * (1 - 1 / D) +
      ((2 * k + 1 : ℕ) : ℝ) * zval * pk * ((1 + d₁) * (1 + d₂) - 1) -
      (k : ℝ) * pkm1 * d₃ := by
    have heq' : ((2 * k + 1 : ℕ) : ℝ) * zval * pk * (1 + d₁) * (1 + d₂) -
        (k : ℝ) * pkm1 * (1 + d₃) = ((k + 1 : ℕ) : ℝ) * pkp1 / D :=
      (eq_div_iff hD_pos.ne').mpr heq.symm
    rw [show ((k + 1 : ℕ) : ℝ) * pkp1 * (1 - 1 / D) =
        ((k + 1 : ℕ) : ℝ) * pkp1 - ((k + 1 : ℕ) : ℝ) * pkp1 / D by ring, ← heq']
    ring
  have ht1 : |((k + 1 : ℕ) : ℝ) * pkp1 * (1 - 1 / D)| ≤
      ((k + 1 : ℕ) : ℝ) * M0 * ((301 / 100) * u) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpkp1 (Nat.cast_nonneg _))
      hinvD (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hM0)
  have ht2 : |((2 * k + 1 : ℕ) : ℝ) * zval * pk * ((1 + d₁) * (1 + d₂) - 1)| ≤
      ((2 * k + 1 : ℕ) : ℝ) * (1 + del) * M0 * ((201 / 100) * u) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
      hpk (abs_nonneg _) (by positivity)) h12 (abs_nonneg _) (by positivity)
  have ht3 : |(k : ℝ) * pkm1 * d₃| ≤ (k : ℝ) * M0 * u := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpkm1 (Nat.cast_nonneg _))
      hd₃ (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hM0)
  calc |((k + 1 : ℕ) : ℝ) * pkp1 - (((2 * k + 1 : ℕ) : ℝ) * zval * pk - (k : ℝ) * pkm1)|
      ≤ |((k + 1 : ℕ) : ℝ) * pkp1 * (1 - 1 / D) +
          ((2 * k + 1 : ℕ) : ℝ) * zval * pk * ((1 + d₁) * (1 + d₂) - 1)| +
          |(k : ℝ) * pkm1 * d₃| := by rw [hsk_eq]; exact abs_sub _ _
    _ ≤ ((k + 1 : ℕ) : ℝ) * M0 * ((301 / 100) * u) +
          ((2 * k + 1 : ℕ) : ℝ) * (1 + del) * M0 * ((201 / 100) * u) +
          (k : ℝ) * M0 * u := add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3
    _ = (((k + 1 : ℕ) : ℝ) * (301 / 100) +
          ((2 * k + 1 : ℕ) : ℝ) * (1 + del) * (201 / 100) + (k : ℝ)) * (u * M0) := by ring
    _ ≤ (11 * ((k + 1 : ℕ) : ℝ)) * (u * M0) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hu0 hM0)
        have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hstep : ((2 * k + 1 : ℕ) : ℝ) * (1 + del) * (201 / 100) ≤
            ((2 * k + 1 : ℕ) : ℝ) * (180001 / 180000) * (201 / 100) := by
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_left (by linarith only [hdel_le]) (Nat.cast_nonneg _)
        push_cast at hstep ⊢
        linarith only [hk1r, hstep]
    _ = 11 * ((k + 1 : ℕ) : ℝ) * u * M0 := by ring

end NSOrbit.Rnd330Main

namespace NSOrbit

open NSOrbit.Rnd4a NSOrbit.Rnd330Main

theorem rnd_330 : RND_330 := by
  intro M n z del hn hz hdel hz_bd h2 hgood
  match n with
  | 0 =>
      simp [legendreVal, legendrePair, legendreExact, float64One_val]
      norm_num
  | 1 =>
      simp only [legendreVal, legendrePair, legendreExact, Nat.cast_one, sub_self, mul_zero,
        zero_mul, abs_zero, le_refl, true_and]
      have hdel_le : del ≤ 1 / 150 := by
        simp only [Nat.cast_one, one_mul] at h2
        linarith [Real.sqrt_nonneg (2 * del + del ^ 2)]
      linarith [hz_bd]
  | m + 2 =>
      set n' : ℕ := m + 2
      have hn'_ge2 : 2 ≤ n' := by omega
      have hdel_sq : del ≤ 1 / (45000 * (n' : ℝ) ^ 2) := by
        have h1 : (n' : ℝ) * Real.sqrt (2 * del) ≤ 1 / 150 := by
          have : Real.sqrt (2 * del) ≤ del + Real.sqrt (2 * del + del ^ 2) := by
            linarith [Real.sqrt_le_sqrt (show 2 * del ≤ 2 * del + del ^ 2 by nlinarith)]
          exact (mul_le_mul_of_nonneg_left this (by positivity)).trans h2
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
        have hpos : (0 : ℝ) < 45000 * (n' : ℝ) ^ 2 := by positivity
        rw [le_div_iff₀ hpos]; linarith
      have hdel_le_small : del ≤ 1 / 180000 :=
        hdel_sq.trans (one_div_le_one_div_of_le (by norm_num) (by
          have : (4 : ℝ) ≤ (n' : ℝ) ^ 2 := by
            have : (2 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_ge2
            nlinarith
          nlinarith))
      have hgr := growth_factor_le hdel h2

      have hP_bd : ∀ j : ℕ, j ≤ n' → |legendreExact z.val j| ≤ 10067 / 10000 := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simp [legendreExact]; norm_num
        · rw [← legPoly_eval]
          have hgr_j : (1 + del + Real.sqrt (2 * del + del ^ 2)) ^ j ≤ 10067 / 10000 :=
            (pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg (2 * del + del ^ 2)]) hj).trans hgr
          have hcheb := poly_chebyshev_growth (Nat.pos_of_ne_zero hj0) (legPoly_natDegree_le j)
            zero_le_one hdel (fun x hx => by rw [legPoly_eval]; exact legendreExact_bound_closed j hx) hz_bd
          linarith

      have hresp_bd : ∀ k j : ℕ, k ≤ j → j ≤ n' →
          |(respShift k (j - k)).eval z.val| ≤ (10067 / 10000) * (((j - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        intro k j hkj hjn
        by_cases hjeq : j = k
        · subst hjeq; simp [respShift]
        · have hd_pos : 1 ≤ j - k := by omega
          have hgr_d : (1 + del + Real.sqrt (2 * del + del ^ 2)) ^ (j - k) ≤ 10067 / 10000 :=
            (pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg (2 * del + del ^ 2)])
              (show j - k ≤ n' by omega)).trans hgr
          have hcheb := poly_chebyshev_growth hd_pos (respShift_natDegree_le k (j - k))
            (by positivity) hdel (fun x hx => resp_bound_closed k (j - k) hx) hz_bd
          calc |(respShift k (j - k)).eval z.val|
              ≤ (((j - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
                  (1 + del + Real.sqrt (2 * del + del ^ 2)) ^ (j - k) := hcheb
            _ ≤ (((j - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (10067 / 10000) :=
                mul_le_mul_of_nonneg_left hgr_d (by positivity)
            _ = (10067 / 10000) * (((j - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by ring

      let p : ℕ → ℝ := fun j => (legendreVal M z j).val
      let e : ℕ → ℝ := fun j => p j - legendreExact z.val j
      let s : ℕ → ℝ := fun k =>
        ((k + 1 : ℕ) : ℝ) * p (k + 1) - (((2 * k + 1 : ℕ) : ℝ) * z.val * p k - (k : ℝ) * p (k - 1))
      have hp_step : ∀ k : ℕ, 1 ≤ k →
          p (k + 1) = (legendreStep M z k (legendreVal M z (k - 1)) (legendreVal M z k)).val := by
        intro k hk
        cases k with
        | zero => omega
        | succ k' => rfl
      have he0 : e 0 = 0 := by simp [e, p, legendreVal, legendrePair, legendreExact, float64One_val]
      have he1 : e 1 = 0 := by simp [e, p, legendreVal, legendrePair, legendreExact]
      have he_rec : ∀ k : ℕ, 1 ≤ k →
          ((k + 1 : ℕ) : ℝ) * e (k + 1) =
            ((2 * k + 1 : ℕ) : ℝ) * z.val * e k - (k : ℝ) * e (k - 1) + s k := by
        intro k hk
        cases k with
        | zero => omega
        | succ k' =>
            dsimp only [e, s]
            have hP : ((k' + 2 : ℕ) : ℝ) * legendreExact z.val (k' + 2) =
                ((2 * (k' + 1) + 1 : ℕ) : ℝ) * z.val * legendreExact z.val (k' + 1) -
                  ((k' + 1 : ℕ) : ℝ) * legendreExact z.val k' := by
              dsimp only [legendreExact]
              have hne : ((k' + 2 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hne]
            simp only [Nat.add_sub_cancel] at hP ⊢
            linarith
      have hpair_eq : ∀ k : ℕ, 1 ≤ k →
          legendrePair M z (k - 1) = (legendreVal M z (k - 1), legendreVal M z k) := by
        intro k hk
        cases k with
        | zero => omega
        | succ k' =>
            cases k' with
            | zero => rfl
            | succ k'' => rfl

      set M0 : ℝ := 10068 / 10000
      have hp_bd : ∀ j : ℕ, j ≤ n' → |p j| ≤ M0 := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          intro hj
          match j with
          | 0 => simp [p, legendreVal, legendrePair, float64One_val, M0]; norm_num
          | 1 =>
              have : p 1 = z.val := rfl
              rw [this]; dsimp only [M0]; linarith [hz_bd, hdel_le_small]
          | j' + 2 =>
              have hs_crude : ∀ k : ℕ, 1 ≤ k → k ≤ j' + 1 →
                  |s k| ≤ 14 * ((k + 1 : ℕ) : ℝ) * u * M0 := by
                intro k hk1 hkj
                have hgk := hgood k hk1 (by omega)
                rw [hpair_eq k hk1] at hgk
                obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, hd₁, hd₂, hd₃, hd₄, hd₅, hd₆, heq⟩ :=
                  legendreStep_six_deltas M z k _ _ (by omega) hgk
                rw [← hp_step k hk1] at heq
                exact source_crude_bound (by omega) hdel hdel_le_small (by dsimp [M0]; norm_num)
                  hz_bd (ih (k - 1) (by omega) (by omega)) (ih k (by omega) (by omega))
                  hd₁ hd₂ hd₃ hd₄ hd₅ hd₆ heq
              have he_eq := error_eq_sum_resp z.val e s he0 he1 he_rec (j' + 2)
              have he_bd : |e (j' + 2)| ≤ 1 / 10 ^ 10 := by
                rw [he_eq]
                calc |∑ k ∈ Finset.Ico 1 (j' + 2), s k * (respShift k (j' + 2 - k)).eval z.val|
                    ≤ ∑ k ∈ Finset.Ico 1 (j' + 2), |s k| * |(respShift k (j' + 2 - k)).eval z.val| := by
                      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                      rw [abs_mul]
                  _ ≤ ∑ k ∈ Finset.Ico 1 (j' + 2),
                        (14 * ((k + 1 : ℕ) : ℝ) * u * M0) *
                          ((10067 / 10000) * (((j' + 2 - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
                      have hu0 := u_pos.le
                      refine Finset.sum_le_sum fun k hk => ?_
                      simp only [Finset.mem_Ico] at hk
                      exact mul_le_mul (hs_crude k hk.1 (by omega))
                        (hresp_bd k (j' + 2) (by omega) hj) (abs_nonneg _) (by dsimp [M0]; positivity)
                  _ = 14 * M0 * (10067 / 10000) * u * ∑ k ∈ Finset.Ico 1 (j' + 2), ((j' + 2 - k : ℕ) : ℝ) := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun k _ => ?_
                      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                      field_simp [hne]
                  _ ≤ 14 * M0 * (10067 / 10000) * u * (60 * 60) := by
                      have hu0 := u_pos.le
                      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [M0]; positivity)
                      calc ∑ k ∈ Finset.Ico 1 (j' + 2), ((j' + 2 - k : ℕ) : ℝ)
                          ≤ ∑ _k ∈ Finset.Ico 1 (j' + 2), (60 : ℝ) :=
                            Finset.sum_le_sum fun k _ => by exact_mod_cast (show j' + 2 - k ≤ 60 by omega)
                        _ = ((j' + 1 : ℕ) : ℝ) * 60 := by simp [Nat.card_Ico]
                        _ ≤ 60 * 60 := mul_le_mul_of_nonneg_right
                            (by exact_mod_cast (show j' + 1 ≤ 60 by omega)) (by norm_num)
                  _ ≤ 1 / 10 ^ 10 := by
                      calc 14 * M0 * (10067 / 10000) * u * (60 * 60)
                          ≤ 14 * M0 * (10067 / 10000) * (1 / 10 ^ 15) * (60 * 60) := by
                            dsimp [M0]; linarith only [u_le]
                        _ ≤ 1 / 10 ^ 10 := by dsimp [M0]; norm_num
              have htri : |p (j' + 2)| ≤ |legendreExact z.val (j' + 2)| + |e (j' + 2)| := by
                have : p (j' + 2) = legendreExact z.val (j' + 2) + e (j' + 2) := by dsimp [e]; ring
                rw [this]; exact abs_add_le _ _
              dsimp only [M0]
              norm_num at he_bd
              linarith [hP_bd (j' + 2) hj, he_bd, htri]

      have hs_sharp : ∀ k : ℕ, 1 ≤ k → k < n' → |s k| ≤ 11 * ((k + 1 : ℕ) : ℝ) * u * M0 := by
        intro k hk1 hkn
        have hgk := hgood k hk1 hkn
        rw [hpair_eq k hk1] at hgk
        obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, hd₁, hd₂, hd₃, hd₄, hd₅, hd₆, heq⟩ :=
          legendreStep_six_deltas M z k _ _ (by omega) hgk
        rw [← hp_step k hk1] at heq
        exact source_sharp_bound hk1 hdel hdel_le_small (by dsimp [M0]; norm_num)
          hz_bd (hp_bd (k - 1) (by omega)) (hp_bd k (by omega)) (hp_bd (k + 1) (by omega))
          hd₁ hd₂ hd₃ hd₄ hd₅ hd₆ heq

      refine ⟨?_, hP_bd n' le_rfl⟩
      change |e n'| ≤ (57 / 10 : ℝ) * (n' : ℝ) * ((n' : ℝ) - 1) * u
      rw [error_eq_sum_resp z.val e s he0 he1 he_rec n']
      have hsum_tri : ∑ k ∈ Finset.Ico 1 n', ((n' - k : ℕ) : ℝ) = (n' : ℝ) * ((n' : ℝ) - 1) / 2 := by
        have hnat : ∀ r : ℕ, 1 ≤ r → ∑ k ∈ Finset.Ico 1 r, (r - k) * 2 = r * (r - 1) := by
          intro r hr
          induction r with
          | zero => omega
          | succ r' ih =>
              cases r' with
              | zero => simp
              | succ r'' =>
                  rw [show Finset.Ico 1 (r'' + 2) = insert (r'' + 1) (Finset.Ico 1 (r'' + 1)) by
                    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
                    Finset.sum_insert (by simp)]
                  have hshift : ∑ k ∈ Finset.Ico 1 (r'' + 1), (r'' + 2 - k) * 2 =
                      ∑ k ∈ Finset.Ico 1 (r'' + 1), ((r'' + 1 - k) * 2 + 2) :=
                    Finset.sum_congr rfl fun k hk => by simp only [Finset.mem_Ico] at hk; omega
                  rw [hshift, Finset.sum_add_distrib, ih (by omega)]
                  simp [Nat.card_Ico]; ring
        have hcast : (∑ k ∈ Finset.Ico 1 n', ((n' - k : ℕ) : ℝ)) * 2 = (n' : ℝ) * ((n' : ℝ) - 1) := by
          have := congrArg (Nat.cast (R := ℝ)) (hnat n' (by omega))
          push_cast [Nat.cast_sub (by omega : 1 ≤ n')] at this
          simpa [Finset.sum_mul] using this
        linarith
      calc |∑ k ∈ Finset.Ico 1 n', s k * (respShift k (n' - k)).eval z.val|
          ≤ ∑ k ∈ Finset.Ico 1 n', |s k| * |(respShift k (n' - k)).eval z.val| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
        _ ≤ ∑ k ∈ Finset.Ico 1 n',
              (11 * ((k + 1 : ℕ) : ℝ) * u * M0) *
                ((10067 / 10000) * (((n' - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
            have hu0 := u_pos.le
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_Ico] at hk
            exact mul_le_mul (hs_sharp k hk.1 hk.2)
              (hresp_bd k n' hk.2.le le_rfl) (abs_nonneg _) (by dsimp [M0]; positivity)
        _ = 11 * M0 * (10067 / 10000) * u * ∑ k ∈ Finset.Ico 1 n', ((n' - k : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
        _ = (11 * M0 * (10067 / 10000) / 2) * (n' : ℝ) * ((n' : ℝ) - 1) * u := by
            rw [hsum_tri]; ring
        _ ≤ (57 / 10 : ℝ) * (n' : ℝ) * ((n' : ℝ) - 1) * u := by
            have hnn : 0 ≤ (n' : ℝ) * ((n' : ℝ) - 1) * u :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by
                have : (1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (show 1 ≤ n' by omega)
                linarith)) u_pos.le
            have hconst : 11 * M0 * (10067 / 10000) / 2 ≤ 57 / 10 := by dsimp [M0]; norm_num
            calc (11 * M0 * (10067 / 10000) / 2) * (n' : ℝ) * ((n' : ℝ) - 1) * u
                = (11 * M0 * (10067 / 10000) / 2) * ((n' : ℝ) * ((n' : ℝ) - 1) * u) := by ring
              _ ≤ (57 / 10 : ℝ) * ((n' : ℝ) * ((n' : ℝ) - 1) * u) :=
                  mul_le_mul_of_nonneg_right hconst hnn
              _ = (57 / 10 : ℝ) * (n' : ℝ) * ((n' : ℝ) - 1) * u := by ring

end NSOrbit
