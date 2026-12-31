import NSOrbit.Statements.Rnd3aA
import NSOrbit.Proofs.Rnd01Main

open scoped BigOperators Classical
open NSOrbit.Rnd3a

namespace NSOrbit.Rnd200Main

private lemma u_pos : (0 : ℝ) < u := by
  unfold u; positivity

private lemma u_lt_one : u < 1 := by
  unfold u; norm_num

private lemma one_sub_u_pos : 0 < 1 - u := by
  linarith [u_lt_one]

private lemma one_sub_u_le_one : 1 - u ≤ 1 := by
  linarith [u_pos]

private lemma one_sub_u_pow_pos (k : ℕ) : 0 < (1 - u) ^ k :=
  pow_pos one_sub_u_pos k

private lemma one_sub_u_pow_le_one (k : ℕ) : (1 - u) ^ k ≤ 1 :=
  pow_le_one₀ one_sub_u_pos.le one_sub_u_le_one

private lemma hasCount_mono {j k : ℕ} {y y' : ℝ} (hjk : j ≤ k) (h : HasCount j y y') :
    HasCount k y y' := by
  rcases h with ⟨rho, hlo, hhi, hEq⟩
  have hpow : (1 - u) ^ k ≤ (1 - u) ^ j :=
    pow_le_pow_of_le_one one_sub_u_pos.le one_sub_u_le_one hjk
  have hinv : ((1 - u) ^ j)⁻¹ ≤ ((1 - u) ^ k)⁻¹ :=
    inv_anti₀ (one_sub_u_pow_pos k) hpow
  exact ⟨rho, le_trans hpow hlo, le_trans hhi hinv, hEq⟩

private lemma hasCount_mul {j k : ℕ} {y z y' z' : ℝ}
    (hy : HasCount j y y') (hz : HasCount k z z') :
    HasCount (j + k) (y * z) (y' * z') := by
  rcases hy with ⟨r1, h1lo, h1hi, h1eq⟩
  rcases hz with ⟨r2, h2lo, h2hi, h2eq⟩
  have h1p : 0 < r1 := lt_of_lt_of_le (one_sub_u_pow_pos j) h1lo
  have h2p : 0 < r2 := lt_of_lt_of_le (one_sub_u_pow_pos k) h2lo
  refine ⟨r1 * r2, ?_, ?_, by rw [h1eq, h2eq]; ring⟩
  · rw [pow_add]
    exact mul_le_mul h1lo h2lo (one_sub_u_pow_pos k).le h1p.le
  · rw [pow_add, mul_inv]
    exact mul_le_mul h1hi h2hi h2p.le (inv_nonneg.mpr (one_sub_u_pow_pos j).le)

private lemma hasCount_one_of_abs_le {y y' : ℝ} (hy : 0 ≤ y) (h : |y' - y| ≤ u * y) :
    HasCount 1 y y' := by
  by_cases hy0 : y = 0
  · subst hy0
    simp only [sub_zero, mul_zero] at h
    have hy'0 : y' = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    exact ⟨1, by simpa using one_sub_u_le_one,
      by simpa using (one_le_inv₀ one_sub_u_pos).mpr one_sub_u_le_one, by simp [hy'0]⟩
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have hbounds := abs_le.mp h
    refine ⟨y' / y, ?_, ?_, by field_simp⟩
    · rw [pow_one, le_div_iff₀ hypos]
      linarith
    · rw [pow_one, div_le_iff₀ hypos]
      have hmul_le : (1 + u) * (1 - u) ≤ 1 := by nlinarith [sq_nonneg u]
      have h1u : 1 + u ≤ (1 - u)⁻¹ := by
        calc 1 + u = ((1 + u) * (1 - u)) * (1 - u)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ one_sub_u_pos.ne', mul_one]
          _ ≤ 1 * (1 - u)⁻¹ := mul_le_mul_of_nonneg_right hmul_le (inv_nonneg.mpr one_sub_u_pos.le)
          _ = (1 - u)⁻¹ := one_mul _
      have htop : y' ≤ (1 + u) * y := by linarith
      exact le_trans htop (mul_le_mul_of_nonneg_right h1u hy)

private lemma hasCount_trans {j k : ℕ} {y y' y'' : ℝ}
    (h1 : HasCount j y y') (h2 : HasCount k y' y'') :
    HasCount (j + k) y y'' := by
  rcases h1 with ⟨r1, h1lo, h1hi, h1eq⟩
  rcases h2 with ⟨r2, h2lo, h2hi, h2eq⟩
  have h1p : 0 < r1 := lt_of_lt_of_le (one_sub_u_pow_pos j) h1lo
  have h2p : 0 < r2 := lt_of_lt_of_le (one_sub_u_pow_pos k) h2lo
  refine ⟨r1 * r2, ?_, ?_, by rw [h2eq, h1eq]; ring⟩
  · rw [pow_add]
    exact mul_le_mul h1lo h2lo (one_sub_u_pow_pos k).le h1p.le
  · rw [pow_add, mul_inv]
    exact mul_le_mul h1hi h2hi h2p.le (inv_nonneg.mpr (one_sub_u_pow_pos j).le)

private lemma hasCount_add {j k : ℕ} {y z y' z' : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hcy : HasCount j y y') (hcz : HasCount k z z') :
    HasCount (max j k) (y + z) (y' + z') := by
  rcases hasCount_mono (le_max_left j k) hcy with ⟨r1, h1lo, h1hi, h1eq⟩
  rcases hasCount_mono (le_max_right j k) hcz with ⟨r2, h2lo, h2hi, h2eq⟩
  by_cases hsum : y + z = 0
  · have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    exact ⟨1, by simpa using one_sub_u_pow_le_one _,
      by simpa using (one_le_inv₀ (one_sub_u_pow_pos _)).mpr (one_sub_u_pow_le_one _),
      by simp [h1eq, h2eq, hy0, hz0]⟩
  · have hpos : 0 < y + z := lt_of_le_of_ne (add_nonneg hy hz) (Ne.symm hsum)
    refine ⟨(y * r1 + z * r2) / (y + z), ?_, ?_, by rw [h1eq, h2eq]; field_simp⟩
    · rw [le_div_iff₀ hpos]
      nlinarith
    · rw [div_le_iff₀ hpos]
      nlinarith

private lemma hasCount_nonneg {k : ℕ} {y y' : ℝ} (hy : 0 ≤ y) (h : HasCount k y y') : 0 ≤ y' := by
  rcases h with ⟨r, hlo, _, hEq⟩
  rw [hEq]
  exact mul_nonneg hy (le_trans (one_sub_u_pow_pos k).le hlo)

private lemma add_rn_isFin (M : ArithModel) {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.add_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h ⊢

private lemma exists_forall₂_of_perm {α β : Type*} {R : α → β → Prop}
    {l1 l2 : List α} {ys2 : List β} (p : l1.Perm l2) (h : List.Forall₂ R l2 ys2) :
    ∃ ys1 : List β, ys1.Perm ys2 ∧ List.Forall₂ R l1 ys1 := by
  induction p generalizing ys2 with
  | nil =>
    cases h
    exact ⟨[], List.Perm.nil, List.Forall₂.nil⟩
  | cons x _ ih =>
    cases h with
    | cons hxy hrest =>
      obtain ⟨ys1, hp, hrel⟩ := ih hrest
      exact ⟨_ :: ys1, hp.cons _, List.Forall₂.cons hxy hrel⟩
  | swap x y _ =>
    cases h with
    | cons h1 hrest =>
      cases hrest with
      | cons h2 hrest' =>
        exact ⟨_ :: _ :: _, List.Perm.swap _ _ _,
          List.Forall₂.cons h2 (List.Forall₂.cons h1 hrest')⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨ysMid, hp2, hrel2⟩ := ih2 h
    obtain ⟨ys1, hp1, hrel1⟩ := ih1 hrel2
    exact ⟨ys1, hp1.trans hp2, hrel1⟩

private lemma leafVals_length_pos (t : OutsideFactsV2.SumTree) : 0 < t.leafVals.length := by
  induction t with
  | leaf a => simp [OutsideFactsV2.SumTree.leafVals]
  | add t1 t2 ih1 ih2 => simp [OutsideFactsV2.SumTree.leafVals]; omega

private lemma forall₂_append_left {α β : Type*} {R : α → β → Prop}
    {l1 l2 : List α} {ys : List β} (h : List.Forall₂ R (l1 ++ l2) ys) :
    ∃ ys1 ys2, ys = ys1 ++ ys2 ∧ List.Forall₂ R l1 ys1 ∧ List.Forall₂ R l2 ys2 := by
  induction l1 generalizing ys with
  | nil => exact ⟨[], ys, rfl, .nil, h⟩
  | cons a l1 ih =>
    cases h with
    | cons hxy hrest =>
      obtain ⟨ys1, ys2, rfl, h1, h2⟩ := ih hrest
      exact ⟨_ :: ys1, ys2, rfl, .cons hxy h1, h2⟩

private lemma sum_nonneg_of_forall₂ {α : Type*} {R : α → ℝ → Prop}
    {l : List α} {ys : List ℝ} (h : List.Forall₂ R l ys) (hnn : ∀ a y, R a y → 0 ≤ y) :
    0 ≤ ys.sum := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp only [List.sum_cons]; exact add_nonneg (hnn _ _ hab) ih

private lemma forall₂_ofFn {α β : Type*} {R : α → β → Prop}
    {N : ℕ} (f : Fin N → α) (g : Fin N → β) (h : ∀ i, R (f i) (g i)) :
    List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (f ∘ Fin.succ) (g ∘ Fin.succ) (fun i => h i.succ))

private lemma sumTree_hasCount_bound (M : ArithModel) (K : ℕ) (t : OutsideFactsV2.SumTree)
    (ys : List ℝ)
    (hR : List.Forall₂ (fun (f : Float64Val) (y : ℝ) => f.IsFin ∧ 0 ≤ y ∧ HasCount K y f.val)
      t.leafVals ys)
    (ht_fin : (t.evalRN M).IsFin) :
    HasCount (K + (t.leafVals.length - 1)) ys.sum (t.evalRN M).val := by
  induction t generalizing ys with
  | leaf a =>
    cases hR with
    | cons hrel hnil =>
      cases hnil
      simpa [OutsideFactsV2.SumTree.leafVals, OutsideFactsV2.SumTree.evalRN] using hrel.2.2
  | add t1 t2 ih1 ih2 =>
    simp only [OutsideFactsV2.SumTree.leafVals] at hR ⊢
    obtain ⟨ys1, ys2, hyeq, hR1, hR2⟩ := forall₂_append_left hR
    subst hyeq
    have hfin_pair := add_rn_isFin M
      (show (M.add_rn (t1.evalRN M) (t2.evalRN M)).IsFin by
        simpa [OutsideFactsV2.SumTree.evalRN] using ht_fin)
    have h1 := ih1 ys1 hR1 hfin_pair.1
    have h2 := ih2 ys2 hR2 hfin_pair.2
    have hys1_nn : 0 ≤ ys1.sum := sum_nonneg_of_forall₂ hR1 (fun _ _ h => h.2.1)
    have hys2_nn : 0 ≤ ys2.sum := sum_nonneg_of_forall₂ hR2 (fun _ _ h => h.2.1)
    have hsum_cnt := hasCount_add hys1_nn hys2_nn h1 h2
    have hlen1 := leafVals_length_pos t1
    have hlen2 := leafVals_length_pos t2
    have hmax_le : max (K + (t1.leafVals.length - 1)) (K + (t2.leafVals.length - 1)) ≤
        K + (t1.leafVals.length + t2.leafVals.length - 2) := by omega
    have hsum_cnt' := hasCount_mono hmax_le hsum_cnt
    have hv1_nn : 0 ≤ (t1.evalRN M).val := hasCount_nonneg hys1_nn h1
    have hv2_nn : 0 ≤ (t2.evalRN M).val := hasCount_nonneg hys2_nn h2
    have hv12_nn : 0 ≤ (t1.evalRN M).val + (t2.evalRN M).val := add_nonneg hv1_nn hv2_nn
    cases hv1eq : t1.evalRN M with
    | finite v1 hv1 =>
      cases hv2eq : t2.evalRN M with
      | finite v2 hv2 =>
        have hadd_eq : (OutsideFactsV2.SumTree.add t1 t2).evalRN M =
            roundRNVal M.rn M.rn_mem (v1 + v2) := by
          simp [OutsideFactsV2.SumTree.evalRN, hv1eq, hv2eq, M.add_rn_eq, ieeeAdd]
        rw [hadd_eq] at ht_fin ⊢
        unfold roundRNVal at ht_fin ⊢
        split_ifs at ht_fin ⊢ with hle
        · simp only [Float64Val.val, hv1eq, hv2eq] at hsum_cnt' hv12_nn ⊢
          have h01 := rnd_01 M
          have hround : |M.rn (v1 + v2) - (v1 + v2)| ≤ u * (v1 + v2) := by
            by_cases hsmall : |v1 + v2| ≤ (2 : ℝ) ^ (-1021 : ℤ)
            · have hd := (h01.2.2.2.2 v1 v2 hv1.1 hv2.1).2.2.2.2 hsmall
              have heq : M.rn (v1 + v2) = v1 + v2 := by linarith
              rw [heq, sub_self, abs_zero]
              exact mul_nonneg u_pos.le hv12_nn
            · push Not at hsmall
              have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v1 + v2| := by
                have hhalf : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1021 : ℤ) :=
                  zpow_le_zpow_right₀ (by norm_num) (by norm_num)
                linarith
              have herr := (h01.2.2.2.1 (v1 + v2)).1 (Or.inl hge)
              rwa [abs_of_nonneg hv12_nn] at herr
          have hone := hasCount_one_of_abs_le hv12_nn hround
          have hres := hasCount_trans hsum_cnt' hone
          have hcount_eq : K + (t1.leafVals.length + t2.leafVals.length - 2) + 1 =
              K + ((t1.leafVals ++ t2.leafVals).length - 1) := by
            simp only [List.length_append]; omega
          rw [List.sum_append]
          rwa [hcount_eq] at hres
        · cases ht_fin
        · cases ht_fin
      | posInf => simp [hv2eq, Float64Val.IsFin] at hfin_pair
      | negInf => simp [hv2eq, Float64Val.IsFin] at hfin_pair
      | nan => simp [hv2eq, Float64Val.IsFin] at hfin_pair
    | posInf => simp [hv1eq, Float64Val.IsFin] at hfin_pair
    | negInf => simp [hv1eq, Float64Val.IsFin] at hfin_pair
    | nan => simp [hv1eq, Float64Val.IsFin] at hfin_pair

private lemma bernoulli_one_sub_u (k : ℕ) : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have hmul : (1 - (n : ℝ) * u) * (1 - u) ≤ (1 - u) ^ n * (1 - u) :=
      mul_le_mul_of_nonneg_right ih one_sub_u_pos.le
    have hsq : 0 ≤ (n : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg u)
    linarith

private lemma isFloat64Unbounded_omegaMax : IsFloat64Unbounded omegaMax :=
  RoundingBallsAux.isFloat64_omegaMax.1

end NSOrbit.Rnd200Main

namespace NSOrbit

theorem rnd_200 : RND_200 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro M j y y' hy hcy hrange _
    have hy'_nn : 0 ≤ y' := Rnd200Main.hasCount_nonneg hy hcy
    have hrel := ((rnd_01 M).2.2.2.1 y').1 (by
      rcases hrange with rfl | hge
      · right; rfl
      · left; exact hge)
    rw [abs_of_nonneg hy'_nn] at hrel
    have hone := Rnd200Main.hasCount_one_of_abs_le hy'_nn hrel
    exact Rnd200Main.hasCount_trans hcy hone
  ·
    intro j k y z y' z' hy hz hcy hcz
    refine ⟨Rnd200Main.hasCount_mul hcy hcz, ?_⟩
    intro hzpos
    rcases hcy with ⟨r1, h1lo, h1hi, h1eq⟩
    rcases hcz with ⟨r2, h2lo, h2hi, h2eq⟩
    have h1p : 0 < r1 := lt_of_lt_of_le (Rnd200Main.one_sub_u_pow_pos j) h1lo
    have h2p : 0 < r2 := lt_of_lt_of_le (Rnd200Main.one_sub_u_pow_pos k) h2lo
    refine ⟨r1 * r2⁻¹, ?_, ?_, by rw [h1eq, h2eq]; field_simp⟩
    · rw [pow_add]
      have h2inv : (1 - u) ^ k ≤ r2⁻¹ := by
        simpa using inv_anti₀ h2p h2hi
      exact mul_le_mul h1lo h2inv (Rnd200Main.one_sub_u_pow_pos k).le h1p.le
    · rw [pow_add, mul_inv]
      have h2inv : r2⁻¹ ≤ ((1 - u) ^ k)⁻¹ :=
        inv_anti₀ (Rnd200Main.one_sub_u_pow_pos k) h2lo
      exact mul_le_mul h1hi h2inv (inv_nonneg.mpr h2p.le)
        (inv_nonneg.mpr (Rnd200Main.one_sub_u_pow_pos j).le)
  ·
    intro j k y z y' z' hy hz hcy hcz
    exact Rnd200Main.hasCount_add hy hz hcy hcz
  ·
    intro M N _hN k y y' s' hy_nn hfin hcnt ⟨t, hperm, hs'eq⟩ hs'_fin
    subst hs'eq
    set K : ℕ := Finset.univ.sup k
    have hR_orig : List.Forall₂
        (fun (f : Float64Val) (yv : ℝ) => f.IsFin ∧ 0 ≤ yv ∧ HasCount K yv f.val)
        (List.ofFn y') (List.ofFn y) :=
      Rnd200Main.forall₂_ofFn y' y fun i =>
        ⟨hfin i, hy_nn i, Rnd200Main.hasCount_mono (Finset.le_sup (f := k) (Finset.mem_univ i)) (hcnt i)⟩
    obtain ⟨ys, hys_perm, hR⟩ := Rnd200Main.exists_forall₂_of_perm hperm hR_orig
    have hres := Rnd200Main.sumTree_hasCount_bound M K t ys hR hs'_fin
    have hlen : t.leafVals.length = N := by
      simpa using hperm.length_eq
    have hsum : ys.sum = ∑ i, y i := by
      rw [hys_perm.sum_eq, List.sum_ofFn]
    rwa [hlen, hsum] at hres
  ·
    intro k ρ hk hlo hhi
    have hbern := Rnd200Main.bernoulli_one_sub_u k
    refine ⟨le_trans hbern hlo, ?_⟩
    have hpos : 0 < 1 - (k : ℝ) * u := by linarith
    have hinv_le : ((1 - u) ^ k)⁻¹ ≤ (1 - (k : ℝ) * u)⁻¹ :=
      inv_anti₀ hpos hbern
    have htop : (1 - (k : ℝ) * u)⁻¹ ≤ 1 + (k : ℝ) * u + 2 * (k : ℝ) ^ 2 * u ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      have hsq : 0 ≤ ((k : ℝ) * u) ^ 2 := sq_nonneg _
      nlinarith
    exact le_trans hhi (le_trans hinv_le htop)
  ·
    intro M j y y' c kap hy hy'_fin hc_fin hcy hc_val hkap hkap_le hrange homega
    cases hy'eq : y' with
    | finite yv hyv =>
      cases hceq : c with
      | finite cv hcv =>
        simp only [Float64Val.val, hy'eq, hceq] at hcy hc_val hrange homega ⊢
        have yv_nn : 0 ≤ yv := Rnd200Main.hasCount_nonneg hy hcy
        have cv_nn : 0 ≤ cv := by linarith
        have hprod_nn : 0 ≤ yv * cv := mul_nonneg yv_nn cv_nn
        have h01 := rnd_01 M
        have hrn_nn : 0 ≤ M.rn (yv * cv) := by
          have h0 : M.rn 0 = 0 := h01.1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
          rw [← h0]; exact h01.1.1 hprod_nn
        have hrn_le : M.rn (yv * cv) ≤ omegaMax := by
          have ho : M.rn omegaMax = omegaMax :=
            h01.1.2.2.1 omegaMax Rnd200Main.isFloat64Unbounded_omegaMax
          rw [← ho]; exact h01.1.1 homega
        have hmul_eq : M.mul_rn (.finite yv hyv) (.finite cv hcv) =
            .finite (M.rn (yv * cv)) ⟨M.rn_mem _, by rw [abs_of_nonneg hrn_nn]; exact hrn_le⟩ := by
          rw [M.mul_rn_eq]
          simp only [ieeeMul, roundRNVal]
          have habs : |M.rn (yv * cv)| ≤ omegaMax := by rw [abs_of_nonneg hrn_nn]; exact hrn_le
          simp [habs]
        rw [hmul_eq]
        simp only
        have herr := (h01.2.2.2.1 (yv * cv)).1 (by
          rcases hrange with h0 | hge
          · right; exact h0
          · left; rwa [abs_of_nonneg hprod_nn])
        rw [abs_of_nonneg hprod_nn] at herr
        have hlo1 : (1 - u) * (yv * cv) ≤ M.rn (yv * cv) := by linarith [(abs_le.mp herr).1]
        rcases hcy with ⟨r, hrlo, _, hreq⟩
        have hlo2 : (1 - u) ^ (j + 1) * (1 + kap) * y ≤ (1 - u) * (yv * cv) := by
          rw [hreq, hc_val, pow_succ]
          have h1u : 0 ≤ 1 - u := Rnd200Main.one_sub_u_pos.le
          have h1k : 0 ≤ 1 + kap := by linarith
          calc (1 - u) ^ j * (1 - u) * (1 + kap) * y
              = (1 - u) * ((y * (1 - u) ^ j) * (1 + kap)) := by ring
            _ ≤ (1 - u) * ((y * r) * (1 + kap)) := by
                apply mul_le_mul_of_nonneg_left _ h1u
                apply mul_le_mul_of_nonneg_right _ h1k
                exact mul_le_mul_of_nonneg_left hrlo hy
        have hbern : 1 - ((j : ℝ) + 1) * u ≤ (1 - u) ^ (j + 1) := by
          simpa using Rnd200Main.bernoulli_one_sub_u (j + 1)
        have hcoeff : 1 ≤ (1 - ((j : ℝ) + 1) * u) * (1 + kap) := by linarith
        have hcoeff' : 1 ≤ (1 - u) ^ (j + 1) * (1 + kap) :=
          le_trans hcoeff (mul_le_mul_of_nonneg_right hbern (by linarith))
        calc y = 1 * y := (one_mul y).symm
          _ ≤ (1 - u) ^ (j + 1) * (1 + kap) * y := mul_le_mul_of_nonneg_right hcoeff' hy
          _ ≤ (1 - u) * (yv * cv) := hlo2
          _ ≤ M.rn (yv * cv) := hlo1
      | posInf => simp [hceq, Float64Val.IsFin] at hc_fin
      | negInf => simp [hceq, Float64Val.IsFin] at hc_fin
      | nan => simp [hceq, Float64Val.IsFin] at hc_fin
    | posInf => simp [hy'eq, Float64Val.IsFin] at hy'_fin
    | negInf => simp [hy'eq, Float64Val.IsFin] at hy'_fin
    | nan => simp [hy'eq, Float64Val.IsFin] at hy'_fin

end NSOrbit
