import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.LapRnd123Chunk
import NSOrbit.Proofs.LapRnd123Cards

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.Rnd2aB NSOrbit.OutsideFactsV2
open NSOrbit.LapRnd121Float (u_pos u_le mul_lo add_lo)
open NSOrbit.LapRnd118A (tw)
open NSOrbit.LapRnd123V0 (Ctx)
open NSOrbit.LapRnd123Total (Sizes lo_hi ww)
open NSOrbit.LapRnd123Cards (vW vW_nonneg rAll_lower)
open NSOrbit.LapRnd121Entry (sg)
open NSOrbit.LapRnd123Step
open NSOrbit.Rnd141Aux

namespace NSOrbit.LapRnd123Main

variable {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site : ℕ}

noncomputable def T (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (i j : ℕ) : ℝ :=
  if min i j < I.k then ww I (vW M Lb I) (max i j) (min i j) else 0

noncomputable def ap (I : PackedInput) : ℝ :=
  40 * (nParts I.cx : ℝ) * (I.n : ℝ) * ((I.rounds : ℝ) + (I.forms.length : ℝ) + 1) * u ^ 2

lemma T_nonneg (i j : ℕ) : 0 ≤ T M Lb I i j := by
  unfold T ww
  split_ifs
  · exact vW_nonneg _ _ _ _ _ _
  · exact le_refl _

lemma T_symm (i j : ℕ) : T M Lb I i j = T M Lb I j i := by
  unfold T
  rw [min_comm, max_comm]

lemma ww_parts (a c : ℕ) : ww I (vW M Lb I) a c =
    ∑ p ∈ Finset.range (nParts I.cx), |(I.residual M Lb (c / I.w) a c p).val| := by
  change entryWordSum I.cx (I.residual M Lb (c / I.w)) none a c = _
  unfold entryWordSum
  rw [LapRnd123Ent.sum_parts]
  dsimp only
  rw [add_zero]

lemma lit_nat (M : ArithModel) (m : ℕ) (hm : m ≤ 2 ^ 30) :
    (lit M (m : ℝ)).IsFin ∧ (lit M (m : ℝ)).val = (m : ℝ) := by
  have h : IsFloat64 (m : ℝ) := by
    have h := isFloat64_dyadic (m : ℤ) 0 (by
      rw [abs_of_nonneg (by positivity)]
      have : (m : ℤ) ≤ 2 ^ 30 := by exact_mod_cast hm
      exact le_trans this (by norm_num)) (by norm_num) (by norm_num)
    simpa using h
  have hlt : |(m : ℝ)| < omegaMax + tw 970 := by
    have := h.2
    have := LapRnd118A.tw_pos 970
    linarith
  obtain ⟨hf, hr⟩ := LapRnd118A.round_fin M hlt
  have e : lit M (m : ℝ) = roundRNVal M.rn M.rn_mem (m : ℝ) := rfl
  rw [e, hr]
  exact ⟨trivial, LapRnd123Chain.rn_float M h⟩

lemma f64_int (z : ℤ) (hz : |z| ≤ 2 ^ 30) :
    (f64 (z : ℝ)).IsFin ∧ (f64 (z : ℝ)).val = (z : ℝ) := by
  have h : IsFloat64 (z : ℝ) := by
    have h := isFloat64_dyadic z 0 (le_trans hz (by norm_num)) (by norm_num) (by norm_num)
    simpa using h
  have e : f64 (z : ℝ) = .finite _ h := dif_pos h
  rw [e]
  exact ⟨trivial, rfl⟩

lemma apriori_spec (C : Ctx M Lb I site) : (I.apriori M).IsFin ∧ (I.apriori M).val = ap I := by
  have rb := (LapRnd123Chunk.rounds_bounds C).2
  have hN := C.hlen
  have hn := C.hn
  set m := I.rounds + I.forms.length + 1 with hm
  have mb : m ≤ 2 ^ 23 := by omega
  set p := nParts I.cx with hp
  have pb : p ≤ 2 := by rw [hp]; unfold nParts; split_ifs <;> omega
  set n := I.n with hnn
  have dy : ∀ z : ℤ, 0 ≤ z → z ≤ 2 ^ 52 → IsFloat64 ((z : ℝ) * (2 : ℝ) ^ (-104 : ℤ)) := by
    intro z h0 h1
    exact isFloat64_dyadic z (-104) (by rw [abs_of_nonneg h0]; exact le_trans h1 (by norm_num))
      (by norm_num) (by norm_num)
  have h0 : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow _ (by norm_num) (by norm_num)
  have c0 : (f64 ((2 : ℝ) ^ (-104 : ℤ))).IsFin ∧
      (f64 ((2 : ℝ) ^ (-104 : ℤ))).val = (2 : ℝ) ^ (-104 : ℤ) := by
    have e : f64 ((2 : ℝ) ^ (-104 : ℤ)) = .finite _ h0 := dif_pos h0
    rw [e]; exact ⟨trivial, rfl⟩
  have c1 := lit_nat M m (le_trans mb (by norm_num))
  have c2 : (f64 (10 : ℝ)).IsFin ∧ (f64 (10 : ℝ)).val = 10 := by
    have h := f64_int 10 (by norm_num)
    simpa using h
  have c3 : (f64 (p : ℝ)).IsFin ∧ (f64 (p : ℝ)).val = (p : ℝ) := by
    have h := f64_int (p : ℤ) (by
      rw [abs_of_nonneg (by positivity)]
      have : (p : ℤ) ≤ 2 := by exact_mod_cast pb
      exact le_trans this (by norm_num))
    simpa using h
  have c4 := lit_nat M n (le_trans hn (by norm_num))
  have mz : (m : ℤ) ≤ 2 ^ 23 := by exact_mod_cast mb
  have pz : (p : ℤ) ≤ 2 := by exact_mod_cast pb
  have nz : (n : ℤ) ≤ 2 ^ 21 := by exact_mod_cast hn
  have m0 : (0 : ℤ) ≤ (m : ℤ) := by positivity
  have p0 : (0 : ℤ) ≤ (p : ℤ) := by positivity
  have n0 : (0 : ℤ) ≤ (n : ℤ) := by positivity

  set a0 := f64 ((2 : ℝ) ^ (-104 : ℤ)) with ha0
  have q1 : a0.val * (lit M (m : ℝ)).val = ((m : ℤ) : ℝ) * (2 : ℝ) ^ (-104 : ℤ) := by
    rw [c0.2, c1.2]; push_cast; ring
  have s1 := mul_exact M c0.1 c1.1 (by
    rw [q1]; exact dy _ m0 (le_trans mz (by norm_num)))
  set a1 := M.mul_rn a0 (lit M (m : ℝ)) with ha1
  have v1 : a1.val = ((m : ℤ) : ℝ) * (2 : ℝ) ^ (-104 : ℤ) := by rw [s1.2, q1]
  have q2 : a1.val * (f64 (10 : ℝ)).val = (((m : ℤ) * 10 : ℤ) : ℝ) * (2 : ℝ) ^ (-104 : ℤ) := by
    rw [v1, c2.2]; push_cast; ring
  have b2 : (m : ℤ) * 10 ≤ 2 ^ 23 * 10 := mul_le_mul_of_nonneg_right mz (by norm_num)
  have s2 := mul_exact M s1.1 c2.1 (by
    rw [q2]; exact dy _ (mul_nonneg m0 (by norm_num)) (le_trans b2 (by norm_num)))
  set a2 := M.mul_rn a1 (f64 (10 : ℝ)) with ha2
  have v2 : a2.val = (((m : ℤ) * 10 : ℤ) : ℝ) * (2 : ℝ) ^ (-104 : ℤ) := by rw [s2.2, q2]
  have q3 : a2.val * (f64 (p : ℝ)).val =
      (((m : ℤ) * 10 * (p : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-104 : ℤ) := by
    rw [v2, c3.2]; push_cast; ring
  have b3 : (m : ℤ) * 10 * (p : ℤ) ≤ 2 ^ 23 * 10 * 2 := mul_le_mul b2 pz p0 (by norm_num)
  have s3 := mul_exact M s2.1 c3.1 (by
    rw [q3]
    exact dy _ (mul_nonneg (mul_nonneg m0 (by norm_num)) p0) (le_trans b3 (by norm_num)))
  set a3 := M.mul_rn a2 (f64 (p : ℝ)) with ha3
  have v3 : a3.val = (((m : ℤ) * 10 * (p : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-104 : ℤ) := by
    rw [s3.2, q3]
  have q4 : a3.val * (lit M (n : ℝ)).val =
      (((m : ℤ) * 10 * (p : ℤ) * (n : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-104 : ℤ) := by
    rw [v3, c4.2]; push_cast; ring
  have b4 : (m : ℤ) * 10 * (p : ℤ) * (n : ℤ) ≤ 2 ^ 23 * 10 * 2 * 2 ^ 21 :=
    mul_le_mul b3 nz n0 (by norm_num)
  have s4 := mul_exact M s3.1 c4.1 (by
    rw [q4]
    exact dy _ (mul_nonneg (mul_nonneg (mul_nonneg m0 (by norm_num)) p0) n0)
      (le_trans b4 (by norm_num)))
  have e : I.apriori M = M.mul_rn a3 (lit M (n : ℝ)) := rfl
  rw [e]
  refine ⟨s4.1, ?_⟩
  rw [s4.2, q4]
  unfold ap
  have em : (m : ℝ) = (I.rounds : ℝ) + (I.forms.length : ℝ) + 1 := by rw [hm]; push_cast; ring
  have e104 : (2 : ℝ) ^ (-104 : ℤ) = 4 * u ^ 2 := by unfold u; norm_num
  rw [← hp, ← hnn, ← em, e104]
  push_cast
  ring

lemma factor_key (L : ℕ) (hL : L ≤ 2 ^ 22 + 6) :
    1 + u ≤ (1 - u) ^ L * (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
  have u0 := u_pos
  have u1 := u_le
  have bern : 1 - (L : ℝ) * u ≤ (1 - u) ^ L := by
    have h := one_add_mul_le_pow (a := -u) (by linarith) L
    have e1 : (1 : ℝ) + (L : ℝ) * -u = 1 - (L : ℝ) * u := by ring
    have e2 : (1 : ℝ) + -u = 1 - u := by ring
    rwa [e1, e2] at h
  have hn : (L : ℝ) ≤ 2 ^ 22 + 6 := by
    have : L ≤ 2 ^ 22 + 6 := hL
    exact_mod_cast this
  have h1 : 1 - (2 ^ 22 + 6) * u ≤ (1 - u) ^ L := by
    refine le_trans ?_ bern
    have := mul_le_mul_of_nonneg_right hn u0.le
    linarith
  have SF0 : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-30 : ℤ) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 SF0)
  unfold u
  norm_num

lemma two_losses : 1 + (2 : ℝ) ^ (-31 : ℤ) ≤ (1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
  unfold u
  norm_num

lemma rAll_low (C : Ctx M Lb I site) (i : ℕ) (hi : i < I.n) (hf : (I.rAll M Lb site i).IsFin) :
    ∃ L : ℕ, L ≤ 2 ^ 22 + 3 ∧
      (1 - u) ^ L * ∑ j ∈ Finset.range I.n, T M Lb I i j ≤ (I.rAll M Lb site i).val :=
  ⟨2 ^ 22 + 3, le_refl _, rAll_lower M Lb I C.hO C.sizes C.rows.1 C.rows.2 site i hi hf⟩

lemma sur_ge (C : Ctx M Lb I site) (i : ℕ) (hi : i < I.n) :
    (1 + u) * ∑ j ∈ Finset.range I.n, T M Lb I i j + ap I ≤ (I.sur M Lb site i).val := by
  have hf := C.hAcc.2 i hi
  have A := apriori_spec C
  have h51 : IsFloat64 (1 + (2 : ℝ) ^ (-51 : ℤ)) := by
    have e : (1 + (2 : ℝ) ^ (-51 : ℤ)) = ((2 ^ 51 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-51 : ℤ) := by
      push_cast; norm_num
    rw [e]
    exact isFloat64_dyadic _ _ (by norm_num) (by norm_num) (by norm_num)
  have c51 : f64 (1 + (2 : ℝ) ^ (-51 : ℤ)) = .finite _ h51 := dif_pos h51
  have SFv : sumFactor = .finite _ LapRnd123Norm.isF_sumFactor := dif_pos _
  have e : I.sur M Lb site i = M.mul_rn (M.add_rn
      (M.mul_rn (I.rAll M Lb site i) (f64 (1 + (2 : ℝ) ^ (-51 : ℤ)))) (I.apriori M)) sumFactor := rfl
  rw [e] at hf ⊢
  set R := I.rAll M Lb site i with hR
  have f1 := (isFin_mul_rn_args hf).1
  have f2 := isFin_add_rn_args f1
  have Rf : R.IsFin := (isFin_mul_rn_args f2.1).1
  obtain ⟨L, hL, low⟩ := rAll_low C i hi Rf
  set Sm := ∑ j ∈ Finset.range I.n, T M Lb I i j with hSm
  rw [← hR] at low
  have Sm0 : 0 ≤ Sm := Finset.sum_nonneg fun j _ => T_nonneg i j
  have u0 := u_pos
  have u1 := u_le
  have q0 : 0 ≤ 1 - u := by linarith
  have R0 : 0 ≤ R.val := le_trans (mul_nonneg (pow_nonneg q0 _) Sm0) low
  have Rnn : NonNegOrInf R := nonNegOrInf_of_fin_nonneg Rf R0
  have cnn : NonNegOrInf (f64 (1 + (2 : ℝ) ^ (-51 : ℤ))) := by
    rw [c51]
    refine nonNegOrInf_of_fin_nonneg trivial ?_
    change (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-51 : ℤ)
    positivity
  have SFnn : NonNegOrInf sumFactor := by
    rw [SFv]
    refine nonNegOrInf_of_fin_nonneg trivial ?_
    change (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-30 : ℤ)
    positivity
  have m0 : 0 ≤ ap I := by unfold ap; positivity
  have Ann : NonNegOrInf (I.apriori M) := nonNegOrInf_of_fin_nonneg A.1 (A.2.symm ▸ m0)
  obtain ⟨-, -, Bnn, B0, Bl⟩ := mul_lo M Rnn cnn f2.1
  obtain ⟨-, -, Cnn, C0, Cl⟩ := add_lo M Bnn Ann f1
  obtain ⟨-, -, -, -, Dl⟩ := mul_lo M Cnn SFnn hf
  have ec : (f64 (1 + (2 : ℝ) ^ (-51 : ℤ))).val = 1 + (2 : ℝ) ^ (-51 : ℤ) := by rw [c51]; rfl
  have es : sumFactor.val = 1 + (2 : ℝ) ^ (-30 : ℤ) := by rw [SFv]; rfl
  rw [ec] at Bl
  rw [A.2] at Cl
  rw [es] at Dl
  set B := (M.mul_rn R (f64 (1 + (2 : ℝ) ^ (-51 : ℤ)))).val with hB
  set Cv := (M.add_rn (M.mul_rn R (f64 (1 + (2 : ℝ) ^ (-51 : ℤ)))) (I.apriori M)).val with hCv
  set SF : ℝ := 1 + (2 : ℝ) ^ (-30 : ℤ) with hSF
  set t : ℝ := (2 : ℝ) ^ (-1075 : ℤ) with ht
  have SF0 : 0 ≤ SF := by positivity
  have t0 : 0 ≤ t := by positivity

  have B1 : (1 - u) * R.val - t ≤ B := by
    refine le_trans ?_ Bl
    refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ q0) _
    exact le_mul_of_one_le_right R0 (le_add_of_nonneg_right (by positivity))
  have C1 : (1 - u) * ((1 - u) * R.val - t + ap I) ≤ Cv :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add B1 (le_refl _)) q0) Cl
  have D1 : (1 - u) * ((1 - u) * ((1 - u) * R.val - t + ap I) * SF) - t ≤
      (M.mul_rn (M.add_rn (M.mul_rn R (f64 (1 + (2 : ℝ) ^ (-51 : ℤ)))) (I.apriori M))
        sumFactor).val := by
    refine le_trans ?_ Dl
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right C1 SF0) q0) _
  refine le_trans ?_ D1
  have e1 : (1 - u) * ((1 - u) * ((1 - u) * R.val - t + ap I) * SF) =
      ((1 - u) ^ 3 * SF) * R.val + ((1 - u) ^ 2 * SF) * ap I - ((1 - u) ^ 2 * SF) * t := by ring
  rw [e1]
  have big : (1 + u) * Sm ≤ ((1 - u) ^ 3 * SF) * R.val := by
    have h1 : ((1 - u) ^ 3 * SF) * ((1 - u) ^ L * Sm) = ((1 - u) ^ (L + 3) * SF) * Sm := by
      rw [pow_add]; ring
    have h2 := factor_key (L + 3) (by omega)
    rw [← hSF] at h2
    refine le_trans (mul_le_mul_of_nonneg_right h2 Sm0) ?_
    rw [← h1]
    exact mul_le_mul_of_nonneg_left low (mul_nonneg (pow_nonneg q0 _) SF0)
  have k1 := two_losses
  rw [← hSF] at k1
  have apl : (2 : ℝ) ^ (-104 : ℤ) ≤ ap I := by
    have e104 : (2 : ℝ) ^ (-104 : ℤ) = 4 * u ^ 2 := by unfold u; norm_num
    rw [e104]
    unfold ap
    have np := (LapRnd123V0.np_pos I.cx).1
    have nn : (1 : ℝ) ≤ (I.n : ℝ) := by
      have h1 := C.k1
      have h2 := C.kn
      exact_mod_cast le_trans h1 h2
    have rr : (1 : ℝ) ≤ (I.rounds : ℝ) + (I.forms.length : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (I.rounds : ℝ) := by positivity
      have : (0 : ℝ) ≤ (I.forms.length : ℝ) := by positivity
      linarith
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg u)
    have h1 : (40 : ℝ) * 1 ≤ 40 * (nParts I.cx : ℝ) := mul_le_mul_of_nonneg_left np (by norm_num)
    have h2 : 40 * 1 * 1 ≤ 40 * (nParts I.cx : ℝ) * (I.n : ℝ) :=
      mul_le_mul h1 nn zero_le_one (by positivity)
    have h3 : 40 * 1 * 1 * 1 ≤ 40 * (nParts I.cx : ℝ) * (I.n : ℝ) *
        ((I.rounds : ℝ) + (I.forms.length : ℝ) + 1) :=
      mul_le_mul h2 rr zero_le_one (by positivity)
    exact le_trans (by norm_num) h3
  have extra : (2 : ℝ) ^ (-31 : ℤ) * (2 : ℝ) ^ (-104 : ℤ) ≥ 4 * t := by
    have e1 : (2 : ℝ) ^ (-31 : ℤ) * (2 : ℝ) ^ (-104 : ℤ) = (2 : ℝ) ^ (-135 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have e2 : 4 * t = (2 : ℝ) ^ (-1073 : ℤ) := by
      rw [ht, show (-1073 : ℤ) = 2 + (-1075) by norm_num,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [e1, e2]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have SF2 : SF ≤ 2 := by
    have : (2 : ℝ) ^ (-30 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith
  have tb : ((1 - u) ^ 2 * SF) * t ≤ 2 * t := by
    refine mul_le_mul_of_nonneg_right ?_ t0
    have h1 : (1 - u) ^ 2 ≤ 1 := pow_le_one₀ q0 (by linarith)
    exact le_trans (mul_le_of_le_one_left SF0 h1) SF2
  have apb : ap I + (2 : ℝ) ^ (-31 : ℤ) * (2 : ℝ) ^ (-104 : ℤ) ≤ ((1 - u) ^ 2 * SF) * ap I := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right k1 m0)
    rw [add_mul, one_mul]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left apl (by positivity))
  linarith

lemma herm_swap (cx : Bool) (p : FrontPart) (r s : ℕ) (h : r ≠ s) :
    p.herm cx s r = conj (p.herm cx r s) := by
  unfold FrontPart.herm
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · rw [if_pos (le_of_lt h1), if_neg (not_le.mpr h1), Complex.conj_conj]
  · rw [if_neg (not_le.mpr h1), if_pos (le_of_lt h1)]

lemma exact_swap (cx : Bool) (parts : List FrontPart) (e : ℕ → ℤ) (i j : ℕ) (h : i ≠ j) :
    assembledExact cx parts e j i = conj (assembledExact cx parts e i j) := by
  unfold assembledExact
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [Function.comp_apply, map_sum]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hc : p.place r = i ∧ p.place s = j
  · have hrs : r ≠ s := by
      intro hrs
      exact h (by rw [← hc.1, ← hc.2, hrs])
    rw [if_pos ⟨hc.2, hc.1⟩, if_pos hc, map_mul, Complex.conj_ofReal, herm_swap cx p r s hrs,
      mul_comm ((2 : ℝ) ^ (p.expo s - e j))]
  · rw [if_neg (fun h' => hc ⟨h'.2, h'.1⟩), if_neg hc, map_zero]

noncomputable def vd (M : ArithModel) (I : PackedInput) (i : ℕ) : ℝ :=
  if i < I.k then (I.shift M i).val
  else pendingExact (I.forms.map FrontPart.form) (I.e M) i

noncomputable def De (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (i : ℕ) : ℝ :=
  ((LapRnd123V0.pre M I i i 0).1.val + (LapRnd123V0.pre M I i i 0).2.val) - vd M I i -
    (((I.V0 M Lb).entry i i 0).1.val + ((I.V0 M Lb).entry i i 0).2.val)

lemma De_nonneg (C : Ctx M Lb I site) (i : ℕ) (hi : i < I.n) : 0 ≤ De M Lb I i := by
  have v0 := LapRnd123V0.v0_ok C i i (le_refl _) hi
  have h := v0.diag rfl
  have s := LapRnd123V0.sub_spec C i hi
  have le : vd M I i ≤ (LapRnd123V0.sub M I i).val := by
    have s2 := s.2.1
    unfold vd LapRnd123V0.sub at *
    split_ifs at s2 ⊢
    · exact le_refl _
    · exact s2
  unfold De
  linarith

lemma E_symm (C : Ctx M Lb I site) (D : ℕ → ℝ) (i j : ℕ) (h : i ≠ j) :
    ‖packedFrontE M Lb I D i j‖ = ‖packedFrontE M Lb I D j i‖ := by
  have e : packedFrontE M Lb I D j i = conj (packedFrontE M Lb I D i j) := by
    have h' : j ≠ i := fun c => h c.symm
    have n1 : ¬ (i = j ∧ i < I.k) := fun c => h c.1
    have n2 : ¬ (j = i ∧ j < I.k) := fun c => h' c.1
    unfold packedFrontE
    dsimp only
    rw [if_neg h, if_neg h, if_neg h', if_neg h', if_neg n1, if_neg n2]
    simp only [sub_zero]
    rw [map_sub, map_sub, map_sum,
      exact_swap I.cx _ (I.e M) i j h]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      ring
    · by_cases c : I.k ≤ i ∧ I.k ≤ j
      · rw [if_pos c, if_pos ⟨c.2, c.1⟩]
        unfold PairMat.herm
        rcases Nat.lt_or_gt_of_ne h with h1 | h1
        · rw [if_pos h1.le, if_neg (not_le.mpr h1), Complex.conj_conj]
        · rw [if_neg (not_le.mpr h1), if_pos h1.le]
      · rw [if_neg c, if_neg (fun d => c ⟨d.2, d.1⟩), map_zero]
  rw [e, RCLike.norm_conj]

lemma E_bound (C : Ctx M Lb I site) (i j : ℕ) (hji : j ≤ i) (hi : i < I.n)
    (hW : i = j → j < I.k → |(I.residual M Lb (j / I.w) i j 0).val| ≤ 1) :
    ‖packedFrontE M Lb I (De M Lb I) i j‖ ≤ (1 + u) * T M Lb I i j +
      (30 * (nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2 + u ^ 2 +
        30 * (nParts I.cx : ℝ) * (I.rounds : ℝ) * u ^ 2) := by
  have P := LapRnd123V0.pre_ok C i j hji hi
  have v0 := LapRnd123V0.v0_ok C i j hji hi
  have B := LapRnd123Chunk.entry_bound C i j hji hi hW
  set X := assembledExact I.cx (I.forms.map FrontPart.form) (I.e M) i j with hX
  set p := entryValue I.cx (LapRnd123V0.pre M I i j) with hp
  set V := entryValue I.cx ((I.V0 M Lb).entry i j) with hV
  set Ph := Phi M Lb I i j I.k with hPh
  set Cc := (if I.k ≤ j then entryValue I.cx ((I.C M Lb).entry i j) else 0) with hCc
  have ePhi : (∑ c ∈ Finset.range I.k,
      (I.sign c : ℂ) * factorEntry I.cx (I.F M Lb) I.k i c *
        starRingEnd ℂ (factorEntry I.cx (I.F M Lb) I.k j c)) = Ph := by
    rw [hPh]
    unfold Phi
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    unfold factorEntry
    rw [if_pos hc, if_pos hc]
    rfl
  have eC : (if I.k ≤ i ∧ I.k ≤ j then (I.C M Lb).herm I.cx i j else 0) = Cc := by
    rw [hCc]
    by_cases c : I.k ≤ j
    · rw [if_pos c, if_pos ⟨le_trans c hji, c⟩]
      unfold PairMat.herm
      rw [if_pos hji]
    · rw [if_neg c, if_neg (fun d => c d.2)]
  have key : packedFrontE M Lb I (De M Lb I) i j = (X - p) + (V - Ph - Cc) := by
    unfold packedFrontE
    dsimp only
    rw [ePhi, eC, ← hX]
    by_cases h : i = j
    swap
    · have n1 : ¬ (i = j ∧ i < I.k) := fun c => h c.1
      have eV : V = p := by
        rw [hV, hp]
        have e : (I.V0 M Lb).entry i j = LapRnd123V0.pre M I i j := by
          funext c
          rw [LapRnd123V0.V0_entry M Lb I i j c hji hi, if_neg (fun d => h d.1)]
        rw [e]
      rw [if_neg h, if_neg h, if_neg n1, eV]
      ring
    · subst h
      have e1 : (I.V0 M Lb).entry i i 1 = LapRnd123V0.pre M I i i 1 := by
        rw [LapRnd123V0.V0_entry M Lb I i i 1 hji hi, if_neg (fun d => one_ne_zero d.2)]
      have imag : I.cx = true →
          ((LapRnd123V0.pre M I i i 1).1.val + (LapRnd123V0.pre M I i i 1).2.val) = 0 := by
        intro hc
        have z := P.imag rfl hc
        rw [z.1, z.2, add_zero]
      have pr : p = (((LapRnd123V0.pre M I i i 0).1.val +
          (LapRnd123V0.pre M I i i 0).2.val : ℝ) : ℂ) := by
        rw [hp]
        apply Complex.ext
        · rfl
        · change (if I.cx then _ else (0 : ℝ)) = 0
          split_ifs with hc
          · exact imag hc
          · rfl
      have Vr : V = ((((I.V0 M Lb).entry i i 0).1.val + ((I.V0 M Lb).entry i i 0).2.val : ℝ) : ℂ) := by
        rw [hV]
        apply Complex.ext
        · rfl
        · change (if I.cx then _ else (0 : ℝ)) = 0
          split_ifs with hc
          · rw [e1]; exact imag hc
          · rfl
      set pl := pendingExact (I.forms.map FrontPart.form) (I.e M) i with hpl
      have dsum : (pl : ℂ) + (De M Lb I i : ℂ) +
          (if i = i ∧ i < I.k then (((I.shift M i).val - pl : ℝ) : ℂ) else 0) = p - V := by
        rw [pr, Vr]
        unfold De vd
        rw [← hpl]
        by_cases c : i < I.k
        · rw [if_pos c, if_pos (show i = i ∧ i < I.k from ⟨rfl, c⟩)]
          push_cast
          ring
        · rw [if_neg c, if_neg (show ¬ (i = i ∧ i < I.k) from fun d => c d.2)]
          push_cast
          ring
      rw [if_pos rfl, if_pos rfl]
      linear_combination (-1 : ℂ) * dsum
  rw [key]
  have np1 : 0 ≤ (nParts I.cx : ℝ) := by positivity
  have T_eq : T M Lb I i j = if j < I.k then ∑ c ∈ Finset.range (nParts I.cx),
      |(I.residual M Lb (j / I.w) i j c).val| else 0 := by
    unfold T
    rw [min_eq_right hji, max_eq_left hji, ww_parts]
  have e2 : (if j < I.k then (1 + u) * ∑ c ∈ Finset.range (nParts I.cx),
      |(I.residual M Lb (j / I.w) i j c).val| else 0) = (1 + u) * T M Lb I i j := by
    rw [T_eq]
    split_ifs
    · rfl
    · rw [mul_zero]
  rw [e2] at B
  have h1 : ‖X - p‖ ≤ 30 * (nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2 + u ^ 2 := by
    rw [norm_sub_rev]; exact P.err
  refine le_trans (norm_add_le _ _) ?_
  linarith

end NSOrbit.LapRnd123Main

namespace NSOrbit

open NSOrbit.LapRnd123Main in
theorem rnd_123 : RND_123 := by
  intro M Lb I site hO hR hNR hER hAcc hbits hlen hn hdf hd0 hd1 hpend
  have C : Ctx M Lb I site := ⟨hO, hR, hNR, hER, hAcc, hbits, hlen, hn, hdf, hd0, hd1, hpend⟩
  refine ⟨De M Lb I, fun i hi => De_nonneg C i hi, fun i hi => ?_⟩
  have u0 := u_pos

  have diag : ∀ a < I.n, a < I.k → |(I.residual M Lb (a / I.w) a a 0).val| ≤ 1 := by
    intro a ha hak
    have s := sur_ge C a ha
    have f := hAcc.2 a ha
    have lt := hAcc.1 a hak
    have sb : (I.sur M Lb site a).val < I.delta.val := by
      revert lt f hdf
      cases I.sur M Lb site a with
      | finite x hx =>
        cases I.delta with
        | finite y hy => exact fun _ _ h => h
        | posInf => exact fun h => h.elim
        | negInf => exact fun h => h.elim
        | nan => exact fun h => h.elim
      | posInf => exact fun _ h => h.elim
      | negInf => exact fun _ h => h.elim
      | nan => exact fun _ h => h.elim
    have m0 : 0 ≤ ap I := by unfold ap; positivity
    have one : T M Lb I a a ≤ ∑ j ∈ Finset.range I.n, T M Lb I a j :=
      Finset.single_le_sum (fun j _ => T_nonneg a j) (Finset.mem_range.mpr ha)
    have S0 : 0 ≤ ∑ j ∈ Finset.range I.n, T M Lb I a j :=
      Finset.sum_nonneg fun j _ => T_nonneg a j
    have le1 : ∑ j ∈ Finset.range I.n, T M Lb I a j ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + u by linarith) S0
      rw [one_mul] at h
      linarith
    have Taa : T M Lb I a a = ∑ c ∈ Finset.range (nParts I.cx),
        |(I.residual M Lb (a / I.w) a a c).val| := by
      unfold T
      rw [min_self, max_self, if_pos hak, ww_parts]
    have np0 : 0 < nParts I.cx := by unfold nParts; split_ifs <;> omega
    refine le_trans (Finset.single_le_sum
      (f := fun c => |(I.residual M Lb (a / I.w) a a c).val|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr np0)) ?_
    rw [← Taa]
    exact le_trans one le1
  set e : ℝ := 30 * (nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2 + u ^ 2 +
    30 * (nParts I.cx : ℝ) * (I.rounds : ℝ) * u ^ 2 with he
  have each : ∀ j ∈ Finset.range I.n,
      ‖Rnd2aB.packedFrontE M Lb I (De M Lb I) i j‖ ≤ (1 + u) * T M Lb I i j + e := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases h : j ≤ i
    · exact E_bound C i j h hi fun hij hjk => by
        subst hij
        exact diag i hi hjk
    · have hij : i ≤ j := by omega
      rw [E_symm C _ i j (by omega), T_symm]
      exact E_bound C j i hij hj fun c _ => absurd c (by omega)
  have row := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at row
  have s := sur_ge C i hi
  have fin : (I.n : ℝ) * e + 40 * (I.n : ℝ) * u ^ 2 ≤ ap I := by
    have np := (LapRnd123V0.np_pos I.cx).1
    have rr : (2 : ℝ) ≤ (I.rounds : ℝ) := by exact_mod_cast (LapRnd123Chunk.rounds_bounds C).1
    have N0 : (0 : ℝ) ≤ (I.forms.length : ℝ) := by positivity
    have k : e + 40 * u ^ 2 ≤
        40 * (nParts I.cx : ℝ) * ((I.rounds : ℝ) + (I.forms.length : ℝ) + 1) * u ^ 2 := by
      have e1 : e + 40 * u ^ 2 = (30 * (nParts I.cx : ℝ) * (I.forms.length : ℝ) + 41 +
          30 * (nParts I.cx : ℝ) * (I.rounds : ℝ)) * u ^ 2 := by rw [he]; ring
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg u)
      have h1 : 0 ≤ (nParts I.cx : ℝ) * (I.forms.length : ℝ) :=
        mul_nonneg (by linarith) N0
      have h2 : 1 * 2 ≤ (nParts I.cx : ℝ) * (I.rounds : ℝ) :=
        mul_le_mul np rr (by norm_num) (by linarith)
      linear_combination (10 * h1) + (10 * h2) + (40 * np)
    have h := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ (I.n : ℝ) by positivity)
    unfold ap
    linear_combination h
  linarith

end NSOrbit
