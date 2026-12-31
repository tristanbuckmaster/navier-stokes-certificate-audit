import NSOrbit.Statements.RoundingProducts
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd04Main
import NSOrbit.Proofs.Rnd10Main

open scoped BigOperators

namespace NSOrbit.Rnd20Main

lemma isFin_eq_finite {x : Float64Val} (hx : x.IsFin) :
    ∃ (v : ℝ) (hv : IsFloat64 v), x = .finite v hv := by
  cases x with
  | finite v hv => exact ⟨v, hv, rfl⟩
  | posInf => exact (by simp [Float64Val.IsFin] at hx)
  | negInf => exact (by simp [Float64Val.IsFin] at hx)
  | nan => exact (by simp [Float64Val.IsFin] at hx)

lemma ieeeAdd_fin_iff (f : ℝ → Float64Val) (a b : Float64Val) (s : ℝ) (hs : IsFloat64 s) :
    ieeeAdd f a b = .finite s hs → a.IsFin ∧ b.IsFin ∧ f (a.val + b.val) = .finite s hs := by
  intro h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.IsFin, Float64Val.val] at h ⊢
  exact h

lemma ieeeMul_fin_iff (f : ℝ → Float64Val) (a b : Float64Val) (s : ℝ) (hs : IsFloat64 s) :
    ieeeMul f a b = .finite s hs → a.IsFin ∧ b.IsFin ∧ f (a.val * b.val) = .finite s hs := by
  intro h
  cases a <;> cases b <;> simp [ieeeMul, Float64Val.IsFin, Float64Val.val] at h ⊢
  all_goals try exact h
  all_goals split_ifs at h

lemma ieeeFma_fin_iff (f : ℝ → Float64Val) (a b c : Float64Val) (s : ℝ) (hs : IsFloat64 s) :
    ieeeFma f a b c = .finite s hs →
      a.IsFin ∧ b.IsFin ∧ c.IsFin ∧ f (a.val * b.val + c.val) = .finite s hs := by
  intro h
  cases a <;> cases b <;> cases c <;>
    simp [ieeeFma, ieeeAdd, ieeeMul, Float64Val.IsFin, Float64Val.val] at h ⊢
  all_goals try exact h
  all_goals split_ifs at h

lemma roundRNVal_fin_eq (M : ArithModel) (x s : ℝ) (hs : IsFloat64 s)
    (h : roundRNVal M.rn M.rn_mem x = .finite s hs) : s = M.rn x := by
  unfold roundRNVal at h
  split_ifs at h
  exact (Float64Val.finite.inj h).symm

lemma add_rn_fin (M : ArithModel) (a b : Float64Val) {s : ℝ} {hs : IsFloat64 s}
    (h : M.add_rn a b = .finite s hs) :
    a.IsFin ∧ b.IsFin ∧ s = M.rn (a.val + b.val) := by
  rw [M.add_rn_eq] at h
  rcases ieeeAdd_fin_iff _ a b s hs h with ⟨ha, hb, hf⟩
  exact ⟨ha, hb, roundRNVal_fin_eq M _ s hs hf⟩

lemma mul_rn_fin (M : ArithModel) (a b : Float64Val) {s : ℝ} {hs : IsFloat64 s}
    (h : M.mul_rn a b = .finite s hs) :
    a.IsFin ∧ b.IsFin ∧ s = M.rn (a.val * b.val) := by
  rw [M.mul_rn_eq] at h
  rcases ieeeMul_fin_iff _ a b s hs h with ⟨ha, hb, hf⟩
  exact ⟨ha, hb, roundRNVal_fin_eq M _ s hs hf⟩

lemma fma_rn_fin (M : ArithModel) (a b c : Float64Val) {s : ℝ} {hs : IsFloat64 s}
    (h : M.fma_rn a b c = .finite s hs) :
    a.IsFin ∧ b.IsFin ∧ c.IsFin ∧ s = M.rn (a.val * b.val + c.val) := by
  rw [M.fma_rn_eq] at h
  rcases ieeeFma_fin_iff _ a b c s hs h with ⟨ha, hb, hc, hf⟩
  exact ⟨ha, hb, hc, roundRNVal_fin_eq M _ s hs hf⟩

lemma pairFmaStepFin_of_out_fin (M : ArithModel) (gh gl ah al bh bl : Float64Val)
    (h : (pairFmaUnnorm M gh gl ah al bh bl).1.IsFin ∧
         (pairFmaUnnorm M gh gl ah al bh bl).2.IsFin) :
    pairFmaStepFin M gh gl ah al bh bl := by
  rcases h with ⟨hgh', hgl'⟩
  rcases isFin_eq_finite hgh' with ⟨ghv, hghv, hgh'_eq⟩
  rcases isFin_eq_finite hgl' with ⟨glv, hglv, hgl'_eq⟩
  dsimp only [pairFmaUnnorm] at hgh'_eq hgl'_eq
  have hsum_fst : (sumExact M gh (pairProd M ah al bh bl).1).1 =
      M.add_rn gh (pairProd M ah al bh bl).1 := rfl
  rw [hsum_fst] at hgh'_eq
  rcases add_rn_fin M gh _ hgh'_eq with ⟨hgh_f, hp_f, _⟩
  rcases add_rn_fin M gl _ hgl'_eq with ⟨hgl_f, hz_f, _⟩
  rcases isFin_eq_finite hz_f with ⟨zv, hzv, hz_eq⟩
  rcases add_rn_fin M _ _ hz_eq with ⟨ht_f, he_f, _⟩
  rcases isFin_eq_finite hp_f with ⟨pv, hpv, hp_eq⟩
  rcases mul_rn_fin M ah bh hp_eq with ⟨hah_f, hbh_f, _⟩
  rcases isFin_eq_finite he_f with ⟨ev, hev, he_eq⟩
  rcases fma_rn_fin M ah bl _ he_eq with ⟨_, hbl_f, hcross_f, _⟩
  rcases isFin_eq_finite hcross_f with ⟨cv, hcv, hcross_eq⟩
  rcases fma_rn_fin M al bh _ hcross_eq with ⟨hal_f, _, _, _⟩
  exact ⟨hgh_f, hgl_f, hah_f, hal_f, hbh_f, hbl_f, hp_f, he_f, hgh', ht_f, hz_f, hgl'⟩

lemma onePassAllFin_of_loop_fin (M : ArithModel) :
    ∀ (n : ℕ) (ah al bh bl : Fin n → Float64Val),
      (onePassLoop M n ah al bh bl).1.IsFin →
      (onePassLoop M n ah al bh bl).2.IsFin →
      onePassAllFin M n ah al bh bl
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, ah, al, bh, bl, h1, h2 => by
    dsimp only [onePassLoop] at h1 h2
    have hstep := pairFmaStepFin_of_out_fin M
      (onePassLoop M k (ah ∘ Fin.castSucc) (al ∘ Fin.castSucc) (bh ∘ Fin.castSucc) (bl ∘ Fin.castSucc)).1
      (onePassLoop M k (ah ∘ Fin.castSucc) (al ∘ Fin.castSucc) (bh ∘ Fin.castSucc) (bl ∘ Fin.castSucc)).2
      (ah (Fin.last k)) (al (Fin.last k)) (bh (Fin.last k)) (bl (Fin.last k)) ⟨h1, h2⟩
    exact ⟨onePassAllFin_of_loop_fin M k _ _ _ _ hstep.1 hstep.2.1, hstep⟩

lemma u_pos : 0 < u := by unfold u; positivity
lemma etaMin_pos : 0 < etaMin := by unfold etaMin; positivity
lemma omegaMax_pos : 0 < omegaMax := by
  unfold omegaMax
  exact sub_pos.mpr (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num))

lemma one_add_u_pow_le (k : ℕ) (hk : (k : ℝ) * u ≤ 1 / 2) :
    (1 + u) ^ k ≤ 1 + 2 * (k : ℝ) * u := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : (m : ℝ) * u ≤ 1 / 2 := by
      have : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
      nlinarith [u_pos]
    have h1 : (1 + u) ^ (m + 1) ≤ (1 + 2 * (m : ℝ) * u) * (1 + u) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (ih hm) (by linarith [u_pos])
    push_cast at hk ⊢
    nlinarith [u_pos, hm]

lemma one_add_u_pow_4098_le_two : (1 + u) ^ (4098 : ℕ) ≤ 2 := by
  have h4 : (4098 : ℝ) * u ≤ 1 / 2 := by
    unfold u
    have h1 : (4098 : ℝ) ≤ (2 : ℝ) ^ (13 : ℤ) := by norm_num
    have h2 : (2 : ℝ) ^ (13 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) = (2 : ℝ) ^ (-40 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h3 : (2 : ℝ) ^ (-40 : ℤ) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h4' : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    calc (4098 : ℝ) * (2 : ℝ) ^ (-53 : ℤ)
        ≤ (2 : ℝ) ^ (13 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ (-40 : ℤ) := h2
      _ ≤ (2 : ℝ) ^ (-1 : ℤ) := h3
      _ = 1 / 2 := h4'
  have hpow := one_add_u_pow_le 4098 h4
  calc (1 + u) ^ (4098 : ℕ) ≤ 1 + 2 * (4098 : ℝ) * u := hpow
    _ ≤ 1 + 2 * (1 / 2) := by linarith only [h4]
    _ = 2 := by norm_num

lemma rn_add_abs_le (M : ArithModel) (a b : ℝ) (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    |M.rn (a + b)| ≤ (1 + u) * |a + b| ∧ |M.rn (a + b) - (a + b)| ≤ u * |a + b| := by
  have h5 := (NSOrbit.rnd_01 M).2.2.2.2 a b ha hb
  have hd : |M.rn (a + b) - (a + b)| ≤ u * |a + b| := by
    simpa [abs_sub_comm] using h5.2.2.1
  refine ⟨?_, hd⟩
  have htri : |M.rn (a + b)| ≤ |a + b| + |M.rn (a + b) - (a + b)| := by
    have := abs_add_le (a + b) (M.rn (a + b) - (a + b))
    simpa using this
  linarith

lemma sizeAlpha_mem_Icc (h l : ℝ) (hl : |l| ≤ 2 * u * |h|) :
    sizeAlpha h l ∈ Set.Icc (0 : ℝ) 2 := by
  unfold sizeAlpha
  split_ifs with hh
  · constructor <;> norm_num
  · have hpos : 0 < u * |h| := mul_pos u_pos (abs_pos.mpr hh)
    exact ⟨div_nonneg (abs_nonneg l) hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩

lemma mul_le_al0 (h l : ℝ) (hl : |l| ≤ 2 * u * |h|) :
    |l| ≤ sizeAlpha h l * u * |h| := by
  unfold sizeAlpha
  split_ifs with hh
  · subst hh; simp at hl ⊢; exact hl
  · have hpos : 0 < u * |h| := mul_pos u_pos (abs_pos.mpr hh)
    rw [mul_assoc, div_mul_cancel₀ _ hpos.ne']

lemma prod_Q_le_two_omega (M : ArithModel) (ahv bhv pv : ℝ)
    (hpv_fin : IsFloat64 pv) (hpv_eq : pv = M.rn (ahv * bhv)) :
    |ahv * bhv| ≤ 2 * omegaMax := by
  by_contra hgt; push Not at hgt
  have h1 := (NSOrbit.rnd_01 M).2.2.2.1 (ahv * bhv)
  have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ |ahv * bhv| := by
    have h1' : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2' : (2 : ℝ) ^ (1023 : ℤ) ≤ 2 * omegaMax := by
      unfold omegaMax
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by positivity
      have h971 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h1024 : (2 : ℝ) ^ (1024 : ℤ) = 2 * (2 : ℝ) ^ (1023 : ℤ) := by
        rw [show (1024 : ℤ) = 1 + 1023 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      rw [h1024]
      calc (2 : ℝ) ^ (1023 : ℤ)
          = 1 * (2 : ℝ) ^ (1023 : ℤ) := (one_mul _).symm
        _ ≤ 2 * (2 : ℝ) ^ (1023 : ℤ) := mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = 2 * (2 * (2 : ℝ) ^ (1023 : ℤ) - (2 : ℝ) ^ (1023 : ℤ)) := by ring
        _ ≤ 2 * (2 * (2 : ℝ) ^ (1023 : ℤ) - (2 : ℝ) ^ (971 : ℤ)) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_left h971 _) (by norm_num)
    linarith
  have herr := h1.1 (Or.inl hge)
  rw [← hpv_eq] at herr
  have htri : |ahv * bhv| - |pv| ≤ |pv - ahv * bhv| := by
    have := abs_sub_abs_le_abs_sub (ahv * bhv) pv
    rwa [abs_sub_comm] at this
  have hlow : (1 - u) * |ahv * bhv| ≤ |pv| := by linarith
  have hbad : omegaMax < (1 - u) * |ahv * bhv| := by
    have hu_lt : u < 1 / 2 := by unfold u; norm_num
    nlinarith [omegaMax_pos]
  linarith [hpv_fin.2]

lemma pairFma_step_error (M : ArithModel) (gh gl ah al bh bl : Float64Val)
    (n : ℕ) (S_prev V_prev : ℝ)
    (hS_prev_nn : 0 ≤ S_prev) (_hV_prev_nn : 0 ≤ V_prev)
    (hgh_bd : |gh.val| ≤ (1 + u) ^ n * S_prev)
    (hgl_bd : |gl.val| ≤ u * (1 + u) ^ (n + 3) * V_prev)
    (hgl0 : n = 0 → gl.val = 0)
    (hgh0 : n = 0 → gh.val = 0)
    (hal_l : ∀ ahv hah alv hal, ah = .finite ahv hah → al = .finite alv hal → |alv| ≤ 2 * u * |ahv|)
    (hbl_l : ∀ bhv hbh blv hbl, bh = .finite bhv hbh → bl = .finite blv hbl → |blv| ≤ 2 * u * |bhv|)
    (hstep : pairFmaStepFin M gh gl ah al bh bl) :
    let out := pairFmaUnnorm M gh gl ah al bh bl
    let Q := |ah.val * bh.val|
    let Qh := Q + (2 : ℝ) ^ (-1015 : ℤ)
    let s := sizeExcess ah.val al.val + sizeExcess bh.val bl.val
    let S := S_prev + Qh
    let V := S + (3 + s) * Qh
    Q ≤ 2 * omegaMax ∧
    |out.1.val| ≤ (1 + u) ^ (n + 1) * S ∧
    |out.2.val| ≤ u * (1 + u) ^ (n + 4) * (V_prev + V) ∧
    |out.1.val + out.2.val - (gh.val + gl.val + (ah.val + al.val) * (bh.val + bl.val))| ≤
      u ^ 2 * (1 + u) ^ (n + 3) * (V + (if 0 < n then V_prev + V else 0) + (6 + 4 * s) * Qh) +
        2 * etaMin := by
  rcases hstep with ⟨hgh_f, hgl_f, hah_f, hal_f, hbh_f, hbl_f, hp_f, he_f, hgh'_f, ht_f, hz_f, hgl'_f⟩
  rcases isFin_eq_finite hgh_f with ⟨ghv, hghv, hgh_eq⟩
  rcases isFin_eq_finite hgl_f with ⟨glv, hglv, hgl_eq⟩
  rcases isFin_eq_finite hah_f with ⟨ahv, hahv, hah_eq⟩
  rcases isFin_eq_finite hal_f with ⟨alv, halv, hal_eq⟩
  rcases isFin_eq_finite hbh_f with ⟨bhv, hbhv, hbh_eq⟩
  rcases isFin_eq_finite hbl_f with ⟨blv, hblv, hbl_eq⟩
  rcases isFin_eq_finite hp_f with ⟨pv, hpv, hp_eq⟩
  rcases isFin_eq_finite he_f with ⟨ev, hev, he_eq⟩
  rcases isFin_eq_finite hgh'_f with ⟨gh'v, hgh'v, hgh'_eq⟩
  rcases isFin_eq_finite ht_f with ⟨tv, htv, ht_eq⟩
  rcases isFin_eq_finite hz_f with ⟨zv, hzv, hz_eq⟩
  rcases isFin_eq_finite hgl'_f with ⟨gl'v, hgl'v, hgl'_eq⟩
  have hpair_eq : pairProd M ah al bh bl = (.finite pv hpv, .finite ev hev) := Prod.ext hp_eq he_eq
  have hsum_eq : sumExact M gh (pairProd M ah al bh bl).1 =
      (.finite gh'v hgh'v, .finite tv htv) := Prod.ext hgh'_eq ht_eq
  have hgh'_sum : sumExact M (.finite ghv hghv) (.finite pv hpv) =
      (.finite gh'v hgh'v, .finite tv htv) := by
    rw [← hgh_eq, ← hp_eq]; exact hsum_eq
  have hsum_spec := (NSOrbit.rnd_04 M (.finite ghv hghv) (.finite pv hpv)).1.2.1
    gh'v hgh'v tv htv hgh'_sum
  rcases hsum_spec with ⟨_, _, _, _, h1, h2, hgh'_rn, hgh'_exact, ht_bd⟩
  cases h1; cases h2
  have hadd_z : zv = M.rn (tv + ev) := by
    have h := (add_rn_fin M _ _ hz_eq).2.2
    simpa [ht_eq, he_eq, Float64Val.val] using h
  have hadd_gl : gl'v = M.rn (glv + zv) := by
    have h := (add_rn_fin M _ _ hgl'_eq).2.2
    simpa [hgl_eq, hz_eq, Float64Val.val] using h
  have hp_rn : pv = M.rn (ahv * bhv) := by
    have h := (mul_rn_fin M ah bh hp_eq).2.2
    simpa [hah_eq, hbh_eq, Float64Val.val] using h
  have hal_bd' := hal_l ahv hahv alv halv hah_eq hal_eq
  have hbl_bd' := hbl_l bhv hbhv blv hblv hbh_eq hbl_eq
  let al0 := sizeAlpha ahv alv
  let be0 := sizeAlpha bhv blv
  have hal0_mem := sizeAlpha_mem_Icc ahv alv hal_bd'
  have hbe0_mem := sizeAlpha_mem_Icc bhv blv hbl_bd'
  have h10 := NSOrbit.rnd_10 M ah al bh bl al0 be0 pv hpv ev hev hpair_eq hal0_mem hbe0_mem
    (fun _ _ _ _ ha' hl' => by
      rw [hah_eq] at ha'; rw [hal_eq] at hl'; cases ha'; cases hl'; exact mul_le_al0 ahv alv hal_bd')
    (fun _ _ _ _ hb' hl' => by
      rw [hbh_eq] at hb'; rw [hbl_eq] at hl'; cases hb'; cases hl'; exact mul_le_al0 bhv blv hbl_bd')
  rcases h10 with ⟨_, _, _, _, _, _, _, _, ha1, hl1, hb1, hl2, h10_err, h10_e, _, _⟩
  rw [hah_eq] at ha1; rw [hal_eq] at hl1; rw [hbh_eq] at hb1; rw [hbl_eq] at hl2
  cases ha1; cases hl1; cases hb1; cases hl2

  set Q : ℝ := |ahv * bhv|
  set Qh : ℝ := Q + (2 : ℝ) ^ (-1015 : ℤ)
  set s : ℝ := sizeExcess ahv alv + sizeExcess bhv blv
  set S : ℝ := S_prev + Qh
  set V : ℝ := S + (3 + s) * Qh
  have hu1 : (1 : ℝ) ≤ 1 + u := by linarith [u_pos]
  have hQh_nn : 0 ≤ Qh := add_nonneg (abs_nonneg _) (by positivity)
  have hs_nn : 0 ≤ s := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hS_nn : 0 ≤ S := add_nonneg hS_prev_nn hQh_nn
  have hV_nn : 0 ≤ V := add_nonneg hS_nn (mul_nonneg (by linarith) hQh_nn)
  have hQ_le : Q ≤ 2 * omegaMax := prod_Q_le_two_omega M ahv bhv pv hpv hp_rn
  have hval_gh : gh.val = ghv := by simp [hgh_eq, Float64Val.val]
  have hval_gl : gl.val = glv := by simp [hgl_eq, Float64Val.val]
  have hval_ah : ah.val = ahv := by simp [hah_eq, Float64Val.val]
  have hval_al : al.val = alv := by simp [hal_eq, Float64Val.val]
  have hval_bh : bh.val = bhv := by simp [hbh_eq, Float64Val.val]
  have hval_bl : bl.val = blv := by simp [hbl_eq, Float64Val.val]
  have hval_o1 : (pairFmaUnnorm M gh gl ah al bh bl).1.val = gh'v :=
    congrArg Float64Val.val hgh'_eq
  have hval_o2 : (pairFmaUnnorm M gh gl ah al bh bl).2.val = gl'v :=
    congrArg Float64Val.val hgl'_eq

  have hp_abs : |pv| ≤ (1 + u) * Qh := by
    have h1 := ((NSOrbit.rnd_01 M).2.2.2.1 (ahv * bhv)).2
    rw [← hp_rn] at h1
    have htri : |pv| ≤ Q + |pv - ahv * bhv| := by
      have := abs_add_le (ahv * bhv) (pv - ahv * bhv)
      simpa [Q] using this
    have hmax : max (u * Q) (etaMin / 2) ≤ u * Q + etaMin / 2 :=
      max_le (by linarith only [etaMin_pos])
        (by linarith only [mul_nonneg u_pos.le (abs_nonneg (ahv * bhv))])
    have heta_le : etaMin / 2 ≤ (1 + u) * (2 : ℝ) ^ (-1015 : ℤ) := by
      unfold etaMin
      have hle : (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (-1015 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-1015 : ℤ) := by positivity
      calc (2 : ℝ) ^ (-1074 : ℤ) / 2 ≤ (2 : ℝ) ^ (-1015 : ℤ) := by linarith only [hle, hpos]
        _ ≤ (1 + u) * (2 : ℝ) ^ (-1015 : ℤ) := le_mul_of_one_le_left hpos hu1
    calc |pv| ≤ Q + (u * Q + etaMin / 2) := by linarith only [htri, h1, hmax]
      _ = (1 + u) * Q + etaMin / 2 := by ring
      _ ≤ (1 + u) * Q + (1 + u) * (2 : ℝ) ^ (-1015 : ℤ) := by linarith only [heta_le]
      _ = (1 + u) * Qh := by dsimp only [Qh]; ring

  have hgh'_abs : |gh'v| ≤ (1 + u) ^ (n + 1) * S := by
    cases n with
    | zero =>
      have hg0 : ghv = 0 := by rw [← hval_gh]; exact hgh0 rfl
      have hg'0 : gh'v = pv := by
        rw [hgh'_rn, hg0, zero_add]; exact (NSOrbit.rnd_01 M).1.2.2.1 pv hpv.1
      rw [hg'0]; simpa [S] using le_trans hp_abs (mul_le_mul_of_nonneg_left (by linarith) (by linarith [u_pos]))
    | succ m =>
      have hpow2 : (1 + u) ≤ (1 + u) ^ (m + 1) := by
        simpa using pow_le_pow_right₀ hu1 (Nat.succ_pos m)
      have hgp : |ghv + pv| ≤ (1 + u) ^ (m + 1) * S := by
        have hgh_bd' : |ghv| ≤ (1 + u) ^ (m + 1) * S_prev := by rwa [← hval_gh]
        calc |ghv + pv| ≤ |ghv| + |pv| := abs_add_le _ _
          _ ≤ (1 + u) ^ (m + 1) * S_prev + (1 + u) * Qh := add_le_add hgh_bd' hp_abs
          _ ≤ (1 + u) ^ (m + 1) * S_prev + (1 + u) ^ (m + 1) * Qh :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow2 hQh_nn)
          _ = (1 + u) ^ (m + 1) * S := by rw [← mul_add]
      have hrn := (rn_add_abs_le M ghv pv hghv.1 hpv.1).1
      rw [← hgh'_rn] at hrn
      calc |gh'v| ≤ (1 + u) * |ghv + pv| := hrn
        _ ≤ (1 + u) * ((1 + u) ^ (m + 1) * S) :=
            mul_le_mul_of_nonneg_left hgp (by linarith [u_pos])
        _ = (1 + u) ^ (m + 2) * S := by ring

  have ht_abs : |tv| ≤ u * (1 + u) ^ (n + 1) * S :=
    le_trans ht_bd (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hgh'_abs u_pos.le)

  have he_abs : |ev| ≤ u * (1 + u) ^ 2 * (3 + s) * Qh := by
    have h1al : 1 + al0 + be0 ≤ 3 + s := by
      dsimp only [s, sizeExcess, al0, be0]
      linarith only [le_max_left (sizeAlpha ahv alv - 1) 0, le_max_left (sizeAlpha bhv blv - 1) 0]
    have h3eta : 3 * etaMin ≤ (1 + u) ^ 2 * u * (3 + s) * (2 : ℝ) ^ (-1015 : ℤ) := by
      have h1u2 : (1 : ℝ) ≤ (1 + u) ^ 2 := by nlinarith only [u_pos]
      have hmul : (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (-1015 : ℤ) = (2 : ℝ) ^ (-1068 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have hle : (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (-1068 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have heta_eq : 3 * etaMin ≤ 3 * (u * (2 : ℝ) ^ (-1015 : ℤ)) := by
        unfold etaMin u; rw [hmul]; linarith only [hle]
      have hu2 : 0 ≤ u * (2 : ℝ) ^ (-1015 : ℤ) := mul_nonneg u_pos.le (by positivity)
      have hstep1 : 3 * (u * (2 : ℝ) ^ (-1015 : ℤ)) ≤ (3 + s) * (u * (2 : ℝ) ^ (-1015 : ℤ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hs_nn]) hu2
      have hstep2 : (3 + s) * (u * (2 : ℝ) ^ (-1015 : ℤ)) ≤
          (1 + u) ^ 2 * ((3 + s) * (u * (2 : ℝ) ^ (-1015 : ℤ))) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith only [hs_nn]) hu2) h1u2
      calc 3 * etaMin ≤ 3 * (u * (2 : ℝ) ^ (-1015 : ℤ)) := heta_eq
        _ ≤ (3 + s) * (u * (2 : ℝ) ^ (-1015 : ℤ)) := hstep1
        _ ≤ (1 + u) ^ 2 * ((3 + s) * (u * (2 : ℝ) ^ (-1015 : ℤ))) := hstep2
        _ = (1 + u) ^ 2 * u * (3 + s) * (2 : ℝ) ^ (-1015 : ℤ) := by ring
    have hQ_part : (1 + u) ^ 2 * u * (1 + al0 + be0) * Q ≤ (1 + u) ^ 2 * u * (3 + s) * Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1al (by positivity [u_pos])) (abs_nonneg _)
    calc |ev| ≤ (1 + u) ^ 2 * u * (1 + al0 + be0) * Q + 3 * etaMin := h10_e
      _ ≤ (1 + u) ^ 2 * u * (3 + s) * Q + (1 + u) ^ 2 * u * (3 + s) * (2 : ℝ) ^ (-1015 : ℤ) :=
          add_le_add hQ_part h3eta
      _ = u * (1 + u) ^ 2 * (3 + s) * Qh := by dsimp only [Qh]; ring

  have hte_abs : |tv + ev| ≤ u * (1 + u) ^ (n + 2) * V := by
    have ht' : |tv| ≤ u * (1 + u) ^ (n + 2) * S :=
      le_trans ht_abs (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (Nat.le_succ _)) u_pos.le) hS_nn)
    have he' : |ev| ≤ u * (1 + u) ^ (n + 2) * ((3 + s) * Qh) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega : 2 ≤ n + 2)) u_pos.le)
        (mul_nonneg (by linarith only [hs_nn] : 0 ≤ 3 + s) hQh_nn)
      calc |ev| ≤ u * (1 + u) ^ 2 * ((3 + s) * Qh) := by rw [← mul_assoc]; exact he_abs
        _ ≤ u * (1 + u) ^ (n + 2) * ((3 + s) * Qh) := h1
    calc |tv + ev| ≤ |tv| + |ev| := abs_add_le _ _
      _ ≤ u * (1 + u) ^ (n + 2) * S + u * (1 + u) ^ (n + 2) * ((3 + s) * Qh) := add_le_add ht' he'
      _ = u * (1 + u) ^ (n + 2) * V := by dsimp only [V]; ring
  have hz_rn := rn_add_abs_le M tv ev htv.1 hev.1
  rw [← hadd_z] at hz_rn
  have hdz_abs : |zv - (tv + ev)| ≤ u ^ 2 * (1 + u) ^ (n + 3) * V := by
    have h1 : |zv - (tv + ev)| ≤ u ^ 2 * (1 + u) ^ (n + 2) * V :=
      calc |zv - (tv + ev)| ≤ u * |tv + ev| := hz_rn.2
        _ ≤ u * (u * (1 + u) ^ (n + 2) * V) := mul_le_mul_of_nonneg_left hte_abs u_pos.le
        _ = u ^ 2 * (1 + u) ^ (n + 2) * V := by ring
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (Nat.le_succ _)) (sq_nonneg u)) hV_nn)
  have hz_abs : |zv| ≤ u * (1 + u) ^ (n + 3) * V :=
    calc |zv| ≤ (1 + u) * |tv + ev| := hz_rn.1
      _ ≤ (1 + u) * (u * (1 + u) ^ (n + 2) * V) :=
          mul_le_mul_of_nonneg_left hte_abs (by linarith only [u_pos])
      _ = u * (1 + u) ^ (n + 3) * V := by ring

  have hgl_z_abs : |glv + zv| ≤ u * (1 + u) ^ (n + 3) * (V_prev + V) := by
    have hgl_bd' : |glv| ≤ u * (1 + u) ^ (n + 3) * V_prev := by rwa [← hval_gl]
    calc |glv + zv| ≤ |glv| + |zv| := abs_add_le glv zv
      _ ≤ u * (1 + u) ^ (n + 3) * V_prev + u * (1 + u) ^ (n + 3) * V := add_le_add hgl_bd' hz_abs
      _ = u * (1 + u) ^ (n + 3) * (V_prev + V) := by ring
  have hgl_rn := rn_add_abs_le M glv zv hglv.1 hzv.1
  rw [← hadd_gl] at hgl_rn
  have hgl'_abs : |gl'v| ≤ u * (1 + u) ^ (n + 4) * (V_prev + V) :=
    calc |gl'v| ≤ (1 + u) * |glv + zv| := hgl_rn.1
      _ ≤ (1 + u) * (u * (1 + u) ^ (n + 3) * (V_prev + V)) :=
          mul_le_mul_of_nonneg_left hgl_z_abs (by linarith only [u_pos])
      _ = u * (1 + u) ^ (n + 4) * (V_prev + V) := by ring
  have hdgl_abs : |gl'v - (glv + zv)| ≤ u ^ 2 * (1 + u) ^ (n + 3) * (if 0 < n then V_prev + V else 0) := by
    by_cases hn0 : 0 < n
    · simp only [hn0, ↓reduceIte]
      calc |gl'v - (glv + zv)| ≤ u * |glv + zv| := hgl_rn.2
        _ ≤ u * (u * (1 + u) ^ (n + 3) * (V_prev + V)) := mul_le_mul_of_nonneg_left hgl_z_abs u_pos.le
        _ = u ^ 2 * (1 + u) ^ (n + 3) * (V_prev + V) := by ring
    · have hn_eq : n = 0 := by omega
      have h0 : glv = 0 := by rw [← hval_gl]; exact hgl0 hn_eq
      simp only [hn_eq, lt_self_iff_false, ↓reduceIte, mul_zero]
      rw [hadd_gl, h0, zero_add, (NSOrbit.rnd_01 M).1.2.2.1 zv hzv.1, sub_self, abs_zero]

  have hprod_err : |pv + ev - (ahv + alv) * (bhv + blv)| ≤
      u ^ 2 * (1 + u) ^ (n + 3) * ((6 + 4 * s) * Qh) + 2 * etaMin := by
    set p0 := max (al0 - 1) 0
    set q0 := max (be0 - 1) 0
    have hp0_nn : 0 ≤ p0 := le_max_right _ _
    have hq0_nn : 0 ≤ q0 := le_max_right _ _
    have hp0_le : p0 ≤ 1 := max_le (by linarith only [hal0_mem.2]) (by norm_num)
    have hq0_le : q0 ≤ 1 := max_le (by linarith only [hbe0_mem.2]) (by norm_num)
    have hal_le : al0 ≤ 1 + p0 := by linarith only [le_max_left (al0 - 1) 0]
    have hbe_le : be0 ≤ 1 + q0 := by linarith only [le_max_left (be0 - 1) 0]
    have hcoeff_le : 2 + 2 * al0 + be0 + al0 * be0 + u * (1 + al0) ≤
        (1 + u) ^ (n + 3) * (6 + 4 * s) := by
      have h1 : 2 + 2 * al0 + be0 + al0 * be0 + u * (1 + al0) ≤
          6 + 3 * p0 + 2 * q0 + p0 * q0 + u * (2 + p0) := by
        nlinarith only [hal0_mem.1, hbe0_mem.1, hal_le, hbe_le, hp0_nn, hq0_nn, u_pos]
      have h2 : p0 * q0 ≤ p0 := by nlinarith only [hp0_nn, hq0_le]
      have h3 : 6 + 3 * p0 + 2 * q0 + p0 * q0 + u * (2 + p0) ≤ 6 + 3 * u + 4 * (p0 + q0) := by
        nlinarith only [h2, hp0_nn, hp0_le, hq0_nn, u_pos]
      have hpow3 : 1 + 3 * u ≤ (1 + u) ^ (n + 3) := by
        have h3' : (1 + u) ^ 3 ≤ (1 + u) ^ (n + 3) := pow_le_pow_right₀ hu1 (by omega)
        nlinarith only [h3', u_pos, sq_nonneg u]
      have h4 : 6 + 3 * u + 4 * s ≤ (1 + 3 * u) * (6 + 4 * s) := by
        nlinarith only [hs_nn, u_pos]
      have h5 := mul_le_mul_of_nonneg_right hpow3 (by linarith only [hs_nn] : 0 ≤ 6 + 4 * s)
      have hs_eq : s = p0 + q0 := rfl
      linarith only [h1, h3, h4, h5, hs_eq]
    have hQh_ge : Q ≤ Qh := by
      dsimp only [Qh]; linarith only [show (0 : ℝ) ≤ (2 : ℝ) ^ (-1015 : ℤ) by positivity]
    have h1 := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg u)
    have h2 := mul_le_mul h1 hQh_ge (abs_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [u_pos]) _) (by linarith only [hs_nn])) (sq_nonneg u))
    calc |pv + ev - (ahv + alv) * (bhv + blv)|
        ≤ (2 + 2 * al0 + be0 + al0 * be0 + u * (1 + al0)) * u ^ 2 * Q + 2 * etaMin := h10_err
      _ ≤ (1 + u) ^ (n + 3) * (6 + 4 * s) * u ^ 2 * Qh + 2 * etaMin := by linarith only [h2]
      _ = u ^ 2 * (1 + u) ^ (n + 3) * ((6 + 4 * s) * Qh) + 2 * etaMin := by ring

  simp only [hval_gh, hval_gl, hval_ah, hval_al, hval_bh, hval_bl, hval_o1, hval_o2]
  refine ⟨hQ_le, hgh'_abs, hgl'_abs, ?_⟩
  have htele : gh'v + gl'v - (ghv + glv + (ahv + alv) * (bhv + blv)) =
      (pv + ev - (ahv + alv) * (bhv + blv)) + (zv - (tv + ev)) + (gl'v - (glv + zv)) := by
    linarith only [hgh'_exact]
  rw [htele]
  have htri : |pv + ev - (ahv + alv) * (bhv + blv) + (zv - (tv + ev)) + (gl'v - (glv + zv))| ≤
      |pv + ev - (ahv + alv) * (bhv + blv)| + |zv - (tv + ev)| + |gl'v - (glv + zv)| := by
    linarith only [abs_add_le (pv + ev - (ahv + alv) * (bhv + blv) + (zv - (tv + ev))) (gl'v - (glv + zv)),
                   abs_add_le (pv + ev - (ahv + alv) * (bhv + blv)) (zv - (tv + ev))]
  calc _ ≤ |pv + ev - (ahv + alv) * (bhv + blv)| + |zv - (tv + ev)| + |gl'v - (glv + zv)| := htri
    _ ≤ (u ^ 2 * (1 + u) ^ (n + 3) * ((6 + 4 * s) * Qh) + 2 * etaMin)
          + u ^ 2 * (1 + u) ^ (n + 3) * V
          + u ^ 2 * (1 + u) ^ (n + 3) * (if 0 < n then V_prev + V else 0) :=
        add_le_add (add_le_add hprod_err hdz_abs) hdgl_abs
    _ = u ^ 2 * (1 + u) ^ (n + 3) * (V + (if 0 < n then V_prev + V else 0) + (6 + 4 * s) * Qh) +
          2 * etaMin := by ring

lemma onePass_ind (M : ArithModel) :
    ∀ (n : ℕ) (ah al bh bl : Fin n → Float64Val),
      (∀ k ahv hah alv hal, ah k = .finite ahv hah → al k = .finite alv hal →
        |alv| ≤ 2 * u * |ahv|) →
      (∀ k bhv hbh blv hbl, bh k = .finite bhv hbh → bl k = .finite blv hbl →
        |blv| ≤ 2 * u * |bhv|) →
      onePassAllFin M n ah al bh bl →
      let g := onePassLoop M n ah al bh bl
      let Q : Fin n → ℝ := fun k => |(ah k).val * (bh k).val|
      let Qh : Fin n → ℝ := fun k => Q k + (2 : ℝ) ^ (-1015 : ℤ)
      let s : Fin n → ℝ := fun k =>
        sizeExcess (ah k).val (al k).val + sizeExcess (bh k).val (bl k).val
      let S : ℝ := ∑ k, Qh k
      let S_pref : Fin n → ℝ := fun k => ∑ i : Fin n, if i ≤ k then Qh i else 0
      let V : Fin n → ℝ := fun k => S_pref k + (3 + s k) * Qh k
      let V_pref : Fin n → ℝ := fun k => ∑ j : Fin n, if j ≤ k then V j else 0
      (∀ k, Q k ≤ 2 * omegaMax) ∧
      |g.1.val| ≤ (1 + u) ^ n * S ∧
      |g.2.val| ≤ u * (1 + u) ^ (n + 3) * (∑ j : Fin n, V j) ∧
      |g.1.val + g.2.val - ∑ k, ((ah k).val + (al k).val) * ((bh k).val + (bl k).val)| ≤
        u ^ 2 * (1 + u) ^ (n + 2) *
          ((∑ k : Fin n, V k) +
           (∑ k : Fin n, if 0 < k.val then V_pref k else 0) +
           (∑ k : Fin n, (6 + 4 * s k) * Qh k)) +
        2 * (n : ℝ) * etaMin
  | 0, _, _, _, _, _, _, _ => by
    simp [onePassLoop, float64Zero, Float64Val.val]
  | n + 1, ah, al, bh, bl, hal_bd, hbl_bd, hall => by
    rcases hall with ⟨hall_prev, hstep⟩
    have ih := onePass_ind M n (ah ∘ Fin.castSucc) (al ∘ Fin.castSucc)
      (bh ∘ Fin.castSucc) (bl ∘ Fin.castSucc)
      (fun k => hal_bd k.castSucc) (fun k => hbl_bd k.castSucc) hall_prev
    let g_prev := onePassLoop M n (ah ∘ Fin.castSucc) (al ∘ Fin.castSucc)
      (bh ∘ Fin.castSucc) (bl ∘ Fin.castSucc)
    let Q : Fin (n + 1) → ℝ := fun k => |(ah k).val * (bh k).val|
    let Qh : Fin (n + 1) → ℝ := fun k => Q k + (2 : ℝ) ^ (-1015 : ℤ)
    let s : Fin (n + 1) → ℝ := fun k =>
      sizeExcess (ah k).val (al k).val + sizeExcess (bh k).val (bl k).val
    let S_prev : ℝ := ∑ k : Fin n, Qh k.castSucc
    let S : ℝ := ∑ k : Fin (n + 1), Qh k
    let S_pref : Fin (n + 1) → ℝ := fun k => ∑ i : Fin (n + 1), if i ≤ k then Qh i else 0
    let V : Fin (n + 1) → ℝ := fun k => S_pref k + (3 + s k) * Qh k
    let V_pref : Fin (n + 1) → ℝ := fun k => ∑ j : Fin (n + 1), if j ≤ k then V j else 0
    have hS_split : S = S_prev + Qh (Fin.last n) := Fin.sum_univ_castSucc Qh
    have hS_pref_last : S_pref (Fin.last n) = S :=
      Finset.sum_congr rfl fun i _ => by simp [Fin.le_last]
    have hS_pref_cast : ∀ k : Fin n,
        S_pref k.castSucc = ∑ i : Fin n, if i ≤ k then Qh i.castSucc else 0 := fun k => by
      dsimp only [S_pref]; rw [Fin.sum_univ_castSucc]
      simp only [not_le.mpr k.castSucc_lt_last, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp
    have hV_cast : ∀ k : Fin n,
        V k.castSucc = (∑ i : Fin n, if i ≤ k then Qh i.castSucc else 0) +
          (3 + s k.castSucc) * Qh k.castSucc := fun k => by dsimp only [V]; rw [hS_pref_cast k]
    have hV_pref_last : V_pref (Fin.last n) = ∑ j : Fin (n + 1), V j :=
      Finset.sum_congr rfl fun j _ => by simp [Fin.le_last]
    have hV_pref_cast : ∀ k : Fin n,
        V_pref k.castSucc = ∑ j : Fin n, if j ≤ k then V j.castSucc else 0 := fun k => by
      dsimp only [V_pref]; rw [Fin.sum_univ_castSucc]
      simp only [not_le.mpr k.castSucc_lt_last, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun j _ => by simp
    have hsumV_split : ∑ j : Fin (n + 1), V j = (∑ j : Fin n, V j.castSucc) + V (Fin.last n) :=
      Fin.sum_univ_castSucc V
    have hQh_nn : ∀ k, 0 ≤ Qh k := fun k => add_nonneg (abs_nonneg _) (by positivity)
    have hs_nn : ∀ k, 0 ≤ s k := fun k => add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hS_prev_nn : 0 ≤ S_prev := Finset.sum_nonneg fun k _ => hQh_nn k.castSucc
    have hV_nn : ∀ k, 0 ≤ V k := fun k =>
      add_nonneg (Finset.sum_nonneg fun i _ => by split_ifs; exact hQh_nn i; rfl)
        (mul_nonneg (by linarith [hs_nn k]) (hQh_nn k))
    have hV_prev_nn : 0 ≤ ∑ j : Fin n, V j.castSucc := Finset.sum_nonneg fun j _ => hV_nn j.castSucc
    have hV_eq : (∑ j : Fin n, ((∑ i : Fin n, if i ≤ j then Qh i.castSucc else 0) +
        (3 + s j.castSucc) * Qh j.castSucc)) = ∑ j : Fin n, V j.castSucc :=
      Finset.sum_congr rfl fun j _ => (hV_cast j).symm
    have hstep_bd := pairFma_step_error M g_prev.1 g_prev.2
      (ah (Fin.last n)) (al (Fin.last n)) (bh (Fin.last n)) (bl (Fin.last n))
      n S_prev (∑ j : Fin n, V j.castSucc) hS_prev_nn hV_prev_nn
      ih.2.1 (by dsimp only [g_prev]; rw [← hV_eq]; exact ih.2.2.1)
      (fun hn => by subst hn; simp [g_prev, onePassLoop, float64Zero, Float64Val.val])
      (fun hn => by subst hn; simp [g_prev, onePassLoop, float64Zero, Float64Val.val])
      (hal_bd (Fin.last n)) (hbl_bd (Fin.last n)) hstep
    rcases hstep_bd with ⟨hQ_last, hgh'_abs, hgl'_abs, herr_last⟩
    have hV_last_eq : S_prev + Qh (Fin.last n) + (3 + s (Fin.last n)) * Qh (Fin.last n) = V (Fin.last n) := by
      dsimp only [V]; rw [hS_pref_last, hS_split]
    have hgh'_abs' : |(onePassLoop M (n + 1) ah al bh bl).1.val| ≤ (1 + u) ^ (n + 1) * S := by
      rw [hS_split]; exact hgh'_abs
    have hgl'_abs' : |(onePassLoop M (n + 1) ah al bh bl).2.val| ≤
        u * (1 + u) ^ (n + 1 + 3) * ∑ j : Fin (n + 1), V j := by
      rw [show n + 1 + 3 = n + 4 by omega, hsumV_split, ← hV_last_eq]; exact hgl'_abs
    refine ⟨fun k => Fin.lastCases hQ_last (fun k' => ih.1 k') k, hgh'_abs', hgl'_abs', ?_⟩
    · have hVp_eq : (∑ k : Fin n, if 0 < k.val then
          ∑ j : Fin n, if j ≤ k then
            (∑ i : Fin n, if i ≤ j then Qh i.castSucc else 0) +
              (3 + s j.castSucc) * Qh j.castSucc else 0 else 0) =
          ∑ k : Fin n, if 0 < k.val then V_pref k.castSucc else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · rw [hV_pref_cast k]
          exact Finset.sum_congr rfl fun j _ => by split_ifs; exact (hV_cast j).symm; rfl
        · rfl
      have hih_err : |g_prev.1.val + g_prev.2.val - ∑ k : Fin n,
          ((ah k.castSucc).val + (al k.castSucc).val) * ((bh k.castSucc).val + (bl k.castSucc).val)| ≤
          u ^ 2 * (1 + u) ^ (n + 3) *
            ((∑ k : Fin n, V k.castSucc) +
             (∑ k : Fin n, if 0 < k.val then V_pref k.castSucc else 0) +
             (∑ k : Fin n, (6 + 4 * s k.castSucc) * Qh k.castSucc)) +
          2 * (n : ℝ) * etaMin := by
        have h1 : |g_prev.1.val + g_prev.2.val - ∑ k : Fin n,
            ((ah k.castSucc).val + (al k.castSucc).val) * ((bh k.castSucc).val + (bl k.castSucc).val)| ≤
            u ^ 2 * (1 + u) ^ (n + 2) *
              ((∑ k : Fin n, V k.castSucc) +
               (∑ k : Fin n, if 0 < k.val then V_pref k.castSucc else 0) +
               (∑ k : Fin n, (6 + 4 * s k.castSucc) * Qh k.castSucc)) +
            2 * (n : ℝ) * etaMin := by
          have hih := ih.2.2.2
          have hS_c : ∀ k : Fin n, (∑ i : Fin (n + 1), if i ≤ k.castSucc then Qh i else 0) =
              ∑ i : Fin n, if i ≤ k then Qh i.castSucc else 0 := hS_pref_cast
          refine le_of_le_of_eq hih ?_
          have hV_c : (∑ k : Fin n, ((∑ i : Fin n, if i ≤ k then Qh i.castSucc else 0) +
              (3 + s k.castSucc) * Qh k.castSucc)) = ∑ k : Fin n, V k.castSucc :=
            Finset.sum_congr rfl fun k _ => (hV_cast k).symm
          have hVp_c : (∑ k : Fin n, if 0 < k.val then ∑ j : Fin n, if j ≤ k then
              ((∑ i : Fin n, if i ≤ j then Qh i.castSucc else 0) +
               (3 + s j.castSucc) * Qh j.castSucc) else 0 else 0) =
              ∑ k : Fin n, if 0 < k.val then V_pref k.castSucc else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs
            · rw [hV_pref_cast k]
              exact Finset.sum_congr rfl fun j _ => by split_ifs; exact (hV_cast j).symm; rfl
            · rfl
          dsimp only [g_prev, Q, Qh, s, Function.comp_apply] at hV_c hVp_c ⊢
          rw [hV_c, hVp_c]
        have hW_nn : 0 ≤ (∑ k : Fin n, V k.castSucc) +
            (∑ k : Fin n, if 0 < k.val then V_pref k.castSucc else 0) +
            (∑ k : Fin n, (6 + 4 * s k.castSucc) * Qh k.castSucc) :=
          add_nonneg (add_nonneg hV_prev_nn (Finset.sum_nonneg fun k _ => by
            split_ifs
            · exact Finset.sum_nonneg fun j _ => by split_ifs; exact hV_nn _; rfl
            · rfl))
            (Finset.sum_nonneg fun k _ => mul_nonneg (by linarith only [hs_nn k.castSucc]) (hQh_nn _))
        have hpow_le := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith only [u_pos] : 1 ≤ 1 + u) (Nat.le_succ (n + 2)))
            (sq_nonneg u))
          hW_nn
        exact le_trans h1 (add_le_add hpow_le le_rfl)
      have hsplit_Vp : ∑ k : Fin (n + 1), (if 0 < k.val then V_pref k else 0) =
          (∑ k : Fin n, if 0 < k.val then V_pref k.castSucc else 0) +
          (if 0 < n then V_pref (Fin.last n) else 0) := Fin.sum_univ_castSucc _
      have hsplit_prod : ∑ k : Fin (n + 1), (6 + 4 * s k) * Qh k =
          (∑ k : Fin n, (6 + 4 * s k.castSucc) * Qh k.castSucc) +
          (6 + 4 * s (Fin.last n)) * Qh (Fin.last n) := Fin.sum_univ_castSucc _
      have herr_last' : |(onePassLoop M (n + 1) ah al bh bl).1.val +
          (onePassLoop M (n + 1) ah al bh bl).2.val -
          (g_prev.1.val + g_prev.2.val + ((ah (Fin.last n)).val + (al (Fin.last n)).val) *
            ((bh (Fin.last n)).val + (bl (Fin.last n)).val))| ≤
          u ^ 2 * (1 + u) ^ (n + 3) *
            (V (Fin.last n) + (if 0 < n then V_pref (Fin.last n) else 0) +
              (6 + 4 * s (Fin.last n)) * Qh (Fin.last n)) + 2 * etaMin := by
        rw [hV_pref_last, hsumV_split, ← hV_last_eq]; exact herr_last
      have htri : |(onePassLoop M (n + 1) ah al bh bl).1.val +
          (onePassLoop M (n + 1) ah al bh bl).2.val -
          ∑ k : Fin (n + 1), ((ah k).val + (al k).val) * ((bh k).val + (bl k).val)| ≤
          |g_prev.1.val + g_prev.2.val - ∑ k : Fin n,
            ((ah k.castSucc).val + (al k.castSucc).val) * ((bh k.castSucc).val + (bl k.castSucc).val)| +
          |(onePassLoop M (n + 1) ah al bh bl).1.val +
            (onePassLoop M (n + 1) ah al bh bl).2.val -
            (g_prev.1.val + g_prev.2.val + ((ah (Fin.last n)).val + (al (Fin.last n)).val) *
              ((bh (Fin.last n)).val + (bl (Fin.last n)).val))| := by
        rw [Fin.sum_univ_castSucc]
        have := abs_add_le
          (g_prev.1.val + g_prev.2.val - ∑ k : Fin n,
            ((ah k.castSucc).val + (al k.castSucc).val) * ((bh k.castSucc).val + (bl k.castSucc).val))
          ((onePassLoop M (n + 1) ah al bh bl).1.val +
            (onePassLoop M (n + 1) ah al bh bl).2.val -
            (g_prev.1.val + g_prev.2.val + ((ah (Fin.last n)).val + (al (Fin.last n)).val) *
              ((bh (Fin.last n)).val + (bl (Fin.last n)).val)))
        have heq : (g_prev.1.val + g_prev.2.val - ∑ k : Fin n,
            ((ah k.castSucc).val + (al k.castSucc).val) * ((bh k.castSucc).val + (bl k.castSucc).val)) +
          ((onePassLoop M (n + 1) ah al bh bl).1.val +
            (onePassLoop M (n + 1) ah al bh bl).2.val -
            (g_prev.1.val + g_prev.2.val + ((ah (Fin.last n)).val + (al (Fin.last n)).val) *
              ((bh (Fin.last n)).val + (bl (Fin.last n)).val))) =
          (onePassLoop M (n + 1) ah al bh bl).1.val +
            (onePassLoop M (n + 1) ah al bh bl).2.val -
            ((∑ k : Fin n, ((ah k.castSucc).val + (al k.castSucc).val) *
              ((bh k.castSucc).val + (bl k.castSucc).val)) +
             ((ah (Fin.last n)).val + (al (Fin.last n)).val) *
              ((bh (Fin.last n)).val + (bl (Fin.last n)).val)) := by ring
        rwa [heq] at this
      calc _ ≤ _ := htri
        _ ≤ _ := add_le_add hih_err herr_last'
        _ = u ^ 2 * (1 + u) ^ (n + 1 + 2) *
              ((∑ k : Fin (n + 1), V k) +
               (∑ k : Fin (n + 1), if 0 < k.val then V_pref k else 0) +
               (∑ k : Fin (n + 1), (6 + 4 * s k) * Qh k)) +
            2 * ((n + 1 : ℕ) : ℝ) * etaMin := by
            rw [hsumV_split, hsplit_Vp, hsplit_prod]; push_cast; ring

end NSOrbit.Rnd20Main

namespace NSOrbit

open NSOrbit.Rnd20Main

theorem rnd_20 : RND_20 := by
  intro M n ah al bh bl hv hhv _hn1 hn2 hal_bd hbl_bd
  dsimp only
  intro hout
  have hout' : M.add_rn (onePassLoop M n ah al bh bl).1 (onePassLoop M n ah al bh bl).2 =
      .finite hv hhv := hout
  rcases add_rn_fin M _ _ hout' with ⟨hgh_f, hgl_f, _⟩
  have hall : onePassAllFin M n ah al bh bl := onePassAllFin_of_loop_fin M n ah al bh bl hgh_f hgl_f
  refine ⟨hall, ?_⟩
  have hind := onePass_ind M n ah al bh bl hal_bd hbl_bd hall
  let Q : Fin n → ℝ := fun k => |(ah k).val * (bh k).val|
  let Qh : Fin n → ℝ := fun k => Q k + (2 : ℝ) ^ (-1015 : ℤ)
  let s : Fin n → ℝ := fun k =>
    sizeExcess (ah k).val (al k).val + sizeExcess (bh k).val (bl k).val
  let S : ℝ := ∑ k, Qh k
  let S_pref : Fin n → ℝ := fun k => ∑ i : Fin n, if i ≤ k then Qh i else 0
  let V : Fin n → ℝ := fun k => S_pref k + (3 + s k) * Qh k
  let V_pref : Fin n → ℝ := fun k => ∑ j : Fin n, if j ≤ k then V j else 0
  have hQh_nn : ∀ k, 0 ≤ Qh k := fun k => add_nonneg (abs_nonneg _) (by positivity)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => hQh_nn k
  have hs_le2 : ∀ k : Fin n, s k ≤ 2 := by
    intro k
    have hstep_k : ∀ (m : ℕ) (ah' al' bh' bl' : Fin m → Float64Val),
        onePassAllFin M m ah' al' bh' bl' → ∀ i : Fin m,
          (ah' i).IsFin ∧ (al' i).IsFin ∧ (bh' i).IsFin ∧ (bl' i).IsFin := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _ i; exact i.elim0
      | succ m ih =>
        intro ah' al' bh' bl' h i
        refine Fin.lastCases ?_ (fun i' => ih _ _ _ _ h.1 i') i
        exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
    rcases hstep_k n ah al bh bl hall k with ⟨hahk, halk, hbhk, hblk⟩
    rcases isFin_eq_finite hahk with ⟨ahv, hahv, ha_eq⟩
    rcases isFin_eq_finite halk with ⟨alv, halv, hl_eq⟩
    rcases isFin_eq_finite hbhk with ⟨bhv, hbhv, hb_eq⟩
    rcases isFin_eq_finite hblk with ⟨blv, hblv, hbl_eq⟩
    have ha0 := (sizeAlpha_mem_Icc ahv alv (hal_bd k ahv hahv alv halv ha_eq hl_eq)).2
    have hb0 := (sizeAlpha_mem_Icc bhv blv (hbl_bd k bhv hbhv blv hblv hb_eq hbl_eq)).2
    simp only [s, ha_eq, hl_eq, hb_eq, hbl_eq, Float64Val.val, sizeExcess]
    linarith [max_le (by linarith : sizeAlpha ahv alv - 1 ≤ 1) (by norm_num : (0 : ℝ) ≤ 1),
              max_le (by linarith : sizeAlpha bhv blv - 1 ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)]
  have hs_nn : ∀ k, 0 ≤ s k := fun k => add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hSp_le_S : ∀ k : Fin n, S_pref k ≤ S := fun k =>
    Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact hQh_nn i

  have hgl_lt_omega : |(onePassLoop M n ah al bh bl).2.val| < omegaMax := by
    have hS_le : S ≤ (n : ℝ) * (2 : ℝ) ^ (1026 : ℤ) := by
      calc S = ∑ k : Fin n, Qh k := rfl
        _ ≤ ∑ _ : Fin n, (2 : ℝ) ^ (1026 : ℤ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hQk := hind.1 k
            dsimp only [Qh]; unfold omegaMax at hQk
            have h1024 : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (1026 : ℤ) / 4 := by
              rw [show (1026 : ℤ) = 2 + 1024 by norm_num, zpow_add₀ (by norm_num)]; norm_num
            have h971 : (0 : ℝ) ≤ (2 : ℝ) ^ (971 : ℤ) := by positivity
            have hneg : (2 : ℝ) ^ (-1015 : ℤ) ≤ (2 : ℝ) ^ (1025 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            have h1025 : (2 : ℝ) ^ (1025 : ℤ) = (2 : ℝ) ^ (1026 : ℤ) / 2 := by
              rw [show (1026 : ℤ) = 1 + 1025 by norm_num, zpow_add₀ (by norm_num)]; norm_num
            rw [h1024] at hQk
            have hQk' : Q k ≤ (2 : ℝ) ^ (1026 : ℤ) / 2 := by
              have h1 : 2 * ((2 : ℝ) ^ (1026 : ℤ) / 4 - (2 : ℝ) ^ (971 : ℤ)) ≤
                  2 * ((2 : ℝ) ^ (1026 : ℤ) / 4) :=
                mul_le_mul_of_nonneg_left (sub_le_self _ h971) (by norm_num)
              exact le_trans hQk (le_trans h1 (by ring_nf; exact le_rfl))
            have hneg' : (2 : ℝ) ^ (-1015 : ℤ) ≤ (2 : ℝ) ^ (1026 : ℤ) / 2 :=
              le_trans hneg h1025.le
            calc Q k + (2 : ℝ) ^ (-1015 : ℤ)
                ≤ (2 : ℝ) ^ (1026 : ℤ) / 2 + (2 : ℝ) ^ (1026 : ℤ) / 2 := add_le_add hQk' hneg'
              _ = (2 : ℝ) ^ (1026 : ℤ) := by ring
        _ = (n : ℝ) * (2 : ℝ) ^ (1026 : ℤ) := by simp
    have hsumV_le : ∑ j : Fin n, V j ≤ (n : ℝ) * (6 * S) := by
      calc ∑ j : Fin n, V j
          ≤ ∑ _ : Fin n, 6 * S := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 := hSp_le_S j
            have h2 : Qh j ≤ S := Finset.single_le_sum (fun i _ => hQh_nn i) (Finset.mem_univ j)
            dsimp only [V]; nlinarith [hs_le2 j, hQh_nn j]
        _ = (n : ℝ) * (6 * S) := by simp
    have hpow : (1 + u) ^ (n + 3) ≤ 2 :=
      le_trans (pow_le_pow_right₀ (by linarith [u_pos]) (by omega : n + 3 ≤ 4098))
        one_add_u_pow_4098_le_two
    have hn_r : (n : ℝ) ≤ 4095 := by exact_mod_cast hn2
    calc |(onePassLoop M n ah al bh bl).2.val|
        ≤ u * (1 + u) ^ (n + 3) * (∑ j : Fin n, V j) := hind.2.2.1
      _ ≤ u * 2 * ((n : ℝ) * (6 * ((n : ℝ) * (2 : ℝ) ^ (1026 : ℤ)))) := by
          have h1 := mul_le_mul_of_nonneg_left hpow u_pos.le
          have h2 : ∑ j : Fin n, V j ≤ (n : ℝ) * (6 * ((n : ℝ) * (2 : ℝ) ^ (1026 : ℤ))) :=
            le_trans hsumV_le (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hS_le (by norm_num)) (Nat.cast_nonneg n))
          exact mul_le_mul h1 h2 (Finset.sum_nonneg fun j _ =>
            add_nonneg (Finset.sum_nonneg fun i _ => by split_ifs; exact hQh_nn i; rfl)
              (mul_nonneg (by linarith [hs_nn j]) (hQh_nn j))) (by linarith [u_pos])
      _ ≤ u * 2 * (4095 * (6 * (4095 * (2 : ℝ) ^ (1026 : ℤ)))) := by
          have hnsq : (n : ℝ) * (n : ℝ) ≤ 4095 * 4095 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have : (n : ℝ) * (6 * ((n : ℝ) * (2 : ℝ) ^ (1026 : ℤ))) ≤
              4095 * (6 * (4095 * (2 : ℝ) ^ (1026 : ℤ))) := by
            rw [show (n : ℝ) * (6 * ((n : ℝ) * (2 : ℝ) ^ (1026 : ℤ))) =
                  ((n : ℝ) * (n : ℝ)) * (6 * (2 : ℝ) ^ (1026 : ℤ)) by ring,
                show (4095 : ℝ) * (6 * (4095 * (2 : ℝ) ^ (1026 : ℤ))) =
                  (4095 * 4095) * (6 * (2 : ℝ) ^ (1026 : ℤ)) by ring]
            exact mul_le_mul_of_nonneg_right hnsq (by positivity)
          exact mul_le_mul_of_nonneg_left this (by linarith [u_pos])
      _ < omegaMax := by
          unfold u omegaMax
          have hmul : (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (1026 : ℤ) = (2 : ℝ) ^ (973 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          have hscale : (2 : ℝ) * (4095 * (6 * (4095 * (2 : ℝ) ^ (973 : ℤ)))) ≤
              (2 : ℝ) ^ (29 : ℤ) * (2 : ℝ) ^ (973 : ℤ) := by
            have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (973 : ℤ) := by positivity
            have hnum : (2 * (4095 * (6 * 4095)) : ℝ) ≤ (2 : ℝ) ^ (29 : ℤ) := by norm_num
            rw [show (2 : ℝ) * (4095 * (6 * (4095 * (2 : ℝ) ^ (973 : ℤ)))) =
                (2 * (4095 * (6 * 4095))) * (2 : ℝ) ^ (973 : ℤ) by ring]
            exact mul_le_mul_of_nonneg_right hnum hpos
          have h1002 : (2 : ℝ) ^ (29 : ℤ) * (2 : ℝ) ^ (973 : ℤ) = (2 : ℝ) ^ (1002 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          have hlt : (2 : ℝ) ^ (1002 : ℤ) < (2 : ℝ) ^ (1023 : ℤ) :=
            zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
          have h971 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          have h1024 : (2 : ℝ) ^ (1024 : ℤ) = 2 * (2 : ℝ) ^ (1023 : ℤ) := by
            rw [show (1024 : ℤ) = 1 + 1023 by norm_num, zpow_add₀ (by norm_num)]; norm_num
          have heq : (2 : ℝ) ^ (-53 : ℤ) * 2 * (4095 * (6 * (4095 * (2 : ℝ) ^ (1026 : ℤ)))) =
              2 * (4095 * (6 * (4095 * (2 : ℝ) ^ (973 : ℤ)))) := by
            rw [← hmul]; ring
          rw [heq, h1024]
          calc (2 : ℝ) * (4095 * (6 * (4095 * (2 : ℝ) ^ (973 : ℤ))))
              ≤ (2 : ℝ) ^ (29 : ℤ) * (2 : ℝ) ^ (973 : ℤ) := hscale
            _ = (2 : ℝ) ^ (1002 : ℤ) := h1002
            _ < (2 : ℝ) ^ (1023 : ℤ) := hlt
            _ = 2 * (2 : ℝ) ^ (1023 : ℤ) - (2 : ℝ) ^ (1023 : ℤ) := by ring
            _ ≤ 2 * (2 : ℝ) ^ (1023 : ℤ) - (2 : ℝ) ^ (971 : ℤ) := sub_le_sub_left h971 _

  rcases isFin_eq_finite hgh_f with ⟨ghv, hghv, hgh_eq⟩
  rcases isFin_eq_finite hgl_f with ⟨glv, hglv, hgl_eq⟩
  have hout1 : (sumExact M (.finite ghv hghv) (.finite glv hglv)).1 = .finite hv hhv := by
    rw [← hgh_eq, ← hgl_eq]; exact hout'
  have hgl_lt : |glv| < omegaMax := by simpa [hgl_eq, Float64Val.val] using hgl_lt_omega
  have hl_fin : (sumExact M (.finite ghv hghv) (.finite glv hglv)).2.IsFin :=
    (NSOrbit.rnd_04 M (.finite ghv hghv) (.finite glv hglv)).1.2.2
      ghv hghv glv hglv hv hhv rfl rfl hout1 hgl_lt
  rcases isFin_eq_finite hl_fin with ⟨lv, hlv, hl_eq⟩
  have hspec := (NSOrbit.rnd_04 M (.finite ghv hghv) (.finite glv hglv)).1.2.1
    hv hhv lv hlv (Prod.ext hout1 hl_eq)
  rcases hspec with ⟨_, _, _, _, h1, h2, _, hsum_exact, hl_bd⟩
  cases h1; cases h2
  refine ⟨lv, hlv, by rw [hgh_eq, hgl_eq, hl_eq], hl_bd, ?_⟩

  have hsumV_bound : ∑ k : Fin n, V k ≤ ((n : ℝ) + 3) * S + ∑ k : Fin n, s k * Qh k := by
    calc ∑ k : Fin n, V k
        = (∑ k : Fin n, S_pref k) + (∑ k : Fin n, 3 * Qh k) + (∑ k : Fin n, s k * Qh k) := by
          dsimp only [V]
          simp only [add_mul, Finset.sum_add_distrib]
          ring
      _ ≤ (∑ _ : Fin n, S) + 3 * S + (∑ k : Fin n, s k * Qh k) := by
          rw [← Finset.mul_sum]
          exact add_le_add (add_le_add (Finset.sum_le_sum fun k _ => hSp_le_S k) le_rfl) le_rfl
      _ = ((n : ℝ) + 3) * S + ∑ k : Fin n, s k * Qh k := by simp; ring
  have hsumVp_bound : (∑ k : Fin n, if 0 < k.val then V_pref k else 0) ≤
      ((n : ℝ) * ((n : ℝ) + 1) / 2 + 3 * (n : ℝ)) * S + (n : ℝ) * ∑ k : Fin n, s k * Qh k := by
    have hVp_each : ∀ k : Fin n, V_pref k ≤
        ((k.val : ℝ) + 1) * S + 3 * S + ∑ j : Fin n, s j * Qh j := by
      intro k
      have h1 : (∑ j : Fin n, if j ≤ k then S_pref j else 0) ≤
          (∑ j : Fin n, if j ≤ k then S else 0) :=
        Finset.sum_le_sum fun j _ => by split_ifs; exact hSp_le_S j; rfl
      have hcard : (∑ j : Fin n, if j ≤ k then S else 0) = ((k.val : ℝ) + 1) * S := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have : (Finset.univ.filter fun j : Fin n => j ≤ k).card = k.val + 1 := by
          have hbij : (Finset.univ.filter fun j : Fin n => j ≤ k) =
              (Finset.range (k.val + 1)).attach.image
                (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hj; exact ⟨j.val, Nat.lt_succ_of_le hj, by ext; rfl⟩
            · rintro ⟨m, hm, rfl⟩; exact Nat.le_of_lt_succ hm
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
        exact_mod_cast this
      have h2 : (∑ j : Fin n, if j ≤ k then (3 + s j) * Qh j else 0) ≤
          ∑ j : Fin n, (3 + s j) * Qh j :=
        Finset.sum_le_sum fun j _ => by
          split_ifs; exact le_rfl; exact mul_nonneg (by linarith [hs_nn j]) (hQh_nn j)
      have h3 : ∑ j : Fin n, (3 + s j) * Qh j = 3 * S + ∑ j : Fin n, s j * Qh j := by
        simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      have hsplit : V_pref k = (∑ j : Fin n, if j ≤ k then S_pref j else 0) +
          (∑ j : Fin n, if j ≤ k then (3 + s j) * Qh j else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [V]
      linarith
    have htri_sum : ∑ k : Fin n, ((k.val : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      have hnat : ∀ r : ℕ, 2 * ∑ k ∈ Finset.range r, (k + 1) = r * (r + 1) := by
        intro r
        induction r with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) + 1) n]
      have hreal : (2 : ℝ) * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) := by
        exact_mod_cast hnat n
      linarith
    calc (∑ k : Fin n, if 0 < k.val then V_pref k else 0)
        ≤ ∑ k : Fin n, (((k.val : ℝ) + 1) * S + 3 * S + ∑ j : Fin n, s j * Qh j) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact hVp_each k
          · exact add_nonneg (add_nonneg (mul_nonneg (by positivity) hS_nn) (by linarith))
              (Finset.sum_nonneg fun j _ => mul_nonneg (hs_nn j) (hQh_nn j))
      _ = (∑ k : Fin n, ((k.val : ℝ) + 1)) * S + 3 * (n : ℝ) * S +
            (n : ℝ) * ∑ j : Fin n, s j * Qh j := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = ((n : ℝ) * ((n : ℝ) + 1) / 2 + 3 * (n : ℝ)) * S + (n : ℝ) * ∑ j : Fin n, s j * Qh j := by
          rw [htri_sum]; ring
  have hprod_sum : ∑ k : Fin n, (6 + 4 * s k) * Qh k = 6 * S + 4 * ∑ k : Fin n, s k * Qh k := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hXn_real : (onePassXnNat n : ℝ) = 9 + 4 * (n : ℝ) + (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    unfold onePassXnNat
    have heven : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_div heven (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
    push_cast; ring
  have hW_le : (∑ k : Fin n, V k) +
      (∑ k : Fin n, if 0 < k.val then V_pref k else 0) +
      (∑ k : Fin n, (6 + 4 * s k) * Qh k)
      ≤ (onePassXnNat n : ℝ) * S + ((n : ℝ) + 5) * ∑ k : Fin n, s k * Qh k := by
    rw [hXn_real, hprod_sum]; linarith [hsumV_bound, hsumVp_bound]
  have hmain := hind.2.2.2
  have hrew : hv + lv = (onePassLoop M n ah al bh bl).1.val + (onePassLoop M n ah al bh bl).2.val := by
    rw [hgh_eq, hgl_eq]; exact hsum_exact
  rw [hrew]
  exact le_trans hmain (add_le_add
    (mul_le_mul_of_nonneg_left hW_le (by positivity [u_pos])) le_rfl)

end NSOrbit
