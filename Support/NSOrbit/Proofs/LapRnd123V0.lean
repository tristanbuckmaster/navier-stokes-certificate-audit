import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd141Aux
import NSOrbit.Proofs.LapRnd118A
import NSOrbit.Proofs.LapRnd118I
import NSOrbit.Proofs.LapRnd121Asm
import NSOrbit.Proofs.LapRnd121Float
import NSOrbit.Proofs.LapRnd121Entry
import NSOrbit.Proofs.LapRnd123Chain
import NSOrbit.Proofs.LapRnd123Asm
import NSOrbit.Proofs.LapRnd123Ent
import NSOrbit.Proofs.LapRnd123Total

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.OutsideFactsV2
open NSOrbit.LapRnd121Float (u_pos u_le mul_lo)
open NSOrbit.LapRnd118A (tw tw_le tw_nn tw_pos tw_add)
open NSOrbit.LapRnd121Hist (StateOK)
open NSOrbit.LapRnd121Entry (PlanOK)
open NSOrbit.LapRnd123Chain (rn_float val_isFloat)

namespace NSOrbit.LapRnd123V0

structure Ctx (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site : ℕ) : Prop where
  hO : OutsideFactsV5 M Lb
  hR : I.Require
  hNR : I.NoReport M Lb
  hER : I.ExponentsRight M
  hAcc : I.Accepted M Lb site
  hbits : I.bits = 90
  hlen : I.forms.length ≤ 2 ^ 20
  hn : I.n ≤ 2 ^ 21
  hdf : I.delta.IsFin
  hd0 : 0 ≤ I.delta.val
  hd1 : I.delta.val ≤ 1
  hpend : ∀ i < I.n,
    let pl := pendingExact (I.forms.map FrontPart.form) (I.e M) i
    if i < I.k then (I.pending1 M i).IsFin ∧ pl ≤ (I.pending1 M i).val
    else (I.pending M i).IsFin ∧ pl ≤ (I.pending M i).val

variable {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site : ℕ}

lemma Ctx.sizes (C : Ctx M Lb I site) : LapRnd123Total.Sizes I := by
  obtain ⟨h1, h2, -, h4, -, -, h7, -, h9, -⟩ := C.hR
  exact ⟨h1, h2, h4, h7, h9, C.hn⟩

lemma Ctx.k1 (C : Ctx M Lb I site) : 1 ≤ I.k := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := C.hR
  exact h8

lemma Ctx.kn (C : Ctx M Lb I site) : I.k ≤ I.n := C.sizes.kn

lemma Ctx.rows (C : Ctx M Lb I site) : 0 < I.rowsPivot ∧ 0 < I.rowsX := by
  obtain ⟨-, h2, -, -, h5, h6, -⟩ := C.hR
  exact ⟨lt_of_lt_of_le h2 h5, h6⟩

lemma Ctx.parts (C : Ctx M Lb I site) : PartsOK I.cx I.n (I.forms.map FrontPart.form) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := C.hR
  exact h

lemma Ctx.plan (C : Ctx M Lb I site) : PlanOK I.plan I.cx := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hm, ht, -⟩ := C.hR
  obtain ⟨k, b, c⟩ := LapRnd118I.plan_ok _ _ _ hm
  exact ⟨ht, k, c, by rw [b, C.hbits]⟩

lemma np_pos (cx : Bool) : (1 : ℝ) ≤ (nParts cx : ℝ) ∧ (nParts cx : ℝ) ≤ 2 := by
  cases cx <;> simp [nParts]

lemma pendingExact_nonneg (C : Ctx M Lb I site) (e : ℕ → ℤ) (i : ℕ) :
    0 ≤ pendingExact (I.forms.map FrontPart.form) e i := by
  unfold pendingExact
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  have h := C.parts p hp
  obtain ⟨S, -, rfl⟩ := List.mem_map.mp hp
  refine Finset.sum_nonneg fun r hr => ?_
  split_ifs
  · refine mul_nonneg ?_ (by positivity)
    obtain ⟨x, hx, e1, hx0⟩ := h.2.2.2.2 r (Finset.mem_range.mp hr)
    change 0 ≤ (S.sur r).val
    rw [e1]; exact hx0
  · exact le_refl _

lemma shift_spec (C : Ctx M Lb I site) (i : ℕ) (hi : i < I.n) (hik : i < I.k) :
    (I.shift M i).IsFin ∧
      pendingExact (I.forms.map FrontPart.form) (I.e M) i ≤ (I.shift M i).val ∧
      0 ≤ (I.shift M i).val := by
  have h := C.hpend i hi
  dsimp only at h
  rw [if_pos hik] at h
  obtain ⟨hf, hle⟩ := h
  have hlt : |(I.pending1 M i).val + I.delta.val| < omegaMax + tw 970 := by
    have h1 := LapRnd118A.abs_val_le_omega hf
    have h2 : |I.delta.val| ≤ 1 := by rw [abs_of_nonneg C.hd0]; exact C.hd1
    have h3 : (1 : ℝ) < tw 970 := by
      unfold tw; exact one_lt_zpow₀ (by norm_num) (by norm_num)
    have h4 := abs_add_le (I.pending1 M i).val I.delta.val
    linarith
  obtain ⟨sf, sv⟩ := LapRnd118A.add_fin M hf C.hdf hlt
  have hmono : (I.pending1 M i).val ≤ (I.shift M i).val := by
    have hx := val_isFloat hf
    change _ ≤ (M.add_rn (I.pending1 M i) I.delta).val
    rw [sv]
    set a := (I.pending1 M i).val with ha
    have h := M.rn_nearest (a + I.delta.val) a hx.1
    have h' := (abs_le.mp h).1
    have h0 := C.hd0
    rcases abs_cases (a - (a + I.delta.val)) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at h'; linarith
    · rw [e] at h'; linarith
  have h0 := pendingExact_nonneg C (I.e M) i
  exact ⟨sf, le_trans hle hmono, le_trans h0 (le_trans hle hmono)⟩

noncomputable def sub (M : ArithModel) (I : PackedInput) (i : ℕ) : Float64Val :=
  if i < I.k then I.shift M i else I.pending M i

lemma sub_spec (C : Ctx M Lb I site) (i : ℕ) (hi : i < I.n) :
    (sub M I i).IsFin ∧ pendingExact (I.forms.map FrontPart.form) (I.e M) i ≤ (sub M I i).val ∧
      0 ≤ (sub M I i).val := by
  unfold sub
  by_cases hik : i < I.k
  · rw [if_pos hik]; exact shift_spec C i hi hik
  · rw [if_neg hik]
    have h := C.hpend i hi
    dsimp only at h
    rw [if_neg hik] at h
    exact ⟨h.1, h.2, le_trans (pendingExact_nonneg C (I.e M) i) h.2⟩

lemma add_ru_any (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) {k : ℤ}
    (h1 : -1074 ≤ k) (h2 : k ≤ 970) (h : |a.val + b.val| ≤ tw k) :
    (M.add_ru a b).IsFin ∧ |(M.add_ru a b).val| ≤ tw k := by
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
  change |av + bv| ≤ tw k at h
  have hab := abs_le.mp h
  have hge : av + bv ≤ M.ru (av + bv) := M.ru_ge _
  have hle : M.ru (av + bv) ≤ tw k := M.ru_least _ _ (LapRnd123Asm.isF64_tw h1 h2).1 hab.2
  have habs : |M.ru (av + bv)| ≤ tw k := abs_le.mpr ⟨le_trans hab.1 hge, hle⟩
  have hin : |M.ru (av + bv)| ≤ omegaMax := le_trans habs (LapRnd123Asm.tw_le_omega h2)
  have e : M.add_ru (.finite av hav) (.finite bv hbv) =
      .finite (M.ru (av + bv)) ⟨M.ru_mem _, hin⟩ := by
    rw [M.add_ru_eq]
    change roundRUVal M.ru M.ru_mem (av + bv) = _
    unfold roundRUVal
    rw [dif_pos hin]
  rw [e]
  exact ⟨trivial, habs⟩

lemma neg_val (x : Float64Val) : x.neg.val = -x.val := by
  cases x <;> simp [Float64Val.neg, Float64Val.val]

lemma mul_neg_one (M : ArithModel) {v : Float64Val} (hv : v.IsFin) :
    (M.mul_rn minusOne v).IsFin ∧ (M.mul_rn minusOne v).val = -v.val := by
  have hnv : v.neg.IsFin := (LapRnd121Asm.neg_isFin v).mpr hv
  have hF : IsFloat64 (-v.val) := by rw [← neg_val]; exact val_isFloat hnv
  obtain ⟨vv, hvv, rfl⟩ : ∃ x hx, v = .finite x hx := by
    cases v with
    | finite x hx => exact ⟨x, hx, rfl⟩
    | posInf => exact hv.elim
    | negInf => exact hv.elim
    | nan => exact hv.elim
  change IsFloat64 (-vv) at hF
  have e : M.mul_rn minusOne (.finite vv hvv) = roundRNVal M.rn M.rn_mem ((-1) * vv) := by
    rw [M.mul_rn_eq]; rfl
  have hlt : |(-1) * vv| < omegaMax + tw 970 := by
    rw [neg_one_mul]
    have := hF.2
    have := tw_pos 970
    linarith
  obtain ⟨h, hr⟩ := LapRnd118A.round_fin M hlt
  rw [e, hr]
  refine ⟨trivial, ?_⟩
  change M.rn ((-1) * vv) = -vv
  rw [neg_one_mul, rn_float M hF]

lemma diag_fin {M : ArithModel} {Lb : ArithLibsV5} (hO : OutsideFactsV5 M Lb)
    (p : Float64Val × Float64Val) (v : Float64Val) (h1 : p.1.IsFin) (h2 : p.2.IsFin)
    (b1 : |p.1.val| ≤ tw 719) (b2 : |p.2.val| ≤ tw 719) (hv : v.IsFin) :
    (diagAdd M Lb p v minusOne).1.IsFin ∧ (diagAdd M Lb p v minusOne).2.IsFin ∧
      |(diagAdd M Lb p v minusOne).2.val| ≤ u * |(diagAdd M Lb p v minusOne).1.val| ∧
      |(diagAdd M Lb p v minusOne).1.val + (diagAdd M Lb p v minusOne).2.val| ≤
        omegaMax + tw 920 := by
  obtain ⟨xf, xv⟩ := mul_neg_one M hv
  have vo := LapRnd118A.abs_val_le_omega hv
  have t719 : tw 719 + tw 719 = tw 720 := by
    have h := LapRnd118A.tw_double 719
    norm_num at h
    linarith
  have t9 : tw 720 < tw 970 := by unfold tw; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have t90 : tw 719 ≤ tw 969 := tw_le (by norm_num)
  have t9a : tw 719 < tw 970 := lt_of_le_of_lt (tw_le (show (719:ℤ) ≤ 720 by norm_num)) t9
  have s1 : |p.1.val + (M.mul_rn minusOne v).val| < omegaMax + tw 970 := by
    rw [xv]
    have := abs_add_le p.1.val (-v.val)
    rw [abs_neg] at this
    linarith
  obtain ⟨e1, e2, -, esum, -, elo, elea, -⟩ :=
    LapRnd118A.sumExact_big M h1 xf s1 (Or.inr (Or.inl (le_trans b1 t90)))
  set se := sumExact M p.1 (M.mul_rn minusOne v) with hse
  have se2b : |se.2.val| ≤ tw 719 := le_trans elea b1
  have hrd : (Lb.add_rd p.2 se.2).IsFin ∧ |(Lb.add_rd p.2 se.2).val| ≤ tw 720 := by
    rw [hO.out1_card.2.1]
    unfold OutsideFactsV2.addRD
    have n1 : p.2.neg.IsFin := (LapRnd121Asm.neg_isFin _).mpr h2
    have n2 : se.2.neg.IsFin := (LapRnd121Asm.neg_isFin _).mpr e2
    have hs : |p.2.neg.val + se.2.neg.val| ≤ tw 720 := by
      rw [neg_val, neg_val]
      have := abs_add_le (-p.2.val) (-se.2.val)
      rw [abs_neg, abs_neg] at this
      linarith
    obtain ⟨a, b⟩ := add_ru_any M n1 n2 (by norm_num) (by norm_num) hs
    refine ⟨(LapRnd121Asm.neg_isFin _).mpr a, ?_⟩
    rw [neg_val, abs_neg]
    exact b
  have se1o := LapRnd118A.abs_val_le_omega e1
  have s2 : |se.1.val + (Lb.add_rd p.2 se.2).val| < omegaMax + tw 970 := by
    have := abs_add_le se.1.val (Lb.add_rd p.2 se.2).val
    linarith [hrd.2]
  obtain ⟨f1, f2, -, fsum, -, flo, -, -⟩ :=
    LapRnd118A.sumExact_big M e1 hrd.1 s2
      (Or.inl (le_trans hrd.2 (tw_le (show (720:ℤ) ≤ 1000 by norm_num))))
  have eq : diagAdd M Lb p v minusOne = sumExact M se.1 (Lb.add_rd p.2 se.2) := rfl
  rw [eq]
  refine ⟨f1, f2, flo, ?_⟩
  rw [fsum]
  have := abs_add_le se.1.val (Lb.add_rd p.2 se.2).val
  have t2 : tw 720 ≤ tw 920 := tw_le (by norm_num)
  linarith [hrd.2]

noncomputable def pre (M : ArithModel) (I : PackedInput) (i j c : ℕ) : Float64Val × Float64Val :=
  if j < I.k then
    let p := (assembleEntry M I.cx (I.forms.map FrontPart.form) (I.e1 M) i j).1 c
    if i < I.k then p else (scalePow2 M (-I.e2 i) p.1, scalePow2 M (-I.e2 i) p.2)
  else (assembleEntry M I.cx (I.forms.map FrontPart.form) (I.e M) i j).1 c

lemma V0_entry (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (i j c : ℕ) (hji : j ≤ i)
    (hi : i < I.n) :
    (I.V0 M Lb).entry i j c =
      if i = j ∧ c = 0 then diagAdd M Lb (pre M I i j c) (sub M I i) minusOne else pre M I i j c := by
  unfold PackedInput.V0 PairMat.entry pre sub
  dsimp only [scaleMat, diagAddMat, assembled]
  by_cases hj : j < I.k
  · simp only [if_pos hj]
    by_cases hik : i < I.k
    · have ns : ¬ (I.k ≤ i ∧ i < I.n ∧ j < I.k) := by omega
      simp only [if_neg ns, if_pos hik]
      by_cases h : i = j ∧ c = 0
      · rw [if_pos (show i = j ∧ c = 0 ∧ i < I.k from ⟨h.1, h.2, hik⟩),
          if_pos (show i = j ∧ c = 0 ∧ i < I.k from ⟨h.1, h.2, hik⟩), if_pos h]
      · rw [if_neg (show ¬ (i = j ∧ c = 0 ∧ i < I.k) from fun k => h ⟨k.1, k.2.1⟩),
          if_neg (show ¬ (i = j ∧ c = 0 ∧ i < I.k) from fun k => h ⟨k.1, k.2.1⟩), if_neg h]
    · have s : I.k ≤ i ∧ i < I.n ∧ j < I.k := ⟨by omega, hi, hj⟩
      have nd : ¬ (i = j ∧ c = 0 ∧ i < I.k) := fun k => hik k.2.2
      have ne : ¬ (i = j ∧ c = 0) := fun k => hik (by omega)
      simp only [if_pos s, if_neg hik, if_neg nd, if_neg ne]
  · simp only [if_neg hj]
    have hik : ¬ i < I.k := by omega
    simp only [if_neg hik]
    by_cases h : i = j ∧ c = 0
    · have h' : i = j ∧ c = 0 ∧ I.k ≤ i ∧ i < I.n := ⟨h.1, h.2, by omega, hi⟩
      rw [if_pos h', if_pos h', if_pos h]
    · have h' : ¬ (i = j ∧ c = 0 ∧ I.k ≤ i ∧ i < I.n) := fun k => h ⟨k.1, k.2.1⟩
      rw [if_neg h', if_neg h', if_neg h]

lemma exps (C : Ctx M Lb I site) (e : ℕ → ℤ) (i j : ℕ)
    (he : (j < I.k ∧ e = I.e1 M) ∨ (I.k ≤ j ∧ e = I.e M)) :
    ∀ S ∈ I.forms, ∀ r s, s ≤ r → r < S.m → S.place r = i → S.place s = j →
      (∃ c < nParts I.cx, S.N r s c ≠ 0) → -700 ≤ S.exponent e r s ∧ S.exponent e r s ≤ 600 := by
  intro S hS r s hsr hr _ hs hex
  have h := C.hER S hS r s hsr hr hex
  dsimp only at h
  rw [hs] at h
  rcases he with ⟨hj, rfl⟩ | ⟨hj, rfl⟩
  · rwa [if_pos hj] at h
  · rwa [if_neg (by omega)] at h

lemma exact_scale (M : ArithModel) (I : PackedInput) (i j : ℕ) (hj : j < I.k) :
    assembledExact I.cx (I.forms.map FrontPart.form) (I.e M) i j =
      assembledExact I.cx (I.forms.map FrontPart.form) (I.e1 M) i j *
        (((2 : ℝ) ^ (-I.e2 i) : ℝ) : ℂ) := by
  have e2j : I.e2 j = 0 := by unfold PackedInput.e2; rw [if_pos hj]
  have ej : I.e M j = I.e1 M j := by unfold PackedInput.e; rw [e2j, add_zero]
  have ei : I.e M i = I.e1 M i + I.e2 i := rfl
  unfold assembledExact
  rw [← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rw [ej, ei]
    have k : ((2 : ℝ) ^ (p.expo r - (I.e1 M i + I.e2 i))) =
        (2 : ℝ) ^ (p.expo r - I.e1 M i) * (2 : ℝ) ^ (-I.e2 i) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    rw [k]; push_cast; ring
  · rw [zero_mul]

structure PreOK (M : ArithModel) (I : PackedInput) (i j : ℕ) : Prop where
  words : ∀ c < nParts I.cx, (pre M I i j c).1.IsFin ∧ (pre M I i j c).2.IsFin ∧
    |(pre M I i j c).1.val| ≤ tw 719 ∧ |(pre M I i j c).2.val| ≤ tw 719 ∧
    |(pre M I i j c).2.val| ≤ u * |(pre M I i j c).1.val| + (2 : ℝ) ^ (-1000 : ℤ)
  err : ‖entryValue I.cx (pre M I i j) -
      assembledExact I.cx (I.forms.map FrontPart.form) (I.e M) i j‖ ≤
    30 * (nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2 + u ^ 2
  size : ∑ c ∈ Finset.range (nParts I.cx), |(pre M I i j c).1.val + (pre M I i j c).2.val| ≤
    9 * (nParts I.cx : ℝ)
  imag : i = j → I.cx = true → (pre M I i j 1).1.val = 0 ∧ (pre M I i j 1).2.val = 0

lemma amax_bound (C : Ctx M Lb I site) (i : ℕ) (hi : i < I.n) :
    (I.amax M i).IsFin → (I.amax M i).val ≤ 8 * (nParts I.cx : ℝ) := by
  intro hf
  have h := (C.hNR.2.2.2.2 i hi).2
  have h8 : IsFloat64 (8 * (nParts I.cx : ℝ)) := by
    have e : (8 * (nParts I.cx : ℝ)) = ((8 * nParts I.cx : ℤ) : ℝ) * (2 : ℝ) ^ (0 : ℤ) := by
      push_cast; simp
    rw [e]
    exact isFloat64_dyadic _ 0 (by cases I.cx <;> simp [nParts]) (by norm_num) (by norm_num)
  have e : f64 (8 * (nParts I.cx : ℝ)) = .finite _ h8 := dif_pos h8
  rw [e] at h
  obtain ⟨x, hx, ex⟩ : ∃ v hv, I.amax M i = .finite v hv := by
    revert hf
    cases I.amax M i with
    | finite v hv => exact fun _ => ⟨v, hv, rfl⟩
    | posInf => exact fun h => h.elim
    | negInf => exact fun h => h.elim
    | nan => exact fun h => h.elim
  rw [ex] at h ⊢
  exact h

lemma norms_fin (C : Ctx M Lb I site) (e : ℕ → ℤ) (i j : ℕ) (hji : j ≤ i)
    (he : (j < I.k ∧ e = I.e1 M) ∨ (I.k ≤ j ∧ e = I.e M)) :
    ∀ v ∈ (assembleEntry M I.cx (I.forms.map FrontPart.form) e i j).2, v.IsFin ∧ 0 ≤ v.val :=
  (LapRnd123Ent.entry_spec M I.cx I.forms e I.n i j C.parts C.hlen hji (exps C e i j he)).1

lemma norms_direct (C : Ctx M Lb I site) (e : ℕ → ℤ) (i j : ℕ) (hji : j ≤ i) (hi : i < I.n)
    (he : (i < I.k ∧ j < I.k ∧ e = I.e1 M) ∨ (I.k ≤ j ∧ e = I.e M)) :
    ∀ v ∈ (assembleEntry M I.cx (I.forms.map FrontPart.form) e i j).2,
      v.val ≤ 8 * (nParts I.cx : ℝ) := by
  intro v hv
  set parts := I.forms.map FrontPart.form with hparts
  have z0 : float64Zero.IsFin := trivial
  have z1 : (0 : ℝ) ≤ float64Zero.val := le_refl (0 : ℝ)
  have A := LapRnd123Ent.amax_spec M I.cx parts (I.e1 M) 0 I.k i
    (fun j' hj' _ h => norms_fin C (I.e1 M) i j' hj' (Or.inl ⟨h, rfl⟩)) float64Zero z0 z1
  have B := LapRnd123Ent.amax_spec M I.cx parts (I.e M) I.k I.n i
    (fun j' hj' h _ => norms_fin C (I.e M) i j' hj' (Or.inr ⟨h, rfl⟩)) float64Zero z0 z1
  rcases he with ⟨hik, hj, rfl⟩ | ⟨hj, rfl⟩
  · have ea : I.amax M i = assembleMax M I.cx parts (I.e1 M) 0 I.k i float64Zero := by
      unfold PackedInput.amax; simp only [if_pos hik, hparts]
    have hf : (I.amax M i).IsFin := by rw [ea]; exact A.1
    refine le_trans (A.2.2 j hji (Nat.zero_le _) hj v hv) ?_
    rw [← ea]
    exact amax_bound C i hi hf
  · have hik : ¬ i < I.k := by omega
    have k0 : 0 < I.k := C.k1
    have hNRs := (C.hNR.1 i 0 ⟨by omega, hi, k0⟩) 0 (by unfold nParts; split_ifs <;> omega)
    have hE1 : -900 ≤ -I.e2 i := hNRs.1.1
    have hE2 : -I.e2 i ≤ 900 := hNRs.1.2.1
    have e2n : 0 ≤ I.e2 i := by
      unfold PackedInput.e2; rw [if_neg hik]; exact le_max_right _ _
    set a := assembleMax M I.cx parts (I.e1 M) 0 I.k i float64Zero with ha
    have hp : exactPow2 (-I.e2 i) = f64 ((2 : ℝ) ^ (-I.e2 i)) := by
      unfold exactPow2
      rw [if_neg (by omega), if_pos (by omega)]
    have hpF : IsFloat64 ((2 : ℝ) ^ (-I.e2 i)) :=
      RoundingBallsAux.isFloat64_zpow _ (by omega) (by omega)
    have hpv : f64 ((2 : ℝ) ^ (-I.e2 i)) = .finite _ hpF := dif_pos hpF
    have hple : (2 : ℝ) ^ (-I.e2 i) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have af : a.IsFin := A.1
    have a0 : 0 ≤ a.val := le_trans z1 A.2.1
    have prodf : (M.mul_rn a (exactPow2 (-I.e2 i))).IsFin ∧
        0 ≤ (M.mul_rn a (exactPow2 (-I.e2 i))).val := by
      rw [hp, hpv]
      have ao := LapRnd118A.abs_val_le_omega af
      obtain ⟨av, hav, eav⟩ : ∃ v hv, a = .finite v hv := by
        revert af
        cases a with
        | finite v hv => exact fun _ => ⟨v, hv, rfl⟩
        | posInf => exact fun h => h.elim
        | negInf => exact fun h => h.elim
        | nan => exact fun h => h.elim
      rw [eav] at ao a0 ⊢
      change |av| ≤ omegaMax at ao
      change 0 ≤ av at a0
      have em : M.mul_rn (.finite av hav) (.finite _ hpF) =
          roundRNVal M.rn M.rn_mem (av * (2 : ℝ) ^ (-I.e2 i)) := by rw [M.mul_rn_eq]; rfl
      have h0 : 0 ≤ av * (2 : ℝ) ^ (-I.e2 i) := mul_nonneg a0 (by positivity)
      have h1 : av * (2 : ℝ) ^ (-I.e2 i) ≤ omegaMax := by
        refine le_trans (mul_le_of_le_one_right a0 hple) ?_
        rwa [abs_of_nonneg a0] at ao
      have hlt : |av * (2 : ℝ) ^ (-I.e2 i)| < omegaMax + tw 970 := by
        rw [abs_of_nonneg h0]
        have := tw_pos 970
        linarith
      obtain ⟨h, hr⟩ := LapRnd118A.round_fin M hlt
      rw [em, hr]
      refine ⟨trivial, ?_⟩
      change 0 ≤ M.rn (av * (2 : ℝ) ^ (-I.e2 i))
      have h := M.rn_nearest (av * (2 : ℝ) ^ (-I.e2 i)) 0 (by
        have := (isFloat64_dyadic 0 0 (by norm_num) (by norm_num) (by norm_num)).1
        simpa using this)
      rw [zero_sub, abs_neg, abs_of_nonneg h0] at h
      have := (abs_le.mp h).1
      linarith
    set b := assembleMax M I.cx parts (I.e M) I.k I.n i float64Zero with hb
    have rf := LapRnd123Ent.raise_fold [b] (fun w hw => by
      rw [List.mem_singleton] at hw
      subst hw
      exact ⟨B.1, le_trans z1 B.2.1⟩) (M.mul_rn a (exactPow2 (-I.e2 i))) prodf.1 prodf.2
    have ea : I.amax M i = raiseMax (M.mul_rn a (exactPow2 (-I.e2 i))) b := by
      unfold PackedInput.amax; simp only [if_neg hik, hparts, ha, hb]
    have hf : (I.amax M i).IsFin := by rw [ea]; exact rf.1
    have hjn : j < I.n := lt_of_le_of_lt hji hi
    refine le_trans (B.2.2 j hji hj hjn v hv) ?_
    refine le_trans (rf.2.2 b (List.mem_singleton_self _)) ?_
    change (raiseMax _ b).val ≤ _
    rw [← ea]
    exact amax_bound C i hi hf

lemma norms_scaled (C : Ctx M Lb I site) (i j : ℕ) (hj : j < I.k) (hik : I.k ≤ i) (hi : i < I.n) :
    ∃ A : ℝ, 0 ≤ A ∧ A * (2 : ℝ) ^ (-I.e2 i) ≤ 17 / 2 * (nParts I.cx : ℝ) ∧
      ∀ v ∈ (assembleEntry M I.cx (I.forms.map FrontPart.form) (I.e1 M) i j).2, v.val ≤ A := by
  have hji : j ≤ i := by omega
  set parts := I.forms.map FrontPart.form with hparts
  have z0 : float64Zero.IsFin := trivial
  have z1 : (0 : ℝ) ≤ float64Zero.val := le_refl (0 : ℝ)
  have A := LapRnd123Ent.amax_spec M I.cx parts (I.e1 M) 0 I.k i
    (fun j' hj' _ h => norms_fin C (I.e1 M) i j' hj' (Or.inl ⟨h, rfl⟩)) float64Zero z0 z1
  have B := LapRnd123Ent.amax_spec M I.cx parts (I.e M) I.k I.n i
    (fun j' hj' h _ => norms_fin C (I.e M) i j' hj' (Or.inr ⟨h, rfl⟩)) float64Zero z0 z1
  set a := assembleMax M I.cx parts (I.e1 M) 0 I.k i float64Zero with ha
  have af : a.IsFin := A.1
  have a0 : 0 ≤ a.val := le_trans z1 A.2.1
  have hik' : ¬ i < I.k := by omega
  have hNRs := (C.hNR.1 i 0 ⟨hik, hi, C.k1⟩) 0 (by unfold nParts; split_ifs <;> omega)
  have hE1 : -900 ≤ -I.e2 i := hNRs.1.1
  have hE2 : -I.e2 i ≤ 900 := hNRs.1.2.1
  have e2n : 0 ≤ I.e2 i := by
    unfold PackedInput.e2; rw [if_neg hik']; exact le_max_right _ _
  have hpF : IsFloat64 ((2 : ℝ) ^ (-I.e2 i)) :=
    RoundingBallsAux.isFloat64_zpow _ (by omega) (by omega)
  have hp : exactPow2 (-I.e2 i) = .finite _ hpF := by
    unfold exactPow2
    rw [if_neg (by omega), if_pos (by omega)]
    exact dif_pos hpF
  have hple : (2 : ℝ) ^ (-I.e2 i) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hpp : (0 : ℝ) < (2 : ℝ) ^ (-I.e2 i) := by positivity
  have pf : (M.mul_rn a (exactPow2 (-I.e2 i))).IsFin := by
    rw [hp]
    have ao := LapRnd118A.abs_val_le_omega af
    obtain ⟨av, hav, eav⟩ : ∃ v hv, a = .finite v hv := by
      revert af
      cases a with
      | finite v hv => exact fun _ => ⟨v, hv, rfl⟩
      | posInf => exact fun h => h.elim
      | negInf => exact fun h => h.elim
      | nan => exact fun h => h.elim
    rw [eav] at ao a0 ⊢
    change |av| ≤ omegaMax at ao
    change 0 ≤ av at a0
    have em : M.mul_rn (.finite av hav) (.finite _ hpF) =
        roundRNVal M.rn M.rn_mem (av * (2 : ℝ) ^ (-I.e2 i)) := by rw [M.mul_rn_eq]; rfl
    have h0 : 0 ≤ av * (2 : ℝ) ^ (-I.e2 i) := mul_nonneg a0 (by positivity)
    have h1 : av * (2 : ℝ) ^ (-I.e2 i) ≤ omegaMax := by
      refine le_trans (mul_le_of_le_one_right a0 hple) ?_
      rwa [abs_of_nonneg a0] at ao
    have hlt : |av * (2 : ℝ) ^ (-I.e2 i)| < omegaMax + tw 970 := by
      rw [abs_of_nonneg h0]
      have := tw_pos 970
      linarith
    obtain ⟨h, hr⟩ := LapRnd118A.round_fin M hlt
    rw [em, hr]
    trivial
  have p0 : NSOrbit.Rnd141Aux.NonNegOrInf (exactPow2 (-I.e2 i)) :=
    Rnd141Aux.nonNegOrInf_exactPow2 _
  have lo := (mul_lo M (Rnd141Aux.nonNegOrInf_of_fin_nonneg af a0) p0 pf)
  have prod0 := lo.2.2.2.1
  have low := lo.2.2.2.2
  have pv : (exactPow2 (-I.e2 i)).val = (2 : ℝ) ^ (-I.e2 i) := by rw [hp]; rfl
  rw [pv] at low
  set b := assembleMax M I.cx parts (I.e M) I.k I.n i float64Zero with hb
  have rf := LapRnd123Ent.raise_fold [b] (fun w hw => by
    rw [List.mem_singleton] at hw
    subst hw
    exact ⟨B.1, le_trans z1 B.2.1⟩) (M.mul_rn a (exactPow2 (-I.e2 i))) pf prod0
  have ea : I.amax M i = raiseMax (M.mul_rn a (exactPow2 (-I.e2 i))) b := by
    unfold PackedInput.amax; simp only [if_neg hik', hparts, ha, hb]
  have hf : (I.amax M i).IsFin := by rw [ea]; exact rf.1
  have h8 := amax_bound C i hi hf
  have le1 : (M.mul_rn a (exactPow2 (-I.e2 i))).val ≤ 8 * (nParts I.cx : ℝ) := by
    refine le_trans rf.2.1 ?_
    change (raiseMax _ b).val ≤ _
    rw [← ea]; exact h8
  refine ⟨a.val, a0, ?_, fun v hv => A.2.2 j hji (Nat.zero_le _) hj v hv⟩
  have np := np_pos I.cx
  have t : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 100 := by
    have h1 : (2 : ℝ) ^ (-1075 : ℤ) ≤ (2 : ℝ) ^ (-7 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans h1 (by norm_num)
  have hu := u_le
  have x0 : 0 ≤ a.val * (2 : ℝ) ^ (-I.e2 i) := mul_nonneg a0 hpp.le
  have k : (1 - u) * (a.val * (2 : ℝ) ^ (-I.e2 i)) ≤ 8 * (nParts I.cx : ℝ) + 1 / 100 := by
    linarith
  have k2 : (99 / 100 : ℝ) * (a.val * (2 : ℝ) ^ (-I.e2 i)) ≤
      (1 - u) * (a.val * (2 : ℝ) ^ (-I.e2 i)) :=
    mul_le_mul_of_nonneg_right (by linarith) x0
  linarith [np.1]

lemma two_u : u ≤ 1 / 1000000 := by
  have := u_le
  linarith

lemma tiny_le_u2 {k : ℤ} (h : k ≤ -106) : (2 : ℝ) ^ k ≤ u ^ 2 := by
  have e : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by
    unfold u; norm_num
  rw [e]
  exact zpow_le_zpow_right₀ (by norm_num) h

lemma pre_direct (C : Ctx M Lb I site) (e : ℕ → ℤ) (i j : ℕ) (hji : j ≤ i) (hi : i < I.n)
    (he : (i < I.k ∧ j < I.k ∧ e = I.e1 M) ∨ (I.k ≤ j ∧ e = I.e M))
    (hpre : ∀ c, pre M I i j c =
      (assembleEntry M I.cx (I.forms.map FrontPart.form) e i j).1 c)
    (hex : assembledExact I.cx (I.forms.map FrontPart.form) e i j =
      assembledExact I.cx (I.forms.map FrontPart.form) (I.e M) i j) : PreOK M I i j := by
  have he' : (j < I.k ∧ e = I.e1 M) ∨ (I.k ≤ j ∧ e = I.e M) := by
    rcases he with ⟨_, h, h'⟩ | h
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr h
  have E := LapRnd123Ent.entry_spec M I.cx I.forms e I.n i j C.parts C.hlen hji (exps C e i j he')
  obtain ⟨-, hw, himag, -, -, hA⟩ := E
  have np := np_pos I.cx
  obtain ⟨err, size⟩ := hA (8 * (nParts I.cx : ℝ)) (by linarith [np.1])
    (norms_direct C e i j hji hi he)
  have hN : (I.forms.length : ℝ) ≤ 2 ^ 20 := by exact_mod_cast C.hlen
  have hN0 : (0 : ℝ) ≤ (I.forms.length : ℝ) := by positivity
  have hu := two_u
  have hu0 := u_pos
  have epre : pre M I i j = (assembleEntry M I.cx (I.forms.map FrontPart.form) e i j).1 :=
    funext hpre
  refine ⟨fun c hc => ?_, ?_, ?_, fun h1 h2 => ?_⟩
  · rw [hpre]
    obtain ⟨a, b, c', d⟩ := hw c hc
    have d1 : |((assembleEntry M I.cx (I.forms.map FrontPart.form) e i j).1 c).1.val| ≤ tw 719 := by
      refine le_trans d ?_
      have h20 : (I.forms.length : ℝ) ≤ tw 20 := by
        unfold tw; exact le_trans hN (le_of_eq (by norm_num))
      refine le_trans (mul_le_mul_of_nonneg_right h20 (tw_nn _)) ?_
      rw [← tw_add]
      exact tw_le (by norm_num)
    have d2 : |((assembleEntry M I.cx (I.forms.map FrontPart.form) e i j).1 c).2.val| ≤
        |((assembleEntry M I.cx (I.forms.map FrontPart.form) e i j).1 c).1.val| :=
      le_trans c' (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
    exact ⟨a, b, d1, le_trans d2 d1, le_trans c' (le_add_of_nonneg_right (by positivity))⟩
  · rw [epre, ← hex]
    refine le_trans err ?_
    have k : (I.forms.length : ℝ) * (3 * u ^ 2 * (1 + 2 * u) * (8 * (nParts I.cx : ℝ))) ≤
        30 * (nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2 := by
      have h0 : 0 ≤ (nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2 := by
        have := np.1
        positivity
      have e1 : (I.forms.length : ℝ) * (3 * u ^ 2 * (1 + 2 * u) * (8 * (nParts I.cx : ℝ))) =
          (24 * (1 + 2 * u)) * ((nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2) := by ring
      have e2 : 30 * (nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2 =
          30 * ((nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith) h0
    exact le_trans k (le_add_of_nonneg_right (sq_nonneg u))
  · rw [epre]
    refine le_trans size ?_
    have h0 : (0 : ℝ) ≤ 8 * (nParts I.cx : ℝ) := by linarith [np.1]
    refine le_trans (mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 9 / 8 by linarith) h0) ?_
    linarith
  · rw [hpre]
    exact himag h1 h2

lemma pre_scaled (C : Ctx M Lb I site) (i j : ℕ) (hj : j < I.k) (hik : I.k ≤ i) (hi : i < I.n) :
    PreOK M I i j := by
  have hji : j ≤ i := by omega
  have hik' : ¬ i < I.k := by omega
  have E := LapRnd123Ent.entry_spec M I.cx I.forms (I.e1 M) I.n i j C.parts C.hlen hji
    (exps C (I.e1 M) i j (Or.inl ⟨hj, rfl⟩))
  obtain ⟨-, hw, -, -, -, hA⟩ := E
  obtain ⟨A, A0, Ab, hAv⟩ := norms_scaled C i j hj hik hi
  obtain ⟨err, size⟩ := hA A A0 hAv
  have np := np_pos I.cx
  have hN : (I.forms.length : ℝ) ≤ 2 ^ 20 := by exact_mod_cast C.hlen
  have hN0 : (0 : ℝ) ≤ (I.forms.length : ℝ) := by positivity
  have hu := two_u
  have hu0 := u_pos
  have e2n : 0 ≤ I.e2 i := by
    unfold PackedInput.e2; rw [if_neg hik']; exact le_max_right _ _
  set E2 : ℤ := -I.e2 i with hE2
  have hE20 : E2 ≤ 0 := by omega
  set g : ℝ := (2 : ℝ) ^ E2 with hg
  have g0 : 0 < g := by positivity
  have g1 : g ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hE20
  set a1 := (assembleEntry M I.cx (I.forms.map FrontPart.form) (I.e1 M) i j).1 with ha1
  have hpre : ∀ c, pre M I i j c = (scalePow2 M E2 (a1 c).1, scalePow2 M E2 (a1 c).2) := by
    intro c
    unfold pre
    simp only [if_pos hj, if_neg hik', ← ha1, hE2]
  set t : ℝ := (2 : ℝ) ^ (-1075 : ℤ) with ht
  have t0 : 0 < t := by positivity
  have words : ∀ c < nParts I.cx, (pre M I i j c).1.IsFin ∧ (pre M I i j c).2.IsFin ∧
      |(pre M I i j c).1.val - (a1 c).1.val * g| ≤ t ∧
      |(pre M I i j c).2.val - (a1 c).2.val * g| ≤ t := by
    intro c hc
    have hNRs := (C.hNR.1 i j ⟨hik, hi, hj⟩) c hc
    have e1 : (assembled M I.cx (I.forms.map FrontPart.form) (I.e1 M)).hi i j c = (a1 c).1 := rfl
    have e2 : (assembled M I.cx (I.forms.map FrontPart.form) (I.e1 M)).lo i j c = (a1 c).2 := rfl
    rw [e1, e2] at hNRs
    obtain ⟨w1, w2, -, -⟩ := hw c hc
    have s1 := LapRnd121Asm.scale_val M w1 hNRs.1
    have s2 := LapRnd121Asm.scale_val M w2 hNRs.2
    rw [hpre]
    exact ⟨s1.2.1, s2.2.1, s1.2.2, s2.2.2⟩
  have tb : t ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have t2 : t + u * t ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
    have h1 : (2 : ℝ) ^ (-1000 : ℤ) = t * (2 : ℝ) ^ (75 : ℤ) := by
      rw [ht, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (75 : ℤ) := le_trans (by norm_num)
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ 75 by norm_num))
    rw [h1]
    have h3 : u * t ≤ 1 * t := mul_le_mul_of_nonneg_right (by linarith) t0.le
    have h4 : t * 2 ≤ t * (2 : ℝ) ^ (75 : ℤ) := mul_le_mul_of_nonneg_left h2 t0.le
    linarith

  have val_diff : ‖entryValue I.cx (pre M I i j) - entryValue I.cx a1 * (g : ℂ)‖ ≤ 4 * t := by
    have hX : I.cx = false → (entryValue I.cx a1 * (g : ℂ)).im = 0 := by
      intro h
      rw [Complex.im_mul_ofReal]
      simp [entryValue, h]
    refine le_trans (LapRnd123Ent.norm_le_parts I.cx _ _ hX) ?_
    have each : ∀ c < nParts I.cx, |(pre M I i j c).1.val + (pre M I i j c).2.val -
        (if c = 0 then (entryValue I.cx a1 * (g : ℂ)).re
          else (entryValue I.cx a1 * (g : ℂ)).im)| ≤ 2 * t := by
      intro c hc
      have h2 : nParts I.cx ≤ 2 := by unfold nParts; split_ifs <;> omega
      have ev : (if c = 0 then (entryValue I.cx a1 * (g : ℂ)).re
          else (entryValue I.cx a1 * (g : ℂ)).im) = ((a1 c).1.val + (a1 c).2.val) * g := by
        rw [Complex.re_mul_ofReal, Complex.im_mul_ofReal]
        rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · rw [if_pos rfl]; rfl
        · rw [if_neg (by norm_num)]
          have hcx : I.cx = true := by
            cases h : I.cx
            · rw [h] at hc; simp [nParts] at hc
            · rfl
          simp [entryValue, hcx]
      rw [ev]
      obtain ⟨-, -, d1, d2⟩ := words c hc
      have e : (pre M I i j c).1.val + (pre M I i j c).2.val - ((a1 c).1.val + (a1 c).2.val) * g =
          ((pre M I i j c).1.val - (a1 c).1.val * g) + ((pre M I i j c).2.val - (a1 c).2.val * g) := by
        ring
      rw [e]
      exact le_trans (abs_add_le _ _) (by linarith)
    refine le_trans (Finset.sum_le_sum fun c hc => each c (Finset.mem_range.mp hc)) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_right np.2 (by linarith)) (le_of_eq (by ring))
  have eX : assembledExact I.cx (I.forms.map FrontPart.form) (I.e M) i j =
      assembledExact I.cx (I.forms.map FrontPart.form) (I.e1 M) i j * (g : ℂ) := by
    rw [exact_scale M I i j hj]
  refine ⟨fun c hc => ?_, ?_, ?_, fun h _ => absurd h (by omega)⟩
  · obtain ⟨f1, f2, d1, d2⟩ := words c hc
    obtain ⟨-, -, lo, big⟩ := hw c hc
    have b1 : |(a1 c).1.val| ≤ tw 718 := by
      refine le_trans big ?_
      have h20 : (I.forms.length : ℝ) ≤ tw 20 := by
        unfold tw; exact le_trans hN (le_of_eq (by norm_num))
      refine le_trans (mul_le_mul_of_nonneg_right h20 (tw_nn _)) ?_
      rw [← tw_add]
      exact tw_le (by norm_num)
    have b2 : |(a1 c).2.val| ≤ tw 718 :=
      le_trans lo (le_trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith)) b1)
    have t719 : tw 718 + 1 ≤ tw 719 := by
      have h := LapRnd118A.tw_double 718
      have h1 : (1 : ℝ) ≤ tw 718 := by
        unfold tw; exact one_le_zpow₀ (by norm_num) (by norm_num)
      have e : tw (718 + 1) = tw 719 := by norm_num
      rw [e] at h
      linarith
    have bnd : ∀ (x y : ℝ), |x - y * g| ≤ t → |y| ≤ tw 718 → |x| ≤ tw 719 := by
      intro x y h1 h2
      have h3 : |y * g| ≤ tw 718 := by
        rw [abs_mul, abs_of_pos g0]
        exact le_trans (mul_le_of_le_one_right (abs_nonneg _) g1) h2
      have h4 := abs_sub_abs_le_abs_sub x (y * g)
      linarith
    refine ⟨f1, f2, bnd _ _ d1 b1, bnd _ _ d2 b2, ?_⟩
    have h1 : |(pre M I i j c).2.val| ≤ |(a1 c).2.val| * g + t := by
      have h4 := abs_sub_abs_le_abs_sub (pre M I i j c).2.val ((a1 c).2.val * g)
      rw [abs_mul, abs_of_pos g0] at h4
      linarith
    have h2 : |(a1 c).1.val| * g ≤ |(pre M I i j c).1.val| + t := by
      have h4 := abs_sub_abs_le_abs_sub ((a1 c).1.val * g) (pre M I i j c).1.val
      rw [abs_mul, abs_of_pos g0, abs_sub_comm] at h4
      linarith
    have h3 : |(a1 c).2.val| * g ≤ u * (|(a1 c).1.val| * g) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right lo g0.le
    have h5 : u * (|(a1 c).1.val| * g) ≤ u * (|(pre M I i j c).1.val| + t) :=
      mul_le_mul_of_nonneg_left h2 hu0.le
    rw [mul_add] at h5
    linarith
  · rw [eX]
    have h1 : ‖entryValue I.cx a1 * (g : ℂ) -
        assembledExact I.cx (I.forms.map FrontPart.form) (I.e1 M) i j * (g : ℂ)‖ ≤
        (I.forms.length : ℝ) * (3 * u ^ 2 * (1 + 2 * u) * (17 / 2 * (nParts I.cx : ℝ))) := by
      rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg g0.le]
      refine le_trans (mul_le_mul_of_nonneg_right err g0.le) ?_
      have e : (I.forms.length : ℝ) * (3 * u ^ 2 * (1 + 2 * u) * A) * g =
          (I.forms.length : ℝ) * (3 * u ^ 2 * (1 + 2 * u) * (A * g)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Ab (by positivity)) hN0
    have h2 : (I.forms.length : ℝ) * (3 * u ^ 2 * (1 + 2 * u) * (17 / 2 * (nParts I.cx : ℝ))) ≤
        30 * (nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2 := by
      have h0 : 0 ≤ (nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2 := by
        have := np.1
        positivity
      have e1 : (I.forms.length : ℝ) * (3 * u ^ 2 * (1 + 2 * u) * (17 / 2 * (nParts I.cx : ℝ))) =
          (51 / 2 * (1 + 2 * u)) * ((nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2) := by ring
      have e2 : 30 * (nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2 =
          30 * ((nParts I.cx : ℝ) * (I.forms.length : ℝ) * u ^ 2) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith) h0
    have h3 : 4 * t ≤ u ^ 2 := by
      have e : 4 * t = (2 : ℝ) ^ (-1073 : ℤ) := by
        rw [ht, show (-1073 : ℤ) = 2 + (-1075) by norm_num,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      rw [e]; exact tiny_le_u2 (by norm_num)
    have tri := norm_sub_le_norm_sub_add_norm_sub (entryValue I.cx (pre M I i j))
      (entryValue I.cx a1 * (g : ℂ))
      (assembledExact I.cx (I.forms.map FrontPart.form) (I.e1 M) i j * (g : ℂ))
    linarith
  · have each : ∀ c < nParts I.cx, |(pre M I i j c).1.val + (pre M I i j c).2.val| ≤
        |(a1 c).1.val + (a1 c).2.val| * g + 2 * t := by
      intro c hc
      obtain ⟨-, -, d1, d2⟩ := words c hc
      have e : (pre M I i j c).1.val + (pre M I i j c).2.val = ((a1 c).1.val + (a1 c).2.val) * g +
          (((pre M I i j c).1.val - (a1 c).1.val * g) +
            ((pre M I i j c).2.val - (a1 c).2.val * g)) := by ring
      rw [e]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_pos g0]
      exact add_le_add (le_refl _) (le_trans (abs_add_le _ _) (by linarith))
    refine le_trans (Finset.sum_le_sum fun c hc => each c (Finset.mem_range.mp hc)) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
    have h1 := mul_le_mul_of_nonneg_right size g0.le
    have h2 : (1 + 2 * u) * A * g ≤ (1 + 2 * u) * (17 / 2 * (nParts I.cx : ℝ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left Ab (by linarith)
    have h3 : (1 + 2 * u) * (17 / 2 * (nParts I.cx : ℝ)) ≤ 35 / 4 * (nParts I.cx : ℝ) := by
      have h0 : (0 : ℝ) ≤ 17 / 2 * (nParts I.cx : ℝ) := by linarith [np.1]
      refine le_trans (mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 35 / 34 by linarith) h0) ?_
      exact le_of_eq (by ring)
    have h4 : (nParts I.cx : ℝ) * (2 * t) ≤ 4 :=
      le_trans (mul_le_mul_of_nonneg_right np.2 (by linarith)) (by linarith)
    have h5 : (nParts I.cx : ℝ) * (2 * t) ≤ (nParts I.cx : ℝ) * (1 / 4) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [np.1])
      have : t ≤ 1 / 8 := by
        have h1 : t ≤ (2 : ℝ) ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        exact le_trans h1 (by norm_num)
      linarith
    linarith

lemma pre_ok (C : Ctx M Lb I site) (i j : ℕ) (hji : j ≤ i) (hi : i < I.n) : PreOK M I i j := by
  by_cases hj : j < I.k
  · by_cases hik : i < I.k
    · have e2j : I.e2 j = 0 := by unfold PackedInput.e2; rw [if_pos hj]
      have e2i : I.e2 i = 0 := by unfold PackedInput.e2; rw [if_pos hik]
      refine pre_direct C (I.e1 M) i j hji hi (Or.inl ⟨hik, hj, rfl⟩)
        (fun c => by unfold pre; simp only [if_pos hj, if_pos hik]) ?_
      rw [exact_scale M I i j hj, e2i]
      simp
    · exact pre_scaled C i j hj (by omega) hi
  · exact pre_direct C (I.e M) i j hji hi (Or.inr ⟨by omega, rfl⟩)
      (fun c => by unfold pre; simp only [if_neg hj]) rfl

lemma two_words {h l : ℝ} (hl : |l| ≤ u * |h| + (2 : ℝ) ^ (-1000 : ℤ)) :
    |h| + |l| ≤ 2 * |h + l| + 1 := by
  have hu := two_u
  have t : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 4 := by
    have h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans h1 (by norm_num)
  have h1 : |h| ≤ |h + l| + |l| := by
    have := abs_sub_abs_le_abs_sub h (-l)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  have h2 : u * |h| ≤ 1 / 4 * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith [abs_nonneg (h + l)]

structure V0OK (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (i j : ℕ) : Prop where
  state : StateOK I.cx 1 ((I.V0 M Lb).entry i j)
  words : ∀ c < nParts I.cx, |((I.V0 M Lb).entry i j c).1.val| + |((I.V0 M Lb).entry i j c).2.val| ≤
    2 * |((I.V0 M Lb).entry i j c).1.val + ((I.V0 M Lb).entry i j c).2.val| + 1
  off : ∀ c < nParts I.cx, (i ≠ j ∨ c ≠ 0) → (I.V0 M Lb).entry i j c = pre M I i j c
  diag : i = j → ((I.V0 M Lb).entry i i 0).1.val + ((I.V0 M Lb).entry i i 0).2.val ≤
    (pre M I i i 0).1.val + (pre M I i i 0).2.val - (sub M I i).val

lemma v0_ok (C : Ctx M Lb I site) (i j : ℕ) (hji : j ≤ i) (hi : i < I.n) : V0OK M Lb I i j := by
  have P := pre_ok C i j hji hi
  have S := sub_spec C i hi
  have hu := two_u
  have t9 : tw 719 + tw 719 ≤ omegaMax := by
    have h := LapRnd118A.tw_double 719
    norm_num at h
    have h2 : tw 720 ≤ omegaMax := LapRnd123Asm.tw_le_omega (by norm_num)
    linarith
  have np1 : 0 < nParts I.cx := by unfold nParts; split_ifs <;> omega
  have ent : ∀ c < nParts I.cx, (i ≠ j ∨ c ≠ 0) → (I.V0 M Lb).entry i j c = pre M I i j c := by
    intro c _ h
    rw [V0_entry M Lb I i j c hji hi, if_neg]
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · exact h h1
    · exact h h2
  have dg : i = j → ∀ c < nParts I.cx, c = 0 →
      ((I.V0 M Lb).entry i j c).1.IsFin ∧ ((I.V0 M Lb).entry i j c).2.IsFin ∧
        |((I.V0 M Lb).entry i j c).2.val| ≤ u * |((I.V0 M Lb).entry i j c).1.val| ∧
        |((I.V0 M Lb).entry i j c).1.val + ((I.V0 M Lb).entry i j c).2.val| ≤
          omegaMax + tw 920 ∧
        ((I.V0 M Lb).entry i j c).1.val + ((I.V0 M Lb).entry i j c).2.val ≤
          (pre M I i j c).1.val + (pre M I i j c).2.val - (sub M I i).val := by
    intro h c hc h0
    rw [V0_entry M Lb I i j c hji hi, if_pos ⟨h, h0⟩]
    obtain ⟨a, b, c1, c2, -⟩ := P.words c hc
    obtain ⟨d1, d2, d3, d4⟩ := diag_fin C.hO (pre M I i j c) (sub M I i) a b c1 c2 S.1
    have sp := LapRnd121Asm.diagAdd_spec C.hO (pre M I i j c) (sub M I i) d1 d2
    exact ⟨d1, d2, d3, d4, sp.2.2.2 S.2.2⟩
  refine ⟨?_, ?_, ent, ?_⟩
  · intro c hc
    by_cases h : i = j ∧ c = 0
    · obtain ⟨d1, d2, d3, d4, -⟩ := dg h.1 c hc h.2
      refine ⟨d1, d2, Or.inr ⟨?_, d3⟩⟩
      rw [Nat.cast_one, one_mul]
      exact d4
    · have h' : i ≠ j ∨ c ≠ 0 := by
        by_contra k
        push Not at k
        exact h k
      rw [ent c hc h']
      obtain ⟨a, b, c1, c2, -⟩ := P.words c hc
      exact ⟨a, b, Or.inl (by linarith)⟩
  · intro c hc
    by_cases h : i = j ∧ c = 0
    · obtain ⟨-, -, d3, -, -⟩ := dg h.1 c hc h.2
      exact two_words (le_trans d3 (le_add_of_nonneg_right (by positivity)))
    · have h' : i ≠ j ∨ c ≠ 0 := by
        by_contra k
        push Not at k
        exact h k
      rw [ent c hc h']
      exact two_words (P.words c hc).2.2.2.2
  · intro h
    subst h
    exact (dg rfl 0 np1 rfl).2.2.2.2

end NSOrbit.LapRnd123V0
