import NSOrbit.Proofs.Rnd117Main
import NSOrbit.Proofs.LapRnd123Norm
import NSOrbit.Proofs.LapRnd123Res

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.OutsideFactsV2
open NSOrbit.LapRnd121Float (u_pos u_le)
open NSOrbit.LapRnd118A (tw)
open NSOrbit.LapRnd123V0 (Ctx)
open NSOrbit.LapRnd123Total (Sizes lo_hi)
open NSOrbit.LapRnd121Sums (Chain chain_mem blocksOf_chain)
open NSOrbit.LapRnd121Entry (cz sg zp)
open NSOrbit.LapRnd121Hist (Step StateOK state_step)
open NSOrbit.LapRnd123Hist (Hist)
open NSOrbit.LapRnd123Res (ChansC chan nch)
open NSOrbit.LapRnd123Norm (row_norm F_chunk chunk_of)

namespace NSOrbit.LapRnd123Step

variable {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site : ℕ}

noncomputable def Nz (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (i x : ℕ) : ℤ × ℤ :=
  (⌊(((I.F M Lb).entry i x 0).1.val + ((I.F M Lb).entry i x 0).2.val) * (2 : ℝ) ^ (90 : ℤ)⌋,
    if I.cx then
      ⌊(((I.F M Lb).entry i x 1).1.val + ((I.F M Lb).entry i x 1).2.val) * (2 : ℝ) ^ (90 : ℤ)⌋
    else 0)

lemma mul_exact (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : IsFloat64 (a.val * b.val)) : (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = a.val * b.val := by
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
  change IsFloat64 (av * bv) at h
  have e : M.mul_rn (.finite av hav) (.finite bv hbv) = roundRNVal M.rn M.rn_mem (av * bv) := by
    rw [M.mul_rn_eq]; rfl
  have hlt : |av * bv| < omegaMax + tw 970 := by
    have := h.2
    have := LapRnd118A.tw_pos 970
    linarith
  obtain ⟨hf, hr⟩ := LapRnd118A.round_fin M hlt
  rw [e, hr]
  exact ⟨trivial, LapRnd123Chain.rn_float M h⟩

lemma pow90 : (pow2i 90).IsFin ∧ (pow2i 90).val = (2 : ℝ) ^ (90 : ℤ) := by
  rw [pow2i_eq 90 (by norm_num) (by norm_num)]
  exact ⟨trivial, rfl⟩

lemma half90 (M : ArithModel) : (M.mul_rn (pow2i 90) (f64 (1 / 2))).IsFin ∧
    (M.mul_rn (pow2i 90) (f64 (1 / 2))).val = (2 : ℝ) ^ (89 : ℤ) := by
  have hh : IsFloat64 (1 / 2 : ℝ) := by
    have h := isFloat64_dyadic 1 (-1) (by norm_num) (by norm_num) (by norm_num)
    have e : ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rwa [e] at h
  have ev : f64 (1 / 2 : ℝ) = .finite _ hh := dif_pos hh
  have e89 : (2 : ℝ) ^ (90 : ℤ) * (1 / 2) = (2 : ℝ) ^ (89 : ℤ) := by
    rw [show (90 : ℤ) = 89 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have h89 : IsFloat64 ((pow2i 90).val * (f64 (1 / 2)).val) := by
    rw [pow90.2, ev]
    change IsFloat64 ((2 : ℝ) ^ (90 : ℤ) * (1 / 2))
    rw [e89]
    exact RoundingBallsAux.isFloat64_zpow 89 (by norm_num) (by norm_num)
  have h := mul_exact M pow90.1 (show (f64 (1 / 2 : ℝ)).IsFin by rw [ev]; trivial) h89
  refine ⟨h.1, ?_⟩
  rw [h.2, pow90.2, ev]
  exact e89

lemma u128_add (a b : ℤ) : u128 (u128 a + u128 b) = u128 (a + b) := by
  unfold u128
  rw [← Int.add_emod]

lemma F_ints (C : Ctx M Lb I site) (i x : ℕ) (hx : x < I.k) (hi : i < I.n) (hxi : x ≤ i) :
    cz (Nz M Lb I i x) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) =
        entryValue I.cx ((I.F M Lb).entry i x) ∧
      |(Nz M Lb I i x).1| < (2 : ℤ) ^ 95 ∧ |(Nz M Lb I i x).2| < (2 : ℤ) ^ 95 ∧
      packV M ((90 : ℕ) : ℤ) ((I.F M Lb).entry i x 0) = u128 (Nz M Lb I i x).1 ∧
      (I.cx = true →
        packV M ((90 : ℕ) : ℤ) ((I.F M Lb).entry i x 1) = u128 (Nz M Lb I i x).2) := by
  have S := C.sizes
  have hw := S.w0
  have hJ : x / I.w < I.nChunks := by
    rw [Nat.div_lt_iff_lt_mul hw]
    exact lt_of_lt_of_le hx (LapRnd123Total.nChunks_mul I S)
  have hlo : I.lo (x / I.w) ≤ x := Nat.div_mul_le_self x I.w
  have hhi : x < I.hi (x / I.w) := by
    unfold PackedInput.hi
    have h1 := Nat.div_add_mod x I.w
    have h2 := Nat.mod_lt x hw
    rw [Nat.mul_comm] at h1
    omega
  have hcut : I.elim.cut = cutFC := rfl
  obtain ⟨_, -, -, a1, -, -, -⟩ :=
    LapRnd123Hist.blockOf_spec I.elim hcut S.block (I.lo (x / I.w)) (I.hi (x / I.w)) x hlo hhi
  have hNR := (C.hNR.2.1 i x hx (le_trans a1 hxi) hi).2
  have key : ∀ c < nParts I.cx, ∃ n : ℤ,
      (n : ℝ) = (((I.F M Lb).entry i x c).1.val + ((I.F M Lb).entry i x c).2.val) *
        (2 : ℝ) ^ (90 : ℤ) ∧ |n| < (2 : ℤ) ^ 95 ∧
      packV M ((90 : ℕ) : ℤ) ((I.F M Lb).entry i x c) = u128 n := by
    intro c hc
    have h := hNR c hc
    unfold PackNoReport at h
    dsimp only at h
    rw [C.hbits] at h
    have e90 : ((90 : ℕ) : ℤ) = 90 := by norm_num
    rw [e90] at h
    obtain ⟨ya, yb, hz⟩ := h
    obtain ⟨za, zb⟩ := hz rfl
    have h90 : (pow2i 90).val ≤ tw 90 := by rw [pow90.2]; exact le_refl _
    have h89 : (M.mul_rn (pow2i 90) (f64 (1 / 2))).val ≤ tw 90 := by
      rw [(half90 M).2]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨-, n1, e1, b1, v1⟩ := LapRnd123Res.word_int M _ pow90.1 h90 ya za
    obtain ⟨-, n2, e2, b2, v2⟩ := LapRnd123Res.word_int M _ (half90 M).1 h89 yb zb
    refine ⟨n1 + n2, ?_, ?_, ?_⟩
    · push_cast; rw [e1, e2]; ring
    · rw [pow90.2] at b1
      rw [(half90 M).2] at b2
      have h1 : |n1| ≤ (2 : ℤ) ^ 90 := by
        have : |(n1 : ℝ)| ≤ (2 : ℝ) ^ (90 : ℕ) := by
          rwa [← zpow_natCast (2 : ℝ) 90]
        exact_mod_cast this
      have h2 : |n2| ≤ (2 : ℤ) ^ 89 := by
        have : |(n2 : ℝ)| ≤ (2 : ℝ) ^ (89 : ℕ) := by
          rwa [← zpow_natCast (2 : ℝ) 89]
        exact_mod_cast this
      have h3 := abs_add_le n1 n2
      have h4 : (2 : ℤ) ^ 90 + (2 : ℤ) ^ 89 < (2 : ℤ) ^ 95 := by norm_num
      omega
    · unfold packV
      rw [e90, v1, v2, u128_add]
  have np0 : 0 < nParts I.cx := by unfold nParts; split_ifs <;> omega
  obtain ⟨n0, e0, b0, v0⟩ := key 0 np0
  have N1 : (Nz M Lb I i x).1 = n0 := by
    unfold Nz
    dsimp only
    rw [← e0, Int.floor_intCast]
  have pow1 : (2 : ℝ) ^ (90 : ℤ) * (2 : ℝ) ^ (-90 : ℤ) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have back : ∀ (a : ℝ) (n : ℤ), (n : ℝ) = a * (2 : ℝ) ^ (90 : ℤ) →
      (n : ℝ) * (2 : ℝ) ^ (-90 : ℤ) = a := by
    intro a n h
    rw [h, mul_assoc, pow1, mul_one]
  cases hcx : I.cx with
  | false =>
    have N2 : (Nz M Lb I i x).2 = 0 := by unfold Nz; simp [hcx]
    refine ⟨?_, by rw [N1]; exact b0, by rw [N2, abs_zero]; positivity, by rw [N1]; exact v0,
      fun h => absurd h (by simp)⟩
    apply Complex.ext
    · rw [Complex.re_mul_ofReal]
      change ((Nz M Lb I i x).1 : ℝ) * _ = _
      rw [N1, back _ _ e0]
      rfl
    · rw [Complex.im_mul_ofReal]
      change ((Nz M Lb I i x).2 : ℝ) * _ = _
      rw [N2]
      simp [entryValue]
  | true =>
    obtain ⟨n1, e1, b1, v1⟩ := key 1 (by rw [hcx]; decide)
    have N2 : (Nz M Lb I i x).2 = n1 := by
      unfold Nz
      dsimp only
      rw [if_pos hcx, ← e1, Int.floor_intCast]
    refine ⟨?_, by rw [N1]; exact b0, by rw [N2]; exact b1, by rw [N1]; exact v0,
      fun _ => by rw [N2]; exact v1⟩
    apply Complex.ext
    · rw [Complex.re_mul_ofReal]
      change ((Nz M Lb I i x).1 : ℝ) * _ = _
      rw [N1, back _ _ e0]
      rfl
    · rw [Complex.im_mul_ofReal]
      change ((Nz M Lb I i x).2 : ℝ) * _ = _
      rw [N2, back _ _ e1]
      simp [entryValue]

noncomputable def Phi (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (i j m : ℕ) : ℂ :=
  ∑ x ∈ Finset.range m, ((sg I.neg x : ℝ) : ℂ) * entryValue I.cx ((I.F M Lb).entry i x) *
    conj (entryValue I.cx ((I.F M Lb).entry j x))

lemma norm_sg (neg : List ℕ) (x : ℕ) : ‖((sg neg x : ℝ) : ℂ)‖ = 1 := by
  unfold sg
  split_ifs <;> simp

lemma norm_term (i j x : ℕ) :
    ‖((sg I.neg x : ℝ) : ℂ) * entryValue I.cx ((I.F M Lb).entry i x) *
        conj (entryValue I.cx ((I.F M Lb).entry j x))‖ =
      ‖entryValue I.cx ((I.F M Lb).entry i x)‖ * ‖entryValue I.cx ((I.F M Lb).entry j x)‖ := by
  rw [norm_mul, norm_mul, norm_sg, one_mul, RCLike.norm_conj]

lemma cross (C : Ctx M Lb I site) (i j : ℕ) (hi : i < I.n) (hj : j < I.n) (m : ℕ) (hm : m ≤ I.k) :
    ∑ x ∈ Finset.range m, ‖entryValue I.cx ((I.F M Lb).entry i x)‖ *
      ‖entryValue I.cx ((I.F M Lb).entry j x)‖ ≤ 1 := by
  have sub : Finset.range m ⊆ Finset.range I.k := Finset.range_mono hm
  have h1 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _)
    (row_norm C i hi)
  have h2 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _)
    (row_norm C j hj)
  have h3 : ∑ x ∈ Finset.range m, ‖entryValue I.cx ((I.F M Lb).entry i x)‖ *
      ‖entryValue I.cx ((I.F M Lb).entry j x)‖ ≤
      ∑ x ∈ Finset.range m, (‖entryValue I.cx ((I.F M Lb).entry i x)‖ ^ 2 +
        ‖entryValue I.cx ((I.F M Lb).entry j x)‖ ^ 2) / 2 :=
    Finset.sum_le_sum fun x _ => by
      nlinarith only [sq_nonneg (‖entryValue I.cx ((I.F M Lb).entry i x)‖ -
        ‖entryValue I.cx ((I.F M Lb).entry j x)‖)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h3
  linarith

lemma chans_real {P : ModuliPlan} (h : P.cplx = false) {m : ℕ} {x : List ℤ} {N N' N'' : ℤ}
    (hx : ChansC P m x N N') : ChansC P m x N N'' := by
  intro ch hc
  have e : chan P m N N'' ch = chan P m N N' ch := by
    unfold chan
    rw [if_pos h, if_pos h]
  rw [e]
  exact hx ch hc

lemma acc_entry (C : Ctx M Lb I site) (i j J' : ℕ) (hji : j ≤ i) (hi : i < I.n)
    (hJ' : J' ≤ I.nChunks) (hxj : ∀ x < min I.k (J' * I.w), x ≤ j)
    (hfail : ∀ c < nParts I.cx, ¬ (I.reconstructed M Lb i j J' c).fail) :
    Step I.cx ((I.V0 M Lb).entry i j)
      (fun c => ((I.reconstructed M Lb i j J' c).outHi, (I.reconstructed M Lb i j J' c).outLo))
      (Phi M Lb I i j (min I.k (J' * I.w))) := by
  have S := C.sizes
  have hw := S.w0
  have hjn : j < I.n := lt_of_le_of_lt hji hi
  set Na : ℕ → ℤ × ℤ := fun x => Nz M Lb I i x with hNa
  set Nb : ℕ → ℤ × ℤ := fun x =>
    ((Nz M Lb I j x).1, if I.cx then -(Nz M Lb I j x).2 else (Nz M Lb I j x).2) with hNb
  have mk : min I.k (J' * I.w) ≤ I.k := min_le_left _ _
  have hicq : ∀ cq < J', ∀ t < min I.k (cq * I.w + I.w) - cq * I.w,
      cq * I.w + t < I.k ∧ cq * I.w + t ≤ j := by
    intro cq hcq t ht
    have h1 : cq * I.w + I.w ≤ J' * I.w := by
      have := Nat.mul_le_mul_right I.w (show cq + 1 ≤ J' by omega)
      rwa [Nat.add_mul, one_mul] at this
    have h2 : cq * I.w + t < min I.k (J' * I.w) := by omega
    exact ⟨lt_of_lt_of_le h2 mk, hxj _ h2⟩
  have zeroNb : I.cx = false → ∀ x, (Na x).2 = 0 ∧ (Nb x).2 = 0 := by
    intro h x
    have z : ∀ y, (Nz M Lb I y x).2 = 0 := fun y => by unfold Nz; simp [h]
    refine ⟨z i, ?_⟩
    change (if I.cx then -(Nz M Lb I j x).2 else (Nz M Lb I j x).2) = 0
    rw [z j]
    simp
  have sqb : ∀ (a : ℕ), a < I.n → ∀ m ≤ I.k, (∀ x < m, x ≤ a) →
      ∑ x ∈ Finset.range m, (((Nz M Lb I a x).1 : ℝ) ^ 2 + ((Nz M Lb I a x).2 : ℝ) ^ 2) ≤
        ((2 : ℝ) ^ (90 : ℤ)) ^ 2 := by
    intro a ha m hm hxa
    have pow1 : (2 : ℝ) ^ (90 : ℤ) * (2 : ℝ) ^ (-90 : ℤ) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have each : ∀ x ∈ Finset.range m, ((Nz M Lb I a x).1 : ℝ) ^ 2 + ((Nz M Lb I a x).2 : ℝ) ^ 2 =
        ((2 : ℝ) ^ (90 : ℤ)) ^ 2 * ‖entryValue I.cx ((I.F M Lb).entry a x)‖ ^ 2 := by
      intro x hx
      rw [Finset.mem_range] at hx
      have h := (F_ints C a x (lt_of_lt_of_le hx hm) ha (hxa x hx)).1
      rw [← h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _),
        mul_pow, Complex.sq_norm, Complex.normSq_apply]
      simp only [cz]
      set X := ((Nz M Lb I a x).1 : ℝ)
      set Y := ((Nz M Lb I a x).2 : ℝ)
      set p := (2 : ℝ) ^ (90 : ℤ)
      set q := (2 : ℝ) ^ (-90 : ℤ)
      have e : p ^ 2 * ((X * X + Y * Y) * q ^ 2) = (p * q) ^ 2 * (X ^ 2 + Y ^ 2) := by ring
      rw [e, pow1, one_pow, one_mul]
    rw [Finset.sum_congr rfl each, ← Finset.mul_sum]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      fun _ _ _ => sq_nonneg _) (row_norm C a ha)
  have hAsq : ∑ x ∈ Finset.range (min I.k (J' * I.w)),
      (((Na x).1 : ℝ) ^ 2 + ((Na x).2 : ℝ) ^ 2) ≤ ((2 : ℝ) ^ (90 : ℤ)) ^ 2 :=
    sqb i hi _ mk fun x hx => le_trans (hxj x hx) hji
  have hBsq : ∑ x ∈ Finset.range (min I.k (J' * I.w)),
      (((Nb x).1 : ℝ) ^ 2 + ((Nb x).2 : ℝ) ^ 2) ≤ ((2 : ℝ) ^ (90 : ℤ)) ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (sqb j hjn _ mk hxj)
    change ((Nz M Lb I j x).1 : ℝ) ^ 2 +
      ((if I.cx then -(Nz M Lb I j x).2 else (Nz M Lb I j x).2 : ℤ) : ℝ) ^ 2 = _
    split_ifs
    · push_cast; ring
    · rfl
  set L : ℕ → ResidueRow := fun cq => I.leftResidues M Lb i J' cq with hL
  set R : ℕ → ResidueRow := fun cq =>
    packedResidues M I.plan I.bits (I.F M Lb) j (I.lo cq) (I.hi cq - I.lo cq) I.cx with hR
  have hRch : ∀ cq < J', ∀ m < I.plan.nMod, ∀ t, ChansC I.plan m (R cq m t)
      (if t < min I.k (cq * I.w + I.w) - cq * I.w then Nb (cq * I.w + t) else 0).1
      (if t < min I.k (cq * I.w + I.w) - cq * I.w then Nb (cq * I.w + t) else 0).2 := by
    intro cq hcq m hm t
    have h := LapRnd123Res.packed_chans M C.plan (I.F M Lb) j (I.lo cq) (I.hi cq - I.lo cq) I.cx m
      hm t (Nz M Lb I j (I.lo cq + t)) (fun ht => by
        obtain ⟨x1, x2⟩ := hicq cq hcq t ht
        obtain ⟨-, b1, b2, v1, v2⟩ := F_ints C j (I.lo cq + t) x1 hjn x2
        exact ⟨b1, b2, v1, v2⟩)
    change ChansC I.plan m (packedResidues M I.plan I.bits (I.F M Lb) j (I.lo cq)
      (I.hi cq - I.lo cq) I.cx m t) _ _
    rw [C.hbits]
    refine cast ?_ h
    change ChansC I.plan m _ (if t < min I.k (cq * I.w + I.w) - cq * I.w then
        (Nz M Lb I j (cq * I.w + t)).1 else 0)
      (if t < min I.k (cq * I.w + I.w) - cq * I.w then
        (if I.cx then -(Nz M Lb I j (cq * I.w + t)).2 else (Nz M Lb I j (cq * I.w + t)).2) else 0) =
      ChansC I.plan m _
        (if t < min I.k (cq * I.w + I.w) - cq * I.w then Nb (cq * I.w + t) else 0).1
        (if t < min I.k (cq * I.w + I.w) - cq * I.w then Nb (cq * I.w + t) else 0).2
    congr 1
    · split_ifs <;> rfl
    · simp only [hNb]
      split_ifs <;> rfl
  have hLch : ∀ cq < J', ∀ m < I.plan.nMod, ∀ t, ChansC I.plan m (L cq m t)
      (if t < min I.k (cq * I.w + I.w) - cq * I.w then Na (cq * I.w + t) else 0).1
      (if t < min I.k (cq * I.w + I.w) - cq * I.w then Na (cq * I.w + t) else 0).2 := by
    intro cq hcq m hm t
    have e1 : (if t < min I.k (cq * I.w + I.w) - cq * I.w then Na (cq * I.w + t) else 0).1 =
        (if t < I.hi cq - I.lo cq then (Nz M Lb I i (I.lo cq + t)).1 else 0) := by
      change _ = (if t < min I.k (cq * I.w + I.w) - cq * I.w then
        (Nz M Lb I i (cq * I.w + t)).1 else 0)
      split_ifs <;> rfl
    have e2 : (if t < min I.k (cq * I.w + I.w) - cq * I.w then Na (cq * I.w + t) else 0).2 =
        (if t < I.hi cq - I.lo cq then (Nz M Lb I i (I.lo cq + t)).2 else 0) := by
      change _ = (if t < min I.k (cq * I.w + I.w) - cq * I.w then
        (Nz M Lb I i (cq * I.w + t)).2 else 0)
      split_ifs <;> rfl
    rw [e1, e2]
    change ChansC I.plan m (I.leftResidues M Lb i J' cq m t) _ _
    unfold PackedInput.leftResidues
    by_cases hcase : I.k ≤ i ∧ J' < I.nChunks
    swap
    · rw [if_neg hcase]
      have h := LapRnd123Res.packed_chans M C.plan (I.F M Lb) i (I.lo cq) (I.hi cq - I.lo cq) false m
        hm t (Nz M Lb I i (I.lo cq + t)) (fun ht => by
          obtain ⟨x1, x2⟩ := hicq cq hcq t ht
          obtain ⟨-, b1, b2, v1, v2⟩ := F_ints C i (I.lo cq + t) x1 hi (le_trans x2 hji)
          exact ⟨b1, b2, v1, v2⟩)
      rw [C.hbits]
      simp only [Bool.false_eq_true, if_false] at h
      exact h
    rw [if_pos hcase]
    have hcq1 : cq + 1 < I.nChunks := by
      have := hcase.2
      omega
    obtain ⟨n1, r1⟩ := C.hNR.2.2.1 i cq hcase.1 hi hcq1
    have rv := LapRnd121Entry.read_val M Lb I.elim C.hO C.hbits (I.F M Lb) i (I.lo cq) (I.hi cq)
      false n1 r1
    have h := LapRnd123Res.read_chans M Lb C.hO C.plan (I.F M Lb) i (I.lo cq) (I.hi cq) false
      (by rw [C.hbits] at n1; exact n1) m hm t
    dsimp only at h
    have eA : I.elim.readInts M Lb (I.F M Lb) i (I.lo cq) (I.hi cq) false =
        toIntegers M Lb (pieceRow I.cx (I.F M Lb) i (I.lo cq) (I.hi cq)) 90 (some 90) false false := by
      unfold Elim.readInts
      rw [show I.elim.bits = 90 from C.hbits]
      rfl
    rw [eA] at rv ⊢
    set A := toIntegers M Lb (pieceRow I.cx (I.F M Lb) i (I.lo cq) (I.hi cq)) 90 (some 90) false
      false with hA
    by_cases ht : t < I.hi cq - I.lo cq
    swap
    · rw [if_neg ht] at h
      rw [if_neg ht, if_neg ht]
      rw [if_neg ht] at h
      exact h
    rw [if_pos ht] at h
    rw [if_pos ht, if_pos ht]
    rw [if_pos ht] at h
    obtain ⟨x1, x2⟩ := hicq cq hcq t ht
    have f := (F_ints C i (I.lo cq + t) x1 hi (le_trans x2 hji)).1
    have e1 := rv t ht
    change cz (intEntry I.cx A.n t) * _ = entryValue I.cx ((I.F M Lb).entry i (I.lo cq + t)) at e1
    change cz (Nz M Lb I i (I.lo cq + t)) * _ = _ at f
    rw [← f] at e1
    have nz : (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (zpow_ne_zero _ (by norm_num))
    have e2 := mul_right_cancel₀ nz e1
    have r1' : (intEntry I.cx A.n t).1 = (Nz M Lb I i (I.lo cq + t)).1 := by
      have := congrArg Complex.re e2
      simp only [cz] at this
      exact_mod_cast this
    have r2' : (intEntry I.cx A.n t).2 = (Nz M Lb I i (I.lo cq + t)).2 := by
      have := congrArg Complex.im e2
      simp only [cz] at this
      exact_mod_cast this
    cases hcx : I.cx with
    | false =>
      have en : A.n (t * nParts false) = (Nz M Lb I i (I.lo cq + t)).1 := by
        rw [← r1', hcx]
        simp [intEntry, nParts]
      rw [hcx] at h
      rw [en] at h
      have pf : I.plan.cplx = false := by rw [C.plan.cplx, hcx]
      exact chans_real pf h
    | true =>
      have en : A.n (t * nParts true) = (Nz M Lb I i (I.lo cq + t)).1 := by
        rw [← r1', hcx]
        simp [intEntry, nParts, Nat.mul_comm]
      have en2 : A.n (t * nParts true + 1) = (Nz M Lb I i (I.lo cq + t)).2 := by
        rw [← r2', hcx]
        simp [intEntry, nParts, Nat.mul_comm]
      rw [hcx] at h
      simp only [Bool.false_eq_true, if_false] at h
      rw [en, en2] at h
      exact h
  have hstate := (LapRnd123V0.v0_ok C i j hji hi).state
  have h := LapRnd123Res.acc_step M Lb C.hO C.plan I.neg I.w I.k J' S.w1' L R Na Nb zeroNb hLch hRch
    hAsq hBsq 1 (by norm_num) ((I.V0 M Lb).entry i j) hstate
    (fun c => I.reconstructed M Lb i j J' c) (fun c => by
      unfold PackedInput.reconstructed
      rw [C.hbits]
      rfl) hfail
  have ez : Phi M Lb I i j (min I.k (J' * I.w)) =
      ∑ x ∈ Finset.range (min I.k (J' * I.w)), ((sg I.neg x : ℝ) : ℂ) * cz (Na x) * cz (Nb x) *
        (((2 : ℝ) ^ (-180 : ℤ) : ℝ) : ℂ) := by
    unfold Phi
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    have hxk := lt_of_lt_of_le hx mk
    have h1 := (F_ints C i x hxk hi (le_trans (hxj x hx) hji)).1
    have h2 := (F_ints C j x hxk hjn (hxj x hx)).1
    have eb : cz (Nb x) = conj (cz (Nz M Lb I j x)) := by
      apply Complex.ext
      · rfl
      · change ((if I.cx then -(Nz M Lb I j x).2 else (Nz M Lb I j x).2 : ℤ) : ℝ) =
          -((Nz M Lb I j x).2 : ℝ)
        cases hcx : I.cx with
        | false =>
          have z : (Nz M Lb I j x).2 = 0 := by unfold Nz; simp [hcx]
          simp [z]
        | true => simp
    have p180 : (((2 : ℝ) ^ (-180 : ℤ) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [← h1, ← h2, map_mul, Complex.conj_ofReal, eb, p180]
    change _ = ((sg I.neg x : ℝ) : ℂ) * cz (Nz M Lb I i x) * conj (cz (Nz M Lb I j x)) * _
    ring
  rw [ez]
  exact h

end NSOrbit.LapRnd123Step
