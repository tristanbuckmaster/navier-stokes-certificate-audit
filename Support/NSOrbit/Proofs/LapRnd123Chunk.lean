import NSOrbit.Proofs.Rnd117Main
import NSOrbit.Proofs.LapRnd123Step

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
open NSOrbit.LapRnd123Norm (row_norm F_chunk chunk_of)
open NSOrbit.LapRnd123Step

namespace NSOrbit.LapRnd123Chunk

variable {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site : ℕ}

lemma foldl_max (f : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ),
    a ≤ l.foldl (fun m J => max m (f J)) a ∧ (∀ J ∈ l, f J ≤ l.foldl (fun m J => max m (f J)) a) ∧
      (∀ B, a ≤ B → (∀ J ∈ l, f J ≤ B) → l.foldl (fun m J => max m (f J)) a ≤ B)
  | [], a => ⟨le_refl _, by simp, fun _ h _ => h⟩
  | x :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_max f l (max a (f x))
    rw [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, fun J hJ => ?_, fun B hB h => ?_⟩
    · rcases List.mem_cons.mp hJ with rfl | hJ
      · exact le_trans (le_max_right _ _) h1
      · exact h2 J hJ
    · exact h3 B (max_le hB (h x List.mem_cons_self)) fun J hJ => h J (List.mem_cons_of_mem _ hJ)

lemma roundsOf_le (block : ℕ) (hbl : 0 < block) : ∀ fuel c0 c1 : ℕ, c0 < c1 →
    roundsOf cutFC block fuel c0 c1 ≤ c1 - c0
  | 0, c0, c1, h => by unfold roundsOf; omega
  | fuel + 1, c0, c1, h => by
    unfold roundsOf
    split_ifs with hs
    · omega
    · have hm := LapRnd121Sums.mid_spec (c0 := c0) (c1 := c1) hbl (by omega)
      have h1 := roundsOf_le block hbl fuel c0 _ hm.1
      have h2 := roundsOf_le block hbl fuel _ c1 hm.2
      have h3 : (cutFC (middleOf block c0 c1) c1 c0 (middleOf block c0 c1)).length = 1 := rfl
      dsimp only
      rw [h3]
      omega

lemma pieces_le (C : Ctx M Lb I site) {J : ℕ} (hJ : J < I.nChunks) (j : ℕ) (h1 : I.lo J ≤ j)
    (h2 : j < I.hi J) :
    1 ≤ (piecesOf cutFC I.block (I.hi J - I.lo J) (I.lo J) (I.hi J) j).length ∧
      (piecesOf cutFC I.block (I.hi J - I.lo J) (I.lo J) (I.hi J) j).length ≤
        roundsOf cutFC I.block (I.hi J - I.lo J) (I.lo J) (I.hi J) :=
  rnd_117.1 cutFC I.block _ _ _ j C.sizes.block h1 h2 (le_refl _)

lemma rounds_ge (M : ArithModel) {J : ℕ} (hJ : J < I.nChunks) :
    1 + roundsOf cutFC I.block (I.hi J - I.lo J) (I.lo J) (I.hi J) ≤ I.rounds :=
  (foldl_max (fun J => 1 + roundsOf cutFC I.block (I.hi J - I.lo J) (I.lo J) (I.hi J))
    (List.range I.nChunks) 1).2.1 J (List.mem_range.mpr hJ)

lemma rounds_bounds (C : Ctx M Lb I site) : 2 ≤ I.rounds ∧ I.rounds ≤ 1 + 2 ^ 21 := by
  have S := C.sizes
  have k1 := C.k1
  constructor
  · have h0 : 0 < I.nChunks := by
      refine Nat.pos_of_ne_zero fun h => ?_
      have := LapRnd123Total.nChunks_mul I S
      rw [h, zero_mul] at this
      omega
    have hlh := lo_hi I S h0
    have p := pieces_le C h0 (I.lo 0) (le_refl _) hlh.1
    have r := rounds_ge (I := I) M h0
    omega
  · refine (foldl_max (fun J => 1 + roundsOf cutFC I.block (I.hi J - I.lo J) (I.lo J) (I.hi J))
      (List.range I.nChunks) 1).2.2 _ (by omega) fun J hJ => ?_
    rw [List.mem_range] at hJ
    have hlh := lo_hi I S hJ
    have h := roundsOf_le I.block S.block (I.hi J - I.lo J) (I.lo J) (I.hi J) hlh.1
    have h1 := hlh.2.1
    have h2 := S.kn
    have h3 := S.n
    omega

lemma chain_sum_c (f : ℕ → ℂ) : ∀ (l : List (ℕ × ℕ)) (lo hi : ℕ), Chain l lo hi →
    (l.map fun b => ∑ x ∈ Finset.Ico b.1 b.2, f x).sum = ∑ x ∈ Finset.Ico lo hi, f x
  | [], lo, hi, h => by
    have h' : lo = hi := h
    subst h'; simp
  | a :: l, lo, hi, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := LapRnd121Sums.chain_le h3
    rw [List.map_cons, List.sum_cons, chain_sum_c f l a.2 hi h3, h1,
      Finset.sum_Ico_consecutive f h2 h4]

lemma chain_norm (f : ℕ → ℂ) (g : ℕ → ℝ) (hfg : ∀ x, ‖f x‖ ≤ g x) :
    ∀ (l : List (ℕ × ℕ)) (lo hi : ℕ), Chain l lo hi →
    (l.map fun b => ‖∑ x ∈ Finset.Ico b.1 b.2, f x‖).sum ≤ ∑ x ∈ Finset.Ico lo hi, g x
  | [], lo, hi, h => by
    have h' : lo = hi := h
    subst h'; simp
  | a :: l, lo, hi, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := LapRnd121Sums.chain_le h3
    rw [List.map_cons, List.sum_cons, ← Finset.sum_Ico_consecutive g (h1 ▸ h2) h4]
    refine add_le_add ?_ (chain_norm f g hfg l a.2 hi h3)
    rw [h1]
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => hfg x)

lemma F_above (C : Ctx M Lb I site) (j : ℕ) (hj : j < I.k) {J : ℕ} (hJ : J = j / I.w) (x : ℕ)
    (hx : x < I.k) (h : (I.elim.blockOf (I.lo J) (I.hi J) j).2 ≤ x) :
    entryValue I.cx ((I.F M Lb).entry j x) = 0 := by
  have S := C.sizes
  have hw := S.w0
  have hcut : I.elim.cut = cutFC := rfl
  have nc : ∀ y < I.k, y / I.w < I.nChunks ∧ I.lo (y / I.w) ≤ y ∧ y < I.hi (y / I.w) := by
    intro y hy
    refine ⟨?_, Nat.div_mul_le_self y I.w, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hw]
      exact lt_of_lt_of_le hy (LapRnd123Total.nChunks_mul I S)
    · unfold PackedInput.hi
      have h1 := Nat.div_add_mod y I.w
      have h2 := Nat.mod_lt y hw
      rw [Nat.mul_comm] at h1
      omega
  obtain ⟨jc, jlo, jhi⟩ := nc j hj
  obtain ⟨xc, xlo, xhi⟩ := nc x hx
  rw [← hJ] at jc jlo jhi
  obtain ⟨_, -, -, b1, b2, -, -⟩ :=
    LapRnd123Hist.blockOf_spec I.elim hcut S.block (I.lo J) (I.hi J) j jlo jhi
  rw [F_chunk C xc j x xlo xhi]
  change entryValue I.elim.cx _ = 0
  apply LapRnd123Hist.factor_zero
  by_cases c : x < I.hi J
  · have e : x / I.w = J := chunk_of C jc (by omega) c
    rw [e]
    exact lt_of_lt_of_le b2
      (LapRnd123Hist.blockOf_after I.elim hcut S.block (I.lo J) (I.hi J) j x jlo jhi c h)
  · have h1 := LapRnd123Hist.blockOf_lo I.elim hcut S.block (I.lo (x / I.w)) (I.hi (x / I.w)) x xlo
      xhi
    have h2 : J < x / I.w := by
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hw]
      have h3 : I.hi J = J * I.w + I.w := by
        unfold PackedInput.hi at c ⊢
        omega
      rw [Nat.add_mul, one_mul]
      omega
    have h3 : J * I.w + I.w ≤ I.lo (x / I.w) := by
      have h4 := Nat.mul_le_mul_right I.w (show J + 1 ≤ x / I.w by omega)
      rwa [Nat.add_mul, one_mul] at h4
    have h5 : j < J * I.w + I.w := by
      unfold PackedInput.hi at jhi
      omega
    omega

lemma chunk_result (C : Ctx M Lb I site) (i j : ℕ) (hj : j < I.k) (hji : j ≤ i) (hi : i < I.n) :
    ∃ W : PairEntry, (∀ c < nParts I.cx, (W c).1.IsFin ∧ (W c).2.IsFin ∧
        |(W c).2.val| ≤ u * |(W c).1.val|) ∧ (∀ c, (W c).1 = I.residual M Lb (j / I.w) i j c) ∧
      ∃ zs : List ℂ, Hist I.cx ((I.V0 M Lb).entry i j) zs W ∧ zs.sum = Phi M Lb I i j I.k ∧
        (zs.map fun z => ‖z‖).sum ≤ 1 ∧ zs.length ≤ I.rounds := by
  have S := C.sizes
  have hw := S.w0
  have hjn : j < I.n := lt_of_le_of_lt hji hi
  set J := j / I.w with hJdef
  have hJ : J < I.nChunks := by
    rw [hJdef, Nat.div_lt_iff_lt_mul hw]
    exact lt_of_lt_of_le hj (LapRnd123Total.nChunks_mul I S)
  have hlh := lo_hi I S hJ
  have hlo : I.lo J ≤ j := Nat.div_mul_le_self j I.w
  have hhi : j < I.hi J := by
    unfold PackedInput.hi
    have h1 := Nat.div_add_mod j I.w
    have h2 := Nat.mod_lt j hw
    rw [Nat.mul_comm, ← hJdef] at h1
    omega
  have hcut : I.elim.cut = cutFC := rfl
  obtain ⟨_, -, -, a1, -, -, -⟩ :=
    LapRnd123Hist.blockOf_spec I.elim hcut S.block (I.lo J) (I.hi J) j hlo hhi
  have hN := (C.hNR.2.1 i j hj (le_trans a1 hji) hi).1 hji
  rw [← hJdef] at hN
  obtain ⟨hfail, hEntry⟩ := hN
  have v0 := LapRnd123V0.v0_ok C i j hji hi
  have mlo : min I.k (J * I.w) = I.lo J := by
    have : I.lo J = J * I.w := rfl
    omega

  have start : ∃ t, t ≤ 2 ∧ StateOK I.cx t ((I.chunkStart M Lb J).entry i j) ∧
      ∃ z0 : List ℂ, (∀ zs W, Hist I.cx ((I.chunkStart M Lb J).entry i j) zs W →
          Hist I.cx ((I.V0 M Lb).entry i j) (z0 ++ zs) W) ∧
        z0.sum = Phi M Lb I i j (I.lo J) ∧
        (z0.map fun z => ‖z‖).sum ≤ ∑ x ∈ Finset.range (I.lo J),
          ‖entryValue I.cx ((I.F M Lb).entry i x)‖ * ‖entryValue I.cx ((I.F M Lb).entry j x)‖ ∧
        z0.length ≤ 1 := by
    by_cases h0 : J = 0
    · have e : I.chunkStart M Lb J = I.V0 M Lb := by
        unfold PackedInput.chunkStart
        rw [if_pos h0]
      have l0 : I.lo J = 0 := by
        unfold PackedInput.lo
        rw [h0, zero_mul]
      refine ⟨1, by norm_num, e ▸ v0.state, [], fun zs W h => ?_, ?_, ?_, by simp⟩
      · rw [e] at h; exact h
      · rw [l0]; simp [Phi]
      · rw [l0]; simp
    · have hxj : ∀ x < min I.k (J * I.w), x ≤ j := by
        intro x hx
        rw [mlo] at hx
        omega
      have st := acc_entry C i j J hji hi hJ.le hxj
        (fun c hc => hfail c hc (Nat.pos_of_ne_zero h0))
      have e : (I.chunkStart M Lb J).entry i j = fun c =>
          ((I.reconstructed M Lb i j J c).outHi, (I.reconstructed M Lb i j J c).outLo) := by
        unfold PackedInput.chunkStart
        rw [if_neg h0]
        rfl
      rw [mlo, ← e] at st
      refine ⟨2, le_refl _, state_step v0.state st, [Phi M Lb I i j (I.lo J)],
        fun zs W h => ⟨_, st, h⟩, by simp, ?_, by simp⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      unfold Phi
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => le_of_eq ?_)
      exact norm_term i j x
  obtain ⟨t, ht2, hstate, z0, hcomp, hsum0, hnorm0, hlen0⟩ := start
  have hp := pieces_le C hJ j hlo hhi
  have r1 := rounds_ge (I := I) M hJ
  have rb := (rounds_bounds C).2
  have hl : t + (piecesOf I.elim.cut I.elim.block (I.hi J - I.lo J) (I.lo J) (I.hi J) j).length ≤
      2 ^ 24 := by
    change t + (piecesOf cutFC I.block (I.hi J - I.lo J) (I.lo J) (I.hi J) j).length ≤ 2 ^ 24
    omega
  obtain ⟨pre, epre, hch, W, hW, hwords, hres⟩ :=
    LapRnd123Hist.chunk_hist M Lb I.elim C.hO C.hbits C.plan hcut S.block rfl
      (I.chunkStart M Lb J) (I.lo J) (I.hi J) i j hlo hhi hji t hl hstate hEntry
  set b := I.elim.blockOf (I.lo J) (I.hi J) j with hb
  set zs := (pre ++ [b]).map (zp I.elim (I.elim.factorWords M Lb (I.lo J) (I.hi J)) i j) with hzs
  have hb2 : b.2 ≤ I.hi J ∧ j < b.2 := by
    obtain ⟨_, -, -, -, x2, x3, -⟩ :=
      LapRnd123Hist.blockOf_spec I.elim hcut S.block (I.lo J) (I.hi J) j hlo hhi
    exact ⟨x3, x2⟩
  set f : ℕ → ℂ := fun x => ((sg I.neg x : ℝ) : ℂ) * entryValue I.cx ((I.F M Lb).entry i x) *
    conj (entryValue I.cx ((I.F M Lb).entry j x)) with hf
  have ezs : zs = (pre ++ [b]).map fun p => ∑ x ∈ Finset.Ico p.1 p.2, f x := by
    rw [hzs]
    refine List.map_congr_left fun p hp => ?_
    have m := chain_mem hch p hp
    unfold zp
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_Ico] at hx
    have x1 : I.lo J ≤ x := le_trans m.1 hx.1
    have x2 : x < I.hi J := lt_of_lt_of_le hx.2 (le_trans m.2.2 hb2.1)
    change _ = ((sg I.neg x : ℝ) : ℂ) * entryValue I.cx ((I.F M Lb).entry i x) *
      conj (entryValue I.cx ((I.F M Lb).entry j x))
    rw [F_chunk C hJ i x x1 x2, F_chunk C hJ j x x1 x2]
    rfl
  have bk : b.2 ≤ I.k := le_trans hb2.1 hlh.2.1
  have lob : I.lo J ≤ b.2 := le_trans hlo hb2.2.le
  refine ⟨W, hwords, fun c => (hres c).trans rfl, z0 ++ zs, hcomp zs W hW, ?_, ?_, ?_⟩
  · have tail : ∀ x ∈ Finset.Ico b.2 I.k, f x = 0 := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      have z := F_above (M := M) (Lb := Lb) C j hj hJdef x hx.2 (by rw [← hb]; exact hx.1)
      simp only [hf]
      rw [z, map_zero, mul_zero]
    have P : Phi M Lb I i j I.k = ∑ x ∈ Finset.range I.k, f x := rfl
    have P0 : Phi M Lb I i j (I.lo J) = ∑ x ∈ Finset.range (I.lo J), f x := rfl
    rw [List.sum_append, hsum0, ezs, chain_sum_c f _ _ _ hch, P, P0,
      Finset.sum_range_add_sum_Ico _ lob, ← Finset.sum_range_add_sum_Ico f bk,
      Finset.sum_eq_zero tail, add_zero]
  · have nf : ∀ x, ‖f x‖ ≤ ‖entryValue I.cx ((I.F M Lb).entry i x)‖ *
        ‖entryValue I.cx ((I.F M Lb).entry j x)‖ := fun x => le_of_eq (norm_term i j x)
    have h := chain_norm f _ nf _ _ _ hch
    have h2 : (zs.map fun z => ‖z‖).sum ≤ ∑ x ∈ Finset.Ico (I.lo J) b.2,
        ‖entryValue I.cx ((I.F M Lb).entry i x)‖ * ‖entryValue I.cx ((I.F M Lb).entry j x)‖ := by
      rw [ezs, List.map_map]
      exact h
    rw [List.map_append, List.sum_append]
    refine le_trans (add_le_add hnorm0 h2) ?_
    rw [Finset.sum_range_add_sum_Ico _ lob]
    exact cross C i j hi hjn _ bk
  · have e : zs.length = (piecesOf cutFC I.block (I.hi J - I.lo J) (I.lo J) (I.hi J) j).length := by
      rw [hzs, List.length_map, ← epre]
      rfl
    rw [List.length_append]
    omega

lemma rint_close (x : ℝ) : |(rintZ x : ℝ) - x| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have e : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
  unfold rintZ
  rw [abs_le]
  split_ifs with a b c <;> push_cast <;> constructor <;> linarith

lemma word_small (M : ArithModel) (w B : Float64Val) (hB : B.IsFin) (hBv : B.val ≤ (2 : ℝ) ^ (94 : ℤ))
    (hy : fLe (nearestInt128 M w (pow2i 92)).y.abs B) : |w.val| ≤ 8 := by
  obtain ⟨hyf, hyv⟩ := LapRnd123Res.fLe_abs hB hy
  have ey : (nearestInt128 M w (pow2i 92)).y = rintF (M.mul_rn w (pow2i 92)) := rfl
  rw [ey] at hyf hyv
  have hq : (M.mul_rn w (pow2i 92)).IsFin := by
    cases h : M.mul_rn w (pow2i 92) <;> rw [h] at hyf <;> simp [rintF, Float64Val.IsFin] at hyf ⊢
  have hp : pow2i 92 = .finite _ (RoundingBallsAux.isFloat64_zpow 92 (by norm_num) (by norm_num)) :=
    pow2i_eq 92 (by norm_num) (by norm_num)
  have h2 := Rnd141Aux.isFin_mul_rn_args hq
  have hv := Rnd205Main.mul_rn_val M h2.1 h2.2 hq
  have pv : (pow2i 92).val = (2 : ℝ) ^ (92 : ℤ) := by rw [hp]; rfl
  rw [pv] at hv
  set z := w.val * (2 : ℝ) ^ (92 : ℤ) with hz
  have yv : (rintF (M.mul_rn w (pow2i 92))).val = (rintZ (M.mul_rn w (pow2i 92)).val : ℝ) := by
    revert hyf
    cases M.mul_rn w (pow2i 92) with
    | finite x hx =>
      intro hyf
      change (f64 (rintZ x : ℝ)).IsFin at hyf
      change (f64 (rintZ x : ℝ)).val = (rintZ x : ℝ)
      unfold f64 at hyf ⊢
      split_ifs at hyf ⊢
      · rfl
      · exact hyf.elim
    | posInf => exact fun h => h.elim
    | negInf => exact fun h => h.elim
    | nan => exact fun h => h.elim
  rw [yv, hv] at hyv
  have c := rint_close (M.rn z)
  have q : |M.rn z| ≤ (2 : ℝ) ^ (94 : ℤ) + 1 / 2 := by
    have h := abs_sub_abs_le_abs_sub (M.rn z) (rintZ (M.rn z) : ℝ)
    rw [abs_sub_comm] at h
    linarith
  have zb : |z| < (2 : ℝ) ^ (95 : ℤ) := by
    by_contra hc
    push Not at hc
    have big : (2 : ℝ) ^ (94 : ℤ) + 1 / 2 < (2 : ℝ) ^ (95 : ℤ) := by norm_num
    have f95 : IsFloat64 ((2 : ℝ) ^ (95 : ℤ)) :=
      RoundingBallsAux.isFloat64_zpow 95 (by norm_num) (by norm_num)
    have m95 : IsFloat64 (-(2 : ℝ) ^ (95 : ℤ)) := by
      have h := isFloat64_dyadic (-1) 95 (by norm_num) (by norm_num) (by norm_num)
      have e : ((-1 : ℤ) : ℝ) * (2 : ℝ) ^ (95 : ℤ) = -(2 : ℝ) ^ (95 : ℤ) := by
        push_cast; ring
      rwa [e] at h
    have q' := abs_le.mp q
    rcases le_abs.mp hc with h | h
    · have n := M.rn_nearest z _ f95.1
      rw [abs_sub_comm ((2 : ℝ) ^ (95 : ℤ)), abs_of_nonneg (by linarith : 0 ≤ z - (2 : ℝ) ^ (95 : ℤ))]
        at n
      have := (abs_le.mp n).1
      linarith [q'.2]
    · have n := M.rn_nearest z _ m95.1
      rw [abs_of_nonneg (by linarith : 0 ≤ -(2 : ℝ) ^ (95 : ℤ) - z)] at n
      have := (abs_le.mp n).2
      linarith [q'.1]
  rw [hz, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (92 : ℤ))] at zb
  have e : (2 : ℝ) ^ (95 : ℤ) = 8 * (2 : ℝ) ^ (92 : ℤ) := by
    rw [show (95 : ℤ) = 3 + 92 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [e] at zb
  exact (lt_of_mul_lt_mul_right zb (by positivity)).le

lemma rr_result (C : Ctx M Lb I site) (i j : ℕ) (hj : I.k ≤ j) (hji : j ≤ i) (hi : i < I.n) :
    Step I.cx ((I.V0 M Lb).entry i j) ((I.C M Lb).entry i j) (Phi M Lb I i j I.k) ∧
      ∀ c < nParts I.cx, |((I.C M Lb).entry i j c).1.val| ≤ 8 ∧
        |((I.C M Lb).entry i j c).2.val| ≤ 8 := by
  have S := C.sizes
  have hN := C.hNR.2.2.2.1 i j hj hji hi
  have mk : min I.k (I.nChunks * I.w) = I.k := min_eq_left (LapRnd123Total.nChunks_mul I S)
  have hxj : ∀ x < min I.k (I.nChunks * I.w), x ≤ j := by
    intro x hx
    rw [mk] at hx
    omega
  have st := acc_entry C i j I.nChunks hji hi (le_refl _) hxj (fun c hc => (hN c hc).1)
  rw [mk] at st
  refine ⟨st, fun c hc => ?_⟩
  have h := (hN c hc).2
  unfold PackNoReport at h
  dsimp only at h
  obtain ⟨ya, yb, -⟩ := h
  have p94 : (pow2i 94).IsFin ∧ (pow2i 94).val = (2 : ℝ) ^ (94 : ℤ) := by
    rw [pow2i_eq 94 (by norm_num) (by norm_num)]
    exact ⟨trivial, rfl⟩
  have half : (M.mul_rn (pow2i 94) (f64 (1 / 2))).IsFin ∧
      (M.mul_rn (pow2i 94) (f64 (1 / 2))).val ≤ (2 : ℝ) ^ (94 : ℤ) := by
    have hh : IsFloat64 (1 / 2 : ℝ) := by
      have h := isFloat64_dyadic 1 (-1) (by norm_num) (by norm_num) (by norm_num)
      have e : ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rwa [e] at h
    have ev : f64 (1 / 2 : ℝ) = .finite _ hh := dif_pos hh
    have e93 : (2 : ℝ) ^ (94 : ℤ) * (1 / 2) = (2 : ℝ) ^ (93 : ℤ) := by
      rw [show (94 : ℤ) = 93 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    have h93 : IsFloat64 ((pow2i 94).val * (f64 (1 / 2)).val) := by
      rw [p94.2, ev]
      change IsFloat64 ((2 : ℝ) ^ (94 : ℤ) * (1 / 2))
      rw [e93]
      exact RoundingBallsAux.isFloat64_zpow 93 (by norm_num) (by norm_num)
    have h := mul_exact M p94.1 (show (f64 (1 / 2 : ℝ)).IsFin by rw [ev]; trivial) h93
    refine ⟨h.1, ?_⟩
    rw [h.2, p94.2, ev]
    change (2 : ℝ) ^ (94 : ℤ) * (1 / 2) ≤ _
    rw [e93]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact ⟨word_small M _ _ p94.1 (le_of_eq p94.2) ya, word_small M _ _ half.1 half.2 yb⟩

lemma entry_bound (C : Ctx M Lb I site) (i j : ℕ) (hji : j ≤ i) (hi : i < I.n)
    (hW : i = j → j < I.k → |(I.residual M Lb (j / I.w) i j 0).val| ≤ 1) :
    ‖entryValue I.cx ((I.V0 M Lb).entry i j) - Phi M Lb I i j I.k -
        (if I.k ≤ j then entryValue I.cx ((I.C M Lb).entry i j) else 0)‖ ≤
      (if j < I.k then (1 + u) * ∑ c ∈ Finset.range (nParts I.cx),
          |(I.residual M Lb (j / I.w) i j c).val| else 0) +
        30 * (nParts I.cx : ℝ) * (I.rounds : ℝ) * u ^ 2 := by
  have hjn : j < I.n := lt_of_le_of_lt hji hi
  have v0 := LapRnd123V0.v0_ok C i j hji hi
  have P := LapRnd123V0.pre_ok C i j hji hi
  have np := LapRnd123V0.np_pos I.cx
  have np1 : 0 < nParts I.cx := by unfold nParts; split_ifs <;> omega
  have rb := rounds_bounds C
  have rr : (2 : ℝ) ≤ (I.rounds : ℝ) := by exact_mod_cast rb.1
  have u0 := u_pos
  have hu := LapRnd123V0.two_u
  set V := (I.V0 M Lb).entry i j with hV
  set s : ℕ → ℝ := fun c => (V c).1.val + (V c).2.val with hs
  have offpre : ∀ c < nParts I.cx, (i ≠ j ∨ c ≠ 0) → V c = LapRnd123V0.pre M I i j c := v0.off
  have single : ∀ c < nParts I.cx, (i ≠ j ∨ c ≠ 0) →
      |s c| ≤ |(LapRnd123V0.pre M I i j c).1.val + (LapRnd123V0.pre M I i j c).2.val| := by
    intro c hc h
    simp only [hs]
    rw [offpre c hc h]
  have off18 : i ≠ j → ∀ c < nParts I.cx, |s c| ≤ 18 := by
    intro h c hc
    refine le_trans (single c hc (Or.inl h)) (le_trans ?_
      (show 9 * (nParts I.cx : ℝ) ≤ 18 by linarith [np.2]))
    exact le_trans (Finset.single_le_sum (f := fun c => |(LapRnd123V0.pre M I i j c).1.val +
      (LapRnd123V0.pre M I i j c).2.val|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hc)) P.size
  have offsum : i ≠ j → ∑ c ∈ Finset.range (nParts I.cx), |s c| ≤ 9 * (nParts I.cx : ℝ) := by
    intro h
    refine le_trans (Finset.sum_le_sum fun c hc => ?_) P.size
    exact single c (Finset.mem_range.mp hc) (Or.inl h)
  have diag1 : i = j → ∀ c < nParts I.cx, c ≠ 0 → s c = 0 := by
    intro h c hc h0
    have e : c = 1 := by unfold nParts at hc; split_ifs at hc <;> omega
    have hcx : I.cx = true := by
      cases hx : I.cx
      · rw [hx] at hc; simp [nParts] at hc; omega
      · rfl
    have z := P.imag h hcx
    simp only [hs]
    rw [offpre c hc (Or.inr h0), e, z.1, z.2, add_zero]

  set B : ℝ → ℕ → ℝ := fun d c => if i = j then (if c = 0 then d else 1) else |s c| + 1 with hB
  have Bge : ∀ d, 1 ≤ d → ∀ c, 1 ≤ B d c := by
    intro d hd c
    simp only [hB]
    split_ifs
    · exact hd
    · exact le_refl _
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have Ble : ∀ d, d ≤ 100 → ∀ c < nParts I.cx, B d c ≤ 100 := by
    intro d hd c hc
    simp only [hB]
    split_ifs with h h0
    · exact hd
    · norm_num
    · have := off18 h c hc
      linarith
  have Bwords : ∀ d, 1 ≤ d → ∀ c < nParts I.cx,
      |(V c).1.val| + |(V c).2.val| ≤ 2 * |(V c).1.val + (V c).2.val| + B d c := by
    intro d hd c hc
    have h := v0.words c hc
    rw [← hV] at h
    have := Bge d hd c
    linarith
  have Bsum : ∀ d : ℝ, 1 ≤ d → ∀ R : ℝ, 15 ≤ R → d + 11 ≤ R → d + 5 ≤ R →
      ∑ c ∈ Finset.range (nParts I.cx), (B d c + 5) ≤ R * (nParts I.cx : ℝ) := by
    intro d hd R hR hR2 _
    by_cases h : i = j
    · simp only [hB, if_pos h]
      rw [LapRnd123Ent.sum_parts]
      cases hcx : I.cx with
      | false =>
        simp only [nParts, Bool.false_eq_true, if_false, if_true, Nat.cast_one, mul_one, add_zero]
        linarith
      | true =>
        simp only [nParts, if_true, Nat.cast_ofNat, one_ne_zero, if_false]
        linarith
    · simp only [hB, if_neg h]
      have e : ∑ c ∈ Finset.range (nParts I.cx), (|s c| + 1 + 5) =
          (∑ c ∈ Finset.range (nParts I.cx), |s c|) + 6 * (nParts I.cx : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
        ring
      rw [e]
      have h1 := offsum h
      have h2 := mul_le_mul_of_nonneg_right hR (show (0 : ℝ) ≤ (nParts I.cx : ℝ) by linarith [np.1])
      linarith
  by_cases hj : j < I.k
  · rw [if_pos hj, if_neg (not_le.mpr hj), sub_zero]
    obtain ⟨W, hWw, hWres, zs, hist, zsum, znorm, zlen⟩ := chunk_result C i j hj hji hi
    have rb2 := rb.2
    have hb := LapRnd123Hist.hist_bound I.cx V W zs hist (by omega) znorm (B 3) (fun c hc => by
      refine ⟨le_trans zero_le_one (Bge 3 (by norm_num) c), Ble 3 (by norm_num) c hc,
        Bwords 3 (by norm_num) c hc, ?_⟩
      by_cases h : i = j ∧ c = 0
      · obtain ⟨h1, h2⟩ := h
        right
        have e : B 3 c = 3 := by simp only [hB, if_pos h1, if_pos h2]
        obtain ⟨-, -, lo⟩ := hWw c hc
        have big : |(W c).1.val| ≤ 1 := by
          rw [hWres c, h2]
          exact hW h1 hj
        have lo' : |(W c).2.val| ≤ 1 :=
          le_trans lo (le_trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith)) big)
        rw [e]
        exact le_trans (abs_add_le _ _) (by linarith)
      · left
        change |s c| ≤ B 3 c
        simp only [hB]
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ h
        · rw [diag1 h1 c hc h2, abs_zero]; norm_num
        · exact le_add_of_nonneg_right zero_le_one)
    rw [zsum] at hb
    have S15 := Bsum 3 (by norm_num) 15 (by norm_num) (by norm_num) (by norm_num)
    have err : ‖entryValue I.cx W - (entryValue I.cx V - Phi M Lb I i j I.k)‖ ≤
        30 * (nParts I.cx : ℝ) * (I.rounds : ℝ) * u ^ 2 := by
      refine le_trans hb ?_
      have h1 : (zs.length : ℝ) ≤ (I.rounds : ℝ) := by exact_mod_cast zlen
      have h2 : 2 * u ^ 2 * ∑ c ∈ Finset.range (nParts I.cx), (B 3 c + 5) ≤
          2 * u ^ 2 * (15 * (nParts I.cx : ℝ)) :=
        mul_le_mul_of_nonneg_left S15 (by positivity)
      refine le_trans (mul_le_mul h1 h2 ?_ (by positivity)) (le_of_eq (by ring))
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => ?_)
      have := Bge 3 (by norm_num) c
      linarith
    have nW := LapRnd121Entry.norm_le_words I.cx W (I.residual M Lb (j / I.w) i j)
      (fun c hc => (hWw c hc).2.2) (fun c => (hWres c).symm)
    have tri := norm_le_norm_add_norm_sub (entryValue I.cx W)
      (entryValue I.cx V - Phi M Lb I i j I.k)
    linarith
  · have hjk : I.k ≤ j := by omega
    rw [if_neg hj, if_pos hjk, zero_add]
    obtain ⟨st, words⟩ := rr_result C i j hjk hji hi
    set W := (I.C M Lb).entry i j with hWdef
    have znorm : ([Phi M Lb I i j I.k].map fun z => ‖z‖).sum ≤ 1 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      unfold Phi
      refine le_trans (norm_sum_le _ _) (le_trans (le_of_eq
        (Finset.sum_congr rfl fun x _ => norm_term i j x)) ?_)
      exact cross C i j hi hjn _ (le_refl _)
    have hb := LapRnd123Hist.hist_bound I.cx V W [Phi M Lb I i j I.k] ⟨W, st, rfl⟩ (by simp) znorm
      (B 16) (fun c hc => by
      refine ⟨le_trans zero_le_one (Bge 16 (by norm_num) c), Ble 16 (by norm_num) c hc,
        Bwords 16 (by norm_num) c hc, ?_⟩
      by_cases h : i = j ∧ c = 0
      · obtain ⟨h1, h2⟩ := h
        right
        have e : B 16 c = 16 := by simp only [hB, if_pos h1, if_pos h2]
        rw [e]
        obtain ⟨w1, w2⟩ := words c hc
        exact le_trans (abs_add_le _ _) (by linarith)
      · left
        change |s c| ≤ B 16 c
        simp only [hB]
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ h
        · rw [diag1 h1 c hc h2, abs_zero]; norm_num
        · exact le_add_of_nonneg_right zero_le_one)
    have S27 := Bsum 16 (by norm_num) 27 (by norm_num) (by norm_num) (by norm_num)
    have e1 : ([Phi M Lb I i j I.k].sum) = Phi M Lb I i j I.k := by simp
    rw [e1, List.length_singleton, Nat.cast_one, one_mul] at hb
    rw [norm_sub_rev]
    refine le_trans hb (le_trans (mul_le_mul_of_nonneg_left S27 (by positivity)) ?_)
    have h1 : 0 ≤ (nParts I.cx : ℝ) * u ^ 2 := mul_nonneg (by linarith [np.1]) (sq_nonneg _)
    have e2 : 2 * u ^ 2 * (27 * (nParts I.cx : ℝ)) = 54 * ((nParts I.cx : ℝ) * u ^ 2) := by ring
    have e3 : 30 * (nParts I.cx : ℝ) * (I.rounds : ℝ) * u ^ 2 =
        (30 * (I.rounds : ℝ)) * ((nParts I.cx : ℝ) * u ^ 2) := by ring
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_right (by linarith) h1

end NSOrbit.LapRnd123Chunk
