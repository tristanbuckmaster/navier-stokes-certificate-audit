import Audit.holds.EnclosuresCellMaj

/-!
# `holds/enclosures.py`, `HoldErrors._majorants`: the proof

Helper file of `enclosures.lean`. Model and statement: `EnclosuresCellMaj.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.enclosures.HoldErrors.form (Args Jets Entry Upper)
open holds.enclosures.celltree

namespace holds.enclosures

variable {d p J : ℕ}

/-! ## The theorem -/

theorem HoldErrors._majorants.contract : HoldErrors._majorants.Contract := by
  intro M F d p J A jet hasD gamma facts R hR quiet
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have q : (0 : ℝ) ≤ 1 - u := by linarith
  unfold HoldErrors._majorants at hR
  obtain ⟨mrz, hmrz, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨sp, hsp, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨mtx, hmtx, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨jets, hjets, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨sg, hsg, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨amp, hamp, hR⟩ := Prog.mem_bind.1 hR
  rw [Prog.mem_pure] at hR
  subst hR
  obtain ⟨qrz, qtx, qform, qsq, qph, qph', qgam⟩ := quiet
  dsimp only at qrz qtx qform qsq ⊢
  refine ⟨fun nall c => by rw [if_neg nall], fun c hM hc => ?_⟩
  by_cases all : ∀ q, (A.B q).IsFin
  swap
  · rw [if_neg all] at hM; exact hM.elim
  rw [if_pos all] at hM ⊢
  have held : heldB A = A.B := by unfold heldB; exact if_pos all
  obtain ⟨e0, e1, e2, e3⟩ := facts.ellipse all
  have nb : ∀ i, NonNegOrInf (heldB A i) := fun i => by rw [held]; exact facts.B_nonneg i
  have mr := fun k => mono_low M hmrz (nb 2) (nb 3) k
  have mt := fun k => mono_low M hmtx (nb 0) (nb 1) k
  simp only [held] at mr mt
  -- the jets
  have jmem : ∀ n f, CheckedSigned mtx (A.A n f) (jets n f) := fun n f =>
    Prog.mem_any.1 (Prog.mem_each.1 (Prog.mem_each.1 hjets n) f)
  have je0 : ∀ n f, 0 ≤ jetsExact A n f := fun n f => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
      (val_nonneg (facts.A_nonneg n f k))
  have lam0 : (0 : ℝ) ≤ (1 - u) * (1 - 51 / 10 * u) ^ 2 := mul_nonneg q (sq_nonneg _)
  have jlow : ∀ n f, (jets n f).IsFin → (1 - 2500 * u) * jetsExact A n f ≤ (jets n f).val := by
    intro n f jf
    have N : (p + 2) * (p + 2) ≤ 2401 := Nat.mul_le_mul facts.p_le facts.p_le
    have h := (mm_low M (jmem n f) (by omega) (fun k => (mt k).1) (facts.A_nonneg n f) (qtx n f) jf
      (lam := (1 - u) * (1 - 51 / 10 * u) ^ 2)
      (α := fun k => (A.B 0).val ^ flat_left k * (A.B 1).val ^ flat_right k) (fun k => (mt k).2 e0 e1)).1
    refine le_trans ?_ h
    have k1 : 1 - 2402 * u ≤ (1 - u) ^ ((p + 2) * (p + 2) + 1) := by
      refine le_trans ?_ (bern _)
      have : (((p + 2) * (p + 2) + 1 : ℕ) : ℝ) ≤ 2402 := by exact_mod_cast Nat.succ_le_succ N
      have := mul_le_mul_of_nonneg_right this hu0
      linarith
    have k : 1 - 2500 * u ≤ (1 - 2402 * u) * ((1 - u) * (1 - 51 / 10 * u) ^ 2) := by unfold u; norm_num
    exact le_trans (mul_le_mul_of_nonneg_right (k.trans (mul_le_mul_of_nonneg_right k1 lam0)) (je0 n f))
      (le_of_eq (mul_assoc _ _ _))
  refine ⟨fun n f jf => le_trans (mul_le_mul_of_nonneg_right
    (by unfold u; norm_num : (1 : ℝ) - 10 ^ 4 * u ≤ 1 - 2500 * u) (je0 n f)) (jlow n f jf), ?_⟩
  -- the call of `form`
  obtain ⟨bfin, b0, wfin, wcap⟩ := facts.beta
  have gam : (lit M gamma).IsFin ∧ (lit M gamma).val = gamma := by
    have g : (gamma : ℝ) ≤ 100 := by exact_mod_cast facts.gamma_le
    have b : |(gamma : ℝ)| ≤ omegaMax := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact g.trans ((by norm_num : (100 : ℝ) ≤ 2 ^ (7 : ℤ)).trans (two_zpow_le_omegaMax (by norm_num)))
    have l := lit_val M b
    refine ⟨l.1, l.2.trans (rn_of_unbounded M ?_)⟩
    have gz : (gamma : ℤ) ≤ 100 := by exact_mod_cast facts.gamma_le
    have := isFloat64Unbounded_int (n := (gamma : ℤ))
      (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact gz.trans (by norm_num))
    simpa using this
  have sgf := Prog.mem_any.1 hsg (nb 5)
  set a := uArgs M A sg gamma with ha
  set Jt := jetsAt jet float64Zero jets with hJt
  set B := heldArgs A gamma with hB
  set Je := jetsRef A jet with hJe
  have kfin : A.mean = false → a.k.IsFin ∧ 1 ≤ a.k.val := fun m => by
    obtain ⟨kf, k1, _⟩ := facts.k m
    exact ⟨isFin_abs_iff.2 kf, by change 1 ≤ A.k_theta.abs.val; rw [val_abs]; exact k1⟩
  have an : a.NonNegOrInf :=
    ⟨nb 4, nb 5, nb 6, nb 7, nb 8, nb 9, nb 10, sgf.1, nonNegOrInf_abs _, nonNegOrInf_abs _,
      nonNegOrInf_of_fin bfin b0, nonNegOrInf_of_fin gam.1 (by change 0 ≤ (lit M gamma).val; rw [gam.2]; exact Nat.cast_nonneg _)⟩
  have jn : ∀ i j f, NonNegOrInf (Jt i j f) := fun i j f => by
    rw [hJt]; unfold jetsAt
    split_ifs
    exacts [mm_nni M (jmem _ f) (fun k => (mt k).1) (facts.A_nonneg _ f), nonNegOrInf_zero]
  have bv : ∀ i, 0 ≤ (A.B i).val := fun i => val_nonneg (facts.B_nonneg i)
  have Bn : B.Nonneg :=
    ⟨bv 4, bv 5, bv 6, bv 7, bv 8, bv 9, bv 10, pow_nonneg (bv 5) _, abs_nonneg _, abs_nonneg _, b0,
      Nat.cast_nonneg _⟩
  have Jen : ∀ i j f, 0 ≤ Je i j f := fun i j f => by
    rw [hJe]; unfold jetsRef jetsAt
    split_ifs
    exacts [je0 _ _, le_rfl]
  have sup : A.true_field = true → a.Supplies A.mean B := by
    intro tf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; change (A.B 4).val ≤ (heldB A 4).val; rw [held]
    · intro _; change (A.B 5).val ≤ (heldB A 5).val; rw [held]
    · intro _; change (A.B 6).val ≤ (heldB A 6).val; rw [held]
    · intro _; change (A.B 7).val ≤ (heldB A 7).val; rw [held]
    · intro _; change (A.B 8).val ≤ (heldB A 8).val; rw [held]
    · intro _; change (A.B 9).val ≤ (heldB A 9).val; rw [held]
    · intro _; change (A.B 10).val ≤ (heldB A 10).val; rw [held]
    · intro sf
      have err := (sgf.2 sf).2 (qgam tf)
      rw [held, abs_le] at err
      change (1 - 5 * u) * (A.B 5).val ^ gamma ≤ sg.val
      linarith [err.1]
    · intro _; change |A.w_phase.val| ≤ A.w_phase.abs.val; rw [val_abs]
    · intro m
      obtain ⟨kf, k1, k4⟩ := facts.k m
      exact ⟨isFin_abs_iff.2 kf, val_abs _, k1, k4⟩
    · intro _; exact le_rfl
    · intro _; change (gamma : ℝ) ≤ (lit M gamma).val; rw [gam.2]
  have Jlow : ∀ i j f, (Jt i j f).IsFin → (1 - 2500 * u) * Je i j f ≤ (Jt i j f).val := fun i j f => by
    rw [hJt, hJe]; unfold jetsRef jetsAt
    split_ifs
    exacts [jlow _ f, fun _ => by rw [mul_zero, val_float64Zero]]
  have rho0 : (0 : ℝ) ≤ 1 - 2500 * u := by linarith
  have rho1 : 1 - 2500 * u ≤ 1 := by linarith
  have ge := fun tf => F.run_ge A.mean a Jt B Je _ Bn Jen rho0 rho1 an jn (sup tf) Jlow
  have nn := F.run_nonneg A.mean a Jt an kfin jn
  have FUn := F.FU_nonneg A.mean B Je Bn Jen
  set out := F.run A.mean a Jt with hout
  -- the last product
  have args := mul_rn_isFin_args M hM
  set k := M.add_rn float64One (lit M (1 / 10 ^ 9)) with hk
  have litk := lit_val M (x := 1 / 10 ^ 9) (by
    rw [abs_of_pos (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax)
  have lrn : (1 - u) * (1 / 10 ^ 9) ≤ (lit M (1 / 10 ^ 9)).val := by
    rw [litk.2]
    have e := rn_rel_err_pos M (x := 1 / 10 ^ 9)
      (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -30)) (by norm_num))
    rw [abs_le] at e
    linarith [e.1]
  have kv : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 9)) ≤ k.val := by
    have rel := add_rn_rel_err M args.2
    have l0 : 0 ≤ (lit M (1 / 10 ^ 9)).val := le_trans (mul_nonneg q (by norm_num)) lrn
    rw [val_float64One, abs_of_nonneg (show 0 ≤ 1 + (lit M (1 / 10 ^ 9)).val by linarith), abs_le] at rel
    have h2 : 1 + (1 - u) * (1 / 10 ^ 9) ≤ 1 + (lit M (1 / 10 ^ 9)).val := by linarith
    refine le_trans (mul_le_mul_of_nonneg_left h2 q) ?_
    rw [← hk] at rel
    linarith [rel.1]
  have k1 : 1 ≤ k.val := le_trans (by unfold u; norm_num) kv
  have last : ∀ (maj : Float64Val) (Mo : ℝ), 0 ≤ Mo → (1 - 5001 * u) * Mo ≤ maj.val →
      (maj.val = 0 ∨ (2 : ℝ) ^ (-1004 : ℤ) ≤ maj.val) → (M.mul_rn maj k).IsFin →
      (1 + 99 / 10 ^ 11) * Mo ≤ (M.mul_rn maj k).val := by
    intro maj Mo Mo0 low z fin
    have c1 : (0 : ℝ) ≤ 1 - 5001 * u := by linarith
    have c2 : (0 : ℝ) ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 9)) :=
      mul_nonneg q (by have := mul_nonneg q (show (0 : ℝ) ≤ 1 / 10 ^ 9 by norm_num); linarith)
    have h := (mul_step M fin (α := (2 : ℝ) ^ (-1004 : ℤ)) (β := 1) (zpow_pos two_pos _) one_pos z k1
      (by rw [mul_one]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)) (mul_nonneg c1 Mo0) c2 low kv).1
    refine le_trans ?_ h
    have num : (1 : ℝ) + 99 / 10 ^ 11
        ≤ (1 - u) * ((1 - 5001 * u) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 9)))) := by unfold u; norm_num
    exact le_trans (mul_le_mul_of_nonneg_right num Mo0) (le_of_eq (by ring))
  -- the spline part
  have smem : ∀ c, CheckedSigned mrz (A.Sa c) (sp c) := fun c => Prog.mem_any.1 (Prog.mem_each.1 hsp c)
  have sp0 : ∀ c, 0 ≤ splineExact A c := fun c => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) (facts.Sa c k).2
  have splow : ∀ c, (sp c).IsFin → (1 - 200 * u) * splineExact A c ≤ (sp c).val ∧
      ((sp c).val = 0 ∨ (2 : ℝ) ^ (-1004 : ℤ) ≤ (sp c).val) := by
    intro c sf
    have N : (d + 1) * (d + 1) ≤ 169 := Nat.mul_le_mul (Nat.succ_le_succ facts.d_le) (Nat.succ_le_succ facts.d_le)
    have h := mm_low M (smem c) (by omega) (fun k => (mr k).1)
      (fun k => nonNegOrInf_of_fin (facts.Sa c k).1 (facts.Sa c k).2) (qrz c) sf
      (lam := (1 - u) * (1 - 51 / 10 * u) ^ 2)
      (α := fun k => (A.B 2).val ^ flat_left k * (A.B 3).val ^ flat_right k) (fun k => (mr k).2 e2 e3)
    refine ⟨le_trans ?_ h.1, h.2⟩
    have k1 : 1 - 170 * u ≤ (1 - u) ^ ((d + 1) * (d + 1) + 1) := by
      refine le_trans ?_ (bern _)
      have : (((d + 1) * (d + 1) + 1 : ℕ) : ℝ) ≤ 170 := by exact_mod_cast Nat.succ_le_succ N
      have := mul_le_mul_of_nonneg_right this hu0
      linarith
    have k : 1 - 200 * u ≤ (1 - 170 * u) * ((1 - u) * (1 - 51 / 10 * u) ^ 2) := by unfold u; norm_num
    exact le_trans (mul_le_mul_of_nonneg_right (k.trans (mul_le_mul_of_nonneg_right k1 lam0)) (sp0 c))
      (le_of_eq (mul_assoc _ _ _))
  have spOnly : ∀ c, (sp c).IsFin → (1 - 5001 * u) * splineExact A c ≤ (sp c).val := fun c sf =>
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (sp0 c)) (splow c sf).1
  -- the sum of the two parts
  have both : ∀ (c : Fin 2) (term : Float64Val) (T : ℝ), 0 ≤ T → (M.add_rn (sp c) term).IsFin →
      (term.IsFin → (1 - 5000 * u) * T ≤ term.val ∧ (term.val = 0 ∨ (2 : ℝ) ^ (-1004 : ℤ) ≤ term.val)) →
      (1 - 5001 * u) * (splineExact A c + T) ≤ (M.add_rn (sp c) term).val ∧
        ((M.add_rn (sp c) term).val = 0 ∨ (2 : ℝ) ^ (-1004 : ℤ) ≤ (M.add_rn (sp c) term).val) := by
    intro c term T T0 fin ht
    have af := add_rn_isFin_args M fin
    obtain ⟨sl, sz⟩ := splow c af.1
    obtain ⟨tl, tz⟩ := ht af.2
    obtain ⟨al, az⟩ := add_step M fin (isFloat64Unbounded_zpow (by norm_num)) (zpow_pos two_pos _) sz tz
    refine ⟨le_trans ?_ al, az⟩
    have h1 : (1 - 5000 * u) * splineExact A c ≤ (sp c).val :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (sp0 c)) sl
    have num : (1 : ℝ) - 5001 * u ≤ (1 - u) * (1 - 5000 * u) := by unfold u; norm_num
    refine le_trans (mul_le_mul_of_nonneg_right num (add_nonneg (sp0 c) T0)) ?_
    rw [mul_assoc, mul_add (1 - 5000 * u)]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 tl) q
  -- `form`'s part
  set lam := (1 - 100 * u) * (1 - 2500 * u) with hlam
  have lam00 : 0 ≤ lam := mul_nonneg (by linarith) rho0
  have rootG : A.true_field = true → ∀ {n : ℕ}, n ≤ 9 → ∀ e : Fin n → Entry, (∀ i, Computed hasD (e i)) →
      (root_of_squares M fun i => out (e i)).IsFin →
      (1 - 10 * u) * (lam * Real.sqrt (∑ i, F.FU A.mean B Je (e i) ^ 2))
        ≤ (root_of_squares M fun i => out (e i)).val ∧
      ((root_of_squares M fun i => out (e i)).val = 0 ∨
        (2 : ℝ) ^ (-503 : ℤ) ≤ (root_of_squares M fun i => out (e i)).val) := by
    intro tf n hn e he h
    obtain ⟨fin, low, z⟩ := root_low M hn (fun i => out (e i)) (fun i => nn (e i))
      (fun i => qsq tf (e i) (he i)) h
    refine ⟨le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) low, z⟩
    have hx : ∀ i, lam * F.FU A.mean B Je (e i) ≤ (out (e i)).val := fun i => by
      have := ge tf (e i) (qform tf (e i) (he i)) (fin i)
      rwa [hlam, mul_assoc]
    have e1' : lam * Real.sqrt (∑ i, F.FU A.mean B Je (e i) ^ 2)
        = Real.sqrt (∑ i, (lam * F.FU A.mean B Je (e i)) ^ 2) := by
      simp only [mul_pow]
      rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq lam00]
    rw [e1']
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (mul_nonneg lam00 (FUn _)) (hx i) 2)
  set rad := clamp_floor (M.add_rn (heldB A 6) (heldB A 7)) float64One with hrad
  set G := max 1 ((A.B 6).val + (A.B 7).val) with hG
  have G1 : 1 ≤ G := le_max_left _ _
  have radf : rad.IsFin → (1 - u) * G ≤ rad.val ∧ 1 ≤ rad.val := fun h => by
    have w := rad_low M (nb 6) (nb 7) h
    change (1 - u) * max 1 ((A.B 6).val + (A.B 7).val)
        ≤ (clamp_floor (M.add_rn (heldB A 6) (heldB A 7)) float64One).val ∧
      1 ≤ (clamp_floor (M.add_rn (heldB A 6) (heldB A 7)) float64One).val
    rw [held] at w ⊢
    exact w
  set E := |A.w_phase.val| * |A.beta.val| * (A.B 11).val with hE
  have ampf : A.true_field = true → amp.IsFin →
      (1 - 1600 * u) * Real.exp E ≤ amp.val ∧ 1 / 2 ≤ amp.val := fun tf h => by
    have cap : A.w_phase.abs.val * A.beta.abs.val ≤ 2000 := by rw [val_abs, val_abs]; linarith
    have w := (amp_low M hamp (nonNegOrInf_abs _) (nonNegOrInf_abs _) (nb 11) cap (qph tf) (qph' tf) h).2
    rwa [val_abs, val_abs, held] at w
  have t0 : (0 : ℝ) < 2 ^ (-503 : ℤ) := zpow_pos two_pos _
  have s16 : (2 : ℝ) ^ (-503 : ℤ) / 16 = 2 ^ (-507 : ℤ) := by
    rw [show (-507 : ℤ) = -503 + -4 by norm_num, zpow_add₀ two_ne_zero,
      show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num, mul_one_div]
  have tbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-503 : ℤ) / 16 := by
    rw [s16]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have tsmall : (2 : ℝ) ^ (-1004 : ℤ) ≤ 2 ^ (-503 : ℤ) / 16 := by
    rw [s16]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  set t := (2 : ℝ) ^ (-503 : ℤ) with ht
  have c10 : (0 : ℝ) ≤ 1 - 10 * u := by linarith
  have c16 : (0 : ℝ) ≤ 1 - 1600 * u := by linarith
  have G0 : 0 ≤ (1 - u) * G := mul_nonneg q (by linarith)
  have amp0 : 0 ≤ (1 - 1600 * u) * Real.exp E := mul_nonneg c16 (Real.exp_pos _).le
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · have Mj : majorantJet F A jet gamma 0 = splineExact A 0 +
        if A.true_field then Real.sqrt (∑ i, F.FU A.mean B Je (.inl i) ^ 2) * G * Real.exp E else 0 := by
      unfold majorantJet majorantExact
      rw [if_pos (rfl : (0 : Fin 2) = 0)]
      try rfl
    rw [Mj]
    by_cases tf : A.true_field = true
    swap
    · have ncond : ¬(A.true_field = true ∧ ((0 : Fin 2) = 0 ∨ hasD = true)) := fun h => tf h.1
      rw [if_neg ncond] at hM args ⊢
      rw [if_neg tf, add_zero]
      exact last _ _ (sp0 0) (spOnly 0 args.1) (splow 0 args.1).2 hM
    rw [if_pos tf]
    have ycond : A.true_field = true ∧ ((0 : Fin 2) = 0 ∨ hasD = true) := ⟨tf, Or.inl rfl⟩
    rw [if_pos ycond] at hM args ⊢
    try rw [if_pos (rfl : (0 : Fin 2) = 0)] at hM
    try rw [if_pos (rfl : (0 : Fin 2) = 0)] at args
    try rw [if_pos (rfl : (0 : Fin 2) = 0)]
    set S := Real.sqrt (∑ i, F.FU A.mean B Je (.inl i) ^ 2) with hS
    have S0 : 0 ≤ S := Real.sqrt_nonneg _
    have T0 : 0 ≤ S * G * Real.exp E := mul_nonneg (mul_nonneg S0 (by linarith)) (Real.exp_pos _).le
    obtain ⟨al, az⟩ := both 0 _ _ T0 args.1 (fun tf' => by
      have f1 := mul_rn_isFin_args M tf'
      have f2 := mul_rn_isFin_args M f1.1
      obtain ⟨rl, rz⟩ := rootG tf (by norm_num : 3 ≤ 9) Sum.inl (fun _ h => by simp at h) f2.1
      obtain ⟨dl, d1⟩ := radf f2.2
      obtain ⟨pl, p1⟩ := ampf tf f1.2
      have r0 : 0 ≤ (1 - 10 * u) * (lam * S) := mul_nonneg c10 (mul_nonneg lam00 S0)
      obtain ⟨m1, z1⟩ := mul_step M f1.1 t0 one_pos rz d1 (by linarith) r0 G0 rl dl
      obtain ⟨m2, z2⟩ := mul_step M tf' (α := t * 1 / 2) (β := 1 / 2) (by linarith) (by norm_num) z1 p1
        (by linarith) (mul_nonneg q (mul_nonneg r0 G0)) amp0 m1 pl
      refine ⟨le_trans ?_ m2, z2.imp id (fun w => le_trans (by linarith) w)⟩
      have num : (1 : ℝ) - 5000 * u ≤ (1 - u) * ((1 - u) * ((1 - 10 * u) * ((1 - 100 * u) * (1 - 2500 * u))
          * (1 - u)) * (1 - 1600 * u)) := by unfold u; norm_num
      exact le_trans (mul_le_mul_of_nonneg_right num T0) (le_of_eq (by rw [hlam]; ring)))
    exact last _ _ (add_nonneg (sp0 0) T0) al az hM
  · have hD : hasD = true := hc.resolve_left (by decide)
    have Mj : majorantJet F A jet gamma 1 = splineExact A 1 +
        if A.true_field then Real.sqrt (∑ k, F.FU A.mean B Je (D_entry k) ^ 2) * G ^ 2 * Real.exp E else 0 := by
      unfold majorantJet majorantExact
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
      try rfl
    rw [Mj]
    by_cases tf : A.true_field = true
    swap
    · have ncond : ¬(A.true_field = true ∧ ((1 : Fin 2) = 0 ∨ hasD = true)) := fun h => tf h.1
      rw [if_neg ncond] at hM args ⊢
      rw [if_neg tf, add_zero]
      exact last _ _ (sp0 1) (spOnly 1 args.1) (splow 1 args.1).2 hM
    rw [if_pos tf]
    have ycond : A.true_field = true ∧ ((1 : Fin 2) = 0 ∨ hasD = true) := ⟨tf, Or.inr hD⟩
    rw [if_pos ycond] at hM args ⊢
    try rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at hM
    try rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at args
    try rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
    set S := Real.sqrt (∑ k, F.FU A.mean B Je (D_entry k) ^ 2) with hS
    have S0 : 0 ≤ S := Real.sqrt_nonneg _
    have T0 : 0 ≤ S * G ^ 2 * Real.exp E := mul_nonneg (mul_nonneg S0 (sq_nonneg _)) (Real.exp_pos _).le
    obtain ⟨al, az⟩ := both 1 _ _ T0 args.1 (fun tf' => by
      have f1 := mul_rn_isFin_args M tf'
      have f2 := mul_rn_isFin_args M f1.1
      have f3 := mul_rn_isFin_args M f2.1
      obtain ⟨rl, rz⟩ := rootG tf (by norm_num : 3 * 3 ≤ 9) D_entry (fun _ _ => hD) f3.1
      obtain ⟨dl, d1⟩ := radf f3.2
      obtain ⟨pl, p1⟩ := ampf tf f1.2
      have r0 : 0 ≤ (1 - 10 * u) * (lam * S) := mul_nonneg c10 (mul_nonneg lam00 S0)
      obtain ⟨m1, z1⟩ := mul_step M f2.1 t0 one_pos rz d1 (by linarith) r0 G0 rl dl
      obtain ⟨m2, z2⟩ := mul_step M f1.1 (α := t * 1 / 2) (β := 1) (by linarith) one_pos z1 d1
        (by linarith) (mul_nonneg q (mul_nonneg r0 G0)) G0 m1 dl
      obtain ⟨m3, z3⟩ := mul_step M tf' (α := t * 1 / 2 * 1 / 2) (β := 1 / 2) (by linarith) (by norm_num) z2 p1
        (by linarith) (mul_nonneg q (mul_nonneg (mul_nonneg q (mul_nonneg r0 G0)) G0)) amp0 m2 pl
      refine ⟨le_trans ?_ m3, z3.imp id (fun w => le_trans (by linarith) w)⟩
      have num : (1 : ℝ) - 5000 * u ≤ (1 - u) * ((1 - u) * ((1 - u) * ((1 - 10 * u)
          * ((1 - 100 * u) * (1 - 2500 * u)) * (1 - u)) * (1 - u)) * (1 - 1600 * u)) := by unfold u; norm_num
      exact le_trans (mul_le_mul_of_nonneg_right num T0) (le_of_eq (by rw [hlam]; ring)))
    exact last _ _ (add_nonneg (sp0 1) T0) al az hM

/-- No `M` is below 0, and none is `-∞`. No event of the monitor is assumed. The next step of `cell_errors`
(`cell_errors.test.Contract`) takes this. -/
theorem HoldErrors._majorants.nonneg (M : ArithModel) (F : Upper M) (A : MajorantArgs d p J)
    (jet : Fin J → Fin 3 × Fin 3) (hasD : Bool) (gamma : ℕ) (facts : MajorantFacts A gamma) (R : MajorantRun d p J)
    (hR : R ∈ HoldErrors._majorants M F A jet hasD gamma) (c : Fin 2) : NonNegOrInf (R.M c) := by
  unfold HoldErrors._majorants at hR
  obtain ⟨mrz, hmrz, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨sp, hsp, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨mtx, hmtx, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨jets, hjets, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨sg, hsg, hR⟩ := Prog.mem_bind.1 hR
  obtain ⟨amp, hamp, hR⟩ := Prog.mem_bind.1 hR
  rw [Prog.mem_pure] at hR
  subst hR
  dsimp only
  by_cases all : ∀ q, (A.B q).IsFin
  swap
  · rw [if_neg all]; exact ⟨by simp, fun h => h.elim⟩
  rw [if_pos all]
  have held : heldB A = A.B := by unfold heldB; exact if_pos all
  have nb : ∀ i, NonNegOrInf (heldB A i) := fun i => by rw [held]; exact facts.B_nonneg i
  have mr := fun k => (mono_low M hmrz (nb 2) (nb 3) k).1
  have mt := fun k => (mono_low M hmtx (nb 0) (nb 1) k).1
  have spn : ∀ c, NonNegOrInf (sp c) := fun c => mm_nni M (Prog.mem_any.1 (Prog.mem_each.1 hsp c)) mr
    (fun k => nonNegOrInf_of_fin (facts.Sa c k).1 (facts.Sa c k).2)
  have jetn : ∀ n f, NonNegOrInf (jets n f) := fun n f =>
    mm_nni M (Prog.mem_any.1 (Prog.mem_each.1 (Prog.mem_each.1 hjets n) f)) mt (facts.A_nonneg n f)
  have sgn := (Prog.mem_any.1 hsg (nb 5)).1
  obtain ⟨bfin, b0, -, -⟩ := facts.beta
  have gam : NonNegOrInf (lit M gamma) := models.cell_models.nonNegOrInf_round M (Nat.cast_nonneg _)
  have kfin : A.mean = false → (uArgs M A sg gamma).k.IsFin ∧ 1 ≤ (uArgs M A sg gamma).k.val := fun m => by
    obtain ⟨kf, k1, _⟩ := facts.k m
    exact ⟨isFin_abs_iff.2 kf, by change 1 ≤ A.k_theta.abs.val; rw [val_abs]; exact k1⟩
  have an : (uArgs M A sg gamma).NonNegOrInf :=
    ⟨nb 4, nb 5, nb 6, nb 7, nb 8, nb 9, nb 10, sgn, nonNegOrInf_abs _, nonNegOrInf_abs _,
      nonNegOrInf_of_fin bfin b0, gam⟩
  have outn := F.run_nonneg A.mean _ (jetsAt jet float64Zero jets) an kfin (fun i j f => by
    unfold jetsAt
    split_ifs
    exacts [jetn _ f, nonNegOrInf_zero])
  have rootn : ∀ {n : ℕ} (x : Fin n → Float64Val), (∀ i, NonNegOrInf (x i)) → NonNegOrInf (root_of_squares M x) := by
    intro n x hx
    have fold : ∀ (l : List (Fin n)) (s0 : Float64Val), NonNegOrInf s0 →
        NonNegOrInf (List.foldl (fun s c => M.add_rn s (M.mul_rn (x c) (x c))) s0 l) := by
      intro l
      induction l with
      | nil => intro s0 h; exact h
      | cons a tl ih =>
        intro s0 h
        exact ih _ (nonNegOrInf_add_rn M h (nonNegOrInf_mul_rn M (hx a) (hx a)))
    exact sqrt_nni M (fold _ _ nonNegOrInf_zero)
  have radn : NonNegOrInf (clamp_floor (M.add_rn (heldB A 6) (heldB A 7)) float64One) := by
    unfold clamp_floor
    split_ifs
    exacts [nonNegOrInf_one, nonNegOrInf_add_rn M (nb 6) (nb 7)]
  have ampn := (Prog.mem_any.1 hamp (nonNegOrInf_mul_rn M
    (nonNegOrInf_mul_rn M (nonNegOrInf_abs _) (nonNegOrInf_abs _)) (nb 11))).1
  have kn : NonNegOrInf (M.add_rn float64One (lit M (1 / 10 ^ 9))) :=
    nonNegOrInf_add_rn M nonNegOrInf_one (models.cell_models.nonNegOrInf_round M (by positivity))
  refine nonNegOrInf_mul_rn M ?_ kn
  split_ifs
  · exact nonNegOrInf_add_rn M (spn c) (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (rootn _ fun _ => outn _) radn) ampn)
  · exact nonNegOrInf_add_rn M (spn c)
      (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (rootn _ fun _ => outn _) radn) radn) ampn)
  · exact spn c

/-! ## A result exists, and the assumptions hold together -/

lemma torch_pow_exists (x : Float64Val) (e : ℕ) : ∃ r, r ∈ torch_pow x e :=
  ⟨.posInf, fun _ => ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩⟩

lemma monomials_exists (M : ArithModel) (n : ℕ) (a b : Float64Val) : ∃ m, m ∈ monomials M n a b :=
  Prog.exists_each fun _ => Prog.exists_bind (torch_pow_exists _ _) fun _ _ =>
    Prog.exists_bind (torch_pow_exists _ _) fun _ _ => Prog.exists_pure _

theorem HoldErrors._majorants.exists_result (M : ArithModel) (F : Upper M) (A : MajorantArgs d p J)
    (jet : Fin J → Fin 3 × Fin 3) (hasD : Bool) (gamma : ℕ) : ∃ R, R ∈ HoldErrors._majorants M F A jet hasD gamma := by
  have inf : ∀ x : Float64Val, x = .posInf → NonNegOrInf x ∧ ¬x.IsFin := fun x h => by
    subst h; exact ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩
  have pg : ∀ x e, ∃ r, r ∈ torch_pow_gamma x e := fun _ _ =>
    ⟨.posInf, fun _ => ⟨(inf _ rfl).1, fun h => h.elim⟩⟩
  have ex : ∀ x, ∃ r, r ∈ torch_exp x := fun _ => ⟨.posInf, fun _ => ⟨(inf _ rfl).1, fun h => h.elim⟩⟩
  have mm : ∀ {n : ℕ}, 0 < n → ∀ a b : Fin n → Float64Val,
      ∃ r, r ∈ Prog.any fun r => CheckedSigned a b r := fun hn a b => mm_exists M hn a b
  unfold HoldErrors._majorants
  refine Prog.exists_bind (monomials_exists M _ _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => mm (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) _ _)
    fun _ _ => ?_
  refine Prog.exists_bind (monomials_exists M _ _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ =>
    mm (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) _ _) fun _ _ => ?_
  refine Prog.exists_bind (pg _ _) fun _ _ => ?_
  refine Prog.exists_bind (ex _) fun _ _ => ?_
  exact Prog.exists_pure _

/-- A `form` that returns zeros. It serves only the example that the assumptions hold together. -/
noncomputable def zeroUpper (M : ArithModel) : Upper M where
  run := fun _ _ _ _ => float64Zero
  quiet := fun _ _ _ _ => True
  FU := fun _ _ _ _ => 0
  exact := fun _ _ _ _ => 0
  run_nonneg := by intros; exact nonNegOrInf_zero
  FU_nonneg := by intros; exact le_rfl
  FU_mono := by intros; exact le_rfl
  FU_smul := by intros; exact (mul_zero _).symm
  run_ge := by intros; simp [val_float64Zero]
  field := by intros; simp

/-- `d = 0`, `p = 0`, one jet, true field, a call in which `M` of the vector is finite and there is no event. -/
example (M : ArithModel) : ∃ (A : MajorantArgs 0 0 1) (R : MajorantRun 0 0 1), MajorantFacts A 0 ∧
    R ∈ HoldErrors._majorants M (zeroUpper M) A (fun _ => (0, 0)) false 0 ∧
    MajorantQuiet M (zeroUpper M) A (fun _ => (0, 0)) false 0 R ∧ (R.M 0).IsFin := by
  let A : MajorantArgs 0 0 1 :=
    ⟨fun _ => float64One, fun _ _ => float64Zero, fun _ _ _ => float64Zero, true, true, float64One, float64Zero,
      float64Zero⟩
  have held : heldB A = fun _ => float64One := by unfold heldB; split_ifs <;> rfl
  have fin1 : float64One.IsFin := isFin_float64One
  have fin0 : float64Zero.IsFin := isFin_float64Zero
  have zm : ∀ b : Float64Val, b.IsFin → M.mul_rn float64Zero b = float64Zero := fun b bf => by
    rw [mul_rn_finite M fin0 bf, val_float64Zero, zero_mul, round_zero]
  have rep2 : IsFloat64Unbounded ((2 : ℝ)) := by
    have := isFloat64Unbounded_zpow (e := 1) (by norm_num); simpa using this
  have small : (1 : ℝ) ≤ omegaMax := one_le_omegaMax
  have big2 : (2 : ℝ) ≤ omegaMax :=
    (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)).trans (two_zpow_le_omegaMax (by norm_num))
  -- the numbers of the run
  have one_fin : (M.mul_rn float64One float64One).IsFin ∧ (M.mul_rn float64One float64One).val = 1 := by
    have e : M.mul_rn float64One float64One = roundRNVal M.rn M.rn_mem 1 := by
      rw [mul_rn_finite M fin1 fin1, val_float64One, mul_one]
    have f : (roundRNVal M.rn M.rn_mem 1).IsFin :=
      (roundRNVal_isFin_iff M).2 (by rw [rn_of_unbounded M isFloat64Unbounded_one, abs_one]; exact small)
    rw [e]; exact ⟨f, by rw [roundRNVal_val M f, rn_of_unbounded M isFloat64Unbounded_one]⟩
  set m := M.mul_rn float64One float64One with hm
  have mono : ∀ n, (fun _ : Fin (n * n) => m) ∈ monomials M n float64One float64One := by
    intro n
    refine Prog.mem_each.2 fun k => ?_
    have p1 : ∀ e, float64One ∈ torch_pow float64One e := fun e _ =>
      ⟨nonNegOrInf_one, fun _ => ⟨fun _ => fin1, fun _ => by
        rw [val_float64One, one_pow, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) u_nonneg) zero_le_one⟩⟩
    exact Prog.mem_bind.2 ⟨_, p1 _, Prog.mem_bind.2 ⟨_, p1 _, rfl⟩⟩
  have mmz : ∀ {n : ℕ}, 0 < n → CheckedSigned (fun _ : Fin n => m) (fun _ => float64Zero) float64Zero := by
    intro n hn
    obtain ⟨r, hr⟩ := mm_exists M hn (fun _ => m) (fun _ => float64Zero)
    have : r = float64Zero := mm_zero M hr (fun _ => one_fin.1) (fun _ => fin0) (fun _ => by
      rw [val_float64Zero, mul_zero])
    rwa [this] at hr
  have sg1 : float64One ∈ torch_pow_gamma float64One 0 := fun _ =>
    ⟨nonNegOrInf_one, fun _ => ⟨fun h => absurd rfl h, fun _ => by
      rw [val_float64One, pow_zero, sub_self, abs_zero, mul_one]
      exact mul_nonneg (by norm_num) u_nonneg⟩⟩
  have az : float64Zero.abs = float64Zero :=
    eq_of_isFin_val (isFin_abs_iff.2 fin0) fin0 (by rw [val_abs, val_float64Zero, abs_zero])
  have arg : M.mul_rn (M.mul_rn float64Zero.abs float64Zero.abs) float64One = float64Zero := by
    rw [az, zm _ fin0, zm _ fin1]
  have amp1 : float64One ∈ torch_exp (M.mul_rn (M.mul_rn float64Zero.abs float64Zero.abs) float64One) := fun _ =>
    ⟨nonNegOrInf_one, fun _ => by
      rw [arg]
      refine ⟨fin0, ?_⟩
      rw [val_float64Zero, val_float64One, Real.exp_zero, sub_self, abs_zero, mul_one]
      exact mul_nonneg (by norm_num) u_nonneg⟩
  have zz : M.add_rn float64Zero float64Zero = float64Zero := by
    rw [add_rn_finite M fin0 fin0, val_float64Zero, add_zero, round_zero]
  have sq0 : M.sqrt_rn float64Zero = float64Zero := by
    have e : M.sqrt_rn float64Zero = roundRNVal M.rn M.rn_mem (Real.sqrt 0) := by
      rw [M.sqrt_rn_eq]
      change (if (0 : ℝ) ≤ 0 then _ else _) = _
      rw [if_pos le_rfl]
    rw [e, Real.sqrt_zero, round_zero]
  have root0 : root_of_squares M (fun _ : Fin 3 => float64Zero) = float64Zero := by
    have f : ∀ l : List (Fin 3), List.foldl (fun s _ => M.add_rn s (M.mul_rn float64Zero float64Zero)) float64Zero l
        = float64Zero := by
      intro l
      induction l with
      | nil => rfl
      | cons _ tl ih =>
        have e : M.add_rn float64Zero (M.mul_rn float64Zero float64Zero) = float64Zero := by rw [zm _ fin0, zz]
        rw [List.foldl_cons]
        exact (congrArg (fun z => List.foldl (fun s (_ : Fin 3) =>
          M.add_rn s (M.mul_rn float64Zero float64Zero)) z tl) e).trans ih
    change M.sqrt_rn (List.foldl (fun s (_ : Fin 3) => M.add_rn s (M.mul_rn float64Zero float64Zero)) float64Zero
      (List.finRange 3)) = float64Zero
    rw [f, sq0]
  set rad := clamp_floor (M.add_rn float64One float64One) float64One with hrad
  have radf : rad.IsFin := by
    have f : (M.add_rn float64One float64One).IsFin := by
      rw [add_rn_finite M fin1 fin1, val_float64One, one_add_one_eq_two]
      exact (roundRNVal_isFin_iff M).2 (by rw [rn_of_unbounded M rep2, abs_two]; exact big2)
    rw [hrad]; unfold clamp_floor; split_ifs
    exacts [fin1, f]
  set l := lit M (1 / 10 ^ 9) with hl
  have kf : (M.add_rn float64One l).IsFin := by
    have lv := lit_val M (x := 1 / 10 ^ 9) (by rw [abs_of_pos (by norm_num)]; exact le_trans (by norm_num) small)
    have l0 : 0 ≤ l.val := by rw [hl, lv.2]; exact rn_nonneg M (by norm_num)
    have l1 : l.val ≤ 1 := by
      rw [hl, lv.2]; exact rn_le_of_le M isFloat64Unbounded_one (by norm_num)
    have lf : l.IsFin := lv.1
    rw [add_rn_finite M fin1 lf, val_float64One]
    refine (roundRNVal_isFin_iff M).2 ?_
    rw [abs_of_nonneg (rn_nonneg M (by linarith))]
    exact (rn_le_of_le M rep2 (by linarith)).trans big2
  set term := M.mul_rn (M.mul_rn (root_of_squares M fun _ : Fin 3 => float64Zero) rad) float64One with hterm
  have term0 : term = float64Zero := by rw [hterm, root0, zm _ radf, zm _ fin1]
  let R : MajorantRun 0 0 1 :=
    ⟨fun _ => m, fun _ => float64Zero, fun _ => m, fun _ _ => float64Zero, float64One, fun _ => float64Zero,
      fun c => M.mul_rn
        (if c = 0 then M.add_rn float64Zero term
          else float64Zero)
        (M.add_rn float64One l)⟩
  refine ⟨A, R, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, fun _ => nonNegOrInf_one, fun _ => ?_, fun _ _ => ⟨fin0, val_float64Zero.ge⟩,
      fun _ _ _ => nonNegOrInf_zero, ⟨fin0, val_float64Zero.ge, fin0, ?_⟩, fun h => Bool.noConfusion h,
      by norm_num⟩
    · exact ⟨val_float64One.ge, val_float64One.ge, val_float64One.ge, val_float64One.ge⟩
    · change |float64Zero.val| * |float64Zero.val| / 2 ≤ 1000
      rw [val_float64Zero]; norm_num
  · unfold HoldErrors._majorants
    rw [held]
    refine Prog.mem_bind.2 ⟨_, mono _, ?_⟩
    refine Prog.mem_bind.2 ⟨fun _ => float64Zero, Prog.mem_each.2 fun _ => mmz (by norm_num), ?_⟩
    refine Prog.mem_bind.2 ⟨_, mono _, ?_⟩
    refine Prog.mem_bind.2 ⟨fun _ _ => float64Zero,
      Prog.mem_each.2 fun _ => Prog.mem_each.2 fun _ => mmz (by norm_num), ?_⟩
    refine Prog.mem_bind.2 ⟨float64One, sg1, ?_⟩
    refine Prog.mem_bind.2 ⟨float64One, amp1, ?_⟩
    refine Prog.mem_pure.2 ?_
    have allfin : ∀ q, (A.B q).IsFin := fun _ => fin1
    refine congrArg (MajorantRun.mk _ _ _ _ _ _) (funext fun c => ?_)
    dsimp only
    rw [if_pos allfin]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · rfl
    · rfl
  · refine ⟨fun _ _ => Or.inl ?_, fun _ _ _ => Or.inl ?_, fun _ _ _ => trivial,
      fun _ _ _ => Or.inl val_float64Zero, fun _ => Or.inl ?_, fun _ => Or.inl ?_, fun _ => Or.inr ?_⟩
    · change m.val * float64Zero.val = 0
      rw [val_float64Zero, mul_zero]
    · change m.val * float64Zero.val = 0
      rw [val_float64Zero, mul_zero]
    · change float64Zero.abs.val * float64Zero.abs.val = 0
      rw [az, val_float64Zero, mul_zero]
    · change (M.mul_rn float64Zero.abs float64Zero.abs).val * (heldB A 11).val = 0
      rw [az, zm _ fin0, val_float64Zero, zero_mul]
    · rw [pow_zero]
      exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  · change (M.mul_rn (if (0 : Fin 2) = 0 then M.add_rn float64Zero term else float64Zero)
      (M.add_rn float64One l)).IsFin
    rw [if_pos rfl, term0, zz, zm _ kf]
    exact fin0

end holds.enclosures

#print axioms holds.enclosures.HoldErrors._majorants.nonneg
#print axioms holds.enclosures.HoldErrors._majorants.contract
#print axioms holds.enclosures.HoldErrors._majorants.exists_result
