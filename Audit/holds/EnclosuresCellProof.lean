import Audit.holds.EnclosuresCellRounding

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: the proof

`HoldErrors.cell.contract : HoldErrors.cell.Contract`. The statement is in `EnclosuresCellRun.lean`, an example
that satisfies `CellFacts` in `EnclosuresCellTable.lean`, one of a run without events in `EnclosuresCellCall.lean`.

Steps: what a run holds (`EnclosuresCellHeld`); the held tables against the exact ones (`EnclosuresCellEntries`,
`EnclosuresCellDeriv`, `EnclosuresCellVertex`); the four products in a row (`EnclosuresCellChain`); lines 331-336
(`EnclosuresCellRounding`).
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.enclosures.celltree

namespace holds.enclosures.cellproof

variable (M : ArithModel) {p K k : ℕ} {A : CellArgs p K k}
  {X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} {H : Fin 2 → ℝ}

variable {jet : ℕ × ℕ} {f : Fin 2} {a : Fin K} {R R' : CellRun p k} {out out' : CellOut p k}

/-- Conclusions 2 and 3 for one derivative: at a place where `B` is finite. -/
lemma at_finite (facts : CellFacts M A X H) (hj : jet.1 + jet.2 ≤ 2) (rf : RunFacts M A f a R)
    (of : OutFacts M A R jet out) (ne : NoEvents M R out) (m n : Fin (p + 2)) (bf : (out.bounds m n).IsFin)
    (bnn : NonNegOrInf (out.bounds m n)) :
    (∀ h, (out.V h m n).IsFin ∧ (out.E h m n).IsFin ∧ (out.E2 h m n).IsFin ∧
      ‖(out.V h m n).val - coefficientExact A X H jet f a h m n‖ ≤ 81 / 100 * (out.E h m n).val ∧
      ((out.E h m n).val = 0 → (out.V h m n).val = 0 ∧ coefficientExact A X H jet f a h m n = 0)) ∧
    Real.sqrt (∑ h, (‖(out.V h m n).val‖ + 10 ^ 9 * (out.E h m n).val) ^ 2) ≤ (out.bounds m n).val ∧
    Real.sqrt (∑ h, ‖coefficientExact A X H jet f a h m n‖ ^ 2) ≤ (out.bounds m n).val := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  obtain ⟨r1, hr1, r2, hr2, hsq, total, htot, hb⟩ := of.last
  have eb := hb m n
  rw [eb] at bf bnn ⊢
  obtain ⟨sf, _⟩ := mul_rn_isFin_args M bf
  obtain ⟨tf, _⟩ := sqrt_rn_isFin_args M sf
  have r1c := raised_moduli.contract .complex _ (fun q : Fin k × Fin (p + 2) × Fin (p + 2) => out.V q.1 q.2.1 q.2.2)
    _ (floor100 M).1 ((zpow_le_zpow_right₀ one_le_two (by norm_num)).trans (floor100 M).2) r1 hr1
  have r2c := raised_moduli.contract .real _ (fun q : Fin k × Fin (p + 2) × Fin (p + 2) =>
      M.add_rn (r1 (q.1, q.2.1, q.2.2)) (M.mul_rn (lit M (10 ^ 9)) (out.E q.1 q.2.1 q.2.2)))
    _ (floor100 M).1 ((zpow_le_zpow_right₀ one_le_two (by norm_num)).trans (floor100 M).2) r2 hr2
  have sqnn : ∀ h, NonNegOrInf (out.square h m n) := by
    intro h
    rw [hsq]
    have x : NonNegOrInf (r2 (h, m, n)) := (r2c (h, m, n)).1
    exact nonNegOrInf_mul_rn M x x
  have sm := (torch.sum_lower M (htot m n) sqnn)
  obtain ⟨sqf, tlow⟩ := sm.2 tf
  have each : ∀ h, (out.V h m n).IsFin ∧ (out.E h m n).IsFin ∧ (out.E2 h m n).IsFin ∧
      ‖(out.V h m n).val - coefficientExact A X H jet f a h m n‖ ≤ 81 / 100 * (out.E h m n).val ∧
      ((out.E h m n).val = 0 → (out.V h m n).val = 0 ∧ coefficientExact A X H jet f a h m n = 0) ∧
      (1 - u) * ((1 - 20 * u) * (‖(out.V h m n).val‖ + 10 ^ 9 * (out.E h m n).val)) ^ 2
        ≤ (out.square h m n).val := by
    intro h
    have qf : (M.mul_rn (r2 (h, m, n)) (r2 (h, m, n))).IsFin := by rw [← hsq]; exact sqf h
    have r2f := (mul_rn_isFin_args M qf).1
    have c2 := (r2c (h, m, n)).2.2 r2f
    have sumf : (M.add_rn (r1 (h, m, n)) (M.mul_rn (lit M (10 ^ 9)) (out.E h m n))).IsFin := c2.1
    obtain ⟨r1f, wf⟩ := add_rn_isFin_args M sumf
    have Ef : (out.E h m n).IsFin := (mul_rn_isFin_args M wf).2
    have E2f : (out.E2 h m n).IsFin := by
      have := Ef; rw [of.E] at this; exact (mul_rn_isFin_args M this).1
    have c1' := (r1c (h, m, n)).2.2 r1f
    have Vfin : (out.V h m n).IsFin := c1'.1
    have maj := majorants M facts hj rf of ne h m n E2f
    have S0 : 0 ≤ Sm A X H jet f a R h m n :=
      S4_nonneg (signs M facts jet hj f a of) (fun r c => val_nonneg (raised_run M facts rf h r c).1) m n
    have q' := Qs_near (signs M facts jet hj f a of) (Q := Pm R h)
      (fun r c => val_nonneg (raised_run M facts rf h r c).1)
      (fun r c => val_nonneg (raised_run M facts rf h r c).1) (c := 1) zero_le_one (by norm_num)
      (fun r c => (one_mul _).ge) (fun r c => (one_mul _).ge) maj.2
    have verr := values M facts hj rf of h m n q' Vfin
    have ev := E_value M E2f (ne.E h m n) S0 maj.1
    rw [← of.E] at ev
    obtain ⟨_, E0, E81, Ez, Ebig⟩ := ev
    have S1100 : 700 * u * Sm A X H jet f a R h m n ≤ 700 * u * ((1 + 11 * u) * Sm A X H jet f a R h m n) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left S0 (by linarith)) (by linarith)
    have err := verr.trans (S1100.trans E81)
    have zero : (out.E h m n).val = 0 → (out.V h m n).val = 0 ∧ coefficientExact A X H jet f a h m n = 0 := by
      intro z
      have S00 := Ez z
      have c0 : coefficientExact A X H jet f a h m n = 0 := by
        have := exact_le M facts hj rf of h m n
        rw [S00, mul_zero] at this
        exact norm_le_zero_iff.1 this
      rw [z, mul_zero, c0, sub_zero] at err
      exact ⟨norm_le_zero_iff.1 err, c0⟩
    refine ⟨Vfin, Ef, E2f, err, zero, ?_⟩
    have r1nn : NonNegOrInf (r1 (h, m, n)) := (r1c (h, m, n)).1
    have r2nn : NonNegOrInf (r2 (h, m, n)) := (r2c (h, m, n)).1
    have r1low : (1 - 6 * u) * ‖(out.V h m n).val‖ ≤ (r1 (h, m, n)).val := by
      by_cases z : (out.V h m n).val = 0
      · rw [z, norm_zero, mul_zero]; exact val_nonneg r1nn
      · have w : (1 - (5 * u + 4 * u ^ 2)) * ‖(out.V h m n).val‖ ≤ (r1 (h, m, n)).val := (c1'.2 z).2.1
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) w
        unfold u; norm_num
    have wnn : NonNegOrInf (M.mul_rn (lit M (10 ^ 9)) (out.E h m n)) :=
      nonNegOrInf_mul_rn M (nonNegOrInf_of_fin (lit9 M).1
        (le_trans (mul_nonneg (by linarith) (by positivity)) (lit9 M).2)) (nonNegOrInf_of_fin Ef E0)
    have sumnn : NonNegOrInf (M.add_rn (r1 (h, m, n)) (M.mul_rn (lit M (10 ^ 9)) (out.E h m n))) :=
      nonNegOrInf_add_rn M r1nn wnn
    rw [hsq]
    refine square_low M (zV := (out.V h m n).val) r1nn r1f r1low Ef E0 Ebig rfl sumf sumnn r2nn
      (fun nz => ?_) (fun z => ?_) qf
    · have nz' : (((M.add_rn (r1 (h, m, n)) (M.mul_rn (lit M (10 ^ 9)) (out.E h m n))).val : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 nz
      have w := c2.2 nz'
      refine ⟨w.1, ?_⟩
      have w2 : (1 - (5 * u + 4 * u ^ 2))
          * ‖(((M.add_rn (r1 (h, m, n)) (M.mul_rn (lit M (10 ^ 9)) (out.E h m n))).val : ℝ) : ℂ)‖
          ≤ (r2 (h, m, n)).val := w.2.1
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (val_nonneg sumnn)] at w2
    · have : r2 (h, m, n) = float64Zero :=
        (r2c (h, m, n)).2.1.2 ⟨sumf, Complex.ofReal_eq_zero.2 z⟩
      rw [this, val_float64Zero]
  refine ⟨fun h => ⟨(each h).1, (each h).2.1, (each h).2.2.1, (each h).2.2.2.1, (each h).2.2.2.2.1⟩, ?_⟩
  set W := fun h => ‖(out.V h m n).val‖ + 10 ^ 9 * (out.E h m n).val with hW
  have E0 : ∀ h, 0 ≤ (out.E h m n).val := by
    intro h
    have := (each h).2.2.2.1
    have := (norm_nonneg _).trans this
    linarith
  have S0 : 0 ≤ ∑ h, W h ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have tlow' : (1 - 1042 * u) * ∑ h, W h ^ 2 ≤ (total m n).val := by
    have sumsq : (1 - u) * (1 - 20 * u) ^ 2 * ∑ h, W h ^ 2 ≤ ∑ h, (out.square h m n).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      refine le_trans (le_of_eq ?_) (each h).2.2.2.2.2
      simp only [hW]; ring
    have bern : 1 - 1000 * u ≤ (1 - u) ^ (k - 1) := by
      have b := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) (k - 1)
      have kk : ((k - 1 : ℕ) : ℝ) ≤ 1000 := by
        have := facts.holds_le
        exact_mod_cast (by omega : k - 1 ≤ 1000)
      have h1 := mul_le_mul_of_nonneg_right kk hu0
      have e : (1 + -u) = 1 - u := by ring
      rw [e] at b
      linarith
    have num : 1 - 1042 * u ≤ (1 - 1000 * u) * ((1 - u) * (1 - 20 * u) ^ 2) := by unfold u; norm_num
    refine (mul_le_mul_of_nonneg_right num S0).trans (le_trans ?_ tlow)
    rw [mul_assoc]
    refine mul_le_mul bern sumsq (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) S0)
      (pow_nonneg (by linarith) _)
  have t0 : 0 ≤ (total m n).val := val_nonneg sm.1
  have first := root_low M tf t0 S0 tlow' bf bnn
  refine ⟨first, le_trans ?_ first⟩
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun h _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have err := (each h).2.2.2.1
  have h1 := norm_le_norm_add_norm_sub' (coefficientExact A X H jet f a h m n) (out.V h m n).val
  rw [norm_sub_rev] at h1
  have := E0 h
  rw [hW]
  dsimp only
  linarith

/-- The majorants of any run are finite if the table and the quotients half width over scale are at most `2^100`. -/
lemma atil_finite (facts : CellFacts M A X H) {f : Fin 2} {a : Fin K} {R : CellRun p k} (rf : RunFacts M A f a R)
    (tcap : ∀ o r m, |(A.hermite o r m).val| ≤ 2 ^ (100 : ℤ))
    (scap : ∀ side e, H side / (A.scale side e).val ≤ 2 ^ (100 : ℤ)) (h : Fin k) (m n : Fin (p + 2)) :
    (R.Atil h m n).IsFin := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have T : ∀ v side r q, (R.T v side r q).IsFin ∧ |(R.T v side r q).val| ≤ 2 ^ (302 : ℤ) :=
    fun v side r q => (table_value M facts (rf.T v side) r q).2.2 (tcap _ r q) scap
  have Ta : ∀ side r q, (Float64Val.abs (R.T false side r q)).IsFin ∧
      |(Float64Val.abs (R.T false side r q)).val| ≤ 2 ^ (302 : ℤ) := fun side r q =>
    ⟨isFin_abs_iff.2 (T false side r q).1, by rw [val_abs, abs_abs]; exact (T false side r q).2⟩
  have len : p + 2 ≤ 10000 := by have := facts.p_hi; omega
  have A1b : ∀ r q, (R.A1 h r q).IsFin ∧ |(R.A1 h r q).val| ≤ 2 ^ (381 : ℤ) := by
    intro r q
    have w := mm_bounded M (rf.A1 h r q) (k := 373) (by norm_num) (by norm_num) len fun s => by
      have rr := raised_run M facts rf h s q
      refine ⟨(Ta 0 r s).1, rr.2.1, ?_⟩
      rw [abs_mul, show (373 : ℤ) = 302 + 71 by norm_num, zpow_add₀ two_ne_zero]
      refine mul_le_mul (Ta 0 r s).2 ?_ (abs_nonneg _) (zpow_nonneg zero_le_two _)
      rw [abs_of_nonneg (val_nonneg rr.1)]; exact rr.2.2.1
    refine ⟨w.1, w.2.trans ?_⟩
    have n64 : 4 * ((p + 2 : ℕ) : ℝ) ≤ 2 ^ (8 : ℤ) := by
      have : p + 2 ≤ 64 := by have := facts.p_hi; omega
      have h64 : ((p + 2 : ℕ) : ℝ) ≤ 64 := by exact_mod_cast this
      have e : (2 : ℝ) ^ (8 : ℤ) = 4 * 64 := by norm_num
      rw [e]; linarith
    rw [show (381 : ℤ) = 8 + 373 by norm_num, zpow_add₀ two_ne_zero (8 : ℤ)]
    exact mul_le_mul_of_nonneg_right n64 (zpow_nonneg zero_le_two _)
  refine (mm_bounded M (rf.Atil h m n) (k := 683) (by norm_num) (by norm_num) len fun i => ?_).1
  refine ⟨(A1b m i).1, (Ta 1 n i).1, ?_⟩
  rw [abs_mul, show (683 : ℤ) = 381 + 302 by norm_num, zpow_add₀ two_ne_zero]
  exact mul_le_mul (A1b m i).2 (Ta 1 n i).2 (abs_nonneg _) (zpow_nonneg zero_le_two _)

lemma bounds_nni {out : CellOut p k} (of : OutFacts M A R jet out) (m n : Fin (p + 2)) :
    NonNegOrInf (out.bounds m n) := by
  obtain ⟨r1, _, r2, hr2, hsq, total, htot, hb⟩ := of.last
  have r2c := raised_moduli.contract .real _ (fun q : Fin k × Fin (p + 2) × Fin (p + 2) =>
      M.add_rn (r1 (q.1, q.2.1, q.2.2)) (M.mul_rn (lit M (10 ^ 9)) (out.E q.1 q.2.1 q.2.2)))
    _ (floor100 M).1 ((zpow_le_zpow_right₀ one_le_two (by norm_num)).trans (floor100 M).2) r2 hr2
  have sqnn : ∀ h, NonNegOrInf (out.square h m n) := by
    intro h
    rw [hsq]
    have x : NonNegOrInf (r2 (h, m, n)) := (r2c (h, m, n)).1
    exact nonNegOrInf_mul_rn M x x
  have sm := (torch.sum_lower M (htot m n) sqnn).1
  have pos : (0 : ℝ) < 1 / 10 ^ 12 := by positivity
  obtain ⟨lf, lv⟩ := lit_val M (x := 1 / 10 ^ 12) (by
    rw [abs_of_pos pos]; exact le_trans (by norm_num) one_le_omegaMax)
  have lnn : NonNegOrInf (lit M (1 / 10 ^ 12)) := nonNegOrInf_of_fin lf (by rw [lv]; exact rn_nonneg M pos.le)
  rw [hb]
  exact nonNegOrInf_mul_rn M (nni_sqrt M sm) (nonNegOrInf_add_rn M nonNegOrInf_one lnn)

end holds.enclosures.cellproof

namespace holds.enclosures

open holds.enclosures.cellproof

theorem HoldErrors.cell.contract : HoldErrors.cell.Contract := by
  intro M p K k A X H facts a R hR jet hj f out hout ne
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have rf := fun f => run_facts M (hR f)
  have of := out_facts M hout
  have P0 : ∀ f h r c, 0 ≤ Pm (R f) h r c := fun f h r c => val_nonneg (raised_run M facts (rf f) h r c).1
  refine ⟨?_, ?_, ?_, bounds_nni M of, ?_, ?_⟩
  · -- a mode that is not active
    intro na allfin h
    ext m n
    rw [Matrix.zero_apply, coeff_eq]
    have nlt : ∀ h j k, ¬Float64Val.lt float64Zero ((R f).Atil h j k) := by
      intro h j k w
      refine na ⟨fun f h m n e => ?_, f, h, j, k, w⟩
      have := allfin f h m n
      rw [e] at this
      exact this
    have s := signs M facts jet hj f a of
    have zero : ∀ j k, S2 (tabs A X H f a 0) (tabs A X H f a 1) (Pm (R f) h) j k = 0 := by
      intro j k
      have low := (aEntry M (n49 M facts) s (tabA M facts (rf f) 0) (tabA M facts (rf f) 1)
        (raised := (R f).raised h) (fun r c => (raised_run M facts (rf f) h r c).1) ((rf f).A1 h) ((rf f).Atil h)
        (ne.A1 h) (ne.Atil h) (allfin f h j k)).2.2.1
      have val0 : ((R f).Atil h j k).val ≤ 0 := by
        obtain ⟨v, hv, e⟩ := exists_finite_of_isFin (allfin f h j k)
        have w := nlt h j k
        rw [e] at w ⊢
        exact not_lt.1 fun c => w c
      have S0 := S2_nonneg s (P0 f h) j k
      have h2 : 134 * u * S2 (tabs A X H f a 0) (tabs A X H f a 1) (Pm (R f) h) j k
          ≤ 1 / 2 * S2 (tabs A X H f a 0) (tabs A X H f a 1) (Pm (R f) h) j k :=
        mul_le_mul_of_nonneg_right (by linarith) S0
      have low' : (1 - 134 * u) * S2 (tabs A X H f a 0) (tabs A X H f a 1) (Pm (R f) h) j k
          ≤ ((R f).Atil h j k).val := low
      linarith
    have cb := (cBounds s (g := fun r c => (A.g f a h r c).val)
      (fun r c => (raised_run M facts (rf f) h r c).2.2.2.1)).2.1
    have z2 : ∀ j k, c2 (stab A X H f a 0) (stab A X H f a 1) (fun r c => (A.g f a h r c).val) j k = 0 := by
      intro j k
      have w : ‖c2 (stab A X H f a 0) (stab A X H f a 1) (fun r c => (A.g f a h r c).val) j k‖
          ≤ (1 + 8 * u) * S2 (tabs A X H f a 0) (tabs A X H f a 1) (Pm (R f) h) j k := cb j k
      rw [zero, mul_zero] at w
      exact norm_le_zero_iff.1 w
    unfold c4
    refine Finset.sum_eq_zero fun x _ => ?_
    have z3 : c3 (Dr p H 0 jet.1) (stab A X H f a 0) (stab A X H f a 1) (fun r c => (A.g f a h r c).val) m x = 0 := by
      unfold c3
      exact Finset.sum_eq_zero fun j _ => by rw [z2, mul_zero]
    rw [z3, mul_zero]
  · -- an active mode
    rintro ⟨_, f', h, m, n, pos⟩
    by_contra c
    have gz : ∀ r q, (A.g f' a h r q).val = 0 := by
      intro r q
      by_contra d
      exact c ⟨f', h, r, q, d⟩
    have rz : ∀ r q, (R f').raised h r q = float64Zero := fun r q =>
      (raised_run M facts (rf f') h r q).2.2.2.2 (gz r q)
    have Tf : ∀ side r q, (Float64Val.abs ((R f').T false side r q)).IsFin := fun side r q =>
      isFin_abs_iff.2 (table_fin facts ((rf f').T false side) r q)
    have z1 : ∀ r q, (R f').A1 h r q = float64Zero := fun r q =>
      mm_zero M ((rf f').A1 h r q) (fun s => Tf 0 r s)
        (fun s => (raised_run M facts (rf f') h s q).2.1) (fun s => by rw [rz s q, val_float64Zero, mul_zero])
    have z2 : (R f').Atil h m n = float64Zero :=
      mm_zero M ((rf f').Atil h m n) (fun i => by rw [z1 m i]; exact isFin_float64Zero) (fun i => Tf 1 n i)
        (fun i => by rw [z1 m i, val_float64Zero, zero_mul])
    rw [z2] at pos
    exact lt_irrefl (0 : ℝ) pos
  · -- the majorants are finite
    intro tcap scap f' h m n
    exact atil_finite M facts (rf f') tcap scap h m n
  · -- a later call
    intro R' hR' out' hout' m n bf h Vf
    have rf' := run_facts M (hR' f)
    have of' := out_facts M hout'
    have first := at_finite M facts hj (rf f) of ne m n bf (bounds_nni M of m n)
    have E2f := (first.1 h).2.2.1
    have maj := majorants M facts hj (rf f) of ne h m n E2f
    have s := signs M facts jet hj f a of
    have P0' : ∀ r c, 0 ≤ Pm (R' f) h r c := fun r c => val_nonneg (raised_run M facts rf' h r c).1
    have le1 : ∀ r c, Pm (R' f) h r c ≤ (1 + 11 * u) * Pm (R f) h r c := raised_two M facts (rf f) rf' h
    have le2 : ∀ r c, Pm (R f) h r c ≤ (1 + 11 * u) * Pm (R' f) h r c := raised_two M facts rf' (rf f) h
    have q' := Qs_near s (P0 f h) P0' (c := 1 + 11 * u) (by linarith) (by linarith) le2 le1 maj.2
    have s' := signs M facts jet hj f a of'
    have verr := values M facts hj rf' of' h m n q' Vf
    have S0 : 0 ≤ Sm A X H jet f a (R f) h m n := S4_nonneg s (P0 f h) m n
    have Sle : Sm A X H jet f a (R' f) h m n ≤ (1 + 11 * u) * Sm A X H jet f a (R f) h m n := S4_le s le1 m n
    have ev := E_value M E2f (ne.E h m n) S0 maj.1
    rw [← of.E] at ev
    obtain ⟨_, _, E81, Ez, _⟩ := ev
    have err : ‖(out'.V h m n).val - coefficientExact A X H jet f a h m n‖ ≤ 81 / 100 * (out.E h m n).val :=
      verr.trans ((mul_le_mul_of_nonneg_left Sle (by linarith)).trans E81)
    refine ⟨err, fun z => ?_⟩
    have c0 : coefficientExact A X H jet f a h m n = 0 := by
      have := exact_le M facts hj (rf f) of h m n
      rw [Ez z, mul_zero] at this
      exact norm_le_zero_iff.1 this
    rw [z, mul_zero, c0, sub_zero] at err
    exact norm_le_zero_iff.1 err
  · -- where `B` is finite
    intro m n bf
    have w := at_finite M facts hj (rf f) of ne m n bf (bounds_nni M of m n)
    exact ⟨fun h => ⟨(w.1 h).1, (w.1 h).2.1, (w.1 h).2.2.2.1, (w.1 h).2.2.2.2⟩, w.2.1, w.2.2⟩

end holds.enclosures

#print axioms holds.enclosures.HoldErrors.cell.contract
