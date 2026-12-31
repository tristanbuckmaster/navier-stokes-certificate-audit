import Audit.Common.Lengths.PartCAbove

/-!
# Part C: one run of the norm kernels on a `1 x 1` matrix

`normRun_one`: the run exists, has no fault and leaves a row that is fit for `error_bound`. Used by
`PartCWitness.lean`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables
open arith.kernels.exact_arith arith.kernels.residue_product bounds.arb_tables

namespace Common.Lengths.PartC

variable (M : ArithModel)

/-- One run of `to_integers` and the norm kernel on a `1 x 1` complex matrix of moderate words: it exists, without
fault, and its rows are fit for `error_bound`. -/
lemma normRun_one (w : Fin 1 → Fin 1 → ComplexBall) (bound : BoundC (w 0 0) 100) :
    ∃ (D : Rows) (na ra : Fin 1 → Float64Val), WordRows w D ∧ NormRun M D na ra ∧ arith.residue_product.RowSize (na 0) (ra 0) ∧
      ∑ t : Fin 1, ((|(w 0 t).hi.val| + |(w 0 t).lo.val|) ^ 2 + (|(w 0 t).ihi.val| + |(w 0 t).ilo.val|) ^ 2) ≤
        (na 0).val ^ 2 := by
  classical
  have u0 := u_nonneg
  have u1 := u_tiny
  have η0 := eta_pos'
  have η1 := eta_le_one
  obtain ⟨f1, f2, f3, f4, -, r0, size⟩ := bound
  unfold sizeC at size
  have h1 : |(w 0 0).hi.val| + |(w 0 0).lo.val| ≤ 100 := by
    linarith [abs_nonneg (w 0 0).ihi.val, abs_nonneg (w 0 0).ilo.val]
  have h2 : |(w 0 0).ihi.val| + |(w 0 0).ilo.val| ≤ 100 := by
    linarith [abs_nonneg (w 0 0).hi.val, abs_nonneg (w 0 0).lo.val]
  set m : RowArrays := ⟨fun z => if z = 0 then (w 0 0).hi else (w 0 0).ihi,
    fun z => if z = 0 then (w 0 0).lo else (w 0 0).ilo, fun _ => 0, fun _ => float64Zero⟩ with hm
  set g0 : RowIntegerArgs := ⟨2, 1, 2, 128, fun _ => 0, none, 1, false, false, 128, true, true⟩ with hg0
  set D := g0.rows false m with hD
  have nv : D.n_vals = 2 := rfl
  have noexp : D.inner_exp = none := rfl
  set beforeN : Norms := ⟨fun _ => float64Zero, some fun _ => 0, False⟩ with hbN
  set aN := row_norms_by_warp M D 1 1 100 beforeN with haN
  have kernel : (∃ blocks, 1 ≤ blocks * 4 ∧ row_norms_by_warp M D 1 blocks ((100 : ℕ) : ℤ) beforeN = aN) ∨
      aN ∈ row_norms_by_block M D 1 ((100 : ℕ) : ℤ) beforeN := Or.inl ⟨1, by norm_num, rfl⟩
  have exps : ∀ a < D.n_vals, |D.e a| ≤ 1022 := fun a _ => by
    unfold Rows.e; rw [noexp]; simp [inner_e]
  have ok : NormsOk M D 1 100 beforeN aN := row_norms_by_warp.contract M exps (by norm_num) haN.symm
  have isSome : aN.row_exp.isSome = true := by rw [ok.2.2.1]; rfl
  -- the words
  set size : ℕ → ℝ := fun a => if a = 0 then |(w 0 0).hi.val| + |(w 0 0).lo.val|
    else |(w 0 0).ihi.val| + |(w 0 0).ilo.val| with hsize
  have at0 : D.h 0 0 = (w 0 0).hi.val ∧ D.l 0 0 = (w 0 0).lo.val := ⟨rfl, rfl⟩
  have at1 : D.h 0 1 = (w 0 0).ihi.val ∧ D.l 0 1 = (w 0 0).ilo.val := ⟨rfl, rfl⟩
  have two : ∀ a < D.n_vals, a = 0 ∨ a = 1 := fun a ha => by rw [nv] at ha; omega
  have P : (100 : ℝ) ≤ 2 ^ (400 : ℤ) := le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ (7 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have words : Words D 0 size := by
    intro a ha
    rcases two a ha with rfl | rfl
    · refine ⟨⟨f1, fun l hl => ?_⟩, le_of_eq (by rw [at0.1, at0.2]; rfl), h1.trans P⟩
      cases hl; exact f2
    · refine ⟨⟨f3, fun l hl => ?_⟩, le_of_eq (by rw [at1.1, at1.2]; rfl), h2.trans P⟩
      cases hl; exact f4
  have up := row_norms_up M D noexp 100 beforeN aN (n := 1) (Or.inl ⟨1, by norm_num, rfl⟩) (by rw [nv]; norm_num)
    (i := 0) (by norm_num) size words
  have N200 : Real.sqrt (∑ a ∈ Finset.range D.n_vals, size a ^ 2) ≤ 200 := by
    rw [nv, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Real.sqrt_le_left (by norm_num)]
    have e0 : size 0 = |(w 0 0).hi.val| + |(w 0 0).lo.val| := rfl
    have e1 : size 1 = |(w 0 0).ihi.val| + |(w 0 0).ilo.val| := rfl
    have a := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) h1 2
    have b := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) h2 2
    rw [e0, e1]
    linarith [show (100 : ℝ) ^ 2 + 100 ^ 2 ≤ 200 ^ 2 by norm_num]
  have norm300 : (aN.norm 0).val ≤ 300 := by
    refine up.2.2.trans ?_
    have a := mul_le_mul_of_nonneg_left N200 (show (0 : ℝ) ≤ 1000001 / 1000000 by norm_num)
    have b : (2 : ℝ) ^ (-300 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith
  have noN : ¬ aN.fault := by
    rw [ok.2.2.2.2]
    rintro ⟨i, hi, c⟩
    have i0 : i = 0 := by omega
    subst i0
    apply c
    have om : |(10 : ℝ) ^ 105| ≤ omegaMax := by
      rw [abs_of_nonneg (by positivity)]
      exact (le_trans (le_mul_of_one_le_left (by positivity) one_le_two) ten105).trans
        (two_zpow_le_omegaMax (e := 400) (by norm_num))
    obtain ⟨lf, lv⟩ := lit_val M om
    have rn : (2 : ℝ) ^ (10 : ℤ) ≤ M.rn (10 ^ 105) :=
      le_rn_of_le M (isFloat64_zpow (by norm_num) (by norm_num)).1 (by norm_num)
    obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin up.1
    obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin lf
    rw [ea, eb]
    change a < b
    have av : a = (aN.norm 0).val := by rw [ea]; rfl
    have bv : b = (lit M (10 ^ 105)).val := by rw [eb]; rfl
    rw [av, bv, lv]
    exact lt_of_le_of_lt norm300 (lt_of_lt_of_le (by norm_num) rn)
  obtain ⟨nfin, n0, -, floor, ntop, wnorm, s, st, sexp, moderate⟩ := words_of_kernel M D noexp ((100 : ℕ) : ℤ)
    (by norm_num) (by norm_num) beforeN aN kernel noN (i := 0) (by norm_num)
  obtain ⟨-, below, -, -, sabs⟩ := st.1 moderate
  have s_lo : -480 ≤ s := (abs_le.1 sabs).1
  have s_hi : s ≤ 480 := (abs_le.1 sabs).2
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 isSome
  set g : RowIntegerArgs := { g0 with row_exp := e } with hg
  have gD : g.rows false m = D := rfl
  have row : g.row_exp 0 = s := sexp e he
  have two_s : (0 : ℝ) < 2 ^ s := by positivity
  have below100 : (aN.norm 0).val * 2 ^ s ≤ 2 ^ (100 : ℤ) / (1 + 2 ^ (-10 : ℤ)) := by
    exact_mod_cast below.le
  have small100 : (2 : ℝ) ^ (100 : ℤ) / (1 + 2 ^ (-10 : ℤ)) ≤ 2 ^ (100 : ℤ) :=
    div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  set basis : ModPlan := { examplePlan with n_words := arith.residue_product.to_integers.n_words 100 } with hbasis
  obtain ⟨aR, ints⟩ := row_integers.exists_result M false basis.n_words g basis ((1 + 3) / 4) ((128 + 511) / 512) m
  set beforeQ : Rests := ⟨fun _ => float64Zero, fun _ => float64Zero, False⟩ with hbQ
  set aQ := row_rests M aR.partial_ ((128 + 511) / 512) 1 ((1 + 127) / 128) aN.norm g.row_exp ((100 : ℕ) : ℤ) beforeQ
    with haQ
  -- the sum of the squares of the rests
  have written : aR.partial_ 0 = warp_sum_ru M (fun lane => thread_rest_sq M false g m 0 0 lane.val) 0 := by
    have ints' := ints
    rw [row_integers_def] at ints'
    obtain ⟨-, -, -, wp⟩ := ints'
    have h := written_partial M wp (show g.n_rows ≤ (1 + 3) / 4 * 4 by norm_num [hg, hg0]) (i := 0) (k := 0)
      (by norm_num [hg, hg0]) (by norm_num)
    simpa using h
  have entry : ∀ a < 2, Up (entry_number M false g m 0 a 0).size 2 := by
    intro a ha
    obtain ⟨sf, sv⟩ := pow2i_val (e := s) (by omega) (by omega)
    have rest : ∀ x : Float64Val, x.IsFin → |x.val| ≤ (aN.norm 0).val →
        Le (nearest_int128 M x (pow2i s)).2.1 (1 / 2) := by
      intro x xf xb
      have prod : |x.val * (pow2i s).val| ≤ 2 ^ 124 := by
        rw [sv, abs_mul, abs_of_pos two_s]
        refine (mul_le_mul_of_nonneg_right xb two_s.le).trans (below100.trans (small100.trans ?_))
        norm_num
      have con := nearest_int128.contract M (x := x) (f := pow2i s) (t := s) (by omega) (by omega) sf
        (by rw [sv, abs_of_pos two_s]) rfl
      obtain ⟨yf, yb⟩ := con.2.1 xf prod
      obtain ⟨-, -, -, rf, -, rh, -⟩ := con.1 yf yb
      exact ⟨rf, rh⟩
    have wa : |D.h 0 a| + |D.l 0 a| ≤ (aN.norm 0).val := wnorm a (by rw [nv]; exact ha)
    have key : ∀ x y : Float64Val, x.IsFin → y.IsFin → |x.val| + |y.val| ≤ (aN.norm 0).val →
        Up (M.add_ru (nearest_int128 M x (pow2i s)).2.1.abs (nearest_int128 M y (pow2i s)).2.1.abs) 2 := by
      intro x y xf yf hxy
      have a1 := rest x xf (by linarith [abs_nonneg y.val])
      have a2 := rest y yf (by linarith [abs_nonneg x.val])
      have b2 : (1 : ℝ) / 2 + 1 / 2 ≤ big := by
        have : (2 : ℝ) ^ (1 : ℤ) ≤ big := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        exact le_trans (by norm_num) this
      refine (add_ru_up M (up_abs a1) (up_abs a2) b2).1.mono ?_
      have := bounds.arb_tables.etaMin_le
      linarith
    have ex : g.row_exp 0 + inner_e 0 g.inner_exp g.inner_sign a = s := by
      rw [row]; simp [hg, hg0, inner_e]
    have size : (entry_number M false g m 0 a 0).size =
        M.add_ru (nearest_int128 M (m.hi a) (pow2i s)).2.1.abs (nearest_int128 M (m.lo a) (pow2i s)).2.1.abs := by
      have at_ : (((0 : ℕ) : ℤ) * g.ld + ((a * parts false + 0 : ℕ) : ℤ)) = (a : ℤ) := by simp [parts]
      have lo : g.has_lo = true := rfl
      unfold entry_number
      simp only [ex, at_, lo, if_true]
    rw [size]
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl
    · exact key _ _ f1 f2 wa
    · exact key _ _ f3 f4 wa
  have thread : ∀ lane : ℕ, Up (thread_rest_sq M false g m 0 0 lane) 200 := by
    intro lane
    rw [thread_fold]
    set L' := (((thread_segments g 0 lane).flatMap fun seg => (List.range 4).map fun e => first_entry 0 lane seg + e).filter
      fun a => a < g.n_inner) with hL'
    have segs : (thread_segments g 0 lane).Sublist (List.range 4) := List.filter_sublist
    have len : L'.length ≤ 16 := by
      refine (List.length_filter_le _ _).trans ?_
      rw [List.length_flatMap]
      simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
      have := segs.length_le
      rw [List.length_range] at this
      omega
    have each : ∀ a ∈ L', ∃ A : ℝ, Up (entry_number M false g m 0 a 0).size A ∧ A * A ≤ 4 := by
      intro a ha
      have an : a < 2 := by simpa [hg, hg0] using (List.mem_filter.1 ha).2
      exact ⟨2, entry a an, by norm_num⟩
    have sum : (L'.map fun _ => (4 : ℝ)).sum = L'.length * 4 := by
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    have n16 : (L'.length : ℝ) ≤ 16 := by exact_mod_cast len
    have pw : (1 + 2 * u) ^ L'.length ≤ 2 := pow_le_two (len.trans (by norm_num))
    have nη : (L'.length : ℝ) * etaMin ≤ 16 := by
      exact (mul_le_mul n16 η1 η0.le (by norm_num)).trans_eq (mul_one _)
    have val : (1 + 2 * u) ^ L'.length * (0 + (L'.map fun _ => (4 : ℝ)).sum + L'.length * etaMin) ≤ 200 := by
      rw [sum, zero_add]
      have a : (L'.length : ℝ) * 4 + L'.length * etaMin ≤ 80 := by linarith
      have a0 : (0 : ℝ) ≤ (L'.length : ℝ) * 4 + L'.length * etaMin :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (Nat.cast_nonneg _) η0.le)
      exact (mul_le_mul pw a a0 (by norm_num)).trans (by norm_num)
    exact (fold_up M (fun a => (entry_number M false g m 0 a 0).size) (fun _ => 4) L' each float64Zero up_zero
      (val.trans (le_trans (show (200 : ℝ) ≤ 2 ^ (8 : ℤ) by norm_num) (zpow_le_zpow_right₀ (by norm_num)
        (by norm_num))))).mono val
  have warp : Up (aR.partial_ 0) 20000 := by
    rw [written]
    have w := warp_up M (s := fun lane => thread_rest_sq M false g m 0 0 lane.val) (x := fun _ => 200)
      (fun k => thread k.val) (fun _ => le_trans (by norm_num : (200 : ℝ) ≤ 2 ^ (8 : ℤ))
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    refine w.mono ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have pw : (1 + 2 * u) ^ 5 ≤ 2 := pow_le_two (by norm_num)
    have a : ((32 : ℕ) : ℝ) * 200 + 31 * etaMin ≤ 10000 := by push_cast; linarith
    exact (mul_le_mul pw a (by positivity) (by norm_num)).trans (by norm_num)
  have big6 : (10 : ℝ) ^ 6 ≤ big := by
    have : (2 : ℝ) ^ (20 : ℤ) ≤ big := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num) this
  set rho := (List.range ((128 + 511) / 512)).foldl (fun rho k => M.add_ru rho (aR.partial_ ((0 : ℕ) * ((128 + 511) / 512 : ℕ) + k)))
    float64Zero with hrho
  have rho_eq : rho = M.add_ru float64Zero (aR.partial_ 0) := by
    have one : (128 + 511) / 512 = 1 := by norm_num
    rw [hrho, one]
    simp [List.range_succ]
  have rhoUp : Up rho 30000 := by
    rw [rho_eq]
    refine (add_ru_up M up_zero warp (le_trans (by norm_num) big6)).1.mono ?_
    have := mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 101 / 100 by linarith) (show (0 : ℝ) ≤ 0 + 20000 by norm_num)
    linarith
  set rr := row_rho M aR.partial_ ((128 + 511) / 512) (aN.norm 0) 0 with hrr
  have rr_facts : Up rr 40000 ∧ (rr.val = 0 ∨ (2 : ℝ) ^ (-500 : ℤ) ≤ rr.val) := by
    have e500 : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
    have e500_1 : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin rhoUp.1
    have rv : rho.val = v := by rw [ev]; rfl
    have v0 : 0 ≤ v := rv ▸ rhoUp.2.1
    have vtop : v ≤ 30000 := rv ▸ rhoUp.2.2
    have root0 : IsFloat64 (0 : ℝ) := isFloat64_zero
    have d : dsqrt_ru M rho = roundRUVal M.ru M.ru_mem (Real.sqrt v) := by rw [ev]; exact if_pos v0
    have sq200 : Real.sqrt v ≤ 200 := by
      rw [Real.sqrt_le_left (by norm_num)]
      exact vtop.trans (by norm_num)
    have q := (ru_fin M (Real.sqrt_nonneg v) (sq200.trans (le_trans (by norm_num) big6))).1
    rw [← d] at q
    have q300 : Up (dsqrt_ru M rho) 300 := q.mono (by
      have := mul_le_mul (show 1 + 2 * u ≤ 101 / 100 by linarith) sq200 (Real.sqrt_nonneg _) (by norm_num)
      linarith)
    have unfold_rr : rr = if Float64Val.lt float64Zero rho ∨ Float64Val.lt float64Zero (aN.norm 0) then
        M.add_ru (dsqrt_ru M rho) (if Float64Val.lt float64Zero rho then pow2i (-500) else float64Zero) else rho := rfl
    have pos_iff : Float64Val.lt float64Zero rho ↔ 0 < v := by rw [ev]; exact Iff.rfl
    rcases v0.lt_or_eq with vpos | vz
    · have c : Float64Val.lt float64Zero rho := pos_iff.2 vpos
      rw [unfold_rr, if_pos (Or.inl c), if_pos c]
      obtain ⟨pf, pv⟩ := pow2i_val (e := -500) (by norm_num) (by norm_num)
      have tail : Up (pow2i (-500)) 1 := ⟨pf, by rw [pv]; exact e500.le, pv.le.trans e500_1⟩
      have a := add_ru_up M q300 tail (le_trans (by norm_num) big6)
      refine ⟨a.1.mono ?_, Or.inr (le_trans ?_ a.2)⟩
      · have := mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 101 / 100 by linarith)
          (show (0 : ℝ) ≤ 300 + 1 by norm_num)
        linarith
      · rw [pv]; linarith [q300.2.1]
    · have c : ¬ Float64Val.lt float64Zero rho := fun h => by
        have := pos_iff.1 h
        rw [← vz] at this
        exact lt_irrefl _ this
      have rz : rho = .finite 0 root0 := by
        rw [ev]; congr 1; exact vz.symm
      rw [unfold_rr, if_neg c]
      split
      · have dz : dsqrt_ru M rho = float64Zero := by
          rw [d, ← vz, Real.sqrt_zero, roundRUVal_eq_self M root0]
          rfl
        have az : M.add_ru float64Zero float64Zero = float64Zero := by
          rw [add_ru_finite M (a := float64Zero) (b := float64Zero) trivial trivial]
          have e : float64Zero.val + float64Zero.val = (0 : ℝ) := by change (0 : ℝ) + 0 = 0; norm_num
          rw [e, roundRUVal_eq_self M root0]
          rfl
        rw [dz, az]
        exact ⟨up_zero.mono (by norm_num), Or.inl rfl⟩
      · rw [rz]
        exact ⟨⟨trivial, le_rfl, by change (0 : ℝ) ≤ 40000; norm_num⟩, Or.inl rfl⟩
  obtain ⟨rrUp, rrz⟩ := rr_facts
  obtain ⟨sf', sv'⟩ := pow2i_val (e := s) (by omega) (by omega)
  obtain ⟨mf, mv⟩ := pow2i_val (e := -s) (by omega) (by omega)
  have Ps : Up (pow2i s) (2 ^ s) := ⟨sf', by rw [sv']; exact two_s.le, sv'.le⟩
  have Pm : Up (pow2i (-s)) (2 ^ (-s)) := ⟨mf, by rw [mv]; positivity, mv.le⟩
  have ms480 : (2 : ℝ) ^ (-s) ≤ 2 ^ (480 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have rest_eq : aQ.rest 0 = M.mul_ru rr (pow2i (-s)) ∧
      (aQ.fault ↔ ¬ Float64Val.le (M.add_ru (M.mul_ru (aN.norm 0) (pow2i s)) rr) (pow2i 100)) := by
    have noskip : ¬(480 < g.row_exp 0 ∨ g.row_exp 0 < -480) := by rw [row]; omega
    rw [haQ, row_rests_def]
    constructor
    · have c : ((0 : ℕ) < 1 ∧ (0 : ℕ) < (1 + 127) / 128 * 128) ∧ ¬(480 < g.row_exp 0 ∨ g.row_exp 0 < -480) :=
        ⟨by norm_num, noskip⟩
      dsimp only
      rw [if_pos c, row]
    · dsimp only
      constructor
      · rintro ⟨i, ⟨hi, -⟩, h⟩
        have i0 : i = 0 := by omega
        subst i0
        rcases h with h | h
        · exact absurd h noskip
        · rw [row] at h; exact h
      · intro h
        refine ⟨0, by norm_num, Or.inr ?_⟩
        rw [row]; exact h
  have noQ : ¬ aQ.fault := by
    rw [rest_eq.2, not_not]
    have prod : (aN.norm 0).val * 2 ^ s ≤ big := below100.trans (small100.trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have a := (mul_ru_up M (up_self nfin n0) Ps prod).1
    have a' : Up (M.mul_ru (aN.norm 0) (pow2i s)) ((1 + 2 * u) * (2 ^ (100 : ℤ) / (1 + 2 ^ (-10 : ℤ))) + etaMin) :=
      a.mono (add_le_add (mul_le_mul_of_nonneg_left below100 (by linarith)) le_rfl)
    have total : (1 + 2 * u) * ((1 + 2 * u) * (2 ^ (100 : ℤ) / (1 + 2 ^ (-10 : ℤ))) + etaMin + 40000) + etaMin ≤
        2 ^ (100 : ℤ) := by
      set X : ℝ := 2 ^ (100 : ℤ) / (1 + 2 ^ (-10 : ℤ)) with hX
      have X0 : 0 ≤ X := by positivity
      have Xle : X ≤ 2 ^ (100 : ℤ) * (1 - 1 / 2000) := by
        rw [hX, div_le_iff₀ (by positivity)]
        norm_num
      have k : (1 + 2 * u) * (1 + 2 * u) ≤ 1 + 1 / 10 ^ 9 := by
        have : (1 + 2 * u) * (1 + 2 * u) ≤ (1 + 2 * (1 / 10 ^ 15)) * (1 + 2 * (1 / 10 ^ 15)) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        exact this.trans (by norm_num)
      have m1 := mul_le_mul k Xle X0 (by positivity)
      have m2 := mul_le_mul (show 1 + 2 * u ≤ 2 by linarith) (show etaMin + 40000 ≤ 50000 by linarith)
        (by positivity) (by norm_num)
      have e : (1 + 2 * u) * ((1 + 2 * u) * X + etaMin + 40000) + etaMin =
          (1 + 2 * u) * (1 + 2 * u) * X + (1 + 2 * u) * (etaMin + 40000) + etaMin := by ring
      have c : (1 + 1 / 10 ^ 9) * (2 ^ (100 : ℤ) * (1 - 1 / 2000)) + 2 * 50000 + 1 ≤ (2 : ℝ) ^ (100 : ℤ) := by
        norm_num
      rw [e]; exact (add_le_add (add_le_add m1 m2) η1).trans c
    have sumbig : (1 + 2 * u) * (2 ^ (100 : ℤ) / (1 + 2 ^ (-10 : ℤ))) + etaMin + 40000 ≤ big := by
      have h : (1 + 2 * u) * (2 ^ (100 : ℤ) / (1 + 2 ^ (-10 : ℤ))) ≤ 2 * 2 ^ (100 : ℤ) :=
        mul_le_mul (by linarith) small100 (by positivity) (by norm_num)
      have b : 2 * (2 : ℝ) ^ (100 : ℤ) + 50000 ≤ big :=
        big_of (two_add (a := 101) (two_mul_le (k := 1) (by norm_num) (by positivity) le_rfl (by norm_num))
          (le_trans (by norm_num : (50000 : ℝ) ≤ 2 ^ (16 : ℤ)) (two_le (by norm_num))) (by norm_num))
      linarith
    have n := (add_ru_up M a' rrUp sumbig).1
    have p := pow2i_val (e := 100) (by norm_num) (by norm_num)
    obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin n.1
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin p.1
    rw [ex, ey]
    change x ≤ y
    have xv : x = (M.add_ru (M.mul_ru (aN.norm 0) (pow2i s)) rr).val := by rw [ex]; rfl
    have yv : y = (pow2i 100).val := by rw [ey]; rfl
    rw [xv, yv, p.2]
    exact n.2.2.trans total
  -- the run
  have run : NormRun M D (fun i : Fin 1 => aN.norm i) (fun i : Fin 1 => aQ.rest i) := by
    refine ⟨g, 100, basis, fun _ => 0, m, beforeN, beforeQ, aN, aR, aQ, rfl, rfl, gD, ⟨by norm_num, by norm_num⟩, rfl,
      by norm_num [hg, hg0], by norm_num [hg, hg0], by norm_num [hg, hg0, parts], ?_, ?_, by norm_num [hg, hg0], ?_,
      kernel, ints, rfl, isSome, ?_, ⟨noN, noQ⟩, fun i => ⟨rfl, rfl⟩⟩
    · intro a _
      rw [gD]
      unfold Rows.e; rw [noexp]; simp [inner_e]
    · intro h
      simp [hg, hg0] at h
    · intro a ha
      simp [hbasis, examplePlan] at ha
    · intro e' he' i hi
      have : e' = e := Option.some.inj (he'.symm.trans he)
      rw [this]
  have wr : WordRows w D := by
    refine ⟨rfl, rfl, fun i t => ?_, fun z => m.lo z, rfl, fun i t => ?_⟩
    · rw [Subsingleton.elim i 0, Subsingleton.elim t 0]; exact ⟨rfl, rfl⟩
    · rw [Subsingleton.elim i 0, Subsingleton.elim t 0]; exact ⟨rfl, rfl⟩
  have above := normAbove_of_run M wr (by norm_num : 1 ≤ 40401) run 0
  refine ⟨D, _, _, wr, run, ?_, ?_⟩
  · change arith.residue_product.RowSize (aN.norm 0) (aQ.rest 0)
    have e605 : (2 : ℝ) ^ (400 : ℤ) ≤ 2 ^ (605 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have restFin : Up (aQ.rest 0) ((1 + 2 * u) * (40000 * 2 ^ (480 : ℤ)) + etaMin) := by
      rw [rest_eq.1]
      have prod : (40000 : ℝ) * 2 ^ (-s) ≤ big := by
        exact big_of (two_mul_le (k := 16) (by norm_num) (by positivity) ms480 (by norm_num))
      refine (mul_ru_up M rrUp Pm prod).1.mono ?_
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ms480 (by norm_num))
        (by linarith)) le_rfl
    refine ⟨⟨nfin, restFin.1⟩, ⟨n0, ntop.trans e605, ?_⟩, ⟨restFin.2.1, ?_, ?_⟩⟩
    · by_cases h : (aN.norm 0).val = 0
      · exact Or.inl h
      · exact Or.inr (floor h)
    · refine restFin.2.2.trans ?_
      have a := mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 2 by linarith)
        (show (0 : ℝ) ≤ 40000 * 2 ^ (480 : ℤ) by positivity)
      have b : 2 * (40000 * (2 : ℝ) ^ (480 : ℤ)) + 1 ≤ 2 ^ (604 : ℤ) := by
        refine two_add (a := 603) (two_mul_le (k := 1) (by norm_num) (by positivity)
          (two_mul_le (k := 16) (b := 496) (by norm_num) (by positivity) le_rfl (by norm_num)) (by norm_num))
          (one_le_zpow₀ (by norm_num) (by norm_num)) (by norm_num)
      exact (add_le_add a η1).trans b
    · rw [rest_eq.1]
      rcases rrz with h | h
      · left
        have z : IsFloat64 (0 : ℝ) := isFloat64_zero
        obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin rrUp.1
        have x0 : x = 0 := by rw [ex] at h; exact h
        rw [mul_ru_finite M rrUp.1 Pm.1, h, zero_mul, roundRUVal_eq_self M z]
        rfl
      · right
        have prod : (40000 : ℝ) * 2 ^ (-s) ≤ big := by
          exact big_of (two_mul_le (k := 16) (by norm_num) (by positivity) ms480 (by norm_num))
        refine le_trans ?_ (mul_ru_up M rrUp Pm prod).2
        rw [mv]
        have a : (2 : ℝ) ^ (-980 : ℤ) = 2 ^ (-500 : ℤ) * 2 ^ (-480 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        rw [a]
        exact mul_le_mul h (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) rrUp.2.1
  · have weighted : ∑ a ∈ Finset.range D.n_vals, D.weighted 0 a ≤ (aN.norm 0).val ^ 2 := by
      obtain ⟨t, ⟨-, sum, -⟩, -⟩ := ok.1 0 (by norm_num)
      exact (sum nfin).2.1
    have w0 : D.weighted 0 0 = (|(w 0 0).hi.val| + |(w 0 0).lo.val|) ^ 2 := by
      unfold Rows.weighted weighted_sq
      rw [noexp, ← at0.1, ← at0.2]
      simp [inner_e, Rows.h, Rows.l]
    have w1 : D.weighted 0 1 = (|(w 0 0).ihi.val| + |(w 0 0).ilo.val|) ^ 2 := by
      unfold Rows.weighted weighted_sq
      rw [noexp, ← at1.1, ← at1.2]
      simp [inner_e, Rows.h, Rows.l]
    rw [nv, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, w0, w1] at weighted
    rw [Fin.sum_univ_one]
    exact weighted

end Common.Lengths.PartC
