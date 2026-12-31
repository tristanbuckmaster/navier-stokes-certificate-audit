import Audit.adjoint.AdjointCellRemainderLemmas
import Audit.adjoint.AdjointCellFormLarge

/-!
The proof of `cell_bounds.remainder_rounding.contract` (statement in `AdjointCellRemainder.lean`).
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra

/-- The larger weights on the keys of the half torus, `m >= 3`: at most `4/5 (mult/2)`, `4/5 (mult/2)`, `4 mult`. -/
lemma cell_bounds.hLarge_le {m : ℕ} (hm : 3 ≤ m) {h : ℤ × ℤ} (hh : 0 < h.1 + h.2 ∨ (h.1 + h.2 = 0 ∧ 0 ≤ h.1)) :
    (0 ≤ cell_bounds.hLarge m h 0 ∧ cell_bounds.hLarge m h 0 ≤ 4 / 5 * ((if h = 0 then 1 else 2) / 2)) ∧
    (0 ≤ cell_bounds.hLarge m h 1 ∧ cell_bounds.hLarge m h 1 ≤ 4 / 5 * ((if h = 0 then 1 else 2) / 2)) ∧
    (0 ≤ cell_bounds.hLarge m h 2 ∧ cell_bounds.hLarge m h 2 ≤ 4 * (if h = 0 then 1 else 2)) := by
  set mult : ℝ := if h = 0 then 1 else 2 with hmult
  have mult0 : 0 ≤ mult := by rw [hmult]; split_ifs <;> norm_num
  set o : ℤ := (m : ℤ) * (h.1 + h.2) with ho
  have far : o = 0 ∨ 3 ≤ o := by
    rcases hh with hh | hh
    · right
      have h1 : 1 ≤ h.1 + h.2 := hh
      have m3 : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have := mul_le_mul m3 h1 (by norm_num) (by omega)
      rwa [mul_one] at this
    · left
      rw [ho, hh.1, mul_zero]
  have side : ∀ s : ℝ, 1 ≤ s ^ 2 → mult / 2 / (s ^ 2 + 1 / 4) ≤ 4 / 5 * (mult / 2) := by
    intro s hs
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs mult0]
  have p1 : (1 : ℝ) ≤ ((o : ℝ) + 1) ^ 2 := by
    rcases far with f | f
    · rw [f]; norm_num
    · have : (3 : ℝ) ≤ o := by exact_mod_cast f
      nlinarith
  have p2 : (1 : ℝ) ≤ ((o : ℝ) - 1) ^ 2 := by
    rcases far with f | f
    · rw [f]; norm_num
    · have : (3 : ℝ) ≤ o := by exact_mod_cast f
      nlinarith
  have third : mult / ((o : ℝ) ^ 2 + 1 / 4) ≤ 4 * mult := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg mult0 (sq_nonneg (o : ℝ))]
  have e0 : cell_bounds.hLarge m h 0 = mult / 2 / (((o : ℝ) + 1) ^ 2 + 1 / 4) := rfl
  have e1 : cell_bounds.hLarge m h 1 = mult / 2 / (((o : ℝ) - 1) ^ 2 + 1 / 4) := rfl
  have e2 : cell_bounds.hLarge m h 2 = mult / ((o : ℝ) ^ 2 + 1 / 4) := rfl
  rw [e0, e1, e2]
  exact ⟨⟨by positivity, side _ p1⟩, ⟨by positivity, side _ p2⟩, ⟨by positivity, third⟩⟩

open cell_bounds in
theorem cell_bounds.remainderFrom_rounding.contract : cell_bounds.remainderFrom_rounding.Contract := by
  intro M lastError N1 nn N2 J1 J2 K m fw smp x q r back2 back1 src neg keys a1 a2 a3 e1 e2 e3 pot P Pr p hw weight wt
    w z A eA Aw ew g xe qe Re W hnn hK N14 N24 hJ1 hJ2 hm inj half hneg hsrc hb2 hb1 rep kept hx hq hr pad15 pad12
    sW sZ ids hadd hP hhw hW gn hg G hG Srem hSrem Srnd hSrnd
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  have wtn : ∀ n, NonNegOrInf (wt n) := fun n => (hW n).2.2.2.2.2.1
  unfold cell_bounds.remainderFrom at hSrem
  obtain ⟨t, ht, hSrem⟩ := Prog.mem_bind.1 hSrem
  -- the three calls of `add`
  have three' : ∀ c n k, NonNegOrInf (t c n k).2 ∧ ((t c n k).1.IsFin → (t c n k).2.IsFin → (G c n k).IsFin ∧
      ∃ d : ℂ, ‖d‖ ≤ 4 * u * ‖(G c n k).val‖ ∧
        ‖((G c n k).val + e1 c n k + e2 c n k + e3 c n k + d) - (t c n k).1.val‖ ≤
          (1 + 8 * u) * (t c n k).2.val + 1000 * etaMin) := by
    intro c n k
    have h := Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 ht c) n) k
    obtain ⟨s1, h1, h⟩ := Prog.mem_bind.1 h
    obtain ⟨s2, h2, h3⟩ := Prog.mem_bind.1 h
    exact add_three M (hadd c n k).1 (hadd c n k).2.1 (hadd c n k).2.2 h1 h2 h3
  have qe1 : ∀ n, qe n ≤ 1 := fun n => by
    rw [(hq n).2.2.1]; linarith [sq_nonneg (xe n)]
  have dd : ∀ c n k, ∃ d : ℂ, (t c n k).1.IsFin → (t c n k).2.IsFin → ‖d‖ ≤ 4 * u * ‖(G c n k).val‖ ∧
        ‖((G c n k).val + e1 c n k + e2 c n k + e3 c n k + d) - (t c n k).1.val‖ ≤
          (1 + 8 * u) * (t c n k).2.val + 1000 * etaMin := by
    intro c n k
    by_cases f : (t c n k).1.IsFin ∧ (t c n k).2.IsFin
    · obtain ⟨-, d, hd⟩ := (three' c n k).2 f.1 f.2
      exact ⟨d, fun _ _ => hd⟩
    · exact ⟨0, fun f1 f2 => absurd ⟨f1, f2⟩ f⟩
  choose d hd' using dd
  set g' : Fin 3 → Fin nn → Fin K → ℂ := fun c n k =>
    (G c n k).val + e1 c n k + e2 c n k + e3 c n k + d c n k with hg'
  have hh := fun k => hExact_le hm (half k)
  have W'0 : ∀ n, 0 ≤ W n * Re n ^ 2 := fun n => mul_nonneg (hW n).1 (sq_nonneg _)
  have H := cell_bounds.hardy.contract M nn K x q (fun c n k => (t c n k).1) (fun c n k => (t c n k).2) pot P Pr hw
    weight xe qe (fun n => W n * Re n ^ 2) g' p (fun c k => cell_bounds.hExact m (keys k) c) hnn hK hx
    (fun n => ⟨(hq n).1, (hq n).2.1.le, qe1 n, (hq n).2.2.2⟩)
    (fun c n k => ⟨(three' c n k).1, fun f1 f2 => (hd' c n k f1 f2).2⟩) hP
    (fun c k => ⟨(hhw c k).1, ((hh k).1 c).1, ((hh k).1 c).2, (hhw c k).2⟩)
    (fun n => ⟨W'0 n, (hW n).2.2.1, (hW n).2.2.2.1, (hW n).2.2.2.2.1⟩) Srem hSrem
  have R := cell_bounds.rounding.contract M nn A eA Aw ew g wt W hnn (fun s n => (sZ.1 s n).1)
    (fun s n => (sZ.1 s n).2) (fun s n => (sW.1 s n).1) (fun s n => (sW.1 s n).2) gn (fun f => (hg f).2)
    (fun n => ⟨(hW n).1, (hW n).2.1, (hW n).2.2.2.2.2.1, (hW n).2.2.2.2.2.2⟩) Srnd hSrnd
  refine ⟨H.1, R.1, fun fR fN => ?_⟩
  rcases isEmpty_or_nonempty (Fin K) with hK0 | hK0
  · refine ⟨0, 0, le_rfl, le_rfl, ?_, ?_, ?_, fun _ _ _ => 0, ?_, ?_, ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, Real.sqrt_zero, add_zero,
        le_refl]
    · rw [Real.sqrt_zero]; positivity
    · rw [Real.sqrt_zero]; positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero]
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero]
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, Real.sqrt_zero]
      positivity
  obtain ⟨finZ, finW, finG⟩ := rounding_fin M (fun s n => (sZ.1 s n).1) (fun s n => (sZ.1 s n).2)
    (fun s n => (sW.1 s n).1) (fun s n => (sW.1 s n).2) gn wtn hSrnd fN
  have post := hardy_fin M (qe := qe) hx (fun n => ⟨(hq n).1, (hq n).2.1.le, qe1 n, (hq n).2.2.2⟩)
    (fun c n k => (three' c n k).1) (fun c n k pk => (hP c n k pk).1) (fun c k => (hhw c k).1)
    (fun n => (hW n).2.2.2.1) hSrem fR
  have Gfin := fun c n k => ((three' c n k).2 (post c n k).1 (post c n k).2).1
  have hd := fun c n k => hd' c n k (post c n k).1 (post c n k).2
  -- the sizes at a node
  set AZ : Fin nn → Fin 16 → ℝ := fun n => cell_bounds.pad (fun s => (A s n).val) with hAZ
  set eZ : Fin nn → Fin 16 → ℝ := fun n => cell_bounds.pad (fun s => (eA s n).val) with heZ
  set AW : Fin nn → Fin 16 → ℝ := fun n => cell_bounds.pad (fun s => (Aw s n).val) with hAW
  set eW : Fin nn → Fin 16 → ℝ := fun n => cell_bounds.pad (fun s => (ew s n).val) with heW
  have pad0 : ∀ {k : ℕ} (v : Fin k → ℝ), (∀ i, 0 ≤ v i) → ∀ i, 0 ≤ cell_bounds.pad v i := by
    intro k v hv i
    unfold cell_bounds.pad; split_ifs
    exacts [hv _, le_rfl]
  have A0 : ∀ s n, 0 ≤ (A s n).val := fun s n => (sZ.1 s n).1.2 (finZ s n).1
  have eA0 : ∀ s n, 0 ≤ (eA s n).val := fun s n => (sZ.1 s n).2.2 (finZ s n).2
  have Aw0 : ∀ s n, 0 ≤ (Aw s n).val := fun s n => (sW.1 s n).1.2 (finW s n).1
  have ew0 : ∀ s n, 0 ≤ (ew s n).val := fun s n => (sW.1 s n).2.2 (finW s n).2
  -- one sample of the 16 slots
  have samp : ∀ n n1 n2 (s : Fin 16),
      (|w s n1 n n2| ≤ AW n s ∧ |(fw s n1 n n2).val| ≤ AW n s ∧
        ((fw s n1 n n2).IsFin → |(fw s n1 n n2).val - w s n1 n n2| ≤ eW n s)) ∧
      (|z s n1 n n2| ≤ AZ n s ∧ |(smp s n1 n n2).val| ≤ AZ n s ∧
        ((smp s n1 n n2).IsFin → |(smp s n1 n n2).val - z s n1 n n2| ≤ eZ n s)) := by
    intro n n1 n2 s
    constructor
    · by_cases hs : s.val < 15
      · have h := sW.2 ⟨s.val, hs⟩ n (finW _ n).1 (finW _ n).2 n1 n2
        have e1' : AW n s = (Aw ⟨s.val, hs⟩ n).val := by simp only [hAW, cell_bounds.pad, dif_pos hs]
        have e2' : eW n s = (ew ⟨s.val, hs⟩ n).val := by simp only [heW, cell_bounds.pad, dif_pos hs]
        rw [e1', e2']
        exact h
      · have h := pad15 s (not_lt.1 hs) n1 n n2
        have e1' : AW n s = 0 := by simp only [hAW, cell_bounds.pad, dif_neg hs]
        have e2' : eW n s = 0 := by simp only [heW, cell_bounds.pad, dif_neg hs]
        rw [e1', e2', h.1, h.2, val_float64Zero]
        simp
    · by_cases hs : s.val < 12
      · have h := sZ.2 ⟨s.val, hs⟩ n (finZ _ n).1 (finZ _ n).2 n1 n2
        have e1' : AZ n s = (A ⟨s.val, hs⟩ n).val := by simp only [hAZ, cell_bounds.pad, dif_pos hs]
        have e2' : eZ n s = (eA ⟨s.val, hs⟩ n).val := by simp only [heZ, cell_bounds.pad, dif_pos hs]
        rw [e1', e2']
        exact h
      · have h := pad12 s (not_lt.1 hs) n1 n n2
        have e1' : AZ n s = 0 := by simp only [hAZ, cell_bounds.pad, dif_neg hs]
        have e2' : eZ n s = 0 := by simp only [heZ, cell_bounds.pad, dif_neg hs]
        rw [e1', e2', h.1, h.2, val_float64Zero]
        simp
  set AN : Fin nn → ℝ := fun n => three (AZ n) * all15 (AW n) + three (AW n) * all12 (AZ n) with hAN
  set E0 : Fin nn → ℝ := fun n => three (AZ n) * all15 (eW n) + three (eZ n) * all15 (AW n) +
    three (AW n) * all12 (eZ n) + three (eW n) * all12 (AZ n) with hE0
  have sizes0 : ∀ n, (0 ≤ three (AZ n) ∧ 0 ≤ all15 (AW n) ∧ 0 ≤ three (AW n) ∧ 0 ≤ all12 (AZ n)) ∧
      (0 ≤ three (eZ n) ∧ 0 ≤ all15 (eW n) ∧ 0 ≤ three (eW n) ∧ 0 ≤ all12 (eZ n)) := by
    intro n
    have t3 : ∀ v : Fin 16 → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ three v := fun v h => by
      unfold three; linarith [h 0, h 3, h 6]
    have t15 : ∀ v : Fin 16 → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ all15 v := fun v h => by
      unfold all15
      linarith [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11, h 12, h 13, h 14]
    have t12 : ∀ v : Fin 16 → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ all12 v := fun v h => by
      unfold all12
      linarith [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11]
    have z1 : ∀ i, 0 ≤ AZ n i := pad0 _ fun s => A0 s n
    have z2 : ∀ i, 0 ≤ eZ n i := pad0 _ fun s => eA0 s n
    have w1 : ∀ i, 0 ≤ AW n i := pad0 _ fun s => Aw0 s n
    have w2 : ∀ i, 0 ≤ eW n i := pad0 _ fun s => ew0 s n
    exact ⟨⟨t3 _ z1, t15 _ w1, t3 _ w1, t12 _ z1⟩, ⟨t3 _ z2, t15 _ w2, t3 _ w2, t12 _ z2⟩⟩
  have AN0 : ∀ n, 0 ≤ AN n := fun n => by
    obtain ⟨⟨s1, s2, s3, s4⟩, -⟩ := sizes0 n
    exact add_nonneg (mul_nonneg s1 s2) (mul_nonneg s3 s4)
  have E00 : ∀ n, 0 ≤ E0 n := fun n => by
    obtain ⟨⟨s1, s2, s3, s4⟩, ⟨d1, d2, d3, d4⟩⟩ := sizes0 n
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg s1 d2) (mul_nonneg d1 s2)) (mul_nonneg s3 d4))
      (mul_nonneg d3 s4)
  have Rp : ∀ n, 0 < Re n := fun n => lt_of_lt_of_le (by norm_num) (hr n).2.1
  set D : Fin nn → ℝ := fun n => ((1 + 4 * u) * E0 n + 15 * u * AN n) / Re n + 10 ^ 5 * etaMin with hD
  set Y : Fin nn → ℝ := fun n => ((1 + 4 * u) * E0 n + (1 + 15 * u) * AN n) / Re n + 10 ^ 5 * etaMin with hY
  have D0 : ∀ n, 0 ≤ D n := fun n => by
    have := E00 n; have := AN0 n; have := Rp n
    simp only [hD]; positivity
  have Y0 : ∀ n, 0 ≤ Y n := fun n => by
    have := E00 n; have := AN0 n; have := Rp n
    simp only [hY]; positivity
  set F := fun c => cell_bounds.remSample M fw smp q r c with hF
  set ex : Fin 3 → Fin nn → Fin N1 → Fin N2 → ℝ := fun c n n1 n2 =>
    advection_exact (fun s => w s n1 n n2) (fun s => z s n1 n n2) (qe n) c / Re n with hex
  have an := fun c => hG c
  have Ffin : ∀ c n n1 n2, (F c n1 n n2).IsFin := by
    intro c n
    have S0 : 0 ≤ ∑ n1, ∑ n2, |(F c n1 n n2).val| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h := (an c n _ S0 (fun n1 n2 => by
      refine le_trans ?_ (Finset.single_le_sum (f := fun n1 => ∑ n2, |(F c n1 n n2).val|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ n1))
      exact Finset.single_le_sum (f := fun n2 => |(F c n1 n n2).val|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ n2)) (fun k => Gfin c n k)).1
    exact h hK0
  have each : ∀ c n n1 n2, |(F c n1 n n2).val - ex c n n1 n2| ≤ D n ∧ |(F c n1 n n2).val| ≤ Y n := by
    intro c n n1 n2
    have s2 : Real.sqrt (qe n) ^ 2 = qe n := Real.sq_sqrt (hq n).2.1.le
    have ct := advection_pair.contract M (wh := fun s => fw s n1 n n2) (zh := fun s => smp s n1 n n2) (qh := q n)
      (w := fun s => w s n1 n n2) (z := fun s => z s n1 n n2) (eW := eW n) (AW := AW n) (eZ := eZ n) (AZ := AZ n)
      (x := xe n) (q := qe n) (s := Real.sqrt (qe n)) (hq n).2.1 (qe1 n) s2 (hq n).2.2.2
      (fun i => (samp n n1 n2 i).1.2.2) (fun i => (samp n n1 n2 i).1.1) (fun i => (samp n n1 n2 i).1.2.1)
      (fun i => (samp n n1 n2 i).2.2.2) (fun i => (samp n n1 n2 i).2.1) (fun i => (samp n n1 n2 i).2.2.1)
      (pad0 _ fun s => ew0 s n) (pad0 _ fun s => eA0 s n) (ids n1 n n2).1 (ids n1 n n2).2.1 (ids n1 n n2).2.2
    have size := advection_size (w := fun s => w s n1 n n2) (z := fun s => z s n1 n n2) (AW := AW n) (AZ := AZ n)
      (hq n).2.1.le (qe1 n) (fun i => (samp n n1 n2 i).1.1) (fun i => (samp n n1 n2 i).2.1) c
    have eta71 : (2 : ℝ) ^ (-1071 : ℤ) = 8 * etaMin := by
      rw [etaMin_eq, show (-1071 : ℤ) = 3 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
        show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
    refine sample_err M (hr n).1 (hr n).2.1 (hr n).2.2.2 size (E00 n) (Ffin c n n1 n2) fun af => ?_
    have h := (ct.2 c af).2
    rw [eta71] at h
    exact h
  -- the errors of the modes
  set mult : Fin K → ℝ := fun k => if keys k = 0 then 1 else 2 with hmult
  have mult0 : ∀ k, 0 ≤ mult k := fun k => by simp only [hmult]; split_ifs <;> norm_num
  have box : ∀ k, |(keys k).1| ≤ (J1 : ℤ) ∧ |(keys k).2| ≤ (J2 : ℤ) := by
    intro k
    have h1 := (hsrc k).1
    have h2 := (hsrc k).2
    have l1 := (src k).1.isLt
    have l2 := (src k).2.isLt
    have b2 : |(keys k).2| ≤ (J2 : ℤ) := by rw [← h2]; omega
    refine ⟨?_, b2⟩
    split_ifs at h1 <;> rw [abs_le] <;> omega
  set ε : Fin 3 → Fin nn → Fin K → ℂ := fun c n k =>
    TwoStep.coeff (ex c n) (keys k).1 (keys k).2 - (G c n k).val - d c n k with hε
  set eta' : Fin nn → ℝ := fun n =>
    (1 + 1 / 10 ^ 10) * (E0 n + g.val * AN n) / Re n + 3 * 10 ^ 7 * etaMin with heta'
  have nK : Nonempty (Fin nn) → g.IsFin := finG
  have epsb : ∀ c n, ∑ k, mult k * ‖ε c n k‖ ^ 2 ≤ eta' n ^ 2 ∧ 0 ≤ eta' n := by
    intro c n
    have gf := nK ⟨n⟩
    set c0 : Fin K → ℂ := fun k => TwoStep.coeff (fun n1 n2 => (F c n1 n n2).val) (keys k).1 (keys k).2 with hc0
    set u1 : Fin K → ℂ := fun k => TwoStep.coeff (ex c n) (keys k).1 (keys k).2 - c0 k with hu1
    set u2 : Fin K → ℂ := fun k => (G c n k).val - c0 k with hu2
    set nrm : (Fin K → ℂ) → ℝ := fun v => Real.sqrt (∑ k, mult k * ‖v k‖ ^ 2) with hnrm
    have n1' : nrm u1 ≤ D n := by
      have e : ∀ k, u1 k = TwoStep.coeff (fun n1 n2 => ex c n n1 n2 - (F c n1 n n2).val) (keys k).1 (keys k).2 :=
        fun k => by simp only [hu1, hc0]; rw [coeff_sub]
      simp only [hnrm, e, hmult]
      exact modes_fin hJ1 hJ2 _ (D n) (D0 n) (fun n1 n2 => by rw [abs_sub_comm]; exact (each c n n1 n2).1) keys inj
        box half
    have n0' : nrm c0 ≤ Y n := by
      simp only [hnrm, hc0, hmult]
      exact modes_fin hJ1 hJ2 _ (Y n) (Y0 n) (fun n1 n2 => (each c n n1 n2).2) keys inj box half
    have n2' : nrm u2 ≤ (cell_bounds.gA N1 N2 - 66 * u) * Y n + 10 ^ 7 * etaMin := by
      have h := (an c n (Y n) (Y0 n) (fun n1 n2 => (each c n n1 n2).2) (fun k => Gfin c n k)).2
      exact h
    have gA0 : 0 ≤ cell_bounds.gA N1 N2 := by
      unfold cell_bounds.gA
      have := Real.sqrt_nonneg (N1 : ℝ)
      have := Real.sqrt_nonneg (N2 : ℝ)
      positivity
    have nG : nrm (fun k => (G c n k).val) ≤ Y n + (cell_bounds.gA N1 N2 * Y n + 10 ^ 7 * etaMin) := by
      have h := mink_norm mult c0 u2 (fun k => (G c n k).val) mult0 (fun k => by
        have e : (G c n k).val = c0 k + u2 k := by simp only [hu2]; ring
        rw [e]; exact norm_add_le _ _)
      have h2 : (cell_bounds.gA N1 N2 - 66 * u) * Y n ≤ cell_bounds.gA N1 N2 * Y n :=
        mul_le_mul_of_nonneg_right (by linarith) (Y0 n)
      refine h.trans (add_le_add n0' (n2'.trans (by linarith)))
    have n3' : nrm (d c n) ≤ 4 * u * (Y n + (cell_bounds.gA N1 N2 * Y n + 10 ^ 7 * etaMin)) := by
      have h1 : ∑ k, mult k * ‖d c n k‖ ^ 2 ≤ (4 * u) ^ 2 * ∑ k, mult k * ‖(G c n k).val‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd c n k).1 2) (mult0 k)
        refine this.trans (le_of_eq (by ring))
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left nG (by positivity))
    have n12 : nrm (fun k => u1 k - u2 k) ≤ nrm u1 + nrm u2 :=
      mink_norm mult u1 u2 (fun k => u1 k - u2 k) mult0 (fun k => norm_sub_le _ _)
    have n123 : nrm (ε c n) ≤ nrm (fun k => u1 k - u2 k) + nrm (d c n) :=
      mink_norm mult (fun k => u1 k - u2 k) (d c n) (ε c n) mult0 (fun k => by
        have e : ε c n k = (u1 k - u2 k) - d c n k := by simp only [hε, hu1, hu2]; ring
        rw [e]; exact norm_sub_le _ _)
    have C := constants_rem N14 N24 (E00 n) (AN0 n) (Rp n) (hg gf).1 (D := D n) (Y := Y n) rfl rfl
    have total : nrm (ε c n) ≤ eta' n := by
      simp only [heta']
      linarith
    have S0 : 0 ≤ ∑ k, mult k * ‖ε c n k‖ ^ 2 := Finset.sum_nonneg fun k _ => mul_nonneg (mult0 k) (sq_nonneg _)
    have e0 : 0 ≤ eta' n := (Real.sqrt_nonneg _).trans total
    refine ⟨?_, e0⟩
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) total 2
    rwa [Real.sq_sqrt S0] at this
  have H2 := H.2 fR
  have R2 := R.2 fN
  -- the exact modes are those of `hardy` plus the errors
  have split : ∀ n k c, cell_bounds.Cart (xe n) (qe n) (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c n k)
      (fun c => if pot k then p c n k else 0) c =
      cell_bounds.Cart (xe n) (qe n) (fun i => g' i n k) (fun c => if pot k then p c n k else 0) c +
        cell_bounds.Cart (xe n) (qe n) (fun i => ε i n k) 0 c := by
    intro n k c
    have e : (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c n k) = fun i => g' i n k + ε i n k := by
      funext i
      simp only [cell_bounds.gexact, hg', hε, hex]
      ring
    rw [e]
    exact Cart_add _ _ _ _ _ _
  set wgt : Fin nn × Fin K × Fin 3 → ℝ := fun i => W i.1 * Re i.1 ^ 2 *
    (if i.2.2 = 2 then cell_bounds.hExact m (keys i.2.1) 2
      else qe i.1 * cell_bounds.hExact m (keys i.2.1) i.2.2) with hwgt
  have wgt0 : ∀ i, 0 ≤ wgt i := fun i => by
    simp only [hwgt]
    refine mul_nonneg (W'0 _) ?_
    split_ifs
    · exact ((hh _).1 2).1
    · exact mul_nonneg (hq _).2.1.le ((hh _).1 _).1
  have asSum : ∀ C : Fin nn → Fin K → Fin 3 → ℂ,
      ∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hExact m (keys k)) (C n k) =
        ∑ i : Fin nn × Fin K × Fin 3, wgt i * ‖C i.1 i.2.1 i.2.2‖ ^ 2 := by
    intro C
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_three]
    simp only [hwgt, cell_bounds.form, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, if_false,
      if_true]
    ring
  have M1 := mink_norm wgt
    (fun i => cell_bounds.Cart (xe i.1) (qe i.1) (fun j => g' j i.1 i.2.1)
      (fun c => if pot i.2.1 then p c i.1 i.2.1 else 0) i.2.2)
    (fun i => cell_bounds.Cart (xe i.1) (qe i.1) (fun j => ε j i.1 i.2.1) 0 i.2.2)
    (fun i => cell_bounds.Cart (xe i.1) (qe i.1) (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c i.1 i.2.1)
      (fun c => if pot i.2.1 then p c i.1 i.2.1 else 0) i.2.2) wgt0
    (fun i => by rw [split]; exact norm_add_le _ _)
  rw [← asSum (fun n k c => cell_bounds.Cart (xe n) (qe n) (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c n k)
      (fun c => if pot k then p c n k else 0) c),
    ← asSum (fun n k c => cell_bounds.Cart (xe n) (qe n) (fun j => g' j n k) (fun c => if pot k then p c n k else 0) c),
    ← asSum (fun n k c => cell_bounds.Cart (xe n) (qe n) (fun j => ε j n k) 0 c)] at M1
  -- the part of the errors
  have E2 : ∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hExact m (keys k))
      (cell_bounds.Cart (xe n) (qe n) (fun j => ε j n k) 0) ≤
      ∑ n, W n * Re n ^ 2 * (9 * eta' n ^ 2) := by
    refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (W'0 n)
    have h := ModeBounds.form_le (Fin K) mult (fun k => cell_bounds.hExact m (keys k) 0)
      (fun k => cell_bounds.hExact m (keys k) 1) (fun k => cell_bounds.hExact m (keys k) 2) (ε 0 n) (ε 1 n) (ε 2 n)
      (xe n) (qe n) (eta' n) mult0 (fun k => ⟨((hh k).1 0).1, (hh k).2.1⟩) (fun k => ⟨((hh k).1 1).1, (hh k).2.2.1⟩)
      (fun k => ⟨((hh k).1 2).1, (hh k).2.2.2⟩) (hx n).2.1 (hq n).2.2.1 (epsb 0 n).2 (epsb 0 n).1 (epsb 1 n).1
      (epsb 2 n).1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h
    simp only [cell_bounds.form, cell_bounds.Cart, Pi.zero_apply, add_zero]
  -- the same with the larger weights
  have E2L : ∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hLarge m (keys k))
      (cell_bounds.Cart (xe n) (qe n) (fun j => ε j n k) 0) ≤
      ∑ n, W n * Re n ^ 2 * (9 * eta' n ^ 2) := by
    refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (W'0 n)
    have hl := fun k => cell_bounds.hLarge_le hm (half k)
    have h := CellMath.form_le_large (Fin K) mult (fun k => cell_bounds.hLarge m (keys k) 0)
      (fun k => cell_bounds.hLarge m (keys k) 1) (fun k => cell_bounds.hLarge m (keys k) 2) (ε 0 n) (ε 1 n) (ε 2 n)
      (xe n) (qe n) (eta' n) mult0 (fun k => (hl k).1) (fun k => (hl k).2.1) (fun k => (hl k).2.2)
      (hx n).2.1 (hq n).2.2.1 (epsb 0 n).2 (epsb 0 n).1 (epsb 1 n).1 (epsb 2 n).1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h
    simp only [cell_bounds.form, cell_bounds.Cart, Pi.zero_apply, add_zero]
  -- the end
  have eta0 : ∀ n, 0 ≤ E0 n + g.val * AN n := fun n =>
    add_nonneg (E00 n) (mul_nonneg (gn.2 (nK ⟨n⟩)) (AN0 n))
  have nodes := sum_nodes hnn W Re (fun n => E0 n + g.val * AN n) (fun n => (hW n).1) (fun n => (hW n).2.2.1)
    (fun n => (Rp n).le) eta0
  rcases nodes with nodes | ⟨n, hn⟩
  swap
  · exact absurd hn (Rp n).ne'
  have etaEq : ∀ n, cell_bounds.eta A eA Aw ew g.val n = E0 n + g.val * AN n := by
    intro n
    have v3 : ∀ f : Fin 12 → ℝ, three (cell_bounds.pad f) = ∑ v : Fin 3, f (cell_bounds.vals (by norm_num) v) := by
      intro f
      rw [Fin.sum_univ_three]
      rfl
    have v3' : ∀ f : Fin 15 → ℝ, three (cell_bounds.pad f) = ∑ v : Fin 3, f (cell_bounds.vals (by norm_num) v) := by
      intro f
      rw [Fin.sum_univ_three]
      rfl
    have v12 : ∀ f : Fin 12 → ℝ, all12 (cell_bounds.pad f) = ∑ s, f s := by
      intro f
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
      rfl
    have v15 : ∀ f : Fin 15 → ℝ, all15 (cell_bounds.pad f) = ∑ s, f s := by
      intro f
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
      rfl
    simp only [cell_bounds.eta, hE0, hAN, hAZ, heZ, hAW, heW, v3, v3', v12, v15]
  simp only [etaEq] at R2
  have s1 := H2
  have s2 := (Real.sqrt_le_sqrt E2).trans nodes
  have I0 : ∀ C : Fin nn → Fin K → Fin 3 → ℂ,
      0 ≤ ∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hExact m (keys k)) (C n k) := by
    intro C
    rw [asSum]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (wgt0 i) (sq_nonneg _)
  refine ⟨_, _, I0 (fun n k c => cell_bounds.Cart (xe n) (qe n) (fun j => g' j n k)
      (fun c => if pot k then p c n k else 0) c),
    I0 (fun n k c => cell_bounds.Cart (xe n) (qe n) (fun j => ε j n k) 0 c), M1, s1, ?_,
    fun c n k => ε c n k, ?_, rfl, ?_⟩
  rotate_left
  · have g'eq : ∀ n k, (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c n k - ε c n k) =
        fun c => g' c n k := by
      intro n k
      funext c
      simp only [cell_bounds.gexact, hg', hε, hex]
      ring
    simp only [g'eq]
  · have s2L := (Real.sqrt_le_sqrt E2L).trans nodes
    have two : Real.sqrt ((1 + 1 / 10 ^ 9) * Srnd.val) + 1 / 10 ^ 110 + 1 / 10 ^ 110 =
        Real.sqrt ((1 + 1 / 10 ^ 9) * Srnd.val) + 2 / 10 ^ 110 := by ring
    linarith
  have two : Real.sqrt ((1 + 1 / 10 ^ 9) * Srnd.val) + 1 / 10 ^ 110 + 1 / 10 ^ 110 =
      Real.sqrt ((1 + 1 / 10 ^ 9) * Srnd.val) + 2 / 10 ^ 110 := by ring
  linarith

theorem cell_bounds.remainder_rounding.contract : cell_bounds.remainder_rounding.Contract := by
  intro M lastError N1 nn N2 J1 J2 K m fw smp x q r back2 back1 src neg keys a1 a2 a3 e1 e2 e3 pot P Pr p hw weight wt
    w z A eA Aw ew g xe qe Re W hnn hK N14 N24 hJ1 hJ2 hm inj half hneg hsrc hb2 hb1 rep kept hx hq hr pad15 pad12
    sW sZ ids hadd hP hhw hW gn hg Srem hSrem Srnd hSrnd
  rw [cell_bounds.remainder_eq] at hSrem
  obtain ⟨G, hG, hSrem⟩ := Prog.mem_bind.1 hSrem
  have an : ∀ c, cell_bounds.Analysed (cell_bounds.remSample M fw smp q r c) keys (G c) := fun c =>
    cell_bounds.analysis.contract M lastError N1 nn N2 J1 J2 K _ back2 back1 src neg keys
      N14 N24 hJ1 hJ2 inj half hneg hsrc hb2 hb1 rep kept (G c) (Prog.mem_each.1 hG c)
  exact cell_bounds.remainderFrom_rounding.contract M lastError N1 nn N2 J1 J2 K m fw smp x q r back2 back1 src neg keys
    a1 a2 a3 e1 e2 e3 pot P Pr p hw weight wt w z A eA Aw ew g xe qe Re W hnn hK N14 N24 hJ1 hJ2 hm inj half hneg hsrc
    hb2 hb1 rep kept hx hq hr pad15 pad12 sW sZ ids hadd hP hhw hW gn hg G an Srem hSrem Srnd hSrnd

/-- The two columns together: what the page says of REMAINDER and ROUNDING. -/
theorem cell_bounds.remainder_rounding.total {I E' E'' Srem Srnd : ℝ} (h : Real.sqrt I ≤ Real.sqrt E' + Real.sqrt E'')
    (h1 : Real.sqrt E' ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * Srem) + 1 / 10 ^ 110)
    (h2 : Real.sqrt E'' ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * Srnd) + 2 / 10 ^ 110) :
    Real.sqrt I ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * Srem) + Real.sqrt ((1 + 1 / 10 ^ 9) * Srnd) + 3 / 10 ^ 110 := by
  have three : (1 : ℝ) / 10 ^ 110 + 2 / 10 ^ 110 = 3 / 10 ^ 110 := by ring
  linarith

/-- The hypotheses on the program hold for some run: it has a result. -/
theorem cell_bounds.remainder.exists_result (M : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true])
    {N1 nn N2 J1 J2 K : ℕ} (room2 : arith.fma_products.ceil_div (N1 * nn) 64 *
      arith.fma_products.ceil_div ((J2 + 1) * 2) 64 < 2 ^ 31)
    (room1 : arith.fma_products.ceil_div (2 * J1 + 1) 64 * arith.fma_products.ceil_div (nn * (J2 + 1)) 64 < 2 ^ 31)
    (fw : Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val) (smp : Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val)
    (x q r : Fin nn → Float64Val) (back2 : Fin N2 → Fin (J2 + 1) → Fin 2 → Float64Val)
    (back1 : Fin (2 * J1 + 1) → Fin N1 → ComplexF) (src : Fin K → Fin (2 * J1 + 1) × Fin (J2 + 1))
    (neg : Fin K → Bool) (a1 a2 a3 : Fin 3 → Fin nn → Fin K → Option (ComplexF × Float64Val)) (pot : Fin K → Bool)
    (P : Fin 3 → Fin nn → Fin K → ComplexF) (Pr : Fin 3 → Fin nn → Fin K → Float64Val)
    (hw : Fin 3 → Fin K → Float64Val) (weight : Fin nn → Float64Val) :
    ∃ S, S ∈ cell_bounds.remainder M lastError fw smp x q r back2 back1 src neg a1 a2 a3 pot P Pr hw weight := by
  unfold cell_bounds.remainder
  have an : ∀ F : Fin N1 → Fin nn → Fin N2 → Float64Val,
      ∃ G, G ∈ cell_bounds.analysis M lastError F back2 back1 src neg := by
    intro F
    unfold cell_bounds.analysis
    refine Prog.exists_bind (arith.fma_products.exists_product M one two _ _ room2) fun _ _ => ?_
    exact Prog.exists_bind (arith.fma_products.exists_product M one two _ _ room1) fun _ _ => Prog.exists_pure _
  refine Prog.exists_bind (Prog.exists_each fun c => an _) fun G _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun c => Prog.exists_each fun nd => Prog.exists_each fun k => ?_)
    fun t _ => cell_bounds.hardy.exists_result M _ _ _ _ _ _ _ _ _
  have ad : ∀ (s : ComplexF × Float64Val) (o : Option (ComplexF × Float64Val)),
      ∃ t, t ∈ cell_bounds.add M s o := by
    intro s o
    unfold cell_bounds.add
    rcases o with _ | ⟨m, rr⟩
    · exact Prog.exists_pure _
    · exact Prog.exists_bind (torch_modulus.exists_result _) fun _ _ => Prog.exists_pure _
  refine Prog.exists_bind (ad _ _) fun _ _ => ?_
  exact Prog.exists_bind (ad _ _) fun _ _ => ad _ _

#print axioms adjoint.adjoint_defect.cell_bounds.remainder_rounding.contract
#print axioms adjoint.adjoint_defect.cell_bounds.remainder.exists_result

end adjoint.adjoint_defect
