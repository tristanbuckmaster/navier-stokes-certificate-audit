import Audit.Common.Lengths.PartCNormRun

/-!
# Part C: the data of a run can hold together, with a result

`TorusWitness` (`TorusData.lean`): **proved** (`torusWitness`). One key `(0, 0)`, `N1 = N2 = 1`, amplitudes 0, both roots the ball of
`roots_of_unity` for the exact Arb balls 1 and 0. The torus matrix is then one ball; the norms of its row and of the
row of zeros are those that the norm kernels and `row_integers` give.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables
open arith.kernels.exact_arith arith.kernels.residue_product bounds.arb_tables

namespace Common.Lengths.PartC

variable (M : ArithModel)

/-! ### The run -/

/-- **A run with the data of `TorusData`, and with a result.** -/
theorem torusWitness : TorusWitness := by
  intro M
  have z00 : IsFloat64 (0 : ℝ) := isFloat64_zero
  have z0 : float64Zero.val = 0 := rfl
  -- the root ball
  set ca : Arb := ⟨1, 0, le_rfl⟩ with hca
  set sa : Arb := ⟨0, 0, le_rfl⟩ with hsa
  have tight : ∀ v : Arb, v.rad = 0 → (v.mid = 0 ∨ v.mid = 1) → ∃ p : RealBall, TightBall M v p := by
    intro v r mid
    have fl : IsFloat64 v.mid := by
      rcases mid with h | h <;> rw [h]
      · exact z00
      · exact isFloat64_one
    have rnm : M.rn v.mid = v.mid := rn_of_isFloat64 M fl
    have om : |v.mid| ≤ omegaMax := fl.2
    have hv : (lit M v.mid).val = v.mid := by rw [(lit_val M om).2, rnm]
    have dz : v.mid - (lit M v.mid).val = 0 := by rw [hv, sub_self]
    have lz : (lit M (v.mid - (lit M v.mid).val)).val = 0 := by
      have o0 : |(0 : ℝ)| ≤ omegaMax := z00.2
      rw [dz, (lit_val M o0).2, rn_zero]
    refine ⟨⟨lit M v.mid, lit M (v.mid - (lit M v.mid).val), pair_radius M (lit M 0)⟩, rfl, rfl, 0, ?_, ?_, rfl⟩
    · intro x hx
      have e : x = v.mid := by
        have h : |x - v.mid| ≤ v.rad := hx
        rw [r] at h
        exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
      change |x - (lit M v.mid).val - (lit M (v.mid - (lit M v.mid).val)).val| ≤ 0
      rw [lz, hv, e, sub_self, sub_zero, abs_zero]
    · exact add_nonneg (add_nonneg (abs_nonneg _) (by rw [r])) (by positivity)
  obtain ⟨p, tp⟩ := tight ca rfl (Or.inr rfl)
  obtain ⟨q, tq⟩ := tight sa rfl (Or.inl rfl)
  set r : ComplexBall := ⟨p.hi, p.lo, q.hi, q.lo, M.mul_rn (M.add_rn p.rad q.rad) (lit M (1 + 2 ^ (-50 : ℤ)))⟩ with hr
  have trb : TightRootBall M ca sa r := ⟨p, q, tp, tq, rfl⟩
  have angle : ∀ a : Fin 1, 2 * Real.pi * ((a : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 := fun a => by
    have : (a : ℕ) = 0 := by omega
    rw [this]; simp
  have cc : ca.Contains (Real.cos 0) := by
    change |Real.cos 0 - 1| ≤ 0
    rw [Real.cos_zero, sub_self, abs_zero]
  have ss : sa.Contains (Real.sin 0) := by
    change |Real.sin 0 - 0| ≤ 0
    rw [Real.sin_zero, sub_self, abs_zero]
  have tr : RootsRun M (N := 1) (fun _ => r) := by
    refine ⟨fun _ => ca, fun _ => sa, fun a => ?_⟩
    rw [angle a]
    exact ⟨cc, ss, by change (0 : ℝ) ≤ _; positivity, by change (0 : ℝ) ≤ _; positivity, trb⟩
  obtain ⟨-, -, -, -, rb, -⟩ := tight_root M (t := 0) cc ss (by change (0 : ℝ) ≤ _; positivity)
    (by change (0 : ℝ) ≤ _; positivity) trb
  -- the one entry of the torus matrix
  set m : Float64Val := orbit.torus.factor none (0 : ℤ × ℤ) with hm
  have mone : m = float64One := by
    rw [hm]; unfold orbit.torus.factor float64One; simp
  have mz : M.mul_rn float64Zero m = float64Zero := by
    have mfin : m.IsFin := by rw [mone]; trivial
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin mfin
    rw [e, show float64Zero = .finite 0 z00 from rfl, mul_rn_fin, zero_mul]
    exact roundRNVal_eq_self M z00
  set mb : RealBall := ⟨m, M.mul_rn float64Zero m, M.mul_rn float64Zero m⟩ with hmb
  set v := Common.TorusKernel.torusValue M false r r mb with hv
  have vb : BoundC v 100 := by
    have p4 : (2 : ℝ) ^ (7 : ℤ) ≤ P400 := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have five : (5 : ℝ) ≤ P400 := le_trans (by norm_num) p4
    have hund : (30 : ℝ) ≤ P400 := le_trans (by norm_num) p4
    have two : (2 : ℝ) ≤ P400 := le_trans (by norm_num) p4
    have g : grow ≤ 101 / 100 := by unfold grow; norm_num
    have t : tiny ≤ 1 / 100 := by
      unfold tiny
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-990 : ℤ) ≤ -7 by norm_num)) (by norm_num)
    have prod : BoundC (ball_mul_CC M r r) 30 := by
      have h := mul_CC_size M rb rb five five
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.trans ?_⟩
      linarith
    have mbb : BoundR mb 2 := by
      rw [hmb, mz, mone]
      refine ⟨trivial, trivial, trivial, le_of_eq z0.symm, ?_⟩
      change |(1 : ℝ)| + |float64Zero.val| + float64Zero.val ≤ 2
      rw [z0]; norm_num
    set c : ComplexBall := ⟨(ball_mul_CC M r r).hi, (ball_mul_CC M r r).lo, (ball_mul_CC M r r).ihi.neg,
      (ball_mul_CC M r r).ilo.neg, (ball_mul_CC M r r).rad⟩ with hc
    have cb : BoundC c 30 := by
      obtain ⟨h1, h2, h3, h4, h5, r0, s⟩ := prod
      refine ⟨h1, h2, isFin_neg_iff.2 h3, isFin_neg_iff.2 h4, h5, r0, ?_⟩
      unfold sizeC at s ⊢
      simpa [hc, val_neg, abs_neg] using s
    have h := mul_CR_size M cb mbb hund two
    have e : v = ball_mul_CR M c mb := Common.TorusKernel.torusValue_eq M false r r mb
    rw [e]
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.trans ?_⟩
    linarith
  set E : Fin (1 * 1) → Fin 1 → ComplexBall := fun _ _ => v with hE
  set amps : Fin 1 → Fin 1 → ComplexBall := fun _ _ => zeroC with hamps
  have zb : BoundC (amps 0 0) 100 := by
    change BoundC zeroC 100
    refine ⟨trivial, trivial, trivial, trivial, trivial, le_of_eq z0.symm, ?_⟩
    change |float64Zero.val| + |float64Zero.val| + |float64Zero.val| + |float64Zero.val| + float64Zero.val ≤ 100
    rw [z0]; norm_num
  -- what the middles must satisfy
  set Fits : (n : ℕ) → (Fin n → Fin 1 → ComplexBall) → (Fin (1 * 1) → Fin 1 → ComplexBall) →
      orbit.torus.Middles n (1 * 1) → Prop := fun n a b o =>
    ∀ (A : Fin n → Fin 1 → ℂ) (B : Fin (1 * 1) → Fin 1 → ℂ),
    (∀ i k, EnclosesC (a i k) (A i k)) → (∀ j k, EnclosesC (b j k) (B j k)) →
    arith.balls.RowsFit (k := .complex) a A o.radA ∧ arith.balls.RowsFit (k := .complex) b B o.radB ∧
    arith.balls.MiddleFits (k := .real) o.h o.l o.row1 o.row2 o.col1 o.col2 (fun i j =>
      ∑ t : Fin 1 ⊕ Fin 1,
        ((Sum.elim (fun k => (arith.balls.midpoint (k := .complex) (a i k)).re)
          (fun k => (arith.balls.midpoint (k := .complex) (a i k)).im) t : ℝ) : ℂ) *
        ((Sum.elim (fun k => (arith.balls.midpoint (k := .complex) (b j k)).re)
          (fun k => (arith.balls.midpoint (k := .complex) (b j k)).im) t : ℝ) : ℂ)) ∧
    (∀ i, ∑ t, ‖arith.balls.midpoint (k := .complex) (a i t)‖ ^ 2 ≤ (o.row2 i).val ^ 2) ∧
    (∀ j, ∑ t, ‖arith.balls.midpoint (k := .complex) (b j t)‖ ^ 2 ≤ (o.col1 j).val ^ 2) with hFits
  set T : TorusRun := ⟨1, 1, 1, Nat.one_pos, Nat.one_pos, Common.TorusKernel.torusKernel M false,
    fun n a b => Prog.any fun o => MiddlesRun M a b o ∧ Fits n a b o, fun _ => 0, fun _ => r, fun _ => r⟩ with hT
  have kc := Common.TorusKernel.torusKernel_contract M false
  have mat : ∀ X ∈ T.matrices M, X = E := by
    intro X hX
    funext i k
    have h : X i k = Common.TorusKernel.torusValue M false r r mb ∨
        X i k = Common.TorusKernel.torusValue M false r r mb := hX i k
    exact h.elim id id
  have data : TorusData M T := by
    refine ⟨by change (1 : ℕ) ≤ 40401; norm_num, kc, kernel_formula M, fun n => ?_, fun n a b o ho => ho.1,
      tr, tr⟩
    intro a b o ho A B hA hB
    exact ho.2 A B hA hB
  refine ⟨T, data, Nat.one_pos, ?_⟩
  -- one result of the middles
  have some_middle : ∃ o : orbit.torus.Middles 1 (1 * 1), MiddlesRun M amps E o ∧ Fits 1 amps E o := by
    obtain ⟨Da, na, ra, wa, runa, sizea, lowa⟩ := normRun_one M amps zb
    obtain ⟨Db, nb, rb', wb, runb, sizeb, lowb⟩ := normRun_one M (fun _ _ => v) vb
    -- the norms of the radii
    have radrun : ∀ (x : ComplexBall), x.rad.IsFin → ∃ nrm : Fin 1 → Float64Val,
        RadRun M (n := 1) (K := 1) (fun _ _ => x.rad) nrm ∧ NonNegOrInf (nrm 0) ∧
        ((nrm 0).IsFin → x.rad.val ^ 2 ≤ (nrm 0).val ^ 2) := by
      intro x xf
      set D : Rows := ⟨fun _ => x.rad, none, 1, 1, 0, none, 1⟩ with hD
      set bN : Norms := ⟨fun _ => float64Zero, none, False⟩ with hbN
      set aN := row_norms_by_warp M D 1 1 100 bN with haN
      have ok : NormsOk M D 1 100 bN aN := row_norms_by_warp.contract M (fun a _ => by
        unfold Rows.e; simp [hD, inner_e]) (by norm_num) haN.symm
      obtain ⟨s, ⟨nn, sum, -⟩, -⟩ := ok.1 0 (by norm_num)
      refine ⟨fun i => aN.norm i, ⟨D, 100, bN, aN, rfl, rfl, rfl, fun _ _ => rfl, Or.inl ⟨1, by norm_num, rfl⟩,
        fun _ => rfl⟩, nn, fun fin => ?_⟩
      have h := (sum fin).2.1
      have nv : D.n_vals = 1 := rfl
      rw [nv, Finset.sum_range_one] at h
      have w : D.weighted 0 0 = x.rad.val ^ 2 := by
        unfold Rows.weighted weighted_sq
        simp [hD, inner_e, Rows.high, Rows.low, low_val, sq_abs]
      change x.rad.val ^ 2 ≤ (aN.norm 0).val ^ 2
      rw [← w]; exact h
    obtain ⟨radA, radrunA, nnA, sumA⟩ := radrun zeroC trivial
    obtain ⟨radB, radrunB, nnB, sumB⟩ := radrun v vb.2.2.2.2.1
    set EB := arith.residue_product.error_bound M na ra nb rb' float64One with hEB
    set o : orbit.torus.Middles 1 (1 * 1) := ⟨fun _ _ => float64Zero, fun _ _ => float64Zero, EB.row1, EB.row2,
      fun _ => radA 0, EB.col1, EB.col2, fun _ => radB 0⟩ with ho
    have run : MiddlesRun M amps E o := by
      refine ⟨fun _ _ => trivial, ⟨Da, Db, na, ra, nb, rb', wa, wb, runa, runb, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
      · have e : o.radA = radA := funext fun i => by rw [Subsingleton.elim i 0]
        rw [e]; exact radrunA
      · have e : o.radB = radB := funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]
        rw [e]; exact radrunB
    refine ⟨o, run, ?_⟩
    intro A B hA hB
    have mid0 : arith.balls.midpoint (k := .complex) zeroC = 0 := by
      refine Complex.ext ?_ ?_ <;>
        simp [arith.balls.midpoint, BallOf.hi, BallOf.lo, NumOf.val, ComplexF.val, zeroC, z0]
    have fits : ∀ {m : ℕ} (w : ComplexBall) (C : Fin m → Fin 1 → ℂ) (nrm : Float64Val),
        (∀ i k, EnclosesC w (C i k)) → w.hi.IsFin → w.ihi.IsFin → w.rad.IsFin → NonNegOrInf nrm →
        (nrm.IsFin → w.rad.val ^ 2 ≤ nrm.val ^ 2) →
        arith.balls.RowsFit (k := .complex) (fun (_ : Fin m) (_ : Fin 1) => w) C (fun _ => nrm) := by
      intro m w C nrm hC fh fi fr nn sum
      refine ⟨hC, fun _ _ => ⟨fh, fi⟩, fun _ => nn, fun _ fin => ⟨fun _ => fr, ?_⟩⟩
      change (∑ _ : Fin 1, w.rad.val ^ 2) ≤ nrm.val ^ 2
      rw [Fin.sum_univ_one]
      exact sum fin
    have one : float64One.IsFin ∧ |float64One.val| = 2 ^ (0 : ℤ) :=
      ⟨trivial, by change |(1 : ℝ)| = _; norm_num⟩
    have con := arith.residue_product.error_bound.contract M (norm_a := na) (rest_a := ra) (norm_b := nb)
      (rest_b := rb') (alpha := float64One) (g := 0) (by norm_num) one
      (fun i => by
        rw [Subsingleton.elim i 0]
        exact ⟨nonNegOrInf_of_fin sizea.finite.1 sizea.norm_range.1,
          nonNegOrInf_of_fin sizea.finite.2 sizea.rest_range.1⟩)
      (fun j => by
        rw [Subsingleton.elim (α := Fin 1) j 0]
        exact ⟨nonNegOrInf_of_fin sizeb.finite.1 sizeb.norm_range.1,
          nonNegOrInf_of_fin sizeb.finite.2 sizeb.rest_range.1⟩)
    obtain ⟨rows_nn, cols_nn, rows_ok, cols_ok, -⟩ := con
    have rows : ∀ i, ((EB.row1 i).IsFin ∧ 0 ≤ (EB.row1 i).val) ∧ ((EB.row2 i).IsFin ∧ 0 ≤ (EB.row2 i).val) := by
      intro i
      have s : arith.residue_product.RowSize (na i) (ra i) := by rw [Subsingleton.elim i 0]; exact sizea
      obtain ⟨f1, f2, -⟩ := rows_ok i s
      exact ⟨⟨f1, (rows_nn i).1.2 f1⟩, ⟨f2, (rows_nn i).2.2 f2⟩⟩
    have cols : ∀ j, ((EB.col1 j).IsFin ∧ 0 ≤ (EB.col1 j).val) ∧ ((EB.col2 j).IsFin ∧ 0 ≤ (EB.col2 j).val) ∧
        (nb j).val ≤ (EB.col1 j).val := by
      intro j
      have s : arith.residue_product.RowSize (nb j) (rb' j) := by rw [Subsingleton.elim (α := Fin 1) j 0]; exact sizeb
      obtain ⟨f1, f2, le, -⟩ := cols_ok j s
      have le' : (nb j).val ≤ (EB.col1 j).val := le_trans (le_add_of_nonneg_right s.rest_range.1) le
      exact ⟨⟨f1, (cols_nn j).1.2 f1⟩, ⟨f2, (cols_nn j).2.2 f2⟩, le'⟩
    refine ⟨fits zeroC A (radA 0) hA trivial trivial trivial nnA sumA,
      fits v B (radB 0) hB vb.1 vb.2.2.1 vb.2.2.2.2.1 nnB sumB, ?_, fun i => ?_, fun j => ?_⟩
    · refine ⟨rows, fun j => ⟨(cols j).1, (cols j).2.1⟩, fun _ _ => ?_, fun i j _ => ?_⟩
      · exact fun _ => ⟨trivial, by
          change |float64Zero.val| ≤ u * |float64Zero.val|
          rw [z0, abs_zero, mul_zero]⟩
      · have s0 : (∑ t : Fin 1 ⊕ Fin 1,
            ((Sum.elim (fun k => (arith.balls.midpoint (k := .complex) (amps i k)).re)
              (fun k => (arith.balls.midpoint (k := .complex) (amps i k)).im) t : ℝ) : ℂ) *
            ((Sum.elim (fun k => (arith.balls.midpoint (k := .complex) (E j k)).re)
              (fun k => (arith.balls.midpoint (k := .complex) (E j k)).im) t : ℝ) : ℂ)) = 0 := by
          rw [Fintype.sum_sum_type]
          simp [hamps, mid0]
        change ‖(float64Zero.val : ℂ) + (float64Zero.val : ℂ) - _‖ ≤ _
        rw [s0, z0]
        have p1 := mul_nonneg (rows i).1.2 (cols j).1.2
        have p2 := mul_nonneg (rows i).2.2 (cols j).2.1.2
        have p3 : (0 : ℝ) ≤ 2 ^ (-105 : ℤ) * NumOf.size (k := .real) float64Zero :=
          mul_nonneg (by positivity) (by simp [NumOf.size, z0])
        have d : ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) - 0 = 0 := by simp
        rw [d, norm_zero]
        exact add_nonneg (add_nonneg p1 p2) p3
    · have e : ∀ t, ‖arith.balls.midpoint (k := .complex) (amps i t)‖ ^ 2 = 0 := fun t => by
        change ‖arith.balls.midpoint (k := .complex) zeroC‖ ^ 2 = 0
        rw [mid0]; simp
      rw [Finset.sum_eq_zero fun t _ => e t]
      exact sq_nonneg _
    · have j0 : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      subst j0
      have mid : ‖arith.balls.midpoint (k := .complex) v‖ ^ 2 ≤
          (|v.hi.val| + |v.lo.val|) ^ 2 + (|v.ihi.val| + |v.ilo.val|) ^ 2 := by
        have e : arith.balls.midpoint (k := .complex) v = ⟨v.hi.val + v.lo.val, v.ihi.val + v.ilo.val⟩ := by
          refine Complex.ext ?_ ?_ <;>
            simp [arith.balls.midpoint, BallOf.hi, BallOf.lo, NumOf.val, ComplexF.val]
        rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
        have a := abs_add_le v.hi.val v.lo.val
        have b := abs_add_le v.ihi.val v.ilo.val
        have a2 := pow_le_pow_left₀ (abs_nonneg _) a 2
        have b2 := pow_le_pow_left₀ (abs_nonneg _) b 2
        rw [sq_abs] at a2 b2
        nlinarith [a2, b2]
      rw [Fin.sum_univ_one]
      refine mid.trans ?_
      have h := lowb
      rw [Fin.sum_univ_one] at h
      refine h.trans (pow_le_pow_left₀ sizeb.norm_range.1 (cols 0).2.2 2)
  obtain ⟨o, run, fit⟩ := some_middle
  refine orbit.torus.torus_samples.exists_result M kc Nat.one_pos Nat.one_pos _ _ _ _ fun X hX => ?_
  have e : X = E := mat X hX
  rw [e]
  exact ⟨o, run, fit⟩

end Common.Lengths.PartC
