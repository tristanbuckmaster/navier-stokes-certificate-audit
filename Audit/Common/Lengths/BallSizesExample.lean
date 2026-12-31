import Audit.Common.Lengths.BallSizes

/-!
# Sizes: the assumptions can hold together

One node, one key `(0, 0)`, one sample. The amplitude is the exact ball 1, the roots are the exact ball 1, and the
norms of the rows are the exact number 1. So `KernelContract`, `MiddlesContract`, `MiddlesAbove` and the radii of the
torus matrix do not contradict each other, and there is a result.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b arith.kernels.balls

namespace Common.Lengths

private noncomputable def oneR : RealBall := ⟨float64One, float64Zero, float64Zero⟩

private noncomputable def oneC : ComplexBall := ball_to_complex_R oneR

private lemma one_val : float64One.val = 1 := by simp [float64One, Float64Val.val]

private lemma oneC_words : oneC = ⟨float64One, float64Zero, float64Zero, float64Zero, float64Zero⟩ := by
  unfold oneC oneR
  rw [ball_to_complex_R_def]

private lemma oneR_enc : Encloses oneR 1 := by
  have h := encloses_point (h := float64One) trivial
  rwa [one_val] at h

private lemma oneC_enc : EnclosesC oneC 1 := by
  have h := (ball_to_complex_R.contract oneR).2 1 oneR_enc
  rw [Complex.ofReal_one] at h
  exact h

private lemma one_le_rn (M : ArithModel) {x : ℝ} (h : 1 ≤ x) : 1 ≤ M.rn x := by
  have := rn_mono M h
  rwa [rn_one] at this

/-- A rounded sum of two numbers that are not negative and whose sum is at least 1. -/
private lemma add_facts (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Up a A) (hb : Up b B)
    (h : A + B ≤ big) (one : 1 ≤ a.val + b.val) :
    Up (M.add_rn a b) ((1 + u) * (A + B)) ∧ 1 ≤ (M.add_rn a b).val := by
  have r := (add_rn_le M ha.le hb.le h).1
  have fin := r.1
  have v : 1 ≤ (M.add_rn a b).val := by
    rw [add_rn_finite M ha.1 hb.1] at fin ⊢
    rw [roundRNVal_val M fin]
    exact one_le_rn M one
  exact ⟨⟨r.1, zero_le_one.trans v, (le_abs_self _).trans r.2⟩, v⟩

private lemma mul_facts (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Up a A) (hb : Up b B)
    (h : A * B ≤ big) :
    Up (M.mul_rn a b) ((1 + u) * (A * B) + etaMin) ∧ (1 ≤ a.val * b.val → 1 ≤ (M.mul_rn a b).val) := by
  have r := mul_rn_le M ha.le hb.le h
  have fin := r.1
  have v : (M.mul_rn a b).val = M.rn (a.val * b.val) := by
    rw [mul_rn_finite M ha.1 hb.1] at fin ⊢
    rw [roundRNVal_val M fin]
  have v0 : 0 ≤ (M.mul_rn a b).val := by
    rw [v]
    exact rn_nonneg M (mul_nonneg ha.2.1 hb.2.1)
  exact ⟨⟨r.1, v0, (le_abs_self _).trans r.2⟩, fun one => v ▸ one_le_rn M one⟩

private lemma eb_facts (M : ArithModel) :
    let E := arith.residue_product.error_bound M (m := 1) (n := 1) (fun _ => float64One) (fun _ => float64One)
      (fun _ => float64One) (fun _ => float64One) float64One
    (∀ i, (E.row1 i).IsFin ∧ 0 ≤ (E.row1 i).val) ∧ (∀ i, (E.row2 i).IsFin ∧ 1 ≤ (E.row2 i).val) ∧
      (∀ j, (E.col1 j).IsFin ∧ 1 ≤ (E.col1 j).val) ∧ (∀ j, (E.col2 j).IsFin ∧ 0 ≤ (E.col2 j).val) := by
  intro E
  have u1 := u_tiny
  have u0 := u_pos'
  have η0 := eta_pos'
  have η1 := eta_le_one
  have big8 : (100000 : ℝ) ≤ big := by
    have : (2 : ℝ) ^ (17 : ℤ) ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num) this
  have o : Up float64One 1 := ⟨trivial, by rw [one_val]; norm_num, one_val.le⟩
  have up : Up NSOrbit.JoinSec5B.float64OneAddPow2Neg48 2 := by
    refine ⟨trivial, ?_, ?_⟩
    · change (0 : ℝ) ≤ 1 + 2 ^ (-48 : ℤ); positivity
    · change 1 + (2 : ℝ) ^ (-48 : ℤ) ≤ 2; norm_num
  have up1 : 1 ≤ NSOrbit.JoinSec5B.float64OneAddPow2Neg48.val := by
    change (1 : ℝ) ≤ 1 + 2 ^ (-48 : ℤ)
    exact le_add_of_nonneg_right (by positivity)
  have t : Up NSOrbit.JoinSec5B.float64Pow2Neg145 1 := by
    refine ⟨trivial, ?_, ?_⟩
    · change (0 : ℝ) ≤ 2 ^ (-145 : ℤ); positivity
    · change (2 : ℝ) ^ (-145 : ℤ) ≤ 1; norm_num
  have ab : Up float64One.abs 1 := up_abs o.le
  have abv : float64One.abs.val = 1 := by rw [val_abs, one_val, abs_one]
  have s := add_facts M o o (by linarith only [big8]) (by rw [one_val]; norm_num)
  have s4 : Up (M.add_rn float64One float64One) 4 := s.1.mono (by linarith only [u1])
  have n := mul_facts M s4 up (by linarith only [big8])
  have n1 := n.2 (one_le_mul_of_one_le_of_one_le s.2 up1)
  have n16 : Up (M.mul_rn (M.add_rn float64One float64One) NSOrbit.JoinSec5B.float64OneAddPow2Neg48) 16 :=
    n.1.mono (by linarith only [u1, η1])
  have r2 := mul_facts M n16 ab (by linarith only [big8])
  have r21 := r2.2 (by rw [abv, mul_one]; exact n1)
  have au := mul_facts M ab up (by linarith only [big8])
  have au4 := au.1.mono (show (1 + u) * (1 * 2) + etaMin ≤ 4 by linarith only [u1, η1])
  have nt := mul_facts M n16 t (by linarith only [big8])
  have nt40 := nt.1.mono (show (1 + u) * (16 * 1) + etaMin ≤ 40 by linarith only [u1, η1])
  have inner := (add_rn_le M o.le nt40.le (by linarith only [big8])).1
  have inner0 : 0 ≤ (M.add_rn float64One (M.mul_rn (M.mul_rn (M.add_rn float64One float64One)
      NSOrbit.JoinSec5B.float64OneAddPow2Neg48) NSOrbit.JoinSec5B.float64Pow2Neg145)).val := by
    have fin := inner.1
    rw [add_rn_finite M o.1 nt40.1] at fin ⊢
    rw [roundRNVal_val M fin]
    exact rn_nonneg M (add_nonneg o.2.1 nt40.2.1)
  have inner100 : Up (M.add_rn float64One (M.mul_rn (M.mul_rn (M.add_rn float64One float64One)
      NSOrbit.JoinSec5B.float64OneAddPow2Neg48) NSOrbit.JoinSec5B.float64Pow2Neg145)) 100 :=
    ⟨inner.1, inner0, (le_abs_self _).trans (inner.2.trans (by linarith only [u1]))⟩
  have r1 := (mul_facts M inner100 au4 (by linarith only [big8])).1
  refine ⟨fun _ => ⟨r1.1, r1.2.1⟩, fun _ => ⟨r2.1.1, r21⟩, fun _ => ⟨n16.1, n1⟩, fun _ => ⟨trivial, ?_⟩⟩
  change 0 ≤ float64One.val
  rw [one_val]; norm_num

/-- **All assumptions of `torus_size` can hold together, with a result.** -/
theorem torus_size_assumptions_hold (M : ArithModel) :
    ∃ (kernel : ComplexBall → ComplexBall → RealBall → Prog ComplexBall)
      (middles : (Fin 1 → Fin 1 → ComplexBall) → (Fin (1 * 1) → Fin 1 → ComplexBall) →
        Prog (orbit.torus.Middles 1 (1 * 1)))
      (roots : Fin 1 → ComplexBall) (amps : Fin 1 → Fin 1 → ComplexBall),
      orbit.torus.KernelContract kernel ∧ orbit.torus.MiddlesContract middles ∧
      (∀ a : Fin 1, EnclosesC (roots a) (Complex.exp ((2 * Real.pi * (a : ℕ) / (1 : ℕ) : ℝ) * Complex.I))) ∧
      (∀ a : Fin 1, SmallLow (roots a).hi (roots a).lo ∧ SmallLow (roots a).ihi (roots a).ilo) ∧
      (∀ T ∈ orbit.torus.torus_matrix M kernel Nat.one_pos Nat.one_pos (fun _ : Fin 1 => (0 : ℤ × ℤ)) none 1 roots roots,
        ∀ r k, (T r k).rad.IsFin ∧ (T r k).rad.val ≤ 1 / 100) ∧
      (∀ i k, EnclosesC (amps i k) 1) ∧ (∀ i k, BoundC (amps i k) 1) ∧
      (∀ T o, o ∈ middles amps T → T ∈ orbit.torus.torus_matrix M kernel Nat.one_pos Nat.one_pos
        (fun _ : Fin 1 => (0 : ℤ × ℤ)) none 1 roots roots → MiddlesAbove M amps T o) ∧
      ∃ r, r ∈ orbit.torus.torus_samples M kernel middles Nat.one_pos Nat.one_pos (fun _ : Fin 1 => (0 : ℤ × ℤ))
        roots roots amps := by
  classical
  have z0 : float64Zero.val = 0 := rfl
  have small0 : SmallLow float64Zero float64Zero := fun _ => ⟨trivial, by simp [z0]⟩
  have small1 : SmallLow float64One float64Zero := fun _ => ⟨trivial, by
    rw [z0, abs_zero]; exact mul_nonneg (mul_nonneg zero_le_two u_nonneg) (abs_nonneg _)⟩
  -- the multiplier of the key `(0, 0)`
  set m : Float64Val := orbit.torus.factor none (0 : ℤ × ℤ) with hm
  have mone : m = float64One := by
    rw [hm]; unfold orbit.torus.factor float64One; simp
  have mz : M.mul_rn float64Zero m = float64Zero := by
    have z00 : IsFloat64 (0 : ℝ) := isFloat64_zero
    have mfin : m.IsFin := by rw [mone]; trivial
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin mfin
    rw [e, show float64Zero = .finite 0 z00 from rfl, bounds.arb_tables.mul_rn_fin, zero_mul]
    exact roundRNVal_eq_self M z00
  set mb : RealBall := ⟨m, M.mul_rn float64Zero m, M.mul_rn float64Zero m⟩ with hmb
  have mbe : mb = oneR := by rw [hmb, mz, mone]; rfl
  set inf : ComplexBall := ⟨float64Zero, float64Zero, float64Zero, float64Zero, .posInf⟩ with hinf
  have encInf : ∀ w : ℂ, EnclosesC inf w := fun w => .of_not_isFin _ ⟨by simp [hinf], fun h => h.elim⟩ (fun h => h)
  have words : oneC.hi = float64One ∧ oneC.lo = float64Zero ∧ oneC.ihi = float64Zero ∧ oneC.ilo = float64Zero ∧
      oneC.rad = float64Zero := by rw [oneC_words]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨whi, wlo, wihi, wilo, wrad⟩ := words
  -- a ball with radius 0 encloses only its midpoint
  have only : ∀ x : ℂ, EnclosesC oneC x → x = 1 := by
    intro x h
    obtain ⟨-, -, -, -, d⟩ := h.finite (by rw [wrad]; trivial) (by rw [whi]; trivial) (by rw [wihi]; trivial)
    have e : (⟨oneC.hi.val + oneC.lo.val, oneC.ihi.val + oneC.ilo.val⟩ : ℂ) = 1 := by
      rw [whi, wlo, wihi, wilo, one_val, z0]
      exact Complex.ext (by simp) (by simp)
    rw [e, wrad, z0] at d
    exact sub_eq_zero.1 (norm_le_zero_iff.1 d)
  have onlyR : ∀ w : ℝ, Encloses oneR w → w = 1 := by
    intro w h
    have h' := (ball_to_complex_R.contract oneR).2 w h
    exact_mod_cast only _ h'
  set kernel : ComplexBall → ComplexBall → RealBall → Prog ComplexBall := fun a c w =>
    Prog.any fun r => if a = oneC ∧ c = oneC ∧ w = oneR then r = oneC else r = inf with hk
  have kc : orbit.torus.KernelContract kernel := by
    refine ⟨fun a c w r hr x y v ha hc hw _ _ _ _ _ => ?_, fun a c w => ?_⟩
    · have h : if a = oneC ∧ c = oneC ∧ w = oneR then r = oneC else r = inf := hr
      split_ifs at h with cond
      · obtain ⟨rfl, rfl, rfl⟩ := cond
        rw [only x ha, only y hc, onlyR v hw, h]
        refine ⟨?_, ?_, ?_⟩
        · simpa using oneC_enc
        · rw [whi, wlo]; exact small1
        · rw [wihi, wilo]; exact small0
      · rw [h]; exact ⟨encInf _, small0, small0⟩
    · by_cases cond : a = oneC ∧ c = oneC ∧ w = oneR
      · exact ⟨oneC, show if _ then _ else _ by rw [if_pos cond]⟩
      · exact ⟨inf, show if _ then _ else _ by rw [if_neg cond]⟩
  set roots : Fin 1 → ComplexBall := fun _ => oneC with hroots
  -- the torus matrix is the ball 1
  have mat : ∀ T ∈ orbit.torus.torus_matrix M kernel Nat.one_pos Nat.one_pos (fun _ : Fin 1 => (0 : ℤ × ℤ)) none 1
      roots roots, T = fun _ _ => oneC := by
    intro T hT
    funext r k
    have h : if oneC = oneC ∧ oneC = oneC ∧ mb = oneR then T r k = oneC else T r k = inf := hT r k
    rwa [if_pos ⟨rfl, rfl, mbe⟩] at h
  set amps : Fin 1 → Fin 1 → ComplexBall := fun _ _ => oneC with hamps
  set E := arith.residue_product.error_bound M (m := 1) (n := 1 * 1) (fun _ => float64One) (fun _ => float64One)
    (fun _ => float64One) (fun _ => float64One) float64One with hE
  set o0 : orbit.torus.Middles 1 (1 * 1) := ⟨fun _ _ => float64One, fun _ _ => float64Zero, E.row1, E.row2,
    fun _ => float64Zero, E.col1, E.col2, fun _ => float64Zero⟩ with ho0
  set middles : (Fin 1 → Fin 1 → ComplexBall) → (Fin (1 * 1) → Fin 1 → ComplexBall) →
      Prog (orbit.torus.Middles 1 (1 * 1)) := fun a b =>
    Prog.any fun o => a = (fun _ _ => oneC) ∧ b = (fun _ _ => oneC) ∧ o = o0 with hmid
  obtain ⟨e1, e2, e3, e4⟩ := eb_facts M
  have mid1 : arith.balls.midpoint (k := .complex) oneC = 1 := by
    refine Complex.ext ?_ ?_ <;>
      simp [arith.balls.midpoint, BallOf.hi, BallOf.lo, NumOf.val, ComplexF.val, whi, wlo, wihi, wilo, z0, one_val]
  have fits : ∀ {p : ℕ} (C : Fin p → Fin 1 → ℂ), (∀ i k, EnclosesC oneC (C i k)) →
      arith.balls.RowsFit (k := .complex) (fun (_ : Fin p) (_ : Fin 1) => oneC) C (fun _ => float64Zero) := by
    intro p C hC
    refine ⟨hC, fun _ _ => ?_, fun _ => nonNegOrInf_of_fin trivial (le_of_eq z0.symm), fun _ _ => ⟨fun _ => ?_, ?_⟩⟩
    · change oneC.hi.IsFin ∧ oneC.ihi.IsFin
      rw [whi, wihi]; exact ⟨trivial, trivial⟩
    · change oneC.rad.IsFin
      rw [wrad]; trivial
    · change (∑ _ : Fin 1, oneC.rad.val ^ 2) ≤ float64Zero.val ^ 2
      simp [wrad]
  have mc : orbit.torus.MiddlesContract middles := by
    intro a b o ho A B hA hB
    have h : a = (fun _ _ => oneC) ∧ b = (fun _ _ => oneC) ∧ o = o0 := ho
    obtain ⟨rfl, rfl, rfl⟩ := h
    have eA : ∀ i k, A i k = 1 := fun i k => only _ (hA i k)
    have eB : ∀ i k, B i k = 1 := fun i k => only _ (hB i k)
    refine ⟨fits A hA, fits B hB, ?_, fun i => ?_, fun j => ?_⟩
    · have rows : ∀ i, ((E.row1 i).IsFin ∧ 0 ≤ (E.row1 i).val) ∧ ((E.row2 i).IsFin ∧ 0 ≤ (E.row2 i).val) :=
        fun i => ⟨e1 i, (e2 i).1, zero_le_one.trans (e2 i).2⟩
      have cols : ∀ j, ((E.col1 j).IsFin ∧ 0 ≤ (E.col1 j).val) ∧ ((E.col2 j).IsFin ∧ 0 ≤ (E.col2 j).val) :=
        fun j => ⟨⟨(e3 j).1, zero_le_one.trans (e3 j).2⟩, e4 j⟩
      refine ⟨rows, cols, fun _ _ => ?_, fun i j _ => ?_⟩
      · exact fun _ => ⟨trivial, by
          change |float64Zero.val| ≤ u * |float64One.val|
          rw [z0, abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _)⟩
      · have s1 : (∑ t : Fin 1 ⊕ Fin 1,
            ((Sum.elim (fun _ => (arith.balls.midpoint (k := .complex) oneC).re)
              (fun _ => (arith.balls.midpoint (k := .complex) oneC).im) t : ℝ) : ℂ) *
            ((Sum.elim (fun _ => (arith.balls.midpoint (k := .complex) oneC).re)
              (fun _ => (arith.balls.midpoint (k := .complex) oneC).im) t : ℝ) : ℂ)) = 1 := by
          rw [Fintype.sum_sum_type]
          simp [mid1]
        have v : (PairOf.mk (k := .real) float64One float64Zero).val = 1 := by
          change (float64One.val : ℂ) + (float64Zero.val : ℂ) = 1
          rw [one_val, z0]; simp
        change ‖(float64One.val : ℂ) + (float64Zero.val : ℂ) - _‖ ≤ _
        rw [s1, one_val, z0]
        have p1 := mul_nonneg (rows i).1.2 (cols j).1.2
        have p2 := mul_nonneg (rows i).2.2 (cols j).2.2
        have p3 : (0 : ℝ) ≤ 2 ^ (-105 : ℤ) * NumOf.size (k := .real) float64One :=
          mul_nonneg (by positivity) (by simp [NumOf.size, one_val])
        have d : ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) - 1 = 0 := by simp
        rw [d, norm_zero]
        exact add_nonneg (add_nonneg p1 p2) p3
    · have h := pow_le_pow_left₀ zero_le_one (e2 i).2 2
      simpa [mid1] using h
    · have h := pow_le_pow_left₀ zero_le_one (e3 j).2 2
      simpa [mid1] using h
  have size1 : ∀ i k : Fin 1, BoundC (amps i k) 1 := by
    intro _ _
    change BoundC oneC 1
    refine ⟨by rw [whi]; trivial, by rw [wlo]; trivial, by rw [wihi]; trivial, by rw [wilo]; trivial,
      by rw [wrad]; trivial, by rw [wrad]; exact le_of_eq z0.symm, ?_⟩
    unfold sizeC
    rw [whi, wlo, wihi, wilo, wrad, one_val, z0]
    simp
  have above : ∀ T o, o ∈ middles amps T → T ∈ orbit.torus.torus_matrix M kernel Nat.one_pos Nat.one_pos
      (fun _ : Fin 1 => (0 : ℤ × ℤ)) none 1 roots roots → MiddlesAbove M amps T o := by
    intro T o ho _
    have h : amps = (fun _ _ => oneC) ∧ T = (fun _ _ => oneC) ∧ o = o0 := ho
    obtain ⟨-, rfl, rfl⟩ := h
    have wn : wordNorm (fun _ : Fin 1 => oneC) = 1 := by
      unfold wordNorm wordSq
      simp [whi, wlo, wihi, wilo, one_val, z0]
    have rn : radNorm (fun _ : Fin 1 => oneC) = 0 := by
      unfold radNorm
      simp [wrad, z0]
    have t : (0 : ℝ) ≤ 2 ^ (-300 : ℤ) := by positivity
    have na : NormAbove float64One float64One 1 :=
      ⟨⟨trivial, by rw [one_val]; norm_num, by rw [one_val]; linarith only [t]⟩,
       ⟨trivial, by rw [one_val]; norm_num, by rw [one_val]; linarith only [t]⟩⟩
    have radz : Up float64Zero (1001 / 1000 * 0 + 2 ^ (-300 : ℤ)) := up_zero.mono (by linarith only [t])
    refine ⟨fun _ _ => trivial, ⟨fun _ => float64One, fun _ => float64One, fun _ => float64One,
      fun _ => float64One, fun _ => wn ▸ na, fun _ => wn ▸ na, rfl, rfl, rfl, rfl⟩, fun _ => ?_, fun _ => ?_⟩
    · change Up float64Zero (1001 / 1000 * radNorm (fun _ : Fin 1 => oneC) + 2 ^ (-300 : ℤ))
      rw [rn]; exact radz
    · change Up float64Zero (1001 / 1000 * radNorm (fun _ : Fin 1 => oneC) + 2 ^ (-300 : ℤ))
      rw [rn]; exact radz
  refine ⟨kernel, middles, roots, amps, kc, mc, fun a => ?_, fun _ => ?_, fun T hT r k => ?_, fun _ _ => oneC_enc,
    size1, above, ?_⟩
  · have e : (a : ℕ) = 0 := by omega
    change EnclosesC oneC _
    rw [e]
    simpa using oneC_enc
  · change SmallLow oneC.hi oneC.lo ∧ SmallLow oneC.ihi oneC.ilo
    rw [whi, wlo, wihi, wilo]; exact ⟨small1, small0⟩
  · rw [mat T hT]
    change oneC.rad.IsFin ∧ oneC.rad.val ≤ 1 / 100
    rw [wrad]; exact ⟨trivial, by rw [z0]; norm_num⟩
  · refine orbit.torus.torus_samples.exists_result M kc Nat.one_pos Nat.one_pos _ _ _ _ fun T hT => ?_
    exact ⟨o0, rfl, mat T hT, rfl⟩

/-! ### `band_apply` and the short products -/

/-- The assumptions of the clauses on `band_apply` and on a short product can hold: one term, the table entry 1, the
coefficients the exact ball 1, `kappa = eta = 0`. -/
example (M : ArithModel) : True := by
  have z0 : float64Zero.val = 0 := rfl
  have bound : BoundC oneC 1 := by
    rw [oneC_words]
    refine ⟨trivial, trivial, trivial, trivial, trivial, le_of_eq z0.symm, ?_⟩
    change |float64One.val| + |float64Zero.val| + |float64Zero.val| + |float64Zero.val| + float64Zero.val ≤ 1
    rw [one_val, z0]
    simp
  have words : SmallWords oneC := by
    rw [oneC_words]
    have h : |float64Zero.val| ≤ 2 * u * |float64One.val| ∧ |float64Zero.val| ≤ 2 * u * |float64Zero.val| := by
      rw [one_val, z0, abs_zero, abs_one]
      exact ⟨by have := u_pos'; linarith only [this], by rw [mul_zero]⟩
    exact h
  have entry : float64One.IsFin ∧ float64Zero.IsFin ∧ |float64Zero.val| ≤ 2 * u * |float64One.val| ∧
      |float64One.val| + |float64Zero.val| ≤ 1 := by
    rw [one_val, z0, abs_zero, abs_one]
    exact ⟨trivial, trivial, by have := u_pos'; linarith only [this], le_of_eq (add_zero 1)⟩
  have _band := band_apply_size M (d := 1) (n := 1) (by norm_num) (by norm_num) (kappa := float64Zero)
    (eta := float64Zero) (th := fun _ => float64One) (tl := fun _ => float64Zero) (c := fun _ => oneC)
    (T := fun _ => 1) (B := fun _ => 1) (E := 0) (up_zero.mono (by positivity)) (fun _ _ => entry)
    (fun _ _ => ⟨bound, words⟩) (fun _ _ => one_le_P400) (fun _ _ => one_le_P400) up_zero
    (by have := P400_pos; positivity)
  have _short := short_apply_size M false false (K := 1) (n := 1) (by norm_num) (by norm_num)
    (a := fun _ => oneC) (c := fun _ => oneC) (A := fun _ => 1) (C := fun _ => 1) (fun _ _ => ⟨bound, words⟩)
    (fun _ _ => ⟨bound, words⟩) (fun _ _ => one_le_P400) (fun _ _ => one_le_P400)
  trivial

end Common.Lengths
