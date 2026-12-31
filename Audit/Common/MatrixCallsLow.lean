import Audit.Common.MatrixCallsLong
import NSOrbit.Proofs.Rnd107Main

/-!
# The matrix calls: what the contracts beside this file do not say

1. Factors that enclose only in the weaker sense (`|l| <= 2u|h|`): `short_product` (two-pass way only),
   `ball_product`, `ball_product_sharp`, `product`, the long way of `product_nt`, and `mm`.
2. The words of the result on the short way of `mm` and `hm`.
3. What a finite radius of a result says about `scale`, `add_into` and `accumulate`; `accumulate` place by place.
4. The tables of `device_struct` meet `PlanFits`, so `BackendFits` is a fact for the plans of the program.
5. A run of the long way on non-empty zero matrices with the mark off.
-/

open private hi_leafOf lo_leafOf rad_leafOf widenOf_contract add_mul_ge mul_ge up_ge factorUp_spec product_gap
  gap_bound product_core floorPositive_spec times_pow100 times_pow_neg100 inner_radius mod_ge modOf_nonneg
  from Audit.arith.balls
open private scale_encloses eq_zero_of_zero_ball from Audit.arith.kernels.balls
open private launch_stores apart_outArr addresses_inArr avoids_outside Stores.loaded storeAs_address from Audit.Common.MatrixCalls
open private mem_operand mem_intProduct facts norm_le error_norms radRows_spec high_finite zeros_concluded
  exists_radRows Entry.swap Facts.factor Facts.near Facts.entries Facts.finite Facts.exps from Audit.Common.MatrixCallsLong
open private invMod_spec crtWeight_lt_product crtWeight_mod_other crtWeight_mod_self_ne1
  crtWeight_mod_self_kind1_re crtWeight_mod_self_kind1_im product_lt_pow_digits product_eq_finset_prod product_pos
  pairwise_coprime_moduli sum_moduli_bound_eq mod_mem mod_list_getElem from NSOrbit.Proofs.Rnd107Main

namespace arith.MatrixCallsLow

open NSOrbit NSOrbit.KitFloat Common arith.balls arith.residue_product arith.kernels.residue_product
  arith.kernels.balls arith.kernels.short_products arith.MatrixCalls arith.MatrixCallsLong
open scoped Matrix BigOperators ComplexOrder

/-! ## Enclosure in the weaker sense -/

/-- The ball encloses `z` in the weaker sense (`EnclosesLow`: low words up to `2u|h|`, and nothing is claimed unless
radius and high words are finite); for a real ball `z` is real. For a complex ball this is `EnclosesLow`. -/
def LowEncloses {k : Kind} (x : BallOf k) (z : ℂ) : Prop := EnclosesLow (toC x) z ∧ (k = .real → z.im = 0)

def LowEnclosesMat {k : Kind} {m n : ℕ} (A : BallMat k m n) (X : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∀ i j, LowEncloses (A i j) (X i j)

theorem LowEncloses.of_encloses {k : Kind} {x : BallOf k} {z : ℂ} (h : x.Encloses z) : LowEncloses x z :=
  ⟨enclosesLow_of_encloses (toC_encloses h), fun e => h.im_eq_zero e⟩

private lemma toC_real (a : RealBall) : toC (k := .real) a = ⟨a.hi, a.lo, float64Zero, float64Zero, a.rad⟩ :=
  (ball_to_complex_R.contract a).1

private lemma toC_rad : {k : Kind} → (x : BallOf k) → (toC x).rad = x.rad
  | .real, x => by rw [toC_real x]; rfl
  | .complex, _ => rfl

theorem LowEncloses.nonneg {k : Kind} {x : BallOf k} {z : ℂ} (h : LowEncloses x z) : NonNegOrInf x.rad :=
  toC_rad x ▸ h.1.1

/-- The middle of such a ball with finite radius and high words. -/
theorem LowEncloses.mid_close : {k : Kind} → {x : BallOf k} → {z : ℂ} → LowEncloses x z → x.rad.IsFin →
    x.hi.IsFin → ‖z - arith.balls.midpoint x‖ ≤ x.rad.val ∧ (PairOf.mk x.hi x.lo).Low (2 * u)
  | .real, x, z, h, rf, hf => by
    have e := h.1.2
    rw [toC_real x] at e
    obtain ⟨lf, -, low, -, err⟩ := e rf hf isFin_float64Zero
    refine ⟨?_, fun _ => ⟨lf, low⟩⟩
    have m : arith.balls.midpoint (k := .real) x = mid ⟨RealBall.hi x, RealBall.lo x, float64Zero, float64Zero, RealBall.rad x⟩ := by
      refine Complex.ext ?_ ?_ <;> simp [arith.balls.midpoint, mid, BallOf.hi, BallOf.lo, NumOf.val, val_float64Zero]
    rw [m]; exact err
  | .complex, x, z, h, rf, hf => by
    change ComplexF.IsFin _ at hf
    obtain ⟨l1, l2, b1, b2, err⟩ := h.1.2 rf hf.1 hf.2
    refine ⟨?_, fun _ => ⟨l1, b1⟩, fun _ => ⟨l2, b2⟩⟩
    have m : arith.balls.midpoint (k := .complex) x = mid x := by
      refine Complex.ext ?_ ?_ <;> simp [arith.balls.midpoint, mid, BallOf.hi, BallOf.lo, NumOf.val, ComplexF.val]
    rw [m]; exact err

/-- The real part of a complex ball, as `product_nt` splits a factor (lines 272-279). The imaginary high word must be
finite too: else the complex ball claims nothing. -/
theorem LowEncloses.re {b : ComplexBall} {z : ℂ} (h : LowEncloses (k := .complex) b z) (f2 : b.ihi.IsFin) :
    LowEncloses (k := .real) (ball_re_C b) (z.re : ℂ) := by
  have e : toC (k := .real) (ball_re_C b) = ⟨b.hi, b.lo, float64Zero, float64Zero, b.rad⟩ := by
    rw [toC_real, ball_re_C_def]
  refine ⟨?_, fun _ => Complex.ofReal_im _⟩
  rw [e]
  refine ⟨h.1.1, fun rf hf _ => ?_⟩
  obtain ⟨lf, -, low, -, err⟩ := h.1.2 rf hf f2
  refine ⟨lf, isFin_float64Zero, low, by simp [val_float64Zero], ?_⟩
  have m : (z.re : ℂ) - mid ⟨b.hi, b.lo, float64Zero, float64Zero, b.rad⟩ = (((z - mid b).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [mid, val_float64Zero]
  rw [m, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans err

theorem LowEncloses.im {b : ComplexBall} {z : ℂ} (h : LowEncloses (k := .complex) b z) (f1 : b.hi.IsFin) :
    LowEncloses (k := .real) (ball_im b) (z.im : ℂ) := by
  have e : toC (k := .real) (ball_im b) = ⟨b.ihi, b.ilo, float64Zero, float64Zero, b.rad⟩ := by
    rw [toC_real, ball_im_def]
  refine ⟨?_, fun _ => Complex.ofReal_im _⟩
  rw [e]
  refine ⟨h.1.1, fun rf hf _ => ?_⟩
  obtain ⟨-, lf, -, low, err⟩ := h.1.2 rf f1 hf
  refine ⟨lf, isFin_float64Zero, low, by simp [val_float64Zero], ?_⟩
  have m : (z.im : ℂ) - mid ⟨b.ihi, b.ilo, float64Zero, float64Zero, b.rad⟩ = (((z - mid b).im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [mid, val_float64Zero]
  rw [m, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans err

/-! ## The short product -/

private lemma ofC_words (x : ComplexBall) (n1 : Normal x.hi x.lo) (n2 : Normal x.ihi x.ilo) (K : Kind) :
    (PairOf.mk (ofC K (if isC K then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩)).hi
      (ofC K (if isC K then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩)).lo).Low u ∧
    (x.hi.IsFin → x.ihi.IsFin → (ofC K (if isC K then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩)).hi.IsFin) := by
  cases K with
  | real =>
    have e : ofC .real (if isC .real then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩) =
        (⟨x.hi, x.lo, x.rad⟩ : RealBall) := by
      show ball_re_C (ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩) = _
      rw [ball_re_C_def, ball_to_complex_R_def]
    rw [e]
    exact ⟨n1.1, fun h _ => h⟩
  | complex =>
    show (PairOf.mk (k := .complex) (x.hi, x.ihi) (x.lo, x.ilo)).Low u ∧
      (x.hi.IsFin → x.ihi.IsFin → NumOf.IsFin (k := .complex) (x.hi, x.ihi))
    exact ⟨⟨n1.1, n2.1⟩, fun h1 h2 => ⟨h1, h2⟩⟩

/-- **`short_product`, all cases at once.** The factors enclose in the weaker sense; for more than 2000000 columns (the
direct way) in the full sense too. Then: the result encloses the product; where a radius is finite, the low words are
at most `u |h|`, the high words are finite for at most 2000000 columns, and the factors are finite as before. -/
theorem short_product.run (M : ArithModel) {k₁ k₂ : Kind} {m k n : ℕ} (A : BallMat k₁ m k) (B : BallMat k₂ k n)
    (a : ℕ → ComplexBall) (a_rs a_ks : ℤ) (conj : Bool) (normal : Prop) (α : Fin m → Fin k → ℕ)
    (αlt : ∀ i s, α i s < m * k) (αeq : ∀ (i : Fin m) (s : Fin k), (α i s : ℤ) = i.1 * a_rs + s.1 * a_ks)
    (αval : ∀ i s, a (α i s) = toC (A i s)) {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ short_product M k₁ k₂ m k n a (flat B) a_rs a_ks conj normal) :
    ∀ X Y, LowEnclosesMat A X → LowEnclosesMat B Y → (2000000 < n → EnclosesMat A X ∧ EnclosesMat B Y) →
      EnclosesMat out.1 ((Matrix.of fun i s => if conj then star (X i s) else X i s) * Y) ∧
      ∀ i j, (out.1 i j).rad.IsFin → (PairOf.mk (out.1 i j).hi (out.1 i j).lo).Low u ∧
        (n ≤ 2000000 → (out.1 i j).hi.IsFin) ∧ (∀ s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
        (n ≤ 2000000 → ∀ s, (B s j).hi.IsFin ∧ (B s j).rad.IsFin) := by
  unfold short_product at h
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_any, Prog.mem_pure] at h
  obtain ⟨-, depth, after, hafter, mark, -, rfl⟩ := h
  set before := twoBlocks (isC k₁) (isC k₂) a (flat B) (m * k) (k * n) with hbefore
  have left := twoBlocks_left (isC k₁) (isC k₂) a (flat B) (m * k) (k * n)
  have right := twoBlocks_right (isC k₁) (isC k₂) a (flat B) (m * k) (k * n)
  rw [← hbefore] at left right
  have la : ∀ (i : Fin m) (s : Fin k), load_as_complex (isC k₁) before (inArr 0 (m * k))
      (0 + (i.1 : ℤ) * a_rs + (s.1 : ℤ) * a_ks) = toC (A i s) := fun i s => by
    rw [zero_add, ← αeq]
    exact load_block left (αlt i s) (αval i s)
  have lb : ∀ (s : Fin k) (j : Fin n), load_as_complex (isC k₂) before (inArr (5 * ((m * k : ℕ) : ℤ)) (k * n))
      ((s.1 * n + j.1 : ℕ) : ℤ) = toC (B s j) := fun s j =>
    load_block right (place_lt j.2 s.2) (flat_at B s j)
  have eb : ∀ (s j : ℕ), (0 : ℤ) + (s : ℤ) * (n : ℤ) + (j : ℤ) * 1 = ((s * n + j : ℕ) : ℤ) := fun s j => by
    push_cast; ring
  have aa : ∀ (i : Fin m) (s : Fin k), ∀ x ∈ (inArr 0 (m * k)).addresses (isC k₁)
      (0 + (i.1 : ℤ) * a_rs + (s.1 : ℤ) * a_ks),
      (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).Avoids (isC k₁ || isC k₂)
        ((m * n : ℕ) : ℤ) x := fun i s x hx => by
    rw [zero_add, ← αeq] at hx
    have := addresses_inArr (base := 0) (n := m * k) (Int.natCast_nonneg _) (by exact_mod_cast αlt i s) hx
    exact avoids_outside (Or.inl (by omega))
  have ab : ∀ (s : Fin k) (j : Fin n), ∀ x ∈ (inArr (5 * ((m * k : ℕ) : ℤ)) (k * n)).addresses (isC k₂)
      ((s.1 * n + j.1 : ℕ) : ℤ),
      (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).Avoids (isC k₁ || isC k₂)
        ((m * n : ℕ) : ℤ) x := fun s j x hx => by
    have := addresses_inArr (base := 5 * ((m * k : ℕ) : ℤ)) (n := k * n) (Int.natCast_nonneg _)
      (by exact_mod_cast place_lt j.2 s.2) hx
    exact avoids_outside (Or.inl (by omega))
  have main : ∀ X Y, LowEnclosesMat A X → LowEnclosesMat B Y →
      (2000000 < n → EnclosesMat A X ∧ EnclosesMat B Y) → ∀ (i : Fin m) (j : Fin n),
      ∃ x : ComplexBall, load_as_complex (isC (Kind.join k₁ k₂)) after
          (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).toRead ((i.1 * n + j.1 : ℕ) : ℤ) =
          (if isC (Kind.join k₁ k₂) then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩) ∧
        EnclosesC x (((Matrix.of fun i s => if conj then star (X i s) else X i s) * Y) i j) ∧
        (x.rad.IsFin → Normal x.hi x.lo ∧ Normal x.ihi x.ilo ∧ (n ≤ 2000000 → x.hi.IsFin ∧ x.ihi.IsFin) ∧
          (∀ s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
          (n ≤ 2000000 → ∀ s, (B s j).hi.IsFin ∧ (B s j).rad.IsFin)) := by
    intro X Y hX hY full i j
    set X' : ℕ → ℕ → ℂ := fun i s => if h : i < m ∧ s < k then X ⟨i, h.1⟩ ⟨s, h.2⟩ else 0 with hX'
    set Y' : ℕ → ℕ → ℂ := fun s j => if h : s < k ∧ j < n then Y ⟨s, h.1⟩ ⟨j, h.2⟩ else 0 with hY'
    have eX : ∀ (i : Fin m) (s : Fin k), X' i s = X i s := fun i s => by
      simp only [hX', dif_pos (show (i.1 < m ∧ s.1 < k) from ⟨i.2, s.2⟩), Fin.eta]
    have eY : ∀ (s : Fin k) (j : Fin n), Y' s j = Y s j := fun s j => by
      simp only [hY', dif_pos (show (s.1 < k ∧ j.1 < n) from ⟨s.2, j.2⟩), Fin.eta]
    have realOf : ∀ K : Kind, isC K = false → K = .real := fun K => by cases K <;> simp [isC]
    have sa : ∀ (i : Fin m) (s : Fin k),
        StoredLow (isC k₁) before (inArr 0 (m * k)) (0 + (i.1 : ℤ) * a_rs + (s.1 : ℤ) * a_ks) (X i s) := fun i s =>
      ⟨by rw [la i s]; exact (hX i s).1, fun c => (hX i s).2 (realOf _ c)⟩
    have sb : ∀ (s : Fin k) (j : Fin n),
        StoredLow (isC k₂) before (inArr (5 * ((m * k : ℕ) : ℤ)) (k * n)) ((s.1 * n + j.1 : ℕ) : ℤ) (Y s j) :=
      fun s j => ⟨by rw [lb s j]; exact (hY s j).1, fun c => (hY s j).2 (realOf _ c)⟩
    have sum : (∑ s ∈ Finset.range k, (if isC k₁ && conj then starRingEnd ℂ (X' i s) else X' i s) * Y' s j) =
        ((Matrix.of fun i s => if conj then star (X i s) else X i s) * Y) i j := by
      rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range
        (fun s => (if isC k₁ && conj then starRingEnd ℂ (X' i s) else X' i s) * Y' s j)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [eX, eY, Matrix.of_apply]
      congr 1
      cases conj with
      | false => simp
      | true =>
        cases k₁ with
        | complex => simp [isC]
        | real =>
          have z : (X i s).im = 0 := (hX i s).2 rfl
          have e : star (X i s) = X i s := Complex.ext (by simp) (by simp [z])
          simp [isC, e]
    unfold shortKernels at hafter
    by_cases big : 2000000 < n
    · rw [if_pos big] at hafter
      simp only [Prog.mem_bind, Prog.mem_require] at hafter
      obtain ⟨-, ⟨k2048, -⟩, hd⟩ := hafter
      set S := directCall M k₁ k₂ m k n a_rs a_ks conj with hS
      have fits : S.ConstantFits := by
        have le : (if isC k₁ && isC k₂ then 2 * k else k) ≤ 4095 := by split_ifs <;> omega
        have c := arith.balls._short_constant.contract M le
        refine ⟨show k ≤ 2047 by omega, c.2.2.1, fun _ => ?_⟩
        exact c.2.2.2
      have holds : S.Holds before 0 0 X' Y' := by
        refine ⟨fun i (hi : i < m) s (hs : s < k) => ?_, fun s (hs : s < k) j (hj : j < n) => ?_⟩
        · have : Stored (isC k₁) before (inArr 0 (m * k)) (0 + (i : ℤ) * a_rs + (s : ℤ) * a_ks)
              (X ⟨i, hi⟩ ⟨s, hs⟩) := by
            have e := αeq ⟨i, hi⟩ ⟨s, hs⟩
            dsimp only at e
            rw [zero_add, ← e]
            exact stored_block left (αlt ⟨i, hi⟩ ⟨s, hs⟩) (αval ⟨i, hi⟩ ⟨s, hs⟩) ((full big).1 ⟨i, hi⟩ ⟨s, hs⟩)
          rw [← eX ⟨i, hi⟩ ⟨s, hs⟩] at this
          exact this
        · have : Stored (isC k₂) before (inArr (5 * ((m * k : ℕ) : ℤ)) (k * n)) ((s * n + j : ℕ) : ℤ)
              (Y ⟨s, hs⟩ ⟨j, hj⟩) :=
            stored_block right (place_lt hj hs) (flat_at B ⟨s, hs⟩ ⟨j, hj⟩) ((full big).2 ⟨s, hs⟩ ⟨j, hj⟩)
          rw [← eY ⟨s, hs⟩ ⟨j, hj⟩] at this
          show Stored (isC k₂) before (inArr (5 * ((m * k : ℕ) : ℤ)) (k * n))
            (0 + (s : ℤ) * (n : ℤ) + (j : ℤ) * 1) (Y' s j)
          rw [eb]
          exact this
      have apart : S.out.Apart (S.ca || S.cb) ((S.nrow * S.ncol : ℕ) : ℤ) := apart_outArr _ _ _
      have input : S.InputApart ((S.nrow * S.ncol : ℕ) : ℤ) 0 0 := by
        refine ⟨fun i (hi : i < m) s (hs : s < k) x hx => aa ⟨i, hi⟩ ⟨s, hs⟩ x hx,
          fun s (hs : s < k) j (hj : j < n) x hx => ?_⟩
        refine ab ⟨s, hs⟩ ⟨j, hj⟩ x ?_
        have hx' : x ∈ (inArr (5 * ((m * k : ℕ) : ℤ)) (k * n)).addresses (isC k₂)
            (0 + (s : ℤ) * (n : ℤ) + (j : ℤ) * 1) := hx
        rwa [eb] at hx'
      have grid : S.ncol ≤ 128 * ((n + 127) / 128) ∧ S.nrow ≤ 4 * ((m + 3) / 4) := by
        show n ≤ _ ∧ m ≤ _
        omega
      obtain ⟨c1, -, c3⟩ := short_product_direct.contract M S hd grid fits holds apart input
      have st : Stored (S.ca || S.cb) after S.out.toRead ((i.1 * n + j.1 : ℕ) : ℤ) (S.entry X' Y' i j) :=
        (c1 i i.2 j j.2).1
      have nm : (load_as_complex (S.ca || S.cb) after S.out.toRead ((i.1 * n + j.1 : ℕ) : ℤ)).rad.IsFin →
          Normal (load_as_complex (S.ca || S.cb) after S.out.toRead ((i.1 * n + j.1 : ℕ) : ℤ)).hi
            (load_as_complex (S.ca || S.cb) after S.out.toRead ((i.1 * n + j.1 : ℕ) : ℤ)).lo ∧
          Normal (load_as_complex (S.ca || S.cb) after S.out.toRead ((i.1 * n + j.1 : ℕ) : ℤ)).ihi
            (load_as_complex (S.ca || S.cb) after S.out.toRead ((i.1 * n + j.1 : ℕ) : ℤ)).ilo :=
        (c1 i i.2 j j.2).2
      have entry : S.entry X' Y' i j = ((Matrix.of fun i s => if conj then star (X i s) else X i s) * Y) i j := sum
      have cj : (S.ca || S.cb) = isC (Kind.join k₁ k₂) := isC_join k₁ k₂
      rw [entry, cj] at st
      rw [cj] at nm
      have fin := c3 i i.2 j j.2
      rw [cj] at fin
      set l := load_as_complex (isC (Kind.join k₁ k₂)) after S.out.toRead ((i.1 * n + j.1 : ℕ) : ℤ) with hl
      refine ⟨l, ?_, (load_as_complex.contract _ _ _ _).2 _ st, fun fr =>
        ⟨(nm fr).1, (nm fr).2, fun small => absurd big (not_lt.2 small), fun s => ?_,
          fun small => absurd big (not_lt.2 small)⟩⟩
      · show l = _
        split_ifs with c
        · rfl
        · have e : l = ball_to_complex_R (load_rball after S.out.toRead ((i.1 * n + j.1 : ℕ) : ℤ)) := by
            rw [hl, (load_as_complex.contract _ _ _ _).1, if_neg c]
          rw [e]
          simp only [ball_to_complex_R_def]
      · have lf := fin fr s.1 s.2
        have e : load_as_complex S.ca before S.a (0 + (i.1 : ℤ) * S.a_rs + (s.1 : ℤ) * S.a_ks) = toC (A i s) :=
          la i s
        dsimp only at lf
        rw [e] at lf
        exact fin_of_toC _ lf.1 lf.2.1 lf.2.2
    · rw [if_neg big] at hafter
      unfold twoPass at hafter
      simp only [Prog.mem_bind, Prog.mem_require] at hafter
      obtain ⟨-, -, hl⟩ := hafter
      set T := tileCall k₁ k₂ m k n a_rs a_ks conj with hT
      have factors : T.Factors 1 before (fun _ => X') fun _ => Y' := by
        refine ⟨fun z hz i (hi : i < m) s (hs : s < k) => ?_, fun z hz j (hj : j < n) s (hs : s < k) => ?_⟩
        · obtain rfl : z = 0 := by omega
          have := sa ⟨i, hi⟩ ⟨s, hs⟩
          rw [← eX ⟨i, hi⟩ ⟨s, hs⟩] at this
          have e : T.a_row 0 i + (s : ℤ) * T.a_ks = 0 + (i : ℤ) * a_rs + (s : ℤ) * a_ks := by
            show ((0 : ℕ) : ℤ) * 0 + (i : ℤ) * a_rs + (s : ℤ) * a_ks = _
            push_cast; ring
          rw [e]
          exact this
        · obtain rfl : z = 0 := by omega
          have := sb ⟨s, hs⟩ ⟨j, hj⟩
          rw [← eY ⟨s, hs⟩ ⟨j, hj⟩] at this
          have e : T.b_col 0 j + (s : ℤ) * T.b_ks = ((s * n + j : ℕ) : ℤ) := by
            show ((0 : ℕ) : ℤ) * 0 + (j : ℤ) * 1 + (s : ℤ) * (n : ℤ) = _
            push_cast; ring
          rw [e]
          exact this
      have one : ∃ x, T.EntryResult before (fun _ => X') (fun _ => Y') 0 i j x ∧
          load_as_complex (isC (Kind.join k₁ k₂)) after
            (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).toRead ((i.1 * n + j.1 : ℕ) : ℤ) =
            (if isC (Kind.join k₁ k₂) then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩) := by
        split_ifs at hl
        · obtain ⟨x, r, st⟩ := launch_stores M (Or.inl rfl) (fun i' hi' => by
            have r : whole_form.rows = 16 := rfl
            have e : T.nrow = m := rfl
            rw [r, e]; omega) (fun j' hj' => by
            have c : whole_form.cols = 64 := rfl
            have e : T.ncol = n := rfl
            rw [c, e]; omega) depth factors hl i.2 j.2
          exact ⟨x, r, Stores.loaded st⟩
        · obtain ⟨x, r, st⟩ := launch_stores M (Or.inr rfl) (fun i' hi' => by
            have r : split_form.rows = 2 := rfl
            have e : T.nrow = m := rfl
            rw [r, e]; omega) (fun j' hj' => by
            have c : split_form.cols = 32 := rfl
            have e : T.ncol = n := rfl
            rw [c, e]; omega) depth factors hl i.2 j.2
          exact ⟨x, r, Stores.loaded st⟩
      obtain ⟨x, res, st⟩ := one
      have entry : (∑ s ∈ Finset.Ico 0 T.depth, exact_term T (fun s => X' i s) (fun s => Y' s j) s) =
          ((Matrix.of fun i s => if conj then star (X i s) else X i s) * Y) i j := by
        rw [← sum, Finset.range_eq_Ico]
        rfl
      refine ⟨x, st, entry ▸ res.encloses, fun fr => ?_⟩
      obtain ⟨f1, f2, n1, n2, -, -⟩ := res.words fr
      refine ⟨n1, n2, fun _ => ⟨f1, f2⟩, fun s => ?_, fun _ s => ?_⟩
      · have f := (res.factors fr s.1 (Finset.mem_Ico.2 ⟨Nat.zero_le _, s.2⟩)).1
        have e : loadA T before (T.a_row 0 i) s = toC (A i s) := by
          have e' : T.a_row 0 i + ((s.1 : ℕ) : ℤ) * T.a_ks = 0 + (i.1 : ℤ) * a_rs + (s.1 : ℤ) * a_ks := by
            show ((0 : ℕ) : ℤ) * 0 + (i.1 : ℤ) * a_rs + (s.1 : ℤ) * a_ks = _
            push_cast; ring
          rw [loadA, e']
          exact la i s
        rw [e] at f
        exact fin_of_toC _ f.1 f.2.2.1 f.2.2.2.2
      · have f := (res.factors fr s.1 (Finset.mem_Ico.2 ⟨Nat.zero_le _, s.2⟩)).2
        have e : loadB T before (T.b_col 0 j) s = toC (B s j) := by
          have e' : T.b_col 0 j + ((s.1 : ℕ) : ℤ) * T.b_ks = ((s.1 * n + j.1 : ℕ) : ℤ) := by
            show ((0 : ℕ) : ℤ) * 0 + (j.1 : ℤ) * 1 + (s.1 : ℤ) * (n : ℤ) = _
            push_cast; ring
          rw [loadB, e']
          exact lb s j
        rw [e] at f
        exact fin_of_toC _ f.1 f.2.2.1 f.2.2.2.2
  have real : ∀ X Y, LowEnclosesMat A X → LowEnclosesMat B Y → ∀ (i : Fin m) (j : Fin n), Kind.join k₁ k₂ = .real →
      (((Matrix.of fun i s => if conj then star (X i s) else X i s) * Y) i j).im = 0 := by
    intro X Y hX hY i j hk
    obtain ⟨h1, h2⟩ := Kind.join_eq_real.1 hk
    rw [Matrix.mul_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    have z1 : (X i s).im = 0 := (hX i s).2 h1
    have z2 : (Y s j).im = 0 := (hY s j).2 h2
    rw [Matrix.of_apply, Complex.mul_im, z2]
    cases conj <;> simp [z1]
  have value : ∀ (i : Fin m) (j : Fin n) (x : ComplexBall),
      load_as_complex (isC (Kind.join k₁ k₂)) after
          (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).toRead ((i.1 * n + j.1 : ℕ) : ℤ) =
          (if isC (Kind.join k₁ k₂) then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩) →
      ∀ z, EnclosesC x z → (Kind.join k₁ k₂ = .real → z.im = 0) →
      (ofC (Kind.join k₁ k₂) (load_as_complex (isC (Kind.join k₁ k₂)) after
        (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).toRead
          ((i.1 * n + j.1 : ℕ) : ℤ))).Encloses z ∧
      (ofC (Kind.join k₁ k₂) (load_as_complex (isC (Kind.join k₁ k₂)) after
        (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).toRead
          ((i.1 * n + j.1 : ℕ) : ℤ))).rad = x.rad := by
    intro i j x e z hz hr
    rw [e]
    have key : ∀ K : Kind, (K = .real → z.im = 0) →
        (ofC K (if isC K then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩)).Encloses z ∧
        (ofC K (if isC K then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩)).rad = x.rad := by
      intro K hK
      cases K with
      | complex => exact ⟨hz, rfl⟩
      | real =>
        have s : ofC .real (ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩) = (⟨x.hi, x.lo, x.rad⟩ : RealBall) := by
          show ball_re_C (ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩) = _
          rw [ball_re_C_def, ball_to_complex_R_def]
        have r : (⟨x.hi, x.lo, x.rad⟩ : RealBall) = ball_re_C x := by rw [ball_re_C_def]
        simp only [isC, Bool.false_eq_true, if_false]
        rw [s]
        exact ⟨⟨r ▸ (ball_re_C.contract x).2 z hz, hK rfl⟩, rfl⟩
    exact key _ hr
  intro X Y hX hY full
  refine ⟨fun i j => ?_, fun i j fr => ?_⟩
  · obtain ⟨x, e, enc, -⟩ := main X Y hX hY full i j
    exact (value i j x e _ enc (real X Y hX hY i j)).1
  · obtain ⟨x, e, enc, fin⟩ := main X Y hX hY full i j
    have v := (value i j x e _ enc (real X Y hX hY i j)).2
    obtain ⟨n1, n2, hif, fa, fb⟩ := fin (v ▸ fr)
    have w := ofC_words x n1 n2 (Kind.join k₁ k₂)
    rw [← e] at w
    exact ⟨w.1, fun small => w.2 (hif small).1 (hif small).2, fa, fb⟩

/-! ## `ball_product` and `ball_product_sharp` -/

/-- `RowsFit` with enclosure in the weaker sense. -/
structure RowsFitLow {k : Kind} {m : ℕ} {ι : Type} [Fintype ι] (a : Fin m → ι → BallOf k) (A : Fin m → ι → ℂ)
    (radNorms : Fin m → Float64Val) : Prop where
  encloses : ∀ i t, LowEncloses (a i t) (A i t)
  finite : ∀ i t, (a i t).hi.IsFin
  norms_nonneg : ∀ i, NonNegOrInf (radNorms i)
  norms : ∀ i, (radNorms i).IsFin → (∀ t, (a i t).rad.IsFin) ∧ ∑ t, (a i t).rad.val ^ 2 ≤ (radNorms i).val ^ 2

private lemma sum_im_low {ka kb : Kind} {ι : Type} [Fintype ι] {x : ι → BallOf ka} {y : ι → BallOf kb}
    {A B : ι → ℂ} (ha : ∀ t, LowEncloses (x t) (A t)) (hb : ∀ t, LowEncloses (y t) (B t))
    (k : Kind.join ka kb = .real) : (∑ t, A t * B t).im = 0 := by
  obtain ⟨k1, k2⟩ := Kind.join_eq_real.1 k
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Complex.mul_im, (ha t).2 k1, (hb t).2 k2]
  ring

/-- `ball_product.contract` with factors that enclose in the weaker sense: the same conclusions. -/
theorem ball_product.contract_low (M : ArithModel) {ka kb : Kind} {m n : ℕ} {ι : Type} [Fintype ι]
    {a : Fin m → ι → BallOf ka} {b : Fin n → ι → BallOf kb} {A : Fin m → ι → ℂ} {B : Fin n → ι → ℂ}
    {h l : Arr (Kind.join ka kb) m n} {row1 row2 radA : Fin m → Float64Val} {col1 col2 radB : Fin n → Float64Val}
    (left : RowsFitLow a A radA) (right : RowsFitLow b B radB)
    (product : MiddleFits h l row1 row2 col1 col2 fun i j => ∑ t, arith.balls.midpoint (a i t) * arith.balls.midpoint (b j t))
    (norm_a : ∀ i, ∑ t, ‖arith.balls.midpoint (a i t)‖ ^ 2 ≤ (row2 i).val ^ 2)
    (norm_b : ∀ j, ∑ t, ‖arith.balls.midpoint (b j t)‖ ^ 2 ≤ (col1 j).val ^ 2) (i : Fin m) (j : Fin n) :
    let s := ball_product M h l row1 row2 radA col1 col2 radB i j
    (s.hi = h i j ∧ s.lo = l i j ∧ (PairOf.mk s.hi s.lo).Low u) ∧ NonNegOrInf s.rad ∧
    (s.rad.IsFin → ∀ t, (a i t).rad.IsFin ∧ (b j t).rad.IsFin) ∧
    s.Encloses (∑ t, A i t * B j t) := by
  intro s
  have ra0 := left.norms_nonneg i
  have rb0 := right.norms_nonneg j
  have gap : (radA i).IsFin → (radB j).IsFin →
      ‖∑ t, A i t * B j t - ∑ t, arith.balls.midpoint (a i t) * arith.balls.midpoint (b j t)‖ ≤
        (radA i).val * (col1 j).val + ((row2 i).val + (radA i).val) * (radB j).val := by
    intro fra frb
    obtain ⟨(finA : ∀ t, (a i t).rad.IsFin), sqA⟩ := left.norms i fra
    obtain ⟨(finB : ∀ t, (b j t).rad.IsFin), sqB⟩ := right.norms j frb
    exact gap_bound (fun t => ((left.encloses i t).mid_close (finA t) (left.finite i t)).1)
      (fun t => ((right.encloses j t).mid_close (finB t) (right.finite j t)).1) (ra0.2 fra) (rb0.2 frb)
      (product.rows i).2.2 (product.cols j).1.2 sqA sqB (norm_a i) (norm_b j)
  obtain ⟨words, n0, fin, enc⟩ := product_core M product i j ra0 rb0
    (sum_im_low (left.encloses i) (right.encloses j)) gap
  refine ⟨words, n0, fun f t => ?_, enc⟩
  obtain ⟨fra, frb⟩ := fin f
  exact ⟨(left.norms i fra).1 t, (right.norms j frb).1 t⟩

/-- `ball_product_sharp.contract` with factors that enclose in the weaker sense: the same conclusions. -/
theorem ball_product_sharp.contract_low (M : ArithModel) {ka kb : Kind} {m n : ℕ} {ι : Type} [Fintype ι]
    {a : Fin m → ι → BallOf ka} {b : Fin n → ι → BallOf kb} {A : Fin m → ι → ℂ} {B : Fin n → ι → ℂ}
    {h l : Arr (Kind.join ka kb) m n} {row1 row2 : Fin m → Float64Val} {col1 col2 : Fin n → Float64Val}
    {r0 : Fin m → Fin n → Float64Val} {r0lo : Fin m → Fin n → ℝ} {fRow1 fRow2 : Fin m → Float64Val}
    {fCol1 fCol2 : Fin n → Float64Val}
    (encA : ∀ i t, LowEncloses (a i t) (A i t)) (finA : ∀ i t, (a i t).hi.IsFin)
    (encB : ∀ j t, LowEncloses (b j t) (B j t)) (finB : ∀ j t, (b j t).hi.IsFin)
    (product : MiddleFits h l row1 row2 col1 col2 fun i j => ∑ t, arith.balls.midpoint (a i t) * arith.balls.midpoint (b j t))
    (second : SecondFits (fun i => sharpLeft M (a i)) (fun j => sharpRight M (b j)) r0 r0lo fRow1 fRow2 fCol1 fCol2)
    (i : Fin m) (j : Fin n) :
    let s := ball_product_sharp M h l row1 row2 col1 col2 r0 fRow1 fRow2 fCol1 fCol2 i j
    (s.hi = h i j ∧ s.lo = l i j ∧ (PairOf.mk s.hi s.lo).Low u) ∧ NonNegOrInf s.rad ∧
    (∀ t, (a i t).rad.IsFin ∧ (b j t).rad.IsFin) ∧
    s.Encloses (∑ t, A i t * B j t) := by
  intro s
  have XL : ∀ t, (floorPositive (modOf M (a i t).hi)).IsFin := fun t => second.inputs.1 i (.inl t)
  have XR : ∀ t, (floorPositive (M.mul_rn (a i t).rad float64Pow2Pos100)).IsFin := fun t => second.inputs.1 i (.inr t)
  have YL : ∀ t, (floorPositive (M.mul_rn (b j t).rad float64Pow2Pos100)).IsFin := fun t => second.inputs.2 j (.inl t)
  have YR : ∀ t, (floorPositive (M.mul_rn (M.add_rn (modOf M (b j t).hi) (b j t).rad)
      float64OneAddPow2Neg50)).IsFin := fun t => second.inputs.2 j (.inr t)
  have ra : ∀ t, (a i t).rad.IsFin := fun t => (times_pow100 M (floorPositive_spec (XR t)).1).1
  have rb : ∀ t, (b j t).rad.IsFin := fun t => (times_pow100 M (floorPositive_spec (YL t)).1).1
  have ra0 : ∀ t, 0 ≤ (a i t).rad.val := fun t => (encA i t).nonneg.2 (ra t)
  have rb0 : ∀ t, 0 ≤ (b j t).rad.val := fun t => (encB j t).nonneg.2 (rb t)
  have mA := fun t => (encA i t).mid_close (ra t) (finA i t)
  have mB := fun t => (encB j t).mid_close (rb t) (finB j t)
  have p100 : (0 : ℝ) < 2 ^ (100 : ℤ) := zpow_pos two_pos _
  have b1 : ∀ t, ‖arith.balls.midpoint (a i t)‖ ≤ (floorPositive (modOf M (a i t).hi)).val := fun t => by
    obtain ⟨mf, le⟩ := floorPositive_spec (XL t)
    exact (mod_ge M (finA i t) (mA t).2 mf).trans le
  have b2 : ∀ t, (a i t).rad.val * 2 ^ (100 : ℤ) ≤
      (floorPositive (M.mul_rn (a i t).rad float64Pow2Pos100)).val := fun t => by
    obtain ⟨mf, le⟩ := floorPositive_spec (XR t)
    exact (times_pow100 M mf).2.le.trans le
  have b3 : ∀ t, (b j t).rad.val * 2 ^ (100 : ℤ) ≤
      (floorPositive (M.mul_rn (b j t).rad float64Pow2Pos100)).val := fun t => by
    obtain ⟨mf, le⟩ := floorPositive_spec (YL t)
    exact (times_pow100 M mf).2.le.trans le
  have b4 : ∀ t, ‖arith.balls.midpoint (b j t)‖ + (b j t).rad.val ≤ (floorPositive (M.mul_rn
      (M.add_rn (modOf M (b j t).hi) (b j t).rad) float64OneAddPow2Neg50)).val := fun t => by
    obtain ⟨mf, le⟩ := floorPositive_spec (YR t)
    obtain ⟨fm, -, sum⟩ := add_mul_ge M (modOf_nonneg M (b j t).hi) (encB j t).nonneg (fun _ => up_ge) mf
    have := mod_ge M (finB j t) (mB t).2 fm
    change ‖arith.balls.midpoint (b j t)‖ ≤ _ at this
    linarith
  set Y : ℝ := ∑ t, (sharpLeft M (a i) t).val * (sharpRight M (b j) t).val with hY
  set G : ℝ := ∑ t, (‖arith.balls.midpoint (a i t)‖ * (b j t).rad.val +
    (a i t).rad.val * (‖arith.balls.midpoint (b j t)‖ + (b j t).rad.val)) with hG
  have GY : 2 ^ (100 : ℤ) * G ≤ Y := by
    rw [hY, hG, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 := mul_le_mul (b1 t) (b3 t) (mul_nonneg (rb0 t) p100.le) (le_trans (norm_nonneg _) (b1 t))
    have h2 := mul_le_mul (b2 t) (b4 t) (add_nonneg (norm_nonneg _) (rb0 t))
      (le_trans (mul_nonneg (ra0 t) p100.le) (b2 t))
    have e : 2 ^ (100 : ℤ) * (‖arith.balls.midpoint (a i t)‖ * (b j t).rad.val +
          (a i t).rad.val * (‖arith.balls.midpoint (b j t)‖ + (b j t).rad.val)) =
        ‖arith.balls.midpoint (a i t)‖ * ((b j t).rad.val * 2 ^ (100 : ℤ)) +
          ((a i t).rad.val * 2 ^ (100 : ℤ)) * (‖arith.balls.midpoint (b j t)‖ + (b j t).rad.val) := by ring
    rw [e]
    exact add_le_add h1 h2
  obtain ⟨⟨f1f, f1b⟩, ⟨f2f, f2b⟩⟩ := second.rows i
  obtain ⟨⟨g1f, g10⟩, ⟨g2f, g20⟩⟩ := second.cols j
  obtain ⟨s1f, s1v⟩ := times_pow_neg100 M f1f f1b
  obtain ⟨s2f, s2v⟩ := times_pow_neg100 M f2f f2b
  have f10 : 0 ≤ (fRow1 i).val := by
    rcases f1b with z | b
    · exact z.ge
    · exact le_trans (by positivity) b
  have f20 : 0 ≤ (fRow2 i).val := by
    rcases f2b with z | b
    · exact z.ge
    · exact le_trans (by positivity) b
  have pn : (0 : ℝ) < 2 ^ (-100 : ℤ) := zpow_pos two_pos _
  have nn1 : NonNegOrInf (M.mul_rn (fRow1 i) float64Pow2Neg100) :=
    nonNegOrInf_of_fin s1f (by rw [s1v]; exact mul_nonneg f10 pn.le)
  have nn2 : NonNegOrInf (M.mul_rn (fRow2 i) float64Pow2Neg100) :=
    nonNegOrInf_of_fin s2f (by rw [s2v]; exact mul_nonneg f20 pn.le)
  have gn1 := nonNegOrInf_of_fin g1f g10
  have gn2 := nonNegOrInf_of_fin g2f g20
  obtain ⟨hf0, low0⟩ := second.high i j
  obtain ⟨iF, i0, iR⟩ := inner_radius M hf0 low0
  have zero0 : NonNegOrInf (leafOf (h i j) (l i j) (M.mul_rn (r0 i j).abs float64Pow2Neg100MulUp)).rad := by
    rw [rad_leafOf]; exact nonNegOrInf_of_fin iF i0
  obtain ⟨words1, n1, fin1, -⟩ := widenOf_contract M
    (leafOf (h i j) (l i j) (M.mul_rn (r0 i j).abs float64Pow2Neg100MulUp)) nn1 gn1 nn2 gn2 zero0
  simp only [hi_leafOf, lo_leafOf, rad_leafOf] at words1 fin1
  set inner := widenOf M (leafOf (h i j) (l i j) (M.mul_rn (r0 i j).abs float64Pow2Neg100MulUp))
    (M.mul_rn (fRow1 i) float64Pow2Neg100) (fCol1 j) (M.mul_rn (fRow2 i) float64Pow2Neg100) (fCol2 j) with hinner
  obtain ⟨f0, f1⟩ := factorUp_spec M (Kind.join ka kb)
  have nn : ∀ {x : Float64Val}, x.IsFin ∧ 0 ≤ x.val → NonNegOrInf x := fun h => nonNegOrInf_of_fin h.1 h.2
  have row1_0 := nn (product.rows i).1
  have row2_0 := nn (product.rows i).2
  have col1_0 := nn (product.cols j).1
  have col2_0 := nn (product.cols j).2
  have e1_0 := nonNegOrInf_mul_rn M row1_0 f0
  have e2_0 := nonNegOrInf_mul_rn M row2_0 f0
  obtain ⟨words2, n2, fin2, enc⟩ := widenOf_contract M inner e1_0 col1_0 e2_0 col2_0 n1
  have hs : s.hi = h i j := words2.1.trans words1.1
  have ls : s.lo = l i j := words2.2.trans words1.2
  refine ⟨⟨hs, ls, by rw [hs, ls]; exact product.low i j⟩, n2, fun t => ⟨ra t, rb t⟩, ?_⟩
  rw [words1.1, words1.2] at enc
  rw [words1.1] at fin2
  refine enc _ (sum_im_low (encA i) (encB j)) (product.low i j) fun f => ?_
  obtain ⟨⟨er1, -, er2, -, fh, fi⟩, -⟩ := fin2 f
  obtain ⟨-, le_in⟩ := fin1 fi
  have one : ∀ (x : Float64Val), x = factorUp M (Kind.join ka kb) → x.IsFin → 1 ≤ x.val := fun x e hx => by
    subst e; exact le_trans (by have := u_nonneg; linarith) (f1 hx)
  have le1 := (mul_ge M row1_0 (one _ rfl) er1).2
  have le2 := (mul_ge M row2_0 (one _ rfl) er2).2
  have mAB := product_gap (fun t => (mA t).1) (fun t => (mB t).1)
  have err := product.error i j fh
  have err2 := second.error i j
  have low := second.low i j
  have c10 := (product.cols j).1.2
  have c20 := (product.cols j).2.2
  have h1 := mul_le_mul_of_nonneg_right le1 c10
  have h2 := mul_le_mul_of_nonneg_right le2 c20
  have Yle : Y ≤ |(r0 i j).val| * (1 + u + 2 ^ (-105 : ℤ)) +
      ((fRow1 i).val * (fCol1 j).val + (fRow2 i).val * (fCol2 j).val) := by
    have a1 := (abs_le.1 err2).1
    have a2 := le_abs_self (r0 i j).val
    have a3 := le_abs_self (r0lo i j)
    rw [← hY] at a1
    have e : |(r0 i j).val| * (1 + u + 2 ^ (-105 : ℤ)) =
        |(r0 i j).val| + u * |(r0 i j).val| + 2 ^ (-105 : ℤ) * |(r0 i j).val| := by ring
    rw [e]
    linarith
  have Ginner : G ≤ 2 ^ (-100 : ℤ) * Y := by
    have e : (2 : ℝ) ^ (-100 : ℤ) * 2 ^ (100 : ℤ) = 1 := by rw [← zpow_add₀ two_ne_zero]; norm_num
    have := mul_le_mul_of_nonneg_left GY pn.le
    rwa [← mul_assoc, e, one_mul] at this
  have h3 := mul_le_mul_of_nonneg_left Yle pn.le
  rw [mul_add] at h3
  rw [s1v, s2v] at le_in
  have e3 : 2 ^ (-100 : ℤ) * ((fRow1 i).val * (fCol1 j).val + (fRow2 i).val * (fCol2 j).val) =
      (fRow1 i).val * 2 ^ (-100 : ℤ) * (fCol1 j).val + (fRow2 i).val * 2 ^ (-100 : ℤ) * (fCol2 j).val := by ring
  rw [e3] at h3
  have m0 : 0 ≤ (2 : ℝ) ^ (-105 : ℤ) * (h i j).size :=
    mul_nonneg (by positivity) (NumOf.size_nonneg _)
  rw [← hG] at mAB
  have tri := norm_sub_le_norm_sub_add_norm_sub (∑ t, A i t * B j t)
    (∑ t, arith.balls.midpoint (a i t) * arith.balls.midpoint (b j t)) ((h i j).val + (l i j).val)
  rw [norm_sub_rev (∑ t, arith.balls.midpoint (a i t) * arith.balls.midpoint (b j t))] at tri
  linarith

/-! ## `BallBackend.product` and the long way of `product_nt` -/

/-- What a factor of a long product has to meet: once all its high words are known to be finite (the program reports
the others), it encloses `X` in the weaker sense. -/
def LowOnFinite {k : Kind} {m n : ℕ} (A : BallMat k m n) (X : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  (∀ i j, (A i j).hi.IsFin) → LowEnclosesMat A X

theorem LowOnFinite.of_low {k : Kind} {m n : ℕ} {A : BallMat k m n} {X : Matrix (Fin m) (Fin n) ℂ}
    (h : LowEnclosesMat A X) : LowOnFinite A X := fun _ => h

/-- Mark off: all words of the two operands are finite. Nothing is assumed about what the balls enclose. -/
private lemma product_finite (M : ArithModel) (S : Backend) (fits : BackendFits S) {k : Kind} {m n L : ℕ}
    {A : BallMat k m L} {B : BallMat k n L} {a : IntOperand k m L} {b : IntOperand k n L}
    (ha : a ∈ IntegerOperand M (S.plan (complexKind k)) S.bits A)
    (hb : b ∈ IntegerOperand M (S.plan (complexKind k)) S.bits B) {out : BallMat k m n × Bool}
    (h : out ∈ arith.MatrixCallsLong.product M S a b) (no_report : out.2 = false) :
    (∀ i t, (A i t).hi.IsFin) ∧ ∀ j t, (B j t).hi.IsFin := by
  obtain ⟨-, ca, -⟩ := mem_operand ha
  obtain ⟨-, cb, -⟩ := mem_operand hb
  have marks : ¬a.call.fault ∧ ¬b.call.fault := by
    unfold arith.MatrixCallsLong.product at h
    obtain ⟨C, -, h⟩ := Prog.mem_bind.1 h
    by_cases sharp : S.sharp = true
    · rw [if_pos sharp] at h
      obtain ⟨sa, -, h⟩ := Prog.mem_bind.1 h
      obtain ⟨sb, -, h⟩ := Prog.mem_bind.1 h
      obtain ⟨R, -, h⟩ := Prog.mem_bind.1 h
      obtain rfl := Prog.mem_pure.1 h
      simp only [decide_eq_false_iff_not, not_or] at no_report
      exact ⟨no_report.1, no_report.2.1⟩
    · rw [if_neg sharp] at h
      obtain rfl := Prog.mem_pure.1 h
      simp only [decide_eq_false_iff_not, not_or] at no_report
      exact ⟨no_report.1, no_report.2.1⟩
  have fa := facts M (fits.plan _) fits.bits_range ca marks.1
  have fb := facts M (fits.plan _) fits.bits_range cb marks.2
  exact ⟨fun i t => ((Facts.finite fa) i t).1, fun j t => ((Facts.finite fb) j t).1⟩

/-- **`BallBackend.product`, factors in the weaker sense.** As `product.contract`, with `LowOnFinite` in place of
`EnclosesMat`: the result is the same, with the full enclosure. -/
theorem product.contract_low (M : ArithModel) (S : Backend) (fits : BackendFits S) {k : Kind} {m n L : ℕ}
    (len : 0 < L) {A : BallMat k m L} {B : BallMat k n L} {a : IntOperand k m L} {b : IntOperand k n L}
    (ha : a ∈ IntegerOperand M (S.plan (complexKind k)) S.bits A)
    (hb : b ∈ IntegerOperand M (S.plan (complexKind k)) S.bits B) {out : BallMat k m n × Bool}
    (h : out ∈ arith.MatrixCallsLong.product M S a b) (no_report : out.2 = false) {X : Matrix (Fin m) (Fin L) ℂ}
    {Y : Matrix (Fin n) (Fin L) ℂ} (hX : LowOnFinite A X) (hY : LowOnFinite B Y) :
    Concluded A B out.1 X Y ∧
      (S.sharp = true → ∀ (i : Fin m) (j : Fin n) t, (A i t).rad.IsFin ∧ (B j t).rad.IsFin) := by
  have fin := product_finite M S fits ha hb h no_report
  have lX : LowEnclosesMat A X := hX fin.1
  have lY : LowEnclosesMat B Y := hY fin.2
  obtain ⟨ea, ca, ra⟩ := mem_operand ha
  obtain ⟨eb, cb, rb⟩ := mem_operand hb
  unfold arith.MatrixCallsLong.product at h
  obtain ⟨C, hC, h⟩ := Prog.mem_bind.1 h
  obtain ⟨lay, ld_c, o3, junk, before, run⟩ := mem_intProduct hC
  rw [ca.inner_padded] at run
  have pad : 128 ∣ padded L ∧ 0 < padded L := ⟨Dvd.intro_left _ rfl, by unfold padded; omega⟩
  have le : L ≤ padded L := by unfold padded; omega
  have middle : ¬a.call.fault → ¬b.call.fault → ¬C.1.fault →
      let E := errorBound M a.call b.call m n
      RowsFitLow A X (fun i : Fin m => a.radNorms i) ∧ RowsFitLow B Y (fun j : Fin n => b.radNorms j) ∧
      MiddleFits (k := k) (fun i j => readEntry k C.1.o_hi C.2 i j) (fun i j => readEntry k C.1.o_lo C.2 i j)
        E.row1 E.row2 E.col1 E.col2 (fun i j => ∑ t, arith.balls.midpoint (A i t) * arith.balls.midpoint (B j t)) ∧
      (∀ i : Fin m, ∑ t, ‖arith.balls.midpoint (A i t)‖ ^ 2 ≤ (E.row2 i).val ^ 2) ∧
      (∀ j : Fin n, ∑ t, ‖arith.balls.midpoint (B j t)‖ ^ 2 ≤ (E.col1 j).val ^ 2) ∧
      (∀ (i : Fin m) (j : Fin n), (readEntry k C.1.o_hi C.2 i j).IsFin) ∧
      (∀ (i : Fin m) t, (A i t).hi.IsFin ∧ (A i t).lo.IsFin) ∧
      ∀ (j : Fin n) t, (B j t).hi.IsFin ∧ (B j t).lo.IsFin := by
    intro na nb nc E
    have fa := facts M (fits.plan _) fits.bits_range ca na
    have fb := facts M (fits.plan _) fits.bits_range cb nb
    have wa : ∀ (i : Fin m) t, (A i t).hi.IsFin ∧ (A i t).lo.IsFin := fun i t =>
      ⟨((Facts.finite fa) i t).1, ((Facts.finite fa) i t).2 _ rfl⟩
    have wb : ∀ (j : Fin n) t, (B j t).hi.IsFin ∧ (B j t).lo.IsFin := fun j t =>
      ⟨((Facts.finite fb) j t).1, ((Facts.finite fb) j t).2 _ rfl⟩
    have mid := product_of_integers.middleFits M (k := k) (ka := k) (kb := k) (fits.plan _).ok (Facts.factor fa) (Facts.factor fb)
      (fits.plan _).bits_fit pad (p := fun _ => 0) (Facts.near fa) (by simp only [neg_zero]; exact (Facts.near fb))
      (L := L) (a := A) (b := B) le
      (fun i t => by
        rw [(Facts.entries fa) i t]
        split_ifs <;> rfl)
      (fun j t => by
        rw [(Facts.entries fb) j t]
        split_ifs <;> rfl)
      lay run nc
    have errs := error_norms M (a := a.call) (b := b.call) (m := m) (n := n) (Facts.near fa).size (Facts.near fb).size
    refine ⟨⟨lX, fun i t => (wa i t).1, fun i => (radRows_spec M ra i).1, fun i => (radRows_spec M ra i).2⟩,
      ⟨lY, fun j t => (wb j t).1, fun j => (radRows_spec M rb j).1, fun j => (radRows_spec M rb j).2⟩, mid,
      fun i => le_trans (norm_le fa i) (errs.1 i), fun j => le_trans (norm_le fb j) (errs.2 j), ?_, wa, wb⟩
    exact high_finite M (fits.plan _).ok (Facts.factor fa) (Facts.factor fb) (fits.plan _).bits_fit pad
      (fun i hi => ((Facts.exps fa) i hi).1) (fun j hj => ((Facts.exps fb) j hj).1) lay run nc
  by_cases sharp : S.sharp = true
  · rw [if_pos sharp] at h
    obtain ⟨sa, csa, h⟩ := Prog.mem_bind.1 h
    obtain ⟨sb, csb, h⟩ := Prog.mem_bind.1 h
    obtain ⟨R, hR, h⟩ := Prog.mem_bind.1 h
    obtain rfl := Prog.mem_pure.1 h
    simp only [decide_eq_false_iff_not, not_or] at no_report
    obtain ⟨na, nb, nc, nsa, nsb, nr⟩ := no_report
    obtain ⟨-, -, mid, -, -, hfin, wa, wb⟩ := middle na nb nc
    change CallOf M S.plan40 40 _ none sa at csa
    change CallOf M S.plan40 40 _ none sb at csb
    have fsa := facts M (k := .real) fits.plan40 (by omega) csa nsa
    have fsb := facts M (k := .real) fits.plan40 (by omega) csb nsb
    obtain ⟨lay2, ld_c2, o32, junk2, before2, run2⟩ := mem_intProduct hR
    rw [csa.inner_padded] at run2
    have second := product_of_integers.secondFits M (L := L) fits.plan40.ok (Facts.factor fsa) (Facts.factor fsb)
      fits.plan40.bits_fit ⟨Dvd.intro_left _ rfl, by unfold padded; omega⟩ (Facts.near fsa) (Facts.near fsb)
      (fun i hi => ((Facts.exps fsa) i hi).1) (fun j hj => ((Facts.exps fsb) j hj).1)
      (fun i hi j hj => by
        have h1 := ((Facts.exps fsa) i hi).2
        have h2 := ((Facts.exps fsb) j hj).2
        omega)
      (X := fun i t => sharpLeft M (A i) t) (Y := fun j t => sharpRight M (B j) t)
      (by unfold padded; omega)
      ⟨fun i t => by
          have f := ((Facts.finite fsa) i (finSumFinEquiv t)).1
          rw [ea] at f
          simpa [NumOf.IsFin] using f,
        fun j t => by
          have f := ((Facts.finite fsb) j (finSumFinEquiv t)).1
          rw [eb] at f
          simpa [NumOf.IsFin] using f⟩
      (fun i t => by
        rw [(Facts.entries fsa) i t]
        split_ifs
        · simp [NumOf.val, ea]
        · rfl)
      (fun j t => by
        rw [(Facts.entries fsb) j t]
        split_ifs
        · simp [NumOf.val, eb]
        · rfl)
      lay2 run2 nr
    obtain ⟨r0lo, second⟩ := second
    have entry : ∀ (i : Fin m) (j : Fin n),
        let s := ball_product_sharp M (fun i j => readEntry k C.1.o_hi C.2 i j)
          (fun i j => readEntry k C.1.o_lo C.2 i j) (errorBound M a.call b.call m n).row1
          (errorBound M a.call b.call m n).row2 (errorBound M a.call b.call m n).col1
          (errorBound M a.call b.call m n).col2 (fun i j => R.1.o_hi (place false R.2 i j 0))
          (errorBound M sa sb m n).row1 (errorBound M sa sb m n).row2 (errorBound M sa sb m n).col1
          (errorBound M sa sb m n).col2 i j
        (s.hi = readEntry k C.1.o_hi C.2 i j ∧ s.lo = readEntry k C.1.o_lo C.2 i j ∧ (PairOf.mk s.hi s.lo).Low u) ∧
        NonNegOrInf s.rad ∧ (∀ t, (A i t).rad.IsFin ∧ (B j t).rad.IsFin) ∧ s.Encloses (∑ t, X i t * Y j t) := by
      intro i j
      cases k
      · exact ball_product_sharp.contract_low M (ka := .real) (kb := .real) lX (fun i t => (wa i t).1) lY
          (fun j t => (wb j t).1) mid second i j
      · exact ball_product_sharp.contract_low M (ka := .complex) (kb := .complex) lX (fun i t => (wa i t).1) lY
          (fun j t => (wb j t).1) mid second i j
    refine ⟨fun i j => ?_, fun _ i j t => (entry i j).2.2.1 t⟩
    obtain ⟨⟨eh, -, low⟩, -, rads, enc⟩ := entry i j
    exact ⟨low, eh ▸ hfin i j, fun t => ⟨wa i t, wb j t⟩, fun _ => rads, enc⟩
  · rw [if_neg sharp] at h
    obtain rfl := Prog.mem_pure.1 h
    simp only [decide_eq_false_iff_not, not_or] at no_report
    obtain ⟨na, nb, nc⟩ := no_report
    obtain ⟨left, right, mid, norm_a, norm_b, hfin, wa, wb⟩ := middle na nb nc
    have entry : ∀ (i : Fin m) (j : Fin n),
        let s := ball_product M (fun i j => readEntry k C.1.o_hi C.2 i j) (fun i j => readEntry k C.1.o_lo C.2 i j)
          (errorBound M a.call b.call m n).row1 (errorBound M a.call b.call m n).row2 (fun i => a.radNorms i)
          (errorBound M a.call b.call m n).col1 (errorBound M a.call b.call m n).col2 (fun j => b.radNorms j) i j
        (s.hi = readEntry k C.1.o_hi C.2 i j ∧ s.lo = readEntry k C.1.o_lo C.2 i j ∧ (PairOf.mk s.hi s.lo).Low u) ∧
        NonNegOrInf s.rad ∧ (s.rad.IsFin → ∀ t, (A i t).rad.IsFin ∧ (B j t).rad.IsFin) ∧
        s.Encloses (∑ t, X i t * Y j t) := by
      intro i j
      cases k
      · exact ball_product.contract_low M (ka := .real) (kb := .real) left right mid norm_a norm_b i j
      · exact ball_product.contract_low M (ka := .complex) (kb := .complex) left right mid norm_a norm_b i j
    refine ⟨fun i j => ?_, fun s => absurd s sharp⟩
    obtain ⟨⟨eh, -, low⟩, -, rads, enc⟩ := entry i j
    exact ⟨low, eh ▸ hfin i j, fun t => ⟨wa i t, wb j t⟩, rads, enc⟩

private lemma block_of' {r n i : ℕ} (hr : 0 < r) (hi : i < n) :
    i / r < blockCount r n ∧ i % r < min r (n - i / r * r) := by
  have e : i / r * r + i % r = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i r
  constructor
  · unfold blockCount
    refine (Nat.le_div_iff_mul_le hr).2 ?_
    rw [Nat.succ_mul]
    omega
  · exact lt_min (Nat.mod_lt _ hr) (by omega)

private lemma tiles_low (M : ArithModel) (S : Backend) (fits : BackendFits S) (r : ℕ) (hr : 0 < r) {k : Kind}
    {m n L : ℕ} (len : 0 < L) {A : BallMat k m L} {B : BallMat k n L} {out : BallMat k m n × Bool}
    (h : out ∈ tiles M S r hr A B) (no_report : out.2 = false) {X : Matrix (Fin m) (Fin L) ℂ}
    {Y : Matrix (Fin n) (Fin L) ℂ} (hX : LowOnFinite A X) (hY : LowOnFinite B Y) : Concluded A B out.1 X Y := by
  unfold tiles at h
  obtain ⟨T, hT, h⟩ := Prog.mem_bind.1 h
  obtain rfl := Prog.mem_pure.1 h
  have marks := of_decide_eq_false no_report
  intro i j
  have at_ : ∀ {r' n' : ℕ} (i' : Fin n') (hr' : 0 < r'),
      blockAt r' n' (i'.1 / r') ⟨i'.1 % r', (block_of' hr' i'.2).2⟩ = i' := fun i' _ => by
    refine Fin.ext ?_
    show i'.1 / _ * _ + i'.1 % _ = i'.1
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have tile : ∀ (i' : Fin m) (j' : Fin n),
      ∃ a b, a ∈ IntegerOperand M (S.plan (complexKind k)) S.bits (fun t => A (blockAt r m (i'.1 / r) t)) ∧
        b ∈ IntegerOperand M (S.plan (complexKind k)) S.bits (fun t => B (blockAt r n (j'.1 / r) t)) ∧
        T ⟨i' / r, (block_of' hr i'.2).1⟩ ⟨j' / r, (block_of' hr j'.2).1⟩ ∈ arith.MatrixCallsLong.product M S a b ∧
        (T ⟨i' / r, (block_of' hr i'.2).1⟩ ⟨j' / r, (block_of' hr j'.2).1⟩).2 = false := by
    intro i' j'
    have run := hT ⟨i' / r, (block_of' hr i'.2).1⟩ ⟨j' / r, (block_of' hr j'.2).1⟩
    obtain ⟨a, ha, run⟩ := Prog.mem_bind.1 run
    obtain ⟨b, hb, run⟩ := Prog.mem_bind.1 run
    refine ⟨a, b, ha, hb, run, ?_⟩
    cases e : (T ⟨i' / r, (block_of' hr i'.2).1⟩ ⟨j' / r, (block_of' hr j'.2).1⟩).2 with
    | false => rfl
    | true => exact absurd ⟨_, _, e⟩ marks
  have finA : ∀ i' t, (A i' t).hi.IsFin := by
    intro i' t
    obtain ⟨a, b, ha, hb, run, nf⟩ := tile i' j
    have f := (product_finite M S fits ha hb run nf).1 ⟨i'.1 % r, (block_of' hr i'.2).2⟩ t
    rwa [at_ i' hr] at f
  have finB : ∀ j' t, (B j' t).hi.IsFin := by
    intro j' t
    obtain ⟨a, b, ha, hb, run, nf⟩ := tile i j'
    have f := (product_finite M S fits ha hb run nf).2 ⟨j'.1 % r, (block_of' hr j'.2).2⟩ t
    rwa [at_ j' hr] at f
  obtain ⟨a, b, ha, hb, run, nf⟩ := tile i j
  have c := (product.contract_low M S fits len ha hb run nf
    (X := fun t => X (blockAt r m (i.1 / r) t)) (Y := fun t => Y (blockAt r n (j.1 / r) t))
    (LowOnFinite.of_low fun t s => hX finA _ s) (LowOnFinite.of_low fun t s => hY finB _ s)).1
    ⟨i.1 % r, (block_of' hr i.2).2⟩ ⟨j.1 % r, (block_of' hr j.2).2⟩
  dsimp only at c
  rw [at_ i hr, at_ j hr] at c
  exact c

private lemma sameKind_low (M : ArithModel) (S : Backend) (fits : BackendFits S) {k : Kind} {m n L : ℕ}
    {A : BallMat k m L} {B : BallMat k n L} {out : BallMat k m n × Bool} (h : out ∈ sameKind M S A B)
    (no_report : out.2 = false) {X : Matrix (Fin m) (Fin L) ℂ} {Y : Matrix (Fin n) (Fin L) ℂ}
    (hX : LowOnFinite A X) (hY : LowOnFinite B Y) : Concluded A B out.1 X Y := by
  unfold sameKind at h
  split_ifs at h with big zero
  · obtain ⟨_, len, h⟩ := Prog.mem_bind.1 h
    exact tiles_low M S fits _ _ len h no_report hX hY
  · obtain rfl := Prog.mem_pure.1 h
    exact zeros_concluded zero A B X Y
  · obtain ⟨a, ha, h⟩ := Prog.mem_bind.1 h
    obtain ⟨b, hb, h⟩ := Prog.mem_bind.1 h
    exact (product.contract_low M S fits (Nat.pos_of_ne_zero zero) ha hb h no_report hX hY).1

private lemma splitProduct_low (M : ArithModel) (S : Backend) (fits : BackendFits S) {m n L : ℕ} (len : 0 < L)
    {A : BallMat .real m L} {B : BallMat .complex n L} {out : BallMat .complex m n × Bool}
    (h : out ∈ splitProduct M S A B) (no_report : out.2 = false) {X : Matrix (Fin m) (Fin L) ℂ}
    {Y : Matrix (Fin n) (Fin L) ℂ} (hX : LowOnFinite A X) (hY : LowOnFinite B Y) : Concluded A B out.1 X Y := by
  unfold splitProduct at h
  obtain ⟨a, ha, h⟩ := Prog.mem_bind.1 h
  obtain ⟨b, hb, h⟩ := Prog.mem_bind.1 h
  obtain ⟨Q, hQ, h⟩ := Prog.mem_bind.1 h
  obtain rfl := Prog.mem_pure.1 h
  let Y' : Matrix (Fin (n * 2)) (Fin L) ℂ := fun p t =>
    if (finProdFinEquiv.symm p).2 = 0 then ((Y (finProdFinEquiv.symm p).1 t).re : ℂ)
    else ((Y (finProdFinEquiv.symm p).1 t).im : ℂ)
  have row1 : ∀ (j : Fin n) t, splitRows B (finProdFinEquiv (j, 0)) t = ball_re_C (B j t) := fun j t => by
    unfold splitRows
    rw [Equiv.symm_apply_apply]
    exact if_pos rfl
  have row2 : ∀ (j : Fin n) t, splitRows B (finProdFinEquiv (j, 1)) t = ball_im (B j t) := fun j t => by
    unfold splitRows
    rw [Equiv.symm_apply_apply]
    exact if_neg (show ¬(1 : Fin 2) = 0 by decide)
  have w1 : ∀ (j : Fin n) t, ball_re_C (B j t) =
      (⟨ComplexBall.hi (B j t), ComplexBall.lo (B j t), ComplexBall.rad (B j t)⟩ : RealBall) :=
    fun j t => (ball_re_C.contract (B j t)).1
  have w2 : ∀ (j : Fin n) t, ball_im (B j t) =
      (⟨ComplexBall.ihi (B j t), ComplexBall.ilo (B j t), ComplexBall.rad (B j t)⟩ : RealBall) :=
    fun j t => (ball_im.contract (B j t)).1
  have hY' : LowOnFinite (splitRows B) Y' := by
    intro fin p t
    have f1 : (ComplexBall.hi (B (finProdFinEquiv.symm p).1 t)).IsFin := by
      have f := fin (finProdFinEquiv ((finProdFinEquiv.symm p).1, 0)) t
      rw [row1, w1] at f
      exact f
    have f2 : (ComplexBall.ihi (B (finProdFinEquiv.symm p).1 t)).IsFin := by
      have f := fin (finProdFinEquiv ((finProdFinEquiv.symm p).1, 1)) t
      rw [row2, w2] at f
      exact f
    have lB : LowEnclosesMat B Y := hY fun j s => by
      have g1 := fin (finProdFinEquiv (j, 0)) s
      have g2 := fin (finProdFinEquiv (j, 1)) s
      rw [row1, w1] at g1
      rw [row2, w2] at g2
      exact ⟨g1, g2⟩
    have e := lB (finProdFinEquiv.symm p).1 t
    by_cases c : (finProdFinEquiv.symm p).2 = 0
    · have h1 : splitRows B p t = (show BallOf .real from ball_re_C (B (finProdFinEquiv.symm p).1 t)) := if_pos c
      have h2 : Y' p t = ((Y (finProdFinEquiv.symm p).1 t).re : ℂ) := if_pos c
      rw [h1, h2]
      exact LowEncloses.re e f2
    · have h1 : splitRows B p t = (show BallOf .real from ball_im (B (finProdFinEquiv.symm p).1 t)) := if_neg c
      have h2 : Y' p t = ((Y (finProdFinEquiv.symm p).1 t).im : ℂ) := if_neg c
      rw [h1, h2]
      exact LowEncloses.im e f1
  have fits' : BackendFits { S with sharp := true } := ⟨fits.bits_range, fits.plan, fits.plan40⟩
  have c := product.contract_low M { S with sharp := true } fits' (k := .real) len ha hb hQ no_report hX hY'
  intro i j
  have q1 := c.1 i (finProdFinEquiv (j, 0))
  have q2 := c.1 i (finProdFinEquiv (j, 1))
  have r1 := c.2 rfl i (finProdFinEquiv (j, 0))
  have lA : LowEnclosesMat A X := hX fun i' t => ((c.1 i' (finProdFinEquiv (j, 0))).words t).1.1
  have y1 : ∀ t, Y' (finProdFinEquiv (j, 0)) t = ((Y j t).re : ℂ) := fun t => by
    dsimp only [Y']
    rw [Equiv.symm_apply_apply]
    exact if_pos rfl
  have y2 : ∀ t, Y' (finProdFinEquiv (j, 1)) t = ((Y j t).im : ℂ) := fun t => by
    dsimp only [Y']
    rw [Equiv.symm_apply_apply]
    exact if_neg (show ¬(1 : Fin 2) = 0 by decide)
  have sum1 : (∑ t, X i t * Y' (finProdFinEquiv (j, 0)) t).re = (∑ t, X i t * Y j t).re := by
    rw [Complex.re_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have im : (X i t).im = 0 := (lA i t).2 rfl
    rw [y1 t, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, im]
    ring
  have sum2 : (∑ t, X i t * Y' (finProdFinEquiv (j, 1)) t).re = (∑ t, X i t * Y j t).im := by
    rw [Complex.re_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have im : (X i t).im = 0 := (lA i t).2 rfl
    rw [y2 t, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, im]
    ring
  have enc1 := q1.encloses.1
  have enc2 := q2.encloses.1
  rw [sum1] at enc1
  rw [sum2] at enc2
  have step := joinRad.contract M enc1 enc2 q1.low q2.low (fun _ => q1.high) (fun _ => q2.high)
  refine ⟨⟨q1.low, q2.low⟩, ⟨q1.high, q2.high⟩, fun t => ?_, fun _ t => ?_, step.1⟩
  · have a1 := q1.words t
    have a2 := q2.words t
    rw [row1 j t, w1 j t] at a1
    rw [row2 j t, w2 j t] at a2
    exact ⟨a1.1, ⟨a1.2.1, a2.2.1⟩, ⟨a1.2.2, a2.2.2⟩⟩
  · have a1 := r1 t
    rw [row1 j t, w1 j t] at a1
    exact a1

/-- **The long way of `product_nt`, factors in the weaker sense.** As `longWay.contract`. -/
theorem longWay.contract_low (M : ArithModel) (S : Backend) (fits : BackendFits S) (k₁ k₂ : Kind) {m n L : ℕ}
    {A : BallMat k₁ m L} {B : BallMat k₂ n L} {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ longWay M S k₁ k₂ A B) (no_report : out.2 = false) {X : Matrix (Fin m) (Fin L) ℂ}
    {Y : Matrix (Fin n) (Fin L) ℂ} (hX : LowOnFinite A X) (hY : LowOnFinite B Y) : Concluded A B out.1 X Y := by
  cases k₁ <;> cases k₂
  · exact sameKind_low M S fits (k := .real) h no_report hX hY
  · change out ∈ (if L = 0 then pure (zeros .complex m n, false) else splitProduct M S A B) at h
    split_ifs at h with zero
    · obtain rfl := Prog.mem_pure.1 h
      exact zeros_concluded zero A B X Y
    · exact splitProduct_low M S fits (Nat.pos_of_ne_zero zero) h no_report hX hY
  · change out ∈ (if L = 0 then pure (zeros .complex m n, false) else
      splitProduct M S B A >>= fun R => pure ((fun i j => R.1 j i), R.2)) at h
    split_ifs at h with zero
    · obtain rfl := Prog.mem_pure.1 h
      exact zeros_concluded zero A B X Y
    · obtain ⟨R, hR, h⟩ := Prog.mem_bind.1 h
      obtain rfl := Prog.mem_pure.1 h
      have c := splitProduct_low M S fits (Nat.pos_of_ne_zero zero) hR no_report hY hX
      exact fun i j => Entry.swap (c j i)
  · exact sameKind_low M S fits (k := .complex) h no_report hX hY

/-! ## `mm`, all sizes -/

/-- **`mm`, factors in the weaker sense.** `n <= 2000000` is needed only where the short way is taken. The result
encloses the product in the full sense; where a radius is finite, the low words are at most `u |h|`, the high words are
finite, and so are the high words and radii of the row of `A` and of the column of `B`. -/
theorem mm.contract_low (M : ArithModel) (S : Backend) (fits : BackendFits S) (dispatch : Bool) (smw : ℕ)
    {k₁ k₂ : Kind} {m K n : ℕ} (A : BallMat k₁ m K) (B : BallMat k₂ K n)
    {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ arith.MatrixCalls.mm M dispatch smw (longWay M S k₁ k₂ A (fun i j => B j i)) A B)
    (no_report : out.2 = false) (size : mm_short k₁ k₂ dispatch smw m K n → n ≤ 2000000)
    {X : Matrix (Fin m) (Fin K) ℂ} {Y : Matrix (Fin K) (Fin n) ℂ} (hX : LowEnclosesMat A X)
    (hY : LowEnclosesMat B Y) :
    EnclosesMat out.1 (X * Y) ∧
    ∀ i j, (out.1 i j).rad.IsFin → (PairOf.mk (out.1 i j).hi (out.1 i j).lo).Low u ∧ (out.1 i j).hi.IsFin ∧
      (∀ s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧ ∀ s, (B s j).hi.IsFin ∧ (B s j).rad.IsFin := by
  classical
  unfold arith.MatrixCalls.mm at h
  split_ifs at h with short
  · have small := size short
    have c := short_product.run M A B (flat A) K 1 false _ (fun i s => i.1 * K + s.1)
      (fun i s => place_lt s.2 i.2) (fun i s => by push_cast; ring) (fun i s => flat_at A i s) h X Y hX hY
      (fun big => absurd big (not_lt.2 small))
    have e : (Matrix.of fun i s => if false = true then star (X i s) else X i s) = X := by
      ext i s; simp
    rw [e] at c
    refine ⟨c.1, fun i j fr => ?_⟩
    obtain ⟨low, hi, fa, fb⟩ := c.2 i j fr
    exact ⟨low, hi small, fa, fb small⟩
  · have c := longWay.contract_low M S fits k₁ k₂ h no_report (X := X) (Y := Yᵀ) (LowOnFinite.of_low hX)
      (LowOnFinite.of_low fun j s => hY s j)
    refine ⟨?_, fun i j fr => ?_⟩
    · have e := c.encloses
      rwa [Matrix.transpose_transpose] at e
    · have en := c i j
      refine ⟨en.low, en.high, fun s => ⟨(en.words s).1.1, (en.radii fr s).1⟩,
        fun s => ⟨(en.words s).2.1, (en.radii fr s).2⟩⟩

/-! ## The words of the result on the short way, full inputs -/

/-- **`mm`, the short way: the words.** Factors that enclose some matrices: where a radius is finite the low words are
at most `u |h|`, and for `n <= 2000000` the high words are finite. -/
theorem mm.short_words (M : ArithModel) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m K n : ℕ}
    (long : Prog (BallMat (Kind.join k₁ k₂) m n × Bool)) (A : BallMat k₁ m K) (B : BallMat k₂ K n)
    (short : mm_short k₁ k₂ dispatch smw m K n) {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ arith.MatrixCalls.mm M dispatch smw long A B) {X : Matrix (Fin m) (Fin K) ℂ}
    {Y : Matrix (Fin K) (Fin n) ℂ} (hX : EnclosesMat A X) (hY : EnclosesMat B Y) (i : Fin m) (j : Fin n)
    (fin : (out.1 i j).rad.IsFin) :
    (PairOf.mk (out.1 i j).hi (out.1 i j).lo).Low u ∧ (n ≤ 2000000 → (out.1 i j).hi.IsFin) := by
  classical
  unfold arith.MatrixCalls.mm at h
  rw [if_pos short] at h
  have c := short_product.run M A B (flat A) K 1 false _ (fun i s => i.1 * K + s.1)
    (fun i s => place_lt s.2 i.2) (fun i s => by push_cast; ring) (fun i s => flat_at A i s) h X Y
    (fun i s => LowEncloses.of_encloses (hX i s)) (fun s j => LowEncloses.of_encloses (hY s j)) (fun _ => ⟨hX, hY⟩)
  obtain ⟨low, hi, -, -⟩ := c.2 i j fin
  exact ⟨low, hi⟩

/-- **`hm`, the short way: the words.** As `mm.short_words`. -/
theorem hm.short_words (M : ArithModel) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m K n : ℕ}
    (long : Prog (BallMat (Kind.join k₁ k₂) m n × Bool)) (A : BallMat k₁ K m) (B : BallMat k₂ K n)
    (short : hm_short dispatch smw K m n) {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ arith.MatrixCalls.hm M dispatch smw long A B) {X : Matrix (Fin K) (Fin m) ℂ}
    {Y : Matrix (Fin K) (Fin n) ℂ} (hX : EnclosesMat A X) (hY : EnclosesMat B Y) (i : Fin m) (j : Fin n)
    (fin : (out.1 i j).rad.IsFin) :
    (PairOf.mk (out.1 i j).hi (out.1 i j).lo).Low u ∧ (n ≤ 2000000 → (out.1 i j).hi.IsFin) := by
  classical
  unfold arith.MatrixCalls.hm at h
  rw [if_pos short] at h
  have c := short_product.run M (fun i s => A s i) B (flat A) 1 m true _ (fun i s => s.1 * m + i.1)
    (fun i s => by rw [Nat.mul_comm m K]; exact place_lt i.2 s.2) (fun i s => by push_cast; ring)
    (fun i s => flat_at A s i) h (Matrix.transpose X) Y
    (fun i s => LowEncloses.of_encloses (hX s i)) (fun s j => LowEncloses.of_encloses (hY s j))
    (fun _ => ⟨fun i s => hX s i, hY⟩)
  obtain ⟨low, hi, -, -⟩ := c.2 i j fin
  exact ⟨low, hi⟩

/-! ## A finite radius of `scale`, `add_into` -/

private lemma negB_rad : {k : Kind} → (a : BallOf k) → (negB a).rad = a.rad
  | .real, a => (ball_neg_R.contract a).1.2.2
  | .complex, a => by
    have key : ∀ c : ComplexBall, (ball_neg_C c).rad = c.rad := fun c => by rw [ball_neg_C_def]
    exact key a

private lemma mulReal_fin (M : ArithModel) (swap : Bool) (c : RealBall) : {k : Kind} → (a : BallOf k) →
    (mulReal M swap a c).rad.IsFin → a.rad.IsFin ∧ a.hi.IsFin
  | .real, a, f => by
    cases swap with
    | true =>
      obtain ⟨-, h2, -, h4⟩ := (ball_mul_RR.contract M c a).2.2.1 f
      exact ⟨h2, h4⟩
    | false =>
      obtain ⟨h1, -, h3, -⟩ := (ball_mul_RR.contract M a c).2.2.1 f
      exact ⟨h1, h3⟩
  | .complex, a, f => by
    obtain ⟨h1, -, h3, h4, -⟩ := (ball_mul_CR.contract M a c).2.2.1 f
    exact ⟨h1, h3, h4⟩

/-- **`scale`, the radius.** For a factor other than 0 a finite radius of the result shows that the radius of `X` was
finite; for a factor other than 0, 1 and -1 also its high words. -/
theorem scale.contract_radius (M : ArithModel) {k : Kind} {m n : ℕ} (f : ℚ) (A : BallMat k m n)
    {out : BallMat k m n} (h : out ∈ arith.MatrixCalls.scale M f A) (f0 : f ≠ 0) (i : Fin m) (j : Fin n)
    (fin : (out i j).rad.IsFin) : (A i j).rad.IsFin ∧ (f ≠ 1 → f ≠ -1 → (A i j).hi.IsFin) := by
  unfold arith.MatrixCalls.scale at h
  rw [if_neg f0] at h
  split_ifs at h with h1 h2
  · obtain rfl := Prog.mem_pure.1 h
    exact ⟨fin, fun c => absurd h1 c⟩
  · obtain rfl := Prog.mem_pure.1 h
    exact ⟨(negB_rad (A i j)) ▸ fin, fun _ c => absurd h2 c⟩
  · obtain ⟨c, -, h⟩ := Prog.mem_bind.1 h
    obtain ⟨swap, e⟩ := Prog.mem_any.1 h i j
    rw [e] at fin
    have r := mulReal_fin M swap c (A i j) fin
    exact ⟨r.1, fun _ _ => r.2⟩

private lemma timesI_rad : {k : Kind} → (a : BallOf k) → (timesI a).rad = a.rad
  | .real, a => by rw [show timesI (k := .real) a = ball_times_i_R a from rfl, (ball_times_i_R.contract a).1]; rfl
  | .complex, a => by
    rw [show timesI (k := .complex) a = ball_times_i_C a from rfl, (ball_times_i_C.contract a).1]; rfl

private lemma mulConst_fin (M : ArithModel) (swap : Bool) (c : ComplexBall) : {k : Kind} → (a : BallOf k) →
    (mulConst M swap c a).rad.IsFin → a.rad.IsFin ∧ a.hi.IsFin
  | .real, a, f => by
    obtain ⟨-, h2, -, -, h5⟩ := (ball_mul_CR.contract M c a).2.2.1 f
    exact ⟨h2, h5⟩
  | .complex, a, f => by
    cases swap with
    | true =>
      obtain ⟨-, h2, -, -, h5, h6⟩ := (ball_mul_CC.contract M c a).2.2.1 f
      exact ⟨h2, h5, h6⟩
    | false =>
      obtain ⟨h1, -, h3, h4, -, -⟩ := (ball_mul_CC.contract M a c).2.2.1 f
      exact ⟨h1, h3, h4⟩

/-- **`scale` for a complex factor, the radius.** For a factor other than 0 a finite radius of the result shows that
the radius of `X` was finite; for a factor other than 0, 1, -1, i and -i also its high words. -/
theorem scaleC.contract_radius (M : ArithModel) {k : Kind} {m n : ℕ} (re im : ℚ) (A : BallMat k m n)
    {out : BallMat .complex m n} (h : out ∈ arith.MatrixCalls.scaleC M re im A) (f0 : ¬(re = 0 ∧ im = 0))
    (i : Fin m) (j : Fin n) (fin : (out i j).rad.IsFin) :
    (A i j).rad.IsFin ∧
      (¬(re = 0 ∧ (im = 1 ∨ im = -1)) → ¬(im = 0 ∧ (re = 1 ∨ re = -1)) → (A i j).hi.IsFin) := by
  unfold arith.MatrixCalls.scaleC at h
  rw [if_neg f0] at h
  split_ifs at h with h1 h2
  · obtain ⟨Y, hY, h⟩ := Prog.mem_bind.1 h
    obtain rfl := Prog.mem_pure.1 h
    have i0 : im ≠ 0 := fun e => f0 ⟨h1, e⟩
    have r : (Y i j).rad.IsFin := (timesI_rad (Y i j)) ▸ fin
    have s := scale.contract_radius M im A hY i0 i j r
    exact ⟨s.1, fun c _ => s.2 (fun e => c ⟨h1, Or.inl e⟩) (fun e => c ⟨h1, Or.inr e⟩)⟩
  · obtain ⟨Y, hY, h⟩ := Prog.mem_bind.1 h
    obtain rfl := Prog.mem_pure.1 h
    have r : (Y i j).rad.IsFin := (toC_rad (Y i j)) ▸ fin
    have s := scale.contract_radius M re A hY h1 i j r
    exact ⟨s.1, fun _ c => s.2 (fun e => c ⟨h2, Or.inl e⟩) (fun e => c ⟨h2, Or.inr e⟩)⟩
  · obtain ⟨c, -, h⟩ := Prog.mem_bind.1 h
    obtain ⟨swap, e⟩ := Prog.mem_any.1 h i j
    rw [e] at fin
    have r := mulConst_fin M swap c (A i j) fin
    exact ⟨r.1, fun _ _ => r.2⟩

/-- **`add_into`, the radius.** A finite radius at a listed place shows that the old radius there and that of `X` were
finite, and so were the high words of `X`. -/
theorem add_into.contract_radius (M : ArithModel) {k : Kind} {m n p q : ℕ} (T : BallMat .complex m n)
    (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) {out : BallMat .complex m n × Bool}
    (h : out ∈ arith.MatrixCalls.add_into M T a b X) (no_report : out.2 = false) (inj_a : Function.Injective a)
    (inj_b : Function.Injective b) (i : Fin p) (j : Fin q) (fin : (out.1 (a i) (b j)).rad.IsFin) :
    (T (a i) (b j)).rad.IsFin ∧ (X i j).rad.IsFin ∧ (X i j).hi.IsFin := by
  unfold arith.MatrixCalls.add_into at h
  rw [if_pos ⟨inj_a, inj_b⟩] at h
  obtain ⟨-, -, on⟩ := Prog.mem_any.1 h
  obtain ⟨swap, e⟩ := on i j
  change ComplexBall.rad _ |>.IsFin at fin
  rw [e] at fin
  have key : ∀ (K : Kind) (x : BallOf K) (t : ComplexBall), (addBall M swap t x).rad.IsFin →
      t.rad.IsFin ∧ x.rad.IsFin ∧ x.hi.IsFin := by
    intro K x t f
    cases K with
    | real =>
      obtain ⟨h1, h2, -, h4⟩ := (ball_add_CR.contract M t x).2.2.1 f
      exact ⟨h1, h2, h4⟩
    | complex =>
      cases swap with
      | true =>
        obtain ⟨h1, h2, h3, h4, -, -⟩ := (ball_add_CC.contract M x t).2.2.1 f
        exact ⟨h2, h1, h3, h4⟩
      | false =>
        obtain ⟨h1, h2, -, -, h5, h6⟩ := (ball_add_CC.contract M t x).2.2.1 f
        exact ⟨h1, h2, h5, h6⟩
  exact key k (X i j) _ fin

theorem add_into_real.contract_radius (M : ArithModel) {m n p q : ℕ} (T : BallMat .real m n) (a : Fin p → Fin m)
    (b : Fin q → Fin n) (X : BallMat .real p q) {out : BallMat .real m n × Bool}
    (h : out ∈ arith.MatrixCalls.add_into_real M T a b X) (no_report : out.2 = false)
    (inj_a : Function.Injective a) (inj_b : Function.Injective b) (i : Fin p) (j : Fin q)
    (fin : (out.1 (a i) (b j)).rad.IsFin) :
    (T (a i) (b j)).rad.IsFin ∧ (X i j).rad.IsFin ∧ (X i j).hi.IsFin := by
  unfold arith.MatrixCalls.add_into_real at h
  rw [if_pos ⟨inj_a, inj_b⟩] at h
  obtain ⟨-, -, on⟩ := Prog.mem_any.1 h
  obtain ⟨swap, e⟩ := on i j
  rw [e] at fin
  cases swap with
  | true =>
    obtain ⟨h1, h2, h3, -⟩ := (ball_add_RR.contract M (X i j) (T (a i) (b j))).2.2.1 fin
    exact ⟨h2, h1, h3⟩
  | false =>
    obtain ⟨h1, h2, -, h4⟩ := (ball_add_RR.contract M (T (a i) (b j)) (X i j)).2.2.1 fin
    exact ⟨h1, h2, h4⟩

/-! ## `accumulate`, place by place -/

private lemma zero_of {x : Float64Val} (fin : x.IsFin) (val : x.val = 0) : x = float64Zero :=
  eq_of_isFin_val fin isFin_float64Zero (by rw [val, val_float64Zero])

/-- What `accumulate_kernel` leaves at the place of entry `(i, j)`: the old ball if the entry of `b` is stored as 0,
and else the ball sum of the old ball and the entry times the factor. Whatever the order of the threads. -/
theorem kernel_places (M : ArithModel) (keepLow : Bool) (A : AccumulateCall) {blocks : ℕ}
    {before after : Memory} (result : after ∈ accumulate_kernel M keepLow A blocks before)
    (grid : A.mq * A.nq ≤ 128 * blocks) {nrows : ℤ}
    (rows_range : ∀ i < A.mq, 0 ≤ A.row i ∧ A.row i < nrows) (cols_range : ∀ j < A.nq, 0 ≤ A.col j ∧ A.col j < A.ld)
    (rows_different : ∀ i < A.mq, ∀ i' < A.mq, A.row i = A.row i' → i = i')
    (cols_different : ∀ j < A.nq, ∀ j' < A.nq, A.col j = A.col j' → j = j')
    (apart : A.target.Apart true (nrows * A.ld))
    (input : ∀ i < A.mq, ∀ j < A.nq, ∀ a ∈ A.b.addresses A.cb (i * A.s0 + j * A.s1),
      A.target.Avoids true (nrows * A.ld) a) :
    ∀ i < A.mq, ∀ j < A.nq,
      (mag_C M (A.load before i j) = float64Zero ∧ (A.load before i j).rad = float64Zero →
        load_cball after A.target.toRead (A.place i j) = load_cball before A.target.toRead (A.place i j)) ∧
      (¬(mag_C M (A.load before i j) = float64Zero ∧ (A.load before i j).rad = float64Zero) →
        load_cball after A.target.toRead (A.place i j) =
          ball_add_CC M (load_cball before A.target.toRead (A.place i j)) (A.scale M keepLow (A.load before i j))) := by
  classical
  rw [accumulate_kernel_def] at result
  have node : ∀ {q : ℕ}, q < A.mq * A.nq → q / A.nq < A.mq ∧ q % A.nq < A.nq := by
    intro q hq
    have h2 : 0 < A.nq := Nat.pos_of_ne_zero fun h => by simp [h] at hq
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ h2⟩
  have place_range : ∀ i < A.mq, ∀ j < A.nq, 0 ≤ A.place i j ∧ A.place i j < nrows * A.ld := by
    intro i hi j hj
    obtain ⟨r0, r1⟩ := rows_range i hi
    obtain ⟨c0, c1⟩ := cols_range j hj
    have h1 := mul_nonneg r0 (c0.trans c1.le)
    have h2 := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.2 r1) (c0.trans c1.le)
    unfold AccumulateCall.place
    constructor
    · linarith
    · linarith
  have place_inj : ∀ i < A.mq, ∀ j < A.nq, ∀ i' < A.mq, ∀ j' < A.nq, A.place i j = A.place i' j' → i = i' ∧ j = j' := by
    intro i hi j hj i' hi' j' hj' h
    obtain ⟨c0, c1⟩ := cols_range j hj
    obtain ⟨d0, d1⟩ := cols_range j' hj'
    have e1 := congrArg (· / A.ld) h
    have e2 := congrArg (· % A.ld) h
    have l0 : A.ld ≠ 0 := by omega
    simp only [AccumulateCall.place, add_comm _ (A.col _), Int.add_mul_ediv_right _ _ l0, Int.add_mul_emod_self_right,
      Int.ediv_eq_zero_of_lt c0 c1, Int.ediv_eq_zero_of_lt d0 d1, Int.emod_eq_of_lt c0 c1, Int.emod_eq_of_lt d0 d1,
      zero_add] at e1 e2
    exact ⟨rows_different i hi i' hi' e1, cols_different j hj j' hj' e2⟩
  let new := fun (m : Memory) (i j : ℕ) =>
    ball_add_CC M (load_cball m A.target.toRead (A.place i j)) (A.scale M keepLow (A.load m i j))
  let skip := fun (m : Memory) (i j : ℕ) => mag_C M (A.load m i j) = float64Zero ∧ (A.load m i j).rad = float64Zero
  let num := fun t : Fin blocks × Fin 128 => t.1.val * 128 + t.2.val
  let items : Fin blocks × Fin 128 → Memory → List (ℤ × ComplexBall) := fun t m =>
    if A.mq * A.nq ≤ num t then [] else if skip m (num t / A.nq) (num t % A.nq) then [] else
      [(A.place (num t / A.nq) (num t % A.nq), new m (num t / A.nq) (num t % A.nq))]
  let place : Fin blocks × Fin 128 → Set ℤ := fun t =>
    {p | num t < A.mq * A.nq ∧ p = A.place (num t / A.nq) (num t % A.nq)}
  have mem : ∀ t m p, p ∈ items t m → num t < A.mq * A.nq ∧ ¬ skip m (num t / A.nq) (num t % A.nq) ∧
      p = (A.place (num t / A.nq) (num t % A.nq), new m (num t / A.nq) (num t % A.nq)) := by
    intro t m p hp
    simp only [items] at hp
    split_ifs at hp with h1 h2
    · simp at hp
    · simp at hp
    · exact ⟨not_le.1 h1, h2, List.mem_singleton.1 hp⟩
  have writes : ∀ t m, accumulate_thread M keepLow A (t.1 * 128 + t.2) m =
      (items t m).flatMap fun x => storeAs true A.target x.1 x.2 := by
    intro t m
    simp only [accumulate_thread, items, num, skip, new]
    split_ifs <;> simp [storeAs]
  have own : ∀ t m, ∀ p ∈ items t m, p.1 ∈ place t ∧ 0 ≤ p.1 ∧ p.1 < nrows * A.ld := by
    intro t m p hp
    obtain ⟨h1, -, rfl⟩ := mem t m p hp
    exact ⟨⟨h1, rfl⟩, place_range _ (node h1).1 _ (node h1).2⟩
  have num_inj : ∀ s t, num s = num t → s = t := by
    intro s t h
    obtain ⟨e1, e2⟩ := unique_div s.2.2 t.2.2 h
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  have different : ∀ s t p, p ∈ place s → p ∈ place t → s = t := by
    rintro s t p ⟨h1, h2⟩ ⟨h3, h4⟩
    obtain ⟨e1, e2⟩ := place_inj _ (node h1).1 _ (node h1).2 _ (node h3).1 _ (node h3).2 (h2.symm.trans h4)
    apply num_inj
    rw [← Nat.div_add_mod (num s) A.nq, ← Nat.div_add_mod (num t) A.nq, e1, e2]
  have once : ∀ t, ∀ p ∈ items t before, ∀ q ∈ items t before, p.1 = q.1 → p = q := by
    intro t p hp q hq _
    rw [(mem t _ p hp).2.2, (mem t _ q hq).2.2]
  have loadT : ∀ m i, load_as_complex true m A.target.toRead i = load_cball m A.target.toRead i := fun m i => by
    rw [(load_as_complex.contract _ _ _ _).1, if_pos rfl]
  have reads : ∀ t m, (∀ a, (∀ s, s ≠ t → ∀ i ∈ place s, 0 ≤ i → i < nrows * A.ld →
      a ∉ A.target.toRead.addresses true i) → m a = before a) → items t m = items t before := by
    intro t m hm
    by_cases h : A.mq * A.nq ≤ num t
    · simp only [items, if_pos h]
    obtain ⟨n1, n2⟩ := node (not_le.1 h)
    have e1 : A.load m (num t / A.nq) (num t % A.nq) = A.load before (num t / A.nq) (num t % A.nq) := by
      unfold AccumulateCall.load
      rw [load_congr fun a ha => hm a fun s _ i _ h0 h1 => input _ n1 _ n2 a ha i h0 h1]
    have e2 : load_cball m A.target.toRead (A.place (num t / A.nq) (num t % A.nq)) =
        load_cball before A.target.toRead (A.place (num t / A.nq) (num t % A.nq)) := by
      rw [← loadT, ← loadT]
      refine load_congr fun a ha => hm a fun s hs i hi h0 h1 hai => hs ?_
      obtain ⟨p0, p1⟩ := place_range _ n1 _ n2
      have := address_place apart h0 h1 p0 p1 hai ha
      exact different s t i hi ⟨not_le.1 h, this⟩
    simp only [items, skip, new, e1, e2]
  obtain ⟨r1, r2⟩ := run_separate apart writes own different once reads result
  intro i hi j hj
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · rw [← loadT, ← loadT]
    refine load_congr fun a ha => r2 a fun t p hp hap => ?_
    obtain ⟨h1, h2, h3⟩ := mem t _ p hp
    rw [h3] at hap
    obtain ⟨n1, n2⟩ := node h1
    obtain ⟨p0, p1⟩ := place_range i hi j hj
    obtain ⟨q0, q1⟩ := place_range _ n1 _ n2
    obtain ⟨e1, e2⟩ := place_inj i hi j hj _ n1 _ n2 (address_place apart p0 p1 q0 q1 ha hap)
    exact h2 (show skip before _ _ from e1 ▸ e2 ▸ hs)
  · have h1 : i * A.nq + j < A.mq * A.nq := place_lt hj hi
    obtain ⟨t, ht⟩ := thread_number (lt_of_lt_of_le h1 grid)
    have n0 : num t < A.mq * A.nq := by simp only [num, ht]; exact h1
    have n1 : num t / A.nq = i := by
      simp only [num, ht]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
    have n2 : num t % A.nq = j := by
      simp only [num, ht]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have : (A.place i j, new before i j) ∈ items t before := by
      have hs' : ¬ skip before i j := hs
      simp only [items, if_neg (not_le.2 n0), n1, n2, if_neg hs', List.mem_singleton]
    have := r1 t _ this
    simp only [storeAs, if_true] at this
    exact (store_ball_C.contract _ _ _).2 after this

private lemma scale_fin (M : ArithModel) (keepLow : Bool) (A : AccumulateCall) {φ : ℂ} (kind : A.KindFits φ)
    (x : ComplexBall) (r : (A.scale M keepLow x).rad.IsFin) (h1 : (A.scale M keepLow x).hi.IsFin)
    (h2 : (A.scale M keepLow x).ihi.IsFin) : x.rad.IsFin ∧ x.hi.IsFin ∧ x.ihi.IsFin := by
  unfold AccumulateCall.scale at r h1 h2
  split_ifs at r h1 h2 with k0 k1 k3
  · obtain ⟨g1, -, g3, g4, -, -⟩ := (ball_mul_CC.contract M x A.f).2.2.1 r
    exact ⟨g1, g3, g4⟩
  · obtain ⟨g1, -, g3, g4, -⟩ := (ball_mul_CR.contract M x (ball_re_C A.f)).2.2.1 r
    exact ⟨g1, g3, g4⟩
  · have c := ball_scale2_C.contract M keepLow x (kind.2.1 k3).1
    exact ⟨c.2.2.1 r, (c.2.2.2.1 h1).1, (c.2.2.2.2 h2).1⟩
  · exact ⟨r, h1, h2⟩

/-- **`accumulate`, the run.** Mark off, lists without repeats, `f ≠ 0` and a non-empty block: there is a ball of the
factor such that every place of the block holds the old ball (if the entry of `X` is stored as exactly 0) or the ball
sum of the old ball and the entry times the factor; all other places are unchanged. -/
theorem accumulate.places (M : ArithModel) (keepLow : Bool) {k : Kind} {m n p q : ℕ} (T : BallMat .complex m n)
    (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ) {out : BallMat .complex m n × Bool}
    (h : out ∈ arith.MatrixCalls.accumulate M keepLow T a b X f) (f0 : ¬(f = 0 ∨ p * q = 0))
    (inj_a : Function.Injective a) (inj_b : Function.Injective b) :
    (∀ r c, (r ∉ Set.range a ∨ c ∉ Set.range b) → out.1 r c = T r c) ∧
    ∃ factor ∈ arith.balls.accumulate M f 0, ∀ i j,
      (mag_C M (toC (X i j)) = float64Zero ∧ (toC (X i j)).rad = float64Zero → out.1 (a i) (b j) = T (a i) (b j)) ∧
      (¬(mag_C M (toC (X i j)) = float64Zero ∧ (toC (X i j)).rad = float64Zero) →
        out.1 (a i) (b j) =
          ball_add_CC M (T (a i) (b j)) ((accCall k m n p q a b factor).scale M keepLow (toC (X i j)))) := by
  unfold arith.MatrixCalls.accumulate at h
  rw [if_neg f0, if_pos ⟨inj_a, inj_b⟩] at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨factor, hf, after, ha, rfl⟩ := h
  set A := accCall k m n p q a b factor with hA
  set before := twoBlocks true (isC k) (flat T) (flat X) (m * n) (p * q) with hbefore
  have rowA : ∀ (i : Fin p), A.row i = ((a i).1 : ℤ) := fun i => by
    show (if h : (i : ℕ) < p then ((a ⟨i, h⟩).1 : ℤ) else 0) = _
    rw [dif_pos i.2]
  have colA : ∀ (j : Fin q), A.col j = ((b j).1 : ℤ) := fun j => by
    show (if h : (j : ℕ) < q then ((b ⟨j, h⟩).1 : ℤ) else 0) = _
    rw [dif_pos j.2]
  have placeA : ∀ (i : Fin p) (j : Fin q), A.place i j = (((a i).1 * n + (b j).1 : ℕ) : ℤ) := fun i j => by
    rw [AccumulateCall.place, rowA, colA]
    show ((a i).1 : ℤ) * (n : ℤ) + _ = _
    push_cast; ring
  have mn : ∀ (r : Fin m) (c : Fin n), r.1 * n + c.1 < m * n := fun r c => place_lt c.2 r.2
  have target : ∀ (r : Fin m) (c : Fin n), load_cball before A.target.toRead ((r.1 * n + c.1 : ℕ) : ℤ) = T r c := by
    intro r c
    have h := load_block (k := .complex) (twoBlocks_left true (isC k) (flat T) (flat X) (m * n) (p * q)) (mn r c)
      (flat_at T r c)
    rw [(load_as_complex.contract _ _ _ _).1] at h
    exact h
  have rows_range : ∀ i < A.mq, 0 ≤ A.row i ∧ A.row i < (m : ℤ) := fun i (hi : i < p) => by
    rw [rowA ⟨i, hi⟩]
    have := (a ⟨i, hi⟩).2
    omega
  have cols_range : ∀ j < A.nq, 0 ≤ A.col j ∧ A.col j < A.ld := fun j (hj : j < q) => by
    rw [colA ⟨j, hj⟩]
    have := (b ⟨j, hj⟩).2
    show (0 : ℤ) ≤ _ ∧ _ < (n : ℤ)
    omega
  have rows_diff : ∀ i < A.mq, ∀ i' < A.mq, A.row i = A.row i' → i = i' := fun i (hi : i < p) i' (hi' : i' < p) e => by
    rw [rowA ⟨i, hi⟩, rowA ⟨i', hi'⟩] at e
    exact congrArg Fin.val (inj_a (Fin.ext (by exact_mod_cast e)))
  have cols_diff : ∀ j < A.nq, ∀ j' < A.nq, A.col j = A.col j' → j = j' := fun j (hj : j < q) j' (hj' : j' < q) e => by
    rw [colA ⟨j, hj⟩, colA ⟨j', hj'⟩] at e
    exact congrArg Fin.val (inj_b (Fin.ext (by exact_mod_cast e)))
  have size : (m : ℤ) * A.ld = ((m * n : ℕ) : ℤ) := by
    show (m : ℤ) * (n : ℤ) = _
    push_cast; ring
  have apart : A.target.Apart true ((m : ℤ) * A.ld) := by rw [size]; exact apart_outArr true 0 (m * n)
  have index : ∀ (i j : ℕ), (i : ℤ) * A.s0 + (j : ℤ) * A.s1 = ((i * q + j : ℕ) : ℤ) := fun i j => by
    show (i : ℤ) * (q : ℤ) + (j : ℤ) * 1 = _
    push_cast; ring
  have input : ∀ i < A.mq, ∀ j < A.nq, ∀ x ∈ A.b.addresses A.cb (i * A.s0 + j * A.s1),
      A.target.Avoids true ((m : ℤ) * A.ld) x := by
    intro i (hi : i < p) j (hj : j < q) x hx
    rw [index] at hx
    have := addresses_inArr (base := 5 * ((m * n : ℕ) : ℤ)) (n := p * q) (Int.natCast_nonneg _)
      (by exact_mod_cast place_lt hj hi) hx
    rw [size]
    exact avoids_outside (Or.inr (by omega))
  have grid : A.mq * A.nq ≤ 128 * ((p * q + 127) / 128) := by
    show p * q ≤ _
    omega
  have loaded : ∀ (i : Fin p) (j : Fin q), A.load before i j = toC (X i j) := by
    intro i j
    have c : A.conj_b = false := rfl
    unfold AccumulateCall.load
    simp only [c, Bool.and_false, Bool.false_eq_true, if_false]
    rw [index]
    exact load_block (twoBlocks_right true (isC k) (flat T) (flat X) (m * n) (p * q)) (place_lt j.2 i.2)
      (flat_at X i j)
  refine ⟨fun r c off => ?_, factor, hf, fun i j => ?_⟩
  · have same : ∀ x, (∀ i < A.mq, ∀ j < A.nq, x ∉ A.target.toRead.addresses true (A.place i j)) →
        after x = before x := by
      intro x hx
      have ha' := ha
      rw [accumulate_kernel_def] at ha'
      obtain ⟨found, -, h2⟩ := ha'
      rcases h2 x with ⟨t, mt⟩ | ⟨e, -⟩
      · exfalso
        unfold accumulate_thread at mt
        dsimp only at mt
        split_ifs at mt with c1 c2
        · simp at mt
        · simp at mt
        · have hq : 0 < A.nq := Nat.pos_of_ne_zero fun z => by
            apply c1; rw [z, Nat.mul_zero]; exact Nat.zero_le _
          have n1 : (t.1.1 * 128 + t.2.1) / A.nq < A.mq :=
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (not_le.1 c1) (Nat.mul_comm _ _))
          have n2 : (t.1.1 * 128 + t.2.1) % A.nq < A.nq := Nat.mod_lt _ hq
          have w : ∀ (i : ℤ) (z : ComplexBall) (y : ℤ × Float64Val), y ∈ store_ball_C A.target i z →
              y.1 ∈ A.target.toRead.addresses true i := by
            intro i z y hy
            have := storeAs_address (cx := true) (O := A.target) (p := i) (b := z) (w := y)
              (by simpa [storeAs] using hy)
            exact this
          exact hx _ n1 _ n2 (w _ _ _ mt)
      · exact e
    have hsame : ∀ x ∈ A.target.toRead.addresses true ((r.1 * n + c.1 : ℕ) : ℤ), after x = before x := by
      intro x hx
      refine same x fun i (hi : i < p) j (hj : j < q) hx' => ?_
      rw [placeA ⟨i, hi⟩ ⟨j, hj⟩] at hx'
      have eq := address_place (apart_outArr true 0 (m * n)) (Int.natCast_nonneg _) (by exact_mod_cast mn r c)
        (Int.natCast_nonneg _) (by exact_mod_cast mn (a ⟨i, hi⟩) (b ⟨j, hj⟩)) hx hx'
      have eq' : r.1 * n + c.1 = (a ⟨i, hi⟩).1 * n + (b ⟨j, hj⟩).1 := by exact_mod_cast eq
      obtain ⟨e1, e2⟩ := unique_div c.2 (b ⟨j, hj⟩).2 eq'
      exact off.elim (fun o => o ⟨⟨i, hi⟩, Fin.ext e1.symm⟩) fun o => o ⟨⟨j, hj⟩, Fin.ext e2.symm⟩
    have l := load_congr (cplx := true) hsame
    rw [(load_as_complex.contract _ _ _ _).1, (load_as_complex.contract _ _ _ _).1] at l
    simp only [if_true] at l
    exact l.trans (target r c)
  · have K := kernel_places M keepLow A ha grid (nrows := (m : ℤ)) rows_range cols_range rows_diff cols_diff apart
      input i.1 i.2 j.1 j.2
    rw [loaded, placeA, target] at K
    exact K

/-- The place `t'` is `t`, or a finite high word of `t'` shows that the old words of that part were finite. -/
def KeptC (t t' : ComplexBall) : Prop :=
  t' = t ∨ ((t'.hi.IsFin → t.hi.IsFin ∧ t.lo.IsFin) ∧ (t'.ihi.IsFin → t.ihi.IsFin ∧ t.ilo.IsFin))

private lemma add_kept (M : ArithModel) (t s : ComplexBall) : KeptC t (ball_add_CC M t s) := by
  refine Or.inr ⟨fun f => ?_, fun f => ?_⟩
  · have out : pair_sum M t.hi t.lo s.hi s.lo = ((ball_add_CC M t s).hi, (ball_add_CC M t s).lo) := by
      rw [ball_add_CC_def]
    have r := (pair_sum.contract M out).2.1 f
    exact ⟨r.1, r.2.1⟩
  · have out : pair_sum M t.ihi t.ilo s.ihi s.ilo = ((ball_add_CC M t s).ihi, (ball_add_CC M t s).ilo) := by
      rw [ball_add_CC_def]
    have r := (pair_sum.contract M out).2.1 f
    exact ⟨r.1, r.2.1⟩

/-- An entry that the kernel leaves out has the high words 0. -/
private lemma hi_zero_of_mag (M : ArithModel) : {k : Kind} → (x : BallOf k) → mag_C M (toC x) = float64Zero →
    x.hi = zeroNum k := by
  intro k x h
  have f : (mag_C M (toC x)).IsFin := by rw [h]; exact isFin_float64Zero
  obtain ⟨f1, f2, -, z⟩ := (mag_C.contract M (toC x)).2.1 f
  obtain ⟨z1, z2⟩ := z (by rw [h, val_float64Zero])
  cases k with
  | real =>
    rw [toC_real x] at f1 z1
    exact zero_of f1 z1
  | complex => exact Prod.ext (zero_of f1 z1) (zero_of f2 z2)

/-- **`accumulate`, place by place.** Mark off and lists without repeats. 1. Places outside of the lists are unchanged.
2. Every place is unchanged or a finite high word there shows that the old words were finite. 3. At a place of the lists
the result encloses `t + f x`, in the full sense if the old ball did, in the weaker sense if the old ball did; each
place by itself. And for `f ≠ 0`, where the entry of `X` is not stored as exactly 0 (high words 0, radius 0), in the
full sense also if the old ball did only in the weaker sense. 4. For `f ≠ 0` a finite new radius shows that the old radius and the radius and high words of the entry
of `X` were finite. -/
theorem accumulate.contract_place (M : ArithModel) (keepLow : Bool) {k : Kind} {m n p q : ℕ}
    (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ)
    {out : BallMat .complex m n × Bool} (h : out ∈ arith.MatrixCalls.accumulate M keepLow T a b X f)
    (no_report : out.2 = false) (inj_a : Function.Injective a) (inj_b : Function.Injective b) :
    (∀ r c, (r ∉ Set.range a ∨ c ∉ Set.range b) → out.1 r c = T r c) ∧
    (∀ r c, KeptC (T r c) (out.1 r c)) ∧
    (∀ i j (x : ℂ), (X i j).Encloses x →
      (∀ t, EnclosesC (T (a i) (b j)) t → EnclosesC (out.1 (a i) (b j)) (t + (f : ℂ) * x)) ∧
      (∀ t, EnclosesLow (T (a i) (b j)) t → EnclosesLow (out.1 (a i) (b j)) (t + (f : ℂ) * x))) ∧
    (f ≠ 0 → ∀ i j (x : ℂ), (X i j).Encloses x → ¬((X i j).hi = zeroNum k ∧ (X i j).rad = float64Zero) →
      ∀ t, EnclosesLow (T (a i) (b j)) t → EnclosesC (out.1 (a i) (b j)) (t + (f : ℂ) * x)) ∧
    (f ≠ 0 → ∀ i j, (out.1 (a i) (b j)).rad.IsFin →
      (T (a i) (b j)).rad.IsFin ∧ (X i j).rad.IsFin ∧ (X i j).hi.IsFin) := by
  by_cases f0 : f = 0 ∨ p * q = 0
  · have e : out.1 = T := by
      have h' := h
      unfold arith.MatrixCalls.accumulate at h'
      rw [if_pos f0] at h'
      obtain rfl := Prog.mem_pure.1 h'
      rfl
    have nothing : f ≠ 0 → Fin p → Fin q → False := fun nz i j => by
      rcases f0 with z | z
      · exact nz z
      · rcases Nat.mul_eq_zero.1 z with rfl | rfl
        · exact i.elim0
        · exact j.elim0
    refine ⟨fun r c _ => by rw [e], fun r c => Or.inl (by rw [e]), fun i j x _ => ?_,
      fun nz i j => (nothing nz i j).elim, fun nz i j _ => (nothing nz i j).elim⟩
    · have z : f = 0 := by
        rcases f0 with z | z
        · exact z
        · rcases Nat.mul_eq_zero.1 z with rfl | rfl
          · exact i.elim0
          · exact j.elim0
      rw [e, z]
      simp only [Rat.cast_zero, zero_mul, add_zero]
      exact ⟨fun _ h => h, fun _ h => h⟩
  obtain ⟨off, factor, hf, on⟩ := accumulate.places M keepLow T a b X f h f0 inj_a inj_b
  obtain ⟨fac, -, kind⟩ := arith.balls.accumulate.contract M f 0 hf
  have phi : (⟨(f : ℝ), ((0 : ℚ) : ℝ)⟩ : ℂ) = (f : ℂ) := Complex.ext (by simp) (by simp)
  rw [phi] at fac kind
  set A := accCall k m n p q a b factor with hA
  have kf : A.KindFits (f : ℂ) := kind A rfl rfl
  have full : ∀ i j (x : ℂ), (X i j).Encloses x →
      ¬(mag_C M (toC (X i j)) = float64Zero ∧ (toC (X i j)).rad = float64Zero) →
      ∀ t, EnclosesLow (T (a i) (b j)) t → EnclosesC (out.1 (a i) (b j)) (t + (f : ℂ) * x) := by
    intro i j x hx s t ht
    rw [(on i j).2 s]
    have sc := scale_encloses M keepLow kf fac (toC_encloses hx)
    exact (ball_add_CC.contract M _ _).1 _ _ ht (enclosesLow_of_encloses sc)
  refine ⟨off, fun r c => ?_, fun i j x hx => ?_,
    fun _ i j x hx nz => full i j x hx fun s => nz ⟨hi_zero_of_mag M _ s.1, (toC_rad (X i j)).symm.trans s.2⟩,
    fun nz i j fr => ?_⟩
  · by_cases hrc : r ∈ Set.range a ∧ c ∈ Set.range b
    · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := hrc
      by_cases s : mag_C M (toC (X i j)) = float64Zero ∧ (toC (X i j)).rad = float64Zero
      · exact Or.inl ((on i j).1 s)
      · rw [(on i j).2 s]; exact add_kept M _ _
    · exact Or.inl (off r c (not_and_or.1 hrc))
  · have ex : EnclosesC (toC (X i j)) x := toC_encloses hx
    by_cases s : mag_C M (toC (X i j)) = float64Zero ∧ (toC (X i j)).rad = float64Zero
    · have z : x = 0 := eq_zero_of_zero_ball M ex s
      rw [(on i j).1 s, z, mul_zero]
      simp only [add_zero]
      exact ⟨fun _ h => h, fun _ h => h⟩
    · exact ⟨fun t ht => full i j x hx s t (enclosesLow_of_encloses ht),
        fun t ht => enclosesLow_of_encloses (full i j x hx s t ht)⟩
  · have key : (T (a i) (b j)).rad.IsFin ∧ (toC (X i j)).rad.IsFin ∧ (toC (X i j)).hi.IsFin ∧
        (toC (X i j)).ihi.IsFin := by
      by_cases s : mag_C M (toC (X i j)) = float64Zero ∧ (toC (X i j)).rad = float64Zero
      · rw [(on i j).1 s] at fr
        have mf : (mag_C M (toC (X i j))).IsFin := by rw [s.1]; exact isFin_float64Zero
        obtain ⟨g1, g2, -⟩ := (mag_C.contract M (toC (X i j))).2.1 mf
        exact ⟨fr, by rw [s.2]; exact isFin_float64Zero, g1, g2⟩
      · rw [(on i j).2 s] at fr
        obtain ⟨h1, h2, -, -, h5, h6⟩ := (ball_add_CC.contract M _ _).2.2.1 fr
        obtain ⟨g1, g2, g3⟩ := scale_fin M keepLow A kf _ h2 h5 h6
        exact ⟨h1, g1, g2, g3⟩
    have r := fin_of_toC (X i j) key.2.2.1 key.2.2.2 key.2.1
    exact ⟨key.1, r.2, r.1⟩

/-! ## The tables of the program meet `PlanFits` -/

/-- The struct that `device_struct(W)` fills (`arith/residue_product.py`, `ModuliPlan.device_struct`), for the moduli
`r` of `choose_moduli(B, cx)`. The entries are those of the transcription `NSOrbit.Rnd2aDefs.ModuliPlan` (old files,
used for their definitions). That this is what the program's lines compute is by reading. -/
noncomputable def basisOf (M : ArithModel) (B : ℕ) (cx : Bool) (r : List (ℕ × ℕ)) (W : ℕ) : ModPlan :=
  let P : NSOrbit.Rnd2aDefs.ModuliPlan := ⟨B, cx, r⟩
  let digits := fun w l => (arith.residue_product.ModuliPlan.digits M P.nDigits w).getD l float64Zero
  let quot := fun y => if y + 1 ≤ P.nDigits then lit M ((2 : ℝ) ^ (38 * (P.nDigits - 1 - y)) / P.product)
    else float64Zero
  { n_mod := P.nMod
    n_chan := P.nChan
    n_digits := P.nDigits
    n_words := W
    modulus := P.modulus
    magic := fun m => BitVec.ofNat 32 (P.magic m)
    kind := P.kind
    chan0 := fun m => ((r.take m).map fun x => x.2 + 1).sum
    byte_w := fun m t => BitVec.ofNat 32 (P.byteW m t)
    byte_w_j := fun m t => BitVec.ofNat 32 (P.byteWJ m t)
    off_re := fun m => BitVec.ofNat 32 (P.offRe W m)
    off_plus := fun m => BitVec.ofNat 32 (P.offPlus W m)
    off_minus := fun m => BitVec.ofNat 32 (P.offMinus W m)
    crt_re := fun m l => digits (P.crtWeight m false) l
    crt_im := fun m l => digits (P.crtWeight m true) l
    prod_digits := fun l => digits P.product l
    quot1 := quot 0
    quot2 := quot 1
    quot3 := quot 2 }

/-- The plan: the struct, the roots of -1, the number of bits and the moduli of the channels. -/
noncomputable def planOf (M : ArithModel) (B : ℕ) (cx : Bool) (r : List (ℕ × ℕ)) (W : ℕ) : Plan :=
  { basis := basisOf M B cx r W
    root := (⟨B, cx, r⟩ : NSOrbit.Rnd2aDefs.ModuliPlan).rootJ
    B := B
    chan_mod := fun ch => (r.flatMap fun x => List.replicate (x.2 + 1) x.1).getD ch 0 }

private lemma channel_getD : ∀ (r : List (ℕ × ℕ)) (m c : ℕ) (hm : m < r.length), c < (r[m]).2 + 1 →
    (r.flatMap fun x => List.replicate (x.2 + 1) x.1).getD (((r.take m).map fun x => x.2 + 1).sum + c) 0 = (r[m]).1
  | [], m, c, hm, _ => absurd hm (by simp)
  | x :: r, 0, c, _, hc => by
    have hc' : c < (List.replicate (x.2 + 1) x.1).length := by simpa using hc
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hc', List.getElem?_eq_getElem hc']
    simp
  | x :: r, m + 1, c, hm, hc => by
    have ih := channel_getD r m c (by simpa using hm) (by simpa using hc)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_replicate]; omega),
      ← List.getD_eq_getElem?_getD, List.length_replicate,
      show x.2 + 1 + ((r.take m).map fun x => x.2 + 1).sum + c - (x.2 + 1) =
        ((r.take m).map fun x => x.2 + 1).sum + c by omega]
    exact ih

private lemma digit_entry (M : ArithModel) {L w l : ℕ} (range : w < 2 ^ (38 * L)) (hl : l < L) :
    (arith.residue_product.ModuliPlan.digits M L w).getD l float64Zero = exactly (digit38 w l) := by
  rw [List.getD_eq_getElem?_getD, ((arith.residue_product.ModuliPlan.digits.contract M range).2.1 l hl).1]
  rfl

/-- **The tables are right** for every list that `choose_moduli(B, cx)` returns, `11 ≤ B ≤ 248`, and every number of
bits up to 124 with `2 bits ≤ B`, with the number of words that `to_integers` takes. -/
theorem planOf_fits (M : ArithModel) {B bits : ℕ} {cx : Bool} {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli B cx)
    (low : 11 ≤ B) (high : B ≤ 248) (bits_le : bits ≤ 124) (fit : bits + bits ≤ B) :
    PlanFits cx bits (planOf M B cx r (to_integers.n_words bits)) := by
  set P : NSOrbit.Rnd2aDefs.ModuliPlan := ⟨B, cx, r⟩ with hP
  have plan : NSOrbit.Rnd2aDefs.moduliPlan B cx = some P := by
    unfold NSOrbit.Rnd2aDefs.moduliPlan; rw [choose_moduli_eq_old.1 run]; rfl
  obtain ⟨hK, tests⟩ := NSOrbit.Part2Links.moduliPlan_kindsOK_tests B cx P plan
  have hT : P.Tests := tests high
  set W := to_integers.n_words bits with hW
  have W234 : W = 2 ∨ W = 3 ∨ W = 4 := by
    rw [hW]; unfold to_integers.n_words
    split_ifs <;> omega
  have entry : ∀ m < P.nMod, 2 ≤ P.modulus m ∧ P.modulus m ≤ 256 := fun m hm =>
    ⟨(hK _ (mod_mem P hm)).1, hT.2.1 _ (mod_mem P hm)⟩
  have count : P.nMod ≤ 48 := hT.2.2.1
  have kinds : ∀ m < P.nMod, if cx then P.kind m = 1 ∨ P.kind m = 2 else P.kind m = 0 := by
    intro m hm
    have k := hK _ (mod_mem P hm)
    cases hc : cx
    · simpa using k.2.1 hc
    · simpa using k.2.2.1 hc
  have prod : plan_product (basisOf M B cx r W) = P.product := (product_eq_finset_prod P).symm
  have range : P.product < 2 ^ (38 * P.nDigits) := product_lt_pow_digits P
  have digits : ∀ w < P.product, ∀ l < P.nDigits,
      (arith.residue_product.ModuliPlan.digits M P.nDigits w).getD l float64Zero = exactly (digit38 w l) :=
    fun w hw l hl => digit_entry M (hw.trans range) hl
  have root_sq : ∀ m < P.nMod, P.kind m = 1 → P.rootJ m ^ 2 % P.modulus m = P.modulus m - 1 := by
    intro m hm k1
    have sq := (hK _ (mod_mem P hm)).2.2.2 k1
    have p2 := (entry m hm).1
    have e : P.rootJ m = NSOrbit.Rnd2aDefs.squareRootOfMinusOne (P.modulus m) := by
      simp [NSOrbit.Rnd2aDefs.ModuliPlan.rootJ, k1]
    rw [e]
    set x := NSOrbit.Rnd2aDefs.squareRootOfMinusOne (P.modulus m)
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero sq.2
    have t0 : t ≠ 0 := by rintro rfl; simp at ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero t0
    have e2 : x ^ 2 = (P.modulus m - 1) + P.modulus m * s := by
      rw [Nat.mul_succ] at ht
      rw [pow_two]
      change x * x + 1 = P.modulus m * s + P.modulus m at ht
      omega
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have channels_eq : ∀ m < P.nMod, n_channels cx (P.kind m) = P.kind m + 1 := by
    intro m hm
    have k := kinds m hm
    unfold n_channels
    cases hc : cx
    · rw [hc] at k; simp at k; simp [k]
    · rw [hc] at k; simp at k; rcases k with k | k <;> simp [k]
  have ok : PlanOk cx (basisOf M B cx r W) P.rootJ B
      (fun ch => (r.flatMap fun x => List.replicate (x.2 + 1) x.1).getD ch 0) := by
    refine
      { L_range := ⟨le_max_left _ _, hT.2.2.2.2.2⟩
        tables := ?_
        prod := fun l hl => ?_
        quot := ?_
        size_P := ?_
        range := entry
        split := fun _ m hm k1 => root_sq m hm k1
        channels := fun m hm c hc => ?_ }
    · refine
        { positive := fun m hm => lt_of_lt_of_le (by norm_num) (entry m hm).1
          coprime := fun m hm m' hm' ne => pairwise_coprime_moduli P hT hm hm' ne
          kinds := kinds
          size := ?_
          digits := hT.2.2.2.2.2
          holds := by rw [prod]; exact range
          weights := fun m (hm : m < P.nMod) c hc => ?_ }
      · show ∑ m ∈ Finset.range P.nMod, P.modulus m * (P.kind m + 1) < 2 ^ 15
        rw [← sum_moduli_bound_eq]
        exact hT.2.2.2.2.1
      · set im : Bool := decide (c ≠ 0) with him
        refine ⟨P.crtWeight m im, by rw [prod]; exact crtWeight_lt_product P hK m im, fun l hl => ?_,
          fun m' (hm' : m' < P.nMod) ne => ?_, ?_⟩
        · have d := digits _ (crtWeight_lt_product P hK m im) l hl
          by_cases c0 : c = 0
          · have e : im = false := by simp [him, c0]
            rw [e] at d ⊢
            rw [if_pos c0]; exact d
          · have e : im = true := by simp [him, c0]
            rw [e] at d ⊢
            rw [if_neg c0]; exact d
        · have z := crtWeight_mod_other P hK hm hm' (Ne.symm ne) im
          rw [Int.modEq_zero_iff_dvd] at z
          exact_mod_cast z
        · have unit : ((weight_unit cx (P.kind m) (P.rootJ m) c : ℕ) : ℤ) * (P.crtWeight m im : ℤ) ≡ 1
              [ZMOD (P.modulus m : ℤ)] := by
            unfold weight_unit
            by_cases split : cx = true ∧ P.kind m = 1
            · rw [if_pos split]
              by_cases c0 : c = 0
              · have e : im = false := by simp [him, c0]
                rw [if_pos c0, e]
                exact_mod_cast crtWeight_mod_self_kind1_re P hT hK hm split.2
              · have e : im = true := by simp [him, c0]
                rw [if_neg c0, e]
                exact_mod_cast crtWeight_mod_self_kind1_im P hT hK hm split.2
            · rw [if_neg split, Nat.cast_one, one_mul]
              refine crtWeight_mod_self_ne1 P hT hK hm (fun k1 => ?_) im
              have k := kinds m hm
              cases hc : cx
              · rw [hc] at k; simp at k; omega
              · exact split ⟨hc, k1⟩
          have u := Int.natCast_modEq_iff.1 (show ((weight_unit cx (P.kind m) (P.rootJ m) c * P.crtWeight m im : ℕ) : ℤ)
            ≡ ((1 : ℕ) : ℤ) [ZMOD (P.modulus m : ℤ)] by push_cast; exact_mod_cast unit)
          exact u
    · show (arith.residue_product.ModuliPlan.digits M P.nDigits P.product).getD l float64Zero =
        exactly (digit38 (plan_product (basisOf M B cx r W)) l)
      rw [prod, digit_entry M range hl]
    · have q : ∀ y : ℕ, (if y + 1 ≤ P.nDigits then lit M ((2 : ℝ) ^ (38 * (P.nDigits - 1 - y)) / P.product)
          else float64Zero).IsFin ∧ 0 ≤ (if y + 1 ≤ P.nDigits then
            lit M ((2 : ℝ) ^ (38 * (P.nDigits - 1 - y)) / P.product) else float64Zero).val := by
        intro y
        split_ifs
        swap
        · exact ⟨isFin_float64Zero, by rw [val_float64Zero]⟩
        have p1 : (1 : ℝ) ≤ P.product := by exact_mod_cast product_pos P hK
        have nn : (0 : ℝ) ≤ (2 : ℝ) ^ (38 * (P.nDigits - 1 - y)) / P.product := by positivity
        have le : (2 : ℝ) ^ (38 * (P.nDigits - 1 - y)) / P.product ≤ (2 : ℝ) ^ (1000 : ℤ) := by
          refine le_trans (div_le_self (by positivity) p1) ?_
          rw [← zpow_natCast]
          refine zpow_le_zpow_right₀ one_le_two ?_
          have l7 : P.nDigits ≤ 7 := hT.2.2.2.2.2
          omega
        have big : |(2 : ℝ) ^ (38 * (P.nDigits - 1 - y)) / P.product| ≤ omegaMax := by
          rw [abs_of_nonneg nn]
          exact le_omegaMax_of_le_two_zpow (le.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
        obtain ⟨f, v⟩ := lit_val M big
        exact ⟨f, v ▸ rn_nonneg M nn⟩
      exact ⟨q 0, q 1, q 2⟩
    · show (2 : ℝ) ^ (B + 9) * (1 + (2 : ℝ) ^ (-20 : ℤ)) ≤ (plan_product (basisOf M B cx r W) : ℝ)
      rw [prod]
      have t : 2 ^ (B + 9) + 2 ^ (B - 11) ≤ P.product := hT.2.2.2.1
      have e : (2 : ℝ) ^ (B + 9) * (1 + (2 : ℝ) ^ (-20 : ℤ)) = ((2 ^ (B + 9) + 2 ^ (B - 11) : ℕ) : ℝ) := by
        have h : (2 : ℝ) ^ (B + 9) * (2 : ℝ) ^ (-20 : ℤ) = 2 ^ (B - 11) := by
          rw [← zpow_natCast (2 : ℝ) (B + 9), ← zpow_natCast (2 : ℝ) (B - 11), ← zpow_add₀ two_ne_zero]
          congr 1
          omega
        push_cast
        rw [mul_add, mul_one, h]
      rw [e]
      exact_mod_cast t
    · have hm' : m < r.length := hm
      have me := mod_list_getElem P hm
      have c' : c < (r[m]).2 + 1 := by
        have e : (r[m]) = (P.modulus m, P.kind m) := me
        rw [e]
        change c < n_channels cx (P.kind m) at hc
        rwa [channels_eq m hm] at hc
      show (r.flatMap fun x => List.replicate (x.2 + 1) x.1).getD (((r.take m).map fun x => x.2 + 1).sum + c) 0 =
        P.modulus m
      rw [channel_getD r m c hm' c']
      exact congrArg Prod.fst me
  have small : ∀ (p : ℕ) (z : ℤ), 0 < p → p ≤ 256 → (z % (p : ℤ)).toNat < 256 := by
    intro p z p0 p1
    have h1 := Int.emod_lt_of_pos z (show (0 : ℤ) < p by exact_mod_cast p0)
    have h2 := Int.emod_nonneg z (show (p : ℤ) ≠ 0 by omega)
    omega
  have word : ∀ x : ℕ, x < 2 ^ 32 → (BitVec.ofNat 32 x).toNat = x := fun x hx => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have bytes : ∀ g : ℕ → ℕ, (∀ y < 4, g y < 256) → ∑ y ∈ Finset.range 4, g y * 2 ^ (8 * y) < 2 ^ 32 := by
    intro g hg
    have h0 := hg 0 (by omega)
    have h1 := hg 1 (by omega)
    have h2 := hg 2 (by omega)
    have h3 := hg 3 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    omega
  have pow8 : ∀ y : ℕ, (2 : ℕ) ^ (8 * y) = 256 ^ y := fun y => by rw [pow_mul]; norm_num
  have tables : EmitTables cx W (basisOf M B cx r W) P.rootJ := by
    refine
      { words := W234
        count := count
        range := entry
        magic := fun m (hm : m < P.nMod) => ?_
        kinds := kinds
        weight := fun m (hm : m < P.nMod) t _ => ?_
        off_re := fun m (hm : m < P.nMod) _ => ?_
        split := fun m (hm : m < P.nMod) k1 => ?_
        inert := fun m (hm : m < P.nMod) k2 => ?_ }
    · have p2 := (entry m hm).1
      show (BitVec.ofNat 32 (P.magic m)).toNat = (2 ^ 32 + P.modulus m - 1) / P.modulus m
      have e : P.magic m = (2 ^ 32 + P.modulus m - 1) / P.modulus m := rfl
      rw [e]
      refine word _ (Nat.div_lt_of_lt_mul ?_)
      have : 2 * 2 ^ 32 ≤ P.modulus m * 2 ^ 32 := Nat.mul_le_mul_right _ p2
      have := (entry m hm).2
      omega
    · have p2 := entry m hm
      have lt : ∀ y, 256 ^ (4 * t + y) % P.modulus m < 256 := fun y =>
        lt_of_lt_of_le (Nat.mod_lt _ (by omega)) p2.2
      show (BitVec.ofNat 32 (P.byteW m t)).toNat = byte_weights (P.modulus m) 1 t
      have e : P.byteW m t = byte_weights (P.modulus m) 1 t := by
        unfold NSOrbit.Rnd2aDefs.ModuliPlan.byteW byte_weights
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [one_mul, Nat.mod_mod, pow8]
      rw [← e]
      exact word _ (bytes _ fun y _ => lt y)
    · have p2 := entry m hm
      show (BitVec.ofNat 32 (P.offRe W m)).toNat =
        nonneg_mod (-(2 ^ (32 * W - 1))) (P.modulus m) + P.modulus m / 2
      have e : P.offRe W m = nonneg_mod (-(2 ^ (32 * W - 1))) (P.modulus m) + P.modulus m / 2 := rfl
      rw [e]
      have s := small (P.modulus m) (-(2 ^ (32 * W - 1))) (by omega) p2.2
      unfold nonneg_mod
      refine word _ ?_
      omega
    · have p2 := entry m hm
      have lt : ∀ y, P.rootJ m * (256 ^ (4 * 0 + y) % P.modulus m) % P.modulus m < 256 := fun y =>
        lt_of_lt_of_le (Nat.mod_lt _ (by omega)) p2.2
      refine ⟨root_sq m hm k1, fun t _ => ?_, ?_, ?_⟩
      · show (BitVec.ofNat 32 (P.byteWJ m t)).toNat = byte_weights (P.modulus m) (P.rootJ m) t
        have e : P.byteWJ m t = byte_weights (P.modulus m) (P.rootJ m) t := by
          unfold NSOrbit.Rnd2aDefs.ModuliPlan.byteWJ byte_weights
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [pow8]
        rw [← e]
        exact word _ (bytes _ fun y _ => lt_of_lt_of_le (Nat.mod_lt _ (by omega)) p2.2)
      · show (BitVec.ofNat 32 (P.offPlus W m)).toNat =
          nonneg_mod (-(1 + (P.rootJ m : ℤ)) * 2 ^ (32 * W - 1)) (P.modulus m) + P.modulus m / 2
        have e : P.offPlus W m =
            nonneg_mod (-(1 + (P.rootJ m : ℤ)) * 2 ^ (32 * W - 1)) (P.modulus m) + P.modulus m / 2 := by
          unfold NSOrbit.Rnd2aDefs.ModuliPlan.offPlus
          rw [if_pos (show P.kind m = 1 from k1)]; rfl
        rw [e]
        have s := small (P.modulus m) (-(1 + (P.rootJ m : ℤ)) * 2 ^ (32 * W - 1)) (by omega) p2.2
        unfold nonneg_mod
        refine word _ ?_
        omega
      · show (BitVec.ofNat 32 (P.offMinus W m)).toNat =
          nonneg_mod (((P.rootJ m : ℤ) - 1) * 2 ^ (32 * W - 1)) (P.modulus m) + P.modulus m / 2 +
            P.modulus m * ((2 ^ 20 + P.modulus m - 1) / P.modulus m)
        have e : P.offMinus W m =
            nonneg_mod (((P.rootJ m : ℤ) - 1) * 2 ^ (32 * W - 1)) (P.modulus m) + P.modulus m / 2 +
              P.modulus m * ((2 ^ 20 + P.modulus m - 1) / P.modulus m) := rfl
        rw [e]
        have s := small (P.modulus m) (((P.rootJ m : ℤ) - 1) * 2 ^ (32 * W - 1)) (by omega) p2.2
        have q : P.modulus m * ((2 ^ 20 + P.modulus m - 1) / P.modulus m) ≤ 2 ^ 20 + P.modulus m - 1 :=
          Nat.mul_div_le _ _
        unfold nonneg_mod
        refine word _ ?_
        omega
    · have p2 := entry m hm
      show (BitVec.ofNat 32 (P.offPlus W m)).toNat =
        nonneg_mod (-2 * 2 ^ (32 * W - 1)) (P.modulus m) + P.modulus m / 2
      have k1 : P.kind m ≠ 1 := by
        change P.kind m = 2 at k2
        omega
      have e : P.offPlus W m = nonneg_mod (-2 * 2 ^ (32 * W - 1)) (P.modulus m) + P.modulus m / 2 := by
        unfold NSOrbit.Rnd2aDefs.ModuliPlan.offPlus
        rw [if_neg k1]; rfl
      rw [e]
      have s := small (P.modulus m) (-2 * 2 ^ (32 * W - 1)) (by omega) p2.2
      unfold nonneg_mod
      refine word _ ?_
      omega
  refine { ok := ok, bits_fit := fit, words := rfl, tables := tables, apart := fun m hm m' hm' ne => ?_ }
  change m < P.nMod at hm
  change m' < P.nMod at hm'
  show ((r.take m).map fun x => x.2 + 1).sum + n_channels cx (P.kind m) ≤ ((r.take m').map fun x => x.2 + 1).sum ∨
    ((r.take m').map fun x => x.2 + 1).sum + n_channels cx (P.kind m') ≤ ((r.take m).map fun x => x.2 + 1).sum
  have step : ∀ i < P.nMod, ∀ j, i < j →
      ((r.take i).map fun x => x.2 + 1).sum + n_channels cx (P.kind i) ≤ ((r.take j).map fun x => x.2 + 1).sum := by
    intro i hi j ij
    have hi' : i < r.length := hi
    have next : ((r.take (i + 1)).map fun x => x.2 + 1).sum =
        ((r.take i).map fun x => x.2 + 1).sum + n_channels cx (P.kind i) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi', channels_eq i hi]
      have e : (r[i]) = (P.modulus i, P.kind i) := mod_list_getElem P hi
      simp [e]
    rw [← next]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j by omega)
    rw [List.take_add (i := i + 1) (j := d), List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  rcases Nat.lt_or_ge m m' with h | h
  · exact Or.inl (step m hm m' h)
  · exact Or.inr (step m' hm' m (lt_of_le_of_ne h (Ne.symm ne)))

/-- The backend of the program for `bits` bits: the plans of `moduli_plan(2 bits, complex)`, and for the second product
of `ball_product_sharp` the plan of `moduli_plan(80, 0)` (`arith/balls.py:872`). -/
noncomputable def backendOf (M : ArithModel) (bits : ℕ) (sharp : Bool) (r : Bool → List (ℕ × ℕ))
    (r40 : List (ℕ × ℕ)) : Backend :=
  ⟨bits, sharp, fun cx => planOf M (2 * bits) cx (r cx) (to_integers.n_words bits),
    planOf M 80 false r40 (to_integers.n_words 40)⟩

/-- **`BackendFits` is a fact for the plans of the program**, for `24 ≤ bits ≤ 124` and whatever lists
`choose_moduli` returns. -/
theorem backendOf_fits (M : ArithModel) {bits : ℕ} (low : 24 ≤ bits) (high : bits ≤ 124) (sharp : Bool)
    {r : Bool → List (ℕ × ℕ)} {r40 : List (ℕ × ℕ)} (run : ∀ cx, r cx ∈ choose_moduli (2 * bits) cx)
    (run40 : r40 ∈ choose_moduli 80 false) : BackendFits (backendOf M bits sharp r r40) :=
  { bits_range := ⟨low, high⟩
    plan := fun cx => planOf_fits M (bits := bits) (run cx) (by omega) (by omega) high (by omega)
    plan40 := planOf_fits M (bits := 40) run40 (by omega) (by omega) (by omega) (by omega) }

/-- For `24 ≤ bits ≤ 110` the lists exist (`choose_moduli.exists_result` reaches `2 bits ≤ 220`). -/
theorem exists_backendOf (M : ArithModel) {bits : ℕ} (low : 24 ≤ bits) (high : bits ≤ 110) (sharp : Bool) :
    ∃ r r40, (∀ cx, r cx ∈ choose_moduli (2 * bits) cx) ∧ r40 ∈ choose_moduli 80 false ∧
      BackendFits (backendOf M bits sharp r r40) := by
  have e := fun cx => choose_moduli.exists_result (bits := 2 * bits) (by omega) cx
  obtain ⟨r40, h40⟩ := choose_moduli.exists_result (bits := 80) (by omega) false
  exact ⟨fun cx => (e cx).choose, r40, fun cx => (e cx).choose_spec, h40,
    backendOf_fits M low (by omega) sharp (fun cx => (e cx).choose_spec) h40⟩

/-! ## A run of the long way with the mark off -/

private lemma r0 (M : ArithModel) : roundRNVal M.rn M.rn_mem 0 = float64Zero := by
  rw [roundRNVal_eq_self M isFloat64_zero]; rfl

private lemma fma0 (M : ArithModel) {b : Float64Val} (hb : b.IsFin) :
    M.fma_rn float64Zero b float64Zero = float64Zero := by
  rw [fma_rn_finite M isFin_float64Zero hb isFin_float64Zero, val_float64Zero, zero_mul, zero_add, r0]

private lemma mul0 (M : ArithModel) {b : Float64Val} (hb : b.IsFin) : M.mul_rn float64Zero b = float64Zero := by
  rw [mul_rn_finite M isFin_float64Zero hb, val_float64Zero, zero_mul, r0]

private lemma add0 (M : ArithModel) : M.add_rn float64Zero float64Zero = float64Zero := by
  rw [add_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, add_zero, r0]

private lemma sub0 (M : ArithModel) : M.sub_rn float64Zero float64Zero = float64Zero := by
  rw [sub_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, sub_zero, r0]

private lemma neg0 : float64Zero.neg = float64Zero :=
  zero_of (isFin_neg_iff.2 isFin_float64Zero) (by rw [val_neg, val_float64Zero, neg_zero])

private lemma rint0 : rint float64Zero = float64Zero := by
  have e : float64Zero = .finite 0 isFloat64_zero := rfl
  rw [e, rint_finite]
  have z : rintZ 0 = 0 := by simpa using rintZ_intCast 0
  simp only [z, Int.cast_zero]

attribute [local irreducible] arith.kernels.residue_product.pow2i in
/-- With zero bytes and zero norms no thread of the CRT kernel reports, for every real plan. -/
private lemma crt_zero (M : ArithModel) {basis : ModPlan} {root : ℕ → ℕ} {B : ℕ} {chan_mod : ℕ → ℕ}
    (plan : PlanOk false basis root B chan_mod) {g : CrtArgs} {i j0 v : ℕ}
    (bytes : ∀ m < basis.n_mod, entry_byte g.res (i * g.cols_padded + j0) g.chan_stride basis m 0 v = 0)
    (hv : v < 4) (na : g.int_norm_a i = float64Zero) (nb : g.int_norm_b (j0 + v) = float64Zero) :
    ¬(crt_entry M basis.n_digits false g basis i j0 v 0).fail := by
  set L := basis.n_digits with hL
  have L2 : 2 ≤ L := plan.L_range.1
  have L7 : L ≤ 7 := plan.L_range.2
  set d := accumulate_digits M L false 4 (fun _ _ _ => float64Zero) g.res (i * g.cols_padded + j0) g.chan_stride
    basis with hd
  have coef : ∀ m < basis.n_mod,
      (coefficient false g.res (i * g.cols_padded + j0) g.chan_stride basis m v 0).toNat = 0 := by
    intro m hm
    rw [coefficient_real, if_pos hv]
    exact bytes m hm
  have weights : ∀ m, ∃ w : ℕ, m < basis.n_mod → ∀ l < L, basis.crt_re m l = exactly (digit38 w l) := by
    intro m
    by_cases hm : m < basis.n_mod
    · obtain ⟨w, -, h, -⟩ := plan.tables.weights m hm 0 (by simp [parts])
      exact ⟨w, fun _ l hl => by simpa using h l hl⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose w hw using weights
  have digit : ∀ l < L, d v 0 l = float64Zero := by
    intro l hl
    obtain ⟨-, fin, val⟩ := accumulate_digits_exact M (L := L) (V := 4) (res := g.res)
      (p := i * g.cols_padded + j0) (chan_stride := g.chan_stride) (digits := fun _ _ _ => float64Zero)
      plan.tables (fun _ _ _ => rfl) hv (show 0 < parts false by simp [parts])
      (fun m hm c' hc' => by
        obtain rfl : c' = 0 := by
          have : c' < 1 := by simpa [n_channels] using hc'
          omega
        rw [bytes m hm]
        exact lt_of_lt_of_le (by norm_num) (plan.range m hm).1)
      (w := w) (fun m hm l hl => by simpa using hw m hm l hl) hl
    refine zero_of fin ?_
    rw [val]
    have z : ∑ m ∈ Finset.range basis.n_mod,
        (coefficient false g.res (i * g.cols_padded + j0) g.chan_stride basis m v 0).toNat *
          digit38 (w m) l = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [coef m (Finset.mem_range.1 hm), zero_mul]
    rw [z, Nat.cast_zero]
  have q : crt_q M L (fun l => d v 0 l) basis = float64Zero := by
    unfold crt_q
    have below : (if 2 < L then M.mul_rn (d v 0 (L - 3)) basis.quot3 else float64Zero) = float64Zero := by
      split_ifs with h
      · rw [digit _ (by omega), mul0 M plan.quot.2.2.1]
      · rfl
    simp only [below, digit (L - 1) (by omega), digit (L - 2) (by omega), fma0 M plan.quot.2.1.1,
      fma0 M plan.quot.1.1, rint0]
  have prod : ∀ l < L, (basis.prod_digits l).IsFin := by
    intro l hl
    have small : digit38 (plan_product basis) l < 2 ^ 38 := Nat.mod_lt _ (by positivity)
    have f : IsFloat64 (digit38 (plan_product basis) l : ℝ) := isFloat64_natCast (by omega)
    rw [plan.prod l hl]
    unfold exactly; rw [dif_pos f]; trivial
  obtain ⟨p38, -⟩ := arith.kernels.residue_product.pow2i_val (e := -38) (by norm_num) (by norm_num)
  obtain ⟨P38, -⟩ := arith.kernels.residue_product.pow2i_val (e := 38) (by norm_num) (by norm_num)
  have carries : ∀ (js : List ℕ), (∀ j ∈ js, j + 1 < L) → ∀ a : ℕ → Float64Val, (∀ l < L, a l = float64Zero) →
      ∀ l < L, (js.foldl (crt_carry M) a) l = float64Zero := by
    intro js
    induction js with
    | nil => intro _ a ha l hl; exact ha l hl
    | cons j js ih =>
      intro hj a ha
      have j1 := hj j List.mem_cons_self
      refine ih (fun x hx => hj x (List.mem_cons_of_mem _ hx)) _ (fun l hl => ?_)
      unfold crt_carry
      simp only [ha j (by omega), ha (j + 1) j1, mul0 M p38, rint0, neg0, fma0 M P38, add0]
      by_cases h1 : l = j + 1
      · rw [h1, Function.update_self]
      rw [Function.update_of_ne h1]
      by_cases h2 : l = j
      · rw [h2, Function.update_self]
      rw [Function.update_of_ne h2]
      exact ha l hl
  have b : ∀ l < L, crt_digits M L (fun l => d v 0 l) basis l = float64Zero := by
    intro l hl
    unfold crt_digits
    simp only [q, neg0]
    refine carries _ (fun j hj => ?_) _ (fun l hl => ?_) l hl
    · rw [List.mem_range] at hj; omega
    · simp only [if_pos hl, digit l hl, fma0 M (prod l hl)]
  have sum : arith.kernels.exact_arith.sum_exact M float64Zero float64Zero = (float64Zero, float64Zero) := by
    rw [arith.kernels.exact_arith.sum_exact_def]
    simp only [add0, sub0]
  have push : push_triple M float64Zero float64Zero float64Zero float64Zero =
      (float64Zero, float64Zero, float64Zero) := by
    unfold push_triple
    simp only [sum, add0]
  have pw : ∀ j : ℕ, j < L → (pow2i (38 * (j : ℤ))).IsFin := by
    intro j hj
    have all : ∀ e : ℤ, -1022 ≤ e → e ≤ 1023 → (pow2i e).IsFin := fun e h1 h2 =>
      (arith.kernels.residue_product.pow2i_val h1 h2).1
    exact all (38 * (j : ℤ)) (by omega) (by omega)
  have lead : crt_leading M L (crt_digits M L (fun l => d v 0 l) basis) = (float64Zero, float64Zero, float64Zero) := by
    unfold crt_leading
    have start : M.mul_rn (crt_digits M L (fun l => d v 0 l) basis (L - 1)) (pow2i (38 * ((L - 1 : ℕ) : ℤ))) =
        float64Zero := by
      rw [b _ (by omega), mul0 M (pw (L - 1) (by omega))]
    rw [start]
    have fold : ∀ (js : List ℕ), (∀ j ∈ js, j < L) →
        js.foldl (fun s l => push_triple M (M.mul_rn (crt_digits M L (fun l => d v 0 l) basis l) (pow2i (38 * l)))
          s.1 s.2.1 s.2.2) (float64Zero, float64Zero, float64Zero) = (float64Zero, float64Zero, float64Zero) := by
      intro js
      induction js with
      | nil => intro _; rfl
      | cons j js ih =>
        intro hj
        have j1 := hj j List.mem_cons_self
        rw [List.foldl_cons]
        have step : push_triple M (M.mul_rn (crt_digits M L (fun l => d v 0 l) basis j) (pow2i (38 * (j : ℤ))))
            float64Zero float64Zero float64Zero = (float64Zero, float64Zero, float64Zero) := by
          rw [b j j1, mul0 M (pw j j1), push]
        rw [step]
        exact ih fun x hx => hj x (List.mem_cons_of_mem _ hx)
    exact fold _ fun j hj => by rw [List.mem_reverse, List.mem_range] at hj; omega
  have bound : M.mul_ru (M.mul_ru (g.int_norm_a i) (g.int_norm_b (j0 + v))) (exactly (1 + (2 : ℝ) ^ (-40 : ℤ)))
      = float64Zero := by
    have r : roundRUVal M.ru M.ru_mem 0 = float64Zero := by rw [roundRUVal_eq_self M isFloat64_zero]; rfl
    have f : IsFloat64 (1 + (2 : ℝ) ^ (-40 : ℤ)) := by
      have e : (1 + (2 : ℝ) ^ (-40 : ℤ)) = ((2 ^ 40 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by push_cast; norm_num
      rw [e]; exact isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
    have k : (exactly (1 + (2 : ℝ) ^ (-40 : ℤ))).IsFin := by unfold exactly; rw [dif_pos f]; trivial
    rw [na, nb, mul_ru_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, zero_mul, r,
      mul_ru_finite M isFin_float64Zero k, val_float64Zero, zero_mul, r]
  have za : float64Zero.abs = float64Zero :=
    zero_of (isFin_abs_iff.2 isFin_float64Zero) (by rw [val_abs, val_float64Zero, abs_zero])
  unfold crt_entry
  dsimp only
  change ¬(crt_finish M L (fun l => d v 0 l) basis _ _ _ _ _).fail
  rw [crt_finish_def, bound]
  simp only [q, lead]
  rw [not_or, not_not, not_not]
  refine ⟨?_, ?_⟩
  · obtain ⟨p15, v15⟩ := arith.kernels.residue_product.pow2i_val (e := 15) (by norm_num) (by norm_num)
    rw [za]
    revert p15 v15
    cases pow2i 15 with
    | finite t ht =>
      intro _ v15
      change (0 : ℝ) < t
      change t = 2 ^ (15 : ℤ) at v15
      rw [v15]; positivity
    | posInf => exact fun f => f.elim
    | negInf => exact fun f => f.elim
    | nan => exact fun f => f.elim
  · rw [za]
    exact le_refl (0 : ℝ)

/-- No tile of zero factors makes `crt_tile` report, for every real plan. -/
private lemma no_report_tiles (M : ArithModel) {basis : ModPlan} {root : ℕ → ℕ} {B : ℕ} {chan_mod : ℕ → ℕ}
    (plan : PlanOk false basis root B chan_mod) (Fa Fb : Factor) (za : ∀ ch i k, Fa.byte ch i k = 0)
    (zb : ∀ ch i k, Fb.byte ch i k = 0) (na : ∀ i, Fa.int_norm i = float64Zero)
    (nb : ∀ i, Fb.int_norm i = float64Zero) {K : ℕ} (length : 128 ∣ K ∧ 0 < K) {n_a n_b : ℕ} {ld ld_c : ℤ}
    {has_o_lo has_o_3 : Bool} {junk : Tile → ℕ → ℕ → ℕ → ℕ} {before after : CrtArrays}
    (run : after ∈ product_of_integers M false basis chan_mod K Fa Fb n_a n_b float64One none none ld_c has_o_lo
      has_o_3 ld false junk before) (clean : ¬before.fault) : ¬after.fault := by
  have diag : ∀ t ∈ product_of_integers.tiles false n_a n_b false, t.diag = none := by
    intro t ht
    unfold product_of_integers.tiles at ht
    obtain ⟨a, -, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
    simp [product_of_integers.tile]
  unfold product_of_integers at run
  revert run clean diag
  generalize product_of_integers.tiles false n_a n_b false = ts
  intro run clean diag
  induction ts generalizing before with
  | nil =>
    rw [List.foldlM_nil] at run
    obtain rfl := Prog.mem_pure.1 run
    exact clean
  | cons t ts ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨s, tile, rest⟩ := Prog.mem_bind.1 run
    refine ih (before := s) rest ?_ (fun x hx => diag x (List.mem_cons_of_mem _ hx))
    have dt : t.diag = none := diag t List.mem_cons_self
    unfold crt_tile at tile
    obtain ⟨-, -, tile⟩ := Prog.mem_bind.1 tile
    dsimp only at tile
    obtain ⟨o, kernel, tile⟩ := Prog.mem_bind.1 tile
    obtain rfl := Prog.mem_pure.1 tile
    rw [crt_entries_def] at kernel
    obtain ⟨-, -, -, faults⟩ := Prog.mem_any.1 kernel
    intro bad
    rcases (show before.fault ∨ o.fault from bad) with bad | bad
    · exact clean bad
    obtain ⟨e, he, fail⟩ := faults.1 bad
    obtain ⟨k, -, he⟩ := List.mem_flatMap.1 he
    unfold thread_entries at he
    dsimp only at he
    split_ifs at he with out1
    · simp at he
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.1 he
    split_ifs at he with out2
    · simp at he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hv hc
    obtain rfl : c = 0 := by
      have : c < 1 := by simpa [parts] using hc
      omega
    rw [not_or, not_or] at out1
    rw [not_or] at out2
    refine crt_zero M plan (fun m hm => ?_) (show v < 4 from hv) (na _) (nb _) fail
    set n_m := (t.bottom - t.top + 127) / 128 with hnm
    set n_n := (t.right - t.left + 255) / 256 with hnn
    set i := k / groups false (t.right - t.left) with hi
    set j0 := k % groups false (t.right - t.left) * per false with hj0
    have iI : i < n_m * 128 := by
      have h1 : i < t.bottom - t.top := not_le.1 out1.1
      omega
    have jJ : j0 + v < n_n * 256 := by
      have h1 : j0 + v < t.right - t.left := not_le.1 out2.1
      omega
    have channel : 0 < n_channels false (basis.kind m) := by simp [n_channels]
    have buffer := tile_buffer.spec plan Fa Fb (junk t) t.top t.left K n_m n_n t.diag length m hm 0 channel i iI
      (j0 + v) jJ (fun d hd => by rw [dt] at hd; exact absurd hd (by simp))
    have small := (modular_tile.contract (p := basis.modulus m) (plan.range m hm)
      (a := fun i k => (Fa.byte (basis.chan0 m + 0) i k).toInt)
      (b := fun j k => (Fb.byte (basis.chan0 m + 0) j k).toInt) (buf := junk t (basis.chan0 m + 0)) (i0 := t.top)
      (j0 := t.left) (K := K) (n_m := n_m) (n_n := n_n) (diag := t.diag.getD 0) (LOWER := t.diag.isSome) length
      (fun _ _ => by rw [za]; decide) (fun _ _ => by rw [zb]; decide)
      i (j0 + v) iI jJ (fun h => by rw [dt] at h; exact absurd h (by simp)))
    have zero : modular_tile (basis.modulus m) (fun i k => (Fa.byte (basis.chan0 m + 0) i k).toInt)
        (fun j k => (Fb.byte (basis.chan0 m + 0) j k).toInt) (junk t (basis.chan0 m + 0)) t.top t.left K n_m n_n
        (t.diag.getD 0) t.diag.isSome i (j0 + v) = 0 := by
      obtain ⟨lt, md⟩ := small
      have s0 : (∑ x ∈ Finset.range K, (Fa.byte (basis.chan0 m + 0) (t.top + i) x).toInt *
          (Fb.byte (basis.chan0 m + 0) (t.left + (j0 + v)) x).toInt) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [za]; simp
      rw [s0, Int.modEq_zero_iff_dvd] at md
      exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 md) lt
    dsimp only at buffer
    rw [zero] at buffer
    have at_ : ((i : ℤ) * ((n_n * 256 : ℕ) : ℤ) + (j0 : ℤ)) +
          ((basis.chan0 m + 0 : ℕ) : ℤ) * ((n_m * 128 * (n_n * 256) : ℕ) : ℤ) + (v : ℤ) =
        (((basis.chan0 m + 0) * (n_m * 128 * (n_n * 256)) + i * (n_n * 256) + (j0 + v) : ℕ) : ℤ) := by
      push_cast; ring
    have byte0 : tile_buffer chan_mod Fa Fb (junk t) t.top t.left K n_m n_n t.diag
        (((i : ℤ) * ((n_n * 256 : ℕ) : ℤ) + (j0 : ℤ)) +
          ((basis.chan0 m + 0 : ℕ) : ℤ) * ((n_m * 128 * (n_n * 256) : ℕ) : ℤ) + (v : ℤ)) = 0 := by
      rw [at_]
      exact BitVec.eq_of_toNat_eq (by rw [buffer]; rfl)
    exact congrArg BitVec.toNat byte0

private lemma add_ru_fold (M : ArithModel) {α : Type} (l : List α) (f : α → Float64Val) (h : ∀ x, f x = float64Zero) :
    l.foldl (fun r k => M.add_ru r (f k)) float64Zero = float64Zero := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, h, add_ru_zeros]; exact ih

attribute [local irreducible] arith.kernels.residue_product.pow2i in
/-- A call of `to_integers` on rows of zeros in which no kernel reports, all bytes are 0 and all integer norms 0. -/
private lemma zero_call (M : ArithModel) (P : Plan) {bits : ℕ} (fits : PlanFits false bits P) (le : bits ≤ 124)
    {m L : ℕ} (hi lo : Arr .real m L) (zh : ∀ i j, hi i j = float64Zero) (zl : ∀ i j, lo i j = float64Zero) :
    ∃ o : Call, CallOf M P bits hi (some lo) o ∧ ¬o.fault ∧ (∀ x, o.aR.out x = 0) ∧
      ∀ i, o.aQ.int_norm i = float64Zero := by
  let g : RowIntegerArgs :=
    { ld := ((L * parts (complexKind .real) : ℕ) : ℤ), n_rows := m, n_inner := L, inner_padded := padded L,
      row_exp := fun _ => (bits : ℤ), inner_exp := none, inner_sign := 1, conj := false, quantise := false,
      chan_stride := ((paddedRows m * padded L : ℕ) : ℤ), no_channels := false, has_lo := true }
  let beforeR : RowArrays :=
    { hi := fun _ => float64Zero, lo := fun _ => float64Zero, out := fun _ => 0, partial_ := fun _ => float64Zero }
  let beforeN : Norms := { norm := fun _ => float64Zero, row_exp := some fun _ => 0, fault := False }
  let beforeQ : Rests := { rest := fun _ => float64Zero, int_norm := fun _ => float64Zero, fault := False }
  -- the norms of the rows
  have square : ∀ i first step,
      (g.rows (complexKind .real) beforeR).square_sum M i first step = float64Zero := by
    intro i first step
    unfold Rows.square_sum
    rw [row_square_sum_def]
    refine fold_keep (fun sq => sq = float64Zero) _ _ (fun sq a h => ?_) _ rfl
    have size : row_size M ((g.rows (complexKind .real) beforeR).high i) ((g.rows (complexKind .real) beforeR).low i)
        (g.rows (complexKind .real) beforeR).shift (g.rows (complexKind .real) beforeR).inner_exp
        (g.rows (complexKind .real) beforeR).inner_sign a = float64Zero := by
      show M.add_ru float64Zero.abs float64Zero.abs = float64Zero
      rw [abs_zero64, add_ru_zeros]
    dsimp only
    rw [size, h, fma_ru_zeros]
  have warp : arith.kernels.exact_arith.warp_sum_ru M (fun _ => float64Zero) = fun _ => float64Zero := by
    rw [arith.kernels.exact_arith.warp_sum_ru_def]
    simp only [List.foldl_cons, List.foldl_nil, Assume.cuda.shfl_xor, add_ru_zeros]
  have stored : store_row_norm M float64Zero bits = ⟨float64Zero, bits, False⟩ := by
    have s0 : dsqrt_ru M float64Zero = float64Zero := by
      have e : float64Zero = .finite 0 isFloat64_zero := rfl
      rw [e]
      show (if (0 : ℝ) ≤ 0 then roundRUVal M.ru M.ru_mem (Real.sqrt 0) else .nan) = _
      rw [if_pos le_rfl, Real.sqrt_zero, roundRUVal_eq_self M isFloat64_zero]
    have big : (10 : ℝ) ^ 105 ≤ omegaMax := by
      refine le_omegaMax_of_le_two_zpow (le_trans (b := (2 : ℝ) ^ (420 : ℤ)) ?_
        (zpow_le_zpow_right₀ one_le_two (by norm_num)))
      calc (10 : ℝ) ^ 105 ≤ (2 ^ 4) ^ 105 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = 2 ^ (420 : ℤ) := by rw [← pow_mul]; norm_num
    have moderate : Float64Val.lt float64Zero (lit M (10 ^ 105)) := by
      obtain ⟨lf, lv⟩ := lit_val M (x := (10 : ℝ) ^ 105) (by rwa [abs_of_nonneg (by positivity)])
      have one : (1 : ℝ) ≤ M.rn (10 ^ 105) :=
        le_rn_of_le M isFloat64Unbounded_one (show (1 : ℝ) ≤ 10 ^ 105 by norm_num)
      obtain ⟨w, hw, e⟩ := exists_finite_of_isFin lf
      rw [e] at lv ⊢
      change w = M.rn (10 ^ 105) at lv
      show (0 : ℝ) < w
      rw [lv]; linarith
    have nz : ¬Float64Val.lt float64Zero float64Zero := by
      change ¬((0 : ℝ) < 0)
      exact lt_irrefl _
    rw [store_row_norm_def]
    simp only [s0, nz, false_and, if_false, moderate, not_true_eq_false]
  set aN := row_norms_by_warp M (g.rows (complexKind .real) beforeR) m ((m + 3) / 4) bits beforeN with haN
  have normsN : (∀ i, aN.norm i = float64Zero) ∧ ¬aN.fault ∧
      ∃ e, aN.row_exp = some e ∧ ∀ i < m, (bits : ℤ) = e i := by
    have row : ∀ i, store_row_norm M (arith.kernels.exact_arith.warp_sum_ru M
        (fun lane : Fin 32 => (g.rows (complexKind .real) beforeR).square_sum M i lane.val 32) 0) bits =
        ⟨float64Zero, bits, False⟩ := by
      intro i
      have e : (fun lane : Fin 32 => (g.rows (complexKind .real) beforeR).square_sum M i lane.val 32) =
          fun _ => float64Zero := funext fun lane => square i lane.val 32
      rw [e, warp, stored]
    rw [haN, row_norms_by_warp_def]
    refine ⟨fun i => ?_, fun ⟨i, _, f⟩ => ?_, _, rfl, fun i hi => ?_⟩
    · simp only [row]
      split_ifs <;> rfl
    · change (store_row_norm M (arith.kernels.exact_arith.warp_sum_ru M
        (fun lane : Fin 32 => (g.rows (complexKind .real) beforeR).square_sum M i lane.val 32) 0) bits).fault at f
      rw [row] at f
      exact f
    · have w : i < m ∧ i < (m + 3) / 4 * 4 := ⟨hi, by omega⟩
      simp only [if_pos w, row]
  obtain ⟨aR, hR⟩ := row_integers.exists_result M (complexKind .real) P.basis.n_words g P.basis ((m + 3) / 4)
    ((padded L + 511) / 512) beforeR
  -- the integers
  have nearest : ∀ t : ℤ, -1022 ≤ t → t ≤ 1023 →
      nearest_int128 M float64Zero (pow2i t) = (0, float64Zero, float64Zero) := by
    intro t t0 t1
    obtain ⟨pf, -⟩ := arith.kernels.residue_product.pow2i_val t0 t1
    obtain ⟨p63, -⟩ := arith.kernels.residue_product.pow2i_val (e := -63) (by norm_num) (by norm_num)
    obtain ⟨P63, -⟩ := arith.kernels.residue_product.pow2i_val (e := 63) (by norm_num) (by norm_num)
    have d0 : double2ll float64Zero = 0 := by
      have e : float64Zero = .finite 0 isFloat64_zero := rfl
      rw [e]
      show max (-(2 : ℤ) ^ 63) (min ((2 : ℤ) ^ 63 - 1) (rintZ 0)) = 0
      have z : rintZ 0 = 0 := by simpa using rintZ_intCast 0
      rw [z]; norm_num
    rw [nearest_int128_def]
    simp only [mul0 M pf, rint0, sub0, ne_eq, not_true_eq_false, and_false, if_false, mul0 M p63, neg0, fma0 M P63, d0]
    simp
  have number : ∀ i a c, (entry_number M (complexKind .real) g beforeR i a c).v = 0 ∧
      (entry_number M (complexKind .real) g beforeR i a c).size = float64Zero := by
    intro i a c
    have ex : g.row_exp i + inner_e 0 g.inner_exp g.inner_sign a = (bits : ℤ) := by
      show (bits : ℤ) + 0 = _
      exact add_zero _
    have n := nearest (bits : ℤ) (by omega) (by omega)
    unfold entry_number
    simp only [ex]
    have e1 : ∀ x, beforeR.hi x = float64Zero := fun _ => rfl
    have e2 : ∀ x, beforeR.lo x = float64Zero := fun _ => rfl
    have e3 : g.has_lo = true := rfl
    simp only [e1, e2, e3, if_true, n, abs_zero64, add_ru_zeros, add_zero, and_self]
  have restsq : ∀ i γ lane, thread_rest_sq M (complexKind .real) g beforeR i γ lane = float64Zero := by
    intro i γ lane
    unfold thread_rest_sq
    refine fold_keep (fun sq => sq = float64Zero) _ _ (fun sq seg h => ?_) _ rfl
    refine fold_keep (fun sq => sq = float64Zero) _ _ (fun sq e h => ?_) _ h
    refine fold_keep (fun sq => sq = float64Zero) _ _ (fun sq c h => ?_) _ h
    dsimp only
    split_ifs
    · rw [(number i _ c).2, h, fma_ru_zeros]
    · exact h
  have run := hR
  rw [row_integers_def] at run
  obtain ⟨-, -, wout, wpart⟩ := run
  have partial0 : ∀ x, aR.partial_ x = float64Zero := by
    intro x
    rcases wpart x with h | ⟨h, -⟩
    swap
    · exact h
    rw [List.mem_map] at h
    obtain ⟨⟨i, γ⟩, -, h⟩ := h
    have v := congrArg Prod.snd h
    dsimp only [warp_partial_write] at v
    rw [← v]
    have e : (fun lane : Fin 32 => thread_rest_sq M (complexKind .real) g beforeR i γ lane.val) =
        fun _ => float64Zero := funext fun lane => restsq i γ lane.val
    rw [e, warp]
  have out0 : ∀ x, aR.out x = 0 := by
    intro x
    rcases wout x with h | ⟨h, -⟩
    swap
    · exact h
    rw [List.mem_flatMap] at h
    obtain ⟨⟨i, γ⟩, -, h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨lane, -, h⟩ := h
    unfold thread_byte_writes at h
    have nc : g.no_channels = false := rfl
    rw [nc, if_neg Bool.false_ne_true, List.mem_flatMap] at h
    obtain ⟨seg, -, h⟩ := h
    dsimp only at h
    rw [List.mem_flatMap] at h
    obtain ⟨w, hw, h⟩ := h
    rw [List.mem_map] at h
    obtain ⟨b, hb, h⟩ := h
    rw [List.mem_range] at hb
    have v := congrArg Prod.snd h
    dsimp only at v
    rw [← v]
    obtain ⟨word, list, good⟩ := emit_residues.contract (chan_stride := g.chan_stride / 4)
      (words := entry_words M (complexKind .real) P.basis.n_words g beforeR i (first_entry γ lane seg)) fits.tables
    have hw' : w ∈ (List.range P.basis.n_mod).flatMap (fun m =>
        (List.range (n_channels false (P.basis.kind m))).map fun c =>
          (((P.basis.chan0 m + c : ℕ) : ℤ) * (g.chan_stride / 4), word m c)) := list ▸ hw
    rw [List.mem_flatMap] at hw'
    obtain ⟨n, hn, hw'⟩ := hw'
    rw [List.mem_map] at hw'
    obtain ⟨c, hc, rfl⟩ := hw'
    rw [List.mem_range] at hn hc
    have r := good n hn c hc b hb
    have W14 : 1 ≤ P.basis.n_words ∧ P.basis.n_words ≤ 4 := by
      rcases fits.tables.words with h | h | h <;> omega
    have zero : word_int P.basis.n_words
        (entry_words M (complexKind .real) P.basis.n_words g beforeR i (first_entry γ lane seg) b 0) = 0 := by
      refine word_int_of W14.1 W14.2 (z := 0) (neg_nonpos.2 (by positivity)) (by positivity) (fun t _ => ?_)
      unfold entry_words
      dsimp only
      have z : (if first_entry γ lane seg + b < g.n_inner then
          (if (0 : ℕ) = 1 ∧ g.conj = true then
            -(entry_number M (complexKind .real) g beforeR i (first_entry γ lane seg + b) 0).v
          else (entry_number M (complexKind .real) g beforeR i (first_entry γ lane seg + b) 0).v)
          else 0) = (0 : BitVec 128) := by
        split_ifs <;> simp [(number i _ 0).1]
      rw [z]
      simp
    have target : residue_target false (P.basis.kind n) (P.root n) c
        (word_int P.basis.n_words
          (entry_words M (complexKind .real) P.basis.n_words g beforeR i (first_entry γ lane seg) b 0))
        (word_int P.basis.n_words
          (entry_words M (complexKind .real) P.basis.n_words g beforeR i (first_entry γ lane seg) b 1)) = 0 := by
      unfold residue_target
      rw [if_pos rfl, zero]
    change ResidueByte (P.basis.modulus n) (residue_target false (P.basis.kind n) (P.root n) c _ _) _ at r
    rw [target] at r
    obtain ⟨lo', hi', md⟩ := r
    have p2 := (fits.tables.range n hn).1
    have z : (byte (word n c) b).toInt = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.1 md) (abs_lt.2 ?_)
      omega
    exact BitVec.eq_of_toInt_eq (by rw [z]; rfl)
  set aQ := row_rests M aR.partial_ ((padded L + 511) / 512) m ((m + 127) / 128) aN.norm g.row_exp bits beforeQ
    with haQ
  have rests : (∀ i, aQ.int_norm i = float64Zero) ∧ ¬aQ.fault := by
    obtain ⟨pf, pv⟩ := arith.kernels.residue_product.pow2i_val (e := (bits : ℤ)) (by omega) (by omega)
    have nz : ¬Float64Val.lt float64Zero float64Zero := by
      change ¬((0 : ℝ) < 0)
      exact lt_irrefl _
    have rho : ∀ i, row_rho M aR.partial_ ((padded L + 511) / 512) (aN.norm i) i = float64Zero := by
      intro i
      have key : ∀ l : List ℤ, l.foldl (fun rho k => M.add_ru rho
          (aR.partial_ ((i : ℤ) * (((padded L + 511) / 512 : ℕ) : ℤ) + k))) float64Zero = float64Zero :=
        fun l => add_ru_fold M l _ (fun k => partial0 _)
      unfold row_rho
      dsimp only
      rw [key, normsN.1 i]
      simp only [nz, or_self, if_false]
    have nval : ∀ i, M.add_ru (M.mul_ru (aN.norm i) (pow2i (g.row_exp i)))
        (row_rho M aR.partial_ ((padded L + 511) / 512) (aN.norm i) i) = float64Zero := by
      intro i
      rw [rho, normsN.1 i]
      have e : g.row_exp i = (bits : ℤ) := rfl
      have r : roundRUVal M.ru M.ru_mem 0 = float64Zero := by rw [roundRUVal_eq_self M isFloat64_zero]; rfl
      rw [e, mul_ru_finite M isFin_float64Zero pf, val_float64Zero, zero_mul, r, add_ru_zeros]
    have le0 : Float64Val.le float64Zero (pow2i (bits : ℤ)) := by
      have v : (0 : ℝ) ≤ (pow2i (bits : ℤ)).val := by rw [pv]; positivity
      obtain ⟨w, hw, e⟩ := exists_finite_of_isFin pf
      rw [e] at v ⊢
      show (0 : ℝ) ≤ w
      exact v
    rw [haQ, row_rests_def]
    refine ⟨fun i => ?_, fun ⟨i, _, f⟩ => ?_⟩
    · show (if _ then M.add_ru (M.mul_ru (aN.norm i) (pow2i (g.row_exp i)))
        (row_rho M aR.partial_ ((padded L + 511) / 512) (aN.norm i) i) else beforeQ.int_norm i) = float64Zero
      split_ifs
      · exact nval i
      · rfl
    · rcases f with f | f
      · have e : g.row_exp i = (bits : ℤ) := rfl
        rw [e] at f
        omega
      · change ¬Float64Val.le (M.add_ru (M.mul_ru (aN.norm i) (pow2i (g.row_exp i)))
          (row_rho M aR.partial_ ((padded L + 511) / 512) (aN.norm i) i)) (pow2i (bits : ℤ)) at f
        rw [nval i] at f
        exact f le0
  refine ⟨⟨g, beforeR, beforeN, beforeQ, aN, aR, aQ⟩, ?_, ?_, out0, rests.1⟩
  · exact
      { n_rows := rfl, n_inner := rfl, inner_padded := rfl, chan_stride := rfl, layout := le_rfl, inner_exp := rfl,
        conj := rfl, quantise := rfl, channels := rfl, has_lo := rfl,
        high := fun i j c _ => (zh i j).symm,
        low := fun l hl i j c _ => by
          obtain rfl := Option.some.inj hl
          exact (zl i j).symm,
        exps_made := rfl,
        normsRun := Or.inl ⟨(m + 3) / 4, by show m ≤ _; omega, rfl⟩,
        integersRun := hR,
        restsRun := rfl,
        same_exp := fun e he i hi => by
          obtain ⟨e', he', same⟩ := normsN.2.2
          change aN.row_exp = some e at he
          rw [he'] at he
          obtain rfl := Option.some.inj he
          exact same i hi }
  · rintro (f | f)
    · exact normsN.2.1 f
    · exact rests.2 f

/-- **A run of the long way with the mark off.** For every fitting backend with `sharp` off (the program sets it off at
`cells/elimination.py:466-467`), real factors of zeros with `L >= 1` entries in a row and at most one block of rows. -/
theorem longWay.zero_run (M : ArithModel) (S : Backend) (fits : BackendFits S) (off : S.sharp = false)
    {m n L : ℕ} (len : 0 < L) (one : max m n ≤ blockRows L) :
    ∃ out, out ∈ longWay M S .real .real (zeros .real m L) (zeros .real n L) ∧ out.2 = false := by
  have op : ∀ m : ℕ, ∃ a : IntOperand .real m L, a ∈ IntegerOperand M (S.plan false) S.bits (zeros .real m L) ∧
      ¬a.call.fault ∧ (∀ x, a.call.aR.out x = 0) ∧ (∀ i, a.call.aQ.int_norm i = float64Zero) ∧
      a.call.g.inner_padded = padded L := by
    intro m
    obtain ⟨o, co, nf, bytes, norms⟩ := zero_call M (S.plan false) (fits.plan false) fits.bits_range.2
      (m := m) (L := L) (fun i j => (zeros .real m L i j).hi) (fun i j => (zeros .real m L i j).lo)
      (fun _ _ => rfl) (fun _ _ => rfl)
    obtain ⟨rn, hr⟩ := exists_radRows M (zeros .real m L)
    refine ⟨⟨zeros .real m L, o, rn⟩, ?_, nf, bytes, norms, co.inner_padded⟩
    unfold IntegerOperand
    exact Prog.mem_bind.2 ⟨o, co, Prog.mem_bind.2 ⟨rn, hr, Prog.mem_pure.2 rfl⟩⟩
  obtain ⟨a, ha, fa, ba, na, pa⟩ := op m
  obtain ⟨b, hb, fb, bb, nb, pb⟩ := op n
  have test : float64One.IsFin ∧ ∃ e : ℤ, -21 ≤ e ∧ e ≤ 19 ∧ |float64One.val| = (2 : ℝ) ^ e :=
    ⟨trivial, 0, by norm_num, by norm_num, by simp [float64One, Float64Val.val]⟩
  have plan := (fits.plan false).ok
  set P := S.plan false with hP
  let ld : ℤ := ((n * parts false : ℕ) : ℤ)
  let start : CrtArrays := ⟨fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, False⟩
  obtain ⟨after, run⟩ := product_of_integers.exists_result M false P.basis P.chan_mod a.call.g.inner_padded
    a.call.factor b.call.factor m n test none none 0 true false ld false (fun _ _ _ _ => 0) start
  have nofault : ¬after.fault :=
    no_report_tiles M plan a.call.factor b.call.factor (fun ch i k => ba _) (fun ch i k => bb _) na nb
      (by rw [pa]; exact ⟨Dvd.intro_left _ rfl, by unfold padded; omega⟩) run (fun f => f)
  have C : (after, ld) ∈ intProduct M false P m n a.call b.call true := by
    unfold intProduct
    refine Prog.mem_bind.2 ⟨(), Prog.mem_require.2 (by rw [pa, pb]), ?_⟩
    refine Prog.mem_bind.2 ⟨ld, le_refl ld, Prog.mem_bind.2 ⟨0, trivial, Prog.mem_bind.2 ⟨false, trivial,
      Prog.mem_bind.2 ⟨fun _ _ _ _ => 0, trivial, Prog.mem_bind.2 ⟨start, trivial, Prog.mem_bind.2 ⟨after, run,
      Prog.mem_pure.2 rfl⟩⟩⟩⟩⟩⟩
  have small : ¬blockRows L < max m n := not_lt.2 one
  have L0 : ¬L = 0 := by omega
  have prod : ∃ out, out ∈ arith.MatrixCallsLong.product M S a b ∧ out.2 = false := by
    have o : ¬S.sharp = true := by rw [off]; exact Bool.false_ne_true
    refine ⟨(ball_product M (fun i j => readEntry .real after.o_hi ld i j) (fun i j => readEntry .real after.o_lo ld i j)
        (errorBound M a.call b.call m n).row1 (errorBound M a.call b.call m n).row2 (fun i => a.radNorms i)
        (errorBound M a.call b.call m n).col1 (errorBound M a.call b.call m n).col2 (fun j => b.radNorms j),
      false), ?_, rfl⟩
    unfold arith.MatrixCallsLong.product
    refine Prog.mem_bind.2 ⟨(after, ld), C, ?_⟩
    rw [if_neg o]
    refine Prog.mem_pure.2 ?_
    refine Prod.ext rfl ?_
    simp [fa, fb, nofault]
  obtain ⟨out, ho, mark⟩ := prod
  refine ⟨out, ?_, mark⟩
  change out ∈ sameKind M S (zeros .real m L) (zeros .real n L)
  unfold sameKind
  rw [if_neg small, if_neg L0]
  exact Prog.mem_bind.2 ⟨a, ha, Prog.mem_bind.2 ⟨b, hb, ho⟩⟩

end arith.MatrixCallsLow

#print axioms arith.MatrixCallsLow.short_product.run
#print axioms arith.MatrixCallsLow.ball_product.contract_low
#print axioms arith.MatrixCallsLow.ball_product_sharp.contract_low
#print axioms arith.MatrixCallsLow.product.contract_low
#print axioms arith.MatrixCallsLow.longWay.contract_low
#print axioms arith.MatrixCallsLow.mm.contract_low
#print axioms arith.MatrixCallsLow.mm.short_words
#print axioms arith.MatrixCallsLow.hm.short_words
#print axioms arith.MatrixCallsLow.scale.contract_radius
#print axioms arith.MatrixCallsLow.scaleC.contract_radius
#print axioms arith.MatrixCallsLow.add_into.contract_radius
#print axioms arith.MatrixCallsLow.add_into_real.contract_radius
#print axioms arith.MatrixCallsLow.accumulate.contract_place
#print axioms arith.MatrixCallsLow.backendOf_fits
#print axioms arith.MatrixCallsLow.exists_backendOf
#print axioms arith.MatrixCallsLow.longWay.zero_run
