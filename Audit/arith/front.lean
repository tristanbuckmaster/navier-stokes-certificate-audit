import Audit.Common.Cells
import Audit.Common.Prog
import NSOrbit.Proofs.Rnd116Main
import NSOrbit.Proofs.Rnd117Main
import NSOrbit.Proofs.Rnd140NoBreakdown
import NSOrbit.Proofs.Rnd141Free
import NSOrbit.Proofs.LapRnd119Main
import NSOrbit.Proofs.LapRnd136Main
import NSOrbit.Proofs.LapRnd121Sums
import NSOrbit.Proofs.LapRnd118F
import NSOrbit.Proofs.LapRnd119Main

/-! Round-off of `arith/front.py`: the page is `Audit/arith/front.md`.

The functions work on whole arrays. Their rounded steps are those of the array models of the old proofs
(`NSOrbit.Rnd2aDefs`, `NSOrbit.Rnd2bDefs`): row sums of moduli, `diag_add`, `scale_pow2`, `to_integers`,
`product_of_integers`. These models are not the memory models of `Audit/arith/kernels/front_kernels.lean`, and no
theorem in this file links the two. `Audit/Common/FrontSumsModel.lean` and `FrontAddScaleModel.lean` link them for
`fk_abs_sums`, `diag_add_kernel` and `scale_pow2_kernel`, not for `to_integers` and `product_of_integers`. Section 1 puts the arrays of `Audit/Common` into the form of the old models and back. -/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators ComplexConjugate Matrix

namespace arith.front

/-! ## 1. The arrays of `Common` as the arrays of the old models -/

/-- `_is_complex` (line 26). -/
def isCx : Kind → Bool
  | .real => false
  | .complex => true

/-- Part `c` of a stored number: 0 the real part, 1 the imaginary part; other parts are 0. -/
def part : {k : Kind} → NumOf k → ℕ → Float64Val
  | .real, x, c => if c = 0 then (x : Float64Val) else float64Zero
  | .complex, z, c => if c = 0 then (z : ComplexF).1 else if c = 1 then (z : ComplexF).2 else float64Zero

/-- The stored number with the parts `w 0`, `w 1`. -/
def num : (k : Kind) → (ℕ → Float64Val) → NumOf k
  | .real, w => (w 0 : Float64Val)
  | .complex, w => ((w 0, w 1) : ComplexF)

/-- Words (row, column, part) from a matrix of parts; zero outside. -/
def words {m n : ℕ} (X : Fin m → Fin n → ℕ → Float64Val) : Rnd2aDefs.Words :=
  fun i j c => if h : i < m ∧ j < n then X ⟨i, h.1⟩ ⟨j, h.2⟩ c else float64Zero

/-- A matrix of pairs from high and low words. -/
def mat (k : Kind) (m n : ℕ) (hi lo : Rnd2aDefs.Words) : PairMat k m n :=
  fun i j => ⟨num k (hi i j), num k (lo i j)⟩

lemma words_apply {m n : ℕ} (X : Fin m → Fin n → ℕ → Float64Val) (i : Fin m) (j : Fin n) (c : ℕ) :
    words X i j c = X i j c := by
  unfold words
  rw [dif_pos ⟨i.2, j.2⟩]

/-- The value of a pair is the value of the old models. -/
lemma val_pair (k : Kind) (h l : ℕ → Float64Val) :
    (PairOf.mk (num k h) (num k l)).val = Rnd2bDefs.entryValue (isCx k) (fun c => (h c, l c)) := by
  cases k
  · apply Complex.ext <;> simp [PairOf.val, num, NumOf.val, Rnd2bDefs.entryValue, isCx]
  · apply Complex.ext <;> simp [PairOf.val, num, NumOf.val, Rnd2bDefs.entryValue, isCx, ComplexF.val]

lemma nParts_isCx_real : Rnd2aDefs.nParts (isCx .real) = 1 := rfl
lemma nParts_isCx_complex : Rnd2aDefs.nParts (isCx .complex) = 2 := rfl

lemma num_fin {k : Kind} (w : ℕ → Float64Val) (h0 : (w 0).IsFin) (h1 : isCx k = true → (w 1).IsFin) :
    (num k w).IsFin := by
  cases k
  · exact h0
  · exact ⟨h0, h1 rfl⟩

lemma fin_num {k : Kind} {w : ℕ → Float64Val} (h : (num k w).IsFin) :
    (w 0).IsFin ∧ (isCx k = true → (w 1).IsFin) := by
  cases k
  · exact ⟨h, fun h' => by simp [isCx] at h'⟩
  · exact ⟨h.1, fun _ => h.2⟩

lemma part_num {k : Kind} (w : ℕ → Float64Val) (c : ℕ) (hc : c < Rnd2aDefs.nParts (isCx k)) :
    part (num k w) c = w c := by
  cases k
  · have : c = 0 := by rw [nParts_isCx_real] at hc; omega
    subst this; rfl
  · rw [nParts_isCx_complex] at hc
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl

/-- Low words at most `b` times the high words, from the words. -/
lemma low_mk {k : Kind} {b : ℝ} (h l : ℕ → Float64Val)
    (H : ∀ c < Rnd2aDefs.nParts (isCx k), LowWord b (h c) (l c)) : (PairOf.mk (num k h) (num k l)).Low b := by
  cases k
  · exact H 0 (by decide)
  · exact ⟨H 0 (by decide), H 1 (by decide)⟩

/-- The quadratic form of the old models is `Cells.qf`. -/
lemma formVal_eq_qf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (A' : ℕ → ℕ → ℂ) (h : ∀ i j : Fin n, A' i j = A i j)
    (x : Fin n → ℂ) (x' : ℕ → ℂ) (hx : ∀ i : Fin n, x' i = x i) :
    Rnd2bDefs.formVal n A' x' = Cells.qf A x := by
  unfold Rnd2bDefs.formVal Cells.qf
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, (starRingEnd ℂ) (x' i) * A' i j * x' j) n]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => (starRingEnd ℂ) (x' i) * A' i j * x' j) n]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, hx, hx, mul_assoc]
  rfl

/-- `Cells.herm` of pairs is the old `herm`, if the diagonal is real. -/
lemma herm_eq {k : Kind} {n : ℕ} (hi lo : Rnd2aDefs.Words)
    (hd : ∀ i < n, (Rnd2bDefs.entryValue (isCx k) (fun c => (hi i i c, lo i i c))).im = 0) (i j : Fin n) :
    Rnd2bDefs.PairMat.herm (isCx k) ⟨hi, lo⟩ i j = (mat k n n hi lo).herm i j := by
  have ev : ∀ a b : Fin n, (mat k n n hi lo).exact a b =
      Rnd2bDefs.entryValue (isCx k) (fun c => (hi a b c, lo a b c)) := fun a b => val_pair k _ _
  unfold Rnd2bDefs.PairMat.herm PairMat.herm Cells.herm
  rcases lt_trichotomy i j with h | h | h
  · have h' : ¬ (j : ℕ) ≤ i := by have : (i : ℕ) < j := h; omega
    rw [if_neg h', if_neg h.not_gt, if_pos h, ev]
    rfl
  · subst h
    rw [if_pos le_rfl, if_neg (lt_irrefl _), if_neg (lt_irrefl _), ev]
    exact Complex.ext rfl (hd i i.2)
  · have h' : (j : ℕ) ≤ i := by have : (j : ℕ) < i := h; omega
    rw [if_pos h', if_pos h, ev]
    rfl

/-! ## 2. Small facts on rounded numbers -/

/-- The low word of a sum without error is at most `u` times the high word. -/
lemma low_rel (M : ArithModel) (a b : Float64Val) (h1 : (sumExact M a b).1.IsFin)
    (h2 : (sumExact M a b).2.IsFin) :
    |(sumExact M a b).2.val| ≤ u * |(sumExact M a b).1.val| := by
  obtain ⟨s, hs, hseq⟩ := NSOrbit.LapRnd119Main.isFin_fin h1
  obtain ⟨ev, hev, heeq⟩ := NSOrbit.LapRnd119Main.isFin_fin h2
  obtain ⟨-, -, -, -, -, -, -, -, herr⟩ :=
    (rnd_04 M a b).1.2.1 s hs ev hev (Prod.ext hseq heeq)
  rw [heeq, hseq]
  exact herr

lemma foldl_nn {α : Type*} (f : Float64Val → α → Float64Val)
    (hf : ∀ s a, NonNegOrInf s → NonNegOrInf (f s a)) (l : List α) (s : Float64Val) (hs : NonNegOrInf s) :
    NonNegOrInf (l.foldl f s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih => exact ih _ (hf s a hs)

/-- A finite weighted row sum shows that every word it read is finite (`row_back` of the old proofs, which has
no column weights). -/
lemma row_back_w (M : ArithModel) {cx : Bool} {hi : Rnd2aDefs.Words} {lo : Option Rnd2aDefs.Words} {ncol : ℕ}
    {w : Option (ℕ → Float64Val)} {lower : Option ℤ} {old : Float64Val} {i : ℕ}
    (h : (Rnd2aDefs.absSumsRow M cx hi lo ncol w lower old i).IsFin) :
    ∀ j < ncol, ¬ Rnd2aDefs.absSkip lower (j / 256) (i / 64) → Rnd2aDefs.absStored lower ncol i j →
      NSOrbit.LapRnd118F.FinE cx hi lo i j := by
  intro j hj hsk hs
  unfold Rnd2aDefs.absSumsRow at h
  have hbx : j / 256 < Rnd2aDefs.ceilDiv ncol 256 := by unfold Rnd2aDefs.ceilDiv; omega
  have hp := (NSOrbit.LapRnd118F.foldl_ru_back M _ _ _ h).2 (j / 256) (List.mem_range.mpr hbx)
  unfold Rnd2aDefs.absPartRow at hp
  rw [if_neg hsk] at hp
  have h1 := (NSOrbit.LapRnd118F.foldl_ru_back M _ _ _ hp).2 (j % 256 / 32) (List.mem_range.mpr (by omega))
  have h2 := NSOrbit.LapRnd118F.warp_back M h1 (j % 32) (by omega)
  have h3 := (NSOrbit.LapRnd118F.mul_ru_back M h2).1
  have hj' : j / 256 * 256 + 32 * (j % 256 / 32) + j % 32 = j := by omega
  try dsimp only at h3
  rw [hj'] at h3
  exact NSOrbit.LapRnd118F.entry_back M hs h3

section Sums

variable (M : ArithModel) (cx : Bool) (hi : Rnd2aDefs.Words) (lo : Option Rnd2aDefs.Words)

lemma absEntry_nn (lower : Option ℤ) (ncol i j : ℕ) :
    NonNegOrInf (Rnd2aDefs.absEntry M cx hi lo lower ncol i j) := by
  unfold Rnd2aDefs.absEntry
  split
  · dsimp only
    repeat' first
      | exact nonNegOrInf_abs _
      | refine nonNegOrInf_add_ru M ?_ (nonNegOrInf_abs _)
      | split
  · exact nonNegOrInf_zero

lemma warpSum_nn (s : ℕ → Float64Val) (hs : ∀ k, NonNegOrInf (s k)) (k : ℕ) :
    NonNegOrInf (Rnd2aDefs.warpSumRU M s k) := by
  have step : ∀ (d : ℕ) (t : ℕ → Float64Val), (∀ k, NonNegOrInf (t k)) →
      ∀ k, NonNegOrInf (Rnd2aDefs.warpStep M d t k) :=
    fun d t ht k => nonNegOrInf_add_ru M (ht _) (ht _)
  unfold Rnd2aDefs.warpSumRU
  exact step 1 _ (step 2 _ (step 4 _ (step 8 _ (step 16 _ hs)))) k

/-- The row sums of moduli are at least 0, or `+∞`, or not a number. -/
lemma absSumsSame_nn (n : ℕ) (w : ℕ → Float64Val) (hw : ∀ i, NonNegOrInf (w i)) (lower : Option ℤ)
    (i : ℕ) : NonNegOrInf (Rnd2aDefs.absSumsSame M cx hi lo n (some w) lower Rnd2bDefs.zeroVec i) := by
  have hrow : NonNegOrInf (Rnd2aDefs.absSumsRow M cx hi lo n (some w) lower (Rnd2bDefs.zeroVec i) i) := by
    unfold Rnd2aDefs.absSumsRow
    refine foldl_nn _ (fun s bx hs => nonNegOrInf_add_ru M hs ?_) _ _ nonNegOrInf_zero
    unfold Rnd2aDefs.absPartRow
    split
    · exact nonNegOrInf_zero
    · refine foldl_nn _ (fun s v hs => nonNegOrInf_add_ru M hs ?_) _ _ nonNegOrInf_zero
      refine warpSum_nn M _ (fun lane => nonNegOrInf_mul_ru M (absEntry_nn M cx hi lo _ _ _ _) ?_) _
      split
      · exact hw _
      · exact nonNegOrInf_zero
  unfold Rnd2aDefs.absSumsSame Rnd2aDefs.absSumsCol
  refine foldl_nn _ (fun s b hs => nonNegOrInf_add_ru M hs ?_) _ _ hrow
  unfold Rnd2aDefs.absPartCol
  split
  · exact nonNegOrInf_zero
  · refine foldl_nn _ (fun s t hs => ?_) _ _ nonNegOrInf_zero
    dsimp only
    split_ifs
    all_goals first
      | exact hs
      | exact nonNegOrInf_fma_ru M (absEntry_nn M cx hi lo _ _ _ _) (hw _) hs

end Sums

lemma nn_exactPow2 (e : ℤ) : NonNegOrInf (Rnd2bDefs.exactPow2 e) := by
  unfold Rnd2bDefs.exactPow2
  split
  · exact ⟨by simp, fun h => h.elim⟩
  · split
    · rename_i h1 h2
      have h := (RoundingBallsAux.isFloat64_zpow e h2 (by omega))
      rw [show Rnd2aDefs.f64 ((2 : ℝ) ^ e) = .finite _ h from dif_pos h]
      exact nonNegOrInf_of_fin trivial (by simp [Float64Val.val]; positivity)
    · exact nonNegOrInf_zero

/-- Where the sums of moduli do not skip a block of the lower triangle. -/
lemma not_skip_lower {n i j : ℕ} (hn : n + 256 < 2 ^ 32) (hi : i < n) (hji : j ≤ i) :
    ¬ Rnd2aDefs.absSkip (some 0) (j / 256) (i / 64) := by
  show ¬ (Rnd2aDefs.u32 (((i / 64 : ℕ) : ℤ) * 64 + 63 + 0) <
    Rnd2aDefs.u32 (((j / 256 : ℕ) : ℤ) * 256))
  unfold Rnd2aDefs.u32
  omega

/-! ## 3. What a ball says on its words -/

lemma wide_part {hc lc : Float64Val} {r dl x : ℝ} (h : NSOrbit.Rnd1b.WidePart hc lc r dl x) (hh : hc.IsFin) :
    lc.IsFin ∧ |lc.val| ≤ 2 * u * |hc.val| ∧ partErrSq hc lc x = (x - (hc.val + lc.val)) ^ 2 := by
  rcases hc with ⟨v, hv⟩ | _ | _ | _
  · rcases lc with ⟨l, hl⟩ | _ | _ | _
    · refine ⟨trivial, NSOrbit.Rnd39Aux1.wideSizeCond_lo_le_two_u h, ?_⟩
      simp only [partErrSq, Float64Val.val]; ring
    all_goals exact h.elim
  all_goals exact hh.elim

private lemma sq_le_of {a b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (h : Real.sqrt (a ^ 2 + b) ≤ r) : |a| ≤ r := by
  refine le_trans ?_ h
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hb)

/-- A ball with a finite radius: the radius is `≥ 0`, each part with a finite high word has a small low word, the
real part is within the radius, and so is the whole number if both high words are finite. -/
lemma ball_facts {k : Kind} {b : BallOf k} {z : ℂ} (h : b.Encloses z) (hr : b.rad.IsFin) :
    0 ≤ b.rad.val ∧
    (∀ c, (part b.hi c).IsFin → (part b.lo c).IsFin ∧ |(part b.lo c).val| ≤ 2 * u * |(part b.hi c).val|) ∧
    ((part b.hi 0).IsFin → |z.re - ((part b.hi 0).val + (part b.lo 0).val)| ≤ b.rad.val) ∧
    ((part b.hi 0).IsFin → (isCx k = true → (part b.hi 1).IsFin) → ‖z - (PairOf.ofBall b).val‖ ≤ b.rad.val) := by
  have zfin : (float64Zero : Float64Val).IsFin := trivial
  have zval : (float64Zero : Float64Val).val = 0 := rfl
  cases k with
  | real =>
    obtain ⟨h1, h2⟩ := h
    have r0 : 0 ≤ b.rad.val := h1.1.2 hr
    refine ⟨r0, fun c hh => ?_, fun hh => (h1.finite hr hh).2.2, fun hh _ => ?_⟩
    · by_cases hc : c = 0
      · subst hc
        exact ⟨(h1.finite hr hh).1, (h1.finite hr hh).2.1⟩
      · have e : part (k := .real) (BallOf.lo (k := .real) b) c = float64Zero := if_neg hc
        rw [e]
        exact ⟨zfin, by rw [zval, abs_zero]; exact mul_nonneg (mul_nonneg zero_le_two u_nonneg) (abs_nonneg _)⟩
    · have e := (h1.finite hr hh).2.2
      have ev : z - (PairOf.ofBall (k := .real) b).val =
          ((z.re - ((RealBall.hi b).val + (RealBall.lo b).val) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [PairOf.ofBall, PairOf.val, NumOf.val, BallOf.hi, BallOf.lo]
        · simp [PairOf.ofBall, PairOf.val, NumOf.val, BallOf.hi, BallOf.lo, h2]
      rw [ev, Complex.norm_real, Real.norm_eq_abs]
      exact e
  | complex =>
    obtain ⟨h1, h2⟩ := h
    have r0 : 0 ≤ b.rad.val := h1.2 hr
    obtain ⟨hi, lo, ihi, ilo, rad⟩ := b
    obtain ⟨r, hr', rfl⟩ : ∃ r hr', rad = .finite r hr' := NSOrbit.LapRnd119Main.isFin_fin hr
    obtain ⟨-, hd, hre, him⟩ := h2
    dsimp only at hd hre him
    have sq_nn : ∀ a c : Float64Val, ∀ x : ℝ, 0 ≤ partErrSq a c x := by
      intro a c x
      unfold partErrSq
      split
      · positivity
      · exact le_rfl
    refine ⟨r0, fun c hh => ?_, fun hh => ?_, fun hh hh1 => ?_⟩
    · by_cases h0 : c = 0
      · subst h0
        exact ⟨(wide_part hre hh).1, (wide_part hre hh).2.1⟩
      by_cases h1' : c = 1
      · subst h1'
        exact ⟨(wide_part him hh).1, (wide_part him hh).2.1⟩
      have e : part (k := .complex) (BallOf.lo (k := .complex) ⟨hi, lo, ihi, ilo, .finite r hr'⟩) c =
          float64Zero := by
        show (if c = 0 then _ else if c = 1 then _ else float64Zero) = float64Zero
        rw [if_neg h0, if_neg h1']
      rw [e]
      exact ⟨zfin, by rw [zval, abs_zero]; exact mul_nonneg (mul_nonneg zero_le_two u_nonneg) (abs_nonneg _)⟩
    · have e := (wide_part hre hh).2.2
      rw [e] at hd
      exact sq_le_of (sq_nn _ _ _) r0 hd
    · have e := (wide_part hre hh).2.2
      have e' := (wide_part him (hh1 rfl)).2.2
      rw [e, e'] at hd
      refine le_trans (le_of_eq ?_) hd
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1
      simp only [PairOf.ofBall, PairOf.val, NumOf.val, BallOf.hi, BallOf.lo, ComplexF.val, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im]
      ring

/-! ## 4. `form_below_ball` (lines 455-480) -/

lemma num_part {k : Kind} (x : NumOf k) : num k (part x) = x := by
  cases k <;> rfl

lemma neg_val (x : Float64Val) : x.neg.val = -x.val := by
  cases x <;> simp [Float64Val.neg, Float64Val.val]

lemma neg_fin {x : Float64Val} (h : x.IsFin) : x.neg.IsFin := by
  cases x <;> simp_all [Float64Val.neg, Float64Val.IsFin]

/-- The high words of the ball. -/
noncomputable def hiWords {k : Kind} {n : ℕ} (ball : BallMat k n n) : Rnd2aDefs.Words :=
  words fun i j => part (ball i j).hi

/-- The low words of the ball. -/
noncomputable def loWords {k : Kind} {n : ℕ} (ball : BallMat k n n) : Rnd2aDefs.Words :=
  words fun i j => part (ball i j).lo

/-- The radii of the ball. -/
noncomputable def radWords {k : Kind} {n : ℕ} (ball : BallMat k n n) : Rnd2aDefs.Words :=
  words fun i j c => if c = 0 then (ball i j).rad else float64Zero

/-- `pow2_exponent` (lines 100-102) on one number. `frexpExp v` is the exponent that `torch.frexp` gives for a finite
positive `v`. -/
noncomputable def pow2_exponent (frexpExp : ℝ → ℤ) : Float64Val → ℤ
  | .finite v _ => if (2 : ℝ) ^ (-150 : ℤ) < v then frexpExp v else 0
  | _ => 0

/-- With both halves of `1/2 ≤ m < 1` for `v = m * 2 ^ e` this is the function of the old models. The upper half
(`hFrexp`) and the lower half (`hL11`) are L11 (`Assumptions.md`, section 8: the documents of the C++ function that
`torch.frexp` calls). -/
lemma pow2_exponent_eq (frexpExp : ℝ → ℤ) (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v)
    (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v) :
    pow2_exponent frexpExp = Rnd2bDefs.pow2Exponent := by
  funext x
  cases x with
  | finite v hv =>
    show (if (2 : ℝ) ^ (-150 : ℤ) < v then frexpExp v else 0) =
      if (2 : ℝ) ^ (-150 : ℤ) < v then Int.log 2 v + 1 else 0
    split_ifs with h
    · have v0 : 0 < v := lt_trans (zpow_pos (by norm_num) _) h
      have low := (Int.zpow_le_iff_le_log (R := ℝ) (b := 2) one_lt_two v0).1 (hL11 v v0)
      have high := (Int.lt_zpow_iff_log_lt (R := ℝ) (b := 2) one_lt_two v0).1 (hFrexp v v0)
      omega
    · rfl
  | posInf => rfl
  | negInf => rfl
  | nan => rfl

/-- `x.clamp(min=lo)` of line 477. For a number it is the larger of the two. What it gives for "not a number" has no
document (`Assumptions.md`, section 8, L6): here it is the value `onNaN`, about which nothing is said. -/
noncomputable def clampMin (onNaN lo x : Float64Val) : Float64Val :=
  match x with
  | .nan => onNaN
  | _ => Rnd2bDefs.fClampMin lo x

/-- With L6 (`clamp` hands on "not a number") this is the clamp of the old models. -/
lemma clampMin_nan (lo x : Float64Val) : clampMin .nan lo x = Rnd2bDefs.fClampMin lo x := by
  cases x <;> cases lo <;> rfl

/-- `form_below_ball` (lines 455-480). `weights = some (k, v)`: `v` has one number for each place from `k` on,
counted from 0. `clampNaN` is what `clamp` of line 477 gives for "not a number". The second result is the number of
line 480. -/
noncomputable def form_below_ball (M : ArithModel) (Lb : ArithLibsV5) (clampNaN : Float64Val) (frexpExp : ℝ → ℤ)
    {k : Kind} {n : ℕ} (ball : BallMat k n n) (n_add : ℕ) (weights : Option (ℕ × (ℕ → Float64Val))) :
    Prog (PairMat k n n × Float64Val) := do
  -- 464-466: the imaginary part of the diagonal of h and l is set to 0
  let h := Rnd2bDefs.zeroDiagImag (isCx k) (hiWords ball)
  let l := Rnd2bDefs.zeroDiagImag (isCx k) (loWords ball)
  -- 467-470: scales = sqrt |diag h|, or cat(scales[:kw], v)
  let scales : ℕ → Float64Val := fun i => match weights with
    | some (kw, v) => if i < kw then M.sqrt_rn (h i i 0).abs else v (i - kw)
    | none => M.sqrt_rn (h i i 0).abs
  -- 471-472: ew = pow2_exponent(scales); w, iw = 2^ew, 2^-ew
  let w := fun i => Rnd2bDefs.exactPow2 (pow2_exponent frexpExp (scales i))
  let iw := fun i => Rnd2bDefs.exactPow2 (-pow2_exponent frexpExp (scales i))
  -- 473-476: weighted row sums of the radii, and of h, l if n_add is not 0
  let S0 := Rnd2aDefs.absSumsSame M false (radWords ball) none n (some iw) (some 0) Rnd2bDefs.zeroVec
  let S1 := if n_add = 0 then Rnd2bDefs.zeroVec
    else Rnd2aDefs.absSumsSame M (isCx k) h (some l) n (some iw) (some 0) Rnd2bDefs.zeroVec
  -- 477: row_bound = (w (S0 + S1 (2^-103 n_add)) SF SF).clamp(min=2^-600)
  let row_bound := fun i => clampMin clampNaN (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ)))
    (M.mul_rn (M.mul_rn (M.mul_rn (w i)
      (M.add_rn (S0 i) (M.mul_rn (S1 i) (M.mul_rn float64Pow2Neg103 (Rnd2aDefs.f64 (n_add : ℝ))))))
      Rnd2aDefs.sumFactor) Rnd2aDefs.sumFactor)
  -- 478: require(isfinite(row_bound).all())
  Prog.require (∀ i < n, (row_bound i).IsFin)
  -- 479: add_to_diagonal(h, l, row_bound, -1.0)
  let out := Rnd2bDefs.diagAddMat M Lb (fun i => i < n) row_bound Rnd2bDefs.minusOne ⟨h, l⟩
  -- 480
  pure (mat k n n out.hi out.lo,
    Rnd2bDefs.maxVec n fun i => M.mul_rn (M.mul_rn (row_bound i) (iw i)) (iw i))

/-- The weights as the old model counts them: by the place in the front. -/
def shiftWeights (weights : Option (ℕ × (ℕ → Float64Val))) : Option (ℕ × (ℕ → Float64Val)) :=
  weights.map fun p => (p.1, fun i => p.2 (i - p.1))

/-- The words and the row bounds of the old model. -/
noncomputable def fbbOld (M : ArithModel) (Lb : ArithLibsV5) {k : Kind} {n : ℕ} (ball : BallMat k n n)
    (n_add : ℕ) (weights : Option (ℕ × (ℕ → Float64Val))) :=
  Rnd2bDefs.formBelowBall M Lb (isCx k) n n_add ⟨hiWords ball, loWords ball, radWords ball⟩ (shiftWeights weights)

lemma mem_form_below_ball (M : ArithModel) (Lb : ArithLibsV5) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {k : Kind} {n : ℕ} (ball : BallMat k n n) (n_add : ℕ) (weights : Option (ℕ × (ℕ → Float64Val))) (res : PairMat k n n × Float64Val)
    (h : res ∈ form_below_ball M Lb .nan frexpExp ball n_add weights) :
    (∀ i < n, ((fbbOld M Lb ball n_add weights).2 i).IsFin) ∧
      res.1 = mat k n n (fbbOld M Lb ball n_add weights).1.hi (fbbOld M Lb ball n_add weights).1.lo := by
  unfold form_below_ball at h
  simp only [clampMin_nan, pow2_exponent_eq frexpExp hFrexp hL11] at h
  obtain ⟨_, hr, hp⟩ := h
  rw [Prog.mem_pure] at hp
  cases weights <;> exact ⟨hr, by rw [hp]; rfl⟩

/-- A result exists if the row bounds are finite. -/
theorem form_below_ball.exists_result (M : ArithModel) (Lb : ArithLibsV5) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {k : Kind} {n : ℕ} (ball : BallMat k n n) (n_add : ℕ) (weights : Option (ℕ × (ℕ → Float64Val)))
    (h : ∀ i < n, ((fbbOld M Lb ball n_add weights).2 i).IsFin) :
    ∃ res, res ∈ form_below_ball M Lb .nan frexpExp ball n_add weights := by
  unfold form_below_ball
  simp only [clampMin_nan, pow2_exponent_eq frexpExp hFrexp hL11]
  refine Prog.exists_bind ⟨(), ?_⟩ fun _ _ => ⟨_, rfl⟩
  cases weights <;> exact h

/-- `absEntry` with `lower = 0` reads only the lower triangle. -/
lemma absSumsSame_congr (M : ArithModel) (cx : Bool) (hi hi' : Rnd2aDefs.Words) (lo lo' : Option Rnd2aDefs.Words)
    (n : ℕ) (w : Option (ℕ → Float64Val)) (r : ℕ → Float64Val)
    (h : ∀ ncol i j, Rnd2aDefs.absEntry M cx hi lo (some 0) ncol i j =
      Rnd2aDefs.absEntry M cx hi' lo' (some 0) ncol i j) :
    Rnd2aDefs.absSumsSame M cx hi lo n w (some 0) r = Rnd2aDefs.absSumsSame M cx hi' lo' n w (some 0) r := by
  have e : Rnd2aDefs.absEntry M cx hi lo (some 0) = Rnd2aDefs.absEntry M cx hi' lo' (some 0) :=
    funext fun ncol => funext fun i => funext fun j => h ncol i j
  have er : Rnd2aDefs.absPartRow M cx hi lo n w (some 0) = Rnd2aDefs.absPartRow M cx hi' lo' n w (some 0) := by
    funext bx i
    unfold Rnd2aDefs.absPartRow
    rw [e]
  have ec : Rnd2aDefs.absPartCol M cx hi lo n n w (some 0) = Rnd2aDefs.absPartCol M cx hi' lo' n n w (some 0) := by
    funext b j
    unfold Rnd2aDefs.absPartCol
    rw [e]
  funext i
  unfold Rnd2aDefs.absSumsSame Rnd2aDefs.absSumsCol Rnd2aDefs.absSumsRow
  rw [er, ec]

lemma absEntry_congr (M : ArithModel) (cx : Bool) (hi hi' : Rnd2aDefs.Words) (ncol i j : ℕ)
    (h : j ≤ i → ∀ c, hi i j c = hi' i j c) :
    Rnd2aDefs.absEntry M cx hi none (some 0) ncol i j = Rnd2aDefs.absEntry M cx hi' none (some 0) ncol i j := by
  unfold Rnd2aDefs.absEntry
  by_cases hs : Rnd2aDefs.absStored (some 0) ncol i j
  · have hji : j ≤ i := by
      have := hs.2
      change (j : ℤ) ≤ i + 0 at this
      omega
    rw [if_pos hs, if_pos hs]
    simp only [h hji]
  · rw [if_neg hs, if_neg hs]

lemma absEntry_congr' (M : ArithModel) (cx : Bool) (hi hi' lo lo' : Rnd2aDefs.Words) (ncol i j : ℕ)
    (h : j ≤ i → ∀ c, hi i j c = hi' i j c) (l : j ≤ i → ∀ c, lo i j c = lo' i j c) :
    Rnd2aDefs.absEntry M cx hi (some lo) (some 0) ncol i j =
      Rnd2aDefs.absEntry M cx hi' (some lo') (some 0) ncol i j := by
  unfold Rnd2aDefs.absEntry
  by_cases hs : Rnd2aDefs.absStored (some 0) ncol i j
  · have hji : j ≤ i := by
      have := hs.2
      change (j : ℤ) ≤ i + 0 at this
      omega
    rw [if_pos hs, if_pos hs]
    simp only [h hji, l hji]
  · rw [if_neg hs, if_neg hs]

/-- The lower triangle of the words (without the imaginary part of the diagonal) and its mirror image. -/
def mirror (cx : Bool) (W : Rnd2aDefs.Words) : Rnd2aDefs.Words :=
  fun i j c => if j ≤ i then Rnd2bDefs.zeroDiagImag cx W i j c
    else (if c = 1 then (W j i c).neg else W j i c)

def mirrorRad (W : Rnd2aDefs.Words) : Rnd2aDefs.Words := fun i j c => if j ≤ i then W i j c else W j i c

/-- **`form_below_ball`** (lines 455-480; page `front.md`). If the words of the result in the lower triangle are
finite, then the matrix they stand for lies below every Hermitian matrix that the ball encloses; its diagonal is real
with `|l| ≤ u |h|`; outside the diagonal the words are those of the ball; `|l| ≤ 2u |h|` in the lower triangle.
`hO`: the facts on the card library (`add_rd`) of the old proofs. `hn`: the block sizes of `abs_sums` in 32 bits
(page, `abs_sums`, Assumes: memory). `hL6`:
`clamp` of line 477 hands on "not a number" (L6). `hFrexp`, `hL11`: `torch.frexp` splits `v = m * 2 ^ e` with
`1/2 ≤ m < 1` (`front.md`, `pow2_exponent`); both halves are L11 (`Assumptions.md`, section 8). The
proof takes the supporting theorem on these lines, which is stated for that exponent; the page's claim itself does not need
`hL11`. The changes of the arrays of the ball (the function works in them) are not modelled. -/
theorem form_below_ball.contract (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (clampNaN : Float64Val) (hL6 : clampNaN = .nan) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {k : Kind} {n : ℕ} (hn : n + 256 < 2 ^ 32) (ball : BallMat k n n) (n_add : ℕ)
    (weights : Option (ℕ × (ℕ → Float64Val))) (res : PairMat k n n × Float64Val)
    (hres : res ∈ form_below_ball M Lb clampNaN frexpExp ball n_add weights)
    (hfin : res.1.LowerFin) :
    (∀ i, part (res.1 i i).hi 1 = float64Zero ∧ part (res.1 i i).lo 1 = float64Zero ∧
      (res.1 i i).val.im = 0 ∧ (res.1 i i).Low u) ∧
    (∀ i j, i ≠ j → res.1 i j = PairOf.ofBall (ball i j)) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℂ, X.IsHermitian → (∀ i j, j ≤ i → (ball i j).Encloses (X i j)) →
      (∀ x : Fin n → ℂ, Cells.qf res.1.herm x ≤ Cells.qf X x) ∧ (∀ i j, j ≤ i → (res.1 i j).Low (2 * u))) := by
  subst hL6
  obtain ⟨hrb, hr1⟩ := mem_form_below_ball M Lb frexpExp hFrexp hL11 ball n_add weights res hres
  set h0 := Rnd2bDefs.zeroDiagImag (isCx k) (hiWords ball) with hh0
  set l0 := Rnd2bDefs.zeroDiagImag (isCx k) (loWords ball) with hl0
  set rb := (fbbOld M Lb ball n_add weights).2 with hrbdef
  set out := (fbbOld M Lb ball n_add weights).1 with hout
  have eout : out = Rnd2bDefs.diagAddMat M Lb (fun i => i < n) rb Rnd2bDefs.minusOne ⟨h0, l0⟩ := rfl
  have ohi : ∀ i j c, out.hi i j c = if i = j ∧ c = 0 ∧ i < n then
      (Rnd2aDefs.diagAdd M Lb (h0 i j c, l0 i j c) (rb i) Rnd2bDefs.minusOne).1 else h0 i j c :=
    fun _ _ _ => by
      rw [eout]
      unfold Rnd2bDefs.diagAddMat
      dsimp only
      split_ifs <;> rfl
  have olo : ∀ i j c, out.lo i j c = if i = j ∧ c = 0 ∧ i < n then
      (Rnd2aDefs.diagAdd M Lb (h0 i j c, l0 i j c) (rb i) Rnd2bDefs.minusOne).2 else l0 i j c :=
    fun _ _ _ => by
      rw [eout]
      unfold Rnd2bDefs.diagAddMat
      dsimp only
      split_ifs <;> rfl
  have rent : ∀ i j : Fin n, res.1 i j = ⟨num k (out.hi i j), num k (out.lo i j)⟩ :=
    fun i j => by rw [hr1]; rfl
  -- the words of the input
  have hiw : ∀ (i j : Fin n) c, hiWords ball i j c = part (ball i j).hi c := fun i j c => by
    unfold hiWords; rw [words_apply]
  have low : ∀ (i j : Fin n) c, loWords ball i j c = part (ball i j).lo c := fun i j c => by
    unfold loWords; rw [words_apply]
  have radw : ∀ i j : Fin n, radWords ball i j 0 = (ball i j).rad := fun i j => by
    unfold radWords; rw [words_apply, if_pos rfl]
  have h0off : ∀ i j c, ¬ (i = j ∧ c = 1) → h0 i j c = hiWords ball i j c ∧ l0 i j c = loWords ball i j c := by
    intro i j c h
    have : ¬ (isCx k = true ∧ i = j ∧ c = 1) := fun hh => h hh.2
    exact ⟨by rw [hh0]; exact if_neg this, by rw [hl0]; exact if_neg this⟩
  have h0diag : ∀ i : Fin n, h0 i i 1 = float64Zero ∧ l0 i i 1 = float64Zero := by
    intro i
    cases k with
    | real =>
      have a : hiWords ball i i 1 = float64Zero := by rw [hiw]; rfl
      have b : loWords ball i i 1 = float64Zero := by rw [low]; rfl
      have : ¬ (isCx .real = true ∧ (i : ℕ) = i ∧ 1 = 1) := by simp [isCx]
      exact ⟨by rw [hh0]; exact (if_neg this).trans a, by rw [hl0]; exact (if_neg this).trans b⟩
    | complex =>
      have : isCx .complex = true ∧ (i : ℕ) = i ∧ 1 = 1 := ⟨rfl, rfl, rfl⟩
      exact ⟨by rw [hh0]; exact if_pos this, by rw [hl0]; exact if_pos this⟩
  have odiag1 : ∀ i : Fin n, out.hi i i 1 = float64Zero ∧ out.lo i i 1 = float64Zero := by
    intro i
    have hc : ¬ ((i : ℕ) = i ∧ (1 : ℕ) = 0 ∧ (i : ℕ) < n) := by omega
    rw [ohi, olo, if_neg hc, if_neg hc]
    exact h0diag i
  -- finite words of the result
  have ofin : ∀ i j : Fin n, j ≤ i → ∀ c < Rnd2aDefs.nParts (isCx k),
      (out.hi i j c).IsFin ∧ (out.lo i j c).IsFin := by
    intro i j hji c hc
    have h := hfin i j hji
    rw [rent] at h
    have a := fin_num h.1
    have b := fin_num h.2
    cases k with
    | real =>
      have : c = 0 := by rw [nParts_isCx_real] at hc; omega
      subst this; exact ⟨a.1, b.1⟩
    | complex =>
      rw [nParts_isCx_complex] at hc
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · exact ⟨a.1, b.1⟩
      · exact ⟨a.2 rfl, b.2 rfl⟩
  have npos : 0 < Rnd2aDefs.nParts (isCx k) := by unfold Rnd2aDefs.nParts; split <;> omega
  -- the diagonal of the result
  have odiag0 : ∀ i : Fin n, (out.hi i i 0).IsFin ∧ (out.lo i i 0).IsFin ∧ (h0 i i 0).IsFin ∧ (l0 i i 0).IsFin ∧
      |(out.lo i i 0).val| ≤ u * |(out.hi i i 0).val| := by
    intro i
    have f := ofin i i le_rfl 0 npos
    have hc : (i : ℕ) = i ∧ (0 : ℕ) = 0 ∧ (i : ℕ) < n := ⟨rfl, rfl, i.2⟩
    have e1 := ohi i i 0
    have e2 := olo i i 0
    rw [if_pos hc] at e1 e2
    have f' := f
    rw [e1, e2] at f'
    have s := NSOrbit.LapRnd121Asm.diagAdd_spec hO (h0 i i 0, l0 i i 0) (rb i) f'.1 f'.2
    refine ⟨f.1, f.2, s.1, s.2.1, ?_⟩
    rw [e1, e2]
    exact low_rel M _ _ f'.1 f'.2
  have dim0 : ∀ i < n, (Rnd2bDefs.entryValue (isCx k) (fun c => (out.hi i i c, out.lo i i c))).im = 0 := by
    intro i hi
    have z := odiag1 ⟨i, hi⟩
    dsimp only at z
    show (if isCx k then (out.hi i i 1).val + (out.lo i i 1).val else 0) = 0
    rw [z.1, z.2]
    simp [float64Zero, Float64Val.val]
  have offw : ∀ i j : Fin n, i ≠ j → ∀ c, out.hi i j c = hiWords ball i j c ∧ out.lo i j c = loWords ball i j c := by
    intro i j hij c
    have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have hc : ¬ ((i : ℕ) = j ∧ c = 0 ∧ (i : ℕ) < n) := fun h => hv h.1
    rw [ohi, olo, if_neg hc, if_neg hc]
    exact h0off i j c fun h => hv h.1
  have off : ∀ i j : Fin n, i ≠ j → res.1 i j = PairOf.ofBall (ball i j) := by
    intro i j hij
    have e1 : out.hi i j = part (ball i j).hi := funext fun c => by rw [(offw i j hij c).1, hiw]
    have e2 : out.lo i j = part (ball i j).lo := funext fun c => by rw [(offw i j hij c).2, low]
    rw [rent, e1, e2, num_part, num_part]
    rfl
  refine ⟨fun i => ?_, off, fun X hX henc => ?_⟩
  · rw [rent]
    have e1 : part (num k (out.hi i i)) 1 = float64Zero := by
      cases k
      · rfl
      · exact (odiag1 i).1
    have e2 : part (num k (out.lo i i)) 1 = float64Zero := by
      cases k
      · rfl
      · exact (odiag1 i).2
    refine ⟨e1, e2, ?_, low_mk _ _ fun c hc => fun _ => ?_⟩
    · rw [val_pair]; exact dim0 i i.2
    · by_cases h0c : c = 0
      · subst h0c
        exact ⟨(odiag0 i).2.1, (odiag0 i).2.2.2.2⟩
      · have : c = 1 := by
          have : Rnd2aDefs.nParts (isCx k) ≤ 2 := by unfold Rnd2aDefs.nParts; split <;> omega
          omega
        subst this
        rw [(odiag1 i).1, (odiag1 i).2]
        exact ⟨trivial, by simp [float64Zero, Float64Val.val]⟩
  -- the radii of the lower triangle are finite (test of line 478)
  have radfin : ∀ i j : Fin n, j ≤ i → ((ball i j).rad).IsFin := by
    intro i j hji
    have hf := hrb i i.2
    have key : ∃ (w s1 c : Float64Val), NonNegOrInf w ∧ NonNegOrInf s1 ∧ NonNegOrInf c ∧
        ∃ iw : ℕ → Float64Val, (∀ a, NonNegOrInf (iw a)) ∧
        rb i = Rnd2bDefs.fClampMin (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ)))
          (M.mul_rn (M.mul_rn (M.mul_rn w (M.add_rn
            (Rnd2aDefs.absSumsSame M false (radWords ball) none n (some iw) (some 0) Rnd2bDefs.zeroVec i)
            (M.mul_rn s1 c))) Rnd2aDefs.sumFactor) Rnd2aDefs.sumFactor) := by
      refine ⟨_, _, _, nn_exactPow2 _, ?_, ?_, _, fun _ => nn_exactPow2 _, rfl⟩
      · split
        · exact nonNegOrInf_zero
        · exact absSumsSame_nn M _ _ _ n _ (fun _ => nn_exactPow2 _) _ _
      · have a : NonNegOrInf float64Pow2Neg103 :=
          nonNegOrInf_of_fin trivial (by simp [float64Pow2Neg103, Float64Val.val])
        have b : NonNegOrInf (Rnd2aDefs.f64 (n_add : ℝ)) := by
          unfold Rnd2aDefs.f64
          split
          · exact nonNegOrInf_of_fin trivial (by simp [Float64Val.val])
          · exact ⟨by simp, fun h => h.elim⟩
        exact Common.nonNegOrInf_mul_rn M a b
    obtain ⟨w, s1, c, nw, ns, nc, iw, niw, e⟩ := key
    set S := Rnd2aDefs.absSumsSame M false (radWords ball) none n (some iw) (some 0) Rnd2bDefs.zeroVec i with hS
    have nS : NonNegOrInf S := absSumsSame_nn M _ _ _ n iw niw _ _
    have nsf : NonNegOrInf Rnd2aDefs.sumFactor := by
      unfold Rnd2aDefs.sumFactor Rnd2aDefs.f64
      split
      · exact nonNegOrInf_of_fin trivial (by simp [Float64Val.val]; positivity)
      · exact ⟨by simp, fun h => h.elim⟩
    set t := M.mul_rn (M.mul_rn (M.mul_rn w (M.add_rn S (M.mul_rn s1 c))) Rnd2aDefs.sumFactor)
      Rnd2aDefs.sumFactor with ht
    have nt : NonNegOrInf t :=
      Common.nonNegOrInf_mul_rn M (Common.nonNegOrInf_mul_rn M (Common.nonNegOrInf_mul_rn M nw
        (nonNegOrInf_add_rn M nS (Common.nonNegOrInf_mul_rn M ns nc))) nsf) nsf
    have tf : t.IsFin := by
      rw [e] at hf
      unfold Rnd2bDefs.fClampMin at hf
      have lofin : (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ))).IsFin := by
        unfold Rnd2aDefs.f64
        rw [dif_pos (RoundingBallsAux.isFloat64_zpow (-600) (by norm_num) (by norm_num))]
        trivial
      obtain ⟨v, hv, ev⟩ := NSOrbit.LapRnd119Main.isFin_fin lofin
      rw [ev] at hf
      generalize t = y at hf nt ⊢
      cases y with
      | finite a ha => trivial
      | posInf => simp [Rnd2bDefs.fMax, Float64Val.IsFin] at hf
      | negInf => exact absurd rfl nt.1
      | nan => simp [Rnd2bDefs.fMax, Float64Val.IsFin] at hf
    have Sf : S.IsFin := by
      have h1 := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ tf).1
      have h2 := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ h1).1
      have h3 := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ h2).2.1
      exact (NSOrbit.LapRnd147Aux1.add_fin M _ _ h3).1
    rw [hS] at Sf
    unfold Rnd2aDefs.absSumsSame at Sf
    have rowf := NSOrbit.LapRnd118F.col_back M Sf
    have h := row_back_w M rowf j j.2 (not_skip_lower hn i.2 hji)
      (NSOrbit.LapRnd118F.stored_tri hji j.2)
    have := (h 0 (by decide)).1
    rwa [radw] at this
  -- the mirrored ball of the supporting theorem
  set B' : Rnd2bDefs.BallMat := ⟨mirror (isCx k) (hiWords ball), mirror (isCx k) (loWords ball),
    mirrorRad (radWords ball)⟩ with hB'
  set X' : ℕ → ℕ → ℂ := fun i j => if h : i < n ∧ j < n then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 with hX'
  have Xv : ∀ i j : Fin n, X' i j = X i j := fun i j => by
    simp only [hX']; rw [dif_pos ⟨i.2, j.2⟩]
  have Xh : ∀ i j : Fin n, X j i = starRingEnd ℂ (X i j) := fun i j => (hX.apply j i).symm
  -- what the mirrored ball says on a place of the lower triangle
  have lowerC : ∀ i j : Fin n, j ≤ i →
      (∀ c < Rnd2aDefs.nParts (isCx k), (B'.hi i j c).IsFin ∧ (B'.lo i j c).IsFin) ∧
      (B'.rad i j 0).IsFin ∧ 0 ≤ (B'.rad i j 0).val ∧
      ‖X i j - Rnd2bDefs.entryValue (isCx k) (fun c => (B'.hi i j c, B'.lo i j c))‖ ≤ (B'.rad i j 0).val := by
    intro i j hji
    have hjiv : (j : ℕ) ≤ i := hji
    have erad : B'.rad i j 0 = (ball i j).rad := by
      show mirrorRad (radWords ball) i j 0 = _
      unfold mirrorRad
      rw [if_pos hjiv, radw]
    have facts := ball_facts (henc i j hji) (radfin i j hji)
    have ew : ∀ c, B'.hi i j c = h0 i j c ∧ B'.lo i j c = l0 i j c := by
      intro c
      show mirror (isCx k) (hiWords ball) i j c = _ ∧ mirror (isCx k) (loWords ball) i j c = _
      unfold mirror
      rw [if_pos hjiv, if_pos hjiv]
      exact ⟨rfl, rfl⟩
    have fins : ∀ c < Rnd2aDefs.nParts (isCx k), (B'.hi i j c).IsFin ∧ (B'.lo i j c).IsFin := by
      intro c hc
      rw [(ew c).1, (ew c).2]
      by_cases hij : i = j
      · subst hij
        rcases (show c = 0 ∨ c = 1 by
          have : Rnd2aDefs.nParts (isCx k) ≤ 2 := by unfold Rnd2aDefs.nParts; split <;> omega
          omega) with rfl | rfl
        · exact ⟨(odiag0 i).2.2.1, (odiag0 i).2.2.2.1⟩
        · rw [(h0diag i).1, (h0diag i).2]; exact ⟨trivial, trivial⟩
      · have o := ofin i j hji c hc
        have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        rw [(offw i j hij c).1, (offw i j hij c).2] at o
        rw [(h0off i j c fun h => hv h.1).1, (h0off i j c fun h => hv h.1).2]
        exact o
    refine ⟨fins, by rw [erad]; exact radfin i j hji, by rw [erad]; exact facts.1, ?_⟩
    rw [erad]
    by_cases hij : i = j
    · subst hij
      have hf0 := (fins 0 npos).1
      rw [(ew 0).1] at hf0
      have eh : h0 i i 0 = part (ball i i).hi 0 := by rw [(h0off i i 0 (by omega)).1, hiw]
      have el : l0 i i 0 = part (ball i i).lo 0 := by rw [(h0off i i 0 (by omega)).2, low]
      have re := facts.2.2.1 (by rwa [eh] at hf0)
      have xim : (X i i).im = 0 := by
        have h := Xh i i
        have := congrArg Complex.im h
        rw [Complex.conj_im] at this
        linarith
      have ev : X i i - Rnd2bDefs.entryValue (isCx k) (fun c => (B'.hi i i c, B'.lo i i c)) =
          (((X i i).re - ((part (ball i i).hi 0).val + (part (ball i i).lo 0).val) : ℝ) : ℂ) := by
        have v1 : (B'.hi i i 1).val = 0 := by rw [(ew 1).1, (h0diag i).1]; rfl
        have v2 : (B'.lo i i 1).val = 0 := by rw [(ew 1).2, (h0diag i).2]; rfl
        apply Complex.ext
        · simp only [Rnd2bDefs.entryValue, Complex.sub_re, Complex.ofReal_re, (ew 0).1, (ew 0).2, eh, el]
        · simp [Rnd2bDefs.entryValue, v1, v2, xim]
      rw [ev, Complex.norm_real, Real.norm_eq_abs]
      exact re
    · have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      have eh : ∀ c, B'.hi i j c = part (ball i j).hi c := fun c => by
        rw [(ew c).1, (h0off i j c fun h => hv h.1).1, hiw]
      have el : ∀ c, B'.lo i j c = part (ball i j).lo c := fun c => by
        rw [(ew c).2, (h0off i j c fun h => hv h.1).2, low]
      have h4 := facts.2.2.2 (by have := (fins 0 npos).1; rwa [eh] at this) (fun hcx => by
        have := (fins 1 (by unfold Rnd2aDefs.nParts; rw [if_pos hcx]; omega)).1
        rwa [eh] at this)
      have ev : (PairOf.ofBall (ball i j)).val =
          Rnd2bDefs.entryValue (isCx k) (fun c => (B'.hi i j c, B'.lo i j c)) := by
        have := val_pair k (part (ball i j).hi) (part (ball i j).lo)
        rw [num_part, num_part] at this
        refine this.trans ?_
        congr 1
        funext c
        rw [eh, el]
      rwa [ev] at h4
  have cont : B'.Contains (isCx k) n X' := by
    intro i hi j hj
    set a : Fin n := ⟨i, hi⟩ with ha
    set b : Fin n := ⟨j, hj⟩ with hb
    have p1 : 1 < Rnd2aDefs.nParts (isCx k) ↔ isCx k = true := by
      unfold Rnd2aDefs.nParts; cases isCx k <;> simp
    have Xab : X' i j = X a b := Xv a b
    rw [Xab]
    by_cases hji : j ≤ i
    · obtain ⟨f, r1, r2, r3⟩ := lowerC a b hji
      exact ⟨(f 0 npos).1, (f 0 npos).2, fun hcx => f 1 (p1.2 hcx), r1, r2, r3⟩
    · have hlt : i < j := by omega
      obtain ⟨f, r1, r2, r3⟩ := lowerC b a (le_of_lt hlt)
      have mh : ∀ (W : Rnd2aDefs.Words) c, mirror (isCx k) W i j c =
          if c = 1 then (mirror (isCx k) W j i c).neg else mirror (isCx k) W j i c := by
        intro W c
        have d : ¬ (isCx k = true ∧ j = i ∧ c = 1) := by omega
        have e : mirror (isCx k) W j i c = W j i c := by
          unfold mirror Rnd2bDefs.zeroDiagImag
          rw [if_pos hlt.le, if_neg d]
        rw [e]
        unfold mirror
        rw [if_neg hji]
      have er : B'.rad i j 0 = B'.rad j i 0 := by
        show mirrorRad _ i j 0 = mirrorRad _ j i 0
        unfold mirrorRad
        rw [if_neg hji, if_pos hlt.le]
      have h0c : (0 : ℕ) ≠ 1 := by norm_num
      have eh0 : B'.hi i j 0 = B'.hi j i 0 := (mh _ 0).trans (if_neg h0c)
      have el0 : B'.lo i j 0 = B'.lo j i 0 := (mh _ 0).trans (if_neg h0c)
      have eh1 : B'.hi i j 1 = (B'.hi j i 1).neg := (mh _ 1).trans (if_pos rfl)
      have el1 : B'.lo i j 1 = (B'.lo j i 1).neg := (mh _ 1).trans (if_pos rfl)
      refine ⟨by rw [eh0]; exact (f 0 npos).1, by rw [el0]; exact (f 0 npos).2,
        fun hcx => by rw [eh1, el1]; exact ⟨neg_fin (f 1 (p1.2 hcx)).1, neg_fin (f 1 (p1.2 hcx)).2⟩,
        by rw [er]; exact r1, by rw [er]; exact r2, ?_⟩
      have ev : Rnd2bDefs.entryValue (isCx k) (fun c => (B'.hi i j c, B'.lo i j c)) =
          starRingEnd ℂ (Rnd2bDefs.entryValue (isCx k) (fun c => (B'.hi j i c, B'.lo j i c))) := by
        apply Complex.ext
        · simp only [Rnd2bDefs.entryValue, Complex.conj_re, eh0, el0]
        · simp only [Rnd2bDefs.entryValue, Complex.conj_im, eh1, el1, neg_val]
          split <;> ring
      rw [er, ev, Xh b a, ← map_sub, Complex.norm_conj]
      exact r3
  have Xherm : ∀ i < n, ∀ j < n, X' j i = starRingEnd ℂ (X' i j) := by
    intro i hi j hj
    have h := Xh ⟨i, hi⟩ ⟨j, hj⟩
    rw [← Xv, ← Xv] at h
    exact h
  -- the old model on the mirrored ball gives the same lower triangle
  have mlow : ∀ (W : Rnd2aDefs.Words) i j c, j ≤ i →
      Rnd2bDefs.zeroDiagImag (isCx k) (mirror (isCx k) W) i j c = Rnd2bDefs.zeroDiagImag (isCx k) W i j c := by
    intro W i j c hji
    unfold Rnd2bDefs.zeroDiagImag mirror
    by_cases hd : isCx k = true ∧ i = j ∧ c = 1
    · rw [if_pos hd, if_pos hd]
    · rw [if_neg hd, if_neg hd, if_pos hji]
      unfold Rnd2bDefs.zeroDiagImag
      rw [if_neg hd]
  have S0eq : ∀ (w : Option (ℕ → Float64Val)) (r : ℕ → Float64Val),
      Rnd2aDefs.absSumsSame M false (mirrorRad (radWords ball)) none n w (some 0) r =
        Rnd2aDefs.absSumsSame M false (radWords ball) none n w (some 0) r := fun w r => by
    refine absSumsSame_congr M false _ _ _ _ n w r fun ncol i j => ?_
    refine absEntry_congr M false _ _ ncol i j fun hji c => ?_
    unfold mirrorRad
    rw [if_pos hji]
  have S1eq : ∀ (w : Option (ℕ → Float64Val)) (r : ℕ → Float64Val),
      Rnd2aDefs.absSumsSame M (isCx k) (Rnd2bDefs.zeroDiagImag (isCx k) (mirror (isCx k) (hiWords ball)))
          (some (Rnd2bDefs.zeroDiagImag (isCx k) (mirror (isCx k) (loWords ball)))) n w (some 0) r =
        Rnd2aDefs.absSumsSame M (isCx k) (Rnd2bDefs.zeroDiagImag (isCx k) (hiWords ball))
          (some (Rnd2bDefs.zeroDiagImag (isCx k) (loWords ball))) n w (some 0) r := fun w r => by
    refine absSumsSame_congr M _ _ _ _ _ n w r fun ncol i j => ?_
    exact absEntry_congr' M _ _ _ _ _ ncol i j (fun hji c => mlow _ i j c hji) fun hji c => mlow _ i j c hji
  have sc : ∀ i, Rnd2bDefs.zeroDiagImag (isCx k) (mirror (isCx k) (hiWords ball)) i i 0 =
      Rnd2bDefs.zeroDiagImag (isCx k) (hiWords ball) i i 0 := fun i => mlow _ i i 0 le_rfl
  have rb' : (Rnd2bDefs.formBelowBall M Lb (isCx k) n n_add B' (shiftWeights weights)).2 = rb := by
    rw [hrbdef]
    unfold fbbOld Rnd2bDefs.formBelowBall
    simp only [hB', S0eq, S1eq, sc]
  set out' := (Rnd2bDefs.formBelowBall M Lb (isCx k) n n_add B' (shiftWeights weights)).1 with hout'
  have eout' : out' = Rnd2bDefs.diagAddMat M Lb (fun i => i < n) rb Rnd2bDefs.minusOne
      ⟨Rnd2bDefs.zeroDiagImag (isCx k) B'.hi, Rnd2bDefs.zeroDiagImag (isCx k) B'.lo⟩ := by
    rw [← rb']; rfl
  have same : ∀ i j, j ≤ i → ∀ c, out'.hi i j c = out.hi i j c ∧ out'.lo i j c = out.lo i j c := by
    intro i j hji c
    have a : Rnd2bDefs.zeroDiagImag (isCx k) B'.hi i j c = h0 i j c := mlow _ i j c hji
    have b : Rnd2bDefs.zeroDiagImag (isCx k) B'.lo i j c = l0 i j c := mlow _ i j c hji
    rw [eout', ohi, olo]
    simp only [Rnd2bDefs.diagAddMat, a, b]
    refine ⟨?_, ?_⟩ <;> trivial
  have sameE : ∀ i j, j ≤ i → out'.entry i j = out.entry i j := fun i j hji => funext fun c => by
    unfold Rnd2bDefs.PairMat.entry
    rw [(same i j hji c).1, (same i j hji c).2]
  have hermE : ∀ i j, Rnd2bDefs.PairMat.herm (isCx k) out' i j = Rnd2bDefs.PairMat.herm (isCx k) out i j := by
    intro i j
    unfold Rnd2bDefs.PairMat.herm
    split
    · rename_i h; rw [sameE i j h]
    · rename_i h; rw [sameE j i (by omega)]
  refine ⟨fun x => ?_, fun i j hji => ?_⟩
  · set x' : ℕ → ℂ := fun i => if h : i < n then x ⟨i, h⟩ else 0 with hx'
    have xv : ∀ i : Fin n, x' i = x i := fun i => by simp only [hx']; rw [dif_pos i.2]
    have h := NSOrbit.rnd_140 M Lb (isCx k) n n_add B' (shiftWeights weights) X' x' hO hn cont Xherm
      (fun i hi => by rw [rb']; exact hrb i hi)
      (fun i hi => by
        rw [← hout', (same i i le_rfl 0).1, (same i i le_rfl 0).2]
        exact ⟨(odiag0 ⟨i, hi⟩).1, (odiag0 ⟨i, hi⟩).2.1⟩)
    rw [← hout'] at h
    have e1 : Rnd2bDefs.formVal n (out'.herm (isCx k)) x' = Cells.qf res.1.herm x := by
      refine formVal_eq_qf _ _ (fun i j => ?_) x x' xv
      rw [hermE, hr1]
      exact herm_eq out.hi out.lo dim0 i j
    have e2 : Rnd2bDefs.formVal n X' x' = Cells.qf X x := formVal_eq_qf _ _ Xv x x' xv
    rwa [e1, e2] at h
  · rcases eq_or_lt_of_le hji with e | hlt
    · subst e
      have h : (res.1 j j).Low u := by
        rw [rent]
        refine low_mk _ _ fun c hc => fun _ => ?_
        by_cases h0c : c = 0
        · subst h0c
          exact ⟨(odiag0 j).2.1, (odiag0 j).2.2.2.2⟩
        · have : c = 1 := by
            have : Rnd2aDefs.nParts (isCx k) ≤ 2 := by unfold Rnd2aDefs.nParts; split <;> omega
            omega
          subst this
          rw [(odiag1 j).1, (odiag1 j).2]
          exact ⟨trivial, by simp [float64Zero, Float64Val.val]⟩
      have uu : u ≤ 2 * u := le_mul_of_one_le_left u_nonneg one_le_two
      rw [rent] at h ⊢
      refine low_mk _ _ fun c hc => ?_
      cases k with
      | real =>
        have : c = 0 := by rw [nParts_isCx_real] at hc; omega
        subst this
        exact LowWord.mono uu h
      | complex =>
        rw [nParts_isCx_complex] at hc
        rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · exact LowWord.mono uu h.1
        · exact LowWord.mono uu h.2
    · have e : res.1 i j = ⟨num k (part (ball i j).hi), num k (part (ball i j).lo)⟩ := by
        rw [off i j (ne_of_gt hlt), num_part, num_part]; rfl
      rw [e]
      exact low_mk _ _ fun c _ => fun hh => (ball_facts (henc i j hji) (radfin i j hji)).2.1 c hh

end arith.front

namespace arith.front

/-! ## 5. `gram_lower_bound` (lines 421-452) -/

/-- Column `i` of `A` as the row that `to_integers` reads (`rows_of_op(A, 'H')` hands over the rows of `A^T`). -/
noncomputable def colRow {k : Kind} {m n : ℕ} (A : PairMat k m n) (i : ℕ) : Rnd2aDefs.Row where
  cx := isCx k
  inner := m
  hi := fun a => if h : a / Rnd2aDefs.nParts (isCx k) < m ∧ i < n then
    part (A ⟨a / Rnd2aDefs.nParts (isCx k), h.1⟩ ⟨i, h.2⟩).hi (a % Rnd2aDefs.nParts (isCx k)) else float64Zero
  lo := some fun a => if h : a / Rnd2aDefs.nParts (isCx k) < m ∧ i < n then
    part (A ⟨a / Rnd2aDefs.nParts (isCx k), h.1⟩ ⟨i, h.2⟩).lo (a % Rnd2aDefs.nParts (isCx k)) else float64Zero
  innerExp := none
  innerSign := 1

/-- The pair `E` as words. -/
noncomputable def pairWords {k : Kind} {n : ℕ} (E : PairMat k n n) : Rnd2bDefs.PairMat :=
  ⟨words fun i j => part (E i j).hi, words fun i j => part (E i j).lo⟩

/-- The integers of column `i`, as the first factor (`left`, line 431, with `conj` for complex numbers). -/
noncomputable def leftInts (M : ArithModel) (Lb : ArithLibsV5) {k : Kind} {m n : ℕ} (A : PairMat k m n)
    (bits i : ℕ) : Rnd2aDefs.RowInts :=
  Rnd2aDefs.toIntegers M Lb (colRow A i) bits none false (isCx k)

/-- The integers of column `i`, as the second factor (`right`, line 432). -/
noncomputable def rightInts (M : ArithModel) (Lb : ArithLibsV5) {k : Kind} {m n : ℕ} (A : PairMat k m n)
    (bits i : ℕ) : Rnd2aDefs.RowInts :=
  if isCx k then Rnd2aDefs.toIntegers M Lb (colRow A i) bits none false false else leftInts M Lb A bits i

/-- The entry of `E` that is added to the product (nothing if `E` is absent). -/
noncomputable def gramC {k : Kind} {n : ℕ} (E : Option (PairMat k n n)) : ℕ → ℕ → Rnd2aDefs.PairEntry :=
  match E.map pairWords with
  | none => fun _ _ => Rnd2aDefs.zeroEntry
  | some em => em.entry

/-- No kernel of the call reports: `to_integers` of every column, and the product at every place of the lower
triangle. The function itself does not read the fault word. -/
def gramNoFault (M : ArithModel) (Lb : ArithLibsV5) (P : Rnd2aDefs.ModuliPlan) {k : Kind} {m n : ℕ}
    (A : PairMat k m n) (E : Option (PairMat k n n)) (bits : ℕ) : Prop :=
  ∀ i < n, Rnd2aDefs.ToIntegersNoReport M Lb (colRow A i) bits none ∧
    ∀ j ≤ i, ∀ c < Rnd2aDefs.nParts (isCx k),
      ¬ (Rnd2aDefs.productOfIntegers M Lb P (leftInts M Lb A bits i) (rightInts M Lb A bits j)
          ((leftInts M Lb A bits i).residues P) ((rightInts M Lb A bits j).residues P) float64One
          (gramC E i j) c).fail

/-- The output of one call. -/
structure GramOut (k : Kind) (n : ℕ) where
  /-- The pair `(Mh, Ml)` of line 452. -/
  mat : PairMat k n n
  /-- No fault bit was set by the call. -/
  noFault : Prop

/-- Lines 431-451 with `pe` for `pow2_exponent`: integers of the columns of `A` (431-432), `E + A^H A` in the lower
triangle (434), error bounds (435), scales (436-438), row sums (439-442), shift (447-449), subtraction from the
diagonal (451). With `clampNaN = nan` the steps are those of
`Rnd2bDefs.gramLowerBound` of the old models. -/
noncomputable def gramSteps (clampNaN : Float64Val) (pe : Float64Val → ℤ) (M : ArithModel) (Lb : ArithLibsV5) (sites : Fin 4 → ℕ)
    (cx : Bool) (n bits nAdd : ℕ) (plan : Rnd2aDefs.ModuliPlan) (rowA : ℕ → Rnd2aDefs.Row)
    (E : Option Rnd2bDefs.PairMat) : Rnd2bDefs.PairMat × (ℕ → Float64Val) :=
  let left := fun i => Rnd2aDefs.toIntegers M Lb (rowA i) bits none false cx
  let right := fun i => if cx then Rnd2aDefs.toIntegers M Lb (rowA i) bits none false false else left i
  let C := match E with | none => fun _ _ => Rnd2aDefs.zeroEntry | some em => em.entry
  let out := fun i j c => Rnd2aDefs.productOfIntegers M Lb plan (left i) (right j)
    ((left i).residues plan) ((right j).residues plan) float64One (C i j) c
  let Mh := fun i j c => (out i j c).outHi; let Ml := fun i j c => (out i j c).outLo
  let B := fun i => Rnd2aDefs.errorBound M (left i) (right i) float64One
  let ew := fun i => pe (Rnd2bDefs.fMax (left i).norm (M.sqrt_rn (Mh i i 0).abs))
  let w := fun i => Rnd2bDefs.exactPow2 (ew i); let iw := fun i => Rnd2bDefs.exactPow2 (-ew i)
  let S0 := Rnd2aDefs.absSumsSame M cx Mh (some Ml) n (some iw) (some 0) Rnd2bDefs.zeroVec
  let S1 := match E with
    | none => Rnd2bDefs.zeroVec
    | some em => Rnd2aDefs.absSumsSame M cx em.hi (some em.lo) n (some iw) (some 0) Rnd2bDefs.zeroVec
  let wt := fun s v => Rnd2bDefs.cardSum Lb s n fun j => M.mul_rn (v j) (iw j)
  let c0 := M.mul_rn float64Pow2Neg104 (Rnd2aDefs.f64 ((1 + 2 * nAdd : ℕ) : ℝ))
  let shift := fun i =>
    let bi := B i
    let t1 := M.add_rn (M.mul_rn bi.1 (wt (sites 0) fun j => (B j).2.1))
      (M.mul_rn bi.2.1 (wt (sites 1) fun j => (B j).1))
    let t2 := M.add_rn t1 (M.mul_rn bi.2.2.1 (wt (sites 2) fun j => (B j).2.2.2))
    let t3 := M.add_rn t2 (M.mul_rn bi.2.2.2 (wt (sites 3) fun j => (B j).2.2.1))
    let t4 := M.add_rn t3 (M.mul_rn (S0 i) c0)
    let t5 := M.add_rn t4 (M.mul_rn (S1 i) JoinSec5B.float64Pow2Neg145)
    clampMin clampNaN (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ)))
      (M.mul_rn (M.mul_rn (M.mul_rn (w i) t5) Rnd2aDefs.sumFactor) Rnd2aDefs.sumFactor)
  (Rnd2bDefs.diagAddMat M Lb (fun i => i < n) shift Rnd2bDefs.minusOne ⟨Mh, Ml⟩, shift)

/-- With L6 (`clamp` hands on "not a number") these are the steps of the old model. -/
lemma gramSteps_eq : gramSteps .nan Rnd2bDefs.pow2Exponent = Rnd2bDefs.gramLowerBound := by
  funext M Lb sites cx n bits nAdd plan rowA E
  simp only [gramSteps, clampMin_nan]
  rfl

/-- `gram_lower_bound` (lines 421-452). `clampNaN`: what `clamp` of line 449 gives for "not a number", as in
`form_below_ball`. `frexpExp`: as in `pow2_exponent`. The third result of line 452, a number that the caller stores
and never reads, is not modelled. -/
noncomputable def gram_lower_bound (M : ArithModel) (Lb : ArithLibsV5) (clampNaN : Float64Val) (frexpExp : ℝ → ℤ)
    {k : Kind} {m n : ℕ}
    (A : PairMat k m n) (E : Option (PairMat k n n)) (bits n_add : ℕ) : Prog (GramOut k n) := do
  -- 429: moduli_plan(2 * bits, cx), with the tests of its constructor
  let plan ← Prog.any fun p => Rnd2aDefs.moduliPlan (2 * bits) (isCx k) = some p
  Prog.require plan.Tests
  -- the four places of `torch.sum` of line 446
  let sites ← Prog.any fun _ : Fin 4 → ℕ => True
  -- 427-449 and 451
  let r := gramSteps clampNaN (pow2_exponent frexpExp) M Lb sites (isCx k) n bits n_add plan (colRow A) (E.map pairWords)
  -- 450: require(isfinite(shift).all())
  Prog.require (∀ i < n, (r.2 i).IsFin)
  -- 451: the shift is taken off (inside the model)
  pure ⟨mat k n n r.1.hi r.1.lo, gramNoFault M Lb plan A E bits⟩

/-- A result exists if the shifts are finite. -/
theorem gram_lower_bound.exists_result (M : ArithModel) (Lb : ArithLibsV5) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {k : Kind} {m n : ℕ}
    (A : PairMat k m n) (E : Option (PairMat k n n)) (bits n_add : ℕ) (plan : Rnd2aDefs.ModuliPlan)
    (hp : Rnd2aDefs.moduliPlan (2 * bits) (isCx k) = some plan) (ht : plan.Tests)
    (h : ∀ i < n, ((Rnd2bDefs.gramLowerBound M Lb (fun _ => 0) (isCx k) n bits n_add plan (colRow A)
      (E.map pairWords)).2 i).IsFin) :
    ∃ res, res ∈ gram_lower_bound M Lb .nan frexpExp A E bits n_add := by
  rw [← gramSteps_eq, ← pow2_exponent_eq frexpExp hFrexp hL11] at h
  refine ⟨⟨mat k n n (gramSteps .nan (pow2_exponent frexpExp) M Lb (fun _ => 0) (isCx k) n bits n_add plan (colRow A)
    (E.map pairWords)).1.hi (gramSteps .nan (pow2_exponent frexpExp) M Lb (fun _ => 0) (isCx k) n bits n_add plan
    (colRow A) (E.map pairWords)).1.lo, gramNoFault M Lb plan A E bits⟩, ?_⟩
  unfold gram_lower_bound
  exact ⟨plan, hp, (), ht, fun _ => 0, trivial, (), h, rfl⟩

/-- On the diagonal the imaginary part of the product of a column with itself is 0 (the case `alpha = 1` of the
lemma `core` of RND-136). -/
lemma gram_imag_zero (M : ArithModel) (Lb : ArithLibsV5) (P : Rnd2aDefs.ModuliPlan) (R : Rnd2aDefs.Row)
    (bits : ℕ) (C : Rnd2aDefs.PairEntry) (hO : OutsideFactsV5 M Lb) (hT : P.Tests) (hKinds : P.KindsOK)
    (hPc : P.cplx = true) (hcx : R.cx = true) (hsgn : R.innerSign = 1)
    (hNR : Rnd2aDefs.ToIntegersNoReport M Lb R bits none) (hPb : bits + bits ≤ P.bits)
    (hC1 : (C 1).1 = float64Zero) (hC2 : (C 1).2 = float64Zero)
    (hfail : ¬ (Rnd2aDefs.productOfIntegers M Lb P (Rnd2aDefs.toIntegers M Lb R bits none false true)
      (Rnd2aDefs.toIntegers M Lb R bits none false false)
      ((Rnd2aDefs.toIntegers M Lb R bits none false true).residues P)
      ((Rnd2aDefs.toIntegers M Lb R bits none false false).residues P) float64One C 1).fail) :
    (Rnd2aDefs.productOfIntegers M Lb P (Rnd2aDefs.toIntegers M Lb R bits none false true)
      (Rnd2aDefs.toIntegers M Lb R bits none false false)
      ((Rnd2aDefs.toIntegers M Lb R bits none false true).residues P)
      ((Rnd2aDefs.toIntegers M Lb R bits none false false).residues P) float64One C 1).outHi.val = 0 ∧
    (Rnd2aDefs.productOfIntegers M Lb P (Rnd2aDefs.toIntegers M Lb R bits none false true)
      (Rnd2aDefs.toIntegers M Lb R bits none false false)
      ((Rnd2aDefs.toIntegers M Lb R bits none false true).residues P)
      ((Rnd2aDefs.toIntegers M Lb R bits none false false).residues P) float64One C 1).outLo.val = 0 := by
  set s := Rnd2aDefs.rowExpOf M bits (Rnd2aDefs.rowNorm M Lb R) none with hsdef
  have eA : Rnd2aDefs.toIntegers M Lb R bits none false true =
      Rnd2aDefs.toIntegers M Lb R bits (some s) false true := rfl
  have eB : Rnd2aDefs.toIntegers M Lb R bits none false false =
      Rnd2aDefs.toIntegers M Lb R bits (some s) false false := rfl
  have hNR' : Rnd2aDefs.ToIntegersNoReport M Lb R bits (some s) := hNR
  rw [eA, eB] at hfail ⊢
  set A := Rnd2aDefs.toIntegers M Lb R bits (some s) false true with hA
  set B := Rnd2aDefs.toIntegers M Lb R bits (some s) false false with hB
  have hn : A.n = B.n := rfl
  have hint : A.intNorm = B.intNorm := rfl
  have hAr : A.rowExp = s := rfl
  have hBr : B.rowExp = s := rfl
  have hAi : A.inner = R.inner := rfl
  have h102 := rnd_102 M Lb R bits (some s) false false hO (Or.inl hsgn) hNR'
  have hI : B.intNorm.IsFin ∧ 0 ≤ B.intNorm.val ∧ B.intNorm.val ≤ (2 : ℝ) ^ bits :=
    ⟨h102.2.2.2.2.1, h102.2.2.2.2.2.1, h102.2.2.2.2.2.2.1⟩
  have hPlo : 48 ≤ P.bits := by
    have := hNR'.1
    omega
  have hs : -480 ≤ s ∧ s ≤ 480 := ⟨hNR'.2.2.2.2.2.1, hNR'.2.2.2.2.1⟩
  have hslotB : ∀ m < P.nMod, ∀ k, NSOrbit.LapRnd136Main.Slot P m (B.residues P m k)
      (if k < R.inner then B.n (2 * k) else 0) (if k < R.inner then B.n (2 * k + 1) else 0) := by
    intro m hm k
    exact NSOrbit.LapRnd136Main.slot_toInt M Lb R bits s false false hO (Or.inl hsgn) hNR' hcx P hKinds
      hT.2.1 hPc m hm k
  have hslotA : ∀ m < P.nMod, ∀ k, NSOrbit.LapRnd136Main.Slot P m (A.residues P m k)
      (if k < R.inner then B.n (2 * k) else 0) (if k < R.inner then -B.n (2 * k + 1) else 0) := by
    intro m hm k
    exact NSOrbit.LapRnd136Main.slot_toInt M Lb R bits s false true hO (Or.inl hsgn) hNR' hcx P hKinds
      hT.2.1 hPc m hm k
  set K := R.inner with hK
  set Na : ℕ → ℤ × ℤ := fun k => (B.n (2 * k), -B.n (2 * k + 1)) with hNa
  set Nb : ℕ → ℤ × ℤ := fun k => (B.n (2 * k), B.n (2 * k + 1)) with hNb
  have h256 := hT.2.1
  have hPhi := NSOrbit.LapRnd136Main.Pbits_le P hT
  have hres : ∀ m < P.nMod,
      let p := P.modulus m
      let j : ℤ := P.rootJ m
      let res := Rnd2aDefs.modularTile P (Rnd2aDefs.padded128 K) (A.residues P) (B.residues P)
      if P.cplx = false then
        res m 0 < p ∧ (res m 0 : ℤ) ≡ Rnd2aA.dotIntPart K Na Nb false [ZMOD (p : ℤ)]
      else if P.kind m = 1 then
        res m 0 < p ∧ res m 1 < p ∧
          (res m 0 : ℤ) ≡ Rnd2aA.dotIntPart K Na Nb false +
            j * Rnd2aA.dotIntPart K Na Nb true [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ Rnd2aA.dotIntPart K Na Nb false -
            j * Rnd2aA.dotIntPart K Na Nb true [ZMOD (p : ℤ)]
      else
        res m 0 < p ∧ res m 1 < p ∧ res m 2 < p ∧
          (res m 0 : ℤ) ≡ (∑ k ∈ Finset.range K, (Na k).1 * (Nb k).1) [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ (∑ k ∈ Finset.range K, (Na k).2 * (Nb k).2) [ZMOD (p : ℤ)] ∧
          (res m 2 : ℤ) ≡ (∑ k ∈ Finset.range K, ((Na k).1 + (Na k).2) * ((Nb k).1 + (Nb k).2))
            [ZMOD (p : ℤ)] := by
    intro m hm
    refine NSOrbit.LapRnd118C.rnd110_res_ok P K (Rnd2aDefs.padded128 K) (NSOrbit.LapRnd118C.le_padded128 K)
      (A.residues P) (B.residues P) Na Nb true h256 hKinds hPc (fun h => absurd h (by decide)) m hm ?_ ?_
    · intro k _
      have h := hslotA m hm k
      have e1 : (if k < K then (Na k).1 else 0) = (if k < K then B.n (2 * k) else 0) := rfl
      have e2 : (if k < K then (Na k).2 else 0) = (if k < K then -B.n (2 * k + 1) else 0) := rfl
      rw [e1, e2]
      exact ⟨fun r hr => ⟨(h.1 r hr).2.2.1, (h.1 r hr).2.2.2⟩, h.2⟩
    · intro k _
      have h := hslotB m hm k
      have e1 : (if k < K then (Nb k).1 else 0) = (if k < K then B.n (2 * k) else 0) := rfl
      have e2 : (if k < K then (Nb k).2 else 0) = (if k < K then B.n (2 * k + 1) else 0) := rfl
      rw [e1, e2]
      exact ⟨fun r hr => ⟨(h.1 r hr).2.2.1, (h.1 r hr).2.2.2⟩, h.2⟩
  have hdot0 : Rnd2aA.dotIntPart K Na Nb true = 0 := by
    unfold Rnd2aA.dotIntPart
    rw [if_pos rfl]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [hNa, hNb]; ring
  have h107 := rnd_107 M P K Na Nb
    (Rnd2aDefs.modularTile P (Rnd2aDefs.padded128 K) (A.residues P) (B.residues P)) hT hKinds
    (fun h => by rw [hPc] at h; exact absurd h (by decide)) hres
  simp only at h107
  obtain ⟨_, h107t⟩ := h107
  obtain ⟨hdig, hsum⟩ := h107t hPc
  rw [hdot0] at hsum
  have hbound := NSOrbit.LapRnd118C.rnd110_bound_ok M B.intNorm B.intNorm bits bits P.bits hPb hPlo hPhi
    hI.1 hI.1 hI.2.1 hI.2.1 hI.2.2 hI.2.2
  simp only at hbound
  have hz : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨trivial, rfl⟩
  have h109 := rnd_109 M Lb P
    (Rnd2aDefs.accumulateDigits M P
      (Rnd2aDefs.modularTile P (Rnd2aDefs.padded128 K) (A.residues P) (B.residues P)) true)
    (fun l => ⌊(Rnd2aDefs.accumulateDigits M P
      (Rnd2aDefs.modularTile P (Rnd2aDefs.padded128 K) (A.residues P) (B.residues P)) true l).val⌋)
    0 (M.mul_ru (M.mul_ru B.intNorm B.intNorm) (Rnd2aDefs.f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
    (C 1).1 (C 1).2 1 0 s s hO hT hPlo (by rw [abs_zero]; positivity) hdig hsum
    hbound.1 hbound.2 (Or.inl rfl) (by norm_num) (by norm_num) hs.1 hs.2 hs.1 hs.2
    (by rw [Int.cast_zero, abs_zero, zero_mul]; exact zpow_nonneg (by norm_num) _)
    (by rw [Int.cast_zero, abs_zero, zero_mul]; exact zpow_nonneg (by norm_num) _)
    (by rw [hC1]; exact hz.1) (by rw [hC2]; exact hz.1)
    (by rw [hC1, hz.2, abs_zero]; exact zpow_nonneg (by norm_num) _)
    (by rw [hC2, hz.2, abs_zero]; exact zpow_nonneg (by norm_num) _)
  simp only at h109
  have h1 : Rnd2aDefs.f64 ((1 : ℝ) * (2 : ℝ) ^ (0 : ℤ)) = float64One := by
    rw [zpow_zero, mul_one]
    exact dif_pos RoundingBallsAux.isFloat64_one
  rw [h1] at h109
  have hout : Rnd2aDefs.productOfIntegers M Lb P A B (A.residues P) (B.residues P) float64One C 1 =
      Rnd2aDefs.crtFinish M Lb P
        (Rnd2aDefs.accumulateDigits M P
          (Rnd2aDefs.modularTile P (Rnd2aDefs.padded128 K) (A.residues P) (B.residues P)) true)
        (M.mul_ru (M.mul_ru B.intNorm B.intNorm) (Rnd2aDefs.f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
        (M.mul_rn float64One (Rnd2aDefs.pow2i (-s))) (Rnd2aDefs.pow2i (-s)) (C 1).1 (C 1).2 := by
    unfold Rnd2aDefs.productOfIntegers
    rw [hAi, hAr, hBr, hint]
    rfl
  rw [← hout] at h109
  obtain ⟨_, _, _, _, herr, hlow⟩ := h109 hfail
  rw [hC1, hC2, hz.2] at herr
  simp only [Int.cast_zero, mul_zero, zero_mul, abs_zero, add_zero, sub_zero] at herr
  generalize (Rnd2aDefs.productOfIntegers M Lb P A B (A.residues P) (B.residues P) float64One C 1).outHi = hi
    at herr hlow ⊢
  generalize (Rnd2aDefs.productOfIntegers M Lb P A B (A.residues P) (B.residues P) float64One C 1).outLo = lo
    at herr hlow ⊢
  have hu : u ≤ 1 / 10 := by unfold u; norm_num
  have hu0 : (0 : ℝ) ≤ u := u_nonneg
  have hhv : hi.val = 0 := by
    have h1 : |hi.val| ≤ |hi.val + lo.val| + |lo.val| := by
      have := abs_sub (hi.val + lo.val) lo.val
      rwa [add_sub_cancel_right] at this
    have hu2 : u ^ 2 ≤ 1 / 100 := by
      have := mul_le_mul hu hu hu0 (by norm_num)
      rw [sq]; linarith only [this]
    have h2 : (6 / 5 : ℝ) * u ^ 2 * |hi.val| ≤ 1 / 5 * |hi.val| :=
      mul_le_mul_of_nonneg_right (by linarith only [hu2]) (abs_nonneg _)
    have h3 : u * |hi.val| ≤ 1 / 10 * |hi.val| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    have h4 : |hi.val| ≤ 0 := by
      linarith only [h1, h2, h3, herr, hlow, abs_nonneg hi.val]
    exact abs_nonpos_iff.mp h4
  refine ⟨hhv, ?_⟩
  rw [hhv, abs_zero, mul_zero] at hlow
  exact abs_nonpos_iff.mp hlow

/-- Row `j` of the model is column `j` of `A`. -/
lemma rowEntry_colRow {k : Kind} {m n : ℕ} (A : PairMat k m n) (a : Fin m) (j : Fin n) :
    Rnd2bA.rowEntry (colRow A j) a = (A a j).val := by
  have key : ∀ t, t < Rnd2aDefs.nParts (isCx k) →
      (colRow A j).exact (Rnd2aDefs.nParts (isCx k) * a + t) =
        (part (A a j).hi t).val + (part (A a j).lo t).val := by
    intro t ht
    have d : (Rnd2aDefs.nParts (isCx k) * a + t) / Rnd2aDefs.nParts (isCx k) = a := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
    have r : (Rnd2aDefs.nParts (isCx k) * a + t) % Rnd2aDefs.nParts (isCx k) = t := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have h : (Rnd2aDefs.nParts (isCx k) * a + t) / Rnd2aDefs.nParts (isCx k) < m ∧ (j : ℕ) < n := by
      rw [d]; exact ⟨a.2, j.2⟩
    have ef : (⟨(Rnd2aDefs.nParts (isCx k) * a + t) / Rnd2aDefs.nParts (isCx k), h.1⟩ : Fin m) = a :=
      Fin.ext d
    unfold Rnd2aDefs.Row.exact colRow
    dsimp only
    rw [dif_pos h, dif_pos h, ef, r]
  unfold Rnd2bA.rowEntry
  cases k with
  | real =>
    have h := key 0 (by decide)
    rw [nParts_isCx_real, one_mul, add_zero] at h
    have : (colRow A (j : ℕ)).cx = false := rfl
    rw [this, if_neg Bool.false_ne_true, h]
    exact Complex.ofReal_add _ _
  | complex =>
    have h0 := key 0 (by decide)
    have h1 := key 1 (by decide)
    rw [nParts_isCx_complex, add_zero] at h0
    rw [nParts_isCx_complex] at h1
    have : (colRow A (j : ℕ)).cx = true := rfl
    rw [this, if_pos rfl, h0, h1]
    rfl

lemma mat_pairWords {k : Kind} {n : ℕ} (e : PairMat k n n) :
    mat k n n (pairWords e).hi (pairWords e).lo = e := by
  funext i j
  have h : (pairWords e).hi i j = part (e i j).hi :=
    funext fun c => words_apply (fun i j => part (e i j).hi) i j c
  have l : (pairWords e).lo i j = part (e i j).lo :=
    funext fun c => words_apply (fun i j => part (e i j).lo) i j c
  show (⟨num k ((pairWords e).hi i j), num k ((pairWords e).lo i j)⟩ : PairOf k) = e i j
  rw [h, l, num_part, num_part]

/-- **`gram_lower_bound`** (lines 421-452; page `front.md`). If no fault is reported and the words of `M'` in the
lower triangle are finite, then `M' ≤ E + A* A`, and the diagonal of `M'` is real. Nothing is assumed of the size of
the words of `A` or of `E`.

`hn` (memory), `hm` (caller, `cells/elimination.py:476`), `hE0` (caller, `cells/elimination.py:485`), `hfault` (the
fault word is read at `arith/front.py:405`). `hO`: the facts on the card library of the old proofs. `hFrexp`, `hL11`:
`torch.frexp` splits `v = m * 2 ^ e` with `1/2 ≤ m < 1`; both halves are L11 (`Assumptions.md`, section 8).
`hL6`: `clamp` of line 449 hands on "not a number" (L6). The page shows by hand that no "not a number"
reaches this `clamp` (Why, step 1), so its claim does not need L6. The old proof used here reads a finite result of
`clamp` back to a finite argument, so the contract has `hL6`.

The product is taken from the contract of `crt_finish` of the kernel audit (`crtFree`), which has no limit on the
size of the words of `E`; that these words are finite follows from `hfin`. -/
theorem gram_lower_bound.contract (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (clampNaN : Float64Val) (hL6 : clampNaN = .nan) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {k : Kind} {m n : ℕ} (hn : n < 2 ^ 22) (hm : m < 2 ^ 31) (A : PairMat k m n) (E : Option (PairMat k n n))
    (bits n_add : ℕ) (res : GramOut k n) (hres : res ∈ gram_lower_bound M Lb clampNaN frexpExp A E bits n_add)
    (hE0 : ∀ e, E = some e → ∀ i, part (e i i).hi 1 = float64Zero ∧ part (e i i).lo 1 = float64Zero)
    (hfault : res.noFault) (hfin : res.mat.LowerFin) :
    (∀ x : Fin n → ℂ, Cells.qf res.mat.herm x ≤
      Cells.qf ((E.map PairMat.herm).getD 0) x + ∑ a : Fin m, ‖(A.exact *ᵥ x) a‖ ^ 2) ∧
    (∀ i, (res.mat i i).val.im = 0) := by
  subst hL6
  unfold gram_lower_bound at hres
  obtain ⟨plan, hp, u1, ht, sites, hs, u2, hr, hpure⟩ := hres
  rw [Prog.mem_pure] at hpure
  rw [Prog.mem_any] at hp
  rw [Prog.mem_require] at ht hr
  obtain ⟨hK, hPb, hPc⟩ := NSOrbit.LapRnd118I.plan_ok (2 * bits) (isCx k) plan hp
  rw [pow2_exponent_eq frexpExp hFrexp hL11, gramSteps_eq] at hr hpure
  set r := Rnd2bDefs.gramLowerBound M Lb sites (isCx k) n bits n_add plan (colRow A) (E.map pairWords) with hrdef
  have emat : res.mat = mat k n n r.1.hi r.1.lo := by rw [hpure]
  have enf : res.noFault = gramNoFault M Lb plan A E bits := by rw [hpure]
  rw [enf] at hfault
  have npos : 0 < Rnd2aDefs.nParts (isCx k) := by unfold Rnd2aDefs.nParts; split <;> omega
  -- the imaginary part of the diagonal of `E` is 0
  have Eim : ∀ e, E = some e → isCx k = true → Rnd2bDefs.DiagImagZero (pairWords e) n := by
    intro e he _ i hi
    have eh : (pairWords e).hi i i 1 = float64Zero :=
      (words_apply (fun i j => part (e i j).hi) ⟨i, hi⟩ ⟨i, hi⟩ 1).trans (hE0 e he ⟨i, hi⟩).1
    have el : (pairWords e).lo i i 1 = float64Zero :=
      (words_apply (fun i j => part (e i j).lo) ⟨i, hi⟩ ⟨i, hi⟩ 1).trans (hE0 e he ⟨i, hi⟩).2
    rw [eh, el]
    exact ⟨NSOrbit.LapRnd136Main.fEq_zero_self, NSOrbit.LapRnd136Main.fEq_zero_self⟩
  -- the words of the result
  have dfin : ∀ i < n, (r.1.hi i i 0).IsFin ∧ (r.1.lo i i 0).IsFin := by
    intro i hi
    have h := hfin ⟨i, hi⟩ ⟨i, hi⟩ le_rfl
    rw [emat] at h
    exact ⟨(fin_num h.1).1, (fin_num h.2).1⟩
  -- imaginary part of the diagonal of the result
  have dim0 : ∀ i < n, (Rnd2bDefs.entryValue (isCx k) (fun c => (r.1.hi i i c, r.1.lo i i c))).im = 0 := by
    intro i hi
    show (if isCx k then (r.1.hi i i 1).val + (r.1.lo i i 1).val else 0) = 0
    split
    · rename_i hcx
      have h1 : 1 < Rnd2aDefs.nParts (isCx k) := by unfold Rnd2aDefs.nParts; rw [if_pos hcx]; omega
      have nf := (hfault i hi).2 i le_rfl 1 h1
      have hC : (gramC E i i 1).1 = float64Zero ∧ (gramC E i i 1).2 = float64Zero := by
        unfold gramC
        cases hEc : E with
        | none => exact ⟨rfl, rfl⟩
        | some e =>
          exact ⟨(words_apply (fun i j => part (e i j).hi) ⟨i, hi⟩ ⟨i, hi⟩ 1).trans (hE0 e hEc ⟨i, hi⟩).1,
            (words_apply (fun i j => part (e i j).lo) ⟨i, hi⟩ ⟨i, hi⟩ 1).trans (hE0 e hEc ⟨i, hi⟩).2⟩
      have eL : leftInts M Lb A bits i = Rnd2aDefs.toIntegers M Lb (colRow A i) bits none false true := by
        unfold leftInts; rw [hcx]
      have eR : rightInts M Lb A bits i = Rnd2aDefs.toIntegers M Lb (colRow A i) bits none false false := by
        unfold rightInts; rw [if_pos hcx]
      rw [eL, eR] at nf
      have z := gram_imag_zero M Lb plan (colRow A i) bits (gramC E i i) hO ht hK (hPc.trans hcx) hcx rfl
        (hfault i hi).1 (by rw [hPb]; omega) hC.1 hC.2 nf
      have ehi : r.1.hi i i 1 = (Rnd2aDefs.productOfIntegers M Lb plan (leftInts M Lb A bits i)
          (rightInts M Lb A bits i) ((leftInts M Lb A bits i).residues plan)
          ((rightInts M Lb A bits i).residues plan) float64One (gramC E i i) 1).outHi := by
        have c10 : ¬ (i = i ∧ (1 : ℕ) = 0 ∧ i < n) := by omega
        exact if_neg c10
      have elo : r.1.lo i i 1 = (Rnd2aDefs.productOfIntegers M Lb plan (leftInts M Lb A bits i)
          (rightInts M Lb A bits i) ((leftInts M Lb A bits i).residues plan)
          ((rightInts M Lb A bits i).residues plan) float64One (gramC E i i) 1).outLo := by
        have c10 : ¬ (i = i ∧ (1 : ℕ) = 0 ∧ i < n) := by omega
        exact if_neg c10
      rw [ehi, elo, eL, eR, z.1, z.2, add_zero]
    · rfl
  have diagim : ∀ i : Fin n, (res.mat i i).val.im = 0 := by
    intro i
    rw [emat]
    show (PairOf.mk (num k (r.1.hi i i)) (num k (r.1.lo i i))).val.im = 0
    rw [val_pair]
    exact dim0 i i.2
  refine ⟨fun x => ?_, diagim⟩
  set x' : ℕ → ℂ := fun i => if h : i < n then x ⟨i, h⟩ else 0 with hx'
  have xv : ∀ i : Fin n, x' i = x i := fun i => by simp only [hx']; rw [dif_pos i.2]
  have NR : NSOrbit.GramRows M Lb sites (isCx k) n m bits n_add plan (colRow A)
      (E.map pairWords) := by
    exact ⟨hn, le_trans (le_of_lt hm) (by norm_num), fun i hi => ⟨rfl, rfl, rfl, (hfault i hi).1, (hfault i hi).2⟩,
      hr⟩
  have rbits : ∀ j, (rightInts M Lb A bits j).bits = bits ∧ (rightInts M Lb A bits j).inner = m := by
    intro j
    unfold rightInts
    split <;> exact ⟨rfl, rfl⟩
  have ofin : ∀ i < n, ∀ j ≤ i, ∀ c < Rnd2aDefs.nParts (isCx k),
      (Rnd2aDefs.productOfIntegers M Lb plan (leftInts M Lb A bits i) (rightInts M Lb A bits j)
        ((leftInts M Lb A bits i).residues plan) ((rightInts M Lb A bits j).residues plan) float64One
        (gramC E i j) c).outHi.IsFin := by
    intro i hi j hji c hc
    have hj : j < n := lt_of_le_of_lt hji hi
    have f : (r.1.hi i j c).IsFin ∧ (r.1.lo i j c).IsFin := by
      have h := hfin ⟨i, hi⟩ ⟨j, hj⟩ hji
      rw [emat] at h
      have a := fin_num h.1
      have b := fin_num h.2
      rcases (show c = 0 ∨ c = 1 by
        have : Rnd2aDefs.nParts (isCx k) ≤ 2 := by unfold Rnd2aDefs.nParts; split <;> omega
        omega) with rfl | rfl
      · exact ⟨a.1, b.1⟩
      · have hcx : isCx k = true := by
          unfold Rnd2aDefs.nParts at hc
          split at hc
          · assumption
          · omega
        exact ⟨a.2 hcx, b.2 hcx⟩
    by_cases hd : i = j ∧ c = 0 ∧ i < n
    · have e1 : r.1.hi i j c = (Rnd2aDefs.diagAdd M Lb
          ((Rnd2aDefs.productOfIntegers M Lb plan (leftInts M Lb A bits i) (rightInts M Lb A bits j)
              ((leftInts M Lb A bits i).residues plan) ((rightInts M Lb A bits j).residues plan) float64One
              (gramC E i j) c).outHi,
            (Rnd2aDefs.productOfIntegers M Lb plan (leftInts M Lb A bits i) (rightInts M Lb A bits j)
              ((leftInts M Lb A bits i).residues plan) ((rightInts M Lb A bits j).residues plan) float64One
              (gramC E i j) c).outLo) (r.2 i) Rnd2bDefs.minusOne).1 := if_pos hd
      have e2 : r.1.lo i j c = (Rnd2aDefs.diagAdd M Lb
          ((Rnd2aDefs.productOfIntegers M Lb plan (leftInts M Lb A bits i) (rightInts M Lb A bits j)
              ((leftInts M Lb A bits i).residues plan) ((rightInts M Lb A bits j).residues plan) float64One
              (gramC E i j) c).outHi,
            (Rnd2aDefs.productOfIntegers M Lb plan (leftInts M Lb A bits i) (rightInts M Lb A bits j)
              ((leftInts M Lb A bits i).residues plan) ((rightInts M Lb A bits j).residues plan) float64One
              (gramC E i j) c).outLo) (r.2 i) Rnd2bDefs.minusOne).2 := if_pos hd
      exact (NSOrbit.LapRnd121Asm.diagAdd_spec hO _ (r.2 i) (e1 ▸ f.1) (e2 ▸ f.2)).1
    · have e1 : r.1.hi i j c = (Rnd2aDefs.productOfIntegers M Lb plan (leftInts M Lb A bits i)
          (rightInts M Lb A bits j) ((leftInts M Lb A bits i).residues plan)
          ((rightInts M Lb A bits j).residues plan) float64One (gramC E i j) c).outHi := if_neg hd
      exact e1 ▸ f.1
  have prod : ∀ i < n, ∀ j ≤ i,
      Rnd2aDefs.ProductRequire plan (leftInts M Lb A bits i) (rightInts M Lb A bits j) float64One ∧
      ∀ c < Rnd2aDefs.nParts (isCx k),
        (Rnd2aDefs.productOfIntegers M Lb plan (leftInts M Lb A bits i) (rightInts M Lb A bits j)
          ((leftInts M Lb A bits i).residues plan) ((rightInts M Lb A bits j).residues plan) float64One
          (gramC E i j) c).outHi.IsFin := by
    intro i hi j hji
    refine ⟨⟨?_, ?_, 0, by norm_num, by norm_num, Or.inl ?_⟩, ofin i hi j hji⟩
    · show bits + (rightInts M Lb A bits j).bits ≤ plan.bits
      rw [(rbits j).1, hPb]; omega
    · show Rnd2aDefs.padded128 m = Rnd2aDefs.padded128 (rightInts M Lb A bits j).inner
      rw [(rbits j).2]
    · rw [zpow_zero]
      exact (dif_pos RoundingBallsAux.isFloat64_one).symm
  have h := NSOrbit.rnd_141_free M Lb sites (isCx k) n m bits n_add plan (colRow A) (E.map pairWords) x' hO ht hK
    hPc (fun i _ => Or.inl rfl) NR
    (fun em hem hcx => by
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hem
      exact Eim e he hcx)
    prod dfin
  have e1 : Rnd2bDefs.formVal n (r.1.herm (isCx k)) x' = Cells.qf res.mat.herm x := by
    refine formVal_eq_qf _ _ (fun i j => ?_) x x' xv
    rw [emat]
    exact herm_eq r.1.hi r.1.lo dim0 i j
  have e2 : (∑ a ∈ Finset.range m, ‖∑ j ∈ Finset.range n, Rnd2bA.rowEntry (colRow A j) a * x' j‖ ^ 2) =
      ∑ a : Fin m, ‖(A.exact *ᵥ x) a‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun a => ‖∑ j ∈ Finset.range n, Rnd2bA.rowEntry (colRow A j) a * x' j‖ ^ 2) m]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 2
    rw [← Fin.sum_univ_eq_sum_range (fun j => Rnd2bA.rowEntry (colRow A j) a * x' j) n]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rowEntry_colRow, xv]
    rfl
  refine le_trans (le_of_eq e1.symm) (le_trans h (add_le_add (le_of_eq ?_) (le_of_eq e2)))
  cases hEc : E with
  | none =>
    show Rnd2bDefs.formVal n (fun _ _ => 0) x' = Cells.qf (0 : Matrix (Fin n) (Fin n) ℂ) x
    rw [Cells.qf_zero]
    simp [Rnd2bDefs.formVal]
  | some e =>
    show Rnd2bDefs.formVal n (Rnd2bDefs.PairMat.herm (isCx k) (pairWords e)) x' = Cells.qf e.herm x
    refine formVal_eq_qf _ _ (fun i j => ?_) x x' xv
    have h := herm_eq (k := k) (pairWords e).hi (pairWords e).lo (fun i hi => by
      show (if isCx k then ((pairWords e).hi i i 1).val + ((pairWords e).lo i i 1).val else 0) = 0
      split
      · have eh : (pairWords e).hi i i 1 = float64Zero :=
          (words_apply (fun i j => part (e i j).hi) ⟨i, hi⟩ ⟨i, hi⟩ 1).trans (hE0 e hEc ⟨i, hi⟩).1
        have el : (pairWords e).lo i i 1 = float64Zero :=
          (words_apply (fun i j => part (e i j).lo) ⟨i, hi⟩ ⟨i, hi⟩ 1).trans (hE0 e hEc ⟨i, hi⟩).2
        rw [eh, el]
        simp [float64Zero, Float64Val.val]
      · rfl) i j
    rw [mat_pairWords] at h
    exact h

end arith.front

namespace arith.front

/-! ## 6. `_Front.update` (lines 153-169)

`LEAN_SCOPE.md` asks for one step of the four functions of this section: the step that rounds. In all of them a call of
the product kernel is `sub Z V`: the pairs that may result from `V` when the number `Z` is subtracted
(`arith/residue_product.py`, `crt_tile`). -/

/-- At the place `(i, j)`: one subtraction for each piece of the columns `a0 ≤ m < a1`, and the number of rounds.
`Fi`, `Fj` are the rows `i` and `j` of the stored factor. The pieces are those of lines 156-159 (`cutFR` of the old
models). The cut of the rows into strips and tiles (lines 164-167) is not modelled: it treats each place once. -/
noncomputable def _Front.update (M : ArithModel) {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (Fi Fj : ℕ → ℂ)
    (nChan block mem c0 c1 a0 a1 : ℕ) (V : PairOf k) : Prog (PairOf k × ℕ) :=
  (Rnd2aDefs.cutFR M nChan block mem c0 c1 a0 a1).foldlM
    (fun s pq => do
      let V' ← sub (∑ m ∈ Finset.Ico pq.1 pq.2, Fi m * (starRingEnd ℂ) (Fj m)) s.1
      pure (V', s.2 + 1))
    (V, 0)

/-- `W` results from `V` by the subtractions of the numbers of the list, one after the other. -/
def Subtracted {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) : List ℂ → PairOf k → PairOf k → Prop
  | [], V, W => W = V
  | Z :: l, V, W => ∃ V', V' ∈ sub Z V ∧ Subtracted sub l V' W

private lemma fold_subtracted {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (f : ℕ × ℕ → ℂ) :
    ∀ (l : List (ℕ × ℕ)) (V : PairOf k) (c : ℕ) (r : PairOf k × ℕ),
      r ∈ l.foldlM (fun s pq => do
        let V' ← sub (f pq) s.1
        pure (V', s.2 + 1)) (V, c) →
      Subtracted sub (l.map f) V r.1 ∧ r.2 = c + l.length := by
  intro l
  induction l with
  | nil =>
    intro V c r hr
    obtain rfl : r = (V, c) := hr
    exact ⟨rfl, rfl⟩
  | cons a l ih =>
    intro V c r hr
    rw [List.foldlM_cons] at hr
    obtain ⟨t, ht, hr⟩ := hr
    obtain ⟨V', hV', ht⟩ := ht
    obtain rfl : t = (V', c + 1) := ht
    obtain ⟨h1, h2⟩ := ih V' (c + 1) r hr
    exact ⟨⟨V', hV', h1⟩, by rw [h2, List.length_cons]; omega⟩

/-- A result exists if every subtraction has one. -/
theorem _Front.update.exists_result (M : ArithModel) {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (Fi Fj : ℕ → ℂ)
    (nChan block mem c0 c1 a0 a1 : ℕ) (V : PairOf k) (h : ∀ Z V, ∃ W, W ∈ sub Z V) :
    ∃ r, r ∈ _Front.update M sub Fi Fj nChan block mem c0 c1 a0 a1 V := by
  unfold _Front.update
  generalize Rnd2aDefs.cutFR M nChan block mem c0 c1 a0 a1 = l
  generalize (V, 0) = s
  induction l generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons a l ih =>
    obtain ⟨W, hW⟩ := h (∑ m ∈ Finset.Ico a.1 a.2, Fi m * (starRingEnd ℂ) (Fj m)) s.1
    obtain ⟨r, hr⟩ := ih (W, s.2 + 1)
    rw [List.foldlM_cons]
    exact ⟨r, (W, s.2 + 1), ⟨W, hW, rfl⟩, hr⟩

/-- Cauchy-Schwarz for two rows of norm at most 1. -/
private lemma norm_inner_le_one (s : Finset ℕ) (a b : ℕ → ℂ) (ha : ∑ m ∈ s, ‖a m‖ ^ 2 ≤ 1)
    (hb : ∑ m ∈ s, ‖b m‖ ^ 2 ≤ 1) : ‖∑ m ∈ s, a m * (starRingEnd ℂ) (b m)‖ ≤ 1 := by
  refine le_trans (norm_sum_le _ _) ?_
  have h : ∀ m ∈ s, ‖a m * (starRingEnd ℂ) (b m)‖ ≤ (‖a m‖ ^ 2 + ‖b m‖ ^ 2) / 2 := by
    intro m _
    rw [norm_mul, Complex.norm_conj]
    have := two_mul_le_add_sq ‖a m‖ ‖b m‖
    linarith
  refine le_trans (Finset.sum_le_sum h) ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

/-- **`_Front.update`** (lines 153-169; page `front.md`): a place has had exactly `ρ ≥ 1` subtractions of numbers
`Z` with `|Z| ≤ 1` that add up to the inner product of the two rows of the factor over the columns `a0 ≤ m < a1`.

Hypothesis of the page: `hi`, `hj` (every piece of a row has norm at most 1: `to_integers` reports a fault
otherwise, `arith/residue_product.py:368-413`). `ha` holds at both calls (`arith/front.py:254, 369`). `hblock`: `block`
is 512 in all calls (the test of line 276 alone would let 0 pass). -/
theorem _Front.update.contract (M : ArithModel) {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (Fi Fj : ℕ → ℂ)
    (nChan block mem c0 c1 a0 a1 : ℕ) (hblock : 0 < block) (ha : a0 < a1)
    (hi : ∀ pq ∈ Rnd2aDefs.cutFR M nChan block mem c0 c1 a0 a1, ∑ m ∈ Finset.Ico pq.1 pq.2, ‖Fi m‖ ^ 2 ≤ 1)
    (hj : ∀ pq ∈ Rnd2aDefs.cutFR M nChan block mem c0 c1 a0 a1, ∑ m ∈ Finset.Ico pq.1 pq.2, ‖Fj m‖ ^ 2 ≤ 1)
    (V : PairOf k) (r : PairOf k × ℕ) (hr : r ∈ _Front.update M sub Fi Fj nChan block mem c0 c1 a0 a1 V) :
    ∃ Z : List ℂ, Subtracted sub Z V r.1 ∧ Z.length = r.2 ∧ 1 ≤ r.2 ∧ (∀ z ∈ Z, ‖z‖ ≤ 1) ∧
      Z.sum = ∑ m ∈ Finset.Ico a0 a1, Fi m * (starRingEnd ℂ) (Fj m) := by
  unfold _Front.update at hr
  obtain ⟨h1, h2⟩ := fold_subtracted sub
    (fun pq => ∑ m ∈ Finset.Ico pq.1 pq.2, Fi m * (starRingEnd ℂ) (Fj m)) _ V 0 r hr
  rw [zero_add] at h2
  refine ⟨_, h1, by rw [List.length_map, h2], ?_, ?_, ?_⟩
  · rw [h2]
    exact NSOrbit.Rnd117Main.cutRange_length_pos _ _ _ ha (lt_of_lt_of_le hblock (le_max_left _ _))
  · intro z hz
    obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hz
    exact norm_inner_le_one _ _ _ (hi pq hpq) (hj pq hpq)
  · exact NSOrbit.LapRnd121Sums.chain_sum (fun m => Fi m * (starRingEnd ℂ) (Fj m))
      (NSOrbit.LapRnd121Sums.cutRange_chain a0 a1 _ (lt_of_lt_of_le hblock (le_max_left _ _)) ha.le)

/-! ## 7. `_Front.diagonal_block` (lines 186-217) and `_Front.panel` (lines 219-238) -/

/-- `‖z‖ ≤ a‖w‖` from the two parts. -/
private lemma norm_le_of_parts {a : ℝ} (ha : 0 ≤ a) (z w : ℂ) (h1 : |z.re| ≤ a * |w.re|)
    (h2 : |z.im| ≤ a * |w.im|) : ‖z‖ ≤ a * ‖w‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg ha (norm_nonneg _)) ?_
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  have e1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have e2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [mul_pow, sq_abs, sq_abs] at e1 e2
  nlinarith

/-- A pair whose low word is at most `u` times the high word has modulus at most `(1+u)` times the high word. -/
private lemma pair_le {k : Kind} (V : PairOf k)
    (h : ∀ c < Rnd2aDefs.nParts (isCx k), |(part V.lo c).val| ≤ u * |(part V.hi c).val|) :
    ‖V.val‖ ≤ (1 + u) * ‖NumOf.val V.hi‖ := by
  have hu : (0 : ℝ) ≤ u := u_nonneg
  have lo : ‖NumOf.val V.lo‖ ≤ u * ‖NumOf.val V.hi‖ := by
    obtain ⟨hi, low⟩ := V
    cases k
    · have h0 : |Float64Val.val low| ≤ u * |Float64Val.val hi| := h 0 (by decide)
      refine norm_le_of_parts hu _ _ h0 ?_
      show |(0 : ℝ)| ≤ u * |(0 : ℝ)|
      simp
    · exact norm_le_of_parts hu _ _ (h 0 (by decide)) (h 1 (by decide))
  show ‖NumOf.val V.hi + NumOf.val V.lo‖ ≤ (1 + u) * ‖NumOf.val V.hi‖
  refine le_trans (norm_add_le _ _) ?_
  linarith

/-- The modulus of a stored number is at most the sum of the moduli of its parts. -/
private lemma norm_le_ews {k : Kind} {m n : ℕ} (W : Fin m → Fin n → NumOf k) (i : Fin m) (j : Fin n) :
    ‖NumOf.val (W i j)‖ ≤
      Rnd2aA.entryWordSum (isCx k) (words fun a b => part (W a b)) none i j := by
  unfold Rnd2aA.entryWordSum
  simp only [words_apply, add_zero]
  cases k
  · have e : ‖NumOf.val (W i j : NumOf Kind.real)‖ = |(part (W i j) 0).val| := by
      show ‖((Float64Val.val (W i j) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs]
      rfl
    rw [e]
    simp [isCx]
  · show ‖NumOf.val (W i j : NumOf Kind.complex)‖ ≤ _
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) (le_of_eq ?_)
    rfl

private lemma fin_of_FinE {k : Kind} {m n : ℕ} (W : Fin m → Fin n → NumOf k) (i : Fin m) (j : Fin n)
    (h : NSOrbit.LapRnd118F.FinE (isCx k) (words fun a b => part (W a b)) none i j) :
    ∀ c < Rnd2aDefs.nParts (isCx k), (part (W i j) c).IsFin := by
  intro c hc
  have := (h c hc).1
  rwa [words_apply] at this

/-- `_Front.diagonal_block`, lines 204-206 and 212-213. `candidate` is the factor `F` as it stands on the grid after
`to_integers` (a proposal of the Cholesky kernel). No pivot is raised, so lines 207-211 add nothing. The new
content of the block is `F` (lines 214-215); the second result is the residual pairs, of which the program keeps the
high words only. -/
noncomputable def _Front.diagonal_block (M : ArithModel) {k : Kind} {w : ℕ}
    (candidate : Prog (Matrix (Fin w) (Fin w) ℂ)) (sub : ℂ → PairOf k → Prog (PairOf k)) (G : PairMat k w w)
    (resid : ℕ → Float64Val) : Prog (Matrix (Fin w) (Fin w) ℂ × PairMat k w w × (ℕ → Float64Val)) := do
  let F ← candidate
  let V ← Prog.each fun i => Prog.each fun j => sub ((F * Fᴴ) i j) (G i j)
  pure (F, V, Rnd2aDefs.absSumsSame M (isCx k) (words fun i j => part (V i j).hi) none w none (some 0) resid)

/-- A result exists. -/
theorem _Front.diagonal_block.exists_result (M : ArithModel) {k : Kind} {w : ℕ}
    (candidate : Prog (Matrix (Fin w) (Fin w) ℂ)) (sub : ℂ → PairOf k → Prog (PairOf k)) (G : PairMat k w w)
    (resid : ℕ → Float64Val) (hc : ∃ F, F ∈ candidate) (hs : ∀ Z V, ∃ W, W ∈ sub Z V) :
    ∃ r, r ∈ _Front.diagonal_block M candidate sub G resid :=
  Prog.exists_bind hc fun F _ =>
    Prog.exists_bind (Prog.exists_each fun i => Prog.exists_each fun j => hs _ _) fun _ _ => Prog.exists_pure _

/-- **`_Front.diagonal_block`** (lines 186-217; page `front.md`), one step: lines 204-206 and 212-215. No pivot is
raised; then line 210 adds 0 to the diagonal of `G`, which keeps its value (page, Why). Every row of `F` has norm at most 1; each place
`j ≤ i` has had one subtraction of `(F F*)_ij`; and for every row `i` whose new `resid` is finite: the high words
`W` of the row are finite, the value of the pair is at most `(1+u)|W|`, and `resid` has grown by at least the sum of
`|W|` over the whole Hermitian row.

Hypotheses of the page: `hrows` (`to_integers`, `arith/residue_product.py:368-413`), `hsub` (`crt_tile`, one
subtraction, `arith/residue_product.py:443-464`, conclusion 1), no raised pivot (built into the definition).
`hw` (the block has at most 512 rows) and `hres` (the old sums are not negative; `_Front.__init__` sets them to 0 and
`abs_sums` only adds) are not named there.

Two places where this says less than the page. The page's "entries `N 2^-b`, returned whole numbers with `rest = 0`"
is not stated: it is a property of `candidate` (from `to_integers`), and `r.1 ∈ candidate` hands it on. The page
concludes the bounds on row `i` when no fault is reported; this model has no fault word for the product, so they are
stated where the new `resid_i` is finite. -/
theorem _Front.diagonal_block.contract (M : ArithModel) {k : Kind} {w : ℕ}
    (candidate : Prog (Matrix (Fin w) (Fin w) ℂ)) (sub : ℂ → PairOf k → Prog (PairOf k)) (G : PairMat k w w)
    (resid : ℕ → Float64Val)
    (hrows : ∀ F ∈ candidate, ∀ i, ∑ m, ‖F i m‖ ^ 2 ≤ 1)
    (hsub : ∀ Z V, ∀ W ∈ sub Z V, ∀ c < Rnd2aDefs.nParts (isCx k), (part W.hi c).IsFin →
      |(part W.lo c).val| ≤ u * |(part W.hi c).val|)
    (hw : w ≤ 2 ^ 24) (hres : ∀ i < w, NonNegOrInf (resid i))
    (r : Matrix (Fin w) (Fin w) ℂ × PairMat k w w × (ℕ → Float64Val))
    (hr : r ∈ _Front.diagonal_block M candidate sub G resid) :
    r.1 ∈ candidate ∧ (∀ i, ∑ m, ‖r.1 i m‖ ^ 2 ≤ 1) ∧
    (∀ i j, r.2.1 i j ∈ sub ((r.1 * r.1ᴴ) i j) (G i j)) ∧
    ∀ i : Fin w, (r.2.2 i).IsFin →
      (resid i).IsFin ∧
      (∀ j ≤ i, ‖(r.2.1 i j).val‖ ≤ (1 + u) * ‖NumOf.val (r.2.1 i j).hi‖) ∧
      (resid i).val + ∑ j, ‖NumOf.val (if j ≤ i then r.2.1 i j else r.2.1 j i).hi‖ ≤ (r.2.2 i).val := by
  obtain ⟨F, hF, V, hV, h⟩ := hr
  obtain rfl : r = (F, V, Rnd2aDefs.absSumsSame M (isCx k) (words fun i j => part (V i j).hi) none w none
    (some 0) resid) := h
  dsimp only
  refine ⟨hF, hrows F hF, fun i j => hV i j, fun i hfin => ?_⟩
  set Wh := words fun i j => part (V i j).hi with hWh
  have rowf := NSOrbit.LapRnd118F.col_back M hfin
  have back := NSOrbit.LapRnd118F.row_back M rowf
  refine ⟨back.1, fun j hj => ?_, ?_⟩
  · have hji : (j : ℕ) ≤ i := hj
    have fe := back.2 j j.2 (NSOrbit.LapRnd118F.not_skip_tri hji (lt_of_lt_of_le i.2 hw))
      (NSOrbit.LapRnd118F.stored_tri hji j.2)
    have hf := fin_of_FinE (fun a b => (V a b).hi) i j fe
    exact pair_le _ fun c hc => hsub _ _ _ (hV i j) c hc (hf c hc)
  · set r' : ℕ → Float64Val := fun x => if x = i then resid i else float64Zero with hr'
    have er : r' i = resid i := if_pos rfl
    have same : Rnd2aDefs.absSumsSame M (isCx k) Wh none w none (some 0) r' i =
        Rnd2aDefs.absSumsSame M (isCx k) Wh none w none (some 0) resid i := by
      unfold Rnd2aDefs.absSumsSame
      rw [er]
    have h0 : ∀ x < w, (r' x).IsFin ∧ 0 ≤ (r' x).val := by
      intro x _
      simp only [hr']
      split
      · exact ⟨back.1, (hres i i.2).2 back.1⟩
      · exact ⟨trivial, le_refl (0 : ℝ)⟩
    have g := NSOrbit.LapRnd118F.same_gain M (isCx k) Wh none w r' hw h0 i i.2 (same ▸ hfin)
    rw [same, er, add_assoc] at g
    refine le_trans (add_le_add le_rfl ?_) g
    set f : ℕ → ℝ := fun j => if j ≤ (i : ℕ) then Rnd2aA.entryWordSum (isCx k) Wh none i j
      else Rnd2aA.entryWordSum (isCx k) Wh none j i with hf
    have split : ∑ j ∈ Finset.range w, f j =
        (∑ j ∈ (Finset.range w).filter (· ≤ (i : ℕ)), Rnd2aA.entryWordSum (isCx k) Wh none i j) +
          ∑ j ∈ (Finset.range w).filter ((i : ℕ) < ·), Rnd2aA.entryWordSum (isCx k) Wh none j i := by
      simp only [hf]
      rw [Finset.sum_ite]
      simp only [not_le]
    rw [← split, ← Fin.sum_univ_eq_sum_range f w]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [hf]
    by_cases hj : j ≤ i
    · have hji : (j : ℕ) ≤ i := hj
      rw [if_pos hj, if_pos hji]
      exact norm_le_ews (fun a b => (V a b).hi) i j
    · have hji : ¬ (j : ℕ) ≤ i := hj
      rw [if_neg hj, if_neg hji]
      exact norm_le_ews (fun a b => (V a b).hi) j i

/-- `_Front.panel`, lines 231-235. `rows` is the new part of the factor: the rows as they stand on the grid after
`to_integers` (a proposal made with the stored inverse); `Fc` is the factor of the block, whose conjugate is
`ints_right`. The last two results are the sums added to `resid` of the rows and of the columns. -/
noncomputable def _Front.panel (M : ArithModel) {k : Kind} {nr nc : ℕ} (rows : Prog (Matrix (Fin nr) (Fin nc) ℂ))
    (Fc : Matrix (Fin nc) (Fin nc) ℂ) (sub : ℂ → PairOf k → Prog (PairOf k)) (B : PairMat k nr nc)
    (resid_r resid_c : ℕ → Float64Val) :
    Prog (Matrix (Fin nr) (Fin nc) ℂ × PairMat k nr nc × (ℕ → Float64Val) × (ℕ → Float64Val)) := do
  let X ← rows
  let V ← Prog.each fun i => Prog.each fun j => sub ((X * Fcᴴ) i j) (B i j)
  let W := words fun i j => part (V i j).hi
  pure (X, V, (fun i => Rnd2aDefs.absSumsRow M (isCx k) W none nc none none (resid_r i) i),
    fun j => Rnd2aDefs.absSumsCol M (isCx k) W none nr nc none none (resid_c j) j)

/-- A result exists. -/
theorem _Front.panel.exists_result (M : ArithModel) {k : Kind} {nr nc : ℕ} (rows : Prog (Matrix (Fin nr) (Fin nc) ℂ))
    (Fc : Matrix (Fin nc) (Fin nc) ℂ) (sub : ℂ → PairOf k → Prog (PairOf k)) (B : PairMat k nr nc)
    (resid_r resid_c : ℕ → Float64Val) (hr : ∃ X, X ∈ rows) (hs : ∀ Z V, ∃ W, W ∈ sub Z V) :
    ∃ r, r ∈ _Front.panel M rows Fc sub B resid_r resid_c :=
  Prog.exists_bind hr fun X _ =>
    Prog.exists_bind (Prog.exists_each fun i => Prog.exists_each fun j => hs _ _) fun _ _ => Prog.exists_pure _

/-- **`_Front.panel`** (lines 219-238; page `front.md`), one step: lines 231-236 for one strip of rows. Every row of the new factor has norm at most 1; each place
has had one subtraction; a row or column of `resid` that stays finite has grown by at least the sum of the moduli of
the high words `W` in it, and there the value of each pair is at most `(1+u)|W|`.

Hypotheses of the page: `hrows` (`to_integers`), `hsub` (`crt_tile`). `hnr`, `hnc`, `hr`, `hc` are not named
there (sizes of one card; old sums not negative). As for `diagonal_block`: the grid of the entries is a property of
`rows`, handed on by `r.1 ∈ rows`; the bounds on a row or column are stated where its new `resid` is finite. -/
theorem _Front.panel.contract (M : ArithModel) {k : Kind} {nr nc : ℕ} (rows : Prog (Matrix (Fin nr) (Fin nc) ℂ))
    (Fc : Matrix (Fin nc) (Fin nc) ℂ) (sub : ℂ → PairOf k → Prog (PairOf k)) (B : PairMat k nr nc)
    (resid_r resid_c : ℕ → Float64Val)
    (hrows : ∀ X ∈ rows, ∀ i, ∑ m, ‖X i m‖ ^ 2 ≤ 1)
    (hsub : ∀ Z V, ∀ W ∈ sub Z V, ∀ c < Rnd2aDefs.nParts (isCx k), (part W.hi c).IsFin →
      |(part W.lo c).val| ≤ u * |(part W.hi c).val|)
    (hnr : nr < 2 ^ 24) (hnc : nc < 2 ^ 24)
    (hr : ∀ i < nr, NonNegOrInf (resid_r i)) (hc : ∀ j < nc, NonNegOrInf (resid_c j))
    (r : Matrix (Fin nr) (Fin nc) ℂ × PairMat k nr nc × (ℕ → Float64Val) × (ℕ → Float64Val))
    (h : r ∈ _Front.panel M rows Fc sub B resid_r resid_c) :
    r.1 ∈ rows ∧ (∀ i, ∑ m, ‖r.1 i m‖ ^ 2 ≤ 1) ∧
    (∀ i j, r.2.1 i j ∈ sub ((r.1 * Fcᴴ) i j) (B i j)) ∧
    (∀ i : Fin nr, (r.2.2.1 i).IsFin → (resid_r i).IsFin ∧
      (∀ j, ‖(r.2.1 i j).val‖ ≤ (1 + u) * ‖NumOf.val (r.2.1 i j).hi‖) ∧
      (resid_r i).val + ∑ j, ‖NumOf.val (r.2.1 i j).hi‖ ≤ (r.2.2.1 i).val) ∧
    (∀ j : Fin nc, (r.2.2.2 j).IsFin → (resid_c j).IsFin ∧
      (resid_c j).val + ∑ i, ‖NumOf.val (r.2.1 i j).hi‖ ≤ (r.2.2.2 j).val) := by
  obtain ⟨X, hX, V, hV, h⟩ := h
  obtain rfl : r = (X, V,
    (fun i => Rnd2aDefs.absSumsRow M (isCx k) (words fun i j => part (V i j).hi) none nc none none (resid_r i) i),
    fun j => Rnd2aDefs.absSumsCol M (isCx k) (words fun i j => part (V i j).hi) none nr nc none none
      (resid_c j) j) := h
  dsimp only
  set Wh := words fun i j => part (V i j).hi with hWh
  refine ⟨hX, hrows X hX, fun i j => hV i j, fun i hfin => ?_, fun j hfin => ?_⟩
  · have g := NSOrbit.LapRnd118F.row_gain M (isCx k) Wh none nc (resid_r i) i (lt_trans i.2 hnr) hnc hfin
      (hr i i.2).2
    have back := NSOrbit.LapRnd118F.row_back M hfin
    refine ⟨g.1, fun j => ?_, ?_⟩
    · have fe := back.2 j j.2 (NSOrbit.LapRnd118F.not_skip_none _ _) (NSOrbit.LapRnd118F.stored_none j.2)
      have hf := fin_of_FinE (fun a b => (V a b).hi) i j fe
      exact pair_le _ fun c hc => hsub _ _ _ (hV i j) c hc (hf c hc)
    · refine le_trans (add_le_add le_rfl ?_) g.2
      rw [← Fin.sum_univ_eq_sum_range (fun j => Rnd2aA.entryWordSum (isCx k) Wh none i j) nc]
      exact Finset.sum_le_sum fun j _ => norm_le_ews (fun a b => (V a b).hi) i j
  · have g := NSOrbit.LapRnd118F.col_gain M (isCx k) Wh none nr nc (resid_c j) j j.2 hnr.le hnc hfin (hc j j.2).2
    refine ⟨g.1, le_trans (add_le_add le_rfl ?_) g.2⟩
    rw [← Fin.sum_univ_eq_sum_range (fun i => Rnd2aA.entryWordSum (isCx k) Wh none i j) nr]
    exact Finset.sum_le_sum fun i _ => norm_le_ews (fun a b => (V a b).hi) i j

/-! ## 8. `_Front.columns` (lines 240-255) -/

/-- `_Front.columns`, one step (lines 252-255). `leaf` is `diagonal_block` (or `on_grid`) followed by `panel`
(lines 242-251). `rec c c'` is `columns` on the columns `[c, c')` and `upd c d a b` is `update` of the columns
`[c, d)` with the columns `[a, b)`; the rows `r0`, `r1` and `first` are those of the caller. `middle` is that of
the old models. The second result is the number of rounds. -/
def _Front.columns {σ : Type} (leaf : σ → Prog σ) (rec : ℕ → ℕ → σ → Prog (σ × ℕ))
    (upd : ℕ → ℕ → ℕ → ℕ → σ → Prog (σ × ℕ)) (block c0 c1 : ℕ) (s : σ) : Prog (σ × ℕ) :=
  if c1 - c0 ≤ block then do
    let t ← leaf s
    pure (t, 1)
  else do
    let middle := Rnd2aDefs.middleOf block c0 c1                  -- 252
    let a ← rec c0 middle s                                       -- 253
    let b ← upd middle c1 c0 middle a.1                           -- 254
    let c ← rec middle c1 b.1                                     -- 255
    pure (c.1, max a.2 (b.2 + c.2))

/-- A result exists. -/
theorem _Front.columns.exists_result {σ : Type} (leaf : σ → Prog σ) (rec : ℕ → ℕ → σ → Prog (σ × ℕ))
    (upd : ℕ → ℕ → ℕ → ℕ → σ → Prog (σ × ℕ)) (block c0 c1 : ℕ) (s : σ) (h0 : ∀ s, ∃ t, t ∈ leaf s)
    (h1 : ∀ c c' s, ∃ t, t ∈ rec c c' s) (h2 : ∀ c d a b s, ∃ t, t ∈ upd c d a b s) :
    ∃ r, r ∈ _Front.columns leaf rec upd block c0 c1 s := by
  unfold _Front.columns
  split
  · exact Prog.exists_bind (h0 s) fun _ _ => Prog.exists_pure _
  · exact Prog.exists_bind (h1 _ _ s) fun a _ => Prog.exists_bind (h2 _ _ _ _ a.1) fun b _ =>
      Prog.exists_bind (h1 _ _ b.1) fun _ _ => Prog.exists_pure _

/-- What a proof about `columns` looks at in a state: `hist s p`, the numbers subtracted so far at the place
`p = (i, j)`; `last s p`, the pair that the last subtraction left there, as its value and its high word (`F` is
written over it afterwards); `res s a`, the sum `resid_a`; `F s i m`, the entry of the factor. -/
structure Seen (σ : Type) where
  hist : σ → ℕ × ℕ → List ℂ
  last : σ → ℕ × ℕ → ℂ × ℂ
  res : σ → ℕ → ℝ
  F : σ → ℕ → ℕ → ℂ

/-- The inner product of the rows `p.1`, `p.2` of a factor over the columns `a ≤ m < b`. -/
noncomputable def rowInner (F : ℕ → ℕ → ℂ) (a b : ℕ) (p : ℕ × ℕ) : ℂ :=
  ∑ m ∈ Finset.Ico a b, F p.1 m * (starRingEnd ℂ) (F p.2 m)

/-- The places of one call of `columns`: the columns `c0 ≤ j < c1`; the rows `j ≤ i < r1` in the first pass and
`r0 ≤ i < r1` in the second. -/
def places (c0 c1 r0 r1 : ℕ) (first : Bool) : Finset (ℕ × ℕ) :=
  (Finset.range r1 ×ˢ Finset.Ico c0 c1).filter fun p => if first then p.2 ≤ p.1 else r0 ≤ p.1

lemma mem_places {c0 c1 r0 r1 : ℕ} {first : Bool} {p : ℕ × ℕ} :
    p ∈ places c0 c1 r0 r1 first ↔
      (p.1 < r1 ∧ c0 ≤ p.2 ∧ p.2 < c1) ∧ (if first then p.2 ≤ p.1 else r0 ≤ p.1) := by
  simp [places, Finset.mem_filter, Finset.mem_product]

/-- What a call of `columns` on the columns from `c0` on, with the places `Q`, has done between `s` and `t`; `ρ` is
the number that it returns and `e j` the end of the block of columns that contains `j`. -/
structure Treated {σ : Type} (O : Seen σ) (Q : Finset (ℕ × ℕ)) (e : ℕ → ℕ) (c0 ρ : ℕ) (s t : σ) : Prop where
  /-- between 1 and `ρ` subtractions, of numbers of modulus at most 1, which add up to the inner product -/
  subtracted : ∀ p ∈ Q, ∃ Z, O.hist t p = O.hist s p ++ Z ∧ 1 ≤ Z.length ∧ Z.length ≤ ρ ∧ (∀ z ∈ Z, ‖z‖ ≤ 1) ∧
    Z.sum = rowInner (O.F t) c0 (e p.2) p
  /-- the last pair has modulus at most `(1+u)` times its high word -/
  low : ∀ p ∈ Q, ‖(O.last t p).1‖ ≤ (1 + u) * ‖(O.last t p).2‖
  /-- `resid_a` has grown by the high words of the last pairs in row `a` or column `a`, a place `(a, a)` once -/
  sums : ∀ a, O.res s a + ∑ p ∈ Q.filter (fun p => p.1 = a ∨ p.2 = a), ‖(O.last t p).2‖ ≤ O.res t a
  frame : ∀ p, p ∉ Q → O.hist t p = O.hist s p ∧ O.last t p = O.last s p
  factor : ∀ i m, m < c0 → O.F t i m = O.F s i m

/-- What `update` of the columns from `a1` on with the columns `[a0, a1)` has done (`_Front.update.contract`); `ρ` is the
number that it returns. It changes neither `resid` nor the factor to the left. -/
structure Updated {σ : Type} (O : Seen σ) (Q : Finset (ℕ × ℕ)) (a0 a1 ρ : ℕ) (s t : σ) : Prop where
  subtracted : ∀ p ∈ Q, ∃ Z, O.hist t p = O.hist s p ++ Z ∧ Z.length = ρ ∧ (∀ z ∈ Z, ‖z‖ ≤ 1) ∧
    Z.sum = rowInner (O.F s) a0 a1 p
  count : 1 ≤ ρ
  sums : ∀ a, O.res s a ≤ O.res t a
  frame : ∀ p, p ∉ Q → O.hist t p = O.hist s p ∧ O.last t p = O.last s p
  factor : ∀ i m, m < a1 → O.F t i m = O.F s i m

private lemma rowInner_congr {F G : ℕ → ℕ → ℂ} {a b : ℕ} {p : ℕ × ℕ} (h : ∀ i m, m < b → F i m = G i m) :
    rowInner F a b p = rowInner G a b p := by
  unfold rowInner
  refine Finset.sum_congr rfl fun m hm => ?_
  have := (Finset.mem_Ico.mp hm).2
  rw [h _ _ this, h _ _ this]

/-- **`_Front.columns`** (lines 240-255; page `front.md`), one split step (lines 252-255): if the two calls on the
halves and the call of `update` between them have done their work, then the whole call has done its work: at every
place between 1 and the returned number of subtractions, which add up to the inner product of the factor up to the end
of the block of the column; the last pair and the sums of `resid` as for one block. The conclusion has the form of
the hypotheses `hleft`, `hright`, so the step can be repeated. The middle lies strictly between `c0` and `c1`.

The hypotheses speak only of results that the calls can give, one after the other. `hupd` is the conclusion of
`update.contract`; `hleft`, `hright` are what this theorem concludes (and `diagonal_block`, `panel` for one block;
that link is not proved here). `heL`, `heR`: a block of columns does not cross the middle. -/
theorem _Front.columns.contract {σ : Type} (leaf : σ → Prog σ) (rec : ℕ → ℕ → σ → Prog (σ × ℕ))
    (upd : ℕ → ℕ → ℕ → ℕ → σ → Prog (σ × ℕ)) (block c0 c1 : ℕ) (s : σ) (hblock : 0 < block)
    (hsplit : block < c1 - c0) (O : Seen σ) (e : ℕ → ℕ) (r0 r1 : ℕ) (first : Bool)
    (heL : ∀ j, c0 ≤ j → j < Rnd2aDefs.middleOf block c0 c1 → e j ≤ Rnd2aDefs.middleOf block c0 c1)
    (heR : ∀ j, Rnd2aDefs.middleOf block c0 c1 ≤ j → j < c1 → Rnd2aDefs.middleOf block c0 c1 ≤ e j)
    (hleft : ∀ a ∈ rec c0 (Rnd2aDefs.middleOf block c0 c1) s,
      Treated O (places c0 (Rnd2aDefs.middleOf block c0 c1) r0 r1 first) e c0 a.2 s a.1)
    (hupd : ∀ a ∈ rec c0 (Rnd2aDefs.middleOf block c0 c1) s,
      ∀ b ∈ upd (Rnd2aDefs.middleOf block c0 c1) c1 c0 (Rnd2aDefs.middleOf block c0 c1) a.1,
      Updated O (places (Rnd2aDefs.middleOf block c0 c1) c1 r0 r1 first) c0 (Rnd2aDefs.middleOf block c0 c1)
        b.2 a.1 b.1)
    (hright : ∀ a ∈ rec c0 (Rnd2aDefs.middleOf block c0 c1) s,
      ∀ b ∈ upd (Rnd2aDefs.middleOf block c0 c1) c1 c0 (Rnd2aDefs.middleOf block c0 c1) a.1,
      ∀ c ∈ rec (Rnd2aDefs.middleOf block c0 c1) c1 b.1,
      Treated O (places (Rnd2aDefs.middleOf block c0 c1) c1 r0 r1 first) e (Rnd2aDefs.middleOf block c0 c1)
        c.2 b.1 c.1)
    (r : σ × ℕ) (hr : r ∈ _Front.columns leaf rec upd block c0 c1 s) :
    Treated O (places c0 c1 r0 r1 first) e c0 r.2 s r.1 ∧
    c0 < Rnd2aDefs.middleOf block c0 c1 ∧ Rnd2aDefs.middleOf block c0 c1 < c1 := by
  have hm := NSOrbit.LapRnd121Sums.mid_spec (c0 := c0) (c1 := c1) hblock hsplit
  refine ⟨?_, hm⟩
  unfold _Front.columns at hr
  rw [if_neg (by omega)] at hr
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := hr
  dsimp only at ha hb hc h
  obtain rfl : r = (c.1, max a.2 (b.2 + c.2)) := h
  have L := hleft a ha
  have U := hupd a ha b hb
  have R := hright a ha b hb c hc
  set mid := Rnd2aDefs.middleOf block c0 c1 with hmid
  set QL := places c0 mid r0 r1 first with hQL
  set QR := places mid c1 r0 r1 first with hQR
  have union : places c0 c1 r0 r1 first = QL ∪ QR := by
    ext p
    rw [Finset.mem_union, hQL, hQR, mem_places, mem_places, mem_places]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      by_cases hp : p.2 < mid
      · exact Or.inl ⟨⟨h1, h2, hp⟩, h4⟩
      · exact Or.inr ⟨⟨h1, by omega, h3⟩, h4⟩
    · rintro (⟨⟨h1, h2, h3⟩, h4⟩ | ⟨⟨h1, h2, h3⟩, h4⟩)
      · exact ⟨⟨h1, h2, by omega⟩, h4⟩
      · exact ⟨⟨h1, by omega, h3⟩, h4⟩
  have disj : Disjoint QL QR := by
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    rw [hQL, mem_places] at h1
    rw [hQR, mem_places] at h2
    omega
  have notR : ∀ p ∈ QL, p ∉ QR := fun p h => Finset.disjoint_left.mp disj h
  have notL : ∀ p ∈ QR, p ∉ QL := fun p h => Finset.disjoint_right.mp disj h
  -- the factor left of the middle is that of the left call
  have Fm : ∀ i m, m < mid → O.F c.1 i m = O.F a.1 i m := fun i m h => by
    rw [R.factor i m h, U.factor i m h]
  have lastL : ∀ p ∈ QL, O.last c.1 p = O.last a.1 p := fun p hp => by
    rw [(R.frame p (notR p hp)).2, (U.frame p (notR p hp)).2]
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun x => ?_, fun p hp => ?_, fun i m hi => ?_⟩
  · dsimp only
    rw [union, Finset.mem_union] at hp
    rcases hp with hl | hq
    · obtain ⟨Z, ez, h1, h2, h3, h4⟩ := L.subtracted p hl
      have nr := notR p hl
      refine ⟨Z, by rw [(R.frame p nr).1, (U.frame p nr).1, ez], h1, le_trans h2 (le_max_left _ _), h3, ?_⟩
      have hj := (mem_places.mp hl).1
      have he := heL p.2 hj.2.1 hj.2.2
      rw [h4]
      exact rowInner_congr fun i m h => (Fm i m (lt_of_lt_of_le h he)).symm
    · obtain ⟨Z1, e1, len, h3, h4⟩ := U.subtracted p hq
      obtain ⟨Z2, e2, g1, g2, g3, g4⟩ := R.subtracted p hq
      have one := U.count
      refine ⟨Z1 ++ Z2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e2, e1, (L.frame p (notL p hq)).1, List.append_assoc]
      · rw [List.length_append]; omega
      · rw [List.length_append]
        exact le_trans (by omega) (le_max_right _ _)
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact h3 z hz
        · exact g3 z hz
      · have hj := (mem_places.mp hq).1
        have he := heR p.2 hj.2.1 hj.2.2
        have split : rowInner (O.F c.1) c0 (e p.2) p =
            rowInner (O.F c.1) c0 mid p + rowInner (O.F c.1) mid (e p.2) p := by
          unfold rowInner
          rw [Finset.sum_Ico_consecutive _ hm.1.le he]
        rw [List.sum_append, h4, g4, split, rowInner_congr (F := O.F a.1) (G := O.F c.1) fun i m h => (Fm i m h).symm]
  · dsimp only
    rw [union, Finset.mem_union] at hp
    rcases hp with hl | hq
    · rw [lastL p hl]; exact L.low p hl
    · exact R.low p hq
  · dsimp only
    rw [union, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter disj)]
    have el : ∑ p ∈ QL.filter (fun p => p.1 = x ∨ p.2 = x), ‖(O.last c.1 p).2‖ =
        ∑ p ∈ QL.filter (fun p => p.1 = x ∨ p.2 = x), ‖(O.last a.1 p).2‖ :=
      Finset.sum_congr rfl fun p hp => by rw [lastL p (Finset.mem_filter.mp hp).1]
    rw [el]
    have h1 := L.sums x
    have h2 := U.sums x
    have h3 := R.sums x
    linarith
  · dsimp only
    rw [union, Finset.mem_union, not_or] at hp
    exact ⟨by rw [(R.frame p hp.2).1, (U.frame p hp.2).1, (L.frame p hp.1).1],
      by rw [(R.frame p hp.2).2, (U.frame p hp.2).2, (L.frame p hp.1).2]⟩
  · dsimp only
    rw [Fm i m (lt_trans hi hm.1), L.factor i m hi]

/-- The assumptions of `_Front.columns.contract` can be met, with places in both halves: two columns, two blocks, the factor
0; each call writes one 0 into the history of its places. -/
example : ∃ (O : Seen (ℕ × ℕ → List ℂ)) (rec : ℕ → ℕ → (ℕ × ℕ → List ℂ) → Prog ((ℕ × ℕ → List ℂ) × ℕ))
    (upd : ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ → List ℂ) → Prog ((ℕ × ℕ → List ℂ) × ℕ)),
    Rnd2aDefs.middleOf 1 0 2 = 1 ∧
    (∀ c c' s, ∀ a ∈ rec c c' s, Treated O (places c c' 0 2 true) (fun j => j + 1) c a.2 s a.1) ∧
    (∀ s, ∀ b ∈ upd 1 2 0 1 s, Updated O (places 1 2 0 2 true) 0 1 b.2 s b.1) ∧
    ∀ s, ∃ r, r ∈ _Front.columns pure rec upd 1 0 2 s := by
  let add : ℕ → ℕ → (ℕ × ℕ → List ℂ) → (ℕ × ℕ → List ℂ) :=
    fun c c' s p => if p ∈ places c c' 0 2 true then s p ++ [0] else s p
  refine ⟨⟨fun s => s, fun _ _ => (0, 0), fun _ _ => 0, fun _ _ _ => 0⟩,
    fun c c' s => pure (add c c' s, 1), fun c c' _ _ s => pure (add c c' s, 1), by decide, ?_, ?_, ?_⟩
  · intro c c' s a ha
    obtain rfl : a = (add c c' s, 1) := ha
    refine ⟨fun p hp => ⟨[0], if_pos hp, le_rfl, le_rfl, by simp, by simp [rowInner]⟩, fun _ _ => by simp,
      fun _ => by simp, fun p hp => ⟨if_neg hp, rfl⟩, fun _ _ _ => rfl⟩
  · intro s b hb
    obtain rfl : b = (add 1 2 s, 1) := hb
    exact ⟨fun p hp => ⟨[0], if_pos hp, rfl, by simp, by simp [rowInner]⟩, le_rfl, fun _ => le_rfl,
      fun p hp => ⟨if_neg hp, rfl⟩, fun _ _ _ => rfl⟩
  · intro s
    exact _Front.columns.exists_result pure _ _ 1 0 2 s (fun s => ⟨s, rfl⟩) (fun _ _ _ => ⟨_, rfl⟩)
      (fun _ _ _ _ _ => ⟨_, rfl⟩)

end arith.front

namespace arith.front

/-! ## 9. The assumptions of the contracts can be met -/

private def moduli8 : List ℕ := [256, 255, 253, 251, 247, 241, 239, 233]

private def plan8 : Rnd2aDefs.ModuliPlan := ⟨48, false, moduli8.map fun p => (p, 0)⟩

private lemma plan8_eq : Rnd2aDefs.moduliPlan 48 false = some plan8 := by
  simp [Rnd2aDefs.moduliPlan, plan8, beq_iff_eq.mp (by decide +kernel :
    (Rnd2aDefs.chooseModuli 48 false == some (moduli8.map fun p => (p, 0))) = true)]

private lemma plan8_tests : plan8.Tests := by
  unfold plan8
  have hcop : moduli8.Pairwise Nat.Coprime :=
    (by decide +kernel : moduli8.Pairwise (fun a b => Nat.gcd a b == 1)).imp fun hab => by
      simpa [Nat.Coprime] using hab
  have hfst : (moduli8.map fun p => (p, 0)).map Prod.fst = moduli8 := by
    simp [List.map_map, Function.comp_def]
  have hprod : (⟨48, false, moduli8.map fun p => (p, 0)⟩ : Rnd2aDefs.ModuliPlan).product = moduli8.prod := by
    simp [Rnd2aDefs.ModuliPlan.product, hfst]
  refine ⟨by simpa [hfst] using hcop, ?_, by simp [Rnd2aDefs.ModuliPlan.nMod, moduli8],
    by rw [hprod]; norm_num [moduli8], by norm_num [moduli8], ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact of_decide_eq_true ((List.all_eq_true.mp (by rfl : (moduli8.all fun p => decide (p ≤ 256)) = true)) p hp)
  · have hs : Nat.size moduli8.prod ≤ 64 := Nat.size_le.mpr (by norm_num [moduli8])
    simp only [Rnd2aDefs.ModuliPlan.nDigits, hprod, Rnd2aDefs.ceilDiv]
    omega

/-- The two assumptions on `frexp` can be met. -/
private lemma frexp_high : ∀ v : ℝ, 0 < v → v < 2 ^ (Int.log 2 v + 1) :=
  fun v _ => Int.lt_zpow_succ_log_self (by norm_num : 1 < 2) v

private lemma frexp_low : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (Int.log 2 v + 1 - 1) ≤ v := fun v h => by
  rw [add_sub_cancel_right]; exact Int.zpow_log_le_self (by norm_num : 1 < 2) h

/-- `form_below_ball`: the empty matrix. (The program itself stops on an empty matrix; this shows only that the
hypotheses of the contract do not contradict each other.) -/
example (M : ArithModel) (Lb : ArithLibsV5) :
    ∃ res, res ∈ form_below_ball M Lb .nan (fun v => Int.log 2 v + 1) (k := .real) (n := 0) (fun i => i.elim0) 0
      none ∧ res.1.LowerFin := by
  obtain ⟨res, h⟩ := form_below_ball.exists_result M Lb (fun v => Int.log 2 v + 1) frexp_high frexp_low (k := .real)
    (n := 0) (fun i => i.elim0) 0 none (fun i hi => absurd hi (Nat.not_lt_zero i))
  exact ⟨res, h, fun i => i.elim0⟩

/-- `gram_lower_bound`: the empty matrix, `bits = 24`. (The program itself stops on an empty matrix; this shows only
that the hypotheses of the contract do not contradict each other.) -/
example (M : ArithModel) (Lb : ArithLibsV5) :
    ∃ res, res ∈ gram_lower_bound M Lb .nan (fun v => Int.log 2 v + 1) (k := .real) (m := 0) (n := 0) (fun a => a.elim0)
      none 24 0 ∧ res.noFault ∧ res.mat.LowerFin := by
  obtain ⟨res, h⟩ := gram_lower_bound.exists_result M Lb (fun v => Int.log 2 v + 1) frexp_high frexp_low (k := .real)
    (m := 0) (n := 0) (fun a => a.elim0) none 24 0 plan8 plan8_eq plan8_tests
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  have h' := h
  unfold gram_lower_bound at h'
  obtain ⟨plan, _, u1, _, sites, _, u2, _, hpure⟩ := h'
  rw [Prog.mem_pure] at hpure
  refine ⟨res, h, ?_, fun i => i.elim0⟩
  rw [hpure]
  exact fun i hi => absurd hi (Nat.not_lt_zero i)

/-- `_Front.update`: one column, rows of zeros. -/
example (M : ArithModel) :
    ∃ r, r ∈ _Front.update M (k := .real) (fun _ V => pure V) (fun _ => 0) (fun _ => 0) 1 1 1 0 1 0 1
        ⟨float64Zero, float64Zero⟩ ∧
      (∀ pq ∈ Rnd2aDefs.cutFR M 1 1 1 0 1 0 1, ∑ _m ∈ Finset.Ico pq.1 pq.2, ‖(0 : ℂ)‖ ^ 2 ≤ 1) := by
  obtain ⟨r, hr⟩ := _Front.update.exists_result M (k := .real) (fun _ V => pure V) (fun _ => 0) (fun _ => 0)
    1 1 1 0 1 0 1 ⟨float64Zero, float64Zero⟩ (fun _ V => ⟨V, rfl⟩)
  exact ⟨r, hr, fun _ _ => by simp⟩

/-- `_Front.diagonal_block`: one place, the factor 0, a subtraction that returns the pair 0. -/
example (M : ArithModel) :
    let sub : ℂ → PairOf .real → Prog (PairOf .real) := fun _ _ => pure ⟨float64Zero, float64Zero⟩
    (∀ F ∈ (pure 0 : Prog (Matrix (Fin 1) (Fin 1) ℂ)), ∀ i, ∑ m, ‖F i m‖ ^ 2 ≤ 1) ∧
    (∀ Z V, ∀ W ∈ sub Z V, ∀ c < Rnd2aDefs.nParts (isCx .real), (part W.hi c).IsFin →
      |(part W.lo c).val| ≤ u * |(part W.hi c).val|) ∧
    (∀ i < 1, NonNegOrInf ((fun _ => float64Zero) i)) ∧
    ∃ r, r ∈ _Front.diagonal_block M (pure 0 : Prog (Matrix (Fin 1) (Fin 1) ℂ)) sub
      (fun _ _ => ⟨float64Zero, float64Zero⟩) (fun _ => float64Zero) := by
  intro sub
  refine ⟨fun F hF i => ?_, fun Z V W hW c hc _ => ?_, fun _ _ => nonNegOrInf_zero,
    _Front.diagonal_block.exists_result M _ _ _ _ ⟨0, rfl⟩ (fun _ _ => ⟨_, rfl⟩)⟩
  · obtain rfl : F = 0 := hF
    simp
  · obtain rfl : W = ⟨float64Zero, float64Zero⟩ := hW
    have : c = 0 := by rw [nParts_isCx_real] at hc; omega
    subst this
    show |(0 : ℝ)| ≤ u * |(0 : ℝ)|
    simp

/-- `_Front.panel`: one place, the factor 0. -/
example (M : ArithModel) :
    let sub : ℂ → PairOf .real → Prog (PairOf .real) := fun _ _ => pure ⟨float64Zero, float64Zero⟩
    (∀ X ∈ (pure 0 : Prog (Matrix (Fin 1) (Fin 1) ℂ)), ∀ i, ∑ m, ‖X i m‖ ^ 2 ≤ 1) ∧
    (∀ i < 1, NonNegOrInf ((fun _ => float64Zero) i)) ∧
    ∃ r, r ∈ _Front.panel M (pure 0 : Prog (Matrix (Fin 1) (Fin 1) ℂ)) 0 sub (fun _ _ => ⟨float64Zero, float64Zero⟩)
      (fun _ => float64Zero) (fun _ => float64Zero) := by
  intro sub
  refine ⟨fun X hX i => ?_, fun _ _ => nonNegOrInf_zero,
    _Front.panel.exists_result M _ _ _ _ _ _ ⟨0, rfl⟩ (fun _ _ => ⟨_, rfl⟩)⟩
  obtain rfl : X = 0 := hX
  simp

end arith.front

/-! ## 6. `eliminate_front` (lines 258-418)

`eliminate_front` of `arith/front.py` (lines 258-418), the step named in `LEAN_SCOPE.md`: the scaling, `delta` and the row
sums (lines 293-295, 359-363), `eta` and `row_bound` (380-386) with the test of line 406, the bound taken off and the
scale taken back (413-416), and the inequality of the elimination. The page is `Audit/arith/front.md`, section
`eliminate_front`.

The rounded steps are those of the array model `NSOrbit.Rnd2aDefs.FrontInput` of the old proofs; the inequality is
the proof of the supporting theorem `rnd_119`, taken over here for every `n_add`. -/

section ElimFront

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd2aDefs Common
open NSOrbit.Rnd2aA (intEntry)
open scoped BigOperators Classical ComplexConjugate Matrix

namespace arith.front

namespace eliminate_front

/-! ### The arrays of `Audit/Common` and the arrays of the old model -/

/-- `_is_complex` (line 26). -/
def isComplex : Kind → Bool
  | .real => false
  | .complex => true

/-- Part `c` of a stored number: 0 the real part, 1 the imaginary part; all other parts are 0. -/
def part : {k : Kind} → NumOf k → ℕ → Float64Val
  | .real, x, c => if c = 0 then (x : Float64Val) else float64Zero
  | .complex, z, c => if c = 0 then (z : ComplexF).1 else if c = 1 then (z : ComplexF).2 else float64Zero

/-- The stored number with the parts `w 0`, `w 1`. -/
def num : (k : Kind) → (ℕ → Float64Val) → NumOf k
  | .real, w => (w 0 : Float64Val)
  | .complex, w => ((w 0, w 1) : ComplexF)

/-- Words (row, column, part) of a square array; zero outside. -/
def words {n : ℕ} (X : Fin n → Fin n → ℕ → Float64Val) : Words :=
  fun i j c => if h : i < n ∧ j < n then X ⟨i, h.1⟩ ⟨j, h.2⟩ c else float64Zero

/-- `Mh` and `Ml` as the arrays of the old model. -/
def arrays {kd : Kind} {n : ℕ} (A : _root_.PairMat kd n n) : Rnd2aDefs.PairMat :=
  ⟨words fun i j => part (A i j).hi, words fun i j => part (A i j).lo⟩

/-- Arrays of the old model as a matrix of pairs. -/
def pairs (kd : Kind) (n : ℕ) (B : Rnd2aDefs.PairMat) : _root_.PairMat kd n n :=
  fun i j => ⟨num kd (B.hi i j), num kd (B.lo i j)⟩

/-- The arguments of one run, with the numbers that no line fixes: the two plans of moduli, the candidates `cand` of
the factor and the row norms `est` from the random vectors. -/
def input {kd : Kind} {n : ℕ} (A : _root_.PairMat kd n n) (k : ℕ) (delta : Float64Val) (margin margin1 : ℤ)
    (weights2 : Option (ℕ → Float64Val)) (bits n_add block mem : ℕ) (plan planPanel : ModuliPlan)
    (cand : Rnd2aDefs.PairMat) (est : ℕ → Float64Val) : FrontInput :=
  { cx := isComplex kd, n := n, k := k, A := arrays A, bits := bits, delta := delta, block := block, mem := mem,
    nAdd := n_add, margin := margin, margin1 := margin1, weights2 := weights2, plan := plan,
    planPanel := planPanel, cand := cand, est := est }

/-- What a call leaves behind. -/
structure Output (kd : Kind) (n : ℕ) where
  /-- The arrays `Mh`, `Ml` after the call; `S'` is read from the lower triangle of the places `k .. n-1`. -/
  mat : _root_.PairMat kd n n
  /-- The exponents `e` of line 361 (the entry `exponents` of the report). -/
  e : Fin n → ℤ

/-- The places of `R`, lines 415-416. -/
def rest {n k : ℕ} (hk : k ≤ n) : Fin (n - k) → Fin n := fun a => ⟨k + a.val, by have := a.isLt; omega⟩

end eliminate_front

/-- `eliminate_front` (lines 258-418), with `spare = 0`, `exp2_given = None`, `restore_scale = True`,
`tolerate_underflow = True`, `bits_panel = bits + 4`, `bits_inverse = 110`, and a run with `n_raised = 0` (all three
callers require it: `cells/block_leaves.py:375`, `cells/block_zero.py:417`, `cells/elimination.py:539`).

The steps of `I : FrontInput` follow the code: `I.e1` (286-292), `I.scaled1` (293), `I.shifted` (294),
`I.magnitude` (295, 362-363), `I.e2` (353-356), `I.V0` (359-360), `I.rounds` (307, 368-369), `I.eta` (383),
`I.rowBound` (384), `I.S1` (413), `I.result` (416). The factor and the updates between them are those of
`_Front.columns` and `_Front.update`. The test with random vectors (297-307, 409) can only end the call, so it is
left out. `mem` is a whole number here (`4e9` in the program).

Two limits of the model. `I.e1` and `I.e2` use `pow2Exponent`, which is `torch.frexp` with both halves of
`1/2 ≤ m < 1` (`pow2_exponent_eq`): the lower half, L11, is built in here and is not a visible
hypothesis. The proof on the page holds for any exponents. `I.NoReport` also asks that reading the factor again
reports nothing also where the program does not read it again (only for `k = n`, on real diagonal blocks). -/
noncomputable def eliminate_front (M : ArithModel) (Lb : ArithLibsV5) {kd : Kind} {n : ℕ}
    (A : _root_.PairMat kd n n) (k : ℕ) (delta : Float64Val) (margin margin1 : ℤ)
    (weights2 : Option (ℕ → Float64Val)) (bits n_add block mem : ℕ) : Prog (eliminate_front.Output kd n) := do
  -- lines 130-131: the moduli of the two kinds of products, with the tests of the constructor
  let plan ← Prog.any fun P => moduliPlan (2 * bits) (eliminate_front.isComplex kd) = some P
  Prog.require plan.Tests
  let planPanel ← Prog.any fun P => moduliPlan (bits + 4 + 110) (eliminate_front.isComplex kd) = some P
  -- lines 197-200 and 230: the candidates of the factor (proposals: any numbers)
  let cand ← Prog.any fun _ : Rnd2aDefs.PairMat => True
  -- lines 344-352: the row norms from random vectors (any numbers)
  let est ← Prog.any fun _ : ℕ → Float64Val => True
  let I := eliminate_front.input A k delta margin margin1 weights2 bits n_add block mem plan planPanel cand est
  -- line 277, and `k ≥ 1` (line 294 cannot be started on an empty block)
  Prog.require (1 ≤ k ∧ block % 256 = 0 ∧ 0 < block)
  -- lines 278-280: the diagonal of a complex matrix is real
  Prog.require (I.cx = true → ∀ i < I.n, fEq (I.A.hi i i 1) float64Zero ∧ fEq (I.A.lo i i 1) float64Zero)
  -- line 405: no fault up to there; line 380: the sizes
  Prog.require (I.NoReport M Lb)
  -- line 406 (`below` and `finite`) and line 417 (no fault of line 416)
  Prog.require (I.Accepted M Lb)
  pure ⟨eliminate_front.pairs kd n (I.result M Lb), fun i => I.e M Lb i⟩

/-- A result exists if the plans exist and the tests pass for some candidates and estimates. -/
theorem eliminate_front.exists_result (M : ArithModel) (Lb : ArithLibsV5) {kd : Kind} {n : ℕ}
    (A : _root_.PairMat kd n n) (k : ℕ) (delta : Float64Val) (margin margin1 : ℤ)
    (weights2 : Option (ℕ → Float64Val)) (bits n_add block mem : ℕ) (plan planPanel : ModuliPlan)
    (cand : Rnd2aDefs.PairMat) (est : ℕ → Float64Val) (I : FrontInput)
    (hI : I = eliminate_front.input A k delta margin margin1 weights2 bits n_add block mem plan planPanel cand est)
    (hp : moduliPlan (2 * bits) (eliminate_front.isComplex kd) = some plan) (ht : plan.Tests)
    (hq : moduliPlan (bits + 4 + 110) (eliminate_front.isComplex kd) = some planPanel)
    (hsize : 1 ≤ k ∧ block % 256 = 0 ∧ 0 < block)
    (hdiag : I.cx = true → ∀ i < I.n, fEq (I.A.hi i i 1) float64Zero ∧ fEq (I.A.lo i i 1) float64Zero)
    (hNo : I.NoReport M Lb) (hAcc : I.Accepted M Lb) :
    ∃ res, res ∈ eliminate_front M Lb A k delta margin margin1 weights2 bits n_add block mem := by
  subst hI
  exact ⟨_, plan, hp, (), ht, planPanel, hq, cand, trivial, est, trivial, (), hsize, (), hdiag, (), hNo, (), hAcc,
    rfl⟩

end arith.front

namespace arith.front.eliminate_front

open NSOrbit.Rnd2aB NSOrbit.LapRnd121Asm NSOrbit.LapRnd119Main NSOrbit.LapRnd119Form

/-! ### Single words -/

lemma exists_mantissa {a : ℝ} (ha : IsFloat64Unbounded a) (E : ℤ) :
    ∃ m e : ℤ, |m| ≤ 2 ^ 53 - 1 ∧ -1074 ≤ e ∧ a = (m : ℝ) * (2 : ℝ) ^ e ∧
      a * (2 : ℝ) ^ E = (m : ℝ) * (2 : ℝ) ^ (e + E) := by
  obtain ⟨m, e, hm, he, rfl⟩ := ha
  exact ⟨m, e, hm, he, rfl, by rw [zpow_add₀ (two_ne_zero' ℝ)]; ring⟩

/-- A number with a mantissa below `2^53` and size at least `2^k` has an exponent above `k − 53`. -/
lemma exponent_of_size {m e k : ℤ} (hm : |m| ≤ 2 ^ 53 - 1) (h : (2 : ℝ) ^ k ≤ |(m : ℝ) * (2 : ℝ) ^ e|) :
    k - 53 < e := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos two_pos _
  have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
    have : |m| < 2 ^ 53 := by omega
    exact_mod_cast this
  rw [abs_mul, abs_of_pos h2] at h
  have : (2 : ℝ) ^ k < (2 : ℝ) ^ (53 + e) := by
    rw [zpow_add₀ (two_ne_zero' ℝ)]
    exact h.trans_lt (mul_lt_mul_of_pos_right hm' h2)
  have := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 this
  omega

/-- A pair `h, l` with `|l| ≤ u |h|` after a scaling without overflow of `h` (lines 293, 359-360, 416). This is the
lemma `scale_pair` of `Audit/arith/kernels/front_kernels.lean` (private there), with the finiteness of `l'` added. -/
lemma scale_low (M : ArithModel) (E : ℤ) (h1 : -900 ≤ E) (h2 : E ≤ 900) (h l : Float64Val) (hh : h.IsFin)
    (hl : l.IsFin) (small : |l.val| ≤ u * |h.val|) (yfin : (M.mul_rn h (pow2i E)).IsFin) :
    (M.mul_rn l (pow2i E)).IsFin ∧ |(M.mul_rn l (pow2i E)).val| ≤ 2 * u * |(M.mul_rn h (pow2i E)).val| ∧
      ((2 : ℝ) ^ (-969 : ℤ) ≤ |(M.mul_rn h (pow2i E)).val| →
        |(M.mul_rn l (pow2i E)).val| ≤ u * |(M.mul_rn h (pow2i E)).val|) := by
  set h' := M.mul_rn h (pow2i E) with hh'
  set l' := M.mul_rn l (pow2i E) with hl'
  have ffin : (pow2i E).IsFin ∧ (pow2i E).val = (2 : ℝ) ^ E := by
    rw [pow2i_eq E (by omega) (by omega)]; exact ⟨trivial, rfl⟩
  obtain ⟨ffin, fval⟩ := ffin
  have hv : h'.val = M.rn (h.val * (2 : ℝ) ^ E) := by
    rw [hh', mul_rn_val M yfin, fval]
  have lp : l' = roundRNVal M.rn M.rn_mem (l.val * (2 : ℝ) ^ E) := by
    rw [hl', mul_rn_finite M hl ffin, fval]
  have hrn : |M.rn (h.val * (2 : ℝ) ^ E)| ≤ omegaMax := by
    have f := yfin
    rw [hh', mul_rn_finite M hh ffin, roundRNVal_isFin_iff, fval] at f
    exact f
  have pos : (0 : ℝ) < 2 ^ E := zpow_pos two_pos _
  have le : |l.val * (2 : ℝ) ^ E| ≤ u * |h.val * (2 : ℝ) ^ E| := by
    rw [abs_mul, abs_mul, abs_of_pos pos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right small pos.le
  set X := h.val * (2 : ℝ) ^ E with hX
  set Y := l.val * (2 : ℝ) ^ E with hY
  have u0 := u_nonneg
  have XΩ : |X| ≤ omegaMax := by
    rcases le_or_gt 0 E with hE | hE
    · obtain ⟨m, e, hm, he, -, hme⟩ := exists_mantissa (isFloat64Unbounded_val hh) E
      rw [← hX] at hme
      have Xf : IsFloat64Unbounded X := ⟨m, e + E, hm, by omega, hme⟩
      rwa [rn_of_unbounded M Xf] at hrn
    · rw [hX, abs_mul, abs_of_pos pos]
      have h1' : (2 : ℝ) ^ E ≤ 1 := by
        have := zpow_le_zpow_right₀ (one_le_two (α := ℝ)) hE.le
        rwa [zpow_zero] at this
      exact le_trans (mul_le_of_le_one_right (abs_nonneg _) h1') (abs_val_le hh)
  have YΩ : |M.rn Y| ≤ omegaMax := by
    refine abs_rn_le_of_abs_le M isFloat64Unbounded_omegaMax (le.trans ?_)
    calc u * |X| ≤ 1 * omegaMax := mul_le_mul u_lt_one.le XΩ (abs_nonneg _) zero_le_one
      _ = omegaMax := one_mul _
  have lfin : l'.IsFin := by rw [lp]; exact (roundRNVal_isFin_iff M).2 YΩ
  have lval : l'.val = M.rn Y := by rw [lp]; exact roundRNVal_val M ((roundRNVal_isFin_iff M).2 YΩ)
  refine ⟨lfin, ?_⟩
  rw [lval]
  have half : u * (2 : ℝ) ^ (-1022 : ℤ) = etaMin / 2 := etaMin_half_eq_u_mul.symm
  by_cases big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |X|
  · obtain ⟨m, e, hm, he, -, hme⟩ := exists_mantissa (isFloat64Unbounded_val hh) E
    rw [← hX] at hme
    have ee := exponent_of_size hm (hme ▸ big)
    have Xf : IsFloat64Unbounded X := ⟨m, e + E, hm, by omega, hme⟩
    have hX' : h'.val = X := by rw [hv]; exact rn_of_unbounded M Xf
    rw [hX']
    by_cases large : (2 : ℝ) ^ (-969 : ℤ) ≤ |X|
    · have ee' := exponent_of_size hm (hme ▸ large)
      have uf : IsFloat64Unbounded (u * |X|) := by
        refine ⟨|m|, e + E - 53, by rwa [abs_abs], by omega, ?_⟩
        rw [hme, abs_mul, abs_of_pos (zpow_pos two_pos _ : (0 : ℝ) < 2 ^ (e + E)), Int.cast_abs,
          zpow_sub₀ (two_ne_zero' ℝ)]
        unfold u
        rw [zpow_neg]
        norm_num
        ring
      have b := abs_rn_le_of_abs_le M uf le
      refine ⟨b.trans ?_, fun _ => b⟩
      nlinarith [mul_nonneg u0 (abs_nonneg X)]
    · refine ⟨?_, fun c => absurd c large⟩
      have Ys : |Y| < (2 : ℝ) ^ (-1022 : ℤ) := by
        have : |X| < (2 : ℝ) ^ (-969 : ℤ) := lt_of_not_ge large
        refine lt_of_le_of_lt le ?_
        calc u * |X| < u * (2 : ℝ) ^ (-969 : ℤ) := mul_lt_mul_of_pos_left this u_pos
          _ = (2 : ℝ) ^ (-1022 : ℤ) := by unfold u; rw [← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
      have err : |M.rn Y - Y| ≤ etaMin / 2 := by
        refine ((NSOrbit.KitFloat.Facts.facts M).2.2.2.1 _).2.trans (max_le ?_ le_rfl)
        rw [← half]; exact mul_le_mul_of_nonneg_left Ys.le u0
      have tri : |M.rn Y| ≤ |Y| + etaMin / 2 := by
        have := abs_sub_abs_le_abs_sub (M.rn Y) Y
        linarith
      have : etaMin / 2 ≤ u * |X| := by rw [← half]; exact mul_le_mul_of_nonneg_left big u0
      linarith
  · have Xs : |X| < (2 : ℝ) ^ (-1022 : ℤ) := lt_of_not_ge big
    have Ys : |Y| < etaMin / 2 := by
      refine lt_of_le_of_lt le ?_
      rw [← half]
      exact mul_lt_mul_of_pos_left Xs u_pos
    have Y0 : M.rn Y = 0 := by
      have near : |M.rn Y - Y| ≤ |Y| := by
        have := M.rn_nearest Y 0 isFloat64Unbounded_zero
        rwa [zero_sub, abs_neg] at this
      obtain ⟨n, hn⟩ := exists_int_mul_etaMin (M.rn_mem Y)
      have two : |M.rn Y| < etaMin := by
        have := abs_sub_abs_le_abs_sub (M.rn Y) Y
        linarith
      rw [hn, abs_mul, abs_of_pos etaMin_pos] at two
      have : |(n : ℝ)| < 1 := by
        by_contra c
        exact absurd two (not_lt.2 (le_mul_of_one_le_left etaMin_nonneg (le_of_not_gt c)))
      have : n = 0 := by
        have : |n| < 1 := by exact_mod_cast this
        exact Int.abs_lt_one_iff.1 this
      rw [hn, this]; simp
    rw [Y0, abs_zero]
    exact ⟨mul_nonneg (mul_nonneg two_pos.le u0) (abs_nonneg _), fun _ => mul_nonneg u0 (abs_nonneg _)⟩

/-- A double below the rounded `x` is below `x` (the test `|y| < 1e300` of the scaling kernel). -/
lemma lt_of_fLt_lit (M : ArithModel) {y : Float64Val} (hy : y.IsFin) {x : ℝ} (hx : |x| ≤ omegaMax)
    (h : fLt y.abs (Rnd2aDefs.lit M x)) : |y.val| < x := by
  obtain ⟨lfin, lval⟩ : (Rnd2aDefs.lit M x).IsFin ∧ (Rnd2aDefs.lit M x).val = M.rn x := lit_val M hx
  obtain ⟨w, hw, we⟩ := exists_finite_of_isFin lfin
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hy
  rw [we] at h lval
  have h' : |v| < w := h
  have ew : w = M.rn x := lval
  rw [ew] at h'
  show |v| < x
  by_contra c
  have c' : x ≤ |v| := le_of_not_gt c
  have dv : IsFloat64Unbounded |v| := by
    rcases abs_choice v with e | e
    · rw [e]; exact hv.1
    · rw [e]
      obtain ⟨m, ex, hm, hex, he⟩ := hv.1
      exact ⟨-m, ex, by rwa [abs_neg], hex, by rw [he]; push_cast; ring⟩
  have near := M.rn_nearest x |v| dv
  rw [abs_of_nonneg (sub_nonneg.2 c'), abs_of_pos (by linarith : 0 < M.rn x - x)] at near
  linarith

lemma sumExact_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (hs : (sumExact M a b).1.IsFin) (hsmall : |b.val| < omegaMax) : (sumExact M a b).2.IsFin := by
  obtain ⟨av, hav, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨bv, hbv, rfl⟩ := exists_finite_of_isFin hb
  obtain ⟨sv, hsv, se⟩ := exists_finite_of_isFin hs
  exact (rnd_04 M _ _).1.2.2 av hav bv hbv sv hsv rfl rfl se hsmall

lemma sumExact_rel (M : ArithModel) {a b : Float64Val} (h1 : (sumExact M a b).1.IsFin)
    (h2 : (sumExact M a b).2.IsFin) : |(sumExact M a b).2.val| ≤ u * |(sumExact M a b).1.val| := by
  obtain ⟨s, hs, hseq⟩ := exists_finite_of_isFin h1
  obtain ⟨ev, hev, heeq⟩ := exists_finite_of_isFin h2
  obtain ⟨-, -, -, -, -, -, -, -, herr⟩ := (rnd_04 M a b).1.2.1 s hs ev hev (Prod.ext hseq heeq)
  rw [heeq, hseq]
  exact herr

/-- A number far below the largest double: `u Ω + u Ω`, or its rounding. -/
lemma small_lt_omega {x : ℝ} (h : |x| ≤ (2 : ℝ) ^ (972 : ℤ)) : |x| < omegaMax :=
  lt_of_le_of_lt h (lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num) (by norm_num : (972 : ℤ) < 1023))
    (two_zpow_le_omegaMax le_rfl))

lemma two_u_omega {a b : ℝ} (ha : |a| ≤ u * omegaMax) (hb : |b| ≤ u * omegaMax) :
    |a + b| ≤ (2 : ℝ) ^ (972 : ℤ) := by
  have h : omegaMax ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    unfold omegaMax
    exact sub_le_self _ (zpow_nonneg (by norm_num) _)
  have h1 : u * omegaMax ≤ (2 : ℝ) ^ (971 : ℤ) := by
    refine le_trans (mul_le_mul_of_nonneg_left h u_nonneg) (le_of_eq ?_)
    unfold u
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have h2 : (2 : ℝ) ^ (972 : ℤ) = (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) := by
    rw [show (972 : ℤ) = 1 + 971 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  rw [h2]
  exact le_trans (abs_add_le _ _) (add_le_add (ha.trans h1) (hb.trans h1))

/-- The last four sums of `crt_finish`: a finite high word comes with a finite low word at most `u` times it. -/
lemma tail_low (M : ArithModel) (a c d : Float64Val) :
    let mt := sumExact M c d
    let ht := sumExact M a mt.1
    let lt := sumExact M ht.2 mt.2
    let o := sumExact M ht.1 lt.1
    o.1.IsFin → o.2.IsFin ∧ |o.2.val| ≤ u * |o.1.val| := by
  intro mt ht lt o h
  have h1 := LapRnd147Aux1.add_fin M ht.1 lt.1 h
  have h2 := LapRnd147Aux1.add_fin M ht.2 mt.2 h1.2.1
  have h3 := sumExact_back M (a := a) (b := mt.1) h2.1
  have h4 := sumExact_back M (a := c) (b := d) h2.2.1
  have e1 : |ht.2.val| ≤ u * omegaMax := sumExact_low M a mt.1 h3.1 h2.1
  have e2 : |mt.2.val| ≤ u * omegaMax := sumExact_low M c d h4.1 h2.2.1
  have e3 : |lt.1.val| ≤ (2 : ℝ) ^ (972 : ℤ) := by
    show |(M.add_rn ht.2 mt.2).val| ≤ _
    rw [h2.2.2]
    exact abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) (two_u_omega e1 e2)
  have f := sumExact_fin M h1.1 h1.2.1 h (small_lt_omega e3)
  exact ⟨f, sumExact_rel M h f⟩

lemma product_low (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (A B : RowInts) (xa xb : ResidueRow)
    (alpha : Float64Val) (V : PairEntry) (c : ℕ)
    (h : (productOfIntegers M Lb P A B xa xb alpha V c).outHi.IsFin) :
    (productOfIntegers M Lb P A B xa xb alpha V c).outLo.IsFin ∧
      |(productOfIntegers M Lb P A B xa xb alpha V c).outLo.val| ≤
        u * |(productOfIntegers M Lb P A B xa xb alpha V c).outHi.val| :=
  tail_low M _ _ _ h

/-- `diag_add` (line 413) on a pair with a small low word: the new low word is small. -/
lemma diag_norm {M : ArithModel} {Lb : ArithLibsV5} (hO : OutsideFactsV5 M Lb) (p : Float64Val × Float64Val)
    (v : Float64Val) (h1 : (diagAdd M Lb p v minusOne).1.IsFin)
    (hnorm : p.1.IsFin → p.2.IsFin → |p.2.val| ≤ u * omegaMax) :
    (diagAdd M Lb p v minusOne).2.IsFin ∧
      |(diagAdd M Lb p v minusOne).2.val| ≤ u * |(diagAdd M Lb p v minusOne).1.val| := by
  set x := M.mul_rn minusOne v with hx
  set se := sumExact M p.1 x with hse
  set t := Lb.add_rd p.2 se.2 with ht
  have e : diagAdd M Lb p v minusOne = sumExact M se.1 t := rfl
  rw [e] at h1 ⊢
  have a1 := LapRnd147Aux1.add_fin M se.1 t h1
  have hse1 : se.1.IsFin := a1.1
  have htf : t.IsFin := a1.2.1
  have rd := add_rd_fin hO htf
  have back := sumExact_back M (a := p.1) (b := x) rd.2
  have hse2 : |se.2.val| ≤ u * omegaMax := sumExact_low M p.1 x back.1 rd.2
  have hsum : |t.val| ≤ (2 : ℝ) ^ (972 : ℤ) :=
    add_rd_small hO htf (two_u_omega (hnorm back.2.1 rd.1) hse2)
  have f := sumExact_fin M hse1 htf h1 (small_lt_omega hsum)
  exact ⟨f, sumExact_rel M h1 f⟩

lemma mul_zero_val (M : ArithModel) {a b : Float64Val} (ha : a.val = 0) : (M.mul_rn a b).val = 0 := by
  by_cases h : (M.mul_rn a b).IsFin
  · rw [(LapRnd147Aux3.mul_fin M a b h).2.2, ha, zero_mul, rn_zero]
  · exact val_nonfin h

lemma scale_zero (M : ArithModel) (E : ℤ) {x : Float64Val} (hx : x.val = 0) : (scalePow2 M E x).val = 0 := by
  unfold scalePow2
  split_ifs
  · exact hx
  · exact mul_zero_val M hx

lemma fEq_val {x : Float64Val} (h : fEq x float64Zero) : x.val = 0 := by
  cases x
  · exact h
  all_goals exact h.elim

/-- Rounding keeps the order of numbers that are not negative, also in what overflows. -/
lemma rv_mono (M : ArithModel) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : (roundRNVal M.rn M.rn_mem y).IsFin) :
    (roundRNVal M.rn M.rn_mem x).IsFin ∧ 0 ≤ (roundRNVal M.rn M.rn_mem x).val ∧
      (roundRNVal M.rn M.rn_mem x).val ≤ (roundRNVal M.rn M.rn_mem y).val := by
  have h0 : 0 ≤ M.rn x := by simpa [rn_zero] using rn_mono M hx
  have h1 := rn_mono M hxy
  have yv := roundRNVal_val M hy
  rw [roundRNVal_isFin_iff] at hy
  have xf : (roundRNVal M.rn M.rn_mem x).IsFin := by
    rw [roundRNVal_isFin_iff, abs_of_nonneg h0]
    exact h1.trans (le_trans (le_abs_self _) hy)
  have xv := roundRNVal_val M xf
  exact ⟨xf, by rw [xv]; exact h0, by rw [xv, yv]; exact h1⟩

lemma f64_fin_val {x : ℝ} (h : (f64 x).IsFin) : (f64 x).val = x := by
  unfold f64 at h ⊢
  split_ifs at h ⊢
  · rfl
  · exact h.elim

/-! ### The row bound does not fall when `n_add` grows (lines 383-384) -/

variable (M : ArithModel) (Lb : ArithLibsV5) (I : FrontInput)

lemma sums_nonneg (hkn : I.k ≤ I.n) (hn : I.n < 2 ^ 22) (hblock : 0 < I.block) (i : ℕ) (hi : i < I.n) :
    ((I.resid M Lb i).IsFin → 0 ≤ (I.resid M Lb i).val) ∧
      ((I.magnitude M Lb i).IsFin → 0 ≤ (I.magnitude M Lb i).val) := by
  have hstep : 0 < I.panelStep M := by
    unfold FrontInput.panelStep
    exact lt_min (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by norm_num)
  have hn24 : I.n < 2 ^ 24 := lt_of_lt_of_le hn (by norm_num)
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · refine le_trans (Finset.sum_nonneg fun j _ => ?_)
      (LapRnd118G.resid_bound M I.cx (I.residual M Lb) I.block (I.panelStep M) I.k I.n hblock hstep hkn hn24 i hi hf)
    split_ifs
    · exact LapRnd118F.w1_nonneg _ _ _ _
    · exact le_rfl
  · exact le_trans (Finset.sum_nonneg fun j _ => LapRnd118F.ews_nonneg _ _ _ _ _)
      (LapRnd118G.magnitude_bound M Lb I hkn hn i hi hf).1

lemma rowBound_mono (hkn : I.k ≤ I.n) (hn : I.n < 2 ^ 22) (hblock : 0 < I.block) (ha : I.nAdd < 2 ^ 20)
    (hR : I.rounds M < 2 ^ 24) (i : ℕ) (hi : i < I.n) (hfin : (I.rowBound M Lb i).IsFin) :
    (({ I with nAdd := 0 } : FrontInput).rowBound M Lb i).IsFin ∧
      (({ I with nAdd := 0 } : FrontInput).rowBound M Lb i).val ≤ (I.rowBound M Lb i).val := by
  have hn0 := sums_nonneg M Lb I hkn hn hblock i hi
  have e0 : ({ I with nAdd := 0 } : FrontInput).rowBound M Lb i =
      M.mul_rn (M.add_rn (M.mul_rn (I.resid M Lb i) (f64 (1 + (2 : ℝ) ^ (-51 : ℤ))))
        (M.mul_rn (M.mul_rn (f64 ((2 : ℝ) ^ (-104 : ℤ))) (Rnd2aDefs.lit M ((I.rounds M : ℕ) : ℝ)))
          (M.add_rn (I.magnitude M Lb i) (Rnd2aDefs.lit M (((I.rounds M + 1) * I.n : ℕ) : ℝ))))) sumFactor := rfl
  have e1 : I.rowBound M Lb i =
      M.mul_rn (M.add_rn (M.mul_rn (I.resid M Lb i) (f64 (1 + (2 : ℝ) ^ (-51 : ℤ))))
        (M.mul_rn (M.mul_rn (f64 ((2 : ℝ) ^ (-104 : ℤ))) (Rnd2aDefs.lit M ((I.rounds M + 2 * I.nAdd : ℕ) : ℝ)))
          (M.add_rn (I.magnitude M Lb i) (Rnd2aDefs.lit M (((I.rounds M + 1) * I.n : ℕ) : ℝ))))) sumFactor := rfl
  rw [e0]
  rw [e1] at hfin ⊢
  set q := I.rounds M with hq
  set r := I.resid M Lb i with hr
  set m := I.magnitude M Lb i with hm
  have hq52 : q ≤ 2 ^ 52 := le_of_lt (lt_of_lt_of_le hR (by norm_num))
  have hq52' : q + 2 * I.nAdd ≤ 2 ^ 52 := by
    have : q + 2 * I.nAdd ≤ 2 ^ 24 + 2 * 2 ^ 20 := by omega
    exact this.trans (by norm_num)
  have hL52 : (q + 1) * I.n ≤ 2 ^ 52 := by
    have h := Nat.mul_le_mul (show q + 1 ≤ 2 ^ 24 by omega) (le_of_lt hn)
    exact h.trans (by norm_num)
  have hL := LapRnd121Float.lit_nat M hL52
  rw [LapRnd121Float.mul_pow_lit M hq52'] at hfin ⊢
  rw [LapRnd121Float.mul_pow_lit M hq52]
  set L := Rnd2aDefs.lit M (((q + 1) * I.n : ℕ) : ℝ) with hLd
  set c := f64 (1 + (2 : ℝ) ^ (-51 : ℤ)) with hc
  set P := M.mul_rn r c with hP
  set A := M.add_rn m L with hA
  set ev := (2 : ℝ) ^ (-104 : ℤ) * ((q + 2 * I.nAdd : ℕ) : ℝ) with hev
  set ev0 := (2 : ℝ) ^ (-104 : ℤ) * ((q : ℕ) : ℝ) with hev0
  have hCf := (LapRnd147Aux3.mul_fin M _ sumFactor hfin).1
  have hSf := (LapRnd147Aux3.mul_fin M _ sumFactor hfin).2.1
  obtain ⟨hPf, hBf, -⟩ := LapRnd147Aux1.add_fin M P _ hCf
  have hEf := (LapRnd147Aux3.mul_fin M _ A hBf).1
  have hAf := (LapRnd147Aux3.mul_fin M _ A hBf).2.1
  obtain ⟨hmf, hLf, hAv⟩ := LapRnd147Aux1.add_fin M m L hAf
  have hrf := (LapRnd147Aux3.mul_fin M r c hPf).1
  have hcf := (LapRnd147Aux3.mul_fin M r c hPf).2.1
  have hLv : 0 ≤ L.val := by rw [hL]; exact Nat.cast_nonneg _
  have hA0 : 0 ≤ A.val := by
    rw [hAv]
    simpa [rn_zero] using rn_mono M (add_nonneg (hn0.2 hmf) hLv)
  have hcv : 0 ≤ c.val := by
    rw [hc, f64_fin_val (hc ▸ hcf)]; positivity
  have hP0 : 0 ≤ P.val := by
    rw [hP, (LapRnd147Aux3.mul_fin M r c hPf).2.2]
    simpa [rn_zero] using rn_mono M (mul_nonneg (hn0.1 hrf) hcv)
  have hee : ev0 ≤ ev := by
    refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (by norm_num) _)
    exact_mod_cast Nat.le_add_right _ _
  have hev00 : 0 ≤ ev0 := mul_nonneg (zpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
  -- the product `eta * (magnitude + (rounds + 1) n)`
  have hE0 : IsFloat64 ev0 := LapRnd121Float.isFloat64_nat_mul_zpow hq52 (by norm_num) (by norm_num)
  have hB : ∀ (w : ℝ) (hw : IsFloat64 w),
      M.mul_rn (.finite w hw) A = roundRNVal M.rn M.rn_mem (w * A.val) := by
    intro w hw
    rw [mul_rn_finite M (a := .finite w hw) trivial hAf]; rfl
  rw [hB] at hfin hCf hBf ⊢
  rw [hB]
  have s1 := rv_mono M (mul_nonneg hev00 hA0) (mul_le_mul_of_nonneg_right hee hA0) hBf
  -- the sum
  set B := roundRNVal M.rn M.rn_mem (ev * A.val) with hBd
  set B0 := roundRNVal M.rn M.rn_mem (ev0 * A.val) with hB0d
  have hadd : ∀ b : Float64Val, b.IsFin → M.add_rn P b = roundRNVal M.rn M.rn_mem (P.val + b.val) :=
    fun b hb => add_rn_finite M hPf hb
  rw [hadd B hBf] at hfin hCf ⊢
  rw [hadd B0 s1.1]
  have s2 := rv_mono M (add_nonneg hP0 s1.2.1) (add_le_add (le_refl P.val) s1.2.2) hCf
  -- the factor `SUM_FACTOR`
  have hS0 : 0 ≤ sumFactor.val := by
    unfold sumFactor at hSf ⊢
    rw [f64_fin_val hSf]; positivity
  have hmul : ∀ b : Float64Val, b.IsFin →
      M.mul_rn b sumFactor = roundRNVal M.rn M.rn_mem (b.val * sumFactor.val) :=
    fun b hb => mul_rn_finite M hb hSf
  rw [hmul _ hCf] at hfin ⊢
  rw [hmul _ s2.1]
  have s3 := rv_mono M (mul_nonneg s2.2.1 hS0) (mul_le_mul_of_nonneg_right s2.2.2 hS0) hfin
  exact ⟨s3.1, s3.2.2⟩

/-! ### The places of `R` after the last update (lines 369, 413, 416) -/

lemma piecesRR_ne (hk1 : 1 ≤ I.k) (hkn : I.k ≤ I.n) (hblock : 0 < I.block) (hlt : I.k < I.n) :
    I.piecesRR M ≠ [] := by
  have h := ((rnd_117.2.1 M I hk1 hkn hblock).2 hlt).1
  intro hc
  rw [hc] at h
  simp at h

/-- After an update the low word of a finite high word is at most `u` times it (all places, both parts). -/
lemma S0_low (hne : I.piecesRR M ≠ []) (i j c : ℕ) (h : ((I.S0 M Lb).hi i j c).IsFin) :
    ((I.S0 M Lb).lo i j c).IsFin ∧ |((I.S0 M Lb).lo i j c).val| ≤ u * |((I.S0 M Lb).hi i j c).val| := by
  obtain ⟨l, p, hl⟩ : ∃ l p, I.piecesRR M = l ++ [p] :=
    ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have e : (I.elim M).afterPieces M Lb (I.F M Lb) i j ((I.V0 M Lb).entry i j) (I.piecesRR M) =
      (I.elim M).subtractPiece M Lb (I.F M Lb) i j
        ((I.elim M).afterPieces M Lb (I.F M Lb) i j ((I.V0 M Lb).entry i j) l) p := by
    unfold Elim.afterPieces
    rw [hl, List.foldl_append]
    rfl
  have e1 : (I.S0 M Lb).hi i j c =
      (((I.elim M).subtractPiece M Lb (I.F M Lb) i j
        ((I.elim M).afterPieces M Lb (I.F M Lb) i j ((I.V0 M Lb).entry i j) l) p) c).1 := by
    rw [← e]; rfl
  have e2 : (I.S0 M Lb).lo i j c =
      (((I.elim M).subtractPiece M Lb (I.F M Lb) i j
        ((I.elim M).afterPieces M Lb (I.F M Lb) i j ((I.V0 M Lb).entry i j) l) p) c).2 := by
    rw [← e]; rfl
  rw [e1] at h ⊢
  rw [e2]
  exact product_low M Lb _ _ _ _ _ _ _ _ h

/-- The same after `row_bound` is taken off (line 413). -/
lemma S1_low (hO : OutsideFactsV5 M Lb) (hne : I.piecesRR M ≠ []) (i j c : ℕ)
    (h : ((I.S1 M Lb).hi i j c).IsFin) :
    ((I.S1 M Lb).lo i j c).IsFin ∧ |((I.S1 M Lb).lo i j c).val| ≤ u * |((I.S1 M Lb).hi i j c).val| := by
  by_cases hd : i = j ∧ c = 0 ∧ (I.k ≤ i ∧ i < I.n)
  · have e1 : (I.S1 M Lb).hi i j c = (diagAdd M Lb ((I.S0 M Lb).hi i j c, (I.S0 M Lb).lo i j c)
        (I.rowBound M Lb i) minusOne).1 := by
      simp only [FrontInput.S1, diagAddMat]; rw [if_pos hd]
    have e2 : (I.S1 M Lb).lo i j c = (diagAdd M Lb ((I.S0 M Lb).hi i j c, (I.S0 M Lb).lo i j c)
        (I.rowBound M Lb i) minusOne).2 := by
      simp only [FrontInput.S1, diagAddMat]; rw [if_pos hd]
    rw [e1] at h ⊢
    rw [e2]
    exact diag_norm hO _ _ h fun h1 _ =>
      le_trans (S0_low M Lb I hne i j c h1).2 (mul_le_mul_of_nonneg_left (abs_val_le h1) u_nonneg)
  · have e1 : (I.S1 M Lb).hi i j c = (I.S0 M Lb).hi i j c := by
      simp only [FrontInput.S1, diagAddMat]; rw [if_neg hd]
    have e2 : (I.S1 M Lb).lo i j c = (I.S0 M Lb).lo i j c := by
      simp only [FrontInput.S1, diagAddMat]; rw [if_neg hd]
    rw [e1] at h ⊢
    rw [e2]
    exact S0_low M Lb I hne i j c h

/-- The words of the returned matrix (line 416). -/
lemma result_words (hO : OutsideFactsV5 M Lb) (hAcc : I.Accepted M Lb) (hne : I.k < I.n → I.piecesRR M ≠ [])
    (i j c : ℕ) (hs : I.k ≤ j ∧ j ≤ i ∧ i < I.n) (hc : c < nParts I.cx) :
    ((I.result M Lb).hi i j c).IsFin ∧ ((I.result M Lb).lo i j c).IsFin ∧
      |((I.result M Lb).hi i j c).val| < 10 ^ 300 ∧
      |((I.result M Lb).lo i j c).val| ≤ 2 * u * |((I.result M Lb).hi i j c).val| ∧
      ((2 : ℝ) ^ (-969 : ℤ) ≤ |((I.result M Lb).hi i j c).val| →
        |((I.result M Lb).lo i j c).val| ≤ u * |((I.result M Lb).hi i j c).val|) ∧
      (((I.S1 M Lb).hi i j c).val = 0 → ((I.S1 M Lb).lo i j c).val = 0 →
        ((I.result M Lb).hi i j c).val = 0 ∧ ((I.result M Lb).lo i j c).val = 0) := by
  have hne' : I.piecesRR M ≠ [] := hne (by omega)
  set E : ℤ := I.e M Lb i + I.e M Lb j with hE
  obtain ⟨⟨hE1, hE2, -, hlt⟩, -⟩ := hAcc.2.2 i j hs c hc
  change -900 ≤ E at hE1
  change E ≤ 900 at hE2
  change true = true → fLt (M.mul_rn ((I.S1 M Lb).hi i j c) (pow2i E)).abs (Rnd2aDefs.lit M (10 ^ 300)) at hlt
  have ew : ∀ x : Float64Val, scalePow2 M E x = M.mul_rn x (pow2i E) := by
    intro x
    unfold scalePow2
    rw [if_neg (by omega)]
  have e1 : (I.result M Lb).hi i j c = M.mul_rn ((I.S1 M Lb).hi i j c) (pow2i E) := by
    rw [← ew]; simp only [FrontInput.result, scaleMat]; rw [if_pos hs]
  have e2 : (I.result M Lb).lo i j c = M.mul_rn ((I.S1 M Lb).lo i j c) (pow2i E) := by
    rw [← ew]; simp only [FrontInput.result, scaleMat]; rw [if_pos hs]
  have hlt' := hlt rfl
  have yfin : (M.mul_rn ((I.S1 M Lb).hi i j c) (pow2i E)).IsFin := fLt_abs_fin hlt'
  have xfin := (LapRnd147Aux3.mul_fin M _ _ yfin).1
  have low := S1_low M Lb I hO hne' i j c xfin
  have s := scale_low M E hE1 hE2 _ _ xfin low.1 low.2 yfin
  rw [e1, e2]
  refine ⟨yfin, s.1, ?_, s.2.1, s.2.2, fun h1 h2 => ⟨mul_zero_val M h1, mul_zero_val M h2⟩⟩
  refine lt_of_fLt_lit M yfin ?_ hlt'
  rw [abs_of_nonneg (by positivity)]
  have h10 : (10 : ℝ) ^ 300 ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    calc (10 : ℝ) ^ 300 = ((10 : ℝ) ^ 3) ^ 100 := by rw [← pow_mul]
      _ ≤ ((2 : ℝ) ^ 10) ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
      _ = (2 : ℝ) ^ 1000 := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ 1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (2 : ℝ) ^ (1023 : ℤ) := by rw [← zpow_natCast]; rfl
  exact h10.trans (two_zpow_le_omegaMax le_rfl)

/-! ### The imaginary part of the diagonal -/

/-- The part 1 of an entry is finite and has value 0. -/
def Null (V : PairEntry) : Prop := (V 1).1.IsFin ∧ (V 1).2.IsFin ∧ (V 1).1.val = 0 ∧ (V 1).2.val = 0

/-- The updates keep the imaginary part of a diagonal entry at 0: the product of a row with its own conjugate has
imaginary part 0, and the bound of one subtraction then leaves only the pair 0. -/
lemma null_pieces (hO : OutsideFactsV5 M Lb) (hT : I.plan.Tests) (hKinds : I.plan.KindsOK)
    (hPc : I.plan.cplx = I.cx) (hPb : I.plan.bits = 180) (hcx : I.cx = true) (hbits : I.bits = 90)
    (F : Rnd2aDefs.PairMat) (i : ℕ) : ∀ (l : List (ℕ × ℕ)) (V : PairEntry),
    (I.elim M).PiecesNoReport M Lb F i i V l → Null V →
    Null (l.foldl (fun V pq => (I.elim M).subtractPiece M Lb F i i V pq) V) := by
  intro l
  induction l with
  | nil => intro V _ h; exact h
  | cons pq l ih =>
    intro V hNR hV
    refine ih _ hNR.2 ?_
    show Null ((I.elim M).subtractPiece M Lb F i i V pq)
    obtain ⟨hNa, -, hNb, -, hnf⟩ := hNR.1
    set p := pq.1 with hp
    set q := pq.2 with hq
    set A := (I.elim M).readInts M Lb F i p q false with hA
    set B := (I.elim M).readInts M Lb F i p q I.cx with hB
    have hA' : A = toIntegers M Lb (pieceRow I.cx F i p q) 90 (some 90) false false := by
      show toIntegers M Lb (pieceRow I.cx F i p q) I.bits (some (I.bits : ℤ)) false false = _
      rw [hbits]; rfl
    have hB' : B = toIntegers M Lb (pieceRow I.cx F i p q) 90 (some 90) false I.cx := by
      show toIntegers M Lb (pieceRow I.cx F i p q) I.bits (some (I.bits : ℤ)) false I.cx = _
      rw [hbits]; rfl
    have hN : ToIntegersNoReport M Lb (pieceRow I.cx F i p q) 90 (some 90) := by
      have h : ToIntegersNoReport M Lb (pieceRow I.cx F i p q) I.bits (some (I.bits : ℤ)) := hNa
      rwa [hbits] at h
    have hBA : B.n = A.n := by rw [hA', hB']; rfl
    set FA : ℕ → ℂ := fun t => LapRnd118I.cz (intEntry I.cx A.n (t - p)) * ((2 : ℝ) ^ (-90 : ℤ) : ℝ) with hFA
    have hF : ∀ t < q - p, FA (p + t) = LapRnd118I.cz (intEntry I.cx A.n t) * ((2 : ℝ) ^ (-90 : ℤ) : ℝ) := by
      intro t _
      simp only [hFA, Nat.add_sub_cancel_left]
    have hF' : ∀ t < q - p, FA (p + t) = LapRnd118I.cz (intEntry I.cx B.n t) * ((2 : ℝ) ^ (-90 : ℤ) : ℝ) := by
      rw [hBA]; exact hF
    set z : ℂ := ∑ j ∈ Finset.Ico p q, FA j * conj (FA j) with hz
    have hzim : z.im = 0 := by
      rw [hz, Complex.im_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Complex.mul_conj]
      exact Complex.ofReal_im _
    have h1 : 1 < nParts I.cx := by rw [hcx]; decide
    have hrr : (I.elim M).rightResidues B p = B.residues I.plan := LapRnd118I.negate_nil _ _ _
    have hfail : ¬ (productOfIntegers M Lb I.plan A B (A.residues I.plan) (B.residues I.plan) minusOne V 1).fail := by
      have h := hnf 1 h1
      rw [← hrr]
      exact h
    have hC12 : |(V 1).1.val + (V 1).2.val| ≤ omegaMax + LapRnd118A.tw 970 - LapRnd118A.tw 940 := by
      rw [hV.2.2.1, hV.2.2.2, add_zero, abs_zero]
      have h1 : LapRnd118A.tw 940 ≤ LapRnd118A.tw 970 := LapRnd118A.tw_le (by norm_num)
      linarith only [h1, omegaMax_nonneg]
    have hCs : |(V 1).2.val| ≤ LapRnd118A.tw 1000 ∨
        |(V 1).1.val| + |(V 1).2.val| ≤ omegaMax + LapRnd118A.tw 970 - LapRnd118A.tw 940 := by
      refine Or.inl ?_
      rw [hV.2.2.2, abs_zero]
      exact (LapRnd118A.tw_pos 1000).le
    have h := LapRnd118I.step_pair M Lb I.plan I.cx hO hT hKinds hPc hPb F F i i p q hN hN false false A B
      hA' hB' FA FA hF hF' V 1 h1 hV.1 hV.2.1 hC12 hCs _ rfl hfail z hz z.im (by rw [if_neg (by omega)])
    obtain ⟨-, f1, f2, herr, hlow⟩ := h
    have eV : ((I.elim M).subtractPiece M Lb F i i V pq) 1 =
        ((productOfIntegers M Lb I.plan A B (A.residues I.plan) (B.residues I.plan) minusOne V 1).outHi,
          (productOfIntegers M Lb I.plan A B (A.residues I.plan) (B.residues I.plan) minusOne V 1).outLo) := by
      rw [← hrr]; rfl
    unfold Null
    rw [eV]
    refine ⟨f1, f2, ?_⟩
    set o := productOfIntegers M Lb I.plan A B (A.residues I.plan) (B.residues I.plan) minusOne V 1 with ho
    show o.outHi.val = 0 ∧ o.outLo.val = 0
    generalize o.outHi = a at herr hlow ⊢
    generalize o.outLo = b at herr hlow ⊢
    rw [hzim, hV.2.2.1, hV.2.2.2] at herr
    simp only [abs_zero, mul_zero, add_zero, sub_zero] at herr
    have hu : u ≤ 1 / 10 := by unfold u; norm_num
    have hu0 : (0 : ℝ) ≤ u := u_nonneg
    have ha : a.val = 0 := by
      have h1 : |a.val| ≤ |a.val + b.val| + |b.val| := by
        have := abs_sub (a.val + b.val) b.val
        rwa [add_sub_cancel_right] at this
      have hu2 : u ^ 2 ≤ 1 / 100 := by
        have := mul_le_mul hu hu hu0 (by norm_num)
        rw [sq]; linarith only [this]
      have h2 : (6 / 5 : ℝ) * u ^ 2 * |a.val| ≤ 1 / 5 * |a.val| :=
        mul_le_mul_of_nonneg_right (by linarith only [hu2]) (abs_nonneg _)
      have h3 : u * |a.val| ≤ 1 / 10 * |a.val| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
      have h4 : |a.val| ≤ 0 := by linarith only [h1, h2, h3, herr, hlow, abs_nonneg a.val]
      exact abs_nonpos_iff.mp h4
    refine ⟨ha, ?_⟩
    rw [ha, abs_zero, mul_zero] at hlow
    exact abs_nonpos_iff.mp hlow

/-- `S_0` has imaginary part 0 on the diagonal of `R`, if `A` has. -/
lemma S0_imag (hO : OutsideFactsV5 M Lb) (hReq : I.Require) (hNo : I.NoReport M Lb) (hcx : I.cx = true)
    (hbits : I.bits = 90) (i : ℕ) (hki : I.k ≤ i) (hin : i < I.n)
    (hrb : (I.rowBound M Lb i).IsFin) :
    ((I.S0 M Lb).hi i i 1).val = 0 ∧ ((I.S0 M Lb).lo i i 1).val = 0 := by
  obtain ⟨-, hkn, -, -, hplan, hT, -, hdiag⟩ := hReq
  rw [hbits, show 2 * 90 = 180 from rfl] at hplan
  obtain ⟨hKinds, hPb, hPc⟩ := LapRnd118I.plan_ok 180 I.cx I.plan hplan
  have h1 : 1 < nParts I.cx := by rw [hcx]; decide
  have fin := V0_fin M Lb I hkn hNo.2.2.2.2.1 i i 1 hrb le_rfl hin h1
  have hA := hdiag hcx i hin
  have t1 : ((I.scaled1 M).hi i i 1).val = 0 := by
    simp only [FrontInput.scaled1, scaleMat]
    split_ifs <;> first | exact scale_zero M _ (fEq_val hA.1) | exact fEq_val hA.1
  have t2 : ((I.scaled1 M).lo i i 1).val = 0 := by
    simp only [FrontInput.scaled1, scaleMat]
    split_ifs <;> first | exact scale_zero M _ (fEq_val hA.2) | exact fEq_val hA.2
  have s1 : ((I.shifted M Lb).hi i i 1).val = 0 := by
    have e : (I.shifted M Lb).hi i i 1 = (I.scaled1 M).hi i i 1 := by
      simp only [FrontInput.shifted, diagAddMat, one_ne_zero, false_and, and_false, if_false]
    rw [e]; exact t1
  have s2 : ((I.shifted M Lb).lo i i 1).val = 0 := by
    have e : (I.shifted M Lb).lo i i 1 = (I.scaled1 M).lo i i 1 := by
      simp only [FrontInput.shifted, diagAddMat, one_ne_zero, false_and, and_false, if_false]
    rw [e]; exact t2
  have v1 : ((I.V0 M Lb).hi i i 1).val = 0 := by
    simp only [FrontInput.V0, scaleMat]
    split_ifs <;> first | exact scale_zero M _ s1 | exact s1
  have v2 : ((I.V0 M Lb).lo i i 1).val = 0 := by
    simp only [FrontInput.V0, scaleMat]
    split_ifs <;> first | exact scale_zero M _ s2 | exact s2
  have h := null_pieces M Lb I hO hT hKinds hPc hPb hcx hbits (I.F M Lb) i (I.piecesRR M)
    ((I.V0 M Lb).entry i i) (hNo.2.2.2.1 i i hki le_rfl hin) ⟨fin.1, fin.2, v1, v2⟩
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- The words of the call were finite (lines 386 and 406 refuse the rest). -/
lemma input_fin (hO : OutsideFactsV5 M Lb) (hNo : I.NoReport M Lb) (hkn : I.k ≤ I.n) (hn : I.n < 2 ^ 22)
    (i j c : ℕ) (hji : j ≤ i) (hin : i < I.n) (hc : c < nParts I.cx) (hrb : (I.rowBound M Lb i).IsFin) :
    FinW I.A i j c := by
  have h := V0_fin M Lb I hkn hn i j c hrb hji hin hc
  have f2 := (v0_stage M Lb I hNo i j c hji hin hc h).1
  have f1 := (shifted_stage M Lb I hO i j c f2).1
  exact (scaleMat_spec M I.cx _ _ I.A hNo.1 i j c ⟨hji, hin⟩ hc f1).1

/-! ### The inequality (the proof of `rnd_119`, from the row sums on) -/

lemma elim_ineq (hO : OutsideFactsV5 M Lb) (hReq : I.Require) (hNo : I.NoReport M Lb) (hAcc : I.Accepted M Lb)
    (hbound : ∀ i < I.n, (∑ j ∈ Finset.range I.n, ‖posFrontE M Lb I i j‖) + 4 * (I.n : ℝ) * u ^ 2 ≤
      (I.rowBound M Lb i).val) :
    let S' (a b : ℕ) : ℂ := (I.result M Lb).herm I.cx (I.k + a) (I.k + b)
    (∀ x : ℕ → ℂ,
      2 * (I.n : ℝ) * u ^ 2 *
          (∑ i ∈ Finset.range I.k, (4 : ℝ) ^ (I.e M Lb i) * ‖x i‖ ^ 2) +
        hermForm S' (fun a => x (I.k + a)) (I.n - I.k) ≤
      hermForm (I.A.herm I.cx) x I.n) ∧
    (∀ x : ℕ → ℂ, (∀ i, I.k ≤ i → x i = 0) → (∃ i < I.k, x i ≠ 0) →
      0 < hermForm (I.A.herm I.cx) x I.n) := by
  intro S'
  have hfin := hAcc.2.1
  obtain ⟨hk1, hkn, -, hblock, -, -, -, -⟩ := hReq
  have hn22 : I.n < 2 ^ 22 := hNo.2.2.2.2.1
  have hn1 : 1 ≤ I.n := le_trans hk1 hkn
  have hnp0 : 0 < nParts I.cx := by unfold nParts; split_ifs <;> norm_num
  have hn0 : (0 : ℝ) ≤ (I.n : ℝ) := Nat.cast_nonneg _
  have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg _
  have hu2' : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by
    unfold u
    rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  set rb : ℕ → ℝ := fun i => (I.rowBound M Lb i).val with hrb
  set r : ℕ → ℝ := fun i => ∑ j ∈ Finset.range I.n, ‖posFrontE M Lb I i j‖ with hr
  have hrle : ∀ i < I.n, r i + 4 * (I.n : ℝ) * u ^ 2 ≤ rb i := fun i hi => hbound i hi
  have hr0 : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hrb0 : ∀ i < I.n, 0 ≤ rb i := by
    intro i hi
    have h1 : 0 ≤ 4 * (I.n : ℝ) * u ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hn0) hu2
    linarith only [hrle i hi, hr0 i, h1]
  -- finiteness of V0 and delta
  have hV0 : ∀ i j c, j ≤ i → i < I.n → c < nParts I.cx → FinW (I.V0 M Lb) i j c :=
    fun i j c hji hin hc => V0_fin M Lb I hkn hn22 i j c (hfin i hin) hji hin hc
  have hdfin : I.delta.IsFin := by
    have h0n : 0 < I.n := by omega
    have h := hV0 0 0 0 (le_refl _) h0n hnp0
    have f2 := (v0_stage M Lb I hNo 0 0 0 (le_refl _) h0n hnp0 h).1
    exact ((shifted_stage M Lb I hO 0 0 0 f2).2.1 ⟨rfl, rfl, by omega⟩).1
  have hdelta : ∀ i < I.k, rb i ≤ I.delta.val := by
    intro i hi
    exact fLe_val (hAcc.1 i hi) (hfin i (lt_of_lt_of_le hi hkn)) hdfin
  have hd0 : 0 ≤ I.delta.val :=
    le_trans (hrb0 0 (by omega)) (hdelta 0 (by omega))
  set shift : ℕ → ℝ := fun i => if i < I.k then I.delta.val + DD M Lb I i else 0 with hshift
  have hDD : ∀ i < I.k, 0 ≤ DD M Lb I i := by
    intro i hi
    have hin : i < I.n := lt_of_lt_of_le hi hkn
    exact (word_spec M Lb I hO hNo hd0 i i 0 (le_refl _) hin hnp0
      (hV0 i i 0 (le_refl _) hin hnp0)).2 rfl rfl hi
  set V0h : ℕ → ℕ → ℂ := (I.V0 M Lb).herm I.cx with hV0h
  set Ah : ℕ → ℕ → ℂ := I.A.herm I.cx with hAh
  set La : ℕ → ℕ → ℂ := fun i j => V0h i j - (ddF M Lb I i : ℂ) * Ah i j * (ddF M Lb I j : ℂ) +
    (if i = j then (shift i : ℂ) else 0) with hLa
  have hLalow : ∀ i j, j ≤ i → i < I.n → ‖La i j‖ ≤ (2 : ℝ) ^ (-172 : ℤ) := by
    intro i j hji hin
    have hw : ∀ c < nParts I.cx, |val2 (I.V0 M Lb) i j c -
        (val2 I.A i j c * (ddF M Lb I i * ddF M Lb I j) -
          (if i = j ∧ c = 0 ∧ i < I.k then I.delta.val + DD M Lb I i else 0))| ≤
        (2 : ℝ) ^ (-173 : ℤ) :=
      fun c hc => (word_spec M Lb I hO hNo hd0 i j c hji hin hc (hV0 i j c hji hin hc)).1
    have h172 : (2 : ℝ) ^ (-172 : ℤ) = (2 : ℝ) ^ (-173 : ℤ) + (2 : ℝ) ^ (-173 : ℤ) := by
      rw [show (-172 : ℤ) = 1 + (-173) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_one]
      ring
    have hre : (if i = j then (shift i : ℂ) else 0).re =
        (if i = j ∧ (0 : ℕ) = 0 ∧ i < I.k then I.delta.val + DD M Lb I i else 0) := by
      by_cases h1 : i = j
      · rw [if_pos h1, Complex.ofReal_re]
        simp only [hshift]
        by_cases h2 : i < I.k
        · rw [if_pos h2, if_pos ⟨h1, trivial, h2⟩]
        · rw [if_neg h2, if_neg (fun h => h2 h.2.2)]
      · rw [if_neg h1, if_neg (fun h => h1 h.1), Complex.zero_re]
    have him : (if i = j then (shift i : ℂ) else 0).im = 0 := by
      split_ifs
      · exact Complex.ofReal_im _
      · exact Complex.zero_im
    have eV : V0h i j = ⟨val2 (I.V0 M Lb) i j 0,
        if I.cx then val2 (I.V0 M Lb) i j 1 else 0⟩ := herm_low _ _ hji
    have eA : Ah i j = ⟨val2 I.A i j 0, if I.cx then val2 I.A i j 1 else 0⟩ := herm_low _ _ hji
    rw [h172]
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) (add_le_add ?_ ?_)
    · refine le_trans (le_of_eq (congrArg abs ?_)) (hw 0 hnp0)
      simp only [hLa, Complex.add_re, Complex.sub_re, hre, eV, eA, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    · cases hcx : I.cx
      · refine le_trans (le_of_eq ?_) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        rw [abs_eq_zero]
        simp only [hLa, Complex.add_im, Complex.sub_im, him, eV, eA, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hcx, Bool.false_eq_true, if_false]
        ring
      · have h := hw 1 (by rw [hcx]; decide)
        rw [if_neg (fun h : i = j ∧ (1 : ℕ) = 0 ∧ i < I.k => absurd h.2.1 (by norm_num)),
          sub_zero] at h
        refine le_trans (le_of_eq (congrArg abs ?_)) h
        simp only [hLa, Complex.add_im, Complex.sub_im, him, eV, eA, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hcx, if_true]
        ring
  have hLab : ∀ i < I.n, ∀ j < I.n, ‖La i j‖ ≤ (2 : ℝ) ^ (-172 : ℤ) := by
    intro i hi j hj
    rcases le_or_gt j i with h | h
    · exact hLalow i j h hi
    · have hne : j ≠ i := by omega
      have e : La i j = conj (La j i) := by
        simp only [hLa, if_neg hne, if_neg (Ne.symm hne), add_zero, map_sub, map_mul,
          Complex.conj_ofReal]
        rw [hV0h, hAh, herm_conj I.cx (I.V0 M Lb) hne, herm_conj I.cx I.A hne]
        ring
      rw [e, Complex.norm_conj]
      exact hLalow j i h.le hj
  have h172 : (2 : ℝ) ^ (-172 : ℤ) ≤ u ^ 2 := by
    rw [hu2']; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h672 : (2 : ℝ) ^ (-672 : ℤ) ≤ u ^ 2 := by
    rw [hu2']; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- the returned matrix and the diagonal of line 413
  set S0h : ℕ → ℕ → ℂ := (I.S0 M Lb).herm I.cx with hS0h
  set S1h : ℕ → ℕ → ℂ := (I.S1 M Lb).herm I.cx with hS1h
  set gap : ℕ → ℝ := fun a => val2 (I.S0 M Lb) (I.k + a) (I.k + a) 0 -
    val2 (I.S1 M Lb) (I.k + a) (I.k + a) 0 with hgap
  have hgaprb : ∀ a < I.n - I.k, rb (I.k + a) ≤ gap a := by
    intro a ha
    have hin : I.k + a < I.n := by omega
    have h := S1_diag M Lb I hO hAcc hk1 hblock (I.k + a) (Nat.le_add_right _ _) hin
      (hrb0 _ hin)
    simp only [hgap, hrb]
    linarith only [h]
  have main : ∀ x : ℕ → ℂ,
      2 * (I.n : ℝ) * u ^ 2 *
          (∑ i ∈ Finset.range I.k, (4 : ℝ) ^ (I.e M Lb i) * ‖x i‖ ^ 2) +
        hermForm S' (fun a => x (I.k + a)) (I.n - I.k) ≤
      hermForm Ah x I.n := by
    intro x
    set y : ℕ → ℂ := fun i => (((2 : ℝ) ^ (I.e M Lb i) : ℝ) : ℂ) * x i with hy
    set Y : ℕ → ℝ := fun i => ‖y i‖ ^ 2 with hY
    have hY0 : ∀ i, 0 ≤ Y i := fun i => sq_nonneg _
    have hdd1 : ∀ i, ddF M Lb I i * (2 : ℝ) ^ (I.e M Lb i) = 1 := by
      intro i
      unfold ddF
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
    have hxy : (fun i => (ddF M Lb I i : ℂ) * y i) = x := by
      funext i
      simp only [hy]
      rw [← mul_assoc, ← Complex.ofReal_mul, hdd1, Complex.ofReal_one, one_mul]
    -- the matrix A
    have hA : hermForm Ah x I.n = hermForm V0h y I.n + (∑ i ∈ Finset.range I.n, shift i * Y i) +
        hermForm (fun i j => -La i j) y I.n := by
      have h1 := form_scale (ddF M Lb I) Ah y I.n
      rw [hxy] at h1
      rw [← h1]
      have h2 : hermForm (fun i j => (ddF M Lb I i : ℂ) * Ah i j * (ddF M Lb I j : ℂ)) y I.n =
          hermForm (fun i j => (V0h i j + (if i = j then (shift i : ℂ) else 0)) + -La i j)
            y I.n := by
        refine form_congr fun i _ j _ => ?_
        simp only [hLa]; ring
      rw [h2, form_add (fun i j => V0h i j + (if i = j then (shift i : ℂ) else 0))
        (fun i j => -La i j), form_add V0h (fun i j => if i = j then (shift i : ℂ) else 0),
        form_diag shift]
    have hLaf : |hermForm (fun i j => -La i j) y I.n| ≤
        ∑ i ∈ Finset.range I.n, ((I.n : ℝ) * (2 : ℝ) ^ (-172 : ℤ)) * Y i := by
      have h := form_abs_le (fun i j => -La i j) y y I.n (fun _ _ => (2 : ℝ) ^ (-172 : ℤ))
        (fun _ _ _ _ => rfl)
        (fun i hi j hj => by
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hLab i hi j hj) (norm_nonneg _)) (norm_nonneg _))
        (fun _ _ _ _ => zpow_nonneg (by norm_num) _)
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
    -- V0 = F F^H + (0 + S0) + E
    have hV : hermForm V0h y I.n =
        hermForm (fun i j => ∑ c ∈ Finset.range I.k,
          factorEntry I.cx (I.F M Lb) I.k i c *
            conj (factorEntry I.cx (I.F M Lb) I.k j c)) y I.n +
        hermForm (fun a b => S0h (I.k + a) (I.k + b)) (fun a => y (I.k + a)) (I.n - I.k) +
        hermForm (posFrontE M Lb I) y I.n := by
      rw [← form_block S0h y I.k I.n hkn, ← form_add, ← form_add]
      refine form_congr fun i _ j _ => ?_
      simp only [posFrontE, hV0h, hS0h]
      ring
    have hE : -(∑ i ∈ Finset.range I.n, r i * Y i) ≤ hermForm (posFrontE M Lb I) y I.n := by
      have h := form_abs_le (posFrontE M Lb I) y y I.n (fun i j => ‖posFrontE M Lb I i j‖)
        (fun i _ j _ => posFrontE_symm M Lb I i j) (fun _ _ _ _ => le_refl _)
        (fun _ _ _ _ => norm_nonneg _)
      exact (abs_le.mp h).1
    have hgram := form_gram_nonneg (factorEntry I.cx (I.F M Lb) I.k) I.k y I.n
    -- S0 = S1 + gap
    have hS : hermForm (fun a b => S0h (I.k + a) (I.k + b)) (fun a => y (I.k + a)) (I.n - I.k) =
        hermForm (fun a b => S1h (I.k + a) (I.k + b)) (fun a => y (I.k + a)) (I.n - I.k) +
          ∑ a ∈ Finset.range (I.n - I.k), gap a * Y (I.k + a) := by
      have h1 : hermForm (fun a b => S0h (I.k + a) (I.k + b)) (fun a => y (I.k + a)) (I.n - I.k) =
          hermForm (fun a b => S1h (I.k + a) (I.k + b) + (if a = b then (gap a : ℂ) else 0))
            (fun a => y (I.k + a)) (I.n - I.k) :=
        form_congr fun a _ b _ => S0_split M Lb I a b
      rw [h1, form_add (fun a b => S1h (I.k + a) (I.k + b))
        (fun a b => if a = b then (gap a : ℂ) else 0), form_diag gap]
    -- the returned matrix
    have hS' : hermForm S' (fun a => x (I.k + a)) (I.n - I.k) ≤
        hermForm (fun a b => S1h (I.k + a) (I.k + b)) (fun a => y (I.k + a)) (I.n - I.k) +
          ∑ a ∈ Finset.range (I.n - I.k),
            (((I.n - I.k : ℕ) : ℝ) * (2 : ℝ) ^ (-672 : ℤ)) * Y (I.k + a) := by
      set d' : ℕ → ℝ := fun a => (2 : ℝ) ^ (I.e M Lb (I.k + a)) with hd'
      set L' : ℕ → ℕ → ℂ := fun a b =>
        S' a b - (d' a : ℂ) * S1h (I.k + a) (I.k + b) * (d' b : ℂ) with hL'
      have h1 : hermForm S' (fun a => x (I.k + a)) (I.n - I.k) =
          hermForm (fun a b => (d' a : ℂ) * S1h (I.k + a) (I.k + b) * (d' b : ℂ))
              (fun a => x (I.k + a)) (I.n - I.k) +
            hermForm L' (fun a => x (I.k + a)) (I.n - I.k) := by
        rw [← form_add]
        refine form_congr fun a _ b _ => ?_
        simp only [hL']; ring
      have h2 : hermForm (fun a b => (d' a : ℂ) * S1h (I.k + a) (I.k + b) * (d' b : ℂ))
            (fun a => x (I.k + a)) (I.n - I.k) =
          hermForm (fun a b => S1h (I.k + a) (I.k + b)) (fun a => y (I.k + a)) (I.n - I.k) :=
        form_scale d' (fun a b => S1h (I.k + a) (I.k + b)) (fun a => x (I.k + a)) (I.n - I.k)
      have hxn : ∀ i, ‖x i‖ = ddF M Lb I i * ‖y i‖ := by
        intro i
        have h := congrFun hxy i
        rw [← h, norm_mul, Complex.norm_real, Real.norm_of_nonneg]
        unfold ddF; exact zpow_nonneg (by norm_num) _
      have h3 : |hermForm L' (fun a => x (I.k + a)) (I.n - I.k)| ≤
          ∑ a ∈ Finset.range (I.n - I.k),
            (((I.n - I.k : ℕ) : ℝ) * (2 : ℝ) ^ (-672 : ℤ)) * Y (I.k + a) := by
        have h := form_abs_le L' (fun a => x (I.k + a)) (fun a => y (I.k + a)) (I.n - I.k)
          (fun _ _ => (2 : ℝ) ^ (-672 : ℤ)) (fun _ _ _ _ => rfl)
          (fun a ha b hb => by
            have hc := result_close M Lb I hAcc a b ha hb
            change ‖L' a b‖ ≤ _ at hc
            have hy0 := norm_nonneg (y (I.k + a))
            have hy1 := norm_nonneg (y (I.k + b))
            have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-672 : ℤ) := zpow_nonneg (by norm_num) _
            split_ifs at hc with hE
            · have hdd : ddF M Lb I (I.k + a) * ddF M Lb I (I.k + b) ≤ (2 : ℝ) ^ (400 : ℤ) := by
                unfold ddF
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                exact zpow_le_zpow_right₀ (by norm_num) (by omega)
              have hdn : 0 ≤ ddF M Lb I (I.k + a) * ddF M Lb I (I.k + b) := by
                unfold ddF; exact mul_nonneg (zpow_nonneg (by norm_num) _)
                  (zpow_nonneg (by norm_num) _)
              have hbound : ‖L' a b‖ * (ddF M Lb I (I.k + a) * ddF M Lb I (I.k + b)) ≤
                  (2 : ℝ) ^ (-672 : ℤ) := by
                refine le_trans (mul_le_mul hc hdd hdn (zpow_nonneg (by norm_num) _)) ?_
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
              rw [hxn, hxn]
              have e : ∀ l p q s t : ℝ, l * (p * s) * (q * t) = (l * (p * q)) * s * t := by
                intros; ring
              rw [e]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hy0) hy1
            · have hz : ‖L' a b‖ = 0 := le_antisymm hc (norm_nonneg _)
              rw [hz, zero_mul, zero_mul]
              exact mul_nonneg (mul_nonneg h0 hy0) hy1)
          (fun _ _ _ _ => zpow_nonneg (by norm_num) _)
        simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
      rw [h1, h2]
      exact add_le_add (le_refl _) (le_trans (le_abs_self _) h3)
    -- the sum
    have hsum : 2 * (I.n : ℝ) * u ^ 2 * (∑ i ∈ Finset.range I.k, Y i) ≤
        (∑ i ∈ Finset.range I.n, (shift i - r i - (I.n : ℝ) * (2 : ℝ) ^ (-172 : ℤ)) * Y i) +
          ∑ a ∈ Finset.range (I.n - I.k),
            (gap a - ((I.n - I.k : ℕ) : ℝ) * (2 : ℝ) ^ (-672 : ℤ)) * Y (I.k + a) := by
      have hsplit : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range I.n, f i =
          (∑ i ∈ Finset.range I.k, f i) + ∑ a ∈ Finset.range (I.n - I.k), f (I.k + a) := by
        intro f
        conv_lhs => rw [show I.n = I.k + (I.n - I.k) by omega]
        exact Finset.sum_range_add f I.k (I.n - I.k)
      have hn172 : (I.n : ℝ) * (2 : ℝ) ^ (-172 : ℤ) ≤ (I.n : ℝ) * u ^ 2 :=
        mul_le_mul_of_nonneg_left h172 hn0
      have hn672 : ((I.n - I.k : ℕ) : ℝ) * (2 : ℝ) ^ (-672 : ℤ) ≤ (I.n : ℝ) * u ^ 2 :=
        mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) h672 (zpow_nonneg (by norm_num) _) hn0
      have hnu : 0 ≤ (I.n : ℝ) * u ^ 2 := mul_nonneg hn0 hu2
      rw [hsplit, add_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine le_trans (le_of_eq (add_zero _).symm) (add_le_add ?_ ?_)
      · refine Finset.sum_le_sum fun i hi => ?_
        have hik := Finset.mem_range.mp hi
        have hin : i < I.n := lt_of_lt_of_le hik hkn
        refine mul_le_mul_of_nonneg_right ?_ (hY0 i)
        have h1 : shift i = I.delta.val + DD M Lb I i := by
          simp only [hshift]; rw [if_pos hik]
        have h2 := hDD i hik
        have h3 := hdelta i hik
        have h4 := hrle i hin
        linarith only [h1, h2, h3, h4, hn172, hnu]
      · refine Finset.sum_nonneg fun a ha => ?_
        have ha' := Finset.mem_range.mp ha
        have hin : I.k + a < I.n := by omega
        rw [← add_mul]
        refine mul_nonneg ?_ (hY0 _)
        have h1 : shift (I.k + a) = 0 := by
          simp only [hshift]; rw [if_neg (by omega)]
        have h3 := hgaprb a ha'
        have h4 := hrle _ hin
        linarith only [h1, h3, h4, hn172, hn672, hnu]
    have hY4 : ∑ i ∈ Finset.range I.k, (4 : ℝ) ^ (I.e M Lb i) * ‖x i‖ ^ 2 =
        ∑ i ∈ Finset.range I.k, Y i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hY, hy]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _), mul_pow,
        show (4 : ℝ) = 2 * 2 by norm_num, mul_zpow, sq ((2 : ℝ) ^ (I.e M Lb i))]
    have hsplit3 : ∑ i ∈ Finset.range I.n, (shift i - r i - (I.n : ℝ) * (2 : ℝ) ^ (-172 : ℤ)) * Y i =
        (∑ i ∈ Finset.range I.n, shift i * Y i) - (∑ i ∈ Finset.range I.n, r i * Y i) -
          ∑ i ∈ Finset.range I.n, ((I.n : ℝ) * (2 : ℝ) ^ (-172 : ℤ)) * Y i := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsplit2 : ∑ a ∈ Finset.range (I.n - I.k),
          (gap a - ((I.n - I.k : ℕ) : ℝ) * (2 : ℝ) ^ (-672 : ℤ)) * Y (I.k + a) =
        (∑ a ∈ Finset.range (I.n - I.k), gap a * Y (I.k + a)) -
          ∑ a ∈ Finset.range (I.n - I.k),
            (((I.n - I.k : ℕ) : ℝ) * (2 : ℝ) ^ (-672 : ℤ)) * Y (I.k + a) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hY4, hA, hV, hS]
    have hLa1 := (abs_le.mp hLaf).1
    linarith only [hsum, hsplit3, hsplit2, hS', hE, hgram, hLa1]
  refine ⟨main, fun x hx0 hx1 => ?_⟩
  have h := main x
  have hR : hermForm S' (fun a => x (I.k + a)) (I.n - I.k) = 0 := by
    unfold hermForm
    rw [Finset.sum_eq_zero, Complex.zero_re]
    intro a _
    refine Finset.sum_eq_zero fun b _ => ?_
    dsimp only
    rw [hx0 (I.k + b) (Nat.le_add_right _ _), mul_zero]
  rw [hR, add_zero] at h
  obtain ⟨i0, hi0, hxi⟩ := hx1
  have hpos : 0 < ∑ i ∈ Finset.range I.k, (4 : ℝ) ^ (I.e M Lb i) * ‖x i‖ ^ 2 := by
    refine Finset.sum_pos' (fun i _ => mul_nonneg (zpow_nonneg (by norm_num) _) (sq_nonneg _))
      ⟨i0, Finset.mem_range.mpr hi0, mul_pos (zpow_pos (by norm_num) _) ?_⟩
    exact pow_pos (norm_pos_iff.mpr hxi) 2
  have hc : 0 < 2 * (I.n : ℝ) * u ^ 2 := by
    have h1 : (0 : ℝ) < (I.n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < u ^ 2 := by
      rw [hu2']; exact zpow_pos (by norm_num) _
    exact mul_pos (mul_pos (by norm_num) h1) h2
  exact lt_of_lt_of_le (mul_pos hc hpos) h


/-! ### From the arrays to the matrices of `Audit/Common` -/

lemma part_num {kd : Kind} (w : ℕ → Float64Val) (c : ℕ) (hc : c < nParts (isComplex kd)) :
    part (num kd w) c = w c := by
  cases kd
  · have : c = 0 := by
      change c < 1 at hc
      omega
    subst this; rfl
  · change c < 2 at hc
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl

lemma part_high {kd : Kind} (x : NumOf kd) (c : ℕ) (hc : ¬ c < nParts (isComplex kd)) : part x c = float64Zero := by
  cases kd
  · change ¬ c < 1 at hc
    exact if_neg (show ¬ c = 0 by omega)
  · change ¬ c < 2 at hc
    show (if c = 0 then _ else if c = 1 then _ else float64Zero) = float64Zero
    rw [if_neg (show ¬ c = 0 by omega), if_neg (show ¬ c = 1 by omega)]

lemma num_part {kd : Kind} (x : NumOf kd) : num kd (part x) = x := by
  cases kd <;> rfl

lemma fin_of_parts {kd : Kind} (x : NumOf kd) (h : ∀ c < nParts (isComplex kd), (part x c).IsFin) : x.IsFin := by
  cases kd
  · exact h 0 (by decide)
  · exact ⟨h 0 (by decide), h 1 (by decide)⟩

lemma low_of_parts {kd : Kind} {b : ℝ} (p : PairOf kd)
    (h : ∀ c < nParts (isComplex kd), LowWord b (part p.hi c) (part p.lo c)) : p.Low b := by
  cases kd
  · exact h 0 (by decide)
  · exact ⟨h 0 (by decide), h 1 (by decide)⟩

lemma val_pair (kd : Kind) (h l : ℕ → Float64Val) :
    (PairOf.mk (num kd h) (num kd l)).val = entryValue (isComplex kd) (fun c => (h c, l c)) := by
  cases kd
  · apply Complex.ext <;> simp [PairOf.val, num, NumOf.val, entryValue, isComplex]
  · apply Complex.ext <;> simp [PairOf.val, num, NumOf.val, entryValue, isComplex, ComplexF.val]

lemma words_apply {n : ℕ} (X : Fin n → Fin n → ℕ → Float64Val) (i j : Fin n) (c : ℕ) : words X i j c = X i j c := by
  unfold words
  rw [dif_pos ⟨i.2, j.2⟩]

lemma pairs_arrays {kd : Kind} {n : ℕ} (A : _root_.PairMat kd n n) : pairs kd n (arrays A) = A := by
  funext i j
  have h : (arrays A).hi i j = part (A i j).hi := by
    funext c; exact words_apply (fun i j => part (A i j).hi) i j c
  have l : (arrays A).lo i j = part (A i j).lo := by
    funext c; exact words_apply (fun i j => part (A i j).lo) i j c
  unfold pairs
  rw [h, l, num_part, num_part]

/-- `PairMat.herm` is the matrix of the old model where the diagonal is real. -/
lemma herm_eq {kd : Kind} {n : ℕ} (B : Rnd2aDefs.PairMat) (i j : Fin n)
    (hd : i = j → (entryValue (isComplex kd) (B.entry i i)).im = 0) :
    B.herm (isComplex kd) i j = (pairs kd n B).herm i j := by
  have ev : ∀ a b : Fin n, (pairs kd n B).exact a b = entryValue (isComplex kd) (B.entry a b) :=
    fun a b => val_pair kd _ _
  unfold Rnd2aDefs.PairMat.herm PairMat.herm Cells.herm
  rcases lt_trichotomy i j with h | h | h
  · have h' : ¬ (j : ℕ) ≤ i := by have : (i : ℕ) < j := h; omega
    rw [if_neg h', if_neg h.not_gt, if_pos h, ev]
    rfl
  · have him := hd h
    subst h
    rw [if_pos le_rfl, if_neg (lt_irrefl _), if_neg (lt_irrefl _), ev]
    exact Complex.ext rfl him
  · have h' : (j : ℕ) ≤ i := by have : (j : ℕ) < i := h; omega
    rw [if_pos h', if_pos h, ev]

/-- The quadratic form of the old model is `Cells.qf`. -/
lemma form_eq_qf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (A' : ℕ → ℕ → ℂ) (h : ∀ i j : Fin n, A' i j = A i j)
    (x : Fin n → ℂ) (x' : ℕ → ℂ) (hx : ∀ i : Fin n, x' i = x i) : hermForm A' x' n = Cells.qf A x := by
  unfold hermForm Cells.qf
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, (starRingEnd ℂ) (x' i) * A' i j * x' j) n]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => (starRingEnd ℂ) (x' i) * A' i j * x' j) n]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, hx, hx, mul_assoc]
  rfl

end arith.front.eliminate_front

namespace arith.front

open NSOrbit.Rnd2aB NSOrbit.LapRnd121Asm NSOrbit.LapRnd119Main eliminate_front

/-- **The elimination of one front** (`Audit/arith/front.md`, section `eliminate_front`). `A` is the pair `Mh + Ml`
at the call, `res` a result of a call with `bits = 90`, the value at all three calls (they keep the default:
`cells/block_leaves.py:374`, `cells/block_zero.py:416`, `cells/elimination.py:537`). Then:

* all words of the lower triangle of `A` were finite;
* in the lower triangle of `S'` (the places `k .. n-1`) all words are finite, `|h| < 10^300`, `|l| ≤ 2 u |h|`, and
  `|l| ≤ u |h|` where `2^-969 ≤ |h|`, for real and imaginary parts; the diagonal is real;
* `x* A x ≥ x_R* S' x_R + 2 n u^2 Σ_{i<k} 4^{e_i} |x_i|^2` for all `x`; so `S'` lies below the Schur complement;
* `x* A x > 0` for every `x ≠ 0` that is 0 outside the places `0 .. k-1`.

Assumed: the outside facts of the old proofs on the card library (`hO`), and `k ≤ n` (the callers). Everything else
is tested by the call: `k ≥ 1`, the sizes, real diagonal, no fault, `below`, `finite`. `margin`, `margin1`,
`weights2`, `delta`, `block`, `mem`, `n_add`, the candidates of the factor and the random vectors are arbitrary.

Not covered, compared with the page:
* `bits` other than 90 (the page says that the claim does not use its value; the bound of one subtraction used here,
  `LapRnd118I.step_pair`, is proved for 90 and a plan of 180 bits);
* runs with `n_raised > 0`: the model has none, so also the claim "the words at the call were finite" is shown only
  for `n_raised = 0`;
* no compiled example of one run that passes all tests (`exists_result` gives a result when they pass);
* the steps between lines 297 and 369 are those of the array model of the old proofs; no lemma in this file ties them
  to the memory models of the kernels in `Audit/arith/kernels/front_kernels.lean`. `Audit/Common/FrontSumsModel.lean`
  and `FrontAddScaleModel.lean` tie three of the kernels to that model; `to_integers` and `product_of_integers` are not
  tied, and no theorem joins the calls of the kernels into this one. -/
theorem eliminate_front.contract (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) {kd : Kind} {n : ℕ}
    (A : _root_.PairMat kd n n) (k : ℕ) (hk : k ≤ n) (delta : Float64Val) (margin margin1 : ℤ)
    (weights2 : Option (ℕ → Float64Val)) (n_add block mem : ℕ) (res : eliminate_front.Output kd n)
    (hres : res ∈ eliminate_front M Lb A k delta margin margin1 weights2 90 n_add block mem) :
    A.LowerFin ∧
    (∀ i j : Fin n, k ≤ (j : ℕ) → j ≤ i →
      (res.mat i j).IsFin ∧ (res.mat i j).Low (2 * u) ∧
      ∀ c, |(eliminate_front.part (res.mat i j).hi c).val| < 10 ^ 300 ∧
        ((2 : ℝ) ^ (-969 : ℤ) ≤ |(eliminate_front.part (res.mat i j).hi c).val| →
          |(eliminate_front.part (res.mat i j).lo c).val| ≤ u * |(eliminate_front.part (res.mat i j).hi c).val|)) ∧
    (∀ i : Fin n, k ≤ (i : ℕ) → (res.mat i i).val.im = 0) ∧
    (∀ x : Fin n → ℂ,
      Cells.qf (res.mat.herm.submatrix (eliminate_front.rest hk) (eliminate_front.rest hk))
          (x ∘ eliminate_front.rest hk) +
        2 * (n : ℝ) * u ^ 2 *
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), (4 : ℝ) ^ (res.e i) * ‖x i‖ ^ 2 ≤
      Cells.qf A.herm x) ∧
    (∀ x : Fin n → ℂ, (∀ i : Fin n, k ≤ (i : ℕ) → x i = 0) → x ≠ 0 → 0 < Cells.qf A.herm x) := by
  unfold eliminate_front at hres
  obtain ⟨plan, hp, u1, ht, planPanel, hq, cand, -, est, -, u2, hsize, u3, hdiag, u4, hNo, u5, hAcc, hpure⟩ := hres
  rw [Prog.mem_pure] at hpure
  rw [Prog.mem_any] at hp hq
  rw [Prog.mem_require] at ht hsize hdiag hNo hAcc
  set I := eliminate_front.input A k delta margin margin1 weights2 90 n_add block mem plan planPanel cand est with hI
  have hIn : I.n = n := rfl
  have hIk : I.k = k := rfl
  have hIcx : I.cx = isComplex kd := rfl
  have hIbits : I.bits = 90 := rfl
  have hReq : I.Require := ⟨hsize.1, hk, hsize.2.1, hsize.2.2, hp, ht, hq, hdiag⟩
  have emat : res.mat = pairs kd n (I.result M Lb) := by rw [hpure]
  have ee : ∀ i : Fin n, res.e i = I.e M Lb i := fun i => by rw [hpure]
  have hn : I.n < 2 ^ 22 := hNo.2.2.2.2.1
  have ha : I.nAdd < 2 ^ 20 := hNo.2.2.2.2.2.1
  have hR : I.rounds M < 2 ^ 24 := hNo.2.2.2.2.2.2
  have hblock : 0 < I.block := hsize.2.2
  have hkn : I.k ≤ I.n := hk
  have hfin := hAcc.2.1
  have hne : I.k < I.n → I.piecesRR M ≠ [] := fun h => piecesRR_ne M I hsize.1 hkn hblock h
  -- the row sums, for this `n_add`
  have hbound : ∀ i < I.n, (∑ j ∈ Finset.range I.n, ‖posFrontE M Lb I i j‖) + 4 * (I.n : ℝ) * u ^ 2 ≤
      (I.rowBound M Lb i).val := by
    intro i hi
    have mono := fun i hi => rowBound_mono M Lb I hkn hn hblock ha hR i hi (hfin i hi)
    have hNo0 : ({ I with nAdd := 0 } : FrontInput).NoReport M Lb :=
      ⟨hNo.1, hNo.2.1, hNo.2.2.1, hNo.2.2.2.1, hNo.2.2.2.2.1, by norm_num, hNo.2.2.2.2.2.2⟩
    have h := rnd_118 M Lb { I with nAdd := 0 } hO hReq hNo0 hIbits rfl (fun i hi => (mono i hi).1) i hi
    exact le_trans h (mono i hi).2
  have key := elim_ineq M Lb I hO hReq hNo hAcc hbound
  -- the imaginary part of the diagonal of `R`
  have himag : ∀ i : Fin n, k ≤ (i : ℕ) → (entryValue (isComplex kd) ((I.result M Lb).entry i i)).im = 0 := by
    intro i hki
    show (if isComplex kd then _ else (0 : ℝ)) = 0
    split_ifs with hcx
    · have h1 : 1 < nParts I.cx := by rw [hIcx, hcx]; decide
      have z := S0_imag M Lb I hO hReq hNo hcx hIbits i hki i.2 (hfin i i.2)
      have s1 : (I.S1 M Lb).hi i i 1 = (I.S0 M Lb).hi i i 1 := by
        simp only [FrontInput.S1, diagAddMat, one_ne_zero, false_and, and_false, if_false]
      have s2 : (I.S1 M Lb).lo i i 1 = (I.S0 M Lb).lo i i 1 := by
        simp only [FrontInput.S1, diagAddMat, one_ne_zero, false_and, and_false, if_false]
      have w := (result_words M Lb I hO hAcc hne i i 1 ⟨hki, le_rfl, i.2⟩ h1).2.2.2.2.2
        (by rw [s1]; exact z.1) (by rw [s2]; exact z.2)
      show ((I.result M Lb).hi i i 1).val + ((I.result M Lb).lo i i 1).val = 0
      rw [w.1, w.2, add_zero]
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the words of the call
    intro i j hji
    have h : ∀ c < nParts (isComplex kd), (part (A i j).hi c).IsFin ∧ (part (A i j).lo c).IsFin := by
      intro c hc
      have f := input_fin M Lb I hO hNo hkn hn i j c hji i.2 hc (hfin i i.2)
      have e1 : I.A.hi i j c = part (A i j).hi c := words_apply (fun i j => part (A i j).hi) i j c
      have e2 : I.A.lo i j c = part (A i j).lo c := words_apply (fun i j => part (A i j).lo) i j c
      unfold FinW at f
      rwa [e1, e2] at f
    exact ⟨fin_of_parts _ fun c hc => (h c hc).1, fin_of_parts _ fun c hc => (h c hc).2⟩
  · -- the words of `S'`
    intro i j hkj hji
    have w := fun c hc => result_words M Lb I hO hAcc hne i j c ⟨hkj, hji, i.2⟩ hc
    have eh : ∀ c < nParts (isComplex kd), part (res.mat i j).hi c = (I.result M Lb).hi i j c := by
      intro c hc; rw [emat]; exact part_num _ c hc
    have el : ∀ c < nParts (isComplex kd), part (res.mat i j).lo c = (I.result M Lb).lo i j c := by
      intro c hc; rw [emat]; exact part_num _ c hc
    refine ⟨⟨fin_of_parts _ fun c hc => ?_, fin_of_parts _ fun c hc => ?_⟩, low_of_parts _ fun c hc => ?_,
      fun c => ?_⟩
    · rw [eh c hc]; exact (w c hc).1
    · rw [el c hc]; exact (w c hc).2.1
    · intro _
      rw [eh c hc, el c hc]; exact ⟨(w c hc).2.1, (w c hc).2.2.2.1⟩
    · by_cases hc : c < nParts (isComplex kd)
      · rw [eh c hc, el c hc]; exact ⟨(w c hc).2.2.1, (w c hc).2.2.2.2.1⟩
      · rw [part_high _ c hc, part_high _ c hc]
        have z : float64Zero.val = 0 := rfl
        rw [z, abs_zero, mul_zero]
        exact ⟨by positivity, fun _ => le_rfl⟩
  · -- the diagonal is real
    intro i hki
    have e : (res.mat i i).val = entryValue (isComplex kd) ((I.result M Lb).entry i i) := by
      rw [emat]; exact val_pair kd _ _
    rw [e]; exact himag i hki
  all_goals
    -- the two matrices
    have hA : ∀ i j : Fin n, I.A.herm I.cx i j = A.herm i j := by
      intro i j
      have h := herm_eq (kd := kd) (arrays A) i j (fun _ => by
        show (if isComplex kd then _ else (0 : ℝ)) = 0
        split_ifs with hcx
        · have d := hdiag hcx i i.2
          change ((arrays A).hi i i 1).val + ((arrays A).lo i i 1).val = 0
          rw [fEq_val (show fEq ((arrays A).hi i i 1) float64Zero from d.1),
            fEq_val (show fEq ((arrays A).lo i i 1) float64Zero from d.2), add_zero]
        · rfl)
      rw [pairs_arrays] at h
      exact h
    have hx' : ∀ (x : Fin n → ℂ) (i : Fin n),
        (fun t : ℕ => if h : t < n then x ⟨t, h⟩ else 0) i = x i := fun x i => dif_pos i.2
  · intro x
    set x' : ℕ → ℂ := fun t => if h : t < n then x ⟨t, h⟩ else 0 with hxd
    have h := key.1 x'
    have eA : hermForm (I.A.herm I.cx) x' I.n = Cells.qf A.herm x := form_eq_qf _ _ hA x x' (hx' x)
    have eS : hermForm (fun a b => (I.result M Lb).herm I.cx (I.k + a) (I.k + b)) (fun a => x' (I.k + a))
        (I.n - I.k) = Cells.qf (res.mat.herm.submatrix (rest hk) (rest hk)) (x ∘ rest hk) := by
      refine form_eq_qf _ _ (fun a b => ?_) _ _ (fun a => hx' x (rest hk a))
      show _ = res.mat.herm (rest hk a) (rest hk b)
      rw [emat]
      exact herm_eq (kd := kd) (I.result M Lb) (rest hk a) (rest hk b)
        (fun _ => himag (rest hk a) (Nat.le_add_right _ _))
    have eSum : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), (4 : ℝ) ^ (res.e i) * ‖x i‖ ^ 2 =
        ∑ i ∈ Finset.range I.k, (4 : ℝ) ^ (I.e M Lb i) * ‖x' i‖ ^ 2 := by
      have e1 : ∀ i : Fin n, (4 : ℝ) ^ (res.e i) * ‖x i‖ ^ 2 = (4 : ℝ) ^ (I.e M Lb i) * ‖x' i‖ ^ 2 := by
        intro i
        have : x' i = x i := hx' x i
        rw [ee, this]
      rw [Finset.sum_filter]
      simp only [e1]
      rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (4 : ℝ) ^ (I.e M Lb i) * ‖x' i‖ ^ 2 else 0) n,
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext t
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      show t < n ∧ t < k ↔ t < k
      omega
    rw [eA, eS, ← eSum] at h
    rw [add_comm]
    exact h
  · intro x h0 hx
    set x' : ℕ → ℂ := fun t => if h : t < n then x ⟨t, h⟩ else 0 with hxd
    have eA : hermForm (I.A.herm I.cx) x' I.n = Cells.qf A.herm x := form_eq_qf _ _ hA x x' (hx' x)
    rw [← eA]
    refine key.2 x' (fun t ht => ?_) ?_
    · by_cases h : t < n
      · simp only [hxd, dif_pos h]; exact h0 ⟨t, h⟩ ht
      · simp only [hxd, dif_neg h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      refine ⟨i, ?_, ?_⟩
      · by_contra c
        exact hi (h0 i (le_of_not_gt c))
      · have : x' i = x i := hx' x i
        rw [this]; exact hi

end arith.front

end ElimFront
