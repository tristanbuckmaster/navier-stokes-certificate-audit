import NSOrbit.Statements.Rnd2bA
import NSOrbit.Proofs.Rnd141Aux
import NSOrbit.Proofs.CntNoBreakdown
import NSOrbit.Proofs.Rnd101Main
import NSOrbit.Proofs.Rnd102Main
import NSOrbit.Proofs.CrtFreeBridge
import NSOrbit.Proofs.Rnd111Main
import NSOrbit.Proofs.Rnd112Main

open scoped BigOperators Classical Matrix
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.Rnd2bDefs NSOrbit.Rnd141Aux

namespace NSOrbit

namespace Rnd141Free

private lemma norm_mk_le (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ≤ |a| + |b| := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

private lemma formVal_gram_eq (n m : ℕ) (rowA : ℕ → Row) (x : ℕ → ℂ) :
    formVal n (fun i j => ∑ a ∈ Finset.range m,
        starRingEnd ℂ (Rnd2bA.rowEntry (rowA i) a) * Rnd2bA.rowEntry (rowA j) a) x =
      ∑ a ∈ Finset.range m, ‖∑ j ∈ Finset.range n, Rnd2bA.rowEntry (rowA j) a * x j‖ ^ 2 := by
  simp only [formVal]
  have hswap : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      starRingEnd ℂ (x i) * (∑ a ∈ Finset.range m,
        starRingEnd ℂ (Rnd2bA.rowEntry (rowA i) a) * Rnd2bA.rowEntry (rowA j) a) * x j =
      ∑ a ∈ Finset.range m,
        starRingEnd ℂ (∑ i ∈ Finset.range n, Rnd2bA.rowEntry (rowA i) a * x i) *
          (∑ j ∈ Finset.range n, Rnd2bA.rowEntry (rowA j) a * x j) := by
    calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          starRingEnd ℂ (x i) * (∑ a ∈ Finset.range m,
            starRingEnd ℂ (Rnd2bA.rowEntry (rowA i) a) * Rnd2bA.rowEntry (rowA j) a) * x j
        = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ a ∈ Finset.range m,
            starRingEnd ℂ (Rnd2bA.rowEntry (rowA i) a * x i) * (Rnd2bA.rowEntry (rowA j) a * x j) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          rw [map_mul]; ring
      _ = ∑ a ∈ Finset.range m, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            starRingEnd ℂ (Rnd2bA.rowEntry (rowA i) a * x i) * (Rnd2bA.rowEntry (rowA j) a * x j) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
      _ = ∑ a ∈ Finset.range m,
            starRingEnd ℂ (∑ i ∈ Finset.range n, Rnd2bA.rowEntry (rowA i) a * x i) *
              (∑ j ∈ Finset.range n, Rnd2bA.rowEntry (rowA j) a * x j) := by
          apply Finset.sum_congr rfl; intro a _
          rw [map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
  rw [hswap, Complex.re_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma toIntegers_conj_indep_norm_rest (M : ArithModel) (Lb : ArithLibsV5)
    (R : Row) (bits : ℕ) (given : Option ℤ) (c1 c2 : Bool) :
    let A1 := toIntegers M Lb R bits given false c1
    let A2 := toIntegers M Lb R bits given false c2
    A1.norm = A2.norm ∧ A1.rest = A2.rest := by
  simp [toIntegers]

private lemma rowIntEntry_conj_eq (cx : Bool) (n : ℕ → ℤ) :
    Rnd2aA.intEntry cx (fun a => if cx ∧ a % 2 = 1 then -n a else n a) =
      Rnd2bA.rowIntEntry cx cx n := by
  funext k
  cases cx with
  | false => simp [Rnd2aA.intEntry, Rnd2bA.rowIntEntry]
  | true =>
    have h0 : ¬ ((2 * k) % 2 = 1) := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    simp [Rnd2aA.intEntry, Rnd2bA.rowIntEntry, h1]

private lemma rowIntEntry_noconj_eq (cx : Bool) (n : ℕ → ℤ) :
    Rnd2aA.intEntryConj cx false n = Rnd2bA.rowIntEntry cx false n := by
  funext k; cases cx <;> simp [Rnd2aA.intEntryConj, Rnd2bA.rowIntEntry]

private lemma exactSum_eq_gram (cx : Bool) (m : ℕ) (Ra Rb : Row)
    (hcx1 : Ra.cx = cx) (hcx2 : Rb.cx = cx) :
    let Rac := rowConj Ra
    (∑ k ∈ Finset.range m, Rnd2aA.exactEntry Rac false k * Rnd2aA.exactEntry Rb false k) =
      ∑ a ∈ Finset.range m, starRingEnd ℂ (Rnd2bA.rowEntry Ra a) * Rnd2bA.rowEntry Rb a := by
  apply Finset.sum_congr rfl; intro k _
  cases cx with
  | false =>
    simp [Rnd2aA.exactEntry, Rnd2bA.rowEntry, rowConj, hcx1, hcx2, Row.exact]
  | true =>
    have h0 : ¬ ((2 * k) % 2 = 1) := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have hneg : ∀ x : Float64Val, x.neg.val = -x.val := fun x => by cases x <;> simp [Float64Val.neg, Float64Val.val]
    have hre_even : (rowConj Ra).exact (2 * k) = Ra.exact (2 * k) := by
      simp only [Row.exact, rowConj, hcx1, true_and, h0, ↓reduceIte]
      cases Ra.lo <;> simp
    have hre_odd : (rowConj Ra).exact (2 * k + 1) = -Ra.exact (2 * k + 1) := by
      simp only [Row.exact, rowConj, hcx1, true_and, h1, ↓reduceIte, hneg]
      cases Ra.lo <;> simp [h1, hneg]; ring
    simp only [Rnd2aA.exactEntry, Rnd2bA.rowEntry, show (rowConj Ra).cx = true from hcx1, hcx1, hcx2,
      ↓reduceIte, Bool.false_eq_true, hre_even, hre_odd]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private lemma errorBound_split (M : ArithModel) (A B : RowInts) (alpha : Float64Val) :
    errorBound M A B alpha =
      ((errorBound M A A alpha).1, (errorBound M B B alpha).2.1,
       (errorBound M A A alpha).2.2.1, (errorBound M B B alpha).2.2.2) := by
  simp [errorBound]

private lemma entryWordSum_ge_norm_pair (cx : Bool) (hi lo : Words) (i j : ℕ) :
    ‖entryValue cx (fun c => (hi i j c, lo i j c))‖ ≤ entryWordSum cx hi (some lo) i j := by
  cases cx with
  | false =>
    simp only [entryValue, entryWordSum, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact le_trans (norm_mk_le ((hi i j 0).val + (lo i j 0).val) 0) (by simpa using abs_add_le (hi i j 0).val (lo i j 0).val)
  | true =>
    simp only [entryValue, entryWordSum, ↓reduceIte]
    have h1 := norm_mk_le ((hi i j 0).val + (lo i j 0).val) ((hi i j 1).val + (lo i j 1).val)
    have h2 := abs_add_le (hi i j 0).val (lo i j 0).val
    have h3 := abs_add_le (hi i j 1).val (lo i j 1).val
    linarith

private lemma entryWordSum_ge_norm_hi (cx : Bool) (hi lo : Words) (i j : ℕ) :
    ‖(if cx then (⟨(hi i j 0).val, (hi i j 1).val⟩ : ℂ) else ((hi i j 0).val : ℂ))‖ ≤
      entryWordSum cx hi (some lo) i j := by
  cases cx with
  | false =>
    simp only [entryWordSum, Bool.false_eq_true, ↓reduceIte, add_zero, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_nonneg (lo i j 0).val]
  | true =>
    simp only [entryWordSum, ↓reduceIte]
    have h1 := norm_mk_le (hi i j 0).val (hi i j 1).val
    linarith [abs_nonneg (lo i j 0).val, abs_nonneg (lo i j 1).val]

private lemma c0_ge_pow2_neg104 (M : ArithModel) (nAdd : ℕ)
    (hfin : (M.mul_rn float64Pow2Neg104 (f64 ((1 + 2 * nAdd : ℕ) : ℝ))).IsFin) :
    (2 : ℝ) ^ (-104 : ℤ) ≤ (M.mul_rn float64Pow2Neg104 (f64 ((1 + 2 * nAdd : ℕ) : ℝ))).val := by
  have ha := isFin_mul_rn_args hfin
  rw [Rnd205Main.mul_rn_val M ha.1 ha.2 hfin]
  have h1 : (1 : ℝ) ≤ (f64 ((1 + 2 * nAdd : ℕ) : ℝ)).val := by
    unfold f64 at ha ⊢
    split_ifs with hf
    · simp only [Float64Val.val]; exact_mod_cast (show 1 ≤ 1 + 2 * nAdd by omega)
    · have hna := ha.2
      rw [dif_neg hf] at hna
      simp [Float64Val.IsFin] at hna
  have hp : float64Pow2Neg104.val = (2 : ℝ) ^ (-104 : ℤ) := rfl
  rw [hp]
  have hprod : (2 : ℝ) ^ (-104 : ℤ) ≤ (2 : ℝ) ^ (-104 : ℤ) * (f64 ((1 + 2 * nAdd : ℕ) : ℝ)).val := by
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-104 : ℤ)]
  calc (2 : ℝ) ^ (-104 : ℤ)
      = M.rn ((2 : ℝ) ^ (-104 : ℤ)) :=
        (rn_exact M (RoundingBallsAux.isFloat64_zpow (-104) (by norm_num) (by norm_num)).1).symm
    _ ≤ M.rn ((2 : ℝ) ^ (-104 : ℤ) * (f64 ((1 + 2 * nAdd : ℕ) : ℝ)).val) := rn_mono M hprod

private noncomputable def optEws (cx : Bool) (E : Option PairMat) (i j : ℕ) : ℝ :=
  match E with
  | none => 0
  | some em => entryWordSum cx em.hi (some em.lo) i j

private lemma optEws_nonneg (cx : Bool) (E : Option PairMat) (i j : ℕ) :
    0 ≤ optEws cx E i j := by
  cases E with
  | none => simp [optEws]
  | some em => simp only [optEws, entryWordSum]; split_ifs <;> positivity

private lemma entryWordSum_C_le (cx : Bool) (E : Option PairMat) (i j : ℕ) :
    let C0 := (match E with | none => fun _ _ => zeroEntry | some em => em.entry) i j
    |(C0 0).1.val| + |(C0 0).2.val| + (if cx then |(C0 1).1.val| + |(C0 1).2.val| else 0) ≤
      optEws cx E i j := by
  cases E with
  | none =>
    simp only [optEws, zeroEntry, show float64Zero.val = 0 from rfl]
    cases cx <;> simp
  | some em =>
    refine le_of_eq ?_
    cases cx <;> simp [optEws, entryWordSum, PairMat.entry]
    ring

private noncomputable def optEmat (cx : Bool) (E : Option PairMat) : ℕ → ℕ → ℂ :=
  match E with
  | none => fun _ _ => 0
  | some em => em.herm cx

private lemma optEmat_none (cx : Bool) (E : Option PairMat) (h : E = none) (i j : ℕ) :
    optEmat cx E i j = 0 := by subst h; rfl

private lemma optEmat_some (cx : Bool) (E : Option PairMat) (em : PairMat) (h : E = some em) (i j : ℕ) :
    optEmat cx E i j = em.herm cx i j := by subst h; rfl

private structure RowBd (M : ArithModel) (left : ℕ → RowInts)
    (Mh : ℕ → ℕ → ℕ → Float64Val) (B : ℕ → Float64Val × Float64Val × Float64Val × Float64Val)
    (ew : ℕ → ℤ) (w iw : ℕ → Float64Val) (i : ℕ) : Prop where
  norm_f : (left i).norm.IsFin
  b1_f : (B i).1.IsFin
  b2_f : (B i).2.1.IsFin
  b3_f : (B i).2.2.1.IsFin
  b4_f : (B i).2.2.2.IsFin
  b1_nn : 0 ≤ (B i).1.val
  b2_nn : 0 ≤ (B i).2.1.val
  b3_nn : 0 ≤ (B i).2.2.1.val
  b4_nn : 0 ≤ (B i).2.2.2.val
  b1_le : (B i).1.val ≤ 4 * (left i).norm.val
  b2_le : (B i).2.1.val ≤ 4 * (left i).norm.val
  b3_le : (B i).2.2.1.val ≤ 4 * (left i).norm.val
  b4_le : (B i).2.2.2.val ≤ 4 * (left i).norm.val
  v_nn : 0 ≤ (fMax (left i).norm (M.sqrt_rn (Mh i i 0).abs)).val
  w_f : (w i).IsFin
  iw_f : (iw i).IsFin
  w_val : (w i).val = (2 : ℝ) ^ (ew i)
  iw_val : (iw i).val = (2 : ℝ) ^ (-ew i)
  w_gt : (2 : ℝ) ^ (-150 : ℤ) < (fMax (left i).norm (M.sqrt_rn (Mh i i 0).abs)).val →
    (w i).val ≤ 2 * (fMax (left i).norm (M.sqrt_rn (Mh i i 0).abs)).val
  w_le : (fMax (left i).norm (M.sqrt_rn (Mh i i 0).abs)).val ≤ (2 : ℝ) ^ (-150 : ℤ) →
    (w i).val = 1

private lemma optEmat_herm (cx : Bool) (n : ℕ) (E : Option PairMat)
    (hEdiag : ∀ em, E = some em → cx = true → DiagImagZero em n) :
    ∀ i < n, ∀ j < n, optEmat cx E j i = starRingEnd ℂ (optEmat cx E i j) := by
  intro i hi j hj
  cases hE : E with
  | none => simp [optEmat]
  | some em =>
    simp only [optEmat, PairMat.herm]
    by_cases h1 : i ≤ j
    · by_cases h2 : j ≤ i
      · have hij : i = j := le_antisymm h1 h2; subst hij
        simp only [le_refl, ↓reduceIte]
        cases hcx : cx with
        | false => apply Complex.ext <;> simp [entryValue, PairMat.entry]
        | true =>
          have hd := hEdiag em hE hcx i hi
          have h0 : (em.hi i i 1).val = 0 := by
            have := hd.1; cases hc : em.hi i i 1 <;> simp [hc, fEq, float64Zero, Float64Val.val] at this ⊢; exact this
          have h1z : (em.lo i i 1).val = 0 := by
            have := hd.2; cases hc : em.lo i i 1 <;> simp [hc, fEq, float64Zero, Float64Val.val] at this ⊢; exact this
          apply Complex.ext <;> simp [entryValue, PairMat.entry, h0, h1z]
      · simp [h1, h2]
    · simp [h1, le_of_not_ge h1]

private noncomputable def optC (E : Option PairMat) : ℕ → ℕ → PairEntry :=
  match E with | none => fun _ _ => zeroEntry | some em => em.entry

private lemma h110_pair_aux (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (n m bits : ℕ)
    (plan : ModuliPlan) (rowA : ℕ → Row) (E : Option PairMat)
    (hO : OutsideFactsV5 M Lb) (htests : plan.Tests) (hkinds : plan.KindsOK)
    (hplancx : plan.cplx = cx)
    (hsign : ∀ i < n, (rowA i).innerSign = 1 ∨ (rowA i).innerSign = -1)
    (hrows : ∀ i < n,
      (rowA i).cx = cx ∧ (rowA i).inner = m ∧ (rowA i).innerExp = none ∧
      ToIntegersNoReport M Lb (rowA i) bits none ∧
      ∀ j ≤ i, ∀ c < nParts cx,
        ¬(productOfIntegers M Lb plan (toIntegers M Lb (rowA i) bits none false cx)
            (if cx then toIntegers M Lb (rowA j) bits none false false
             else toIntegers M Lb (rowA j) bits none false cx)
            ((toIntegers M Lb (rowA i) bits none false cx).residues plan)
            ((if cx then toIntegers M Lb (rowA j) bits none false false
              else toIntegers M Lb (rowA j) bits none false cx).residues plan)
            float64One
            (optC E i j) c).fail)
    (hpre : ∀ i < n, ∀ j ≤ i,
      ProductRequire plan (toIntegers M Lb (rowA i) bits none false cx)
        (if cx then toIntegers M Lb (rowA j) bits none false false
         else toIntegers M Lb (rowA j) bits none false cx) float64One ∧
      ∀ c < nParts cx,
        (productOfIntegers M Lb plan (toIntegers M Lb (rowA i) bits none false cx)
            (if cx then toIntegers M Lb (rowA j) bits none false false
             else toIntegers M Lb (rowA j) bits none false cx)
            ((toIntegers M Lb (rowA i) bits none false cx).residues plan)
            ((if cx then toIntegers M Lb (rowA j) bits none false false
              else toIntegers M Lb (rowA j) bits none false cx).residues plan)
            float64One
            (optC E i j) c).outHi.IsFin) :
    let left := fun i => toIntegers M Lb (rowA i) bits none false cx
    let right := fun i => if cx then toIntegers M Lb (rowA i) bits none false false else left i
    let C := optC E
    let out := fun i j c => productOfIntegers M Lb plan (left i) (right j)
      ((left i).residues plan) ((right j).residues plan) float64One (C i j) c
    let Mh := fun i j c => (out i j c).outHi
    let Ml := fun i j c => (out i j c).outLo
    let B := fun i => errorBound M (left i) (right i) float64One
    let Emat : ℕ → ℕ → ℂ := optEmat cx E
    let Mmat : ℕ → ℕ → ℂ := PairMat.herm cx ⟨Mh, Ml⟩
    let Gmat : ℕ → ℕ → ℂ := fun i j =>
      ∑ a ∈ Finset.range m, starRingEnd ℂ (Rnd2bA.rowEntry (rowA i) a) * Rnd2bA.rowEntry (rowA j) a
    ∀ i < n, ∀ j ≤ i,
      (Mh i j 0).IsFin ∧ (Ml i j 0).IsFin ∧
      (cx = true → (Mh i j 1).IsFin ∧ (Ml i j 1).IsFin) ∧
      ‖Mmat i j - (Emat i j + Gmat i j)‖ ≤
        (B i).1.val * (B j).2.1.val + (B i).2.2.1.val * (B j).2.2.2.val +
          (2 : ℝ) ^ (-105 : ℤ) * entryWordSum cx Mh (some Ml) i j +
          (2 : ℝ) ^ (-149 : ℤ) * optEws cx E i j ∧
      (2 : ℝ) ^ (-145 : ℤ) * (left i).norm.val * (left j).norm.val ≤
        (B i).1.val * (B j).2.1.val + (B i).2.2.1.val * (B j).2.2.2.val := by
  intro left right C out Mh Ml B Emat Mmat Gmat i hi j hji
  have hj : j < n := lt_of_le_of_lt hji hi
  have hri := hrows i hi
  have hrj := hrows j hj
  set Ra' := rowConj (rowA i)
  set Rb' : Row := { rowA j with innerSign := -1 }
  have hconj := rowConj_spec M Lb (rowA i) bits hri.2.2.1 (hsign i hi) hO hri.2.2.2.1
  have hrbsg := rowSign_toIntegers_eq M Lb (rowA j) hrj.2.2.1 bits none false false (-1)
  set A' := toIntegers M Lb Ra' bits none false false
  set B' := toIntegers M Lb Rb' bits none false false
  have hA_eq_left :
      A'.cx = (left i).cx ∧ A'.inner = (left i).inner ∧ A'.bits = (left i).bits ∧
      A'.rowExp = (left i).rowExp ∧ A'.norm = (left i).norm ∧
      A'.restBefore = (left i).restBefore ∧ A'.rest = (left i).rest ∧
      A'.intNorm = (left i).intNorm ∧ A'.word = (left i).word := by
    have hL : toIntegers M Lb (rowA i) bits none false (rowA i).cx = left i := by
      simp [left, hri.1]
    rw [hL] at hconj
    exact ⟨hconj.2.1, hconj.2.2.1, hconj.2.2.2.1, hconj.2.2.2.2.1, hconj.2.2.2.2.2.1,
           hconj.2.2.2.2.2.2.1, hconj.2.2.2.2.2.2.2.1, hconj.2.2.2.2.2.2.2.2.1,
           hconj.2.2.2.2.2.2.2.2.2.1⟩
  have hB_eq_right : B' = right j := by
    have h1 : B' = toIntegers M Lb (rowA j) bits none false false := hrbsg.1
    rw [h1]; simp only [right]; cases hcx : cx <;> simp [left, hcx]
  have hresA : A'.residues plan = (left i).residues plan := by
    funext pm pk
    unfold RowInts.residues
    rw [hA_eq_left.2.2.1, hA_eq_left.1, hA_eq_left.2.2.2.2.2.2.2.2]
  have hprod_eq : ∀ c, productOfIntegers M Lb plan A' B' (A'.residues plan) (B'.residues plan)
      float64One (C i j) c = out i j c := by
    intro c
    simp [productOfIntegers, out, hresA, hB_eq_right, hA_eq_left.2.1, hA_eq_left.2.2.2.2.2.2.2.1,
          hA_eq_left.2.2.2.1]
  have halpha : float64One = f64 ((1 : ℝ) * (2 : ℝ) ^ (0 : ℤ)) := by
    simp [f64, float64One, RoundingBallsAux.isFloat64_one]
  have hreq : ProductRequire plan A' B' float64One := by
    have h := (hpre i hi j hji).1
    simpa [ProductRequire, hA_eq_left.2.2.1, hA_eq_left.2.1, hB_eq_right] using h
  have h110 := rnd_110_free M Lb plan Ra' Rb' bits bits none none false cx float64One 1 0 (C i j)
    hO htests hkinds hplancx hri.1 hrj.1 (by simp [Ra', Rb', rowConj, hri.2.1, hrj.2.1])
    rfl rfl (by simp [Ra', Rb', rowConj, hri.2.2.1, hrj.2.2.1])
    hconj.1 (hrbsg.2.mpr hrj.2.2.2.1) (Or.inl rfl) (by norm_num) (by norm_num) halpha
    (crtFree M Lb plan hO htests) hreq
    (fun c hc => by
      have hp := (hpre i hi j hji).2 c hc
      change (productOfIntegers M Lb plan A' B' (A'.residues plan) (B'.residues plan) float64One (C i j) c).outHi.IsFin ∧
        ¬(productOfIntegers M Lb plan A' B' (A'.residues plan) (B'.residues plan) float64One (C i j) c).fail
      rw [hprod_eq c]
      exact ⟨hp, hri.2.2.2.2 j hji c hc⟩)
  rcases h110 with ⟨hMh0, hMl0, hcx1, hbd, hnorms⟩
  change (productOfIntegers M Lb plan A' B' (A'.residues plan) (B'.residues plan) float64One (C i j) 0).outHi.IsFin at hMh0
  change (productOfIntegers M Lb plan A' B' (A'.residues plan) (B'.residues plan) float64One (C i j) 0).outLo.IsFin at hMl0
  rw [hprod_eq 0] at hMh0 hMl0
  have hcx1' : cx = true → (Mh i j 1).IsFin ∧ (Ml i j 1).IsFin := fun hct => by
    have hh := hcx1 hct
    change (productOfIntegers M Lb plan A' B' (A'.residues plan) (B'.residues plan) float64One (C i j) 1).outHi.IsFin ∧
      (productOfIntegers M Lb plan A' B' (A'.residues plan) (B'.residues plan) float64One (C i j) 1).outLo.IsFin at hh
    rw [hprod_eq 1] at hh
    exact hh
  refine ⟨hMh0, hMl0, hcx1', ?_⟩
  have heb_eq : errorBound M A' B' float64One =
      ((B i).1, (B j).2.1, (B i).2.2.1, (B j).2.2.2) := by
    have h1 : (errorBound M A' A' float64One).1 = (B i).1 := by
      simp [errorBound, B, hA_eq_left.2.2.2.2.1, hA_eq_left.2.2.2.2.2.2.1]
    have h2 : (errorBound M B' B' float64One).2.1 = (B j).2.1 := by
      have hrn := toIntegers_conj_indep_norm_rest M Lb (rowA j) bits none false cx
      rw [hB_eq_right]
      cases hcx : cx <;> simp [errorBound, B, right, left, hcx, hrn.1, hrn.2]
    have h3 : (errorBound M A' A' float64One).2.2.1 = (B i).2.2.1 := by
      simp [errorBound, B, hA_eq_left.2.2.2.2.1, hA_eq_left.2.2.2.2.2.2.1]
    have h4 : (errorBound M B' B' float64One).2.2.2 = (B j).2.2.2 := by
      have hrn := toIntegers_conj_indep_norm_rest M Lb (rowA j) bits none false cx
      rw [hB_eq_right]
      cases hcx : cx <;> simp [errorBound, B, right, left, hcx, hrn.1, hrn.2]
    rw [errorBound_split, h1, h2, h3, h4]
  have h1_eb : (errorBound M A' B' float64One).1 = (B i).1 := by rw [heb_eq]
  have h2_eb : (errorBound M A' B' float64One).2.1 = (B j).2.1 := by rw [heb_eq]
  have h3_eb : (errorBound M A' B' float64One).2.2.1 = (B i).2.2.1 := by rw [heb_eq]
  have h4_eb : (errorBound M A' B' float64One).2.2.2 = (B j).2.2.2 := by rw [heb_eq]
  rw [hprod_eq 0, hprod_eq 1] at hbd
  have hbd' :
      ‖(if cx then ⟨(Mh i j 0).val + (Ml i j 0).val, (Mh i j 1).val + (Ml i j 1).val⟩
          else (((Mh i j 0).val + (Ml i j 0).val : ℝ) : ℂ)) -
        ((if cx then ⟨(C i j 0).1.val + (C i j 0).2.val, (C i j 1).1.val + (C i j 1).2.val⟩
          else (((C i j 0).1.val + (C i j 0).2.val : ℝ) : ℂ)) +
          (float64One.val : ℂ) * ∑ k ∈ Finset.range Ra'.inner, Rnd2aA.exactEntry Ra' false k * Rnd2aA.exactEntry Rb' false k)‖ ≤
      (errorBound M A' B' float64One).1.val * (errorBound M A' B' float64One).2.1.val +
      (errorBound M A' B' float64One).2.2.1.val * (errorBound M A' B' float64One).2.2.2.val +
      (2 : ℝ) ^ (-105 : ℤ) * ‖(if cx then (⟨(Mh i j 0).val, (Mh i j 1).val⟩ : ℂ) else ((Mh i j 0).val : ℂ))‖ +
      (2 : ℝ) ^ (-149 : ℤ) * (|(C i j 0).1.val| + |(C i j 0).2.val| +
        (if cx then |(C i j 1).1.val| + |(C i j 1).2.val| else 0)) := hbd
  have hn2 : (2 : ℝ) ^ (-145 : ℤ) * (left i).norm.val * (left j).norm.val ≤
      (B i).1.val * (B j).2.1.val + (B i).2.2.1.val * (B j).2.2.2.val := by
    have h : |float64One.val| * ((2 : ℝ) ^ (-145 : ℤ) * A'.norm.val * B'.norm.val) ≤
        (errorBound M A' B' float64One).1.val * (errorBound M A' B' float64One).2.1.val +
        (errorBound M A' B' float64One).2.2.1.val * (errorBound M A' B' float64One).2.2.2.val := hnorms
    have hBn : B'.norm = (left j).norm := by
      rw [hB_eq_right]
      have hrn := toIntegers_conj_indep_norm_rest M Lb (rowA j) bits none false cx
      cases hcx : cx <;> simp [right, left, hcx, hrn.1]
    rw [h1_eb, h2_eb, h3_eb, h4_eb, hA_eq_left.2.2.2.2.1, hBn, show float64One.val = 1 from rfl,
      abs_one, one_mul] at h
    exact h
  rw [h1_eb, h2_eb, h3_eb, h4_eb] at hbd'
  clear hbd
  rename' hbd' => hbd
  have hM_eq : Mmat i j = (if cx then ⟨(Mh i j 0).val + (Ml i j 0).val, (Mh i j 1).val + (Ml i j 1).val⟩
      else (((Mh i j 0).val + (Ml i j 0).val : ℝ) : ℂ)) := by
    simp [Mmat, PairMat.herm, hji, entryValue, PairMat.entry, Mh, Ml]
    cases cx <;> apply Complex.ext <;> simp
  have hE_eq : Emat i j = (if cx then ⟨(C i j 0).1.val + (C i j 0).2.val, (C i j 1).1.val + (C i j 1).2.val⟩
      else (((C i j 0).1.val + (C i j 0).2.val : ℝ) : ℂ)) := by
    cases hE : E with
    | none =>
      have hEm : Emat i j = 0 := optEmat_none cx E hE i j
      have hC0 : C i j 0 = (float64Zero, float64Zero) := by simp [C, optC, hE, zeroEntry]
      have hC1 : C i j 1 = (float64Zero, float64Zero) := by simp [C, optC, hE, zeroEntry]
      rw [hEm, hC0, hC1]
      have hv0 : float64Zero.val = 0 := rfl
      rw [hv0, add_zero]
      cases cx <;> apply Complex.ext <;> simp
    | some em =>
      have hEm : Emat i j = em.herm cx i j := optEmat_some cx E em hE i j
      have hCe : C i j = em.entry i j := by simp [C, optC, hE]
      rw [hEm, hCe]
      simp only [PairMat.herm, hji, ↓reduceIte, entryValue, PairMat.entry]
      cases cx <;> apply Complex.ext <;> simp
  have hG_eq : (∑ k ∈ Finset.range Ra'.inner, Rnd2aA.exactEntry Ra' false k * Rnd2aA.exactEntry Rb' false k) =
      Gmat i j := by
    have h := exactSum_eq_gram cx m (rowA i) (rowA j) hri.1 hrj.1
    have hrb_eq : ∀ k, Rnd2aA.exactEntry Rb' false k = Rnd2aA.exactEntry (rowA j) false k := fun _ => rfl
    simp only [show Ra'.inner = m from hri.2.1, hrb_eq]
    exact h
  have h1_val : float64One.val = 1 := rfl
  rw [h1_val, Complex.ofReal_one, one_mul, hG_eq, ← hM_eq, ← hE_eq] at hbd
  have hMhi_le := entryWordSum_ge_norm_hi cx Mh Ml i j
  have hc1_le : |(C i j 0).1.val| + |(C i j 0).2.val| +
      (if cx then |(C i j 1).1.val| + |(C i j 1).2.val| else 0) ≤ optEws cx E i j :=
    entryWordSum_C_le cx E i j
  have h2_105 : 0 ≤ (2 : ℝ) ^ (-105 : ℤ) := by positivity
  have h2_149 : 0 ≤ (2 : ℝ) ^ (-149 : ℤ) := by positivity
  refine ⟨?_, hn2⟩
  linarith only [hbd, mul_le_mul_of_nonneg_left hMhi_le h2_105, mul_le_mul_of_nonneg_left hc1_le h2_149]

private lemma diagAddMat_hi_diag (M : ArithModel) (Lb : ArithLibsV5) (on : ℕ → Prop)
    (v : ℕ → Float64Val) (sgn : Float64Val) (A : PairMat) (i : ℕ) (hi : on i) :
    (diagAddMat M Lb on v sgn A).hi i i 0 = (diagAdd M Lb (A.hi i i 0, A.lo i i 0) (v i) sgn).1 := by
  simp [diagAddMat, hi]

private lemma diagAddMat_lo_diag (M : ArithModel) (Lb : ArithLibsV5) (on : ℕ → Prop)
    (v : ℕ → Float64Val) (sgn : Float64Val) (A : PairMat) (i : ℕ) (hi : on i) :
    (diagAddMat M Lb on v sgn A).lo i i 0 = (diagAdd M Lb (A.hi i i 0, A.lo i i 0) (v i) sgn).2 := by
  simp [diagAddMat, hi]

private lemma diagAddMat_hi_off (M : ArithModel) (Lb : ArithLibsV5) (on : ℕ → Prop)
    (v : ℕ → Float64Val) (sgn : Float64Val) (A : PairMat) (a b c : ℕ) (hab : a ≠ b) :
    (diagAddMat M Lb on v sgn A).hi a b c = A.hi a b c := by
  simp [diagAddMat, hab]

private lemma diagAddMat_lo_off (M : ArithModel) (Lb : ArithLibsV5) (on : ℕ → Prop)
    (v : ℕ → Float64Val) (sgn : Float64Val) (A : PairMat) (a b c : ℕ) (hab : a ≠ b) :
    (diagAddMat M Lb on v sgn A).lo a b c = A.lo a b c := by
  simp [diagAddMat, hab]

end Rnd141Free

def GramRows (M : ArithModel) (Lb : ArithLibsV5) (sites : Fin 4 → ℕ) (cx : Bool) (n m bits nAdd : ℕ)
    (plan : ModuliPlan) (rowA : ℕ → Row) (E : Option PairMat) : Prop :=
  let left := fun i => toIntegers M Lb (rowA i) bits none false cx
  let right := fun i => if cx then toIntegers M Lb (rowA i) bits none false false else left i
  let C := match E with | none => fun _ _ => zeroEntry | some em => em.entry
  n < 2 ^ 22 ∧ m ≤ 2 ^ 50 ∧
  (∀ i < n, (rowA i).cx = cx ∧ (rowA i).inner = m ∧ (rowA i).innerExp = none ∧
    ToIntegersNoReport M Lb (rowA i) bits none ∧
    ∀ j ≤ i, ∀ c < nParts cx,
      ¬ (productOfIntegers M Lb plan (left i) (right j) ((left i).residues plan) ((right j).residues plan)
           float64One (C i j) c).fail) ∧
  (∀ i < n, ((gramLowerBound M Lb sites cx n bits nAdd plan rowA E).2 i).IsFin)

theorem rnd_141_free (M : ArithModel) (Lb : ArithLibsV5) (sites : Fin 4 → ℕ) (cx : Bool) (n m bits nAdd : ℕ)
    (plan : ModuliPlan) (rowA : ℕ → Row) (E : Option PairMat) (x : ℕ → ℂ)
    (hO : OutsideFactsV5 M Lb) (htests : plan.Tests) (hkinds : plan.KindsOK) (hplancx : plan.cplx = cx)
    (hsign : ∀ i < n, (rowA i).innerSign = 1 ∨ (rowA i).innerSign = -1)
    (hgnr : GramRows M Lb sites cx n m bits nAdd plan rowA E)
    (hEdiag : ∀ em, E = some em → cx = true → DiagImagZero em n)
    (hpre : ∀ i < n, ∀ j ≤ i,
      ProductRequire plan (toIntegers M Lb (rowA i) bits none false cx)
        (if cx then toIntegers M Lb (rowA j) bits none false false
         else toIntegers M Lb (rowA j) bits none false cx) float64One ∧
      ∀ c < nParts cx,
        (productOfIntegers M Lb plan (toIntegers M Lb (rowA i) bits none false cx)
            (if cx then toIntegers M Lb (rowA j) bits none false false
             else toIntegers M Lb (rowA j) bits none false cx)
            ((toIntegers M Lb (rowA i) bits none false cx).residues plan)
            ((if cx then toIntegers M Lb (rowA j) bits none false false
              else toIntegers M Lb (rowA j) bits none false cx).residues plan)
            float64One
            ((match E with | none => fun _ _ => zeroEntry | some em => em.entry) i j) c).outHi.IsFin)
    (hdiag : ∀ i < n, ((gramLowerBound M Lb sites cx n bits nAdd plan rowA E).1.hi i i 0).IsFin ∧
      ((gramLowerBound M Lb sites cx n bits nAdd plan rowA E).1.lo i i 0).IsFin) :
    formVal n ((gramLowerBound M Lb sites cx n bits nAdd plan rowA E).1.herm cx) x ≤
      formVal n (match E with | none => fun _ _ => 0 | some em => em.herm cx) x +
        (∑ a ∈ Finset.range m, ‖∑ j ∈ Finset.range n, Rnd2bA.rowEntry (rowA j) a * x j‖ ^ 2) := by
  rcases hgnr with ⟨hn, hm, hrows, hsh_fin⟩
  set left := fun i => toIntegers M Lb (rowA i) bits none false cx
  set right := fun i => if cx then toIntegers M Lb (rowA i) bits none false false else left i
  set C := match E with | none => fun _ _ => zeroEntry | some em => em.entry
  set out := fun i j c => productOfIntegers M Lb plan (left i) (right j)
    ((left i).residues plan) ((right j).residues plan) float64One (C i j) c
  set Mh := fun i j c => (out i j c).outHi
  set Ml := fun i j c => (out i j c).outLo
  set B := fun i => errorBound M (left i) (right i) float64One
  set ew := fun i => pow2Exponent (fMax (left i).norm (M.sqrt_rn (Mh i i 0).abs))
  set w := fun i => exactPow2 (ew i)
  set iw := fun i => exactPow2 (-ew i)
  set S0 := absSumsSame M cx Mh (some Ml) n (some iw) (some 0) zeroVec
  set S1 := match E with
    | none => zeroVec
    | some em => absSumsSame M cx em.hi (some em.lo) n (some iw) (some 0) zeroVec
  set c0 := M.mul_rn float64Pow2Neg104 (f64 ((1 + 2 * nAdd : ℕ) : ℝ))
  set wt := fun s (v : ℕ → Float64Val) => cardSum Lb s n fun j => M.mul_rn (v j) (iw j)
  set shift := fun i =>
    let bi := B i
    let t1 := M.add_rn (M.mul_rn bi.1 (wt (sites 0) fun j => (B j).2.1))
      (M.mul_rn bi.2.1 (wt (sites 1) fun j => (B j).1))
    let t2 := M.add_rn t1 (M.mul_rn bi.2.2.1 (wt (sites 2) fun j => (B j).2.2.2))
    let t3 := M.add_rn t2 (M.mul_rn bi.2.2.2 (wt (sites 3) fun j => (B j).2.2.1))
    let t4 := M.add_rn t3 (M.mul_rn (S0 i) c0)
    let t5 := M.add_rn t4 (M.mul_rn (S1 i) JoinSec5B.float64Pow2Neg145)
    fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ))) (M.mul_rn (M.mul_rn (M.mul_rn (w i) t5) sumFactor) sumFactor)
  set res := gramLowerBound M Lb sites cx n bits nAdd plan rowA E
  set Emat : ℕ → ℕ → ℂ := Rnd141Free.optEmat cx E
  set Mmat : ℕ → ℕ → ℂ := PairMat.herm cx ⟨Mh, Ml⟩
  set Gmat : ℕ → ℕ → ℂ := fun i j =>
    ∑ a ∈ Finset.range m, starRingEnd ℂ (Rnd2bA.rowEntry (rowA i) a) * Rnd2bA.rowEntry (rowA j) a
  set Msym : ℕ → ℕ → ℂ := fun i j => if i = j then ((Mmat i j).re : ℂ) else Mmat i j

  have h110_pair : ∀ i < n, ∀ j ≤ i,
      (Mh i j 0).IsFin ∧ (Ml i j 0).IsFin ∧
      (cx = true → (Mh i j 1).IsFin ∧ (Ml i j 1).IsFin) ∧
      ‖Mmat i j - (Emat i j + Gmat i j)‖ ≤
        (B i).1.val * (B j).2.1.val + (B i).2.2.1.val * (B j).2.2.2.val +
          (2 : ℝ) ^ (-105 : ℤ) * entryWordSum cx Mh (some Ml) i j +
          (2 : ℝ) ^ (-149 : ℤ) * Rnd141Free.optEws cx E i j ∧
      (2 : ℝ) ^ (-145 : ℤ) * (left i).norm.val * (left j).norm.val ≤
        (B i).1.val * (B j).2.1.val + (B i).2.2.1.val * (B j).2.2.2.val :=
    Rnd141Free.h110_pair_aux M Lb cx n m bits plan rowA E hO htests hkinds hplancx hsign hrows hpre

  have hrow_bds : ∀ i < n, Rnd141Free.RowBd M left Mh B ew w iw i := by
    intro i hi
    have hri := hrows i hi
    have h101 := rnd_101 M Lb (rowA i) hO (hsign i hi) (fun p hp => by simp [hri.2.2.1] at hp) hri.2.2.2.1.2.2.2.1
    have h102 := rnd_102 M Lb (rowA i) bits none false cx hO (hsign i hi) hri.2.2.2.1
    have hn_le_350 : (left i).norm.val ≤ (2 : ℝ) ^ (350 : ℤ) := by
      have h1e := lit_1e105_le M
      have hmod := hri.2.2.2.1.2.2.2.1
      change (rowNorm M Lb (rowA i)).val ≤ (2 : ℝ) ^ (350 : ℤ)
      cases hnc : rowNorm M Lb (rowA i) with
      | finite nv hnv =>
        cases hlc : Rnd2aDefs.lit M ((10 : ℝ) ^ (105 : ℕ)) with
        | finite lv hlv =>
          have h1 : nv < lv := by simpa [NormModerate, hnc, hlc, fLt] using hmod
          have h2 : lv ≤ (2 : ℝ) ^ (350 : ℤ) := by simpa [hlc, Float64Val.val] using h1e.2
          change nv ≤ (2 : ℝ) ^ (350 : ℤ); linarith
        | _ => simp [hlc, Float64Val.IsFin] at h1e
      | _ => have hnf : (rowNorm M Lb (rowA i)).IsFin := h101.1; simp [hnc, Float64Val.IsFin] at hnf
    have hn_floor : (left i).norm.val = 0 ∨ (2 : ℝ) ^ (-537 : ℤ) ≤ (left i).norm.val := by
      by_cases h0 : (left i).norm.val = 0
      · exact Or.inl h0
      · exact Or.inr (rowNorm_pos_ge_537 M Lb (rowA i) hO hri.2.2.1 h101.1 (lt_of_le_of_ne h101.2.1 (Ne.symm h0)))
    have hrest_le : (left i).rest.val ≤ 2 * (left i).norm.val :=
      rowRest_le_two_norm M Lb cx m bits (rowA i) hO hri.1 hri.2.1 hri.2.2.1 (hsign i hi) hm hri.2.2.2.1
    have hnr := Rnd141Free.toIntegers_conj_indep_norm_rest M Lb (rowA i) bits none false cx
    have hB_le := errorBound_le_four_norm M (left i) (right i) h101.1 h101.2.1 hn_le_350 hn_floor
      h102.2.2.1 h102.2.2.2.1 hrest_le
      (by simp only [right]; split_ifs; exact hnr.1; rfl)
      (by simp only [right]; split_ifs; exact hnr.2; rfl)
    have hMh_fin : (Mh i i 0).IsFin := (h110_pair i hi i le_rfl).1
    have hMh_abs_fin : (Mh i i 0).abs.IsFin := by
      cases hh : Mh i i 0 with
      | finite hv hhv => simp [Float64Val.abs, Float64Val.IsFin]
      | _ => rw [hh] at hMh_fin; simp [Float64Val.IsFin] at hMh_fin
    have hsqrt_spec := sqrt_rn_isFin_and_val M hMh_abs_fin ((nonNegOrInf_abs (Mh i i 0)).2 hMh_abs_fin)
    have hsqrt_le_512 : (M.sqrt_rn (Mh i i 0).abs).val ≤ (2 : ℝ) ^ (512 : ℤ) := by
      rw [hsqrt_spec.2]
      have habs_le : (Mh i i 0).abs.val ≤ (2 : ℝ) ^ (1024 : ℤ) := by
        cases hh : Mh i i 0 with
        | finite hv hhv => exact le_trans hhv.2 (le_of_lt omegaMax_lt_pow2_1024)
        | _ => rw [hh] at hMh_fin; simp [Float64Val.IsFin] at hMh_fin
      have hrt : Real.sqrt (Mh i i 0).abs.val ≤ (2 : ℝ) ^ (512 : ℤ) := by
        rw [Real.sqrt_le_left (by positivity)]
        calc (Mh i i 0).abs.val ≤ (2 : ℝ) ^ (1024 : ℤ) := habs_le
          _ = ((2 : ℝ) ^ (512 : ℤ)) ^ 2 := by rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      calc M.rn (Real.sqrt (Mh i i 0).abs.val) ≤ M.rn ((2 : ℝ) ^ (512 : ℤ)) := rn_mono M hrt
        _ = (2 : ℝ) ^ (512 : ℤ) := rn_exact M (RoundingBallsAux.isFloat64_zpow 512 (by norm_num) (by norm_num)).1
    have hnorm_fin : (left i).norm.IsFin := h101.1
    have hnorm_nn : 0 ≤ (left i).norm.val := h101.2.1
    have hv_spec := fMax_isFin_and_val hnorm_fin hsqrt_spec.1
    have hv_nn : 0 ≤ (fMax (left i).norm (M.sqrt_rn (Mh i i 0).abs)).val := by
      rw [hv_spec.2]; exact le_trans hnorm_nn (le_max_left _ _)
    have hv_le_512 : (fMax (left i).norm (M.sqrt_rn (Mh i i 0).abs)).val ≤ (2 : ℝ) ^ (512 : ℤ) := by
      rw [hv_spec.2]
      exact max_le (le_trans hn_le_350 (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) hsqrt_le_512
    have hew_lo : -149 ≤ ew i := pow2Exponent_ge _
    have hew_hi : ew i ≤ 513 := pow2Exponent_le_513 hv_spec.1 hv_le_512
    have hw_sp := exactPow2_isFin_of_bounds (by omega : -1074 ≤ ew i) (by omega : ew i ≤ 1023)
    have hiw_sp := exactPow2_isFin_of_bounds (by omega : -1074 ≤ -ew i) (by omega : -ew i ≤ 1023)
    refine ⟨h101.1,
            hB_le.1, hB_le.2.1, hB_le.2.2.1, hB_le.2.2.2.1,
            hB_le.2.2.2.2.1, hB_le.2.2.2.2.2.1, hB_le.2.2.2.2.2.2.1, hB_le.2.2.2.2.2.2.2.1,
            hB_le.2.2.2.2.2.2.2.2.1, hB_le.2.2.2.2.2.2.2.2.2.1,
            hB_le.2.2.2.2.2.2.2.2.2.2.1, hB_le.2.2.2.2.2.2.2.2.2.2.2,
            hv_nn, hw_sp.1, hiw_sp.1, hw_sp.2, hiw_sp.2, ?_, ?_⟩
    · intro hgt
      have hp := (pow2Exponent_gt_spec hv_spec.1 hgt).1
      rw [hw_sp.2]
      have : (2 : ℝ) ^ ew i = 2 * (2 : ℝ) ^ (ew i - 1) := by
        conv_lhs => rw [show ew i = (ew i - 1) + 1 by omega, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      linarith
    · intro hle
      have he0 : ew i = 0 := pow2Exponent_le_spec hv_spec.1 hle
      rw [hw_sp.2, he0]; simp

  have hS_fin : ∀ i < n, (S0 i).IsFin ∧ (S1 i).IsFin ∧ c0.IsFin := by
    intro i hi
    have hrb := hrow_bds i hi
    have hwt_nni : ∀ s f, (∀ j < n, (f j).IsFin ∧ 0 ≤ (f j).val) → NonNegOrInf (wt s f) := by
      intro s f hff
      have hn_pos : 0 < n := by omega
      unfold wt cardSum; rw [dif_pos hn_pos]
      obtain ⟨T, hperm, heval⟩ := hO.out6_torch_numpy.2.2.2.1 s n hn_pos (fun j => M.mul_rn (f j.val) (iw j.val))
      rw [heval]; apply sumTree_nonNegOrInf; intro y hy
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (hperm.mem_iff.mp hy)
      exact nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg (hff j.val j.isLt).1 (hff j.val j.isLt).2)
        (nonNegOrInf_of_fin_nonneg (hrow_bds j.val j.isLt).iw_f
          (by rw [(hrow_bds j.val j.isLt).iw_val]; positivity))
    have hiw_nni : ∀ f, some iw = some f → ∀ j, NonNegOrInf (f j) := by
      intro f hf j; cases hf; exact nonNegOrInf_exactPow2 (-ew j)
    have hS0_nni : NonNegOrInf (S0 i) := nonNegOrInf_absSumsSame M cx Mh (some Ml) n (some iw) (some 0) zeroVec i hiw_nni nonNegOrInf_zero
    have hS1_nni : NonNegOrInf (S1 i) := by
      cases hE : E with
      | none => simpa [S1, hE, zeroVec] using nonNegOrInf_zero
      | some em => simpa [S1, hE] using nonNegOrInf_absSumsSame M cx em.hi (some em.lo) n (some iw) (some 0) zeroVec i hiw_nni nonNegOrInf_zero
    have hc0_nni : NonNegOrInf c0 := nonNegOrInf_mul_rn M
      (nonNegOrInf_of_fin_nonneg pow2Neg104_spec.1 (by rw [pow2Neg104_spec.2]; positivity))
      (nonNegOrInf_f64_nonneg (Nat.cast_nonneg _))
    have hp1 := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg hrb.b1_f hrb.b1_nn)
      (hwt_nni (sites 0) (fun j => (B j).2.1) fun j hj => ⟨(hrow_bds j hj).b2_f, (hrow_bds j hj).b2_nn⟩)
    have hp2 := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg hrb.b2_f hrb.b2_nn)
      (hwt_nni (sites 1) (fun j => (B j).1) fun j hj => ⟨(hrow_bds j hj).b1_f, (hrow_bds j hj).b1_nn⟩)
    have hp3 := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg hrb.b3_f hrb.b3_nn)
      (hwt_nni (sites 2) (fun j => (B j).2.2.2) fun j hj => ⟨(hrow_bds j hj).b4_f, (hrow_bds j hj).b4_nn⟩)
    have hp4 := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg hrb.b4_f hrb.b4_nn)
      (hwt_nni (sites 3) (fun j => (B j).2.2.1) fun j hj => ⟨(hrow_bds j hj).b3_f, (hrow_bds j hj).b3_nn⟩)
    have hSF_nni := nonNegOrInf_of_fin_nonneg sumFactor_spec.1 (by rw [sumFactor_spec.2]; positivity)
    have h145_nni := nonNegOrInf_of_fin_nonneg pow2Neg145_spec.1 (by rw [pow2Neg145_spec.2]; positivity)
    have hw_nni := nonNegOrInf_of_fin_nonneg hrb.w_f
      (by rw [hrb.w_val]; positivity)
    have hq3_nni := nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M hw_nni
      (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M
        (nonNegOrInf_add_rn M hp1 hp2) hp3) hp4) (nonNegOrInf_mul_rn M hS0_nni hc0_nni))
        (nonNegOrInf_mul_rn M hS1_nni h145_nni))) hSF_nni) hSF_nni
    have hsf_i : (shift i).IsFin := hsh_fin i hi
    have hq3_fin := isFin_fClampMin_right_of_ne_negInf f64_pow2_neg600_spec.1 hq3_nni.1 hsf_i
    have ht5_fin := (isFin_mul_rn_args (isFin_mul_rn_args (isFin_mul_rn_args hq3_fin).1).1).2
    have hS0c := isFin_mul_rn_args (isFin_add_rn_args (isFin_add_rn_args ht5_fin).1).2
    have hS1c := (isFin_mul_rn_args (isFin_add_rn_args ht5_fin).2).1
    exact ⟨hS0c.1, hS1c, hS0c.2⟩

  let e0 : ℕ → ℝ := fun i =>
    (∑ j ∈ (Finset.range n).filter (· ≤ i), entryWordSum cx Mh (some Ml) i j * (iw j).val) +
    (∑ j ∈ (Finset.range n).filter (i < ·), entryWordSum cx Mh (some Ml) j i * (iw j).val)
  let e1 : ℕ → ℝ := fun i =>
    (∑ j ∈ (Finset.range n).filter (· ≤ i), Rnd141Free.optEws cx E i j * (iw j).val) +
    (∑ j ∈ (Finset.range n).filter (i < ·), Rnd141Free.optEws cx E j i * (iw j).val)
  have hS0_lb : ∀ i < n, e0 i ≤ (S0 i).val := by
    intro i hi
    have h111 := rnd_111.2 M cx n Mh (some Ml) (some iw) zeroVec (by omega)
      (fun wf hwf j hj => by
        cases hwf; exact ⟨(hrow_bds j hj).iw_f,
                          by rw [(hrow_bds j hj).iw_val]; positivity⟩)
      (fun j _ => ⟨trivial, by simp [zeroVec, float64Zero, Float64Val.val]⟩)
      i hi (hS_fin i hi).1
    simpa [e0, weightOr1, zeroVec, float64Zero, Float64Val.val] using h111
  have hS1_lb : ∀ i < n, e1 i ≤ (S1 i).val := by
    intro i hi
    cases hE : E with
    | none => simp [e1, Rnd141Free.optEws, S1, hE, zeroVec, float64Zero, Float64Val.val]
    | some em =>
      have hf1 : (absSumsSame M cx em.hi (some em.lo) n (some iw) (some 0) zeroVec i).IsFin := by
        simpa [S1, hE] using (hS_fin i hi).2.1
      have h111 := rnd_111.2 M cx n em.hi (some em.lo) (some iw) zeroVec (by omega)
        (fun wf hwf j hj => by
          cases hwf; exact ⟨(hrow_bds j hj).iw_f,
                            by rw [(hrow_bds j hj).iw_val]; positivity⟩)
        (fun j _ => ⟨trivial, by simp [zeroVec, float64Zero, Float64Val.val]⟩)
        i hi hf1
      simpa [e1, Rnd141Free.optEws, S1, hE, weightOr1, zeroVec, float64Zero, Float64Val.val] using h111
  have he0_nn : ∀ i < n, 0 ≤ e0 i := fun i _ =>
    add_nonneg
      (Finset.sum_nonneg fun j hj => mul_nonneg (by simp only [entryWordSum]; split_ifs <;> positivity)
        (by rw [(hrow_bds j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).iw_val]; exact zpow_nonneg (by norm_num) _))
      (Finset.sum_nonneg fun j hj => mul_nonneg (by simp only [entryWordSum]; split_ifs <;> positivity)
        (by rw [(hrow_bds j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).iw_val]; exact zpow_nonneg (by norm_num) _))
  have he1_nn : ∀ i < n, 0 ≤ e1 i := fun i _ =>
    add_nonneg
      (Finset.sum_nonneg fun j hj => mul_nonneg (Rnd141Free.optEws_nonneg cx E i j)
        (by rw [(hrow_bds j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).iw_val]; exact zpow_nonneg (by norm_num) _))
      (Finset.sum_nonneg fun j hj => mul_nonneg (Rnd141Free.optEws_nonneg cx E j i)
        (by rw [(hrow_bds j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).iw_val]; exact zpow_nonneg (by norm_num) _))

  let P : ℕ → ℝ := fun i =>
    (w i).val * ((B i).1.val * (∑ j ∈ Finset.range n, (B j).2.1.val * (iw j).val) +
      (B i).2.1.val * (∑ j ∈ Finset.range n, (B j).1.val * (iw j).val) +
      (B i).2.2.1.val * (∑ j ∈ Finset.range n, (B j).2.2.2.val * (iw j).val) +
      (B i).2.2.2.val * (∑ j ∈ Finset.range n, (B j).2.2.1.val * (iw j).val) +
      (2 : ℝ) ^ (-104 : ℤ) * e0 i + (2 : ℝ) ^ (-145 : ℤ) * e1 i)
  have hP_nn : ∀ i < n, 0 ≤ P i := by
    intro i hi
    have hrb := hrow_bds i hi
    refine mul_nonneg (by rw [hrb.w_val]; positivity) ?_
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_)
      (mul_nonneg (by positivity) (he0_nn i hi))) (mul_nonneg (by positivity) (he1_nn i hi))
    · exact mul_nonneg hrb.b1_nn (Finset.sum_nonneg fun j hj =>
        mul_nonneg (hrow_bds j (Finset.mem_range.mp hj)).b2_nn
          (by rw [(hrow_bds j (Finset.mem_range.mp hj)).iw_val]; positivity))
    · exact mul_nonneg hrb.b2_nn (Finset.sum_nonneg fun j hj =>
        mul_nonneg (hrow_bds j (Finset.mem_range.mp hj)).b1_nn
          (by rw [(hrow_bds j (Finset.mem_range.mp hj)).iw_val]; positivity))
    · exact mul_nonneg hrb.b3_nn (Finset.sum_nonneg fun j hj =>
        mul_nonneg (hrow_bds j (Finset.mem_range.mp hj)).b4_nn
          (by rw [(hrow_bds j (Finset.mem_range.mp hj)).iw_val]; positivity))
    · exact mul_nonneg hrb.b4_nn (Finset.sum_nonneg fun j hj =>
        mul_nonneg (hrow_bds j (Finset.mem_range.mp hj)).b3_nn
          (by rw [(hrow_bds j (Finset.mem_range.mp hj)).iw_val]; positivity))
  have hP_le_shift : ∀ i < n, P i ≤ (shift i).val := by
    intro i hi
    have hrb := hrow_bds i hi
    set vi := fMax (left i).norm (M.sqrt_rn (Mh i i 0).abs)
    have hvi_eq : vi.val = max (left i).norm.val (M.sqrt_rn (Mh i i 0).abs).val := by
      have hMh_fin : (Mh i i 0).IsFin := (h110_pair i hi i le_rfl).1
      have hMh_abs_fin : (Mh i i 0).abs.IsFin := by
        cases hh : Mh i i 0 with
        | finite hv hhv => simp [Float64Val.abs, Float64Val.IsFin]
        | _ => rw [hh] at hMh_fin; simp [Float64Val.IsFin] at hMh_fin
      have hs := sqrt_rn_isFin_and_val M hMh_abs_fin ((nonNegOrInf_abs (Mh i i 0)).2 hMh_abs_fin)
      exact (fMax_isFin_and_val hrb.norm_f hs.1).2
    have hnorm_le_v : (left i).norm.val ≤ vi.val := by rw [hvi_eq]; exact le_max_left _ _
    have hsqrt_le_v : (M.sqrt_rn (Mh i i 0).abs).val ≤ vi.val := by rw [hvi_eq]; exact le_max_right _ _

    have hwi_iwi : (w i).val * (iw i).val = 1 := by
      rw [hrb.w_val,
          hrb.iw_val,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    have hdiag_P : (B i).1.val * (B i).2.1.val + (B i).2.2.1.val * (B i).2.2.2.val +
        (2 : ℝ) ^ (-104 : ℤ) * entryWordSum cx Mh (some Ml) i i +
        (2 : ℝ) ^ (-145 : ℤ) * Rnd141Free.optEws cx E i i ≤
        P i := by
      have hw_nn : 0 ≤ (w i).val := by rw [hrb.w_val]; positivity
      have hiw_nn : ∀ j < n, 0 ≤ (iw j).val := fun j hj => by
        rw [(hrow_bds j hj).iw_val]; positivity
      have ht1 : (B i).1.val * ((B i).2.1.val * (iw i).val) ≤ (B i).1.val * ∑ j ∈ Finset.range n, (B j).2.1.val * (iw j).val :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j hj => mul_nonneg (hrow_bds j (Finset.mem_range.mp hj)).b2_nn (hiw_nn j (Finset.mem_range.mp hj))) (Finset.mem_range.mpr hi)) hrb.b1_nn
      have ht2 : 0 ≤ (B i).2.1.val * ∑ j ∈ Finset.range n, (B j).1.val * (iw j).val :=
        mul_nonneg hrb.b2_nn (Finset.sum_nonneg fun j hj => mul_nonneg (hrow_bds j (Finset.mem_range.mp hj)).b1_nn (hiw_nn j (Finset.mem_range.mp hj)))
      have ht3 : (B i).2.2.1.val * ((B i).2.2.2.val * (iw i).val) ≤ (B i).2.2.1.val * ∑ j ∈ Finset.range n, (B j).2.2.2.val * (iw j).val :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j hj => mul_nonneg (hrow_bds j (Finset.mem_range.mp hj)).b4_nn (hiw_nn j (Finset.mem_range.mp hj))) (Finset.mem_range.mpr hi)) hrb.b3_nn
      have ht4 : 0 ≤ (B i).2.2.2.val * ∑ j ∈ Finset.range n, (B j).2.2.1.val * (iw j).val :=
        mul_nonneg hrb.b4_nn (Finset.sum_nonneg fun j hj => mul_nonneg (hrow_bds j (Finset.mem_range.mp hj)).b3_nn (hiw_nn j (Finset.mem_range.mp hj)))
      have he0_d : entryWordSum cx Mh (some Ml) i i * (iw i).val ≤ e0 i := by
        simp only [e0]
        refine le_add_of_le_of_nonneg ?_ ?_
        · exact Finset.single_le_sum (f := fun j => entryWordSum cx Mh (some Ml) i j * (iw j).val)
            (fun j hj => mul_nonneg (by simp only [entryWordSum]; split_ifs <;> positivity) (hiw_nn j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)))
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, le_rfl⟩)
        · exact Finset.sum_nonneg fun j hj => mul_nonneg (by simp only [entryWordSum]; split_ifs <;> positivity) (hiw_nn j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
      have he1_d : Rnd141Free.optEws cx E i i * (iw i).val ≤ e1 i := by
        simp only [e1]
        refine le_add_of_le_of_nonneg ?_ ?_
        · exact Finset.single_le_sum (f := fun j => Rnd141Free.optEws cx E i j * (iw j).val)
            (fun j hj => mul_nonneg (Rnd141Free.optEws_nonneg cx E i j) (hiw_nn j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)))
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, le_rfl⟩)
        · exact Finset.sum_nonneg fun j hj => mul_nonneg (Rnd141Free.optEws_nonneg cx E j i) (hiw_nn j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
      calc _ = (w i).val * ((B i).1.val * ((B i).2.1.val * (iw i).val) +
              (B i).2.2.1.val * ((B i).2.2.2.val * (iw i).val) +
              (2 : ℝ) ^ (-104 : ℤ) * (entryWordSum cx Mh (some Ml) i i * (iw i).val) +
              (2 : ℝ) ^ (-145 : ℤ) * (Rnd141Free.optEws cx E i i * (iw i).val)) := by
            linear_combination -((B i).1.val * (B i).2.1.val + (B i).2.2.1.val * (B i).2.2.2.val +
              (2 : ℝ) ^ (-104 : ℤ) * entryWordSum cx Mh (some Ml) i i +
              (2 : ℝ) ^ (-145 : ℤ) * Rnd141Free.optEws cx E i i) * hwi_iwi
        _ ≤ P i := by
          apply mul_le_mul_of_nonneg_left _ hw_nn
          linarith [ht1, ht2, ht3, ht4, mul_le_mul_of_nonneg_left he0_d (show 0 ≤ (2 : ℝ) ^ (-104 : ℤ) by positivity),
                    mul_le_mul_of_nonneg_left he1_d (show 0 ≤ (2 : ℝ) ^ (-145 : ℤ) by positivity)]
    have hnorm_sq : (left i).norm.val ^ 2 ≤ (2 : ℝ) ^ (147 : ℤ) * P i + (2 : ℝ) ^ (-1020 : ℤ) := by
      have hn2 := (h110_pair i hi i le_rfl).2.2.2.2
      have he0p : 0 ≤ (2 : ℝ) ^ (-104 : ℤ) * entryWordSum cx Mh (some Ml) i i := by
        simp only [entryWordSum]; split_ifs <;> positivity
      have he1p : 0 ≤ (2 : ℝ) ^ (-145 : ℤ) * Rnd141Free.optEws cx E i i :=
        mul_nonneg (by positivity) (Rnd141Free.optEws_nonneg cx E i i)
      have h1 : (2 : ℝ) ^ (-145 : ℤ) * (left i).norm.val * (left i).norm.val ≤ P i := by
        linarith only [hn2, hdiag_P, he0p, he1p]
      have hcancel : (2 : ℝ) ^ (145 : ℤ) * (2 : ℝ) ^ (-145 : ℤ) = 1 := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (145 : ℤ) by positivity)
      have e : (2 : ℝ) ^ (145 : ℤ) * ((2 : ℝ) ^ (-145 : ℤ) * (left i).norm.val * (left i).norm.val) =
          (left i).norm.val ^ 2 := by
        linear_combination ((left i).norm.val ^ 2) * hcancel
      rw [e] at h2
      have h3 : (2 : ℝ) ^ (145 : ℤ) * P i ≤ (2 : ℝ) ^ (147 : ℤ) * P i :=
        mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (hP_nn i hi)
      have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ (-1020 : ℤ) := by positivity
      linarith only [h2, h3, h4]
    have hsqrt_sq : (M.sqrt_rn (Mh i i 0).abs).val ^ 2 ≤ (2 : ℝ) ^ (147 : ℤ) * P i + (2 : ℝ) ^ (-1020 : ℤ) := by
      have hMh_fin : (Mh i i 0).IsFin := (h110_pair i hi i le_rfl).1
      have hMh_abs_fin : (Mh i i 0).abs.IsFin := by
        cases hh : Mh i i 0 with
        | finite hv hhv => simp [Float64Val.abs, Float64Val.IsFin]
        | _ => rw [hh] at hMh_fin; simp [Float64Val.IsFin] at hMh_fin
      have hs := sqrt_rn_isFin_and_val M hMh_abs_fin ((nonNegOrInf_abs (Mh i i 0)).2 hMh_abs_fin)
      rw [hs.2]
      have habs_eq : (Mh i i 0).abs.val = |(Mh i i 0).val| := by
        cases h : Mh i i 0 <;> simp [Float64Val.abs, Float64Val.val]
      have hbd_sq : M.rn (Real.sqrt (Mh i i 0).abs.val) ^ 2 ≤ 2 * |(Mh i i 0).val| := by
        by_cases hz : (Mh i i 0).val = 0
        · rw [habs_eq, hz, abs_zero, Real.sqrt_zero, Rnd205Main.rn_zero M]; norm_num
        · have hpos : 0 < (Mh i i 0).abs.val := by rw [habs_eq]; exact abs_pos.mpr hz
          have hge := float64_pos_ge_etaMin (isFloat64Unbounded_of_isFin hMh_abs_fin) hpos
          have hrt_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt (Mh i i 0).abs.val := by
            rw [Real.le_sqrt (by positivity) (le_of_lt hpos)]
            calc ((2 : ℝ) ^ (-1022 : ℤ)) ^ 2 = (2 : ℝ) ^ (-2044 : ℤ) := by
                  rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
              _ ≤ (2 : ℝ) ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
              _ ≤ (Mh i i 0).abs.val := hge
          have herr := Rnd205Main.rn_rel_err_of_ge M (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
          rw [abs_of_nonneg (Real.sqrt_nonneg _)] at herr
          have h1 : M.rn (Real.sqrt (Mh i i 0).abs.val) ≤ (1 + u) * Real.sqrt (Mh i i 0).abs.val := by
            linarith [(abs_le.mp herr).2]
          have hnn := Rnd205Main.rn_nonneg M (Real.sqrt_nonneg (Mh i i 0).abs.val)
          have h2 : (1 + u) ^ 2 ≤ 2 := by unfold u; norm_num
          calc M.rn (Real.sqrt (Mh i i 0).abs.val) ^ 2
              ≤ ((1 + u) * Real.sqrt (Mh i i 0).abs.val) ^ 2 := pow_le_pow_left₀ hnn h1 2
            _ = (1 + u) ^ 2 * (Mh i i 0).abs.val := by rw [mul_pow, Real.sq_sqrt (le_of_lt hpos)]
            _ ≤ 2 * |(Mh i i 0).val| := by rw [habs_eq]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      have habs_le_ew : |(Mh i i 0).val| ≤ entryWordSum cx Mh (some Ml) i i := by
        simp only [entryWordSum]; split_ifs <;> linarith [abs_nonneg (Ml i i 0).val, abs_nonneg (Mh i i 1).val, abs_nonneg (Ml i i 1).val]
      have hew_le_P : (2 : ℝ) ^ (-104 : ℤ) * entryWordSum cx Mh (some Ml) i i ≤ P i := by
        have hb1 := mul_nonneg hrb.b1_nn hrb.b2_nn
        have hb2 := mul_nonneg hrb.b3_nn hrb.b4_nn
        have he1p : 0 ≤ (2 : ℝ) ^ (-145 : ℤ) * Rnd141Free.optEws cx E i i :=
          mul_nonneg (by positivity) (Rnd141Free.optEws_nonneg cx E i i)
        linarith [hdiag_P]
      have h105 : 2 * |(Mh i i 0).val| ≤ (2 : ℝ) ^ (105 : ℤ) * P i := by
        have hc : (2 : ℝ) ^ (104 : ℤ) * (2 : ℝ) ^ (-104 : ℤ) = 1 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        have h2105 : (2 : ℝ) ^ (105 : ℤ) = 2 * (2 : ℝ) ^ (104 : ℤ) := by norm_num
        rw [h2105, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        calc |(Mh i i 0).val|
            = (2 : ℝ) ^ (104 : ℤ) * ((2 : ℝ) ^ (-104 : ℤ) * |(Mh i i 0).val|) := by
              rw [← mul_assoc, hc, one_mul]
          _ ≤ (2 : ℝ) ^ (104 : ℤ) * ((2 : ℝ) ^ (-104 : ℤ) * entryWordSum cx Mh (some Ml) i i) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs_le_ew (by positivity)) (by positivity)
          _ ≤ (2 : ℝ) ^ (104 : ℤ) * P i := mul_le_mul_of_nonneg_left hew_le_P (by positivity)
      have h147 : (2 : ℝ) ^ (105 : ℤ) ≤ (2 : ℝ) ^ (147 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      calc M.rn (Real.sqrt (Mh i i 0).abs.val) ^ 2
          ≤ 2 * |(Mh i i 0).val| := hbd_sq
        _ ≤ (2 : ℝ) ^ (105 : ℤ) * P i := h105
        _ ≤ (2 : ℝ) ^ (147 : ℤ) * P i := mul_le_mul_of_nonneg_right h147 (hP_nn i hi)
        _ ≤ (2 : ℝ) ^ (147 : ℤ) * P i + (2 : ℝ) ^ (-1020 : ℤ) := le_add_of_nonneg_right (by positivity)
    have hvi_sq : vi.val ^ 2 ≤ (2 : ℝ) ^ (147 : ℤ) * P i + (2 : ℝ) ^ (-1020 : ℤ) := by
      rw [hvi_eq]
      rcases le_total (left i).norm.val (M.sqrt_rn (Mh i i 0).abs).val with h | h
      · rw [max_eq_right h]; exact hsqrt_sq
      · rw [max_eq_left h]; exact hnorm_sq
    exact shift_ge_exact M Lb hO n hn sites
      (fun j => (B j).1) (fun j => (B j).2.1) (fun j => (B j).2.2.1) (fun j => (B j).2.2.2)
      (w i) iw (S0 i) (S1 i) c0 i hi vi.val (P i) (e0 i) (e1 i)
      hrb.v_nn (hP_nn i hi) (he0_nn i hi) (he1_nn i hi)
      (fun j hj => let r := hrow_bds j hj; ⟨r.b1_f, r.b2_f, r.b3_f, r.b4_f, r.b1_nn, r.b2_nn, r.b3_nn, r.b4_nn⟩)
      ⟨le_trans hrb.b1_le (mul_le_mul_of_nonneg_left hnorm_le_v (by norm_num)),
       le_trans hrb.b2_le (mul_le_mul_of_nonneg_left hnorm_le_v (by norm_num)),
       le_trans hrb.b3_le (mul_le_mul_of_nonneg_left hnorm_le_v (by norm_num)),
       le_trans hrb.b4_le (mul_le_mul_of_nonneg_left hnorm_le_v (by norm_num))⟩
      hrb.w_f
      (by rw [hrb.w_val]; exact zpow_nonneg (by norm_num) _)
      hrb.w_gt hrb.w_le
      (fun j hj => ⟨(hrow_bds j hj).iw_f, by rw [(hrow_bds j hj).iw_val]; exact zpow_nonneg (by norm_num) _⟩)
      (hS_fin i hi).1 (hS0_lb i hi) (hS_fin i hi).2.1 (hS1_lb i hi)
      (hS_fin i hi).2.2 (Rnd141Free.c0_ge_pow2_neg104 M nAdd (hS_fin i hi).2.2)
      (le_refl _) hvi_sq (hsh_fin i hi)

  have hEmat_herm : ∀ i < n, ∀ j < n, Emat j i = starRingEnd ℂ (Emat i j) :=
    Rnd141Free.optEmat_herm cx n E hEdiag
  have hGmat_herm : ∀ i j, Gmat j i = starRingEnd ℂ (Gmat i j) := by
    intro i j; simp only [Gmat, map_sum]
    apply Finset.sum_congr rfl; intro a _; simp [mul_comm]
  have hMsym_herm : ∀ i j, Msym j i = starRingEnd ℂ (Msym i j) := by
    intro i j; simp only [Msym]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij]
      simp only [Mmat, PairMat.herm]
      by_cases h1 : i ≤ j
      · have h2 : ¬ (j ≤ i) := by omega
        simp [h1, h2]
      · have h2 : j ≤ i := le_of_not_ge h1
        simp [h1, h2]
  set Err : Matrix (Fin n) (Fin n) ℂ := fun i j => Msym i.val j.val - (Emat i.val j.val + Gmat i.val j.val)
  have hErr_herm : Err.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    change starRingEnd ℂ (Msym j.val i.val - (Emat j.val i.val + Gmat j.val i.val)) =
      Msym i.val j.val - (Emat i.val j.val + Gmat i.val j.val)
    rw [map_sub, map_add, hMsym_herm, hEmat_herm i.val i.isLt j.val j.isLt, hGmat_herm]
    simp
  have hErr_bd_pair : ∀ (a b : Fin n), b.val ≤ a.val →
      ‖Err a b‖ ≤ (B a.val).1.val * (B b.val).2.1.val + (B a.val).2.2.1.val * (B b.val).2.2.2.val +
        (2 : ℝ) ^ (-104 : ℤ) * entryWordSum cx Mh (some Ml) a.val b.val +
        (2 : ℝ) ^ (-145 : ℤ) * Rnd141Free.optEws cx E a.val b.val := by
    intro a b hba
    have h110 := (h110_pair a.val a.isLt b.val hba).2.2.2.1
    have hle_M : ‖Err a b‖ ≤ ‖Mmat a.val b.val - (Emat a.val b.val + Gmat a.val b.val)‖ := by
      simp only [Err, Msym]
      by_cases hab : a.val = b.val
      · rw [if_pos hab, hab]
        have hEim : (Emat b.val b.val).im = 0 := by
          have hh := hEmat_herm b.val b.isLt b.val b.isLt
          have := congrArg Complex.im hh; simp at this; linarith
        have hGim : (Gmat b.val b.val).im = 0 := by
          have hh := hGmat_herm b.val b.val
          have := congrArg Complex.im hh; simp at this; linarith
        have hre_eq : (((Mmat b.val b.val).re : ℂ) - (Emat b.val b.val + Gmat b.val b.val)) =
            (((Mmat b.val b.val).re - (Emat b.val b.val + Gmat b.val b.val).re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hEim, hGim]
        rw [hre_eq, Complex.norm_real, Real.norm_eq_abs]
        simpa using Complex.abs_re_le_norm (Mmat b.val b.val - (Emat b.val b.val + Gmat b.val b.val))
      · rw [if_neg hab]
    have he0p : 0 ≤ entryWordSum cx Mh (some Ml) a.val b.val := by simp only [entryWordSum]; split_ifs <;> positivity
    have he1p : 0 ≤ Rnd141Free.optEws cx E a.val b.val := Rnd141Free.optEws_nonneg cx E a.val b.val
    linarith [hle_M, h110, mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-105 : ℤ) ≤ -104)) he0p,
              mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-149 : ℤ) ≤ -145)) he1p]
  have hrow_sum_le : ∀ i : Fin n,
      (w i.val).val * ∑ j : Fin n, (‖Err i j‖ + 0) / (w j.val).val ≤ (shift i.val).val := by
    intro i
    have hsum_P : (w i.val).val * ∑ j : Fin n, (‖Err i j‖ + 0) / (w j.val).val ≤ P i.val := by
      apply mul_le_mul_of_nonneg_left _ (by rw [(hrow_bds i.val i.isLt).w_val]; positivity)
      have hdiv : ∀ j : Fin n, (‖Err i j‖ + 0) / (w j.val).val = ‖Err i j‖ * (iw j.val).val := fun j => by
        rw [add_zero, (hrow_bds j.val j.isLt).w_val,
            (hrow_bds j.val j.isLt).iw_val, zpow_neg, div_eq_mul_inv]
      simp_rw [hdiv]
      have hfin_eq : ∑ j : Fin n, ‖Err i j‖ * (iw j.val).val =
          ∑ j ∈ Finset.range n, (if hj : j < n then ‖Err i ⟨j, hj⟩‖ * (iw j).val else 0) := by
        calc ∑ j : Fin n, ‖Err i j‖ * (iw j.val).val
            = ∑ j : Fin n, (if hj : j.val < n then ‖Err i ⟨j.val, hj⟩‖ * (iw j.val).val else 0) :=
              Finset.sum_congr rfl fun j _ => by simp [j.isLt]
          _ = ∑ j ∈ Finset.range n, (if hj : j < n then ‖Err i ⟨j, hj⟩‖ * (iw j).val else 0) :=
              Fin.sum_univ_eq_sum_range (f := fun j => if hj : j < n then ‖Err i ⟨j, hj⟩‖ * (iw j).val else 0) n
      rw [hfin_eq]

      have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range n, f j =
          (∑ j ∈ (Finset.range n).filter (· ≤ i.val), f j) + (∑ j ∈ (Finset.range n).filter (i.val < ·), f j) := by
        intro f; rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        by_cases h : j ≤ i.val
        · simp [h, show ¬ (i.val < j) by omega]
        · simp [h, show i.val < j by omega]
      have hle_sum : ∑ j ∈ Finset.range n, (if hj : j < n then ‖Err i ⟨j, hj⟩‖ * (iw j).val else 0) ≤
          (B i.val).1.val * (∑ j ∈ Finset.range n, (B j).2.1.val * (iw j).val) +
          (B i.val).2.1.val * (∑ j ∈ Finset.range n, (B j).1.val * (iw j).val) +
          (B i.val).2.2.1.val * (∑ j ∈ Finset.range n, (B j).2.2.2.val * (iw j).val) +
          (B i.val).2.2.2.val * (∑ j ∈ Finset.range n, (B j).2.2.1.val * (iw j).val) +
          (2 : ℝ) ^ (-104 : ℤ) * e0 i.val + (2 : ℝ) ^ (-145 : ℤ) * e1 i.val := by
        rw [hsplit]
        have hpart1 : ∑ j ∈ (Finset.range n).filter (· ≤ i.val), (if hj : j < n then ‖Err i ⟨j, hj⟩‖ * (iw j).val else 0) ≤
            (B i.val).1.val * (∑ j ∈ Finset.range n, (B j).2.1.val * (iw j).val) +
            (B i.val).2.2.1.val * (∑ j ∈ Finset.range n, (B j).2.2.2.val * (iw j).val) +
            (2 : ℝ) ^ (-104 : ℤ) * (∑ j ∈ (Finset.range n).filter (· ≤ i.val), entryWordSum cx Mh (some Ml) i.val j * (iw j).val) +
            (2 : ℝ) ^ (-145 : ℤ) * (∑ j ∈ (Finset.range n).filter (· ≤ i.val), Rnd141Free.optEws cx E i.val j * (iw j).val) := by
          have hsub : ∑ j ∈ (Finset.range n).filter (· ≤ i.val), (if hj : j < n then ‖Err i ⟨j, hj⟩‖ * (iw j).val else 0) ≤
              ∑ j ∈ (Finset.range n).filter (· ≤ i.val),
                ((B i.val).1.val * ((B j).2.1.val * (iw j).val) +
                 (B i.val).2.2.1.val * ((B j).2.2.2.val * (iw j).val) +
                 (2 : ℝ) ^ (-104 : ℤ) * (entryWordSum cx Mh (some Ml) i.val j * (iw j).val) +
                 (2 : ℝ) ^ (-145 : ℤ) * (Rnd141Free.optEws cx E i.val j * (iw j).val)) := by
            apply Finset.sum_le_sum; intro j hj
            have hjn : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            have hji : j ≤ i.val := (Finset.mem_filter.mp hj).2
            rw [dif_pos hjn]
            have hiwn : 0 ≤ (iw j).val := by rw [(hrow_bds j hjn).iw_val]; exact zpow_nonneg (by norm_num) _
            have hm := mul_le_mul_of_nonneg_right (hErr_bd_pair i ⟨j, hjn⟩ hji) hiwn
            linarith only [hm]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsub
          have hs1 : (∑ j ∈ (Finset.range n).filter (· ≤ i.val), (B j).2.1.val * (iw j).val) ≤
              ∑ j ∈ Finset.range n, (B j).2.1.val * (iw j).val :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ =>
              mul_nonneg (hrow_bds j (Finset.mem_range.mp hj)).b2_nn
                (by rw [(hrow_bds j (Finset.mem_range.mp hj)).iw_val]; exact zpow_nonneg (by norm_num) _))
          have hs2 : (∑ j ∈ (Finset.range n).filter (· ≤ i.val), (B j).2.2.2.val * (iw j).val) ≤
              ∑ j ∈ Finset.range n, (B j).2.2.2.val * (iw j).val :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ =>
              mul_nonneg (hrow_bds j (Finset.mem_range.mp hj)).b4_nn
                (by rw [(hrow_bds j (Finset.mem_range.mp hj)).iw_val]; exact zpow_nonneg (by norm_num) _))
          linarith only [hsub, mul_le_mul_of_nonneg_left hs1 (hrow_bds i.val i.isLt).b1_nn,
            mul_le_mul_of_nonneg_left hs2 (hrow_bds i.val i.isLt).b3_nn]
        have hpart2 : ∑ j ∈ (Finset.range n).filter (i.val < ·), (if hj : j < n then ‖Err i ⟨j, hj⟩‖ * (iw j).val else 0) ≤
            (B i.val).2.1.val * (∑ j ∈ Finset.range n, (B j).1.val * (iw j).val) +
            (B i.val).2.2.2.val * (∑ j ∈ Finset.range n, (B j).2.2.1.val * (iw j).val) +
            (2 : ℝ) ^ (-104 : ℤ) * (∑ j ∈ (Finset.range n).filter (i.val < ·), entryWordSum cx Mh (some Ml) j i.val * (iw j).val) +
            (2 : ℝ) ^ (-145 : ℤ) * (∑ j ∈ (Finset.range n).filter (i.val < ·), Rnd141Free.optEws cx E j i.val * (iw j).val) := by
          have hsub : ∑ j ∈ (Finset.range n).filter (i.val < ·), (if hj : j < n then ‖Err i ⟨j, hj⟩‖ * (iw j).val else 0) ≤
              ∑ j ∈ (Finset.range n).filter (i.val < ·),
                ((B i.val).2.1.val * ((B j).1.val * (iw j).val) +
                 (B i.val).2.2.2.val * ((B j).2.2.1.val * (iw j).val) +
                 (2 : ℝ) ^ (-104 : ℤ) * (entryWordSum cx Mh (some Ml) j i.val * (iw j).val) +
                 (2 : ℝ) ^ (-145 : ℤ) * (Rnd141Free.optEws cx E j i.val * (iw j).val)) := by
            apply Finset.sum_le_sum; intro j hj
            have hjn : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            have hij : i.val ≤ j := le_of_lt (Finset.mem_filter.mp hj).2
            rw [dif_pos hjn]
            have hsym : ‖Err i ⟨j, hjn⟩‖ = ‖Err ⟨j, hjn⟩ i‖ := by
              have hh : Err i ⟨j, hjn⟩ = starRingEnd ℂ (Err ⟨j, hjn⟩ i) := by
                have := hErr_herm.apply i ⟨j, hjn⟩
                simpa [RCLike.star_def] using this.symm
              rw [hh, Complex.norm_conj]
            rw [hsym]
            have hiwn : 0 ≤ (iw j).val := by rw [(hrow_bds j hjn).iw_val]; exact zpow_nonneg (by norm_num) _
            have hm := mul_le_mul_of_nonneg_right (hErr_bd_pair ⟨j, hjn⟩ i hij) hiwn
            linarith only [hm]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsub
          have hs1 : (∑ j ∈ (Finset.range n).filter (i.val < ·), (B j).1.val * (iw j).val) ≤
              ∑ j ∈ Finset.range n, (B j).1.val * (iw j).val :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ =>
              mul_nonneg (hrow_bds j (Finset.mem_range.mp hj)).b1_nn
                (by rw [(hrow_bds j (Finset.mem_range.mp hj)).iw_val]; exact zpow_nonneg (by norm_num) _))
          have hs2 : (∑ j ∈ (Finset.range n).filter (i.val < ·), (B j).2.2.1.val * (iw j).val) ≤
              ∑ j ∈ Finset.range n, (B j).2.2.1.val * (iw j).val :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ =>
              mul_nonneg (hrow_bds j (Finset.mem_range.mp hj)).b3_nn
                (by rw [(hrow_bds j (Finset.mem_range.mp hj)).iw_val]; exact zpow_nonneg (by norm_num) _))
          linarith only [hsub, mul_le_mul_of_nonneg_left hs1 (hrow_bds i.val i.isLt).b2_nn,
            mul_le_mul_of_nonneg_left hs2 (hrow_bds i.val i.isLt).b4_nn]
        simp only [e0, e1]; linarith only [hpart1, hpart2]
      exact hle_sum
    exact le_trans hsum_P (hP_le_shift i.val i.isLt)
  have hcnt := cnt_01_nb (Fin n) (-Err) (0 : Matrix (Fin n) (Fin n) ℝ)
    (fun i => (w i.val).val) (fun i => (shift i.val).val)
    ⟨hErr_herm.neg, by ext i j; simp, fun _ _ => le_refl 0⟩
    (fun i => by rw [(hrow_bds i.val i.isLt).w_val]; positivity)
    (fun i => by simpa [Matrix.neg_apply, norm_neg] using hrow_sum_le i)
    (fun i => x i.val)
  have hquad_neg : NSOrbit.quadFormNB (-Err) (fun i => x i.val) =
      -NSOrbit.quadFormNB Err (fun i => x i.val) := by
    simp [NSOrbit.quadFormNB, dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.neg_re]
  have hquad_eq : NSOrbit.quadFormNB Err (fun i => x i.val) =
      formVal n Msym x - (formVal n Emat x + formVal n Gmat x) := by
    simp only [NSOrbit.quadFormNB, dotProduct, Matrix.mulVec, formVal, Err,
      Pi.star_apply, RCLike.star_def, Finset.mul_sum, sub_eq_add_neg, mul_add, add_mul,
      Finset.sum_add_distrib, mul_neg, neg_mul, Finset.sum_neg_distrib, Complex.add_re, Complex.neg_re]
    have hcv : ∀ A : ℕ → ℕ → ℂ,
        (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (x i.val) * (A i.val j.val * x j.val)) =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, starRingEnd ℂ (x i) * A i j * x j := by
      intro A
      rw [Fin.sum_univ_eq_sum_range (f := fun i => ∑ j : Fin n, starRingEnd ℂ (x i) * (A i j.val * x j.val))]
      apply Finset.sum_congr rfl; intro i _
      rw [Fin.sum_univ_eq_sum_range (f := fun j => starRingEnd ℂ (x i) * (A i j * x j))]
      apply Finset.sum_congr rfl; intro j _; ring
    simp only [mul_assoc] at hcv ⊢
    rw [hcv Msym, hcv Emat, hcv Gmat]
  have hcnt_bd : formVal n Msym x - ∑ i ∈ Finset.range n, (shift i).val * ‖x i‖ ^ 2 ≤
      formVal n Emat x + formVal n Gmat x := by
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at hcnt
    rw [hquad_neg, hquad_eq, Fin.sum_univ_eq_sum_range (f := fun i => (shift i).val * ‖x i‖ ^ 2) n] at hcnt
    linarith only [hcnt]

  have hdiag_le : ∀ i ∈ Finset.range n,
      (res.1.hi i i 0).val + (res.1.lo i i 0).val ≤ (Mh i i 0).val + (Ml i i 0).val - (shift i).val := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    have hp := h110_pair i hin i le_rfl
    have hsv_nn : 0 ≤ (shift i).val := le_trans (hP_nn i hin) (hP_le_shift i hin)
    have h112 := rnd_112 M Lb (Mh i i 0, Ml i i 0) (shift i) hO hp.1 hp.2.1 (hsh_fin i hin) hsv_nn
    have hres_hi : res.1.hi i i 0 = (diagAdd M Lb (Mh i i 0, Ml i i 0) (shift i) float64One.neg).1 :=
      Rnd141Free.diagAddMat_hi_diag M Lb (fun i => i < n) shift float64One.neg ⟨Mh, Ml⟩ i hin
    have hres_lo : res.1.lo i i 0 = (diagAdd M Lb (Mh i i 0, Ml i i 0) (shift i) float64One.neg).2 :=
      Rnd141Free.diagAddMat_lo_diag M Lb (fun i => i < n) shift float64One.neg ⟨Mh, Ml⟩ i hin
    rw [hres_hi, hres_lo]
    exact h112 (hres_hi ▸ (hdiag i hin).1) (hres_lo ▸ (hdiag i hin).2)
  have hform_diff : formVal n (res.1.herm cx) x - formVal n Msym x =
      ∑ i ∈ Finset.range n,
        ((res.1.hi i i 0).val + (res.1.lo i i 0).val - ((Mh i i 0).val + (Ml i i 0).val)) * ‖x i‖ ^ 2 := by
    simp only [formVal]
    rw [← Complex.sub_re, ← Finset.sum_sub_distrib, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [← Finset.sum_sub_distrib, Complex.re_sum]
    have hsingle : ∀ j ∈ Finset.range n, j ≠ i →
        (starRingEnd ℂ (x i) * res.1.herm cx i j * x j - starRingEnd ℂ (x i) * Msym i j * x j).re = 0 := by
      intro j _ hji
      have heq : res.1.herm cx i j = Msym i j := by
        have hhi : ∀ a b c, a ≠ b → res.1.hi a b c = Mh a b c := fun a b c hab =>
          Rnd141Free.diagAddMat_hi_off M Lb (fun i => i < n) shift float64One.neg ⟨Mh, Ml⟩ a b c hab
        have hlo : ∀ a b c, a ≠ b → res.1.lo a b c = Ml a b c := fun a b c hab =>
          Rnd141Free.diagAddMat_lo_off M Lb (fun i => i < n) shift float64One.neg ⟨Mh, Ml⟩ a b c hab
        simp only [Msym, if_neg (Ne.symm hji), Mmat, PairMat.herm]
        by_cases hle : j ≤ i
        · simp [hle, entryValue, PairMat.entry, hhi i j 0 (Ne.symm hji), hlo i j 0 (Ne.symm hji),
            hhi i j 1 (Ne.symm hji), hlo i j 1 (Ne.symm hji)]
        · simp [hle, entryValue, PairMat.entry, hhi j i 0 hji, hlo j i 0 hji,
            hhi j i 1 hji, hlo j i 1 hji]
      simp [heq]
    rw [Finset.sum_eq_single i hsingle (fun h => absurd hi h)]
    have hdiag_re : (res.1.herm cx i i - Msym i i) =
        (((res.1.hi i i 0).val + (res.1.lo i i 0).val - ((Mh i i 0).val + (Ml i i 0).val) : ℝ) : ℂ) +
        Complex.I * ((res.1.herm cx i i).im : ℂ) := by
      apply Complex.ext
      · simp only [Msym, Mmat, PairMat.herm, le_refl, ↓reduceIte, entryValue, PairMat.entry, Complex.sub_re, Complex.ofReal_re]
        cases cx <;> simp
      · simp [Msym]
    have hmul : starRingEnd ℂ (x i) * res.1.herm cx i i * x i - starRingEnd ℂ (x i) * Msym i i * x i =
        (res.1.herm cx i i - Msym i i) * (starRingEnd ℂ (x i) * x i) := by ring
    rw [hmul, hdiag_re, Complex.conj_mul', ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
  have hstep5 : formVal n (res.1.herm cx) x ≤ formVal n Msym x - ∑ i ∈ Finset.range n, (shift i).val * ‖x i‖ ^ 2 := by
    have hsum_le : ∑ i ∈ Finset.range n,
        ((res.1.hi i i 0).val + (res.1.lo i i 0).val - ((Mh i i 0).val + (Ml i i 0).val)) * ‖x i‖ ^ 2 ≤
        -(∑ i ∈ Finset.range n, (shift i).val * ‖x i‖ ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum; intro i hi
      have h1 : (res.1.hi i i 0).val + (res.1.lo i i 0).val - ((Mh i i 0).val + (Ml i i 0).val) ≤ -(shift i).val := by
        linarith only [hdiag_le i hi]
      linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x i‖)]
    linarith only [hform_diff, hsum_le]
  rw [← Rnd141Free.formVal_gram_eq n m rowA x]
  exact le_trans hstep5 hcnt_bd

end NSOrbit
